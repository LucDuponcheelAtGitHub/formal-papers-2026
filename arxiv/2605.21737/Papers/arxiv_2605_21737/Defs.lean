module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Wenqiang Xu, "Escaping Chaos in Random
   Multiplicative Functions", arXiv:2605.21737v2, https://arxiv.org/abs/2605.21737v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic
public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Core Definitions and Probabilistic Foundations for Steinhaus Subset Sums

This module provides the shared probabilistic infrastructure for our formalization of
Max Wenqiang Xu's paper *Escaping Chaos in Random Multiplicative Functions* (`arXiv:2605.21737v2`):

1. **Product structure of `TauCeti.haarProb (ℕ → Circle)` and general Steinhaus RMFs**:
   identification `haarProb_nat_circle_eq_infinitePi` of the Haar probability measure on
   `ℕ → Circle` with `Measure.infinitePi (fun _ ↦ TauCeti.haarProb Circle)`, independence and
   uniform circle laws of coordinate projections, the general predicate
   `Papers.arxiv_2605_21737.IsSteinhausRMF` for completely multiplicative random functions on an
   arbitrary probability space, its canonical instantiation on
   `SteinhausMultiplicative.steinhausChar`, and distributional law transfer
   (`IsSteinhausRMF.identDistrib_sum`).
2. **Standard complex normal law `stdComplexGaussianMeasure`**:
   the continuous linear equivalence `complexToFin2Equiv : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2)` and
   directional Gaussian projection laws `map_inner_toEuclidean2_stdComplexGaussianMeasure` for
   Cramér–Wold convergence to $\mathcal{CN}(0, 1)$.
3. **Bernoulli random subsets and centered indicator weights**:
   `subsetOfIndicators` mapping `Finset.Icc 1 N → Bool` bijectively onto subsets of
   `Finset.Icc 1 N`, the product Bernoulli measure `bernoulliSubsetMeasure N p`, centered weights
   `centeredWeight N p b n`, exact moments (`0`, `p(1-p)`, `p(1-p)((1-p)^3 + p^3)`), and product
   orthogonality / moment bounds over independent coordinate families.

## Main declarations

- `Papers.arxiv_2605_21737.haarProb_nat_circle_eq_infinitePi`,
  `Papers.arxiv_2605_21737.iIndepFun_eval_haarProb`,
  `Papers.arxiv_2605_21737.hasLaw_eval_haarProb`
- `Papers.arxiv_2605_21737.IsSteinhausRMF`,
  `Papers.arxiv_2605_21737.isSteinhausRMF_steinhausChar`,
  `Papers.arxiv_2605_21737.IsSteinhausRMF.identDistrib_sum`
- `Papers.arxiv_2605_21737.complexToFin2Equiv`,
  `Papers.arxiv_2605_21737.map_inner_toEuclidean2_stdComplexGaussianMeasure`
- `Papers.arxiv_2605_21737.subsetOfIndicators`,
  `Papers.arxiv_2605_21737.bernoulliSubsetMeasure`,
  `Papers.arxiv_2605_21737.centeredWeight`

## Source correspondence

Corresponds to Section 1 (Steinhaus random multiplicative function setup, complex Gaussian law
$\mathcal{CN}(0, 1)$ in Equation (2), and Heuristic Bernoulli indicator model $a(n)$ and
centered weights $w(n) = a(n) - \rho$) and Section 2 (concentration identities for
$\sum_{n=1}^N w(n)^2$) of `arXiv:2605.21737v2` (`main.tex`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set SteinhausMultiplicative
open scoped ENNReal NNReal RealInnerProductSpace Topology unitInterval

namespace Papers.arxiv_2605_21737

/-! ### 1. Product Haar Structure and General Steinhaus Random Multiplicative Functions -/

section SteinhausModel

/-- Normalized Haar probability measure on `ℕ → Circle` coincides with the infinite product of
`TauCeti.haarProb Circle` across prime coordinates. -/
theorem haarProb_nat_circle_eq_infinitePi :
    TauCeti.haarProb (ℕ → Circle) =
      Measure.infinitePi (fun _ : ℕ ↦ TauCeti.haarProb Circle) := by
  let ν : Measure (ℕ → Circle) := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.haarProb Circle)
  have hmul : ν.IsMulLeftInvariant := ⟨fun g₀ ↦ by
    have hmeas : ∀ k : ℕ, Measurable (fun w : Circle ↦ g₀ k * w) :=
      fun k ↦ (continuous_const.mul continuous_id).measurable
    have hmap : ν.map (fun z : ℕ → Circle ↦ g₀ * z) = ν.map (fun z k ↦ g₀ k * z k) := rfl
    rw [hmap, Measure.infinitePi_map_pi (fun _ : ℕ ↦ TauCeti.haarProb Circle) hmeas]
    congr 1
    funext k
    exact MeasureTheory.map_mul_left_eq_self (μ := TauCeti.haarProb Circle) (g₀ k)⟩
  have huniv : ν Set.univ = (TauCeti.haarProb (ℕ → Circle)) Set.univ := by
    rw [measure_univ, measure_univ]
  exact (Measure.isMulLeftInvariant_eq_of_measure_univ_eq ν
    (TauCeti.haarProb (ℕ → Circle)) huniv).symm

/-- The coordinate projections `z ↦ z k` on `ℕ → Circle` are mutually independent under
`TauCeti.haarProb (ℕ → Circle)`. -/
theorem iIndepFun_eval_haarProb :
    iIndepFun (fun (k : ℕ) (z : ℕ → Circle) ↦ z k) (TauCeti.haarProb (ℕ → Circle)) := by
  rw [haarProb_nat_circle_eq_infinitePi]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.haarProb Circle)
    (X := fun _ (w : Circle) ↦ w) fun _ ↦ measurable_id

/-- Each coordinate projection `z ↦ z k` on `ℕ → Circle` has law `TauCeti.haarProb Circle` under
`TauCeti.haarProb (ℕ → Circle)`. -/
theorem hasLaw_eval_haarProb (k : ℕ) :
    HasLaw (fun z : ℕ → Circle ↦ z k) (TauCeti.haarProb Circle)
      (TauCeti.haarProb (ℕ → Circle)) := by
  refine ⟨(continuous_apply k).measurable.aemeasurable, ?_⟩
  rw [haarProb_nat_circle_eq_infinitePi]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.haarProb Circle) k

/-- Coordinate projections `z ↦ (z k : ℂ)` are mutually independent under
`TauCeti.haarProb (ℕ → Circle)`. -/
theorem iIndepFun_coe_eval_haarProb :
    iIndepFun (fun (k : ℕ) (z : ℕ → Circle) ↦ (z k : ℂ)) (TauCeti.haarProb (ℕ → Circle)) :=
  iIndepFun_eval_haarProb.comp (fun _ ↦ ((↑) : Circle → ℂ)) fun _ ↦
    Circle.measurable_coe

/-- Each complexified coordinate `z ↦ (z k : ℂ)` has law
`(TauCeti.haarProb Circle).map ((↑) : Circle → ℂ)`. -/
theorem hasLaw_coe_eval_haarProb (k : ℕ) :
    HasLaw (fun z : ℕ → Circle ↦ (z k : ℂ))
      ((TauCeti.haarProb Circle).map ((↑) : Circle → ℂ)) (TauCeti.haarProb (ℕ → Circle)) :=
  (HasLaw.mk Circle.measurable_coe.aemeasurable rfl).fun_comp (hasLaw_eval_haarProb k)

/-- General predicate specifying that `f : ℕ → Ω → ℂ` is a **Steinhaus random multiplicative
function** on `(Ω, P)`: `f 1 = 1` and `f (a * b) = f a * f b` almost surely on `ℕ₊`, while the
prime coordinates `(f (nthPrime k))_{k ≥ 0}` are independent and uniformly distributed on the
complex unit circle. -/
def IsSteinhausRMF {Ω : Type*} [MeasurableSpace Ω] (f : ℕ → Ω → ℂ) (P : Measure Ω) : Prop :=
  (∀ᵐ ω ∂P, f 1 ω = 1) ∧
  (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ᵐ ω ∂P, f (a * b) ω = f a ω * f b ω) ∧
  iIndepFun (fun k ω ↦ f (nthPrime k) ω) P ∧
  ∀ k : ℕ, HasLaw (fun ω ↦ f (nthPrime k) ω)
    ((TauCeti.haarProb Circle).map ((↑) : Circle → ℂ)) P

/-- Definitional unfolding of `IsSteinhausRMF`. -/
theorem isSteinhausRMF_def {Ω : Type*} [MeasurableSpace Ω] (f : ℕ → Ω → ℂ) (P : Measure Ω) :
    IsSteinhausRMF f P =
      ((∀ᵐ ω ∂P, f 1 ω = 1) ∧
      (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ᵐ ω ∂P, f (a * b) ω = f a ω * f b ω) ∧
      iIndepFun (fun k ω ↦ f (nthPrime k) ω) P ∧
      ∀ k : ℕ, HasLaw (fun ω ↦ f (nthPrime k) ω)
        ((TauCeti.haarProb Circle).map ((↑) : Circle → ℂ)) P) := by
  rfl

/-- The canonical Steinhaus character family `(n, z) ↦ (steinhausChar n z : ℂ)` on
`(ℕ → Circle, TauCeti.haarProb (ℕ → Circle))` satisfies `IsSteinhausRMF`. -/
theorem isSteinhausRMF_steinhausChar :
    IsSteinhausRMF (fun n (z : ℕ → Circle) ↦ (steinhausChar n z : ℂ))
      (TauCeti.haarProb (ℕ → Circle)) := by
  refine ⟨Eventually.of_forall fun z ↦ by simp,
    fun a b ha hb ↦ Eventually.of_forall fun z ↦ ?_, ?_, ?_⟩
  · dsimp only
    rw [steinhausChar_mul (Nat.pos_iff_ne_zero.mp ha) (Nat.pos_iff_ne_zero.mp hb),
      PontryaginDual.mul_apply, Circle.coe_mul]
  · simpa only [steinhausChar_nthPrime_apply] using iIndepFun_coe_eval_haarProb
  · intro k
    simpa only [steinhausChar_nthPrime_apply] using hasLaw_coe_eval_haarProb k

private lemma steinhausChar_eq_prod_primeExpFinsupp (n : ℕ) (z : ℕ → Circle) :
    (steinhausChar n z : ℂ) =
      ∏ k ∈ (primeExpFinsupp n).support, (z k : ℂ) ^ (primeExpFinsupp n k).natAbs := by
  rw [steinhausChar_apply, Finsupp.prod]
  suffices h : ∀ s : Finset ℕ, (∀ k ∈ s, 0 ≤ primeExpFinsupp n k) →
      ((∏ k ∈ s, z k ^ primeExpFinsupp n k : Circle) : ℂ) =
        ∏ k ∈ s, (z k : ℂ) ^ (primeExpFinsupp n k).natAbs by
    exact h _ (fun k _ ↦ primeExpFinsupp_nonneg n k)
  intro s hs
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hnn : 0 ≤ primeExpFinsupp n k := hs k (Finset.mem_insert_self k s)
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Circle.coe_mul,
      ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)), Circle.coe_zpow]
    congr 1
    rw [← zpow_natCast, Int.natAbs_of_nonneg hnn]

private lemma ae_steinhaus_factorization_formula {Ω : Type*} [MeasurableSpace Ω]
    {f : ℕ → Ω → ℂ} {P : Measure Ω} (hf : IsSteinhausRMF f P) :
    ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P,
      f n ω =
        ∏ k ∈ (primeExpFinsupp n).support, (f (nthPrime k) ω) ^ (primeExpFinsupp n k).natAbs := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn1
    · filter_upwards [hf.1] with ω h1
      simp [h1]
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1.ne'
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      obtain ⟨m, hm_eq⟩ := hpdvd
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
        rw [hm0, mul_zero] at hm_eq
        omega
      have hm_lt : m < n := by
        rw [hm_eq]
        exact lt_mul_left hm_pos hp.one_lt
      obtain ⟨k₀, hk₀⟩ := exists_nthPrime_eq_of_prime hp
      have hm_ih := ih m hm_lt hm_pos
      filter_upwards [hf.2.1 p m hp.one_le hm_pos, hm_ih] with ω hmul hm_prod
      rw [hm_eq, hmul, hm_prod]
      have h_pe_add : primeExpFinsupp (p * m) = Finsupp.single k₀ 1 + primeExpFinsupp m := by
        rw [primeExpFinsupp_mul hp.ne_zero (Nat.pos_iff_ne_zero.mp hm_pos), ← hk₀,
          primeExpFinsupp_prime]
      have hsub_m : (primeExpFinsupp m).support ⊆ (primeExpFinsupp (p * m)).support := by
        intro j hj
        rw [Finsupp.mem_support_iff] at hj ⊢
        rw [h_pe_add, Finsupp.coe_add, Pi.add_apply]
        have h1 : 0 ≤ (Finsupp.single k₀ (1 : ℤ)) j := by
          by_cases h : k₀ = j <;> simp [h]
        have h2 := primeExpFinsupp_nonneg m j
        omega
      have hk₀_mem : k₀ ∈ (primeExpFinsupp (p * m)).support := by
        rw [Finsupp.mem_support_iff, h_pe_add, Finsupp.coe_add, Pi.add_apply,
          Finsupp.single_eq_same]
        have h2 := primeExpFinsupp_nonneg m k₀
        omega
      have h_exp : ∀ j : ℕ, (primeExpFinsupp (p * m) j).natAbs =
          (if j = k₀ then 1 else 0) + (primeExpFinsupp m j).natAbs := fun j ↦ by
        rw [h_pe_add, Finsupp.coe_add, Pi.add_apply]
        have h1 : 0 ≤ (Finsupp.single k₀ (1 : ℤ)) j := by
          by_cases h : k₀ = j <;> simp [h]
        rw [Int.natAbs_add_of_nonneg h1 (primeExpFinsupp_nonneg m j)]
        by_cases hjk : j = k₀ <;> simp [hjk]
      have hprod_m :
          ∏ j ∈ (primeExpFinsupp m).support, (f (nthPrime j) ω) ^ (primeExpFinsupp m j).natAbs =
            ∏ j ∈ (primeExpFinsupp (p * m)).support,
              (f (nthPrime j) ω) ^ (primeExpFinsupp m j).natAbs :=
        Finset.prod_subset hsub_m fun j _ hj ↦ by
          rw [Finsupp.notMem_support_iff.mp hj, Int.natAbs_zero, pow_zero]
      have hprod_split :
          ∏ k ∈ (primeExpFinsupp (p * m)).support,
              (f (nthPrime k) ω) ^ (primeExpFinsupp (p * m) k).natAbs =
            (∏ k ∈ (primeExpFinsupp (p * m)).support,
              (f (nthPrime k) ω) ^ (if k = k₀ then 1 else 0)) *
            (∏ k ∈ (primeExpFinsupp (p * m)).support,
              (f (nthPrime k) ω) ^ (primeExpFinsupp m k).natAbs) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [h_exp k, pow_add]
      have hsingle :
          ∏ k ∈ (primeExpFinsupp (p * m)).support,
              (f (nthPrime k) ω) ^ (if k = k₀ then 1 else 0) = f p ω := by
        rw [Finset.prod_eq_single k₀]
        · simp [hk₀]
        · intro k _ hkk₀; simp [hkk₀]
        · intro hnot; exact absurd hk₀_mem hnot
      rw [hprod_split, hsingle, hprod_m]

/-- If `f` is a Steinhaus random multiplicative function on `(Ω, P)`, then the joint prime vector
`ω ↦ (f (nthPrime k) ω)_{k : ℕ}` has the exact same distribution as
`z ↦ (z k : ℂ)_{k : ℕ}` under `TauCeti.haarProb (ℕ → Circle)`. -/
theorem IsSteinhausRMF.map_primes_eq {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℂ}
    {P : Measure Ω} (hf : IsSteinhausRMF f P) :
    P.map (fun ω k ↦ f (nthPrime k) ω) =
      (TauCeti.haarProb (ℕ → Circle)).map (fun z k ↦ (z k : ℂ)) := by
  have hm_f : ∀ k : ℕ, AEMeasurable (fun ω ↦ f (nthPrime k) ω) P :=
    fun k ↦ (hf.2.2.2 k).aemeasurable
  have hm_z : ∀ k : ℕ, AEMeasurable (fun z : ℕ → Circle ↦ (z k : ℂ))
      (TauCeti.haarProb (ℕ → Circle)) :=
    fun k ↦ (hasLaw_coe_eval_haarProb k).aemeasurable
  rw [hf.2.2.1.map_fun_eq_infinitePi_map₀' hm_f,
    iIndepFun_coe_eval_haarProb.map_fun_eq_infinitePi_map₀' hm_z]
  congr 1
  funext k
  rw [(hf.2.2.2 k).map_eq, (hasLaw_coe_eval_haarProb k).map_eq]

/-- **Law transfer for weighted Steinhaus sums**: for every finite set $A \subseteq \mathbb{N}_+$
and weights $c : \mathbb{N} \to \mathbb{C}$, the weighted sum $\sum_{n \in A} c(n) f(n)$ of any
Steinhaus random multiplicative function has the exact same law as the canonical sum
$\sum_{n \in A} c(n) \chi_n(z)$ under `TauCeti.haarProb (ℕ → Circle)`. -/
theorem IsSteinhausRMF.identDistrib_sum {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℂ}
    {P : Measure Ω} (hf : IsSteinhausRMF f P)
    {A : Finset ℕ} (hA : ∀ n ∈ A, 1 ≤ n) (c : ℕ → ℂ) :
    IdentDistrib (fun ω ↦ ∑ n ∈ A, c n * f n ω)
      (fun z : ℕ → Circle ↦ ∑ n ∈ A, c n * (steinhausChar n z : ℂ))
      P (TauCeti.haarProb (ℕ → Circle)) := by
  let Φ : (ℕ → ℂ) → ℂ := fun u ↦
    ∑ n ∈ A, c n * ∏ k ∈ (primeExpFinsupp n).support, (u k) ^ (primeExpFinsupp n k).natAbs
  have hΦ_cont : Continuous Φ := continuous_finsetSum _ fun n _ ↦
    continuous_const.mul (continuous_finsetProd _ fun k _ ↦ (continuous_apply k).pow _)
  have hΦ_meas : Measurable Φ := hΦ_cont.measurable
  have h_ae_eq : (fun ω ↦ ∑ n ∈ A, c n * f n ω) =ᵐ[P] fun ω ↦ Φ (fun k ↦ f (nthPrime k) ω) := by
    have hall : ∀ n : A, ∀ᵐ ω ∂P, f n.1 ω =
        ∏ k ∈ (primeExpFinsupp n.1).support,
          (f (nthPrime k) ω) ^ (primeExpFinsupp n.1 k).natAbs :=
      fun n ↦ ae_steinhaus_factorization_formula hf n.1 (hA n.1 n.2)
    filter_upwards [eventually_all.mpr hall] with ω hω
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [hω ⟨n, hn⟩]
  have h_z_eq : (fun z : ℕ → Circle ↦ ∑ n ∈ A, c n * (steinhausChar n z : ℂ)) =
      fun z ↦ Φ (fun k ↦ (z k : ℂ)) := by
    ext z
    exact Finset.sum_congr rfl fun n _ ↦ by rw [steinhausChar_eq_prod_primeExpFinsupp]
  have hm_f : AEMeasurable (fun ω k ↦ f (nthPrime k) ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hf.2.2.2 k).aemeasurable
  have hm_z : AEMeasurable (fun (z : ℕ → Circle) k ↦ (z k : ℂ))
      (TauCeti.haarProb (ℕ → Circle)) :=
    aemeasurable_pi_iff.mpr fun k ↦ (hasLaw_coe_eval_haarProb k).aemeasurable
  refine ⟨(hΦ_meas.aemeasurable.comp_aemeasurable hm_f).congr h_ae_eq.symm, ?_, ?_⟩
  · rw [h_z_eq]
    exact hΦ_meas.aemeasurable.comp_aemeasurable hm_z
  · rw [Measure.map_congr h_ae_eq, h_z_eq]
    have hcomp_f : (fun ω ↦ Φ (fun k ↦ f (nthPrime k) ω)) = Φ ∘ fun ω k ↦ f (nthPrime k) ω := rfl
    have hcomp_z : (fun z : ℕ → Circle ↦ Φ (fun k ↦ (z k : ℂ))) =
        Φ ∘ fun z k ↦ (z k : ℂ) := rfl
    rw [hcomp_f, hcomp_z, ← AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable hm_f,
      ← AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable hm_z, hf.map_primes_eq]

/-- **Distributional equivalence for sequences of weighted Steinhaus sums**: any Steinhaus RMF
`f` has the same `TendstoInDistribution` behavior to a target law `ν` as the canonical
polytorus model `steinhausChar`. -/
theorem IsSteinhausRMF.tendstoInDistribution_iff_steinhausChar {Ω : Type*} [MeasurableSpace Ω]
    {f : ℕ → Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P] (hf : IsSteinhausRMF f P)
    {A : ℕ → Finset ℕ} (hA : ∀ N, ∀ n ∈ A N, 1 ≤ n) (c : ℕ → ℕ → ℂ)
    {ν : Measure ℂ} [IsProbabilityMeasure ν] :
    TendstoInDistribution (fun N ω ↦ ∑ n ∈ A N, c N n * f n ω) atTop (id : ℂ → ℂ)
        (fun _ ↦ P) ν ↔
      TendstoInDistribution (fun N (z : ℕ → Circle) ↦ ∑ n ∈ A N, c N n * (steinhausChar n z : ℂ))
        atTop (id : ℂ → ℂ) (fun _ ↦ TauCeti.haarProb (ℕ → Circle)) ν := by
  have hid (N : ℕ) := hf.identDistrib_sum (hA N) (c N)
  refine ⟨fun h ↦ ⟨fun N ↦ (hid N).aemeasurable_snd, aemeasurable_id, ?_⟩,
    fun h ↦ ⟨fun N ↦ (hid N).aemeasurable_fst, aemeasurable_id, ?_⟩⟩
  · have h_eq : (fun N ↦ (⟨(TauCeti.haarProb (ℕ → Circle)).map
        (fun z ↦ ∑ n ∈ A N, c N n * (steinhausChar n z : ℂ)), inferInstance⟩ :
        ProbabilityMeasure ℂ)) =
        fun N ↦ ⟨P.map (fun ω ↦ ∑ n ∈ A N, c N n * f n ω), inferInstance⟩ :=
      funext fun N ↦ ProbabilityMeasure.toMeasure_injective (hid N).map_eq.symm
    rw [h_eq]
    exact h.tendsto
  · have h_eq : (fun N ↦ (⟨P.map (fun ω ↦ ∑ n ∈ A N, c N n * f n ω), inferInstance⟩ :
        ProbabilityMeasure ℂ)) =
        fun N ↦ ⟨(TauCeti.haarProb (ℕ → Circle)).map
          (fun z ↦ ∑ n ∈ A N, c N n * (steinhausChar n z : ℂ)), inferInstance⟩ :=
      funext fun N ↦ ProbabilityMeasure.toMeasure_injective (hid N).map_eq
    rw [h_eq]
    exact h.tendsto

end SteinhausModel

/-! ### 2. Complex Gaussian Real-Coordinate Identification -/

section ComplexGaussianCoords

/-- Continuous real-linear equivalence `ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2)` sending `z` to
`!₂[z.re, z.im]`. -/
def complexToFin2Equiv : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := !₂[z.re, z.im]
  invFun v := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' r z := by ext i; fin_cases i <;> simp
  left_inv z := by simp
  right_inv v := by ext i; fin_cases i <;> simp
  continuous_toFun := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;>
      [exact Complex.continuous_re; exact Complex.continuous_im])
  continuous_invFun := by fun_prop

@[simp]
theorem complexToFin2Equiv_apply_zero (z : ℂ) : complexToFin2Equiv z 0 = z.re := by rfl

@[simp]
theorem complexToFin2Equiv_apply_one (z : ℂ) : complexToFin2Equiv z 1 = z.im := by rfl

@[simp]
theorem complexToFin2Equiv_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    complexToFin2Equiv.symm v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by rfl

/-- Real inner product of `complexToFin2Equiv z` with `u : EuclideanSpace ℝ (Fin 2)` equals
`u 0 * z.re + u 1 * z.im`. -/
theorem inner_complexToFin2Equiv (z : ℂ) (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪complexToFin2Equiv z, u⟫ = u 0 * z.re + u 1 * z.im := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    complexToFin2Equiv_apply_zero, complexToFin2Equiv_apply_one]

/-- Directional pushforward of `stdComplexGaussianMeasure` along
`z ↦ ⟪complexToFin2Equiv z, u⟫` is `gaussianReal 0 ⟨‖u‖^2 / 2, ...⟩`. -/
theorem map_inner_toEuclidean2_stdComplexGaussianMeasure (u : EuclideanSpace ℝ (Fin 2)) :
    stdComplexGaussianMeasure.map (fun z : ℂ ↦ ⟪complexToFin2Equiv z, u⟫) =
      gaussianReal 0 ⟨‖u‖ ^ 2 / 2, by positivity⟩ := by
  let v : ℝ≥0 := ⟨‖u‖ ^ 2 / 2, by positivity⟩
  change stdComplexGaussianMeasure.map (fun z : ℂ ↦ ⟪complexToFin2Equiv z, u⟫) = gaussianReal 0 v
  refine Measure.ext_of_charFun (ν := gaussianReal 0 v) (funext fun t ↦ ?_)
  have h_re_im := map_re_im_stdComplexGaussianMeasure
  have hchar_map :
      charFun (stdComplexGaussianMeasure.map (fun z : ℂ ↦ ⟪complexToFin2Equiv z, u⟫)) t =
      ∫ p : ℝ × ℝ, Complex.exp ((t * (u 0 * p.1 + u 1 * p.2) : ℝ) * Complex.I)
        ∂((gaussianReal 0 (2⁻¹ : ℝ≥0)).prod (gaussianReal 0 (2⁻¹ : ℝ≥0))) := by
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), ← h_re_im,
      integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [inner_complexToFin2Equiv]
    congr 1; push_cast; ring
  rw [hchar_map]
  have hsplit : (fun p : ℝ × ℝ ↦ Complex.exp ((t * (u 0 * p.1 + u 1 * p.2) : ℝ) * Complex.I)) =
      fun p : ℝ × ℝ ↦
        Complex.exp (((t * u 0) * p.1 : ℝ) * Complex.I) *
          Complex.exp (((t * u 1) * p.2 : ℝ) * Complex.I) := by
    ext p; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hsplit, integral_prod_mul (f := fun x : ℝ ↦ Complex.exp (((t * u 0) * x : ℝ) * Complex.I))
    (g := fun y : ℝ ↦ Complex.exp (((t * u 1) * y : ℝ) * Complex.I))]
  have h1 : ∫ x : ℝ, Complex.exp (((t * u 0) * x : ℝ) * Complex.I) ∂gaussianReal 0 (2⁻¹ : ℝ≥0) =
      Complex.exp (-((2⁻¹ : ℝ) * (t * u 0) ^ 2 / 2)) := by
    have h := charFun_gaussianReal (μ := 0) (v := (2⁻¹ : ℝ≥0)) (t * u 0)
    rw [charFun_apply_real] at h
    simpa [neg_div] using h
  have h2 : ∫ y : ℝ, Complex.exp (((t * u 1) * y : ℝ) * Complex.I) ∂gaussianReal 0 (2⁻¹ : ℝ≥0) =
      Complex.exp (-((2⁻¹ : ℝ) * (t * u 1) ^ 2 / 2)) := by
    have h := charFun_gaussianReal (μ := 0) (v := (2⁻¹ : ℝ≥0)) (t * u 1)
    rw [charFun_apply_real] at h
    simpa [neg_div] using h
  rw [h1, h2, ← Complex.exp_add, charFun_gaussianReal]
  have hnorm_sq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  have hv_coe : ((v : ℝ≥0) : ℝ) = ‖u‖ ^ 2 / 2 := rfl
  rw [hv_coe, hnorm_sq]
  congr 1; push_cast; ring

end ComplexGaussianCoords

/-! ### 3. Bernoulli Random Subsets and Centered Indicator Weights -/

section BernoulliSubsets

/-- Canonical subset $A \subseteq \{1, \dots, N\}$ determined by a Boolean indicator vector
`b : Finset.Icc 1 N → Bool`. -/
def subsetOfIndicators (N : ℕ) (b : Finset.Icc 1 N → Bool) : Finset ℕ :=
  ((Finset.Icc 1 N).attach.filter (fun i ↦ b i)).image Subtype.val

/-- Definitional unfolding of `subsetOfIndicators`. -/
theorem subsetOfIndicators_def (N : ℕ) (b : Finset.Icc 1 N → Bool) :
    subsetOfIndicators N b =
      ((Finset.Icc 1 N).attach.filter (fun i ↦ b i)).image Subtype.val := by
  rfl

/-- Every `subsetOfIndicators N b` is contained in `Finset.Icc 1 N`. -/
theorem subsetOfIndicators_subset (N : ℕ) (b : Finset.Icc 1 N → Bool) :
    subsetOfIndicators N b ⊆ Finset.Icc 1 N := by
  intro n hn
  rw [subsetOfIndicators_def, Finset.mem_image] at hn
  rcases hn with ⟨i, _, rfl⟩
  exact i.2

/-- Membership characterization for `subsetOfIndicators N b`. -/
@[simp, grind =]
theorem mem_subsetOfIndicators {N : ℕ} {b : Finset.Icc 1 N → Bool} {n : ℕ} :
    n ∈ subsetOfIndicators N b ↔ ∃ h : n ∈ Finset.Icc 1 N, b ⟨n, h⟩ = true := by
  rw [subsetOfIndicators_def, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    exact ⟨i.2, by simpa using hi.2⟩
  · rintro ⟨h, hb⟩
    refine ⟨⟨n, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, by simpa using hb⟩, rfl⟩

/-- Centered indicator weight $w(n) = 1_{A}(n) - p$ attached to `b : Finset.Icc 1 N → Bool`. -/
def centeredWeight (N : ℕ) (p : ℝ) (b : Finset.Icc 1 N → Bool) (n : ℕ) : ℝ :=
  if h : n ∈ Finset.Icc 1 N then (if b ⟨n, h⟩ then 1 else 0) - p else 0

/-- Definitional unfolding of `centeredWeight`. -/
theorem centeredWeight_def (N : ℕ) (p : ℝ) (b : Finset.Icc 1 N → Bool) (n : ℕ) :
    centeredWeight N p b n =
      if h : n ∈ Finset.Icc 1 N then (if b ⟨n, h⟩ then 1 else 0) - p else 0 := by
  rfl

/-- Evaluation of `centeredWeight` on an element `n ∈ Finset.Icc 1 N`. -/
theorem centeredWeight_apply_of_mem {N : ℕ} (p : ℝ) (b : Finset.Icc 1 N → Bool)
    {n : ℕ} (hn : n ∈ Finset.Icc 1 N) :
    centeredWeight N p b n = (if n ∈ subsetOfIndicators N b then (1 : ℝ) else 0) - p := by
  rw [centeredWeight_def, dite_eq_left hn]
  by_cases hb : b ⟨n, hn⟩ = true
  · simp [hb, hn]
  · have hnot : n ∉ subsetOfIndicators N b := by
      rw [mem_subsetOfIndicators]
      rintro ⟨_, h⟩
      exact hb h
    simp [Bool.eq_false_iff.mpr hb, hnot]

/-- Uniform bound $|w(n)| \le 1$ when $p \in [0, 1]$. -/
theorem abs_centeredWeight_le_one {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b : Finset.Icc 1 N → Bool) (n : ℕ) :
    |centeredWeight N p b n| ≤ 1 := by
  rw [centeredWeight_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- Product probability measure of independent Bernoulli($p$) indicators on `Finset.Icc 1 N → Bool`.
-/
def bernoulliSubsetMeasure (N : ℕ) (p : I) : Measure (Finset.Icc 1 N → Bool) :=
  Measure.pi (fun _ : Finset.Icc 1 N ↦ bernoulliMeasure true false p)

/-- Definitional unfolding of `bernoulliSubsetMeasure`. -/
theorem bernoulliSubsetMeasure_def (N : ℕ) (p : I) :
    bernoulliSubsetMeasure N p =
      Measure.pi (fun _ : Finset.Icc 1 N ↦ bernoulliMeasure true false p) := by
  rfl

/-- `bernoulliSubsetMeasure N p` is a probability measure on `Finset.Icc 1 N → Bool`. -/
instance instIsProbabilityMeasureBernoulliSubsetMeasure (N : ℕ) (p : I) :
    IsProbabilityMeasure (bernoulliSubsetMeasure N p) := by
  rw [bernoulliSubsetMeasure_def]
  infer_instance

/-- Coordinate indicators `b ↦ b i` are mutually independent under `bernoulliSubsetMeasure N p`.
-/
theorem iIndepFun_bernoulliSubsetMeasure (N : ℕ) (p : I) :
    iIndepFun (fun (i : Finset.Icc 1 N) (b : Finset.Icc 1 N → Bool) ↦ b i)
      (bernoulliSubsetMeasure N p) := by
  rw [bernoulliSubsetMeasure_def]
  exact iIndepFun_pi (μ := fun _ : Finset.Icc 1 N ↦ bernoulliMeasure true false p)
    (X := fun _ x ↦ x) fun _ ↦ (measurable_id : Measurable (fun x : Bool ↦ x)).aemeasurable

/-- Marginal law of each coordinate `b ↦ b i` under `bernoulliSubsetMeasure N p`. -/
theorem map_eval_bernoulliSubsetMeasure (N : ℕ) (p : I) (i : Finset.Icc 1 N) :
    (bernoulliSubsetMeasure N p).map (fun b : Finset.Icc 1 N → Bool ↦ b i) =
      bernoulliMeasure true false p := by
  rw [bernoulliSubsetMeasure_def]
  exact (measurePreserving_eval (fun _ : Finset.Icc 1 N ↦ bernoulliMeasure true false p) i).map_eq

/-- Every function on `Finset.Icc 1 N → Bool` is integrable under `bernoulliSubsetMeasure N p`. -/
theorem integrable_bernoulliSubsetMeasure {E : Type*} [NormedAddCommGroup E] (N : ℕ) (p : I)
    (g : (Finset.Icc 1 N → Bool) → E) :
    Integrable g (bernoulliSubsetMeasure N p) :=
  Integrable.of_finite

/-- The expectation of any finite product of coordinate functions under `bernoulliSubsetMeasure N p`
factors as the product of single-coordinate integrals. -/
theorem integral_prod_bernoulliSubsetMeasure (N : ℕ) (p : I)
    (S : Finset (Finset.Icc 1 N)) (g : Finset.Icc 1 N → Bool → ℝ) :
    ∫ b : Finset.Icc 1 N → Bool, ∏ i ∈ S, g i (b i) ∂bernoulliSubsetMeasure N p =
      ∏ i ∈ S, ∫ x : Bool, g i x ∂bernoulliMeasure true false p := by
  let g' : Finset.Icc 1 N → Bool → ℝ := fun i x ↦ if i ∈ S then g i x else 1
  have hprod_eq : ∀ b : Finset.Icc 1 N → Bool,
      ∏ i ∈ S, g i (b i) = ∏ i : Finset.Icc 1 N, g' i (b i) := fun b ↦ by
    rw [← Finset.prod_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [g', hi]]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [g', hi]
  simp_rw [hprod_eq]
  have hind := iIndepFun_bernoulliSubsetMeasure N p
  have h_int := hind.integral_fun_prod_comp (f := g')
    (fun i ↦ (measurable_pi_apply i).aemeasurable)
    (fun i ↦ (measurable_of_finite _).aestronglyMeasurable)
  rw [h_int]
  have h_rhs : ∀ i : Finset.Icc 1 N,
      (∫ b, g' i (b i) ∂bernoulliSubsetMeasure N p) =
        if i ∈ S then ∫ x : Bool, g i x ∂bernoulliMeasure true false p else 1 := fun i ↦ by
    rw [← map_eval_bernoulliSubsetMeasure N p i,
      integral_map (measurable_pi_apply i).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]
    by_cases hi : i ∈ S
    · simp [g', hi]
    · simp [g', hi, integral_const, probReal_univ]
  simp_rw [h_rhs]
  rw [← Finset.prod_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [hi]]
  exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]

/-- Expectation of a single centered weight `centeredWeight N p b n` is `0`. -/
@[simp]
theorem integral_centeredWeight (N : ℕ) (p : I) (n : ℕ) :
    ∫ b, centeredWeight N (p : ℝ) b n ∂bernoulliSubsetMeasure N p = 0 := by
  by_cases hn : n ∈ Finset.Icc 1 N
  · have h_eq : (fun b ↦ centeredWeight N (p : ℝ) b n) =
        fun b ↦ ∏ i ∈ ({⟨n, hn⟩} : Finset (Finset.Icc 1 N)),
          ((if b i then (1 : ℝ) else 0) - (p : ℝ)) := by
      ext b; simp [centeredWeight_def, hn]
    simp_rw [h_eq]
    rw [integral_prod_bernoulliSubsetMeasure N p ({⟨n, hn⟩} : Finset (Finset.Icc 1 N))
      (fun _ x ↦ (if x then (1 : ℝ) else 0) - (p : ℝ)), Finset.prod_singleton,
      integral_bernoulliMeasure]
    simp [smul_eq_mul]; ring
  · have h_zero : (fun b ↦ centeredWeight N (p : ℝ) b n) = fun _ ↦ 0 := by
      ext b; simp [centeredWeight_def, hn]
    rw [h_zero, integral_zero]

/-- Expectation of `centeredWeight N p b n ^ 2` for `n ∈ Finset.Icc 1 N` equals `p * (1 - p)`. -/
@[simp]
theorem integral_centeredWeight_sq (N : ℕ) (p : I) {n : ℕ} (hn : n ∈ Finset.Icc 1 N) :
    ∫ b, centeredWeight N (p : ℝ) b n ^ 2 ∂bernoulliSubsetMeasure N p =
      (p : ℝ) * (1 - (p : ℝ)) := by
  have h_eq : (fun b ↦ centeredWeight N (p : ℝ) b n ^ 2) =
      fun b ↦ ∏ i ∈ ({⟨n, hn⟩} : Finset (Finset.Icc 1 N)),
        (((if b i then (1 : ℝ) else 0) - (p : ℝ)) ^ 2) := by
    ext b; simp [centeredWeight_def, hn]
  simp_rw [h_eq]
  rw [integral_prod_bernoulliSubsetMeasure N p ({⟨n, hn⟩} : Finset (Finset.Icc 1 N))
    (fun _ x ↦ ((if x then (1 : ℝ) else 0) - (p : ℝ)) ^ 2), Finset.prod_singleton,
    integral_bernoulliMeasure]
  simp [smul_eq_mul]; ring

/-- Expectation of `centeredWeight N p b n ^ 4` for `n ∈ Finset.Icc 1 N` equals
`p * (1 - p) * ((1 - p)^3 + p^3)`. -/
theorem integral_centeredWeight_pow_four (N : ℕ) (p : I) {n : ℕ} (hn : n ∈ Finset.Icc 1 N) :
    ∫ b, centeredWeight N (p : ℝ) b n ^ 4 ∂bernoulliSubsetMeasure N p =
      (p : ℝ) * (1 - (p : ℝ)) * ((1 - (p : ℝ)) ^ 3 + (p : ℝ) ^ 3) := by
  have h_eq : (fun b ↦ centeredWeight N (p : ℝ) b n ^ 4) =
      fun b ↦ ∏ i ∈ ({⟨n, hn⟩} : Finset (Finset.Icc 1 N)),
        (((if b i then (1 : ℝ) else 0) - (p : ℝ)) ^ 4) := by
    ext b; simp [centeredWeight_def, hn]
  simp_rw [h_eq]
  rw [integral_prod_bernoulliSubsetMeasure N p ({⟨n, hn⟩} : Finset (Finset.Icc 1 N))
    (fun _ x ↦ ((if x then (1 : ℝ) else 0) - (p : ℝ)) ^ 4), Finset.prod_singleton,
    integral_bernoulliMeasure]
  simp [smul_eq_mul]; ring

/-- Upper bound `E[w(n)^4] ≤ p * (1 - p)` for `n ∈ Finset.Icc 1 N`. -/
theorem integral_centeredWeight_pow_four_le (N : ℕ) (p : I) {n : ℕ} (hn : n ∈ Finset.Icc 1 N) :
    ∫ b, centeredWeight N (p : ℝ) b n ^ 4 ∂bernoulliSubsetMeasure N p ≤
      (p : ℝ) * (1 - (p : ℝ)) := by
  rw [integral_centeredWeight_pow_four N p hn]
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have h1 : (1 - (p : ℝ)) ^ 3 + (p : ℝ) ^ 3 ≤ 1 := by nlinarith
  exact mul_le_of_le_one_right (mul_nonneg hp0 (sub_nonneg.mpr hp1)) h1

private lemma card_subsetOfIndicators_eq_sum_ite (N : ℕ) (b : Finset.Icc 1 N → Bool) :
    ((subsetOfIndicators N b).card : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, (if n ∈ subsetOfIndicators N b then (1 : ℝ) else 0) := by
  rw [Finset.sum_ite_mem (Finset.Icc 1 N) (subsetOfIndicators N b),
    Finset.inter_eq_right.mpr (subsetOfIndicators_subset N b)]
  simp

/-- Expectation of `(subsetOfIndicators N b).card` under `bernoulliSubsetMeasure N p` equals
`p * N`. -/
theorem integral_card_subsetOfIndicators (N : ℕ) (p : I) :
    ∫ b, ((subsetOfIndicators N b).card : ℝ) ∂bernoulliSubsetMeasure N p = (p : ℝ) * N := by
  have hcard : ∀ b : Finset.Icc 1 N → Bool,
      ((subsetOfIndicators N b).card : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, (centeredWeight N (p : ℝ) b n + (p : ℝ)) := fun b ↦ by
    rw [card_subsetOfIndicators_eq_sum_ite]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [centeredWeight_apply_of_mem (p : ℝ) b hn]
    ring
  simp_rw [hcard]
  rw [integral_finsetSum _ fun n _ ↦ integrable_bernoulliSubsetMeasure N p _]
  have hsum : ∀ n ∈ Finset.Icc 1 N,
      ∫ b, (centeredWeight N (p : ℝ) b n + (p : ℝ)) ∂bernoulliSubsetMeasure N p = (p : ℝ) := by
    intro n _
    rw [integral_add (integrable_bernoulliSubsetMeasure N p _) (integrable_const _),
      integral_centeredWeight, integral_const, probReal_univ, one_smul, zero_add]
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    mul_comm]

/-- Mean-square deviation of `(subsetOfIndicators N b).card` around `p * N`:
`E[(|A_b| - p * N)^2] = p * (1 - p) * N`. -/
theorem integral_sub_card_subsetOfIndicators_sq (N : ℕ) (p : I) :
    ∫ b, (((subsetOfIndicators N b).card : ℝ) - (p : ℝ) * N) ^ 2
        ∂bernoulliSubsetMeasure N p = (p : ℝ) * (1 - (p : ℝ)) * N := by
  have hdiff : ∀ b : Finset.Icc 1 N → Bool,
      ((subsetOfIndicators N b).card : ℝ) - (p : ℝ) * N =
        ∑ n ∈ Finset.Icc 1 N, centeredWeight N (p : ℝ) b n := fun b ↦ by
    calc ((subsetOfIndicators N b).card : ℝ) - (p : ℝ) * N
        = (∑ n ∈ Finset.Icc 1 N, (if n ∈ subsetOfIndicators N b then (1 : ℝ) else 0)) -
            ∑ _ ∈ Finset.Icc 1 N, (p : ℝ) := by
          rw [card_subsetOfIndicators_eq_sum_ite, Finset.sum_const, Nat.card_Icc,
            Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
      _ = ∑ n ∈ Finset.Icc 1 N, centeredWeight N (p : ℝ) b n := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun n hn ↦ (centeredWeight_apply_of_mem (p : ℝ) b hn).symm
  simp_rw [hdiff, sq, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun _ _ ↦ integrable_bernoulliSubsetMeasure N p _]
  have hrow : ∀ n ∈ Finset.Icc 1 N,
      ∫ b, (∑ m ∈ Finset.Icc 1 N, centeredWeight N (p : ℝ) b n * centeredWeight N (p : ℝ) b m)
          ∂bernoulliSubsetMeasure N p = (p : ℝ) * (1 - (p : ℝ)) := by
    intro n hn
    rw [integral_finsetSum _ fun _ _ ↦ integrable_bernoulliSubsetMeasure N p _,
      Finset.sum_eq_single n]
    · simpa [sq] using integral_centeredWeight_sq N p hn
    · intro m hm hmn
      have hne : (⟨n, hn⟩ : Finset.Icc 1 N) ≠ ⟨m, hm⟩ := fun h ↦ hmn (congrArg Subtype.val h).symm
      have h_eq : (fun b ↦ centeredWeight N (p : ℝ) b n * centeredWeight N (p : ℝ) b m) =
          fun b ↦ ∏ i ∈ ({⟨n, hn⟩, ⟨m, hm⟩} : Finset (Finset.Icc 1 N)),
            ((if b i then (1 : ℝ) else 0) - (p : ℝ)) := by
        ext b
        rw [Finset.prod_pair hne]
        simp [centeredWeight_def, hn, hm]
      simp_rw [h_eq]
      rw [integral_prod_bernoulliSubsetMeasure N p ({⟨n, hn⟩, ⟨m, hm⟩} : Finset (Finset.Icc 1 N))
        (fun _ x ↦ (if x then (1 : ℝ) else 0) - (p : ℝ)), Finset.prod_pair hne]
      have hz : ∫ x : Bool, ((if x then (1 : ℝ) else 0) - (p : ℝ))
          ∂bernoulliMeasure true false p = 0 := by
        rw [integral_bernoulliMeasure]; simp [smul_eq_mul]; ring
      rw [hz, mul_zero]
    · intro hn_not; exact absurd hn hn_not
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    mul_comm]

/-- Mean-square concentration of $\sum_{n=1}^N w(n)^2$ around $p(1 - p)N$:
$\mathbb{E}[(\sum_{n=1}^N w(n)^2 - p(1-p)N)^2] = p(1-p)(1-2p)^2 N$. -/
theorem integral_sum_centeredWeight_sq_sub_sq (N : ℕ) (p : I) :
    ∫ b, ((∑ n ∈ Finset.Icc 1 N, centeredWeight N (p : ℝ) b n ^ 2) -
        (p : ℝ) * (1 - (p : ℝ)) * N) ^ 2 ∂bernoulliSubsetMeasure N p =
      (p : ℝ) * (1 - (p : ℝ)) * (1 - 2 * (p : ℝ)) ^ 2 * N := by
  set v : ℝ := (p : ℝ) * (1 - (p : ℝ))
  have hsplit : ∀ b : Finset.Icc 1 N → Bool,
      (∑ n ∈ Finset.Icc 1 N, centeredWeight N (p : ℝ) b n ^ 2) - v * N =
        ∑ n ∈ Finset.Icc 1 N, (centeredWeight N (p : ℝ) b n ^ 2 - v) := fun b ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_comm]
  simp_rw [hsplit]
  have hsq : ∀ b : Finset.Icc 1 N → Bool,
      (∑ n ∈ Finset.Icc 1 N, (centeredWeight N (p : ℝ) b n ^ 2 - v)) ^ 2 =
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          (centeredWeight N (p : ℝ) b n ^ 2 - v) * (centeredWeight N (p : ℝ) b m ^ 2 - v) :=
    fun b ↦ by rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ Finset.mul_sum _ _ _
  simp_rw [hsq]
  rw [integral_finsetSum _ fun _ _ ↦ integrable_bernoulliSubsetMeasure N p _]
  have hzero : ∫ x : Bool, (((if x then (1 : ℝ) else 0) - (p : ℝ)) ^ 2 - v)
      ∂bernoulliMeasure true false p = 0 := by
    rw [integral_bernoulliMeasure]; simp [v, smul_eq_mul]; ring
  have hrow : ∀ n ∈ Finset.Icc 1 N,
      ∫ b, (∑ m ∈ Finset.Icc 1 N,
          (centeredWeight N (p : ℝ) b n ^ 2 - v) * (centeredWeight N (p : ℝ) b m ^ 2 - v))
          ∂bernoulliSubsetMeasure N p = v * (1 - 2 * (p : ℝ)) ^ 2 := by
    intro n hn
    rw [integral_finsetSum _ fun _ _ ↦ integrable_bernoulliSubsetMeasure N p _,
      Finset.sum_eq_single n]
    · have h_eq : (fun b ↦ (centeredWeight N (p : ℝ) b n ^ 2 - v) *
          (centeredWeight N (p : ℝ) b n ^ 2 - v)) =
          fun b ↦ ∏ i ∈ ({⟨n, hn⟩} : Finset (Finset.Icc 1 N)),
            (((if b i then (1 : ℝ) else 0) - (p : ℝ)) ^ 2 - v) ^ 2 := by
        ext b
        rw [Finset.prod_singleton, centeredWeight_def, dite_eq_left hn]
        ring
      simp_rw [h_eq]
      rw [integral_prod_bernoulliSubsetMeasure N p ({⟨n, hn⟩} : Finset (Finset.Icc 1 N))
        (fun _ x ↦ (((if x then (1 : ℝ) else 0) - (p : ℝ)) ^ 2 - v) ^ 2), Finset.prod_singleton,
        integral_bernoulliMeasure]
      simp [v, smul_eq_mul]; ring
    · intro m hm hmn
      have hne : (⟨n, hn⟩ : Finset.Icc 1 N) ≠ ⟨m, hm⟩ := fun h ↦ hmn (congrArg Subtype.val h).symm
      have h_eq : (fun b ↦ (centeredWeight N (p : ℝ) b n ^ 2 - v) *
          (centeredWeight N (p : ℝ) b m ^ 2 - v)) =
          fun b ↦ ∏ i ∈ ({⟨n, hn⟩, ⟨m, hm⟩} : Finset (Finset.Icc 1 N)),
            (((if b i then (1 : ℝ) else 0) - (p : ℝ)) ^ 2 - v) := by
        ext b
        rw [Finset.prod_pair hne, centeredWeight_def, centeredWeight_def,
          dite_eq_left hn, dite_eq_left hm]
      simp_rw [h_eq]
      rw [integral_prod_bernoulliSubsetMeasure N p ({⟨n, hn⟩, ⟨m, hm⟩} : Finset (Finset.Icc 1 N))
        (fun _ x ↦ ((if x then (1 : ℝ) else 0) - (p : ℝ)) ^ 2 - v), Finset.prod_pair hne,
        hzero, zero_mul]
    · intro hn_not; exact absurd hn hn_not
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  dsimp only [v]; ring

/-- Factorization of the integral of a product of `centeredWeight`s indexed by a list `L : List ℕ`
over distinct indices in `L.toFinset`. -/
theorem integral_list_prod_centeredWeight_eq_prod {N : ℕ} (p : I) (L : List ℕ)
    (hL : ∀ n ∈ L, n ∈ Finset.Icc 1 N) :
    ∫ b, (L.map (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p =
      ∏ n ∈ L.toFinset,
        (∫ x : Bool, (((if x then (1 : ℝ) else 0) - (p : ℝ)) ^ (L.count n))
          ∂bernoulliMeasure true false p) := by
  classical
  let S : Finset (Finset.Icc 1 N) :=
    L.toFinset.attach.image fun n ↦ ⟨n.1, hL n.1 (List.mem_toFinset.mp n.2)⟩
  have hprod_eq : ∀ b : Finset.Icc 1 N → Bool,
      (L.map (centeredWeight N (p : ℝ) b)).prod =
        ∏ i ∈ S, ((if b i then (1 : ℝ) else 0) - (p : ℝ)) ^ (L.count i.1) := by
    intro b
    have hL_prod : (L.map (centeredWeight N (p : ℝ) b)).prod =
        ∏ n ∈ L.toFinset, (centeredWeight N (p : ℝ) b n) ^ (L.count n) := by
      clear hL S
      induction L with
      | nil => simp
      | cons a L ih =>
        rw [List.map_cons, List.prod_cons, ih, List.toFinset_cons]
        by_cases ha : a ∈ L.toFinset
        · rw [Finset.insert_eq_of_mem ha, ← Finset.mul_prod_erase _ _ ha,
            ← Finset.mul_prod_erase L.toFinset _ ha]
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, pow_succ', mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          have hxa : (a == x) = false := beq_false_of_ne (Finset.ne_of_mem_erase hx).symm
          simp [hxa]
        · rw [Finset.prod_insert ha]
          have hc0 : L.count a = 0 := List.count_eq_zero.mpr (by simpa using ha)
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, hc0, zero_add, pow_one]
          congr 1
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          have hxa : (a == x) = false := beq_false_of_ne fun h ↦ ha (h ▸ hx)
          simp [hxa]
    rw [hL_prod]
    refine Finset.prod_bij (fun n hn ↦ ⟨n, hL n (List.mem_toFinset.mp hn)⟩)
      (fun n hn ↦ Finset.mem_image.mpr ⟨⟨n, hn⟩, Finset.mem_attach _ _, rfl⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun i hi ↦ by
        rcases Finset.mem_image.mp hi with ⟨⟨n, hn⟩, _, rfl⟩
        exact ⟨n, hn, rfl⟩)
      (fun n hn ↦ by
        have hn_icc := hL n (List.mem_toFinset.mp hn)
        rw [centeredWeight_def, dite_eq_left hn_icc])
  simp_rw [hprod_eq]
  rw [integral_prod_bernoulliSubsetMeasure N p S
    (fun i x ↦ ((if x then (1 : ℝ) else 0) - (p : ℝ)) ^ (L.count i.1))]
  refine Finset.prod_bij (fun i _ ↦ i.1)
    (fun i hi ↦ by
      rcases Finset.mem_image.mp hi with ⟨⟨n, hn⟩, _, rfl⟩
      exact hn)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun n hn ↦ ⟨⟨n, hL n (List.mem_toFinset.mp hn)⟩,
      Finset.mem_image.mpr ⟨⟨n, hn⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Vanishing criterion: if some index `n ∈ L` appears with multiplicity `1` in `L`
(with `L` supported in `Finset.Icc 1 N`), then the expectation of the product of `centeredWeight`s
over `L` is `0`. -/
theorem integral_list_prod_centeredWeight_eq_zero_of_count_eq_one {N : ℕ} (p : I) {L : List ℕ}
    (hL : ∀ n ∈ L, n ∈ Finset.Icc 1 N) {n₀ : ℕ} (hn₀ : L.count n₀ = 1) :
    ∫ b, (L.map (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p = 0 := by
  rw [integral_list_prod_centeredWeight_eq_prod p L hL]
  have hmem : n₀ ∈ L.toFinset := List.mem_toFinset.mpr (List.count_pos_iff.mp (by omega))
  refine Finset.prod_eq_zero hmem ?_
  rw [hn₀]
  simp only [pow_one, integral_bernoulliMeasure, smul_eq_mul, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Nonnegativity and `(p * (1 - p)) ^ card` upper bound when every element in `L` appears at least
twice: `|∫ b, ∏_{n ∈ L} w(n)| ≤ (p * (1 - p)) ^ L.toFinset.card`. -/
theorem abs_integral_list_prod_centeredWeight_le {N : ℕ} (p : I) {L : List ℕ}
    (hL : ∀ n ∈ L, n ∈ Finset.Icc 1 N) (hcount : ∀ n ∈ L, 2 ≤ L.count n) :
    |∫ b, (L.map (centeredWeight N (p : ℝ) b)).prod ∂bernoulliSubsetMeasure N p| ≤
      ((p : ℝ) * (1 - (p : ℝ))) ^ L.toFinset.card := by
  rw [integral_list_prod_centeredWeight_eq_prod p L hL, Finset.abs_prod]
  have hle : ∀ n ∈ L.toFinset,
      |∫ x : Bool, (((if x then (1 : ℝ) else 0) - (p : ℝ)) ^ (L.count n))
          ∂bernoulliMeasure true false p| ≤ (p : ℝ) * (1 - (p : ℝ)) := by
    intro n hn
    have hmem : n ∈ L := List.mem_toFinset.mp hn
    have hc2 : 2 ≤ L.count n := hcount n hmem
    rw [integral_bernoulliMeasure]
    simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul]
    have hp0 : (0 : ℝ) ≤ p := p.2.1
    have hp1 : (p : ℝ) ≤ 1 := p.2.2
    have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp1
    have h_abs_sub : |(0 : ℝ) - (p : ℝ)| ≤ 1 := by
      rw [zero_sub, abs_neg, abs_of_nonneg hp0]
      exact hp1
    have hpow1 : |(1 - (p : ℝ)) ^ L.count n| ≤ (1 - (p : ℝ)) ^ 2 := by
      rw [abs_of_nonneg (pow_nonneg h1p0 _)]
      exact pow_le_pow_of_le_one h1p0 (by linarith) hc2
    have hpow2 : |((0 : ℝ) - (p : ℝ)) ^ L.count n| ≤ (p : ℝ) ^ 2 := by
      rw [abs_pow]
      exact (pow_le_pow_of_le_one (abs_nonneg _) h_abs_sub hc2).trans_eq (by
        rw [zero_sub, abs_neg, abs_of_nonneg hp0])
    calc |(p : ℝ) * (1 - (p : ℝ)) ^ L.count n + (1 - (p : ℝ)) * ((0 : ℝ) - (p : ℝ)) ^ L.count n|
        ≤ |(p : ℝ) * (1 - (p : ℝ)) ^ L.count n| +
            |(1 - (p : ℝ)) * ((0 : ℝ) - (p : ℝ)) ^ L.count n| := abs_add_le _ _
      _ = (p : ℝ) * |(1 - (p : ℝ)) ^ L.count n| +
            (1 - (p : ℝ)) * |((0 : ℝ) - (p : ℝ)) ^ L.count n| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg h1p0]
      _ ≤ (p : ℝ) * (1 - (p : ℝ)) ^ 2 + (1 - (p : ℝ)) * (p : ℝ) ^ 2 := by gcongr
      _ = (p : ℝ) * (1 - (p : ℝ)) := by ring
  calc ∏ n ∈ L.toFinset,
        |∫ x : Bool, (((if x then (1 : ℝ) else 0) - (p : ℝ)) ^ (L.count n))
            ∂bernoulliMeasure true false p|
      ≤ ∏ _ ∈ L.toFinset, ((p : ℝ) * (1 - (p : ℝ))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hle
    _ = ((p : ℝ) * (1 - (p : ℝ))) ^ L.toFinset.card := Finset.prod_const _

end BernoulliSubsets

end Papers.arxiv_2605_21737

end
