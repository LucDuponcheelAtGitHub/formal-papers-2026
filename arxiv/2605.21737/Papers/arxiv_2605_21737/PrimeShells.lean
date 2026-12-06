module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Wenqiang Xu, "Escaping Chaos in Random
   Multiplicative Functions", arXiv:2605.21737, https://arxiv.org/abs/2605.21737. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2605_21737.Defs

import PaperLib.Analysis.Fourier.CompactAbelianProjection.FourierProjection
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Group.Circle
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Prime Shells, Prime-Coordinate Filtration, and Four-Tuple Orthogonality

This module establishes the prime-shell decomposition, prime-coordinate filtration, and exact
four-tuple $L^2$ / $L^4$ Parseval identities for weighted Steinhaus sums in the formalization of
Max Wenqiang Xu's *Escaping Chaos in Random Multiplicative Functions* (`arXiv:2605.21737`):

## Main declarations

- `Papers.arxiv_2605_21737.primeShell`, `Papers.arxiv_2605_21737.biUnion_primeShell`,
  `Papers.arxiv_2605_21737.primeShell_disjoint`
- `Papers.arxiv_2605_21737.primeCoordSigma`, `Papers.arxiv_2605_21737.primeCoordFiltration`,
  `Papers.arxiv_2605_21737.indep_eval_primeCoordSigma`,
  `Papers.arxiv_2605_21737.steinhausChar_factor_primeShell`
- `Papers.arxiv_2605_21737.crossCorrelationSum`, `Papers.arxiv_2605_21737.sameShellLindSum`,
  `Papers.arxiv_2605_21737.shellSqDiagSum`
- `Papers.arxiv_2605_21737.integral_sq_sum_norm_sq_primeShell_sub`,
  `Papers.arxiv_2605_21737.sum_integral_norm_pow_four_primeShell`,
  `Papers.arxiv_2605_21737.integral_norm_sq_sum_sq_primeShell`

## Source correspondence

Corresponds to Section 2 (Proof of Theorem 2: largest prime factor $P(m)$ shell filtration and
four-tuple correlation sums `\label{eqn: cross}` and `\label{eqn: Lind}`, `main.tex:254-261`) of
`arXiv:2605.21737`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set SteinhausMultiplicative
open scoped Topology

namespace Papers.arxiv_2605_21737

/-! ### 1. Prime Shells and the Prime-Coordinate Filtration -/

/-- Prime shell $S(N, j) = \{2 \le n \le N : P^+(n) = p_j\}$ using `Nat.maxPrimeFac`. -/
def primeShell (N j : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun n ↦ n.maxPrimeFac = nthPrime j)

/-- Definitional unfolding of `primeShell`. -/
theorem primeShell_def (N j : ℕ) :
    primeShell N j = (Finset.Icc 2 N).filter (fun n ↦ n.maxPrimeFac = nthPrime j) := by
  rfl

@[simp, grind =]
theorem mem_primeShell {N j n : ℕ} :
    n ∈ primeShell N j ↔ 2 ≤ n ∧ n ≤ N ∧ n.maxPrimeFac = nthPrime j := by
  simp [primeShell_def, Finset.mem_Icc, and_assoc]

/-- Every prime shell `primeShell N j` is contained in `Finset.Icc 2 N`. -/
theorem primeShell_subset_Icc (N j : ℕ) : primeShell N j ⊆ Finset.Icc 2 N :=
  Finset.filter_subset _ _

/-- Distinct prime indices determine pairwise disjoint shells `primeShell N i` and
`primeShell N j`. -/
theorem primeShell_disjoint {N : ℕ} :
    Pairwise (fun i j ↦ Disjoint (primeShell N i) (primeShell N j)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro n hi hj
  rw [mem_primeShell] at hi hj
  exact hij (nthPrime_strictMono.injective (hi.2.2.symm.trans hj.2.2))

/-- The prime shells `primeShell N j` for `j < Nat.primeCounting N` partition `Finset.Icc 2 N`. -/
theorem biUnion_primeShell (N : ℕ) :
    (Finset.range (Nat.primeCounting N)).biUnion (primeShell N) = Finset.Icc 2 N := by
  ext n
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨j, _, hn⟩
    rw [mem_primeShell] at hn
    exact Finset.mem_Icc.mpr ⟨hn.1, hn.2.1⟩
  · intro hn
    obtain ⟨h2, hN⟩ := Finset.mem_Icc.mp hn
    obtain ⟨j, hj⟩ := exists_nthPrime_eq_of_prime (Nat.prime_maxPrimeFac_of_one_lt h2)
    refine ⟨j, Finset.mem_range.mpr ?_, mem_primeShell.mpr ⟨h2, hN, hj.symm⟩⟩
    exact nthPrime_le_iff_lt_primeCounting.mp (hj ▸ Nat.maxPrimeFac_le.trans hN)

/-- Every prime index `k` in the factorization support of `n ∈ primeShell N j` satisfies `k ≤ j`.
-/
theorem primeExpFinsupp_support_le_of_mem_primeShell {N j n k : ℕ} (hn : n ∈ primeShell N j)
    (hk : k ∈ (primeExpFinsupp n).support) : k ≤ j := by
  rw [mem_primeShell] at hn
  rw [Finsupp.mem_support_iff, primeExpFinsupp_apply, Int.natCast_ne_zero] at hk
  have hdvd : nthPrime k ∣ n :=
    Nat.dvd_of_mem_primeFactors (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hk)
  have hle : nthPrime k ≤ nthPrime j := by
    rw [← hn.2.2]
    exact Nat.le_maxPrimeFac (by omega) (prime_nthPrime k) hdvd
  exact nthPrime_strictMono.le_iff_le.mp hle

/-- If `n ∈ primeShell N j`, then `j` belongs to `(primeExpFinsupp n).support`. -/
theorem mem_support_primeExpFinsupp_of_mem_primeShell {N j n : ℕ} (hn : n ∈ primeShell N j) :
    j ∈ (primeExpFinsupp n).support := by
  rw [mem_primeShell] at hn
  rw [Finsupp.mem_support_iff, primeExpFinsupp_apply, Int.natCast_ne_zero]
  have hdvd : nthPrime j ∣ n := hn.2.2 ▸ Nat.maxPrimeFac_dvd
  exact ((prime_nthPrime j).factorization_pos_of_dvd (by omega) hdvd).ne'

/-- $\sigma$-algebra on `ℕ → Circle` generated by the first `j` prime coordinates `{i | i < j}`.
-/
@[implicit_reducible]
def primeCoordSigma (j : ℕ) : MeasurableSpace (ℕ → Circle) :=
  TauCeti.Probability.blockSigma (fun i (z : ℕ → Circle) ↦ z i) {i : ℕ | i < j}

/-- At index `0`, `primeCoordSigma 0` is the trivial $\sigma$-algebra `⊥`. -/
theorem primeCoordSigma_zero : primeCoordSigma 0 = ⊥ := by
  simp [primeCoordSigma, TauCeti.Probability.blockSigma_empty]

/-- Monotonicity of `primeCoordSigma` with respect to the prime index `j`. -/
theorem primeCoordSigma_mono : Monotone primeCoordSigma := fun _ _ hij ↦
  TauCeti.Probability.blockSigma_mono fun _ hi ↦ lt_of_lt_of_le hi hij

/-- Each `primeCoordSigma j` is a sub-$\sigma$-algebra of the product Borel $\sigma$-algebra on
`ℕ → Circle`. -/
theorem primeCoordSigma_le (j : ℕ) :
    primeCoordSigma j ≤ (inferInstance : MeasurableSpace (ℕ → Circle)) :=
  TauCeti.Probability.blockSigma_le
    (Z := fun i (z : ℕ → Circle) ↦ z i) {i : ℕ | i < j} fun i _ ↦ measurable_pi_apply i

/-- Prime-coordinate filtration on `ℕ → Circle`. -/
def primeCoordFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Circle)) where
  seq := primeCoordSigma
  mono' := primeCoordSigma_mono
  le' := primeCoordSigma_le

/-- Evaluation of `primeCoordFiltration` at index `j`. -/
theorem primeCoordFiltration_apply (j : ℕ) : primeCoordFiltration j = primeCoordSigma j := by
  rfl

/-- Independence of the `j`-th coordinate projection from `primeCoordSigma j` under
`TauCeti.haarProb (ℕ → Circle)`. -/
theorem indep_eval_primeCoordSigma (j : ℕ) :
    Indep (MeasurableSpace.comap (fun z : ℕ → Circle ↦ z j) inferInstance)
      (primeCoordSigma j) (TauCeti.haarProb (ℕ → Circle)) := by
  have hind := @TauCeti.Probability.indep_blockSigma_of_disjoint
    (ℕ → Circle) ℕ (fun _ ↦ Circle) (fun _ ↦ inferInstance) inferInstance
    (TauCeti.haarProb (ℕ → Circle)) (fun i (z : ℕ → Circle) ↦ z i)
    iIndepFun_eval_haarProb (fun i ↦ measurable_pi_apply i)
    ({j} : Set ℕ) {i : ℕ | i < j} (Set.disjoint_singleton_left.mpr (lt_irrefl j))
  have hsig : TauCeti.Probability.blockSigma (fun i (z : ℕ → Circle) ↦ z i) {j} =
      MeasurableSpace.comap (fun z : ℕ → Circle ↦ z j) inferInstance := by
    simp [TauCeti.Probability.blockSigma_def]
  rwa [hsig] at hind

private lemma steinhausChar_eq_prod_primeExpFinsupp (n : ℕ) (z : ℕ → Circle) :
    (steinhausChar n z : ℂ) =
      ∏ k ∈ (primeExpFinsupp n).support, (z k : ℂ) ^ (primeExpFinsupp n k).natAbs := by
  rw [steinhausChar_apply, Finsupp.prod]
  let f : Circle →* ℂ :=
    { toFun := Subtype.val
      map_one' := Circle.coe_one
      map_mul' := Circle.coe_mul }
  change f (∏ k ∈ (primeExpFinsupp n).support, z k ^ primeExpFinsupp n k) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hnn : 0 ≤ primeExpFinsupp n k := primeExpFinsupp_nonneg n k
  rw [← Int.natAbs_of_nonneg hnn, zpow_natCast, map_pow]
  rfl

/-- For `n ∈ primeShell N j`, `steinhausChar n` is strongly measurable with respect to
`primeCoordSigma (j + 1)`. -/
theorem stronglyMeasurable_steinhausChar_of_mem_primeShell {N j n : ℕ}
    (hn : n ∈ primeShell N j) :
    StronglyMeasurable[primeCoordSigma (j + 1)] (fun z : ℕ → Circle ↦ (steinhausChar n z : ℂ)) := by
  have h_eq : (fun z : ℕ → Circle ↦ (steinhausChar n z : ℂ)) =
      fun z ↦ ∏ k ∈ (primeExpFinsupp n).support, (z k : ℂ) ^ (primeExpFinsupp n k).natAbs := by
    ext z; exact steinhausChar_eq_prod_primeExpFinsupp n z
  rw [h_eq]
  refine Finset.stronglyMeasurable_fun_prod _ fun k hk ↦ ?_
  have hk_lt : k < j + 1 := Nat.lt_succ_of_le (primeExpFinsupp_support_le_of_mem_primeShell hn hk)
  have hk_meas : Measurable[primeCoordSigma (j + 1)] (fun z : ℕ → Circle ↦ z k) :=
    TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun i (z : ℕ → Circle) ↦ z i) hk_lt
  exact ((Circle.measurable_coe.pow_const _).comp hk_meas).stronglyMeasurable

/-- Factorization of `steinhausChar n` on `primeShell N j` into a `primeCoordSigma j`-measurable
prefix times a positive power `(z j : ℂ) ^ a` (`a ≥ 1`). -/
theorem steinhausChar_factor_primeShell {N j n : ℕ} (hn : n ∈ primeShell N j) :
    ∃ (rest : (ℕ → Circle) → ℂ) (a : ℕ),
      1 ≤ a ∧
      StronglyMeasurable[primeCoordSigma j] rest ∧
      (∀ z : ℕ → Circle, (steinhausChar n z : ℂ) = rest z * (z j : ℂ) ^ a) := by
  classical
  let s := (primeExpFinsupp n).support
  have hj_mem : j ∈ s := mem_support_primeExpFinsupp_of_mem_primeShell hn
  let a : ℕ := (primeExpFinsupp n j).natAbs
  have ha_pos : 1 ≤ a := by
    have hne : primeExpFinsupp n j ≠ 0 := Finsupp.mem_support_iff.mp hj_mem
    exact Int.natAbs_pos.mpr hne
  let rest : (ℕ → Circle) → ℂ := fun z ↦
    ∏ k ∈ s.erase j, (z k : ℂ) ^ (primeExpFinsupp n k).natAbs
  have hrest_sm : StronglyMeasurable[primeCoordSigma j] rest := by
    refine Finset.stronglyMeasurable_fun_prod _ fun k hk ↦ ?_
    have hk_ne : k ≠ j := Finset.ne_of_mem_erase hk
    have hk_le : k ≤ j :=
      primeExpFinsupp_support_le_of_mem_primeShell hn (Finset.mem_of_mem_erase hk)
    have hk_lt : k < j := lt_of_le_of_ne hk_le hk_ne
    have hk_meas : Measurable[primeCoordSigma j] (fun z : ℕ → Circle ↦ z k) :=
      TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun i (z : ℕ → Circle) ↦ z i) hk_lt
    exact ((Circle.measurable_coe.pow_const _).comp hk_meas).stronglyMeasurable
  refine ⟨rest, a, ha_pos, hrest_sm, fun z ↦ ?_⟩
  rw [steinhausChar_eq_prod_primeExpFinsupp, ← Finset.mul_prod_erase s _ hj_mem, mul_comm]

/-! ### 2. Exact Four-Tuple Orthogonality Identities -/

/-- Cross-shell four-tuple multiplicative correlation sum over `[1, N]^4` with `a₁ * a₂ = b₁ * b₂`,
`b₁ ≠ a₁`, `b₂ ≠ a₂`, `b₁.maxPrimeFac = a₁.maxPrimeFac`, and
`b₂.maxPrimeFac = a₂.maxPrimeFac`. -/
def crossCorrelationSum (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ a₁ ∈ Finset.Icc 1 N, ∑ a₂ ∈ Finset.Icc 1 N, ∑ b₁ ∈ Finset.Icc 1 N, ∑ b₂ ∈ Finset.Icc 1 N,
    if a₁ * a₂ = b₁ * b₂ ∧ b₁ ≠ a₁ ∧ b₂ ≠ a₂ ∧
        b₁.maxPrimeFac = a₁.maxPrimeFac ∧ b₂.maxPrimeFac = a₂.maxPrimeFac
      then w a₁ * w a₂ * w b₁ * w b₂ else 0

/-- Definitional unfolding of `crossCorrelationSum`. -/
theorem crossCorrelationSum_def (N : ℕ) (w : ℕ → ℝ) :
    crossCorrelationSum N w =
      ∑ a₁ ∈ Finset.Icc 1 N, ∑ a₂ ∈ Finset.Icc 1 N,
        ∑ b₁ ∈ Finset.Icc 1 N, ∑ b₂ ∈ Finset.Icc 1 N,
          if a₁ * a₂ = b₁ * b₂ ∧ b₁ ≠ a₁ ∧ b₂ ≠ a₂ ∧
              b₁.maxPrimeFac = a₁.maxPrimeFac ∧ b₂.maxPrimeFac = a₂.maxPrimeFac
            then w a₁ * w a₂ * w b₁ * w b₂ else 0 := by
  rfl

/-- Same-shell four-tuple multiplicative correlation sum over `[1, N]^4` where all four entries
share the same greatest prime factor. -/
def sameShellLindSum (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ a₁ ∈ Finset.Icc 1 N, ∑ a₂ ∈ Finset.Icc 1 N, ∑ b₁ ∈ Finset.Icc 1 N, ∑ b₂ ∈ Finset.Icc 1 N,
    if a₁ * a₂ = b₁ * b₂ ∧ b₁ ≠ a₁ ∧ b₂ ≠ a₂ ∧
        b₁.maxPrimeFac = a₁.maxPrimeFac ∧
        a₁.maxPrimeFac = b₂.maxPrimeFac ∧
        b₂.maxPrimeFac = a₂.maxPrimeFac
      then w a₁ * w a₂ * w b₁ * w b₂ else 0

/-- Definitional unfolding of `sameShellLindSum`. -/
theorem sameShellLindSum_def (N : ℕ) (w : ℕ → ℝ) :
    sameShellLindSum N w =
      ∑ a₁ ∈ Finset.Icc 1 N, ∑ a₂ ∈ Finset.Icc 1 N,
        ∑ b₁ ∈ Finset.Icc 1 N, ∑ b₂ ∈ Finset.Icc 1 N,
          if a₁ * a₂ = b₁ * b₂ ∧ b₁ ≠ a₁ ∧ b₂ ≠ a₂ ∧
              b₁.maxPrimeFac = a₁.maxPrimeFac ∧
              a₁.maxPrimeFac = b₂.maxPrimeFac ∧
              b₂.maxPrimeFac = a₂.maxPrimeFac
            then w a₁ * w a₂ * w b₁ * w b₂ else 0 := by
  rfl

/-- Sum of squared shell $L^2$ weights $\sum_{j < \pi(N)} (\sum_{n \in S(N, j)} w(n)^2)^2$. -/
def shellSqDiagSum (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (Nat.primeCounting N), (∑ n ∈ primeShell N j, w n ^ 2) ^ 2

/-- Definitional unfolding of `shellSqDiagSum`. -/
theorem shellSqDiagSum_def (N : ℕ) (w : ℕ → ℝ) :
    shellSqDiagSum N w =
      ∑ j ∈ Finset.range (Nat.primeCounting N), (∑ n ∈ primeShell N j, w n ^ 2) ^ 2 := by
  rfl

private lemma integrable_four_steinhausChar (w : ℕ → ℝ) (a₁ a₂ b₁ b₂ : ℕ) :
    Integrable (fun z : ℕ → Circle ↦
      ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) *
        (((steinhausChar a₁ z : ℂ) * (steinhausChar a₂ z : ℂ)) *
          (star (steinhausChar b₁ z : ℂ) * star (steinhausChar b₂ z : ℂ))))
      (TauCeti.haarProb (ℕ → Circle)) :=
  Continuous.integrable_of_hasCompactSupport
    (continuous_const.mul (((continuous_subtype_val.comp (map_continuous _)).mul
      (continuous_subtype_val.comp (map_continuous _))).mul
      ((continuous_star.comp (continuous_subtype_val.comp (map_continuous _))).mul
        (continuous_star.comp (continuous_subtype_val.comp (map_continuous _))))))
    (HasCompactSupport.of_compactSpace _)

private lemma integral_steinhausChar_four_eq_ite {a₁ a₂ b₁ b₂ : ℕ}
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) :
    ∫ z : ℕ → Circle,
        ((steinhausChar a₁ z : ℂ) * (steinhausChar a₂ z : ℂ)) *
          (star (steinhausChar b₁ z : ℂ) * star (steinhausChar b₂ z : ℂ))
        ∂TauCeti.haarProb (ℕ → Circle) =
      if a₁ * a₂ = b₁ * b₂ then (1 : ℂ) else 0 := by
  classical
  have h1 : ∀ z : ℕ → Circle,
      ((steinhausChar a₁ z : ℂ) * (steinhausChar a₂ z : ℂ)) *
          (star (steinhausChar b₁ z : ℂ) * star (steinhausChar b₂ z : ℂ)) =
        star (steinhausChar (b₁ * b₂) z : ℂ) * (steinhausChar (a₁ * a₂) z : ℂ) := fun z ↦ by
    rw [steinhausChar_mul (Nat.pos_iff_ne_zero.mp ha₁) (Nat.pos_iff_ne_zero.mp ha₂),
      steinhausChar_mul (Nat.pos_iff_ne_zero.mp hb₁) (Nat.pos_iff_ne_zero.mp hb₂),
      PontryaginDual.mul_apply, PontryaginDual.mul_apply, Circle.coe_mul, Circle.coe_mul,
      star_mul]
    ring
  simp_rw [h1, PontryaginDual.integral_conj_mul_eq_ite]
  have heq : (steinhausChar (b₁ * b₂) = steinhausChar (a₁ * a₂)) ↔ a₁ * a₂ = b₁ * b₂ := by
    rw [steinhausChar_eq_iff (Nat.mul_pos hb₁ hb₂) (Nat.mul_pos ha₁ ha₂), eq_comm]
  simp [heq]

private lemma two_le_of_maxPrimeFac_eq_of_ne {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hne : x ≠ y) (hmp : x.maxPrimeFac = y.maxPrimeFac) : 2 ≤ x ∧ 2 ≤ y := by
  have hx1 : 1 < x := by
    by_contra! hle
    have hx_eq : x = 1 := by omega
    have hy_not : ¬ 1 < y.maxPrimeFac := by
      rw [← hmp, hx_eq, Nat.maxPrimeFac_one]
      omega
    rw [Nat.one_lt_maxPrimeFac_iff] at hy_not
    exact hne (by omega)
  have hy1 : 1 < y := by
    rwa [← Nat.one_lt_maxPrimeFac_iff, ← hmp, Nat.one_lt_maxPrimeFac_iff]
  exact ⟨hx1, hy1⟩

private lemma sum_Icc_two_eq_sum_Icc_one_four (N : ℕ) (P : ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ a₁ a₂ b₁ b₂, Decidable (P a₁ a₂ b₁ b₂)]
    (hP : ∀ a₁ a₂ b₁ b₂, 1 ≤ a₁ → 1 ≤ a₂ → 1 ≤ b₁ → 1 ≤ b₂ →
      P a₁ a₂ b₁ b₂ → 2 ≤ a₁ ∧ 2 ≤ a₂ ∧ 2 ≤ b₁ ∧ 2 ≤ b₂)
    (f : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ a₁ ∈ Finset.Icc 2 N, ∑ a₂ ∈ Finset.Icc 2 N, ∑ b₁ ∈ Finset.Icc 2 N, ∑ b₂ ∈ Finset.Icc 2 N,
      if P a₁ a₂ b₁ b₂ then f a₁ a₂ b₁ b₂ else 0) =
      ∑ a₁ ∈ Finset.Icc 1 N, ∑ a₂ ∈ Finset.Icc 1 N, ∑ b₁ ∈ Finset.Icc 1 N, ∑ b₂ ∈ Finset.Icc 1 N,
        if P a₁ a₂ b₁ b₂ then f a₁ a₂ b₁ b₂ else 0 := by
  let S₁ := Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N))
  let S₂ := Finset.Icc 2 N ×ˢ (Finset.Icc 2 N ×ˢ (Finset.Icc 2 N ×ˢ Finset.Icc 2 N))
  have hsub : S₂ ⊆ S₁ := by
    have hs : Finset.Icc 2 N ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_left (by omega)
    exact Finset.product_subset_product hs
      (Finset.product_subset_product hs (Finset.product_subset_product hs hs))
  have hprod_eq (T : Finset ℕ) :
      (∑ q ∈ T ×ˢ (T ×ˢ (T ×ˢ T)), if P q.1 q.2.1 q.2.2.1 q.2.2.2 then
        f q.1 q.2.1 q.2.2.1 q.2.2.2 else 0) =
        ∑ a₁ ∈ T, ∑ a₂ ∈ T, ∑ b₁ ∈ T, ∑ b₂ ∈ T, if P a₁ a₂ b₁ b₂ then f a₁ a₂ b₁ b₂ else 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [Finset.sum_product]
  rw [← hprod_eq (Finset.Icc 2 N), ← hprod_eq (Finset.Icc 1 N)]
  refine Finset.sum_subset hsub fun q hq1 hq2 ↦ ?_
  simp only [Finset.mem_product, Finset.mem_Icc] at hq1 hq2
  rw [ite_eq_right]
  intro hp
  have h2 := hP q.1 q.2.1 q.2.2.1 q.2.2.2 hq1.1.1 hq1.2.1.1 hq1.2.2.1.1 hq1.2.2.2.1 hp
  exact False.elim (hq2 ⟨⟨h2.1, hq1.1.2⟩, ⟨h2.2.1, hq1.2.1.2⟩,
    ⟨h2.2.2.1, hq1.2.2.1.2⟩, ⟨h2.2.2.2, hq1.2.2.2.2⟩⟩)

/-- Exact $L^2$ identity for the quadratic variation fluctuation of the prime-shell decomposition:
$$\int_{\mathbb{T}^{\mathbb{N}}}
  \Bigl(\sum_{j < \pi(N)} \Bigl\|\sum_{n \in S(N, j)} w(n) \chi_n(z)\Bigr\|^2 -
    \sum_{n=2}^N w(n)^2\Bigr)^2\,d\mu(z) = \mathrm{crossCorrelationSum}(N, w).$$ -/
theorem integral_sq_sum_norm_sq_primeShell_sub (N : ℕ) (w : ℕ → ℝ) :
    ∫ z : ℕ → Circle,
        ((∑ j ∈ Finset.range (Nat.primeCounting N),
            ‖∑ n ∈ primeShell N j, (w n : ℂ) * (steinhausChar n z : ℂ)‖ ^ 2) -
          ∑ n ∈ Finset.Icc 2 N, w n ^ 2) ^ 2
        ∂TauCeti.haarProb (ℕ → Circle) =
      crossCorrelationSum N w := by
  classical
  let μ := TauCeti.haarProb (ℕ → Circle)
  let r := Nat.primeCounting N
  let D : (ℕ → Circle) → ℂ := fun z ↦
    ∑ j ∈ Finset.range r, ∑ a₁ ∈ primeShell N j, ∑ b₁ ∈ (primeShell N j).erase a₁,
      ((w a₁ * w b₁ : ℝ) : ℂ) * ((steinhausChar a₁ z : ℂ) * star (steinhausChar b₁ z : ℂ))
  have hD_eq : ∀ z : ℕ → Circle,
      (((∑ j ∈ Finset.range r,
          ‖∑ n ∈ primeShell N j, (w n : ℂ) * (steinhausChar n z : ℂ)‖ ^ 2) -
        ∑ n ∈ Finset.Icc 2 N, w n ^ 2 : ℝ) : ℂ) = D z := fun z ↦ by
    have hdiag : ∑ n ∈ Finset.Icc 2 N, w n ^ 2 =
        ∑ j ∈ Finset.range r, ∑ n ∈ primeShell N j, w n ^ 2 := by
      rw [← biUnion_primeShell N, Finset.sum_biUnion fun i _ j _ hij ↦ primeShell_disjoint hij]
    rw [hdiag]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    set S := ∑ n ∈ primeShell N j, (w n : ℂ) * (steinhausChar n z : ℂ)
    have hS_sq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * star S := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj S, Complex.star_def]
    have hS_pow : (‖S‖ : ℂ) ^ 2 = S * star S := by
      simpa only [Complex.ofReal_pow] using hS_sq
    rw [hS_pow]
    dsimp only [S]
    rw [Finset.sum_mul, star_sum]
    have hexp :
        (∑ a₁ ∈ primeShell N j, ((w a₁ : ℂ) * (steinhausChar a₁ z : ℂ)) *
          ∑ b₁ ∈ primeShell N j, star ((w b₁ : ℂ) * (steinhausChar b₁ z : ℂ))) =
          ∑ a₁ ∈ primeShell N j, ∑ b₁ ∈ primeShell N j,
            ((w a₁ * w b₁ : ℝ) : ℂ) *
              ((steinhausChar a₁ z : ℂ) * star (steinhausChar b₁ z : ℂ)) := by
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    rw [hexp]
    have hsplit : ∀ a₁ ∈ primeShell N j,
        (∑ b₁ ∈ primeShell N j,
          ((w a₁ * w b₁ : ℝ) : ℂ) *
            ((steinhausChar a₁ z : ℂ) * star (steinhausChar b₁ z : ℂ))) =
          ((w a₁ : ℂ) ^ 2) +
            ∑ b₁ ∈ (primeShell N j).erase a₁,
              ((w a₁ * w b₁ : ℝ) : ℂ) *
                ((steinhausChar a₁ z : ℂ) * star (steinhausChar b₁ z : ℂ)) := fun a₁ ha₁ ↦ by
      rw [← Finset.add_sum_erase _ _ ha₁]
      congr 1
      have hunit : (steinhausChar a₁ z : ℂ) * star (steinhausChar a₁ z : ℂ) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
        norm_num
      rw [hunit, mul_one]
      push_cast; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, add_sub_cancel_left]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hnorm_sq : ∀ z : ℕ → Circle,
      ((((∑ j ∈ Finset.range r,
          ‖∑ n ∈ primeShell N j, (w n : ℂ) * (steinhausChar n z : ℂ)‖ ^ 2) -
        ∑ n ∈ Finset.Icc 2 N, w n ^ 2) ^ 2 : ℝ) : ℂ) =
        D z * star (D z) := fun z ↦ by
    have hreal : ((∑ j ∈ Finset.range r,
          ‖∑ n ∈ primeShell N j, (w n : ℂ) * (steinhausChar n z : ℂ)‖ ^ 2) -
        ∑ n ∈ Finset.Icc 2 N, w n ^ 2) ^ 2 = ‖D z‖ ^ 2 := by
      rw [← hD_eq z, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hreal, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj (D z), Complex.star_def]
  have hexp_DD : ∀ z : ℕ → Circle,
      D z * star (D z) =
        ∑ j₁ ∈ Finset.range r, ∑ a₁ ∈ primeShell N j₁, ∑ b₁ ∈ (primeShell N j₁).erase a₁,
          ∑ j₂ ∈ Finset.range r, ∑ b₂ ∈ primeShell N j₂, ∑ a₂ ∈ (primeShell N j₂).erase b₂,
            ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) *
              (((steinhausChar a₁ z : ℂ) * (steinhausChar a₂ z : ℂ)) *
                (star (steinhausChar b₁ z : ℂ) * star (steinhausChar b₂ z : ℂ))) := fun z ↦ by
    dsimp only [D]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [star_mul, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  have hcongr :
      (∫ z : ℕ → Circle,
        ((((∑ j ∈ Finset.range r,
          ‖∑ n ∈ primeShell N j, (w n : ℂ) * (steinhausChar n z : ℂ)‖ ^ 2) -
            ∑ n ∈ Finset.Icc 2 N, w n ^ 2) ^ 2 : ℝ) : ℂ) ∂μ) =
        ∫ z : ℕ → Circle,
          (∑ j₁ ∈ Finset.range r, ∑ a₁ ∈ primeShell N j₁, ∑ b₁ ∈ (primeShell N j₁).erase a₁,
            ∑ j₂ ∈ Finset.range r, ∑ b₂ ∈ primeShell N j₂, ∑ a₂ ∈ (primeShell N j₂).erase b₂,
              ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) *
                (((steinhausChar a₁ z : ℂ) * (steinhausChar a₂ z : ℂ)) *
                  (star (steinhausChar b₁ z : ℂ) * star (steinhausChar b₂ z : ℂ)))) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun z ↦ (hnorm_sq z).trans (hexp_DD z))
  rw [hcongr]
  have hint := integrable_four_steinhausChar w
  rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
    integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
    integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hint _ _ _ _]
  have hstep1 : ∀ j₁ a₁ b₁ j₂ b₂ a₂,
      a₁ ∈ primeShell N j₁ → b₁ ∈ (primeShell N j₁).erase a₁ →
      b₂ ∈ primeShell N j₂ → a₂ ∈ (primeShell N j₂).erase b₂ →
      (∫ z : ℕ → Circle, ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) *
        (((steinhausChar a₁ z : ℂ) * (steinhausChar a₂ z : ℂ)) *
          (star (steinhausChar b₁ z : ℂ) * star (steinhausChar b₂ z : ℂ))) ∂μ) =
        if a₁ * a₂ = b₁ * b₂ then ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) else 0 := by
    intro j₁ a₁ b₁ j₂ b₂ a₂ ha₁ hb₁ hb₂ ha₂
    rw [MeasureTheory.integral_const_mul, integral_steinhausChar_four_eq_ite
      (by have := (mem_primeShell.mp ha₁).1; omega)
      (by have := (mem_primeShell.mp (Finset.mem_of_mem_erase ha₂)).1; omega)
      (by have := (mem_primeShell.mp (Finset.mem_of_mem_erase hb₁)).1; omega)
      (by have := (mem_primeShell.mp hb₂).1; omega)]
    split_ifs <;> simp
  have hint_expand :
      (∑ j₁ ∈ Finset.range r, ∫ z : ℕ → Circle,
          (∑ a₁ ∈ primeShell N j₁, ∑ b₁ ∈ (primeShell N j₁).erase a₁,
            ∑ j₂ ∈ Finset.range r, ∑ b₂ ∈ primeShell N j₂, ∑ a₂ ∈ (primeShell N j₂).erase b₂,
              ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) *
                (((steinhausChar a₁ z : ℂ) * (steinhausChar a₂ z : ℂ)) *
                  (star (steinhausChar b₁ z : ℂ) * star (steinhausChar b₂ z : ℂ)))) ∂μ) =
        ∑ j₁ ∈ Finset.range r, ∑ a₁ ∈ primeShell N j₁, ∑ b₁ ∈ (primeShell N j₁).erase a₁,
          ∑ j₂ ∈ Finset.range r, ∑ b₂ ∈ primeShell N j₂, ∑ a₂ ∈ (primeShell N j₂).erase b₂,
            if a₁ * a₂ = b₁ * b₂ then ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
      integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
      integrable_finsetSum _ fun _ _ ↦ hint _ _ _ _]
    refine Finset.sum_congr rfl fun a₁ ha₁ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
      integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hint _ _ _ _]
    refine Finset.sum_congr rfl fun b₁ hb₁ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
      integrable_finsetSum _ fun _ _ ↦ hint _ _ _ _]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hint _ _ _ _]
    refine Finset.sum_congr rfl fun b₂ hb₂ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ hint _ _ _ _]
    exact Finset.sum_congr rfl fun a₂ ha₂ ↦ hstep1 j₁ a₁ b₁ j₂ b₂ a₂ ha₁ hb₁ hb₂ ha₂
  rw [hint_expand]
  have hcollapse_right : ∀ a₁ b₁ : ℕ,
      (∑ j₂ ∈ Finset.range r, ∑ b₂ ∈ primeShell N j₂, ∑ a₂ ∈ (primeShell N j₂).erase b₂,
        if a₁ * a₂ = b₁ * b₂ then ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) else 0) =
        ∑ a₂ ∈ Finset.Icc 2 N, ∑ b₂ ∈ Finset.Icc 2 N,
          if a₁ * a₂ = b₁ * b₂ ∧ b₂ ≠ a₂ ∧ b₂.maxPrimeFac = a₂.maxPrimeFac
            then ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) else 0 := fun a₁ b₁ ↦ by
    have hshell : ∀ j₂ ∈ Finset.range r,
        (∑ b₂ ∈ primeShell N j₂, ∑ a₂ ∈ (primeShell N j₂).erase b₂,
          if a₁ * a₂ = b₁ * b₂ then ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) else 0) =
          ∑ b₂ ∈ primeShell N j₂, ∑ a₂ ∈ Finset.Icc 2 N,
            if a₁ * a₂ = b₁ * b₂ ∧ b₂ ≠ a₂ ∧ b₂.maxPrimeFac = a₂.maxPrimeFac
              then ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) else 0 := fun j₂ _ ↦ by
      refine Finset.sum_congr rfl fun b₂ hb₂ ↦ ?_
      have hb₂_sh := mem_primeShell.mp hb₂
      have hsub : (primeShell N j₂).erase b₂ ⊆ Finset.Icc 2 N :=
        (Finset.erase_subset _ _).trans (primeShell_subset_Icc N j₂)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun a₂ ha₂ ↦ ?_
        have ha₂_ne := Finset.ne_of_mem_erase ha₂
        have ha₂_sh := mem_primeShell.mp (Finset.mem_of_mem_erase ha₂)
        have hcond : (a₁ * a₂ = b₁ * b₂ ∧ b₂ ≠ a₂ ∧ b₂.maxPrimeFac = a₂.maxPrimeFac) ↔
            a₁ * a₂ = b₁ * b₂ :=
          ⟨fun h ↦ h.1, fun h ↦ ⟨h, ha₂_ne.symm, hb₂_sh.2.2.trans ha₂_sh.2.2.symm⟩⟩
        simp [hcond]
      · intro a₂ ha₂ ha₂_not
        have hfalse : ¬ (a₁ * a₂ = b₁ * b₂ ∧ b₂ ≠ a₂ ∧ b₂.maxPrimeFac = a₂.maxPrimeFac) := by
          rintro ⟨_, hne, hmp⟩
          apply ha₂_not
          refine Finset.mem_erase.mpr ⟨hne.symm, mem_primeShell.mpr ⟨?_, ?_, ?_⟩⟩
          · exact (Finset.mem_Icc.mp ha₂).1
          · exact (Finset.mem_Icc.mp ha₂).2
          · exact hmp.symm.trans hb₂_sh.2.2
        exact ite_eq_right hfalse
    rw [Finset.sum_congr rfl hshell,
      ← Finset.sum_biUnion (fun i _ j _ hij ↦ primeShell_disjoint hij), biUnion_primeShell]
    exact Finset.sum_comm
  simp_rw [hcollapse_right]
  have hcollapse_left :
      (∑ j₁ ∈ Finset.range r, ∑ a₁ ∈ primeShell N j₁, ∑ b₁ ∈ (primeShell N j₁).erase a₁,
        ∑ a₂ ∈ Finset.Icc 2 N, ∑ b₂ ∈ Finset.Icc 2 N,
          if a₁ * a₂ = b₁ * b₂ ∧ b₂ ≠ a₂ ∧ b₂.maxPrimeFac = a₂.maxPrimeFac
            then ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) else 0) =
        ∑ a₁ ∈ Finset.Icc 2 N, ∑ a₂ ∈ Finset.Icc 2 N,
          ∑ b₁ ∈ Finset.Icc 2 N, ∑ b₂ ∈ Finset.Icc 2 N,
            if a₁ * a₂ = b₁ * b₂ ∧ b₁ ≠ a₁ ∧ b₂ ≠ a₂ ∧
                b₁.maxPrimeFac = a₁.maxPrimeFac ∧ b₂.maxPrimeFac = a₂.maxPrimeFac
              then ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) else 0 := by
    have hshell : ∀ j₁ ∈ Finset.range r,
        (∑ a₁ ∈ primeShell N j₁, ∑ b₁ ∈ (primeShell N j₁).erase a₁,
          ∑ a₂ ∈ Finset.Icc 2 N, ∑ b₂ ∈ Finset.Icc 2 N,
            if a₁ * a₂ = b₁ * b₂ ∧ b₂ ≠ a₂ ∧ b₂.maxPrimeFac = a₂.maxPrimeFac
              then ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) else 0) =
          ∑ a₁ ∈ primeShell N j₁, ∑ a₂ ∈ Finset.Icc 2 N,
            ∑ b₁ ∈ Finset.Icc 2 N, ∑ b₂ ∈ Finset.Icc 2 N,
              if a₁ * a₂ = b₁ * b₂ ∧ b₁ ≠ a₁ ∧ b₂ ≠ a₂ ∧
                  b₁.maxPrimeFac = a₁.maxPrimeFac ∧ b₂.maxPrimeFac = a₂.maxPrimeFac
                then ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) else 0 := fun j₁ _ ↦ by
      refine Finset.sum_congr rfl fun a₁ ha₁ ↦ ?_
      have ha₁_sh := mem_primeShell.mp ha₁
      have hswap :
          (∑ a₂ ∈ Finset.Icc 2 N, ∑ b₁ ∈ Finset.Icc 2 N, ∑ b₂ ∈ Finset.Icc 2 N,
            if a₁ * a₂ = b₁ * b₂ ∧ b₁ ≠ a₁ ∧ b₂ ≠ a₂ ∧
                b₁.maxPrimeFac = a₁.maxPrimeFac ∧ b₂.maxPrimeFac = a₂.maxPrimeFac
              then ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) else 0) =
            ∑ b₁ ∈ Finset.Icc 2 N, ∑ a₂ ∈ Finset.Icc 2 N, ∑ b₂ ∈ Finset.Icc 2 N,
              if a₁ * a₂ = b₁ * b₂ ∧ b₁ ≠ a₁ ∧ b₂ ≠ a₂ ∧
                  b₁.maxPrimeFac = a₁.maxPrimeFac ∧ b₂.maxPrimeFac = a₂.maxPrimeFac
                then ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) else 0 := Finset.sum_comm
      have hsub : (primeShell N j₁).erase a₁ ⊆ Finset.Icc 2 N :=
        (Finset.erase_subset _ _).trans (primeShell_subset_Icc N j₁)
      rw [hswap, ← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun b₁ hb₁ ↦ Finset.sum_congr rfl fun a₂ _ ↦
          Finset.sum_congr rfl fun b₂ _ ↦ ?_
        have hb₁_ne := Finset.ne_of_mem_erase hb₁
        have hb₁_sh := mem_primeShell.mp (Finset.mem_of_mem_erase hb₁)
        by_cases h1 : a₁ * a₂ = b₁ * b₂ <;> by_cases h2 : b₂ ≠ a₂ <;>
          by_cases h3 : b₂.maxPrimeFac = a₂.maxPrimeFac <;>
          simp [h1, h2, h3, hb₁_ne, hb₁_sh.2.2, ha₁_sh.2.2]
      · intro b₁ hb₁ hb₁_not
        refine Finset.sum_eq_zero fun a₂ _ ↦ Finset.sum_eq_zero fun b₂ _ ↦ ?_
        have hfalse : ¬ (a₁ * a₂ = b₁ * b₂ ∧ b₁ ≠ a₁ ∧ b₂ ≠ a₂ ∧
            b₁.maxPrimeFac = a₁.maxPrimeFac ∧ b₂.maxPrimeFac = a₂.maxPrimeFac) := by
          rintro ⟨_, hne1, _, hmp1, _⟩
          apply hb₁_not
          refine Finset.mem_erase.mpr ⟨hne1, mem_primeShell.mpr ⟨?_, ?_, ?_⟩⟩
          · exact (Finset.mem_Icc.mp hb₁).1
          · exact (Finset.mem_Icc.mp hb₁).2
          · exact hmp1.trans ha₁_sh.2.2
        exact ite_eq_right hfalse
    rw [Finset.sum_congr rfl hshell,
      ← Finset.sum_biUnion (fun i _ j _ hij ↦ primeShell_disjoint hij), biUnion_primeShell]
  rw [hcollapse_left, crossCorrelationSum]
  push_cast
  simp_rw [apply_ite Complex.ofReal, Complex.ofReal_zero]
  exact (sum_Icc_two_eq_sum_Icc_one_four N
    (fun a₁ a₂ b₁ b₂ ↦ a₁ * a₂ = b₁ * b₂ ∧ b₁ ≠ a₁ ∧ b₂ ≠ a₂ ∧
      b₁.maxPrimeFac = a₁.maxPrimeFac ∧ b₂.maxPrimeFac = a₂.maxPrimeFac)
    (fun a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ h ↦ by
      have h1 := two_le_of_maxPrimeFac_eq_of_ne hb₁ ha₁ h.2.1 h.2.2.2.1
      have h2 := two_le_of_maxPrimeFac_eq_of_ne hb₂ ha₂ h.2.2.1 h.2.2.2.2
      exact ⟨h1.2, h2.2, h1.1, h2.1⟩)
    (fun a₁ a₂ b₁ b₂ ↦ ((w a₁ : ℂ) * w a₂ * w b₁ * w b₂))).trans (by
      refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦
        Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
      split_ifs <;> simp [mul_assoc])

private lemma prod_four_sums {ι : Type*} (s t : Finset ι) (f : ι → ℂ) :
    ((∑ a ∈ s, f a) * (∑ b ∈ s, f b)) * star ((∑ c ∈ t, f c) * (∑ d ∈ t, f d)) =
      ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ t, ∑ d ∈ t, (f a * f b) * (star (f c) * star (f d)) := by
  have h1 : (∑ a ∈ s, f a) * (∑ b ∈ s, f b) = ∑ a ∈ s, ∑ b ∈ s, f a * f b := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
  have h2 : star ((∑ c ∈ t, f c) * (∑ d ∈ t, f d)) =
      ∑ c ∈ t, ∑ d ∈ t, star (f c) * star (f d) := by
    rw [star_mul, star_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.mul_sum _ _ _
  rw [h1, h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.mul_sum _ _ _

/-- Exact identity for the sum of fourth moments of the prime-shell blocks:
$$\sum_{j < \pi(N)} \int_{\mathbb{T}^{\mathbb{N}}}
    \Bigl\|\sum_{n \in S(N, j)} w(n) \chi_n(z)\Bigr\|^4\,d\mu(z) =
  \mathrm{shellSqDiagSum}(N, w) + \mathrm{sameShellLindSum}(N, w).$$ -/
theorem sum_integral_norm_pow_four_primeShell (N : ℕ) (w : ℕ → ℝ) :
    (∑ j ∈ Finset.range (Nat.primeCounting N),
        ∫ z : ℕ → Circle, ‖∑ n ∈ primeShell N j, (w n : ℂ) * (steinhausChar n z : ℂ)‖ ^ 4
          ∂TauCeti.haarProb (ℕ → Circle)) =
      shellSqDiagSum N w + sameShellLindSum N w := by
  classical
  let μ := TauCeti.haarProb (ℕ → Circle)
  let r := Nat.primeCounting N
  apply Complex.ofReal_injective
  push_cast
  have h_lhs :
      (∑ j ∈ Finset.range r, ((∫ z : ℕ → Circle,
          ‖∑ n ∈ primeShell N j, (w n : ℂ) * (steinhausChar n z : ℂ)‖ ^ 4 ∂μ : ℝ) : ℂ)) =
        ∑ j ∈ Finset.range r, ∑ a₁ ∈ primeShell N j, ∑ a₂ ∈ primeShell N j,
          ∑ b₁ ∈ primeShell N j, ∑ b₂ ∈ primeShell N j,
            if a₁ * a₂ = b₁ * b₂ then ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_complex_ofReal]
    have hexp : ∀ z : ℕ → Circle,
        ((‖∑ n ∈ primeShell N j, (w n : ℂ) * (steinhausChar n z : ℂ)‖ ^ 4 : ℝ) : ℂ) =
          ∑ a₁ ∈ primeShell N j, ∑ a₂ ∈ primeShell N j,
            ∑ b₁ ∈ primeShell N j, ∑ b₂ ∈ primeShell N j,
              ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) *
                (((steinhausChar a₁ z : ℂ) * (steinhausChar a₂ z : ℂ)) *
                  (star (steinhausChar b₁ z : ℂ) * star (steinhausChar b₂ z : ℂ))) := fun z ↦ by
      set S := ∑ n ∈ primeShell N j, (w n : ℂ) * (steinhausChar n z : ℂ)
      have h4 : ((‖S‖ ^ 4 : ℝ) : ℂ) = (S * S) * star (S * S) := by
        have h1 : (‖S‖ ^ 4 : ℝ) = ‖S * S‖ ^ 2 := by rw [norm_mul]; ring
        have h2 : ((‖S * S‖ ^ 2 : ℝ) : ℂ) = (S * S) * star (S * S) := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj (S * S), Complex.star_def]
        exact congrArg Complex.ofReal h1 |>.trans h2
      rw [h4]
      dsimp only [S]
      rw [prod_four_sums]
      refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦
        Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
      rw [star_mul, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
      push_cast; ring
    have hcongr_j :
        (∫ z : ℕ → Circle,
          ((‖∑ n ∈ primeShell N j, (w n : ℂ) * (steinhausChar n z : ℂ)‖ ^ 4 : ℝ) : ℂ) ∂μ) =
          ∫ z : ℕ → Circle,
            (∑ a₁ ∈ primeShell N j, ∑ a₂ ∈ primeShell N j,
              ∑ b₁ ∈ primeShell N j, ∑ b₂ ∈ primeShell N j,
                ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) *
                  (((steinhausChar a₁ z : ℂ) * (steinhausChar a₂ z : ℂ)) *
                    (star (steinhausChar b₁ z : ℂ) * star (steinhausChar b₂ z : ℂ)))) ∂μ :=
      integral_congr_ae (Eventually.of_forall hexp)
    rw [hcongr_j]
    have hint := integrable_four_steinhausChar w
    rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
      integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hint _ _ _ _]
    refine Finset.sum_congr rfl fun a₁ ha₁ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
      integrable_finsetSum _ fun _ _ ↦ hint _ _ _ _]
    refine Finset.sum_congr rfl fun a₂ ha₂ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hint _ _ _ _]
    refine Finset.sum_congr rfl fun b₁ hb₁ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ hint _ _ _ _]
    refine Finset.sum_congr rfl fun b₂ hb₂ ↦ ?_
    rw [MeasureTheory.integral_const_mul, integral_steinhausChar_four_eq_ite
      (by have := (mem_primeShell.mp ha₁).1; omega)
      (by have := (mem_primeShell.mp ha₂).1; omega)
      (by have := (mem_primeShell.mp hb₁).1; omega)
      (by have := (mem_primeShell.mp hb₂).1; omega)]
    split_ifs <;> simp
  have h_lhs' :
      (∑ i ∈ Finset.range (Nat.primeCounting N),
        ((∫ z : ℕ → Circle,
          ‖∑ n ∈ primeShell N i, (w n : ℂ) * (steinhausChar n z : ℂ)‖ ^ 4 ∂μ : ℝ) : ℂ)) =
        ∑ j ∈ Finset.range r, ∑ a₁ ∈ primeShell N j, ∑ a₂ ∈ primeShell N j,
          ∑ b₁ ∈ primeShell N j, ∑ b₂ ∈ primeShell N j,
            if a₁ * a₂ = b₁ * b₂ then ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) else 0 := h_lhs
  change (∑ i ∈ Finset.range (Nat.primeCounting N),
    ((∫ z : ℕ → Circle,
      ‖∑ n ∈ primeShell N i, (w n : ℂ) * (steinhausChar n z : ℂ)‖ ^ 4 ∂μ : ℝ) : ℂ)) = _
  rw [h_lhs']
  have hsplit_shell : ∀ j ∈ Finset.range r,
      (∑ a₁ ∈ primeShell N j, ∑ a₂ ∈ primeShell N j,
        ∑ b₁ ∈ primeShell N j, ∑ b₂ ∈ primeShell N j,
          if a₁ * a₂ = b₁ * b₂ then ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) else 0) =
        (((∑ n ∈ primeShell N j, w n ^ 2) ^ 2 : ℝ) : ℂ) +
          ∑ a₁ ∈ primeShell N j, ∑ a₂ ∈ primeShell N j,
            ∑ b₁ ∈ (primeShell N j).erase a₁, ∑ b₂ ∈ (primeShell N j).erase a₂,
              if a₁ * a₂ = b₁ * b₂ then ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) else 0 := by
    intro j _
    have hdiag_j :
        (((∑ n ∈ primeShell N j, w n ^ 2) ^ 2 : ℝ) : ℂ) =
          ∑ a₁ ∈ primeShell N j, ∑ a₂ ∈ primeShell N j, ((w a₁ ^ 2 * w a₂ ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hdiag_j, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a₁ ha₁ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a₂ ha₂ ↦ ?_
    have ha₁_pos : 1 ≤ a₁ := by have := (mem_primeShell.mp ha₁).1; omega
    have ha₂_pos : 1 ≤ a₂ := by have := (mem_primeShell.mp ha₂).1; omega
    rw [← Finset.add_sum_erase _ _ ha₁]
    congr 1
    · rw [Finset.sum_eq_single a₂]
      · simp; ring
      · intro b₂ _ hb₂_ne
        have hne : a₁ * a₂ ≠ a₁ * b₂ := fun h ↦ hb₂_ne (Nat.eq_of_mul_eq_mul_left ha₁_pos h).symm
        simp [hne]
      · intro h; exact absurd ha₂ h
    · refine Finset.sum_congr rfl fun b₁ hb₁ ↦ ?_
      have hb₁_ne := Finset.ne_of_mem_erase hb₁
      rw [← Finset.add_sum_erase _ _ ha₂]
      have hzero :
          (if a₁ * a₂ = b₁ * a₂ then ((w a₁ * w a₂ * w b₁ * w a₂ : ℝ) : ℂ) else 0) = 0 := by
        have hne : a₁ * a₂ ≠ b₁ * a₂ := fun h ↦ hb₁_ne (Nat.eq_of_mul_eq_mul_right ha₂_pos h).symm
        simp [hne]
      rw [hzero, zero_add]
  rw [Finset.sum_congr rfl hsplit_shell, Finset.sum_add_distrib]
  congr 1
  · simp [shellSqDiagSum, r]
  · have hcollapse :
        (∑ j ∈ Finset.range r, ∑ a₁ ∈ primeShell N j, ∑ a₂ ∈ primeShell N j,
          ∑ b₁ ∈ (primeShell N j).erase a₁, ∑ b₂ ∈ (primeShell N j).erase a₂,
            if a₁ * a₂ = b₁ * b₂ then ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) else 0) =
          ∑ a₁ ∈ Finset.Icc 2 N, ∑ a₂ ∈ Finset.Icc 2 N,
            ∑ b₁ ∈ Finset.Icc 2 N, ∑ b₂ ∈ Finset.Icc 2 N,
              if a₁ * a₂ = b₁ * b₂ ∧ b₁ ≠ a₁ ∧ b₂ ≠ a₂ ∧
                  b₁.maxPrimeFac = a₁.maxPrimeFac ∧
                  a₁.maxPrimeFac = b₂.maxPrimeFac ∧
                  b₂.maxPrimeFac = a₂.maxPrimeFac
                then ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) else 0 := by
      have hshell : ∀ j ∈ Finset.range r,
          (∑ a₁ ∈ primeShell N j, ∑ a₂ ∈ primeShell N j,
            ∑ b₁ ∈ (primeShell N j).erase a₁, ∑ b₂ ∈ (primeShell N j).erase a₂,
              if a₁ * a₂ = b₁ * b₂ then ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) else 0) =
            ∑ a₁ ∈ primeShell N j, ∑ a₂ ∈ Finset.Icc 2 N,
              ∑ b₁ ∈ Finset.Icc 2 N, ∑ b₂ ∈ Finset.Icc 2 N,
                if a₁ * a₂ = b₁ * b₂ ∧ b₁ ≠ a₁ ∧ b₂ ≠ a₂ ∧
                    b₁.maxPrimeFac = a₁.maxPrimeFac ∧
                    a₁.maxPrimeFac = b₂.maxPrimeFac ∧
                    b₂.maxPrimeFac = a₂.maxPrimeFac
                  then ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) else 0 := fun j _ ↦ by
        refine Finset.sum_congr rfl fun a₁ ha₁ ↦ ?_
        have ha₁_sh := mem_primeShell.mp ha₁
        rw [← Finset.sum_subset (primeShell_subset_Icc N j)]
        · refine Finset.sum_congr rfl fun a₂ ha₂ ↦ ?_
          have ha₂_sh := mem_primeShell.mp ha₂
          have hsub1 : (primeShell N j).erase a₁ ⊆ Finset.Icc 2 N :=
            (Finset.erase_subset _ _).trans (primeShell_subset_Icc N j)
          rw [← Finset.sum_subset hsub1]
          · refine Finset.sum_congr rfl fun b₁ hb₁ ↦ ?_
            have hb₁_ne := Finset.ne_of_mem_erase hb₁
            have hb₁_sh := mem_primeShell.mp (Finset.mem_of_mem_erase hb₁)
            have hsub2 : (primeShell N j).erase a₂ ⊆ Finset.Icc 2 N :=
              (Finset.erase_subset _ _).trans (primeShell_subset_Icc N j)
            rw [← Finset.sum_subset hsub2]
            · refine Finset.sum_congr rfl fun b₂ hb₂ ↦ ?_
              have hb₂_ne := Finset.ne_of_mem_erase hb₂
              have hb₂_sh := mem_primeShell.mp (Finset.mem_of_mem_erase hb₂)
              simp [hb₁_ne, hb₂_ne, ha₁_sh.2.2, ha₂_sh.2.2, hb₁_sh.2.2, hb₂_sh.2.2]
            · intro b₂ hb₂ hb₂_not
              have hfalse : ¬ (a₁ * a₂ = b₁ * b₂ ∧ b₁ ≠ a₁ ∧ b₂ ≠ a₂ ∧
                  b₁.maxPrimeFac = a₁.maxPrimeFac ∧
                  a₁.maxPrimeFac = b₂.maxPrimeFac ∧
                  b₂.maxPrimeFac = a₂.maxPrimeFac) := by
                rintro ⟨_, _, hne2, _, hmp2, _⟩
                apply hb₂_not
                refine Finset.mem_erase.mpr ⟨hne2, mem_primeShell.mpr ⟨?_, ?_, ?_⟩⟩
                · exact (Finset.mem_Icc.mp hb₂).1
                · exact (Finset.mem_Icc.mp hb₂).2
                · exact hmp2.symm.trans ha₁_sh.2.2
              exact ite_eq_right hfalse
          · intro b₁ hb₁ hb₁_not
            refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
            have hfalse : ¬ (a₁ * a₂ = b₁ * b₂ ∧ b₁ ≠ a₁ ∧ b₂ ≠ a₂ ∧
                b₁.maxPrimeFac = a₁.maxPrimeFac ∧
                a₁.maxPrimeFac = b₂.maxPrimeFac ∧
                b₂.maxPrimeFac = a₂.maxPrimeFac) := by
              rintro ⟨_, hne1, _, hmp1, _, _⟩
              apply hb₁_not
              refine Finset.mem_erase.mpr ⟨hne1, mem_primeShell.mpr ⟨?_, ?_, ?_⟩⟩
              · exact (Finset.mem_Icc.mp hb₁).1
              · exact (Finset.mem_Icc.mp hb₁).2
              · exact hmp1.trans ha₁_sh.2.2
            exact ite_eq_right hfalse
        · intro a₂ ha₂ ha₂_not
          refine Finset.sum_eq_zero fun b₁ _ ↦ Finset.sum_eq_zero fun b₂ _ ↦ ?_
          have hfalse : ¬ (a₁ * a₂ = b₁ * b₂ ∧ b₁ ≠ a₁ ∧ b₂ ≠ a₂ ∧
              b₁.maxPrimeFac = a₁.maxPrimeFac ∧
              a₁.maxPrimeFac = b₂.maxPrimeFac ∧
              b₂.maxPrimeFac = a₂.maxPrimeFac) := by
            rintro ⟨_, _, _, _, hmp1, hmp2⟩
            apply ha₂_not
            refine mem_primeShell.mpr ⟨(Finset.mem_Icc.mp ha₂).1, (Finset.mem_Icc.mp ha₂).2, ?_⟩
            exact hmp2.symm.trans (hmp1.symm.trans ha₁_sh.2.2)
          exact ite_eq_right hfalse
      rw [Finset.sum_congr rfl hshell,
        ← Finset.sum_biUnion (fun i _ j _ hij ↦ primeShell_disjoint hij), biUnion_primeShell]
    rw [hcollapse, sameShellLindSum]
    push_cast
    simp_rw [apply_ite Complex.ofReal, Complex.ofReal_zero]
    exact (sum_Icc_two_eq_sum_Icc_one_four N
      (fun a₁ a₂ b₁ b₂ ↦ a₁ * a₂ = b₁ * b₂ ∧ b₁ ≠ a₁ ∧ b₂ ≠ a₂ ∧
        b₁.maxPrimeFac = a₁.maxPrimeFac ∧
        a₁.maxPrimeFac = b₂.maxPrimeFac ∧
        b₂.maxPrimeFac = a₂.maxPrimeFac)
      (fun a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ h ↦ by
        have h1 := two_le_of_maxPrimeFac_eq_of_ne hb₁ ha₁ h.2.1 h.2.2.2.1
        have h2 := two_le_of_maxPrimeFac_eq_of_ne hb₂ ha₂ h.2.2.1 h.2.2.2.2.2
        exact ⟨h1.2, h2.2, h1.1, h2.1⟩)
      (fun a₁ a₂ b₁ b₂ ↦ ((w a₁ : ℂ) * w a₂ * w b₁ * w b₂))).trans (by
        refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦
          Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
        split_ifs <;> simp [mul_assoc])

/-- Exact $L^2$ orthogonality of squared prime-shell blocks:
$$\int_{\mathbb{T}^{\mathbb{N}}}
    \Bigl\|\sum_{j < \pi(N)} \Bigl(\sum_{n \in S(N, j)} w(n) \chi_n(z)\Bigr)^2\Bigr\|^2\,d\mu(z) =
  \mathrm{shellSqDiagSum}(N, w) + \mathrm{sameShellLindSum}(N, w).$$ -/
theorem integral_norm_sq_sum_sq_primeShell (N : ℕ) (w : ℕ → ℝ) :
    (∫ z : ℕ → Circle,
        ‖∑ j ∈ Finset.range (Nat.primeCounting N),
            (∑ n ∈ primeShell N j, (w n : ℂ) * (steinhausChar n z : ℂ)) ^ 2‖ ^ 2
          ∂TauCeti.haarProb (ℕ → Circle)) =
      shellSqDiagSum N w + sameShellLindSum N w := by
  classical
  let μ := TauCeti.haarProb (ℕ → Circle)
  let r := Nat.primeCounting N
  let B : ℕ → (ℕ → Circle) → ℂ := fun j z ↦
    ∑ n ∈ primeShell N j, (w n : ℂ) * (steinhausChar n z : ℂ)
  have horth : ∀ j₁ ∈ Finset.range r, ∀ j₂ ∈ Finset.range r, j₁ ≠ j₂ →
      ∫ z : ℕ → Circle, (B j₁ z ^ 2) * star (B j₂ z ^ 2) ∂μ = 0 := by
    intro j₁ _ j₂ _ hne
    have hexp : ∀ z : ℕ → Circle, (B j₁ z ^ 2) * star (B j₂ z ^ 2) =
        ∑ a₁ ∈ primeShell N j₁, ∑ a₂ ∈ primeShell N j₁,
          ∑ b₁ ∈ primeShell N j₂, ∑ b₂ ∈ primeShell N j₂,
            ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) *
              (((steinhausChar a₁ z : ℂ) * (steinhausChar a₂ z : ℂ)) *
                (star (steinhausChar b₁ z : ℂ) * star (steinhausChar b₂ z : ℂ))) := fun z ↦ by
      dsimp only [B]
      rw [sq, sq, prod_four_sums]
      refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦
        Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
      rw [star_mul, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
      push_cast; ring
    have hcongr_orth :
        (∫ z : ℕ → Circle, (B j₁ z ^ 2) * star (B j₂ z ^ 2) ∂μ) =
          ∫ z : ℕ → Circle,
            (∑ a₁ ∈ primeShell N j₁, ∑ a₂ ∈ primeShell N j₁,
              ∑ b₁ ∈ primeShell N j₂, ∑ b₂ ∈ primeShell N j₂,
                ((w a₁ * w a₂ * w b₁ * w b₂ : ℝ) : ℂ) *
                  (((steinhausChar a₁ z : ℂ) * (steinhausChar a₂ z : ℂ)) *
                    (star (steinhausChar b₁ z : ℂ) * star (steinhausChar b₂ z : ℂ)))) ∂μ :=
      integral_congr_ae (Eventually.of_forall hexp)
    rw [hcongr_orth]
    have hint := integrable_four_steinhausChar w
    rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
      integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hint _ _ _ _]
    refine Finset.sum_eq_zero fun a₁ ha₁ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
      integrable_finsetSum _ fun _ _ ↦ hint _ _ _ _]
    refine Finset.sum_eq_zero fun a₂ ha₂ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hint _ _ _ _]
    refine Finset.sum_eq_zero fun b₁ hb₁ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ hint _ _ _ _]
    refine Finset.sum_eq_zero fun b₂ hb₂ ↦ ?_
    have ha₁_sh := mem_primeShell.mp ha₁
    have ha₂_sh := mem_primeShell.mp ha₂
    have hb₁_sh := mem_primeShell.mp hb₁
    have hb₂_sh := mem_primeShell.mp hb₂
    have hmul_ne : a₁ * a₂ ≠ b₁ * b₂ := by
      intro heq
      have hmp : (a₁ * a₂).maxPrimeFac = (b₁ * b₂).maxPrimeFac :=
        congrArg Nat.maxPrimeFac heq
      rw [Nat.maxPrimeFac_mul (by omega) (by omega),
        Nat.maxPrimeFac_mul (by omega) (by omega), ha₁_sh.2.2, ha₂_sh.2.2,
        hb₁_sh.2.2, hb₂_sh.2.2, max_self, max_self] at hmp
      exact hne (nthPrime_strictMono.injective hmp)
    rw [MeasureTheory.integral_const_mul, integral_steinhausChar_four_eq_ite
      (by omega) (by omega) (by omega) (by omega)]
    simp [hmul_ne]
  have hnorm_eq :
      ((∫ z : ℕ → Circle, ‖∑ j ∈ Finset.range r, B j z ^ 2‖ ^ 2 ∂μ : ℝ) : ℂ) =
        ∑ j ∈ Finset.range r, ((∫ z : ℕ → Circle, ‖B j z‖ ^ 4 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    have h_lhs_exp : ∀ z : ℕ → Circle,
        ((‖∑ j ∈ Finset.range r, B j z ^ 2‖ ^ 2 : ℝ) : ℂ) =
          ∑ j₁ ∈ Finset.range r, ∑ j₂ ∈ Finset.range r, B j₁ z ^ 2 * star (B j₂ z ^ 2) :=
      fun z ↦ by
        set S := ∑ j ∈ Finset.range r, B j z ^ 2
        have hS_sq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * star S := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj S, Complex.star_def]
        rw [hS_sq]
        dsimp only [S]
        rw [Finset.sum_mul, star_sum]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.mul_sum]
    have hcongr_lhs :
        (∫ z : ℕ → Circle, ((‖∑ j ∈ Finset.range r, B j z ^ 2‖ ^ 2 : ℝ) : ℂ) ∂μ) =
          ∫ z : ℕ → Circle,
            (∑ j₁ ∈ Finset.range r, ∑ j₂ ∈ Finset.range r, B j₁ z ^ 2 * star (B j₂ z ^ 2)) ∂μ :=
      integral_congr_ae (Eventually.of_forall h_lhs_exp)
    rw [hcongr_lhs]
    have hintB : ∀ j₁ j₂ : ℕ, Integrable (fun z : ℕ → Circle ↦ B j₁ z ^ 2 * star (B j₂ z ^ 2)) μ :=
      fun j₁ j₂ ↦ Continuous.integrable_of_hasCompactSupport
        (((continuous_finsetSum _ fun n _ ↦ continuous_const.mul
          (continuous_subtype_val.comp (map_continuous (steinhausChar n)))).pow 2).mul
          (continuous_star.comp ((continuous_finsetSum _ fun n _ ↦ continuous_const.mul
            (continuous_subtype_val.comp (map_continuous (steinhausChar n)))).pow 2)))
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦ hintB j₁ j₂]
    refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
    rw [integral_finsetSum _ fun j₂ _ ↦ hintB j₁ j₂, Finset.sum_eq_single j₁]
    · rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      have h1 : ((‖B j₁ z‖ ^ 4 : ℝ) : ℂ) = ((‖B j₁ z ^ 2‖ ^ 2 : ℝ) : ℂ) := by
        congr 1; rw [norm_pow]; ring
      rw [h1, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj (B j₁ z ^ 2), Complex.star_def]
    · intro j₂ hj₂ hne
      exact horth j₁ hj₁ j₂ hj₂ hne.symm
    · intro h; exact absurd hj₁ h
  have hnorm_eq' :
      ((∫ z : ℕ → Circle, ‖∑ j ∈ Finset.range r, B j z ^ 2‖ ^ 2 ∂μ : ℝ) : ℂ) =
        ((∑ j ∈ Finset.range r, ∫ z : ℕ → Circle, ‖B j z‖ ^ 4 ∂μ : ℝ) : ℂ) := by
    push_cast
    exact hnorm_eq
  have hreal : (∫ z : ℕ → Circle, ‖∑ j ∈ Finset.range r, B j z ^ 2‖ ^ 2 ∂μ) =
      ∑ j ∈ Finset.range r, ∫ z : ℕ → Circle, ‖B j z‖ ^ 4 ∂μ :=
    Complex.ofReal_injective hnorm_eq'
  rw [hreal]
  exact sum_integral_norm_pow_four_primeShell N w

end Papers.arxiv_2605_21737

end
