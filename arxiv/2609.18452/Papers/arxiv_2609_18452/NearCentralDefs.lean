module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahammad Mostafa Hossain, "Extreme Values of
   Quadratic Dirichlet $L$-functions over Monic Irreducible Polynomials in $\mathbb{F}_q[t]$",
   arXiv:2609.18452v3, https://arxiv.org/abs/2609.18452. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.FunctionField.PrimePolyAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Near-Central Resonator Definitions and Block Factorization (Section 5.1)

Formalizes the near-central resonator parameters, prime blocks, rescaled weights
(`nearPsiPrime`, `nearPsi`), rescaled and unrescaled resonator supports
(`nearResonatorSet`, `origResonatorSet`), and normalized resonance ratio `nearAN` from
Section 5.1 of `arXiv:2609.18452v2` (`version_2.tex`, replaced in `arXiv:2609.18452v3` /
`New_version.tex` by the unified $S_\sigma$ framework), together with unique block factorization
and exact Euler-product identities (repaired v2 Lemma 5.1 and degree bounds are proved in
`NearCentralResonator.lean`, and v2 Lemmas 5.2–5.4 in `NearCentralLemmas.lean`).
-/

public section

open Polynomial

namespace Papers.arxiv_2609_18452

/-! ### 1. Resonator Parameters, Prime Blocks, and Weights -/

/-- Near-central abscissa $\sigma = 1/2 + \kappa / \ln_2 N$. -/
@[expose] noncomputable def nearSigma (N : ℕ) (κ : ℝ) : ℝ :=
  1 / 2 + κ / Real.log (Real.log N)

/-- Maximum block index $K = \lfloor (\ln_2 N)^{\gamma'} \rfloor$. -/
@[expose] noncomputable def nearKMax (N : ℕ) (γ' : ℝ) : ℕ :=
  Nat.floor ((Real.log (Real.log N)) ^ γ')

/-- Base degree $m_0 = \lfloor \log_q (\ln N \ln_2 N) \rfloor$. -/
@[expose] noncomputable def nearBaseDeg (F : Type*) (N : ℕ) : ℕ :=
  Nat.floor (Real.logb (Nat.card F) (Real.log N * Real.log (Real.log N)))

/-- Single-degree block $\mathbb{P}_k$ of monic irreducible polynomials in `F[X]` of degree
`nearBaseDeg F N + k + 1`. -/
@[expose] noncomputable def nearBlockPrimes (F : Type*) [Field F] [Finite F] (N k : ℕ) :
    Finset F[X] :=
  Polynomial.monicIrreduciblesFinset F (nearBaseDeg F N + k + 1)

/-- Union $\mathbb{P} = \bigcup_{k=1}^{K} \mathbb{P}_k$ of all resonator prime blocks. -/
@[expose] noncomputable def nearPrimes (F : Type*) [Field F] [Finite F] (N : ℕ) (γ' : ℝ) :
    Finset F[X] := by
  classical exact (Finset.Icc 1 (nearKMax N γ')).biUnion (nearBlockPrimes F N)

/-- Multiplicative support of $\psi$: all monic squarefree products of subsets of `nearPrimes`. -/
@[expose] noncomputable def nearSupport (F : Type*) [Field F] [Finite F] (N : ℕ) (γ' : ℝ) :
    Finset F[X] := by
  classical exact (nearPrimes F N γ').powerset.image (fun S ↦ ∏ P ∈ S, P)

/-- Rescaled multiplicity threshold
$\Theta_k = a' (\ln N)^{2-2\sigma} / (\ln q \cdot k^2 (\ln_3 N)^{2-2\sigma})$. -/
@[expose] noncomputable def nearTheta (F : Type*) (N : ℕ) (κ a' : ℝ) (k : ℕ) : ℝ :=
  a' * (Real.log N) ^ (2 - 2 * nearSigma N κ) /
    (Real.log (Nat.card F) * (k : ℝ) ^ 2 *
      (Real.log (Real.log (Real.log N))) ^ (2 - 2 * nearSigma N κ))

/-- Unrescaled threshold from the source paper (used in `Errata.lean` for Lemma 5.1). -/
@[expose] noncomputable def origTheta (N : ℕ) (κ a' : ℝ) (k : ℕ) : ℝ :=
  a' * (Real.log N) ^ (2 - 2 * nearSigma N κ) /
    ((k : ℝ) ^ 2 * (Real.log (Real.log (Real.log N))) ^ (2 - 2 * nearSigma N κ))

/-- Rescaled resonator weight $\psi(P)$ on irreducible polynomials $P$. -/
@[expose] noncomputable def nearPsiPrime (F : Type*) [Field F]
    (N : ℕ) (κ : ℝ) (P : F[X]) : ℝ :=
  ((Real.log N) ^ (1 - nearSigma N κ) * (Real.log (Real.log N)) ^ (nearSigma N κ)) /
    (Real.log (Nat.card F) * (Real.log (Real.log (Real.log N))) ^ (1 - nearSigma N κ) *
      ((Polynomial.polyNorm P : ℝ) ^ (nearSigma N κ)) *
      ((P.natDegree : ℝ) - Real.logb (Nat.card F) (Real.log N * Real.log (Real.log N))))

/-- Multiplicative resonator weight $\psi(f)$ supported on `nearSupport F N γ'`. -/
@[expose] noncomputable def nearPsi (F : Type*) [Field F] [Finite F]
    (N : ℕ) (κ γ' : ℝ) (f : F[X]) : ℝ := by
  classical
  exact if f ∈ nearSupport F N γ' then
    ∏ P ∈ (nearPrimes F N γ').filter (· ∣ f), nearPsiPrime F N κ P
  else 0

/-- Repaired resonator support $\mathcal{R}$ using rescaled thresholds `nearTheta`. -/
@[expose] noncomputable def nearResonatorSet (F : Type*) [Field F] [Finite F]
    (N : ℕ) (κ a' γ' : ℝ) : Finset F[X] := by
  classical
  exact (nearSupport F N γ').filter (fun f ↦
    ∀ k ∈ Finset.Icc 1 (nearKMax N γ'),
      ((nearBlockPrimes F N k).filter (· ∣ f)).card ≤ Nat.floor (nearTheta F N κ a' k))

/-- Unrescaled resonator support from the source paper (used in `Errata.lean` for Lemma 5.1). -/
@[expose] noncomputable def origResonatorSet (F : Type*) [Field F] [Finite F]
    (N : ℕ) (κ a' γ' : ℝ) : Finset F[X] := by
  classical
  exact (nearSupport F N γ').filter (fun f ↦
    ∀ k ∈ Finset.Icc 1 (nearKMax N γ'),
      ((nearBlockPrimes F N k).filter (· ∣ f)).card ≤ Nat.floor (origTheta N κ a' k))

/-- Normalized resonance ratio $\mathcal{A}_{\mathcal{N}}$ over `nearSupport F N γ'`. -/
@[expose] noncomputable def nearAN (F : Type*) [Field F] [Finite F]
    (N : ℕ) (κ γ' : ℝ) : ℝ :=
  (∑ H ∈ nearSupport F N γ', nearPsi F N κ γ' H ^ 2)⁻¹ *
    ∑ f ∈ nearSupport F N γ',
      (nearPsi F N κ γ' f / (Polynomial.polyNorm f : ℝ) ^ nearSigma N κ) *
        ∑ g ∈ Polynomial.monicDivisors f,
          nearPsi F N κ γ' g * (Polynomial.polyNorm g : ℝ) ^ nearSigma N κ

/-- Definitional unfolding of `nearSigma`. -/
theorem nearSigma_def (N : ℕ) (κ : ℝ) :
    nearSigma N κ = 1 / 2 + κ / Real.log (Real.log N) := rfl

/-- Definitional unfolding of `nearKMax`. -/
theorem nearKMax_def (N : ℕ) (γ' : ℝ) :
    nearKMax N γ' = Nat.floor ((Real.log (Real.log N)) ^ γ') := rfl

/-- Definitional unfolding of `nearBaseDeg`. -/
theorem nearBaseDeg_def (F : Type*) (N : ℕ) :
    nearBaseDeg F N =
      Nat.floor (Real.logb (Nat.card F) (Real.log N * Real.log (Real.log N))) := rfl

/-- Definitional unfolding of `nearBlockPrimes`. -/
theorem nearBlockPrimes_def (F : Type*) [Field F] [Finite F] (N k : ℕ) :
    nearBlockPrimes F N k =
      Polynomial.monicIrreduciblesFinset F (nearBaseDeg F N + k + 1) := rfl

/-- Membership characterization of `nearPrimes`. -/
theorem mem_nearPrimes_iff {F : Type*} [Field F] [Finite F] {N : ℕ} {γ' : ℝ} {P : F[X]} :
    P ∈ nearPrimes F N γ' ↔
      ∃ k ∈ Finset.Icc 1 (nearKMax N γ'), P ∈ nearBlockPrimes F N k := by
  classical simp [nearPrimes]

/-- Definitional unfolding of `nearTheta`. -/
theorem nearTheta_def (F : Type*) (N : ℕ) (κ a' : ℝ) (k : ℕ) :
    nearTheta F N κ a' k =
      a' * (Real.log N) ^ (2 - 2 * nearSigma N κ) /
        (Real.log (Nat.card F) * (k : ℝ) ^ 2 *
          (Real.log (Real.log (Real.log N))) ^ (2 - 2 * nearSigma N κ)) := rfl

/-- Definitional unfolding of `origTheta`. -/
theorem origTheta_def (N : ℕ) (κ a' : ℝ) (k : ℕ) :
    origTheta N κ a' k =
      a' * (Real.log N) ^ (2 - 2 * nearSigma N κ) /
        ((k : ℝ) ^ 2 * (Real.log (Real.log (Real.log N))) ^ (2 - 2 * nearSigma N κ)) := rfl

/-- Definitional unfolding of `nearPsiPrime`. -/
theorem nearPsiPrime_def (F : Type*) [Field F] (N : ℕ) (κ : ℝ) (P : F[X]) :
    nearPsiPrime F N κ P =
      ((Real.log N) ^ (1 - nearSigma N κ) * (Real.log (Real.log N)) ^ (nearSigma N κ)) /
        (Real.log (Nat.card F) * (Real.log (Real.log (Real.log N))) ^ (1 - nearSigma N κ) *
          ((Polynomial.polyNorm P : ℝ) ^ (nearSigma N κ)) *
          ((P.natDegree : ℝ) -
            Real.logb (Nat.card F) (Real.log N * Real.log (Real.log N)))) := rfl

/-- Definitional unfolding of `nearAN`. -/
theorem nearAN_def (F : Type*) [Field F] [Finite F] (N : ℕ) (κ γ' : ℝ) :
    nearAN F N κ γ' =
      (∑ H ∈ nearSupport F N γ', nearPsi F N κ γ' H ^ 2)⁻¹ *
        ∑ f ∈ nearSupport F N γ',
          (nearPsi F N κ γ' f / (Polynomial.polyNorm f : ℝ) ^ nearSigma N κ) *
            ∑ g ∈ Polynomial.monicDivisors f,
              nearPsi F N κ γ' g * (Polynomial.polyNorm g : ℝ) ^ nearSigma N κ := rfl

/-! ### 2. Block Characterization, Unique Factorization on `nearSupport`, and Exact Identities -/

section Structure

variable {F : Type*} [Field F] [Finite F]

/-- Membership characterization for `nearResonatorSet`. -/
theorem mem_nearResonatorSet_iff {N : ℕ} {κ a' γ' : ℝ} {f : F[X]} :
    f ∈ nearResonatorSet F N κ a' γ' ↔
      f ∈ nearSupport F N γ' ∧
        ∀ k ∈ Finset.Icc 1 (nearKMax N γ'),
          ∀ [DecidablePred (· ∣ f)],
            ((nearBlockPrimes F N k).filter (· ∣ f)).card ≤
              Nat.floor (nearTheta F N κ a' k) := by
  classical
  simp only [nearResonatorSet, Finset.mem_filter]
  refine and_congr_right fun _ ↦ forall₂_congr fun k _ ↦ ?_
  constructor
  · intro h inst; convert h
  · intro h; exact h

/-- Exact characterization of `nearBlockPrimes F N k` matching the degree interval
$\log_q(q^k \ln N \ln_2 N) < \mathbf{d}(P) \le \log_q(q^{k+1} \ln N \ln_2 N)$. -/
theorem mem_nearBlockPrimes_iff {N k : ℕ}
    (hN : 1 < Real.log N * Real.log (Real.log N)) {P : F[X]} :
    P ∈ nearBlockPrimes F N k ↔
      P.Monic ∧ Irreducible P ∧
        Real.logb (Nat.card F) ((Nat.card F : ℝ) ^ k * Real.log N * Real.log (Real.log N)) <
          (P.natDegree : ℝ) ∧
        (P.natDegree : ℝ) ≤
          Real.logb (Nat.card F)
            ((Nat.card F : ℝ) ^ (k + 1) * Real.log N * Real.log (Real.log N)) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  have hq0 : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hpos : (0 : ℝ) < Real.log N * Real.log (Real.log N) := by linarith
  set x : ℝ := Real.logb (Nat.card F) (Real.log N * Real.log (Real.log N))
  have hx0 : 0 ≤ x := (Real.logb_pos hq hN).le
  have hfl_le : (nearBaseDeg F N : ℝ) ≤ x := Nat.floor_le hx0
  have hlt_fl : x < (nearBaseDeg F N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlog_pow : ∀ j : ℕ,
      Real.logb (Nat.card F) ((Nat.card F : ℝ) ^ j * Real.log N * Real.log (Real.log N)) =
        (j : ℝ) + x := fun j ↦ by
    rw [mul_assoc, Real.logb_mul (pow_pos hq0 j).ne' hpos.ne', Real.logb_pow,
      Real.logb_self_eq_one hq, mul_one]
  rw [nearBlockPrimes, Polynomial.mem_monicIrreduciblesFinset, hlog_pow k, hlog_pow (k + 1)]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hd ↦ ?_, fun ⟨hlt, hle⟩ ↦ ?_⟩
  · rw [hd]; push_cast; constructor <;> linarith
  · push_cast at hlt hle
    have h1 : nearBaseDeg F N + k < P.natDegree := by
      exact_mod_cast (show ((nearBaseDeg F N + k : ℕ) : ℝ) < (P.natDegree : ℝ) by
        push_cast; linarith)
    have h2 : P.natDegree < nearBaseDeg F N + k + 2 := by
      exact_mod_cast (show (P.natDegree : ℝ) < ((nearBaseDeg F N + k + 2 : ℕ) : ℝ) by
        push_cast; linarith)
    omega

/-- Distinct prime blocks `nearBlockPrimes F N k₁` and `nearBlockPrimes F N k₂` are disjoint. -/
theorem disjoint_nearBlockPrimes {N k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (nearBlockPrimes F N k₁) (nearBlockPrimes F N k₂) :=
  Polynomial.disjoint_monicIrreduciblesFinset (by omega)

/-- Every polynomial in `nearPrimes F N γ'` is monic and irreducible. -/
theorem mem_nearPrimes_monic_irreducible {N : ℕ} {γ' : ℝ} {P : F[X]}
    (hP : P ∈ nearPrimes F N γ') : P.Monic ∧ Irreducible P := by
  classical
  simp only [nearPrimes, Finset.mem_biUnion, nearBlockPrimes,
    Polynomial.mem_monicIrreduciblesFinset] at hP
  obtain ⟨_, _, hmon, hirr, _⟩ := hP
  exact ⟨hmon, hirr⟩

omit [Finite F] in
private lemma isCoprime_of_monic_irreducible_ne {P Q : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) (hQm : Q.Monic) (hQi : Irreducible Q) (hne : P ≠ Q) :
    IsCoprime P Q := by
  rw [← isRelPrime_iff_isCoprime]
  intro d hdP hdQ
  obtain ⟨c, hc⟩ := hdP
  rcases hPi.isUnit_or_isUnit hc with hu | hu
  · exact hu
  · exfalso
    have hassocP : Associated d P := ⟨hu.unit, by rw [hu.unit_spec, ← hc]⟩
    have hPdQ : P ∣ Q := hassocP.dvd_iff_dvd_left.mp hdQ
    obtain ⟨c', hc'⟩ := hPdQ
    rcases hQi.isUnit_or_isUnit hc' with hPunit | hQunit
    · exact hPi.not_isUnit hPunit
    · have hassocPQ : Associated P Q := ⟨hQunit.unit, by rw [hQunit.unit_spec, ← hc']⟩
      exact hne (Polynomial.eq_of_monic_of_associated hPm hQm hassocPQ)

/-- For `S ⊆ nearPrimes F N γ'` and `P ∈ nearPrimes F N γ'`, `P ∣ ∏ Q ∈ S, Q ↔ P ∈ S`. -/
theorem dvd_prod_nearPrimes_iff {N : ℕ} {γ' : ℝ} {S : Finset F[X]}
    (hS : S ⊆ nearPrimes F N γ') {P : F[X]} (hP : P ∈ nearPrimes F N γ') :
    P ∣ (∏ Q ∈ S, Q) ↔ P ∈ S := by
  classical
  refine ⟨fun hdvd ↦ ?_, fun hPS ↦ Finset.dvd_prod_of_mem _ hPS⟩
  obtain ⟨hPm, hPi⟩ := mem_nearPrimes_monic_irreducible hP
  have hex : ∃ Q ∈ S, P ∣ Q := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty] at hdvd
      exact (hPi.not_isUnit (isUnit_of_dvd_one hdvd)).elim
    | insert Q T hQT ih =>
      rw [Finset.prod_insert hQT] at hdvd
      rcases hPi.prime.dvd_or_dvd hdvd with hPQ | hPT
      · exact ⟨Q, Finset.mem_insert_self Q T, hPQ⟩
      · obtain ⟨R, hRT, hPR⟩ := ih ((Finset.subset_insert Q T).trans hS) hPT
        exact ⟨R, Finset.mem_insert_of_mem hRT, hPR⟩
  obtain ⟨Q, hQS, hPQ⟩ := hex
  obtain ⟨hQm, hQi⟩ := mem_nearPrimes_monic_irreducible (hS hQS)
  by_contra hne
  have hcop := isCoprime_of_monic_irreducible_ne hPm hPi hQm hQi (fun h ↦ hne (h ▸ hQS))
  exact hPi.not_isUnit (isUnit_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hPQ)))

/-- Filtering `nearPrimes F N γ'` by divisibility into `∏ Q ∈ S, Q` recovers `S`. -/
theorem filter_dvd_prod_nearPrimes {N : ℕ} {γ' : ℝ} {S : Finset F[X]}
    (hS : S ⊆ nearPrimes F N γ') [DecidablePred (· ∣ ∏ Q ∈ S, Q)] :
    (nearPrimes F N γ').filter (· ∣ ∏ Q ∈ S, Q) = S := by
  ext P
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hP, hdvd⟩ ↦ (dvd_prod_nearPrimes_iff hS hP).mp hdvd,
    fun hPS ↦ ⟨hS hPS, Finset.dvd_prod_of_mem _ hPS⟩⟩

/-- Product map `S ↦ ∏ P ∈ S, P` is injective on subsets of `nearPrimes F N γ'`. -/
theorem nearSupport_prod_injOn (N : ℕ) (γ' : ℝ) :
    Set.InjOn (fun S : Finset F[X] ↦ ∏ P ∈ S, P)
      ((nearPrimes F N γ').powerset : Set (Finset F[X])) := by
  classical
  intro S₁ hS₁ S₂ hS₂ heq
  rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
  have h1 := filter_dvd_prod_nearPrimes hS₁
  have h2 := filter_dvd_prod_nearPrimes hS₂
  rw [← h1, ← h2]
  ext P
  simp [heq]

/-- Bijection between subsets `S ⊆ nearPrimes F N γ'` and polynomials in `nearSupport F N γ'`. -/
theorem nearSupport_bijective (N : ℕ) (γ' : ℝ) :
    Set.BijOn (fun S : Finset F[X] ↦ ∏ P ∈ S, P)
      ((nearPrimes F N γ').powerset : Set (Finset F[X]))
      (nearSupport F N γ' : Set F[X]) := by
  classical
  refine ⟨fun S hS ↦ ?_, nearSupport_prod_injOn N γ', fun f hf ↦ ?_⟩
  · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨S, Finset.mem_coe.mp hS, rfl⟩)
  · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf)
    exact ⟨S, Finset.mem_coe.mpr hS, rfl⟩

private lemma squarefree_prod_nearPrimes {N : ℕ} {γ' : ℝ} {S : Finset F[X]}
    (hS : S ⊆ nearPrimes F N γ') : Squarefree (∏ P ∈ S, P) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert P T hPT ih =>
    have hP : P ∈ nearPrimes F N γ' := hS (Finset.mem_insert_self P T)
    have hT : T ⊆ nearPrimes F N γ' := (Finset.subset_insert P T).trans hS
    obtain ⟨hPm, hPi⟩ := mem_nearPrimes_monic_irreducible hP
    rw [Finset.prod_insert hPT]
    have hcop : IsCoprime P (∏ Q ∈ T, Q) :=
      IsCoprime.prod_right fun Q hQT ↦
        isCoprime_of_monic_irreducible_ne hPm hPi
          (mem_nearPrimes_monic_irreducible (hT hQT)).1
          (mem_nearPrimes_monic_irreducible (hT hQT)).2
          (fun h ↦ hPT (h ▸ hQT))
    have hTsqf := ih hT
    intro x hxx
    by_cases hPx : P ∣ x
    · exfalso
      have hPP : P * P ∣ P * (∏ Q ∈ T, Q) := (mul_dvd_mul hPx hPx).trans hxx
      have hPQ : P ∣ ∏ Q ∈ T, Q := (mul_dvd_mul_iff_left hPm.ne_zero).mp hPP
      exact hPi.not_isUnit (isUnit_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hPQ)))
    · have hcopPx : IsCoprime P x := hPi.coprime_iff_not_dvd.mpr hPx
      have hcopPxx : IsCoprime P (x * x) := hcopPx.mul_right hcopPx
      exact hTsqf x (hcopPxx.symm.dvd_of_dvd_mul_left hxx)

/-- Every element of `nearSupport F N γ'` is monic and squarefree. -/
theorem mem_nearSupport_monic_squarefree {N : ℕ} {γ' : ℝ} {H : F[X]}
    (hH : H ∈ nearSupport F N γ') : H.Monic ∧ Squarefree H := by
  classical
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hH
  rw [Finset.mem_powerset] at hS
  exact ⟨Polynomial.monic_prod_of_monic _ _ fun P hP ↦
      (mem_nearPrimes_monic_irreducible (hS hP)).1,
    squarefree_prod_nearPrimes hS⟩

/-- Every element of `nearResonatorSet F N κ a' γ'` is monic and squarefree. -/
theorem nearResonatorSet_monic_squarefree {N : ℕ} {κ a' γ' : ℝ} {H : F[X]}
    (hH : H ∈ nearResonatorSet F N κ a' γ') : H.Monic ∧ Squarefree H :=
  mem_nearSupport_monic_squarefree (mem_nearResonatorSet_iff.mp hH).1

/-- Monic divisors of `∏ P ∈ S, P` (`S ⊆ nearPrimes F N γ'`) are precisely `∏ P ∈ T, P` for
`T ⊆ S`. -/
theorem mem_monicDivisors_prod_nearPrimes_iff {N : ℕ} {γ' : ℝ} {S : Finset F[X]}
    (hS : S ⊆ nearPrimes F N γ') {g : F[X]} :
    g ∈ Polynomial.monicDivisors (∏ P ∈ S, P) ↔ ∃ T ⊆ S, g = ∏ P ∈ T, P := by
  classical
  have hf_mon : (∏ P ∈ S, P).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun P hP ↦ (mem_nearPrimes_monic_irreducible (hS hP)).1
  rw [Polynomial.mem_monicDivisors_of_ne_zero hf_mon.ne_zero]
  refine ⟨fun ⟨hgm, hdvd⟩ ↦ ?_, ?_⟩
  · let T := S.filter (· ∣ g)
    have hTS : T ⊆ S := Finset.filter_subset _ S
    refine ⟨T, hTS, ?_⟩
    have hTm : (∏ P ∈ T, P).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun P hP ↦
        (mem_nearPrimes_monic_irreducible (hS (hTS hP))).1
    have hT_dvd : (∏ P ∈ T, P) ∣ g := by
      have hpw : (T : Set F[X]).Pairwise fun P Q ↦ IsCoprime P Q := fun P hP Q hQ hne ↦
        isCoprime_of_monic_irreducible_ne
          (mem_nearPrimes_monic_irreducible (hS (hTS hP))).1
          (mem_nearPrimes_monic_irreducible (hS (hTS hP))).2
          (mem_nearPrimes_monic_irreducible (hS (hTS hQ))).1
          (mem_nearPrimes_monic_irreducible (hS (hTS hQ))).2 hne
      exact Finset.prod_dvd_of_coprime hpw fun P hP ↦ (Finset.mem_filter.mp hP).2
    have hg_dvd : g ∣ ∏ P ∈ T, P := by
      have hsplit : ∏ P ∈ S, P = (∏ P ∈ T, P) * (∏ P ∈ S \ T, P) :=
        (Finset.prod_sdiff hTS).symm.trans (mul_comm _ _)
      have hcop : IsCoprime g (∏ P ∈ S \ T, P) := by
        refine IsCoprime.prod_right fun Q hQ ↦ ?_
        have hQS : Q ∈ S := (Finset.mem_sdiff.mp hQ).1
        have hndvd : ¬ Q ∣ g := fun hQg ↦
          (Finset.mem_sdiff.mp hQ).2 (Finset.mem_filter.mpr ⟨hQS, hQg⟩)
        exact ((mem_nearPrimes_monic_irreducible (hS hQS)).2.coprime_iff_not_dvd.mpr hndvd).symm
      rw [hsplit] at hdvd
      exact hcop.dvd_of_dvd_mul_right hdvd
    exact Polynomial.eq_of_monic_of_associated hgm hTm (associated_of_dvd_dvd hg_dvd hT_dvd)
  · rintro ⟨T, hTS, rfl⟩
    exact ⟨Polynomial.monic_prod_of_monic _ _ fun P hP ↦
        (mem_nearPrimes_monic_irreducible (hS (hTS hP))).1,
      Finset.prod_dvd_prod_of_subset T S id hTS⟩

/-- Every monic divisor of an element of `nearResonatorSet` also belongs to `nearResonatorSet`. -/
theorem mem_nearResonatorSet_of_dvd {N : ℕ} {κ a' γ' : ℝ} {f g : F[X]}
    (hf : f ∈ nearResonatorSet F N κ a' γ') (hg : g ∈ Polynomial.monicDivisors f) :
    g ∈ nearResonatorSet F N κ a' γ' := by
  classical
  rw [mem_nearResonatorSet_iff] at hf ⊢
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hf.1
  rw [Finset.mem_powerset] at hS
  obtain ⟨T, hTS, rfl⟩ := (mem_monicDivisors_prod_nearPrimes_iff hS).mp hg
  refine ⟨Finset.mem_image.mpr ⟨T, Finset.mem_powerset.mpr (hTS.trans hS), rfl⟩,
    fun k hk inst ↦ ?_⟩
  have hsub : (nearBlockPrimes F N k).filter (· ∣ ∏ P ∈ T, P) ⊆
      (nearBlockPrimes F N k).filter (· ∣ ∏ P ∈ S, P) := by
    intro P hP
    rw [Finset.mem_filter] at hP ⊢
    exact ⟨hP.1, hP.2.trans (Finset.prod_dvd_prod_of_subset T S id hTS)⟩
  exact (Finset.card_le_card hsub).trans (hf.2 k hk)

/-- `1` belongs to `nearSupport F N γ'`. -/
theorem one_mem_nearSupport (N : ℕ) (γ' : ℝ) : (1 : F[X]) ∈ nearSupport F N γ' := by
  classical
  exact Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩

/-- `1` belongs to `nearResonatorSet F N κ a' γ'`. -/
theorem one_mem_nearResonatorSet (N : ℕ) (κ a' γ' : ℝ) :
    (1 : F[X]) ∈ nearResonatorSet F N κ a' γ' := by
  classical
  rw [mem_nearResonatorSet_iff]
  refine ⟨one_mem_nearSupport N γ', fun k _ inst ↦ ?_⟩
  have hemp : (nearBlockPrimes F N k).filter (· ∣ (1 : F[X])) = ∅ := by
    ext P
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hP h1
    exact (Polynomial.mem_monicIrreduciblesFinset.mp hP).2.1.not_isUnit (isUnit_of_dvd_one h1)
  simp [hemp]

/-- Evaluation of `nearPsi` on a subset product `∏ P ∈ S, P` (`S ⊆ nearPrimes F N γ'`). -/
theorem nearPsi_prod_subset {N : ℕ} {κ γ' : ℝ} {S : Finset F[X]}
    (hS : S ⊆ nearPrimes F N γ') :
    nearPsi F N κ γ' (∏ P ∈ S, P) = ∏ P ∈ S, nearPsiPrime F N κ P := by
  classical
  have hmem : (∏ P ∈ S, P) ∈ nearSupport F N γ' :=
    Finset.mem_image.mpr ⟨S, Finset.mem_powerset.mpr hS, rfl⟩
  simp only [nearPsi, hmem, ↓reduceIte]
  rw [filter_dvd_prod_nearPrimes hS]

/-- `nearPsi F N κ γ' 1 = 1`. -/
@[simp] theorem nearPsi_one (N : ℕ) (κ γ' : ℝ) : nearPsi F N κ γ' 1 = 1 := by
  simpa using nearPsi_prod_subset (F := F) (N := N) (κ := κ) (γ' := γ') (S := ∅)
    (Finset.empty_subset _)

/-- Coprime multiplicativity of `nearPsi` on `nearSupport F N γ'`. -/
theorem nearPsi_mul_of_coprime {N : ℕ} {κ γ' : ℝ} {f g : F[X]}
    (hf : f ∈ nearSupport F N γ') (hg : g ∈ nearSupport F N γ') (hcop : IsCoprime f g) :
    nearPsi F N κ γ' (f * g) = nearPsi F N κ γ' f * nearPsi F N κ γ' g := by
  classical
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hg
  rw [Finset.mem_powerset] at hS hT
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun P hPS hPT ↦ by
    have hPi := (mem_nearPrimes_monic_irreducible (hS hPS)).2
    have hd1 : P ∣ ∏ Q ∈ S, Q := Finset.dvd_prod_of_mem _ hPS
    have hd2 : P ∣ ∏ Q ∈ T, Q := Finset.dvd_prod_of_mem _ hPT
    obtain ⟨u, v, huv⟩ := hcop
    exact hPi.not_isUnit (isUnit_of_dvd_one (huv ▸ dvd_add
      (dvd_mul_of_dvd_right hd1 u) (dvd_mul_of_dvd_right hd2 v)))
  rw [← Finset.prod_union hdisj, nearPsi_prod_subset (Finset.union_subset hS hT),
    nearPsi_prod_subset hS, nearPsi_prod_subset hT, Finset.prod_union hdisj]

private lemma log_nat_nonneg (N : ℕ) : 0 ≤ Real.log (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact Real.log_nonneg (by exact_mod_cast hN)

private lemma one_lt_log_of_one_lt_log_log {N : ℕ} (hL₂ : 1 < Real.log (Real.log N)) :
    1 < Real.log N := by
  have hL₁_pos : 0 < Real.log (N : ℝ) := by
    rcases (log_nat_nonneg N).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero] at hL₂; linarith
    · exact hpos
  have hexp := Real.exp_lt_exp.mpr hL₂
  rw [Real.exp_log hL₁_pos] at hexp
  linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]

/-- Positivity of `nearPsiPrime` on `nearPrimes F N γ'` once `Real.log (Real.log N) > 1`. -/
theorem nearPsiPrime_pos {N : ℕ} {κ γ' : ℝ}
    (hL₂ : 1 < Real.log (Real.log N)) {P : F[X]} (hP : P ∈ nearPrimes F N γ') :
    0 < nearPsiPrime F N κ P := by
  classical
  have hL₁ : 1 < Real.log N := one_lt_log_of_one_lt_log_log hL₂
  have hL₃ : 0 < Real.log (Real.log (Real.log N)) := Real.log_pos hL₂
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  simp only [nearPrimes, Finset.mem_biUnion, Finset.mem_Icc, nearBlockPrimes,
    Polynomial.mem_monicIrreduciblesFinset] at hP
  obtain ⟨k, ⟨hk1, _⟩, hPm, hPi, hdeg⟩ := hP
  have hnorm_pos : (0 : ℝ) < (Polynomial.polyNorm P : ℝ) := by
    exact_mod_cast Polynomial.polyNorm_pos_iff.mpr hPm.ne_zero
  have hdiff_pos : 0 < (P.natDegree : ℝ) -
      Real.logb (Nat.card F) (Real.log N * Real.log (Real.log N)) := by
    have hlt := Nat.lt_floor_add_one (Real.logb (Nat.card F) (Real.log N * Real.log (Real.log N)))
    change Real.logb (Nat.card F) (Real.log N * Real.log (Real.log N)) <
      (nearBaseDeg F N : ℝ) + 1 at hlt
    rw [hdeg]; push_cast
    have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  unfold nearPsiPrime
  positivity

/-- Nonnegativity of `nearPsi` everywhere once `Real.log (Real.log N) > 1`. -/
theorem nearPsi_nonneg {N : ℕ} {κ γ' : ℝ}
    (hL₂ : 1 < Real.log (Real.log N)) (f : F[X]) :
    0 ≤ nearPsi F N κ γ' f := by
  classical
  unfold nearPsi
  split_ifs with hf
  · exact Finset.prod_nonneg fun P hP ↦
      (nearPsiPrime_pos hL₂ (Finset.mem_filter.mp hP).1).le
  · exact le_rfl

/-- Exact Euler-product identity for $\sum_{H \in \mathcal{M}} \psi(H)^2$. -/
theorem sum_nearSupport_psi_sq_eq_prod (N : ℕ) (κ γ' : ℝ) :
    ∑ H ∈ nearSupport F N γ', nearPsi F N κ γ' H ^ 2 =
      ∏ P ∈ nearPrimes F N γ', (1 + nearPsiPrime F N κ P ^ 2) := by
  classical
  rw [nearSupport, Finset.sum_image (nearSupport_prod_injOn N γ'), Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [nearPsi_prod_subset (Finset.mem_powerset.mp hS), Finset.prod_pow]

/-- Positivity of the denominator $\sum_{H \in \mathcal{R}} \psi(H)^2 \ge 1$. -/
theorem sum_nearResonatorSet_psi_sq_pos (N : ℕ) (κ a' γ' : ℝ) :
    0 < ∑ H ∈ nearResonatorSet F N κ a' γ', nearPsi F N κ γ' H ^ 2 := by
  calc (0 : ℝ) < nearPsi F N κ γ' 1 ^ 2 := by simp
    _ ≤ ∑ H ∈ nearResonatorSet F N κ a' γ', nearPsi F N κ γ' H ^ 2 :=
        Finset.single_le_sum (fun H _ ↦ sq_nonneg _) (one_mem_nearResonatorSet N κ a' γ')

private lemma prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma nearSupport_inner_term_eq_prod {N : ℕ} {κ γ' : ℝ} {S : Finset F[X]}
    (hS : S ⊆ nearPrimes F N γ') :
    (nearPsi F N κ γ' (∏ P ∈ S, P) /
        (Polynomial.polyNorm (∏ P ∈ S, P) : ℝ) ^ nearSigma N κ) *
      ∑ g ∈ Polynomial.monicDivisors (∏ P ∈ S, P),
        nearPsi F N κ γ' g * (Polynomial.polyNorm g : ℝ) ^ nearSigma N κ =
      ∏ P ∈ S, (nearPsiPrime F N κ P ^ 2 +
        nearPsiPrime F N κ P * (Polynomial.polyNorm P : ℝ) ^ (-nearSigma N κ)) := by
  classical
  have hnorm_pos : ∀ P ∈ S, (0 : ℝ) < (Polynomial.polyNorm P : ℝ) := fun P hP ↦ by
    exact_mod_cast Polynomial.polyNorm_pos_iff.mpr
      (mem_nearPrimes_monic_irreducible (hS hP)).1.ne_zero
  have hnorm_prod : ∀ T ⊆ S,
      (Polynomial.polyNorm (∏ P ∈ T, P) : ℝ) ^ nearSigma N κ =
        ∏ P ∈ T, (Polynomial.polyNorm P : ℝ) ^ nearSigma N κ := fun T hTS ↦ by
    have hnat : Polynomial.polyNorm (∏ P ∈ T, P) = ∏ P ∈ T, Polynomial.polyNorm P := by
      induction T using Finset.induction_on with
      | empty => simp
      | insert P U hPU ih =>
        rw [Finset.prod_insert hPU, Finset.prod_insert hPU, Polynomial.polyNorm_mul,
          ih ((Finset.subset_insert P U).trans hTS)]
    rw [hnat, Nat.cast_prod, prod_rpow_eq T _ _ fun P hP ↦ (hnorm_pos P (hTS hP)).le]
  have hdiv_eq : Polynomial.monicDivisors (∏ P ∈ S, P) =
      S.powerset.image (fun T ↦ ∏ P ∈ T, P) := by
    ext g
    rw [mem_monicDivisors_prod_nearPrimes_iff hS, Finset.mem_image]
    simp only [Finset.mem_powerset, eq_comm]
  have hinj : Set.InjOn (fun T : Finset F[X] ↦ ∏ P ∈ T, P) (S.powerset : Set (Finset F[X])) :=
    (nearSupport_prod_injOn N γ').mono (Finset.coe_subset.mpr (Finset.powerset_mono.mpr hS))
  rw [hdiv_eq, Finset.sum_image hinj, nearPsi_prod_subset hS, hnorm_prod S Finset.Subset.rfl]
  have hinner : ∑ T ∈ S.powerset,
      nearPsi F N κ γ' (∏ P ∈ T, P) * (Polynomial.polyNorm (∏ P ∈ T, P) : ℝ) ^ nearSigma N κ =
      ∏ P ∈ S, (1 + nearPsiPrime F N κ P * (Polynomial.polyNorm P : ℝ) ^ nearSigma N κ) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hTS := Finset.mem_powerset.mp hT
    rw [nearPsi_prod_subset (hTS.trans hS), hnorm_prod T hTS, Finset.prod_mul_distrib]
  rw [hinner, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun P hP ↦ ?_
  have hp_pos := hnorm_pos P hP
  have hpow_ne : (Polynomial.polyNorm P : ℝ) ^ nearSigma N κ ≠ 0 :=
    (Real.rpow_pos_of_pos hp_pos _).ne'
  rw [Real.rpow_neg hp_pos.le]
  field_simp [hpow_ne]
  ring

/-- Exact Euler-product identity for $\mathcal{A}_{\mathcal{N}}$ (line 1036 of `version_2.tex`). -/
theorem nearAN_eq_prod (N : ℕ) (κ γ' : ℝ) :
    nearAN F N κ γ' =
      ∏ P ∈ nearPrimes F N γ',
        (1 + nearPsiPrime F N κ P ^ 2 +
          nearPsiPrime F N κ P * (Polynomial.polyNorm P : ℝ) ^ (-nearSigma N κ)) /
          (1 + nearPsiPrime F N κ P ^ 2) := by
  classical
  unfold nearAN
  rw [sum_nearSupport_psi_sq_eq_prod, nearSupport,
    Finset.sum_image (nearSupport_prod_injOn N γ')]
  have hnum : ∑ S ∈ (nearPrimes F N γ').powerset,
      (nearPsi F N κ γ' (∏ P ∈ S, P) /
        (Polynomial.polyNorm (∏ P ∈ S, P) : ℝ) ^ nearSigma N κ) *
        ∑ g ∈ Polynomial.monicDivisors (∏ P ∈ S, P),
          nearPsi F N κ γ' g * (Polynomial.polyNorm g : ℝ) ^ nearSigma N κ =
      ∏ P ∈ nearPrimes F N γ',
        (1 + nearPsiPrime F N κ P ^ 2 +
          nearPsiPrime F N κ P * (Polynomial.polyNorm P : ℝ) ^ (-nearSigma N κ)) := by
    rw [Finset.sum_congr rfl fun S hS ↦ nearSupport_inner_term_eq_prod (Finset.mem_powerset.mp hS),
      ← Finset.prod_one_add]
    refine Finset.prod_congr rfl fun P _ ↦ by ring
  rw [hnum, Finset.prod_div_distrib, div_eq_inv_mul]

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Lower bound `1 ≤ nearAN F N κ γ'` once `Real.log (Real.log N) > 1`. -/
theorem one_le_nearAN {N : ℕ} {κ γ' : ℝ} (hL₂ : 1 < Real.log (Real.log N)) :
    1 ≤ nearAN F N κ γ' := by
  rw [nearAN_eq_prod]
  refine one_le_prod_real _ _ fun P hP ↦ ?_
  have hψ : 0 < nearPsiPrime F N κ P := nearPsiPrime_pos hL₂ hP
  have hnorm : (0 : ℝ) < (Polynomial.polyNorm P : ℝ) := by
    exact_mod_cast Polynomial.polyNorm_pos_iff.mpr (mem_nearPrimes_monic_irreducible hP).1.ne_zero
  have hden : 0 < 1 + nearPsiPrime F N κ P ^ 2 := by positivity
  rw [one_le_div hden]
  have hterm : 0 ≤ nearPsiPrime F N κ P * (Polynomial.polyNorm P : ℝ) ^ (-nearSigma N κ) :=
    mul_nonneg hψ.le (Real.rpow_nonneg hnorm.le _)
  linarith

end Structure

/-! ### 3. Elementary Analytic, Harmonic, and Prime-Block Bounds -/

section Helpers

/-- Threshold `N₀` ensuring `N`, `ln N`, `ln₂ N`, `ln₃ N` exceed `max M 2`. -/
theorem exists_large_N (M : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (1 : ℝ) < (N : ℝ) ∧ 1 < Real.log N ∧ 1 < Real.log (Real.log N) ∧
        max M 2 ≤ Real.log (Real.log (Real.log N)) ∧
        Real.exp (Real.log (Real.log (Real.log N))) = Real.log (Real.log N) ∧
        Real.exp (Real.log (Real.log N)) = Real.log N ∧
        Real.exp (Real.log N) = (N : ℝ) := by
  set m : ℝ := max M 2
  refine ⟨Nat.ceil (Real.exp (Real.exp (Real.exp m))) + 1, fun N hN ↦ ?_⟩
  have hN_ge : Real.exp (Real.exp (Real.exp m)) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ N))
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hN_ge
  have hL₁_ge : Real.exp (Real.exp m) ≤ Real.log N :=
    (Real.le_log_iff_exp_le hN_pos).mpr hN_ge
  have hL₁_pos : 0 < Real.log N := lt_of_lt_of_le (Real.exp_pos _) hL₁_ge
  have hL₂_ge : Real.exp m ≤ Real.log (Real.log N) :=
    (Real.le_log_iff_exp_le hL₁_pos).mpr hL₁_ge
  have hL₂_pos : 0 < Real.log (Real.log N) := lt_of_lt_of_le (Real.exp_pos _) hL₂_ge
  have hL₃_ge : m ≤ Real.log (Real.log (Real.log N)) :=
    (Real.le_log_iff_exp_le hL₂_pos).mpr hL₂_ge
  have hm2 : 2 ≤ m := le_max_right M 2
  have hexp2 : (1 : ℝ) < Real.exp m := by
    linarith [Real.add_one_lt_exp (by linarith : m ≠ 0)]
  have hexp_exp2 : (1 : ℝ) < Real.exp (Real.exp m) := by
    linarith [Real.add_one_lt_exp (by linarith : Real.exp m ≠ 0)]
  have hexp_exp_exp2 : (1 : ℝ) < Real.exp (Real.exp (Real.exp m)) := by
    linarith [Real.add_one_lt_exp (by linarith : Real.exp (Real.exp m) ≠ 0)]
  exact ⟨by linarith, by linarith, by linarith, hL₃_ge,
    Real.exp_log hL₂_pos, Real.exp_log hL₁_pos, Real.exp_log hN_pos⟩

/-- Exact identity `(ln N)^(2 - 2σ) = ln N * exp(-2κ')` for `σ = nearSigma N κ'`. -/
theorem rpow_log_two_sub_two_sigma {N : ℕ} (hL₁ : 1 < Real.log N)
    (hL₂ : 0 < Real.log (Real.log N)) (κ' : ℝ) :
    (Real.log N) ^ (2 - 2 * nearSigma N κ') = Real.log N * Real.exp (-2 * κ') := by
  have h1 : 0 < Real.log N := by linarith
  rw [Real.rpow_def_of_pos h1, nearSigma]
  have h2 : Real.log (Real.log N) * (2 - 2 * (1 / 2 + κ' / Real.log (Real.log N))) =
      Real.log (Real.log N) + -2 * κ' := by
    field_simp [hL₂.ne']
    ring
  rw [h2, Real.exp_add, Real.exp_log h1]

/-- Elementary bound `ln x ≤ 2 √x` for `x > 0`. -/
theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [show x = Real.sqrt x ^ 2 from (Real.sq_sqrt hx.le).symm, Real.log_pow]; norm_num
  linarith

/-- Elementary decay bound `x^m * exp(-c x) ≤ (m+1)! / (c^(m+1) * x)`. -/
theorem pow_mul_exp_neg_le {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (m : ℕ) :
    x ^ m * Real.exp (-c * x) ≤ ((m + 1).factorial : ℝ) / (c ^ (m + 1) * x) := by
  have h1 := Real.pow_div_factorial_le_exp (c * x) (mul_nonneg hc.le hx.le) (m + 1)
  have hexp_pos : 0 < Real.exp (c * x) := Real.exp_pos _
  have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [mul_pow, pow_succ, div_le_iff₀ hfac_pos] at h1
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
  have hden : 0 < c ^ (m + 1) * x := mul_pos (pow_pos hc _) hx
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  calc x ^ m * (c ^ (m + 1) * x) = c ^ (m + 1) * (x ^ m * x) := by ring
    _ ≤ Real.exp (c * x) * ((m + 1).factorial : ℝ) := h1
    _ = ((m + 1).factorial : ℝ) * Real.exp (c * x) := mul_comm _ _

/-- Upper bound `∑_{k=1}^K 1/k ≤ ln K + 1`. -/
theorem sum_Icc_inv_le_log_add_one {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹ ≤ Real.log K + 1 := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
    have hstep : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(((m + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast; field_simp; ring
    linarith

/-- Lower bound `ln(K + 2) ≤ ∑_{k=1}^{K+1} 1/k`. -/
theorem log_add_two_le_sum_Icc_inv (K : ℕ) :
    Real.log ((K + 2 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (K + 1), ((k : ℝ))⁻¹ := by
  induction K with
  | zero =>
    simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, inv_one]
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢; linarith
  | succ m ih =>
    have hins : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp)]
    have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hm3_pos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm3_pos hm2_pos)
    rw [Real.log_div hm3_pos.ne' hm2_pos.ne'] at hlog
    have hstep : ((m + 3 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 = (((m + 2 : ℕ) : ℝ))⁻¹ := by
      push_cast; field_simp; ring
    linarith

/-- Elementary bound `∑_{k=1}^K 1/k^2 ≤ 2`. -/
theorem sum_Icc_inv_sq_le_two (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have hmain : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) ^ 2)⁻¹ ≤ 2 - ((m : ℝ))⁻¹ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((k : ℝ))⁻¹ - (((k + 1 : ℕ) : ℝ))⁻¹ := by
        have hdiff : ((k : ℝ))⁻¹ - (((k + 1 : ℕ) : ℝ))⁻¹ =
            ((k : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp; ring
        rw [hdiff]
        exact inv_anti₀ (mul_pos hk_pos hk1_pos) (by push_cast; nlinarith)
      linarith
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have hpos : (0 : ℝ) ≤ ((K : ℝ))⁻¹ := by positivity
    linarith [hmain K hK]

/-- Elementary bound `∑_{k=1}^K (ln k)/k^2 ≤ 4`. -/
theorem sum_Icc_log_div_sq_le_four (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) / (k : ℝ) ^ 2 ≤ 4 := by
  have hmain : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Icc 1 m, Real.log (k : ℝ) / (k : ℝ) ^ 2 ≤ 4 - 4 / Real.sqrt (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      have hsk1_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
      have hsk_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      have hdiff_sq : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (k : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt hk1_pos.le, Real.sq_sqrt hk_pos.le]; push_cast; ring
      have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) =
          ((k + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hk1_pos.le
      have hlog_le : Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
          2 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
        calc Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2
          _ ≤ (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (log_le_two_sqrt hk1_pos) (sq_nonneg _)
          _ = 2 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
              field_simp [hk1_pos.ne', hsk1_pos.ne']; nlinarith
      have htele : 2 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
          4 / Real.sqrt (k : ℝ) - 4 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        have hsum_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by positivity
        have hsub : 4 / Real.sqrt (k : ℝ) - 4 / Real.sqrt ((k + 1 : ℕ) : ℝ) =
            4 / (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) *
              (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ))) := by
          field_simp [hsk_pos.ne', hsk1_pos.ne', hsum_pos.ne']; nlinarith
        rw [hsub, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hsk_le hsk1_pos.le]
      linarith
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have hpos : 0 ≤ 4 / Real.sqrt (K : ℝ) := by positivity
    linarith [hmain K hK]

/-- Binomial tail bound `∑_{j ≤ ⌊Θ⌋} C(M, j) ≤ exp(Θ (ln(M/Θ) + 1))`. -/
theorem sum_choose_le_exp {M : ℕ} {Θ : ℝ} (hΘ : 0 < Θ) (hΘM : Θ ≤ (M : ℝ)) :
    ∑ j ∈ Finset.range (Nat.floor Θ + 1), (M.choose j : ℝ) ≤
      Real.exp (Θ * (Real.log ((M : ℝ) / Θ) + 1)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hΘ hΘM
  set x : ℝ := Θ / (M : ℝ)
  have hx_pos : 0 < x := div_pos hΘ hM_pos
  have hx_le : x ≤ 1 := (div_le_one hM_pos).mpr hΘM
  set t : ℕ := Nat.floor Θ
  have ht_le_Θ : (t : ℝ) ≤ Θ := Nat.floor_le hΘ.le
  have ht_le_M : t ≤ M := Nat.floor_le_of_le hΘM
  have hstep1 : x ^ t * ∑ j ∈ Finset.range (t + 1), (M.choose j : ℝ) ≤ Real.exp Θ := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range (t + 1), x ^ t * (M.choose j : ℝ)
      _ ≤ ∑ j ∈ Finset.range (t + 1), (M.choose j : ℝ) * x ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range] at hj; rw [mul_comm]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hx_pos.le hx_le (by omega)) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * x ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun j _ _ ↦ by positivity
      _ = (x + 1) ^ M := by
          rw [add_pow]; refine Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
      _ ≤ (Real.exp x) ^ M := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) M
      _ = Real.exp ((M : ℝ) * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp Θ := by rw [show (M : ℝ) * x = Θ from mul_div_cancel₀ Θ hM_pos.ne']
  have hinv : (x ^ t)⁻¹ = Real.exp ((t : ℝ) * Real.log ((M : ℝ) / Θ)) := by
    rw [← inv_pow, show x⁻¹ = (M : ℝ) / Θ by simp [x],
      Real.exp_nat_mul, Real.exp_log (div_pos hM_pos hΘ)]
  have hle_exp : ∑ j ∈ Finset.range (t + 1), (M.choose j : ℝ) ≤
      Real.exp ((t : ℝ) * Real.log ((M : ℝ) / Θ) + Θ) := by
    rw [Real.exp_add, ← hinv]
    exact (le_inv_mul_iff₀ (pow_pos hx_pos t)).mpr hstep1
  refine hle_exp.trans (Real.exp_le_exp.mpr ?_)
  have hlog_nn : 0 ≤ Real.log ((M : ℝ) / Θ) := Real.log_nonneg ((one_le_div hΘ).mpr hΘM)
  nlinarith

section PrimeBlockBounds

variable {F : Type*} [Field F] [Finite F]

/-- Degree offset bounds `k < d(P) - log_q(ln N ln₂ N) ≤ k + 1` on `nearBlockPrimes`. -/
theorem deg_sub_logb_bounds {N k : ℕ} (hL₁ : 1 < Real.log N)
    (hL₂ : 1 < Real.log (Real.log N)) {P : F[X]} (hP : P ∈ nearBlockPrimes F N k) :
    (k : ℝ) < (P.natDegree : ℝ) -
        Real.logb (Nat.card F) (Real.log N * Real.log (Real.log N)) ∧
      (P.natDegree : ℝ) - Real.logb (Nat.card F) (Real.log N * Real.log (Real.log N)) ≤
        (k : ℝ) + 1 := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  have hx0 : 0 ≤ Real.logb (Nat.card F) (Real.log N * Real.log (Real.log N)) :=
    (Real.logb_pos hq (by nlinarith)).le
  have hdeg := (Polynomial.mem_monicIrreduciblesFinset.mp hP).2.2
  have hfl : (nearBaseDeg F N : ℝ) ≤
      Real.logb (Nat.card F) (Real.log N * Real.log (Real.log N)) := Nat.floor_le hx0
  have hlt : Real.logb (Nat.card F) (Real.log N * Real.log (Real.log N)) <
      (nearBaseDeg F N : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [hdeg]; push_cast; constructor <;> linarith

/-- Norm bounds `q^k ln N ln₂ N < |P| ≤ q^{k+1} ln N ln₂ N` on `nearBlockPrimes`. -/
theorem polyNorm_nearBlockPrimes_bounds {N k : ℕ} (hL₁ : 1 < Real.log N)
    (hL₂ : 1 < Real.log (Real.log N)) {P : F[X]} (hP : P ∈ nearBlockPrimes F N k) :
    (Nat.card F : ℝ) ^ k * (Real.log N * Real.log (Real.log N)) < (Polynomial.polyNorm P : ℝ) ∧
      (Polynomial.polyNorm P : ℝ) ≤
        (Nat.card F : ℝ) ^ (k + 1) * (Real.log N * Real.log (Real.log N)) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  have hq0 : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hprod : 1 < Real.log N * Real.log (Real.log N) := by nlinarith
  set x : ℝ := Real.logb (Nat.card F) (Real.log N * Real.log (Real.log N))
  have hx0 : 0 ≤ x := (Real.logb_pos hq hprod).le
  have hqx : (Nat.card F : ℝ) ^ x = Real.log N * Real.log (Real.log N) :=
    Real.rpow_logb hq0 hq.ne' (by linarith)
  obtain ⟨hPm, _, hdeg⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hP
  have hnorm : (Polynomial.polyNorm P : ℝ) =
      (Nat.card F : ℝ) ^ ((nearBaseDeg F N + k + 1 : ℕ) : ℝ) := by
    rw [hPm.polyNorm, hdeg, Nat.cast_pow, Real.rpow_natCast]
  have hfl : (nearBaseDeg F N : ℝ) ≤ x := Nat.floor_le hx0
  have hlt : x < (nearBaseDeg F N : ℝ) + 1 := Nat.lt_floor_add_one x
  rw [hnorm]
  constructor
  · calc (Nat.card F : ℝ) ^ k * (Real.log N * Real.log (Real.log N))
      _ = (Nat.card F : ℝ) ^ ((k : ℝ) + x) := by
          rw [Real.rpow_add hq0, Real.rpow_natCast, hqx]
      _ < (Nat.card F : ℝ) ^ ((nearBaseDeg F N + k + 1 : ℕ) : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hq (by push_cast; linarith)
  · calc (Nat.card F : ℝ) ^ ((nearBaseDeg F N + k + 1 : ℕ) : ℝ)
      _ ≤ (Nat.card F : ℝ) ^ (((k + 1 : ℕ) : ℝ) + x) :=
          Real.rpow_le_rpow_of_exponent_le hq.le (by push_cast; linarith)
      _ = (Nat.card F : ℝ) ^ (k + 1) * (Real.log N * Real.log (Real.log N)) := by
          rw [Real.rpow_add hq0, Real.rpow_natCast, hqx]

/-- Cardinality upper bound `|P_k| ≤ (ln q) q^{k+1} ln N` on `nearBlockPrimes`. -/
theorem card_nearBlockPrimes_le {N k : ℕ} (hL₁ : 1 < Real.log N)
    (hL₂ : 1 < Real.log (Real.log N)) :
    ((nearBlockPrimes F N k).card : ℝ) ≤
      Real.log (Nat.card F) * (Nat.card F : ℝ) ^ (k + 1) * Real.log N := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  have hq0 : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  have hprod : 1 < Real.log N * Real.log (Real.log N) := by nlinarith
  set m : ℕ := nearBaseDeg F N + k + 1
  have hm1 : 1 ≤ m := by omega
  have hcard : ((nearBlockPrimes F N k).card : ℝ) ≤ (Nat.card F : ℝ) ^ m / (m : ℝ) := by
    rw [nearBlockPrimes, Polynomial.card_monicIrreduciblesFinset]
    exact Polynomial.monicIrreducibleCount_le_div hm1
  set x : ℝ := Real.logb (Nat.card F) (Real.log N * Real.log (Real.log N))
  have hqx : (Nat.card F : ℝ) ^ x = Real.log N * Real.log (Real.log N) :=
    Real.rpow_logb hq0 hq.ne' (by linarith)
  have hfl : (nearBaseDeg F N : ℝ) ≤ x := Nat.floor_le (Real.logb_pos hq hprod).le
  have hlt : x < (nearBaseDeg F N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hqm : (Nat.card F : ℝ) ^ m ≤
      (Nat.card F : ℝ) ^ (k + 1) * (Real.log N * Real.log (Real.log N)) := by
    calc (Nat.card F : ℝ) ^ m = (Nat.card F : ℝ) ^ (m : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (Nat.card F : ℝ) ^ (((k + 1 : ℕ) : ℝ) + x) :=
          Real.rpow_le_rpow_of_exponent_le hq.le (by simp only [m]; push_cast; linarith)
      _ = (Nat.card F : ℝ) ^ (k + 1) * (Real.log N * Real.log (Real.log N)) := by
          rw [Real.rpow_add hq0, Real.rpow_natCast, hqx]
  have hm_gt : Real.log (Real.log N) / Real.log (Nat.card F) < (m : ℝ) := by
    have hL₃ : 0 < Real.log (Real.log (Real.log N)) := Real.log_pos hL₂
    have hx_eq : x = (Real.log (Real.log N) + Real.log (Real.log (Real.log N))) /
        Real.log (Nat.card F) := by
      dsimp only [x, Real.logb]; rw [Real.log_mul (by linarith) (by linarith)]
    have h1 : Real.log (Real.log N) / Real.log (Nat.card F) < x := by
      rw [hx_eq]; exact div_lt_div_of_pos_right (by linarith) hlq
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc Real.log (Real.log N) / Real.log (Nat.card F) < x := h1
      _ < (m : ℝ) := by simp only [m]; push_cast; linarith
  have hden_pos : 0 < Real.log (Real.log N) / Real.log (Nat.card F) := div_pos (by linarith) hlq
  calc ((nearBlockPrimes F N k).card : ℝ)
    _ ≤ (Nat.card F : ℝ) ^ m / (m : ℝ) := hcard
    _ ≤ ((Nat.card F : ℝ) ^ (k + 1) * (Real.log N * Real.log (Real.log N))) /
        (Real.log (Real.log N) / Real.log (Nat.card F)) :=
        div_le_div₀ (by positivity) hqm hden_pos hm_gt.le
    _ = Real.log (Nat.card F) * (Nat.card F : ℝ) ^ (k + 1) * Real.log N := by
        field_simp [hlq.ne', (by linarith : Real.log (Real.log N) ≠ 0)]

end PrimeBlockBounds

end Helpers

end Papers.arxiv_2609_18452
