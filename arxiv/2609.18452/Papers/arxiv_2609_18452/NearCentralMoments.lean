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

public import PaperLib.NumberTheory.FunctionField.PrimePolyAsymptotics
public import PaperLib.NumberTheory.FunctionField.QuadraticCharSum
public import PaperLib.NumberTheory.FunctionField.QuadraticLFunction
public import Papers.arxiv_2609_18452.NearCentralDefs
public import Papers.arxiv_2609_18452.NearCentralResonator
public import Papers.arxiv_2609_18452.NearCentralLemmas

import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Near-Central Resonance Moments and Moment Bounds (Section 5.2)

Defines the near-central resonator and moments (`nearResonator`, `nearS1`,
`nearS2`, `nearS21`, `nearS22`) for Section 5.2 of Hossain (`arXiv:2609.18452v2`),
proves the approximate functional equation split (`nearS2_eq_add`), and establishes
the Weil-bound lower bound `nearS2 / nearS1 ≥ (1 / 5) * nearAN` (`nearS2_div_nearS1_ge`).

## Main declarations

* `nearResonator`, `nearResonator_def`, `nearS1`, `nearS1_def`, `nearS1_nonneg`,
  `nearS2`, `nearS2_def`, `nearS21`, `nearS21_def`, `nearS22`, `nearS22_def`.
* `nearS2_eq_add`, `nearS2_div_nearS1_le_sup'`, `nearS2_div_nearS1_le_max`.
* `nearS2_ge`, `abs_nearS1_sub_le`, `nearS2_div_nearS1_ge`.
-/

namespace Papers.arxiv_2609_18452

open Polynomial

public section

/-! ### 1. Near-Central Resonance Definitions and Approximate Functional Equation Split -/

section NearResonanceDefs

/-- Near-central resonator $\mathbf{R}_P = \sum_{H \in \mathcal{R}} \psi(H) \chi_P(H)$
(Section 5.2, line 1387 of `version_2.tex`). -/
@[expose] noncomputable def nearResonator (F : Type*) [Field F] [Finite F]
    (N : ℕ) (κ' a' γ' : ℝ) (P : F[X]) : ℝ :=
  ∑ H ∈ nearResonatorSet F N κ' a' γ',
    nearPsi F N κ' γ' H * (Polynomial.quadChar P H : ℝ)

/-- Unfolding identity for `nearResonator`. -/
theorem nearResonator_def (F : Type*) [Field F] [Finite F]
    (N : ℕ) (κ' a' γ' : ℝ) (P : F[X]) :
    nearResonator F N κ' a' γ' P =
      ∑ H ∈ nearResonatorSet F N κ' a' γ',
        nearPsi F N κ' γ' H * (Polynomial.quadChar P H : ℝ) := rfl

/-- First near-central resonance moment $\mathbf{S}_1 = \sum_{P \in \mathcal{P}_{2g+1}}
\mathbf{R}_P^2$ (line 1394 of `version_2.tex`). -/
@[expose] noncomputable def nearS1 (F : Type*) [Field F] [Finite F]
    (g N : ℕ) (κ' a' γ' : ℝ) : ℝ :=
  ∑ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
    nearResonator F N κ' a' γ' P ^ 2

/-- Unfolding identity for `nearS1`. -/
theorem nearS1_def (F : Type*) [Field F] [Finite F] (g N : ℕ) (κ' a' γ' : ℝ) :
    nearS1 F g N κ' a' γ' =
      ∑ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
        nearResonator F N κ' a' γ' P ^ 2 := rfl

/-- Second near-central resonance moment $\mathbf{S}_2 = \sum_{P \in \mathcal{P}_{2g+1}}
L(\sigma, \chi_P) \mathbf{R}_P^2$ with $\sigma = \text{nearSigma } N \, \kappa'$
(line 1397 of `version_2.tex`). -/
@[expose] noncomputable def nearS2 (F : Type*) [Field F] [Finite F]
    (g N : ℕ) (κ' a' γ' : ℝ) : ℝ :=
  ∑ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
    Polynomial.quadLFunctionReal P (nearSigma N κ') * nearResonator F N κ' a' γ' P ^ 2

/-- Unfolding identity for `nearS2`. -/
theorem nearS2_def (F : Type*) [Field F] [Finite F] (g N : ℕ) (κ' a' γ' : ℝ) :
    nearS2 F g N κ' a' γ' =
      ∑ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
        Polynomial.quadLFunctionReal P (nearSigma N κ') *
          nearResonator F N κ' a' γ' P ^ 2 := rfl

/-- Direct half-sum $\mathbf{S}_{21}$ from the approximate functional equation for
$L(\sigma, \chi_P)$ (lines 1417–1422 of `version_2.tex`). -/
@[expose] noncomputable def nearS21 (F : Type*) [Field F] [Finite F]
    (g N : ℕ) (κ' a' γ' : ℝ) : ℝ :=
  ∑ M ∈ nearResonatorSet F N κ' a' γ',
    ∑ N₁ ∈ nearResonatorSet F N κ' a' γ',
      ∑ K ∈ Polynomial.monicPolysLeNatDegree F g,
        ((nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) /
          (Polynomial.polyNorm K : ℝ) ^ nearSigma N κ') *
          ∑ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
            (Polynomial.quadChar P (K * M * N₁) : ℝ)

/-- Unfolding identity for `nearS21`. -/
theorem nearS21_def (F : Type*) [Field F] [Finite F] (g N : ℕ) (κ' a' γ' : ℝ) :
    nearS21 F g N κ' a' γ' =
      ∑ M ∈ nearResonatorSet F N κ' a' γ',
        ∑ N₁ ∈ nearResonatorSet F N κ' a' γ',
          ∑ K ∈ Polynomial.monicPolysLeNatDegree F g,
            ((nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) /
              (Polynomial.polyNorm K : ℝ) ^ nearSigma N κ') *
              ∑ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
                (Polynomial.quadChar P (K * M * N₁) : ℝ) := rfl

/-- Dual half-sum $\mathbf{S}_{22}$ from the approximate functional equation for
$L(\sigma, \chi_P)$ (lines 1424–1432 of `version_2.tex`). -/
@[expose] noncomputable def nearS22 (F : Type*) [Field F] [Finite F]
    (g N : ℕ) (κ' a' γ' : ℝ) : ℝ :=
  (Nat.card F : ℝ) ^ ((g : ℝ) * (1 - 2 * nearSigma N κ')) *
    ∑ M ∈ nearResonatorSet F N κ' a' γ',
      ∑ N₁ ∈ nearResonatorSet F N κ' a' γ',
        ∑ K ∈ Polynomial.monicPolysLeNatDegree F (g - 1),
          ((nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) /
            (Polynomial.polyNorm K : ℝ) ^ (1 - nearSigma N κ')) *
            ∑ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
              (Polynomial.quadChar P (K * M * N₁) : ℝ)

/-- Unfolding identity for `nearS22`. -/
theorem nearS22_def (F : Type*) [Field F] [Finite F] (g N : ℕ) (κ' a' γ' : ℝ) :
    nearS22 F g N κ' a' γ' =
      (Nat.card F : ℝ) ^ ((g : ℝ) * (1 - 2 * nearSigma N κ')) *
        ∑ M ∈ nearResonatorSet F N κ' a' γ',
          ∑ N₁ ∈ nearResonatorSet F N κ' a' γ',
            ∑ K ∈ Polynomial.monicPolysLeNatDegree F (g - 1),
              ((nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) /
                (Polynomial.polyNorm K : ℝ) ^ (1 - nearSigma N κ')) *
                ∑ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
                  (Polynomial.quadChar P (K * M * N₁) : ℝ) := rfl

private lemma monicIrreduciblesFinset_odd_nonempty (F : Type*) [Field F] [Finite F] (g : ℕ) :
    (Polynomial.monicIrreduciblesFinset F (2 * g + 1)).Nonempty := by
  rw [← Finset.card_pos, Polynomial.card_monicIrreduciblesFinset]
  exact Polynomial.monicIrreducibleCount_pos F (by omega)

/-- `nearS1 F g N κ' a' γ'` is always nonnegative. -/
theorem nearS1_nonneg {F : Type*} [Field F] [Finite F] (g N : ℕ) (κ' a' γ' : ℝ) :
    0 ≤ nearS1 F g N κ' a' γ' := by
  rw [nearS1_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sum_poly_approx_mul_nearResonator_sq {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (g dMax N : ℕ) (κ' a' γ' s : ℝ) :
    ∑ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
        (∑ K ∈ Polynomial.monicPolysLeNatDegree F dMax,
          (Polynomial.quadChar P K : ℝ) / (Polynomial.polyNorm K : ℝ) ^ s) *
          nearResonator F N κ' a' γ' P ^ 2 =
      ∑ M ∈ nearResonatorSet F N κ' a' γ',
        ∑ N₁ ∈ nearResonatorSet F N κ' a' γ',
          ∑ K ∈ Polynomial.monicPolysLeNatDegree F dMax,
            ((nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) /
              (Polynomial.polyNorm K : ℝ) ^ s) *
              ∑ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
                (Polynomial.quadChar P (K * M * N₁) : ℝ) := by
  have hterm : ∀ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
      (∑ K ∈ Polynomial.monicPolysLeNatDegree F dMax,
        (Polynomial.quadChar P K : ℝ) / (Polynomial.polyNorm K : ℝ) ^ s) *
        nearResonator F N κ' a' γ' P ^ 2 =
      ∑ M ∈ nearResonatorSet F N κ' a' γ',
        ∑ N₁ ∈ nearResonatorSet F N κ' a' γ',
          ∑ K ∈ Polynomial.monicPolysLeNatDegree F dMax,
            ((nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) /
              (Polynomial.polyNorm K : ℝ) ^ s) *
              (Polynomial.quadChar P (K * M * N₁) : ℝ) := fun P hP ↦ by
    have hPm := (Polynomial.mem_monicIrreduciblesFinset.mp hP).1
    rw [nearResonator_def, sq, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun N₁ _ ↦ Finset.sum_congr rfl fun K _ ↦ ?_
    rw [Polynomial.quadChar_mul_right h2 hPm, Polynomial.quadChar_mul_right h2 hPm, Int.cast_mul,
      Int.cast_mul]
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun N₁ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun K _ ↦ by rw [← Finset.mul_sum]

/-- Exact approximate-functional-equation split `nearS2 = nearS21 + nearS22` for odd-characteristic
`F` and `1 ≤ g` (`\label{S2=S21+S22}`, line 1432 of `version_2.tex`). -/
theorem nearS2_eq_add {F : Type*} [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {g : ℕ} (hg : 1 ≤ g) (N : ℕ) (κ' a' γ' : ℝ) :
    nearS2 F g N κ' a' γ' = nearS21 F g N κ' a' γ' + nearS22 F g N κ' a' γ' := by
  set σ : ℝ := nearSigma N κ'
  have hfe : ∀ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
      Polynomial.quadLFunctionReal P σ * nearResonator F N κ' a' γ' P ^ 2 =
        (∑ K ∈ Polynomial.monicPolysLeNatDegree F g,
          (Polynomial.quadChar P K : ℝ) / (Polynomial.polyNorm K : ℝ) ^ σ) *
          nearResonator F N κ' a' γ' P ^ 2 +
        (Nat.card F : ℝ) ^ ((g : ℝ) * (1 - 2 * σ)) *
          ((∑ K ∈ Polynomial.monicPolysLeNatDegree F (g - 1),
            (Polynomial.quadChar P K : ℝ) / (Polynomial.polyNorm K : ℝ) ^ (1 - σ)) *
            nearResonator F N κ' a' γ' P ^ 2) := fun P hP ↦ by
    obtain ⟨hPm, hPi, hPdeg⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hP
    rw [Polynomial.quadLFunctionReal_approx_fe_of_odd h2 hPm hPi hPdeg hg σ]
    ring
  rw [nearS2_def, Finset.sum_congr rfl hfe, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_poly_approx_mul_nearResonator_sq h2 g g N κ' a' γ' σ,
    sum_poly_approx_mul_nearResonator_sq h2 g (g - 1) N κ' a' γ' (1 - σ),
    nearS21_def, nearS22_def]

/-- Ratio bound against the maximum over `monicIrreduciblesFinset F (2 * g + 1)`
(line 1403 of `version_2.tex`): if `0 < nearS1`, then `nearS2 / nearS1 ≤ max |L(σ, χ_P)|`. -/
theorem nearS2_div_nearS1_le_sup' {F : Type*} [Field F] [Finite F] {g N : ℕ}
    {κ' a' γ' : ℝ} (hS1 : 0 < nearS1 F g N κ' a' γ')
    (hs : (Polynomial.monicIrreduciblesFinset F (2 * g + 1)).Nonempty) :
    nearS2 F g N κ' a' γ' / nearS1 F g N κ' a' γ' ≤
      (Polynomial.monicIrreduciblesFinset F (2 * g + 1)).sup' hs
        (fun P ↦ |Polynomial.quadLFunctionReal P (nearSigma N κ')|) := by
  set S := Polynomial.monicIrreduciblesFinset F (2 * g + 1)
  set M := S.sup' hs (fun P ↦ |Polynomial.quadLFunctionReal P (nearSigma N κ')|)
  have hle : nearS2 F g N κ' a' γ' ≤ M * nearS1 F g N κ' a' γ' := by
    rw [nearS2_def, nearS1_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun P hP ↦ ?_
    have hL : Polynomial.quadLFunctionReal P (nearSigma N κ') ≤ M :=
      (le_abs_self _).trans
        (Finset.le_sup' (fun Q ↦ |Polynomial.quadLFunctionReal Q (nearSigma N κ')|) hP)
    exact mul_le_mul_of_nonneg_right hL (sq_nonneg _)
  exact (div_le_iff₀ hS1).mpr hle

/-- Existential maximum extraction: if `0 < nearS1`, there exists
`P ∈ monicIrreduciblesFinset F (2 * g + 1)` with `nearS2 / nearS1 ≤ |L(σ, χ_P)|`. -/
theorem nearS2_div_nearS1_le_max {F : Type*} [Field F] [Finite F] {g N : ℕ}
    {κ' a' γ' : ℝ} (hS1 : 0 < nearS1 F g N κ' a' γ') :
    ∃ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
      nearS2 F g N κ' a' γ' / nearS1 F g N κ' a' γ' ≤
        |Polynomial.quadLFunctionReal P (nearSigma N κ')| := by
  set S := Polynomial.monicIrreduciblesFinset F (2 * g + 1)
  have hs : S.Nonempty := monicIrreduciblesFinset_odd_nonempty F g
  obtain ⟨P, hPS, hPmax⟩ := Finset.exists_mem_eq_sup' hs
    (fun Q ↦ |Polynomial.quadLFunctionReal Q (nearSigma N κ')|)
  exact ⟨P, hPS, (nearS2_div_nearS1_le_sup' hS1 hs).trans_eq hPmax⟩

end NearResonanceDefs

/-! ### 2. Structural Divisibility, Geometric Sums, and Moment Bounds -/

section NearMomentBounds

private lemma exists_dvd_of_irred_dvd_prod {F : Type*} [Field F] {P : F[X]} (hPi : Irreducible P)
    {S : Finset F[X]} (hd : P ∣ ∏ Q ∈ S, Q) : ∃ Q ∈ S, P ∣ Q := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hd
    exact (hPi.not_isUnit (isUnit_of_dvd_one hd)).elim
  | insert Q T hQT ih =>
    rw [Finset.prod_insert hQT] at hd
    rcases hPi.prime.dvd_or_dvd hd with hPQ | hPT
    · exact ⟨Q, Finset.mem_insert_self Q T, hPQ⟩
    · obtain ⟨R, hRT, hPR⟩ := ih hPT
      exact ⟨R, Finset.mem_insert_of_mem hRT, hPR⟩

private lemma mem_nearSupport_irred_deg_le {F : Type*} [Field F] [Finite F]
    {N : ℕ} {γ' : ℝ} {H P : F[X]} (hH : H ∈ nearSupport F N γ')
    (hPi : Irreducible P) (hPH : P ∣ H) :
    P.natDegree ≤ nearBaseDeg F N + nearKMax N γ' + 1 := by
  obtain ⟨S, hS, hSH⟩ := (nearSupport_bijective N γ').surjOn (Finset.mem_coe.mpr hH)
  rw [Finset.mem_coe, Finset.mem_powerset] at hS
  obtain ⟨Q, hQS, hPQ⟩ := exists_dvd_of_irred_dvd_prod hPi (hSH.symm ▸ hPH)
  have hQp : Q ∈ nearPrimes F N γ' := hS hQS
  obtain ⟨k, hk, hQk⟩ := mem_nearPrimes_iff.mp hQp
  rw [nearBlockPrimes_def, Polynomial.mem_monicIrreduciblesFinset] at hQk
  obtain ⟨_, hQi, hQdeg⟩ := hQk
  obtain ⟨c, hc⟩ := hPQ
  have hcu : IsUnit c := (hQi.isUnit_or_isUnit hc).resolve_left hPi.not_isUnit
  have hPdeg : P.natDegree = Q.natDegree := by
    rw [hc, Polynomial.natDegree_mul hPi.ne_zero hcu.ne_zero,
      Polynomial.natDegree_eq_zero_of_isUnit hcu, add_zero]
  have hk_le : k ≤ nearKMax N γ' := (Finset.mem_Icc.mp hk).2
  omega

private lemma mem_nearResonatorSet_irred_deg_lt {F : Type*} [Field F] [Finite F]
    {N g : ℕ} {κ' a' γ' : ℝ}
    (hdeg_lt : nearBaseDeg F N + nearKMax N γ' + 1 < 2 * g + 1)
    {M P : F[X]} (hM : M ∈ nearResonatorSet F N κ' a' γ')
    (hPi : Irreducible P) (hPM : P ∣ M) : P.natDegree < 2 * g + 1 :=
  (mem_nearSupport_irred_deg_le (mem_nearResonatorSet_iff.mp hM).1 hPi hPM).trans_lt hdeg_lt

private lemma sum_quadChar_sq_eq_card_of_no_prime_dvd {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) {g : ℕ} {A : F[X]}
    (hndvd : ∀ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1), ¬ P ∣ A) :
    ∑ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
        (Polynomial.quadChar P (A ^ 2) : ℝ) =
      (Polynomial.monicIrreducibleCount F (2 * g + 1) : ℝ) := by
  classical
  have hnat : ∑ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
      Polynomial.quadChar P (A ^ 2) =
      (Polynomial.monicIrreducibleCount F (2 * g + 1) : ℤ) := by
    rw [Polynomial.sum_quadChar_sq_eq_card_sub_dvd h2 A (2 * g + 1)]
    have hfilt : (Polynomial.monicIrreduciblesFinset F (2 * g + 1)).filter (· ∣ A) = ∅ :=
      Finset.filter_eq_empty_iff.mpr hndvd
    rw [hfilt, Finset.card_empty, Nat.cast_zero, sub_zero]
  exact_mod_cast hnat

private lemma isSquare_mul_iff_eq_of_monic_squarefree {F : Type*} [Field F] {M N : F[X]}
    (hMm : M.Monic) (hMs : Squarefree M) (hNm : N.Monic) (hNs : Squarefree N) :
    IsSquare (M * N) ↔ M = N := by
  classical
  refine ⟨fun ⟨A, hA⟩ ↦ ?_, fun h ↦ ⟨M, by rw [h]⟩⟩
  have hfac : ∀ P : F[X], Irreducible P → (P ∣ M ↔ P ∣ N) := fun P hPi ↦ by
    have hsym : ∀ X Y : F[X], X.Monic → Squarefree X → Y.Monic → X * Y = A * A →
        P ∣ X → P ∣ Y := fun X Y _ hXs _ hXY hPX ↦ by
      by_contra hPY
      have hPA : P ∣ A :=
        (hPi.prime.dvd_or_dvd (hXY ▸ hPX.trans (dvd_mul_right _ _))).elim id id
      have hPP : P * P ∣ X * Y := hXY ▸ mul_dvd_mul hPA hPA
      have hcop : IsCoprime (P * P) Y :=
        let hc := hPi.coprime_iff_not_dvd.mpr hPY; hc.mul_left hc
      exact hPi.not_isUnit (hXs P (hcop.dvd_of_dvd_mul_right hPP))
    exact ⟨hsym M N hMm hMs hNm hA, hsym N M hNm hNs hMm (mul_comm M N ▸ hA)⟩
  have hnf : UniqueFactorizationMonoid.normalizedFactors M =
      UniqueFactorizationMonoid.normalizedFactors N := by
    refine (Multiset.Nodup.ext
      ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hMm.ne_zero).mp hMs)
      ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hNm.ne_zero).mp hNs)).mpr
      fun P ↦ ?_
    rw [Polynomial.mem_normalizedFactors_iff hMm.ne_zero,
      Polynomial.mem_normalizedFactors_iff hNm.ne_zero]
    exact and_congr_right fun hPi ↦ and_congr_right fun _ ↦ hfac P hPi
  have h1 := Polynomial.leadingCoeff_mul_prod_normalizedFactors M
  have h2 := Polynomial.leadingCoeff_mul_prod_normalizedFactors N
  rw [hMm.leadingCoeff, map_one, one_mul] at h1
  rw [hNm.leadingCoeff, map_one, one_mul] at h2
  rw [← h1, ← h2, hnf]

private lemma sum_monicPolysLeNatDegree_inv_sqrt_le (F : Type*) [Field F] [Finite F]
    (dMax : ℕ) :
    ∑ K ∈ Polynomial.monicPolysLeNatDegree F dMax,
        ((Polynomial.polyNorm K : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤
      (Real.sqrt (Nat.card F) / (Real.sqrt (Nat.card F) - 1)) *
        (Nat.card F : ℝ) ^ ((dMax : ℝ) / 2) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  set r : ℝ := Real.sqrt (Nat.card F)
  have hr1 : 1 < r := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hr_eq : ∀ d : ℕ, r ^ d = (Nat.card F : ℝ) ^ ((d : ℝ) / 2) := fun d ↦ by
    dsimp only [r]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
    congr 1; ring
  have hslice : ∀ d : ℕ,
      ∑ K ∈ Polynomial.monicPolysOfNatDegree F d,
        ((Polynomial.polyNorm K : ℝ) ^ (1 / 2 : ℝ))⁻¹ = r ^ d := fun d ↦ by
    have hcongr : ∑ K ∈ Polynomial.monicPolysOfNatDegree F d,
        ((Polynomial.polyNorm K : ℝ) ^ (1 / 2 : ℝ))⁻¹ =
        ∑ _K ∈ Polynomial.monicPolysOfNatDegree F d,
          ((Nat.card F : ℝ) ^ ((d : ℝ) / 2))⁻¹ :=
      Finset.sum_congr rfl fun K hK ↦ by
        obtain ⟨hKm, hKd⟩ := (Polynomial.mem_monicPolysOfNatDegree d).mp hK
        rw [hKm.polyNorm, hKd, Nat.cast_pow, ← Real.rpow_natCast (Nat.card F : ℝ) d,
          ← Real.rpow_mul hq_pos.le]
        congr 2; ring
    rw [hcongr, Finset.sum_const, Polynomial.card_monicPolysOfNatDegree, nsmul_eq_mul,
      Nat.cast_pow, ← Real.rpow_natCast (Nat.card F : ℝ) d,
      ← Real.rpow_neg hq_pos.le, ← Real.rpow_add hq_pos, hr_eq d]
    congr 1; ring
  rw [Polynomial.sum_monicPolysLeNatDegree, Finset.sum_congr rfl fun d _ ↦ hslice d,
    geom_sum_eq hr1.ne']
  have h1r : 0 < r - 1 := by linarith
  calc (r ^ (dMax + 1) - 1) / (r - 1)
      ≤ r ^ (dMax + 1) / (r - 1) := div_le_div_of_nonneg_right (by linarith) h1r.le
    _ = (r / (r - 1)) * r ^ dMax := by rw [pow_succ']; ring
    _ = (r / (r - 1)) * (Nat.card F : ℝ) ^ ((dMax : ℝ) / 2) := by rw [hr_eq dMax]

private lemma sum_monicPolysLeNatDegree_inv_rpow_le (F : Type*) [Field F] [Finite F]
    {σ : ℝ} (hσ : 1 / 2 ≤ σ) (dMax : ℕ) :
    ∑ K ∈ Polynomial.monicPolysLeNatDegree F dMax,
        ((Polynomial.polyNorm K : ℝ) ^ σ)⁻¹ ≤
      (Real.sqrt (Nat.card F) / (Real.sqrt (Nat.card F) - 1)) *
        (Nat.card F : ℝ) ^ ((dMax : ℝ) / 2) := by
  refine (Finset.sum_le_sum fun K hK ↦ ?_).trans (sum_monicPolysLeNatDegree_inv_sqrt_le F dMax)
  obtain ⟨hKm, _⟩ := (Polynomial.mem_monicPolysLeNatDegree dMax).mp hK
  have hnorm_ge1 : (1 : ℝ) ≤ (Polynomial.polyNorm K : ℝ) := by
    exact_mod_cast Polynomial.one_le_polyNorm hKm.ne_zero
  exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_le_rpow_of_exponent_le hnorm_ge1 hσ)

private lemma rpow_mul_sum_monicPolysLeNatDegree_inv_one_sub_le (F : Type*) [Field F] [Finite F]
    {σ : ℝ} (hσ : 1 / 2 ≤ σ) {g : ℕ} (hg : 1 ≤ g) :
    (Nat.card F : ℝ) ^ ((g : ℝ) * (1 - 2 * σ)) *
        ∑ K ∈ Polynomial.monicPolysLeNatDegree F (g - 1),
          ((Polynomial.polyNorm K : ℝ) ^ (1 - σ))⁻¹ ≤
      (Real.sqrt (Nat.card F) / (Real.sqrt (Nat.card F) - 1)) *
        (Nat.card F : ℝ) ^ ((g : ℝ) / 2) := by
  have hq1 : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq0 : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  set q : ℝ := (Nat.card F : ℝ)
  set r : ℝ := q ^ σ
  have hr_ge : Real.sqrt q ≤ r := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hq1.le hσ
  have hsq1 : 1 < Real.sqrt q := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hr1 : 1 < r := lt_of_lt_of_le hsq1 hr_ge
  have hslice : ∀ d : ℕ,
      ∑ K ∈ Polynomial.monicPolysOfNatDegree F d,
        ((Polynomial.polyNorm K : ℝ) ^ (1 - σ))⁻¹ = r ^ d := fun d ↦ by
    have hcongr : ∑ K ∈ Polynomial.monicPolysOfNatDegree F d,
        ((Polynomial.polyNorm K : ℝ) ^ (1 - σ))⁻¹ =
        ∑ _K ∈ Polynomial.monicPolysOfNatDegree F d, (q ^ ((d : ℝ) * (σ - 1))) :=
      Finset.sum_congr rfl fun K hK ↦ by
        obtain ⟨hKm, hKd⟩ := (Polynomial.mem_monicPolysOfNatDegree d).mp hK
        rw [hKm.polyNorm, hKd, Nat.cast_pow, ← Real.rpow_natCast q d, ← Real.rpow_mul hq0.le,
          ← Real.rpow_neg hq0.le]
        congr 1; ring
    rw [hcongr, Finset.sum_const, Polynomial.card_monicPolysOfNatDegree, nsmul_eq_mul,
      Nat.cast_pow, ← Real.rpow_natCast q d, ← Real.rpow_add hq0, ← Real.rpow_natCast r d,
      show r = q ^ σ from rfl, ← Real.rpow_mul hq0.le]
    congr 1; ring
  have hg_eq : (g - 1) + 1 = g := by omega
  have hsum_le : ∑ K ∈ Polynomial.monicPolysLeNatDegree F (g - 1),
      ((Polynomial.polyNorm K : ℝ) ^ (1 - σ))⁻¹ ≤
      (q ^ ((g : ℝ) * σ)) / (Real.sqrt q - 1) := by
    rw [Polynomial.sum_monicPolysLeNatDegree, Finset.sum_congr rfl fun d _ ↦ hslice d, hg_eq,
      geom_sum_eq hr1.ne']
    have hrg : r ^ g = q ^ ((g : ℝ) * σ) := by
      dsimp only [r]; rw [← Real.rpow_natCast (q ^ σ) g, ← Real.rpow_mul hq0.le]; ring_nf
    rw [hrg]
    calc (q ^ ((g : ℝ) * σ) - 1) / (r - 1)
        ≤ q ^ ((g : ℝ) * σ) / (r - 1) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ q ^ ((g : ℝ) * σ) / (Real.sqrt q - 1) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hq0.le _) (by linarith) (by linarith)
  have hpow_le : q ^ ((g : ℝ) * (1 - 2 * σ)) * q ^ ((g : ℝ) * σ) ≤ q ^ ((g : ℝ) / 2) := by
    rw [← Real.rpow_add hq0]
    refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
    have hg0 : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
    nlinarith
  have h1sq : 1 ≤ Real.sqrt q := hsq1.le
  calc q ^ ((g : ℝ) * (1 - 2 * σ)) *
        ∑ K ∈ Polynomial.monicPolysLeNatDegree F (g - 1),
          ((Polynomial.polyNorm K : ℝ) ^ (1 - σ))⁻¹
      ≤ q ^ ((g : ℝ) * (1 - 2 * σ)) * (q ^ ((g : ℝ) * σ) / (Real.sqrt q - 1)) :=
        mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hq0.le _)
    _ = (1 / (Real.sqrt q - 1)) * (q ^ ((g : ℝ) * (1 - 2 * σ)) * q ^ ((g : ℝ) * σ)) := by ring
    _ ≤ (Real.sqrt q / (Real.sqrt q - 1)) * q ^ ((g : ℝ) / 2) :=
        mul_le_mul (div_le_div_of_nonneg_right h1sq (by linarith)) hpow_le
          (mul_nonneg (Real.rpow_nonneg hq0.le _) (Real.rpow_nonneg hq0.le _))
          (div_nonneg (Real.sqrt_nonneg _) (by linarith))

private lemma sq_sum_nearPsi_le {F : Type*} [Field F] [Finite F]
    (R : Finset F[X]) (N : ℕ) (κ' γ' : ℝ) :
    (∑ H ∈ R, nearPsi F N κ' γ' H) ^ 2 ≤
      (R.card : ℝ) * ∑ H ∈ R, nearPsi F N κ' γ' H ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ ↦ (1 : ℝ)) (nearPsi F N κ' γ')
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h

private lemma restricted_sum_le_diag_nearS21 {F : Type*} [Field F] [Finite F]
    [∀ P : F[X], Decidable (IsSquare P)]
    {g N : ℕ} {κ' a' γ' : ℝ}
    (hL₂ : 1 < Real.log (Real.log (N : ℝ)))
    (hlogN_le_g : Real.logb (Nat.card F) N ≤ (g : ℝ)) :
    let R := nearResonatorSet F N κ' a' γ'
    let σ := nearSigma N κ'
    ∑ f ∈ R, (nearPsi F N κ' γ' f / (Polynomial.polyNorm f : ℝ) ^ σ) *
        ∑ M ∈ (Polynomial.monicDivisors f).filter
            (fun M ↦ (f.natDegree : ℝ) - 1 * Real.logb (Nat.card F) N < (M.natDegree : ℝ)),
          nearPsi F N κ' γ' M * (Polynomial.polyNorm M : ℝ) ^ σ ≤
      ∑ M ∈ R, ∑ N₁ ∈ R,
        ∑ K ∈ (Polynomial.monicPolysLeNatDegree F g).filter (fun K ↦ IsSquare (K * M * N₁)),
          nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁ / (Polynomial.polyNorm K : ℝ) ^ σ := by
  intro R σ
  have hterm_nn : ∀ M N₁ K : F[X],
      0 ≤ nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁ / (Polynomial.polyNorm K : ℝ) ^ σ :=
    fun M N₁ K ↦ div_nonneg (mul_nonneg (nearPsi_nonneg hL₂ M) (nearPsi_nonneg hL₂ N₁))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hinner : ∀ f ∈ R,
      (nearPsi F N κ' γ' f / (Polynomial.polyNorm f : ℝ) ^ σ) *
          ∑ M ∈ (Polynomial.monicDivisors f).filter
              (fun M ↦ (f.natDegree : ℝ) - 1 * Real.logb (Nat.card F) N < (M.natDegree : ℝ)),
            nearPsi F N κ' γ' M * (Polynomial.polyNorm M : ℝ) ^ σ ≤
        ∑ M ∈ R, ∑ K ∈ (Polynomial.monicPolysLeNatDegree F g).filter
            (fun K ↦ IsSquare (K * M * f)),
          nearPsi F N κ' γ' M * nearPsi F N κ' γ' f / (Polynomial.polyNorm K : ℝ) ^ σ := by
    intro f hf
    have hfm : f.Monic := (nearResonatorSet_monic_squarefree hf).1
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun M hM ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun M hM ↦ mem_nearResonatorSet_of_dvd hf (Finset.mem_filter.mp hM).1)
        fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hterm_nn _ _ _)
    obtain ⟨hMdiv, hMdeg⟩ := Finset.mem_filter.mp hM
    obtain ⟨hMm, hdvd⟩ := (Polynomial.mem_monicDivisors_of_ne_zero hfm.ne_zero).mp hMdiv
    let K : F[X] := f /ₘ M
    have hmod : f %ₘ M = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hMm).mpr hdvd
    have hMK : M * K = f := by
      have h := Polynomial.modByMonic_add_div f M
      rw [hmod, zero_add] at h
      exact h
    have hKM : K * M = f := (mul_comm K M).trans hMK
    have hKm : K.Monic := hMm.of_mul_monic_left (hMK.symm ▸ hfm)
    have hdeg_add : M.natDegree + K.natDegree = f.natDegree := by
      rw [← hMm.natDegree_mul hKm, hMK]
    have hK_deg : K.natDegree ≤ g := by
      have h1 : (K.natDegree : ℝ) < Real.logb (Nat.card F) N := by
        have hcast : (M.natDegree : ℝ) + (K.natDegree : ℝ) = (f.natDegree : ℝ) := by
          exact_mod_cast hdeg_add
        linarith
      exact_mod_cast (h1.trans_le hlogN_le_g).le
    have hK_sq : IsSquare (K * M * f) := ⟨f, by rw [hKM]⟩
    have hK_mem :
        K ∈ (Polynomial.monicPolysLeNatDegree F g).filter (fun K' ↦ IsSquare (K' * M * f)) :=
      Finset.mem_filter.mpr ⟨(Polynomial.mem_monicPolysLeNatDegree g).mpr ⟨hKm, hK_deg⟩, hK_sq⟩
    have hnorm_K : (0 : ℝ) < (Polynomial.polyNorm K : ℝ) ^ σ :=
      Real.rpow_pos_of_pos (by exact_mod_cast Polynomial.polyNorm_pos_iff.mpr hKm.ne_zero) _
    have hnorm_M : (0 : ℝ) < (Polynomial.polyNorm M : ℝ) ^ σ :=
      Real.rpow_pos_of_pos (by exact_mod_cast Polynomial.polyNorm_pos_iff.mpr hMm.ne_zero) _
    have hnorm_f : (Polynomial.polyNorm f : ℝ) ^ σ =
        (Polynomial.polyNorm K : ℝ) ^ σ * (Polynomial.polyNorm M : ℝ) ^ σ := by
      rw [← hKM, Polynomial.polyNorm_mul, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have heq : (nearPsi F N κ' γ' f / (Polynomial.polyNorm f : ℝ) ^ σ) *
          (nearPsi F N κ' γ' M * (Polynomial.polyNorm M : ℝ) ^ σ) =
        nearPsi F N κ' γ' M * nearPsi F N κ' γ' f / (Polynomial.polyNorm K : ℝ) ^ σ := by
      rw [hnorm_f]
      field_simp [hnorm_K.ne', hnorm_M.ne']
    rw [heq]
    exact Finset.single_le_sum (fun K' _ ↦ hterm_nn M f K') hK_mem
  refine (Finset.sum_le_sum hinner).trans_eq ?_
  rw [Finset.sum_comm]

/-- Combined lower bound for `nearS2` (`\label{final lower S21}` + `\label{final lower S22}`,
lines 1513–1578 of `version_2.tex`). -/
theorem nearS2_ge {F : Type*} [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {g N : ℕ} (hg : 1 ≤ g) {κ' a' γ' D_R : ℝ}
    (hL₂ : 1 < Real.log (Real.log (N : ℝ)))
    (hσ : 1 / 2 ≤ nearSigma N κ')
    (hdeg_lt : nearBaseDeg F N + nearKMax N γ' + 1 < 2 * g + 1)
    (hlogN_le_g : Real.logb (Nat.card F) N ≤ (g : ℝ))
    (hD : ∀ H ∈ nearResonatorSet F N κ' a' γ', (H.natDegree : ℝ) ≤ D_R) :
    let R := nearResonatorSet F N κ' a' γ'
    let π := (Polynomial.monicIrreducibleCount F (2 * g + 1) : ℝ)
    let C_q := Real.sqrt (Nat.card F) / (Real.sqrt (Nat.card F) - 1)
    let E_g := 2 * ((g : ℝ) + 2 * D_R) *
      (Nat.card F : ℝ) ^ ((2 * g + 1 : ℝ) / 2) / (2 * g + 1)
    π * (∑ f ∈ R,
          (nearPsi F N κ' γ' f / (Polynomial.polyNorm f : ℝ) ^ nearSigma N κ') *
            ∑ M ∈ (Polynomial.monicDivisors f).filter
                (fun M ↦ (f.natDegree : ℝ) - 1 * Real.logb (Nat.card F) N < (M.natDegree : ℝ)),
              nearPsi F N κ' γ' M * (Polynomial.polyNorm M : ℝ) ^ nearSigma N κ') -
        2 * (R.card : ℝ) * (∑ H ∈ R, nearPsi F N κ' γ' H ^ 2) *
          (C_q * (Nat.card F : ℝ) ^ ((g : ℝ) / 2)) * E_g ≤
      nearS2 F g N κ' a' γ' := by
  classical
  dsimp only
  set R := nearResonatorSet F N κ' a' γ'
  set S_P := Polynomial.monicIrreduciblesFinset F (2 * g + 1)
  set π : ℝ := (Polynomial.monicIrreducibleCount F (2 * g + 1) : ℝ)
  set σ : ℝ := nearSigma N κ'
  set C_q : ℝ := Real.sqrt (Nat.card F) / (Real.sqrt (Nat.card F) - 1)
  set E_g : ℝ := 2 * ((g : ℝ) + 2 * D_R) *
    (Nat.card F : ℝ) ^ ((2 * g + 1 : ℝ) / 2) / (2 * g + 1)
  have hS_split : ∀ (dMax : ℕ) (hdMax : dMax ≤ g) (sExp : ℝ)
      {M N₁ : F[X]} (hM : M ∈ R) (hN₁ : N₁ ∈ R),
      π * (∑ K ∈ (Polynomial.monicPolysLeNatDegree F dMax).filter (fun K ↦ IsSquare (K * M * N₁)),
            (nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) / (Polynomial.polyNorm K : ℝ) ^ sExp) -
          (nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) *
            (∑ K ∈ Polynomial.monicPolysLeNatDegree F dMax,
              ((Polynomial.polyNorm K : ℝ) ^ sExp)⁻¹) * E_g ≤
        ∑ K ∈ Polynomial.monicPolysLeNatDegree F dMax,
          ((nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) / (Polynomial.polyNorm K : ℝ) ^ sExp) *
            ∑ P ∈ S_P, (Polynomial.quadChar P (K * M * N₁) : ℝ) := by
    intro dMax hdMax sExp M N₁ hM hN₁
    obtain ⟨hMm, _⟩ := nearResonatorSet_monic_squarefree hM
    obtain ⟨hNm, _⟩ := nearResonatorSet_monic_squarefree hN₁
    have hψ_nn : 0 ≤ nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁ :=
      mul_nonneg (nearPsi_nonneg hL₂ M) (nearPsi_nonneg hL₂ N₁)
    have hD_nn : 0 ≤ D_R := le_trans (Nat.cast_nonneg _) (hD M hM)
    have hE_nn : 0 ≤ E_g := by dsimp only [E_g]; positivity
    have hsq : ∀ K ∈ (Polynomial.monicPolysLeNatDegree F dMax).filter
        (fun K ↦ IsSquare (K * M * N₁)),
        ∑ P ∈ S_P, (Polynomial.quadChar P (K * M * N₁) : ℝ) = π := fun K hK ↦ by
      obtain ⟨hKm, hKd⟩ :=
        (Polynomial.mem_monicPolysLeNatDegree dMax).mp (Finset.mem_filter.mp hK).1
      obtain ⟨A, hA⟩ := (Finset.mem_filter.mp hK).2
      rw [hA, ← sq]
      refine sum_quadChar_sq_eq_card_of_no_prime_dvd h2 fun P hP hPA ↦ ?_
      obtain ⟨_, hPi, hPd⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hP
      have hP_KMN : P ∣ K * M * N₁ := by
        rw [hA, ← sq]; exact dvd_trans hPA (dvd_pow_self A two_ne_zero)
      rcases hPi.prime.dvd_or_dvd hP_KMN with hPKM | hPN
      · rcases hPi.prime.dvd_or_dvd hPKM with hPK | hPM
        · have := Polynomial.natDegree_le_of_dvd hPK hKm.ne_zero; omega
        · have := mem_nearResonatorSet_irred_deg_lt hdeg_lt hM hPi hPM; omega
      · have := mem_nearResonatorSet_irred_deg_lt hdeg_lt hN₁ hPi hPN; omega
    have hnsq : ∀ K ∈ (Polynomial.monicPolysLeNatDegree F dMax).filter
        (fun K ↦ ¬ IsSquare (K * M * N₁)),
        -E_g ≤ ∑ P ∈ S_P, (Polynomial.quadChar P (K * M * N₁) : ℝ) := fun K hK ↦ by
      obtain ⟨hKm, hKd⟩ :=
        (Polynomial.mem_monicPolysLeNatDegree dMax).mp (Finset.mem_filter.mp hK).1
      have hnsq_K : ¬ IsSquare (K * M * N₁) := (Finset.mem_filter.mp hK).2
      have hwb := Polynomial.abs_sum_quadChar_le_of_not_isSquare h2 ((hKm.mul hMm).mul hNm)
        hnsq_K (by omega : 1 ≤ 2 * g + 1)
      push_cast at hwb
      have hdeg_le : ((K * M * N₁).natDegree : ℝ) ≤ (g : ℝ) + 2 * D_R := by
        rw [(hKm.mul hMm).natDegree_mul hNm, hKm.natDegree_mul hMm, Nat.cast_add, Nat.cast_add]
        have hKd' : (K.natDegree : ℝ) ≤ (g : ℝ) := by exact_mod_cast hKd.trans hdMax
        linarith [hD M hM, hD N₁ hN₁]
      have hwb' : |∑ P ∈ S_P, (Polynomial.quadChar P (K * M * N₁) : ℝ)| ≤ E_g :=
        hwb.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdeg_le two_pos.le)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by positivity))
      exact (abs_le.mp hwb').1
    have h1 :
        ∑ K ∈ (Polynomial.monicPolysLeNatDegree F dMax).filter (fun K ↦ IsSquare (K * M * N₁)),
        ((nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) / (Polynomial.polyNorm K : ℝ) ^ sExp) *
          ∑ P ∈ S_P, (Polynomial.quadChar P (K * M * N₁) : ℝ) =
        π * ∑ K ∈ (Polynomial.monicPolysLeNatDegree F dMax).filter (fun K ↦ IsSquare (K * M * N₁)),
          (nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) / (Polynomial.polyNorm K : ℝ) ^ sExp := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun K hK ↦ by rw [hsq K hK, mul_comm]
    have h2' : -(nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) *
          (∑ K ∈ Polynomial.monicPolysLeNatDegree F dMax,
            ((Polynomial.polyNorm K : ℝ) ^ sExp)⁻¹) * E_g ≤
        ∑ K ∈ (Polynomial.monicPolysLeNatDegree F dMax).filter
            (fun K ↦ ¬ IsSquare (K * M * N₁)),
          ((nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) / (Polynomial.polyNorm K : ℝ) ^ sExp) *
            ∑ P ∈ S_P, (Polynomial.quadChar P (K * M * N₁) : ℝ) := by
      have hsub_K : ∑ K ∈ (Polynomial.monicPolysLeNatDegree F dMax).filter
            (fun K ↦ ¬ IsSquare (K * M * N₁)), ((Polynomial.polyNorm K : ℝ) ^ sExp)⁻¹ ≤
          ∑ K ∈ Polynomial.monicPolysLeNatDegree F dMax,
            ((Polynomial.polyNorm K : ℝ) ^ sExp)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
          inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hterm_K : ∑ K ∈ (Polynomial.monicPolysLeNatDegree F dMax).filter
            (fun K ↦ ¬ IsSquare (K * M * N₁)),
            ((nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) / (Polynomial.polyNorm K : ℝ) ^ sExp) *
              (-E_g) ≤
          ∑ K ∈ (Polynomial.monicPolysLeNatDegree F dMax).filter
              (fun K ↦ ¬ IsSquare (K * M * N₁)),
            ((nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) / (Polynomial.polyNorm K : ℝ) ^ sExp) *
              ∑ P ∈ S_P, (Polynomial.quadChar P (K * M * N₁) : ℝ) :=
        Finset.sum_le_sum fun K hK ↦ mul_le_mul_of_nonneg_left (hnsq K hK)
          (div_nonneg hψ_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have hrew : ∑ K ∈ (Polynomial.monicPolysLeNatDegree F dMax).filter
            (fun K ↦ ¬ IsSquare (K * M * N₁)),
            ((nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) / (Polynomial.polyNorm K : ℝ) ^ sExp) *
              (-E_g) =
          -(nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) *
            (∑ K ∈ (Polynomial.monicPolysLeNatDegree F dMax).filter
              (fun K ↦ ¬ IsSquare (K * M * N₁)), ((Polynomial.polyNorm K : ℝ) ^ sExp)⁻¹) * E_g := by
        have hterm_eq : ∀ K : F[X],
            ((nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) / (Polynomial.polyNorm K : ℝ) ^ sExp) *
              (-E_g) =
            (-(nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) * E_g) *
              ((Polynomial.polyNorm K : ℝ) ^ sExp)⁻¹ := fun _ ↦ by ring
        rw [Finset.sum_congr rfl fun K _ ↦ hterm_eq K, ← Finset.mul_sum]; ring
      rw [hrew] at hterm_K
      have hcmp := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hsub_K hE_nn) hψ_nn
      linarith
    have h2'' : -((nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) *
          (∑ K ∈ Polynomial.monicPolysLeNatDegree F dMax,
            ((Polynomial.polyNorm K : ℝ) ^ sExp)⁻¹) * E_g) ≤
        ∑ K ∈ (Polynomial.monicPolysLeNatDegree F dMax).filter
            (fun K ↦ ¬ IsSquare (K * M * N₁)),
          ((nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) / (Polynomial.polyNorm K : ℝ) ^ sExp) *
            ∑ P ∈ S_P, (Polynomial.quadChar P (K * M * N₁) : ℝ) := by linarith [h2']
    exact ((sub_eq_add_neg _ _).trans_le (add_le_add h1.symm.le h2'')).trans_eq
      (Finset.sum_filter_add_sum_filter_not _ _ _)
  have hfact_psi : ∑ M ∈ R, ∑ N₁ ∈ R, nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁ =
      (∑ H ∈ R, nearPsi F N κ' γ' H) ^ 2 := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
  have hsum_psi_sq : (∑ H ∈ R, nearPsi F N κ' γ' H) ^ 2 ≤
      (R.card : ℝ) * ∑ H ∈ R, nearPsi F N κ' γ' H ^ 2 := sq_sum_nearPsi_le R N κ' γ'
  have hD_nn : 0 ≤ D_R :=
    le_trans (Nat.cast_nonneg _) (hD 1 (one_mem_nearResonatorSet N κ' a' γ'))
  have hE_nn : 0 ≤ E_g := by dsimp only [E_g]; positivity
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hCq_nn : 0 ≤ C_q := by
    have : 1 < Real.sqrt (Nat.card F) := by rw [Real.lt_sqrt zero_le_one]; linarith
    dsimp only [C_q]; positivity
  have hS21_ge : π * (∑ M ∈ R, ∑ N₁ ∈ R,
        ∑ K ∈ (Polynomial.monicPolysLeNatDegree F g).filter (fun K ↦ IsSquare (K * M * N₁)),
          nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁ / (Polynomial.polyNorm K : ℝ) ^ σ) -
      (R.card : ℝ) * (∑ H ∈ R, nearPsi F N κ' γ' H ^ 2) *
        (C_q * (Nat.card F : ℝ) ^ ((g : ℝ) / 2)) * E_g ≤
      nearS21 F g N κ' a' γ' := by
    have h1 : ∑ M ∈ R, ∑ N₁ ∈ R,
          (π * (∑ K ∈ (Polynomial.monicPolysLeNatDegree F g).filter (fun K ↦ IsSquare (K * M * N₁)),
              (nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) / (Polynomial.polyNorm K : ℝ) ^ σ) -
            (nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) *
              (∑ K ∈ Polynomial.monicPolysLeNatDegree F g,
                ((Polynomial.polyNorm K : ℝ) ^ σ)⁻¹) * E_g) ≤
        nearS21 F g N κ' a' γ' := by
      rw [nearS21_def]
      exact Finset.sum_le_sum fun M hM ↦ Finset.sum_le_sum fun N₁ hN₁ ↦
        hS_split g le_rfl σ hM hN₁
    have hrew : ∑ M ∈ R, ∑ N₁ ∈ R,
          (π * (∑ K ∈ (Polynomial.monicPolysLeNatDegree F g).filter (fun K ↦ IsSquare (K * M * N₁)),
              (nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) / (Polynomial.polyNorm K : ℝ) ^ σ) -
            (nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) *
              (∑ K ∈ Polynomial.monicPolysLeNatDegree F g,
                ((Polynomial.polyNorm K : ℝ) ^ σ)⁻¹) * E_g) =
        π * (∑ M ∈ R, ∑ N₁ ∈ R,
          ∑ K ∈ (Polynomial.monicPolysLeNatDegree F g).filter (fun K ↦ IsSquare (K * M * N₁)),
            (nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) / (Polynomial.polyNorm K : ℝ) ^ σ) -
          (∑ H ∈ R, nearPsi F N κ' γ' H) ^ 2 *
            (∑ K ∈ Polynomial.monicPolysLeNatDegree F g,
              ((Polynomial.polyNorm K : ℝ) ^ σ)⁻¹) * E_g := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hfact_psi]
    rw [hrew] at h1
    have hsum_K := sum_monicPolysLeNatDegree_inv_rpow_le F hσ g
    have hK_nn : 0 ≤ ∑ K ∈ Polynomial.monicPolysLeNatDegree F g,
        ((Polynomial.polyNorm K : ℝ) ^ σ)⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have herr_cmp : (∑ H ∈ R, nearPsi F N κ' γ' H) ^ 2 *
          (∑ K ∈ Polynomial.monicPolysLeNatDegree F g,
            ((Polynomial.polyNorm K : ℝ) ^ σ)⁻¹) * E_g ≤
        (R.card : ℝ) * (∑ H ∈ R, nearPsi F N κ' γ' H ^ 2) *
          (C_q * (Nat.card F : ℝ) ^ ((g : ℝ) / 2)) * E_g :=
      mul_le_mul_of_nonneg_right (mul_le_mul hsum_psi_sq hsum_K hK_nn
        (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) hE_nn
    linarith
  have hS22_ge : -((R.card : ℝ) * (∑ H ∈ R, nearPsi F N κ' γ' H ^ 2) *
        (C_q * (Nat.card F : ℝ) ^ ((g : ℝ) / 2)) * E_g) ≤
      nearS22 F g N κ' a' γ' := by
    have h1 : ∑ M ∈ R, ∑ N₁ ∈ R,
          (π * (∑ K ∈ (Polynomial.monicPolysLeNatDegree F (g - 1)).filter
              (fun K ↦ IsSquare (K * M * N₁)),
              (nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) /
                (Polynomial.polyNorm K : ℝ) ^ (1 - σ)) -
            (nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) *
              (∑ K ∈ Polynomial.monicPolysLeNatDegree F (g - 1),
                ((Polynomial.polyNorm K : ℝ) ^ (1 - σ))⁻¹) * E_g) ≤
        ∑ M ∈ R, ∑ N₁ ∈ R, ∑ K ∈ Polynomial.monicPolysLeNatDegree F (g - 1),
          ((nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) / (Polynomial.polyNorm K : ℝ) ^ (1 - σ)) *
            ∑ P ∈ S_P, (Polynomial.quadChar P (K * M * N₁) : ℝ) :=
      Finset.sum_le_sum fun M hM ↦ Finset.sum_le_sum fun N₁ hN₁ ↦
        hS_split (g - 1) (Nat.sub_le g 1) (1 - σ) hM hN₁
    have hrew : ∑ M ∈ R, ∑ N₁ ∈ R,
          (π * (∑ K ∈ (Polynomial.monicPolysLeNatDegree F (g - 1)).filter
              (fun K ↦ IsSquare (K * M * N₁)),
              (nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) /
                (Polynomial.polyNorm K : ℝ) ^ (1 - σ)) -
            (nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) *
              (∑ K ∈ Polynomial.monicPolysLeNatDegree F (g - 1),
                ((Polynomial.polyNorm K : ℝ) ^ (1 - σ))⁻¹) * E_g) =
        π * (∑ M ∈ R, ∑ N₁ ∈ R,
          ∑ K ∈ (Polynomial.monicPolysLeNatDegree F (g - 1)).filter
              (fun K ↦ IsSquare (K * M * N₁)),
            (nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) /
              (Polynomial.polyNorm K : ℝ) ^ (1 - σ)) -
          (∑ H ∈ R, nearPsi F N κ' γ' H) ^ 2 *
            (∑ K ∈ Polynomial.monicPolysLeNatDegree F (g - 1),
              ((Polynomial.polyNorm K : ℝ) ^ (1 - σ))⁻¹) * E_g := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hfact_psi]
    rw [hrew] at h1
    have hdiag2_nn : 0 ≤ π * ∑ M ∈ R, ∑ N₁ ∈ R,
        ∑ K ∈ (Polynomial.monicPolysLeNatDegree F (g - 1)).filter
            (fun K ↦ IsSquare (K * M * N₁)),
          (nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) /
            (Polynomial.polyNorm K : ℝ) ^ (1 - σ) :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ div_nonneg (mul_nonneg (nearPsi_nonneg hL₂ _)
          (nearPsi_nonneg hL₂ _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hmul_q : -(Nat.card F : ℝ) ^ ((g : ℝ) * (1 - 2 * σ)) *
          ((∑ H ∈ R, nearPsi F N κ' γ' H) ^ 2 *
            (∑ K ∈ Polynomial.monicPolysLeNatDegree F (g - 1),
              ((Polynomial.polyNorm K : ℝ) ^ (1 - σ))⁻¹) * E_g) ≤
        nearS22 F g N κ' a' γ' := by
      rw [nearS22_def]
      have hq_nn : 0 ≤ (Nat.card F : ℝ) ^ ((g : ℝ) * (1 - 2 * σ)) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hsub := mul_le_mul_of_nonneg_left (show -((∑ H ∈ R, nearPsi F N κ' γ' H) ^ 2 *
            (∑ K ∈ Polynomial.monicPolysLeNatDegree F (g - 1),
              ((Polynomial.polyNorm K : ℝ) ^ (1 - σ))⁻¹) * E_g) ≤
          ∑ M ∈ R, ∑ N₁ ∈ R, ∑ K ∈ Polynomial.monicPolysLeNatDegree F (g - 1),
            ((nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) / (Polynomial.polyNorm K : ℝ) ^ (1 - σ)) *
              ∑ P ∈ S_P, (Polynomial.quadChar P (K * M * N₁) : ℝ) by linarith) hq_nn
      linarith
    have herr_q : (Nat.card F : ℝ) ^ ((g : ℝ) * (1 - 2 * σ)) *
          ((∑ H ∈ R, nearPsi F N κ' γ' H) ^ 2 *
            (∑ K ∈ Polynomial.monicPolysLeNatDegree F (g - 1),
              ((Polynomial.polyNorm K : ℝ) ^ (1 - σ))⁻¹) * E_g) ≤
        (R.card : ℝ) * (∑ H ∈ R, nearPsi F N κ' γ' H ^ 2) *
          (C_q * (Nat.card F : ℝ) ^ ((g : ℝ) / 2)) * E_g := by
      have hrew2 : (Nat.card F : ℝ) ^ ((g : ℝ) * (1 - 2 * σ)) *
            ((∑ H ∈ R, nearPsi F N κ' γ' H) ^ 2 *
              (∑ K ∈ Polynomial.monicPolysLeNatDegree F (g - 1),
                ((Polynomial.polyNorm K : ℝ) ^ (1 - σ))⁻¹) * E_g) =
          (∑ H ∈ R, nearPsi F N κ' γ' H) ^ 2 *
            ((Nat.card F : ℝ) ^ ((g : ℝ) * (1 - 2 * σ)) *
              ∑ K ∈ Polynomial.monicPolysLeNatDegree F (g - 1),
                ((Polynomial.polyNorm K : ℝ) ^ (1 - σ))⁻¹) * E_g := by ring
      rw [hrew2]
      have hK_nn : 0 ≤ (Nat.card F : ℝ) ^ ((g : ℝ) * (1 - 2 * σ)) *
          ∑ K ∈ Polynomial.monicPolysLeNatDegree F (g - 1),
            ((Polynomial.polyNorm K : ℝ) ^ (1 - σ))⁻¹ :=
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hsum_psi_sq (rpow_mul_sum_monicPolysLeNatDegree_inv_one_sub_le F hσ hg)
          hK_nn (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
        hE_nn
    linarith
  have hmain_rest : π * (∑ f ∈ R,
        (nearPsi F N κ' γ' f / (Polynomial.polyNorm f : ℝ) ^ σ) *
          ∑ M ∈ (Polynomial.monicDivisors f).filter
              (fun M ↦ (f.natDegree : ℝ) - 1 * Real.logb (Nat.card F) N < (M.natDegree : ℝ)),
            nearPsi F N κ' γ' M * (Polynomial.polyNorm M : ℝ) ^ σ) ≤
      π * (∑ M ∈ R, ∑ N₁ ∈ R,
        ∑ K ∈ (Polynomial.monicPolysLeNatDegree F g).filter (fun K ↦ IsSquare (K * M * N₁)),
          nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁ / (Polynomial.polyNorm K : ℝ) ^ σ) :=
    mul_le_mul_of_nonneg_left
      (restricted_sum_le_diag_nearS21 (a' := a') hL₂ hlogN_le_g) (Nat.cast_nonneg _)
  have herr_two : 2 * (R.card : ℝ) * (∑ H ∈ R, nearPsi F N κ' γ' H ^ 2) *
        (C_q * (Nat.card F : ℝ) ^ ((g : ℝ) / 2)) * E_g =
      2 * ((R.card : ℝ) * (∑ H ∈ R, nearPsi F N κ' γ' H ^ 2) *
        (C_q * (Nat.card F : ℝ) ^ ((g : ℝ) / 2)) * E_g) := by ring
  rw [nearS2_eq_add h2 hg N κ' a' γ', herr_two]
  linarith

/-- Two-sided Weil bound on `nearS1` around `π_q(2g + 1) * ∑_{H ∈ R} ψ(H)^2`
(line 1588 of `version_2.tex`). -/
theorem abs_nearS1_sub_le {F : Type*} [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    (g N : ℕ) {κ' a' γ' D_R : ℝ}
    (hdeg_lt : nearBaseDeg F N + nearKMax N γ' + 1 < 2 * g + 1)
    (hD : ∀ H ∈ nearResonatorSet F N κ' a' γ', (H.natDegree : ℝ) ≤ D_R) :
    let R := nearResonatorSet F N κ' a' γ'
    let π := (Polynomial.monicIrreducibleCount F (2 * g + 1) : ℝ)
    |nearS1 F g N κ' a' γ' - π * ∑ H ∈ R, nearPsi F N κ' γ' H ^ 2| ≤
      2 * (2 * D_R) * (R.card : ℝ) * (∑ H ∈ R, nearPsi F N κ' γ' H ^ 2) *
        (Nat.card F : ℝ) ^ ((2 * g + 1 : ℝ) / 2) / (2 * g + 1) := by
  classical
  dsimp only
  set R := nearResonatorSet F N κ' a' γ'
  set S_P := Polynomial.monicIrreduciblesFinset F (2 * g + 1)
  set π : ℝ := (Polynomial.monicIrreducibleCount F (2 * g + 1) : ℝ)
  set E₁ : ℝ := 2 * (2 * D_R) * (Nat.card F : ℝ) ^ ((2 * g + 1 : ℝ) / 2) / (2 * g + 1)
  have hS1_eq : nearS1 F g N κ' a' γ' =
      ∑ M ∈ R, ∑ N₁ ∈ R,
        (nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) *
          ∑ P ∈ S_P, (Polynomial.quadChar P (M * N₁) : ℝ) := by
    rw [nearS1_def]
    have hsq : ∀ P ∈ S_P, nearResonator F N κ' a' γ' P ^ 2 =
        ∑ M ∈ R, ∑ N₁ ∈ R,
          (nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) *
            (Polynomial.quadChar P (M * N₁) : ℝ) := fun P hP ↦ by
      have hPm := (Polynomial.mem_monicIrreduciblesFinset.mp hP).1
      rw [nearResonator_def, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun N₁ _ ↦ ?_
      rw [Polynomial.quadChar_mul_right h2 hPm, Int.cast_mul]; ring
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun N₁ _ ↦ by rw [← Finset.mul_sum]
  have hdiag : ∀ M ∈ R, ∑ P ∈ S_P, (Polynomial.quadChar P (M * M) : ℝ) = π := fun M hM ↦ by
    rw [← sq]
    refine sum_quadChar_sq_eq_card_of_no_prime_dvd h2 fun P hP hPM ↦ ?_
    obtain ⟨_, hPi, hPd⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hP
    have := mem_nearResonatorSet_irred_deg_lt hdeg_lt hM hPi hPM
    omega
  have hsplit : nearS1 F g N κ' a' γ' - π * ∑ H ∈ R, nearPsi F N κ' γ' H ^ 2 =
      ∑ M ∈ R, ∑ N₁ ∈ R, if M = N₁ then (0 : ℝ) else
        (nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) *
          ∑ P ∈ S_P, (Polynomial.quadChar P (M * N₁) : ℝ) := by
    have hdiag_sum : π * ∑ H ∈ R, nearPsi F N κ' γ' H ^ 2 =
        ∑ M ∈ R, ∑ N₁ ∈ R, if M = N₁ then π * nearPsi F N κ' γ' M ^ 2 else (0 : ℝ) := by
      have hrow : ∀ M ∈ R,
          (∑ N₁ ∈ R, if M = N₁ then π * nearPsi F N κ' γ' M ^ 2 else (0 : ℝ)) =
            π * nearPsi F N κ' γ' M ^ 2 := fun M hM ↦ by simp [hM]
      rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum]
    rw [hS1_eq, hdiag_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun N₁ _ ↦ ?_
    split_ifs with hMN
    · subst hMN; rw [hdiag M hM]; ring
    · simp
  have hD_nn : 0 ≤ D_R :=
    le_trans (Nat.cast_nonneg _) (hD (1 : F[X]) (one_mem_nearResonatorSet N κ' a' γ'))
  have hE_nn : 0 ≤ E₁ := by dsimp only [E₁]; positivity
  have hoff : ∀ M ∈ R, ∀ N₁ ∈ R,
      |if M = N₁ then (0 : ℝ) else
        (nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) *
          ∑ P ∈ S_P, (Polynomial.quadChar P (M * N₁) : ℝ)| ≤
        |nearPsi F N κ' γ' M| * |nearPsi F N κ' γ' N₁| * E₁ := fun M hM N₁ hN₁ ↦ by
    obtain ⟨hMm, hMs⟩ := nearResonatorSet_monic_squarefree hM
    obtain ⟨hNm, hNs⟩ := nearResonatorSet_monic_squarefree hN₁
    by_cases hMN : M = N₁
    · simp only [hMN, ↓reduceIte, abs_zero]; positivity
    · simp only [hMN, ↓reduceIte, abs_mul]
      have hnsq : ¬ IsSquare (M * N₁) := by
        rwa [isSquare_mul_iff_eq_of_monic_squarefree hMm hMs hNm hNs]
      have hwb := Polynomial.abs_sum_quadChar_le_of_not_isSquare h2 (hMm.mul hNm) hnsq
        (by omega : 1 ≤ 2 * g + 1)
      push_cast at hwb
      have hdeg : ((M * N₁).natDegree : ℝ) ≤ 2 * D_R := by
        rw [hMm.natDegree_mul hNm, Nat.cast_add]; linarith [hD M hM, hD N₁ hN₁]
      have hwb' : |∑ P ∈ S_P, (Polynomial.quadChar P (M * N₁) : ℝ)| ≤ E₁ :=
        hwb.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdeg two_pos.le)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by positivity))
      exact mul_le_mul_of_nonneg_left hwb' (by positivity)
  have hsum_abs : (∑ H ∈ R, |nearPsi F N κ' γ' H|) ^ 2 ≤
      (R.card : ℝ) * ∑ H ∈ R, nearPsi F N κ' γ' H ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ ↦ (1 : ℝ)) (fun H ↦ |nearPsi F N κ' γ' H|)
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] using h
  rw [hsplit]
  calc |∑ M ∈ R, ∑ N₁ ∈ R,
          if M = N₁ then (0 : ℝ) else
            (nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) *
              ∑ P ∈ S_P, (Polynomial.quadChar P (M * N₁) : ℝ)|
      ≤ ∑ M ∈ R, |∑ N₁ ∈ R,
          if M = N₁ then (0 : ℝ) else
            (nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) *
              ∑ P ∈ S_P, (Polynomial.quadChar P (M * N₁) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ M ∈ R, ∑ N₁ ∈ R,
          |if M = N₁ then (0 : ℝ) else
            (nearPsi F N κ' γ' M * nearPsi F N κ' γ' N₁) *
              ∑ P ∈ S_P, (Polynomial.quadChar P (M * N₁) : ℝ)| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ M ∈ R, ∑ N₁ ∈ R, |nearPsi F N κ' γ' M| * |nearPsi F N κ' γ' N₁| * E₁ :=
        Finset.sum_le_sum fun M hM ↦ Finset.sum_le_sum fun N₁ hN₁ ↦ hoff M hM N₁ hN₁
    _ = (∑ H ∈ R, |nearPsi F N κ' γ' H|) ^ 2 * E₁ := by
        rw [sq, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ (R.card : ℝ) * (∑ H ∈ R, nearPsi F N κ' γ' H ^ 2) * E₁ :=
        mul_le_mul_of_nonneg_right hsum_abs hE_nn
    _ = 2 * (2 * D_R) * (R.card : ℝ) * (∑ H ∈ R, nearPsi F N κ' γ' H ^ 2) *
          (Nat.card F : ℝ) ^ ((2 * g + 1 : ℝ) / 2) / (2 * g + 1) := by
        dsimp only [E₁]; ring

/-- Lower bound `nearS2 / nearS1 ≥ (1 / 5) * nearAN` from the restricted-divisor lower bound
and Weil error estimates. -/
theorem nearS2_div_nearS1_ge {F : Type*} [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {g N : ℕ} (hg : 1 ≤ g) {ε' κ' a' γ' D_R : ℝ} (hε' : 0 < ε')
    (hL₁ : 1 < Real.log (N : ℝ)) (hL₂ : 1 < Real.log (Real.log (N : ℝ)))
    (hσ : 1 / 2 ≤ nearSigma N κ')
    (hN_pow : (N : ℝ) ≤ (Nat.card F : ℝ) ^ ((g : ℝ) * (1 / 2 - ε')))
    (hR_card : (nearResonatorSet F N κ' a' γ').card ≤ N)
    (hdeg_lt : nearBaseDeg F N + nearKMax N γ' + 1 < 2 * g + 1)
    (hD : ∀ H ∈ nearResonatorSet F N κ' a' γ', (H.natDegree : ℝ) ≤ D_R)
    (hrest : (1 / 2 : ℝ) * nearAN F N κ' γ' *
        (∑ H ∈ nearResonatorSet F N κ' a' γ', nearPsi F N κ' γ' H ^ 2) ≤
      ∑ f ∈ nearResonatorSet F N κ' a' γ',
        (nearPsi F N κ' γ' f / (Polynomial.polyNorm f : ℝ) ^ nearSigma N κ') *
          ∑ M ∈ (Polynomial.monicDivisors f).filter
              (fun M ↦ (f.natDegree : ℝ) - 1 * Real.logb (Nat.card F) N < (M.natDegree : ℝ)),
            nearPsi F N κ' γ' M * (Polynomial.polyNorm M : ℝ) ^ nearSigma N κ')
    (herr : 2 * (Real.sqrt (Nat.card F) / (Real.sqrt (Nat.card F) - 1)) *
        ((g : ℝ) + 2 * D_R) * Real.exp (-(ε' * Real.log (Nat.card F)) * (g : ℝ)) ≤ 1 / 16) :
    0 < nearS1 F g N κ' a' γ' ∧
      (1 / 5 : ℝ) * nearAN F N κ' γ' ≤
        nearS2 F g N κ' a' γ' / nearS1 F g N κ' a' γ' := by
  have hq1 : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq1
  set q : ℝ := (Nat.card F : ℝ)
  set R := nearResonatorSet F N κ' a' γ'
  set D_sum : ℝ := ∑ H ∈ R, nearPsi F N κ' γ' H ^ 2
  set π : ℝ := (Polynomial.monicIrreducibleCount F (2 * g + 1) : ℝ)
  set s : ℝ := q ^ ((2 * g + 1 : ℝ) / 2)
  set C_q : ℝ := Real.sqrt q / (Real.sqrt q - 1)
  have hD_sum_pos : 0 < D_sum := sum_nearResonatorSet_psi_sq_pos N κ' a' γ'
  have hπ_pos : 0 < π := by
    dsimp only [π]; exact_mod_cast Polynomial.monicIrreducibleCount_pos F (by omega : 0 < 2 * g + 1)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hq_pos _
  have hr1 : 1 < Real.sqrt q := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hCq_gt1 : 1 < C_q := by dsimp only [C_q]; rw [one_lt_div (by linarith)]; linarith
  have hD_nn : 0 ≤ D_R :=
    le_trans (Nat.cast_nonneg _) (hD (1 : F[X]) (one_mem_nearResonatorSet N κ' a' γ'))
  have hN_ne : (N : ℝ) ≠ 0 := by
    intro h0
    have hN0 : N = 0 := Nat.cast_eq_zero.mp h0
    subst hN0; simp at hL₁; linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg N) hN_ne.symm
  have hlogN_le_g : Real.logb q N ≤ (g : ℝ) := by
    have hlog1 : Real.logb q N ≤ (g : ℝ) * (1 / 2 - ε') := by
      rw [Real.logb_le_iff_le_rpow hq1 hN_pos]
      exact hN_pow
    have hg0 : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
    nlinarith
  have hπ_low : q ^ (2 * g + 1) / (2 * ((2 * g + 1 : ℕ) : ℝ)) ≤ π := by
    rw [div_le_iff₀ (by positivity)]
    have h : (Nat.card F : ℝ) ^ (2 * g + 1) ≤
        2 * ((2 * g + 1 : ℕ) : ℝ) *
          (Polynomial.monicIrreducibleCount F (2 * g + 1) : ℝ) := by
      exact_mod_cast
        Polynomial.natCard_pow_le_two_mul_monicIrreducibleCount F (by omega : 0 < 2 * g + 1)
    exact h.trans_eq (by dsimp only [q, π]; ring)
  have hq2g1 : q ^ (2 * g + 1) = s * s := by
    symm; dsimp only [s]
    rw [← Real.rpow_add hq_pos, show (2 * (g : ℝ) + 1) / 2 + (2 * (g : ℝ) + 1) / 2 =
      ((2 * g + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hRs_exp :
      (R.card : ℝ) * q ^ ((g : ℝ) / 2) ≤ s * Real.exp (-(ε' * Real.log q) * (g : ℝ)) := by
    have hR_pow : (R.card : ℝ) ≤ q ^ ((g : ℝ) * (1 / 2 - ε')) :=
      (by exact_mod_cast hR_card : (R.card : ℝ) ≤ (N : ℝ)).trans hN_pow
    have h1 : (R.card : ℝ) * q ^ ((g : ℝ) / 2) ≤
        q ^ ((g : ℝ) * (1 / 2 - ε')) * q ^ ((g : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hR_pow (Real.rpow_nonneg hq_pos.le _)
    have h2' : q ^ ((g : ℝ) * (1 / 2 - ε')) * q ^ ((g : ℝ) / 2) =
        q ^ (g : ℝ) * Real.exp (-(ε' * Real.log q) * (g : ℝ)) := by
      rw [Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hq_pos,
        ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have h3 : q ^ (g : ℝ) ≤ s :=
      Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
    exact h1.trans (h2'.trans_le (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le))
  have herr_main : 2 * (R.card : ℝ) * D_sum * (C_q * q ^ ((g : ℝ) / 2)) *
        (2 * ((g : ℝ) + 2 * D_R) * s / (2 * g + 1)) ≤
      (1 / 4 : ℝ) * π * D_sum := by
    have hcore : (R.card : ℝ) * C_q * q ^ ((g : ℝ) / 2) * 2 * ((g : ℝ) + 2 * D_R) ≤
        (1 / 16 : ℝ) * s := by
      calc (R.card : ℝ) * C_q * q ^ ((g : ℝ) / 2) * 2 * ((g : ℝ) + 2 * D_R)
          = ((R.card : ℝ) * q ^ ((g : ℝ) / 2)) * (2 * C_q * ((g : ℝ) + 2 * D_R)) := by ring
        _ ≤ (s * Real.exp (-(ε' * Real.log q) * (g : ℝ))) * (2 * C_q * ((g : ℝ) + 2 * D_R)) :=
            mul_le_mul_of_nonneg_right hRs_exp (by positivity)
        _ = s * (2 * C_q * ((g : ℝ) + 2 * D_R) * Real.exp (-(ε' * Real.log q) * (g : ℝ))) := by
            ring
        _ ≤ s * (1 / 16 : ℝ) := mul_le_mul_of_nonneg_left herr hs_pos.le
        _ = (1 / 16 : ℝ) * s := by ring
    have hs_pi : s * s / (2 * (g : ℝ) + 1) ≤ 2 * π := by
      rw [← hq2g1]
      have hπ_low' : q ^ (2 * g + 1) / (2 * (2 * (g : ℝ) + 1)) ≤ π := by simpa using hπ_low
      rw [div_le_iff₀ (by positivity)] at hπ_low' ⊢
      linarith
    calc 2 * (R.card : ℝ) * D_sum * (C_q * q ^ ((g : ℝ) / 2)) *
          (2 * ((g : ℝ) + 2 * D_R) * s / (2 * g + 1))
        = 2 * ((R.card : ℝ) * C_q * q ^ ((g : ℝ) / 2) * 2 * ((g : ℝ) + 2 * D_R)) *
            D_sum * (s / (2 * g + 1)) := by ring
      _ ≤ 2 * ((1 / 16 : ℝ) * s) * D_sum * (s / (2 * g + 1)) := by gcongr
      _ = (1 / 8 : ℝ) * D_sum * (s * s / (2 * (g : ℝ) + 1)) := by ring
      _ ≤ (1 / 8 : ℝ) * D_sum * (2 * π) :=
          mul_le_mul_of_nonneg_left hs_pi (by positivity)
      _ = (1 / 4 : ℝ) * π * D_sum := by ring
  have herr_s1 : 2 * (2 * D_R) * (R.card : ℝ) * D_sum * s / (2 * g + 1) ≤
      (1 / 4 : ℝ) * π * D_sum := by
    have hqg1 : 1 ≤ q ^ ((g : ℝ) / 2) := Real.one_le_rpow hq1.le (by positivity)
    have h1 : 2 * (2 * D_R) ≤ C_q * q ^ ((g : ℝ) / 2) * (2 * ((g : ℝ) + 2 * D_R)) := by
      have hCq_qg : 1 ≤ C_q * q ^ ((g : ℝ) / 2) := one_le_mul_of_one_le_of_one_le hCq_gt1.le hqg1
      have hmul := mul_le_mul hCq_qg (show 2 * (2 * D_R) ≤ 2 * ((g : ℝ) + 2 * D_R) by linarith)
        (by positivity) (by positivity)
      linarith
    have h2' : 2 * (2 * D_R) * (R.card : ℝ) * D_sum * s / (2 * g + 1) ≤
        2 * (R.card : ℝ) * D_sum * (C_q * q ^ ((g : ℝ) / 2)) *
          (2 * ((g : ℝ) + 2 * D_R) * s / (2 * g + 1)) := by
      rw [show 2 * (2 * D_R) * (R.card : ℝ) * D_sum * s / (2 * g + 1) =
            (2 * (2 * D_R)) * ((R.card : ℝ) * D_sum * s / (2 * g + 1)) by ring,
          show 2 * (R.card : ℝ) * D_sum * (C_q * q ^ ((g : ℝ) / 2)) *
              (2 * ((g : ℝ) + 2 * D_R) * s / (2 * g + 1)) =
            2 * (C_q * q ^ ((g : ℝ) / 2) * (2 * ((g : ℝ) + 2 * D_R))) *
              ((R.card : ℝ) * D_sum * s / (2 * g + 1)) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact h2'.trans herr_main
  have hS2_ge := nearS2_ge h2 hg hL₂ hσ hdeg_lt hlogN_le_g hD
  have hS1_abs := abs_le.mp (abs_nearS1_sub_le h2 g N hdeg_lt hD)
  have hS1_low : (3 / 4 : ℝ) * π * D_sum ≤ nearS1 F g N κ' a' γ' := by
    dsimp only [R, D_sum, π, s] at herr_s1 ⊢; linarith [hS1_abs.1]
  have hS1_high : nearS1 F g N κ' a' γ' ≤ (5 / 4 : ℝ) * π * D_sum := by
    dsimp only [R, D_sum, π, s] at herr_s1 ⊢; linarith [hS1_abs.2]
  have hS1_pos : 0 < nearS1 F g N κ' a' γ' := lt_of_lt_of_le (by positivity) hS1_low
  have hAN1 : 1 ≤ nearAN F N κ' γ' := one_le_nearAN hL₂
  have hS2_low : (1 / 4 : ℝ) * π * nearAN F N κ' γ' * D_sum ≤ nearS2 F g N κ' a' γ' := by
    have hrest_mul := mul_le_mul_of_nonneg_left hrest hπ_pos.le
    dsimp only [R, D_sum, π, C_q, s] at hS2_ge herr_main hrest_mul ⊢
    have hstep1 : π * ((1 / 2 : ℝ) * nearAN F N κ' γ' * D_sum) - (1 / 4 : ℝ) * π * D_sum ≤
        nearS2 F g N κ' a' γ' := by linarith
    have hstep2 : (1 / 4 : ℝ) * π * nearAN F N κ' γ' * D_sum ≤
        π * ((1 / 2 : ℝ) * nearAN F N κ' γ' * D_sum) - (1 / 4 : ℝ) * π * D_sum := by
      have : (1 / 4 : ℝ) * π * D_sum ≤ (1 / 4 : ℝ) * π * nearAN F N κ' γ' * D_sum := by
        nlinarith [mul_nonneg hπ_pos.le hD_sum_pos.le]
      linarith
    exact hstep2.trans hstep1
  refine ⟨hS1_pos, ?_⟩
  have hnum_nn : 0 ≤ (1 / 4 : ℝ) * π * nearAN F N κ' γ' * D_sum :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hπ_pos.le) (zero_le_one.trans hAN1))
      hD_sum_pos.le
  calc (1 / 5 : ℝ) * nearAN F N κ' γ'
      = ((1 / 4 : ℝ) * π * nearAN F N κ' γ' * D_sum) / ((5 / 4 : ℝ) * π * D_sum) := by
        field_simp [hπ_pos.ne', hD_sum_pos.ne']
    _ ≤ nearS2 F g N κ' a' γ' / nearS1 F g N κ' a' γ' :=
        div_le_div₀ (hnum_nn.trans hS2_low) hS2_low hS1_pos hS1_high

end NearMomentBounds

end

end Papers.arxiv_2609_18452
