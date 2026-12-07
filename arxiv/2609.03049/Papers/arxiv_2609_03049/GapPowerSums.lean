module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Grinfeld, "Power sums of critical
   points of gap polynomials for symmetric and pseudo-symmetric numerical semigroups",
   arXiv:2609.03049, https://arxiv.org/abs/2609.03049v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_03049.CriticalPoints
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Vanishing of Critical Power Sums at Gaps and Concrete Semigroup Witnesses

This module proves the main theorem and unomitted middle-term formulas of Pavel Grinfeld, *"Power
sums of critical points of gap polynomials for symmetric and pseudo-symmetric numerical semigroups"*
(`arXiv:2609.03049v2`, `arXiv:2609.03049`), together with concrete complex instantiations on
`⟨4, 5⟩` and `⟨4, 5, 7⟩`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_03049.sum_pow_eq_zero_of_isSymmetricNumerical`,
  `Papers.arxiv_2609_03049.criticalPowerSum_eq_zero_of_isSymmetricNumerical`,
  `Papers.arxiv_2609_03049.sum_pow_eq_zero_of_isPseudoSymmetric`,
  `Papers.arxiv_2609_03049.criticalPowerSum_eq_zero_of_isPseudoSymmetric`,
  `Papers.arxiv_2609_03049.sum_pow_eq_zero`,
  `Papers.arxiv_2609_03049.criticalPowerSum_eq_zero`: vanishing of critical power sums at every
  gap for symmetric and pseudo-symmetric numerical semigroups.
- `Papers.arxiv_2609_03049.criticalPowerSum_eq_zero_of_isPseudoSymmetric_isGapPolynomial`,
  `Papers.arxiv_2609_03049.criticalPowerSum_half_frobenius_of_isPseudoSymmetric_isGapPolynomial`,
  `Papers.arxiv_2609_03049.criticalPowerSum_frobenius_of_isPseudoSymmetric_isGapPolynomial`,
  `Papers.arxiv_2609_03049.criticalPowerSum_half_ne_zero_iff_of_isPseudoSymmetric`,
  `Papers.arxiv_2609_03049.criticalPowerSum_frobenius_ne_zero_iff_of_isPseudoSymmetric`:
  behavior of critical power sums when the `z^{F / 2}` term is retained in the pseudo-symmetric
  setting.
- `Papers.arxiv_2609_03049.exampleSymmetricSemigroup`,
  `Papers.arxiv_2609_03049.exampleGapPolynomial`,
  `Papers.arxiv_2609_03049.examplePseudoSymmetricSemigroup`,
  `Papers.arxiv_2609_03049.examplePseudoGapPolynomial`,
  `Papers.arxiv_2609_03049.not_forall_half_frobenius_add_mem_examplePseudoSymmetricSemigroup`,
  `Papers.arxiv_2609_03049.criticalPowerSums_unomitted_examplePseudoSymmetricSemigroup`:
  concrete `⟨4, 5⟩` and `⟨4, 5, 7⟩` witnesses and benchmarks.

## Source correspondence

Source file: `PowerSumsOfCriticalPoints.tex` (`arXiv:2609.03049v2`,
`arXiv:2609.03049`).

- Section 1 (lines 44–66): concrete symmetric semigroup `⟨4, 5⟩` (`exampleSymmetricSemigroup`,
  `numericalGaps_exampleSymmetricSemigroup`, `numericalFrobenius_exampleSymmetricSemigroup`,
  `isSymmetricNumerical_exampleSymmetricSemigroup`).
- Section 2, Eq. (7) (lines 89–101), and Section 3 (lines 132–168): inductive proof that
  `p_g = 0` for every gap `g` (`sum_pow_eq_zero_of_isSymmetricNumerical`,
  `criticalPowerSum_eq_zero_of_isSymmetricNumerical`, `sum_pow_eq_zero_of_isPseudoSymmetric`,
  `criticalPowerSum_eq_zero_of_isPseudoSymmetric`).
- Section 3, Remark (lines 169–173): vanishing for `g ∉ {F / 2, F}` and exact formulas and
  nonvanishing criteria at `F / 2` and `F` when `z^{F / 2}` is retained
  (`criticalPowerSum_eq_zero_of_isPseudoSymmetric_isGapPolynomial`,
  `criticalPowerSum_half_frobenius_of_isPseudoSymmetric_isGapPolynomial`,
  `criticalPowerSum_frobenius_of_isPseudoSymmetric_isGapPolynomial`,
  `criticalPowerSums_unomitted_examplePseudoSymmetricSemigroup`).

## Formalization Notes

- Concrete `⟨4, 5, 7⟩` (`F = 6`) counterexample at `i = 0` to the unnumbered shift lemma on line
  154 of `PowerSumsOfCriticalPoints.tex` (`arXiv:2609.03049v2`):
  `not_forall_half_frobenius_add_mem_examplePseudoSymmetricSemigroup`.
-/

public section

open Polynomial

namespace Papers.arxiv_2609_03049

section CharZeroField

variable {K : Type*} [Field K] [CharZero K] {S : AddSubmonoid ℕ}

/-! ### Unomitted Middle-Term Formulas for Pseudo-Symmetric Semigroups -/

private lemma sum_pow_eq_zero_of_isPseudoSymmetric_aux (hPS : IsPseudoSymmetric S) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) :
    ∀ g ∈ S.numericalGaps, g ≠ F / 2 → g ≠ F → criticalPowerSum P g = 0 := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro hg hg_half hg_frob
    have hg1 : 1 ≤ g := pos_of_mem_numericalGaps hg
    have hgF : g ≤ F := le_of_mem_numericalGaps hF hg
    have hFg_mem : F - g ∈ S := hPS.sub_mem hF hg hg_half
    have hFg_ne : F - g ≠ 0 := by omega
    rw [criticalPowerSum_eq_neg_sum_sub hP hF hr hg1 hgF,
      monicDerivCoeff_of_mem P F hFg_mem, mul_zero, sub_zero, neg_eq_zero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_bounds : 1 ≤ i ∧ i < g := by rw [Finset.mem_Icc] at hi; omega
    by_cases hi_half : i = F / 2
    · subst hi_half
      have hshift : F - g + F / 2 ∈ S := by
        rw [add_comm]
        exact half_frobenius_add_mem_of_isPseudoSymmetric hPS hF hFg_mem hFg_ne
      rw [monicDerivCoeff_of_mem P F hshift, mul_zero]
    · by_cases hi_gap : i ∈ S.numericalGaps
      · rw [ih i hi_bounds.2 hi_gap hi_half (by omega), zero_mul]
      · have hiS : i ∈ S := by simpa [AddSubmonoid.mem_numericalGaps] using hi_gap
        rw [monicDerivCoeff_of_mem P F (S.add_mem hFg_mem hiS), mul_zero]

private lemma half_frobenius_criticalPowerSum_of_tuple (hPS : IsPseudoSymmetric S) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) :
    criticalPowerSum P (F / 2) = -((F : K) * P.coeff (F / 2)) / (4 * P.coeff F) := by
  have h2F : 2 ≤ F := hPS.two_le_frobenius hF
  have hF_half : F = 2 * (F / 2) := (Nat.two_mul_div_two_of_even (hPS.even_frobenius hF)).symm
  rw [criticalPowerSum_half_frobenius_eq_neg_sum_sub hP hF (hPS.even_frobenius hF) hr]
  have hsum : ∑ i ∈ Finset.Icc 1 (F / 2 - 1),
      criticalPowerSum P i * monicDerivCoeff S P F (F / 2 + i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_bounds : 1 ≤ i ∧ i < F / 2 := by rw [Finset.mem_Icc] at hi; omega
    by_cases hi_gap : i ∈ S.numericalGaps
    · rw [sum_pow_eq_zero_of_isPseudoSymmetric_aux hPS hF hP hr i hi_gap (by omega) (by omega),
        zero_mul]
    · have hiS : i ∈ S := by simpa [AddSubmonoid.mem_numericalGaps] using hi_gap
      rw [monicDerivCoeff_of_mem P F
        (half_frobenius_add_mem_of_isPseudoSymmetric hPS hF hiS (by omega)), mul_zero]
  rw [hsum, neg_zero, zero_sub, hP.monicDerivCoeff_eq_div F (F / 2),
    (by exact_mod_cast hF_half : (F : K) = 2 * ((F / 2 : ℕ) : K))]
  have hcF := hP.coeff_frobenius_ne_zero hF
  have hhalf_ne : ((F / 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; ring

private lemma frobenius_criticalPowerSum_of_tuple (hPS : IsPseudoSymmetric S) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) :
    criticalPowerSum P F = ((F : K) * P.coeff (F / 2) ^ 2) / (8 * P.coeff F ^ 2) := by
  have h2F : 2 ≤ F := hPS.two_le_frobenius hF
  have hF_half : F = 2 * (F / 2) := (Nat.two_mul_div_two_of_even (hPS.even_frobenius hF)).symm
  rw [criticalPowerSum_eq_neg_sum_sub hP hF hr (by omega) le_rfl, Nat.sub_self,
    monicDerivCoeff_zero, mul_zero, sub_zero]
  have hsum : ∑ i ∈ Finset.Icc 1 (F - 1),
      criticalPowerSum P i * monicDerivCoeff S P F (0 + i) =
      criticalPowerSum P (F / 2) * monicDerivCoeff S P F (F / 2) := by
    simp_rw [zero_add]
    refine Finset.sum_eq_single_of_mem (F / 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      fun i hi hne ↦ ?_
    by_cases hi_gap : i ∈ S.numericalGaps
    · have hi_lt : i < F := by rw [Finset.mem_Icc] at hi; omega
      rw [sum_pow_eq_zero_of_isPseudoSymmetric_aux hPS hF hP hr i hi_gap hne (by omega), zero_mul]
    · have hiS : i ∈ S := by simpa [AddSubmonoid.mem_numericalGaps] using hi_gap
      rw [monicDerivCoeff_of_mem P F hiS, mul_zero]
  rw [hsum, half_frobenius_criticalPowerSum_of_tuple hPS hF hP hr,
    hP.monicDerivCoeff_eq_div F (F / 2),
    (by exact_mod_cast hF_half : (F : K) = 2 * ((F / 2 : ℕ) : K))]
  have hcF := hP.coeff_frobenius_ne_zero hF
  have hhalf_ne : ((F / 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; ring

/-- Over a characteristic-zero field, for any gap polynomial `P` of a pseudo-symmetric numerical
semigroup `S` with Frobenius number `F`, the power sum `∑ i, r i ^ g` of any critical point tuple
`r` vanishes at every gap `g ∉ {F / 2, F}`. -/
theorem sum_pow_eq_zero_of_isPseudoSymmetric_isGapPolynomial (hPS : IsPseudoSymmetric S) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) {g : ℕ}
    (hg : g ∈ S.numericalGaps) (hg_half : g ≠ F / 2) (hg_frob : g ≠ F) :
    ∑ i : Fin (F - 1), r i ^ g = 0 := by
  rw [hr.sum_pow_eq_criticalPowerSum]
  exact sum_pow_eq_zero_of_isPseudoSymmetric_aux hPS hF hP hr g hg hg_half hg_frob

/-- Over an algebraically closed field of characteristic zero, for any gap polynomial `P` of a
pseudo-symmetric numerical semigroup `S` with Frobenius number `F`, `criticalPowerSum P g = 0` for
every gap `g ∉ {F / 2, F}`. -/
theorem criticalPowerSum_eq_zero_of_isPseudoSymmetric_isGapPolynomial [IsAlgClosed K]
    (hPS : IsPseudoSymmetric S) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K}
    (hP : IsGapPolynomial S P) {g : ℕ} (hg : g ∈ S.numericalGaps) (hg_half : g ≠ F / 2)
    (hg_frob : g ≠ F) : criticalPowerSum P g = 0 :=
  let ⟨_, hr⟩ := hP.exists_isCriticalPointTuple hF
  sum_pow_eq_zero_of_isPseudoSymmetric_aux hPS hF hP hr g hg hg_half hg_frob

/-- Over a characteristic-zero field, for any gap polynomial `P` of a pseudo-symmetric numerical
semigroup `S` with Frobenius number `F`, `∑ i, r i ^ (F / 2) = -(F * c_{F/2}) / (4 * c_F)`. -/
theorem sum_pow_half_frobenius_of_isPseudoSymmetric_isGapPolynomial (hPS : IsPseudoSymmetric S)
    {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) :
    ∑ i : Fin (F - 1), r i ^ (F / 2) = -((F : K) * P.coeff (F / 2)) / (4 * P.coeff F) := by
  rw [hr.sum_pow_eq_criticalPowerSum]
  exact half_frobenius_criticalPowerSum_of_tuple hPS hF hP hr

/-- Over an algebraically closed field of characteristic zero, for any gap polynomial `P` of a
pseudo-symmetric numerical semigroup `S` with Frobenius number `F`,
`criticalPowerSum P (F / 2) = -(F * c_{F/2}) / (4 * c_F)`. -/
theorem criticalPowerSum_half_frobenius_of_isPseudoSymmetric_isGapPolynomial [IsAlgClosed K]
    (hPS : IsPseudoSymmetric S) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K}
    (hP : IsGapPolynomial S P) :
    criticalPowerSum P (F / 2) = -((F : K) * P.coeff (F / 2)) / (4 * P.coeff F) :=
  let ⟨_, hr⟩ := hP.exists_isCriticalPointTuple hF
  half_frobenius_criticalPowerSum_of_tuple hPS hF hP hr

private lemma half_ratio_ne_zero_iff {F : ℕ} (hFpos : 1 ≤ F) {c cF : K} (hcF : cF ≠ 0) :
    -((F : K) * c) / (4 * cF) ≠ 0 ↔ c ≠ 0 := by
  have hF0 : (F : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ne_eq, div_eq_zero_iff, neg_eq_zero, mul_eq_zero]
  simp [hF0, mul_ne_zero (by norm_num : (4 : K) ≠ 0) hcF]

private lemma frob_ratio_ne_zero_iff {F : ℕ} (hFpos : 1 ≤ F) {c cF : K} (hcF : cF ≠ 0) :
    ((F : K) * c ^ 2) / (8 * cF ^ 2) ≠ 0 ↔ c ≠ 0 := by
  have hF0 : (F : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ne_eq, div_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff]
  simp [hF0, mul_ne_zero (by norm_num : (8 : K) ≠ 0) (pow_ne_zero 2 hcF)]

/-- Over a characteristic-zero field, for any gap polynomial `P` of a pseudo-symmetric numerical
semigroup `S` with Frobenius number `F`, `∑ i, r i ^ (F / 2) ≠ 0` iff `P.coeff (F / 2) ≠ 0`. -/
theorem sum_pow_half_ne_zero_iff_of_isPseudoSymmetric (hPS : IsPseudoSymmetric S) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) :
    ∑ i : Fin (F - 1), r i ^ (F / 2) ≠ 0 ↔ P.coeff (F / 2) ≠ 0 := by
  rw [sum_pow_half_frobenius_of_isPseudoSymmetric_isGapPolynomial hPS hF hP hr]
  exact half_ratio_ne_zero_iff (pos_of_numericalFrobenius_eq_natCast hPS.isNumericalSemigroup hF)
    (hP.coeff_frobenius_ne_zero hF)

/-- Over an algebraically closed field of characteristic zero, for any gap polynomial `P` of a
pseudo-symmetric numerical semigroup `S` with Frobenius number `F`,
`criticalPowerSum P (F / 2) ≠ 0` iff `P.coeff (F / 2) ≠ 0`. -/
theorem criticalPowerSum_half_ne_zero_iff_of_isPseudoSymmetric [IsAlgClosed K]
    (hPS : IsPseudoSymmetric S) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K}
    (hP : IsGapPolynomial S P) :
    criticalPowerSum P (F / 2) ≠ 0 ↔ P.coeff (F / 2) ≠ 0 := by
  rw [criticalPowerSum_half_frobenius_of_isPseudoSymmetric_isGapPolynomial hPS hF hP]
  exact half_ratio_ne_zero_iff (pos_of_numericalFrobenius_eq_natCast hPS.isNumericalSemigroup hF)
    (hP.coeff_frobenius_ne_zero hF)

/-- Over a characteristic-zero field, for any gap polynomial `P` of a pseudo-symmetric numerical
semigroup `S` with Frobenius number `F`, `∑ i, r i ^ F = (F * c_{F/2} ^ 2) / (8 * c_F ^ 2)`. -/
theorem sum_pow_frobenius_of_isPseudoSymmetric_isGapPolynomial (hPS : IsPseudoSymmetric S) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) :
    ∑ i : Fin (F - 1), r i ^ F = ((F : K) * P.coeff (F / 2) ^ 2) / (8 * P.coeff F ^ 2) := by
  rw [hr.sum_pow_eq_criticalPowerSum]
  exact frobenius_criticalPowerSum_of_tuple hPS hF hP hr

/-- Over an algebraically closed field of characteristic zero, for any gap polynomial `P` of a
pseudo-symmetric numerical semigroup `S` with Frobenius number `F`,
`criticalPowerSum P F = (F * c_{F/2} ^ 2) / (8 * c_F ^ 2)`. -/
theorem criticalPowerSum_frobenius_of_isPseudoSymmetric_isGapPolynomial [IsAlgClosed K]
    (hPS : IsPseudoSymmetric S) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K}
    (hP : IsGapPolynomial S P) :
    criticalPowerSum P F = ((F : K) * P.coeff (F / 2) ^ 2) / (8 * P.coeff F ^ 2) :=
  let ⟨_, hr⟩ := hP.exists_isCriticalPointTuple hF
  frobenius_criticalPowerSum_of_tuple hPS hF hP hr

/-- Over a characteristic-zero field, for any gap polynomial `P` of a pseudo-symmetric numerical
semigroup `S` with Frobenius number `F`, `∑ i, r i ^ F ≠ 0` iff `P.coeff (F / 2) ≠ 0`. -/
theorem sum_pow_frobenius_ne_zero_iff_of_isPseudoSymmetric (hPS : IsPseudoSymmetric S) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) :
    ∑ i : Fin (F - 1), r i ^ F ≠ 0 ↔ P.coeff (F / 2) ≠ 0 := by
  rw [sum_pow_frobenius_of_isPseudoSymmetric_isGapPolynomial hPS hF hP hr]
  exact frob_ratio_ne_zero_iff (pos_of_numericalFrobenius_eq_natCast hPS.isNumericalSemigroup hF)
    (hP.coeff_frobenius_ne_zero hF)

/-- Over an algebraically closed field of characteristic zero, for any gap polynomial `P` of a
pseudo-symmetric numerical semigroup `S` with Frobenius number `F`, `criticalPowerSum P F ≠ 0` iff
`P.coeff (F / 2) ≠ 0`. -/
theorem criticalPowerSum_frobenius_ne_zero_iff_of_isPseudoSymmetric [IsAlgClosed K]
    (hPS : IsPseudoSymmetric S) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K}
    (hP : IsGapPolynomial S P) :
    criticalPowerSum P F ≠ 0 ↔ P.coeff (F / 2) ≠ 0 := by
  rw [criticalPowerSum_frobenius_of_isPseudoSymmetric_isGapPolynomial hPS hF hP]
  exact frob_ratio_ne_zero_iff (pos_of_numericalFrobenius_eq_natCast hPS.isNumericalSemigroup hF)
    (hP.coeff_frobenius_ne_zero hF)

/-! ### Main Theorem: Vanishing of Critical Power Sums at Gaps -/

private lemma criticalPowerSum_eq_zero_of_isSymmetricNumerical_aux (hSym : S.IsSymmetricNumerical)
    {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) :
    ∀ g ∈ S.numericalGaps, criticalPowerSum P g = 0 := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro hg
    have hg1 : 1 ≤ g := pos_of_mem_numericalGaps hg
    have hgF : g ≤ F := le_of_mem_numericalGaps hF hg
    have hFg_mem : F - g ∈ S := sub_mem_of_isSymmetricNumerical hSym hF hg
    rw [criticalPowerSum_eq_neg_sum_sub hP hF hr hg1 hgF,
      monicDerivCoeff_of_mem P F hFg_mem, mul_zero, sub_zero, neg_eq_zero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i < g := by rw [Finset.mem_Icc] at hi; omega
    by_cases hi_gap : i ∈ S.numericalGaps
    · rw [ih i hi_lt hi_gap, zero_mul]
    · have hiS : i ∈ S := by simpa [AddSubmonoid.mem_numericalGaps] using hi_gap
      rw [monicDerivCoeff_of_mem P F (S.add_mem hFg_mem hiS), mul_zero]

/-- Over a characteristic-zero field, for a symmetric numerical semigroup `S` with Frobenius number
`F` and a gap polynomial `P`, the power sum `∑ i, r i ^ g` of any `(F - 1)`-tuple of critical
points vanishes at every gap `g ∈ S.numericalGaps`. -/
theorem sum_pow_eq_zero_of_isSymmetricNumerical (hSym : S.IsSymmetricNumerical) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) {g : ℕ} (hg : g ∈ S.numericalGaps) :
    ∑ i : Fin (F - 1), r i ^ g = 0 := by
  rw [hr.sum_pow_eq_criticalPowerSum]
  exact criticalPowerSum_eq_zero_of_isSymmetricNumerical_aux hSym hF hP hr g hg

/-- Over an algebraically closed field of characteristic zero, `criticalPowerSum P g = 0` for
every gap `g` of a symmetric numerical semigroup `S` and gap polynomial `P`. -/
theorem criticalPowerSum_eq_zero_of_isSymmetricNumerical [IsAlgClosed K]
    (hSym : S.IsSymmetricNumerical) {P : Polynomial K} (hP : IsGapPolynomial S P) {g : ℕ}
    (hg : g ∈ S.numericalGaps) : criticalPowerSum P g = 0 :=
  let ⟨_, hF, _⟩ := hP.exists_frobenius
  let ⟨_, hr⟩ := hP.exists_isCriticalPointTuple hF
  criticalPowerSum_eq_zero_of_isSymmetricNumerical_aux hSym hF hP hr g hg

/-- Over a characteristic-zero field, for a pseudo-symmetric numerical semigroup `S` with Frobenius
number `F` and a pseudo-gap polynomial `P`, the power sum `∑ i, r i ^ g` of any `(F - 1)`-tuple of
critical points vanishes at every gap `g ∈ S.numericalGaps`. -/
theorem sum_pow_eq_zero_of_isPseudoSymmetric (hPS : IsPseudoSymmetric S) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsPseudoGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) {g : ℕ} (hg : g ∈ S.numericalGaps) :
    ∑ i : Fin (F - 1), r i ^ g = 0 := by
  rw [hr.sum_pow_eq_criticalPowerSum]
  by_cases hg_half : g = F / 2
  · rw [hg_half, half_frobenius_criticalPowerSum_of_tuple hPS hF hP.isGapPolynomial hr,
      hP.coeff_half_frobenius hF, mul_zero, neg_zero, zero_div]
  · by_cases hg_frob : g = F
    · rw [hg_frob, frobenius_criticalPowerSum_of_tuple hPS hF hP.isGapPolynomial hr,
        hP.coeff_half_frobenius hF, sq, mul_zero, mul_zero, zero_div]
    · exact sum_pow_eq_zero_of_isPseudoSymmetric_aux hPS hF hP.isGapPolynomial hr g hg hg_half
        hg_frob

/-- Over an algebraically closed field of characteristic zero, `criticalPowerSum P g = 0` for
every gap `g` of a pseudo-symmetric numerical semigroup `S` and pseudo-gap polynomial `P`. -/
theorem criticalPowerSum_eq_zero_of_isPseudoSymmetric [IsAlgClosed K] (hPS : IsPseudoSymmetric S)
    {P : Polynomial K} (hP : IsPseudoGapPolynomial S P) {g : ℕ} (hg : g ∈ S.numericalGaps) :
    criticalPowerSum P g = 0 := by
  obtain ⟨_, hF, -⟩ := hP.exists_frobenius
  obtain ⟨_, hr⟩ := hP.isGapPolynomial.exists_isCriticalPointTuple hF
  rw [← hr.sum_pow_eq_criticalPowerSum]; exact sum_pow_eq_zero_of_isPseudoSymmetric hPS hF hP hr hg

/-- Unified tuple form of critical power-sum vanishing at every gap `g ∈ S.numericalGaps` when `S`
is symmetric with gap polynomial `P` or pseudo-symmetric with pseudo-gap polynomial `P`. -/
theorem sum_pow_eq_zero {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ))
    {P : Polynomial K} (hSP : (S.IsSymmetricNumerical ∧ IsGapPolynomial S P) ∨
      (IsPseudoSymmetric S ∧ IsPseudoGapPolynomial S P)) {r : Fin (F - 1) → K}
    (hr : IsCriticalPointTuple P r) {g : ℕ} (hg : g ∈ S.numericalGaps) :
    ∑ i : Fin (F - 1), r i ^ g = 0 := by
  rcases hSP with ⟨hSym, hP⟩ | ⟨hPS, hP⟩ <;>
    [exact sum_pow_eq_zero_of_isSymmetricNumerical hSym hF hP hr hg;
     exact sum_pow_eq_zero_of_isPseudoSymmetric hPS hF hP hr hg]

/-- Unified multiset form of critical power-sum vanishing at every gap `g ∈ S.numericalGaps` over
an algebraically closed field of characteristic zero. -/
theorem criticalPowerSum_eq_zero [IsAlgClosed K] {P : Polynomial K}
    (hSP : (S.IsSymmetricNumerical ∧ IsGapPolynomial S P) ∨
      (IsPseudoSymmetric S ∧ IsPseudoGapPolynomial S P)) {g : ℕ} (hg : g ∈ S.numericalGaps) :
    criticalPowerSum P g = 0 := by
  rcases hSP with ⟨hSym, hP⟩ | ⟨hPS, hP⟩ <;>
    [exact criticalPowerSum_eq_zero_of_isSymmetricNumerical hSym hP hg;
     exact criticalPowerSum_eq_zero_of_isPseudoSymmetric hPS hP hg]

end CharZeroField

/-! ### Concrete Symmetric and Pseudo-Symmetric Semigroup Witnesses -/

/-- The symmetric numerical semigroup `⟨4, 5⟩ = {0, 4, 5, 8, 9, 10, 12, 13, 14, …}`. -/
@[nolint defsWithUnderscore]
def exampleSymmetricSemigroup : AddSubmonoid ℕ := AddSubmonoid.closure ({4, 5} : Set ℕ)

/-- Definitional unfolding of `exampleSymmetricSemigroup`. -/
theorem exampleSymmetricSemigroup_def :
    exampleSymmetricSemigroup = AddSubmonoid.closure ({4, 5} : Set ℕ) := by rfl

/-- `exampleSymmetricSemigroup` (`⟨4, 5⟩`) is a numerical semigroup. -/
theorem isNumericalSemigroup_exampleSymmetricSemigroup :
    exampleSymmetricSemigroup.IsNumericalSemigroup := by
  rw [exampleSymmetricSemigroup_def, AddSubmonoid.isNumericalSemigroup_closure_pair_iff]; decide

/-- The gap set of `exampleSymmetricSemigroup` (`⟨4, 5⟩`) is `{1, 2, 3, 6, 7, 11}`. -/
theorem numericalGaps_exampleSymmetricSemigroup :
    exampleSymmetricSemigroup.numericalGaps = {1, 2, 3, 6, 7, 11} := by
  rw [exampleSymmetricSemigroup_def]; ext n
  have hf := frobeniusNumber_iff.mp
    (frobeniusNumber_pair (m := 4) (n := 5) (by decide) (by decide) (by decide))
  by_cases hn : n ≤ 11
  · simp only [AddSubmonoid.mem_numericalGaps, AddSubmonoid.mem_closure_pair, smul_eq_mul]
    interval_cases n <;> norm_num
    all_goals first
      | omega | exact ⟨1, 0, rfl⟩ | exact ⟨0, 1, rfl⟩
      | exact ⟨2, 0, rfl⟩ | exact ⟨1, 1, rfl⟩ | exact ⟨0, 2, rfl⟩
  · simp only [AddSubmonoid.mem_numericalGaps, hf.2 n (by omega), not_true, Set.mem_insert_iff,
      Set.mem_singleton_iff, false_iff]; omega

@[simp, grind =]
theorem mem_exampleSymmetricSemigroup_iff {n : ℕ} :
    n ∈ exampleSymmetricSemigroup ↔ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 6 ∧ n ≠ 7 ∧ n ≠ 11 := by
  rw [← not_iff_not, ← AddSubmonoid.mem_numericalGaps, numericalGaps_exampleSymmetricSemigroup]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- The Frobenius number of `exampleSymmetricSemigroup` (`⟨4, 5⟩`) is `11`. -/
theorem numericalFrobenius_exampleSymmetricSemigroup :
    exampleSymmetricSemigroup.numericalFrobenius = (11 : ℕ) := by
  rw [exampleSymmetricSemigroup.numericalFrobenius_eq_natCast_iff 11]
  exact ⟨by simp, fun k hk ↦ mem_exampleSymmetricSemigroup_iff.mpr (by omega)⟩

/-- `exampleSymmetricSemigroup` (`⟨4, 5⟩`) is a symmetric numerical semigroup. -/
theorem isSymmetricNumerical_exampleSymmetricSemigroup :
    exampleSymmetricSemigroup.IsSymmetricNumerical := by
  rw [isSymmetricNumerical_iff_sub_mem isNumericalSemigroup_exampleSymmetricSemigroup
    numericalFrobenius_exampleSymmetricSemigroup]
  intro i hi; rw [numericalGaps_exampleSymmetricSemigroup] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Concrete complex gap polynomial `z^11 + z^7 + z^3 + z` for `⟨4, 5⟩`. -/
@[nolint defsWithUnderscore]
noncomputable def exampleGapPolynomial : Polynomial ℂ :=
  Polynomial.X ^ 11 + Polynomial.X ^ 7 + Polynomial.X ^ 3 + Polynomial.X

/-- Definitional unfolding of `exampleGapPolynomial`. -/
theorem exampleGapPolynomial_def : exampleGapPolynomial =
    (Polynomial.X ^ 11 + Polynomial.X ^ 7 + Polynomial.X ^ 3 + Polynomial.X : Polynomial ℂ) := by
  rfl

@[simp, grind =]
theorem coeff_exampleGapPolynomial (n : ℕ) : exampleGapPolynomial.coeff n =
    if n = 11 ∨ n = 7 ∨ n = 3 ∨ n = 1 then (1 : ℂ) else 0 := by
  rw [exampleGapPolynomial_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  split_ifs <;> norm_num <;> omega

@[simp, grind =]
theorem eval_exampleGapPolynomial (z : ℂ) :
    exampleGapPolynomial.eval z = z ^ 11 + z ^ 7 + z ^ 3 + z := by simp [exampleGapPolynomial_def]

/-- `exampleGapPolynomial` is a gap polynomial of `exampleSymmetricSemigroup` (`⟨4, 5⟩`). -/
theorem isGapPolynomial_exampleGapPolynomial :
    IsGapPolynomial exampleSymmetricSemigroup exampleGapPolynomial := by
  rw [isGapPolynomial_iff_of_numericalFrobenius numericalFrobenius_exampleSymmetricSemigroup]
  refine ⟨fun n hn ↦ ?_, by simp⟩
  rw [coeff_exampleGapPolynomial] at hn; rw [numericalGaps_exampleSymmetricSemigroup]
  split_ifs at hn with h
  · rcases h with rfl | rfl | rfl | rfl <;> simp
  · exact (hn rfl).elim

/-- `exampleGapPolynomial` admits a `10`-tuple of complex critical points. -/
theorem exists_isCriticalPointTuple_exampleGapPolynomial :
    ∃ r : Fin 10 → ℂ, IsCriticalPointTuple exampleGapPolynomial r := by
  simpa using isGapPolynomial_exampleGapPolynomial.exists_isCriticalPointTuple
    numericalFrobenius_exampleSymmetricSemigroup

/-- Critical power sums of `z^11 + z^7 + z^3 + z` over `⟨4, 5⟩` vanish at every gap. -/
theorem exampleGapPolynomial_criticalPowerSum_eq_zero {g : ℕ}
    (hg : g ∈ exampleSymmetricSemigroup.numericalGaps) :
    criticalPowerSum exampleGapPolynomial g = 0 :=
  criticalPowerSum_eq_zero_of_isSymmetricNumerical isSymmetricNumerical_exampleSymmetricSemigroup
    isGapPolynomial_exampleGapPolynomial hg

/-- Tuple critical power sums of `z^11 + z^7 + z^3 + z` over `⟨4, 5⟩` vanish at every gap. -/
theorem exampleGapPolynomial_sum_pow_eq_zero {r : Fin 10 → ℂ}
    (hr : IsCriticalPointTuple exampleGapPolynomial r) {g : ℕ}
    (hg : g ∈ exampleSymmetricSemigroup.numericalGaps) : ∑ i : Fin 10, r i ^ g = 0 :=
  sum_pow_eq_zero_of_isSymmetricNumerical isSymmetricNumerical_exampleSymmetricSemigroup
    numericalFrobenius_exampleSymmetricSemigroup isGapPolynomial_exampleGapPolynomial hr hg

/-- The pseudo-symmetric numerical semigroup `⟨4, 5, 7⟩ = {0, 4, 5, 7, 8, 9, 10, …}`. -/
@[nolint defsWithUnderscore]
def examplePseudoSymmetricSemigroup : AddSubmonoid ℕ := AddSubmonoid.closure ({4, 5, 7} : Set ℕ)

/-- Definitional unfolding of `examplePseudoSymmetricSemigroup`. -/
theorem examplePseudoSymmetricSemigroup_def :
    examplePseudoSymmetricSemigroup = AddSubmonoid.closure ({4, 5, 7} : Set ℕ) := by rfl

@[simp, grind =]
theorem mem_examplePseudoSymmetricSemigroup_iff {n : ℕ} :
    n ∈ examplePseudoSymmetricSemigroup ↔ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 6 := by
  rw [examplePseudoSymmetricSemigroup_def]
  refine ⟨fun hn ↦ AddSubmonoid.closure_induction
    (fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> omega) (by omega)
    (fun a b _ _ ha hb ↦ by omega) hn, fun hn ↦ ?_⟩
  let S := AddSubmonoid.closure ({4, 5, 7} : Set ℕ)
  have h4 : (4 : ℕ) ∈ S := AddSubmonoid.subset_closure (by simp)
  have h5 : (5 : ℕ) ∈ S := AddSubmonoid.subset_closure (by simp)
  have h7 : (7 : ℕ) ∈ S := AddSubmonoid.subset_closure (by simp)
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h0 | h1 | h2 | h3
  · exact (by simp [smul_eq_mul]; omega : n = (n / 4) • 4) ▸ nsmul_mem h4 _
  · exact (by simp [smul_eq_mul]; omega : n = ((n - 5) / 4) • 4 + 5) ▸ add_mem (nsmul_mem h4 _) h5
  · exact (by simp [smul_eq_mul]; omega : n = ((n - 10) / 4) • 4 + 2 • 5) ▸
      add_mem (nsmul_mem h4 _) (nsmul_mem h5 2)
  · exact (by simp [smul_eq_mul]; omega : n = ((n - 7) / 4) • 4 + 7) ▸ add_mem (nsmul_mem h4 _) h7

/-- The gap set of `examplePseudoSymmetricSemigroup` (`⟨4, 5, 7⟩`) is `{1, 2, 3, 6}`. -/
theorem numericalGaps_examplePseudoSymmetricSemigroup :
    examplePseudoSymmetricSemigroup.numericalGaps = {1, 2, 3, 6} := by
  ext n; simp only [AddSubmonoid.mem_numericalGaps, mem_examplePseudoSymmetricSemigroup_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- The Frobenius number of `examplePseudoSymmetricSemigroup` (`⟨4, 5, 7⟩`) is `6`. -/
theorem numericalFrobenius_examplePseudoSymmetricSemigroup :
    examplePseudoSymmetricSemigroup.numericalFrobenius = (6 : ℕ) := by
  rw [examplePseudoSymmetricSemigroup.numericalFrobenius_eq_natCast_iff 6]
  exact ⟨by simp, fun k hk ↦ mem_examplePseudoSymmetricSemigroup_iff.mpr (by omega)⟩

/-- `examplePseudoSymmetricSemigroup` (`⟨4, 5, 7⟩`) is a numerical semigroup. -/
theorem isNumericalSemigroup_examplePseudoSymmetricSemigroup :
    examplePseudoSymmetricSemigroup.IsNumericalSemigroup :=
  isNumericalSemigroup_of_numericalFrobenius_eq_natCast
    numericalFrobenius_examplePseudoSymmetricSemigroup

/-- `examplePseudoSymmetricSemigroup` (`⟨4, 5, 7⟩`) is a pseudo-symmetric numerical semigroup. -/
theorem isPseudoSymmetric_examplePseudoSymmetricSemigroup :
    IsPseudoSymmetric examplePseudoSymmetricSemigroup := by
  rw [isPseudoSymmetric_iff_of_numericalFrobenius
    numericalFrobenius_examplePseudoSymmetricSemigroup]
  refine ⟨⟨3, rfl⟩, fun i hi hne ↦ ?_⟩; rw [numericalGaps_examplePseudoSymmetricSemigroup] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> first | exact (hne rfl).elim | simp

/-- On the pseudo-symmetric numerical semigroup `⟨4, 5, 7⟩` (`F = 6`), the unguarded implication
`∀ i ∈ S, F / 2 + i ∈ S` fails at `i = 0` (`0 ∈ S` whereas `3 ∉ S`). -/
theorem not_forall_half_frobenius_add_mem_examplePseudoSymmetricSemigroup :
    IsPseudoSymmetric examplePseudoSymmetricSemigroup ∧
      examplePseudoSymmetricSemigroup.numericalFrobenius = (6 : ℕ) ∧
      ¬ ∀ i ∈ examplePseudoSymmetricSemigroup, 6 / 2 + i ∈ examplePseudoSymmetricSemigroup :=
  ⟨isPseudoSymmetric_examplePseudoSymmetricSemigroup,
    numericalFrobenius_examplePseudoSymmetricSemigroup,
    fun h ↦ by have h3 := h 0 examplePseudoSymmetricSemigroup.zero_mem; simp at h3⟩

/-- Concrete complex pseudo-gap polynomial `z^6 + z^2 + z` for `⟨4, 5, 7⟩`. -/
@[nolint defsWithUnderscore]
noncomputable def examplePseudoGapPolynomial : Polynomial ℂ :=
  Polynomial.X ^ 6 + Polynomial.X ^ 2 + Polynomial.X

/-- Definitional unfolding of `examplePseudoGapPolynomial`. -/
theorem examplePseudoGapPolynomial_def : examplePseudoGapPolynomial =
    (Polynomial.X ^ 6 + Polynomial.X ^ 2 + Polynomial.X : Polynomial ℂ) := by rfl

@[simp, grind =]
theorem coeff_examplePseudoGapPolynomial (n : ℕ) : examplePseudoGapPolynomial.coeff n =
    if n = 6 ∨ n = 2 ∨ n = 1 then (1 : ℂ) else 0 := by
  rw [examplePseudoGapPolynomial_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  split_ifs <;> norm_num <;> omega

@[simp, grind =]
theorem eval_examplePseudoGapPolynomial (z : ℂ) :
    examplePseudoGapPolynomial.eval z = z ^ 6 + z ^ 2 + z := by
  simp [examplePseudoGapPolynomial_def]

/-- `examplePseudoGapPolynomial` is a pseudo-gap polynomial of `⟨4, 5, 7⟩`. -/
theorem isPseudoGapPolynomial_examplePseudoGapPolynomial :
    IsPseudoGapPolynomial examplePseudoSymmetricSemigroup examplePseudoGapPolynomial := by
  rw [isPseudoGapPolynomial_iff_of_numericalFrobenius
    numericalFrobenius_examplePseudoSymmetricSemigroup]
  refine ⟨⟨3, rfl⟩, fun n hn ↦ ?_, by simp⟩
  rw [coeff_examplePseudoGapPolynomial] at hn; rw [numericalGaps_examplePseudoSymmetricSemigroup]
  split_ifs at hn with h
  · rcases h with rfl | rfl | rfl <;> simp
  · exact (hn rfl).elim

/-- `examplePseudoGapPolynomial` admits a `5`-tuple of complex critical points. -/
theorem exists_isCriticalPointTuple_examplePseudoGapPolynomial :
    ∃ r : Fin 5 → ℂ, IsCriticalPointTuple examplePseudoGapPolynomial r := by
  simpa using isPseudoGapPolynomial_examplePseudoGapPolynomial.isGapPolynomial
    |>.exists_isCriticalPointTuple numericalFrobenius_examplePseudoSymmetricSemigroup

/-- Critical power sums of `z^6 + z^2 + z` over `⟨4, 5, 7⟩` vanish at every gap. -/
theorem examplePseudoGapPolynomial_criticalPowerSum_eq_zero {g : ℕ}
    (hg : g ∈ examplePseudoSymmetricSemigroup.numericalGaps) :
    criticalPowerSum examplePseudoGapPolynomial g = 0 :=
  criticalPowerSum_eq_zero_of_isPseudoSymmetric isPseudoSymmetric_examplePseudoSymmetricSemigroup
    isPseudoGapPolynomial_examplePseudoGapPolynomial hg

/-- Tuple critical power sums of `z^6 + z^2 + z` over `⟨4, 5, 7⟩` vanish at every gap. -/
theorem examplePseudoGapPolynomial_sum_pow_eq_zero {r : Fin 5 → ℂ}
    (hr : IsCriticalPointTuple examplePseudoGapPolynomial r) {g : ℕ}
    (hg : g ∈ examplePseudoSymmetricSemigroup.numericalGaps) : ∑ i : Fin 5, r i ^ g = 0 :=
  sum_pow_eq_zero_of_isPseudoSymmetric isPseudoSymmetric_examplePseudoSymmetricSemigroup
    numericalFrobenius_examplePseudoSymmetricSemigroup
    isPseudoGapPolynomial_examplePseudoGapPolynomial hr hg

/-- Concrete benchmark for an unomitted middle term `z^3` on `⟨4, 5, 7⟩` (`F = 6`): for
`P = z^6 + z^3 + z`, `p_1 = p_2 = 0`, `p_3 = -3 / 2`, and `p_6 = 3 / 4`. -/
theorem criticalPowerSums_unomitted_examplePseudoSymmetricSemigroup :
    let P : Polynomial ℂ := Polynomial.X ^ 6 + Polynomial.X ^ 3 + Polynomial.X
    IsGapPolynomial examplePseudoSymmetricSemigroup P ∧
      criticalPowerSum P 1 = 0 ∧ criticalPowerSum P 2 = 0 ∧
      criticalPowerSum P 3 = -3 / 2 ∧ criticalPowerSum P 6 = 3 / 4 := by
  intro P
  have hPcoeff : ∀ n : ℕ, P.coeff n = if n = 6 ∨ n = 3 ∨ n = 1 then (1 : ℂ) else 0 := fun n ↦ by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    split_ifs <;> norm_num <;> omega
  have hP : IsGapPolynomial examplePseudoSymmetricSemigroup P := by
    rw [isGapPolynomial_iff_of_numericalFrobenius
      numericalFrobenius_examplePseudoSymmetricSemigroup]
    refine ⟨fun n hn ↦ ?_, by rw [hPcoeff 6]; norm_num⟩
    rw [hPcoeff] at hn; rw [numericalGaps_examplePseudoSymmetricSemigroup]
    split_ifs at hn with h
    · rcases h with rfl | rfl | rfl <;> simp
    · exact (hn rfl).elim
  have hPS := isPseudoSymmetric_examplePseudoSymmetricSemigroup
  have hF := numericalFrobenius_examplePseudoSymmetricSemigroup
  have h3 := criticalPowerSum_half_frobenius_of_isPseudoSymmetric_isGapPolynomial hPS hF hP
  have h6 := criticalPowerSum_frobenius_of_isPseudoSymmetric_isGapPolynomial hPS hF hP
  rw [hPcoeff 3, hPcoeff 6] at h3 h6
  exact ⟨hP,
    criticalPowerSum_eq_zero_of_isPseudoSymmetric_isGapPolynomial hPS hF hP
      (by rw [numericalGaps_examplePseudoSymmetricSemigroup]; simp) (by decide) (by decide),
    criticalPowerSum_eq_zero_of_isPseudoSymmetric_isGapPolynomial hPS hF hP
      (by rw [numericalGaps_examplePseudoSymmetricSemigroup]; simp) (by decide) (by decide),
    by rw [h3]; norm_num, by rw [h6]; norm_num⟩

end Papers.arxiv_2609_03049
