module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aishwarya P. Das, Durgesh Kumar, "A Quantum
   Latin Square of Order Six with Cardinality 29", arXiv:2608.12607,
   https://arxiv.org/abs/2608.12607. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12607.Preliminaries
public import Papers.arxiv_2608_12607.Verification
public import Papers.arxiv_2608_12607.Signatures

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Projective Separation of Off-Diagonal Rays and Main Existence Theorem

Verification under standard Lean axioms that the 28 canonical off-diagonal representatives `rep28`
lie on pairwise distinct projective rays, yielding the exact ray-class matrix `C29`, off-diagonal
ray count `28`, cardinality `29` for `Φ₂₉`, and the existence of a real quantum Latin square of
order six with cardinality `29`.

## Main declarations

- `C29`, `C29_def`, `C29_diag`, `C29_offDiag`, `C29_table`: the `6 × 6` ray-class label matrix
  into `Fin 29`.
- `supportCode`, `vecSupport_rep28`: exact coordinate supports of all 28 representatives `rep28`.
- `ratio1234`, `ratio1234_apply`, `ratio1234_eq_of_smul`: projective ratio pair
  `r(x) = (x₄ / x₁, x₂ / (√481 x₁))` separating the support `{1, 2, 3, 4}` classes.
- `rep28_1_ratio_2_0`, ..., `rep28_27_ratio_2_0`: exact separating coordinate ratios for every
  multi-element support group.
- `sepInvariant`, `sepInvariant_injective`, `rep28_prop_iff`: injective rational projective
  signature separating all 28 off-diagonal ray classes.
- `V29_offDiagRayCard`: `V29.toComplex.offDiagRayCard = 28`.
- `Phi29_ray_eq_iff`: two cells of `Φ₂₉` represent the same projective ray if and only if they
  have the same entry in `C29`.
- `Phi29_card`: `Phi29.card = 29`.
- `exists_real_qls6_card_29`: there exists a real quantum Latin square of order six with
  cardinality `29`.

## Source correspondence

From `QLS6_cardinality_29.tex` (`arXiv:2608.12607`):
- Section 1, Theorem 1.1 (`QLS6_cardinality_29.tex:87-89`) and Section 3 proof: `Phi29_card`,
  `exists_real_qls6_card_29`.
- Appendix A:
  - Eq. (27): `C29`, `C29_table`, `Phi29_ray_eq_iff`.
  - Table 1: `supportCode`, `vecSupport_rep28`, `ratio1234`, exact ratio
    lemmas, `sepInvariant`, `rep28_prop_iff`, `V29_offDiagRayCard`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12607

/-! ### Ray-class label matrix `C29` -/

/-- The `6 × 6` ray-class label matrix assigning `0` to the six diagonal cells and
`(offDiagLabel i j hij).succ` (labels `1..28`) to the thirty off-diagonal cells. -/
@[nolint defsWithUnderscore]
def C29 (i j : Fin 6) : Fin 29 :=
  if hij : i = j then 0 else (offDiagLabel i j hij).succ

/-- Definitional unfolding of `C29`. -/
theorem C29_def (i j : Fin 6) :
    C29 i j = if hij : i = j then 0 else (offDiagLabel i j hij).succ := by rfl

@[simp]
theorem C29_diag (i : Fin 6) : C29 i i = 0 := by
  simp [C29_def]

@[simp]
theorem C29_offDiag {i j : Fin 6} (hij : i ≠ j) :
    C29 i j = (offDiagLabel i j hij).succ := by
  simp [C29_def, hij]

/-- A cell of `C29` carries label `0` if and only if it lies on the diagonal. -/
theorem C29_eq_zero_iff (i j : Fin 6) : C29 i j = 0 ↔ i = j := by
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Fin.succ_ne_zero]

/-- Explicit entry-by-entry table of `C29` matching the `6 × 6` ray-class matrix. -/
theorem C29_table :
    (fun i j : Fin 6 ↦ C29 i j) =
      ![![ 0,  1,  3,  4,  5,  6],
        ![ 7,  0,  8,  9,  2, 10],
        ![11, 12,  0,  1, 13, 14],
        ![15, 16, 17,  0, 18, 19],
        ![20, 21, 22, 23,  0, 24],
        ![25, 26,  2, 27, 28,  0]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Label `1` occurs at exactly `(0, 1)` and `(2, 3)`. -/
theorem C29_eq_one_iff (i j : Fin 6) :
    C29 i j = 1 ↔ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;> simp

/-- Label `2` occurs at exactly `(1, 4)` and `(5, 2)`. -/
theorem C29_eq_two_iff (i j : Fin 6) :
    C29 i j = 2 ↔ (i = 1 ∧ j = 4) ∨ (i = 5 ∧ j = 2) := by
  fin_cases i <;> fin_cases j <;> simp

/-- The two repeated off-diagonal vectors in `V29` are `e₀` at `(0, 1), (2, 3)` and `Y` at
`(1, 4), (5, 2)`. -/
theorem V29_repeated_entries :
    V29.entries 0 1 (by decide) = stdBasis 0 ∧
      V29.entries 2 3 (by decide) = stdBasis 0 ∧
      V29.entries 1 4 (by decide) = YVec ∧
      V29.entries 5 2 (by decide) = YVec := by
  simp

/-! ### Coordinate supports of all 28 representatives -/

/-- Exact coordinate support in `Finset (Fin 5)` of the `k`-th canonical off-diagonal
representative `rep28 k`. -/
@[nolint defsWithUnderscore]
def supportCode (k : Fin 28) : Finset (Fin 5) :=
  match k.val with
  | 0  => {0}
  | 1  => {0, 2}
  | 2  => {1}
  | 3  => {2}
  | 4  => {3}
  | 5  => {4}
  | 6  => {0, 1, 2, 3, 4}
  | 7  => {0, 2, 3, 4}
  | 8  => {1, 3, 4}
  | 9  => {0, 1, 2, 3}
  | 10 => {1, 2, 3, 4}
  | 11 => {1, 2, 3, 4}
  | 12 => {1, 4}
  | 13 => {2, 3}
  | 14 => {1, 2, 3, 4}
  | 15 => {1, 2, 3, 4}
  | 16 => {0, 2, 3}
  | 17 => {1, 4}
  | 18 => {0, 2, 3}
  | 19 => {0, 1, 2, 3, 4}
  | 20 => {1, 2, 3, 4}
  | 21 => {0, 2, 3, 4}
  | 22 => {1, 3, 4}
  | 23 => {0, 1, 2, 3}
  | 24 => {1, 3, 4}
  | 25 => {1, 3, 4}
  | 26 => {1, 3, 4}
  | 27 => {0, 2}
  | _  => ∅

private theorem sqrt481_pos : 0 < Real.sqrt 481 := Real.sqrt_pos.mpr (by norm_num)

private theorem sqrt481_ne_zero : Real.sqrt 481 ≠ 0 := sqrt481_pos.ne'

private theorem sqrt481_sq : Real.sqrt 481 ^ 2 = 481 := Real.sq_sqrt (by norm_num)

/-- Every canonical off-diagonal representative `rep28 k` has coordinate support equal to
`supportCode k`. -/
theorem vecSupport_rep28 (k : Fin 28) :
    vecSupport (rep28 k) = (supportCode k : Set (Fin 5)) := by
  have hs0 : Real.sqrt 481 ≠ 0 := sqrt481_ne_zero
  ext m
  fin_cases k <;> fin_cases m <;> simp [supportCode, hs0]

/-! ### Exact separating coordinate ratios -/

/-- Ordered pair of projective coordinate ratios `(x₄ / x₁, x₂ / (√481 * x₁))` used to separate
the five off-diagonal ray classes with support `{1, 2, 3, 4}`. -/
@[nolint defsWithUnderscore]
noncomputable def ratio1234 (x : EuclideanSpace ℝ (Fin 5)) : ℝ × ℝ :=
  (x 4 / x 1, x 2 / (Real.sqrt 481 * x 1))

@[simp]
theorem ratio1234_apply (x : EuclideanSpace ℝ (Fin 5)) :
    ratio1234 x = (x 4 / x 1, x 2 / (Real.sqrt 481 * x 1)) := by rfl

/-- Nonzero real scalar multiplication preserves `ratio1234` whenever the coordinate `x 1` is
nonzero. -/
theorem ratio1234_eq_of_smul {c : ℝ} (hc : c ≠ 0) {x y : EuclideanSpace ℝ (Fin 5)}
    (h : y = c • x) (hx1 : x 1 ≠ 0) : ratio1234 y = ratio1234 x :=
  Prod.ext (coord_ratio_eq_of_smul hc h hx1) (coord_ratio_sqrt481_eq_of_smul hc h hx1)

private theorem div_eq_of_mul_eq {a b p q : ℝ} (hb : b ≠ 0) (hq : q ≠ 0)
    (h : a * q = p * b) : a / b = p / q :=
  (div_eq_div_iff hb hq).mpr h

private theorem mul_sqrt481_div_mul_sqrt481_eq {a b p q : ℝ} (hb : b ≠ 0) (hq : q ≠ 0)
    (h : a * q = p * b) : (a * Real.sqrt 481) / (b * Real.sqrt 481) = p / q := by
  have hs0 : Real.sqrt 481 ≠ 0 := sqrt481_ne_zero
  refine (div_eq_div_iff (mul_ne_zero hb hs0) hq).mpr ?_
  calc
    a * Real.sqrt 481 * q = (a * q) * Real.sqrt 481 := by ring
    _ = (p * b) * Real.sqrt 481 := by rw [h]
    _ = p * (b * Real.sqrt 481) := by ring

private theorem div_sqrt481_mul_sqrt481_eq {a b p q : ℝ} (hb : b ≠ 0) (hq : q ≠ 0)
    (h : a * q = p * (b * 481)) :
    a / (Real.sqrt 481 * (b * Real.sqrt 481)) = p / q := by
  have hs0 : Real.sqrt 481 ≠ 0 := sqrt481_ne_zero
  have hden : Real.sqrt 481 * (b * Real.sqrt 481) = b * 481 := by
    calc
      Real.sqrt 481 * (b * Real.sqrt 481) = b * Real.sqrt 481 ^ 2 := by ring
      _ = b * 481 := by rw [sqrt481_sq]
  rw [hden]
  exact div_eq_of_mul_eq (mul_ne_zero hb (by norm_num)) hq h

private theorem mul_sqrt481_div_sqrt481_mul_eq {a b p q : ℝ} (hb : b ≠ 0) (hq : q ≠ 0)
    (h : a * q = p * b) : (a * Real.sqrt 481) / (Real.sqrt 481 * b) = p / q := by
  rw [mul_comm (Real.sqrt 481) b]
  exact mul_sqrt481_div_mul_sqrt481_eq hb hq h

-- Support `{0, 2}`: labels `02` (`rep28 1`) and `28` (`rep28 27`)

/-- Exact ratio `x₂ / x₀ = 39 / 80` for `rep28 1`. -/
theorem rep28_1_ratio_2_0 : rep28 1 2 / rep28 1 0 = 39 / 80 := by
  simp

/-- Exact ratio `x₂ / x₀ = -80 / 39` for `rep28 27`. -/
theorem rep28_27_ratio_2_0 : rep28 27 2 / rep28 27 0 = -80 / 39 := by
  simp

-- Support `{0, 1, 2, 3, 4}`: labels `07` (`rep28 6`) and `20` (`rep28 19`)

/-- Exact ratio `x₂ / x₀ = -80 / 39` for `rep28 6`. -/
theorem rep28_6_ratio_2_0 : rep28 6 2 / rep28 6 0 = -80 / 39 := by
  simp only [rep28_6, vec5_two, vec5_zero]
  exact mul_sqrt481_div_mul_sqrt481_eq (by norm_num) (by norm_num) (by norm_num)

/-- Exact ratio `x₂ / x₀ = 1070067615 / 21844238533` for `rep28 19`. -/
theorem rep28_19_ratio_2_0 : rep28 19 2 / rep28 19 0 = 1070067615 / 21844238533 := by
  simp only [rep28_19, vec5_two, vec5_zero]
  exact div_eq_of_mul_eq (by norm_num) (by norm_num) (by norm_num)

-- Support `{0, 2, 3, 4}`: labels `08` (`rep28 7`) and `22` (`rep28 21`)

/-- Exact normalized ratio `x₄ / (√481 * x₀) = -6853 / 10800` for `rep28 7`. -/
theorem rep28_7_ratio_4_0 :
    rep28 7 4 / (Real.sqrt 481 * rep28 7 0) = -6853 / 10800 := by
  simp only [rep28_7, vec5_four, vec5_zero]
  exact div_sqrt481_mul_sqrt481_eq (by norm_num) (by norm_num) (by norm_num)

/-- Exact normalized ratio `x₄ / (√481 * x₀) = 267 / 1925` for `rep28 21`. -/
theorem rep28_21_ratio_4_0 :
    rep28 21 4 / (Real.sqrt 481 * rep28 21 0) = 267 / 1925 := by
  simp only [rep28_21, vec5_four, vec5_zero]
  exact div_sqrt481_mul_sqrt481_eq (by norm_num) (by norm_num) (by norm_num)

-- Support `{1, 3, 4}`: labels `09, 23, 25, 26, 27` (`rep28 8, 22, 24, 25, 26`)

/-- Exact ratio `x₄ / x₁ = -10413 / 53900` for `rep28 8`. -/
theorem rep28_8_ratio_4_1 : rep28 8 4 / rep28 8 1 = -10413 / 53900 := by
  simp only [rep28_8, vec5_four, vec5_one]
  exact div_eq_of_mul_eq (by norm_num) (by norm_num) (by norm_num)

/-- Exact ratio `x₄ / x₁ = -47971 / 1300` for `rep28 22`. -/
theorem rep28_22_ratio_4_1 : rep28 22 4 / rep28 22 1 = -47971 / 1300 := by
  simp only [rep28_22, vec5_four, vec5_one]
  exact div_eq_of_mul_eq (by norm_num) (by norm_num) (by norm_num)

/-- Exact ratio `x₄ / x₁ = -70444321 / 63198300` for `rep28 24`. -/
theorem rep28_24_ratio_4_1 : rep28 24 4 / rep28 24 1 = -70444321 / 63198300 := by
  simp only [rep28_24, vec5_four, vec5_one]
  exact mul_sqrt481_div_mul_sqrt481_eq (by norm_num) (by norm_num) (by norm_num)

/-- Exact ratio `x₄ / x₁ = 49642153 / 57155300` for `rep28 25`. -/
theorem rep28_25_ratio_4_1 : rep28 25 4 / rep28 25 1 = 49642153 / 57155300 := by
  simp only [rep28_25, vec5_four, vec5_one]
  exact mul_sqrt481_div_mul_sqrt481_eq (by norm_num) (by norm_num) (by norm_num)

/-- Exact ratio `x₄ / x₁ = 1100 / 1157` for `rep28 26`. -/
theorem rep28_26_ratio_4_1 : rep28 26 4 / rep28 26 1 = 1100 / 1157 := by
  simp only [rep28_26, vec5_four, vec5_one]
  exact mul_sqrt481_div_mul_sqrt481_eq (by norm_num) (by norm_num) (by norm_num)

-- Support `{0, 1, 2, 3}`: labels `10` (`rep28 9`) and `24` (`rep28 23`)

/-- Exact normalized ratio `x₁ / (√481 * x₀) = -13 / 756` for `rep28 9`. -/
theorem rep28_9_ratio_1_0 :
    rep28 9 1 / (Real.sqrt 481 * rep28 9 0) = -13 / 756 := by
  simp only [rep28_9, vec5_one, vec5_zero]
  exact div_sqrt481_mul_sqrt481_eq (by norm_num) (by norm_num) (by norm_num)

/-- Exact normalized ratio `x₁ / (√481 * x₀) = 28 / 39` for `rep28 23`. -/
theorem rep28_23_ratio_1_0 :
    rep28 23 1 / (Real.sqrt 481 * rep28 23 0) = 28 / 39 := by
  simp only [rep28_23, vec5_one, vec5_zero]
  exact div_sqrt481_mul_sqrt481_eq (by norm_num) (by norm_num) (by norm_num)

-- Support `{1, 2, 3, 4}`: labels `11, 12, 15, 16, 21` (`rep28 10, 11, 14, 15, 20`)

/-- Exact ratio pair `(-55 / 48, -136437 / 17680)` for `rep28 10`. -/
theorem rep28_10_ratio1234 :
    ratio1234 (rep28 10) = (-55 / 48, -136437 / 17680) := by
  simp only [ratio1234_apply, rep28_10, vec5_four, vec5_two, vec5_one]
  exact Prod.ext
    (mul_sqrt481_div_mul_sqrt481_eq (by norm_num) (by norm_num) (by norm_num))
    (div_sqrt481_mul_sqrt481_eq (by norm_num) (by norm_num) (by norm_num))

/-- Exact ratio pair `(-55 / 48, 6205 / 11686857)` for `rep28 11`. -/
theorem rep28_11_ratio1234 :
    ratio1234 (rep28 11) = (-55 / 48, 6205 / 11686857) := by
  simp only [ratio1234_apply, rep28_11, vec5_four, vec5_two, vec5_one]
  exact Prod.ext
    (div_eq_of_mul_eq (by norm_num) (by norm_num) (by norm_num))
    (mul_sqrt481_div_sqrt481_mul_eq (by norm_num) (by norm_num) (by norm_num))

/-- Exact ratio pair `(48 / 55, 1695717 / 105925820)` for `rep28 14`. -/
theorem rep28_14_ratio1234 :
    ratio1234 (rep28 14) = (48 / 55, 1695717 / 105925820) := by
  simp only [ratio1234_apply, rep28_14, vec5_four, vec5_two, vec5_one]
  exact Prod.ext
    (mul_sqrt481_div_mul_sqrt481_eq (by norm_num) (by norm_num) (by norm_num))
    (div_sqrt481_mul_sqrt481_eq (by norm_num) (by norm_num) (by norm_num))

/-- Exact ratio pair `(48 / 55, -10220 / 301977)` for `rep28 15`. -/
theorem rep28_15_ratio1234 :
    ratio1234 (rep28 15) = (48 / 55, -10220 / 301977) := by
  simp only [ratio1234_apply, rep28_15, vec5_four, vec5_two, vec5_one]
  exact Prod.ext
    (div_eq_of_mul_eq (by norm_num) (by norm_num) (by norm_num))
    (mul_sqrt481_div_sqrt481_mul_eq (by norm_num) (by norm_num) (by norm_num))

/-- Exact ratio pair `(1100 / 1157, 3583161 / 11380460)` for `rep28 20`. -/
theorem rep28_20_ratio1234 :
    ratio1234 (rep28 20) = (1100 / 1157, 3583161 / 11380460) := by
  simp only [ratio1234_apply, rep28_20, vec5_four, vec5_two, vec5_one]
  exact Prod.ext
    (div_eq_of_mul_eq (by norm_num) (by norm_num) (by norm_num))
    (mul_sqrt481_div_sqrt481_mul_eq (by norm_num) (by norm_num) (by norm_num))

-- Support `{1, 4}`: labels `13` (`rep28 12`) and `18` (`rep28 17`)

/-- Exact ratio `x₄ / x₁ = 48 / 55` for `rep28 12`. -/
theorem rep28_12_ratio_4_1 : rep28 12 4 / rep28 12 1 = 48 / 55 := by
  simp

/-- Exact ratio `x₄ / x₁ = -55 / 48` for `rep28 17`. -/
theorem rep28_17_ratio_4_1 : rep28 17 4 / rep28 17 1 = -55 / 48 := by
  simp

-- Support `{0, 2, 3}`: labels `17` (`rep28 16`) and `19` (`rep28 18`)

/-- Exact ratio `x₂ / x₀ = -80 / 39` for `rep28 16`. -/
theorem rep28_16_ratio_2_0 : rep28 16 2 / rep28 16 0 = -80 / 39 := by
  simp only [rep28_16, vec5_two, vec5_zero]
  exact div_eq_of_mul_eq (by norm_num) (by norm_num) (by norm_num)

/-- Exact ratio `x₂ / x₀ = 27 / 65` for `rep28 18`. -/
theorem rep28_18_ratio_2_0 : rep28 18 2 / rep28 18 0 = 27 / 65 := by
  simp only [rep28_18, vec5_two, vec5_zero]
  exact div_eq_of_mul_eq (by norm_num) (by norm_num) (by norm_num)

/-! ### Rational separating invariant and pairwise distinctness of `rep28` -/

/-- Exact separating rational signature `(support, r₁, r₂)` assigned to each of the 28 canonical
off-diagonal ray classes. -/
@[nolint defsWithUnderscore]
def sepInvariant (k : Fin 28) : Finset (Fin 5) × ℚ × ℚ :=
  match k.val with
  | 0  => ({0}, 0, 0)
  | 1  => ({0, 2}, 39 / 80, 0)
  | 2  => ({1}, 0, 0)
  | 3  => ({2}, 0, 0)
  | 4  => ({3}, 0, 0)
  | 5  => ({4}, 0, 0)
  | 6  => ({0, 1, 2, 3, 4}, -80 / 39, 0)
  | 7  => ({0, 2, 3, 4}, -6853 / 10800, 0)
  | 8  => ({1, 3, 4}, -10413 / 53900, 0)
  | 9  => ({0, 1, 2, 3}, -13 / 756, 0)
  | 10 => ({1, 2, 3, 4}, -55 / 48, -136437 / 17680)
  | 11 => ({1, 2, 3, 4}, -55 / 48, 6205 / 11686857)
  | 12 => ({1, 4}, 48 / 55, 0)
  | 13 => ({2, 3}, 0, 0)
  | 14 => ({1, 2, 3, 4}, 48 / 55, 1695717 / 105925820)
  | 15 => ({1, 2, 3, 4}, 48 / 55, -10220 / 301977)
  | 16 => ({0, 2, 3}, -80 / 39, 0)
  | 17 => ({1, 4}, -55 / 48, 0)
  | 18 => ({0, 2, 3}, 27 / 65, 0)
  | 19 => ({0, 1, 2, 3, 4}, 1070067615 / 21844238533, 0)
  | 20 => ({1, 2, 3, 4}, 1100 / 1157, 3583161 / 11380460)
  | 21 => ({0, 2, 3, 4}, 267 / 1925, 0)
  | 22 => ({1, 3, 4}, -47971 / 1300, 0)
  | 23 => ({0, 1, 2, 3}, 28 / 39, 0)
  | 24 => ({1, 3, 4}, -70444321 / 63198300, 0)
  | 25 => ({1, 3, 4}, 49642153 / 57155300, 0)
  | 26 => ({1, 3, 4}, 1100 / 1157, 0)
  | 27 => ({0, 2}, -80 / 39, 0)
  | _  => (∅, 0, 0)

private theorem sepInvariant_fst (k : Fin 28) : (sepInvariant k).1 = supportCode k := by
  fin_cases k <;> rfl

private theorem supportCode_eq_cases (a b : Fin 28) (h : supportCode a = supportCode b) :
    a = b ∨
    (a ∈ ({1, 27} : Finset (Fin 28)) ∧ b ∈ ({1, 27} : Finset (Fin 28))) ∨
    (a ∈ ({6, 19} : Finset (Fin 28)) ∧ b ∈ ({6, 19} : Finset (Fin 28))) ∨
    (a ∈ ({7, 21} : Finset (Fin 28)) ∧ b ∈ ({7, 21} : Finset (Fin 28))) ∨
    (a ∈ ({8, 22, 24, 25, 26} : Finset (Fin 28)) ∧
      b ∈ ({8, 22, 24, 25, 26} : Finset (Fin 28))) ∨
    (a ∈ ({9, 23} : Finset (Fin 28)) ∧ b ∈ ({9, 23} : Finset (Fin 28))) ∨
    (a ∈ ({10, 11, 14, 15, 20} : Finset (Fin 28)) ∧
      b ∈ ({10, 11, 14, 15, 20} : Finset (Fin 28))) ∨
    (a ∈ ({12, 17} : Finset (Fin 28)) ∧ b ∈ ({12, 17} : Finset (Fin 28))) ∨
    (a ∈ ({16, 18} : Finset (Fin 28)) ∧ b ∈ ({16, 18} : Finset (Fin 28))) := by
  revert a b h
  decide

private theorem eq_of_sepInvariant_eq_pair {u v a b : Fin 28}
    (hne : (sepInvariant u).2 ≠ (sepInvariant v).2)
    (ha : a ∈ ({u, v} : Finset (Fin 28))) (hb : b ∈ ({u, v} : Finset (Fin 28)))
    (h : sepInvariant a = sepInvariant b) : a = b := by
  have h2 : (sepInvariant a).2 = (sepInvariant b).2 := congrArg Prod.snd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact absurd h2 hne
  · exact absurd h2.symm hne
  · rfl

/-- The 28 separating rational signatures in `sepInvariant` are pairwise distinct. -/
theorem sepInvariant_injective : Function.Injective sepInvariant := by
  intro a b h
  have hsupp : supportCode a = supportCode b := by
    simpa only [sepInvariant_fst] using congrArg Prod.fst h
  have h2 : (sepInvariant a).2 = (sepInvariant b).2 := congrArg Prod.snd h
  rcases supportCode_eq_cases a b hsupp with
    rfl | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rfl
  · exact eq_of_sepInvariant_eq_pair (by norm_num [sepInvariant]) ha hb h
  · exact eq_of_sepInvariant_eq_pair (by norm_num [sepInvariant]) ha hb h
  · exact eq_of_sepInvariant_eq_pair (by norm_num [sepInvariant]) ha hb h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; norm_num [sepInvariant] at h2)
  · exact eq_of_sepInvariant_eq_pair (by norm_num [sepInvariant]) ha hb h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; norm_num [sepInvariant] at h2)
  · exact eq_of_sepInvariant_eq_pair (by norm_num [sepInvariant]) ha hb h
  · exact eq_of_sepInvariant_eq_pair (by norm_num [sepInvariant]) ha hb h

private def supportKind (S : Finset (Fin 5)) : Fin 6 :=
  if S = {0, 2} ∨ S = {0, 1, 2, 3, 4} ∨ S = {0, 2, 3} then 1
  else if S = {0, 2, 3, 4} then 2
  else if S = {1, 3, 4} ∨ S = {1, 4} then 3
  else if S = {0, 1, 2, 3} then 4
  else if S = {1, 2, 3, 4} then 5
  else 0

private noncomputable def projSig (S : Finset (Fin 5)) (x : EuclideanSpace ℝ (Fin 5)) : ℝ × ℝ :=
  match supportKind S with
  | 1 => (x 2 / x 0, 0)
  | 2 => (x 4 / (Real.sqrt 481 * x 0), 0)
  | 3 => (x 4 / x 1, 0)
  | 4 => (x 1 / (Real.sqrt 481 * x 0), 0)
  | 5 => ratio1234 x
  | _ => (0, 0)

private theorem zero_mem_of_supportKind {S : Finset (Fin 5)}
    (hk : supportKind S = 1 ∨ supportKind S = 2 ∨ supportKind S = 4) : (0 : Fin 5) ∈ S := by
  simp only [supportKind] at hk
  split_ifs at hk with h1 h2 h3 h4 h5
  · rcases h1 with rfl | rfl | rfl <;> decide
  · subst h2; decide
  · omega
  · subst h4; decide
  · omega
  · omega

private theorem one_mem_of_supportKind {S : Finset (Fin 5)}
    (hk : supportKind S = 3 ∨ supportKind S = 5) : (1 : Fin 5) ∈ S := by
  simp only [supportKind] at hk
  split_ifs at hk with h1 h2 h3 h4 h5
  · omega
  · omega
  · rcases h3 with rfl | rfl <;> decide
  · omega
  · subst h5; decide
  · omega

private theorem projSig_eq_of_smul {S : Finset (Fin 5)} {c : ℝ} (hc : c ≠ 0)
    {x y : EuclideanSpace ℝ (Fin 5)} (h : y = c • x)
    (hS : vecSupport x = (S : Set (Fin 5))) :
    projSig S y = projSig S x := by
  have hmem : ∀ m : Fin 5, m ∈ S → x m ≠ 0 := fun m hm ↦ by
    have : m ∈ vecSupport x := by rw [hS]; exact hm
    simpa using this
  simp only [projSig]
  cases hk : supportKind S with
  | mk val isLt =>
    match val, isLt with
    | 0, _ => rfl
    | 1, _ =>
      exact Prod.ext
        (coord_ratio_eq_of_smul hc h (hmem 0 (zero_mem_of_supportKind (Or.inl hk)))) rfl
    | 2, _ =>
      exact Prod.ext
        (coord_ratio_sqrt481_eq_of_smul hc h
          (hmem 0 (zero_mem_of_supportKind (Or.inr (Or.inl hk))))) rfl
    | 3, _ =>
      exact Prod.ext
        (coord_ratio_eq_of_smul hc h (hmem 1 (one_mem_of_supportKind (Or.inl hk)))) rfl
    | 4, _ =>
      exact Prod.ext
        (coord_ratio_sqrt481_eq_of_smul hc h
          (hmem 0 (zero_mem_of_supportKind (Or.inr (Or.inr hk))))) rfl
    | 5, _ =>
      exact ratio1234_eq_of_smul hc h (hmem 1 (one_mem_of_supportKind (Or.inr hk)))

private theorem projSig_eq_of_kind0 {k : Fin 28}
    (hk : supportKind (supportCode k) = 0)
    (hsep : (sepInvariant k).2 = (0, 0)) :
    projSig (supportCode k) (rep28 k) =
      (((sepInvariant k).2.1 : ℝ), ((sepInvariant k).2.2 : ℝ)) := by
  rw [projSig, hk]
  simp [hsep]

private theorem projSig_eq_of_kind1 {k : Fin 28}
    (hk : supportKind (supportCode k) = 1)
    (hr : rep28 k 2 / rep28 k 0 = ((sepInvariant k).2.1 : ℝ))
    (h0 : (sepInvariant k).2.2 = 0) :
    projSig (supportCode k) (rep28 k) =
      (((sepInvariant k).2.1 : ℝ), ((sepInvariant k).2.2 : ℝ)) := by
  rw [projSig, hk]
  dsimp only
  rw [hr, h0]
  simp

private theorem projSig_eq_of_kind2 {k : Fin 28}
    (hk : supportKind (supportCode k) = 2)
    (hr : rep28 k 4 / (Real.sqrt 481 * rep28 k 0) = ((sepInvariant k).2.1 : ℝ))
    (h0 : (sepInvariant k).2.2 = 0) :
    projSig (supportCode k) (rep28 k) =
      (((sepInvariant k).2.1 : ℝ), ((sepInvariant k).2.2 : ℝ)) := by
  rw [projSig, hk]
  dsimp only
  rw [hr, h0]
  simp

private theorem projSig_eq_of_kind3 {k : Fin 28}
    (hk : supportKind (supportCode k) = 3)
    (hr : rep28 k 4 / rep28 k 1 = ((sepInvariant k).2.1 : ℝ))
    (h0 : (sepInvariant k).2.2 = 0) :
    projSig (supportCode k) (rep28 k) =
      (((sepInvariant k).2.1 : ℝ), ((sepInvariant k).2.2 : ℝ)) := by
  rw [projSig, hk]
  dsimp only
  rw [hr, h0]
  simp

private theorem projSig_eq_of_kind4 {k : Fin 28}
    (hk : supportKind (supportCode k) = 4)
    (hr : rep28 k 1 / (Real.sqrt 481 * rep28 k 0) = ((sepInvariant k).2.1 : ℝ))
    (h0 : (sepInvariant k).2.2 = 0) :
    projSig (supportCode k) (rep28 k) =
      (((sepInvariant k).2.1 : ℝ), ((sepInvariant k).2.2 : ℝ)) := by
  rw [projSig, hk]
  dsimp only
  rw [hr, h0]
  simp

private theorem projSig_eq_of_kind5 {k : Fin 28}
    (hk : supportKind (supportCode k) = 5)
    (hr : ratio1234 (rep28 k) = (((sepInvariant k).2.1 : ℝ), ((sepInvariant k).2.2 : ℝ))) :
    projSig (supportCode k) (rep28 k) =
      (((sepInvariant k).2.1 : ℝ), ((sepInvariant k).2.2 : ℝ)) := by
  rw [projSig, hk]
  exact hr

private theorem projSig_rep28 (k : Fin 28) :
    projSig (supportCode k) (rep28 k) =
      (((sepInvariant k).2.1 : ℝ), ((sepInvariant k).2.2 : ℝ)) := by
  fin_cases k
  · exact projSig_eq_of_kind0 (k := 0) (by decide) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind1 (k := 1) (by decide)
      (by rw [rep28_1_ratio_2_0]; norm_num [sepInvariant]) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind0 (k := 2) (by decide) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind0 (k := 3) (by decide) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind0 (k := 4) (by decide) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind0 (k := 5) (by decide) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind1 (k := 6) (by decide)
      (by rw [rep28_6_ratio_2_0]; norm_num [sepInvariant]) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind2 (k := 7) (by decide)
      (by rw [rep28_7_ratio_4_0]; norm_num [sepInvariant]) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind3 (k := 8) (by decide)
      (by rw [rep28_8_ratio_4_1]; norm_num [sepInvariant]) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind4 (k := 9) (by decide)
      (by rw [rep28_9_ratio_1_0]; norm_num [sepInvariant]) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind5 (k := 10) (by decide)
      (by rw [rep28_10_ratio1234]; norm_num [sepInvariant])
  · exact projSig_eq_of_kind5 (k := 11) (by decide)
      (by rw [rep28_11_ratio1234]; norm_num [sepInvariant])
  · exact projSig_eq_of_kind3 (k := 12) (by decide)
      (by rw [rep28_12_ratio_4_1]; norm_num [sepInvariant]) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind0 (k := 13) (by decide) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind5 (k := 14) (by decide)
      (by rw [rep28_14_ratio1234]; norm_num [sepInvariant])
  · exact projSig_eq_of_kind5 (k := 15) (by decide)
      (by rw [rep28_15_ratio1234]; norm_num [sepInvariant])
  · exact projSig_eq_of_kind1 (k := 16) (by decide)
      (by rw [rep28_16_ratio_2_0]; norm_num [sepInvariant]) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind3 (k := 17) (by decide)
      (by rw [rep28_17_ratio_4_1]; norm_num [sepInvariant]) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind1 (k := 18) (by decide)
      (by rw [rep28_18_ratio_2_0]; norm_num [sepInvariant]) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind1 (k := 19) (by decide)
      (by rw [rep28_19_ratio_2_0]; norm_num [sepInvariant]) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind5 (k := 20) (by decide)
      (by rw [rep28_20_ratio1234]; norm_num [sepInvariant])
  · exact projSig_eq_of_kind2 (k := 21) (by decide)
      (by rw [rep28_21_ratio_4_0]; norm_num [sepInvariant]) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind3 (k := 22) (by decide)
      (by rw [rep28_22_ratio_4_1]; norm_num [sepInvariant]) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind4 (k := 23) (by decide)
      (by rw [rep28_23_ratio_1_0]; norm_num [sepInvariant]) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind3 (k := 24) (by decide)
      (by rw [rep28_24_ratio_4_1]; norm_num [sepInvariant]) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind3 (k := 25) (by decide)
      (by rw [rep28_25_ratio_4_1]; norm_num [sepInvariant]) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind3 (k := 26) (by decide)
      (by rw [rep28_26_ratio_4_1]; norm_num [sepInvariant]) (by norm_num [sepInvariant])
  · exact projSig_eq_of_kind1 (k := 27) (by decide)
      (by rw [rep28_27_ratio_2_0]; norm_num [sepInvariant]) (by norm_num [sepInvariant])

/-- Projectively proportional canonical representatives have equal separating invariants. -/
theorem sepInvariant_eq_of_prop {a b : Fin 28}
    (h : ∃ c : ℝ, c ≠ 0 ∧ rep28 b = c • rep28 a) :
    sepInvariant a = sepInvariant b := by
  rcases h with ⟨c, hc, hce⟩
  have hsupp_set : (supportCode b : Set (Fin 5)) = (supportCode a : Set (Fin 5)) := by
    rw [← vecSupport_rep28 b, ← vecSupport_rep28 a]
    exact vecSupport_eq_of_smul hc hce
  have hS : supportCode a = supportCode b := (Finset.coe_injective hsupp_set).symm
  have hsig : projSig (supportCode b) (rep28 b) = projSig (supportCode a) (rep28 a) := by
    rw [← hS]
    exact projSig_eq_of_smul hc hce (vecSupport_rep28 a)
  rw [projSig_rep28 b, projSig_rep28 a] at hsig
  have hr1 : (sepInvariant a).2.1 = (sepInvariant b).2.1 :=
    Rat.cast_injective (congrArg Prod.fst hsig).symm
  have hr2 : (sepInvariant a).2.2 = (sepInvariant b).2.2 :=
    Rat.cast_injective (congrArg Prod.snd hsig).symm
  exact Prod.ext (by rw [sepInvariant_fst, sepInvariant_fst, hS]) (Prod.ext hr1 hr2)

/-- Two canonical off-diagonal representatives `rep28 a` and `rep28 b` are nonzero real scalar
multiples of each other if and only if `a = b`. -/
theorem rep28_prop_iff (a b : Fin 28) :
    (∃ c : ℝ, c ≠ 0 ∧ rep28 b = c • rep28 a) ↔ a = b :=
  ⟨fun h ↦ sepInvariant_injective (sepInvariant_eq_of_prop h),
   fun h ↦ ⟨1, one_ne_zero, by rw [h, one_smul]⟩⟩

/-! ### Off-diagonal ray count, `C29` ray-class theorem, and main existence theorem -/

/-- The 30 off-diagonal entries of `V29` represent exactly `28` distinct complex projective
rays. -/
theorem V29_offDiagRayCard : V29.toComplex.offDiagRayCard = 28 := by
  refine V29.toComplex_offDiagRayCard_eq_of_label
    (fun p : { p : Fin 6 × Fin 6 // p.1 ≠ p.2 } ↦ offDiagLabel p.1.1 p.1.2 p.2)
    offDiagLabel_surjective fun p q ↦ ?_
  simpa only [V29_entries] using
    V29Entry_prop_iff_rep28_prop.trans (rep28_prop_iff _ _)

private theorem single_zero_ray_ne_embedTail_ray {v : EuclideanSpace ℂ (Fin 5)} (hv : v ≠ 0)
    (h0 : EuclideanSpace.single (0 : Fin 6) (1 : ℂ) ≠ 0)
    (hv' : embedTail (n := 6) (by omega) v ≠ 0) :
    Projectivization.mk ℂ (EuclideanSpace.single (0 : Fin 6) (1 : ℂ)) h0 ≠
      Projectivization.mk ℂ (embedTail (n := 6) (by omega) v) hv' := by
  intro heq
  rw [eq_comm, Projectivization.mk_eq_mk_iff' ℂ] at heq
  rcases heq with ⟨a, ha⟩
  have hc0 := congrArg (fun w : EuclideanSpace ℂ (Fin 6) ↦ w ⟨0, by omega⟩) ha
  dsimp only at hc0
  rw [embedTail_zero_coord] at hc0
  have ha0 : a = 0 := by simpa using hc0
  rw [ha0, zero_smul] at ha
  exact hv ((embedTail (n := 6) (by omega)).injective (ha.symm.trans (map_zero _).symm))

private theorem embedTail_ray_eq_iff {u v : EuclideanSpace ℂ (Fin 5)} (hu : u ≠ 0) (hv : v ≠ 0)
    (hu' : embedTail (n := 6) (by omega) u ≠ 0) (hv' : embedTail (n := 6) (by omega) v ≠ 0) :
    Projectivization.mk ℂ (embedTail (n := 6) (by omega) u) hu' =
      Projectivization.mk ℂ (embedTail (n := 6) (by omega) v) hv' ↔
      Projectivization.mk ℂ u hu = Projectivization.mk ℂ v hv := by
  have hinj :=
    Projectivization.map_injective (embedTail (n := 6) (by omega)).toLinearMap
      (embedTail (n := 6) (by omega)).injective
  simpa only [Projectivization.map_mk, LinearIsometry.coe_toLinearMap] using
    hinj.eq_iff (a := Projectivization.mk ℂ u hu) (b := Projectivization.mk ℂ v hv)

private theorem Phi29_diag_ray_ne_offDiag_ray (i₁ i₂ j₂ : Fin 6) (h₂ : i₂ ≠ j₂) :
    Projectivization.mk ℂ (Phi29 i₁ i₁) (Phi29.entry_ne_zero i₁ i₁) ≠
      Projectivization.mk ℂ (Phi29 i₂ j₂) (Phi29.entry_ne_zero i₂ j₂) := by
  have hdiag : Phi29 i₁ i₁ = EuclideanSpace.single (0 : Fin 6) (1 : ℂ) := by
    simp [Phi29_def]
  have hoff : Phi29 i₂ j₂ = embedTail (n := 6) (by omega) (V29.toComplex.entries i₂ j₂ h₂) := by
    simp [Phi29_def, h₂]
  have h0 : EuclideanSpace.single (0 : Fin 6) (1 : ℂ) ≠ 0 := by
    rw [← hdiag]; exact Phi29.entry_ne_zero i₁ i₁
  have hv' : embedTail (n := 6) (by omega) (V29.toComplex.entries i₂ j₂ h₂) ≠ 0 := by
    rw [← hoff]; exact Phi29.entry_ne_zero i₂ j₂
  have hmk1 : Projectivization.mk ℂ (Phi29 i₁ i₁) (Phi29.entry_ne_zero i₁ i₁) =
      Projectivization.mk ℂ (EuclideanSpace.single (0 : Fin 6) (1 : ℂ)) h0 :=
    (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by rw [one_smul, hdiag]⟩
  have hmk2 : Projectivization.mk ℂ (Phi29 i₂ j₂) (Phi29.entry_ne_zero i₂ j₂) =
      Projectivization.mk ℂ (embedTail (n := 6) (by omega) (V29.toComplex.entries i₂ j₂ h₂)) hv' :=
    (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by rw [one_smul, hoff]⟩
  rw [hmk1, hmk2]
  exact single_zero_ray_ne_embedTail_ray (V29.toComplex.entry_ne_zero i₂ j₂ h₂) h0 hv'

/-- Two cells of `Phi29` represent the same projective ray in `ℙ ℂ (ℂ⁶)` if and only if they
carry the same label in the matrix `C29`. -/
theorem Phi29_ray_eq_iff (p q : Fin 6 × Fin 6) :
    Projectivization.mk ℂ (Phi29 p.1 p.2) (Phi29.entry_ne_zero p.1 p.2) =
      Projectivization.mk ℂ (Phi29 q.1 q.2) (Phi29.entry_ne_zero q.1 q.2) ↔
    C29 p.1 p.2 = C29 q.1 q.2 := by
  rcases p with ⟨i₁, j₁⟩
  rcases q with ⟨i₂, j₂⟩
  by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂
  · subst h₁; subst h₂
    simp only [C29_diag, iff_true]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by simp [Phi29_def]⟩
  · subst h₁
    simp only [C29_diag, C29_offDiag h₂, (Fin.succ_ne_zero _).symm, iff_false]
    exact Phi29_diag_ray_ne_offDiag_ray i₁ i₂ j₂ h₂
  · subst h₂
    simp only [C29_offDiag h₁, C29_diag, Fin.succ_ne_zero, iff_false]
    exact (Phi29_diag_ray_ne_offDiag_ray i₂ i₁ j₁ h₁).symm
  · simp only [C29_offDiag h₁, C29_offDiag h₂, Fin.succ_inj]
    have h1 : Phi29 i₁ j₁ = embedTail (n := 6) (by omega) (V29.toComplex.entries i₁ j₁ h₁) := by
      simp [Phi29_def, h₁]
    have h2 : Phi29 i₂ j₂ = embedTail (n := 6) (by omega) (V29.toComplex.entries i₂ j₂ h₂) := by
      simp [Phi29_def, h₂]
    have h1' : embedTail (n := 6) (by omega) (V29.toComplex.entries i₁ j₁ h₁) ≠ 0 := by
      rw [← h1]; exact Phi29.entry_ne_zero i₁ j₁
    have h2' : embedTail (n := 6) (by omega) (V29.toComplex.entries i₂ j₂ h₂) ≠ 0 := by
      rw [← h2]; exact Phi29.entry_ne_zero i₂ j₂
    have hmk1 : Projectivization.mk ℂ (Phi29 i₁ j₁) (Phi29.entry_ne_zero i₁ j₁) =
        Projectivization.mk ℂ
          (embedTail (n := 6) (by omega) (V29.toComplex.entries i₁ j₁ h₁)) h1' :=
      (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by rw [one_smul, h1]⟩
    have hmk2 : Projectivization.mk ℂ (Phi29 i₂ j₂) (Phi29.entry_ne_zero i₂ j₂) =
        Projectivization.mk ℂ
          (embedTail (n := 6) (by omega) (V29.toComplex.entries i₂ j₂ h₂)) h2' :=
      (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by rw [one_smul, h2]⟩
    rw [hmk1, hmk2,
      embedTail_ray_eq_iff (V29.toComplex.entry_ne_zero i₁ j₁ h₁)
        (V29.toComplex.entry_ne_zero i₂ j₂ h₂) h1' h2']
    have hu : V29Entry i₁ j₁ h₁ ≠ 0 := by
      simpa only [V29_entries] using V29.entry_ne_zero i₁ j₁ h₁
    have hv : V29Entry i₂ j₂ h₂ ≠ 0 := by
      simpa only [V29_entries] using V29.entry_ne_zero i₂ j₂ h₂
    simp only [PuncturedOrthonormalArray.toComplex_entries, V29_entries]
    exact (projectivization_realToComplex_eq_iff hu hv).trans
      (V29Entry_prop_iff_rep28_prop.trans (rep28_prop_iff _ _))

/-- The real order-six quantum Latin square `Phi29` has cardinality `29`. -/
theorem Phi29_card : Phi29.card = 29 := by
  rw [Phi29_card_eq_one_add, V29_offDiagRayCard]

/-- There exists a real quantum Latin square of order six with cardinality `29`. -/
theorem exists_real_qls6_card_29 :
    ∃ Φ : QuantumLatinSquare 6, Φ.IsReal ∧ Φ.card = 29 :=
  ⟨Phi29, Phi29_isReal, Phi29_card⟩

/-- Cardinality `29` belongs to the order-six quantum Latin square spectrum. -/
theorem mem_qlsSpectrum_six_29 : 29 ∈ qlsSpectrum 6 :=
  (mem_qlsSpectrum_iff 6 29).mpr ⟨Phi29, Phi29_card⟩

end Papers.arxiv_2608_12607
