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

public import Papers.arxiv_2608_12607.Construction
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Canonical Off-Diagonal Ray Representatives and Projective Invariants

Positive-scaled canonical representatives `rep28 : Fin 28 → EuclideanSpace ℝ (Fin 5)` for the 28
off-diagonal ray classes of the order-six array `V₂₉`, cell-to-label assignment `offDiagLabel`,
exact positive scaling identities `V29Entry i j hij = s • rep28 (offDiagLabel i j hij)`, and
projective invariance lemmas (support and coordinate ratios under nonzero real scaling) for
separating all 28 off-diagonal rays.

## Main declarations

- `rep28`: canonical representatives in `EuclideanSpace ℝ (Fin 5)` for the 28 off-diagonal ray
  classes, with `@[simp]` evaluation lemmas `rep28_0` through `rep28_27`.
- `offDiagLabel`, `offDiagLabel_surjective`: cell-to-class labeling of the 30 off-diagonal cells
  of `V₂₉` into `Fin 28`, with `@[simp]` cell lemmas and surjectivity.
- `stdBasis_zero_eq_pos_smul_rep28`, ..., `ZVec_eq_pos_smul_rep28`, `V29Entry_eq_pos_smul_rep28`:
  positive real scaling identities linking every off-diagonal vector in `V₂₉` to its canonical
  `rep28` representative.
- `V29Entry_eq_of_offDiagLabel_eq`, `V29Entry_prop_iff_rep28_prop`: ray-equivalence bridge
  between `V29Entry` entries and their `rep28` representatives.
- `vecSupport`, `coord_eq_zero_iff_of_smul`, `coord_ratio_eq_of_smul`,
  `coord_ratio_sqrt481_eq_of_smul`, `not_prop_of_coord_zero_ne`, `not_prop_of_coord_ne_zero`,
  `not_prop_of_ratio_ne`, `not_prop_of_ratio_sqrt481_ne`: projective invariants under nonzero
  scaling.

## Source correspondence

From `QLS6_cardinality_29.tex` (`arXiv:2608.12607`), Appendix A:
- Eq. (27): `offDiagLabel`, `offDiagLabel_surjective`, `V29Entry_eq_of_offDiagLabel_eq`.
- Projective invariance of support and coordinate ratios for Table 1:
  `vecSupport`, `coord_eq_zero_iff_of_smul`, `coord_ratio_eq_of_smul`,
  `coord_ratio_sqrt481_eq_of_smul`, and `not_prop_of_*`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12607

/-! ### Canonical representatives for the 28 off-diagonal ray classes -/

/-- Canonical positive-scaled representatives in `ℝ⁵` for the 28 off-diagonal ray classes,
indexed by `0, …, 27 : Fin 28`. -/
@[nolint defsWithUnderscore]
noncomputable def rep28 (k : Fin 28) : EuclideanSpace ℝ (Fin 5) :=
  let s := Real.sqrt 481
  match k.val with
  | 0  => vec5 1 0 0 0 0
  | 1  => vec5 80 0 39 0 0
  | 2  => vec5 0 1 0 0 0
  | 3  => vec5 0 0 1 0 0
  | 4  => vec5 0 0 0 1 0
  | 5  => vec5 0 0 0 0 1
  | 6  => vec5 (-2782175799 * s) (-162260322588) (5707027280 * s) (13687488000 * s)
            (-154266512400)
  | 7  => vec5 (-140400 * s) 0 (288000 * s) (855468 * s) 42851809
  | 8  => vec5 0 646800 0 (13013 * s) (-124956)
  | 9  => vec5 (9828 * s) (-81289) (-20160 * s) (8400 * s) 0
  | 10 => vec5 0 (16320 * s) (-60578028) 25240845 (-18700 * s)
  | 11 => vec5 0 560969136 (297840 * s) (-124100 * s) (-642777135)
  | 12 => vec5 0 55 0 0 48
  | 13 => vec5 0 0 5 12 0
  | 14 => vec5 0 (1101100 * s) 8478585 20348604 (960960 * s)
  | 15 => vec5 0 (-16608735) (562100 * s) (1349040 * s) (-14494896)
  | 16 => vec5 117 0 (-240) 100 0
  | 17 => vec5 0 48 0 0 (-55)
  | 18 => vec5 260 0 108 (-45) 0
  | 19 => vec5 87376954132 (-253004661 * s) 4280270460 10265616000 (-240540300 * s)
  | 20 => vec5 0 (-1012860940) (-318901329 * s) (85440000 * s) (-962962000)
  | 21 => vec5 (-300300 * s) 0 (616000 * s) (1829751 * s) (-20034612)
  | 22 => vec5 0 (-1300) 0 (1092 * s) 47971
  | 23 => vec5 (117 * s) 40404 (-240 * s) (100 * s) 0
  | 24 => vec5 0 (16873946100 * s) 0 (-11950358420) (-18808633707 * s)
  | 25 => vec5 0 (1143106000 * s) 0 24741076269 (992843060 * s)
  | 26 => vec5 0 (105287 * s) 0 (-4272000) (100100 * s)
  | 27 => vec5 39 0 (-80) 0 0
  | _  => vec5 0 0 0 0 0

@[simp] theorem rep28_0 : rep28 0 = vec5 1 0 0 0 0 := by rfl
@[simp] theorem rep28_1 : rep28 1 = vec5 80 0 39 0 0 := by rfl
@[simp] theorem rep28_2 : rep28 2 = vec5 0 1 0 0 0 := by rfl
@[simp] theorem rep28_3 : rep28 3 = vec5 0 0 1 0 0 := by rfl
@[simp] theorem rep28_4 : rep28 4 = vec5 0 0 0 1 0 := by rfl
@[simp] theorem rep28_5 : rep28 5 = vec5 0 0 0 0 1 := by rfl
@[simp] theorem rep28_6 : rep28 6 = vec5 (-2782175799 * Real.sqrt 481) (-162260322588)
    (5707027280 * Real.sqrt 481) (13687488000 * Real.sqrt 481) (-154266512400) := by rfl
@[simp] theorem rep28_7 : rep28 7 = vec5 (-140400 * Real.sqrt 481) 0
    (288000 * Real.sqrt 481) (855468 * Real.sqrt 481) 42851809 := by rfl
@[simp] theorem rep28_8 :
    rep28 8 = vec5 0 646800 0 (13013 * Real.sqrt 481) (-124956) := by rfl
@[simp] theorem rep28_9 : rep28 9 = vec5 (9828 * Real.sqrt 481) (-81289)
    (-20160 * Real.sqrt 481) (8400 * Real.sqrt 481) 0 := by rfl
@[simp] theorem rep28_10 : rep28 10 =
    vec5 0 (16320 * Real.sqrt 481) (-60578028) 25240845 (-18700 * Real.sqrt 481) := by rfl
@[simp] theorem rep28_11 : rep28 11 =
    vec5 0 560969136 (297840 * Real.sqrt 481) (-124100 * Real.sqrt 481) (-642777135) := by rfl
@[simp] theorem rep28_12 : rep28 12 = vec5 0 55 0 0 48 := by rfl
@[simp] theorem rep28_13 : rep28 13 = vec5 0 0 5 12 0 := by rfl
@[simp] theorem rep28_14 : rep28 14 =
    vec5 0 (1101100 * Real.sqrt 481) 8478585 20348604 (960960 * Real.sqrt 481) := by rfl
@[simp] theorem rep28_15 : rep28 15 =
    vec5 0 (-16608735) (562100 * Real.sqrt 481) (1349040 * Real.sqrt 481) (-14494896) := by rfl
@[simp] theorem rep28_16 : rep28 16 = vec5 117 0 (-240) 100 0 := by rfl
@[simp] theorem rep28_17 : rep28 17 = vec5 0 48 0 0 (-55) := by rfl
@[simp] theorem rep28_18 : rep28 18 = vec5 260 0 108 (-45) 0 := by rfl
@[simp] theorem rep28_19 : rep28 19 = vec5 87376954132 (-253004661 * Real.sqrt 481)
    4280270460 10265616000 (-240540300 * Real.sqrt 481) := by rfl
@[simp] theorem rep28_20 : rep28 20 = vec5 0 (-1012860940) (-318901329 * Real.sqrt 481)
    (85440000 * Real.sqrt 481) (-962962000) := by rfl
@[simp] theorem rep28_21 : rep28 21 = vec5 (-300300 * Real.sqrt 481) 0
    (616000 * Real.sqrt 481) (1829751 * Real.sqrt 481) (-20034612) := by rfl
@[simp] theorem rep28_22 :
    rep28 22 = vec5 0 (-1300) 0 (1092 * Real.sqrt 481) 47971 := by rfl
@[simp] theorem rep28_23 : rep28 23 =
    vec5 (117 * Real.sqrt 481) 40404 (-240 * Real.sqrt 481) (100 * Real.sqrt 481) 0 := by rfl
@[simp] theorem rep28_24 : rep28 24 = vec5 0 (16873946100 * Real.sqrt 481) 0
    (-11950358420) (-18808633707 * Real.sqrt 481) := by rfl
@[simp] theorem rep28_25 : rep28 25 =
    vec5 0 (1143106000 * Real.sqrt 481) 0 24741076269 (992843060 * Real.sqrt 481) := by rfl
@[simp] theorem rep28_26 : rep28 26 =
    vec5 0 (105287 * Real.sqrt 481) 0 (-4272000) (100100 * Real.sqrt 481) := by rfl
@[simp] theorem rep28_27 : rep28 27 = vec5 39 0 (-80) 0 0 := by rfl

/-! ### Off-diagonal ray-class labeling -/

/-- Off-diagonal ray-class label in `Fin 28` assigned to each off-diagonal cell `(i, j)` of the
order-six array `V₂₉` (mapping off-diagonal labels `01..28` to `0..27`). -/
@[nolint defsWithUnderscore]
def offDiagLabel (i j : Fin 6) (hij : i ≠ j) : Fin 28 :=
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => absurd rfl hij
  | 0, 1 => 0  | 0, 2 => 2  | 0, 3 => 3  | 0, 4 => 4  | 0, 5 => 5
  | 1, 0 => 6  | 1, 2 => 7  | 1, 3 => 8  | 1, 4 => 1  | 1, 5 => 9
  | 2, 0 => 10 | 2, 1 => 11 | 2, 3 => 0  | 2, 4 => 12 | 2, 5 => 13
  | 3, 0 => 14 | 3, 1 => 15 | 3, 2 => 16 | 3, 4 => 17 | 3, 5 => 18
  | 4, 0 => 19 | 4, 1 => 20 | 4, 2 => 21 | 4, 3 => 22 | 4, 5 => 23
  | 5, 0 => 24 | 5, 1 => 25 | 5, 2 => 1  | 5, 3 => 26 | 5, 4 => 27

@[simp] theorem offDiagLabel_0_1 (h : (0 : Fin 6) ≠ 1) : offDiagLabel 0 1 h = 0 := by rfl
@[simp] theorem offDiagLabel_0_2 (h : (0 : Fin 6) ≠ 2) : offDiagLabel 0 2 h = 2 := by rfl
@[simp] theorem offDiagLabel_0_3 (h : (0 : Fin 6) ≠ 3) : offDiagLabel 0 3 h = 3 := by rfl
@[simp] theorem offDiagLabel_0_4 (h : (0 : Fin 6) ≠ 4) : offDiagLabel 0 4 h = 4 := by rfl
@[simp] theorem offDiagLabel_0_5 (h : (0 : Fin 6) ≠ 5) : offDiagLabel 0 5 h = 5 := by rfl

@[simp] theorem offDiagLabel_1_0 (h : (1 : Fin 6) ≠ 0) : offDiagLabel 1 0 h = 6 := by rfl
@[simp] theorem offDiagLabel_1_2 (h : (1 : Fin 6) ≠ 2) : offDiagLabel 1 2 h = 7 := by rfl
@[simp] theorem offDiagLabel_1_3 (h : (1 : Fin 6) ≠ 3) : offDiagLabel 1 3 h = 8 := by rfl
@[simp] theorem offDiagLabel_1_4 (h : (1 : Fin 6) ≠ 4) : offDiagLabel 1 4 h = 1 := by rfl
@[simp] theorem offDiagLabel_1_5 (h : (1 : Fin 6) ≠ 5) : offDiagLabel 1 5 h = 9 := by rfl

@[simp] theorem offDiagLabel_2_0 (h : (2 : Fin 6) ≠ 0) : offDiagLabel 2 0 h = 10 := by rfl
@[simp] theorem offDiagLabel_2_1 (h : (2 : Fin 6) ≠ 1) : offDiagLabel 2 1 h = 11 := by rfl
@[simp] theorem offDiagLabel_2_3 (h : (2 : Fin 6) ≠ 3) : offDiagLabel 2 3 h = 0 := by rfl
@[simp] theorem offDiagLabel_2_4 (h : (2 : Fin 6) ≠ 4) : offDiagLabel 2 4 h = 12 := by rfl
@[simp] theorem offDiagLabel_2_5 (h : (2 : Fin 6) ≠ 5) : offDiagLabel 2 5 h = 13 := by rfl

@[simp] theorem offDiagLabel_3_0 (h : (3 : Fin 6) ≠ 0) : offDiagLabel 3 0 h = 14 := by rfl
@[simp] theorem offDiagLabel_3_1 (h : (3 : Fin 6) ≠ 1) : offDiagLabel 3 1 h = 15 := by rfl
@[simp] theorem offDiagLabel_3_2 (h : (3 : Fin 6) ≠ 2) : offDiagLabel 3 2 h = 16 := by rfl
@[simp] theorem offDiagLabel_3_4 (h : (3 : Fin 6) ≠ 4) : offDiagLabel 3 4 h = 17 := by rfl
@[simp] theorem offDiagLabel_3_5 (h : (3 : Fin 6) ≠ 5) : offDiagLabel 3 5 h = 18 := by rfl

@[simp] theorem offDiagLabel_4_0 (h : (4 : Fin 6) ≠ 0) : offDiagLabel 4 0 h = 19 := by rfl
@[simp] theorem offDiagLabel_4_1 (h : (4 : Fin 6) ≠ 1) : offDiagLabel 4 1 h = 20 := by rfl
@[simp] theorem offDiagLabel_4_2 (h : (4 : Fin 6) ≠ 2) : offDiagLabel 4 2 h = 21 := by rfl
@[simp] theorem offDiagLabel_4_3 (h : (4 : Fin 6) ≠ 3) : offDiagLabel 4 3 h = 22 := by rfl
@[simp] theorem offDiagLabel_4_5 (h : (4 : Fin 6) ≠ 5) : offDiagLabel 4 5 h = 23 := by rfl

@[simp] theorem offDiagLabel_5_0 (h : (5 : Fin 6) ≠ 0) : offDiagLabel 5 0 h = 24 := by rfl
@[simp] theorem offDiagLabel_5_1 (h : (5 : Fin 6) ≠ 1) : offDiagLabel 5 1 h = 25 := by rfl
@[simp] theorem offDiagLabel_5_2 (h : (5 : Fin 6) ≠ 2) : offDiagLabel 5 2 h = 1 := by rfl
@[simp] theorem offDiagLabel_5_3 (h : (5 : Fin 6) ≠ 3) : offDiagLabel 5 3 h = 26 := by rfl
@[simp] theorem offDiagLabel_5_4 (h : (5 : Fin 6) ≠ 4) : offDiagLabel 5 4 h = 27 := by rfl

/-- Every label in `Fin 28` occurs at some off-diagonal cell `(i, j)` of `V₂₉`. -/
theorem offDiagLabel_surjective :
    Function.Surjective
      (fun p : { p : Fin 6 × Fin 6 // p.1 ≠ p.2 } ↦ offDiagLabel p.1.1 p.1.2 p.2) := by
  intro k
  fin_cases k
  · exact ⟨⟨(0, 1), by decide⟩, rfl⟩
  · exact ⟨⟨(1, 4), by decide⟩, rfl⟩
  · exact ⟨⟨(0, 2), by decide⟩, rfl⟩
  · exact ⟨⟨(0, 3), by decide⟩, rfl⟩
  · exact ⟨⟨(0, 4), by decide⟩, rfl⟩
  · exact ⟨⟨(0, 5), by decide⟩, rfl⟩
  · exact ⟨⟨(1, 0), by decide⟩, rfl⟩
  · exact ⟨⟨(1, 2), by decide⟩, rfl⟩
  · exact ⟨⟨(1, 3), by decide⟩, rfl⟩
  · exact ⟨⟨(1, 5), by decide⟩, rfl⟩
  · exact ⟨⟨(2, 0), by decide⟩, rfl⟩
  · exact ⟨⟨(2, 1), by decide⟩, rfl⟩
  · exact ⟨⟨(2, 4), by decide⟩, rfl⟩
  · exact ⟨⟨(2, 5), by decide⟩, rfl⟩
  · exact ⟨⟨(3, 0), by decide⟩, rfl⟩
  · exact ⟨⟨(3, 1), by decide⟩, rfl⟩
  · exact ⟨⟨(3, 2), by decide⟩, rfl⟩
  · exact ⟨⟨(3, 4), by decide⟩, rfl⟩
  · exact ⟨⟨(3, 5), by decide⟩, rfl⟩
  · exact ⟨⟨(4, 0), by decide⟩, rfl⟩
  · exact ⟨⟨(4, 1), by decide⟩, rfl⟩
  · exact ⟨⟨(4, 2), by decide⟩, rfl⟩
  · exact ⟨⟨(4, 3), by decide⟩, rfl⟩
  · exact ⟨⟨(4, 5), by decide⟩, rfl⟩
  · exact ⟨⟨(5, 0), by decide⟩, rfl⟩
  · exact ⟨⟨(5, 1), by decide⟩, rfl⟩
  · exact ⟨⟨(5, 3), by decide⟩, rfl⟩
  · exact ⟨⟨(5, 4), by decide⟩, rfl⟩

/-! ### Positive scaling identities for all 28 off-diagonal vectors -/

private theorem sqrt481_sq : Real.sqrt 481 ^ 2 = 481 := Real.sq_sqrt (by norm_num)

private theorem sqrt481_pos : 0 < Real.sqrt 481 := Real.sqrt_pos.mpr (by norm_num)

private theorem sqrt481_ne_zero : Real.sqrt 481 ≠ 0 := sqrt481_pos.ne'

theorem stdBasis_zero_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ stdBasis 0 = s • rep28 0 :=
  ⟨1, by norm_num, by rw [one_smul, rep28_0, stdBasis_zero]⟩

theorem YVec_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ YVec = s • rep28 1 := by
  refine ⟨1 / 89, by norm_num, ?_⟩
  rw [YVec_eq_vec5, rep28_1, vec5_smul, alphaParam_eq, betaParam_eq]
  congr 1 <;> norm_num

theorem stdBasis_one_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ stdBasis 1 = s • rep28 2 :=
  ⟨1, by norm_num, by rw [one_smul, rep28_2, stdBasis_one]⟩

theorem stdBasis_two_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ stdBasis 2 = s • rep28 3 :=
  ⟨1, by norm_num, by rw [one_smul, rep28_3, stdBasis_two]⟩

theorem stdBasis_three_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ stdBasis 3 = s • rep28 4 :=
  ⟨1, by norm_num, by rw [one_smul, rep28_4, stdBasis_three]⟩

theorem stdBasis_four_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ stdBasis 4 = s • rep28 5 :=
  ⟨1, by norm_num, by rw [one_smul, rep28_5, stdBasis_four]⟩

theorem v10_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ v10 = s • rep28 6 := by
  have hr13 : 0 < r13 := r13_pos
  exact ⟨1 / (1073563031775 * r13), by positivity, by rw [v10_eq_smul_vec5, rep28_6]⟩

theorem v12_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ v12 = s • rep28 7 := by
  have hs : Real.sqrt 481 ^ 2 = 481 := sqrt481_sq
  have hs0 : Real.sqrt 481 ≠ 0 := sqrt481_ne_zero
  refine ⟨1 / 47303945, by norm_num, ?_⟩
  rw [v12_eq_vec5, rep28_7, vec5_smul, alphaParam_eq, betaParam_eq, epsParam_eq, phiParam_eq,
    muParam_eq, nuParam_eq, NConst_eq]
  congr 1 <;> (field_simp; nlinarith [hs])

theorem v13_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ v13 = s • rep28 8 := by
  have hr13 : 0 < r13 := r13_pos
  have hr13_ne : r13 ≠ 0 := r13_ne_zero
  refine ⟨1 / (1929075 * r13), by positivity, ?_⟩
  rw [v13_eq_smul_vec5, rep28_8, vec5_smul, vec5_smul, phiParam_eq, muParam_eq, nuParam_eq,
    xiParam_eq, etaParam_eq, kappaParam_eq, NConst_eq]
  congr 1 <;> (field_simp; ring)

theorem v15_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ v15 = s • rep28 9 := by
  have hs : Real.sqrt 481 ^ 2 = 481 := sqrt481_sq
  have hs0 : Real.sqrt 481 ≠ 0 := sqrt481_ne_zero
  refine ⟨1 / 531505, by norm_num, ?_⟩
  rw [v15_eq_vec5, rep28_9, vec5_smul, alphaParam_eq, betaParam_eq, epsParam_eq, phiParam_eq,
    xiParam_eq, etaParam_eq, NConst_eq]
  congr 1 <;> (field_simp; nlinarith [hs])

theorem v20_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ v20 = s • rep28 10 := by
  have hr13 : 0 < r13 := r13_pos
  have hrho20 : 0 < rho20 := rho20_pos
  have hr13_ne : r13 ≠ 0 := r13_ne_zero
  have hrho20_ne : rho20 ≠ 0 := rho20_ne_zero
  refine ⟨16 / (118205281025 * r13 * rho20), by positivity, ?_⟩
  rw [v20_eq, QVec_eq_vec5, SVec_eq_vec5, rep28_10]
  simp only [vec5_smul, vec5_sub, qVal_eq, sVal_eq, gammaParam_eq, deltaParam_eq,
    epsParam_eq, phiParam_eq]
  congr 1 <;> (field_simp; ring)

theorem v21_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ v21 = s • rep28 11 := by
  have hr13 : 0 < r13 := r13_pos
  have hrho20 : 0 < rho20 := rho20_pos
  have hr13_ne : r13 ≠ 0 := r13_ne_zero
  have hrho20_ne : rho20 ≠ 0 := rho20_ne_zero
  refine ⟨16 / (1536668653325 * r13 * rho20), by positivity, ?_⟩
  rw [v21_eq, QVec_eq_vec5, SVec_eq_vec5, rep28_11]
  simp only [vec5_smul, vec5_add, qVal_eq, sVal_eq, gammaParam_eq, deltaParam_eq,
    epsParam_eq, phiParam_eq]
  congr 1 <;> (field_simp; ring)

theorem PVec_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ PVec = s • rep28 12 := by
  refine ⟨1 / 73, by norm_num, ?_⟩
  rw [PVec_eq_vec5, rep28_12, vec5_smul, gammaParam_eq, deltaParam_eq]
  congr 1 <;> norm_num

theorem RVec_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ RVec = s • rep28 13 := by
  refine ⟨1 / 13, by norm_num, ?_⟩
  rw [RVec_eq_vec5, rep28_13, vec5_smul, epsParam_eq, phiParam_eq]
  congr 1 <;> norm_num

theorem v30_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ v30 = s • rep28 14 := by
  have hr13 : 0 < r13 := r13_pos
  have hrho30 : 0 < rho30 := rho30_pos
  have hr13_ne : r13 ≠ 0 := r13_ne_zero
  have hrho30_ne : rho30 ≠ 0 := rho30_ne_zero
  refine ⟨308 / (32586320715 * r13 * rho30), by positivity, ?_⟩
  rw [v30_eq, PVec_eq_vec5, RVec_eq_vec5, rep28_14]
  simp only [vec5_smul, vec5_sub, pVal_eq, rVal_eq, gammaParam_eq, deltaParam_eq,
    epsParam_eq, phiParam_eq]
  congr 1 <;> (field_simp; ring)

theorem v31_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ v31 = s • rep28 15 := by
  have hr13 : 0 < r13 := r13_pos
  have hrho30 : 0 < rho30 := rho30_pos
  have hr13_ne : r13 ≠ 0 := r13_ne_zero
  have hrho30_ne : rho30 ≠ 0 := rho30_ne_zero
  refine ⟨308 / (32586320715 * r13 * rho30), by positivity, ?_⟩
  rw [v31_eq, PVec_eq_vec5, RVec_eq_vec5, rep28_15]
  simp only [vec5_smul, vec5_add, pVal_eq, rVal_eq, gammaParam_eq, deltaParam_eq,
    epsParam_eq, phiParam_eq]
  congr 1 <;> (field_simp; ring)

theorem UVec_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ UVec = s • rep28 16 := by
  have hs : Real.sqrt 481 ^ 2 = 481 := sqrt481_sq
  have hs_pos : 0 < Real.sqrt 481 := sqrt481_pos
  have hs0 : Real.sqrt 481 ≠ 0 := sqrt481_ne_zero
  refine ⟨Real.sqrt 481 / 6253, by positivity, ?_⟩
  rw [UVec_eq_smul_vec5, rep28_16, vec5_smul, vec5_smul, alphaParam_eq, betaParam_eq,
    epsParam_eq, phiParam_eq, NConst_eq]
  congr 1 <;> (field_simp; nlinarith [hs])

theorem QVec_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ QVec = s • rep28 17 := by
  refine ⟨1 / 73, by norm_num, ?_⟩
  rw [QVec_eq_vec5, rep28_17, vec5_smul, gammaParam_eq, deltaParam_eq]
  congr 1 <;> norm_num

theorem HVec_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ HVec = s • rep28 18 := by
  have hs : Real.sqrt 481 ^ 2 = 481 := sqrt481_sq
  have hs_pos : 0 < Real.sqrt 481 := sqrt481_pos
  have hs0 : Real.sqrt 481 ≠ 0 := sqrt481_ne_zero
  refine ⟨Real.sqrt 481 / 6253, by positivity, ?_⟩
  rw [HVec_eq_smul_vec5, rep28_18, vec5_smul, vec5_smul, alphaParam_eq, betaParam_eq,
    epsParam_eq, phiParam_eq, NConst_eq]
  congr 1 <;> (field_simp; nlinarith [hs])

theorem v40_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ v40 = s • rep28 19 := by
  have hr40 : 0 < r40 := r40_pos
  have hr40_ne : r40 ≠ 0 := r40_ne_zero
  have hr43_ne : r43 ≠ 0 := r43_ne_zero
  have hr43_sq : r43 ^ 2 = 57330576 / 57229225 := r43_sq
  have hs : Real.sqrt 481 ^ 2 = 481 := sqrt481_sq
  refine ⟨4 / (357854343925 * r40), by positivity, ?_⟩
  rw [v40_def, YVec_eq_vec5, TVec_eq_smul_vec5, rep28_19]
  simp only [vec5_smul, vec5_add, alphaParam_eq, betaParam_eq, tauVal_eq_sqrt481]
  congr 1 <;> (field_simp; ring_nf; simp only [hs, hr43_sq]; ring)

theorem v41_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ v41 = s • rep28 20 := by
  have hr40 : 0 < r40 := r40_pos
  have hr43 : 0 < r43 := r43_pos
  have hr40_ne : r40 ≠ 0 := r40_ne_zero
  have hr43_ne : r43 ≠ 0 := r43_ne_zero
  refine ⟨48 / (357854343925 * r40 * r43), by positivity, ?_⟩
  rw [v41_def, YVec_eq_vec5, TVec_eq_smul_vec5, rep28_20]
  simp only [vec5_smul, vec5_sub, alphaParam_eq, betaParam_eq, tauVal_eq_sqrt481]
  congr 1 <;> (field_simp; ring)

theorem v42_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ v42 = s • rep28 21 := by
  have hs : Real.sqrt 481 ^ 2 = 481 := sqrt481_sq
  have hs0 : Real.sqrt 481 ≠ 0 := sqrt481_ne_zero
  refine ⟨1 / 47303945, by norm_num, ?_⟩
  rw [v42_eq_vec5, rep28_21, vec5_smul, alphaParam_eq, betaParam_eq, epsParam_eq, phiParam_eq,
    muParam_eq, nuParam_eq, NConst_eq]
  congr 1 <;> (field_simp; nlinarith [hs])

theorem v43_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ v43 = s • rep28 22 := by
  have hr43 : 0 < r43 := r43_pos
  have hr43_ne : r43 ≠ 0 := r43_ne_zero
  refine ⟨12 / (643025 * r43), by positivity, ?_⟩
  rw [v43_eq_smul_vec5, rep28_22, vec5_smul, vec5_smul, phiParam_eq, muParam_eq, nuParam_eq,
    xiParam_eq, etaParam_eq, kappaParam_eq, NConst_eq]
  congr 1 <;> (field_simp; ring)

theorem v45_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ v45 = s • rep28 23 := by
  have hs : Real.sqrt 481 ^ 2 = 481 := sqrt481_sq
  have hs0 : Real.sqrt 481 ≠ 0 := sqrt481_ne_zero
  refine ⟨1 / 40885, by norm_num, ?_⟩
  rw [v45_eq_vec5, rep28_23, vec5_smul, alphaParam_eq, betaParam_eq, epsParam_eq, phiParam_eq,
    xiParam_eq, etaParam_eq, NConst_eq]
  congr 1 <;> (field_simp; nlinarith [hs])

theorem v50_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ v50 = s • rep28 24 := by
  have hr43 : 0 < r43 := r43_pos
  have hr50 : 0 < r50 := r50_pos
  have hrho20 : 0 < rho20 := rho20_pos
  have hr13_ne : r13 ≠ 0 := r13_ne_zero
  have hr43_ne : r43 ≠ 0 := r43_ne_zero
  have hr50_ne : r50 ≠ 0 := r50_ne_zero
  have hrho20_ne : rho20 ≠ 0 := rho20_ne_zero
  have hr13_sq : r13 ^ 2 = 71337841 / 515063025 := r13_sq
  have hs : Real.sqrt 481 ^ 2 = 481 := sqrt481_sq
  refine ⟨16704 / (1686501908624353405 * r43 * r50 * rho20), by positivity, ?_⟩
  rw [v50_def, v13_eq_smul_vec5, v43_eq_smul_vec5, rep28_24]
  simp only [vec5_smul, vec5_sub, a1_eq, a2_eq, phiParam_eq, muParam_eq, nuParam_eq,
    xiParam_eq, etaParam_eq, kappaParam_eq, NConst_eq]
  congr 1 <;> first | (simp; done) | (field_simp; ring_nf; simp only [hs, hr13_sq]; ring)

theorem v51_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ v51 = s • rep28 25 := by
  have hr13 : 0 < r13 := r13_pos
  have hr50 : 0 < r50 := r50_pos
  have hrho20 : 0 < rho20 := rho20_pos
  have hr13_ne : r13 ≠ 0 := r13_ne_zero
  have hr43_ne : r43 ≠ 0 := r43_ne_zero
  have hr50_ne : r50 ≠ 0 := r50_ne_zero
  have hrho20_ne : rho20 ≠ 0 := rho20_ne_zero
  have hr13_sq : r13 ^ 2 = 71337841 / 515063025 := r13_sq
  have hr43_sq : r43 ^ 2 = 57330576 / 57229225 := r43_sq
  have hs : Real.sqrt 481 ^ 2 = 481 := sqrt481_sq
  refine ⟨464 / (9412190065840445 * r13 * r50 * rho20), by positivity, ?_⟩
  rw [v51_def, v13_eq_smul_vec5, v43_eq_smul_vec5, rep28_25]
  simp only [vec5_smul, vec5_add, a1_eq, a2_eq, phiParam_eq, muParam_eq, nuParam_eq,
    xiParam_eq, etaParam_eq, kappaParam_eq, NConst_eq]
  congr 1 <;> first | (simp; done) | (field_simp; ring_nf; simp only [hs, hr13_sq, hr43_sq]; ring)

theorem v53_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ v53 = s • rep28 26 := by
  have hr13 : 0 < r13 := r13_pos
  have hr43 : 0 < r43 := r43_pos
  have hr13_ne : r13 ≠ 0 := r13_ne_zero
  have hr43_ne : r43 ≠ 0 := r43_ne_zero
  refine ⟨4 / (57229225 * r13 * r43), by positivity, ?_⟩
  rw [v53_def, cross134_eq_vec5, v13_eq_smul_vec5, v43_eq_smul_vec5, rep28_26]
  simp only [vec5_smul, vec5_one, vec5_three, vec5_four, phiParam_eq, muParam_eq, nuParam_eq,
    xiParam_eq, etaParam_eq, kappaParam_eq, NConst_eq]
  congr 1 <;> (field_simp; ring)

theorem ZVec_eq_pos_smul_rep28 :
    ∃ s : ℝ, 0 < s ∧ ZVec = s • rep28 27 := by
  refine ⟨1 / 89, by norm_num, ?_⟩
  rw [ZVec_eq_vec5, rep28_27, vec5_smul, alphaParam_eq, betaParam_eq]
  congr 1 <;> norm_num

private noncomputable def vecOfLabel (k : Fin 28) : EuclideanSpace ℝ (Fin 5) :=
  match k.val with
  | 0 => stdBasis 0 | 1 => YVec | 2 => stdBasis 1 | 3 => stdBasis 2 | 4 => stdBasis 3
  | 5 => stdBasis 4 | 6 => v10 | 7 => v12 | 8 => v13 | 9 => v15 | 10 => v20 | 11 => v21
  | 12 => PVec | 13 => RVec | 14 => v30 | 15 => v31 | 16 => UVec | 17 => QVec | 18 => HVec
  | 19 => v40 | 20 => v41 | 21 => v42 | 22 => v43 | 23 => v45 | 24 => v50 | 25 => v51
  | 26 => v53 | 27 => ZVec | _ => stdBasis 0

private theorem V29Entry_eq_vecOfLabel (i j : Fin 6) (hij : i ≠ j) :
    V29Entry i j hij = vecOfLabel (offDiagLabel i j hij) := by
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => exact absurd rfl hij
  | 0, 1 => rw [V29Entry_0_1, offDiagLabel_0_1]; rfl
  | 0, 2 => rw [V29Entry_0_2, offDiagLabel_0_2]; rfl
  | 0, 3 => rw [V29Entry_0_3, offDiagLabel_0_3]; rfl
  | 0, 4 => rw [V29Entry_0_4, offDiagLabel_0_4]; rfl
  | 0, 5 => rw [V29Entry_0_5, offDiagLabel_0_5]; rfl
  | 1, 0 => rw [V29Entry_1_0, offDiagLabel_1_0]; rfl
  | 1, 2 => rw [V29Entry_1_2, offDiagLabel_1_2]; rfl
  | 1, 3 => rw [V29Entry_1_3, offDiagLabel_1_3]; rfl
  | 1, 4 => rw [V29Entry_1_4, offDiagLabel_1_4]; rfl
  | 1, 5 => rw [V29Entry_1_5, offDiagLabel_1_5]; rfl
  | 2, 0 => rw [V29Entry_2_0, offDiagLabel_2_0]; rfl
  | 2, 1 => rw [V29Entry_2_1, offDiagLabel_2_1]; rfl
  | 2, 3 => rw [V29Entry_2_3, offDiagLabel_2_3]; rfl
  | 2, 4 => rw [V29Entry_2_4, offDiagLabel_2_4]; rfl
  | 2, 5 => rw [V29Entry_2_5, offDiagLabel_2_5]; rfl
  | 3, 0 => rw [V29Entry_3_0, offDiagLabel_3_0]; rfl
  | 3, 1 => rw [V29Entry_3_1, offDiagLabel_3_1]; rfl
  | 3, 2 => rw [V29Entry_3_2, offDiagLabel_3_2]; rfl
  | 3, 4 => rw [V29Entry_3_4, offDiagLabel_3_4]; rfl
  | 3, 5 => rw [V29Entry_3_5, offDiagLabel_3_5]; rfl
  | 4, 0 => rw [V29Entry_4_0, offDiagLabel_4_0]; rfl
  | 4, 1 => rw [V29Entry_4_1, offDiagLabel_4_1]; rfl
  | 4, 2 => rw [V29Entry_4_2, offDiagLabel_4_2]; rfl
  | 4, 3 => rw [V29Entry_4_3, offDiagLabel_4_3]; rfl
  | 4, 5 => rw [V29Entry_4_5, offDiagLabel_4_5]; rfl
  | 5, 0 => rw [V29Entry_5_0, offDiagLabel_5_0]; rfl
  | 5, 1 => rw [V29Entry_5_1, offDiagLabel_5_1]; rfl
  | 5, 2 => rw [V29Entry_5_2, offDiagLabel_5_2]; rfl
  | 5, 3 => rw [V29Entry_5_3, offDiagLabel_5_3]; rfl
  | 5, 4 => rw [V29Entry_5_4, offDiagLabel_5_4]; rfl

private theorem vecOfLabel_eq_pos_smul_rep28 (k : Fin 28) :
    ∃ s : ℝ, 0 < s ∧ vecOfLabel k = s • rep28 k := by
  fin_cases k
  · exact stdBasis_zero_eq_pos_smul_rep28
  · exact YVec_eq_pos_smul_rep28
  · exact stdBasis_one_eq_pos_smul_rep28
  · exact stdBasis_two_eq_pos_smul_rep28
  · exact stdBasis_three_eq_pos_smul_rep28
  · exact stdBasis_four_eq_pos_smul_rep28
  · exact v10_eq_pos_smul_rep28
  · exact v12_eq_pos_smul_rep28
  · exact v13_eq_pos_smul_rep28
  · exact v15_eq_pos_smul_rep28
  · exact v20_eq_pos_smul_rep28
  · exact v21_eq_pos_smul_rep28
  · exact PVec_eq_pos_smul_rep28
  · exact RVec_eq_pos_smul_rep28
  · exact v30_eq_pos_smul_rep28
  · exact v31_eq_pos_smul_rep28
  · exact UVec_eq_pos_smul_rep28
  · exact QVec_eq_pos_smul_rep28
  · exact HVec_eq_pos_smul_rep28
  · exact v40_eq_pos_smul_rep28
  · exact v41_eq_pos_smul_rep28
  · exact v42_eq_pos_smul_rep28
  · exact v43_eq_pos_smul_rep28
  · exact v45_eq_pos_smul_rep28
  · exact v50_eq_pos_smul_rep28
  · exact v51_eq_pos_smul_rep28
  · exact v53_eq_pos_smul_rep28
  · exact ZVec_eq_pos_smul_rep28

/-- Every off-diagonal entry of `V₂₉` is a positive real scalar multiple of the canonical
representative `rep28 (offDiagLabel i j hij)`. -/
theorem V29Entry_eq_pos_smul_rep28 (i j : Fin 6) (hij : i ≠ j) :
    ∃ s : ℝ, 0 < s ∧ V29Entry i j hij = s • rep28 (offDiagLabel i j hij) := by
  rw [V29Entry_eq_vecOfLabel]
  exact vecOfLabel_eq_pos_smul_rep28 (offDiagLabel i j hij)

/-- Off-diagonal entries of `V₂₉` sharing the same ray-class label are equal vectors. -/
theorem V29Entry_eq_of_offDiagLabel_eq {i₁ j₁ i₂ j₂ : Fin 6}
    {h₁ : i₁ ≠ j₁} {h₂ : i₂ ≠ j₂}
    (hl : offDiagLabel i₁ j₁ h₁ = offDiagLabel i₂ j₂ h₂) :
    V29Entry i₁ j₁ h₁ = V29Entry i₂ j₂ h₂ := by
  rw [V29Entry_eq_vecOfLabel, V29Entry_eq_vecOfLabel, hl]

/-- Two off-diagonal entries of `V₂₉` are nonzero real scalar multiples of each other if and only
if their canonical `rep28` representatives are nonzero real scalar multiples of each other. -/
theorem V29Entry_prop_iff_rep28_prop {i₁ j₁ i₂ j₂ : Fin 6}
    {h₁ : i₁ ≠ j₁} {h₂ : i₂ ≠ j₂} :
    (∃ c : ℝ, c ≠ 0 ∧ V29Entry i₂ j₂ h₂ = c • V29Entry i₁ j₁ h₁) ↔
      (∃ c : ℝ, c ≠ 0 ∧
        rep28 (offDiagLabel i₂ j₂ h₂) = c • rep28 (offDiagLabel i₁ j₁ h₁)) := by
  obtain ⟨s₁, hs₁, hv₁⟩ := V29Entry_eq_pos_smul_rep28 i₁ j₁ h₁
  obtain ⟨s₂, hs₂, hv₂⟩ := V29Entry_eq_pos_smul_rep28 i₂ j₂ h₂
  have hs₁0 : s₁ ≠ 0 := hs₁.ne'
  have hs₂0 : s₂ ≠ 0 := hs₂.ne'
  constructor
  · rintro ⟨c, hc, hce⟩
    refine ⟨c * s₁ / s₂, div_ne_zero (mul_ne_zero hc hs₁0) hs₂0, ?_⟩
    rw [hv₁, hv₂] at hce
    have h1 : s₂⁻¹ • (s₂ • rep28 (offDiagLabel i₂ j₂ h₂)) =
        s₂⁻¹ • (c • (s₁ • rep28 (offDiagLabel i₁ j₁ h₁))) := congrArg (s₂⁻¹ • ·) hce
    simp only [smul_smul, inv_mul_cancel₀ hs₂0, one_smul] at h1
    rw [h1]
    congr 1
    field_simp
  · rintro ⟨c, hc, hce⟩
    refine ⟨c * s₂ / s₁, div_ne_zero (mul_ne_zero hc hs₂0) hs₁0, ?_⟩
    rw [hv₁, hv₂, hce, smul_smul, smul_smul]
    congr 1
    field_simp

/-! ### Projective invariance lemmas -/

/-- Coordinate support `{ k : Fin 5 | x k ≠ 0 }` of a vector in `EuclideanSpace ℝ (Fin 5)`. -/
@[nolint defsWithUnderscore]
def vecSupport (x : EuclideanSpace ℝ (Fin 5)) : Set (Fin 5) :=
  { k | x k ≠ 0 }

@[simp]
theorem mem_vecSupport_iff (x : EuclideanSpace ℝ (Fin 5)) (k : Fin 5) :
    k ∈ vecSupport x ↔ x k ≠ 0 := by
  rfl

/-- Nonzero scalar multiplication preserves coordinate support. -/
theorem vecSupport_smul {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin 5)) :
    vecSupport (c • x) = vecSupport x := by
  ext k
  simp [hc]

/-- Projectively proportional vectors have identical coordinate supports. -/
theorem vecSupport_eq_of_smul {c : ℝ} (hc : c ≠ 0) {x y : EuclideanSpace ℝ (Fin 5)}
    (h : y = c • x) : vecSupport y = vecSupport x := by
  rw [h, vecSupport_smul hc]

/-- Nonzero scalar multiplication preserves vanishing of each coordinate. -/
theorem coord_eq_zero_iff_of_smul {c : ℝ} (hc : c ≠ 0) {x y : EuclideanSpace ℝ (Fin 5)}
    (h : y = c • x) (k : Fin 5) : y k = 0 ↔ x k = 0 := by
  rw [h]
  simp [hc]

/-- Nonzero scalar multiplication preserves coordinate ratios `x i / x j`. -/
theorem coord_ratio_eq_of_smul {c : ℝ} (hc : c ≠ 0) {x y : EuclideanSpace ℝ (Fin 5)}
    (h : y = c • x) {i j : Fin 5} (hxj : x j ≠ 0) : y i / y j = x i / x j := by
  rw [h]
  simp only [PiLp.smul_apply, smul_eq_mul]
  field_simp

/-- Nonzero scalar multiplication preserves `√481`-normalized coordinate ratios
`x i / (√481 * x j)`. -/
theorem coord_ratio_sqrt481_eq_of_smul {c : ℝ} (hc : c ≠ 0) {x y : EuclideanSpace ℝ (Fin 5)}
    (h : y = c • x) {i j : Fin 5} (hxj : x j ≠ 0) :
    y i / (Real.sqrt 481 * y j) = x i / (Real.sqrt 481 * x j) := by
  have hs0 : Real.sqrt 481 ≠ 0 := sqrt481_ne_zero
  rw [h]
  simp only [PiLp.smul_apply, smul_eq_mul]
  field_simp

/-- Two vectors are not nonzero scalar multiples of each other if some coordinate vanishes in the
first and is nonzero in the second. -/
theorem not_prop_of_coord_zero_ne {x y : EuclideanSpace ℝ (Fin 5)} (k : Fin 5)
    (hx : x k = 0) (hy : y k ≠ 0) : ¬ ∃ c : ℝ, c ≠ 0 ∧ y = c • x := by
  rintro ⟨c, hc, h⟩
  exact hy ((coord_eq_zero_iff_of_smul hc h k).mpr hx)

/-- Two vectors are not nonzero scalar multiples of each other if some coordinate is nonzero in the
first and vanishes in the second. -/
theorem not_prop_of_coord_ne_zero {x y : EuclideanSpace ℝ (Fin 5)} (k : Fin 5)
    (hx : x k ≠ 0) (hy : y k = 0) : ¬ ∃ c : ℝ, c ≠ 0 ∧ y = c • x := by
  rintro ⟨c, hc, h⟩
  exact hx ((coord_eq_zero_iff_of_smul hc h k).mp hy)

/-- Two vectors are not nonzero scalar multiples of each other if they have distinct coordinate
ratios `x i / x j ≠ y i / y j` with `x j ≠ 0` and `y j ≠ 0`. -/
theorem not_prop_of_ratio_ne {x y : EuclideanSpace ℝ (Fin 5)} {i j : Fin 5}
    (hxj : x j ≠ 0) (hyj : y j ≠ 0) (hne : x i / x j ≠ y i / y j) :
    ¬ ∃ c : ℝ, c ≠ 0 ∧ y = c • x := by
  rintro ⟨c, hc, h⟩
  have hrat := coord_ratio_eq_of_smul hc h (i := i) hxj
  have : x i * y j = y i * x j := (div_eq_div_iff hxj hyj).mp hrat.symm
  exact hne ((div_eq_div_iff hxj hyj).mpr this)

/-- Two vectors are not nonzero scalar multiples of each other if they have distinct
`√481`-normalized coordinate ratios with `x j ≠ 0` and `y j ≠ 0`. -/
theorem not_prop_of_ratio_sqrt481_ne {x y : EuclideanSpace ℝ (Fin 5)} {i j : Fin 5}
    (hxj : x j ≠ 0) (hyj : y j ≠ 0)
    (hne : x i / (Real.sqrt 481 * x j) ≠ y i / (Real.sqrt 481 * y j)) :
    ¬ ∃ c : ℝ, c ≠ 0 ∧ y = c • x := by
  rintro ⟨c, hc, h⟩
  have hs0 : Real.sqrt 481 ≠ 0 := sqrt481_ne_zero
  have hrat := coord_ratio_sqrt481_eq_of_smul hc h (i := i) hxj
  have h1 : Real.sqrt 481 * x j ≠ 0 := mul_ne_zero hs0 hxj
  have h2 : Real.sqrt 481 * y j ≠ 0 := mul_ne_zero hs0 hyj
  have : x i * (Real.sqrt 481 * y j) = y i * (Real.sqrt 481 * x j) :=
    (div_eq_div_iff h1 h2).mp hrat.symm
  exact hne ((div_eq_div_iff h1 h2).mpr this)

end Papers.arxiv_2608_12607
