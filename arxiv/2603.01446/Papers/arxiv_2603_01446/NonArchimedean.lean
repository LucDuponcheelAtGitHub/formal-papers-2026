module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
"Non-Archimedean Tarski-Maligranda Inequalities", arXiv:2603.01446v2 (2026-05-11 e-print),
https://arxiv.org/abs/2603.01446v1. Original paper copyright (c) 2026 K. Mahesh Krishna,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Algebra.CharP.Basic

/-!
# Non-Archimedean Valued Fields, Linear Spaces, and Tarski-Maligranda Inequalities

Formalization of the definitions of non-Archimedean valued fields and non-Archimedean normed
linear spaces, the structural ultrametric lemmas, the auxiliary real and normed identities, and
the main non-Archimedean Tarski-Maligranda inequalities from Section 2 of K. Mahesh Krishna,
*Non-Archimedean Tarski-Maligranda Inequalities* (`arXiv:2603.01446v2`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2603_01446`:

* Canonical carrier constructors and ultrametric structural lemmas:
  `normedField_ofNonarchimedeanValuation`, `normedField_ofNonarchimedeanValuation_norm_def`,
  `isUltrametricDist_ofNonarchimedeanValuation`, `normedAddCommGroup_ofNonarchimedeanNorm`,
  `normedAddCommGroup_ofNonarchimedeanNorm_norm_def`, `normedSpace_ofNonarchimedeanNorm`,
  `isUltrametricDist_ofNonarchimedeanNorm`, `isUltrametricDist_of_nontrivial_normedSpace`,
  `isUltrametricDist_norm_two_le_one`.
* Real and normed auxiliary identities:
  `real_add_add_abs_sub_eq_two_mul_max`, `real_add_sub_abs_sub_eq_two_mul_min`,
  `norm_two_mul_norm_left_le_max`, `norm_two_mul_norm_right_le_max`,
  `norm_two_mul_max_le_max`, `abs_norm_add_sub_norm_sub_le_left`,
  `abs_norm_add_sub_norm_sub_le_right`, `abs_norm_add_sub_norm_sub_le_min`.
* Non-Archimedean Tarski-Maligranda inequalities and `‖(2 : K)‖ = 1` squeeze corollaries:
  `abs_norm_sub_norm_le_div_norm_two_mul_max`, `max_norm_sub_norm_add_le_max`,
  `abs_norm_sub_norm_le_add_sub_div_norm_two`, `nonarchimedean_tarski_maligranda`,
  `nonarchimedean_tarski_maligranda_of_norm_two_eq_one`,
  `max_norm_sub_norm_add_eq_of_norm_two_eq_one`,
  `abs_norm_sub_norm_eq_of_norm_two_eq_one`.

## Source correspondence

* `arXiv:2603.01446v2` (`MALIGRANDA.tex`, Section 2, lines 124–209):
  * Non-Archimedean valuation on a field (lines 126–132):
    `Papers.arxiv_2603_01446.normedField_ofNonarchimedeanValuation`,
    `Papers.arxiv_2603_01446.normedField_ofNonarchimedeanValuation_norm_def`,
    `Papers.arxiv_2603_01446.isUltrametricDist_ofNonarchimedeanValuation`.
  * Non-Archimedean norm on a vector space (lines 132–138):
    `Papers.arxiv_2603_01446.normedAddCommGroup_ofNonarchimedeanNorm`,
    `Papers.arxiv_2603_01446.normedAddCommGroup_ofNonarchimedeanNorm_norm_def`,
    `Papers.arxiv_2603_01446.normedSpace_ofNonarchimedeanNorm`,
    `Papers.arxiv_2603_01446.isUltrametricDist_ofNonarchimedeanNorm`,
    `Papers.arxiv_2603_01446.isUltrametricDist_of_nontrivial_normedSpace`,
    `Papers.arxiv_2603_01446.isUltrametricDist_norm_two_le_one`.
  * Main inequalities (Theorem 2.1, lines 139–159):
    `Papers.arxiv_2603_01446.abs_norm_sub_norm_le_div_norm_two_mul_max`,
    `Papers.arxiv_2603_01446.max_norm_sub_norm_add_le_max`,
    `Papers.arxiv_2603_01446.abs_norm_sub_norm_le_add_sub_div_norm_two`,
    `Papers.arxiv_2603_01446.nonarchimedean_tarski_maligranda`,
    `Papers.arxiv_2603_01446.nonarchimedean_tarski_maligranda_of_norm_two_eq_one`,
    `Papers.arxiv_2603_01446.max_norm_sub_norm_add_eq_of_norm_two_eq_one`,
    `Papers.arxiv_2603_01446.abs_norm_sub_norm_eq_of_norm_two_eq_one`.
  * Labeled proof identities (Eqs. (5)–(12), lines 162–200):
    `Papers.arxiv_2603_01446.real_add_add_abs_sub_eq_two_mul_max`,
    `Papers.arxiv_2603_01446.norm_two_mul_norm_left_le_max`,
    `Papers.arxiv_2603_01446.norm_two_mul_norm_right_le_max`,
    `Papers.arxiv_2603_01446.norm_two_mul_max_le_max`,
    `Papers.arxiv_2603_01446.real_add_sub_abs_sub_eq_two_mul_min`,
    `Papers.arxiv_2603_01446.abs_norm_add_sub_norm_sub_le_left`,
    `Papers.arxiv_2603_01446.abs_norm_add_sub_norm_sub_le_right`,
    `Papers.arxiv_2603_01446.abs_norm_add_sub_norm_sub_le_min`.
-/

public section

namespace Papers.arxiv_2603_01446

/-- Construct a `NormedField` structure on a field `K` from a non-Archimedean valuation
`v : K → ℝ` vanishing at `0` and satisfying definiteness, multiplicativity, and the
ultrametric triangle inequality. -/
@[expose, implicit_reducible]
noncomputable def normedField_ofNonarchimedeanValuation {K : Type*} [Field K] (v : K → ℝ)
    (hv0 : v 0 = 0) (hv_nonneg : ∀ a, 0 ≤ v a) (hv_eq_zero : ∀ a, v a = 0 → a = 0)
    (hv_mul : ∀ a b, v (a * b) = v a * v b) (hv_add : ∀ a b, v (a + b) ≤ max (v a) (v b)) :
    NormedField K :=
  AbsoluteValue.toNormedField
    { toFun := v
      map_mul' := hv_mul
      nonneg' := hv_nonneg
      eq_zero' := fun a ↦ ⟨hv_eq_zero a, fun h ↦ h ▸ hv0⟩
      add_le' := fun a b ↦
        (hv_add a b).trans
          (max_le (le_add_of_nonneg_right (hv_nonneg b)) (le_add_of_nonneg_left (hv_nonneg a))) }

/-- The norm induced by `normedField_ofNonarchimedeanValuation` evaluates to `v`. -/
theorem normedField_ofNonarchimedeanValuation_norm_def {K : Type*} [Field K] (v : K → ℝ)
    (hv0 : v 0 = 0) (hv_nonneg : ∀ a, 0 ≤ v a) (hv_eq_zero : ∀ a, v a = 0 → a = 0)
    (hv_mul : ∀ a b, v (a * b) = v a * v b) (hv_add : ∀ a b, v (a + b) ≤ max (v a) (v b))
    (a : K) :
    @norm K
      (normedField_ofNonarchimedeanValuation v hv0 hv_nonneg hv_eq_zero hv_mul hv_add).toNorm a =
      v a :=
  rfl

/-- The metric induced by `normedField_ofNonarchimedeanValuation` is ultrametric. -/
theorem isUltrametricDist_ofNonarchimedeanValuation {K : Type*} [Field K] (v : K → ℝ)
    (hv0 : v 0 = 0) (hv_nonneg : ∀ a, 0 ≤ v a) (hv_eq_zero : ∀ a, v a = 0 → a = 0)
    (hv_mul : ∀ a b, v (a * b) = v a * v b) (hv_add : ∀ a b, v (a + b) ≤ max (v a) (v b)) :
    @IsUltrametricDist K
      (normedField_ofNonarchimedeanValuation v hv0 hv_nonneg hv_eq_zero hv_mul hv_add).toDist := by
  let _ := normedField_ofNonarchimedeanValuation v hv0 hv_nonneg hv_eq_zero hv_mul hv_add
  exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hv_add

/-- Construct a `NormedAddCommGroup` structure on a `K`-vector space `X` over a `NormedField K`
from a non-Archimedean norm `n : X → ℝ`, deriving `n 0 = 0` and `n (-x) = n x` from scalar
homogeneity. -/
@[expose, implicit_reducible]
noncomputable def normedAddCommGroup_ofNonarchimedeanNorm {K X : Type*} [NormedField K]
    [AddCommGroup X] [Module K X] (n : X → ℝ) (hn_nonneg : ∀ x, 0 ≤ n x)
    (hn_eq_zero : ∀ x, n x = 0 → x = 0) (hn_smul : ∀ (a : K) (x : X), n (a • x) = ‖a‖ * n x)
    (hn_add : ∀ x y, n (x + y) ≤ max (n x) (n y)) : NormedAddCommGroup X where
  norm := n
  dist x y := n (-x + y)
  dist_self x := by
    have hn0 : n 0 = 0 := by
      simpa using hn_smul (0 : K) (0 : X)
    simpa [neg_add_cancel] using hn0
  dist_comm x y := by
    have hneg : ∀ z : X, n (-z) = n z := fun z ↦ by
      simpa using hn_smul (-1 : K) z
    simpa [neg_add_rev, add_comm] using (hneg (-x + y)).symm
  dist_triangle x y z := by
    have hadd : -x + z = (-x + y) + (-y + z) := by abel
    rw [hadd]
    exact (hn_add _ _).trans
      (max_le (le_add_of_nonneg_right (hn_nonneg _)) (le_add_of_nonneg_left (hn_nonneg _)))
  eq_of_dist_eq_zero {x y} hxy := by
    rw [← neg_add_eq_zero]
    exact hn_eq_zero _ hxy
  dist_eq _ _ := rfl

/-- The norm induced by `normedAddCommGroup_ofNonarchimedeanNorm` evaluates to `n`. -/
theorem normedAddCommGroup_ofNonarchimedeanNorm_norm_def {K X : Type*} [NormedField K]
    [AddCommGroup X] [Module K X] (n : X → ℝ) (hn_nonneg : ∀ x, 0 ≤ n x)
    (hn_eq_zero : ∀ x, n x = 0 → x = 0) (hn_smul : ∀ (a : K) (x : X), n (a • x) = ‖a‖ * n x)
    (hn_add : ∀ x y, n (x + y) ≤ max (n x) (n y)) (x : X) :
    @norm X
      (normedAddCommGroup_ofNonarchimedeanNorm n hn_nonneg hn_eq_zero hn_smul hn_add).toNorm x =
      n x :=
  rfl

/-- A `NormedSpace` structure on `X` compatible with
`normedAddCommGroup_ofNonarchimedeanNorm`. -/
@[expose, implicit_reducible]
noncomputable def normedSpace_ofNonarchimedeanNorm {K X : Type*} [NormedField K] [AddCommGroup X]
    [Module K X] (n : X → ℝ) (hn_nonneg : ∀ x, 0 ≤ n x) (hn_eq_zero : ∀ x, n x = 0 → x = 0)
    (hn_smul : ∀ (a : K) (x : X), n (a • x) = ‖a‖ * n x)
    (hn_add : ∀ x y, n (x + y) ≤ max (n x) (n y)) :
    @NormedSpace K X _
      (normedAddCommGroup_ofNonarchimedeanNorm n hn_nonneg hn_eq_zero hn_smul
        hn_add).toSeminormedAddCommGroup :=
  let _ := normedAddCommGroup_ofNonarchimedeanNorm n hn_nonneg hn_eq_zero hn_smul hn_add
  { norm_smul_le := fun a x ↦ (hn_smul a x).le }

/-- The metric induced by `normedAddCommGroup_ofNonarchimedeanNorm` is ultrametric. -/
theorem isUltrametricDist_ofNonarchimedeanNorm {K X : Type*} [NormedField K] [AddCommGroup X]
    [Module K X] (n : X → ℝ) (hn_nonneg : ∀ x, 0 ≤ n x) (hn_eq_zero : ∀ x, n x = 0 → x = 0)
    (hn_smul : ∀ (a : K) (x : X), n (a • x) = ‖a‖ * n x)
    (hn_add : ∀ x y, n (x + y) ≤ max (n x) (n y)) :
    @IsUltrametricDist X
      (normedAddCommGroup_ofNonarchimedeanNorm n hn_nonneg hn_eq_zero hn_smul hn_add).toDist := by
  let _ := normedAddCommGroup_ofNonarchimedeanNorm n hn_nonneg hn_eq_zero hn_smul hn_add
  exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hn_add

/-- If a nontrivial normed vector space `X` over a normed field `K` has an ultrametric distance,
then `K` itself is ultrametric. -/
theorem isUltrametricDist_of_nontrivial_normedSpace (K X : Type*) [NormedField K]
    [NormedAddCommGroup X] [NormedSpace K X] [IsUltrametricDist X] [Nontrivial X] :
    IsUltrametricDist K := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b ↦ ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hmul : ‖a + b‖ * ‖x‖ ≤ max ‖a‖ ‖b‖ * ‖x‖ := by
    calc ‖a + b‖ * ‖x‖ = ‖(a + b) • x‖ := (norm_smul (a + b) x).symm
      _ = ‖a • x + b • x‖ := by rw [add_smul]
      _ ≤ max ‖a • x‖ ‖b • x‖ := IsUltrametricDist.norm_add_le_max (a • x) (b • x)
      _ = max (‖a‖ * ‖x‖) (‖b‖ * ‖x‖) := by rw [norm_smul, norm_smul]
      _ = max ‖a‖ ‖b‖ * ‖x‖ := (max_mul_of_nonneg ‖a‖ ‖b‖ hx_pos.le).symm
  exact le_of_mul_le_mul_right hmul hx_pos

/-- In an ultrametric seminormed ring with `‖(1 : K)‖ = 1`, the norm of `2` is at most `1`. -/
theorem isUltrametricDist_norm_two_le_one (K : Type*) [SeminormedRing K] [NormOneClass K]
    [IsUltrametricDist K] : ‖(2 : K)‖ ≤ 1 := by
  simpa using IsUltrametricDist.norm_natCast_le_one K 2

/-- Elementary real identity relating sum, absolute difference, and maximum:
`a + b + |a - b| = 2 * max a b`. -/
theorem real_add_add_abs_sub_eq_two_mul_max (a b : ℝ) : a + b + |a - b| = 2 * max a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- Elementary real identity relating sum, absolute difference, and minimum:
`a + b - |a - b| = 2 * min a b`. -/
theorem real_add_sub_abs_sub_eq_two_mul_min (a b : ℝ) : a + b - |a - b| = 2 * min a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- In an ultrametric seminormed space over a normed field `K`,
`‖(2 : K)‖ * ‖x‖ ≤ max ‖x - y‖ ‖x + y‖`. -/
theorem norm_two_mul_norm_left_le_max (K : Type*) [NormedField K] {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace K X] [IsUltrametricDist X] (x y : X) :
    ‖(2 : K)‖ * ‖x‖ ≤ max ‖x - y‖ ‖x + y‖ := by
  have h2x : (2 : K) • x = (x - y) + (x + y) := by
    rw [two_smul]
    abel
  calc ‖(2 : K)‖ * ‖x‖ = ‖(2 : K) • x‖ := (norm_smul (2 : K) x).symm
    _ = ‖(x - y) + (x + y)‖ := by rw [h2x]
    _ ≤ max ‖x - y‖ ‖x + y‖ := IsUltrametricDist.norm_add_le_max (x - y) (x + y)

/-- In an ultrametric seminormed space over a normed field `K`,
`‖(2 : K)‖ * ‖y‖ ≤ max ‖x - y‖ ‖x + y‖`. -/
theorem norm_two_mul_norm_right_le_max (K : Type*) [NormedField K] {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace K X] [IsUltrametricDist X] (x y : X) :
    ‖(2 : K)‖ * ‖y‖ ≤ max ‖x - y‖ ‖x + y‖ := by
  have h2y : (2 : K) • y = (x + y) - (x - y) := by
    rw [two_smul]
    abel
  calc ‖(2 : K)‖ * ‖y‖ = ‖(2 : K) • y‖ := (norm_smul (2 : K) y).symm
    _ = ‖(x + y) - (x - y)‖ := by rw [h2y]
    _ = ‖(x + y) + -(x - y)‖ := by rw [sub_eq_add_neg]
    _ ≤ max ‖x + y‖ ‖-(x - y)‖ := IsUltrametricDist.norm_add_le_max (x + y) (-(x - y))
    _ = max ‖x - y‖ ‖x + y‖ := by rw [norm_neg, max_comm]

/-- In an ultrametric seminormed space over a normed field `K`,
`‖(2 : K)‖ * max ‖x‖ ‖y‖ ≤ max ‖x - y‖ ‖x + y‖`. -/
theorem norm_two_mul_max_le_max (K : Type*) [NormedField K] {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace K X] [IsUltrametricDist X] (x y : X) :
    ‖(2 : K)‖ * max ‖x‖ ‖y‖ ≤ max ‖x - y‖ ‖x + y‖ := by
  rw [mul_max_of_nonneg _ _ (norm_nonneg (2 : K))]
  exact max_le (norm_two_mul_norm_left_le_max K x y) (norm_two_mul_norm_right_le_max K x y)

/-- In any seminormed vector space over a normed field `K`,
`|‖x + y‖ - ‖x - y‖| ≤ ‖(2 : K)‖ * ‖x‖`. -/
theorem abs_norm_add_sub_norm_sub_le_left (K : Type*) [NormedField K] {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace K X] (x y : X) :
    |‖x + y‖ - ‖x - y‖| ≤ ‖(2 : K)‖ * ‖x‖ := by
  have h2x : (x + y) - -(x - y) = (2 : K) • x := by
    rw [two_smul]
    abel
  calc |‖x + y‖ - ‖x - y‖| = |‖x + y‖ - ‖-(x - y)‖| := by rw [norm_neg]
    _ ≤ ‖(x + y) - -(x - y)‖ := abs_norm_sub_norm_le (x + y) (-(x - y))
    _ = ‖(2 : K) • x‖ := by rw [h2x]
    _ = ‖(2 : K)‖ * ‖x‖ := norm_smul (2 : K) x

/-- In any seminormed vector space over a normed field `K`,
`|‖x + y‖ - ‖x - y‖| ≤ ‖(2 : K)‖ * ‖y‖`. -/
theorem abs_norm_add_sub_norm_sub_le_right (K : Type*) [NormedField K] {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace K X] (x y : X) :
    |‖x + y‖ - ‖x - y‖| ≤ ‖(2 : K)‖ * ‖y‖ := by
  have h2y : (x + y) - (x - y) = (2 : K) • y := by
    rw [two_smul]
    abel
  calc |‖x + y‖ - ‖x - y‖| ≤ ‖(x + y) - (x - y)‖ := abs_norm_sub_norm_le (x + y) (x - y)
    _ = ‖(2 : K) • y‖ := by rw [h2y]
    _ = ‖(2 : K)‖ * ‖y‖ := norm_smul (2 : K) y

/-- In any seminormed vector space over a normed field `K`,
`|‖x + y‖ - ‖x - y‖| ≤ ‖(2 : K)‖ * min ‖x‖ ‖y‖`. -/
theorem abs_norm_add_sub_norm_sub_le_min (K : Type*) [NormedField K] {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace K X] (x y : X) :
    |‖x + y‖ - ‖x - y‖| ≤ ‖(2 : K)‖ * min ‖x‖ ‖y‖ := by
  rw [mul_min_of_nonneg _ _ (norm_nonneg (2 : K))]
  exact le_min (abs_norm_add_sub_norm_sub_le_left K x y)
    (abs_norm_add_sub_norm_sub_le_right K x y)

/-- Lower Tarski-Maligranda inequality in any seminormed vector space over a normed field `K`
of characteristic different from `2`:
`|‖x‖ - ‖y‖| ≤ ‖x‖ + ‖y‖ - 2 / ‖(2 : K)‖ * |‖x + y‖ - ‖x - y‖|`. -/
theorem abs_norm_sub_norm_le_add_sub_div_norm_two {K X : Type*} [NormedField K]
    [SeminormedAddCommGroup X] [NormedSpace K X] (hK : ringChar K ≠ 2) (x y : X) :
    |‖x‖ - ‖y‖| ≤ ‖x‖ + ‖y‖ - 2 / ‖(2 : K)‖ * |‖x + y‖ - ‖x - y‖| := by
  have h2_pos : 0 < ‖(2 : K)‖ := norm_pos_iff.mpr (Ring.two_ne_zero hK)
  have hmin := real_add_sub_abs_sub_eq_two_mul_min ‖x‖ ‖y‖
  have hdiff := abs_norm_add_sub_norm_sub_le_min K x y
  have hbound : 2 / ‖(2 : K)‖ * |‖x + y‖ - ‖x - y‖| ≤ 2 * min ‖x‖ ‖y‖ := by
    calc 2 / ‖(2 : K)‖ * |‖x + y‖ - ‖x - y‖|
        ≤ 2 / ‖(2 : K)‖ * (‖(2 : K)‖ * min ‖x‖ ‖y‖) := by
          gcongr
      _ = 2 * min ‖x‖ ‖y‖ := by
          rw [← mul_assoc, div_mul_cancel₀ _ h2_pos.ne']
  linarith

/-- Upper Tarski-Maligranda lower bound in an ultrametric seminormed vector space over a normed
field `K` of characteristic different from `2`:
`|‖x‖ - ‖y‖| ≤ 2 / ‖(2 : K)‖ * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖)`. -/
theorem abs_norm_sub_norm_le_div_norm_two_mul_max {K X : Type*} [NormedField K]
    [SeminormedAddCommGroup X] [NormedSpace K X] [IsUltrametricDist X]
    (hK : ringChar K ≠ 2) (x y : X) :
    |‖x‖ - ‖y‖| ≤ 2 / ‖(2 : K)‖ * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖) := by
  have h2_pos : 0 < ‖(2 : K)‖ := norm_pos_iff.mpr (Ring.two_ne_zero hK)
  have hmax := real_add_add_abs_sub_eq_two_mul_max ‖x‖ ‖y‖
  have hnorm := norm_two_mul_max_le_max K x y
  have hbound : 2 * max ‖x‖ ‖y‖ ≤ 2 / ‖(2 : K)‖ * max ‖x - y‖ ‖x + y‖ := by
    calc 2 * max ‖x‖ ‖y‖
        = 2 / ‖(2 : K)‖ * (‖(2 : K)‖ * max ‖x‖ ‖y‖) := by
          rw [← mul_assoc, div_mul_cancel₀ _ h2_pos.ne']
      _ ≤ 2 / ‖(2 : K)‖ * max ‖x - y‖ ‖x + y‖ := by gcongr
  linarith

/-- Ultrametric upper bound `max ‖x - y‖ ‖x + y‖ ≤ max ‖x‖ ‖y‖` in any ultrametric seminormed
additive commutative group. -/
theorem max_norm_sub_norm_add_le_max {X : Type*} [SeminormedAddCommGroup X]
    [IsUltrametricDist X] (x y : X) : max ‖x - y‖ ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  have hsub : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
    simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)
  exact max_le hsub (IsUltrametricDist.norm_add_le_max x y)

/-- Combined non-Archimedean Tarski-Maligranda inequalities in an ultrametric seminormed vector
space over a normed field `K` with `ringChar K ≠ 2`. -/
theorem nonarchimedean_tarski_maligranda {K X : Type*} [NormedField K]
    [SeminormedAddCommGroup X] [NormedSpace K X] [IsUltrametricDist X]
    (hK : ringChar K ≠ 2) (x y : X) :
    (|‖x‖ - ‖y‖| ≤ 2 / ‖(2 : K)‖ * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖) ∧
      2 / ‖(2 : K)‖ * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖) ≤
        2 / ‖(2 : K)‖ * max ‖x‖ ‖y‖ - (‖x‖ + ‖y‖)) ∧
      |‖x‖ - ‖y‖| ≤ ‖x‖ + ‖y‖ - 2 / ‖(2 : K)‖ * |‖x + y‖ - ‖x - y‖| := by
  have h2_pos : 0 < ‖(2 : K)‖ := norm_pos_iff.mpr (Ring.two_ne_zero hK)
  have hscale : 0 ≤ 2 / ‖(2 : K)‖ := (div_pos zero_lt_two h2_pos).le
  have hmid :
      2 / ‖(2 : K)‖ * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖) ≤
        2 / ‖(2 : K)‖ * max ‖x‖ ‖y‖ - (‖x‖ + ‖y‖) :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left (max_norm_sub_norm_add_le_max x y) hscale) _
  exact ⟨⟨abs_norm_sub_norm_le_div_norm_two_mul_max hK x y, hmid⟩,
    abs_norm_sub_norm_le_add_sub_div_norm_two hK x y⟩

private lemma ringChar_ne_two_of_norm_two_eq_one {K : Type*} [NormedField K]
    (h2 : ‖(2 : K)‖ = 1) : ringChar K ≠ 2 := by
  intro hchar
  have h2_zero : (2 : K) = 0 := by
    have hnat : ((ringChar K : ℕ) : K) = 0 := ringChar.Nat.cast_ringChar
    simpa [hchar] using hnat
  have hnorm_zero : ‖(2 : K)‖ = 0 := by
    rw [h2_zero, norm_zero]
  linarith

/-- Non-Archimedean Tarski-Maligranda inequalities in an ultrametric seminormed vector space over a
normed field `K` satisfying `‖(2 : K)‖ = 1`. -/
theorem nonarchimedean_tarski_maligranda_of_norm_two_eq_one {K X : Type*} [NormedField K]
    [SeminormedAddCommGroup X] [NormedSpace K X] [IsUltrametricDist X]
    (h2 : ‖(2 : K)‖ = 1) (x y : X) :
    (|‖x‖ - ‖y‖| ≤ 2 * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖) ∧
      2 * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖) ≤ 2 * max ‖x‖ ‖y‖ - (‖x‖ + ‖y‖)) ∧
      |‖x‖ - ‖y‖| ≤ ‖x‖ + ‖y‖ - 2 * |‖x + y‖ - ‖x - y‖| := by
  have hK : ringChar K ≠ 2 := ringChar_ne_two_of_norm_two_eq_one h2
  simpa [h2] using nonarchimedean_tarski_maligranda (K := K) hK x y

/-- When `‖(2 : K)‖ = 1` in an ultrametric seminormed vector space over `K`,
`max ‖x - y‖ ‖x + y‖ = max ‖x‖ ‖y‖`. -/
theorem max_norm_sub_norm_add_eq_of_norm_two_eq_one {K X : Type*} [NormedField K]
    [SeminormedAddCommGroup X] [NormedSpace K X] [IsUltrametricDist X]
    (h2 : ‖(2 : K)‖ = 1) (x y : X) : max ‖x - y‖ ‖x + y‖ = max ‖x‖ ‖y‖ := by
  apply le_antisymm (max_norm_sub_norm_add_le_max x y)
  simpa [h2] using norm_two_mul_max_le_max K x y

/-- When `‖(2 : K)‖ = 1` in an ultrametric seminormed vector space over `K`, the first
Tarski-Maligranda inequality collapses to the equality
`|‖x‖ - ‖y‖| = 2 * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖)`. -/
theorem abs_norm_sub_norm_eq_of_norm_two_eq_one {K X : Type*} [NormedField K]
    [SeminormedAddCommGroup X] [NormedSpace K X] [IsUltrametricDist X]
    (h2 : ‖(2 : K)‖ = 1) (x y : X) :
    |‖x‖ - ‖y‖| = 2 * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖) := by
  have hchain := (nonarchimedean_tarski_maligranda_of_norm_two_eq_one (K := K) h2 x y).1
  have hmax : 2 * max ‖x‖ ‖y‖ - (‖x‖ + ‖y‖) = |‖x‖ - ‖y‖| := by
    linarith [real_add_add_abs_sub_eq_two_mul_max ‖x‖ ‖y‖]
  linarith [hchain.1, hchain.2]

end Papers.arxiv_2603_01446

end
