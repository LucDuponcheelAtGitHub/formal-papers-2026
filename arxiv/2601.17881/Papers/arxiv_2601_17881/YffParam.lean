module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, Francisco Javier García
   Capitán, "Some Geometric Properties of the Yff Points of a Triangle", arXiv:2601.17881 (v2),
   https://arxiv.org/abs/2601.17881. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2601_17881.Basic

/-!
# Yff Cubic Polynomial and Parameter $u$

Definitions and properties of the Yff cubic polynomial $x^3 - (a - x)(b - x)(c - x)$,
existence and uniqueness of the Yff parameter $u \in (0, \min(a, b, c))$, and
Cardano's radical representation of $u$ (Section 1 of `GeometricYff.tex`).

## Main declarations
* `Papers.arxiv_2601_17881.yffPoly`: the Yff cubic polynomial $x^3 - (a - x)(b - x)(c - x)$.
* `Papers.arxiv_2601_17881.yffRadicalK4_pos`, `Papers.arxiv_2601_17881.yffPoly_strictMono`:
  strict monotonicity of `yffPoly a b c` for valid triangle side lengths.
* `Papers.arxiv_2601_17881.existsUnique_yffParam`, `Papers.arxiv_2601_17881.yffParam`:
  existence and uniqueness of the root $u \in (0, \min(a, b, c))$.
* `Papers.arxiv_2601_17881.yffParam_cubed`, `Papers.arxiv_2601_17881.yffParam_eq_radical`:
  Equation `\label{eq:u}` and its explicit Cardano radical formula.

## Source correspondence
* `GeometricYff.tex` (`arXiv:2601.17881v2`):
  - Section 1, `\label{eq:u}` and radical formula: `yffPoly`, `yffParam`, `yffParam_cubed`,
    `yffParam_eq_radical`.

## Formalization Notes
None.
-/

@[expose] public section

open scoped Real InnerProductSpace
open EuclideanGeometry

namespace Papers.arxiv_2601_17881

section YffCubicAndParameter

/-- The Yff cubic polynomial $x^3 - (a - x)(b - x)(c - x)$. -/
def yffPoly {R : Type*} [Ring R] (a b c x : R) : R :=
  x ^ 3 - (a - x) * (b - x) * (c - x)

/-- Definitional unfolding of `yffPoly`. -/
theorem yffPoly_def {R : Type*} [Ring R] (a b c x : R) :
    yffPoly a b c x = x ^ 3 - (a - x) * (b - x) * (c - x) := rfl

/-- Expanded cubic form $2x^3 - (a+b+c)x^2 + (ab+bc+ca)x - abc$ of `yffPoly`. -/
theorem yffPoly_eq_expanded {R : Type*} [CommRing R] (a b c x : R) :
    yffPoly a b c x =
      2 * x ^ 3 - (a + b + c) * x ^ 2 + (a * b + b * c + c * a) * x - a * b * c := by
  rw [yffPoly_def]; ring

/-- For triangle side lengths $a, b, c > 0$ satisfying the strict triangle inequalities, the
discriminant quantity $k_4 = 6(ab + bc + ca) - (a + b + c)^2$ is strictly positive. -/
theorem yffRadicalK4_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    0 < 6 * (a * b + b * c + c * a) - (a + b + c) ^ 2 := by
  have h1 : 0 < b + c - a := sub_pos.mpr hbc
  have h2 : 0 < c + a - b := sub_pos.mpr hca
  have h3 : 0 < a + b - c := sub_pos.mpr hab
  have hid :
      6 * (a * b + b * c + c * a) - (a + b + c) ^ 2 =
        a * (b + c - a) + b * (c + a - b) + c * (a + b - c) +
          2 * (a * b + b * c + c * a) := by
    ring
  rw [hid]
  positivity

/-- The Yff cubic `yffPoly a b c` is strictly increasing on `ℝ` whenever $a, b, c$ are valid
triangle side lengths. -/
theorem yffPoly_strictMono {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    StrictMono (yffPoly a b c) := by
  intro x y hxy
  have hk4 := yffRadicalK4_pos ha hb hc hab hbc hca
  have hdiff :
      12 * (yffPoly a b c y - yffPoly a b c x) =
        (y - x) *
          ((3 / 2 : ℝ) * (4 * y + 2 * x - (a + b + c)) ^ 2 +
            (1 / 2 : ℝ) * (6 * x - (a + b + c)) ^ 2 +
            2 * (6 * (a * b + b * c + c * a) - (a + b + c) ^ 2)) := by
    rw [yffPoly_eq_expanded, yffPoly_eq_expanded]; ring
  have hyx : 0 < y - x := sub_pos.mpr hxy
  have hsq1 : 0 ≤ (4 * y + 2 * x - (a + b + c)) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (6 * x - (a + b + c)) ^ 2 := sq_nonneg _
  have hquad :
      0 < (3 / 2 : ℝ) * (4 * y + 2 * x - (a + b + c)) ^ 2 +
        (1 / 2 : ℝ) * (6 * x - (a + b + c)) ^ 2 +
        2 * (6 * (a * b + b * c + c * a) - (a + b + c) ^ 2) := by
    linarith
  have hprod : 0 < 12 * (yffPoly a b c y - yffPoly a b c x) := by
    rw [hdiff]; exact mul_pos hyx hquad
  linarith

/-- Existence and uniqueness of the real root $u \in (0, \min(a, b, c))$ of
$x^3 = (a - x)(b - x)(c - x)$ for a Euclidean triangle `T`. -/
theorem existsUnique_yffParam {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (T : Affine.Triangle ℝ P) :
    ∃! u : ℝ, 0 < u ∧ u < sideA T ∧ u < sideB T ∧ u < sideC T ∧
      u ^ 3 = (sideA T - u) * (sideB T - u) * (sideC T - u) := by
  set a := sideA T
  set b := sideB T
  set c := sideC T
  have ha := sideA_pos T
  have hb := sideB_pos T
  have hc := sideC_pos T
  have hmono : StrictMono (yffPoly a b c) :=
    yffPoly_strictMono ha hb hc (sideC_lt_sideA_add_sideB T)
      (sideA_lt_sideB_add_sideC T) (sideB_lt_sideC_add_sideA T)
  set m := min a (min b c)
  have hm_pos : 0 < m := lt_min ha (lt_min hb hc)
  have hm_le_a : m ≤ a := min_le_left _ _
  have hm_le_b : m ≤ b := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm_le_c : m ≤ c := le_trans (min_le_right _ _) (min_le_right _ _)
  have hf0 : yffPoly a b c 0 < 0 := by
    rw [yffPoly_def]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, zero_sub]
    exact neg_lt_zero.mpr (mul_pos (mul_pos ha hb) hc)
  have hfm : 0 < yffPoly a b c m := by
    rw [yffPoly_def]
    have hprod0 : (a - m) * (b - m) * (c - m) = 0 := by
      rcases min_cases a (min b c) with ⟨h1, _⟩ | ⟨h1, _⟩
      · simp [m, h1]
      · rcases min_cases b c with ⟨h2, _⟩ | ⟨h2, _⟩
        · simp [m, h1, h2]
        · simp [m, h1, h2]
    rw [hprod0, sub_zero]
    exact pow_pos hm_pos 3
  have hcont : ContinuousOn (yffPoly a b c) (Set.Icc 0 m) := by
    unfold yffPoly
    fun_prop
  obtain ⟨u, huIcc, hfu⟩ :=
    intermediate_value_Icc hm_pos.le hcont ⟨hf0.le, hfm.le⟩
  have hu0 : 0 < u := lt_of_le_of_ne huIcc.1 (by rintro rfl; linarith)
  have hum : u < m := lt_of_le_of_ne huIcc.2 (by rintro rfl; linarith)
  refine ⟨u, ⟨hu0, lt_of_lt_of_le hum hm_le_a, lt_of_lt_of_le hum hm_le_b,
    lt_of_lt_of_le hum hm_le_c, sub_eq_zero.mp hfu⟩, ?_⟩
  intro v ⟨_, _, _, _, hfv⟩
  exact hmono.injective ((sub_eq_zero.mpr hfv).trans hfu.symm)

section TriangleParam

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- The Yff parameter $u$ of a Euclidean triangle `T`, defined as the unique real root of
$u^3 = (a - u)(b - u)(c - u)$ in $(0, \min(a, b, c))$. -/
noncomputable def yffParam (T : Affine.Triangle ℝ P) : ℝ :=
  (existsUnique_yffParam T).choose

/-- Defining properties of `yffParam T`: $0 < u < a, b, c$ and $u^3 = (a - u)(b - u)(c - u)$. -/
theorem yffParam_spec (T : Affine.Triangle ℝ P) :
    0 < yffParam T ∧ yffParam T < sideA T ∧ yffParam T < sideB T ∧ yffParam T < sideC T ∧
      yffParam T ^ 3 =
        (sideA T - yffParam T) * (sideB T - yffParam T) * (sideC T - yffParam T) :=
  (existsUnique_yffParam T).choose_spec.1

/-- Strict positivity $0 < u$. -/
theorem yffParam_pos (T : Affine.Triangle ℝ P) : 0 < yffParam T :=
  (yffParam_spec T).1

/-- Strict bound $u < a$. -/
theorem yffParam_lt_sideA (T : Affine.Triangle ℝ P) : yffParam T < sideA T :=
  (yffParam_spec T).2.1

/-- Strict bound $u < b$. -/
theorem yffParam_lt_sideB (T : Affine.Triangle ℝ P) : yffParam T < sideB T :=
  (yffParam_spec T).2.2.1

/-- Strict bound $u < c$. -/
theorem yffParam_lt_sideC (T : Affine.Triangle ℝ P) : yffParam T < sideC T :=
  (yffParam_spec T).2.2.2.1

/-- Strict positivity of $a - u$. -/
theorem sideA_sub_yffParam_pos (T : Affine.Triangle ℝ P) : 0 < sideA T - yffParam T :=
  sub_pos.mpr (yffParam_lt_sideA T)

/-- Strict positivity of $b - u$. -/
theorem sideB_sub_yffParam_pos (T : Affine.Triangle ℝ P) : 0 < sideB T - yffParam T :=
  sub_pos.mpr (yffParam_lt_sideB T)

/-- Strict positivity of $c - u$. -/
theorem sideC_sub_yffParam_pos (T : Affine.Triangle ℝ P) : 0 < sideC T - yffParam T :=
  sub_pos.mpr (yffParam_lt_sideC T)

/-- The fundamental Yff cubic equation $u^3 = (a - u)(b - u)(c - u)$. -/
theorem yffParam_cubed (T : Affine.Triangle ℝ P) :
    yffParam T ^ 3 =
      (sideA T - yffParam T) * (sideB T - yffParam T) * (sideC T - yffParam T) :=
  (yffParam_spec T).2.2.2.2

/-- Any real root $x \in \mathbb{R}$ of $x^3 = (a - x)(b - x)(c - x)$ coincides with
`yffParam T`. -/
theorem yffParam_eq_of_cubed_eq (T : Affine.Triangle ℝ P) {x : ℝ}
    (hx : x ^ 3 = (sideA T - x) * (sideB T - x) * (sideC T - x)) :
    x = yffParam T := by
  have hmono := yffPoly_strictMono (sideA_pos T) (sideB_pos T) (sideC_pos T)
    (sideC_lt_sideA_add_sideB T) (sideA_lt_sideB_add_sideC T) (sideB_lt_sideC_add_sideA T)
  exact hmono.injective (by rw [yffPoly_def, yffPoly_def, hx, yffParam_cubed, sub_self, sub_self])

/-- Cardano radical representation of the Yff parameter $u$ in terms of the side lengths
$a, b, c$ (Section 1 of `GeometricYff.tex`). -/
theorem yffParam_eq_radical (T : Affine.Triangle ℝ P) :
    let a := sideA T
    let b := sideB T
    let c := sideC T
    let k₄ := 6 * (a * b + b * c + c * a) - (a + b + c) ^ 2
    let k₃ := 2 * (a + b + c) ^ 3 - 18 * (a * b + b * c + c * a) * (a + b + c) + 108 * a * b * c
    let k₂ := k₃ ^ 2 + 4 * k₄ ^ 3
    let k₁ := k₃ + Real.sqrt k₂
    yffParam T =
      k₁ ^ ((1 : ℝ) / 3) / (6 * (2 : ℝ) ^ ((1 : ℝ) / 3)) -
        k₄ / (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * k₁ ^ ((1 : ℝ) / 3)) +
        (1 / 6 : ℝ) * (a + b + c) := by
  intro a b c k₄ k₃ k₂ k₁
  have hk4 : 0 < k₄ :=
    yffRadicalK4_pos (sideA_pos T) (sideB_pos T) (sideC_pos T)
      (sideC_lt_sideA_add_sideB T) (sideA_lt_sideB_add_sideC T) (sideB_lt_sideC_add_sideA T)
  have hk2 : 0 < k₂ := by
    dsimp [k₂]; have : 0 ≤ k₃ ^ 2 := sq_nonneg _; positivity
  have hsqrt_gt : |k₃| < Real.sqrt k₂ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp [k₂]; linarith [pow_pos hk4 3])
  have hk1 : 0 < k₁ := by
    have hneg : -Real.sqrt k₂ < k₃ := (abs_lt.mp hsqrt_gt).1
    dsimp [k₁]; linarith
  have hk1_rpow : 0 < k₁ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hk1 _
  have h2_13 : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos zero_lt_two _
  have h2_23 : (0 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos zero_lt_two _
  have hk1_cube : (k₁ ^ ((1 : ℝ) / 3)) ^ 3 = k₁ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk1.le]; norm_num
  have h2_13_cube : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have h2_23_cube : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have h2_prod : (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) = 2 := by
    rw [← Real.rpow_add zero_lt_two]; norm_num
  have hk1_quad : k₁ ^ 2 - 4 * k₄ ^ 3 = 2 * k₃ * k₁ := by
    have hsq : Real.sqrt k₂ ^ 2 = k₂ := Real.sq_sqrt hk2.le
    have hk1' : k₁ - k₃ = Real.sqrt k₂ := by dsimp [k₁]; ring
    have h1 : (k₁ - k₃) ^ 2 = k₂ := by rw [hk1', hsq]
    dsimp [k₂] at h1
    linear_combination h1
  set A₀ := k₁ ^ ((1 : ℝ) / 3) / (6 * (2 : ℝ) ^ ((1 : ℝ) / 3))
  set B₀ := -k₄ / (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * k₁ ^ ((1 : ℝ) / 3))
  have hAB : A₀ * B₀ = -k₄ / 36 := by
    dsimp [A₀, B₀]
    calc
      k₁ ^ ((1 : ℝ) / 3) / (6 * (2 : ℝ) ^ ((1 : ℝ) / 3)) *
          (-k₄ / (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * k₁ ^ ((1 : ℝ) / 3)))
        = -k₄ / (18 * ((2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3))) := by
            field_simp [hk1_rpow.ne', h2_13.ne', h2_23.ne']; ring
      _ = -k₄ / 36 := by rw [h2_prod]; ring
  have hA3B3 : A₀ ^ 3 + B₀ ^ 3 = k₃ / 216 := by
    dsimp [A₀, B₀]
    rw [div_pow, mul_pow, hk1_cube, h2_13_cube, div_pow, mul_pow, mul_pow, h2_23_cube, hk1_cube]
    field_simp [hk1.ne']
    linear_combination 23328 * hk1_quad
  set x := A₀ + B₀ + (1 / 6 : ℝ) * (a + b + c)
  have hcubic : x ^ 3 = (a - x) * (b - x) * (c - x) := by
    have hsub : x - (1 / 6 : ℝ) * (a + b + c) = A₀ + B₀ := by dsimp [x]; ring
    have hcube : (A₀ + B₀) ^ 3 = k₃ / 216 - (k₄ / 12) * (A₀ + B₀) := by
      calc
        (A₀ + B₀) ^ 3 = A₀ ^ 3 + B₀ ^ 3 + 3 * (A₀ * B₀) * (A₀ + B₀) := by ring
        _ = k₃ / 216 - (k₄ / 12) * (A₀ + B₀) := by rw [hA3B3, hAB]; ring
    rw [← hsub] at hcube
    have hpoly :
        2 * x ^ 3 - (a + b + c) * x ^ 2 + (a * b + b * c + c * a) * x - a * b * c = 0 := by
      dsimp [k₃, k₄] at hcube
      linear_combination 2 * hcube
    linear_combination hpoly
  have hres := (yffParam_eq_of_cubed_eq T hcubic).symm
  dsimp [x, A₀, B₀] at hres
  rw [hres]
  dsimp [A₀]
  ring

end TriangleParam

end YffCubicAndParameter

end Papers.arxiv_2601_17881
