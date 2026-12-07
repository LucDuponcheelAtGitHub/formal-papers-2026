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

public import PaperLib.Geometry.Euclidean.ProjectiveConic
public import Papers.arxiv_2601_17881.YffPoints
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Special Triangle Centers $Y_m$ and $Y_c$ and Their Circumconic (Section 12)

Formalization of Section 12 (*Special Points*) of Rabinowitz and García Capitán,
*Some Geometric Properties of the Yff Points of a Triangle* (`arXiv:2601.17881v2`), proving under
standard Lean axioms:

* **$S_3$-permutation covariance**: `permuteTriangle` acts on `Affine.Triangle ℝ P`, leaving
  `yffParam` invariant (`yffParam_permute`), preserving `firstYffPoint` and `secondYffPoint`
  under even permutations and swapping them under odd permutations (`firstYffPoint_permute`,
  `secondYffPoint_permute`).
* **Yff midpoint $Y_m$**: `yffMidpoint` is the midpoint of $Y_1 Y_2$, has explicit homogeneous
  barycentric coordinates (`yffMidpoint_eq_baryPoint`), is fully $S_3$-invariant
  (`yffMidpoint_permute`), and has explicit sum-normalized first trilinear coordinate
  (`firstSumNormTrilinear_yffMidpoint`).
* **Unique circumconic and center $Y_c$**: `yffCircumconicMatrix` and its affine pullback
  `yffCircumconicMatrixAffine` via `PaperLib.Geometry.Euclidean.ProjectiveConic` pass through
  $A, B, C, Y_1, Y_2$ and are unique up to nonzero scaling whenever $Y_1 \ne Y_2$
  (`yffCircumconicMatrix_unique`, `yffCircumconicMatrixAffine_unique`). The center `yffConicCenter`
  ($Y_c$) has strictly negative homogeneous weight sum whenever $Y_1 \ne Y_2$
  (`yffConicCenter_weightSum_lt_zero`), is fully $S_3$-invariant (`yffConicCenter_permute`),
  acts as an involutive point-reflection symmetry of the conic
  (`yffConicCenter_pointReflection_mem_conic`), is the unique point-reflection center
  (`yffConicCenter_unique_of_pointReflection`), and has explicit sum-normalized first trilinear
  coordinate (`firstSumNormTrilinear_yffConicCenter`).

## Source correspondence
* `GeometricYff.tex` (`arXiv:2601.17881v2`):
  - Section 12 (*Special Points*), $Y_m$: `yffMidpoint`, `yffMidpoint_eq_baryPoint`,
    `yffMidpoint_permute`, `firstSumNormTrilinear`, `firstSumNormTrilinear_yffMidpoint`.
  - Section 12 (*Special Points*), $Y_c$: `yffCircumconicMatrix`, `yffCircumconicMatrixAffine`,
    `yffCircumconicMatrix_unique`, `yffCircumconicMatrixAffine_unique`, `yffConicCenter`,
    `yffConicCenter_weightSum_lt_zero`, `yffConicCenter_permute`,
    `yffConicCenter_pointReflection_mem_conic`, `yffConicCenter_unique_of_pointReflection`,
    `firstSumNormTrilinear_yffConicCenter`.

## Formalization Notes
None.
-/

public section

open scoped Real InnerProductSpace
open EuclideanGeometry Matrix

namespace Papers.arxiv_2601_17881

section TrianglePermutations

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Permuting the three vertices of a Euclidean triangle `T` by `σ : Equiv.Perm (Fin 3)`. -/
noncomputable def permuteTriangle (T : Affine.Triangle ℝ P)
    (σ : Equiv.Perm (Fin 3)) : Affine.Triangle ℝ P :=
  ⟨T.points ∘ σ, T.independent.comp_embedding σ.toEmbedding⟩

/-- Definitional unfolding of `permuteTriangle`. -/
theorem permuteTriangle_def (T : Affine.Triangle ℝ P) (σ : Equiv.Perm (Fin 3)) :
    permuteTriangle T σ = ⟨T.points ∘ σ, T.independent.comp_embedding σ.toEmbedding⟩ := by rfl

/-- Vertices of a permuted triangle `permuteTriangle T σ`. -/
theorem permuteTriangle_points (T : Affine.Triangle ℝ P) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    (permuteTriangle T σ).points i = T.points (σ i) := by rfl

/-- Permuting by the identity permutation leaves `T` unchanged. -/
theorem permuteTriangle_one (T : Affine.Triangle ℝ P) : permuteTriangle T 1 = T := by
  ext i; rfl

/-- Composition law for vertex permutations on triangles. -/
theorem permuteTriangle_comp (T : Affine.Triangle ℝ P) (σ τ : Equiv.Perm (Fin 3)) :
    permuteTriangle (permuteTriangle T σ) τ = permuteTriangle T (σ * τ) := by
  ext i; rfl

private def swap01Perm : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private def cyclePerm : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

private theorem cyclePerm_apply_zero : cyclePerm 0 = 1 := by decide
private theorem cyclePerm_apply_one : cyclePerm 1 = 2 := by decide
private theorem cyclePerm_apply_two : cyclePerm 2 = 0 := by decide

private theorem swap01Perm_apply_zero : swap01Perm 0 = 1 := by decide
private theorem swap01Perm_apply_one : swap01Perm 1 = 0 := by decide
private theorem swap01Perm_apply_two : swap01Perm 2 = 2 := by decide

private theorem cyclePerm_sign : Equiv.Perm.sign cyclePerm = 1 := by decide
private theorem swap01Perm_sign : Equiv.Perm.sign swap01Perm = -1 := by decide

private theorem perm3_ext {σ τ : Equiv.Perm (Fin 3)}
    (h0 : σ 0 = τ 0) (h1 : σ 1 = τ 1) (h2 : σ 2 = τ 2) : σ = τ :=
  Equiv.ext fun i ↦ by fin_cases i <;> assumption

private theorem perm_fin_three_eq (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = cyclePerm ∨ σ = cyclePerm * cyclePerm ∨
      σ = swap01Perm ∨ σ = swap01Perm * cyclePerm ∨ σ = swap01Perm * (cyclePerm * cyclePerm) := by
  have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  rcases h3 (σ 0) with h0 | h0 | h0 <;>
    rcases h3 (σ 1) with h1 | h1 | h1 <;>
    rcases h3 (σ 2) with h2 | h2 | h2 <;>
    first
    | (exfalso; exact h01 (h0.trans h1.symm))
    | (exfalso; exact h02 (h0.trans h2.symm))
    | (exfalso; exact h12 (h1.trans h2.symm))
    | (left; exact perm3_ext (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide)))
    | (right; left; exact perm3_ext
        (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide)))
    | (right; right; left; exact perm3_ext
        (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide)))
    | (right; right; right; left; exact perm3_ext
        (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide)))
    | (right; right; right; right; left; exact perm3_ext
        (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide)))
    | (right; right; right; right; right; exact perm3_ext
        (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide)))

private theorem baryPoint_cycle_left (A B C : P) {x y z : ℝ} (hxyz : x + y + z ≠ 0) :
    baryPoint B C A y z x = baryPoint A B C x y z := by
  have hyzx : y + z + x ≠ 0 := fun h0 ↦ hxyz (by linarith)
  rw [← vsub_eq_zero_iff_eq, ← vsub_sub_vsub_cancel_right _ _ C,
    baryPoint_vsub_right B C A C hyzx, baryPoint_vsub_right A B C C hxyz]
  have hinv : (y + z + x)⁻¹ = (x + y + z)⁻¹ := congrArg Inv.inv (by ring)
  simp only [vsub_self, smul_zero, add_zero, hinv]; module

private theorem baryPoint_swap01 (A B C : P) {x y z : ℝ} (hxyz : x + y + z ≠ 0) :
    baryPoint B A C y x z = baryPoint A B C x y z := by
  have hyxz : y + x + z ≠ 0 := fun h0 ↦ hxyz (by linarith)
  rw [← vsub_eq_zero_iff_eq, ← vsub_sub_vsub_cancel_right _ _ C,
    baryPoint_vsub_right B A C C hyxz, baryPoint_vsub_right A B C C hxyz]
  have hinv : (y + x + z)⁻¹ = (x + y + z)⁻¹ := congrArg Inv.inv (by ring)
  simp only [vsub_self, smul_zero, add_zero, hinv]; module

private theorem sideA_permute_cycle (T : Affine.Triangle ℝ P) :
    sideA (permuteTriangle T cyclePerm) = sideB T := by
  rw [sideA_def, permuteTriangle_points, permuteTriangle_points,
    cyclePerm_apply_one, cyclePerm_apply_two, ← sideB_def]

private theorem sideB_permute_cycle (T : Affine.Triangle ℝ P) :
    sideB (permuteTriangle T cyclePerm) = sideC T := by
  rw [sideB_def, permuteTriangle_points, permuteTriangle_points,
    cyclePerm_apply_two, cyclePerm_apply_zero, ← sideC_def]

private theorem sideC_permute_cycle (T : Affine.Triangle ℝ P) :
    sideC (permuteTriangle T cyclePerm) = sideA T := by
  rw [sideC_def, permuteTriangle_points, permuteTriangle_points,
    cyclePerm_apply_zero, cyclePerm_apply_one, ← sideA_def]

private theorem sideA_permute_swap01 (T : Affine.Triangle ℝ P) :
    sideA (permuteTriangle T swap01Perm) = sideB T := by
  rw [sideA_def, permuteTriangle_points, permuteTriangle_points,
    swap01Perm_apply_one, swap01Perm_apply_two, dist_comm, ← sideB_def]

private theorem sideB_permute_swap01 (T : Affine.Triangle ℝ P) :
    sideB (permuteTriangle T swap01Perm) = sideA T := by
  rw [sideB_def, permuteTriangle_points, permuteTriangle_points,
    swap01Perm_apply_two, swap01Perm_apply_zero, dist_comm, ← sideA_def]

private theorem sideC_permute_swap01 (T : Affine.Triangle ℝ P) :
    sideC (permuteTriangle T swap01Perm) = sideC T := by
  rw [sideC_def, permuteTriangle_points, permuteTriangle_points,
    swap01Perm_apply_zero, swap01Perm_apply_one, dist_comm, ← sideC_def]

private theorem yffParam_permute_cycle (T : Affine.Triangle ℝ P) :
    yffParam (permuteTriangle T cyclePerm) = yffParam T := by
  refine yffParam_eq_of_cubed_eq T ?_
  have h := yffParam_cubed (permuteTriangle T cyclePerm)
  rw [sideA_permute_cycle, sideB_permute_cycle, sideC_permute_cycle] at h
  linear_combination h

private theorem yffParam_permute_swap01 (T : Affine.Triangle ℝ P) :
    yffParam (permuteTriangle T swap01Perm) = yffParam T := by
  refine yffParam_eq_of_cubed_eq T ?_
  have h := yffParam_cubed (permuteTriangle T swap01Perm)
  rw [sideA_permute_swap01, sideB_permute_swap01, sideC_permute_swap01] at h
  linear_combination h

/-- The Yff parameter $u$ is invariant under all $S_3$ permutations of the triangle vertices. -/
theorem yffParam_permute (T : Affine.Triangle ℝ P) (σ : Equiv.Perm (Fin 3)) :
    yffParam (permuteTriangle T σ) = yffParam T := by
  rcases perm_fin_three_eq σ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [permuteTriangle_one]
  · exact yffParam_permute_cycle T
  · rw [← permuteTriangle_comp, yffParam_permute_cycle, yffParam_permute_cycle]
  · exact yffParam_permute_swap01 T
  · rw [← permuteTriangle_comp, yffParam_permute_cycle, yffParam_permute_swap01]
  · rw [← permuteTriangle_comp, ← permuteTriangle_comp,
      yffParam_permute_cycle, yffParam_permute_cycle, yffParam_permute_swap01]

private theorem firstYffPoint_permute_cycle (T : Affine.Triangle ℝ P) :
    firstYffPoint (permuteTriangle T cyclePerm) = firstYffPoint T := by
  rw [firstYffPoint_eq_baryPoint_rpow, firstYffPoint_eq_baryPoint_rpow,
    permuteTriangle_points, permuteTriangle_points, permuteTriangle_points,
    cyclePerm_apply_zero, cyclePerm_apply_one, cyclePerm_apply_two,
    sideA_permute_cycle, sideB_permute_cycle, sideC_permute_cycle, yffParam_permute_cycle]
  have := sideA_sub_yffParam_pos T
  have := sideB_sub_yffParam_pos T
  have := sideC_sub_yffParam_pos T
  exact baryPoint_cycle_left (T.points 0) (T.points 1) (T.points 2) (by positivity)

private theorem secondYffPoint_permute_cycle (T : Affine.Triangle ℝ P) :
    secondYffPoint (permuteTriangle T cyclePerm) = secondYffPoint T := by
  rw [secondYffPoint_eq_baryPoint_rpow, secondYffPoint_eq_baryPoint_rpow,
    permuteTriangle_points, permuteTriangle_points, permuteTriangle_points,
    cyclePerm_apply_zero, cyclePerm_apply_one, cyclePerm_apply_two,
    sideA_permute_cycle, sideB_permute_cycle, sideC_permute_cycle, yffParam_permute_cycle]
  have := sideA_sub_yffParam_pos T
  have := sideB_sub_yffParam_pos T
  have := sideC_sub_yffParam_pos T
  exact baryPoint_cycle_left (T.points 0) (T.points 1) (T.points 2) (by positivity)

private theorem firstYffPoint_permute_swap01 (T : Affine.Triangle ℝ P) :
    firstYffPoint (permuteTriangle T swap01Perm) = secondYffPoint T := by
  rw [firstYffPoint_def, secondYffPoint_def,
    permuteTriangle_points, permuteTriangle_points, permuteTriangle_points,
    swap01Perm_apply_zero, swap01Perm_apply_one, swap01Perm_apply_two,
    sideA_permute_swap01, sideB_permute_swap01, yffParam_permute_swap01]
  have := yffParam_pos T
  have := sideA_sub_yffParam_pos T
  have := sideB_sub_yffParam_pos T
  have h01 := baryPoint_swap01 (T.points 0) (T.points 1) (T.points 2)
    (x := (sideA T - yffParam T) * (sideB T - yffParam T))
    (y := yffParam T ^ 2) (z := yffParam T * (sideA T - yffParam T)) (by positivity)
  convert h01 using 2; ring

private theorem secondYffPoint_permute_swap01 (T : Affine.Triangle ℝ P) :
    secondYffPoint (permuteTriangle T swap01Perm) = firstYffPoint T := by
  rw [secondYffPoint_def, firstYffPoint_def,
    permuteTriangle_points, permuteTriangle_points, permuteTriangle_points,
    swap01Perm_apply_zero, swap01Perm_apply_one, swap01Perm_apply_two,
    sideA_permute_swap01, sideB_permute_swap01, yffParam_permute_swap01]
  have := yffParam_pos T
  have := sideA_sub_yffParam_pos T
  have := sideB_sub_yffParam_pos T
  have h01 := baryPoint_swap01 (T.points 0) (T.points 1) (T.points 2) (x := yffParam T ^ 2)
    (y := (sideA T - yffParam T) * (sideB T - yffParam T))
    (z := yffParam T * (sideB T - yffParam T)) (by positivity)
  convert h01 using 2; ring

/-- Action of vertex permutations `σ : Equiv.Perm (Fin 3)` on $Y_1$: even permutations fix
$Y_1$ and odd permutations swap $Y_1$ with $Y_2$. -/
theorem firstYffPoint_permute (T : Affine.Triangle ℝ P) (σ : Equiv.Perm (Fin 3)) :
    firstYffPoint (permuteTriangle T σ) =
      if Equiv.Perm.sign σ = 1 then firstYffPoint T else secondYffPoint T := by
  rcases perm_fin_three_eq σ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [permuteTriangle_one]
  · simp [cyclePerm_sign, firstYffPoint_permute_cycle]
  · rw [← permuteTriangle_comp, firstYffPoint_permute_cycle, firstYffPoint_permute_cycle,
      Equiv.Perm.sign_mul, cyclePerm_sign]
    simp
  · simp [swap01Perm_sign, firstYffPoint_permute_swap01]
  · rw [← permuteTriangle_comp, firstYffPoint_permute_cycle, firstYffPoint_permute_swap01,
      Equiv.Perm.sign_mul, swap01Perm_sign, cyclePerm_sign]
    simp
  · rw [← permuteTriangle_comp, ← permuteTriangle_comp,
      firstYffPoint_permute_cycle, firstYffPoint_permute_cycle, firstYffPoint_permute_swap01,
      Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, swap01Perm_sign, cyclePerm_sign]
    simp

/-- Action of vertex permutations `σ : Equiv.Perm (Fin 3)` on $Y_2$: even permutations fix
$Y_2$ and odd permutations swap $Y_2$ with $Y_1$. -/
theorem secondYffPoint_permute (T : Affine.Triangle ℝ P) (σ : Equiv.Perm (Fin 3)) :
    secondYffPoint (permuteTriangle T σ) =
      if Equiv.Perm.sign σ = 1 then secondYffPoint T else firstYffPoint T := by
  rcases perm_fin_three_eq σ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [permuteTriangle_one]
  · simp [cyclePerm_sign, secondYffPoint_permute_cycle]
  · rw [← permuteTriangle_comp, secondYffPoint_permute_cycle, secondYffPoint_permute_cycle,
      Equiv.Perm.sign_mul, cyclePerm_sign]
    simp
  · simp [swap01Perm_sign, secondYffPoint_permute_swap01]
  · rw [← permuteTriangle_comp, secondYffPoint_permute_cycle, secondYffPoint_permute_swap01,
      Equiv.Perm.sign_mul, swap01Perm_sign, cyclePerm_sign]
    simp
  · rw [← permuteTriangle_comp, ← permuteTriangle_comp,
      secondYffPoint_permute_cycle, secondYffPoint_permute_cycle, secondYffPoint_permute_swap01,
      Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, swap01Perm_sign, cyclePerm_sign]
    simp

end TrianglePermutations

section YffMidpointAndTrilinears

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Special point $Y_m$: the midpoint of $Y_1 Y_2$ (Section 12 of `GeometricYff.tex`). -/
noncomputable def yffMidpoint (T : Affine.Triangle ℝ P) : P :=
  midpoint ℝ (firstYffPoint T) (secondYffPoint T)

/-- Definitional unfolding of `yffMidpoint`. -/
theorem yffMidpoint_def (T : Affine.Triangle ℝ P) :
    yffMidpoint T = midpoint ℝ (firstYffPoint T) (secondYffPoint T) := by rfl

/-- Symmetry of `yffMidpoint`: $Y_m$ is invariant under all $S_3$ permutations of the triangle
vertices, hence is a Euclidean triangle center. -/
theorem yffMidpoint_permute (T : Affine.Triangle ℝ P) (σ : Equiv.Perm (Fin 3)) :
    yffMidpoint (permuteTriangle T σ) = yffMidpoint T := by
  rw [yffMidpoint_def, firstYffPoint_permute, secondYffPoint_permute]
  by_cases hs : Equiv.Perm.sign σ = 1
  · simp [hs, yffMidpoint_def]
  · simp [hs, yffMidpoint_def, midpoint_comm]

private theorem midpoint_baryPoint_baryPoint (A B C : P) {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hs₁ : x₁ + y₁ + z₁ ≠ 0) (hs₂ : x₂ + y₂ + z₂ ≠ 0) :
    midpoint ℝ (baryPoint A B C x₁ y₁ z₁) (baryPoint A B C x₂ y₂ z₂) =
      baryPoint A B C
        ((x₂ + y₂ + z₂) * x₁ + (x₁ + y₁ + z₁) * x₂)
        ((x₂ + y₂ + z₂) * y₁ + (x₁ + y₁ + z₁) * y₂)
        ((x₂ + y₂ + z₂) * z₁ + (x₁ + y₁ + z₁) * z₂) := by
  set s₁ := x₁ + y₁ + z₁
  set s₂ := x₂ + y₂ + z₂
  have hsum : ((s₂ * x₁ + s₁ * x₂) + (s₂ * y₁ + s₁ * y₂) + (s₂ * z₁ + s₁ * z₂)) =
      2 * s₁ * s₂ := by
    dsimp [s₁, s₂]; ring
  have hsum_ne : (s₂ * x₁ + s₁ * x₂) + (s₂ * y₁ + s₁ * y₂) + (s₂ * z₁ + s₁ * z₂) ≠ 0 := by
    rw [hsum]; exact mul_ne_zero (mul_ne_zero two_ne_zero hs₁) hs₂
  apply vsub_left_cancel (p := C)
  have hm : midpoint ℝ (baryPoint A B C x₁ y₁ z₁) (baryPoint A B C x₂ y₂ z₂) -ᵥ C =
      (1 / 2 : ℝ) • ((baryPoint A B C x₁ y₁ z₁ -ᵥ C) + (baryPoint A B C x₂ y₂ z₂ -ᵥ C)) := by
    have h1 : midpoint ℝ (baryPoint A B C x₁ y₁ z₁) (baryPoint A B C x₂ y₂ z₂) -ᵥ
        baryPoint A B C x₁ y₁ z₁ =
        (1 / 2 : ℝ) • (baryPoint A B C x₂ y₂ z₂ -ᵥ baryPoint A B C x₁ y₁ z₁) := by
      rw [midpoint_vsub_left]; norm_num
    have h1' : midpoint ℝ (baryPoint A B C x₁ y₁ z₁) (baryPoint A B C x₂ y₂ z₂) -ᵥ C -
        (baryPoint A B C x₁ y₁ z₁ -ᵥ C) =
        (1 / 2 : ℝ) • ((baryPoint A B C x₂ y₂ z₂ -ᵥ C) -
          (baryPoint A B C x₁ y₁ z₁ -ᵥ C)) := by
      simpa only [vsub_sub_vsub_cancel_right] using h1
    rw [sub_eq_iff_eq_add] at h1'
    rw [h1', smul_sub, smul_add]
    module
  rw [hm, baryPoint_vsub_right A B C C hs₁, baryPoint_vsub_right A B C C hs₂,
    baryPoint_vsub_right A B C C hsum_ne, hsum]
  simp only [vsub_self, smul_zero, add_zero]
  have hc1 : (1 / 2 : ℝ) * (s₁⁻¹ * x₁ + s₂⁻¹ * x₂) =
      (2 * s₁ * s₂)⁻¹ * (s₂ * x₁ + s₁ * x₂) := by
    field_simp [hs₁, hs₂]
  have hc2 : (1 / 2 : ℝ) * (s₁⁻¹ * y₁ + s₂⁻¹ * y₂) =
      (2 * s₁ * s₂)⁻¹ * (s₂ * y₁ + s₁ * y₂) := by
    field_simp [hs₁, hs₂]
  rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
    ← hc1, ← hc2, mul_add, mul_add, add_smul, add_smul]
  module

/-- Homogeneous barycentric coordinates of $Y_m = \mathrm{midpoint}(Y_1, Y_2)$. -/
theorem yffMidpoint_eq_baryPoint (T : Affine.Triangle ℝ P) :
    let u := yffParam T
    let a := sideA T
    let b := sideB T
    let S₁ := u ^ 2 + (a - u) * (b - u) + u * (b - u)
    let S₂ := (a - u) * (b - u) + u ^ 2 + u * (a - u)
    yffMidpoint T = baryPoint (T.points 0) (T.points 1) (T.points 2)
      (S₂ * u ^ 2 + S₁ * ((a - u) * (b - u)))
      (S₂ * ((a - u) * (b - u)) + S₁ * u ^ 2)
      (S₂ * (u * (b - u)) + S₁ * (u * (a - u))) := by
  intro u a b S₁ S₂
  rw [yffMidpoint_def, firstYffPoint_def, secondYffPoint_def]
  exact midpoint_baryPoint_baryPoint (T.points 0) (T.points 1) (T.points 2)
    (firstYffWeightSum_pos T).ne' (secondYffWeightSum_pos T).ne'

/-- Sum-normalized first trilinear coordinate $(x / a) / (x / a + y / b + z / c)$ of a point `X`
relative to triangle `T`, where $(x, y, z) = (\mathrm{orthBaryCoord}_0(X), \dots)$ are the
normalized barycentric coordinates of the orthogonal projection of `X` onto $\mathrm{aff}(T)$. -/
noncomputable def firstSumNormTrilinear (T : Affine.Triangle ℝ P) (X : P) : ℝ :=
  let h := triangle_affineIndependent T
  let x := orthBaryCoord h 0 X
  let y := orthBaryCoord h 1 X
  let z := orthBaryCoord h 2 X
  (x / sideA T) / (x / sideA T + y / sideB T + z / sideC T)

/-- Definitional unfolding of `firstSumNormTrilinear`. -/
theorem firstSumNormTrilinear_def (T : Affine.Triangle ℝ P) (X : P) :
    firstSumNormTrilinear T X =
      let h := triangle_affineIndependent T
      let x := orthBaryCoord h 0 X
      let y := orthBaryCoord h 1 X
      let z := orthBaryCoord h 2 X
      (x / sideA T) / (x / sideA T + y / sideB T + z / sideC T) := by rfl

/-- Evaluating `firstSumNormTrilinear` on a homogeneous barycentric point `baryPoint A B C x y z`.
-/
theorem firstSumNormTrilinear_baryPoint (T : Affine.Triangle ℝ P) {x y z : ℝ}
    (hxyz : x + y + z ≠ 0) :
    firstSumNormTrilinear T (baryPoint (T.points 0) (T.points 1) (T.points 2) x y z) =
      (x / sideA T) / (x / sideA T + y / sideB T + z / sideC T) := by
  have ha := (sideA_pos T).ne'
  have hb := (sideB_pos T).ne'
  have hc := (sideC_pos T).ne'
  rw [firstSumNormTrilinear_def]
  dsimp only
  rw [orthBaryCoord_baryPoint _ hxyz, orthBaryCoord_baryPoint _ hxyz,
    orthBaryCoord_baryPoint _ hxyz, baryWeights_zero, baryWeights_one, baryWeights_two]
  field_simp [hxyz, ha, hb, hc]

/-- Closed-form expression for the sum-normalized first trilinear coordinate of $Y_m$. -/
theorem firstSumNormTrilinear_yffMidpoint (T : Affine.Triangle ℝ P) :
    let u := yffParam T
    let a := sideA T
    let b := sideB T
    let c := sideC T
    let S₁ := u ^ 2 + (a - u) * (b - u) + u * (b - u)
    let S₂ := (a - u) * (b - u) + u ^ 2 + u * (a - u)
    let wx := S₂ * u ^ 2 + S₁ * ((a - u) * (b - u))
    let wy := S₂ * ((a - u) * (b - u)) + S₁ * u ^ 2
    let wz := S₂ * (u * (b - u)) + S₁ * (u * (a - u))
    firstSumNormTrilinear T (yffMidpoint T) =
      (wx / a) / (wx / a + wy / b + wz / c) := by
  intro u a b c S₁ S₂ wx wy wz
  have hu := yffParam_pos T
  have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T
  have hS1 : 0 < S₁ := firstYffWeightSum_pos T
  have hS2 : 0 < S₂ := secondYffWeightSum_pos T
  have hwx : 0 < wx := by dsimp [wx]; positivity
  have hwy : 0 < wy := by dsimp [wy]; positivity
  have hwz : 0 < wz := by dsimp [wz]; positivity
  have hsum : wx + wy + wz ≠ 0 := by positivity
  rw [yffMidpoint_eq_baryPoint]
  exact firstSumNormTrilinear_baryPoint T hsum

end YffMidpointAndTrilinears

section YffCircumconicAndCenter

/-- Symmetric $3 \times 3$ matrix representing the circumconic $p y z + q z x + r x y = 0$ in
homogeneous coordinates. -/
def yffCircumconicMatrix {R : Type*} [Ring R] (p q r : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![0, r, q], ![r, 0, p], ![q, p, 0]]

/-- Definitional unfolding of `yffCircumconicMatrix`. -/
theorem yffCircumconicMatrix_def {R : Type*} [Ring R] (p q r : R) :
    yffCircumconicMatrix p q r = Matrix.of ![![0, r, q], ![r, 0, p], ![q, p, 0]] := by rfl

/-- `yffCircumconicMatrix p q r` is symmetric. -/
theorem yffCircumconicMatrix_isSymm {R : Type*} [Ring R] (p q r : R) :
    (yffCircumconicMatrix p q r).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Determinant $\det(\mathrm{yffCircumconicMatrix}(p, q, r)) = 2 p q r$. -/
theorem yffCircumconicMatrix_det {R : Type*} [CommRing R] (p q r : R) :
    (yffCircumconicMatrix p q r).det = 2 * p * q * r := by
  rw [yffCircumconicMatrix_def, det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]
  ring

/-- Quadratic incidence condition for `yffCircumconicMatrix p q r`. -/
theorem isOnConic_yffCircumconicMatrix_iff {K : Type*} [CommRing K] (p q r : K)
    (v : Fin 3 → K) :
    IsOnConic (yffCircumconicMatrix p q r) v ↔
      2 * (p * v 1 * v 2 + q * v 2 * v 0 + r * v 0 * v 1) = 0 := by
  rw [isOnConic_iff, yffCircumconicMatrix_def]
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]
  constructor <;> intro h <;> linear_combination h

/-- Quadratic incidence condition for `yffCircumconicMatrix p q r` over $\mathbb{R}$. -/
theorem isOnConic_yffCircumconicMatrix_real_iff (p q r : ℝ) (v : Fin 3 → ℝ) :
    IsOnConic (yffCircumconicMatrix p q r) v ↔
      p * v 1 * v 2 + q * v 2 * v 0 + r * v 0 * v 1 = 0 := by
  rw [isOnConic_yffCircumconicMatrix_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by rw [h, mul_zero]⟩

section GeneralBarycentricConic

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- All five homogeneous barycentric triples for $A, B, C, Y_1, Y_2$ lie on the circumconic
`yffCircumconicMatrix` associated with `yffLineTriple T`. -/
theorem vertices_yff_isOnConic_yffCircumconicMatrix (T : Affine.Triangle ℝ P) :
    let (p, q, r) := yffLineTriple T
    let u := yffParam T
    let a := sideA T
    let b := sideB T
    IsOnConic (yffCircumconicMatrix p q r) ![1, 0, 0] ∧
      IsOnConic (yffCircumconicMatrix p q r) ![0, 1, 0] ∧
      IsOnConic (yffCircumconicMatrix p q r) ![0, 0, 1] ∧
      IsOnConic (yffCircumconicMatrix p q r) ![u ^ 2, (a - u) * (b - u), u * (b - u)] ∧
      IsOnConic (yffCircumconicMatrix p q r) ![(a - u) * (b - u), u ^ 2, u * (a - u)] := by
  dsimp only
  set u := yffParam T
  set a := sideA T
  set b := sideB T
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [isOnConic_yffCircumconicMatrix_real_iff, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  · ring
  · ring
  · ring
  · have h2 := secondYffPoint_on_yffLineTriple T
    linear_combination u * (b - u) * h2
  · have h1 := firstYffPoint_on_yffLineTriple T
    linear_combination u * (a - u) * h1

private theorem cross_proportional_of_orthog_pair {u₁ u₂ u₃ v₁ v₂ v₃ x y z : ℝ}
    (hu : u₁ * x + u₂ * y + u₃ * z = 0) (hv : v₁ * x + v₂ * y + v₃ * z = 0) :
    let c := baryCross (u₁, u₂, u₃) (v₁, v₂, v₃)
    c.1 * y = c.2.1 * x ∧ c.2.1 * z = c.2.2 * y ∧ c.2.2 * x = c.1 * z := by
  dsimp only
  rw [baryCross_fst, baryCross_snd_fst, baryCross_snd_snd]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination v₃ * hu - u₃ * hv
  · linear_combination v₁ * hu - u₁ * hv
  · linear_combination v₂ * hu - u₂ * hv

private theorem proportional_of_cross_eq {c₁ c₂ c₃ p q r p' q' r' : ℝ}
    (hc : (c₁, c₂, c₃) ≠ (0, 0, 0)) (hpqr : (p, q, r) ≠ (0, 0, 0))
    (hp : c₁ * q = c₂ * p ∧ c₂ * r = c₃ * q ∧ c₃ * p = c₁ * r)
    (hp' : c₁ * q' = c₂ * p' ∧ c₂ * r' = c₃ * q' ∧ c₃ * p' = c₁ * r') :
    ∃ k : ℝ, k * p = p' ∧ k * q = q' ∧ k * r = r' := by
  by_cases hc1 : c₁ ≠ 0
  · have hp0 : p ≠ 0 := fun h0 ↦ hpqr <| by
      have hq0 : q = 0 := (mul_eq_zero.mp (by simpa [h0] using hp.1)).resolve_left hc1
      have hr0 : r = 0 := (mul_eq_zero.mp (by simpa [h0] using hp.2.2.symm)).resolve_left hc1
      simp [h0, hq0, hr0]
    refine ⟨p' / p, div_mul_cancel₀ p' hp0, ?_, ?_⟩
    · apply mul_left_cancel₀ hc1
      calc
        c₁ * (p' / p * q) = (p' / p) * (c₁ * q) := by ring
        _ = (p' / p) * (c₂ * p) := by rw [hp.1]
        _ = c₂ * p' := by field_simp [hp0]
        _ = c₁ * q' := hp'.1.symm
    · apply mul_left_cancel₀ hc1
      calc
        c₁ * (p' / p * r) = (p' / p) * (c₁ * r) := by ring
        _ = (p' / p) * (c₃ * p) := by rw [hp.2.2]
        _ = c₃ * p' := by field_simp [hp0]
        _ = c₁ * r' := hp'.2.2
  · push Not at hc1
    by_cases hc2 : c₂ ≠ 0
    · have hq0 : q ≠ 0 := fun h0 ↦ hpqr <| by
        have hp0 : p = 0 := (mul_eq_zero.mp (by simpa [h0] using hp.1.symm)).resolve_left hc2
        have hr0 : r = 0 := (mul_eq_zero.mp (by simpa [h0] using hp.2.1)).resolve_left hc2
        simp [hp0, h0, hr0]
      refine ⟨q' / q, ?_, div_mul_cancel₀ q' hq0, ?_⟩
      · apply mul_left_cancel₀ hc2
        calc
          c₂ * (q' / q * p) = (q' / q) * (c₂ * p) := by ring
          _ = (q' / q) * (c₁ * q) := by rw [hp.1]
          _ = c₁ * q' := by field_simp [hq0]
          _ = c₂ * p' := hp'.1
      · apply mul_left_cancel₀ hc2
        calc
          c₂ * (q' / q * r) = (q' / q) * (c₂ * r) := by ring
          _ = (q' / q) * (c₃ * q) := by rw [hp.2.1]
          _ = c₃ * q' := by field_simp [hq0]
          _ = c₂ * r' := hp'.2.1.symm
    · push Not at hc2
      have hc3 : c₃ ≠ 0 := fun h0 ↦ hc (by simp [hc1, hc2, h0])
      have hr0 : r ≠ 0 := fun h0 ↦ hpqr <| by
        have hq0 : q = 0 := (mul_eq_zero.mp (by simpa [h0] using hp.2.1.symm)).resolve_left hc3
        have hp0 : p = 0 := (mul_eq_zero.mp (by simpa [h0] using hp.2.2)).resolve_left hc3
        simp [hp0, hq0, h0]
      refine ⟨r' / r, ?_, ?_, div_mul_cancel₀ r' hr0⟩
      · apply mul_left_cancel₀ hc3
        calc
          c₃ * (r' / r * p) = (r' / r) * (c₃ * p) := by ring
          _ = (r' / r) * (c₁ * r) := by rw [hp.2.2]
          _ = c₁ * r' := by field_simp [hr0]
          _ = c₃ * p' := hp'.2.2.symm
      · apply mul_left_cancel₀ hc3
        calc
          c₃ * (r' / r * q) = (r' / r) * (c₃ * q) := by ring
          _ = (r' / r) * (c₂ * r) := by rw [hp.2.1]
          _ = c₂ * r' := by field_simp [hr0]
          _ = c₃ * q' := hp'.2.1

private theorem yff_baryCross_ne_zero (T : Affine.Triangle ℝ P)
    (hY : firstYffPoint T ≠ secondYffPoint T) :
    let u := yffParam T
    let a := sideA T
    let b := sideB T
    baryCross (u ^ 2, (a - u) * (b - u), u * (b - u))
      ((a - u) * (b - u), u ^ 2, u * (a - u)) ≠ (0, 0, 0) := by
  intro u a b h0
  apply hY
  have hind := triangle_affineIndependent T
  have hs1 := (firstYffWeightSum_pos T).ne'
  have hs2 := (secondYffWeightSum_pos T).ne'
  have hu := yffParam_pos T
  have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T
  have hc2 := congrArg (fun x ↦ x.2.1) h0
  have hc3 := congrArg (fun x ↦ x.2.2) h0
  rw [baryCross_snd_fst] at hc2
  rw [baryCross_snd_snd] at hc3
  dsimp only [u, a, b] at hc2 hc3
  have h1 : yffParam T ^ 2 = (sideA T - yffParam T) * (sideB T - yffParam T) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp (by linear_combination hc3)
  rw [h1] at hc2
  have h2 : yffParam T * (sideB T - yffParam T) = yffParam T * (sideA T - yffParam T) := by
    have hmul : (sideA T - yffParam T) * (sideB T - yffParam T) *
        (yffParam T * (sideB T - yffParam T) - yffParam T * (sideA T - yffParam T)) = 0 := by
      linear_combination hc2
    have hsub := (mul_eq_zero.mp hmul).resolve_left (mul_pos hau hbu).ne'
    linarith
  rw [firstYffPoint_def, secondYffPoint_def, baryPoint_eq_baryPoint_iff hind hs1 hs2]
  exact ⟨1, one_ne_zero, by linarith, by linarith, by linarith⟩

/-- Projective uniqueness of the barycentric circumconic matrix through $A, B, C, Y_1, Y_2$ when
$Y_1 \ne Y_2$. -/
theorem yffCircumconicMatrix_unique (T : Affine.Triangle ℝ P)
    (hY : firstYffPoint T ≠ secondYffPoint T) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hMsym : M.IsSymm)
    (hA : IsOnConic M ![1, 0, 0]) (hB : IsOnConic M ![0, 1, 0]) (hC : IsOnConic M ![0, 0, 1])
    (hY1 : IsOnConic M ![yffParam T ^ 2, (sideA T - yffParam T) * (sideB T - yffParam T),
      yffParam T * (sideB T - yffParam T)])
    (hY2 : IsOnConic M ![(sideA T - yffParam T) * (sideB T - yffParam T), yffParam T ^ 2,
      yffParam T * (sideA T - yffParam T)]) :
    ∃ k : ℝ, M = k • yffCircumconicMatrix (yffLineTriple T).1 (yffLineTriple T).2.1
      (yffLineTriple T).2.2 := by
  have hs : ∀ i j, M j i = M i j := fun i j ↦ congrFun (congrFun hMsym i) j
  have hM00 : M 0 0 = 0 := by
    simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using hA
  have hM11 : M 1 1 = 0 := by
    simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using hB
  have hM22 : M 2 2 = 0 := by
    simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using hC
  set p' := M 1 2
  set q' := M 0 2
  set r' := M 0 1
  have hMeq : M = yffCircumconicMatrix p' q' r' := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [yffCircumconicMatrix_def, hM00, hM11, hM22, p', q', r', hs 0 1, hs 0 2, hs 1 2]
  rw [hMeq, isOnConic_yffCircumconicMatrix_real_iff] at hY1 hY2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hY1 hY2
  have hu := (yffParam_pos T).ne'
  have hau := (sideA_sub_yffParam_pos T).ne'
  have hbu := (sideB_sub_yffParam_pos T).ne'
  have hK0 : yffParam T * (sideB T - yffParam T) ≠ 0 := mul_ne_zero hu hbu
  have hK1 : yffParam T * (sideA T - yffParam T) ≠ 0 := mul_ne_zero hu hau
  have horth2 : p' * ((sideA T - yffParam T) * (sideB T - yffParam T)) +
      q' * yffParam T ^ 2 + r' * (yffParam T * (sideA T - yffParam T)) = 0 :=
    mul_left_cancel₀ hK0 (by linear_combination hY1)
  have horth1 : p' * yffParam T ^ 2 +
      q' * ((sideA T - yffParam T) * (sideB T - yffParam T)) +
      r' * (yffParam T * (sideB T - yffParam T)) = 0 :=
    mul_left_cancel₀ hK1 (by linear_combination hY2)
  set w₁ := (yffParam T ^ 2, (sideA T - yffParam T) * (sideB T - yffParam T),
    yffParam T * (sideB T - yffParam T))
  set w₂ := ((sideA T - yffParam T) * (sideB T - yffParam T), yffParam T ^ 2,
    yffParam T * (sideA T - yffParam T))
  set p := (yffLineTriple T).1
  set q := (yffLineTriple T).2.1
  set r := (yffLineTriple T).2.2
  have hpqr_ne : (p, q, r) ≠ (0, 0, 0) := yffLineTriple_ne_zero T hY
  have hc_ne := yff_baryCross_ne_zero T hY
  set c := baryCross w₁ w₂
  have hc_ne' : (c.1, c.2.1, c.2.2) ≠ (0, 0, 0) := fun h0 ↦ hc_ne <| by
    ext
    · exact congrArg Prod.fst h0
    · exact congrArg (fun x ↦ x.2.1) h0
    · exact congrArg (fun x ↦ x.2.2) h0
  have h_p := cross_proportional_of_orthog_pair
    (by linear_combination firstYffPoint_on_yffLineTriple T :
      w₁.1 * p + w₁.2.1 * q + w₁.2.2 * r = 0)
    (by linear_combination secondYffPoint_on_yffLineTriple T :
      w₂.1 * p + w₂.2.1 * q + w₂.2.2 * r = 0)
  have h_p' := cross_proportional_of_orthog_pair
    (by linear_combination horth1 : w₁.1 * p' + w₁.2.1 * q' + w₁.2.2 * r' = 0)
    (by linear_combination horth2 : w₂.1 * p' + w₂.2.1 * q' + w₂.2.2 * r' = 0)
  obtain ⟨k, hk1, hk2, hk3⟩ := proportional_of_cross_eq hc_ne' hpqr_ne h_p h_p'
  refine ⟨k, ?_⟩
  rw [hMeq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [yffCircumconicMatrix_def, hk1, hk2, hk3]

/-- Special point $Y_c$: center of the unique circumconic passing through $A, B, C, Y_1, Y_2$
(Section 12 of `GeometricYff.tex`), with homogeneous barycentric coordinates
$(p(-p + q + r) : q(p - q + r) : r(p + q - r))$ for $(p, q, r) = \mathrm{yffLineTriple}(T)$. -/
noncomputable def yffConicCenter (T : Affine.Triangle ℝ P) : P :=
  let (p, q, r) := yffLineTriple T
  baryPoint (T.points 0) (T.points 1) (T.points 2)
    (p * (-p + q + r)) (q * (p - q + r)) (r * (p + q - r))

/-- Definitional unfolding of `yffConicCenter`. -/
theorem yffConicCenter_def (T : Affine.Triangle ℝ P) :
    yffConicCenter T =
      let (p, q, r) := yffLineTriple T
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        (p * (-p + q + r)) (q * (p - q + r)) (r * (p + q - r)) := by rfl

/-- Whenever $Y_1 \ne Y_2$, the homogeneous barycentric weight sum of $Y_c$ is strictly negative
(and hence nonzero). -/
theorem yffConicCenter_weightSum_lt_zero (T : Affine.Triangle ℝ P)
    (hY : firstYffPoint T ≠ secondYffPoint T) :
    let (p, q, r) := yffLineTriple T
    p * (-p + q + r) + q * (p - q + r) + r * (p + q - r) < 0 := by
  dsimp only
  set p := (yffLineTriple T).1
  set q := (yffLineTriple T).2.1
  set r := (yffLineTriple T).2.2
  have hpqr_ne : (p, q, r) ≠ (0, 0, 0) := yffLineTriple_ne_zero T hY
  have hu := yffParam_pos T
  have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T
  have hw1 : 0 < yffParam T ^ 2 := by positivity
  have hw2 : 0 < (sideA T - yffParam T) * (sideB T - yffParam T) := by positivity
  have hw3 : 0 < yffParam T * (sideB T - yffParam T) := by positivity
  have hline := firstYffPoint_on_yffLineTriple T
  set w₁ := yffParam T ^ 2
  set w₂ := (sideA T - yffParam T) * (sideB T - yffParam T)
  set w₃ := yffParam T * (sideB T - yffParam T)
  suffices hpos : 0 < (p ^ 2 + q ^ 2 + r ^ 2) - 2 * (p * q + q * r + r * p) by linarith
  rcases le_or_gt 0 p with hp | hp <;>
    rcases le_or_gt 0 q with hq | hq <;>
    rcases le_or_gt 0 r with hr | hr
  · exfalso; apply hpqr_ne
    have hp0 : p = 0 := by nlinarith
    have hq0 : q = 0 := by nlinarith
    have hr0 : r = 0 := by nlinarith
    ext <;> simp [p, q, r, hp0, hq0, hr0]
  · have hid : p ^ 2 + q ^ 2 + r ^ 2 - 2 * (p * q + q * r + r * p) =
        (p - q) ^ 2 + r ^ 2 - 2 * r * (p + q) := by ring
    rw [hid]
    nlinarith [sq_nonneg (p - q), sq_pos_of_neg hr]
  · have hid : p ^ 2 + q ^ 2 + r ^ 2 - 2 * (p * q + q * r + r * p) =
        (p - r) ^ 2 + q ^ 2 - 2 * q * (p + r) := by ring
    rw [hid]
    nlinarith [sq_nonneg (p - r), sq_pos_of_neg hq]
  · have hp' : 0 < p := by nlinarith
    have hid : p ^ 2 + q ^ 2 + r ^ 2 - 2 * (p * q + q * r + r * p) =
        (q - r) ^ 2 + p ^ 2 - 2 * p * (q + r) := by ring
    rw [hid]
    nlinarith [sq_nonneg (q - r), sq_pos_of_pos hp']
  · have hid : p ^ 2 + q ^ 2 + r ^ 2 - 2 * (p * q + q * r + r * p) =
        (q - r) ^ 2 + p ^ 2 - 2 * p * (q + r) := by ring
    rw [hid]
    nlinarith [sq_nonneg (q - r), sq_pos_of_neg hp]
  · have hq' : 0 < q := by nlinarith
    have hid : p ^ 2 + q ^ 2 + r ^ 2 - 2 * (p * q + q * r + r * p) =
        (p - r) ^ 2 + q ^ 2 - 2 * q * (p + r) := by ring
    rw [hid]
    nlinarith [sq_nonneg (p - r), sq_pos_of_pos hq']
  · have hr' : 0 < r := by nlinarith
    have hid : p ^ 2 + q ^ 2 + r ^ 2 - 2 * (p * q + q * r + r * p) =
        (p - q) ^ 2 + r ^ 2 - 2 * r * (p + q) := by ring
    rw [hid]
    nlinarith [sq_nonneg (p - q), sq_pos_of_pos hr']
  · exfalso; nlinarith

private theorem yffLineTriple_permute_cycle (T : Affine.Triangle ℝ P) :
    yffLineTriple (permuteTriangle T cyclePerm) =
      ((yffLineTriple T).2.1, (yffLineTriple T).2.2, (yffLineTriple T).1) := by
  rw [yffLineTriple_def, yffLineTriple_def, sideA_permute_cycle, sideB_permute_cycle,
    sideC_permute_cycle, yffParam_permute_cycle]

private theorem yffLineTriple_permute_swap01 (T : Affine.Triangle ℝ P) :
    yffLineTriple (permuteTriangle T swap01Perm) =
      ((yffLineTriple T).2.1, (yffLineTriple T).1, (yffLineTriple T).2.2) := by
  rw [yffLineTriple_def, yffLineTriple_def, sideA_permute_swap01, sideB_permute_swap01,
    sideC_permute_swap01, yffParam_permute_swap01]
  ext <;> dsimp only <;> ring

private theorem yffConicCenter_permute_cycle (T : Affine.Triangle ℝ P)
    (hY : firstYffPoint T ≠ secondYffPoint T) :
    yffConicCenter (permuteTriangle T cyclePerm) = yffConicCenter T := by
  set p := (yffLineTriple T).1
  set q := (yffLineTriple T).2.1
  set r := (yffLineTriple T).2.2
  have hne : p * (-p + q + r) + q * (p - q + r) + r * (p + q - r) ≠ 0 :=
    (yffConicCenter_weightSum_lt_zero T hY).ne
  rw [yffConicCenter_def, yffConicCenter_def, yffLineTriple_permute_cycle,
    permuteTriangle_points, permuteTriangle_points, permuteTriangle_points,
    cyclePerm_apply_zero, cyclePerm_apply_one, cyclePerm_apply_two]
  dsimp only
  rw [← baryPoint_cycle_left (T.points 0) (T.points 1) (T.points 2) hne]
  congr 1 <;> ring

private theorem yffConicCenter_permute_swap01 (T : Affine.Triangle ℝ P)
    (hY : firstYffPoint T ≠ secondYffPoint T) :
    yffConicCenter (permuteTriangle T swap01Perm) = yffConicCenter T := by
  set p := (yffLineTriple T).1
  set q := (yffLineTriple T).2.1
  set r := (yffLineTriple T).2.2
  have hne : p * (-p + q + r) + q * (p - q + r) + r * (p + q - r) ≠ 0 :=
    (yffConicCenter_weightSum_lt_zero T hY).ne
  rw [yffConicCenter_def, yffConicCenter_def, yffLineTriple_permute_swap01,
    permuteTriangle_points, permuteTriangle_points, permuteTriangle_points,
    swap01Perm_apply_zero, swap01Perm_apply_one, swap01Perm_apply_two]
  dsimp only
  rw [← baryPoint_swap01 (T.points 0) (T.points 1) (T.points 2) hne]
  congr 1 <;> ring

private theorem firstYffPoint_ne_secondYffPoint_permute (T : Affine.Triangle ℝ P)
    (hY : firstYffPoint T ≠ secondYffPoint T) (σ : Equiv.Perm (Fin 3)) :
    firstYffPoint (permuteTriangle T σ) ≠ secondYffPoint (permuteTriangle T σ) := by
  rw [firstYffPoint_permute, secondYffPoint_permute]
  by_cases hs : Equiv.Perm.sign σ = 1
  · simp [hs, hY]
  · simp [hs, hY.symm]

/-- Symmetry of `yffConicCenter`: for every non-equilateral triangle ($Y_1 \ne Y_2$), $Y_c$ is
invariant under all $S_3$ permutations of the triangle vertices, hence is a Euclidean triangle
center. -/
theorem yffConicCenter_permute (T : Affine.Triangle ℝ P)
    (hY : firstYffPoint T ≠ secondYffPoint T) (σ : Equiv.Perm (Fin 3)) :
    yffConicCenter (permuteTriangle T σ) = yffConicCenter T := by
  have hYc := firstYffPoint_ne_secondYffPoint_permute T hY cyclePerm
  rcases perm_fin_three_eq σ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [permuteTriangle_one]
  · exact yffConicCenter_permute_cycle T hY
  · rw [← permuteTriangle_comp, yffConicCenter_permute_cycle _ hYc,
      yffConicCenter_permute_cycle _ hY]
  · exact yffConicCenter_permute_swap01 T hY
  · rw [← permuteTriangle_comp, yffConicCenter_permute_cycle _
      (firstYffPoint_ne_secondYffPoint_permute T hY swap01Perm),
      yffConicCenter_permute_swap01 T hY]
  · rw [← permuteTriangle_comp, ← permuteTriangle_comp,
      yffConicCenter_permute_cycle _
        (firstYffPoint_ne_secondYffPoint_permute _
          (firstYffPoint_ne_secondYffPoint_permute T hY swap01Perm) cyclePerm),
      yffConicCenter_permute_cycle _
        (firstYffPoint_ne_secondYffPoint_permute T hY swap01Perm),
      yffConicCenter_permute_swap01 T hY]

/-- Closed-form expression for the sum-normalized first trilinear coordinate of $Y_c$. -/
theorem firstSumNormTrilinear_yffConicCenter (T : Affine.Triangle ℝ P)
    (hY : firstYffPoint T ≠ secondYffPoint T) :
    let (p, q, r) := yffLineTriple T
    firstSumNormTrilinear T (yffConicCenter T) =
      ((p * (-p + q + r)) / sideA T) /
        ((p * (-p + q + r)) / sideA T + (q * (p - q + r)) / sideB T +
          (r * (p + q - r)) / sideC T) := by
  have hsum := (yffConicCenter_weightSum_lt_zero T hY).ne
  rw [yffConicCenter_def]
  exact firstSumNormTrilinear_baryPoint T hsum

end GeneralBarycentricConic

section PlanarCircumconic

/-- Matrix whose columns are `affineToProj (T.points i)` for a planar triangle `T` in
$\mathbb{R}^2$. -/
noncomputable def triangleAffineToProjMatrix
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Matrix.of ![affineToProj (T.points 0), affineToProj (T.points 1),
    affineToProj (T.points 2)])ᵀ

/-- Definitional unfolding of `triangleAffineToProjMatrix`. -/
theorem triangleAffineToProjMatrix_def
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triangleAffineToProjMatrix T =
      (Matrix.of ![affineToProj (T.points 0), affineToProj (T.points 1),
        affineToProj (T.points 2)])ᵀ := by rfl

/-- The projective vertex matrix `triangleAffineToProjMatrix T` of any non-degenerate triangle
in $\mathbb{R}^2$ has nonzero determinant. -/
theorem triangleAffineToProjMatrix_det_ne_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (triangleAffineToProjMatrix T).det ≠ 0 := by
  rw [triangleAffineToProjMatrix_def, Matrix.det_transpose]
  intro hdet
  have hcol := (affineToProj_det_eq_zero_iff_collinear
    (T.points 0) (T.points 1) (T.points 2)).mp (by exact hdet)
  rw [collinear_iff_of_mem (Set.mem_insert (T.points 0) {T.points 1, T.points 2})] at hcol
  rcases hcol with ⟨v, hv⟩
  obtain ⟨t₁, ht₁⟩ := hv (T.points 1)
    (Set.mem_insert_of_mem _ (Set.mem_insert (T.points 1) {T.points 2}))
  obtain ⟨t₂, ht₂⟩ := hv (T.points 2)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hv₁ : T.points 1 -ᵥ T.points 0 = t₁ • v := by rw [ht₁, vadd_vsub]
  have hv₂ : T.points 2 -ᵥ T.points 0 = t₂ • v := by rw [ht₂, vadd_vsub]
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ T.points 0).mp T.independent
  rw [Fintype.linearIndependent_iff] at hli
  have huniv :
      (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    decide
  let g : {x : Fin 3 // x ≠ 0} → ℝ := fun x ↦ match x.1 with | 1 => t₂ | _ => -t₁
  have hg : ∑ x : {x : Fin 3 // x ≠ 0}, g x • (T.points x.1 -ᵥ T.points 0) = 0 := by
    rw [huniv, Finset.sum_pair (by decide)]
    change t₂ • (T.points 1 -ᵥ T.points 0) + (-t₁) • (T.points 2 -ᵥ T.points 0) = 0
    rw [hv₁, hv₂, smul_smul, smul_smul, ← add_smul, mul_comm t₂ t₁, neg_mul, add_neg_cancel,
      zero_smul]
  have hg0 := hli g hg ⟨2, by decide⟩
  have ht10 : t₁ = 0 := by
    change -t₁ = 0 at hg0
    linarith
  have h10 : T.points 1 = T.points 0 := by rw [ht₁, ht10, zero_smul, zero_vadd]
  exact T.independent.injective.ne (by decide : (1 : Fin 3) ≠ 0) h10

private theorem triangleAffineToProjMatrix_mulVec
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {x y z : ℝ} (hxyz : x + y + z = 1) :
    (triangleAffineToProjMatrix T).mulVec ![x, y, z] =
      affineToProj (baryPoint (T.points 0) (T.points 1) (T.points 2) x y z) := by
  have hbv : baryPoint (T.points 0) (T.points 1) (T.points 2) x y z -ᵥ T.points 2 =
      x • (T.points 0 -ᵥ T.points 2) + y • (T.points 1 -ᵥ T.points 2) := by
    rw [baryPoint_vsub_right _ _ _ _ (by linarith), hxyz, inv_one, one_mul, one_mul, one_mul,
      vsub_self, smul_zero, add_zero]
  have hcoord : ∀ j : Fin 2,
      baryPoint (T.points 0) (T.points 1) (T.points 2) x y z j =
        x * T.points 0 j + y * T.points 1 j + z * T.points 2 j := fun j ↦ by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u j) hbv
    simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
    have h1 : x * ((T.points 0).ofLp j - (T.points 2).ofLp j) +
        y * ((T.points 1).ofLp j - (T.points 2).ofLp j) + (T.points 2).ofLp j =
        x * (T.points 0).ofLp j + y * (T.points 1).ofLp j + z * (T.points 2).ofLp j := by
      linear_combination -(T.points 2).ofLp j * hxyz
    linarith [h0, h1]
  ext i
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · change (triangleAffineToProjMatrix T *ᵥ ![x, y, z]) 0 =
      affineToProj (baryPoint (T.points 0) (T.points 1) (T.points 2) x y z) 0
    simp [triangleAffineToProjMatrix_def, mulVec, dotProduct, Fin.sum_univ_three, hcoord 0]
    ring
  · change (triangleAffineToProjMatrix T *ᵥ ![x, y, z]) 1 =
      affineToProj (baryPoint (T.points 0) (T.points 1) (T.points 2) x y z) 1
    simp [triangleAffineToProjMatrix_def, mulVec, dotProduct, Fin.sum_univ_three, hcoord 1]
    ring
  · change (triangleAffineToProjMatrix T *ᵥ ![x, y, z]) 2 =
      affineToProj (baryPoint (T.points 0) (T.points 1) (T.points 2) x y z) 2
    simp [triangleAffineToProjMatrix_def, mulVec, dotProduct, Fin.sum_univ_three, hxyz]
  · exfalso; omega

/-- Symmetric $3 \times 3$ matrix in `affineToProj` coordinates for the unique circumconic
passing through $A, B, C, Y_1, Y_2$ in $\mathbb{R}^2$. -/
noncomputable def yffCircumconicMatrixAffine
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Matrix (Fin 3) (Fin 3) ℝ :=
  let S := triangleAffineToProjMatrix T
  let (p, q, r) := yffLineTriple T
  (S⁻¹)ᵀ * yffCircumconicMatrix p q r * S⁻¹

/-- Definitional unfolding of `yffCircumconicMatrixAffine`. -/
theorem yffCircumconicMatrixAffine_def
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    yffCircumconicMatrixAffine T =
      let S := triangleAffineToProjMatrix T
      let (p, q, r) := yffLineTriple T
      (S⁻¹)ᵀ * yffCircumconicMatrix p q r * S⁻¹ := by rfl

/-- `yffCircumconicMatrixAffine T` is symmetric. -/
theorem yffCircumconicMatrixAffine_isSymm
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (yffCircumconicMatrixAffine T).IsSymm := by
  rw [yffCircumconicMatrixAffine_def]
  dsimp only
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
    (yffCircumconicMatrix_isSymm _ _ _).eq]
  simp only [Matrix.mul_assoc]

/-- Determinant of `yffCircumconicMatrixAffine T`. -/
theorem yffCircumconicMatrixAffine_det
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (yffCircumconicMatrixAffine T).det =
      ((triangleAffineToProjMatrix T).det)⁻¹ ^ 2 *
        (2 * (yffLineTriple T).1 * (yffLineTriple T).2.1 * (yffLineTriple T).2.2) := by
  rw [yffCircumconicMatrixAffine_def]
  dsimp only
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv', yffCircumconicMatrix_det]
  ring

/-- Bridge between affine `IsOnConic (yffCircumconicMatrixAffine T)` and barycentric
`IsOnConic (yffCircumconicMatrix p q r)`. -/
theorem isOnConic_yffCircumconicMatrixAffine_baryPoint
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {x y z : ℝ} (hxyz : x + y + z ≠ 0) :
    IsOnConic (yffCircumconicMatrixAffine T)
        (affineToProj (baryPoint (T.points 0) (T.points 1) (T.points 2) x y z)) ↔
      IsOnConic (yffCircumconicMatrix (yffLineTriple T).1 (yffLineTriple T).2.1
        (yffLineTriple T).2.2) ![x, y, z] := by
  set S := triangleAffineToProjMatrix T
  set M₀ := yffCircumconicMatrix (yffLineTriple T).1 (yffLineTriple T).2.1
    (yffLineTriple T).2.2
  have hSdet := triangleAffineToProjMatrix_det_ne_zero T
  have hinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hSdet)
  have hnorm : (x + y + z)⁻¹ * x + (x + y + z)⁻¹ * y + (x + y + z)⁻¹ * z = 1 := by
    field_simp [hxyz]
  have hbpt : baryPoint (T.points 0) (T.points 1) (T.points 2) x y z =
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        ((x + y + z)⁻¹ * x) ((x + y + z)⁻¹ * y) ((x + y + z)⁻¹ * z) :=
    (baryPoint_smul _ _ _ (inv_ne_zero hxyz) x y z).symm
  rw [hbpt, ← triangleAffineToProjMatrix_mulVec T hnorm, yffCircumconicMatrixAffine_def]
  dsimp only
  rw [isOnConic_mulVec]
  have hconj : Sᵀ * ((S⁻¹)ᵀ * M₀ * S⁻¹) * S = M₀ := by
    rw [← Matrix.mul_assoc Sᵀ, ← Matrix.mul_assoc Sᵀ, ← Matrix.transpose_mul, hinvS,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, hinvS, Matrix.mul_one]
  rw [hconj]
  have hvec : ![((x + y + z)⁻¹ * x), ((x + y + z)⁻¹ * y), ((x + y + z)⁻¹ * z)] =
      (x + y + z)⁻¹ • ![x, y, z] := by
    ext i; fin_cases i <;> simp
  rw [hvec, isOnConic_smul_iff (inv_ne_zero hxyz)]

/-- The planar circumconic `yffCircumconicMatrixAffine T` passes through all five points
$A, B, C, Y_1, Y_2$ in $\mathbb{R}^2$. -/
theorem vertices_yff_isOnConic_affine
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsOnConic (yffCircumconicMatrixAffine T) (affineToProj (T.points 0)) ∧
      IsOnConic (yffCircumconicMatrixAffine T) (affineToProj (T.points 1)) ∧
      IsOnConic (yffCircumconicMatrixAffine T) (affineToProj (T.points 2)) ∧
      IsOnConic (yffCircumconicMatrixAffine T) (affineToProj (firstYffPoint T)) ∧
      IsOnConic (yffCircumconicMatrixAffine T) (affineToProj (secondYffPoint T)) := by
  have hv := vertices_yff_isOnConic_yffCircumconicMatrix T
  dsimp only at hv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← baryPoint_one_zero_zero (T.points 0) (T.points 1) (T.points 2),
      isOnConic_yffCircumconicMatrixAffine_baryPoint T (by norm_num)]
    exact hv.1
  · rw [← baryPoint_zero_one_zero (T.points 0) (T.points 1) (T.points 2),
      isOnConic_yffCircumconicMatrixAffine_baryPoint T (by norm_num)]
    exact hv.2.1
  · rw [← baryPoint_zero_zero_one (T.points 0) (T.points 1) (T.points 2),
      isOnConic_yffCircumconicMatrixAffine_baryPoint T (by norm_num)]
    exact hv.2.2.1
  · rw [firstYffPoint_def, isOnConic_yffCircumconicMatrixAffine_baryPoint T
      (firstYffWeightSum_pos T).ne']
    exact hv.2.2.2.1
  · rw [secondYffPoint_def, isOnConic_yffCircumconicMatrixAffine_baryPoint T
      (secondYffWeightSum_pos T).ne']
    exact hv.2.2.2.2

/-- Uniqueness up to scaling of the planar circumconic through $A, B, C, Y_1, Y_2$ in
$\mathbb{R}^2$ whenever $Y_1 \ne Y_2$. -/
theorem yffCircumconicMatrixAffine_unique
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hY : firstYffPoint T ≠ secondYffPoint T) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hMsym : M.IsSymm)
    (hA : IsOnConic M (affineToProj (T.points 0)))
    (hB : IsOnConic M (affineToProj (T.points 1)))
    (hC : IsOnConic M (affineToProj (T.points 2)))
    (hY1 : IsOnConic M (affineToProj (firstYffPoint T)))
    (hY2 : IsOnConic M (affineToProj (secondYffPoint T))) :
    ∃ k : ℝ, M = k • yffCircumconicMatrixAffine T := by
  set S := triangleAffineToProjMatrix T
  have hSdet := triangleAffineToProjMatrix_det_ne_zero T
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hSdet)
  set M₀ : Matrix (Fin 3) (Fin 3) ℝ := Sᵀ * M * S
  have hM₀sym : M₀.IsSymm := by
    dsimp only [M₀]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
      hMsym.eq]
    simp only [Matrix.mul_assoc]
  have hbridge : ∀ {x y z : ℝ}, x + y + z ≠ 0 →
      IsOnConic M (affineToProj (baryPoint (T.points 0) (T.points 1) (T.points 2) x y z)) →
      IsOnConic M₀ ![x, y, z] := fun {x y z} hxyz hpt ↦ by
    have hnorm : (x + y + z)⁻¹ * x + (x + y + z)⁻¹ * y + (x + y + z)⁻¹ * z = 1 := by
      field_simp [hxyz]
    have hbpt : baryPoint (T.points 0) (T.points 1) (T.points 2) x y z =
        baryPoint (T.points 0) (T.points 1) (T.points 2)
          ((x + y + z)⁻¹ * x) ((x + y + z)⁻¹ * y) ((x + y + z)⁻¹ * z) :=
      (baryPoint_smul _ _ _ (inv_ne_zero hxyz) x y z).symm
    rw [hbpt, ← triangleAffineToProjMatrix_mulVec T hnorm, isOnConic_mulVec] at hpt
    have hvec : ![((x + y + z)⁻¹ * x), ((x + y + z)⁻¹ * y), ((x + y + z)⁻¹ * z)] =
        (x + y + z)⁻¹ • ![x, y, z] := by
      ext i; fin_cases i <;> simp
    rw [hvec, isOnConic_smul_iff (inv_ne_zero hxyz)] at hpt
    exact hpt
  have hA₀ : IsOnConic M₀ ![1, 0, 0] :=
    hbridge (by norm_num) (by simpa [baryPoint_one_zero_zero] using hA)
  have hB₀ : IsOnConic M₀ ![0, 1, 0] :=
    hbridge (by norm_num) (by simpa [baryPoint_zero_one_zero] using hB)
  have hC₀ : IsOnConic M₀ ![0, 0, 1] :=
    hbridge (by norm_num) (by simpa [baryPoint_zero_zero_one] using hC)
  have hY1₀ := hbridge (firstYffWeightSum_pos T).ne' (by rwa [← firstYffPoint_def])
  have hY2₀ := hbridge (secondYffWeightSum_pos T).ne' (by rwa [← secondYffPoint_def])
  obtain ⟨k, hk⟩ := yffCircumconicMatrix_unique T hY hM₀sym hA₀ hB₀ hC₀ hY1₀ hY2₀
  have hM_eq : (S⁻¹)ᵀ * M₀ * S⁻¹ = M := by
    dsimp only [M₀]
    rw [← Matrix.mul_assoc (S⁻¹)ᵀ, ← Matrix.mul_assoc (S⁻¹)ᵀ, ← Matrix.transpose_mul, hSSinv,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, hSSinv, Matrix.mul_one]
  refine ⟨k, ?_⟩
  rw [← hM_eq, hk, Matrix.mul_smul, Matrix.smul_mul, yffCircumconicMatrixAffine_def]

private theorem point_eq_baryPoint_coords
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (X : EuclideanSpace ℝ (Fin 2)) :
    let b := triangleAffineBasis (triangle_affineIndependent T)
    b.coord 0 X + b.coord 1 X + b.coord 2 X = 1 ∧
      X = baryPoint (T.points 0) (T.points 1) (T.points 2)
        (b.coord 0 X) (b.coord 1 X) (b.coord 2 X) := by
  intro b
  have hsum : b.coord 0 X + b.coord 1 X + b.coord 2 X = 1 := by
    simpa only [Fin.sum_univ_three] using b.sum_coord_apply_eq_one X
  refine ⟨hsum, ?_⟩
  rw [baryPoint_def]
  have hpts : ![T.points 0, T.points 1, T.points 2] = ⇑b :=
    (coe_triangleAffineBasis (triangle_affineIndependent T)).symm
  have hw : baryWeights (b.coord 0 X) (b.coord 1 X) (b.coord 2 X) =
      fun i ↦ b.coord i X := by
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      baryWeights_zero, baryWeights_one, baryWeights_two, hsum, inv_one, one_mul]
  rw [hpts, hw, b.affineCombination_coord_eq_self X]

private theorem pointReflection_baryPoint
    {A B C : EuclideanSpace ℝ (Fin 2)}
    {z₀ z₁ z₂ x₀ x₁ x₂ : ℝ} (hz : z₀ + z₁ + z₂ = 1) (hx : x₀ + x₁ + x₂ = 1) :
    Equiv.pointReflection (baryPoint A B C z₀ z₁ z₂) (baryPoint A B C x₀ x₁ x₂) =
      baryPoint A B C (2 * z₀ - x₀) (2 * z₁ - x₁) (2 * z₂ - x₂) := by
  have hsum : (2 * z₀ - x₀) + (2 * z₁ - x₁) + (2 * z₂ - x₂) = 1 := by linarith
  apply vsub_left_cancel (p := C)
  rw [Equiv.pointReflection_apply, vadd_vsub_assoc]
  have hv1 : baryPoint A B C z₀ z₁ z₂ -ᵥ baryPoint A B C x₀ x₁ x₂ =
      (baryPoint A B C z₀ z₁ z₂ -ᵥ C) - (baryPoint A B C x₀ x₁ x₂ -ᵥ C) := by
    rw [vsub_sub_vsub_cancel_right]
  rw [hv1, baryPoint_vsub_right A B C C (by linarith),
    baryPoint_vsub_right A B C C (by linarith),
    baryPoint_vsub_right A B C C (by linarith), hz, hx, hsum]
  simp only [inv_one, one_mul, vsub_self, smul_zero, add_zero]
  module

/-- Point reflection through $Y_c$ (`yffConicCenter T`) preserves the planar circumconic
`yffCircumconicMatrixAffine T`. -/
theorem yffConicCenter_pointReflection_mem_conic
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hY : firstYffPoint T ≠ secondYffPoint T) (X : EuclideanSpace ℝ (Fin 2)) :
    IsOnConic (yffCircumconicMatrixAffine T)
        (affineToProj (Equiv.pointReflection (yffConicCenter T) X)) ↔
      IsOnConic (yffCircumconicMatrixAffine T) (affineToProj X) := by
  obtain ⟨hxsum, hX⟩ := point_eq_baryPoint_coords T X
  set b := triangleAffineBasis (triangle_affineIndependent T)
  set x₀ := b.coord 0 X
  set x₁ := b.coord 1 X
  set x₂ := b.coord 2 X
  set p := (yffLineTriple T).1
  set q := (yffLineTriple T).2.1
  set r := (yffLineTriple T).2.2
  set w₀ := p * (-p + q + r)
  set w₁ := q * (p - q + r)
  set w₂ := r * (p + q - r)
  set D := w₀ + w₁ + w₂
  have hD : D < 0 := yffConicCenter_weightSum_lt_zero T hY
  have hc_sum : w₀ / D + w₁ / D + w₂ / D = 1 := by
    rw [← add_div, ← add_div]
    exact div_self hD.ne
  have hYc : yffConicCenter T =
      baryPoint (T.points 0) (T.points 1) (T.points 2) (w₀ / D) (w₁ / D) (w₂ / D) := by
    rw [yffConicCenter_def]
    dsimp only
    conv_lhs => rw [← baryPoint_smul _ _ _ (inv_ne_zero hD.ne)]
    congr 1 <;> ring
  have hrefl : Equiv.pointReflection (yffConicCenter T) X =
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        (2 * (w₀ / D) - x₀) (2 * (w₁ / D) - x₁) (2 * (w₂ / D) - x₂) := by
    rw [hYc]
    conv_lhs => arg 2; rw [hX]
    exact pointReflection_baryPoint hc_sum hxsum
  have hrsum : (2 * (w₀ / D) - x₀) + (2 * (w₁ / D) - x₁) + (2 * (w₂ / D) - x₂) = 1 := by
    linarith
  rw [hrefl, isOnConic_yffCircumconicMatrixAffine_baryPoint T (by linarith)]
  conv_rhs => rw [hX, isOnConic_yffCircumconicMatrixAffine_baryPoint T (by linarith)]
  rw [isOnConic_yffCircumconicMatrix_real_iff, isOnConic_yffCircumconicMatrix_real_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hid : p * (2 * (w₁ / D) - x₁) * (2 * (w₂ / D) - x₂) +
      q * (2 * (w₂ / D) - x₂) * (2 * (w₀ / D) - x₀) +
      r * (2 * (w₀ / D) - x₀) * (2 * (w₁ / D) - x₁) =
      p * x₁ * x₂ + q * x₂ * x₀ + r * x₀ * x₁ := by
    field_simp [hD.ne]
    linear_combination (-4 * p * q * r * D) * hxsum
  rw [hid]

/-- Uniqueness of the conic center $Y_c$: for any non-equilateral triangle ($Y_1 \ne Y_2$), if
point reflection across `Z` preserves `yffCircumconicMatrixAffine T`, then
`Z = yffConicCenter T`. -/
theorem yffConicCenter_unique_of_pointReflection
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hY : firstYffPoint T ≠ secondYffPoint T) {Z : EuclideanSpace ℝ (Fin 2)}
    (hsym : ∀ X : EuclideanSpace ℝ (Fin 2),
      IsOnConic (yffCircumconicMatrixAffine T) (affineToProj (Equiv.pointReflection Z X)) ↔
        IsOnConic (yffCircumconicMatrixAffine T) (affineToProj X)) :
    Z = yffConicCenter T := by
  obtain ⟨hzsum, hZ⟩ := point_eq_baryPoint_coords T Z
  set b := triangleAffineBasis (triangle_affineIndependent T)
  set z₀ := b.coord 0 Z
  set z₁ := b.coord 1 Z
  set z₂ := b.coord 2 Z
  set p := (yffLineTriple T).1
  set q := (yffLineTriple T).2.1
  set r := (yffLineTriple T).2.2
  have hv := vertices_yff_isOnConic_affine T
  have href0 := (hsym (T.points 0)).mpr hv.1
  have href1 := (hsym (T.points 1)).mpr hv.2.1
  have href2 := (hsym (T.points 2)).mpr hv.2.2.1
  have hpt0 : Equiv.pointReflection Z (T.points 0) =
      baryPoint (T.points 0) (T.points 1) (T.points 2) (2 * z₀ - 1) (2 * z₁) (2 * z₂) := by
    rw [hZ]
    conv_lhs => arg 2; rw [← baryPoint_one_zero_zero (T.points 0) (T.points 1) (T.points 2)]
    simpa [sub_zero] using pointReflection_baryPoint hzsum (by norm_num : (1 : ℝ) + 0 + 0 = 1)
  have hpt1 : Equiv.pointReflection Z (T.points 1) =
      baryPoint (T.points 0) (T.points 1) (T.points 2) (2 * z₀) (2 * z₁ - 1) (2 * z₂) := by
    rw [hZ]
    conv_lhs => arg 2; rw [← baryPoint_zero_one_zero (T.points 0) (T.points 1) (T.points 2)]
    simpa [sub_zero] using pointReflection_baryPoint hzsum (by norm_num : (0 : ℝ) + 1 + 0 = 1)
  have hpt2 : Equiv.pointReflection Z (T.points 2) =
      baryPoint (T.points 0) (T.points 1) (T.points 2) (2 * z₀) (2 * z₁) (2 * z₂ - 1) := by
    rw [hZ]
    conv_lhs => arg 2; rw [← baryPoint_zero_zero_one (T.points 0) (T.points 1) (T.points 2)]
    simpa [sub_zero] using pointReflection_baryPoint hzsum (by norm_num : (0 : ℝ) + 0 + 1 = 1)
  rw [hpt0, isOnConic_yffCircumconicMatrixAffine_baryPoint T (by linarith),
    isOnConic_yffCircumconicMatrix_real_iff] at href0
  rw [hpt1, isOnConic_yffCircumconicMatrixAffine_baryPoint T (by linarith),
    isOnConic_yffCircumconicMatrix_real_iff] at href1
  rw [hpt2, isOnConic_yffCircumconicMatrixAffine_baryPoint T (by linarith),
    isOnConic_yffCircumconicMatrix_real_iff] at href2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at href0 href1 href2
  set lam := 2 * (p * z₁ * z₂ + q * z₂ * z₀ + r * z₀ * z₁)
  have hE0 : q * z₂ + r * z₁ - lam = 0 := by
    dsimp [lam]; linear_combination -(1 / 2 : ℝ) * href0
  have hE1 : r * z₀ + p * z₂ - lam = 0 := by
    dsimp [lam]; linear_combination -(1 / 2 : ℝ) * href1
  have hE2 : p * z₁ + q * z₀ - lam = 0 := by
    dsimp [lam]; linear_combination -(1 / 2 : ℝ) * href2
  set w₀ := p * (-p + q + r)
  set w₁ := q * (p - q + r)
  set w₂ := r * (p + q - r)
  set D := w₀ + w₁ + w₂
  have hD : D < 0 := yffConicCenter_weightSum_lt_zero T hY
  have hsol0 : D * z₀ = w₀ := by
    have hid : D * z₀ - w₀ * (z₀ + z₁ + z₂) =
        (-2 * p) * (q * z₂ + r * z₁ - lam) + (p + q - r) * (r * z₀ + p * z₂ - lam) +
          (p - q + r) * (p * z₁ + q * z₀ - lam) := by
      dsimp [D, w₀, w₁, w₂]; ring
    rw [hE0, hE1, hE2, hzsum] at hid
    linarith
  have hsol1 : D * z₁ = w₁ := by
    have hid : D * z₁ - w₁ * (z₀ + z₁ + z₂) =
        (p + q - r) * (q * z₂ + r * z₁ - lam) + (-2 * q) * (r * z₀ + p * z₂ - lam) +
          (-p + q + r) * (p * z₁ + q * z₀ - lam) := by
      dsimp [D, w₀, w₁, w₂]; ring
    rw [hE0, hE1, hE2, hzsum] at hid
    linarith
  have hsol2 : D * z₂ = w₂ := by
    have hid : D * z₂ - w₂ * (z₀ + z₁ + z₂) =
        (p - q + r) * (q * z₂ + r * z₁ - lam) + (-p + q + r) * (r * z₀ + p * z₂ - lam) +
          (-2 * r) * (p * z₁ + q * z₀ - lam) := by
      dsimp [D, w₀, w₁, w₂]; ring
    rw [hE0, hE1, hE2, hzsum] at hid
    linarith
  rw [hZ, yffConicCenter_def, ← baryPoint_smul _ _ _ hD.ne]
  dsimp only
  rw [hsol0, hsol1, hsol2]

end PlanarCircumconic

end YffCircumconicAndCenter

end Papers.arxiv_2601_17881
