module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swati Gupta, Tianjiao Li, "When is a better
   LLM worth paying for? Stochastic Optimization with Switching Mixed-Fidelity Oracles",
   arXiv:2610.21139v1, https://arxiv.org/abs/2610.21139. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2610_21139.SmoothConvex

/-!
# Euclidean Projection, Proximal-Quadratic Updates, and Projected-Gradient Certificates

Euclidean projection onto nonempty closed convex subsets of `EuclideanSpace ℝ (Fin d)`, the
closed-form proximal-quadratic update used in Stochastic Gradient Extrapolation (Algorithm 2),
and the projected-gradient mapping together with Lemma 1 (projected-gradient certificate).

## Main declarations

- `euclidProj`, `euclidProj_def`, `euclidProj_mem`, `inner_euclidProj_le_zero`,
  `eq_euclidProj_iff`, `euclidProj_eq_self`, `lipschitzWith_one_euclidProj`,
  `norm_euclidProj_sub_le`, `continuous_euclidProj`, `measurable_euclidProj`.
- `proxQuadStep`, `proxQuadStep_def`, `proxQuadStep_mem`, `proxQuadStep_three_point_le`,
  `proxQuadStep_isMinOn`.
- `projGradStep`, `projGradStep_def`, `projGradStep_mem`, `projGradMap`, `projGradMap_def`,
  `projGradStep_eq_sub_smul_projGradMap`, `continuous_projGradMap`, `measurable_projGradMap`,
  `norm_projGradMap_sub_le`, `projGradMapCanonical`, `projGradMapCanonical_def`,
  `projGradMapCanonical_eq_two_mul_smul`.
- `projGradMap_three_point_le`, `projGradMap_descent_le`, `projGradMapCanonical_descent_le`,
  `projGradMapCanonical_descent_le_sharp`, `norm_sub_opt_le_projGradMap`,
  `norm_sub_opt_le_projGradMapCanonical`, `norm_sub_opt_sq_le_half_sq_of_projGradMap_le`,
  `norm_sub_opt_sq_le_half_sq_of_projGradMapCanonical_le`.

## Source correspondence

Anchored to Swati Gupta and Tianjiao Li, *When is a better LLM worth paying for? Stochastic
Optimization with Switching Mixed-Fidelity Oracles*, `arXiv:2610.21139v1`
(`main_arXiv.tex`):

- Section 1.2 (`Eq. (1.4)`) and Section 5 (`Eq. (5.1)`):
  `euclidProj`, `projGradStep`, `projGradMap`, `projGradMapCanonical`.
- Section 3.1 (Algorithm 2 Step 4) and Appendix A.1.1 (Step 3 optimality condition):
  `proxQuadStep`, `proxQuadStep_isMinOn`, `proxQuadStep_three_point_le`.
- Section 5, Lemma 1 (`Eq. (5.2)`,
  `Eq. (5.3)`) and Appendix B.1:
  `projGradMap_three_point_le`, `projGradMap_descent_le`, `projGradMapCanonical_descent_le`,
  `projGradMapCanonical_descent_le_sharp`, `norm_sub_opt_le_projGradMap`,
  `norm_sub_opt_le_projGradMapCanonical`, `norm_sub_opt_sq_le_half_sq_of_projGradMap_le`,
  `norm_sub_opt_sq_le_half_sq_of_projGradMapCanonical_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_21139

open Set

section ProjectedGradient

variable {d : ℕ}

/-- Euclidean metric projection `Π_Y(x)` onto a nonempty closed convex subset `Y` of
`EuclideanSpace ℝ (Fin d)`. -/
@[expose]
noncomputable def euclidProj (Y : Set (EuclideanSpace ℝ (Fin d)))
    (hYne : Y.Nonempty) (hYclosed : IsClosed Y) (hYconv : Convex ℝ Y)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  GameTheory.hilbertProjection Y hYne hYclosed.isComplete hYconv x

/-- Definitional unfolding of `euclidProj`. -/
theorem euclidProj_def (Y : Set (EuclideanSpace ℝ (Fin d)))
    (hYne : Y.Nonempty) (hYclosed : IsClosed Y) (hYconv : Convex ℝ Y)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidProj Y hYne hYclosed hYconv x =
      GameTheory.hilbertProjection Y hYne hYclosed.isComplete hYconv x :=
  by rfl

/-- The Euclidean projection of any point `x` onto `Y` lies in `Y`. -/
theorem euclidProj_mem (Y : Set (EuclideanSpace ℝ (Fin d)))
    (hYne : Y.Nonempty) (hYclosed : IsClosed Y) (hYconv : Convex ℝ Y)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidProj Y hYne hYclosed hYconv x ∈ Y := by
  rw [euclidProj_def]
  exact GameTheory.hilbertProjection_mem Y hYne hYclosed.isComplete hYconv x

/-- Obtuse-angle variational inequality for `euclidProj`. -/
theorem inner_euclidProj_le_zero {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hYne : Y.Nonempty) (hYclosed : IsClosed Y) (hYconv : Convex ℝ Y)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Y) :
    inner ℝ (x - euclidProj Y hYne hYclosed hYconv x)
      (y - euclidProj Y hYne hYclosed hYconv x) ≤ 0 := by
  rw [euclidProj_def]
  exact GameTheory.inner_hilbertProjection_le_zero hYne hYclosed.isComplete hYconv x hy

/-- Unique variational characterization of `euclidProj`. -/
theorem eq_euclidProj_iff {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hYne : Y.Nonempty) (hYclosed : IsClosed Y) (hYconv : Convex ℝ Y)
    {x p : EuclideanSpace ℝ (Fin d)} :
    p = euclidProj Y hYne hYclosed hYconv x ↔
      p ∈ Y ∧ ∀ y ∈ Y, inner ℝ (x - p) (y - p) ≤ 0 := by
  rw [euclidProj_def]
  exact GameTheory.eq_hilbertProjection_iff hYne hYclosed.isComplete hYconv

/-- Points already lying in `Y` are fixed by `euclidProj`. -/
@[simp]
theorem euclidProj_eq_self {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hYne : Y.Nonempty) (hYclosed : IsClosed Y) (hYconv : Convex ℝ Y)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Y) :
    euclidProj Y hYne hYclosed hYconv x = x := by
  rw [euclidProj_def]
  exact GameTheory.hilbertProjection_eq_self hYne hYclosed.isComplete hYconv hx

/-- `euclidProj` is globally `1`-Lipschitz (nonexpansive). -/
theorem lipschitzWith_one_euclidProj (Y : Set (EuclideanSpace ℝ (Fin d)))
    (hYne : Y.Nonempty) (hYclosed : IsClosed Y) (hYconv : Convex ℝ Y) :
    LipschitzWith 1 (euclidProj Y hYne hYclosed hYconv) :=
  GameTheory.lipschitzWith_one_hilbertProjection Y hYne hYclosed.isComplete hYconv

/-- Norm nonexpansiveness of `euclidProj`. -/
theorem norm_euclidProj_sub_le {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hYne : Y.Nonempty) (hYclosed : IsClosed Y) (hYconv : Convex ℝ Y)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    ‖euclidProj Y hYne hYclosed hYconv x₁ - euclidProj Y hYne hYclosed hYconv x₂‖ ≤ ‖x₁ - x₂‖ := by
  simpa [dist_eq_norm] using
    (lipschitzWith_one_euclidProj Y hYne hYclosed hYconv).dist_le_mul x₁ x₂

/-- Continuity of `euclidProj`. -/
theorem continuous_euclidProj (Y : Set (EuclideanSpace ℝ (Fin d)))
    (hYne : Y.Nonempty) (hYclosed : IsClosed Y) (hYconv : Convex ℝ Y) :
    Continuous (euclidProj Y hYne hYclosed hYconv) :=
  GameTheory.continuous_hilbertProjection Y hYne hYclosed.isComplete hYconv

/-- Borel measurability of `euclidProj`. -/
theorem measurable_euclidProj (Y : Set (EuclideanSpace ℝ (Fin d)))
    (hYne : Y.Nonempty) (hYclosed : IsClosed Y) (hYconv : Convex ℝ Y) :
    Measurable (euclidProj Y hYne hYclosed hYconv) :=
  (continuous_euclidProj Y hYne hYclosed hYconv).measurable

/-- Closed-form proximal-quadratic update
`argmin_{z ∈ X} {⟪g, z⟫ + (a / 2) ‖x₀ - z‖² + (b / 2) ‖z₀ - z‖²}` realized as a Euclidean
projection onto `X`. -/
@[expose]
noncomputable def proxQuadStep (X : Set (EuclideanSpace ℝ (Fin d)))
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    (a b : ℝ) (g x₀ z₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  euclidProj X hXne hXclosed hXconv ((1 / (a + b)) • (a • x₀ + b • z₀ - g))

/-- Definitional unfolding of `proxQuadStep`. -/
theorem proxQuadStep_def (X : Set (EuclideanSpace ℝ (Fin d)))
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    (a b : ℝ) (g x₀ z₀ : EuclideanSpace ℝ (Fin d)) :
    proxQuadStep X hXne hXclosed hXconv a b g x₀ z₀ =
      euclidProj X hXne hXclosed hXconv ((1 / (a + b)) • (a • x₀ + b • z₀ - g)) :=
  by rfl

/-- `proxQuadStep` lies in `X`. -/
theorem proxQuadStep_mem (X : Set (EuclideanSpace ℝ (Fin d)))
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    (a b : ℝ) (g x₀ z₀ : EuclideanSpace ℝ (Fin d)) :
    proxQuadStep X hXne hXclosed hXconv a b g x₀ z₀ ∈ X :=
  euclidProj_mem X hXne hXclosed hXconv _

/-- Three-point optimality inequality for `proxQuadStep`: for `0 < a + b` and any `x ∈ X`,
`⟪g, z⁺ - x⟫ + (a / 2) ‖x₀ - z⁺‖² ≤ (b / 2) ‖z₀ - x‖² - ((b + a) / 2) ‖z⁺ - x‖²`
`- (b / 2) ‖z₀ - z⁺‖² + (a / 2) ‖x₀ - x‖²`. -/
theorem proxQuadStep_three_point_le {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    {a b : ℝ} (hab : 0 < a + b) (g x₀ z₀ : EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    let z := proxQuadStep X hXne hXclosed hXconv a b g x₀ z₀
    inner ℝ g (z - x) + a / 2 * ‖x₀ - z‖ ^ 2 ≤
      b / 2 * ‖z₀ - x‖ ^ 2 - (b + a) / 2 * ‖z - x‖ ^ 2 -
        b / 2 * ‖z₀ - z‖ ^ 2 + a / 2 * ‖x₀ - x‖ ^ 2 := by
  intro z
  have hproj := inner_euclidProj_le_zero hXne hXclosed hXconv
    ((1 / (a + b)) • (a • x₀ + b • z₀ - g)) hx
  change inner ℝ ((1 / (a + b)) • (a • x₀ + b • z₀ - g) - z) (x - z) ≤ 0 at hproj
  have hmul : inner ℝ ((a + b) • ((1 / (a + b)) • (a • x₀ + b • z₀ - g) - z)) (x - z) ≤ 0 := by
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hab.le hproj
  have hvec : (a + b) • ((1 / (a + b)) • (a • x₀ + b • z₀ - g) - z) =
      a • (x₀ - z) + b • (z₀ - z) - g := by
    rw [smul_sub, smul_smul, mul_one_div_cancel hab.ne', one_smul, add_smul, smul_sub, smul_sub]
    abel
  rw [hvec, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hmul
  have hflip : inner ℝ g (z - x) = -inner ℝ g (x - z) := by
    rw [show z - x = -(x - z) by abel, inner_neg_right]
  have hid₁ : ‖x₀ - x‖ ^ 2 = ‖x₀ - z‖ ^ 2 + ‖z - x‖ ^ 2 - 2 * inner ℝ (x₀ - z) (x - z) := by
    have h := norm_sub_sq_real (x₀ - z) (x - z)
    rw [show (x₀ - z) - (x - z) = x₀ - x by abel, norm_sub_rev x z] at h
    linarith
  have hid₂ : ‖z₀ - x‖ ^ 2 = ‖z₀ - z‖ ^ 2 + ‖z - x‖ ^ 2 - 2 * inner ℝ (z₀ - z) (x - z) := by
    have h := norm_sub_sq_real (z₀ - z) (x - z)
    rw [show (z₀ - z) - (x - z) = z₀ - x by abel, norm_sub_rev x z] at h
    linarith
  have hdiff :
      b / 2 * ‖z₀ - x‖ ^ 2 - (b + a) / 2 * ‖z - x‖ ^ 2 - b / 2 * ‖z₀ - z‖ ^ 2 +
          a / 2 * ‖x₀ - x‖ ^ 2 - (inner ℝ g (z - x) + a / 2 * ‖x₀ - z‖ ^ 2) =
        -(a * inner ℝ (x₀ - z) (x - z) + b * inner ℝ (z₀ - z) (x - z) - inner ℝ g (x - z)) := by
    rw [hid₁, hid₂, hflip]; ring
  linarith

/-- For `0 < a + b`, `proxQuadStep` minimizes `z ↦ ⟪g, z⟫ + (a / 2) ‖x₀ - z‖² + (b / 2) ‖z₀ - z‖²`
over `X`. -/
theorem proxQuadStep_isMinOn {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    {a b : ℝ} (hab : 0 < a + b) (g x₀ z₀ : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun z ↦ inner ℝ g z + a / 2 * ‖x₀ - z‖ ^ 2 + b / 2 * ‖z₀ - z‖ ^ 2) X
      (proxQuadStep X hXne hXclosed hXconv a b g x₀ z₀) := by
  intro x hx
  have h3 := proxQuadStep_three_point_le hXne hXclosed hXconv hab g x₀ z₀ hx
  dsimp only at h3
  rw [inner_sub_right] at h3
  have hnn : 0 ≤ (b + a) / 2 * ‖proxQuadStep X hXne hXclosed hXconv a b g x₀ z₀ - x‖ ^ 2 :=
    mul_nonneg (div_nonneg (by linarith) zero_le_two) (sq_nonneg _)
  change inner ℝ g (proxQuadStep X hXne hXclosed hXconv a b g x₀ z₀) +
      a / 2 * ‖x₀ - proxQuadStep X hXne hXclosed hXconv a b g x₀ z₀‖ ^ 2 +
      b / 2 * ‖z₀ - proxQuadStep X hXne hXclosed hXconv a b g x₀ z₀‖ ^ 2 ≤
    inner ℝ g x + a / 2 * ‖x₀ - x‖ ^ 2 + b / 2 * ‖z₀ - x‖ ^ 2
  linarith

/-- Projected-gradient step `x^+ = Π_Y(x - γ • gradient f x)` on a nonempty closed convex set `Y`.
-/
@[expose]
noncomputable def projGradStep (Y : Set (EuclideanSpace ℝ (Fin d)))
    (hYne : Y.Nonempty) (hYclosed : IsClosed Y) (hYconv : Convex ℝ Y)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  euclidProj Y hYne hYclosed hYconv (x - γ • gradient f x)

/-- Definitional unfolding of `projGradStep`. -/
theorem projGradStep_def (Y : Set (EuclideanSpace ℝ (Fin d)))
    (hYne : Y.Nonempty) (hYclosed : IsClosed Y) (hYconv : Convex ℝ Y)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    projGradStep Y hYne hYclosed hYconv f γ x =
      euclidProj Y hYne hYclosed hYconv (x - γ • gradient f x) :=
  by rfl

/-- Every projected-gradient step belongs to `Y`. -/
theorem projGradStep_mem (Y : Set (EuclideanSpace ℝ (Fin d)))
    (hYne : Y.Nonempty) (hYclosed : IsClosed Y) (hYconv : Convex ℝ Y)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    projGradStep Y hYne hYclosed hYconv f γ x ∈ Y :=
  euclidProj_mem Y hYne hYclosed hYconv (x - γ • gradient f x)

/-- Projected-gradient mapping `PG^f_{Y, γ}(x) = (1 / γ) • (x - Π_Y(x - γ • gradient f x))`. -/
@[expose]
noncomputable def projGradMap (Y : Set (EuclideanSpace ℝ (Fin d)))
    (hYne : Y.Nonempty) (hYclosed : IsClosed Y) (hYconv : Convex ℝ Y)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / γ) • (x - projGradStep Y hYne hYclosed hYconv f γ x)

/-- Definitional unfolding of `projGradMap`. -/
theorem projGradMap_def (Y : Set (EuclideanSpace ℝ (Fin d)))
    (hYne : Y.Nonempty) (hYclosed : IsClosed Y) (hYconv : Convex ℝ Y)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    projGradMap Y hYne hYclosed hYconv f γ x =
      (1 / γ) • (x - projGradStep Y hYne hYclosed hYconv f γ x) :=
  by rfl

/-- For `γ ≠ 0`, `projGradStep Y ... f γ x = x - γ • projGradMap Y ... f γ x`. -/
theorem projGradStep_eq_sub_smul_projGradMap {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hYne : Y.Nonempty) (hYclosed : IsClosed Y) (hYconv : Convex ℝ Y)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    projGradStep Y hYne hYclosed hYconv f γ x =
      x - γ • projGradMap Y hYne hYclosed hYconv f γ x := by
  rw [projGradMap_def, smul_smul, mul_one_div_cancel hγ, one_smul, sub_sub_cancel]

/-- Continuity of `projGradMap` for any `L`-smooth `μ`-strongly convex objective `f`. -/
theorem continuous_projGradMap {μ L : ℝ} (Y : Set (EuclideanSpace ℝ (Fin d)))
    (hYne : Y.Nonempty) (hYclosed : IsClosed Y) (hYconv : Convex ℝ Y)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f) (γ : ℝ) :
    Continuous (projGradMap Y hYne hYclosed hYconv f γ) := by
  have hstep : Continuous (projGradStep Y hYne hYclosed hYconv f γ) :=
    (continuous_euclidProj Y hYne hYclosed hYconv).comp
      (continuous_id.sub (hf.hasLipschitzGrad.continuous_grad.const_smul γ))
  exact (continuous_id.sub hstep).const_smul (1 / γ)

/-- Borel measurability of `projGradMap` for any `L`-smooth `μ`-strongly convex objective `f`. -/
theorem measurable_projGradMap {μ L : ℝ} (Y : Set (EuclideanSpace ℝ (Fin d)))
    (hYne : Y.Nonempty) (hYclosed : IsClosed Y) (hYconv : Convex ℝ Y)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f) (γ : ℝ) :
    Measurable (projGradMap Y hYne hYclosed hYconv f γ) :=
  (continuous_projGradMap Y hYne hYclosed hYconv hf γ).measurable

/-- Gradient-perturbation stability of `projGradMap`: for any `0 < γ` and functions `f₁, f₂`,
`‖projGradMap Y ... f₁ γ x - projGradMap Y ... f₂ γ x‖ ≤ ‖gradient f₁ x - gradient f₂ x‖`. -/
theorem norm_projGradMap_sub_le {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hYne : Y.Nonempty) (hYclosed : IsClosed Y) (hYconv : Convex ℝ Y)
    (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖projGradMap Y hYne hYclosed hYconv f₁ γ x -
        projGradMap Y hYne hYclosed hYconv f₂ γ x‖ ≤
      ‖gradient f₁ x - gradient f₂ x‖ := by
  have hdiff : projGradMap Y hYne hYclosed hYconv f₁ γ x -
      projGradMap Y hYne hYclosed hYconv f₂ γ x =
      (1 / γ) • (projGradStep Y hYne hYclosed hYconv f₂ γ x -
        projGradStep Y hYne hYclosed hYconv f₁ γ x) := by
    rw [projGradMap_def, projGradMap_def, ← smul_sub]
    congr 1; abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hγ.le)]
  have hproj := norm_euclidProj_sub_le hYne hYclosed hYconv
    (x - γ • gradient f₂ x) (x - γ • gradient f₁ x)
  have harg : (x - γ • gradient f₂ x) - (x - γ • gradient f₁ x) =
      γ • (gradient f₁ x - gradient f₂ x) := by
    rw [smul_sub]; abel
  rw [harg, norm_smul, Real.norm_of_nonneg hγ.le] at hproj
  calc (1 / γ) * ‖projGradStep Y hYne hYclosed hYconv f₂ γ x -
          projGradStep Y hYne hYclosed hYconv f₁ γ x‖
      ≤ (1 / γ) * (γ * ‖gradient f₁ x - gradient f₂ x‖) :=
        mul_le_mul_of_nonneg_left hproj (one_div_nonneg.mpr hγ.le)
    _ = ‖gradient f₁ x - gradient f₂ x‖ := by
        rw [← mul_assoc, one_div_mul_cancel hγ.ne', one_mul]

/-- Canonical projected-gradient mapping `PG_X(x) = PG^f_{X, 1/(2L)}(x)` at step size `1 / (2 * L)`.
-/
@[expose]
noncomputable def projGradMapCanonical (X : Set (EuclideanSpace ℝ (Fin d)))
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  projGradMap X hXne hXclosed hXconv f (1 / (2 * L)) x

/-- Definitional unfolding of `projGradMapCanonical`. -/
theorem projGradMapCanonical_def (X : Set (EuclideanSpace ℝ (Fin d)))
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    projGradMapCanonical X hXne hXclosed hXconv L f x =
      projGradMap X hXne hXclosed hXconv f (1 / (2 * L)) x :=
  by rfl

/-- Explicit `(2 * L)`-scaled representation of `projGradMapCanonical` when `L ≠ 0`. -/
theorem projGradMapCanonical_eq_two_mul_smul {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    {L : ℝ} (hL : L ≠ 0) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    projGradMapCanonical X hXne hXclosed hXconv L f x =
      (2 * L) • (x - projGradStep X hXne hXclosed hXconv f (1 / (2 * L)) x) := by
  rw [projGradMapCanonical_def, projGradMap_def]
  have h2L : 2 * L ≠ 0 := mul_ne_zero two_ne_zero hL
  have hinv : 1 / (1 / (2 * L)) = 2 * L :=
    (div_eq_iff (one_div_ne_zero h2L)).mpr (mul_one_div_cancel h2L).symm
  rw [hinv]

/-- Three-point inequality for the projected-gradient mapping of an `L`-smooth `μ`-strongly convex
objective `f`: for `0 < γ`, any `x`, and any `y ∈ X`,
`f x^+ + inner ℝ (PG_{X,γ}(x)) (y - x) + (γ - γ ^ 2 * L / 2) * ‖PG_{X,γ}(x)‖ ^ 2 +`
`μ / 2 * ‖y - x‖ ^ 2 ≤ f y`. -/
theorem projGradMap_three_point_le {μ L γ : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f) (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ X) :
    f (projGradStep X hXne hXclosed hXconv f γ x) +
        inner ℝ (projGradMap X hXne hXclosed hXconv f γ x) (y - x) +
        (γ - γ ^ 2 * L / 2) * ‖projGradMap X hXne hXclosed hXconv f γ x‖ ^ 2 +
        μ / 2 * ‖y - x‖ ^ 2 ≤
      f y := by
  set xPlus := projGradStep X hXne hXclosed hXconv f γ x
  set g := projGradMap X hXne hXclosed hXconv f γ x
  have hxPlus_eq : xPlus = x - γ • g :=
    projGradStep_eq_sub_smul_projGradMap hXne hXclosed hXconv f hγ.ne' x
  have hproj_in : inner ℝ ((x - γ • gradient f x) - xPlus) (y - xPlus) ≤ 0 :=
    inner_euclidProj_le_zero hXne hXclosed hXconv (x - γ • gradient f x) hy
  have hvec₁ : (x - γ • gradient f x) - xPlus = γ • (g - gradient f x) := by
    rw [hxPlus_eq, smul_sub]; abel
  rw [hvec₁, real_inner_smul_left] at hproj_in
  have hopt : inner ℝ (g - gradient f x) (y - xPlus) ≤ 0 :=
    nonpos_of_mul_nonpos_right hproj_in hγ
  have hrearr : inner ℝ g (y - x) + γ * ‖g‖ ^ 2 ≤ inner ℝ (gradient f x) (y - xPlus) := by
    rw [inner_sub_left] at hopt
    have hg_expand : inner ℝ g (y - xPlus) = inner ℝ g (y - x) + γ * ‖g‖ ^ 2 := by
      rw [show y - xPlus = (y - x) + γ • g by rw [hxPlus_eq]; abel, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith
  have hsplit : inner ℝ (gradient f x) (y - xPlus) =
      inner ℝ (gradient f x) (y - x) + inner ℝ (gradient f x) (x - xPlus) := by
    rw [← inner_add_right]; congr 1; abel
  have hsm := hf.quad_upper xPlus x
  have hneg_in : inner ℝ (gradient f x) (xPlus - x) = -inner ℝ (gradient f x) (x - xPlus) := by
    rw [show xPlus - x = -(x - xPlus) by abel, inner_neg_right]
  have hnorm_step : ‖xPlus - x‖ ^ 2 = γ ^ 2 * ‖g‖ ^ 2 := by
    rw [show xPlus - x = -(γ • g) by rw [hxPlus_eq]; abel, norm_neg, norm_smul,
      Real.norm_of_nonneg hγ.le, mul_pow]
  rw [hneg_in, hnorm_step] at hsm
  linarith [hf.quad_lower y x]

/-- Sufficient-descent inequality for the projected-gradient step at any feasible point `x ∈ X` and
`0 < γ`: `(γ - γ ^ 2 * L / 2) * ‖PG_{X,γ}(x)‖ ^ 2 ≤ f x - f x^+`. -/
theorem projGradMap_descent_le {μ L γ : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f) (hγ : 0 < γ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    (γ - γ ^ 2 * L / 2) * ‖projGradMap X hXne hXclosed hXconv f γ x‖ ^ 2 ≤
      f x - f (projGradStep X hXne hXclosed hXconv f γ x) := by
  have h3 := projGradMap_three_point_le hXne hXclosed hXconv hf hγ x hx
  simp only [sub_self, inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at h3
  linarith

/-- Canonical sufficient-descent inequality at `γ = 1 / (2 * L)` for `x ∈ X`:
`1 / (4 * L) * ‖projGradMapCanonical X ... L f x‖ ^ 2 ≤ f x - f x^+`. -/
theorem projGradMapCanonical_descent_le {μ L : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    1 / (4 * L) * ‖projGradMapCanonical X hXne hXclosed hXconv L f x‖ ^ 2 ≤
      f x - f (projGradStep X hXne hXclosed hXconv f (1 / (2 * L)) x) := by
  have hL : 0 < L := hf.L_pos
  have hγ : 0 < 1 / (2 * L) := by positivity
  have hdesc := projGradMap_descent_le hXne hXclosed hXconv hf hγ hx
  rw [← projGradMapCanonical_def] at hdesc
  have hcoef : 1 / (4 * L) ≤ 1 / (2 * L) - (1 / (2 * L)) ^ 2 * L / 2 := by
    have hcoef_eq : 1 / (2 * L) - (1 / (2 * L)) ^ 2 * L / 2 - 1 / (4 * L) = 1 / (8 * L) := by
      have hL0 : L ≠ 0 := hL.ne'
      field_simp; ring
    have hpos : 0 ≤ 1 / (8 * L) := by positivity
    linarith
  exact le_trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)) hdesc

/-- Sharp canonical sufficient-descent inequality at `γ = 1 / (2 * L)` for `x ∈ X`:
`3 / (8 * L) * ‖projGradMapCanonical X ... L f x‖ ^ 2 ≤ f x - f x^+`. -/
theorem projGradMapCanonical_descent_le_sharp {μ L : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    3 / (8 * L) * ‖projGradMapCanonical X hXne hXclosed hXconv L f x‖ ^ 2 ≤
      f x - f (projGradStep X hXne hXclosed hXconv f (1 / (2 * L)) x) := by
  have hL0 : L ≠ 0 := hf.L_pos.ne'
  have hγ : 0 < 1 / (2 * L) := div_pos zero_lt_one (mul_pos zero_lt_two hf.L_pos)
  have hdesc := projGradMap_descent_le hXne hXclosed hXconv hf hγ hx
  rw [← projGradMapCanonical_def] at hdesc
  have hcoef : 1 / (2 * L) - (1 / (2 * L)) ^ 2 * L / 2 = 3 / (8 * L) := by
    field_simp; ring
  rwa [hcoef] at hdesc

/-- Projected-gradient distance-to-optimum bound: if `xStar ∈ X` minimizes an `L`-smooth
`μ`-strongly convex objective `f` over `X` and `0 < γ ≤ 2 / L`, then
`‖x - xStar‖ ≤ 2 / μ * ‖projGradMap X ... f γ x‖` for every `x`. -/
theorem norm_sub_opt_le_projGradMap {μ L γ : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 2 / L) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x - xStar‖ ≤ 2 / μ * ‖projGradMap X hXne hXclosed hXconv f γ x‖ := by
  set xPlus := projGradStep X hXne hXclosed hXconv f γ x
  set g := projGradMap X hXne hXclosed hXconv f γ x
  have h3 := projGradMap_three_point_le hXne hXclosed hXconv hf hγ_pos x hxStar
  have hmin_step : f xStar ≤ f xPlus := hmin (projGradStep_mem X hXne hXclosed hXconv f γ x)
  have hγL : γ * L ≤ 2 := (le_div_iff₀ hf.L_pos).mp hγ_le
  have hcoef_nn : 0 ≤ γ - γ ^ 2 * L / 2 := by
    rw [show γ - γ ^ 2 * L / 2 = γ * (2 - γ * L) / 2 by ring]
    exact div_nonneg (mul_nonneg hγ_pos.le (sub_nonneg.mpr hγL)) zero_le_two
  have hterm_nn : 0 ≤ (γ - γ ^ 2 * L / 2) * ‖g‖ ^ 2 := mul_nonneg hcoef_nn (sq_nonneg _)
  have hin_flip : inner ℝ g (xStar - x) = -inner ℝ g (x - xStar) := by
    rw [show xStar - x = -(x - xStar) by abel, inner_neg_right]
  rw [hin_flip, norm_sub_rev xStar x] at h3
  have hquad : μ / 2 * ‖x - xStar‖ ^ 2 ≤ ‖g‖ * ‖x - xStar‖ :=
    (by linarith : μ / 2 * ‖x - xStar‖ ^ 2 ≤ inner ℝ g (x - xStar)).trans
      (real_inner_le_norm g (x - xStar))
  rcases eq_or_lt_of_le (norm_nonneg (x - xStar)) with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (div_nonneg zero_le_two hf.mu_pos.le) (norm_nonneg g)
  · have hmul : (μ / 2 * ‖x - xStar‖) * ‖x - xStar‖ ≤ ‖g‖ * ‖x - xStar‖ := by
      simpa [sq, mul_assoc] using hquad
    have hscale := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right hmul hpos)
      (div_nonneg zero_le_two hf.mu_pos.le)
    have hmu0 : μ ≠ 0 := hf.mu_pos.ne'
    rwa [show 2 / μ * (μ / 2 * ‖x - xStar‖) = ‖x - xStar‖ by field_simp] at hscale

/-- Canonical distance-to-optimum bound at `γ = 1 / (2 * L)`:
`‖x - xStar‖ ≤ 2 / μ * ‖projGradMapCanonical X ... L f x‖`. -/
theorem norm_sub_opt_le_projGradMapCanonical {μ L : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x - xStar‖ ≤ 2 / μ * ‖projGradMapCanonical X hXne hXclosed hXconv L f x‖ := by
  have hL : 0 < L := hf.L_pos
  have hγ_le : 1 / (2 * L) ≤ 2 / L := by rw [div_le_div_iff₀ (by positivity) hL]; linarith
  exact norm_sub_opt_le_projGradMap hXne hXclosed hXconv hf hxStar hmin (by positivity) hγ_le x

/-- Projected-gradient squared-distance certificate: if `0 < γ ≤ 2 / L`, `0 ≤ R`, and
`‖projGradMap X ... f γ x‖ ≤ Real.sqrt 2 * μ * R / 4`, then `‖x - xStar‖ ^ 2 ≤ R ^ 2 / 2`. -/
theorem norm_sub_opt_sq_le_half_sq_of_projGradMap_le {μ L γ R : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hXconv : Convex ℝ X) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex μ L f) {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 2 / L)
    (hR : 0 ≤ R) {x : EuclideanSpace ℝ (Fin d)}
    (hbound : ‖projGradMap X hXne hXclosed hXconv f γ x‖ ≤ Real.sqrt 2 * μ * R / 4) :
    ‖x - xStar‖ ^ 2 ≤ R ^ 2 / 2 := by
  have hdist := norm_sub_opt_le_projGradMap hXne hXclosed hXconv hf hxStar hmin hγ_pos hγ_le x
  have hmu0 : μ ≠ 0 := hf.mu_pos.ne'
  have hrhs_le : ‖x - xStar‖ ≤ Real.sqrt 2 * R / 2 := by
    calc ‖x - xStar‖
        ≤ 2 / μ * ‖projGradMap X hXne hXclosed hXconv f γ x‖ := hdist
      _ ≤ 2 / μ * (Real.sqrt 2 * μ * R / 4) :=
          mul_le_mul_of_nonneg_left hbound (div_nonneg zero_le_two hf.mu_pos.le)
      _ = Real.sqrt 2 * R / 2 := by field_simp; ring
  have hrhs_nn : 0 ≤ Real.sqrt 2 * R / 2 :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hR) zero_le_two
  have hsq : ‖x - xStar‖ ^ 2 ≤ (Real.sqrt 2 * R / 2) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mpr hrhs_le
  have hsq_eq : (Real.sqrt 2 * R / 2) ^ 2 = R ^ 2 / 2 := by
    calc (Real.sqrt 2 * R / 2) ^ 2
        = (Real.sqrt 2) ^ 2 * R ^ 2 / 4 := by ring
      _ = 2 * R ^ 2 / 4 := by rw [Real.sq_sqrt zero_le_two]
      _ = R ^ 2 / 2 := by ring
  rwa [hsq_eq] at hsq

/-- Canonical projected-gradient squared-distance certificate at `γ = 1 / (2 * L)`: if `0 ≤ R` and
`‖projGradMapCanonical X ... L f x‖ ≤ Real.sqrt 2 * μ * R / 4`, then
`‖x - xStar‖ ^ 2 ≤ R ^ 2 / 2`. -/
theorem norm_sub_opt_sq_le_half_sq_of_projGradMapCanonical_le {μ L R : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hXconv : Convex ℝ X) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex μ L f) {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar) (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin d)}
    (hbound : ‖projGradMapCanonical X hXne hXclosed hXconv L f x‖ ≤ Real.sqrt 2 * μ * R / 4) :
    ‖x - xStar‖ ^ 2 ≤ R ^ 2 / 2 := by
  have hL : 0 < L := hf.L_pos
  have hγ_le : 1 / (2 * L) ≤ 2 / L := by rw [div_le_div_iff₀ (by positivity) hL]; linarith
  exact norm_sub_opt_sq_le_half_sq_of_projGradMap_le hXne hXclosed hXconv hf hxStar hmin
    (by positivity) hγ_le hR hbound

end ProjectedGradient

end Papers.arxiv_2610_21139
