module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Victoria Grushkovskaya,
   Sebastian Eisner, "Implementation of Time-Varying Controllers for a Nonholonomic Mobile
   Robot: Experimental Studies", arXiv:2602.19334, https://arxiv.org/abs/2602.19334, DOI:
   https://doi.org/10.1007/978-3-032-32210-4_16. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Unicycle Kinematics, Lie Algebra Rank Condition, and Oscillatory Feedback Controls

This module formalizes the driftless control-affine unicycle kinematic model, its Lie bracket
and controllability matrix $\mathcal{F}(x)$ with explicit inverse $\mathcal{F}^{-1}(x)$,
the Lie Algebra Rank Condition (LARC), the gradient-flow-approximating time-varying oscillatory
feedback controllers, the sampling versus continuous-time closed-loop implementations, and the
differential-drive velocity transformation.

## Main declarations

- `Papers.arxiv_2602_19334.f₁`, `Papers.arxiv_2602_19334.f₂`,
  `Papers.arxiv_2602_19334.norm_f₁`, `Papers.arxiv_2602_19334.norm_f₂`,
  `Papers.arxiv_2602_19334.inner_f₁_f₂`: orthonormal translational and angular control
  vector fields of the unicycle on `EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2602_19334.unicycleRHS`, `Papers.arxiv_2602_19334.IsUnicycleTrajectory`,
  `Papers.arxiv_2602_19334.isUnicycleTrajectory_univ_iff`,
  `Papers.arxiv_2602_19334.IsUnicycleTrajectory.mono`: driftless control-affine unicycle
  dynamics $\dot{x} = u_1 f_1(x) + u_2 f_2(x)$ via `HasDerivWithinAt`.
- `Papers.arxiv_2602_19334.lieBracket_f₁_f₂`: explicit formula
  $[f_1, f_2](x) = (\sin x_3, -\cos x_3, 0)^\top$.
- `Papers.arxiv_2602_19334.controllabilityMatrix`,
  `Papers.arxiv_2602_19334.controllabilityMatrixInv`,
  `Papers.arxiv_2602_19334.controllabilityMatrix_inv_eq`,
  `Papers.arxiv_2602_19334.det_controllabilityMatrix`,
  `Papers.arxiv_2602_19334.larc_span`: controllability matrix $\mathcal{F}(x)$
  and its explicit inverse $\mathcal{F}^{-1}(x)$, with $\det \mathcal{F}(x) = 1$ and LARC.
- `Papers.arxiv_2602_19334.controlAmplitude`, `Papers.arxiv_2602_19334.oscillatoryControl`,
  `Papers.arxiv_2602_19334.experimental_param_sets_valid`: gradient-flow-approximating
  control amplitudes, time-varying oscillatory feedback law, and Section 4.2 parameter sets
  `(P1)`--`(P4)`.
- `Papers.arxiv_2602_19334.IsSamplingClosedLoop`,
  `Papers.arxiv_2602_19334.IsContinuousTimeClosedLoop`,
  `Papers.arxiv_2602_19334.isSamplingClosedLoop_zero_of_gradient_zero`,
  `Papers.arxiv_2602_19334.isContinuousTimeClosedLoop_zero_of_gradient_zero`,
  `Papers.arxiv_2602_19334.closedLoop_zero_witness_norm_sq`: sampling and continuous-time
  closed-loop trajectory predicates with zero-equilibrium and isotropic norm-squared witnesses.
- `Papers.arxiv_2602_19334.diffDriveUnicycleEquiv`: linear equivalence between wheel edge
  velocities $(v_l, v_r)$ and unicycle velocities $(u_1, u_2)$ for wheel track $d \ne 0$.

## Source correspondence

- `PCC_arxiv.tex` (`arXiv:2602.19334`):
  - Eq. `\eqref{uni}` (Section 2): unicycle kinematic system `unicycleRHS`, `IsUnicycleTrajectory`.
  - Eq. `\eqref{Fmatrix}` & display equations (Section 2): Lie bracket `lieBracket_f₁_f₂`,
    `controllabilityMatrix`, `controllabilityMatrixInv`, `controllabilityMatrix_inv_eq`,
    `det_controllabilityMatrix`, `larc_span`.
  - Eqs. `\eqref{velControls}`, `\eqref{a_formulas}`, `\eqref{aPot}` (Section 2):
    `controlAmplitude`, `controlAmplitude_eq_components`, `oscillatoryControl`.
  - Eqs. `\eqref{u_sampling}`, `\eqref{u_cont}` (Section 2): `IsSamplingClosedLoop`,
    `IsContinuousTimeClosedLoop`, `isSamplingClosedLoop_zero_of_gradient_zero`,
    `isContinuousTimeClosedLoop_zero_of_gradient_zero`, `closedLoop_zero_witness_norm_sq`.
  - Section 4.1 display equation: `diffDriveToUnicycle`, `diffDriveUnicycleEquiv`.
  - Section 4.2 Eqs. `(P1)`--`(P4)`: `experimental_param_sets_valid`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_19334

open scoped Matrix RealInnerProductSpace

section Kinematics

/-- Translational control vector field $f_1(x) = (\cos x_3, \sin x_3, 0)^\top$ of the
unicycle kinematic model on $\mathbb{R}^3$. -/
noncomputable def f₁ (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos (x 2), Real.sin (x 2), 0]

/-- Angular control vector field $f_2(x) = (0, 0, 1)^\top$ of the unicycle kinematic model
on $\mathbb{R}^3$. -/
noncomputable def f₂ (_x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 1]

@[simp]
lemma f₁_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    f₁ x i = (![Real.cos (x 2), Real.sin (x 2), 0] : Fin 3 → ℝ) i := by
  simp [f₁]

@[simp]
lemma f₂_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    f₂ x i = (![0, 0, 1] : Fin 3 → ℝ) i := by
  simp [f₂]

/-- The translational control vector field $f_1(x)$ has unit Euclidean norm for all
$x \in \mathbb{R}^3$. -/
theorem norm_f₁ (x : EuclideanSpace ℝ (Fin 3)) : ‖f₁ x‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, Real.cos_sq_add_sin_sq]

/-- The angular control vector field $f_2(x)$ has unit Euclidean norm for all
$x \in \mathbb{R}^3$. -/
theorem norm_f₂ (x : EuclideanSpace ℝ (Fin 3)) : ‖f₂ x‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three]

/-- The unicycle control vector fields $f_1(x)$ and $f_2(x)$ are orthogonal for all
$x \in \mathbb{R}^3$. -/
theorem inner_f₁_f₂ (x : EuclideanSpace ℝ (Fin 3)) : ⟪f₁ x, f₂ x⟫ = 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]

/-- Right-hand side $u_1 f_1(x) + u_2 f_2(x)$ of the driftless control-affine unicycle
system on $\mathbb{R}^3$. -/
noncomputable def unicycleRHS
    (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  u 0 • f₁ x + u 1 • f₂ x

@[simp]
lemma unicycleRHS_apply
    (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    unicycleRHS x u i = u 0 * f₁ x i + u 1 * f₂ x i := by
  simp [unicycleRHS]

/-- Predicate stating that $x(t)$ is a differentiable trajectory of the unicycle kinematics
driven by control $u(t)$ on the time set $s \subseteq \mathbb{R}$. -/
def IsUnicycleTrajectory
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ → EuclideanSpace ℝ (Fin 2))
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt x (unicycleRHS (x t) (u t)) s t

@[simp]
lemma isUnicycleTrajectory_iff
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s : Set ℝ} :
    IsUnicycleTrajectory x u s ↔ ∀ t ∈ s, HasDerivWithinAt x (unicycleRHS (x t) (u t)) s t :=
  Iff.rfl

/-- On all of $\mathbb{R}$, `IsUnicycleTrajectory x u Set.univ` is equivalent to the global
derivative condition `HasDerivAt x (unicycleRHS (x t) (u t)) t` for all $t \in \mathbb{R}$. -/
theorem isUnicycleTrajectory_univ_iff
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsUnicycleTrajectory x u Set.univ ↔ ∀ t, HasDerivAt x (unicycleRHS (x t) (u t)) t := by
  simp [IsUnicycleTrajectory, hasDerivWithinAt_univ]

/-- Restriction monotonicity for unicycle trajectories: any trajectory on $s_2$ restricts
to a trajectory on any subset $s_1 \subseteq s_2$. -/
theorem IsUnicycleTrajectory.mono
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s₁ s₂ : Set ℝ} (h : IsUnicycleTrajectory x u s₂) (hsub : s₁ ⊆ s₂) :
    IsUnicycleTrajectory x u s₁ :=
  fun t ht ↦ (h t (hsub ht)).mono hsub

private lemma hasFDerivAt_f₁ (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt f₁
      ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 3 ↦
          match i with
          | 0 => (-Real.sin (x 2)) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))
          | 1 => (Real.cos (x 2)) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))
          | 2 => 0)) x := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have hcoord : ∀ i : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ f₁ y i)
      (match i with
      | 0 => (-Real.sin (x 2)) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))
      | 1 => (Real.cos (x 2)) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))
      | 2 => 0) x := by
    intro i
    fin_cases i
    · exact (Real.hasDerivAt_cos (x 2)).comp_hasFDerivAt x hproj
    · exact (Real.hasDerivAt_sin (x 2)).comp_hasFDerivAt x hproj
    · exact hasFDerivAt_const (0 : ℝ) x
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp x
    (hasFDerivAt_pi.mpr hcoord)

/-- Explicit formula for the Lie bracket $[f_1, f_2](x) = (\sin x_3, -\cos x_3, 0)^\top$
of the unicycle control vector fields. -/
theorem lieBracket_f₁_f₂ (x : EuclideanSpace ℝ (Fin 3)) :
    VectorField.lieBracket ℝ f₁ f₂ x =
      WithLp.toLp 2 ![Real.sin (x 2), -Real.cos (x 2), 0] := by
  rw [VectorField.lieBracket_eq]
  dsimp only
  have hf₂ : fderiv ℝ f₂ x = 0 := by
    change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![0, 0, 1]) x = 0
    simp
  rw [(hasFDerivAt_f₁ x).fderiv, hf₂]
  ext i
  fin_cases i <;> simp

@[simp]
lemma lieBracket_f₁_f₂_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    VectorField.lieBracket ℝ f₁ f₂ x i =
      (![Real.sin (x 2), -Real.cos (x 2), 0] : Fin 3 → ℝ) i := by
  rw [lieBracket_f₁_f₂]

/-- Controllability matrix $\mathcal{F}(x) = (f_1(x), f_2(x), [f_1, f_2](x))$ formed by the
unicycle control vector fields and their Lie bracket. -/
noncomputable def controllabilityMatrix
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match j with
    | 0 => f₁ x i
    | 1 => f₂ x i
    | 2 => VectorField.lieBracket ℝ f₁ f₂ x i

/-- Explicit inverse matrix $\mathcal{F}^{-1}(x)$ of the unicycle controllability matrix. -/
noncomputable def controllabilityMatrixInv
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos (x 2), Real.sin (x 2), 0;
     0, 0, 1;
     Real.sin (x 2), -Real.cos (x 2), 0]

@[simp]
lemma controllabilityMatrix_apply (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    controllabilityMatrix x i j =
      match j with
      | 0 => f₁ x i
      | 1 => f₂ x i
      | 2 => VectorField.lieBracket ℝ f₁ f₂ x i := by
  simp only [controllabilityMatrix, Matrix.of_apply]
  fin_cases j <;> rfl

@[simp]
lemma controllabilityMatrixInv_apply (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    controllabilityMatrixInv x i j =
      (!![Real.cos (x 2), Real.sin (x 2), 0;
          0, 0, 1;
          Real.sin (x 2), -Real.cos (x 2), 0] : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  simp [controllabilityMatrixInv]

/-- Right-inverse identity $\mathcal{F}(x) \mathcal{F}^{-1}(x) = I_3$ for all
$x \in \mathbb{R}^3$. -/
theorem controllabilityMatrix_mul_inv (x : EuclideanSpace ℝ (Fin 3)) :
    controllabilityMatrix x * controllabilityMatrixInv x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination Real.sin_sq_add_cos_sq (x 2)
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq (x 2)

/-- Left-inverse identity $\mathcal{F}^{-1}(x) \mathcal{F}(x) = I_3$ for all
$x \in \mathbb{R}^3$. -/
theorem controllabilityMatrixInv_mul (x : EuclideanSpace ℝ (Fin 3)) :
    controllabilityMatrixInv x * controllabilityMatrix x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination Real.sin_sq_add_cos_sq (x 2)
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq (x 2)

/-- Determinant of the controllability matrix: $\det \mathcal{F}(x) = 1$ for all
$x \in \mathbb{R}^3$. -/
theorem det_controllabilityMatrix (x : EuclideanSpace ℝ (Fin 3)) :
    (controllabilityMatrix x).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [Fin.isValue]
  linear_combination Real.sin_sq_add_cos_sq (x 2)

/-- The controllability matrix $\mathcal{F}(x)$ is invertible (nonsingular) at every
state $x \in \mathbb{R}^3$. -/
theorem isUnit_controllabilityMatrix (x : EuclideanSpace ℝ (Fin 3)) :
    IsUnit (controllabilityMatrix x) :=
  ⟨⟨controllabilityMatrix x, controllabilityMatrixInv x,
    controllabilityMatrix_mul_inv x, controllabilityMatrixInv_mul x⟩, rfl⟩

/-- Explicit matrix inverse identity $\mathcal{F}(x)^{-1} = \mathcal{F}^{-1}(x)$ for all
$x \in \mathbb{R}^3$. -/
theorem controllabilityMatrix_inv_eq (x : EuclideanSpace ℝ (Fin 3)) :
    (controllabilityMatrix x)⁻¹ = controllabilityMatrixInv x :=
  Matrix.inv_eq_right_inv (controllabilityMatrix_mul_inv x)

/-- Lie Algebra Rank Condition (LARC):
$\mathrm{span}\{f_1(x), f_2(x), [f_1, f_2](x)\} = \mathbb{R}^3$ for every state
$x \in \mathbb{R}^3$. -/
theorem larc_span (x : EuclideanSpace ℝ (Fin 3)) :
    Submodule.span ℝ {f₁ x, f₂ x, VectorField.lieBracket ℝ f₁ f₂ x} = ⊤ := by
  rw [eq_top_iff]
  intro v _
  let c : Fin 3 → ℝ := (controllabilityMatrixInv x).mulVec (WithLp.ofLp v)
  have hcomb :
      c 0 • f₁ x + c 1 • f₂ x + c 2 • VectorField.lieBracket ℝ f₁ f₂ x = v := by
    have hmul :
        (controllabilityMatrix x).mulVec
          ((controllabilityMatrixInv x).mulVec (WithLp.ofLp v)) = WithLp.ofLp v := by
      rw [Matrix.mulVec_mulVec, controllabilityMatrix_mul_inv, Matrix.one_mulVec]
    ext i
    have hi := congr_fun hmul i
    simpa [c, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using hi
  rw [← hcomb]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

end Kinematics

section OscillatoryControllers

/-- Control amplitude vector $a(x) = (a_1(x), a_2(x), a_{12}(x))^\top =
-\gamma \mathcal{F}^{-1}(x) \nabla V(x)^\top$ associated with a potential function $V$
and gain parameter $\gamma$. -/
noncomputable def controlAmplitude
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (-γ • ((controllabilityMatrixInv x).mulVec (WithLp.ofLp (gradient V x))))

/-- First control amplitude component
$a_1(x) = -\gamma(\partial_{x_1} V(x) \cos x_3 + \partial_{x_2} V(x) \sin x_3)$. -/
noncomputable def controlAmplitude₁
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -γ * (gradient V x 0 * Real.cos (x 2) + gradient V x 1 * Real.sin (x 2))

/-- Second control amplitude component $a_2(x) = -\gamma \partial_{x_3} V(x)$. -/
noncomputable def controlAmplitude₂
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -γ * gradient V x 2

/-- Lie-bracket control amplitude component
$a_{12}(x) = -\gamma(\partial_{x_1} V(x) \sin x_3 - \partial_{x_2} V(x) \cos x_3)$. -/
noncomputable def controlAmplitude₁₂
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -γ * (gradient V x 0 * Real.sin (x 2) - gradient V x 1 * Real.cos (x 2))

lemma controlAmplitude₁_def
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    controlAmplitude₁ V γ x =
      -γ * (gradient V x 0 * Real.cos (x 2) + gradient V x 1 * Real.sin (x 2)) := by
  simp [controlAmplitude₁]

lemma controlAmplitude₂_def
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    controlAmplitude₂ V γ x = -γ * gradient V x 2 := by
  simp [controlAmplitude₂]

lemma controlAmplitude₁₂_def
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    controlAmplitude₁₂ V γ x =
      -γ * (gradient V x 0 * Real.sin (x 2) - gradient V x 1 * Real.cos (x 2)) := by
  simp [controlAmplitude₁₂]

/-- Componentwise expansion of the control amplitude vector $a(x)$. -/
theorem controlAmplitude_eq_components
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    controlAmplitude V γ x =
      WithLp.toLp 2
        ![controlAmplitude₁ V γ x, controlAmplitude₂ V γ x, controlAmplitude₁₂ V γ x] := by
  ext i
  fin_cases i <;>
    simp [controlAmplitude, controlAmplitude₁, controlAmplitude₂, controlAmplitude₁₂,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, -mul_eq_mul_left_iff] <;>
    ring

@[simp]
lemma controlAmplitude_apply_zero
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    controlAmplitude V γ x 0 = controlAmplitude₁ V γ x := by
  rw [controlAmplitude_eq_components]; rfl

@[simp]
lemma controlAmplitude_apply_one
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    controlAmplitude V γ x 1 = controlAmplitude₂ V γ x := by
  rw [controlAmplitude_eq_components]; rfl

@[simp]
lemma controlAmplitude_apply_two
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    controlAmplitude V γ x 2 = controlAmplitude₁₂ V γ x := by
  rw [controlAmplitude_eq_components]; rfl

/-- Decomposition of the scaled negative gradient $-\gamma \nabla V(x)$ in the moving frame
$\{f_1(x), f_2(x), [f_1, f_2](x)\}$:
$a_1(x) f_1(x) + a_2(x) f_2(x) + a_{12}(x) [f_1, f_2](x) = -\gamma \nabla V(x)$. -/
theorem controlAmplitude_drift_eq
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    controlAmplitude₁ V γ x • f₁ x + controlAmplitude₂ V γ x • f₂ x +
        controlAmplitude₁₂ V γ x • VectorField.lieBracket ℝ f₁ f₂ x =
      (-γ) • gradient V x := by
  ext i
  fin_cases i <;>
    simp [controlAmplitude₁, controlAmplitude₂, controlAmplitude₁₂]
  · linear_combination -γ * gradient V x 0 * Real.sin_sq_add_cos_sq (x 2)
  · linear_combination -γ * gradient V x 1 * Real.sin_sq_add_cos_sq (x 2)

/-- Time-varying oscillatory feedback control
$u^\omega(x, t) = (u_1^\omega(x, t), u_2^\omega(x, t))^\top$ for gradient flow approximation
of the unicycle system. -/
noncomputable def oscillatoryControl
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (γ ω k₁ k₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![controlAmplitude₁ V γ x +
        k₁ * Real.sqrt (ω * |controlAmplitude₁₂ V γ x|) *
          Real.sign (controlAmplitude₁₂ V γ x) * Real.cos (ω * t),
      controlAmplitude₂ V γ x +
        k₂ * Real.sqrt (ω * |controlAmplitude₁₂ V γ x|) * Real.sin (ω * t)]

@[simp]
lemma oscillatoryControl_apply_zero
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (γ ω k₁ k₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    oscillatoryControl V γ ω k₁ k₂ x t 0 =
      controlAmplitude₁ V γ x +
        k₁ * Real.sqrt (ω * |controlAmplitude₁₂ V γ x|) *
          Real.sign (controlAmplitude₁₂ V γ x) * Real.cos (ω * t) := by
  simp [oscillatoryControl]

@[simp]
lemma oscillatoryControl_apply_one
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (γ ω k₁ k₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    oscillatoryControl V γ ω k₁ k₂ x t 1 =
      controlAmplitude₂ V γ x +
        k₂ * Real.sqrt (ω * |controlAmplitude₁₂ V γ x|) * Real.sin (ω * t) := by
  simp [oscillatoryControl]

/-- Pointwise amplitude envelope bound on the translational oscillatory control
$|u_1^\omega(x, t)| \le |a_1(x)| + |k_1| \sqrt{\omega |a_{12}(x)|}$. -/
theorem oscillatoryControl_abs_zero_le
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (γ ω k₁ k₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    |oscillatoryControl V γ ω k₁ k₂ x t 0| ≤
      |controlAmplitude₁ V γ x| + |k₁| * Real.sqrt (ω * |controlAmplitude₁₂ V γ x|) := by
  rw [oscillatoryControl_apply_zero]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  have h1 : |Real.sign (controlAmplitude₁₂ V γ x)| ≤ 1 := by
    rcases lt_trichotomy (controlAmplitude₁₂ V γ x) 0 with h | h | h
    · simp [Real.sign_of_neg h]
    · simp [h]
    · simp [Real.sign_of_pos h]
  have h2 : |Real.cos (ω * t)| ≤ 1 := Real.abs_cos_le_one (ω * t)
  calc
    |k₁ * Real.sqrt (ω * |controlAmplitude₁₂ V γ x|) *
        Real.sign (controlAmplitude₁₂ V γ x) * Real.cos (ω * t)|
      = |k₁| * Real.sqrt (ω * |controlAmplitude₁₂ V γ x|) *
          |Real.sign (controlAmplitude₁₂ V γ x)| * |Real.cos (ω * t)| := by
        simp [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ |k₁| * Real.sqrt (ω * |controlAmplitude₁₂ V γ x|) * 1 * 1 := by
        gcongr
    _ = |k₁| * Real.sqrt (ω * |controlAmplitude₁₂ V γ x|) := by ring

/-- Pointwise amplitude envelope bound on the angular oscillatory control
$|u_2^\omega(x, t)| \le |a_2(x)| + |k_2| \sqrt{\omega |a_{12}(x)|}$. -/
theorem oscillatoryControl_abs_one_le
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (γ ω k₁ k₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    |oscillatoryControl V γ ω k₁ k₂ x t 1| ≤
      |controlAmplitude₂ V γ x| + |k₂| * Real.sqrt (ω * |controlAmplitude₁₂ V γ x|) := by
  rw [oscillatoryControl_apply_one]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  calc
    |k₂ * Real.sqrt (ω * |controlAmplitude₁₂ V γ x|) * Real.sin (ω * t)|
      = |k₂| * Real.sqrt (ω * |controlAmplitude₁₂ V γ x|) * |Real.sin (ω * t)| := by
        simp [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ |k₂| * Real.sqrt (ω * |controlAmplitude₁₂ V γ x|) * 1 := by
        gcongr
        exact Real.abs_sin_le_one (ω * t)
    _ = |k₂| * Real.sqrt (ω * |controlAmplitude₁₂ V γ x|) := by ring

/-- When $k_1 k_2 = 4$ and $\omega \ge 0$, the product of the oscillatory amplitudes satisfies
$(k_1 \sqrt{\omega |a_{12}(x)|}\,\mathrm{sign}(a_{12}(x))) (k_2 \sqrt{\omega |a_{12}(x)|}) =
4 \omega a_{12}(x)$, matching the Lie-bracket averaging coefficient of the controller. -/
theorem oscillatoryControl_amplitude_product
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (γ ω k₁ k₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (hω : 0 ≤ ω) (hk : k₁ * k₂ = 4) :
    (k₁ * Real.sqrt (ω * |controlAmplitude₁₂ V γ x|) * Real.sign (controlAmplitude₁₂ V γ x)) *
      (k₂ * Real.sqrt (ω * |controlAmplitude₁₂ V γ x|)) =
      4 * ω * controlAmplitude₁₂ V γ x := by
  have hnonneg : 0 ≤ ω * |controlAmplitude₁₂ V γ x| := mul_nonneg hω (abs_nonneg _)
  have hsign :
      |controlAmplitude₁₂ V γ x| * Real.sign (controlAmplitude₁₂ V γ x) =
        controlAmplitude₁₂ V γ x := by
    rcases lt_trichotomy (controlAmplitude₁₂ V γ x) 0 with h | h | h
    · rw [abs_of_neg h, Real.sign_of_neg h]; ring
    · simp [h]
    · rw [abs_of_pos h, Real.sign_of_pos h]; ring
  calc
    (k₁ * Real.sqrt (ω * |controlAmplitude₁₂ V γ x|) * Real.sign (controlAmplitude₁₂ V γ x)) *
        (k₂ * Real.sqrt (ω * |controlAmplitude₁₂ V γ x|))
      = (k₁ * k₂) *
          (Real.sqrt (ω * |controlAmplitude₁₂ V γ x|) *
            Real.sqrt (ω * |controlAmplitude₁₂ V γ x|)) *
          Real.sign (controlAmplitude₁₂ V γ x) := by ring
    _ = 4 * (ω * |controlAmplitude₁₂ V γ x|) * Real.sign (controlAmplitude₁₂ V γ x) := by
        rw [hk, Real.mul_self_sqrt hnonneg]
    _ = 4 * ω * (|controlAmplitude₁₂ V γ x| * Real.sign (controlAmplitude₁₂ V γ x)) := by ring
    _ = 4 * ω * controlAmplitude₁₂ V γ x := by rw [hsign]

/-- Predicate for the sampling-based ($\pi_\varepsilon$-solution) closed-loop implementation:
$\varepsilon > 0$, $x$ is continuous on $[0, +\infty)$, and on each sampling interval
$[j\varepsilon, (j+1)\varepsilon)$ ($j \in \mathbb{N}$), the control is held at
$u(t) = u^\omega(x(j\varepsilon), t)$ with $\omega = 2\pi / \varepsilon$ and $x$ solves the
unicycle kinematic equations on $[j\varepsilon, (j+1)\varepsilon)$. -/
def IsSamplingClosedLoop
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (γ ε k₁ k₂ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < ε ∧ ContinuousOn x (Set.Ici 0) ∧
    ∀ j : ℕ,
      (∀ t ∈ Set.Ico ((j : ℝ) * ε) (((j : ℝ) + 1) * ε),
        u t = oscillatoryControl V γ (2 * Real.pi / ε) k₁ k₂ (x ((j : ℝ) * ε)) t) ∧
      IsUnicycleTrajectory x u (Set.Ico ((j : ℝ) * ε) (((j : ℝ) + 1) * ε))

/-- Predicate for the continuous-time closed-loop implementation: $x$ solves the unicycle
kinematic equations on $[0, +\infty)$ under the feedback law $u(t) = u^\omega(x(t), t)$
for all $t \ge 0$. -/
def IsContinuousTimeClosedLoop
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (γ ω k₁ k₂ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsUnicycleTrajectory x u (Set.Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t → u t = oscillatoryControl V γ ω k₁ k₂ (x t) t

@[simp]
lemma isSamplingClosedLoop_iff
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} {γ ε k₁ k₂ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsSamplingClosedLoop V γ ε k₁ k₂ x u ↔
      0 < ε ∧ ContinuousOn x (Set.Ici 0) ∧
        ∀ j : ℕ,
          (∀ t ∈ Set.Ico ((j : ℝ) * ε) (((j : ℝ) + 1) * ε),
            u t = oscillatoryControl V γ (2 * Real.pi / ε) k₁ k₂ (x ((j : ℝ) * ε)) t) ∧
          IsUnicycleTrajectory x u (Set.Ico ((j : ℝ) * ε) (((j : ℝ) + 1) * ε)) :=
  Iff.rfl

@[simp]
lemma isContinuousTimeClosedLoop_iff
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} {γ ω k₁ k₂ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsContinuousTimeClosedLoop V γ ω k₁ k₂ x u ↔
      IsUnicycleTrajectory x u (Set.Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t → u t = oscillatoryControl V γ ω k₁ k₂ (x t) t :=
  Iff.rfl

private lemma gradient_norm_sq_zero :
    gradient (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) 0 = 0 := by
  have hfn :
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) =
        fun x ↦ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    ext x; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  have hcoord : ∀ i : Fin 3,
      HasFDerivAt (𝕜 := ℝ) (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i ^ 2) 0 0 := fun i ↦ by
    have hp : HasFDerivAt (𝕜 := ℝ) (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := 0)
    have hmul : HasFDerivAt (𝕜 := ℝ) (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i * x i) 0 0 :=
      (hp.mul hp).congr_fderiv (by simp)
    simpa only [← pow_two] using hmul
  have hfderiv : HasFDerivAt (𝕜 := ℝ) (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) 0 0 := by
    rw [hfn]; exact (((hcoord 0).add (hcoord 1)).add (hcoord 2)).congr_fderiv (by simp)
  exact (hasGradientAt_iff_hasFDerivAt.mpr (by simpa using hfderiv)).gradient

private lemma oscillatoryControl_zero_of_gradient_zero
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} (hV : gradient V 0 = 0)
    (γ ω k₁ k₂ t : ℝ) :
    oscillatoryControl V γ ω k₁ k₂ 0 t = 0 := by
  have ha1 : controlAmplitude₁ V γ 0 = 0 := by simp [controlAmplitude₁, hV]
  have ha2 : controlAmplitude₂ V γ 0 = 0 := by simp [controlAmplitude₂, hV]
  have ha12 : controlAmplitude₁₂ V γ 0 = 0 := by simp [controlAmplitude₁₂, hV]
  ext i; fin_cases i
  · simp [oscillatoryControl_apply_zero, ha1, ha12]
  · simp [oscillatoryControl_apply_one, ha2, ha12]

private lemma isUnicycleTrajectory_zero (s : Set ℝ) :
    IsUnicycleTrajectory (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 3)))
      (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) s := by
  intro t _
  have hrhs : unicycleRHS (0 : EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    simp [unicycleRHS]
  rw [hrhs]
  exact hasDerivWithinAt_const t s (0 : EuclideanSpace ℝ (Fin 3))

/-- Equilibrium property for the sampling-based closed-loop implementation: if
$\nabla V(0) = 0$ and $\varepsilon > 0$, then the zero state and zero control form a sampling
closed-loop trajectory for any $\gamma, k_1, k_2 \in \mathbb{R}$. -/
theorem isSamplingClosedLoop_zero_of_gradient_zero
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} (hV : gradient V 0 = 0) (γ ε k₁ k₂ : ℝ)
    (hε : 0 < ε) :
    IsSamplingClosedLoop V γ ε k₁ k₂ (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨hε, continuousOn_const, fun j ↦ ⟨fun t _ ↦ ?_, isUnicycleTrajectory_zero _⟩⟩
  exact (oscillatoryControl_zero_of_gradient_zero hV γ (2 * Real.pi / ε) k₁ k₂ t).symm

/-- Equilibrium property for the continuous-time closed-loop implementation: if
$\nabla V(0) = 0$, then the zero state and zero control form a continuous-time closed-loop
trajectory for any $\gamma, \omega, k_1, k_2 \in \mathbb{R}$. -/
theorem isContinuousTimeClosedLoop_zero_of_gradient_zero
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} (hV : gradient V 0 = 0) (γ ω k₁ k₂ : ℝ) :
    IsContinuousTimeClosedLoop V γ ω k₁ k₂ (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨isUnicycleTrajectory_zero _, fun t _ ↦ ?_⟩
  exact (oscillatoryControl_zero_of_gradient_zero hV γ ω k₁ k₂ t).symm

/-- Unconditional non-vacuity witness for both `IsSamplingClosedLoop` and
`IsContinuousTimeClosedLoop` at the zero equilibrium using the isotropic quadratic
potential $V(x) = \|x\|^2$ and experimental parameter set `(P1)`
$(\gamma, \varepsilon, \omega, k_1, k_2) = (0.05, 1, 2\pi, 0.5, 8)$. -/
theorem closedLoop_zero_witness_norm_sq :
    IsSamplingClosedLoop (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2)
        0.05 1 0.5 8 (fun _ ↦ 0) (fun _ ↦ 0) ∧
      IsContinuousTimeClosedLoop (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2)
        0.05 (2 * Real.pi) 0.5 8 (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨isSamplingClosedLoop_zero_of_gradient_zero gradient_norm_sq_zero 0.05 1 0.5 8
      (by norm_num : (0 : ℝ) < 1),
    isContinuousTimeClosedLoop_zero_of_gradient_zero
      gradient_norm_sq_zero 0.05 (2 * Real.pi) 0.5 8⟩

/-- Verification that the four experimental parameter sets $(P1)$--$(P4)$ in Section 4.2,
given as triples $(\alpha, k_1, k_2)$ — $(1, 0.5, 8)$, $(1, 1/\sqrt{2}, 4\sqrt{2})$,
$(4, 0.5, 8)$, and $(10, 0.5, 8)$ — satisfy $k_1 k_2 = 4$, $0 < k_1 < k_2$, and
$1 \le \alpha$. -/
theorem experimental_param_sets_valid :
    ∀ α k₁ k₂ : ℝ,
      (α, k₁, k₂) ∈
        ({(1, 0.5, 8), (1, 1 / Real.sqrt 2, 4 * Real.sqrt 2),
          (4, 0.5, 8), (10, 0.5, 8)} : Set (ℝ × ℝ × ℝ)) →
      k₁ * k₂ = 4 ∧ 0 < k₁ ∧ k₁ < k₂ ∧ 1 ≤ α := by
  intro α k₁ k₂ hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · norm_num
  · have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
    refine ⟨by field_simp, by positivity, ?_, by norm_num⟩
    rw [div_lt_iff₀ hsqrt_pos]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · norm_num
  · norm_num

end OscillatoryControllers

section DifferentialDrive

/-- Linear map sending left and right wheel edge velocities $(v_l, v_r)$ of a
differential-drive robot with wheel track $d$ to unicycle translational and angular
velocities $(u_1, u_2) = ((v_r + v_l)/2, (v_r - v_l)/d)$. -/
noncomputable def diffDriveToUnicycle (d : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![(v 1 + v 0) / 2, (v 1 - v 0) / d]
  map_add' v w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Inverse linear map sending unicycle velocities $(u_1, u_2)$ to left and right wheel
edge velocities $(v_l, v_r) = (u_1 - \frac{d}{2} u_2, u_1 + \frac{d}{2} u_2)$. -/
noncomputable def unicycleToDiffDrive (d : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := WithLp.toLp 2 ![u 0 - d / 2 * u 1, u 0 + d / 2 * u 1]
  map_add' u w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c u := by
    ext i
    fin_cases i <;> simp <;> ring

@[simp]
lemma diffDriveToUnicycle_apply (d : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    diffDriveToUnicycle d v i = (![(v 1 + v 0) / 2, (v 1 - v 0) / d] : Fin 2 → ℝ) i := by
  simp [diffDriveToUnicycle]

@[simp]
lemma unicycleToDiffDrive_apply (d : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    unicycleToDiffDrive d u i = (![u 0 - d / 2 * u 1, u 0 + d / 2 * u 1] : Fin 2 → ℝ) i := by
  simp [unicycleToDiffDrive]

/-- For nonzero wheel track $d \ne 0$, the differential-drive velocity transformation is a
linear isomorphism between $(v_l, v_r) \in \mathbb{R}^2$ and $(u_1, u_2) \in \mathbb{R}^2$. -/
noncomputable def diffDriveUnicycleEquiv {d : ℝ} (hd : d ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.ofLinearMap (diffDriveToUnicycle d) (unicycleToDiffDrive d)
    (by
      ext u i
      fin_cases i
      · simp
      · simp; field_simp [hd]; ring)
    (by
      ext v i
      fin_cases i
      · simp; field_simp [hd]; ring
      · simp; field_simp [hd]; ring)

lemma diffDriveUnicycleEquiv_toLinearMap {d : ℝ} (hd : d ≠ 0) :
    (diffDriveUnicycleEquiv hd : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      diffDriveToUnicycle d := by
  rfl

lemma diffDriveUnicycleEquiv_symm_toLinearMap {d : ℝ} (hd : d ≠ 0) :
    ((diffDriveUnicycleEquiv hd).symm :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      unicycleToDiffDrive d := by
  rfl

@[simp]
lemma diffDriveUnicycleEquiv_apply {d : ℝ} (hd : d ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    diffDriveUnicycleEquiv hd v = diffDriveToUnicycle d v := by
  rfl

@[simp]
lemma diffDriveUnicycleEquiv_symm_apply {d : ℝ} (hd : d ≠ 0) (u : EuclideanSpace ℝ (Fin 2)) :
    (diffDriveUnicycleEquiv hd).symm u = unicycleToDiffDrive d u := by
  rfl

end DifferentialDrive

end Papers.arxiv_2602_19334

end
