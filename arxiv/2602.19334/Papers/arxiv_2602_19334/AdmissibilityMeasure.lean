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

public import Papers.arxiv_2602_19334.UnicycleKinematics
public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.NonautonomousStability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Gradient Flow Admissibility Measure, Closed-Form Projection Distance, and Positive Definiteness

This module formalizes the gradient flow admissibility problem, the admissibility measure
functional $J_X[V]$, the closed-form formula for the unconstrained projection distance
$\rho(x, p) = \inf_{u \in \mathbb{R}^2} \|u_1 f_1(x) + u_2 f_2(x) + p\|$ via the cross product
$f_1(x) \times f_2(x)$, the symmetric unit cube $[-1, 1]^3$, the vanishing and nonzero-scalar
invariance properties of $J_X[V]$ (including the sharp global trajectory existence requirement
and counterexample/witness on $[-1, 1]^3$), and the convexity of `ODE.IsPositiveDefiniteOn`
functions.

## Main declarations

- `Papers.arxiv_2602_19334.constrainedResidual`, `Papers.arxiv_2602_19334.rho`:
  constrained and unconstrained pointwise velocity approximation residuals.
- `Papers.arxiv_2602_19334.crossProduct_f₁_f₂`, `Papers.arxiv_2602_19334.rho_eq`,
  `Papers.arxiv_2602_19334.rho_eq_crossProduct`: Lemma 1 establishing
  $\rho(x, p) = |p_1 \sin x_3 - p_2 \cos x_3| = |\langle p, f_1(x) \times f_2(x)\rangle| /
  \|f_1(x) \times f_2(x)\|$.
- `Papers.arxiv_2602_19334.unitCube`, `Papers.arxiv_2602_19334.cubePi`,
  `Papers.arxiv_2602_19334.isClosed_unitCube`,
  `Papers.arxiv_2602_19334.zero_mem_interior_unitCube`,
  `Papers.arxiv_2602_19334.volume_unitCube`, `Papers.arxiv_2602_19334.volume_real_unitCube`:
  symmetric unit cube $[-1, 1]^3$, its closedness and interior point $0$, and its Lebesgue
  measure.
- `Papers.arxiv_2602_19334.IsGradientFlowTrajectory`,
  `Papers.arxiv_2602_19334.IsGradientFlowAdmissible`,
  `Papers.arxiv_2602_19334.admissibilityMeasure`: forward gradient flow trajectories on
  $[0, +\infty)$ (via `ODE.IsGlobalForwardODESol`), admissibility for the unicycle system,
  and $J_X[V]$.
- `Papers.arxiv_2602_19334.admissibilityMeasure_univ`,
  `Papers.arxiv_2602_19334.admissibilityMeasure_univ_smul`: closed-form formula and
  nonzero-scalar invariance when $U = \mathbb{R}^2$.
- `Papers.arxiv_2602_19334.admissibilityMeasure_eq_zero_counterexample`,
  `Papers.arxiv_2602_19334.ae_ne_zero_norm_rpow_gradient`,
  `Papers.arxiv_2602_19334.integrableOn_admissibilityMeasure_of_admissible`,
  `Papers.arxiv_2602_19334.admissibilityMeasure_eq_zero_of_admissible`,
  `Papers.arxiv_2602_19334.admissibilityMeasure_eq_zero_witness`: sharp vanishing of $J_X[V]$
  under admissibility with almost-everywhere forward trajectory existence, together with
  counterexample $V(x) = -x_2$ and witness $V(x) = x_3^2$ on $[-1, 1]^3$.
- `Papers.arxiv_2602_19334.posDef_smul_pos`,
  `Papers.arxiv_2602_19334.posDef_const_mul_pos`,
  `Papers.arxiv_2602_19334.convex_isPositiveDefiniteOn`,
  `Papers.arxiv_2602_19334.convex_contDiff_isPositiveDefiniteOn`,
  `Papers.arxiv_2602_19334.posDef_cone_witness`: positive scalar scaling closure and
  convexity of `ODE.IsPositiveDefiniteOn` functions and $C^n$ `ODE.IsPositiveDefiniteOn`
  functions on any domain $X$.

## Source correspondence

- `PCC_arxiv.tex` (`arXiv:2602.19334`):
  - Section 3 domain assumptions (line 160): `unitCube`, `isClosed_unitCube`,
    `zero_mem_interior_unitCube`.
  - Eqs. `\eqref{Gflow}`, `\eqref{J_X}` (Section 3, lines 162–177): `IsGradientFlowTrajectory`
    (via `ODE.IsGlobalForwardODESol`), `IsGradientFlowAdmissible`, `admissibilityMeasure`,
    `admissibilityMeasure_eq_zero_counterexample`,
    `integrableOn_admissibilityMeasure_of_admissible`,
    `admissibilityMeasure_eq_zero_of_admissible`, `admissibilityMeasure_eq_zero_witness`.
  - Lemma 1 (`\label{lemma_rho}`, eqs. `\eqref{rho_def}`, `\eqref{rho_form}`, `\eqref{cross_prod}`):
    `rho`, `crossProduct_f₁_f₂`, `rho_eq`, `rho_eq_crossProduct`, `rho_attained`.
  - Section 3 positive-definiteness remark (line 206): `ODE.IsPositiveDefiniteOn`,
    `posDef_smul_pos`, `posDef_const_mul_pos`, `convex_isPositiveDefiniteOn`,
    `convex_contDiff_isPositiveDefiniteOn`, `posDef_cone_witness`.
  - Section 3 scale-invariance remark (line 210): `admissibilityMeasure_univ`,
    `admissibilityMeasure_univ_smul`.

## Formalization notes

- **Forward invariance and global trajectory existence for $J_X[V] = 0$**
  (`PCC_arxiv.tex`, lines 169–177): Section 3 defines
  admissibility by quantifying over global forward solutions $\bar{x} : [0, +\infty) \to X$ of
  $\dot{\bar{x}}(t) = -\nabla V(\bar{x}(t))^\top$ remaining in $X$
  (`ODE.IsGlobalForwardODESol`), and states that if $V$ is admissible and
  $\nabla V(x) \ne 0$ almost everywhere on $X$, then $J_X[V] = 0$. When forward trajectories
  leave $X$ in finite time, admissibility holds vacuously without constraining $\nabla V(x)$:
  on $X = [-1, 1]^3$ (closed with $0 \in \mathrm{int}(X)$) with $U = \mathbb{R}^2$ (closed with
  $0 \in \mathrm{int}(U)$) and $q = 2$, $V(x) = -x_2 \in C^\infty$ has
  $\nabla V(x) = (0, -1, 0)^\top \ne 0$ everywhere and no forward trajectory remaining in $X$,
  yet $J_{[-1,1]^3}[V] \ge \cos^2 1 > 0$ (`admissibilityMeasure_eq_zero_counterexample`).
  Requiring additionally that almost every point of $X$ initiates a forward gradient flow
  trajectory in $X$ yields $J_X[V] = 0$ (`admissibilityMeasure_eq_zero_of_admissible`), witnessed
  by $V(x) = x_3^2$ (`admissibilityMeasure_eq_zero_witness`).
- **Convexity of positive definite functions**
  (`PCC_arxiv.tex`, line 206): Section 3 remarks that the set of
  positive definite functions is nonconvex in any reasonable function space (referring to the
  optimization problem of minimizing the nonconvex, singular cost $J_X[V]$ over positive definite
  $C^2$ candidates). Under the standard pointwise definition `ODE.IsPositiveDefiniteOn`
  ($V(0) = 0$ and $V(x) > 0$ for all $x \in X \setminus \{0\}$), positive definite functions—as
  well as $C^n$ positive definite functions—are closed under positive scalar multiplication
  (`posDef_smul_pos`, `posDef_const_mul_pos`) and convex combinations
  (`convex_isPositiveDefiniteOn`, `convex_contDiff_isPositiveDefiniteOn`, `posDef_cone_witness`),
  forming a convex cone.
-/

public section

namespace Papers.arxiv_2602_19334

open scoped Matrix RealInnerProductSpace
open MeasureTheory

section PointwiseDistance

/-- Pointwise constrained velocity residual
$\inf_{u \in U} \|u_1 f_1(x) + u_2 f_2(x) + p\|$ for a control constraint set
$U \subseteq \mathbb{R}^2$. -/
noncomputable def constrainedResidual
    (U : Set (EuclideanSpace ℝ (Fin 2)))
    (x p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sInf {r : ℝ | ∃ u ∈ U, ‖unicycleRHS x u + p‖ = r}

/-- Unfolding lemma for `constrainedResidual`. -/
lemma constrainedResidual_def
    (U : Set (EuclideanSpace ℝ (Fin 2)))
    (x p : EuclideanSpace ℝ (Fin 3)) :
    constrainedResidual U x p = sInf {r : ℝ | ∃ u ∈ U, ‖unicycleRHS x u + p‖ = r} := by
  rfl

/-- Unconstrained pointwise projection distance
$\rho(x, p) := \inf_{u \in \mathbb{R}^2} \|u_1 f_1(x) + u_2 f_2(x) + p\|$. -/
noncomputable def rho (x p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sInf (Set.range fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖unicycleRHS x u + p‖)

/-- Unfolding lemma for `rho`. -/
lemma rho_def (x p : EuclideanSpace ℝ (Fin 3)) :
    rho x p = sInf (Set.range fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖unicycleRHS x u + p‖) := by
  rfl

/-- When $U = \mathbb{R}^2$, `constrainedResidual Set.univ x p` coincides with `rho x p`. -/
theorem constrainedResidual_univ (x p : EuclideanSpace ℝ (Fin 3)) :
    constrainedResidual Set.univ x p = rho x p := by
  simp only [constrainedResidual, rho, Set.mem_univ, true_and]
  rfl

/-- Cross product of the unicycle control vector fields:
$f_1(x) \times f_2(x) = (\sin x_3, -\cos x_3, 0)^\top$. -/
theorem crossProduct_f₁_f₂ (x : EuclideanSpace ℝ (Fin 3)) :
    crossProduct (WithLp.ofLp (f₁ x)) (WithLp.ofLp (f₂ x)) =
      ![Real.sin (x 2), -Real.cos (x 2), 0] := by
  ext i
  fin_cases i <;>
    simp [crossProduct]

/-- The cross product $f_1(x) \times f_2(x)$ has unit Euclidean norm for every
$x \in \mathbb{R}^3$. -/
theorem norm_crossProduct_f₁_f₂ (x : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (crossProduct (WithLp.ofLp (f₁ x)) (WithLp.ofLp (f₂ x)))‖ = 1 := by
  rw [crossProduct_f₁_f₂, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, Real.sin_sq_add_cos_sq]

private lemma norm_sq_unicycleRHS_add
    (x p : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖unicycleRHS x u + p‖ ^ 2 =
      (u 0 + (p 0 * Real.cos (x 2) + p 1 * Real.sin (x 2))) ^ 2 +
        (u 1 + p 2) ^ 2 +
        (p 0 * Real.sin (x 2) - p 1 * Real.cos (x 2)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  linear_combination (u 0 ^ 2 - p 0 ^ 2 - p 1 ^ 2) * Real.sin_sq_add_cos_sq (x 2)

/-- Lower bound $|p_1 \sin x_3 - p_2 \cos x_3| \le \|u_1 f_1(x) + u_2 f_2(x) + p\|$ valid for
all $x, p \in \mathbb{R}^3$ and $u \in \mathbb{R}^2$. -/
theorem abs_le_norm_unicycleRHS_add
    (x p : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 2)) :
    |p 0 * Real.sin (x 2) - p 1 * Real.cos (x 2)| ≤ ‖unicycleRHS x u + p‖ := by
  have hsq :
      (p 0 * Real.sin (x 2) - p 1 * Real.cos (x 2)) ^ 2 ≤ ‖unicycleRHS x u + p‖ ^ 2 := by
    rw [norm_sq_unicycleRHS_add]
    nlinarith [sq_nonneg (u 0 + (p 0 * Real.cos (x 2) + p 1 * Real.sin (x 2))),
      sq_nonneg (u 1 + p 2)]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- Explicit minimizer realizing the projection distance $\rho(x, p)$ at
$u^* = (-(p_1 \cos x_3 + p_2 \sin x_3), -p_3)^\top$. -/
theorem rho_attained (x p : EuclideanSpace ℝ (Fin 3)) :
    ‖unicycleRHS x
        (WithLp.toLp 2 ![-(p 0 * Real.cos (x 2) + p 1 * Real.sin (x 2)), -p 2]) + p‖ =
      |p 0 * Real.sin (x 2) - p 1 * Real.cos (x 2)| := by
  have hsq :
      ‖unicycleRHS x
          (WithLp.toLp 2 ![-(p 0 * Real.cos (x 2) + p 1 * Real.sin (x 2)), -p 2]) + p‖ ^ 2 =
        (p 0 * Real.sin (x 2) - p 1 * Real.cos (x 2)) ^ 2 := by
    rw [norm_sq_unicycleRHS_add]
    simp
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at hsqrt

/-- Closed-form projection distance: for all $x, p \in \mathbb{R}^3$,
$\rho(x, p) = \inf_{u \in \mathbb{R}^2} \|u_1 f_1(x) + u_2 f_2(x) + p\| =
|p_1 \sin x_3 - p_2 \cos x_3|$. -/
theorem rho_eq (x p : EuclideanSpace ℝ (Fin 3)) :
    rho x p = |p 0 * Real.sin (x 2) - p 1 * Real.cos (x 2)| := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨WithLp.toLp 2
      ![-(p 0 * Real.cos (x 2) + p 1 * Real.sin (x 2)), -p 2], rho_attained x p⟩
    rintro _ ⟨u, rfl⟩
    exact norm_nonneg _
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    exact abs_le_norm_unicycleRHS_add x p u

/-- Cross-product orthogonal-projection characterization of $\rho(x, p)$:
$\rho(x, p) = |\langle p, f_1(x) \times f_2(x)\rangle| / \|f_1(x) \times f_2(x)\|$. -/
theorem rho_eq_crossProduct (x p : EuclideanSpace ℝ (Fin 3)) :
    rho x p =
      |⟪p, WithLp.toLp 2 (crossProduct (WithLp.ofLp (f₁ x)) (WithLp.ofLp (f₂ x)))⟫| /
        ‖WithLp.toLp 2 (crossProduct (WithLp.ofLp (f₁ x)) (WithLp.ofLp (f₂ x)))‖ := by
  rw [rho_eq, norm_crossProduct_f₁_f₂, div_one, crossProduct_f₁_f₂]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    sub_eq_add_neg, mul_comm]

/-- Relation between the Lie-bracket control amplitude $a_{12}(x)$ and the projection
distance $\rho(x, \nabla V(x))$: $|a_{12}(x)| = |\gamma| \rho(x, \nabla V(x))$. -/
theorem abs_controlAmplitude₁₂_eq
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    |controlAmplitude₁₂ V γ x| = |γ| * rho x (gradient V x) := by
  rw [controlAmplitude₁₂_def, rho_eq, abs_mul, abs_neg]

end PointwiseDistance

section UnitCube

/-- Symmetric unit cube $X = [-1, 1]^3 \subset \mathbb{R}^3$. -/
def unitCube : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, x i ∈ Set.Icc (-1 : ℝ) 1}

/-- Symmetric unit cube $[-1, 1]^3$ in the coordinate space `Fin 3 → ℝ`. -/
def cubePi : Set (Fin 3 → ℝ) :=
  Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1

@[simp]
lemma mem_unitCube_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ unitCube ↔ ∀ i : Fin 3, x i ∈ Set.Icc (-1 : ℝ) 1 :=
  Iff.rfl

@[simp]
lemma mem_cubePi_iff (y : Fin 3 → ℝ) :
    y ∈ cubePi ↔ ∀ i : Fin 3, y i ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.mem_univ_pi

/-- Preimage characterization identifying `unitCube` with `cubePi` under coordinate forgetting. -/
lemma unitCube_eq_preimage_cubePi :
    unitCube = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' cubePi := by
  ext x
  simp [unitCube, cubePi, Pi.le_def, forall_and]

/-- `cubePi` is Lebesgue measurable. -/
lemma measurableSet_cubePi : MeasurableSet cubePi :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- `unitCube` is Lebesgue measurable. -/
lemma measurableSet_unitCube : MeasurableSet unitCube := by
  rw [unitCube_eq_preimage_cubePi]
  exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable measurableSet_cubePi

/-- Lebesgue volume of $[-1, 1]^3$ in `Fin 3 → ℝ` is $8$. -/
lemma volume_cubePi : volume cubePi = ENNReal.ofReal 8 := by
  rw [cubePi, MeasureTheory.volume_pi_pi]
  simp only [Fin.prod_univ_three, Real.volume_Icc]
  norm_num [← ENNReal.ofReal_mul]

/-- Lebesgue volume of `unitCube` is $8$. -/
lemma volume_unitCube : volume unitCube = ENNReal.ofReal 8 := by
  rw [unitCube_eq_preimage_cubePi,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (ι := Fin 3)).measure_preimage measurableSet_cubePi.nullMeasurableSet]
  exact volume_cubePi

/-- Real-valued Lebesgue measure $\mu([-1, 1]^3) = 8$. -/
lemma volume_real_unitCube : Measure.real volume unitCube = 8 := by
  simp [Measure.real, volume_unitCube]

/-- `unitCube` is closed in $\mathbb{R}^3$. -/
theorem isClosed_unitCube : IsClosed unitCube := by
  have h :
      unitCube = ⋂ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
    ext x
    simp [unitCube]
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- The origin $0 \in \mathbb{R}^3$ lies in the interior of `unitCube`. -/
theorem zero_mem_interior_unitCube :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior unitCube := by
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2) ⊆ unitCube := by
    intro x hx i
    rw [mem_ball_zero_iff] at hx
    have hcoord : |x i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    exact abs_le.mp (by linarith)
  exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))

end UnitCube

section AdmissibilityFunctional

/-- Predicate stating that $\bar{x} : [0, +\infty) \to X$ is a forward solution of the gradient
flow system $\dot{\bar{x}}(t) = -\nabla V(\bar{x}(t))^\top$ on $[0, +\infty)$ remaining in $X$,
abbreviating `ODE.IsGlobalForwardODESol (fun y ↦ -gradient V y) X (x 0) x`. -/
public abbrev IsGradientFlowTrajectory
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (X : Set (EuclideanSpace ℝ (Fin 3)))
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ODE.IsGlobalForwardODESol (fun y ↦ -gradient V y) X (x 0) x

lemma isGradientFlowTrajectory_iff
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsGradientFlowTrajectory V X x ↔
      ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (-gradient V (x t)) (Set.Ici 0) t ∧ x t ∈ X := by
  dsimp only [IsGradientFlowTrajectory]
  rw [ODE.isGlobalForwardODESol_iff]
  exact ⟨fun ⟨_, hx_mem, hx_deriv⟩ t ht ↦ ⟨hx_deriv t ht, hx_mem t ht⟩,
    fun h ↦ ⟨rfl, fun t ht ↦ (h t ht).2, fun t ht ↦ (h t ht).1⟩⟩

/-- Predicate stating that the gradient flow of $V$ is admissible for the unicycle system
in $X$ with controls in $U$: every global forward gradient flow trajectory
(`ODE.IsGlobalForwardODESol`) $\bar{x}(t) \in X$ on $[0, +\infty)$ is realized by some control
$\bar{u} : [0, +\infty) \to U$. -/
def IsGradientFlowAdmissible
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (X : Set (EuclideanSpace ℝ (Fin 3)))
    (U : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ x : ℝ → EuclideanSpace ℝ (Fin 3), IsGradientFlowTrajectory V X x →
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ t : ℝ, 0 ≤ t → u t ∈ U) ∧ IsUnicycleTrajectory x u (Set.Ici 0)

/-- Definitional equality for `IsGradientFlowAdmissible`. -/
lemma isGradientFlowAdmissible_def
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (X : Set (EuclideanSpace ℝ (Fin 3)))
    (U : Set (EuclideanSpace ℝ (Fin 2))) :
    IsGradientFlowAdmissible V X U =
      (∀ x : ℝ → EuclideanSpace ℝ (Fin 3), IsGradientFlowTrajectory V X x →
        ∃ u : ℝ → EuclideanSpace ℝ (Fin 2),
          (∀ t : ℝ, 0 ≤ t → u t ∈ U) ∧ IsUnicycleTrajectory x u (Set.Ici 0)) := by
  rfl

/-- Logical characterization of `IsGradientFlowAdmissible`. -/
@[simp]
lemma isGradientFlowAdmissible_iff
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {U : Set (EuclideanSpace ℝ (Fin 2))} :
    IsGradientFlowAdmissible V X U ↔
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 3), IsGradientFlowTrajectory V X x →
        ∃ u : ℝ → EuclideanSpace ℝ (Fin 2),
          (∀ t : ℝ, 0 ≤ t → u t ∈ U) ∧ IsUnicycleTrajectory x u (Set.Ici 0) := by
  exact Iff.rfl

/-- Admissibility measure functional
$J_X[V] = \frac{1}{\mu(X)} \int_X \frac{\inf_{u \in U} \|u_1 f_1(x) + u_2 f_2(x) +
\nabla V(x)\|^q}{\|\nabla V(x)\|^q}\,dx$ with respect to Lebesgue volume on $\mathbb{R}^3$. -/
noncomputable def admissibilityMeasure
    (X : Set (EuclideanSpace ℝ (Fin 3))) (U : Set (EuclideanSpace ℝ (Fin 2)))
    (q : ℝ) (V : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (Measure.real volume X)⁻¹ *
    ∫ x in X, (constrainedResidual U x (gradient V x)) ^ q / ‖gradient V x‖ ^ q

/-- Unfolding lemma for `admissibilityMeasure`. -/
lemma admissibilityMeasure_def
    (X : Set (EuclideanSpace ℝ (Fin 3))) (U : Set (EuclideanSpace ℝ (Fin 2)))
    (q : ℝ) (V : EuclideanSpace ℝ (Fin 3) → ℝ) :
    admissibilityMeasure X U q V =
      (Measure.real volume X)⁻¹ *
        ∫ x in X, (constrainedResidual U x (gradient V x)) ^ q / ‖gradient V x‖ ^ q := by
  rfl

/-- Explicit closed-form formula for $J_X[V]$ in the unconstrained control case
$U = \mathbb{R}^2$, obtained by substituting the closed-form projection distance `rho_eq`. -/
theorem admissibilityMeasure_univ
    (X : Set (EuclideanSpace ℝ (Fin 3))) (q : ℝ) (V : EuclideanSpace ℝ (Fin 3) → ℝ) :
    admissibilityMeasure X Set.univ q V =
      (Measure.real volume X)⁻¹ *
        ∫ x in X,
          |gradient V x 0 * Real.sin (x 2) - gradient V x 1 * Real.cos (x 2)| ^ q /
            ‖gradient V x‖ ^ q := by
  simp only [admissibilityMeasure, constrainedResidual_univ, rho_eq]

private lemma gradient_const_mul
    {c : ℝ} (hc : c ≠ 0) (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun y ↦ c * V y) x = c • gradient V x := by
  by_cases hdiff : DifferentiableAt ℝ V x
  · have hfn : (fun y ↦ c * V y) = c • V := rfl
    rw [hfn, gradient, fderiv_const_smul hdiff, map_smul]
    rfl
  · have hndiff : ¬DifferentiableAt ℝ (fun y ↦ c * V y) x := by
      intro h
      have hV : (fun y ↦ c⁻¹ * (c * V y)) = V := by
        ext y
        simp [hc]
      exact hdiff (hV ▸ h.const_mul c⁻¹)
    simp [gradient, fderiv_zero_of_not_differentiableAt hdiff,
      fderiv_zero_of_not_differentiableAt hndiff]

/-- In the unconstrained control case $U = \mathbb{R}^2$ on a measurable domain $X$,
the admissibility measure $J_X[V]$ is invariant under multiplying $V$ by any nonzero
scalar $c \ne 0$. -/
theorem admissibilityMeasure_univ_smul
    {X : Set (EuclideanSpace ℝ (Fin 3))} (hX : MeasurableSet X) (q c : ℝ) (hc : c ≠ 0)
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) :
    admissibilityMeasure X Set.univ q (fun x ↦ c * V x) =
      admissibilityMeasure X Set.univ q V := by
  rw [admissibilityMeasure_univ, admissibilityMeasure_univ]
  congr 1
  refine setIntegral_congr_fun hX fun x _ ↦ ?_
  rw [gradient_const_mul hc, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    norm_smul, Real.norm_eq_abs]
  have hnum :
      |c * gradient V x 0 * Real.sin (x 2) - c * gradient V x 1 * Real.cos (x 2)| =
        |c| * |gradient V x 0 * Real.sin (x 2) - gradient V x 1 * Real.cos (x 2)| := by
    rw [← abs_mul]
    congr 1
    ring
  rw [hnum, Real.mul_rpow (abs_nonneg c) (abs_nonneg _),
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _)]
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos (abs_pos.mpr hc) q).ne'

private lemma gradient_neg_coord_one (x : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ -y 1) x = WithLp.toLp 2 ![0, -1, 0] := by
  have hd :
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ -y 1)
        (WithLp.toLp 2 ![0, -1, 0]) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hdual :
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 ![0, -1, 0]) =
          -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) := by
      ext y
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    rw [hdual]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.neg
  exact hd.gradient

/-- Counterexample demonstrating that forward invariance / global trajectory existence cannot be
dropped from the vanishing claim for $J_X[V]$: $X = [-1, 1]^3$ and $U = \mathbb{R}^2$ are closed
with $0 \in \mathrm{int}(X)$ and $0 \in \mathrm{int}(U)$ (matching the standing domain assumptions
of Section 3 in `PCC_arxiv.tex`, line 160), and for $q = 2$, $V(x) = -x_2$ is $C^\infty$ (hence
$C^2$) with $\nabla V(x) = (0, -1, 0)^\top \ne 0$ everywhere and has no forward gradient flow
trajectory (`ODE.IsGlobalForwardODESol`) remaining in $X$ (so `IsGradientFlowAdmissible` holds
vacuously), yet $J_{[-1,1]^3}[V] \ge \cos^2 1 > 0$. -/
theorem admissibilityMeasure_eq_zero_counterexample :
    let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ -x 1
    IsClosed unitCube ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior unitCube ∧
      IsClosed (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ContDiff ℝ ⊤ V ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), gradient V x ≠ 0) ∧
      IsGradientFlowAdmissible V unitCube Set.univ ∧
      0 < Real.cos 1 ^ 2 ∧
      Real.cos 1 ^ 2 ≤ admissibilityMeasure unitCube Set.univ 2 V ∧
      admissibilityMeasure unitCube Set.univ 2 V ≠ 0 := by
  intro V
  have hsmooth : ContDiff ℝ ⊤ V :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.neg
  have hgrad_ne : ∀ x : EuclideanSpace ℝ (Fin 3), gradient V x ≠ 0 := by
    intro x hzero
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hzero
    simp [V, gradient_neg_coord_one] at h1
  have hadm : IsGradientFlowAdmissible V unitCube Set.univ := by
    intro x htraj
    rw [isGradientFlowTrajectory_iff] at htraj
    exfalso
    have hd : ∀ t ∈ Set.Ico (0 : ℝ) 3,
        HasDerivWithinAt (fun s ↦ x s 1) 1 (Set.Ici t) t := by
      intro t ht
      have hxt := (htraj t ht.1).1
      have hproj :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t hxt
      have hval : ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) (-gradient V (x t))) = 1 := by
        simp [V, gradient_neg_coord_one]
      rw [hval] at hproj
      exact hproj.mono (Set.Ici_subset_Ici.mpr ht.1)
    have hcont : ContinuousOn (fun s ↦ x s 1) (Set.Icc 0 3) := by
      intro t ht
      have hc := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.continuousWithinAt.comp
        ((htraj t ht.1).1.continuousWithinAt) (Set.mapsTo_univ _ _)
      exact hc.mono Set.Icc_subset_Ici_self
    have heq := eq_of_has_deriv_right_eq hd
      (fun t _ ↦ ((hasDerivAt_id t).const_add (x 0 1)).hasDerivWithinAt)
      hcont ((continuous_const.add continuous_id).continuousOn)
      (by simp) 3 (Set.right_mem_Icc.mpr (by norm_num))
    simp only [id_eq] at heq
    have hx0 := (htraj 0 le_rfl).2 1
    have hx3 := (htraj 3 (by norm_num)).2 1
    simp only [Set.mem_Icc] at hx0 hx3
    linarith
  have hcos_pos : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hcos_sq_pos : 0 < Real.cos 1 ^ 2 := sq_pos_of_pos hcos_pos
  have hint_eq :
      (∫ x in unitCube,
        |gradient V x 0 * Real.sin (x 2) - gradient V x 1 * Real.cos (x 2)| ^ (2 : ℝ) /
          ‖gradient V x‖ ^ (2 : ℝ)) =
      ∫ x in unitCube, Real.cos (x 2) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_unitCube fun x _ ↦ ?_
    have hgrad : gradient V x = WithLp.toLp 2 ![0, -1, 0] := gradient_neg_coord_one x
    have hnorm : ‖WithLp.toLp (2 : ENNReal) (![0, -1, 0] : Fin 3 → ℝ)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_three]
    rw [hgrad, hnorm]
    simp [sq_abs]
  have hint_cos_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (x 2) ^ 2)
      unitCube := by
    have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) unitCube :=
      integrableOn_const (by rw [volume_unitCube]; exact ENNReal.ofReal_ne_top)
    refine hconst.mono' ?_ ?_
    · exact ((Real.continuous_cos.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).pow 2).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact Real.cos_sq_le_one (x 2)
  have hmono :
      (∫ _ in unitCube, Real.cos 1 ^ 2) ≤ ∫ x in unitCube, Real.cos (x 2) ^ 2 := by
    refine setIntegral_mono_on
      (integrableOn_const (by rw [volume_unitCube]; exact ENNReal.ofReal_ne_top))
      hint_cos_int measurableSet_unitCube fun x hx ↦ ?_
    have hx2 := hx 2
    simp only [Set.mem_Icc] at hx2
    have habs : |x 2| ≤ 1 := abs_le.mpr hx2
    have hle : Real.cos 1 ≤ Real.cos (x 2) := by
      rw [← Real.cos_abs (x 2)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_gt_three]) habs
    nlinarith [hcos_pos]
  have hconst_int : (∫ _ in unitCube, Real.cos 1 ^ 2) = 8 * Real.cos 1 ^ 2 := by
    simp [Measure.real, volume_unitCube]
  have hbound : Real.cos 1 ^ 2 ≤ admissibilityMeasure unitCube Set.univ 2 V := by
    rw [admissibilityMeasure_univ, volume_real_unitCube, hint_eq]
    linarith
  have hne : admissibilityMeasure unitCube Set.univ 2 V ≠ 0 := by linarith
  exact ⟨isClosed_unitCube, zero_mem_interior_unitCube, isClosed_univ,
    by rw [interior_univ]; exact Set.mem_univ _,
    hsmooth, hgrad_ne, hadm, hcos_sq_pos, hbound, hne⟩

/-- When $\nabla V(x) \ne 0$ almost everywhere on $X$ and $q > 0$, the denominator
$\|\nabla V(x)\|^q$ in $J_X[V]$ is nonzero almost everywhere on $X$. -/
lemma ae_ne_zero_norm_rpow_gradient
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} {X : Set (EuclideanSpace ℝ (Fin 3))} {q : ℝ}
    (hq : 0 < q) (hgrad : ∀ᵐ x ∂(volume.restrict X), gradient V x ≠ 0) :
    ∀ᵐ x ∂(volume.restrict X), ‖gradient V x‖ ^ q ≠ 0 := by
  filter_upwards [hgrad] with x hx
  exact (Real.rpow_ne_zero (norm_nonneg _) hq.ne').mpr (norm_ne_zero_iff.mpr hx)

private lemma admissibilityMeasure_integrand_ae_zero
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {q : ℝ}
    (hU : U.Nonempty) (hq : 0 < q) (hadm : IsGradientFlowAdmissible V X U)
    (hgrad : ∀ᵐ x ∂(volume.restrict X), gradient V x ≠ 0)
    (hex : ∀ᵐ x ∂(volume.restrict X),
      ∃ x_traj : ℝ → EuclideanSpace ℝ (Fin 3),
        IsGradientFlowTrajectory V X x_traj ∧ x_traj 0 = x) :
    (fun x ↦ (constrainedResidual U x (gradient V x)) ^ q / ‖gradient V x‖ ^ q)
      =ᵐ[volume.restrict X] fun _ ↦ (0 : ℝ) := by
  obtain ⟨u₀, hu₀⟩ := hU
  have hden := ae_ne_zero_norm_rpow_gradient hq hgrad
  filter_upwards [hex, hden] with x ⟨x_traj, htraj, hx0⟩ hdenx
  obtain ⟨u, huU, huTraj⟩ := hadm x_traj htraj
  rw [isUnicycleTrajectory_iff] at huTraj
  have hd1 : HasDerivWithinAt x_traj (unicycleRHS (x_traj 0) (u 0)) (Set.Ici 0) 0 :=
    huTraj 0 (Set.mem_Ici.mpr le_rfl)
  have hd2 : HasDerivWithinAt x_traj (-gradient V (x_traj 0)) (Set.Ici 0) 0 :=
    (isGradientFlowTrajectory_iff.mp htraj 0 le_rfl).1
  have heq : unicycleRHS x (u 0) + gradient V x = 0 := by
    have hclm := ((uniqueDiffOn_Ici (0 : ℝ)) 0 (Set.mem_Ici.mpr le_rfl)).eq hd1 hd2
    have huniq : unicycleRHS (x_traj 0) (u 0) = -gradient V (x_traj 0) := by
      simpa using ContinuousLinearMap.ext_iff.mp hclm 1
    rw [hx0] at huniq
    exact add_eq_zero_iff_eq_neg.mpr huniq
  have hres : constrainedResidual U x (gradient V x) = 0 := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨u 0, huU 0 le_rfl, ?_⟩
      · rintro _ ⟨v, _, rfl⟩
        exact norm_nonneg _
      · rw [heq, norm_zero]
    · refine le_csInf ⟨‖unicycleRHS x u₀ + gradient V x‖, ⟨u₀, hu₀, rfl⟩⟩ ?_
      rintro _ ⟨v, _, rfl⟩
      exact norm_nonneg _
  rw [hres, Real.zero_rpow hq.ne']
  exact (div_eq_iff hdenx).mpr (zero_mul _).symm

/-- When the gradient flow of $V$ is admissible in $X$ with nonempty control set $U$,
$\nabla V(x) \ne 0$ almost everywhere on $X$, and almost every point of $X$ initiates a forward
gradient flow trajectory in $X$, the integrand of $J_X[V]$ vanishes almost everywhere on $X$
and is therefore integrable on $X$. -/
theorem integrableOn_admissibilityMeasure_of_admissible
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {q : ℝ}
    (hU : U.Nonempty) (hq : 0 < q) (hadm : IsGradientFlowAdmissible V X U)
    (hgrad : ∀ᵐ x ∂(volume.restrict X), gradient V x ≠ 0)
    (hex : ∀ᵐ x ∂(volume.restrict X),
      ∃ x_traj : ℝ → EuclideanSpace ℝ (Fin 3),
        IsGradientFlowTrajectory V X x_traj ∧ x_traj 0 = x) :
    IntegrableOn
      (fun x ↦ (constrainedResidual U x (gradient V x)) ^ q / ‖gradient V x‖ ^ q) X :=
  integrableOn_zero.congr_fun_ae
    (admissibilityMeasure_integrand_ae_zero hU hq hadm hgrad hex).symm

/-- If $0 < \mu(X) < \infty$, $U$ is nonempty, $\nabla V(x) \ne 0$ almost everywhere on $X$,
the gradient flow of $V$ is admissible for the unicycle system in $X$ with controls in $U$, and
almost every state in $X$ initiates a forward gradient flow trajectory in $X$, then $J_X[V] = 0$
for every exponent $q > 0$. -/
theorem admissibilityMeasure_eq_zero_of_admissible
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {q : ℝ}
    (hX : 0 < Measure.real volume X) (hU : U.Nonempty) (hq : 0 < q)
    (hadm : IsGradientFlowAdmissible V X U)
    (hgrad : ∀ᵐ x ∂(volume.restrict X), gradient V x ≠ 0)
    (hex : ∀ᵐ x ∂(volume.restrict X),
      ∃ x_traj : ℝ → EuclideanSpace ℝ (Fin 3),
        IsGradientFlowTrajectory V X x_traj ∧ x_traj 0 = x) :
    admissibilityMeasure X U q V = 0 := by
  have hae := admissibilityMeasure_integrand_ae_zero hU hq hadm hgrad hex
  have hmul : admissibilityMeasure X U q V * Measure.real volume X = 0 := by
    rw [admissibilityMeasure, integral_congr_ae hae, integral_zero, mul_zero, zero_mul]
  exact (mul_eq_zero.mp hmul).resolve_right hX.ne'

private lemma gradient_coord_two_sq (x : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2 ^ 2) x =
      WithLp.toLp 2 ![0, 0, 2 * x 2] := by
  have hd :
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2 ^ 2)
        (WithLp.toLp 2 ![0, 0, 2 * x 2]) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x)
    have hdual :
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
            (WithLp.toLp 2 ![0, 0, 2 * x 2]) =
          ((2 : ℕ) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x ^ (2 - 1)) •
            EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) := by
      ext y
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
        mul_comm]
    rw [hdual]
    exact hp.pow 2
  exact hd.gradient

/-- Non-vacuity witness for `admissibilityMeasure_eq_zero_of_admissible`: on $X = [-1, 1]^3$
with $U = \mathbb{R}^2$ and $q = 2$, $V(x) = x_3^2$ is smooth with $\nabla V(x) \ne 0$ almost
everywhere on $[-1, 1]^3$, every $x \in [-1, 1]^3$ initiates the explicit forward gradient
flow trajectory $\bar{x}(t) = (x_1, x_2, x_3 e^{-2t})^\top \in [-1, 1]^3$ realized by the
angular control $u(t) = (0, -2\bar{x}_3(t))^\top$, and $J_{[-1,1]^3}[V] = 0$. -/
theorem admissibilityMeasure_eq_zero_witness :
    let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ x 2 ^ 2
    ContDiff ℝ ⊤ V ∧
      (∀ᵐ x ∂(volume.restrict unitCube), gradient V x ≠ 0) ∧
      IsGradientFlowAdmissible V unitCube Set.univ ∧
      (∀ᵐ x ∂(volume.restrict unitCube),
        ∃ x_traj : ℝ → EuclideanSpace ℝ (Fin 3),
          IsGradientFlowTrajectory V unitCube x_traj ∧ x_traj 0 = x) ∧
      0 < Measure.real volume unitCube ∧
      admissibilityMeasure unitCube Set.univ 2 V = 0 := by
  intro V
  have hsmooth : ContDiff ℝ ⊤ V :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.pow 2
  have hae_grad : ∀ᵐ x ∂(volume.restrict unitCube), gradient V x ≠ 0 := by
    refine ae_restrict_of_ae ?_
    have hnull : volume {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0} = 0 := by
      let S : Set (Fin 3 → ℝ) :=
        Set.univ.pi fun i : Fin 3 ↦ if i = 2 then ({0} : Set ℝ) else Set.univ
      have hpre :
          {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0} =
            (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' S := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, Set.mem_univ_pi]
        refine ⟨fun h i ↦ ?_, fun h ↦ by simpa using h 2⟩
        fin_cases i <;> simp [h]
      have hmeasS : MeasurableSet S := by
        refine MeasurableSet.univ_pi fun i ↦ ?_
        fin_cases i <;> simp
      rw [hpre,
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
          (ι := Fin 3)).measure_preimage hmeasS.nullMeasurableSet]
      simp [S, MeasureTheory.volume_pi_pi, Fin.prod_univ_three]
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    simp only [Set.mem_ofPred_eq, Classical.not_not] at hx
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hx
    rw [show gradient V x = WithLp.toLp 2 ![0, 0, 2 * x 2] from gradient_coord_two_sq x] at h2
    simp only [Fin.isValue, Matrix.cons_val_two, WithLp.ofLp_zero, Pi.zero_apply] at h2
    change 2 * x 2 = 0 at h2
    rw [Set.mem_ofPred_eq]
    linarith
  have hadm : IsGradientFlowAdmissible V unitCube Set.univ := by
    intro x htraj
    refine ⟨fun t ↦ WithLp.toLp 2 ![0, -2 * x t 2], fun _ _ ↦ Set.mem_univ _, ?_⟩
    rw [isUnicycleTrajectory_iff]
    intro t ht
    have hrhs : unicycleRHS (x t) (WithLp.toLp 2 ![0, -2 * x t 2]) = -gradient V (x t) := by
      rw [show gradient V (x t) = WithLp.toLp 2 ![0, 0, 2 * x t 2] from gradient_coord_two_sq (x t)]
      ext i
      fin_cases i <;> simp
    rw [hrhs]
    exact (isGradientFlowTrajectory_iff.mp htraj t ht).1
  have hex : ∀ᵐ x ∂(volume.restrict unitCube),
      ∃ x_traj : ℝ → EuclideanSpace ℝ (Fin 3),
        IsGradientFlowTrajectory V unitCube x_traj ∧ x_traj 0 = x := by
    filter_upwards [ae_restrict_mem measurableSet_unitCube] with x hx
    refine ⟨fun t ↦ WithLp.toLp 2 ![x 0, x 1, x 2 * Real.exp (-2 * t)],
      isGradientFlowTrajectory_iff.mpr fun t ht ↦ ⟨?_, ?_⟩, ?_⟩
    · have hexp :
          HasDerivAt (fun s : ℝ ↦ x 2 * Real.exp (-2 * s)) (-2 * (x 2 * Real.exp (-2 * t))) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t := by
          simpa [Function.comp_def] using
            (Real.hasDerivAt_exp (-2 * t)).comp t ((hasDerivAt_id t).const_mul (-2))
        convert h1.const_mul (x 2) using 1
        ring
      have hcoord : ∀ i : Fin 3,
          HasDerivAt
            (fun s : ℝ ↦ (![x 0, x 1, x 2 * Real.exp (-2 * s)] : Fin 3 → ℝ) i)
            ((![0, 0, -2 * (x 2 * Real.exp (-2 * t))] : Fin 3 → ℝ) i) t := by
        intro i
        fin_cases i
        · exact hasDerivAt_const t (x 0)
        · exact hasDerivAt_const t (x 1)
        · exact hexp
      have hderiv :
          HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 ![x 0, x 1, x 2 * Real.exp (-2 * s)])
            (WithLp.toLp 2 ![0, 0, -2 * (x 2 * Real.exp (-2 * t))]) t :=
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt
          |>.comp_hasDerivAt t (hasDerivAt_pi.mpr hcoord)
      have hgrad :
          -gradient V (WithLp.toLp 2 ![x 0, x 1, x 2 * Real.exp (-2 * t)]) =
            WithLp.toLp 2 ![0, 0, -2 * (x 2 * Real.exp (-2 * t))] := by
        rw [show gradient V (WithLp.toLp 2 ![x 0, x 1, x 2 * Real.exp (-2 * t)]) =
            WithLp.toLp 2 ![0, 0, 2 * (x 2 * Real.exp (-2 * t))] from
          gradient_coord_two_sq _]
        ext i
        fin_cases i <;> simp
      rw [hgrad]
      exact hderiv.hasDerivWithinAt
    · intro i
      fin_cases i
      · simpa using hx 0
      · simpa using hx 1
      · have hx2 := hx 2
        simp only [Set.mem_Icc] at hx2 ⊢
        have hexp_pos : 0 ≤ Real.exp (-2 * t) := (Real.exp_pos _).le
        have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        change -1 ≤ x 2 * Real.exp (-2 * t) ∧ x 2 * Real.exp (-2 * t) ≤ 1
        constructor <;> nlinarith
    · ext i
      fin_cases i
      · rfl
      · rfl
      · simp [Real.exp_zero]
  have hvol_pos : 0 < Measure.real volume unitCube := by
    rw [volume_real_unitCube]
    norm_num
  have hzero : admissibilityMeasure unitCube Set.univ 2 V = 0 :=
    admissibilityMeasure_eq_zero_of_admissible
      hvol_pos Set.univ_nonempty (by norm_num) hadm hae_grad hex
  exact ⟨hsmooth, hae_grad, hadm, hex, hvol_pos, hzero⟩

end AdmissibilityFunctional

section PositiveDefiniteCone

/-- Positive scalar scaling closure for `ODE.IsPositiveDefiniteOn`: if $c > 0$ and $V$ is
positive definite on $X$, then $c \cdot V$ is positive definite on $X$. -/
theorem posDef_smul_pos
    {E : Type*} [NormedAddCommGroup E] {V : E → ℝ} {X : Set E} {c : ℝ}
    (hc : 0 < c) (hV : ODE.IsPositiveDefiniteOn V X) :
    ODE.IsPositiveDefiniteOn (c • V) X := by
  rw [ODE.isPositiveDefiniteOn_iff] at hV ⊢
  refine ⟨by simp [Pi.smul_apply, smul_eq_mul, hV.1], fun x hx hx0 ↦ ?_⟩
  simpa [Pi.smul_apply, smul_eq_mul] using mul_pos hc (hV.2 x hx hx0)

/-- Pointwise scalar multiplication closure for `ODE.IsPositiveDefiniteOn`: if $c > 0$ and $V$
is positive definite on $X$, then $x \mapsto c \, V(x)$ is positive definite on $X$. -/
theorem posDef_const_mul_pos
    {E : Type*} [NormedAddCommGroup E] {V : E → ℝ} {X : Set E} {c : ℝ}
    (hc : 0 < c) (hV : ODE.IsPositiveDefiniteOn V X) :
    ODE.IsPositiveDefiniteOn (fun x ↦ c * V x) X :=
  posDef_smul_pos hc hV

/-- The set of `ODE.IsPositiveDefiniteOn` functions on any subset $X$ of a normed additive
commutative group is a convex cone (and hence convex over $\mathbb{R}$). -/
theorem convex_isPositiveDefiniteOn {E : Type*} [NormedAddCommGroup E] (X : Set E) :
    Convex ℝ {V : E → ℝ | ODE.IsPositiveDefiniteOn V X} := by
  intro V₁ hV₁ V₂ hV₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, ODE.isPositiveDefiniteOn_iff] at hV₁ hV₂ ⊢
  refine ⟨?_, fun x hx hx0 ↦ ?_⟩
  · simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hV₁.1, hV₂.1]
  · have h1 : 0 < V₁ x := hV₁.2 x hx hx0
    have h2 : 0 < V₂ x := hV₂.2 x hx hx0
    have hpos : 0 < a * V₁ x + b * V₂ x := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · rw [zero_add] at hab
        subst hab
        linarith
      · nlinarith
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hpos

/-- For any smoothness order $n \in \mathbb{N}_\omega$, the set of $C^n$
`ODE.IsPositiveDefiniteOn` functions on $X$ is convex over $\mathbb{R}$. -/
theorem convex_contDiff_isPositiveDefiniteOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : WithTop ℕ∞) (X : Set E) :
    Convex ℝ {V : E → ℝ | ContDiff ℝ n V ∧ ODE.IsPositiveDefiniteOn V X} := by
  intro V₁ hV₁ V₂ hV₂ a b ha hb hab
  refine ⟨(hV₁.1.const_smul a).add (hV₂.1.const_smul b), ?_⟩
  exact convex_isPositiveDefiniteOn X hV₁.2 hV₂.2 ha hb hab

/-- Unconditional witness exhibiting two distinct $C^\infty$ `ODE.IsPositiveDefiniteOn`
quadratic Lyapunov candidates $V_1(x) = \|x\|^2$ and
$V_2(x) = 2x_1^2 + \frac{1}{2}x_2^2 + 2x_3^2$ on $[-1, 1]^3$ whose convex combinations
$(1 - t) V_1 + t V_2$ are $C^2$ and `ODE.IsPositiveDefiniteOn` on $[-1, 1]^3$ for every
$t \in [0, 1]$. -/
theorem posDef_cone_witness :
    let V₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖ ^ 2
    let V₂ : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ 2 * x 0 ^ 2 + (1 / 2) * x 1 ^ 2 + 2 * x 2 ^ 2
    V₁ ≠ V₂ ∧
      ContDiff ℝ ⊤ V₁ ∧ ODE.IsPositiveDefiniteOn V₁ unitCube ∧
      ContDiff ℝ ⊤ V₂ ∧ ODE.IsPositiveDefiniteOn V₂ unitCube ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ContDiff ℝ 2 ((1 - t) • V₁ + t • V₂) ∧
          ODE.IsPositiveDefiniteOn ((1 - t) • V₁ + t • V₂) unitCube := by
  intro V₁ V₂
  have hV₁_eq : V₁ = fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    ext x
    simp [V₁, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hne : V₁ ≠ V₂ := by
    intro h
    have hval := congrFun h (WithLp.toLp 2 ![1, 0, 0])
    simp [hV₁_eq, V₂] at hval
  have hV₁_smooth : ContDiff ℝ ⊤ V₁ := by
    rw [hV₁_eq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.pow 2)
  have hV₁_pd : ODE.IsPositiveDefiniteOn V₁ unitCube := by
    rw [ODE.isPositiveDefiniteOn_iff]
    refine ⟨by simp [V₁], fun x _ hx0 ↦ ?_⟩
    exact sq_pos_of_pos (norm_pos_iff.mpr hx0)
  have hV₂_smooth : ContDiff ℝ ⊤ V₂ :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).const_smul (2 : ℝ)).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2).const_smul (1 / 2 : ℝ))).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.pow 2).const_smul (2 : ℝ))
  have hV₂_pd : ODE.IsPositiveDefiniteOn V₂ unitCube := by
    rw [ODE.isPositiveDefiniteOn_iff]
    refine ⟨by simp [V₂], fun x _ hx0 ↦ ?_⟩
    have hsum : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      have hnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] using hnorm
    dsimp only [V₂]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hconv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiff ℝ 2 ((1 - t) • V₁ + t • V₂) ∧
        ODE.IsPositiveDefiniteOn ((1 - t) • V₁ + t • V₂) unitCube := by
    intro t ht
    exact convex_contDiff_isPositiveDefiniteOn 2 unitCube
      ⟨hV₁_smooth.of_le (by simp), hV₁_pd⟩
      ⟨hV₂_smooth.of_le (by simp), hV₂_pd⟩
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  exact ⟨hne, hV₁_smooth, hV₁_pd, hV₂_smooth, hV₂_pd, hconv⟩

end PositiveDefiniteCone

end Papers.arxiv_2602_19334

end
