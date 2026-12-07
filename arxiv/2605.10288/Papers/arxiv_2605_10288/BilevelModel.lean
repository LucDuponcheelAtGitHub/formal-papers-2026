module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hengrui Zhang, Boao Kong, Engao Zhang, and Kun Yuan, "BROS: Bias-Corrected Randomized
   Subspaces for Memory-Efficient Single-Loop Bilevel Optimization", arXiv:2605.10288 (v2),
   https://arxiv.org/abs/2605.10288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity

/-!
# Three-Level Bilevel Optimization Model and Smoothness Structure

This module formalizes the three-level bilevel optimization formulation (Section 2.1), the
product-space smoothness and lower-level strong-convexity structure (Assumption 1 and
Assumption 4), partial Fréchet derivatives and $L^2$ product-space bridges, componentwise
Lipschitz gradient estimates, unique global minimizer characterizations for the lower-level
minimizer $Y^*(x)$ and auxiliary linear-system solution $Z^*(x)$, inverse lower-Hessian operator
bounds and resolvent Lipschitz estimates, and a coupled quadratic bilevel model from
*BROS: Bias-Corrected Randomized Subspaces for Memory-Efficient Single-Loop Bilevel Optimization*
(`arXiv:2605.10288v2`).

All definitions and theorems are formulated on arbitrary real inner product spaces `X` and `Y`,
which specialize directly to Euclidean upper spaces `EuclideanSpace ℝ (Fin d_x)` and multilayer
matrix-block Frobenius spaces `PiLp 2 (fun ℓ : Fin L ↦ Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ)`.

## Main declarations

* `Papers.arxiv_2605_10288.BilevelSmoothModel`: bundled differentiable bilevel objectives
  $f, g : X \times Y \to \mathbb{R}$, partial gradients, lower Hessian $\mathcal{H}(x, Y)$, mixed
  Jacobians $\mathcal{J}(x, Y) = \nabla^2_{x Y} g(x, Y)$ and $\nabla^2_{Y x} g(x, Y)$, lower-level
  minimizer $Y^*(x)$, and smoothness/curvature constants
  $(\mu_g, L_{f,0}, L_{f,1}, L_{g,1}, L_{g,2})$.
* `BilevelSmoothModel.LMax`, `BilevelSmoothModel.kappa`: condition constants
  $L_{\max} := \max\{L_{f,0}, L_{f,1}, L_{g,1}, L_{g,2}\}$ and $\kappa := L_{\max} / \mu_g$.
* `BilevelSmoothModel.auxQuadraticObj`, `BilevelSmoothModel.ZStar`,
  `BilevelSmoothModel.hessGYY_ZStar`, `BilevelSmoothModel.bilevelObj`,
  `BilevelSmoothModel.fullSpaceDirY`, `BilevelSmoothModel.fullSpaceDirZ`,
  `BilevelSmoothModel.fullSpaceDirX`, `BilevelSmoothModel.hypergrad`: three-level auxiliary
  quadratic objective $h(x, Y, Z)$, auxiliary solution $Z^*(x)$, bilevel objective
  $\Phi(x) = f(x, Y^*(x))$, full-space directions $(D_Y, D_Z, D_x)$, and exact hypergradient
  $\nabla \Phi(x)$.
* `BilevelSmoothModel.isMinOn_g_YStar`, `BilevelSmoothModel.isMinOn_g_iff_eq_YStar`,
  `BilevelSmoothModel.isMinOn_auxQuadraticObj_ZStar`,
  `BilevelSmoothModel.isMinOn_auxQuadraticObj_iff_eq_ZStar`: unique global minimizer
  characterizations for $Y^*(x)$ and $Z^*(x)$.
* `BilevelSmoothModel.hessGYYInv_selfAdjoint`, `BilevelSmoothModel.norm_hessGYYInv_apply_le`,
  `BilevelSmoothModel.norm_hessGYYInv_le`, `BilevelSmoothModel.hessGYYInv_sub_apply`,
  `BilevelSmoothModel.norm_hessGYYInv_sub_le`: self-adjointness, operator norm bound, and
  resolvent Lipschitz estimate for $\mathcal{H}(x, y)^{-1}$.
* `quadraticCoupledBilevelModel`: concrete non-degenerate coupled quadratic instantiation of
  `BilevelSmoothModel`.

## Source correspondence

* Section 2.1:
  `BilevelSmoothModel.auxQuadraticObj`, `BilevelSmoothModel.ZStar`,
  `BilevelSmoothModel.hessGYY_ZStar`, `BilevelSmoothModel.bilevelObj`,
  `BilevelSmoothModel.fullSpaceDirY`, `BilevelSmoothModel.fullSpaceDirZ`,
  `BilevelSmoothModel.fullSpaceDirX`, `BilevelSmoothModel.hypergrad`,
  `BilevelSmoothModel.isMinOn_g_YStar`, `BilevelSmoothModel.isMinOn_g_iff_eq_YStar`,
  `BilevelSmoothModel.isMinOn_auxQuadraticObj_ZStar`,
  `BilevelSmoothModel.isMinOn_auxQuadraticObj_iff_eq_ZStar`.
* Assumption 1 and Assumption 4:
  `BilevelSmoothModel`, `BilevelSmoothModel.LMax`, `BilevelSmoothModel.kappa`.
* Appendix C.1 auxiliary identities:
  `BilevelSmoothModel.ZStar`, `BilevelSmoothModel.hypergrad`,
  `BilevelSmoothModel.hessGYYInv_selfAdjoint`, `BilevelSmoothModel.norm_hessGYYInv_apply_le`,
  `BilevelSmoothModel.norm_hessGYYInv_le`, `BilevelSmoothModel.hessGYYInv_sub_apply`,
  `BilevelSmoothModel.norm_hessGYYInv_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_10288

/-! ### 1. Three-Level Bilevel Smooth Model -/

section Model

variable (X Y : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Bundled differentiable bilevel optimization problem on real inner product spaces `X` and `Y`:
* Upper- and lower-level objectives `f, g : X × Y → ℝ` with partial gradients `gradFX`, `gradFY`,
  `gradGX`, `gradGY`.
* Lower-level Hessian operator `hessGYY` ($\mathcal{H}(x, y) = \nabla^2_{YY} g(x, y)$) with
  inverse `hessGYYInv`, and mixed Jacobian operators `jacGXY` ($\mathcal{J}(x, y) =
  \nabla^2_{x Y} g(x, y)$) and `jacGYX` ($\nabla^2_{Y x} g(x, y)$) linked by the adjoint relation
  `⟪jacGYX x y u, w⟫ = ⟪u, jacGXY x y w⟫`.
* Lower-level minimizer map `YStar : X → Y` satisfying `gradGY x (YStar x) = 0`.
* Positive smoothness, boundedness, and strong-convexity constants
  `μ_g, L_f0, L_f1, L_g1, L_g2 > 0`. -/
structure BilevelSmoothModel where
  /-- Upper-level objective $f : X \times Y \to \mathbb{R}$. -/
  f : X × Y → ℝ
  /-- Lower-level objective $g : X \times Y \to \mathbb{R}$. -/
  g : X × Y → ℝ
  /-- Partial gradient $\nabla_x f(x, y)$ with respect to the upper variable $x$. -/
  gradFX : X → Y → X
  /-- Partial gradient $\nabla_Y f(x, y)$ with respect to the lower variable $y$. -/
  gradFY : X → Y → Y
  /-- Partial gradient $\nabla_x g(x, y)$ with respect to the upper variable $x$. -/
  gradGX : X → Y → X
  /-- Partial gradient $\nabla_Y g(x, y)$ with respect to the lower variable $y$. -/
  gradGY : X → Y → Y
  /-- Second-order partial Hessian operator $\mathcal{H}(x, y) = \nabla^2_{YY} g(x, y)$. -/
  hessGYY : X → Y → (Y →L[ℝ] Y)
  /-- Inverse lower-level Hessian operator $\mathcal{H}(x, y)^{-1}$. -/
  hessGYYInv : X → Y → (Y →L[ℝ] Y)
  /-- Mixed Jacobian operator $\mathcal{J}(x, y) = \nabla^2_{x Y} g(x, y) : Y \to_L X$. -/
  jacGXY : X → Y → (Y →L[ℝ] X)
  /-- Mixed Jacobian operator $\nabla^2_{Y x} g(x, y) : X \to_L Y$. -/
  jacGYX : X → Y → (X →L[ℝ] Y)
  /-- Unique lower-level minimizer mapping $Y^*(x) = \arg\min_{y \in Y} g(x, y)$. -/
  YStar : X → Y
  /-- Lower-level strong convexity modulus $\mu_g > 0$. -/
  μ_g : ℝ
  /-- Upper-gradient bound $L_{f,0} > 0$ along the lower-level minimizer $(x, Y^*(x))$. -/
  L_f0 : ℝ
  /-- Gradient Lipschitz constant $L_{f,1} > 0$ of $f$. -/
  L_f1 : ℝ
  /-- Gradient Lipschitz constant $L_{g,1} > 0$ of $g$. -/
  L_g1 : ℝ
  /-- Hessian Lipschitz constant $L_{g,2} > 0$ of $g$. -/
  L_g2 : ℝ
  /-- Positivity of $\mu_g$. -/
  μ_g_pos : 0 < μ_g
  /-- Positivity of $L_{f,0}$. -/
  L_f0_pos : 0 < L_f0
  /-- Positivity of $L_{f,1}$. -/
  L_f1_pos : 0 < L_f1
  /-- Positivity of $L_{g,1}$. -/
  L_g1_pos : 0 < L_g1
  /-- Positivity of $L_{g,2}$. -/
  L_g2_pos : 0 < L_g2
  /-- Joint Fréchet differentiability of $f$ at every $(x, y)$. -/
  hasFDerivAt_f : ∀ (x : X) (y : Y),
    HasFDerivAt f ((innerSL ℝ (gradFX x y)).coprod (innerSL ℝ (gradFY x y))) (x, y)
  /-- Joint Fréchet differentiability of $g$ at every $(x, y)$. -/
  hasFDerivAt_g : ∀ (x : X) (y : Y),
    HasFDerivAt g ((innerSL ℝ (gradGX x y)).coprod (innerSL ℝ (gradGY x y))) (x, y)
  /-- Self-adjointness of the lower Hessian $\mathcal{H}(x, y)$ on $Y$. -/
  hessGYY_selfAdjoint : ∀ (x : X) (y u v : Y),
    ⟪hessGYY x y u, v⟫ = ⟪u, hessGYY x y v⟫
  /-- Adjoint relation $\langle \nabla^2_{Y x} g(x, y)[u], w \rangle =
  \langle u, \mathcal{J}(x, y)[w] \rangle$. -/
  inner_jacGYX_eq_inner_jacGXY : ∀ (x : X) (y : Y) (u : X) (w : Y),
    ⟪jacGYX x y u, w⟫ = ⟪u, jacGXY x y w⟫
  /-- Joint Fréchet derivative of $(x, y) \mapsto \nabla_Y g(x, y)$. -/
  hasFDerivAt_gradGY_joint : ∀ (x : X) (y : Y),
    HasFDerivAt (fun p : X × Y ↦ gradGY p.1 p.2)
      ((jacGYX x y).coprod (hessGYY x y)) (x, y)
  /-- $L_{f,1}$-Lipschitz continuity of $\nabla f$ in the product $L^2$ norm. -/
  lipschitz_gradF : ∀ (x₁ x₂ : X) (y₁ y₂ : Y),
    ‖gradFX x₁ y₁ - gradFX x₂ y₂‖ ^ 2 + ‖gradFY x₁ y₁ - gradFY x₂ y₂‖ ^ 2 ≤
      L_f1 ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)
  /-- $L_{g,1}$-Lipschitz continuity of $\nabla g$ in the product $L^2$ norm. -/
  lipschitz_gradG : ∀ (x₁ x₂ : X) (y₁ y₂ : Y),
    ‖gradGX x₁ y₁ - gradGX x₂ y₂‖ ^ 2 + ‖gradGY x₁ y₁ - gradGY x₂ y₂‖ ^ 2 ≤
      L_g1 ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)
  /-- Operator norm bound $\|\mathcal{H}(x, y)\| \le L_{g,1}$. -/
  norm_hessGYY_le : ∀ (x : X) (y : Y), ‖hessGYY x y‖ ≤ L_g1
  /-- Operator norm bound $\|\mathcal{J}(x, y)\| \le L_{g,1}$. -/
  norm_jacGXY_le : ∀ (x : X) (y : Y), ‖jacGXY x y‖ ≤ L_g1
  /-- $L_{g,2}$-Lipschitz continuity of $\mathcal{H}(x, y)$ in the product $L^2$ norm. -/
  lipschitz_hessGYY : ∀ (x₁ x₂ : X) (y₁ y₂ : Y),
    ‖hessGYY x₁ y₁ - hessGYY x₂ y₂‖ ≤
      L_g2 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)
  /-- $L_{g,2}$-Lipschitz continuity of $\mathcal{J}(x, y)$ in the product $L^2$ norm. -/
  lipschitz_jacGXY : ∀ (x₁ x₂ : X) (y₁ y₂ : Y),
    ‖jacGXY x₁ y₁ - jacGXY x₂ y₂‖ ≤
      L_g2 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)
  /-- First-order stationarity of the lower-level minimizer $Y^*(x)$. -/
  gradGY_YStar : ∀ x : X, gradGY x (YStar x) = 0
  /-- Uniform bound $\|\nabla_Y f(x, Y^*(x))\| \le L_{f,0}$. -/
  norm_gradFY_YStar_le : ∀ x : X, ‖gradFY x (YStar x)‖ ≤ L_f0
  /-- Lower-level $\mu_g$-strong convexity inequality for $y \mapsto g(x, y)$. -/
  strongConvex_g : ∀ (x : X) (y₁ y₂ : Y),
    g (x, y₁) + ⟪gradGY x y₁, y₂ - y₁⟫ + (μ_g / 2) * ‖y₂ - y₁‖ ^ 2 ≤ g (x, y₂)
  /-- Uniform positive definiteness $\langle w, \mathcal{H}(x, y)[w] \rangle \ge \mu_g \|w\|^2$. -/
  hessGYY_coercive : ∀ (x : X) (y w : Y), μ_g * ‖w‖ ^ 2 ≤ ⟪w, hessGYY x y w⟫
  /-- Right inverse identity $\mathcal{H}(x, y)[\mathcal{H}(x, y)^{-1}[w]] = w$. -/
  hessGYY_hessGYYInv : ∀ (x : X) (y w : Y), hessGYY x y (hessGYYInv x y w) = w
  /-- Left inverse identity $\mathcal{H}(x, y)^{-1}[\mathcal{H}(x, y)[w]] = w$. -/
  hessGYYInv_hessGYY : ∀ (x : X) (y w : Y), hessGYYInv x y (hessGYY x y w) = w

end Model

namespace BilevelSmoothModel

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (M : BilevelSmoothModel X Y)

/-! ### 2. Condition Constants, Auxiliary Objective, and Full-Space Directions

Source: Section 2.1. -/

/-- Maximum Lipschitz and gradient bound constant
$L_{\max} := \max\{L_{f,0}, L_{f,1}, L_{g,1}, L_{g,2}\}$. -/
def LMax : ℝ := max (max M.L_f0 M.L_f1) (max M.L_g1 M.L_g2)

/-- Definitional unfolding of `LMax`. -/
theorem LMax_def : M.LMax = max (max M.L_f0 M.L_f1) (max M.L_g1 M.L_g2) := rfl

/-- $L_{f,0} \le L_{\max}$. -/
theorem L_f0_le_LMax : M.L_f0 ≤ M.LMax := (le_max_left _ _).trans (le_max_left _ _)

/-- $L_{f,1} \le L_{\max}$. -/
theorem L_f1_le_LMax : M.L_f1 ≤ M.LMax := (le_max_right _ _).trans (le_max_left _ _)

/-- $L_{g,1} \le L_{\max}$. -/
theorem L_g1_le_LMax : M.L_g1 ≤ M.LMax := (le_max_left _ _).trans (le_max_right _ _)

/-- $L_{g,2} \le L_{\max}$. -/
theorem L_g2_le_LMax : M.L_g2 ≤ M.LMax := (le_max_right _ _).trans (le_max_right _ _)

/-- Positivity of $L_{\max}$. -/
theorem LMax_pos : 0 < M.LMax := M.L_f0_pos.trans_le M.L_f0_le_LMax

/-- Bilevel condition number $\kappa := L_{\max} / \mu_g$. -/
def kappa : ℝ := M.LMax / M.μ_g

/-- Definitional unfolding of `kappa`. -/
theorem kappa_def : M.kappa = M.LMax / M.μ_g := rfl

/-- Positivity of $\kappa$. -/
theorem kappa_pos : 0 < M.kappa := div_pos M.LMax_pos M.μ_g_pos

/-- Auxiliary quadratic objective
$h(x, y, z) := \frac{1}{2} \langle z, \mathcal{H}(x, y)[z] \rangle -
\langle z, \nabla_Y f(x, y) \rangle$. -/
def auxQuadraticObj (x : X) (y z : Y) : ℝ :=
  (1 / 2 : ℝ) * ⟪z, M.hessGYY x y z⟫ - ⟪z, M.gradFY x y⟫

/-- Definitional unfolding of `auxQuadraticObj`. -/
theorem auxQuadraticObj_def (x : X) (y z : Y) :
    M.auxQuadraticObj x y z = (1 / 2 : ℝ) * ⟪z, M.hessGYY x y z⟫ - ⟪z, M.gradFY x y⟫ := rfl

@[simp, grind =]
theorem auxQuadraticObj_zero (x : X) (y : Y) : M.auxQuadraticObj x y 0 = 0 := by
  simp [auxQuadraticObj_def]

/-- Exact auxiliary linear-system solution
$Z^*(x) := \mathcal{H}(x, Y^*(x))^{-1}[\nabla_Y f(x, Y^*(x))]$. -/
def ZStar (x : X) : Y := M.hessGYYInv x (M.YStar x) (M.gradFY x (M.YStar x))

/-- Definitional unfolding of `ZStar`. -/
theorem ZStar_def (x : X) :
    M.ZStar x = M.hessGYYInv x (M.YStar x) (M.gradFY x (M.YStar x)) := rfl

/-- The auxiliary solution $Z^*(x)$ solves the linear system
$\mathcal{H}(x, Y^*(x))[Z^*(x)] = \nabla_Y f(x, Y^*(x))$. -/
@[simp, grind =]
theorem hessGYY_ZStar (x : X) :
    M.hessGYY x (M.YStar x) (M.ZStar x) = M.gradFY x (M.YStar x) :=
  M.hessGYY_hessGYYInv x (M.YStar x) (M.gradFY x (M.YStar x))

/-- Upper-level bilevel objective $\Phi(x) := f(x, Y^*(x))$. -/
def bilevelObj (x : X) : ℝ := M.f (x, M.YStar x)

/-- Definitional unfolding of `bilevelObj`. -/
theorem bilevelObj_def (x : X) : M.bilevelObj x = M.f (x, M.YStar x) := rfl

/-- Full-space lower-level update direction $D_Y(x, y) := \nabla_Y g(x, y)$. -/
def fullSpaceDirY (x : X) (y : Y) : Y := M.gradGY x y

/-- Definitional unfolding of `fullSpaceDirY`. -/
theorem fullSpaceDirY_def (x : X) (y : Y) : M.fullSpaceDirY x y = M.gradGY x y := rfl

@[simp, grind =]
theorem fullSpaceDirY_YStar (x : X) : M.fullSpaceDirY x (M.YStar x) = 0 := M.gradGY_YStar x

/-- Full-space auxiliary-level update direction
$D_Z(x, y, z) := \mathcal{H}(x, y)[z] - \nabla_Y f(x, y)$. -/
def fullSpaceDirZ (x : X) (y z : Y) : Y := M.hessGYY x y z - M.gradFY x y

/-- Definitional unfolding of `fullSpaceDirZ`. -/
theorem fullSpaceDirZ_def (x : X) (y z : Y) :
    M.fullSpaceDirZ x y z = M.hessGYY x y z - M.gradFY x y := rfl

@[simp, grind =]
theorem fullSpaceDirZ_YStar_ZStar (x : X) :
    M.fullSpaceDirZ x (M.YStar x) (M.ZStar x) = 0 := by
  rw [fullSpaceDirZ_def, M.hessGYY_ZStar, sub_self]

/-- Full-space upper-level surrogate direction
$D_x(x, y, z) := \nabla_x f(x, y) - \mathcal{J}(x, y)[z]$. -/
def fullSpaceDirX (x : X) (y z : Y) : X := M.gradFX x y - M.jacGXY x y z

/-- Definitional unfolding of `fullSpaceDirX`. -/
theorem fullSpaceDirX_def (x : X) (y z : Y) :
    M.fullSpaceDirX x y z = M.gradFX x y - M.jacGXY x y z := rfl

/-- Exact hypergradient
$\nabla \Phi(x) := \nabla_x f(x, Y^*(x)) - \mathcal{J}(x, Y^*(x))[Z^*(x)]$. -/
def hypergrad (x : X) : X := M.gradFX x (M.YStar x) - M.jacGXY x (M.YStar x) (M.ZStar x)

/-- Definitional unfolding of `hypergrad`. -/
theorem hypergrad_def (x : X) :
    M.hypergrad x = M.gradFX x (M.YStar x) - M.jacGXY x (M.YStar x) (M.ZStar x) := rfl

/-- At $(Y^*(x), Z^*(x))$, the full-space upper direction equals the exact hypergradient. -/
@[simp, grind =]
theorem fullSpaceDirX_YStar_ZStar (x : X) :
    M.fullSpaceDirX x (M.YStar x) (M.ZStar x) = M.hypergrad x := rfl

/-! ### 3. Partial Derivatives and Product-Space Calculus Bridges -/

/-- Partial Fréchet derivative of $x' \mapsto f(x', y)$ at $x$. -/
theorem hasFDerivAt_f_fst (x : X) (y : Y) :
    HasFDerivAt (fun x' : X ↦ M.f (x', y)) (innerSL ℝ (M.gradFX x y)) x := by
  have h := (M.hasFDerivAt_f x y).comp x
    ((hasFDerivAt_id x : HasFDerivAt id (ContinuousLinearMap.id ℝ X) x).prodMk
      (hasFDerivAt_const y x))
  refine h.congr_fderiv ?_; ext u; simp

/-- Partial Fréchet derivative of $y' \mapsto f(x, y')$ at $y$. -/
theorem hasFDerivAt_f_snd (x : X) (y : Y) :
    HasFDerivAt (fun y' : Y ↦ M.f (x, y')) (innerSL ℝ (M.gradFY x y)) y := by
  have h := (M.hasFDerivAt_f x y).comp y
    ((hasFDerivAt_const x y).prodMk
      (hasFDerivAt_id y : HasFDerivAt id (ContinuousLinearMap.id ℝ Y) y))
  refine h.congr_fderiv ?_; ext w; simp

/-- Joint Fréchet derivative of $f$ on the $L^2$ product space `WithLp 2 (X × Y)`. -/
theorem hasFDerivAt_f_withLp (x : X) (y : Y) :
    HasFDerivAt (fun p : WithLp 2 (X × Y) ↦ M.f p.ofLp)
      (innerSL ℝ (WithLp.toLp 2 (M.gradFX x y, M.gradFY x y))) (WithLp.toLp 2 (x, y)) := by
  have heq : (fun p : WithLp 2 (X × Y) ↦ M.f p.ofLp) =
      M.f ∘ (WithLp.prodContinuousLinearEquiv 2 ℝ X Y : WithLp 2 (X × Y) →L[ℝ] X × Y) := rfl
  rw [heq]
  have h := (M.hasFDerivAt_f x y).comp (WithLp.toLp 2 (x, y))
    (WithLp.prodContinuousLinearEquiv 2 ℝ X Y : WithLp 2 (X × Y) →L[ℝ] X × Y).hasFDerivAt
  refine h.congr_fderiv ?_; ext p; simp [WithLp.prod_inner_apply]

/-- Partial Fréchet derivative of $x' \mapsto g(x', y)$ at $x$. -/
theorem hasFDerivAt_g_fst (x : X) (y : Y) :
    HasFDerivAt (fun x' : X ↦ M.g (x', y)) (innerSL ℝ (M.gradGX x y)) x := by
  have h := (M.hasFDerivAt_g x y).comp x
    ((hasFDerivAt_id x : HasFDerivAt id (ContinuousLinearMap.id ℝ X) x).prodMk
      (hasFDerivAt_const y x))
  refine h.congr_fderiv ?_; ext u; simp

/-- Partial Fréchet derivative of $y' \mapsto g(x, y')$ at $y$. -/
theorem hasFDerivAt_g_snd (x : X) (y : Y) :
    HasFDerivAt (fun y' : Y ↦ M.g (x, y')) (innerSL ℝ (M.gradGY x y)) y := by
  have h := (M.hasFDerivAt_g x y).comp y
    ((hasFDerivAt_const x y).prodMk
      (hasFDerivAt_id y : HasFDerivAt id (ContinuousLinearMap.id ℝ Y) y))
  refine h.congr_fderiv ?_; ext w; simp

/-- Joint Fréchet derivative of $g$ on the $L^2$ product space `WithLp 2 (X × Y)`. -/
theorem hasFDerivAt_g_withLp (x : X) (y : Y) :
    HasFDerivAt (fun p : WithLp 2 (X × Y) ↦ M.g p.ofLp)
      (innerSL ℝ (WithLp.toLp 2 (M.gradGX x y, M.gradGY x y))) (WithLp.toLp 2 (x, y)) := by
  have heq : (fun p : WithLp 2 (X × Y) ↦ M.g p.ofLp) =
      M.g ∘ (WithLp.prodContinuousLinearEquiv 2 ℝ X Y : WithLp 2 (X × Y) →L[ℝ] X × Y) := rfl
  rw [heq]
  have h := (M.hasFDerivAt_g x y).comp (WithLp.toLp 2 (x, y))
    (WithLp.prodContinuousLinearEquiv 2 ℝ X Y : WithLp 2 (X × Y) →L[ℝ] X × Y).hasFDerivAt
  refine h.congr_fderiv ?_; ext p; simp [WithLp.prod_inner_apply]

/-- Partial Fréchet derivative of $x' \mapsto \nabla_Y g(x', y)$ at $x$. -/
theorem hasFDerivAt_gradGY_fst (x : X) (y : Y) :
    HasFDerivAt (fun x' : X ↦ M.gradGY x' y) (M.jacGYX x y) x := by
  have h := (M.hasFDerivAt_gradGY_joint x y).comp x
    ((hasFDerivAt_id x : HasFDerivAt id (ContinuousLinearMap.id ℝ X) x).prodMk
      (hasFDerivAt_const y x))
  refine h.congr_fderiv ?_; ext u; simp

/-- Partial Fréchet derivative of $y' \mapsto \nabla_Y g(x, y')$ at $y$. -/
theorem hasFDerivAt_gradGY (x : X) (y : Y) :
    HasFDerivAt (M.gradGY x) (M.hessGYY x y) y := by
  have h := (M.hasFDerivAt_gradGY_joint x y).comp y
    ((hasFDerivAt_const x y).prodMk
      (hasFDerivAt_id y : HasFDerivAt id (ContinuousLinearMap.id ℝ Y) y))
  refine h.congr_fderiv ?_; ext w; simp

/-! ### 4. Componentwise Lipschitz Gradient Estimates -/

/-- Lipschitz bound on $\nabla_x f$ in the product $L^2$ norm. -/
theorem norm_gradFX_sub_le (x₁ x₂ : X) (y₁ y₂ : Y) :
    ‖M.gradFX x₁ y₁ - M.gradFX x₂ y₂‖ ≤
      M.L_f1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
  have := M.L_f1_pos
  have hsq : ‖M.gradFX x₁ y₁ - M.gradFX x₂ y₂‖ ^ 2 ≤
      (M.L_f1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [M.lipschitz_gradF x₁ x₂ y₁ y₂, sq_nonneg ‖M.gradFY x₁ y₁ - M.gradFY x₂ y₂‖]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- Lipschitz bound on $\nabla_Y f$ in the product $L^2$ norm. -/
theorem norm_gradFY_sub_le (x₁ x₂ : X) (y₁ y₂ : Y) :
    ‖M.gradFY x₁ y₁ - M.gradFY x₂ y₂‖ ≤
      M.L_f1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
  have := M.L_f1_pos
  have hsq : ‖M.gradFY x₁ y₁ - M.gradFY x₂ y₂‖ ^ 2 ≤
      (M.L_f1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [M.lipschitz_gradF x₁ x₂ y₁ y₂, sq_nonneg ‖M.gradFX x₁ y₁ - M.gradFX x₂ y₂‖]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- Lipschitz bound on $\nabla_x g$ in the product $L^2$ norm. -/
theorem norm_gradGX_sub_le (x₁ x₂ : X) (y₁ y₂ : Y) :
    ‖M.gradGX x₁ y₁ - M.gradGX x₂ y₂‖ ≤
      M.L_g1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
  have := M.L_g1_pos
  have hsq : ‖M.gradGX x₁ y₁ - M.gradGX x₂ y₂‖ ^ 2 ≤
      (M.L_g1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [M.lipschitz_gradG x₁ x₂ y₁ y₂, sq_nonneg ‖M.gradGY x₁ y₁ - M.gradGY x₂ y₂‖]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- Lipschitz bound on $\nabla_Y g$ in the product $L^2$ norm. -/
theorem norm_gradGY_sub_le (x₁ x₂ : X) (y₁ y₂ : Y) :
    ‖M.gradGY x₁ y₁ - M.gradGY x₂ y₂‖ ≤
      M.L_g1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
  have := M.L_g1_pos
  have hsq : ‖M.gradGY x₁ y₁ - M.gradGY x₂ y₂‖ ^ 2 ≤
      (M.L_g1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [M.lipschitz_gradG x₁ x₂ y₁ y₂, sq_nonneg ‖M.gradGX x₁ y₁ - M.gradGX x₂ y₂‖]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- Slice Lipschitz bound on $\nabla_x f(x, \cdot)$ for fixed $x$. -/
theorem norm_gradFX_sub_le_right (x : X) (y₁ y₂ : Y) :
    ‖M.gradFX x y₁ - M.gradFX x y₂‖ ≤ M.L_f1 * ‖y₁ - y₂‖ := by
  simpa [Real.sqrt_sq (norm_nonneg _)] using M.norm_gradFX_sub_le x x y₁ y₂

/-- Slice Lipschitz bound on $\nabla_Y f(x, \cdot)$ for fixed $x$. -/
theorem norm_gradFY_sub_le_right (x : X) (y₁ y₂ : Y) :
    ‖M.gradFY x y₁ - M.gradFY x y₂‖ ≤ M.L_f1 * ‖y₁ - y₂‖ := by
  simpa [Real.sqrt_sq (norm_nonneg _)] using M.norm_gradFY_sub_le x x y₁ y₂

/-- Slice Lipschitz bound on $\nabla_Y g(\cdot, y)$ for fixed $y$. -/
theorem norm_gradGY_sub_le_left (x₁ x₂ : X) (y : Y) :
    ‖M.gradGY x₁ y - M.gradGY x₂ y‖ ≤ M.L_g1 * ‖x₁ - x₂‖ := by
  simpa [Real.sqrt_sq (norm_nonneg _)] using M.norm_gradGY_sub_le x₁ x₂ y y

/-- Slice Lipschitz bound on $\nabla_Y g(x, \cdot)$ for fixed $x$. -/
theorem norm_gradGY_sub_le_right (x : X) (y₁ y₂ : Y) :
    ‖M.gradGY x y₁ - M.gradGY x y₂‖ ≤ M.L_g1 * ‖y₁ - y₂‖ := by
  simpa [Real.sqrt_sq (norm_nonneg _)] using M.norm_gradGY_sub_le x x y₁ y₂

/-- For every fixed $x : X$, the lower-level objective $y \mapsto g(x, y)$ has
$L_{g,1}$-Lipschitz gradient $\nabla_Y g(x, \cdot)$. -/
theorem hasLipschitzGrad_g_snd (x : X) :
    TauCeti.HasLipschitzGrad M.L_g1 (fun y : Y ↦ M.g (x, y)) (M.gradGY x) :=
  ⟨M.L_g1_pos.le, M.hasFDerivAt_g_snd x, M.norm_gradGY_sub_le_right x⟩

/-! ### 5. Unique Global Minimizer Characterizations for $Y^*(x)$ and $Z^*(x)$

Source: Section 2.1. -/

/-- Quadratic growth of $y \mapsto g(x, y)$ around the lower-level minimizer $Y^*(x)$. -/
theorem g_YStar_add_le (x : X) (y : Y) :
    M.g (x, M.YStar x) + (M.μ_g / 2) * ‖y - M.YStar x‖ ^ 2 ≤ M.g (x, y) := by
  have h := M.strongConvex_g x (M.YStar x) y
  rw [M.gradGY_YStar, inner_zero_left, add_zero] at h
  exact h

/-- $Y^*(x)$ is a global minimizer of $y \mapsto g(x, y)$. -/
theorem isMinOn_g_YStar (x : X) :
    IsMinOn (fun y : Y ↦ M.g (x, y)) univ (M.YStar x) := by
  rw [isMinOn_iff]
  intro y _
  have h := M.g_YStar_add_le x y
  have hpos : 0 ≤ (M.μ_g / 2) * ‖y - M.YStar x‖ ^ 2 := by
    have := M.μ_g_pos
    positivity
  linarith

/-- $Y^*(x)$ is the unique global minimizer of $y \mapsto g(x, y)$. -/
theorem isMinOn_g_iff_eq_YStar (x : X) (y : Y) :
    IsMinOn (fun y' : Y ↦ M.g (x, y')) univ y ↔ y = M.YStar x := by
  refine ⟨fun hmin ↦ ?_, fun hy ↦ hy ▸ M.isMinOn_g_YStar x⟩
  have hle : M.g (x, y) ≤ M.g (x, M.YStar x) := isMinOn_iff.1 hmin (M.YStar x) (mem_univ _)
  have hge := M.g_YStar_add_le x y
  have hμ : 0 < M.μ_g := M.μ_g_pos
  have hsq : ‖y - M.YStar x‖ ^ 2 ≤ 0 := by nlinarith
  have h0 : ‖y - M.YStar x‖ = 0 := by nlinarith [norm_nonneg (y - M.YStar x)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

/-- Exact second-order completion-of-squares identity for the auxiliary quadratic objective
$h(x, Y^*(x), z)$ around $Z^*(x)$. -/
theorem auxQuadraticObj_sub_ZStar_eq (x : X) (z : Y) :
    M.auxQuadraticObj x (M.YStar x) z - M.auxQuadraticObj x (M.YStar x) (M.ZStar x) =
      (1 / 2 : ℝ) * ⟪z - M.ZStar x, M.hessGYY x (M.YStar x) (z - M.ZStar x)⟫ := by
  simp only [auxQuadraticObj_def, ← M.hessGYY_ZStar x, map_sub, inner_sub_left, inner_sub_right]
  have hsym := M.hessGYY_selfAdjoint x (M.YStar x) (M.ZStar x) z
  have hcomm : ⟪M.ZStar x, M.hessGYY x (M.YStar x) z⟫ =
      ⟪z, M.hessGYY x (M.YStar x) (M.ZStar x)⟫ := by
    rw [← hsym, real_inner_comm]
  linarith

/-- Quadratic growth of the auxiliary quadratic objective $z \mapsto h(x, Y^*(x), z)$ around
$Z^*(x)$. -/
theorem auxQuadraticObj_ZStar_add_le (x : X) (z : Y) :
    M.auxQuadraticObj x (M.YStar x) (M.ZStar x) + (M.μ_g / 2) * ‖z - M.ZStar x‖ ^ 2 ≤
      M.auxQuadraticObj x (M.YStar x) z := by
  have hcoerc := M.hessGYY_coercive x (M.YStar x) (z - M.ZStar x)
  have heq := M.auxQuadraticObj_sub_ZStar_eq x z
  linarith

/-- $Z^*(x)$ is a global minimizer of $z \mapsto h(x, Y^*(x), z)$. -/
theorem isMinOn_auxQuadraticObj_ZStar (x : X) :
    IsMinOn (M.auxQuadraticObj x (M.YStar x)) univ (M.ZStar x) := by
  rw [isMinOn_iff]
  intro z _
  have h := M.auxQuadraticObj_ZStar_add_le x z
  have hpos : 0 ≤ (M.μ_g / 2) * ‖z - M.ZStar x‖ ^ 2 := by
    have := M.μ_g_pos
    positivity
  linarith

/-- $Z^*(x)$ is the unique global minimizer of $z \mapsto h(x, Y^*(x), z)$. -/
@[simp, grind =]
theorem isMinOn_auxQuadraticObj_iff_eq_ZStar (x : X) (z : Y) :
    IsMinOn (M.auxQuadraticObj x (M.YStar x)) univ z ↔ z = M.ZStar x := by
  refine ⟨fun hmin ↦ ?_, fun hz ↦ hz ▸ M.isMinOn_auxQuadraticObj_ZStar x⟩
  have hle : M.auxQuadraticObj x (M.YStar x) z ≤
      M.auxQuadraticObj x (M.YStar x) (M.ZStar x) := isMinOn_iff.1 hmin (M.ZStar x) (mem_univ _)
  have hge := M.auxQuadraticObj_ZStar_add_le x z
  have hμ : 0 < M.μ_g := M.μ_g_pos
  have hsq : ‖z - M.ZStar x‖ ^ 2 ≤ 0 := by nlinarith
  have h0 : ‖z - M.ZStar x‖ = 0 := by nlinarith [norm_nonneg (z - M.ZStar x)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

/-! ### 6. Inverse Lower-Hessian Properties -/

/-- The inverse lower Hessian $\mathcal{H}(x, y)^{-1}$ is self-adjoint on $Y$. -/
theorem hessGYYInv_selfAdjoint (x : X) (y u v : Y) :
    ⟪M.hessGYYInv x y u, v⟫ = ⟪u, M.hessGYYInv x y v⟫ := by
  calc ⟪M.hessGYYInv x y u, v⟫
      = ⟪M.hessGYYInv x y u, M.hessGYY x y (M.hessGYYInv x y v)⟫ := by
        rw [M.hessGYY_hessGYYInv]
    _ = ⟪M.hessGYY x y (M.hessGYYInv x y u), M.hessGYYInv x y v⟫ := by
        rw [← M.hessGYY_selfAdjoint]
    _ = ⟪u, M.hessGYYInv x y v⟫ := by
        rw [M.hessGYY_hessGYYInv]

/-- Pointwise norm bound $\|\mathcal{H}(x, y)^{-1}[w]\| \le \mu_g^{-1} \|w\|$. -/
theorem norm_hessGYYInv_apply_le (x : X) (y w : Y) :
    ‖M.hessGYYInv x y w‖ ≤ (1 / M.μ_g) * ‖w‖ := by
  set u := M.hessGYYInv x y w
  have hcoerc := M.hessGYY_coercive x y u
  rw [M.hessGYY_hessGYYInv] at hcoerc
  have hcs : ⟪u, w⟫ ≤ ‖u‖ * ‖w‖ := real_inner_le_norm u w
  have hmul : M.μ_g * ‖u‖ ^ 2 ≤ ‖w‖ * ‖u‖ := by linarith
  have hμ : 0 < M.μ_g := M.μ_g_pos
  rcases (norm_nonneg u).eq_or_lt with hu0 | hupos
  · rw [← hu0]
    positivity
  · have hle : M.μ_g * ‖u‖ ≤ ‖w‖ := le_of_mul_le_mul_right (by linarith) hupos
    rw [one_div_mul_eq_div, le_div_iff₀' hμ]
    exact hle

/-- Operator norm bound $\|\mathcal{H}(x, y)^{-1}\| \le 1 / \mu_g$. -/
theorem norm_hessGYYInv_le (x : X) (y : Y) :
    ‖M.hessGYYInv x y‖ ≤ 1 / M.μ_g := by
  have hμ : 0 < M.μ_g := M.μ_g_pos
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (M.norm_hessGYYInv_apply_le x y)

/-- Resolvent identity for the inverse lower Hessian:
$\mathcal{H}(x_1, y_1)^{-1}[w] - \mathcal{H}(x_2, y_2)^{-1}[w] =
\mathcal{H}(x_1, y_1)^{-1}[(\mathcal{H}(x_2, y_2) - \mathcal{H}(x_1, y_1))
[\mathcal{H}(x_2, y_2)^{-1}[w]]]$. -/
theorem hessGYYInv_sub_apply (x₁ x₂ : X) (y₁ y₂ w : Y) :
    (M.hessGYYInv x₁ y₁ - M.hessGYYInv x₂ y₂) w =
      M.hessGYYInv x₁ y₁
        ((M.hessGYY x₂ y₂ - M.hessGYY x₁ y₁) (M.hessGYYInv x₂ y₂ w)) := by
  simp only [sub_apply, map_sub, M.hessGYYInv_hessGYY, M.hessGYY_hessGYYInv]

/-- Resolvent Lipschitz bound for the inverse lower Hessian:
$\|\mathcal{H}(x_1, y_1)^{-1} - \mathcal{H}(x_2, y_2)^{-1}\| \le
\mu_g^{-2} \|\mathcal{H}(x_1, y_1) - \mathcal{H}(x_2, y_2)\|$. -/
theorem norm_hessGYYInv_sub_le (x₁ x₂ : X) (y₁ y₂ : Y) :
    ‖M.hessGYYInv x₁ y₁ - M.hessGYYInv x₂ y₂‖ ≤
      (1 / M.μ_g ^ 2) * ‖M.hessGYY x₁ y₁ - M.hessGYY x₂ y₂‖ := by
  have hμ : 0 < M.μ_g := M.μ_g_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [M.hessGYYInv_sub_apply]
  calc ‖M.hessGYYInv x₁ y₁
          ((M.hessGYY x₂ y₂ - M.hessGYY x₁ y₁) (M.hessGYYInv x₂ y₂ w))‖
      ≤ (1 / M.μ_g) * ‖(M.hessGYY x₂ y₂ - M.hessGYY x₁ y₁) (M.hessGYYInv x₂ y₂ w)‖ :=
        M.norm_hessGYYInv_apply_le x₁ y₁ _
    _ ≤ (1 / M.μ_g) *
          (‖M.hessGYY x₂ y₂ - M.hessGYY x₁ y₁‖ * ‖M.hessGYYInv x₂ y₂ w‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 / M.μ_g) *
          (‖M.hessGYY x₂ y₂ - M.hessGYY x₁ y₁‖ * ((1 / M.μ_g) * ‖w‖)) := by
        gcongr
        exact M.norm_hessGYYInv_apply_le x₂ y₂ w
    _ = (1 / M.μ_g ^ 2) * ‖M.hessGYY x₁ y₁ - M.hessGYY x₂ y₂‖ * ‖w‖ := by
        rw [norm_sub_rev (M.hessGYY x₂ y₂) (M.hessGYY x₁ y₁)]
        ring

end BilevelSmoothModel

/-! ### 7. Concrete Coupled Quadratic Bilevel Model -/

section ConcreteModel

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Concrete coupled quadratic bilevel problem on `X × X` with parameter $c \in X$:
* Upper-level objective $f(x, y) := \frac{1}{2} \|x\|^2 + \langle c, y \rangle$,
* Lower-level objective $g(x, y) := \frac{1}{2} \|y - x\|^2$,
* Lower-level minimizer $Y^*(x) = x$, auxiliary minimizer $Z^*(x) = c$,
* Bilevel objective $\Phi(x) = \frac{1}{2} \|x\|^2 + \langle c, x \rangle$ with exact hypergradient
  $\nabla \Phi(x) = x + c$ (incorporating the non-zero implicit cross-Jacobian contribution
  $-\mathcal{J}(x, Y^*(x))[Z^*(x)] = c$). -/
def quadraticCoupledBilevelModel (c : X) : BilevelSmoothModel X X where
  f p := (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + ⟪c, p.2⟫
  g p := (1 / 2 : ℝ) * ‖p.2 - p.1‖ ^ 2
  gradFX x _ := x
  gradFY _ _ := c
  gradGX x y := x - y
  gradGY x y := y - x
  hessGYY _ _ := ContinuousLinearMap.id ℝ X
  hessGYYInv _ _ := ContinuousLinearMap.id ℝ X
  jacGXY _ _ := -ContinuousLinearMap.id ℝ X
  jacGYX _ _ := -ContinuousLinearMap.id ℝ X
  YStar x := x
  μ_g := 1
  L_f0 := ‖c‖ + 1
  L_f1 := 1
  L_g1 := 2
  L_g2 := 1
  μ_g_pos := zero_lt_one
  L_f0_pos := by positivity
  L_f1_pos := zero_lt_one
  L_g1_pos := zero_lt_two
  L_g2_pos := zero_lt_one
  hasFDerivAt_f x y := by
    have h1 : HasFDerivAt (fun p : X × X ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2)
        ((innerSL ℝ x).comp (ContinuousLinearMap.fst ℝ X X)) (x, y) := by
      have hsq := ((ContinuousLinearMap.fst ℝ X X).hasFDerivAt (x := (x, y))).norm_sq
      refine (hsq.const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
      simp [smul_eq_mul]
    have h2 : HasFDerivAt (fun p : X × X ↦ ⟪c, p.2⟫)
        ((innerSL ℝ c).comp (ContinuousLinearMap.snd ℝ X X)) (x, y) :=
      ((innerSL ℝ c).comp (ContinuousLinearMap.snd ℝ X X)).hasFDerivAt
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp
  hasFDerivAt_g x y := by
    let D : (X × X) →L[ℝ] X := ContinuousLinearMap.snd ℝ X X - ContinuousLinearMap.fst ℝ X X
    have hD : HasFDerivAt (fun p : X × X ↦ (1 / 2 : ℝ) * ‖D p‖ ^ 2)
        ((innerSL ℝ (y - x)).comp D) (x, y) := by
      have hsq := (D.hasFDerivAt (x := (x, y))).norm_sq
      refine (hsq.const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
      simp [D, smul_eq_mul]
    refine hD.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp only [D, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
      inner_sub_left, inner_sub_right]
    ring
  hessGYY_selfAdjoint _ _ _ _ := rfl
  inner_jacGYX_eq_inner_jacGXY _ _ _ _ := by simp [inner_neg_left, inner_neg_right]
  hasFDerivAt_gradGY_joint x y := by
    let D : (X × X) →L[ℝ] X := ContinuousLinearMap.snd ℝ X X - ContinuousLinearMap.fst ℝ X X
    refine (D.hasFDerivAt (x := (x, y))).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [D, sub_eq_neg_add]
  lipschitz_gradF x₁ x₂ _ _ := by
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, one_pow, one_mul, le_add_iff_nonneg_right, sq_nonneg]
  lipschitz_gradG x₁ x₂ y₁ y₂ := by
    have hrev : ‖(y₁ - x₁) - (y₂ - x₂)‖ = ‖(x₁ - y₁) - (x₂ - y₂)‖ := by
      rw [← norm_neg, neg_sub]; congr 1; abel
    have hsplit : (x₁ - y₁) - (x₂ - y₂) = (x₁ - x₂) - (y₁ - y₂) := by abel
    have htri : ‖(x₁ - x₂) - (y₁ - y₂)‖ ≤ ‖x₁ - x₂‖ + ‖y₁ - y₂‖ := norm_sub_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [hrev, hsplit]
    nlinarith [sq_nonneg (‖x₁ - x₂‖ - ‖y₁ - y₂‖)]
  norm_hessGYY_le _ _ :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun w ↦ by simp; linarith [norm_nonneg w]
  norm_jacGXY_le _ _ :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun w ↦ by simp; linarith [norm_nonneg w]
  lipschitz_hessGYY _ _ _ _ := by rw [sub_self, norm_zero]; positivity
  lipschitz_jacGXY _ _ _ _ := by rw [sub_self, norm_zero]; positivity
  gradGY_YStar x := sub_self x
  norm_gradFY_YStar_le _ := by linarith
  strongConvex_g x y₁ y₂ := by
    have hsplit : y₂ - x = (y₁ - x) + (y₂ - y₁) := by abel
    rw [hsplit, norm_add_sq_real]; linarith
  hessGYY_coercive _ _ _ := by simp
  hessGYY_hessGYYInv _ _ _ := rfl
  hessGYYInv_hessGYY _ _ _ := rfl

@[simp, grind =]
theorem quadraticCoupledBilevelModel_YStar (c x : X) :
    (quadraticCoupledBilevelModel c).YStar x = x := rfl

@[simp, grind =]
theorem quadraticCoupledBilevelModel_ZStar (c x : X) :
    (quadraticCoupledBilevelModel c).ZStar x = c := by
  rw [BilevelSmoothModel.ZStar_def]; rfl

@[simp, grind =]
theorem quadraticCoupledBilevelModel_bilevelObj (c x : X) :
    (quadraticCoupledBilevelModel c).bilevelObj x = (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪c, x⟫ := rfl

@[simp, grind =]
theorem quadraticCoupledBilevelModel_hypergrad (c x : X) :
    (quadraticCoupledBilevelModel c).hypergrad x = x + c := by
  rw [BilevelSmoothModel.hypergrad_def, quadraticCoupledBilevelModel_ZStar]
  simp [quadraticCoupledBilevelModel]

end ConcreteModel

end Papers.arxiv_2605_10288

end
