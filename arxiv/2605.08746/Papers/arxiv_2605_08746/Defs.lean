module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Hazelden, Laura Driscoll, Eli
   Shlizerman, Eric Shea-Brown, "The Global Empirical NTK: Self-Referential Bias and
   Dimensionality of Gradient Descent Learning", arXiv:2605.08746 (v2),
   https://arxiv.org/abs/2605.08746. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Implicit Global-State Models and the Global Empirical Neural Tangent Kernel

This module formalizes the global implicit-constraint framework and operator factorization of
`arXiv:2605.08746v2` under standard Lean axioms. Given a complete real inner product space $S$
(the global state space), an input type $X$ (the task input space), a complete real inner product
space $P$ (the parameter space), a global model constraint $\mathcal{F} : S \to X \to P \to S$
satisfying $\mathcal{F}(h, x, \theta) = 0$, and a scalar loss $L : S \to \mathbb{R}$, we define:

1. Partial Fréchet Jacobians `stateJacobian` ($D_h \mathcal{F}$) and `paramJacobian`
   ($D_\theta \mathcal{F}$).
2. The state propagation operator `propagator` ($\mathcal{P} := (D_h \mathcal{F})^{-1}$),
   parameter operator `paramKernel`
   ($\mathcal{K} := (D_\theta \mathcal{F})(D_\theta \mathcal{F})^*$),
   global error signal `globalError` ($\mathrm{err}(h) := \nabla_h L$), global adjoint state
   `globalAdjoint` ($\mathrm{adj}(h) := \mathcal{P}^*(\mathrm{err}(h))$), and Global-State
   Empirical Neural Tangent Kernel `globalNTK`
   ($\mathrm{NTK}_S := \mathcal{P}\mathcal{K}\mathcal{P}^*$).
3. Self-adjointness and positive-semidefiniteness of $\mathcal{K}$ and $\mathrm{NTK}_S$, together
   with the squared-norm quadratic loss example $L(h) = \frac{1}{2}\|h - h^*\|^2$.
4. The Implicit Function Theorem construction `implicitStateMap` ($\hat{h} : P \to S$) and the
   exact first-order gradient-descent state-perturbation law
   $\delta h = -\mathrm{NTK}_S(\mathrm{err}(h))$, together with a concrete non-degenerate witness
   recording the cancellation of the two implicit-function-theorem minus signs in the steepest
   descent step $\delta \theta$ and linearized response $\delta h$.

## Main declarations

- `Papers.arxiv_2605_08746.stateJacobian`, `Papers.arxiv_2605_08746.paramJacobian`:
  partial Fréchet derivatives $D_h \mathcal{F}$ and $D_\theta \mathcal{F}$.
- `Papers.arxiv_2605_08746.propagator`, `Papers.arxiv_2605_08746.paramKernel`,
  `Papers.arxiv_2605_08746.globalError`, `Papers.arxiv_2605_08746.globalAdjoint`,
  `Papers.arxiv_2605_08746.globalNTK`: the operators $\mathcal{P}$, $\mathcal{K}$,
  $\mathrm{err}(h)$, $\mathrm{adj}(h)$, and $\mathrm{NTK}_S = \mathcal{P}\mathcal{K}\mathcal{P}^*$.
- `Papers.arxiv_2605_08746.globalError_half_norm_sub_sq`: squared-distance loss gradient
  $\nabla_h \bigl(\frac{1}{2}\|h - h^*\|^2\bigr) = h - h^*$.
- `Papers.arxiv_2605_08746.implicitStateMap`,
  `Papers.arxiv_2605_08746.fderiv_implicitStateMap`,
  `Papers.arxiv_2605_08746.fderiv_implicitStateMap_comp_adjoint_eq_globalNTK`:
  local implicit state map $\hat{h}(\theta)$ with
  $D_\theta \hat{h} = -\mathcal{P} D_\theta \mathcal{F}$
  and $(D_\theta \hat{h})(D_\theta \hat{h})^* = \mathrm{NTK}_S$.
- `Papers.arxiv_2605_08746.steepestDescentParamStep`,
  `Papers.arxiv_2605_08746.firstOrderStateStep`,
  `Papers.arxiv_2605_08746.firstOrderStateStep_eq_neg_globalNTK`,
  `Papers.arxiv_2605_08746.firstOrderStateStep_of_implicitSolution`:
  the $\mathrm{NTK}_S$ factorization of first-order gradient descent updates.
- `Papers.arxiv_2605_08746.steepestDescent_sign_cancellation_fin_two`:
  concrete non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` verifying the exact signs of
  $\delta \theta = +(D_\theta \mathcal{F})^* \mathcal{P}^* \mathrm{err}(h)$ and
  $\delta h = -\mathrm{NTK}_S(\mathrm{err}(h))$.
- `Papers.arxiv_2605_08746.instFrobeniusInnerProductSpace`,
  `Papers.arxiv_2605_08746.frobenius_inner_apply`,
  `Papers.arxiv_2605_08746.frobenius_inner_eq_trace_transpose_mul`:
  scoped Frobenius Hilbert-space structure on `Matrix m n ℝ` extending
  `Matrix.frobeniusNormedSpace` with exposed `NormedSpace` and `Module` projections.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2605.08746v2`), Section 3.1
and Section 3.2:
- `\label{eqn:implicit}` (`main_arxiv.tex:214-216`): implicit global constraint `F h x θ = 0`.
- `\label{eqn:pkdef}` (`main_arxiv.tex:242-245`): `stateJacobian`, `paramJacobian`, `propagator`,
  `paramKernel`, `globalError`, `globalError_half_norm_sub_sq`.
- `\label{prop:ntk}` (`main_arxiv.tex:254-278`): `globalNTK`, `implicitStateMap`,
  `fderiv_implicitStateMap`, `fderiv_implicitStateMap_comp_adjoint_eq_globalNTK`,
  `steepestDescentParamStep_eq`, `firstOrderStateStep_eq_neg_globalNTK`,
  `firstOrderStateStep_of_implicitSolution`.

## Formalization Notes

In the prose derivation immediately preceding `\label{prop:ntk}` (`main_arxiv.tex:258`),
`δθ = -((D_θ F)* · (D_h F)^{-*}) err(h)` and `δh = ((D_h F)⁻¹ · D_θ F) δθ` omit the minus sign
from the implicit function theorem `D_θ ĥ = -(D_h F)⁻¹ · D_θ F`. Because the minus sign is omitted
in both factors, the two signs cancel in the boxed statement `\label{prop:ntk}`,
`δh = -(P · K · P*)(err(h))`, which holds verbatim (`firstOrderStateStep_eq_neg_globalNTK` and
`steepestDescent_sign_cancellation_fin_two`).
-/

@[expose] public section

namespace Papers.arxiv_2605_08746

open Filter InnerProductSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### 1. Partial Jacobians, Propagator, Parameter Kernel, Error, and Global-State NTK -/

section StateOperators

variable {S X P : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The partial Fréchet Jacobian $D_h \mathcal{F}(h, x, \theta) : S \to_L S$ of a global model
constraint $\mathcal{F} : S \to X \to P \to S$ with respect to the global state $h \in S$. -/
noncomputable def stateJacobian (F : S → X → P → S) (h : S) (x : X) (θ : P) : S →L[ℝ] S :=
  fderiv ℝ (fun h' ↦ F h' x θ) h

theorem stateJacobian_def (F : S → X → P → S) (h : S) (x : X) (θ : P) :
    stateJacobian F h x θ = fderiv ℝ (fun h' ↦ F h' x θ) h :=
  rfl

@[simp, grind =]
theorem stateJacobian_apply (F : S → X → P → S) (h : S) (x : X) (θ : P) (v : S) :
    stateJacobian F h x θ v = fderiv ℝ (fun h' ↦ F h' x θ) h v :=
  rfl

/-- The state propagation operator $\mathcal{P} := (D_h \mathcal{F})^{-1} : S \to_L S$ at
$(h, x, \theta)$, defined via `ContinuousLinearMap.inverse` so that it coincides with the
continuous linear inverse whenever `stateJacobian F h x θ` is invertible. -/
noncomputable def propagator (F : S → X → P → S) (h : S) (x : X) (θ : P) : S →L[ℝ] S :=
  (stateJacobian F h x θ).inverse

theorem propagator_def (F : S → X → P → S) (h : S) (x : X) (θ : P) :
    propagator F h x θ = (stateJacobian F h x θ).inverse :=
  rfl

/-- Right inverse law $(D_h \mathcal{F}) \circ \mathcal{P} = \mathrm{id}_S$ when $D_h \mathcal{F}$
is invertible as a continuous linear equivalence. -/
theorem stateJacobian_comp_propagator {F : S → X → P → S} {h : S} {x : X} {θ : P}
    (hInv : (stateJacobian F h x θ).IsInvertible) :
    (stateJacobian F h x θ).comp (propagator F h x θ) = ContinuousLinearMap.id ℝ S :=
  hInv.self_comp_inverse

/-- Left inverse law $\mathcal{P} \circ (D_h \mathcal{F}) = \mathrm{id}_S$ when $D_h \mathcal{F}$
is invertible as a continuous linear equivalence. -/
theorem propagator_comp_stateJacobian {F : S → X → P → S} {h : S} {x : X} {θ : P}
    (hInv : (stateJacobian F h x θ).IsInvertible) :
    (propagator F h x θ).comp (stateJacobian F h x θ) = ContinuousLinearMap.id ℝ S :=
  hInv.inverse_comp_self

/-- When $D_h \mathcal{F}(h, x, \theta)$ is invertible, so is $\mathcal{P}(h, x, \theta)$. -/
theorem isInvertible_propagator {F : S → X → P → S} {h : S} {x : X} {θ : P}
    (hInv : (stateJacobian F h x θ).IsInvertible) :
    (propagator F h x θ).IsInvertible :=
  ContinuousLinearMap.IsInvertible.of_inverse
    (propagator_comp_stateJacobian hInv) (stateJacobian_comp_propagator hInv)

end StateOperators

section ParamJacobian

variable {S X P : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The partial Fréchet Jacobian $D_\theta \mathcal{F}(h, x, \theta) : P \to_L S$ of a global
model constraint $\mathcal{F} : S \to X \to P \to S$ with respect to the parameters
$\theta \in P$. -/
noncomputable def paramJacobian (F : S → X → P → S) (h : S) (x : X) (θ : P) : P →L[ℝ] S :=
  fderiv ℝ (fun θ' ↦ F h x θ') θ

theorem paramJacobian_def (F : S → X → P → S) (h : S) (x : X) (θ : P) :
    paramJacobian F h x θ = fderiv ℝ (fun θ' ↦ F h x θ') θ :=
  rfl

@[simp, grind =]
theorem paramJacobian_apply (F : S → X → P → S) (h : S) (x : X) (θ : P) (v : P) :
    paramJacobian F h x θ v = fderiv ℝ (fun θ' ↦ F h x θ') θ v :=
  rfl

end ParamJacobian

section ErrorAndAdjoint

variable {S X P : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]

/-- The global error signal $\mathrm{err}(h) := \nabla_h L(h) \in S$ associated with a loss
functional $L : S \to \mathbb{R}$. -/
noncomputable def globalError (L : S → ℝ) (h : S) : S :=
  ∇ L h

theorem globalError_def (L : S → ℝ) (h : S) : globalError L h = ∇ L h :=
  rfl

/-- For the half-squared-distance loss $L(h) = \frac{1}{2}\|h - h^*\|^2$, the global error signal
is $\mathrm{err}(h) = h - h^*$. -/
theorem globalError_half_norm_sub_sq (hStar h : S) :
    globalError (fun z : S ↦ (1 / 2 : ℝ) * ‖z - hStar‖ ^ 2) h = h - hStar := by
  rw [globalError_def]
  have hgrad : HasGradientAt (fun z : S ↦ (1 / 2 : ℝ) * ‖z - hStar‖ ^ 2) (h - hStar) h := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((HasFDerivAt.norm_sq ((hasFDerivAt_id h).sub_const hStar)).const_mul
      (1 / 2 : ℝ))).congr_fderiv ?_
    ext z
    simp only [toDual_apply_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, id_eq, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat]
    ring
  exact hgrad.gradient

/-- The global adjoint sensitivity state $\mathrm{adj}(h) := \mathcal{P}^*(\mathrm{err}(h)) \in S$,
transporting the loss gradient backward through the linearized constraint operator. -/
noncomputable def globalAdjoint (F : S → X → P → S) (L : S → ℝ) (h : S) (x : X) (θ : P) : S :=
  ContinuousLinearMap.adjoint (propagator F h x θ) (globalError L h)

theorem globalAdjoint_def (F : S → X → P → S) (L : S → ℝ) (h : S) (x : X) (θ : P) :
    globalAdjoint F L h x θ =
      ContinuousLinearMap.adjoint (propagator F h x θ) (globalError L h) :=
  rfl

end ErrorAndAdjoint

section HilbertKernels

variable {S X P : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- The immediate parameter-to-state Gram operator
$\mathcal{K} := (D_\theta \mathcal{F})(D_\theta \mathcal{F})^* : S \to_L S$. -/
noncomputable def paramKernel (F : S → X → P → S) (h : S) (x : X) (θ : P) : S →L[ℝ] S :=
  (paramJacobian F h x θ).comp (ContinuousLinearMap.adjoint (paramJacobian F h x θ))

theorem paramKernel_def (F : S → X → P → S) (h : S) (x : X) (θ : P) :
    paramKernel F h x θ =
      (paramJacobian F h x θ).comp (ContinuousLinearMap.adjoint (paramJacobian F h x θ)) :=
  rfl

@[simp, grind =]
theorem paramKernel_apply (F : S → X → P → S) (h : S) (x : X) (θ : P) (u : S) :
    paramKernel F h x θ u =
      paramJacobian F h x θ (ContinuousLinearMap.adjoint (paramJacobian F h x θ) u) :=
  rfl

/-- The parameter operator $\mathcal{K} = (D_\theta \mathcal{F})(D_\theta \mathcal{F})^*$ is
self-adjoint on $S$. -/
theorem adjoint_paramKernel (F : S → X → P → S) (h : S) (x : X) (θ : P) :
    ContinuousLinearMap.adjoint (paramKernel F h x θ) = paramKernel F h x θ := by
  rw [paramKernel_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

/-- Quadratic form identity $\langle \mathcal{K} u, u \rangle = \|(D_\theta \mathcal{F})^* u\|^2$,
establishing positive-semidefiniteness of $\mathcal{K}$. -/
theorem inner_paramKernel_self_eq_norm_sq (F : S → X → P → S) (h : S) (x : X) (θ : P) (u : S) :
    ⟪paramKernel F h x θ u, u⟫ =
      ‖ContinuousLinearMap.adjoint (paramJacobian F h x θ) u‖ ^ 2 := by
  rw [paramKernel_apply, ← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- Positive-semidefiniteness of the parameter operator $\mathcal{K}$:
$0 \le \langle \mathcal{K} u, u \rangle$ for every $u \in S$. -/
theorem inner_paramKernel_self_nonneg (F : S → X → P → S) (h : S) (x : X) (θ : P) (u : S) :
    0 ≤ ⟪paramKernel F h x θ u, u⟫ := by
  rw [inner_paramKernel_self_eq_norm_sq]
  exact sq_nonneg _

/-- The Global-State Empirical Neural Tangent Kernel
$\mathrm{NTK}_S := \mathcal{P} \circ \mathcal{K} \circ \mathcal{P}^* : S \to_L S$. -/
noncomputable def globalNTK (F : S → X → P → S) (h : S) (x : X) (θ : P) : S →L[ℝ] S :=
  (propagator F h x θ).comp
    ((paramKernel F h x θ).comp (ContinuousLinearMap.adjoint (propagator F h x θ)))

theorem globalNTK_def (F : S → X → P → S) (h : S) (x : X) (θ : P) :
    globalNTK F h x θ =
      (propagator F h x θ).comp
        ((paramKernel F h x θ).comp (ContinuousLinearMap.adjoint (propagator F h x θ))) :=
  rfl

@[simp, grind =]
theorem globalNTK_apply (F : S → X → P → S) (h : S) (x : X) (θ : P) (u : S) :
    globalNTK F h x θ u =
      propagator F h x θ
        (paramKernel F h x θ (ContinuousLinearMap.adjoint (propagator F h x θ) u)) :=
  rfl

/-- The Global-State Empirical NTK $\mathrm{NTK}_S = \mathcal{P}\mathcal{K}\mathcal{P}^*$ is
self-adjoint on $S$. -/
theorem adjoint_globalNTK (F : S → X → P → S) (h : S) (x : X) (θ : P) :
    ContinuousLinearMap.adjoint (globalNTK F h x θ) = globalNTK F h x θ := by
  rw [globalNTK_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, adjoint_paramKernel, ContinuousLinearMap.comp_assoc]

/-- Quadratic form identity
$\langle \mathrm{NTK}_S u, u \rangle = \|(D_\theta \mathcal{F})^* \mathcal{P}^* u\|^2$. -/
theorem inner_globalNTK_self_eq_norm_sq (F : S → X → P → S) (h : S) (x : X) (θ : P) (u : S) :
    ⟪globalNTK F h x θ u, u⟫ =
      ‖ContinuousLinearMap.adjoint (paramJacobian F h x θ)
        (ContinuousLinearMap.adjoint (propagator F h x θ) u)‖ ^ 2 := by
  rw [globalNTK_apply, ← ContinuousLinearMap.adjoint_inner_right,
    inner_paramKernel_self_eq_norm_sq]

/-- Positive-semidefiniteness of $\mathrm{NTK}_S$:
$0 \le \langle \mathrm{NTK}_S u, u \rangle$ for all $u \in S$. -/
theorem inner_globalNTK_self_nonneg (F : S → X → P → S) (h : S) (x : X) (θ : P) (u : S) :
    0 ≤ ⟪globalNTK F h x θ u, u⟫ := by
  rw [inner_globalNTK_self_eq_norm_sq]
  exact sq_nonneg _

/-- Vanishing of the quadratic form $\langle \mathrm{NTK}_S u, u \rangle = 0$ is equivalent to
$\mathrm{NTK}_S u = 0$. -/
theorem inner_globalNTK_self_eq_zero_iff (F : S → X → P → S) (h : S) (x : X) (θ : P) (u : S) :
    ⟪globalNTK F h x θ u, u⟫ = 0 ↔ globalNTK F h x θ u = 0 := by
  rw [inner_globalNTK_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · rw [globalNTK_apply, paramKernel_apply, h0, map_zero, map_zero]
  · have hsq : ‖ContinuousLinearMap.adjoint (paramJacobian F h x θ)
        (ContinuousLinearMap.adjoint (propagator F h x θ) u)‖ ^ 2 = 0 := by
      rw [← inner_globalNTK_self_eq_norm_sq, h0, inner_zero_left]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Alignment identity $\langle \mathrm{NTK}_S(\mathrm{err}(h)), \mathrm{err}(h) \rangle =
\langle \mathcal{K}(\mathrm{adj}(h)), \mathrm{adj}(h) \rangle$. -/
theorem inner_globalNTK_globalError_eq_inner_paramKernel_globalAdjoint
    (F : S → X → P → S) (L : S → ℝ) (h : S) (x : X) (θ : P) :
    ⟪globalNTK F h x θ (globalError L h), globalError L h⟫ =
      ⟪paramKernel F h x θ (globalAdjoint F L h x θ), globalAdjoint F L h x θ⟫ := by
  rw [globalNTK_apply, ← ContinuousLinearMap.adjoint_inner_right, globalAdjoint_def]

end HilbertKernels

/-! ### 2. Implicit Function Theorem and First-Order Gradient-Descent Factorization -/

section UncurriedConstraint

variable {S X P : Type*}

/-- Uncurried parameter-state map $(\theta, h) \mapsto \mathcal{F}(h, x, \theta)$ on $P \times S$
for a fixed task input $x \in X$. -/
def uncurriedConstraint (F : S → X → P → S) (x : X) (p : P × S) : S :=
  F p.2 x p.1

theorem uncurriedConstraint_def (F : S → X → P → S) (x : X) (p : P × S) :
    uncurriedConstraint F x p = F p.2 x p.1 :=
  rfl

@[simp, grind =]
theorem uncurriedConstraint_apply (F : S → X → P → S) (x : X) (θ : P) (h : S) :
    uncurriedConstraint F x (θ, h) = F h x θ :=
  rfl

end UncurriedConstraint

section NormedImplicitChainRule

variable {S X P : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- When $(\theta', h') \mapsto \mathcal{F}(h', x, \theta')$ is differentiable at $(\theta, h)$,
composing its joint Fréchet derivative with the right inclusion $S \to_L P \times S$ recovers
`stateJacobian F h x θ`. -/
theorem fderiv_uncurriedConstraint_comp_inr {F : S → X → P → S} {h : S} {x : X} {θ : P}
    (hDiff : DifferentiableAt ℝ (uncurriedConstraint F x) (θ, h)) :
    (fderiv ℝ (uncurriedConstraint F x) (θ, h)).comp (ContinuousLinearMap.inr ℝ P S) =
      stateJacobian F h x θ := by
  have hinr : HasFDerivAt (fun h' : S ↦ (θ, h')) (ContinuousLinearMap.inr ℝ P S) h :=
    (hasFDerivAt_const θ h).prodMk (hasFDerivAt_id h)
  exact ((hDiff.hasFDerivAt.comp h hinr).fderiv).symm

/-- When $(\theta', h') \mapsto \mathcal{F}(h', x, \theta')$ is differentiable at $(\theta, h)$,
composing its joint Fréchet derivative with the left inclusion $P \to_L P \times S$ recovers
`paramJacobian F h x θ`. -/
theorem fderiv_uncurriedConstraint_comp_inl {F : S → X → P → S} {h : S} {x : X} {θ : P}
    (hDiff : DifferentiableAt ℝ (uncurriedConstraint F x) (θ, h)) :
    (fderiv ℝ (uncurriedConstraint F x) (θ, h)).comp (ContinuousLinearMap.inl ℝ P S) =
      paramJacobian F h x θ := by
  have hinl : HasFDerivAt (fun θ' : P ↦ (θ', h)) (ContinuousLinearMap.inl ℝ P S) θ :=
    (hasFDerivAt_id θ).prodMk (hasFDerivAt_const h θ)
  exact ((hDiff.hasFDerivAt.comp θ hinl).fderiv).symm

/-- Universal chain-rule Jacobian identity for *any* differentiable local implicit solution
$\hat{h} : P \to S$ satisfying $\hat{h}(\theta) = h$ and
$\mathcal{F}(\hat{h}(\theta'), x, \theta') = 0$ near $\theta$: its parameter Jacobian at $\theta$
is $-\mathcal{P}(h, x, \theta) \circ D_\theta \mathcal{F}(h, x, \theta)$. -/
theorem fderiv_of_implicitSolution {F : S → X → P → S} {h : S} {x : X} {θ : P} {hHat : P → S}
    (hhHat0 : hHat θ = h) (hhHatDiff : DifferentiableAt ℝ hHat θ)
    (hFDiff : DifferentiableAt ℝ (uncurriedConstraint F x) (θ, h))
    (hInv : (stateJacobian F h x θ).IsInvertible)
    (hSol : ∀ᶠ θ' in 𝓝 θ, F (hHat θ') x θ' = 0) :
    fderiv ℝ hHat θ = -(propagator F h x θ).comp (paramJacobian F h x θ) := by
  have hpair : HasFDerivAt (fun θ' : P ↦ (θ', hHat θ'))
      ((ContinuousLinearMap.id ℝ P).prod (fderiv ℝ hHat θ)) θ :=
    (hasFDerivAt_id θ).prodMk hhHatDiff.hasFDerivAt
  have hFDiff' : HasFDerivAt (uncurriedConstraint F x)
      (fderiv ℝ (uncurriedConstraint F x) (θ, h)) (θ, hHat θ) := by
    rw [hhHat0]
    exact hFDiff.hasFDerivAt
  have hcomp : HasFDerivAt (uncurriedConstraint F x ∘ fun θ' : P ↦ (θ', hHat θ'))
      ((fderiv ℝ (uncurriedConstraint F x) (θ, h)).comp
        ((ContinuousLinearMap.id ℝ P).prod (fderiv ℝ hHat θ))) θ :=
    hFDiff'.comp θ hpair
  have hzero : HasFDerivAt (uncurriedConstraint F x ∘ fun θ' : P ↦ (θ', hHat θ'))
      (0 : P →L[ℝ] S) θ := by
    refine (hasFDerivAt_const (0 : S) θ).congr_of_eventuallyEq ?_
    filter_upwards [hSol] with θ' hθ'
    exact hθ'
  have heq : (fderiv ℝ (uncurriedConstraint F x) (θ, h)).comp
      ((ContinuousLinearMap.id ℝ P).prod (fderiv ℝ hHat θ)) = 0 :=
    hcomp.unique hzero
  have hsplit : (paramJacobian F h x θ) + (stateJacobian F h x θ).comp (fderiv ℝ hHat θ) = 0 := by
    rw [← fderiv_uncurriedConstraint_comp_inl hFDiff, ← fderiv_uncurriedConstraint_comp_inr hFDiff]
    ext v
    have hv := DFunLike.congr_fun heq v
    have hp : ((ContinuousLinearMap.id ℝ P).prod (fderiv ℝ hHat θ)) v =
        ContinuousLinearMap.inl ℝ P S v + ContinuousLinearMap.inr ℝ P S (fderiv ℝ hHat θ v) := by
      ext <;> simp
    simpa only [ContinuousLinearMap.comp_apply, add_apply, zero_apply, hp, map_add] using hv
  have hact : (stateJacobian F h x θ).comp (fderiv ℝ hHat θ) = -paramJacobian F h x θ :=
    eq_neg_of_add_eq_zero_right hsplit
  calc
    fderiv ℝ hHat θ
        = ((propagator F h x θ).comp (stateJacobian F h x θ)).comp (fderiv ℝ hHat θ) := by
          rw [propagator_comp_stateJacobian hInv, ContinuousLinearMap.id_comp]
    _ = (propagator F h x θ).comp ((stateJacobian F h x θ).comp (fderiv ℝ hHat θ)) :=
          ContinuousLinearMap.comp_assoc _ _ _
    _ = -(propagator F h x θ).comp (paramJacobian F h x θ) := by
          rw [hact, ContinuousLinearMap.comp_neg]

/-- Invertibility of `stateJacobian F h x θ` transfers across `fderiv_uncurriedConstraint_comp_inr`
for a $C^1$ uncurried constraint. -/
theorem isInvertible_fderiv_uncurriedConstraint_comp_inr {F : S → X → P → S} {h : S} {x : X}
    {θ : P} (cdf : ContDiffAt ℝ 1 (uncurriedConstraint F x) (θ, h))
    (hInv : (stateJacobian F h x θ).IsInvertible) :
    ((fderiv ℝ (uncurriedConstraint F x) (θ, h)).comp
      (ContinuousLinearMap.inr ℝ P S)).IsInvertible := by
  rwa [fderiv_uncurriedConstraint_comp_inr (cdf.differentiableAt one_ne_zero)]

end NormedImplicitChainRule

section BanachImplicitMap

variable {S X P : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- The local implicit state map $\hat{h} : P \to S$ solving
$\mathcal{F}(\hat{h}(\theta'), x, \theta') = 0$ in a neighborhood of $(\theta, h)$, constructed via
the Banach-space Implicit Function Theorem for a $C^1$ constraint with invertible state Jacobian
$D_h \mathcal{F}(h, x, \theta)$. -/
noncomputable def implicitStateMap {F : S → X → P → S} {h : S} {x : X} {θ : P}
    (cdf : ContDiffAt ℝ 1 (uncurriedConstraint F x) (θ, h))
    (hInv : (stateJacobian F h x θ).IsInvertible) : P → S :=
  cdf.implicitFunction one_ne_zero (isInvertible_fderiv_uncurriedConstraint_comp_inr cdf hInv)

theorem implicitStateMap_def {F : S → X → P → S} {h : S} {x : X} {θ : P}
    (cdf : ContDiffAt ℝ 1 (uncurriedConstraint F x) (θ, h))
    (hInv : (stateJacobian F h x θ).IsInvertible) :
    implicitStateMap cdf hInv =
      cdf.implicitFunction one_ne_zero
        (isInvertible_fderiv_uncurriedConstraint_comp_inr cdf hInv) :=
  rfl

/-- At the base parameter $\theta$, the implicit state map evaluates to $h$. -/
@[simp, grind =]
theorem implicitStateMap_self {F : S → X → P → S} {h : S} {x : X} {θ : P}
    (cdf : ContDiffAt ℝ 1 (uncurriedConstraint F x) (θ, h))
    (hInv : (stateJacobian F h x θ).IsInvertible) :
    implicitStateMap cdf hInv θ = h :=
  cdf.implicitFunction_apply_self one_ne_zero
    (isInvertible_fderiv_uncurriedConstraint_comp_inr cdf hInv)

/-- If $\mathcal{F}(h, x, \theta) = 0$, then $\mathcal{F}(\hat{h}(\theta'), x, \theta') = 0$ holds
for all $\theta'$ in a neighborhood of $\theta$. -/
theorem eventually_constraint_implicitStateMap {F : S → X → P → S} {h : S} {x : X} {θ : P}
    (hF0 : F h x θ = 0) (cdf : ContDiffAt ℝ 1 (uncurriedConstraint F x) (θ, h))
    (hInv : (stateJacobian F h x θ).IsInvertible) :
    ∀ᶠ θ' in 𝓝 θ, F (implicitStateMap cdf hInv θ') x θ' = 0 := by
  rw [implicitStateMap_def]
  filter_upwards [cdf.eventually_apply_implicitFunction one_ne_zero
    (isInvertible_fderiv_uncurriedConstraint_comp_inr cdf hInv)] with θ' hθ'
  simpa only [uncurriedConstraint_apply, hF0] using hθ'

/-- Local uniqueness of the implicit state map: near $(\theta, h)$,
$\mathcal{F}(h', x, \theta') = 0$ holds if and only if $h' = \hat{h}(\theta')$. -/
theorem eventually_eq_implicitStateMap_iff {F : S → X → P → S} {h : S} {x : X} {θ : P}
    (hF0 : F h x θ = 0) (cdf : ContDiffAt ℝ 1 (uncurriedConstraint F x) (θ, h))
    (hInv : (stateJacobian F h x θ).IsInvertible) :
    ∀ᶠ p : P × S in 𝓝 (θ, h), F p.2 x p.1 = 0 ↔ implicitStateMap cdf hInv p.1 = p.2 := by
  rw [implicitStateMap_def]
  filter_upwards [cdf.eventually_apply_eq_iff_implicitFunction one_ne_zero
    (isInvertible_fderiv_uncurriedConstraint_comp_inr cdf hInv)] with p hp
  simpa only [uncurriedConstraint_def, uncurriedConstraint_apply, hF0] using hp

/-- Strict Fréchet derivative of the implicit state map:
$D_\theta \hat{h}(\theta) = -\mathcal{P}(h, x, \theta) \circ D_\theta \mathcal{F}(h, x, \theta)$. -/
theorem hasStrictFDerivAt_implicitStateMap {F : S → X → P → S} {h : S} {x : X} {θ : P}
    (cdf : ContDiffAt ℝ 1 (uncurriedConstraint F x) (θ, h))
    (hInv : (stateJacobian F h x θ).IsInvertible) :
    HasStrictFDerivAt (implicitStateMap cdf hInv)
      (-(propagator F h x θ).comp (paramJacobian F h x θ)) θ := by
  have hDiff := cdf.differentiableAt one_ne_zero
  have hstrict := cdf.hasStrictFDerivAt_implicitFunction one_ne_zero
    (isInvertible_fderiv_uncurriedConstraint_comp_inr cdf hInv)
  simpa only [implicitStateMap_def, fderiv_uncurriedConstraint_comp_inr hDiff,
    fderiv_uncurriedConstraint_comp_inl hDiff, propagator_def, ContinuousLinearMap.neg_comp]
    using hstrict

/-- Fréchet Jacobian of the implicit state map:
$D_\theta \hat{h}(\theta) = -\mathcal{P}(h, x, \theta) \circ D_\theta \mathcal{F}(h, x, \theta)$. -/
theorem fderiv_implicitStateMap {F : S → X → P → S} {h : S} {x : X} {θ : P}
    (cdf : ContDiffAt ℝ 1 (uncurriedConstraint F x) (θ, h))
    (hInv : (stateJacobian F h x θ).IsInvertible) :
    fderiv ℝ (implicitStateMap cdf hInv) θ =
      -(propagator F h x θ).comp (paramJacobian F h x θ) :=
  (hasStrictFDerivAt_implicitStateMap cdf hInv).hasFDerivAt.fderiv

end BanachImplicitMap

section ParamStepDef

variable {S P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Steepest-descent parameter perturbation $\delta \theta := -\nabla_\theta L(\hat{h}(\theta))$
at unit learning rate along a local implicit solution $\hat{h} : P \to S$. -/
noncomputable def steepestDescentParamStep (L : S → ℝ) (hHat : P → S) (θ : P) : P :=
  -∇ (fun θ' ↦ L (hHat θ')) θ

theorem steepestDescentParamStep_def (L : S → ℝ) (hHat : P → S) (θ : P) :
    steepestDescentParamStep L hHat θ = -∇ (fun θ' ↦ L (hHat θ')) θ :=
  rfl

end ParamStepDef

section StateStepDef

variable {S P : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- First-order state perturbation $\delta h := D_\theta \hat{h}(\theta)(\delta \theta)$ induced by
one steepest-descent step on the parameters $\theta$. -/
noncomputable def firstOrderStateStep (L : S → ℝ) (hHat : P → S) (θ : P) : S :=
  fderiv ℝ hHat θ (steepestDescentParamStep L hHat θ)

theorem firstOrderStateStep_def (L : S → ℝ) (hHat : P → S) (θ : P) :
    firstOrderStateStep L hHat θ = fderiv ℝ hHat θ (steepestDescentParamStep L hHat θ) :=
  rfl

end StateStepDef

section GradientChainRule

variable {S P : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Gradient chain rule for a scalar loss $L : S \to \mathbb{R}$ composed with any differentiable
map $g : P \to S$: if $L$ is differentiable at $g(\theta)$ and $g$ is differentiable at $\theta$,
then $\nabla (L \circ g)(\theta) = (D_\theta g(\theta))^* (\nabla L(g(\theta)))$. -/
theorem hasGradientAt_comp_map {L : S → ℝ} {g : P → S} {θ : P}
    (hL : DifferentiableAt ℝ L (g θ)) (hg : DifferentiableAt ℝ g θ) :
    HasGradientAt (fun θ' ↦ L (g θ'))
      (ContinuousLinearMap.adjoint (fderiv ℝ g θ) (∇ L (g θ))) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hL.hasGradientAt.hasFDerivAt.comp θ hg.hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply,
    ContinuousLinearMap.adjoint_inner_left]

end GradientChainRule

section PropositionOne

variable {S X P : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- The empirical state-space NTK $J_\theta J_\theta^*$ formed from the implicit state Jacobian
$J_\theta := D_\theta \hat{h}(\theta)$ equals
$\mathrm{NTK}_S = \mathcal{P}\mathcal{K}\mathcal{P}^*$. -/
theorem fderiv_implicitStateMap_comp_adjoint_eq_globalNTK {F : S → X → P → S} {h : S} {x : X}
    {θ : P} (cdf : ContDiffAt ℝ 1 (uncurriedConstraint F x) (θ, h))
    (hInv : (stateJacobian F h x θ).IsInvertible) :
    (fderiv ℝ (implicitStateMap cdf hInv) θ).comp
      (ContinuousLinearMap.adjoint (fderiv ℝ (implicitStateMap cdf hInv) θ)) =
      globalNTK F h x θ := by
  rw [fderiv_implicitStateMap, map_neg, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg,
    neg_neg, ContinuousLinearMap.adjoint_comp, globalNTK_def, paramKernel_def]
  ext u
  simp

/-- Exact steepest-descent parameter perturbation formula for any differentiable local implicit
solution $\hat{h}$: $\delta \theta = (D_\theta \mathcal{F})^* \mathcal{P}^* \mathrm{err}(h)$. -/
theorem steepestDescentParamStep_of_implicitSolution {F : S → X → P → S} {L : S → ℝ} {h : S}
    {x : X} {θ : P} {hHat : P → S} (hhHat0 : hHat θ = h) (hhHatDiff : DifferentiableAt ℝ hHat θ)
    (hFDiff : DifferentiableAt ℝ (uncurriedConstraint F x) (θ, h))
    (hInv : (stateJacobian F h x θ).IsInvertible)
    (hSol : ∀ᶠ θ' in 𝓝 θ, F (hHat θ') x θ' = 0)
    (hL : DifferentiableAt ℝ L h) :
    steepestDescentParamStep L hHat θ =
      ContinuousLinearMap.adjoint (paramJacobian F h x θ)
        (ContinuousLinearMap.adjoint (propagator F h x θ) (globalError L h)) := by
  have hL' : DifferentiableAt ℝ L (hHat θ) := hhHat0.symm ▸ hL
  rw [steepestDescentParamStep_def, (hasGradientAt_comp_map hL' hhHatDiff).gradient, hhHat0,
    fderiv_of_implicitSolution hhHat0 hhHatDiff hFDiff hInv hSol, map_neg, neg_apply, neg_neg,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, globalError_def]

/-- Exact first-order state-perturbation factorization for any differentiable local implicit
solution $\hat{h}$: $\delta h = -\mathrm{NTK}_S(\mathrm{err}(h)) =
-(\mathcal{P}\mathcal{K}\mathcal{P}^*)(\mathrm{err}(h))$. -/
theorem firstOrderStateStep_of_implicitSolution {F : S → X → P → S} {L : S → ℝ} {h : S}
    {x : X} {θ : P} {hHat : P → S} (hhHat0 : hHat θ = h) (hhHatDiff : DifferentiableAt ℝ hHat θ)
    (hFDiff : DifferentiableAt ℝ (uncurriedConstraint F x) (θ, h))
    (hInv : (stateJacobian F h x θ).IsInvertible)
    (hSol : ∀ᶠ θ' in 𝓝 θ, F (hHat θ') x θ' = 0)
    (hL : DifferentiableAt ℝ L h) :
    firstOrderStateStep L hHat θ = -globalNTK F h x θ (globalError L h) := by
  rw [firstOrderStateStep_def,
    steepestDescentParamStep_of_implicitSolution hhHat0 hhHatDiff hFDiff hInv hSol hL,
    fderiv_of_implicitSolution hhHat0 hhHatDiff hFDiff hInv hSol]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, globalNTK_apply, paramKernel_apply]

/-- Exact steepest-descent parameter step for the canonical Implicit Function Theorem solution
`implicitStateMap`:
$\delta \theta = (D_\theta \mathcal{F})^* \mathcal{P}^* \mathrm{err}(h)$. -/
theorem steepestDescentParamStep_eq {F : S → X → P → S} {L : S → ℝ} {h : S} {x : X} {θ : P}
    (hF0 : F h x θ = 0) (cdf : ContDiffAt ℝ 1 (uncurriedConstraint F x) (θ, h))
    (hInv : (stateJacobian F h x θ).IsInvertible) (hL : DifferentiableAt ℝ L h) :
    steepestDescentParamStep L (implicitStateMap cdf hInv) θ =
      ContinuousLinearMap.adjoint (paramJacobian F h x θ)
        (ContinuousLinearMap.adjoint (propagator F h x θ) (globalError L h)) :=
  steepestDescentParamStep_of_implicitSolution
    (implicitStateMap_self cdf hInv)
    (hasStrictFDerivAt_implicitStateMap cdf hInv).differentiableAt
    (cdf.differentiableAt one_ne_zero) hInv
    (eventually_constraint_implicitStateMap hF0 cdf hInv) hL

/-- **Global-State $\mathrm{NTK}_S$ Factorization**: For a $C^1$ global implicit model
$\mathcal{F}(h, x, \theta) = 0$ with invertible state Jacobian $D_h \mathcal{F}(h, x, \theta)$ and
differentiable loss $L : S \to \mathbb{R}$, a steepest-descent update to $\theta$ induces the
first-order state perturbation
$\delta h = -\mathrm{NTK}_S(\mathrm{err}(h))$, where
$\mathrm{NTK}_S = \mathcal{P} \circ \mathcal{K} \circ \mathcal{P}^*$. -/
theorem firstOrderStateStep_eq_neg_globalNTK {F : S → X → P → S} {L : S → ℝ} {h : S} {x : X}
    {θ : P} (hF0 : F h x θ = 0) (cdf : ContDiffAt ℝ 1 (uncurriedConstraint F x) (θ, h))
    (hInv : (stateJacobian F h x θ).IsInvertible) (hL : DifferentiableAt ℝ L h) :
    firstOrderStateStep L (implicitStateMap cdf hInv) θ =
      -globalNTK F h x θ (globalError L h) :=
  firstOrderStateStep_of_implicitSolution
    (implicitStateMap_self cdf hInv)
    (hasStrictFDerivAt_implicitStateMap cdf hInv).differentiableAt
    (cdf.differentiableAt one_ne_zero) hInv
    (eventually_constraint_implicitStateMap hF0 cdf hInv) hL

end PropositionOne

/-! ### 3. Non-Degenerate Witness on `EuclideanSpace ℝ (Fin 2)` and Sign Verification -/

section SignVerification

/-- Concrete non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` demonstrating that for
$\mathcal{F}(h, x, \theta) = h - \theta = 0$ and $L(h) = \frac{1}{2}\|h\|^2$ at a nonzero state
$h_0 \ne 0$:
1. All assumptions of `firstOrderStateStep_eq_neg_globalNTK` hold simultaneously;
2. The steepest-descent step $\delta \theta$ equals
   $+(D_\theta \mathcal{F})^* \mathcal{P}^* \mathrm{err}(h_0) = -h_0 \ne 0$, strictly disagreeing
   with the negated intermediate prose expression
   $-((D_\theta \mathcal{F})^* \mathcal{P}^*) \mathrm{err}(h_0) = +h_0$ (`main_arxiv.tex:258`);
3. Both implicit-function-theorem minus signs cancel in the first-order state update
   $\delta h = -\mathrm{NTK}_S(\mathrm{err}(h_0)) = -h_0$. -/
theorem steepestDescent_sign_cancellation_fin_two :
    let E := EuclideanSpace ℝ (Fin 2)
    let F : E → Unit → E → E := fun h _ θ ↦ h - θ
    let L : E → ℝ := fun h ↦ (1 / 2 : ℝ) * ‖h‖ ^ 2
    let h₀ : E := EuclideanSpace.single 0 (1 : ℝ)
    ∃ (cdf : ContDiffAt ℝ 1 (uncurriedConstraint F ()) (h₀, h₀))
      (hInv : (stateJacobian F h₀ () h₀).IsInvertible),
      F h₀ () h₀ = 0 ∧
      steepestDescentParamStep L (implicitStateMap cdf hInv) h₀ = -h₀ ∧
      steepestDescentParamStep L (implicitStateMap cdf hInv) h₀ ≠
        -(ContinuousLinearMap.adjoint (paramJacobian F h₀ () h₀)
          (ContinuousLinearMap.adjoint (propagator F h₀ () h₀) (globalError L h₀))) ∧
      firstOrderStateStep L (implicitStateMap cdf hInv) h₀ =
        -globalNTK F h₀ () h₀ (globalError L h₀) ∧
      firstOrderStateStep L (implicitStateMap cdf hInv) h₀ = -h₀ := by
  let E := EuclideanSpace ℝ (Fin 2)
  let F : E → Unit → E → E := fun h _ θ ↦ h - θ
  let L : E → ℝ := fun h ↦ (1 / 2 : ℝ) * ‖h‖ ^ 2
  let h₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  have hF0 : F h₀ () h₀ = 0 := sub_self h₀
  have cdf : ContDiffAt ℝ 1 (uncurriedConstraint F ()) (h₀, h₀) :=
    (contDiff_snd.sub contDiff_fst).contDiffAt
  have hSJ : stateJacobian F h₀ () h₀ = ContinuousLinearMap.id ℝ E := by
    rw [stateJacobian_def]
    exact ((hasFDerivAt_id h₀).sub_const h₀).fderiv
  have hPJ : paramJacobian F h₀ () h₀ = -ContinuousLinearMap.id ℝ E := by
    rw [paramJacobian_def]
    exact ((hasFDerivAt_id h₀).const_sub h₀).fderiv
  have hInv : (stateJacobian F h₀ () h₀).IsInvertible := by
    rw [hSJ]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ E)
  have hProp : propagator F h₀ () h₀ = ContinuousLinearMap.id ℝ E := by
    rw [propagator_def, hSJ, ContinuousLinearMap.inverse_id]
  have hErr : globalError L h₀ = h₀ := by
    simpa [L] using globalError_half_norm_sub_sq (0 : E) h₀
  have hL : DifferentiableAt ℝ L h₀ := by
    have hg := TauCeti.hasGradientAt_mul_norm_sq_add (E := E) 1 0 h₀
    simpa [L] using hg.differentiableAt
  have hStepθ : steepestDescentParamStep L (implicitStateMap cdf hInv) h₀ =
      ContinuousLinearMap.adjoint (paramJacobian F h₀ () h₀)
        (ContinuousLinearMap.adjoint (propagator F h₀ () h₀) (globalError L h₀)) :=
    steepestDescentParamStep_eq hF0 cdf hInv hL
  have hStepθ_val :
      ContinuousLinearMap.adjoint (paramJacobian F h₀ () h₀)
        (ContinuousLinearMap.adjoint (propagator F h₀ () h₀) (globalError L h₀)) = -h₀ := by
    rw [hPJ, hProp, hErr, map_neg, ContinuousLinearMap.adjoint_id, neg_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
  have hSteph := firstOrderStateStep_eq_neg_globalNTK hF0 cdf hInv hL
  have hNTK_val : -globalNTK F h₀ () h₀ (globalError L h₀) = -h₀ := by
    rw [globalNTK_apply, paramKernel_apply, hProp, hPJ, hErr, map_neg,
      ContinuousLinearMap.adjoint_id]
    simp
  refine ⟨cdf, hInv, hF0, hStepθ.trans hStepθ_val, ?_, hSteph, hSteph.trans hNTK_val⟩
  rw [hStepθ, hStepθ_val, neg_neg]
  intro heq
  have hnorm : ‖(2 : ℝ) • h₀‖ = 0 := by
    rw [two_smul, show h₀ + h₀ = -h₀ + h₀ by nth_rw 1 [← heq], neg_add_cancel, norm_zero]
  have h0 : h₀ = 0 := by simpa [norm_smul] using hnorm
  have hc := congr_arg (fun v : E ↦ v.ofLp 0) h0
  simp [h₀] at hc

end SignVerification

/-! ### 4. Scoped Real Frobenius Hilbert Space Structure on `Matrix m n ℝ` -/

section FrobeniusMatrixHilbert

open scoped Matrix

attribute [scoped instance]
  Matrix.frobeniusSeminormedAddCommGroup
  Matrix.frobeniusNormedAddCommGroup
  Matrix.frobeniusNormedSpace
  Matrix.frobeniusIsBoundedSMul
  Matrix.frobeniusNormSMulClass

/-- Scoped `UniformSpace` projection from `Matrix.frobeniusSeminormedAddCommGroup`, overriding any
entrywise product uniformity so continuous linear maps and completeness on `Matrix m n ℝ` use the
Frobenius norm uniformity matching `globalNTK`. -/
@[instance_reducible]
noncomputable scoped instance (priority := high) instFrobeniusUniformSpace {m n : Type*}
    [Fintype m] [Fintype n] : UniformSpace (Matrix m n ℝ) :=
  Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace

/-- Scoped `TopologicalSpace` projection from `Matrix.frobeniusSeminormedAddCommGroup`, overriding
`instTopologicalSpaceMatrix` so `Matrix m n ℝ →L[ℝ] Matrix m n ℝ` elaborates with the Frobenius
norm topology matching `globalNTK`. -/
@[instance_reducible]
noncomputable scoped instance (priority := high) instFrobeniusTopologicalSpace {m n : Type*}
    [Fintype m] [Fintype n] : TopologicalSpace (Matrix m n ℝ) :=
  Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace

/-- Scoped real Frobenius `InnerProductSpace ℝ (Matrix m n ℝ)` extending Mathlib's exposed
`Matrix.frobeniusNormedSpace` with $\langle A, B \rangle_F = \sum_{i, j} A_{i, j} B_{i, j}$ so
that `InnerProductSpace.toNormedSpace` and `NormedSpace.toModule` reduce definitionally to
`Matrix.frobeniusNormedSpace` and `Matrix.module` across module boundaries. -/
@[instance_reducible]
noncomputable scoped instance instFrobeniusInnerProductSpace {m n : Type*}
    [Fintype m] [Fintype n] : InnerProductSpace ℝ (Matrix m n ℝ) where
  __ := (Matrix.frobeniusNormedSpace : NormedSpace ℝ (Matrix m n ℝ))
  inner A B := ∑ i, ∑ j, A i j * B i j
  norm_sq_eq_re_inner A := by
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp [sq]
  conj_inner_symm A B := by simp [mul_comm]
  add_left A B C := by simp [add_mul, Finset.sum_add_distrib]
  smul_left A B r := by simp [mul_assoc, Finset.mul_sum]

/-- Entrywise expansion of the real Frobenius inner product on `Matrix m n ℝ`. -/
theorem frobenius_inner_apply {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫ = ∑ i, ∑ j, A i j * B i j :=
  rfl

/-- Trace formula $\langle A, B \rangle_F = \mathrm{tr}(A^\top B)$ for the real Frobenius inner
product on `Matrix m n ℝ`. -/
theorem frobenius_inner_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫ = (Aᵀ * B).trace := by
  simp only [frobenius_inner_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Squared Frobenius norm of a real matrix as the sum of squared entries. -/
theorem frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_apply]
  simp_rw [sq]

end FrobeniusMatrixHilbert

end Papers.arxiv_2605_08746
