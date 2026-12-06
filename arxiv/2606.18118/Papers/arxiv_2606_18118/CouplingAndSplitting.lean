module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolae Suciu, "Programming with Chebfun.
   Case study: Richards equation", arXiv:2606.18118, https://arxiv.org/abs/2606.18118. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Transient Chebfun–FD Coupling, Observed Order of Accuracy, and Saturated–Unsaturated Splitting

This module formalizes Section 4 of Nicolae Suciu, *"Programming with Chebfun. Case study:
Richards equation"*, `arXiv:2606.18118v3` (`ProgammingChebfun_v3.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_18118.transientRichards1DOp` and
  `Papers.arxiv_2606_18118.transientRichards2DOp`: 1D and 2D non-steady Richards differential
  operators in pressure-head form.
* `Papers.arxiv_2606_18118.explicitTransientLUpdate`,
  `Papers.arxiv_2606_18118.explicitTransientLResidual`,
  `Papers.arxiv_2606_18118.explicitTransientLUpdate_iff_residual_zero`, and
  `Papers.arxiv_2606_18118.explicitTransientLResidual_fixedPoint_iff`: explicit non-steady
  $L$-scheme update, residual, equivalence for $L \neq 0$, and backward-Euler consistency.
* `Papers.arxiv_2606_18118.suciuWaterContent`, `Papers.arxiv_2606_18118.suciuConductivity`,
  `Papers.arxiv_2606_18118.exactSol1D`, `Papers.arxiv_2606_18118.exactSol2D`, and
  `Papers.arxiv_2606_18118.exactSource1D`: unsaturated constitutive laws
  $\theta(\psi) = (1 - \psi)^{-1}$, $K(\psi) = \psi^2$, 1D/2D manufactured solutions, and
  closed-form source term satisfying `transientRichards1DOp = exactSource1D`.
* `Papers.arxiv_2606_18118.fdChebfunSpatialOp`, `Papers.arxiv_2606_18118.fdChebfunLeftBC`,
  `Papers.arxiv_2606_18118.fdChebfunRightBC`, `Papers.arxiv_2606_18118.fdChebfunBackwardEuler`,
  and `Papers.arxiv_2606_18118.fdChebfunCoupledOp`: Subsection 4.1 FD–Chebfun coupling BVP
  operators, backward-Euler time-derivative discretization, equivalence with Eq. (34), fixed-point
  consistency, and exact manufactured-solution verification.
* `Papers.arxiv_2606_18118.residual_twoSided_error_bound`: two-sided residual-to-error bound.
* `Papers.arxiv_2606_18118.discreteL2Norm`, `Papers.arxiv_2606_18118.discreteL2Error`, and
  `Papers.arxiv_2606_18118.observedOrder`: scaled discrete $L^2$ norm on
  `EuclideanSpace ℝ (Fin m)` and dyadic observed order of accuracy, with exact power-law recovery,
  asymptotic order recovery, and residual-versus-error order equivalence.
* `Papers.arxiv_2606_18118.posPartFun`, `Papers.arxiv_2606_18118.negPartMagFun`,
  `Papers.arxiv_2606_18118.signedNegPartFun`, `Papers.arxiv_2606_18118.paperSplittingOp`, and
  `Papers.arxiv_2606_18118.repairedSplittingOp`: positive/negative part decompositions and both
  literal and repaired saturated–unsaturated splitting operators.
* `Papers.arxiv_2606_18118.not_differentiableAt_posPartFun_of_transverse` and
  `Papers.arxiv_2606_18118.unbounded_iteratedDeriv_two_of_tendsto_posPartFun`: lack of
  differentiability of $u^+$ at a transverse transition $u(x_0) = 0$, $u'(x_0) \neq 0$, and
  unboundedness of $\sup_{x \in [a, b]} |p_n''(x)|$ for smooth approximations $p_n \to u^+$.

## Source correspondence

`ProgammingChebfun_v3.tex`, Section 4 (`sec:cheb23`, lines 485–718):
* Section 4 intro (`eq:exact_sol`, `eq:param`, lines 485–512) and Subsection 4.2 (`sec:ChebFD`,
  `eq:explL-Richards`, `alg:ChebFD`, lines 536–595): `transientRichards1DOp`,
  `transientRichards2DOp`, `explicitTransientLUpdate`, `explicitTransientLResidual`,
  `suciuWaterContent`, `suciuConductivity`, `exactSol1D`, `exactSol2D`, `exactSource1D`, and
  `residual_twoSided_error_bound`.
* Subsection 4.1 (`sec:ChebFDcheb`, Eqs. (30)–(34): `eq:bvpR1`, `eq:bvpR2`, `eq:bvpR3`,
  `backwardEuler`, `eq:bvpR1t`, lines 514–535): `fdChebfunSpatialOp`, `fdChebfunLeftBC`,
  `fdChebfunRightBC`, `fdChebfunBackwardEuler`, `fdChebfunCoupledOp`,
  `fdChebfunSpatialOp_eq_deriv_flux`, `fdChebfunBVP_exactSol1D`,
  `hasDerivAt_suciuWaterContent_comp`, `fdChebfunCoupledOp_eq_zero_iff`,
  `fdChebfunCoupledOp_fixedPoint_iff`, and `fdChebfunCoupledOp_exactSol1D_unsteadySource`.
* Subsection 4.3 (`sec:accuracy`, Eq. (36): `eq:accuracy` and Algorithm `alg:Accuracy`,
  lines 596–665): `discreteL2Norm`, `discreteL2Error`, `observedOrder`, `observedOrder_powerLaw`,
  `tendsto_observedOrder_of_asymptotic`, `tendsto_observedOrder_residual_of_ratio_tendsto`, and
  `tendsto_average_observedOrder_residual_of_twoSided`.
* Subsection 4.4 (`failure`, Eq. (37): `eq:splitting`, `[Accuracy/Failure.m]`, and Figures
  `fig:u_pm`, `fig:Phi_pm`, `fig:du_p`, `fig:d2u_p`, lines 667–718): `posPartFun`,
  `negPartMagFun`, `signedNegPartFun`, `paperSplittingOp`, `repairedSplittingOp`,
  `repairedSplittingOp_eq_on_unsaturated`, `repairedSplittingOp_eq_on_saturated`,
  `paperSplittingOp_counterexample_unsaturated`,
  `not_differentiableAt_posPartFun_of_transverse`, and
  `unbounded_iteratedDeriv_two_of_tendsto_posPartFun`.

## Formalization Notes

* **FD–Chebfun coupling forcing term in Eqs. (30)–(34) (`arXiv:2606.18118v3`, lines 516–533)**:
  Line 522 defines $f = \Phi(u^*)$ for the steady-state problem (30), while Eq. (34) defines
  $\widetilde{\Phi}(u) = -u + u_0 + \tau (1 - u)^2 [\Phi(u) - f]$ to solve the unsteady problem
  with exact solution `exactSol1D`. For the steady RHS $f = \Phi(u^*(\cdot, t))$, `exactSol1D`
  satisfies the steady BVP (30)–(32) (`fdChebfunBVP_exactSol1D`) whereas
  $\widetilde{\Phi}(u^*(\cdot, t))(z) = \tau z (z - 1)$
  (`fdChebfunCoupledOp_exactSol1D_steadySource`); setting $f = -$`exactSource1D`
  $= \Phi(u^*) - \partial_t \theta(u^*)$ makes $\widetilde{\Phi}(u^*(\cdot, t))(z) = 0$ identically
  (`fdChebfunCoupledOp_exactSol1D_unsteadySource`).
* **Splitting sign conventions in `eq:splitting` vs. `[Accuracy/Failure.m]` and `fig:u_pm`
  (`arXiv:2606.18118v3`, lines 671–695)**: Line 671 defines non-negative magnitudes
  $\psi^- = \max(0, -\psi) \ge 0$ and $\psi^+ = \max(0, \psi) \ge 0$, so $\psi = \psi^+ - \psi^-$
  (`eq_posPartFun_sub_negPartMagFun`), whereas the caption of Figure `fig:u_pm` (line 694) writes
  $u = u^- + u^+$ (which holds for $u_{\mathrm{signed}}^- = \min(0, u) = -\psi^-$). Equation
  `eq:splitting` (line 673) writes $\frac{1 - \mathrm{sign}(u)}{2}\Phi^-(u^-) +
  \frac{1 + \mathrm{sign}(u)}{2}\Phi^+(u^+)$, passing $u^- = -u > 0$ into $\Phi^-$ on $\{u < 0\}$,
  whereas `[Accuracy/Failure.m]` (line 687) evaluates
  `(1-sign(u))/2.*phi_m(-um)+(1+sign(u))/2.*phi_p(up)`. For $\Phi^-(w) = w'' + c w' (w' + 1)$
  ($c \neq 0$, line 685) and $u(x) = -1 - x < 0$ on $[0, 1]$, $\Phi^-(u) = 0$ and
  `repairedSplittingOp` vanishes, whereas literal `paperSplittingOp` yields $2 c \neq 0$
  (`paperSplittingOp_counterexample_unsaturated`).
  (Additionally, `eq:exact_sol` on line 495 writes $-t z (z - 1) - 0.5 = t z (1 - z) - 0.5$,
  whereas `alg:ChebFD` line 552 and `alg:Accuracy` line 612 write `-x.*y.*(1-y)-0.5`; both remain
  strictly negative on $[0, 1] \times [0, 0.1]$.)
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2606_18118

/-! ### 1. Transient Richards Operators and Explicit Non-Steady $L$-Scheme -/

/-- One-dimensional transient Richards differential operator in pressure-head form:
$\partial_t \theta(\psi(z, t)) - \partial_z [K(\psi(z, t))(\partial_z \psi(z, t) - 1)]$,
with vertical coordinate $z$ oriented positively downward. -/
noncomputable def transientRichards1DOp (θ K : ℝ → ℝ) (ψ : ℝ × ℝ → ℝ) (z t : ℝ) : ℝ :=
  deriv (fun s ↦ θ (ψ (z, s))) t -
    deriv (fun ζ ↦ K (ψ (ζ, t)) * (deriv (fun ξ ↦ ψ (ξ, t)) ζ - 1)) z

theorem transientRichards1DOp_def (θ K : ℝ → ℝ) (ψ : ℝ × ℝ → ℝ) (z t : ℝ) :
    transientRichards1DOp θ K ψ z t = deriv (fun s ↦ θ (ψ (z, s))) t -
      deriv (fun ζ ↦ K (ψ (ζ, t)) * (deriv (fun ξ ↦ ψ (ξ, t)) ζ - 1)) z := by rfl

@[simp, grind =]
theorem transientRichards1DOp_apply (θ K : ℝ → ℝ) (ψ : ℝ × ℝ → ℝ) (z t : ℝ) :
    transientRichards1DOp θ K ψ z t = deriv (fun s ↦ θ (ψ (z, s))) t -
      deriv (fun ζ ↦ K (ψ (ζ, t)) * (deriv (fun ξ ↦ ψ (ξ, t)) ζ - 1)) z := by rfl

/-- Two-dimensional transient Richards differential operator in pressure-head form on $(x, z, t)$,
where horizontal diffusion acts along $x$ and gravity acts along the downward coordinate $z$. -/
noncomputable def transientRichards2DOp (θ K : ℝ → ℝ) (ψ : ℝ × ℝ × ℝ → ℝ) (x z t : ℝ) : ℝ :=
  deriv (fun s ↦ θ (ψ (x, z, s))) t -
    deriv (fun ξ ↦ K (ψ (ξ, z, t)) * deriv (fun ξ' ↦ ψ (ξ', z, t)) ξ) x -
    deriv (fun ζ ↦ K (ψ (x, ζ, t)) * (deriv (fun ζ' ↦ ψ (x, ζ', t)) ζ - 1)) z

theorem transientRichards2DOp_def (θ K : ℝ → ℝ) (ψ : ℝ × ℝ × ℝ → ℝ) (x z t : ℝ) :
    transientRichards2DOp θ K ψ x z t = deriv (fun s ↦ θ (ψ (x, z, s))) t -
      deriv (fun ξ ↦ K (ψ (ξ, z, t)) * deriv (fun ξ' ↦ ψ (ξ', z, t)) ξ) x -
      deriv (fun ζ ↦ K (ψ (x, ζ, t)) * (deriv (fun ζ' ↦ ψ (x, ζ', t)) ζ - 1)) z := by rfl

@[simp, grind =]
theorem transientRichards2DOp_apply (θ K : ℝ → ℝ) (ψ : ℝ × ℝ × ℝ → ℝ) (x z t : ℝ) :
    transientRichards2DOp θ K ψ x z t = deriv (fun s ↦ θ (ψ (x, z, s))) t -
      deriv (fun ξ ↦ K (ψ (ξ, z, t)) * deriv (fun ξ' ↦ ψ (ξ', z, t)) ξ) x -
      deriv (fun ζ ↦ K (ψ (x, ζ, t)) * (deriv (fun ζ' ↦ ψ (x, ζ', t)) ζ - 1)) z := by rfl

/-- A horizontally homogeneous profile $\psi(x, z, t) = \psi_1(z, t)$ reduces the two-dimensional
transient Richards operator to the one-dimensional transient Richards operator. -/
theorem transientRichards2DOp_of_xIndependent (θ K : ℝ → ℝ) (ψ₁ : ℝ × ℝ → ℝ) (x z t : ℝ) :
    transientRichards2DOp θ K (fun p ↦ ψ₁ (p.2.1, p.2.2)) x z t =
      transientRichards1DOp θ K ψ₁ z t := by simp [transientRichards2DOp, transientRichards1DOp]

/-- Explicit non-steady $L$-scheme update for the one-dimensional Richards equation with source
term $f$, stabilization parameter $L$, and time step $\tau$. -/
noncomputable def explicitTransientLUpdate (θ K : ℝ → ℝ) (L τ : ℝ)
    (ψPrev ψCurr f : ℝ → ℝ) (z : ℝ) : ℝ :=
  ψCurr z + L⁻¹ * (deriv (fun ζ ↦ K (ψCurr ζ) * (deriv ψCurr ζ - 1)) z -
    (θ (ψCurr z) - θ (ψPrev z)) / τ + f z)

theorem explicitTransientLUpdate_def (θ K : ℝ → ℝ) (L τ : ℝ) (ψPrev ψCurr f : ℝ → ℝ) (z : ℝ) :
    explicitTransientLUpdate θ K L τ ψPrev ψCurr f z =
      ψCurr z + L⁻¹ * (deriv (fun ζ ↦ K (ψCurr ζ) * (deriv ψCurr ζ - 1)) z -
        (θ (ψCurr z) - θ (ψPrev z)) / τ + f z) := by rfl

@[simp, grind =]
theorem explicitTransientLUpdate_apply (θ K : ℝ → ℝ) (L τ : ℝ) (ψPrev ψCurr f : ℝ → ℝ) (z : ℝ) :
    explicitTransientLUpdate θ K L τ ψPrev ψCurr f z =
      ψCurr z + L⁻¹ * (deriv (fun ζ ↦ K (ψCurr ζ) * (deriv ψCurr ζ - 1)) z -
        (θ (ψCurr z) - θ (ψPrev z)) / τ + f z) := by rfl

/-- Homogeneous residual of the explicit non-steady $L$-scheme:
$L(\psi^{j,k+1} - \psi^{j,k}) - \partial_z[K(\psi^{j,k})(\partial_z \psi^{j,k} - 1)] +
(\theta(\psi^{j,k}) - \theta(\psi^{j-1})) / \tau$. -/
noncomputable def explicitTransientLResidual (θ K : ℝ → ℝ) (L τ : ℝ)
    (ψPrev ψCurr ψNext : ℝ → ℝ) (z : ℝ) : ℝ :=
  L * (ψNext z - ψCurr z) - deriv (fun ζ ↦ K (ψCurr ζ) * (deriv ψCurr ζ - 1)) z +
    (θ (ψCurr z) - θ (ψPrev z)) / τ

theorem explicitTransientLResidual_def (θ K : ℝ → ℝ) (L τ : ℝ)
    (ψPrev ψCurr ψNext : ℝ → ℝ) (z : ℝ) :
    explicitTransientLResidual θ K L τ ψPrev ψCurr ψNext z = L * (ψNext z - ψCurr z) -
      deriv (fun ζ ↦ K (ψCurr ζ) * (deriv ψCurr ζ - 1)) z +
      (θ (ψCurr z) - θ (ψPrev z)) / τ := by rfl

@[simp, grind =]
theorem explicitTransientLResidual_apply (θ K : ℝ → ℝ) (L τ : ℝ)
    (ψPrev ψCurr ψNext : ℝ → ℝ) (z : ℝ) :
    explicitTransientLResidual θ K L τ ψPrev ψCurr ψNext z = L * (ψNext z - ψCurr z) -
      deriv (fun ζ ↦ K (ψCurr ζ) * (deriv ψCurr ζ - 1)) z +
      (θ (ψCurr z) - θ (ψPrev z)) / τ := by rfl

/-- For nonzero stabilization parameter $L \neq 0$, the explicit update with source $f$ is
equivalent to the residual equation `explicitTransientLResidual = f`. -/
theorem explicitTransientLUpdate_iff_residual_eq (θ K : ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (τ : ℝ)
    (ψPrev ψCurr ψNext f : ℝ → ℝ) (z : ℝ) :
    ψNext z = explicitTransientLUpdate θ K L τ ψPrev ψCurr f z ↔
      explicitTransientLResidual θ K L τ ψPrev ψCurr ψNext z = f z := by
  simp only [explicitTransientLUpdate, explicitTransientLResidual]
  refine ⟨fun h ↦ by rw [h]; field_simp [hL]; ring, fun h ↦ ?_⟩
  have hdiff : L * (ψNext z - ψCurr z) =
      deriv (fun ζ ↦ K (ψCurr ζ) * (deriv ψCurr ζ - 1)) z -
        (θ (ψCurr z) - θ (ψPrev z)) / τ + f z := by linarith
  have hmul : ψNext z - ψCurr z = L⁻¹ * (L * (ψNext z - ψCurr z)) := by
    rw [← mul_assoc, inv_mul_cancel₀ hL, one_mul]
  linarith [hmul, congrArg (L⁻¹ * ·) hdiff]

/-- For $L \neq 0$ and zero source term $f = 0$, the explicit $L$-scheme update coincides with the
homogeneous explicit $L$-scheme residual vanishing pointwise. -/
theorem explicitTransientLUpdate_iff_residual_zero (θ K : ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (τ : ℝ)
    (ψPrev ψCurr ψNext : ℝ → ℝ) (z : ℝ) :
    ψNext z = explicitTransientLUpdate θ K L τ ψPrev ψCurr 0 z ↔
      explicitTransientLResidual θ K L τ ψPrev ψCurr ψNext z = 0 :=
  explicitTransientLUpdate_iff_residual_eq θ K hL τ ψPrev ψCurr ψNext 0 z

/-- Fixed-point consistency of the explicit non-steady $L$-scheme: a profile $\psi^*$ satisfies
`explicitTransientLResidual θ K L τ ψPrev ψ* ψ* z = 0` if and only if it solves the exact
backward-Euler semidiscrete Richards equation at $z$, independent of $L$. -/
theorem explicitTransientLResidual_fixedPoint_iff (θ K : ℝ → ℝ) (L τ : ℝ)
    (ψPrev ψStar : ℝ → ℝ) (z : ℝ) :
    explicitTransientLResidual θ K L τ ψPrev ψStar ψStar z = 0 ↔
      (θ (ψStar z) - θ (ψPrev z)) / τ -
        deriv (fun ζ ↦ K (ψStar ζ) * (deriv ψStar ζ - 1)) z = 0 := by
  simp only [explicitTransientLResidual, sub_self, mul_zero, zero_sub]
  constructor <;> intro h <;> linarith

/-- Fixed-point consistency of the forced explicit non-steady $L$-scheme update when $L \neq 0$. -/
theorem explicitTransientLUpdate_fixedPoint_iff (θ K : ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (τ : ℝ)
    (ψPrev ψStar f : ℝ → ℝ) (z : ℝ) :
    explicitTransientLUpdate θ K L τ ψPrev ψStar f z = ψStar z ↔
      (θ (ψStar z) - θ (ψPrev z)) / τ -
        deriv (fun ζ ↦ K (ψStar ζ) * (deriv ψStar ζ - 1)) z = f z := by
  rw [eq_comm, explicitTransientLUpdate_iff_residual_eq θ K hL τ ψPrev ψStar ψStar f z]
  simp only [explicitTransientLResidual, sub_self, mul_zero, zero_sub]
  constructor <;> intro h <;> linarith

/-! ### 2. Hydraulic Constitutive Laws, Manufactured Solutions, and Residual-to-Error Bounds -/

/-- Volumetric water content constitutive law $\theta(\psi) = (1 - \psi)^{-1}$ in the unsaturated
regime $\psi < 0$. -/
noncomputable def suciuWaterContent (ψ : ℝ) : ℝ := (1 - ψ)⁻¹

theorem suciuWaterContent_def (ψ : ℝ) : suciuWaterContent ψ = (1 - ψ)⁻¹ := by rfl

@[simp, grind =]
theorem suciuWaterContent_apply (ψ : ℝ) : suciuWaterContent ψ = (1 - ψ)⁻¹ := by rfl

/-- Hydraulic conductivity constitutive law $K(\theta(\psi)) = \psi^2$. -/
def suciuConductivity (ψ : ℝ) : ℝ := ψ ^ 2

theorem suciuConductivity_def (ψ : ℝ) : suciuConductivity ψ = ψ ^ 2 := by rfl

@[simp, grind =]
theorem suciuConductivity_apply (ψ : ℝ) : suciuConductivity ψ = ψ ^ 2 := by rfl

/-- In the unsaturated regime $\psi < 0$, $1 - \psi > 1$ and $\theta(\psi) \in (0, 1)$. -/
theorem suciuWaterContent_mem_Ioo {ψ : ℝ} (hψ : ψ < 0) :
    suciuWaterContent ψ ∈ Ioo (0 : ℝ) 1 :=
  ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Derivative of `suciuWaterContent` in the unsaturated regime $\psi < 0$:
$\theta'(\psi) = (1 - \psi)^{-2}$. -/
theorem hasDerivAt_suciuWaterContent {ψ : ℝ} (hψ : ψ < 0) :
    HasDerivAt suciuWaterContent ((1 - ψ) ^ (-2 : ℤ)) ψ := by
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) ψ :=
    (hasDerivAt_const ψ (1 : ℝ)).sub (hasDerivAt_id ψ)
  refine (hsub.inv (by linarith)).congr_deriv ?_
  rw [zpow_neg, zpow_two]; ring

/-- Pointwise `deriv` formula $\theta'(\psi) = (1 - \psi)^{-2}$ for `suciuWaterContent` in the
unsaturated regime $\psi < 0$. -/
theorem deriv_suciuWaterContent {ψ : ℝ} (hψ : ψ < 0) :
    deriv suciuWaterContent ψ = (1 - ψ) ^ (-2 : ℤ) :=
  (hasDerivAt_suciuWaterContent hψ).deriv

/-- Specific moisture capacity $\theta'(\psi)$ is strictly positive for $\psi < 0$. -/
theorem deriv_suciuWaterContent_pos {ψ : ℝ} (hψ : ψ < 0) : 0 < deriv suciuWaterContent ψ := by
  rw [deriv_suciuWaterContent hψ]; exact zpow_pos (by linarith) (-2 : ℤ)

/-- `suciuWaterContent` is strictly increasing on the unsaturated half-line $(-\infty, 0)$. -/
theorem strictMonoOn_suciuWaterContent : StrictMonoOn suciuWaterContent (Iio 0) := by
  intro x hx y hy hxy
  simp only [suciuWaterContent, mem_Iio] at hx hy ⊢
  exact inv_strictAnti₀ (by linarith) (by linarith)

/-- Hydraulic conductivity $K(\psi) = \psi^2$ is strictly positive for $\psi < 0$. -/
theorem suciuConductivity_pos {ψ : ℝ} (hψ : ψ < 0) : 0 < suciuConductivity ψ := sq_pos_of_neg hψ

/-- Exact one-dimensional manufactured pressure-head solution
$\psi^*(z, t) = -t z (z - 1) - \frac{1}{2}$. -/
noncomputable def exactSol1D (z t : ℝ) : ℝ := -t * z * (z - 1) - 1 / 2

theorem exactSol1D_def (z t : ℝ) : exactSol1D z t = -t * z * (z - 1) - 1 / 2 := by rfl

@[simp, grind =]
theorem exactSol1D_apply (z t : ℝ) : exactSol1D z t = -t * z * (z - 1) - 1 / 2 := by rfl

/-- Exact two-dimensional manufactured pressure-head solution
$\psi^*(x, z, t) = -t x (x - 1) z (z - 1) - \frac{1}{2}$. -/
noncomputable def exactSol2D (x z t : ℝ) : ℝ := -t * x * (x - 1) * z * (z - 1) - 1 / 2

theorem exactSol2D_def (x z t : ℝ) :
    exactSol2D x z t = -t * x * (x - 1) * z * (z - 1) - 1 / 2 := by rfl

@[simp, grind =]
theorem exactSol2D_apply (x z t : ℝ) :
    exactSol2D x z t = -t * x * (x - 1) * z * (z - 1) - 1 / 2 := by rfl

/-- Sharp range enclosure of `exactSol1D` on $z \in [0, 1]$ for $t \ge 0$:
$-\frac{1}{2} \le \psi^*(z, t) \le \frac{t}{4} - \frac{1}{2}$. -/
theorem exactSol1D_bounds {z t : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    -1 / 2 ≤ exactSol1D z t ∧ exactSol1D z t ≤ t / 4 - 1 / 2 := by
  rcases hz with ⟨hz0, hz1⟩
  have hprod_nonneg : 0 ≤ z * (1 - z) := mul_nonneg hz0 (by linarith)
  have hprod_le : z * (1 - z) ≤ 1 / 4 := by nlinarith [sq_nonneg (z - 1 / 2)]
  constructor <;> · simp only [exactSol1D]; nlinarith

/-- `exactSol1D` stays strictly in the unsaturated regime $\psi^*(z, t) < 0$ for all $z \in [0, 1]$
and $t \in [0, 2)$. -/
theorem exactSol1D_neg {z t : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (ht0 : 0 ≤ t) (ht2 : t < 2) :
    exactSol1D z t < 0 := by linarith [(exactSol1D_bounds hz ht0).2]

/-- On the benchmark domain $z \in [0, 1]$, $t \in [0, 0.1]$, `exactSol1D` lies in
$[-0.5, -0.475] \subset (-\infty, 0)$. -/
theorem exactSol1D_mem_paper_range {z t : ℝ} (hz : z ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    exactSol1D z t ∈ Icc (-1 / 2 : ℝ) (-19 / 40) ∧ exactSol1D z t < 0 := by
  have hb := exactSol1D_bounds hz ht.1
  refine ⟨⟨hb.1, ?_⟩, ?_⟩ <;> linarith [ht.2]

/-- On $x, z \in [0, 1]$ and any $t \ge 0$, `exactSol2D x z t ≤ -1/2 < 0`, so the 2D manufactured
solution stays strictly in the unsaturated regime (in particular for $t \in [0, 0.03]$). -/
theorem exactSol2D_le_neg_half {x z t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (ht : 0 ≤ t) :
    exactSol2D x z t ≤ -1 / 2 ∧ exactSol2D x z t < 0 := by
  rcases hx with ⟨hx0, hx1⟩; rcases hz with ⟨hz0, hz1⟩
  have hxz : 0 ≤ x * (1 - x) * (z * (1 - z)) :=
    mul_nonneg (mul_nonneg hx0 (by linarith)) (mul_nonneg hz0 (by linarith))
  have hprod : 0 ≤ t * (x * (1 - x) * (z * (1 - z))) := mul_nonneg ht hxz
  have hle : exactSol2D x z t ≤ -1 / 2 := by simp only [exactSol2D]; linarith
  exact ⟨hle, by linarith⟩

/-- Closed-form manufactured source term $f(z, t)$ obtained by applying the one-dimensional
transient Richards operator with `suciuWaterContent` and `suciuConductivity` to `exactSol1D`. -/
noncomputable def exactSource1D (z t : ℝ) : ℝ :=
  let ψ := exactSol1D z t; let ψz := -t * (2 * z - 1)
  (-z * (z - 1)) / (1 - ψ) ^ 2 - (2 * ψ * ψz * (ψz - 1) + ψ ^ 2 * (-2 * t))

theorem exactSource1D_def (z t : ℝ) :
    exactSource1D z t = (-z * (z - 1)) / (1 - exactSol1D z t) ^ 2 -
      (2 * exactSol1D z t * (-t * (2 * z - 1)) * (-t * (2 * z - 1) - 1) +
        exactSol1D z t ^ 2 * (-2 * t)) := by rfl

private lemma hasDerivAt_exactSol1D_t (z t : ℝ) :
    HasDerivAt (fun s ↦ exactSol1D z s) (-z * (z - 1)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s * (-z * (z - 1)) - 1 / 2) (1 * (-z * (z - 1)) - 0) t :=
    ((hasDerivAt_id t).mul_const (-z * (z - 1))).sub (hasDerivAt_const t (1 / 2 : ℝ))
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards with s; simp only [exactSol1D]; ring

private lemma hasDerivAt_exactSol1D_z (z t : ℝ) :
    HasDerivAt (fun ξ ↦ exactSol1D ξ t) (-t * (2 * z - 1)) z := by
  have hpoly : HasDerivAt (fun ξ : ℝ ↦ -t * ξ ^ 2 + t * ξ - 1 / 2)
      (-t * (2 * z ^ (2 - 1) * 1) + t * 1 - 0) z :=
    ((((hasDerivAt_id z).pow 2).const_mul (-t)).add
      ((hasDerivAt_id z).const_mul t)).sub (hasDerivAt_const z (1 / 2 : ℝ))
  refine (hpoly.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards with ξ; simp only [exactSol1D]; ring

/-- Verification of the manufactured 1D transient solution: whenever `exactSol1D z t < 0`
(in particular on $[0, 1] \times [0, 0.1]$), `exactSol1D` satisfies the forced 1D transient
Richards PDE with closed-form right-hand side `exactSource1D z t`. -/
theorem transientRichards1DOp_exactSol1D {z t : ℝ} (hψ : exactSol1D z t < 0) :
    transientRichards1DOp suciuWaterContent suciuConductivity
      (fun p ↦ exactSol1D p.1 p.2) z t = exactSource1D z t := by
  simp only [transientRichards1DOp]
  have ht_deriv : HasDerivAt (fun s ↦ suciuWaterContent (exactSol1D z s))
      ((-z * (z - 1)) / (1 - exactSol1D z t) ^ 2) t := by
    refine ((hasDerivAt_suciuWaterContent hψ).comp t (hasDerivAt_exactSol1D_t z t)).congr_deriv ?_
    rw [zpow_neg, zpow_two]; ring
  have h_inner_eq : (fun ζ ↦ suciuConductivity (exactSol1D ζ t) *
      (deriv (fun ξ ↦ exactSol1D ξ t) ζ - 1)) =
      (fun ζ ↦ exactSol1D ζ t ^ 2 * (-t * (2 * ζ - 1) - 1)) := by
    ext ζ; rw [(hasDerivAt_exactSol1D_z ζ t).deriv, suciuConductivity]
  have hz_deriv : HasDerivAt (fun ζ ↦ exactSol1D ζ t ^ 2 * (-t * (2 * ζ - 1) - 1))
      (2 * exactSol1D z t * (-t * (2 * z - 1)) * (-t * (2 * z - 1) - 1) +
        exactSol1D z t ^ 2 * (-2 * t)) z := by
    have h1 : HasDerivAt (fun ζ ↦ exactSol1D ζ t ^ 2)
        (2 * exactSol1D z t ^ (2 - 1) * (-t * (2 * z - 1))) z :=
      (hasDerivAt_exactSol1D_z z t).pow 2
    have h2 : HasDerivAt (fun ζ ↦ -t * (2 * ζ - 1) - 1) (-2 * t) z := by
      have hlin : HasDerivAt (fun ζ : ℝ ↦ (-2 * t) * ζ + (t - 1)) ((-2 * t) * 1 + 0) z :=
        ((hasDerivAt_id z).const_mul (-2 * t)).add (hasDerivAt_const z (t - 1))
      refine (hlin.congr_of_eventuallyEq ?_).congr_deriv (by ring)
      filter_upwards with ζ; ring
    exact (h1.mul h2).congr_deriv (by ring)
  rw [ht_deriv.deriv, h_inner_eq, hz_deriv.deriv, exactSource1D_def]

/-- Two-sided residual-to-error bound principle underlying Chebfun–FD accuracy assessment without an
exact solution: if $\Phi : E \to F$ satisfies a two-sided stability/continuity estimate around an
exact solution $u_E$ of $\Phi(u_E) = f$, then $R = \|\Phi(u) - f\|$ two-sidedly bounds
$\|u - u_E\|$. -/
theorem residual_twoSided_error_bound {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (Φ : E → F) (u uE : E) (f : F) {c C : ℝ}
    (hc : 0 < c) (hf : Φ uE = f)
    (hLower : c * ‖u - uE‖ ≤ ‖Φ u - Φ uE‖) (hUpper : ‖Φ u - Φ uE‖ ≤ C * ‖u - uE‖) :
    (c * ‖u - uE‖ ≤ ‖Φ u - f‖ ∧ ‖Φ u - f‖ ≤ C * ‖u - uE‖) ∧ ‖u - uE‖ ≤ ‖Φ u - f‖ / c := by
  rw [← hf]
  exact ⟨⟨hLower, hUpper⟩, (le_div_iff₀ hc).mpr (mul_comm c _ ▸ hLower)⟩

/-! ### 2b. FD–Chebfun Coupling Operators (Subsection 4.1, Eqs. (30)–(34)) -/

/-- Spatial differential operator $\Phi(u)(z) = u(z)^2 u''(z) + 2 u(z) u'(z) (u'(z) - 1)$
from Eq. (30) with conductivity parameterization `suciuConductivity` ($K(\psi) = \psi^2$). -/
noncomputable def fdChebfunSpatialOp (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  u z ^ 2 * iteratedDeriv 2 u z + 2 * u z * deriv u z * (deriv u z - 1)

theorem fdChebfunSpatialOp_def (u : ℝ → ℝ) :
    fdChebfunSpatialOp u = fun z : ℝ ↦
      u z ^ 2 * iteratedDeriv 2 u z + 2 * u z * deriv u z * (deriv u z - 1) := by rfl

@[simp, grind =]
theorem fdChebfunSpatialOp_apply (u : ℝ → ℝ) (z : ℝ) :
    fdChebfunSpatialOp u z =
      u z ^ 2 * iteratedDeriv 2 u z + 2 * u z * deriv u z * (deriv u z - 1) := by rfl

/-- Left Dirichlet boundary operator $\alpha(u)(z) = u(z) - u^*(0)$ at $z = 0$ (Eq. (31)). -/
def fdChebfunLeftBC (uStarLeft : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ := u z - uStarLeft

theorem fdChebfunLeftBC_def (uStarLeft : ℝ) (u : ℝ → ℝ) :
    fdChebfunLeftBC uStarLeft u = fun z : ℝ ↦ u z - uStarLeft := by rfl

@[simp, grind =]
theorem fdChebfunLeftBC_apply (uStarLeft : ℝ) (u : ℝ → ℝ) (z : ℝ) :
    fdChebfunLeftBC uStarLeft u z = u z - uStarLeft := by rfl

/-- Right Dirichlet boundary operator $\beta(u)(z) = u(z) - u^*(1)$ at $z = 1$ (Eq. (32)). -/
def fdChebfunRightBC (uStarRight : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ := u z - uStarRight

theorem fdChebfunRightBC_def (uStarRight : ℝ) (u : ℝ → ℝ) :
    fdChebfunRightBC uStarRight u = fun z : ℝ ↦ u z - uStarRight := by rfl

@[simp, grind =]
theorem fdChebfunRightBC_apply (uStarRight : ℝ) (u : ℝ → ℝ) (z : ℝ) :
    fdChebfunRightBC uStarRight u z = u z - uStarRight := by rfl

/-- For any function $u$ differentiable at $z$ with `deriv u` differentiable at $z$,
`fdChebfunSpatialOp u z` equals the spatial Darcy-flux divergence
$\frac{\mathrm{d}}{\mathrm{d}z}[K_{\mathrm{suciu}}(u(z))(u'(z) - 1)]$. -/
theorem fdChebfunSpatialOp_eq_deriv_flux {u : ℝ → ℝ} {z : ℝ}
    (hu₁ : DifferentiableAt ℝ u z) (hu₂ : DifferentiableAt ℝ (deriv u) z) :
    fdChebfunSpatialOp u z = deriv (fun ζ ↦ suciuConductivity (u ζ) * (deriv u ζ - 1)) z := by
  have hk : HasDerivAt (fun ζ ↦ suciuConductivity (u ζ)) (2 * u z * deriv u z) z :=
    (hu₁.hasDerivAt.pow 2).congr_deriv (by ring)
  have hd : HasDerivAt (fun ζ ↦ deriv u ζ - 1) (iteratedDeriv 2 u z) z := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact hu₂.hasDerivAt.sub_const 1
  have hmul : deriv (fun ζ ↦ suciuConductivity (u ζ) * (deriv u ζ - 1)) z =
      (2 * u z * deriv u z) * (deriv u z - 1) + suciuConductivity (u z) * iteratedDeriv 2 u z :=
    (hk.mul hd).deriv
  rw [hmul, suciuConductivity, fdChebfunSpatialOp]
  ring

/-- Closed-form evaluation of `fdChebfunSpatialOp` on the 1D manufactured solution
$\psi^*(z, t) = -t z (z - 1) - \frac{1}{2}$. -/
theorem fdChebfunSpatialOp_exactSol1D (z t : ℝ) :
    fdChebfunSpatialOp (fun ζ ↦ exactSol1D ζ t) z =
      exactSol1D z t ^ 2 * (-2 * t) +
        2 * exactSol1D z t * (-t * (2 * z - 1)) * (-t * (2 * z - 1) - 1) := by
  have hd1 : deriv (fun ζ ↦ exactSol1D ζ t) = fun ζ ↦ -t * (2 * ζ - 1) := by
    ext ζ; exact (hasDerivAt_exactSol1D_z ζ t).deriv
  have hd2 : iteratedDeriv 2 (fun ζ ↦ exactSol1D ζ t) z = -2 * t := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have hlin : HasDerivAt (fun ζ : ℝ ↦ (-2 * t) * ζ + t) ((-2 * t) * 1 + 0) z :=
      ((hasDerivAt_id z).const_mul (-2 * t)).add (hasDerivAt_const z t)
    have hlin' : HasDerivAt (fun ζ : ℝ ↦ -t * (2 * ζ - 1)) (-2 * t) z :=
      (hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ζ ↦ by ring)).congr_deriv
        (by ring)
    exact hlin'.deriv
  rw [fdChebfunSpatialOp, hd2, (hasDerivAt_exactSol1D_z z t).deriv]

/-- At each fixed time $t$, `fun z ↦ exactSol1D z t` solves the steady-state FD–Chebfun BVP
(Eqs. (30)–(32)) on $[0, 1]$ with $f = \Phi(u^*)$. -/
theorem fdChebfunBVP_exactSol1D (t : ℝ) :
    let uStar := fun z : ℝ ↦ exactSol1D z t
    (∀ z ∈ Icc (0 : ℝ) 1, fdChebfunSpatialOp uStar z - fdChebfunSpatialOp uStar z = 0) ∧
      fdChebfunLeftBC (uStar 0) uStar 0 = 0 ∧
      fdChebfunRightBC (uStar 1) uStar 1 = 0 :=
  ⟨fun _ _ ↦ sub_self _, sub_self _, sub_self _⟩

/-- Derivative of `suciuWaterContent` at any $\psi \neq 1$: $\theta'(\psi) = (1 - \psi)^{-2}$. -/
theorem hasDerivAt_suciuWaterContent_of_ne_one {ψ : ℝ} (hψ : ψ ≠ 1) :
    HasDerivAt suciuWaterContent ((1 - ψ) ^ (-2 : ℤ)) ψ := by
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) ψ :=
    (hasDerivAt_const ψ (1 : ℝ)).sub (hasDerivAt_id ψ)
  refine (hsub.inv (sub_ne_zero.mpr hψ.symm)).congr_deriv ?_
  rw [zpow_neg, zpow_two]; ring

/-- Chain-rule identity on the left-hand side of Eq. (33):
$\partial_t \theta(u(t)) = (1 - u(t))^{-2} \partial_t u(t)$ whenever $u(t) \neq 1$. -/
theorem hasDerivAt_suciuWaterContent_comp {u : ℝ → ℝ} {t u' : ℝ}
    (hu_ne : u t ≠ 1) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ suciuWaterContent (u s)) ((1 - u t) ^ (-2 : ℤ) * u') t :=
  (hasDerivAt_suciuWaterContent_of_ne_one hu_ne).comp t hu

/-- Pointwise `deriv` form of Eq. (33):
$\frac{\mathrm{d}}{\mathrm{d}t}\theta(u(t)) = \frac{1}{(1 - u(t))^2} u'(t)$ for $u(t) \neq 1$. -/
theorem deriv_suciuWaterContent_comp {u : ℝ → ℝ} {t : ℝ}
    (hu_ne : u t ≠ 1) (hu : DifferentiableAt ℝ u t) :
    deriv (fun s ↦ suciuWaterContent (u s)) t = (1 - u t) ^ (-2 : ℤ) * deriv u t :=
  (hasDerivAt_suciuWaterContent_comp hu_ne hu.hasDerivAt).deriv

/-- Backward-Euler approximation to $\partial_t \theta(u)$ from Eq. (33):
$\frac{1}{(1 - u(z))^2} \frac{u(z) - u_0(z)}{\tau}$. -/
noncomputable def fdChebfunBackwardEuler (τ : ℝ) (u₀ u : ℝ → ℝ) (z : ℝ) : ℝ :=
  (1 - u z) ^ (-2 : ℤ) * ((u z - u₀ z) / τ)

theorem fdChebfunBackwardEuler_def (τ : ℝ) (u₀ u : ℝ → ℝ) :
    fdChebfunBackwardEuler τ u₀ u = fun z : ℝ ↦
      (1 - u z) ^ (-2 : ℤ) * ((u z - u₀ z) / τ) := by rfl

@[simp, grind =]
theorem fdChebfunBackwardEuler_apply (τ : ℝ) (u₀ u : ℝ → ℝ) (z : ℝ) :
    fdChebfunBackwardEuler τ u₀ u z = (1 - u z) ^ (-2 : ℤ) * ((u z - u₀ z) / τ) := by rfl

/-- Coupled FD–Chebfun nonlinear operator $\widetilde{\Phi}(u) = -u + u_0 +
\tau (1 - u)^2 [\Phi(u) - f]$ from Eq. (34). -/
noncomputable def fdChebfunCoupledOp (τ : ℝ) (u₀ f u : ℝ → ℝ) (z : ℝ) : ℝ :=
  -u z + u₀ z + τ * (1 - u z) ^ 2 * (fdChebfunSpatialOp u z - f z)

theorem fdChebfunCoupledOp_def (τ : ℝ) (u₀ f u : ℝ → ℝ) :
    fdChebfunCoupledOp τ u₀ f u = fun z : ℝ ↦
      -u z + u₀ z + τ * (1 - u z) ^ 2 * (fdChebfunSpatialOp u z - f z) := by rfl

@[simp, grind =]
theorem fdChebfunCoupledOp_apply (τ : ℝ) (u₀ f u : ℝ → ℝ) (z : ℝ) :
    fdChebfunCoupledOp τ u₀ f u z =
      -u z + u₀ z + τ * (1 - u z) ^ 2 * (fdChebfunSpatialOp u z - f z) := by rfl

/-- Exact factorization relating $\widetilde{\Phi}(u)$ (Eq. (34)) to the backward-Euler time
derivative (Eq. (33)) minus $\Phi(u) - f$. -/
theorem fdChebfunCoupledOp_eq_mul_backwardEuler_sub {τ : ℝ} (hτ : τ ≠ 0)
    (u₀ f u : ℝ → ℝ) {z : ℝ} (hu : u z ≠ 1) :
    fdChebfunCoupledOp τ u₀ f u z =
      -(τ * (1 - u z) ^ 2) *
        (fdChebfunBackwardEuler τ u₀ u z - (fdChebfunSpatialOp u z - f z)) := by
  have h1u : 1 - u z ≠ 0 := sub_ne_zero.mpr hu.symm
  simp only [fdChebfunCoupledOp, fdChebfunBackwardEuler, zpow_neg, zpow_two]
  field_simp
  ring

/-- Equivalence deriving Eq. (34) from equating Eq. (33) to $\Phi(u) - f$: when $\tau \neq 0$ and
$u(z) \neq 1$, $\widetilde{\Phi}(u)(z) = 0$ holds if and only if
$\frac{1}{(1 - u(z))^2} \frac{u(z) - u_0(z)}{\tau} = \Phi(u)(z) - f(z)$. -/
theorem fdChebfunCoupledOp_eq_zero_iff {τ : ℝ} (hτ : τ ≠ 0) (u₀ f u : ℝ → ℝ) {z : ℝ}
    (hu : u z ≠ 1) :
    fdChebfunCoupledOp τ u₀ f u z = 0 ↔
      fdChebfunBackwardEuler τ u₀ u z = fdChebfunSpatialOp u z - f z := by
  have h1u : 1 - u z ≠ 0 := sub_ne_zero.mpr hu.symm
  have hfac : -(τ * (1 - u z) ^ 2) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hτ (pow_ne_zero 2 h1u))
  rw [fdChebfunCoupledOp_eq_mul_backwardEuler_sub hτ u₀ f u hu, mul_eq_zero, or_iff_right hfac,
    sub_eq_zero]

/-- Stationary fixed-point consistency of Eq. (34): for $\tau \neq 0$ and $u_0(z) \neq 1$,
$\widetilde{\Phi}(u_0)(z) = 0$ if and only if $\Phi(u_0)(z) = f(z)$. -/
theorem fdChebfunCoupledOp_fixedPoint_iff {τ : ℝ} (hτ : τ ≠ 0) (u₀ f : ℝ → ℝ) {z : ℝ}
    (hu₀ : u₀ z ≠ 1) :
    fdChebfunCoupledOp τ u₀ f u₀ z = 0 ↔ fdChebfunSpatialOp u₀ z = f z := by
  have h := fdChebfunCoupledOp_eq_zero_iff hτ u₀ f u₀ hu₀
  simp only [fdChebfunBackwardEuler, sub_self, zero_div, mul_zero] at h
  rw [h, eq_comm, sub_eq_zero]

/-- Evaluation of Eq. (34) on `exactSol1D` with the literal steady-state RHS $f = \Phi(u^*)$
yields $\widetilde{\Phi}(u^*)(z) = -u^*(z, t) + u^*(z, t - \tau) = \tau z (z - 1)$. -/
theorem fdChebfunCoupledOp_exactSol1D_steadySource (τ z t : ℝ) :
    let uStar := fun ζ : ℝ ↦ exactSol1D ζ t
    let u₀ := fun ζ : ℝ ↦ exactSol1D ζ (t - τ)
    fdChebfunCoupledOp τ u₀ (fdChebfunSpatialOp uStar) uStar z = τ * z * (z - 1) := by
  intro uStar u₀
  simp only [fdChebfunCoupledOp, sub_self, mul_zero, add_zero, uStar, u₀, exactSol1D]
  ring

/-- When $f = -\mathrm{exactSource1D}(\cdot, t) = \Phi(u^*) - \partial_t \theta(u^*)$, the
exact manufactured solution `exactSol1D` vanishes identically under the coupled operator Eq. (34)
for every time step $\tau$ whenever `exactSol1D z t ≠ 1` (in particular on $[0, 1] \times [0, 2)$).
-/
theorem fdChebfunCoupledOp_exactSol1D_unsteadySource {τ z t : ℝ} (hψ : exactSol1D z t ≠ 1) :
    let uStar := fun ζ : ℝ ↦ exactSol1D ζ t
    let u₀ := fun ζ : ℝ ↦ exactSol1D ζ (t - τ)
    fdChebfunCoupledOp τ u₀ (fun ζ ↦ -exactSource1D ζ t) uStar z = 0 := by
  intro uStar u₀
  have h1u : 1 - exactSol1D z t ≠ 0 := sub_ne_zero.mpr hψ.symm
  simp only [fdChebfunCoupledOp, exactSource1D, uStar, u₀]
  rw [fdChebfunSpatialOp_exactSol1D]
  have hdiff : -exactSol1D z t + exactSol1D z (t - τ) = τ * z * (z - 1) := by
    simp only [exactSol1D]; ring
  rw [show exactSol1D z t ^ 2 * (-2 * t) +
      2 * exactSol1D z t * (-t * (2 * z - 1)) * (-t * (2 * z - 1) - 1) -
      -((-z * (z - 1)) / (1 - exactSol1D z t) ^ 2 -
        (2 * exactSol1D z t * (-t * (2 * z - 1)) * (-t * (2 * z - 1) - 1) +
          exactSol1D z t ^ 2 * (-2 * t))) =
      (-z * (z - 1)) / (1 - exactSol1D z t) ^ 2 by ring, hdiff]
  field_simp
  ring

/-! ### 3. Scaled Discrete $L^2$ Norm and Observed Order of Accuracy -/

/-- Scaled discrete $L^2$ norm $\|v\|_{h} := \sqrt{h}\,\|v\|_{\ell^2}$ on
`EuclideanSpace ℝ (Fin m)` for spatial mesh size $h$. -/
noncomputable def discreteL2Norm {m : ℕ} (h : ℝ) (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt h * ‖v‖

theorem discreteL2Norm_def {m : ℕ} (h : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    discreteL2Norm h v = Real.sqrt h * ‖v‖ := by rfl

@[simp, grind =]
theorem discreteL2Norm_apply {m : ℕ} (h : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    discreteL2Norm h v = Real.sqrt h * ‖v‖ := by rfl

/-- Scaled discrete $L^2$ error $e = \|\psi - \psi^*\|_{h}$ between grid vectors. -/
noncomputable def discreteL2Error {m : ℕ} (h : ℝ) (ψ ψStar : EuclideanSpace ℝ (Fin m)) : ℝ :=
  discreteL2Norm h (ψ - ψStar)

theorem discreteL2Error_def {m : ℕ} (h : ℝ) (ψ ψStar : EuclideanSpace ℝ (Fin m)) :
    discreteL2Error h ψ ψStar = discreteL2Norm h (ψ - ψStar) := by rfl

@[simp, grind =]
theorem discreteL2Error_apply {m : ℕ} (h : ℝ) (ψ ψStar : EuclideanSpace ℝ (Fin m)) :
    discreteL2Error h ψ ψStar = Real.sqrt h * ‖ψ - ψStar‖ := by rfl

/-- Explicit coordinate-sum formula $\|v\|_h = \sqrt{h \sum_i v_i^2}$ when $h \ge 0$. -/
theorem discreteL2Norm_eq_sqrt_sum {m : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (v : EuclideanSpace ℝ (Fin m)) :
    discreteL2Norm h v = Real.sqrt (h * ∑ i : Fin m, v i ^ 2) := by
  rw [discreteL2Norm, EuclideanSpace.norm_eq, ← Real.sqrt_mul hh]; simp [Real.norm_eq_abs, sq_abs]

/-- Non-negativity of the scaled discrete $L^2$ norm `discreteL2Norm`. -/
theorem discreteL2Norm_nonneg {m : ℕ} (h : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    0 ≤ discreteL2Norm h v := mul_nonneg (Real.sqrt_nonneg h) (norm_nonneg v)

/-- Definiteness of `discreteL2Norm` for positive mesh size $h > 0$. -/
theorem discreteL2Norm_eq_zero_iff {m : ℕ} {h : ℝ} (hh : 0 < h)
    (v : EuclideanSpace ℝ (Fin m)) : discreteL2Norm h v = 0 ↔ v = 0 := by
  rw [discreteL2Norm, mul_eq_zero, or_iff_right (Real.sqrt_pos.mpr hh).ne', norm_eq_zero]

/-- Absolute homogeneity of `discreteL2Norm`. -/
theorem discreteL2Norm_smul {m : ℕ} (h a : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    discreteL2Norm h (a • v) = |a| * discreteL2Norm h v := by
  rw [discreteL2Norm, discreteL2Norm, norm_smul, Real.norm_eq_abs]; ring

/-- Triangle inequality for `discreteL2Norm`. -/
theorem discreteL2Norm_add_le {m : ℕ} (h : ℝ) (u v : EuclideanSpace ℝ (Fin m)) :
    discreteL2Norm h (u + v) ≤ discreteL2Norm h u + discreteL2Norm h v := by
  simp only [discreteL2Norm]; rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le u v) (Real.sqrt_nonneg h)

/-- Riemann-sum consistency of `discreteL2Norm` on constant grid functions: when
$m \cdot h = L_{\mathrm{dom}}$ with $h \ge 0$, the discrete $L^2$ norm of the constant vector
$v_i = c$ equals $\sqrt{L_{\mathrm{dom}}}\,|c|$. -/
theorem discreteL2Norm_const {m : ℕ} {h Ldom : ℝ} (hh : 0 ≤ h) (hmh : (m : ℝ) * h = Ldom)
    (c : ℝ) :
    discreteL2Norm h (WithLp.toLp 2 (fun _ : Fin m ↦ c)) = Real.sqrt Ldom * |c| := by
  have hL : 0 ≤ Ldom := hmh ▸ mul_nonneg (Nat.cast_nonneg m) hh
  rw [discreteL2Norm_eq_sqrt_sum hh]
  have hsum : (∑ _i : Fin m, c ^ 2) = (m : ℝ) * c ^ 2 := by simp
  change Real.sqrt (h * ∑ _i : Fin m, c ^ 2) = Real.sqrt Ldom * |c|
  rw [hsum, show h * ((m : ℝ) * c ^ 2) = ((m : ℝ) * h) * c ^ 2 by ring, hmh,
    Real.sqrt_mul hL, Real.sqrt_sq_eq_abs]

/-- Observed order of accuracy under mesh halving:
$\alpha = \ln(e_{\mathrm{coarse}} / e_{\mathrm{fine}}) / \ln 2$. -/
noncomputable def observedOrder (eCoarse eFine : ℝ) : ℝ :=
  Real.log (eCoarse / eFine) / Real.log 2

theorem observedOrder_def (eCoarse eFine : ℝ) :
    observedOrder eCoarse eFine = Real.log (eCoarse / eFine) / Real.log 2 := by rfl

@[simp, grind =]
theorem observedOrder_apply (eCoarse eFine : ℝ) :
    observedOrder eCoarse eFine = Real.log (eCoarse / eFine) / Real.log 2 := by rfl

/-- Additive telescoping identity for observed orders across two refinement steps when all three
errors are strictly positive. -/
theorem observedOrder_trans {e₀ e₁ e₂ : ℝ} (he₀ : 0 < e₀) (he₁ : 0 < e₁) (he₂ : 0 < e₂) :
    observedOrder e₀ e₁ + observedOrder e₁ e₂ = observedOrder e₀ e₂ := by
  simp only [observedOrder]
  rw [← add_div, ← Real.log_mul (div_pos he₀ he₁).ne' (div_pos he₁ he₂).ne',
    div_mul_div_cancel₀ he₁.ne']

/-- Telescoping sum of `N` consecutive observed orders when all errors are strictly positive. -/
theorem sum_observedOrder_Ico {e : ℕ → ℝ} (he : ∀ k, 0 < e k) (k₀ N : ℕ) :
    (∑ i ∈ Finset.range N, observedOrder (e (k₀ + i)) (e (k₀ + i + 1))) =
      observedOrder (e k₀) (e (k₀ + N)) := by
  induction N with
  | zero => simp [observedOrder]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, observedOrder_trans (he k₀) (he (k₀ + N)) (he (k₀ + N + 1))]
    rfl

private lemma dyadic_mesh_ratio (h₀ : ℝ) (hh₀ : h₀ ≠ 0) (k : ℕ) :
    (h₀ / (2 : ℝ) ^ k) / (h₀ / (2 : ℝ) ^ (k + 1)) = 2 := by
  have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  rw [pow_succ]; field_simp [hh₀, h2k]

/-- Exact power-law recovery: if $e_k = C (h_0 / 2^k)^\alpha$ with $C > 0$ and $h_0 > 0$, then
every error $e_k$ is strictly positive and `observedOrder (e k) (e (k + 1)) = α` for all $k$. -/
theorem observedOrder_powerLaw {C h₀ α : ℝ} (hC : 0 < C) (hh₀ : 0 < h₀) (k : ℕ) :
    let e := fun n : ℕ ↦ C * (h₀ / (2 : ℝ) ^ n) ^ α
    0 < e k ∧ 0 < e (k + 1) ∧ observedOrder (e k) (e (k + 1)) = α := by
  intro e
  have hbase : ∀ n : ℕ, 0 < h₀ / (2 : ℝ) ^ n := fun n ↦ div_pos hh₀ (by positivity)
  have he_pos : ∀ n : ℕ, 0 < e n := fun n ↦ mul_pos hC (Real.rpow_pos_of_pos (hbase n) α)
  refine ⟨he_pos k, he_pos (k + 1), ?_⟩
  have hratio : e k / e (k + 1) = (2 : ℝ) ^ α := by
    dsimp [e]
    rw [mul_div_mul_left _ _ hC.ne', ← Real.div_rpow (hbase k).le (hbase (k + 1)).le,
      dyadic_mesh_ratio h₀ hh₀.ne' k]
  rw [observedOrder, hratio, Real.log_rpow (by norm_num),
    mul_div_cancel_right₀ α (Real.log_pos (by norm_num)).ne']

/-- Asymptotic order recovery: if $e_k = C (h_0 / 2^k)^\alpha (1 + r_k)$ with $C > 0$, $h_0 > 0$,
and $r_k \to 0$, then eventually $e_k > 0$ and `observedOrder (e k) (e (k + 1))` converges to
$\alpha$ as $k \to \infty$. -/
theorem tendsto_observedOrder_of_asymptotic {C h₀ α : ℝ} (hC : 0 < C) (hh₀ : 0 < h₀)
    {e r : ℕ → ℝ} (he : ∀ k, e k = C * (h₀ / (2 : ℝ) ^ k) ^ α * (1 + r k))
    (hr : Tendsto r atTop (𝓝 0)) :
    (∀ᶠ k in atTop, 0 < e k) ∧
      Tendsto (fun k ↦ observedOrder (e k) (e (k + 1))) atTop (𝓝 α) := by
  have h1r : Tendsto (fun k ↦ 1 + r k) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add hr
  have h1r_succ : Tendsto (fun k ↦ 1 + r (k + 1)) atTop (𝓝 1) :=
    h1r.comp (tendsto_add_atTop_nat 1)
  have he_pos : ∀ᶠ k in atTop, 0 < e k := by
    filter_upwards [h1r.eventually (lt_mem_nhds one_pos)] with k hk
    rw [he k]
    exact mul_pos (mul_pos hC (Real.rpow_pos_of_pos (div_pos hh₀ (by positivity)) α)) hk
  refine ⟨he_pos, ?_⟩
  have hquot : Tendsto (fun k ↦ (2 : ℝ) ^ α * ((1 + r k) / (1 + r (k + 1))))
      atTop (𝓝 ((2 : ℝ) ^ α)) := by
    simpa using tendsto_const_nhds.mul (h1r.div h1r_succ one_ne_zero)
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
  have hlog : Tendsto
      (fun k ↦ Real.log ((2 : ℝ) ^ α * ((1 + r k) / (1 + r (k + 1)))) / Real.log 2)
      atTop (𝓝 α) := by
    have hdiv := ((Real.continuousAt_log h2pow_pos.ne').tendsto.comp hquot).div_const (Real.log 2)
    have hval : Real.log ((2 : ℝ) ^ α) / Real.log 2 = α := by
      rw [Real.log_rpow two_pos, mul_div_cancel_right₀ α (Real.log_pos (by norm_num)).ne']
    simpa [Function.comp_def, hval] using hdiv
  refine hlog.congr' (Eventually.of_forall fun k ↦ ?_)
  simp only [observedOrder, he k, he (k + 1)]; congr 2
  have hbase : ∀ n : ℕ, 0 < h₀ / (2 : ℝ) ^ n := fun n ↦ div_pos hh₀ (by positivity)
  have hpow_div : (h₀ / (2 : ℝ) ^ k) ^ α / (h₀ / (2 : ℝ) ^ (k + 1)) ^ α = (2 : ℝ) ^ α := by
    rw [← Real.div_rpow (hbase k).le (hbase (k + 1)).le, dyadic_mesh_ratio h₀ hh₀.ne' k]
  rw [← hpow_div, div_mul_div_comm, ← mul_div_mul_left _ _ hC.ne']; ring_nf

/-- Residual-versus-error step-by-step order equivalence under asymptotic proportionality: if
$e_k > 0$, $R_k > 0$, the error observed order converges to $\alpha$, and
$R_k / e_k \to \kappa > 0$, then `observedOrder (R k) (R (k + 1))` also converges to $\alpha$. -/
theorem tendsto_observedOrder_residual_of_ratio_tendsto {e R : ℕ → ℝ} {α κ : ℝ}
    (he : ∀ k, 0 < e k) (hR : ∀ k, 0 < R k) (hκ : 0 < κ)
    (he_ord : Tendsto (fun k ↦ observedOrder (e k) (e (k + 1))) atTop (𝓝 α))
    (hratio : Tendsto (fun k ↦ R k / e k) atTop (𝓝 κ)) :
    Tendsto (fun k ↦ observedOrder (R k) (R (k + 1))) atTop (𝓝 α) := by
  have hq : Tendsto (fun k ↦ (R k / e k) / (R (k + 1) / e (k + 1))) atTop (𝓝 1) := by
    have hdiv := hratio.div (hratio.comp (tendsto_add_atTop_nat 1)) hκ.ne'
    rwa [div_self hκ.ne'] at hdiv
  have hlog_corr : Tendsto
      (fun k ↦ Real.log ((R k / e k) / (R (k + 1) / e (k + 1))) / Real.log 2) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hq).div_const (Real.log 2)
  have hsum := he_ord.add hlog_corr; rw [add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun k ↦ ?_)
  simp only [observedOrder]
  have hek : (e k / e (k + 1)) ≠ 0 := (div_pos (he k) (he (k + 1))).ne'
  have hqk : ((R k / e k) / (R (k + 1) / e (k + 1))) ≠ 0 :=
    (div_pos (div_pos (hR k) (he k)) (div_pos (hR (k + 1)) (he (k + 1)))).ne'
  rw [← add_div, ← Real.log_mul hek hqk]; congr 2
  have he0 : e k ≠ 0 := (he k).ne'
  have he1 : e (k + 1) ≠ 0 := (he (k + 1)).ne'
  have hR1 : R (k + 1) ≠ 0 := (hR (k + 1)).ne'
  field_simp [he0, he1, hR1]

/-- Residual-versus-error average observed order equivalence under general two-sided bounds: if
$0 < c \le C$, $0 < e_k$, and $c e_k \le R_k \le C e_k$ for all $k$, then every $R_k > 0$ and for
any base level $k_0$, whenever the $N$-step average error observed order converges to $\alpha$ as
$N \to \infty$, the $N$-step average residual observed order also converges to $\alpha$. -/
theorem tendsto_average_observedOrder_residual_of_twoSided {e R : ℕ → ℝ} {c C α : ℝ}
    (hc : 0 < c) (he : ∀ k, 0 < e k)
    (hLower : ∀ k, c * e k ≤ R k) (hUpper : ∀ k, R k ≤ C * e k) (k₀ : ℕ)
    (he_avg : Tendsto
      (fun N : ℕ ↦ (∑ i ∈ Finset.range N, observedOrder (e (k₀ + i)) (e (k₀ + i + 1))) / N)
      atTop (𝓝 α)) :
    (∀ k, 0 < R k) ∧
      Tendsto
        (fun N : ℕ ↦ (∑ i ∈ Finset.range N, observedOrder (R (k₀ + i)) (R (k₀ + i + 1))) / N)
        atTop (𝓝 α) := by
  have hR_pos : ∀ k, 0 < R k := fun k ↦ lt_of_lt_of_le (mul_pos hc (he k)) (hLower k)
  have hcC : 0 < C :=
    lt_of_lt_of_le hc (le_of_mul_le_mul_right ((hLower 0).trans (hUpper 0)) (he 0))
  refine ⟨hR_pos, ?_⟩
  let B : ℝ := Real.log (C / c) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiff_bound : ∀ N : ℕ, 0 < N →
      |(∑ i ∈ Finset.range N, observedOrder (R (k₀ + i)) (R (k₀ + i + 1))) / (N : ℝ) -
        (∑ i ∈ Finset.range N, observedOrder (e (k₀ + i)) (e (k₀ + i + 1))) / (N : ℝ)| ≤
        B / (N : ℝ) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [sum_observedOrder_Ico hR_pos k₀ N, sum_observedOrder_Ico he k₀ N, ← sub_div, abs_div,
      abs_of_pos hN_pos]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    simp only [observedOrder]
    have hReq : R k₀ / R (k₀ + N) = (e k₀ / e (k₀ + N)) *
        ((R k₀ / e k₀) / (R (k₀ + N) / e (k₀ + N))) := by
      have he0 : e k₀ ≠ 0 := (he k₀).ne'
      have heN : e (k₀ + N) ≠ 0 := (he (k₀ + N)).ne'
      have hRN : R (k₀ + N) ≠ 0 := (hR_pos (k₀ + N)).ne'
      field_simp [he0, heN, hRN]
    have he_div_pos : 0 < e k₀ / e (k₀ + N) := div_pos (he k₀) (he (k₀ + N))
    have hq0_pos : 0 < R k₀ / e k₀ := div_pos (hR_pos k₀) (he k₀)
    have hqN_pos : 0 < R (k₀ + N) / e (k₀ + N) := div_pos (hR_pos (k₀ + N)) (he (k₀ + N))
    rw [← sub_div, abs_div, abs_of_pos hlog2_pos]
    refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
    rw [hReq, Real.log_mul he_div_pos.ne' (div_pos hq0_pos hqN_pos).ne', add_sub_cancel_left]
    have h1_lo : c ≤ R k₀ / e k₀ := (le_div_iff₀ (he k₀)).mpr (hLower k₀)
    have h2_hi : R (k₀ + N) / e (k₀ + N) ≤ C := (div_le_iff₀ (he (k₀ + N))).mpr (hUpper (k₀ + N))
    have h1_hi : R k₀ / e k₀ ≤ C := (div_le_iff₀ (he k₀)).mpr (hUpper k₀)
    have h2_lo : c ≤ R (k₀ + N) / e (k₀ + N) := (le_div_iff₀ (he (k₀ + N))).mpr (hLower (k₀ + N))
    have hq_lo : c / C ≤ (R k₀ / e k₀) / (R (k₀ + N) / e (k₀ + N)) :=
      (div_le_div_iff₀ hcC hqN_pos).mpr (mul_le_mul h1_lo h2_hi hqN_pos.le (hc.le.trans h1_lo))
    have hq_hi : (R k₀ / e k₀) / (R (k₀ + N) / e (k₀ + N)) ≤ C / c :=
      (div_le_div_iff₀ hqN_pos hc).mpr (mul_le_mul h1_hi h2_lo hc.le hcC.le)
    rw [abs_le, show -Real.log (C / c) = Real.log (c / C) by rw [← Real.log_inv, inv_div]]
    exact ⟨Real.log_le_log (div_pos hc hcC) hq_lo,
      Real.log_le_log (div_pos hq0_pos hqN_pos) hq_hi⟩
  have hB_zero : Tendsto (fun N : ℕ ↦ B / (N : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv, Function.comp_def] using tendsto_const_nhds.mul hinv
  have hdiff_zero : Tendsto
      (fun N : ℕ ↦
        (∑ i ∈ Finset.range N, observedOrder (R (k₀ + i)) (R (k₀ + i + 1))) / (N : ℝ) -
        (∑ i ∈ Finset.range N, observedOrder (e (k₀ + i)) (e (k₀ + i + 1))) / (N : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hB_zero
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [Real.norm_eq_abs]; exact hdiff_bound N hN
  simpa using he_avg.add hdiff_zero

/-! ### 4. Saturated–Unsaturated Splitting Operators and Sign Discrepancy -/

/-- Positive part function $u^+(x) = \max(0, u(x)) \ge 0$ (saturated pressure-head component). -/
def posPartFun (u : ℝ → ℝ) (x : ℝ) : ℝ := max 0 (u x)

theorem posPartFun_def (u : ℝ → ℝ) (x : ℝ) : posPartFun u x = max 0 (u x) := by rfl

@[simp, grind =]
theorem posPartFun_apply (u : ℝ → ℝ) (x : ℝ) : posPartFun u x = max 0 (u x) := by rfl

/-- Non-negative negative-part magnitude $\psi^-(x) = \max(0, -u(x)) \ge 0$. -/
def negPartMagFun (u : ℝ → ℝ) (x : ℝ) : ℝ := max 0 (-u x)

theorem negPartMagFun_def (u : ℝ → ℝ) (x : ℝ) : negPartMagFun u x = max 0 (-u x) := by rfl

@[simp, grind =]
theorem negPartMagFun_apply (u : ℝ → ℝ) (x : ℝ) : negPartMagFun u x = max 0 (-u x) := by rfl

/-- Signed negative part $u_{\mathrm{signed}}^-(x) = -u^-(x) = \min(0, u(x)) \le 0$. -/
def signedNegPartFun (u : ℝ → ℝ) (x : ℝ) : ℝ := -negPartMagFun u x

theorem signedNegPartFun_def (u : ℝ → ℝ) (x : ℝ) :
    signedNegPartFun u x = -negPartMagFun u x := by rfl

@[simp, grind =]
theorem signedNegPartFun_apply (u : ℝ → ℝ) (x : ℝ) :
    signedNegPartFun u x = -max 0 (-u x) := by rfl

/-- Exact relation `signedNegPartFun u x = min 0 (u x)`. -/
theorem signedNegPartFun_eq_min (u : ℝ → ℝ) (x : ℝ) :
    signedNegPartFun u x = min 0 (u x) := by
  simp only [signedNegPartFun, negPartMagFun]
  rcases le_total 0 (u x) with h | h
  · rw [max_eq_left (by linarith), min_eq_left h, neg_zero]
  · rw [max_eq_right (by linarith), min_eq_right h, neg_neg]

/-- Exact pointwise decomposition identities $u = u^+ - \psi^-$ and
$u = u_{\mathrm{signed}}^- + u^+$. -/
theorem eq_posPartFun_sub_negPartMagFun (u : ℝ → ℝ) (x : ℝ) :
    u x = posPartFun u x - negPartMagFun u x := by
  simp only [posPartFun, negPartMagFun]
  rcases le_total 0 (u x) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
  · rw [max_eq_left h, max_eq_right (by linarith), zero_sub, neg_neg]

/-- Additive decomposition $u(x) = u_{\mathrm{signed}}^-(x) + u^+(x)$ into signed negative and
positive parts. -/
theorem eq_signedNegPartFun_add_posPartFun (u : ℝ → ℝ) (x : ℝ) :
    u x = signedNegPartFun u x + posPartFun u x := by
  rw [eq_posPartFun_sub_negPartMagFun u x, signedNegPartFun]; ring

/-- Literal saturated–unsaturated splitting operator from Eq. (37) in the paper:
$\frac{1 - \mathrm{sign}(u(x))}{2}\,\Phi^-(u^-)(x) +
\frac{1 + \mathrm{sign}(u(x))}{2}\,\Phi^+(u^+)(x)$. -/
noncomputable def paperSplittingOp (ΦMinus ΦPlus : (ℝ → ℝ) → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((1 - Real.sign (u x)) / 2) * ΦMinus (negPartMagFun u) x +
    ((1 + Real.sign (u x)) / 2) * ΦPlus (posPartFun u) x

theorem paperSplittingOp_def (ΦMinus ΦPlus : (ℝ → ℝ) → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    paperSplittingOp ΦMinus ΦPlus u x =
      ((1 - Real.sign (u x)) / 2) * ΦMinus (negPartMagFun u) x +
        ((1 + Real.sign (u x)) / 2) * ΦPlus (posPartFun u) x := by rfl

@[simp, grind =]
theorem paperSplittingOp_apply (ΦMinus ΦPlus : (ℝ → ℝ) → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    paperSplittingOp ΦMinus ΦPlus u x =
      ((1 - Real.sign (u x)) / 2) * ΦMinus (negPartMagFun u) x +
        ((1 + Real.sign (u x)) / 2) * ΦPlus (posPartFun u) x := by rfl

/-- Repaired saturated–unsaturated splitting operator matching the MATLAB code:
$\frac{1 - \mathrm{sign}(u(x))}{2}\,\Phi^-(-u^-)(x) +
\frac{1 + \mathrm{sign}(u(x))}{2}\,\Phi^+(u^+)(x)$. -/
noncomputable def repairedSplittingOp (ΦMinus ΦPlus : (ℝ → ℝ) → ℝ → ℝ)
    (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((1 - Real.sign (u x)) / 2) * ΦMinus (signedNegPartFun u) x +
    ((1 + Real.sign (u x)) / 2) * ΦPlus (posPartFun u) x

theorem repairedSplittingOp_def (ΦMinus ΦPlus : (ℝ → ℝ) → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    repairedSplittingOp ΦMinus ΦPlus u x =
      ((1 - Real.sign (u x)) / 2) * ΦMinus (signedNegPartFun u) x +
        ((1 + Real.sign (u x)) / 2) * ΦPlus (posPartFun u) x := by rfl

@[simp, grind =]
theorem repairedSplittingOp_apply (ΦMinus ΦPlus : (ℝ → ℝ) → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    repairedSplittingOp ΦMinus ΦPlus u x =
      ((1 - Real.sign (u x)) / 2) * ΦMinus (signedNegPartFun u) x +
        ((1 + Real.sign (u x)) / 2) * ΦPlus (posPartFun u) x := by rfl

/-- Unsaturated Gardner differential operator $\Phi^-(w)(x) = w''(x) + c\,w'(x)(w'(x) + 1)$. -/
noncomputable def gardnerUnsaturatedOp (c : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 2 w x + c * deriv w x * (deriv w x + 1)

theorem gardnerUnsaturatedOp_def (c : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    gardnerUnsaturatedOp c w x = iteratedDeriv 2 w x + c * deriv w x * (deriv w x + 1) := by rfl

/-- Saturated elliptic differential operator $\Phi^+(w)(x) = w''(x)$. -/
noncomputable def saturatedLaplace1DOp (w : ℝ → ℝ) (x : ℝ) : ℝ := iteratedDeriv 2 w x

theorem saturatedLaplace1DOp_def (w : ℝ → ℝ) (x : ℝ) :
    saturatedLaplace1DOp w x = iteratedDeriv 2 w x := by rfl

/-- On any neighborhood where a continuous function $u$ is strictly negative, `signedNegPartFun u`
agrees locally with $u$, so every local operator `ΦMinus` makes `repairedSplittingOp` agree with
`ΦMinus u` on the open unsaturated region $\{u < 0\}$. -/
theorem repairedSplittingOp_eq_on_unsaturated (ΦMinus ΦPlus : (ℝ → ℝ) → ℝ → ℝ)
    (hLocal : ∀ (v w : ℝ → ℝ) (y : ℝ), v =ᶠ[𝓝 y] w → ΦMinus v y = ΦMinus w y)
    {u : ℝ → ℝ} {x : ℝ} (hu_cont : ContinuousAt u x) (hu_neg : u x < 0) :
    repairedSplittingOp ΦMinus ΦPlus u x = ΦMinus u x := by
  have hev : signedNegPartFun u =ᶠ[𝓝 x] u := by
    filter_upwards [hu_cont.eventually (gt_mem_nhds hu_neg)] with y hy
    rw [signedNegPartFun_eq_min, min_eq_right hy.le]
  rw [repairedSplittingOp, Real.sign_of_neg hu_neg, hLocal _ _ x hev]; ring

/-- On any neighborhood where a continuous function $u$ is strictly positive, `posPartFun u`
agrees locally with $u$, so every local operator `ΦPlus` makes `repairedSplittingOp` agree with
`ΦPlus u` on the open saturated region $\{u > 0\}$. -/
theorem repairedSplittingOp_eq_on_saturated (ΦMinus ΦPlus : (ℝ → ℝ) → ℝ → ℝ)
    (hLocal : ∀ (v w : ℝ → ℝ) (y : ℝ), v =ᶠ[𝓝 y] w → ΦPlus v y = ΦPlus w y)
    {u : ℝ → ℝ} {x : ℝ} (hu_cont : ContinuousAt u x) (hu_pos : 0 < u x) :
    repairedSplittingOp ΦMinus ΦPlus u x = ΦPlus u x := by
  have hev : posPartFun u =ᶠ[𝓝 x] u := by
    filter_upwards [hu_cont.eventually (lt_mem_nhds hu_pos)] with y hy
    simp [posPartFun, max_eq_right hy.le]
  rw [repairedSplittingOp, Real.sign_of_pos hu_pos, hLocal _ _ x hev]; ring

/-- On the open saturated region $\{u > 0\}$, `paperSplittingOp` (Eq. (37) with $\Phi^+(u^+)$)
also agrees with `ΦPlus u` for every local operator `ΦPlus` and continuous $u$. -/
theorem paperSplittingOp_eq_on_saturated (ΦMinus ΦPlus : (ℝ → ℝ) → ℝ → ℝ)
    (hLocal : ∀ (v w : ℝ → ℝ) (y : ℝ), v =ᶠ[𝓝 y] w → ΦPlus v y = ΦPlus w y)
    {u : ℝ → ℝ} {x : ℝ} (hu_cont : ContinuousAt u x) (hu_pos : 0 < u x) :
    paperSplittingOp ΦMinus ΦPlus u x = ΦPlus u x := by
  have hev : posPartFun u =ᶠ[𝓝 x] u := by
    filter_upwards [hu_cont.eventually (lt_mem_nhds hu_pos)] with y hy
    simp [posPartFun, max_eq_right hy.le]
  rw [paperSplittingOp, Real.sign_of_pos hu_pos, hLocal _ _ x hev]; ring

/-- Both `gardnerUnsaturatedOp c` and `saturatedLaplace1DOp` are local differential operators, so
`repairedSplittingOp` reproduces `gardnerUnsaturatedOp c u x` on $\{u < 0\}$ and
`saturatedLaplace1DOp u x` on $\{u > 0\}$ for any continuous profile $u$. -/
theorem repairedSplittingOp_gardner_consistency (c : ℝ) {u : ℝ → ℝ} {x : ℝ}
    (hu_cont : ContinuousAt u x) :
    (u x < 0 → repairedSplittingOp (gardnerUnsaturatedOp c) saturatedLaplace1DOp u x =
      gardnerUnsaturatedOp c u x) ∧
    (0 < u x → repairedSplittingOp (gardnerUnsaturatedOp c) saturatedLaplace1DOp u x =
      saturatedLaplace1DOp u x) := by
  refine ⟨fun hneg ↦ repairedSplittingOp_eq_on_unsaturated _ _ ?_ hu_cont hneg,
    fun hpos ↦ repairedSplittingOp_eq_on_saturated _ _ ?_ hu_cont hpos⟩
  · intro v w y hvw; simp only [gardnerUnsaturatedOp, hvw.iteratedDeriv_eq 2, hvw.deriv_eq]
  · intro v w y hvw; simp only [saturatedLaplace1DOp, hvw.iteratedDeriv_eq 2]

/-- Concrete counterexample on a smooth strictly unsaturated steady profile $u(x) = -1 - x$:
for every $x > -1$ (in particular on $[0, 1]$) and every nonzero Gardner parameter $c \neq 0$,
$u(x) < 0$, the exact unsaturated residual `gardnerUnsaturatedOp c u x` vanishes, and
`repairedSplittingOp` vanishes, whereas literal `paperSplittingOp` evaluates to $2 c \neq 0$. -/
theorem paperSplittingOp_counterexample_unsaturated {c x : ℝ} (hc : c ≠ 0) (hx : -1 < x) :
    let u := fun y : ℝ ↦ -1 - y
    u x < 0 ∧ gardnerUnsaturatedOp c u x = 0 ∧
      repairedSplittingOp (gardnerUnsaturatedOp c) saturatedLaplace1DOp u x = 0 ∧
      paperSplittingOp (gardnerUnsaturatedOp c) saturatedLaplace1DOp u x = 2 * c ∧
      paperSplittingOp (gardnerUnsaturatedOp c) saturatedLaplace1DOp u x ≠
        gardnerUnsaturatedOp c u x := by
  intro u
  have hux : u x < 0 := by dsimp [u]; linarith
  have hu_deriv : ∀ y : ℝ, HasDerivAt u (-1) y := fun y ↦
    ((hasDerivAt_const y (-1 : ℝ)).sub (hasDerivAt_id y)).congr_deriv (by ring)
  have hu_d2 : iteratedDeriv 2 u x = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      funext fun y ↦ (hu_deriv y).deriv, deriv_const]
  have hgard_u : gardnerUnsaturatedOp c u x = 0 := by
    rw [gardnerUnsaturatedOp, hu_d2, (hu_deriv x).deriv]; ring
  have hrep : repairedSplittingOp (gardnerUnsaturatedOp c) saturatedLaplace1DOp u x = 0 := by
    rw [(repairedSplittingOp_gardner_consistency c (hu_deriv x).continuousAt).1 hux, hgard_u]
  have hneg_eq : negPartMagFun u =ᶠ[𝓝 x] fun y : ℝ ↦ 1 + y := by
    filter_upwards [lt_mem_nhds hx] with y hy
    simp only [negPartMagFun, u]; rw [max_eq_right (by linarith)]; ring
  have hw_deriv : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ 1 + z) 1 y := fun y ↦
    ((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)).congr_deriv (by ring)
  have hw_d2 : iteratedDeriv 2 (fun z : ℝ ↦ 1 + z) x = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      funext fun y ↦ (hw_deriv y).deriv, deriv_const]
  have hgard_um : gardnerUnsaturatedOp c (negPartMagFun u) x = 2 * c := by
    rw [gardnerUnsaturatedOp, hneg_eq.iteratedDeriv_eq 2, hneg_eq.deriv_eq, hw_d2,
      (hw_deriv x).deriv]; ring
  have hpap : paperSplittingOp (gardnerUnsaturatedOp c) saturatedLaplace1DOp u x = 2 * c := by
    rw [paperSplittingOp, Real.sign_of_neg hux, hgard_um]; ring
  exact ⟨hux, hgard_u, hrep, hpap, by rw [hpap, hgard_u]; exact mul_ne_zero two_ne_zero hc⟩

/-! ### 5. Derivative Singularity and Second-Derivative Blowup at a Water-Table Transition -/

/-- One-sided derivatives of `posPartFun u` at a transition point $u(x_0) = 0$: if $u$ has
derivative $d$ at $x_0$, then $u^+$ has right derivative $\max(0, d)$ on $[x_0, \infty)$ and left
derivative $\min(0, d)$ on $(-\infty, x_0]$, with jump $\max(0, d) - \min(0, d) = |d|$. -/
theorem hasDerivWithinAt_posPartFun_at_transition {u : ℝ → ℝ} {x₀ d : ℝ}
    (hu₀ : u x₀ = 0) (hd : HasDerivAt u d x₀) :
    HasDerivWithinAt (posPartFun u) (max 0 d) (Ici x₀) x₀ ∧
      HasDerivWithinAt (posPartFun u) (min 0 d) (Iic x₀) x₀ ∧ max 0 d - min 0 d = |d| := by
  have hslope_right : Tendsto (slope u x₀) (𝓝[Ioi x₀] x₀) (𝓝 d) := by
    have h := hd.hasDerivWithinAt (s := Ici x₀)
    rwa [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at h
  have hslope_left : Tendsto (slope u x₀) (𝓝[Iio x₀] x₀) (𝓝 d) := by
    have h := hd.hasDerivWithinAt (s := Iic x₀)
    rwa [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right] at h
  refine ⟨?_, ?_, ?_⟩
  · rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
    have hcmax : Continuous (fun z : ℝ ↦ max 0 z) := continuous_const.max continuous_id
    refine (hcmax.continuousAt.tendsto.comp hslope_right).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [Function.comp_def, slope_def_field, posPartFun, hu₀, max_self, sub_zero]
    calc
      max (0 : ℝ) (u y / (y - x₀)) = max (0 / (y - x₀)) (u y / (y - x₀)) := by rw [zero_div]
      _ = max 0 (u y) / (y - x₀) := max_div_div_right (sub_pos.mpr hy).le 0 (u y)
  · rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right]
    have hcmin : Continuous (fun z : ℝ ↦ min 0 z) := continuous_const.min continuous_id
    refine (hcmin.continuousAt.tendsto.comp hslope_left).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hpos_inv : 0 < -(y - x₀)⁻¹ := neg_pos.mpr (inv_lt_zero.mpr (sub_neg.mpr hy))
    simp only [Function.comp_def, slope_def_field, posPartFun, hu₀, max_self, sub_zero]
    rw [div_eq_inv_mul, div_eq_inv_mul]
    have h2 := congrArg Neg.neg (mul_max_of_nonneg (0 : ℝ) (u y) hpos_inv.le)
    simp only [mul_zero, neg_neg, neg_mul] at h2
    symm; rw [h2]
    rcases le_total 0 ((y - x₀)⁻¹ * u y) with hle | hle
    · rw [max_eq_left (by linarith), min_eq_left hle, neg_zero]
    · rw [max_eq_right (by linarith), min_eq_right hle, neg_neg]
  · rcases le_total 0 d with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, abs_of_nonneg hle, sub_zero]
    · rw [max_eq_left hle, min_eq_right hle, abs_of_nonpos hle, zero_sub]

/-- Lack of differentiability of $u^+$ at any transverse saturated–unsaturated transition: if
$u(x_0) = 0$ and $u$ has nonzero derivative $d \neq 0$ at $x_0$, then `posPartFun u` is not
differentiable at $x_0$. -/
theorem not_differentiableAt_posPartFun_of_transverse {u : ℝ → ℝ} {x₀ d : ℝ}
    (hu₀ : u x₀ = 0) (hd : HasDerivAt u d x₀) (hd_ne : d ≠ 0) :
    ¬ DifferentiableAt ℝ (posPartFun u) x₀ := by
  intro hdiff
  obtain ⟨hR, hL, hjump⟩ := hasDerivWithinAt_posPartFun_at_transition hu₀ hd
  have heqR : deriv (posPartFun u) x₀ = max 0 d :=
    (uniqueDiffOn_Ici x₀ x₀ self_mem_Ici).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hR
  have heqL : deriv (posPartFun u) x₀ = min 0 d :=
    (uniqueDiffOn_Iic x₀ x₀ self_mem_Iic).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hL
  exact hd_ne (abs_eq_zero.mp (by linarith))

private lemma second_diff_le_of_iteratedDeriv_two_le {f : ℝ → ℝ} {x₀ h M : ℝ}
    (hh : 0 < h) (hf : ContDiff ℝ 2 f)
    (hM : ∀ x ∈ Icc (x₀ - h) (x₀ + h), |iteratedDeriv 2 f x| ≤ M) :
    |f (x₀ + h) - 2 * f x₀ + f (x₀ - h)| ≤ 2 * M * h ^ 2 := by
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hM x₀ ⟨by linarith, by linarith⟩)
  have hf_diff1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf'_diff : Differentiable ℝ (deriv f) := by
    have h1 := hf.differentiable_iteratedDeriv 1 (by norm_num); rwa [iteratedDeriv_one] at h1
  have h_d2_eq : ∀ z, deriv (deriv f) z = iteratedDeriv 2 f z := fun z ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  let g : ℝ → ℝ := fun t ↦ f (x₀ + t) + f (x₀ - t)
  have hg_deriv : ∀ t, HasDerivAt g (deriv f (x₀ + t) - deriv f (x₀ - t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ f (x₀ + s)) (deriv f (x₀ + t) * 1) t := by
      have hadd : HasDerivAt (fun s ↦ x₀ + s) (0 + 1) t :=
        (hasDerivAt_const t x₀).add (hasDerivAt_id t)
      exact ((hf_diff1 (x₀ + t)).hasDerivAt.comp t hadd).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ f (x₀ - s)) (deriv f (x₀ - t) * (-1)) t := by
      have hsub : HasDerivAt (fun s ↦ x₀ - s) (0 - 1) t :=
        (hasDerivAt_const t x₀).sub (hasDerivAt_id t)
      exact ((hf_diff1 (x₀ - t)).hasDerivAt.comp t hsub).congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by ring)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope g hh
    (continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt).continuousOn
    (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
  have hc_pos : 0 < c := hc_mem.1
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (deriv f) (by linarith : x₀ - c < x₀ + c)
    hf'_diff.continuous.continuousOn hf'_diff.differentiableOn
  have hξ_in : ξ ∈ Icc (x₀ - h) (x₀ + h) :=
    ⟨by linarith [hξ_mem.1, hc_mem.2], by linarith [hξ_mem.2, hc_mem.2]⟩
  have h_f'_diff : deriv f (x₀ + c) - deriv f (x₀ - c) = iteratedDeriv 2 f ξ * (2 * c) := by
    rw [show x₀ + c - (x₀ - c) = 2 * c by ring] at hξ_eq
    rw [← h_d2_eq ξ, hξ_eq, div_mul_cancel₀ _ (by positivity)]
  have h_g_diff : f (x₀ + h) - 2 * f x₀ + f (x₀ - h) = iteratedDeriv 2 f ξ * (2 * c * h) := by
    have hg0 : g h - g 0 = f (x₀ + h) - 2 * f x₀ + f (x₀ - h) := by
      simp only [g, add_zero, sub_zero]; ring
    rw [← hg0, show g h - g 0 = deriv g c * h by rw [hc_eq, sub_zero, div_mul_cancel₀ _ hh.ne'],
      (hg_deriv c).deriv, h_f'_diff]; ring
  rw [h_g_diff, abs_mul, abs_of_pos (by positivity : 0 < 2 * c * h)]
  calc
    |iteratedDeriv 2 f ξ| * (2 * c * h) ≤ M * (2 * c * h) :=
      mul_le_mul_of_nonneg_right (hM ξ hξ_in) (by positivity)
    _ ≤ M * (2 * h ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith [hc_mem.2]) hM_nonneg
    _ = 2 * M * h ^ 2 := by ring

/-- Unboundedness of second derivatives of smooth approximations across a transverse
saturated–unsaturated transition (explaining the second-derivative blowup of polynomial / Chebfun
approximations to $u^+$): if $a < x_0 < b$, $u(x_0) = 0$, $u$ has nonzero derivative $d \neq 0$
at $x_0$, and $p_n : \mathbb{R} \to \mathbb{R}$ is any sequence of $C^2$ functions converging
pointwise to `posPartFun u` on $[a, b]$, then $\sup_{x \in [a, b]} |p_n''(x)|$ is unbounded. -/
theorem unbounded_iteratedDeriv_two_of_tendsto_posPartFun {u : ℝ → ℝ} {p : ℕ → ℝ → ℝ}
    {a b x₀ d : ℝ} (ha : a < x₀) (hb : x₀ < b) (hu₀ : u x₀ = 0)
    (hd : HasDerivAt u d x₀) (hd_ne : d ≠ 0)
    (hp_smooth : ∀ n, ContDiff ℝ 2 (p n))
    (hp_lim : ∀ x ∈ Icc a b, Tendsto (fun n ↦ p n x) atTop (𝓝 (posPartFun u x))) :
    ∀ M : ℝ, ∃ n : ℕ, ∃ x ∈ Icc a b, M < |iteratedDeriv 2 (p n) x| := by
  intro M; by_contra! hbound
  let δ : ℝ := min (x₀ - a) (b - x₀)
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hpos_x₀ : posPartFun u x₀ = 0 := by simp [posPartFun, hu₀]
  have h_lim_ineq : ∀ h : ℝ, 0 < h → h ≤ δ →
      |(posPartFun u (x₀ + h) + posPartFun u (x₀ - h)) / h| ≤ 2 * M * h := by
    intro h hh hhδ
    have h_sub : Icc (x₀ - h) (x₀ + h) ⊆ Icc a b := fun x hx ↦
      ⟨by linarith [hx.1, hhδ.trans (min_le_left _ _)],
       by linarith [hx.2, hhδ.trans (min_le_right _ _)]⟩
    have hp_step : ∀ n : ℕ, |(p n (x₀ + h) - 2 * p n x₀ + p n (x₀ - h)) / h| ≤ 2 * M * h := by
      intro n
      have hsd := second_diff_le_of_iteratedDeriv_two_le hh (hp_smooth n)
        (fun x hx ↦ hbound n x (h_sub hx))
      rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]; linarith [hsd]
    have hx_plus : x₀ + h ∈ Icc a b := h_sub ⟨by linarith, by linarith⟩
    have hx_zero : x₀ ∈ Icc a b := h_sub ⟨by linarith, by linarith⟩
    have hx_minus : x₀ - h ∈ Icc a b := h_sub ⟨by linarith, by linarith⟩
    have hcomb : Tendsto (fun n ↦ p n (x₀ + h) - 2 * p n x₀ + p n (x₀ - h)) atTop
        (𝓝 (posPartFun u (x₀ + h) - 2 * posPartFun u x₀ + posPartFun u (x₀ - h))) :=
      ((hp_lim (x₀ + h) hx_plus).sub ((hp_lim x₀ hx_zero).const_mul 2)).add
        (hp_lim (x₀ - h) hx_minus)
    have hdiv := (hcomb.div_const h).abs
    rw [hpos_x₀, mul_zero, sub_zero] at hdiv
    exact le_of_tendsto' hdiv hp_step
  obtain ⟨hR, hL, hjump⟩ := hasDerivWithinAt_posPartFun_at_transition hu₀ hd
  have hR_lim : Tendsto (fun h : ℝ ↦ posPartFun u (x₀ + h) / h) (𝓝[>] 0) (𝓝 (max 0 d)) := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hR
    have hmap : Tendsto (fun h : ℝ ↦ x₀ + h) (𝓝[>] 0) (𝓝[Ioi x₀] x₀) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun h : ℝ ↦ x₀ + h) := continuous_const.add continuous_id
        have ht : Tendsto (fun h : ℝ ↦ x₀ + h) (𝓝 0) (𝓝 (x₀ + 0)) := hc.continuousAt.tendsto
        rw [add_zero] at ht; exact ht.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        change x₀ < x₀ + h; linarith
    refine (hR.comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    change slope (posPartFun u) x₀ (x₀ + h) = posPartFun u (x₀ + h) / h
    rw [slope_def_field, hpos_x₀, sub_zero, add_sub_cancel_left]
  have hL_lim : Tendsto (fun h : ℝ ↦ posPartFun u (x₀ - h) / h) (𝓝[>] 0) (𝓝 (-min 0 d)) := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right] at hL
    have hmap : Tendsto (fun h : ℝ ↦ x₀ - h) (𝓝[>] 0) (𝓝[Iio x₀] x₀) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun h : ℝ ↦ x₀ - h) := continuous_const.sub continuous_id
        have ht : Tendsto (fun h : ℝ ↦ x₀ - h) (𝓝 0) (𝓝 (x₀ - 0)) := hc.continuousAt.tendsto
        rw [sub_zero] at ht; exact ht.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        change x₀ - h < x₀; linarith
    refine (hL.neg.comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    change -slope (posPartFun u) x₀ (x₀ - h) = posPartFun u (x₀ - h) / h
    rw [slope_def_field, hpos_x₀, sub_zero, show x₀ - h - x₀ = -h by ring, div_neg, neg_neg]
  have h_lhs_tendsto : Tendsto
      (fun h : ℝ ↦ |(posPartFun u (x₀ + h) + posPartFun u (x₀ - h)) / h|)
      (𝓝[>] 0) (𝓝 |d|) := by
    have hsum := (hR_lim.add hL_lim).abs
    rw [show |max 0 d + -min 0 d| = |d| by rw [← sub_eq_add_neg, hjump, abs_abs]] at hsum
    refine hsum.congr' ?_
    filter_upwards with h
    rw [add_div]
  have h_rhs_tendsto : Tendsto (fun h : ℝ ↦ 2 * M * h) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ ↦ 2 * M * h) := continuous_const.mul continuous_id
    have ht : Tendsto (fun h : ℝ ↦ 2 * M * h) (𝓝 0) (𝓝 (2 * M * 0)) := hc.continuousAt.tendsto
    rw [mul_zero] at ht; exact ht.mono_left nhdsWithin_le_nhds
  have h_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      |(posPartFun u (x₀ + h) + posPartFun u (x₀ - h)) / h| ≤ 2 * M * h := by
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with h hh using h_lim_ineq h hh.1 hh.2.le
  exact (abs_pos.mpr hd_ne).not_ge (le_of_tendsto_of_tendsto h_lhs_tendsto h_rhs_tendsto h_ev)

end Papers.arxiv_2606_18118
