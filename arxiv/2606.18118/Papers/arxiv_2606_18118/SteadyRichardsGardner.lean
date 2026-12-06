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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2606_18118.NonlinearBVP

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Steady-State Richards Equation, Implicit L-Scheme, and Gardner Infiltration BVP

This module formalizes Sections 3.1, 3.2, and 3.3 of Nicolae Suciu, *"Programming with Chebfun.
Case study: Richards equation"*, `arXiv:2606.18118`, under standard Lean axioms:

1. **Richards' equation, pressure-potential sign transformation, Celia's modified Picard iteration,
   implicit $L$-scheme, and Gardner closure**:
   Darcy flux in pressure head (`headFlux`) and pressure potential (`potentialFlux`), exact sign
   transformation and conservation equivalence with `steadyRichardsOp`, backward-Euler Picard
   residual (`picardRichardsResidual`), first-order water-content Taylor expansion
   (`thetaTaylorApprox`), Celia's $\tau$-scaled modified Picard residual (`celiaModPicardResidual`)
   and printed residual (`paperModPicardResidual`), steady-state implicit $L$-scheme residual
   (`steadyLRichardsResidual`) with fixed-point consistency and List--Radu variational $L^2$ energy
   contraction, and the exponential Gardner closure (`gardnerConductivity`).
2. **Gardner nonlinear infiltration BVP, Newton--Fréchet linearization, and implicit $L$-scheme**:
   Homogeneous and uptake operators (`gardnerHomogOp`, `gardnerUptakeOp`), boundary operators
   (`gardnerLeftBC`, `gardnerRightBC`), equivalence with steady-state Richards conservation and
   flux, explicit linearized operators (`gardnerFrechetOp`, `gardnerFrechetUptakeOp`,
   `gardnerFrechetLeftBC`, `gardnerFrechetRightBC`) with exact Gateaux derivatives and Taylor
   remainders, and stationary-iterate equivalence of `IsGardnerImplicitLStep` with `IsBVPSolution`.
3. **Closed-form Kirchhoff--Gardner exact solution, uniqueness, benchmark family, and root uptake**:
   Kirchhoff potential (`gardnerKirchhoff`) and exact solution (`gardnerExactSol`), convex
   combination and unconditional positivity on $(-\infty, 2]$ for all $a, q, c > 0$, smoothness on
   an open neighborhood of $(-\infty, 2]$, verification and $C^2$ uniqueness of `IsBVPSolution` on
   $[0, 2]$, benchmark instantiation for $a = 1$, $q = 1 / 10$, $b_{\mathrm{val}} = 1$,
   $c \in \{1 / 2, 1, 3 / 2, 2\}$, and piecewise-constant `rootWaterUptake` with exact integrated
   flux balance $K(u(x))(u'(x) + 1) = q - \int_0^x f(t)\,\mathrm{d}t = q - q h \min(x, h)$.

## Main declarations

* `Papers.arxiv_2606_18118.headFlux`, `Papers.arxiv_2606_18118.potentialFlux`,
  `Papers.arxiv_2606_18118.steadyRichardsOp`,
  `Papers.arxiv_2606_18118.headFlux_neg_eq_potentialFlux`,
  `Papers.arxiv_2606_18118.neg_deriv_headFlux_eq_iff_steadyRichardsOp`
* `Papers.arxiv_2606_18118.picardRichardsResidual`, `Papers.arxiv_2606_18118.thetaTaylorApprox`,
  `Papers.arxiv_2606_18118.celiaModPicardResidual`,
  `Papers.arxiv_2606_18118.paperModPicardResidual`,
  `Papers.arxiv_2606_18118.steadyLRichardsResidual`,
  `Papers.arxiv_2606_18118.steadyLRichardsResidual_fixedPoint_iff`,
  `Papers.arxiv_2606_18118.listRadu_lScheme_variational_contraction`,
  `Papers.arxiv_2606_18118.steadyLRichards_variational_contraction`
* `Papers.arxiv_2606_18118.gardnerConductivity`, `Papers.arxiv_2606_18118.gardnerHomogOp`,
  `Papers.arxiv_2606_18118.gardnerUptakeOp`, `Papers.arxiv_2606_18118.gardnerLeftBC`,
  `Papers.arxiv_2606_18118.gardnerRightBC`,
  `Papers.arxiv_2606_18118.steadyRichardsOp_gardner_eq_neg_iff`,
  `Papers.arxiv_2606_18118.potentialFlux_gardner_eq_iff`
* `Papers.arxiv_2606_18118.gardnerFrechetOp`, `Papers.arxiv_2606_18118.gardnerFrechetUptakeOp`,
  `Papers.arxiv_2606_18118.gardnerFrechetLeftBC`,
  `Papers.arxiv_2606_18118.gardnerFrechetRightBC`,
  `Papers.arxiv_2606_18118.hasDerivAt_gardnerHomogOp`,
  `Papers.arxiv_2606_18118.hasDerivAt_gardnerUptakeOp`,
  `Papers.arxiv_2606_18118.hasDerivAt_gardnerLeftBC`,
  `Papers.arxiv_2606_18118.hasDerivAt_gardnerRightBC`,
  `Papers.arxiv_2606_18118.gardnerHomogOp_taylor_remainder`,
  `Papers.arxiv_2606_18118.IsGardnerImplicitLStep`,
  `Papers.arxiv_2606_18118.isGardnerImplicitLStep_self_iff`
* `Papers.arxiv_2606_18118.gardnerKirchhoff`, `Papers.arxiv_2606_18118.gardnerExactSol`,
  `Papers.arxiv_2606_18118.gardnerKirchhoff_convex_comb`,
  `Papers.arxiv_2606_18118.gardnerKirchhoff_pos_of_le_two`,
  `Papers.arxiv_2606_18118.isBVPSolution_gardnerExactSol`,
  `Papers.arxiv_2606_18118.eq_gardnerExactSol_of_isBVPSolution`,
  `Papers.arxiv_2606_18118.gardnerBenchmarkParams`,
  `Papers.arxiv_2606_18118.isBVPSolution_gardnerBenchmark`,
  `Papers.arxiv_2606_18118.rootWaterUptake`,
  `Papers.arxiv_2606_18118.potentialFlux_eq_sub_integral_rootWaterUptake`

## Source correspondence

`ProgammingChebfun_v3.tex`, Section 3,
Subsections 3.1--3.3 (lines 272--411):
* Subsection 3.1 (Problem formulation, lines 276--294): `headFlux`, `potentialFlux`,
  `steadyRichardsOp`,
  `headFlux_neg_eq_potentialFlux`, `neg_deriv_headFlux_eq_iff_steadyRichardsOp`,
  `gardnerConductivity`, `gardnerConductivity_pos`, `contDiff_gardnerConductivity`,
  `deriv_gardnerConductivity`.
* Subsection 3.2 (Implicit $L$-scheme for Richards Equation, lines 296--316):
  `picardRichardsResidual`, `thetaTaylorApprox`, `celiaModPicardResidual`,
  `paperModPicardResidual`, `steadyLRichardsResidual`, `steadyLRichardsResidual_fixedPoint_iff`,
  `listRadu_lScheme_variational_contraction`, `steadyLRichards_variational_contraction`.
* Subsection 3.3 (Chebfun solutions with Gardner model, Equations (21)--(23), lines 318--411):
  `gardnerHomogOp`, `gardnerUptakeOp`, `gardnerLeftBC`,
  `gardnerRightBC`, `steadyRichardsOp_gardner_eq_neg_iff`, `potentialFlux_gardner_eq_iff`,
  `gardnerFrechetOp`, `gardnerFrechetUptakeOp`, `gardnerFrechetLeftBC`, `gardnerFrechetRightBC`,
  `hasDerivAt_gardnerHomogOp`, `hasDerivAt_gardnerUptakeOp`, `hasDerivAt_gardnerLeftBC`,
  `hasDerivAt_gardnerRightBC`, `gardnerHomogOp_taylor_remainder`, `IsGardnerImplicitLStep`,
  `isGardnerImplicitLStep_self_iff`, `gardnerKirchhoff`, `gardnerExactSol`,
  `isBVPSolution_gardnerExactSol`, `eq_gardnerExactSol_of_isBVPSolution`,
  `gardnerBenchmarkParams`, `rootWaterUptake`, `potentialFlux_eq_sub_integral_rootWaterUptake`.

## Formalization Notes

* In `arXiv:2606.18118v3`, Subsection 3.2, line 305, substituting the
  first-order Taylor expansion $\theta^{j,k+1} \approx \theta^{j,k} + \theta'(\psi^{j,k})
  (\psi^{j,k+1} - \psi^{j,k})$ into $(\theta^{j,k+1} - \theta^{j-1}) / \tau$ yields
  $(\theta'(\psi^{j,k}) / \tau)(\psi^{j,k+1} - \psi^{j,k}) + (\theta^{j,k} - \theta^{j-1}) / \tau$
  (`celiaModPicardResidual`), whereas Equation (19) omits the $1 / \tau$ factor on the
  first term (and prints superscript $j-1,k$ on $d\theta / d\psi$). Both agree at $\tau = 1$ and at
  any fixed point $\psi^{j,k+1} = \psi^{j,k}$, while
  `paperModPicardResidual_ne_picard_of_tau_ne_one` exhibits their difference for $\tau \notin
  \{0, 1\}$ and linear $\theta = \mathrm{id}$.
  (Additionally, the verbatim snippet on line 331 writes `u*diff(u,2)-c*diff(u)*(diff(u)+1)` with an
  extraneous `u*` factor compared to Equation (21); see
  `verbatimChebopGardnerOp_ne_zero_on_exactSol`.)
-/

public section

open Filter MeasureTheory Set
open scoped Topology ContDiff NNReal

namespace Papers.arxiv_2606_18118

/-! ### Part 1: Steady-State Richards' Equation, Sign Transformation, L-Scheme, and Closure -/

/-- One-dimensional Darcy water flux in pressure head $\psi_{\mathrm{head}}$ ($z$ downward):
$q_{\mathrm{head}}(z) = -K_{\mathrm{head}}(\psi_{\mathrm{head}}(z))(\psi_{\mathrm{head}}'(z) - 1)$.
-/
noncomputable def headFlux (K_head ψ_head : ℝ → ℝ) (z : ℝ) : ℝ :=
  -K_head (ψ_head z) * (deriv ψ_head z - 1)
theorem headFlux_def (K_head ψ_head : ℝ → ℝ) :
    headFlux K_head ψ_head = fun z : ℝ ↦ -K_head (ψ_head z) * (deriv ψ_head z - 1) := by rfl
@[simp, grind =] theorem headFlux_apply (K_head ψ_head : ℝ → ℝ) (z : ℝ) :
    headFlux K_head ψ_head z = -K_head (ψ_head z) * (deriv ψ_head z - 1) := by rfl

/-- One-dimensional Darcy water flux in pressure potential $u = -\psi_{\mathrm{head}}$ with
$K(u) = K_{\mathrm{head}}(-u)$: $q(z) = K(u(z))(u'(z) + 1)$. -/
noncomputable def potentialFlux (K u : ℝ → ℝ) (z : ℝ) : ℝ :=
  K (u z) * (deriv u z + 1)
theorem potentialFlux_def (K u : ℝ → ℝ) :
    potentialFlux K u = fun z : ℝ ↦ K (u z) * (deriv u z + 1) := by rfl
@[simp, grind =] theorem potentialFlux_apply (K u : ℝ → ℝ) (z : ℝ) :
    potentialFlux K u z = K (u z) * (deriv u z + 1) := by rfl

/-- Steady-state one-dimensional Richards operator in pressure-potential form:
$\frac{\mathrm{d}}{\mathrm{d}z}[K(u(z))(u'(z) + 1)]$. -/
noncomputable def steadyRichardsOp (K u : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (potentialFlux K u) z
theorem steadyRichardsOp_def (K u : ℝ → ℝ) :
    steadyRichardsOp K u = fun z : ℝ ↦ deriv (potentialFlux K u) z := by rfl
@[simp, grind =] theorem steadyRichardsOp_apply (K u : ℝ → ℝ) (z : ℝ) :
    steadyRichardsOp K u z = deriv (potentialFlux K u) z := by rfl

/-- **Exact Darcy-flux sign transformation**: for $u$ differentiable at $z$ and
$\psi_{\mathrm{head}} = -u$, `headFlux (fun s ↦ K (-s)) (-u) z = potentialFlux K u z`. -/
theorem headFlux_neg_eq_potentialFlux (K : ℝ → ℝ) {u : ℝ → ℝ} {z : ℝ}
    (hu : DifferentiableAt ℝ u z) :
    headFlux (fun s ↦ K (-s)) (-u) z = potentialFlux K u z := by
  simp only [headFlux_apply, potentialFlux_apply, Pi.neg_apply, neg_neg, hu.hasDerivAt.neg.deriv]
  ring

/-- Function-level flux identity between `headFlux` at $-u$ and `potentialFlux` for differentiable
$u$. -/
theorem headFlux_neg_eq_potentialFlux_fun (K : ℝ → ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) :
    headFlux (fun s ↦ K (-s)) (-u) = potentialFlux K u :=
  funext fun z ↦ headFlux_neg_eq_potentialFlux K (hu z)

/-- When $u$ is differentiable near $z$, `deriv (headFlux (fun s ↦ K (-s)) (-u)) z` equals
`steadyRichardsOp K u z`. -/
theorem deriv_headFlux_neg_eq_steadyRichardsOp (K : ℝ → ℝ) {u : ℝ → ℝ} {z : ℝ}
    (hu : ∀ᶠ ζ in 𝓝 z, DifferentiableAt ℝ u ζ) :
    deriv (headFlux (fun s ↦ K (-s)) (-u)) z = steadyRichardsOp K u z :=
  Filter.EventuallyEq.deriv_eq (hu.mono fun _ hζ ↦ headFlux_neg_eq_potentialFlux K hζ)

/-- **Steady-state conservation sign equivalence**: for differentiable $u$, pressure-head
conservation $-q_{\mathrm{head}}'(z) = f(z)$ at $\psi_{\mathrm{head}} = -u$ is equivalent to
`steadyRichardsOp K u z = -f z`. -/
theorem neg_deriv_headFlux_eq_iff_steadyRichardsOp (K : ℝ → ℝ) {u f : ℝ → ℝ}
    (hu : Differentiable ℝ u) (z : ℝ) :
    -deriv (headFlux (fun s ↦ K (-s)) (-u)) z = f z ↔ steadyRichardsOp K u z = -f z := by
  rw [deriv_headFlux_neg_eq_steadyRichardsOp K (Eventually.of_forall fun ζ ↦ hu ζ)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! #### Celia's Modified Picard Iteration and the Stabilized Implicit $L$-Scheme -/

/-- Backward-Euler simple Picard residual for Richards' equation in pressure-head form. -/
noncomputable def picardRichardsResidual (θ K : ℝ → ℝ) (τ : ℝ)
    (ψPrev ψCurr ψNext : ℝ → ℝ) (z : ℝ) : ℝ :=
  (θ (ψNext z) - θ (ψPrev z)) / τ - deriv (fun ζ ↦ K (ψCurr ζ) * (deriv ψNext ζ - 1)) z
theorem picardRichardsResidual_def (θ K : ℝ → ℝ) (τ : ℝ) (ψPrev ψCurr ψNext : ℝ → ℝ) :
    picardRichardsResidual θ K τ ψPrev ψCurr ψNext = fun z : ℝ ↦
      (θ (ψNext z) - θ (ψPrev z)) / τ - deriv (fun ζ ↦ K (ψCurr ζ) * (deriv ψNext ζ - 1)) z := by
  rfl
@[simp, grind =] theorem picardRichardsResidual_apply (θ K : ℝ → ℝ) (τ : ℝ)
    (ψPrev ψCurr ψNext : ℝ → ℝ) (z : ℝ) :
    picardRichardsResidual θ K τ ψPrev ψCurr ψNext z =
      (θ (ψNext z) - θ (ψPrev z)) / τ - deriv (fun ζ ↦ K (ψCurr ζ) * (deriv ψNext ζ - 1)) z := by
  rfl

/-- First-order Taylor expansion of volumetric water content $\theta(\psi_{\mathrm{next}})$ about
$\psi_{\mathrm{curr}}$. -/
noncomputable def thetaTaylorApprox (θ : ℝ → ℝ) (ψCurr ψNext : ℝ) : ℝ :=
  θ ψCurr + deriv θ ψCurr * (ψNext - ψCurr)
theorem thetaTaylorApprox_def (θ : ℝ → ℝ) (ψCurr ψNext : ℝ) :
    thetaTaylorApprox θ ψCurr ψNext = θ ψCurr + deriv θ ψCurr * (ψNext - ψCurr) := by rfl
@[simp, grind =] theorem thetaTaylorApprox_apply (θ : ℝ → ℝ) (ψCurr ψNext : ℝ) :
    thetaTaylorApprox θ ψCurr ψNext = θ ψCurr + deriv θ ψCurr * (ψNext - ψCurr) := by rfl

/-- Value and derivative of `thetaTaylorApprox` at the expansion point $\psi_{\mathrm{curr}}$. -/
theorem hasDerivAt_thetaTaylorApprox (θ : ℝ → ℝ) (ψCurr : ℝ) :
    thetaTaylorApprox θ ψCurr ψCurr = θ ψCurr ∧
      HasDerivAt (fun s ↦ thetaTaylorApprox θ ψCurr s) (deriv θ ψCurr) ψCurr := by
  refine ⟨by simp [thetaTaylorApprox_apply], ?_⟩
  have hmul := ((hasDerivAt_id ψCurr).sub_const ψCurr).const_mul (deriv θ ψCurr)
  exact ((hmul.const_add (θ ψCurr)).congr_deriv (mul_one _)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

/-- Celia's $\tau$-scaled modified Picard residual obtained by substituting `thetaTaylorApprox` into
`picardRichardsResidual`. -/
noncomputable def celiaModPicardResidual (θ K : ℝ → ℝ) (τ : ℝ)
    (ψPrev ψCurr ψNext : ℝ → ℝ) (z : ℝ) : ℝ :=
  (deriv θ (ψCurr z) * (ψNext z - ψCurr z) + (θ (ψCurr z) - θ (ψPrev z))) / τ -
    deriv (fun ζ ↦ K (ψCurr ζ) * (deriv ψNext ζ - 1)) z
theorem celiaModPicardResidual_def (θ K : ℝ → ℝ) (τ : ℝ) (ψPrev ψCurr ψNext : ℝ → ℝ) :
    celiaModPicardResidual θ K τ ψPrev ψCurr ψNext = fun z : ℝ ↦
      (deriv θ (ψCurr z) * (ψNext z - ψCurr z) + (θ (ψCurr z) - θ (ψPrev z))) / τ -
        deriv (fun ζ ↦ K (ψCurr ζ) * (deriv ψNext ζ - 1)) z := by rfl
@[simp, grind =] theorem celiaModPicardResidual_apply (θ K : ℝ → ℝ) (τ : ℝ)
    (ψPrev ψCurr ψNext : ℝ → ℝ) (z : ℝ) :
    celiaModPicardResidual θ K τ ψPrev ψCurr ψNext z =
      (deriv θ (ψCurr z) * (ψNext z - ψCurr z) + (θ (ψCurr z) - θ (ψPrev z))) / τ -
        deriv (fun ζ ↦ K (ψCurr ζ) * (deriv ψNext ζ - 1)) z := by rfl

/-- Exact algebraic derivation of `celiaModPicardResidual` from `thetaTaylorApprox`. -/
theorem celiaModPicardResidual_eq_taylor_sub (θ K : ℝ → ℝ) (τ : ℝ)
    (ψPrev ψCurr ψNext : ℝ → ℝ) (z : ℝ) :
    celiaModPicardResidual θ K τ ψPrev ψCurr ψNext z =
      (thetaTaylorApprox θ (ψCurr z) (ψNext z) - θ (ψPrev z)) / τ -
        deriv (fun ζ ↦ K (ψCurr ζ) * (deriv ψNext ζ - 1)) z := by
  simp only [celiaModPicardResidual_apply, thetaTaylorApprox_apply]; ring

/-- Printed modified Picard residual omitting the $1 / \tau$ factor on the $\theta'$ increment. -/
noncomputable def paperModPicardResidual (θ K : ℝ → ℝ) (τ : ℝ)
    (ψPrev ψCurr ψNext : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv θ (ψCurr z) * (ψNext z - ψCurr z) + (θ (ψCurr z) - θ (ψPrev z)) / τ -
    deriv (fun ζ ↦ K (ψCurr ζ) * (deriv ψNext ζ - 1)) z
theorem paperModPicardResidual_def (θ K : ℝ → ℝ) (τ : ℝ) (ψPrev ψCurr ψNext : ℝ → ℝ) :
    paperModPicardResidual θ K τ ψPrev ψCurr ψNext = fun z : ℝ ↦
      deriv θ (ψCurr z) * (ψNext z - ψCurr z) + (θ (ψCurr z) - θ (ψPrev z)) / τ -
        deriv (fun ζ ↦ K (ψCurr ζ) * (deriv ψNext ζ - 1)) z := by rfl
@[simp, grind =] theorem paperModPicardResidual_apply (θ K : ℝ → ℝ) (τ : ℝ)
    (ψPrev ψCurr ψNext : ℝ → ℝ) (z : ℝ) :
    paperModPicardResidual θ K τ ψPrev ψCurr ψNext z =
      deriv θ (ψCurr z) * (ψNext z - ψCurr z) + (θ (ψCurr z) - θ (ψPrev z)) / τ -
        deriv (fun ζ ↦ K (ψCurr ζ) * (deriv ψNext ζ - 1)) z := by rfl

/-- At any Picard fixed point $\psi_{\mathrm{next}} = \psi_{\mathrm{curr}}$, both modified Picard
residuals coincide with `picardRichardsResidual`. -/
theorem modPicardResidual_fixedPoint_eq (θ K : ℝ → ℝ) (τ : ℝ) (ψPrev ψ : ℝ → ℝ) (z : ℝ) :
    celiaModPicardResidual θ K τ ψPrev ψ ψ z = picardRichardsResidual θ K τ ψPrev ψ ψ z ∧
      paperModPicardResidual θ K τ ψPrev ψ ψ z = picardRichardsResidual θ K τ ψPrev ψ ψ z := by
  simp [celiaModPicardResidual_apply, paperModPicardResidual_apply, picardRichardsResidual_apply]

/-- For linear water content $\theta = \mathrm{id}$ and $\tau \notin \{0, 1\}$,
`celiaModPicardResidual` equals `picardRichardsResidual` while `paperModPicardResidual` differs
whenever $\psi_{\mathrm{next}}(z) \neq \psi_{\mathrm{curr}}(z)$. -/
theorem paperModPicardResidual_ne_picard_of_tau_ne_one {τ : ℝ} (hτ0 : τ ≠ 0) (hτ1 : τ ≠ 1)
    (K ψPrev ψCurr ψNext : ℝ → ℝ) {z : ℝ} (hneq : ψNext z ≠ ψCurr z) :
    celiaModPicardResidual id K τ ψPrev ψCurr ψNext z =
        picardRichardsResidual id K τ ψPrev ψCurr ψNext z ∧
      paperModPicardResidual id K τ ψPrev ψCurr ψNext z ≠
        picardRichardsResidual id K τ ψPrev ψCurr ψNext z := by
  simp only [celiaModPicardResidual_apply, paperModPicardResidual_apply,
    picardRichardsResidual_apply]
  rw [deriv_id]; simp only [id_eq, one_mul]
  refine ⟨by ring, fun h ↦ ?_⟩
  have hdiff : (τ - 1) * (ψNext z - ψCurr z) = 0 := by field_simp [hτ0] at h; linarith
  exact (mul_eq_zero.mp hdiff).elim (fun h1 ↦ hτ1 (sub_eq_zero.mp h1))
    (fun h2 ↦ hneq (sub_eq_zero.mp h2))

/-- Steady-state implicit $L$-scheme residual in pressure-head form:
$L(\psi_{\mathrm{next}}(z) - \psi_{\mathrm{curr}}(z)) - \frac{\mathrm{d}}{\mathrm{d}z}
[K(\psi_{\mathrm{curr}}(z))(\psi_{\mathrm{next}}'(z) - 1)]$. -/
noncomputable def steadyLRichardsResidual (K : ℝ → ℝ) (L : ℝ)
    (ψCurr ψNext : ℝ → ℝ) (z : ℝ) : ℝ :=
  L * (ψNext z - ψCurr z) - deriv (fun ζ ↦ K (ψCurr ζ) * (deriv ψNext ζ - 1)) z
theorem steadyLRichardsResidual_def (K : ℝ → ℝ) (L : ℝ) (ψCurr ψNext : ℝ → ℝ) :
    steadyLRichardsResidual K L ψCurr ψNext = fun z : ℝ ↦
      L * (ψNext z - ψCurr z) - deriv (fun ζ ↦ K (ψCurr ζ) * (deriv ψNext ζ - 1)) z := by rfl
@[simp, grind =] theorem steadyLRichardsResidual_apply (K : ℝ → ℝ) (L : ℝ)
    (ψCurr ψNext : ℝ → ℝ) (z : ℝ) :
    steadyLRichardsResidual K L ψCurr ψNext z =
      L * (ψNext z - ψCurr z) - deriv (fun ζ ↦ K (ψCurr ζ) * (deriv ψNext ζ - 1)) z := by rfl

/-- **Fixed-point consistency of the steady-state $L$-scheme**: $\psi_{\mathrm{next}} =
\psi_{\mathrm{curr}} = \psi$ has zero residual iff $\psi$ solves homogeneous steady-state Richards.
-/
theorem steadyLRichardsResidual_fixedPoint_iff (K : ℝ → ℝ) (L : ℝ) (ψ : ℝ → ℝ) (z : ℝ) :
    steadyLRichardsResidual K L ψ ψ z = 0 ↔
      deriv (fun ζ ↦ K (ψ ζ) * (deriv ψ ζ - 1)) z = 0 := by
  simp only [steadyLRichardsResidual_apply, sub_self, mul_zero, zero_sub, neg_eq_zero]

/-! #### Variational Energy Contraction of the Stabilized $L$-Scheme (List and Radu, 2016) -/

/-- Co-coercivity of monotone, $K_\theta$-Lipschitz $\theta : \mathbb{R} \to \mathbb{R}$:
$(\theta(x) - \theta(y))^2 \le K_\theta (\theta(x) - \theta(y))(x - y)$. -/
theorem monotone_lipschitz_cocoercive {θ : ℝ → ℝ} {Kθ : ℝ≥0} (hmono : Monotone θ)
    (hlip : LipschitzWith Kθ θ) (x y : ℝ) :
    (θ x - θ y) ^ 2 ≤ (Kθ : ℝ) * ((θ x - θ y) * (x - y)) := by
  have hdist : |θ x - θ y| ≤ (Kθ : ℝ) * |x - y| := by
    simpa only [Real.dist_eq] using hlip.dist_le_mul x y
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hyx)), abs_of_nonneg (sub_nonneg.mpr hyx)] at hdist
    nlinarith [sub_nonneg.mpr (hmono hyx)]
  · have hdist' : |θ y - θ x| ≤ (Kθ : ℝ) * |y - x| := by simpa only [abs_sub_comm] using hdist
    rw [abs_of_nonneg (sub_nonneg.mpr (hmono hxy)), abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist'
    nlinarith [sub_nonneg.mpr (hmono hxy)]

private lemma listRadu_scalar_dissipation {θ : ℝ → ℝ} {Kθ : ℝ≥0} {L : ℝ}
    (hmono : Monotone θ) (hlip : LipschitzWith Kθ θ) (hKθ : 0 < (Kθ : ℝ))
    (hL : (Kθ : ℝ) / 2 ≤ L) (ψStar ψCurr ψNext : ℝ) :
    (L / 2) * (ψNext - ψStar) ^ 2 - (L / 2) * (ψCurr - ψStar) ^ 2 +
        (1 / (Kθ : ℝ) - 1 / (2 * L)) * (θ ψCurr - θ ψStar) ^ 2 ≤
      (θ ψCurr - θ ψStar + L * (ψNext - ψCurr)) * (ψNext - ψStar) := by
  have hLpos : 0 < L := by linarith
  have h1 : (1 / (Kθ : ℝ)) * (θ ψCurr - θ ψStar) ^ 2 ≤
      (θ ψCurr - θ ψStar) * (ψCurr - ψStar) := by
    rw [one_div_mul_eq_div, div_le_iff₀' hKθ]
    exact monotone_lipschitz_cocoercive hmono hlip ψCurr ψStar
  set Δθ : ℝ := θ ψCurr - θ ψStar
  set eCurr : ℝ := ψCurr - ψStar
  set δ : ℝ := ψNext - ψCurr
  have h2 : -(1 / (2 * L)) * Δθ ^ 2 ≤ Δθ * δ + (L / 2) * δ ^ 2 := by
    have hdiv : 0 ≤ (Δθ + L * δ) ^ 2 / (2 * L) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : (Δθ + L * δ) ^ 2 / (2 * L) =
        (1 / (2 * L)) * Δθ ^ 2 + Δθ * δ + (L / 2) * δ ^ 2 := by field_simp [hLpos.ne']; ring
    linarith
  rw [show ψNext - ψStar = eCurr + δ by dsimp [eCurr, δ]; ring]
  linarith [show (L / 2) * (eCurr + δ) ^ 2 - (L / 2) * eCurr ^ 2 =
      L * δ * (eCurr + δ) - (L / 2) * δ ^ 2 by ring,
    show (Δθ + L * δ) * (eCurr + δ) = Δθ * eCurr + Δθ * δ + L * δ * (eCurr + δ) by ring]

/-- One-dimensional Poincaré inequality on $[a, b]$ with right Dirichlet condition $e(b) = 0$:
$\int_a^b e(z)^2\,\mathrm{d}z \le \frac{(b - a)^2}{2} \int_a^b e'(z)^2\,\mathrm{d}z$. -/
theorem poincare_Icc_right_zero {a b : ℝ} (hab : a ≤ b) {e : ℝ → ℝ} (he : ContDiff ℝ 1 e)
    (heb : e b = 0) :
    ∫ z in a..b, (e z) ^ 2 ≤ ((b - a) ^ 2 / 2) * ∫ z in a..b, (deriv e z) ^ 2 := by
  have he_diff : Differentiable ℝ e := he.differentiable one_ne_zero
  have hde_cont : Continuous (deriv e) := he.continuous_deriv_one
  set I : ℝ := ∫ s in a..b, (deriv e s) ^ 2
  have hpt : ∀ z ∈ Set.Icc a b, (e z) ^ 2 ≤ (b - z) * I := by
    intro z hz
    rcases eq_or_lt_of_le hz.2 with rfl | hzb
    · simp [heb]
    · set c : ℝ := -e z / (b - z)
      have hbz : 0 < b - z := sub_pos.mpr hzb
      have hftc : ∫ s in z..b, deriv e s = -e z := by
        rw [intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ he_diff s)
          (hde_cont.intervalIntegrable z b), heb, zero_sub]
      have hq_nn : 0 ≤ ∫ s in z..b, (deriv e s - c) ^ 2 :=
        intervalIntegral.integral_nonneg hzb.le fun _ _ ↦ sq_nonneg _
      have hi1 : IntervalIntegrable (fun s ↦ (deriv e s) ^ 2) volume z b :=
        (hde_cont.pow 2).intervalIntegrable z b
      have hi2 : IntervalIntegrable (fun s ↦ 2 * c * deriv e s) volume z b :=
        (continuous_const.mul hde_cont).intervalIntegrable z b
      have hq_eq : ∫ s in z..b, (deriv e s - c) ^ 2 =
          (∫ s in z..b, (deriv e s) ^ 2) - (e z) ^ 2 / (b - z) := by
        rw [show (fun s ↦ (deriv e s - c) ^ 2) =
            fun s ↦ ((deriv e s) ^ 2 - 2 * c * deriv e s) + c ^ 2 by ext s; ring,
          intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
          intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul (2 * c),
          hftc, intervalIntegral.integral_const, smul_eq_mul]
        dsimp [c]; field_simp [hbz.ne']; ring
      have hsplit : (∫ s in a..z, (deriv e s) ^ 2) + (∫ s in z..b, (deriv e s) ^ 2) = I :=
        intervalIntegral.integral_add_adjacent_intervals
          ((hde_cont.pow 2).intervalIntegrable a z) hi1
      have hnn_az : 0 ≤ ∫ s in a..z, (deriv e s) ^ 2 :=
        intervalIntegral.integral_nonneg hz.1 fun _ _ ↦ sq_nonneg _
      exact (div_le_iff₀' hbz).mp (by linarith)
  have hint_e2 : IntervalIntegrable (fun z ↦ (e z) ^ 2) volume a b :=
    (he.continuous.pow 2).intervalIntegrable a b
  have hint_rhs : IntervalIntegrable (fun z ↦ (b - z) * I) volume a b :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable a b
  have hmono_int := intervalIntegral.integral_mono_on hab hint_e2 hint_rhs hpt
  have hprim : ∀ z ∈ uIcc a b,
      HasDerivAt (fun s : ℝ ↦ b * s - s ^ 2 / 2) (b - z) z := fun z _ ↦
    (((hasDerivAt_id z).const_mul b).sub ((hasDerivAt_pow 2 z).div_const 2)).congr_deriv (by ring)
  have hlin_int : ∫ z in a..b, (b - z) * I = ((b - a) ^ 2 / 2) * I := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((continuous_const.sub continuous_id).intervalIntegrable a b)]; ring
  linarith

private lemma ibp_elliptic_flux_error {a b : ℝ} {D e : ℝ → ℝ}
    (hD : ContDiff ℝ 1 D) (he : ContDiff ℝ 2 e)
    (hleft : D a * deriv e a = 0) (hright : e b = 0) :
    -∫ z in a..b, deriv (fun ζ ↦ D ζ * deriv e ζ) z * e z =
      ∫ z in a..b, D z * (deriv e z) ^ 2 := by
  set g : ℝ → ℝ := fun ζ ↦ D ζ * deriv e ζ
  have hg_c1 : ContDiff ℝ 1 g := hD.mul he.deriv'
  have he_c1 : ContDiff ℝ 1 e := he.of_le (by norm_num)
  have hprod : ∀ z ∈ uIcc a b,
      HasDerivAt (fun ζ ↦ g ζ * e ζ) (deriv g z * e z + g z * deriv e z) z :=
    fun z _ ↦ ((hg_c1.differentiable one_ne_zero z).hasDerivAt).mul
      ((he_c1.differentiable one_ne_zero z).hasDerivAt)
  have hi1 : IntervalIntegrable (fun z ↦ deriv g z * e z) volume a b :=
    (hg_c1.continuous_deriv_one.mul he_c1.continuous).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun z ↦ g z * deriv e z) volume a b :=
    (hg_c1.continuous.mul he_c1.continuous_deriv_one).intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2,
    show g b * e b - g a * e a = 0 by dsimp [g]; rw [hleft, zero_mul, hright, mul_zero, sub_zero]]
    at hftc
  rw [← show (fun z ↦ g z * deriv e z) = fun z ↦ D z * (deriv e z) ^ 2 by ext z; dsimp [g]; ring]
  linarith

/-- **Variational $L^2$ energy contraction of the List--Radu $L$-scheme on $[a, b]$**: for monotone,
$K_\theta$-Lipschitz water content $\theta$ ($K_\theta > 0$), stabilization $L \ge K_\theta / 2$,
time step $\tau > 0$, and $C^1$ conductivity $D(z) \ge K_{\min} > 0$ on $[a, b]$ ($a < b$), if
$\psi^*$ solves the backward-Euler equation and $\psi_{\mathrm{next}}$ solves the $L$-scheme step
from $\psi_{\mathrm{curr}}$ with matching left Darcy flux and right Dirichlet value, then the
$L^2(a, b)$ error contracts by $\frac{L (b - a)^2}{L (b - a)^2 + 4 \tau K_{\min}} < 1$. -/
theorem listRadu_lScheme_variational_contraction {a b τ L Kmin : ℝ} {Kθ : ℝ≥0}
    {θ D ψPrev f ψStar ψCurr ψNext : ℝ → ℝ}
    (hab : a < b) (hτ : 0 < τ) (hKmin : 0 < Kmin) (hKθ : 0 < (Kθ : ℝ))
    (hL : (Kθ : ℝ) / 2 ≤ L) (hmono : Monotone θ) (hlip : LipschitzWith Kθ θ)
    (hD_reg : ContDiff ℝ 1 D) (hD_coer : ∀ z ∈ Set.Icc a b, Kmin ≤ D z)
    (hStar_reg : ContDiff ℝ 2 ψStar) (hCurr_cont : Continuous ψCurr)
    (hNext_reg : ContDiff ℝ 2 ψNext)
    (hStar_eq : ∀ z ∈ Set.Icc a b,
      (θ (ψStar z) - θ (ψPrev z)) / τ - deriv (fun ζ ↦ D ζ * (deriv ψStar ζ - 1)) z = f z)
    (hStep_eq : ∀ z ∈ Set.Icc a b,
      (L * (ψNext z - ψCurr z) + (θ (ψCurr z) - θ (ψPrev z))) / τ -
        deriv (fun ζ ↦ D ζ * (deriv ψNext ζ - 1)) z = f z)
    (hLeftBC : -D a * (deriv ψNext a - 1) = -D a * (deriv ψStar a - 1))
    (hRightBC : ψNext b = ψStar b) :
    let γ : ℝ := L * (b - a) ^ 2 / (L * (b - a) ^ 2 + 4 * τ * Kmin)
    0 < γ ∧ γ < 1 ∧
      ∫ z in a..b, (ψNext z - ψStar z) ^ 2 ≤ γ * ∫ z in a..b, (ψCurr z - ψStar z) ^ 2 := by
  intro γ
  have hLpos : 0 < L := by linarith
  have hba : 0 < b - a := sub_pos.mpr hab
  have hden_pos : 0 < L * (b - a) ^ 2 + 4 * τ * Kmin := by positivity
  refine ⟨div_pos (by positivity) hden_pos,
    (div_lt_one hden_pos).mpr (by linarith [mul_pos hτ hKmin]), ?_⟩
  set eNext : ℝ → ℝ := fun z ↦ ψNext z - ψStar z
  set eCurr : ℝ → ℝ := fun z ↦ ψCurr z - ψStar z
  have heNext_c2 : ContDiff ℝ 2 eNext := hNext_reg.sub hStar_reg
  have heNext_c1 : ContDiff ℝ 1 eNext := heNext_c2.of_le (by norm_num)
  have hdeNext : deriv eNext = fun ζ ↦ deriv ψNext ζ - deriv ψStar ζ := funext fun ζ ↦
    ((hNext_reg.differentiable (by norm_num) ζ).hasDerivAt.sub
      (hStar_reg.differentiable (by norm_num) ζ).hasDerivAt).deriv
  have hflux_diff : ∀ z, deriv (fun ζ ↦ D ζ * (deriv ψNext ζ - 1)) z -
      deriv (fun ζ ↦ D ζ * (deriv ψStar ζ - 1)) z = deriv (fun ζ ↦ D ζ * deriv eNext ζ) z := by
    intro z
    have hf1 : DifferentiableAt ℝ (fun ζ ↦ D ζ * (deriv ψNext ζ - 1)) z :=
      (hD_reg.differentiable one_ne_zero z).mul
        ((hNext_reg.deriv'.differentiable one_ne_zero z).sub_const 1)
    have hf2 : DifferentiableAt ℝ (fun ζ ↦ D ζ * (deriv ψStar ζ - 1)) z :=
      (hD_reg.differentiable one_ne_zero z).mul
        ((hStar_reg.deriv'.differentiable one_ne_zero z).sub_const 1)
    rw [← (hf1.hasDerivAt.sub hf2.hasDerivAt).deriv]
    congr 1; ext ζ; simp only [Pi.sub_apply, hdeNext]; ring
  have hθ_coeff : 0 ≤ 1 / (Kθ : ℝ) - 1 / (2 * L) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hKθ (by linarith))
  have hpt_ineq : ∀ z ∈ Set.Icc a b,
      (L / 2) * (eNext z) ^ 2 - (L / 2) * (eCurr z) ^ 2 ≤
        τ * (deriv (fun ζ ↦ D ζ * deriv eNext ζ) z * eNext z) := by
    intro z hz
    have hsub : ((L * (ψNext z - ψCurr z) + (θ (ψCurr z) - θ (ψPrev z))) / τ -
        deriv (fun ζ ↦ D ζ * (deriv ψNext ζ - 1)) z -
        ((θ (ψStar z) - θ (ψPrev z)) / τ -
          deriv (fun ζ ↦ D ζ * (deriv ψStar ζ - 1)) z)) * τ = 0 := by
      rw [hStep_eq z hz, hStar_eq z hz, sub_self, zero_mul]
    have halg : ((L * (ψNext z - ψCurr z) + (θ (ψCurr z) - θ (ψPrev z))) / τ -
        deriv (fun ζ ↦ D ζ * (deriv ψNext ζ - 1)) z -
        ((θ (ψStar z) - θ (ψPrev z)) / τ -
          deriv (fun ζ ↦ D ζ * (deriv ψStar ζ - 1)) z)) * τ =
        (θ (ψCurr z) - θ (ψStar z)) + L * (ψNext z - ψCurr z) -
          τ * deriv (fun ζ ↦ D ζ * deriv eNext ζ) z := by
      rw [← hflux_diff z]; field_simp [hτ.ne']; ring
    have herr : θ (ψCurr z) - θ (ψStar z) + L * (ψNext z - ψCurr z) =
        τ * deriv (fun ζ ↦ D ζ * deriv eNext ζ) z := by linarith
    have hdiss := listRadu_scalar_dissipation hmono hlip hKθ hL (ψStar z) (ψCurr z) (ψNext z)
    rw [herr] at hdiss
    dsimp [eNext, eCurr]; linarith [mul_nonneg hθ_coeff (sq_nonneg (θ (ψCurr z) - θ (ψStar z)))]
  have hint_en : IntervalIntegrable (fun z ↦ (eNext z) ^ 2) volume a b :=
    (heNext_c1.continuous.pow 2).intervalIntegrable a b
  have hint_ec : IntervalIntegrable (fun z ↦ (eCurr z) ^ 2) volume a b :=
    ((hCurr_cont.sub hStar_reg.continuous).pow 2).intervalIntegrable a b
  have hint_flux : IntervalIntegrable
      (fun z ↦ deriv (fun ζ ↦ D ζ * deriv eNext ζ) z * eNext z) volume a b :=
    (((hD_reg.mul heNext_c2.deriv').continuous_deriv_one).mul
      heNext_c1.continuous).intervalIntegrable a b
  have hint_ineq := intervalIntegral.integral_mono_on hab.le
    ((hint_en.const_mul (L / 2)).sub (hint_ec.const_mul (L / 2)))
    (hint_flux.const_mul τ) hpt_ineq
  rw [intervalIntegral.integral_sub (hint_en.const_mul (L / 2)) (hint_ec.const_mul (L / 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hint_ineq
  have hibp := ibp_elliptic_flux_error hD_reg heNext_c2
    (by rw [hdeNext]; linarith) (sub_eq_zero.mpr hRightBC)
  have hcoer_int : Kmin * ∫ z in a..b, (deriv eNext z) ^ 2 ≤
      ∫ z in a..b, D z * (deriv eNext z) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab.le
      (((heNext_c1.continuous_deriv_one.pow 2).const_mul Kmin).intervalIntegrable a b)
      ((hD_reg.continuous.mul (heNext_c1.continuous_deriv_one.pow 2)).intervalIntegrable a b)
      fun z hz ↦ mul_le_mul_of_nonneg_right (hD_coer z hz) (sq_nonneg _)
  have hpoinc := poincare_Icc_right_zero hab.le heNext_c1 (sub_eq_zero.mpr hRightBC)
  have hde2 : (2 / (b - a) ^ 2) * ∫ z in a..b, (eNext z) ^ 2 ≤
      ∫ z in a..b, (deriv eNext z) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀' (sq_pos_of_pos hba)]; linarith
  have hflux_coer : (2 * τ * Kmin / (b - a) ^ 2) * ∫ z in a..b, (eNext z) ^ 2 ≤
      -τ * ∫ z in a..b, deriv (fun ζ ↦ D ζ * deriv eNext ζ) z * eNext z := by
    have h1 := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hde2 hKmin.le).trans hcoer_int) hτ.le
    rw [show -τ * ∫ z in a..b, deriv (fun ζ ↦ D ζ * deriv eNext ζ) z * eNext z =
        τ * ∫ z in a..b, D z * (deriv eNext z) ^ 2 by linarith [congrArg (τ * ·) hibp]]
    ring_nf at h1 ⊢; exact h1
  set Inext : ℝ := ∫ z in a..b, (eNext z) ^ 2
  set Icurr : ℝ := ∫ z in a..b, (eCurr z) ^ 2
  have hmul := mul_le_mul_of_nonneg_left
    (show (L / 2 + 2 * τ * Kmin / (b - a) ^ 2) * Inext ≤ (L / 2) * Icurr by linarith)
    (mul_nonneg zero_le_two (sq_nonneg (b - a)))
  rw [show 2 * (b - a) ^ 2 * ((L / 2 + 2 * τ * Kmin / (b - a) ^ 2) * Inext) =
      (L * (b - a) ^ 2 + 4 * τ * Kmin) * Inext by field_simp [hba.ne']; ring,
    show 2 * (b - a) ^ 2 * ((L / 2) * Icurr) = (L * (b - a) ^ 2) * Icurr by ring] at hmul
  dsimp [γ]; rwa [div_mul_eq_mul_div, le_div_iff₀' hden_pos]

/-- **Steady-state $L$-scheme variational contraction**: for constant conductivity $K_0 > 0$ and
$L > 0$ on $[a, b]$ ($a < b$), the $L^2(a, b)$ error of `steadyLRichardsResidual` contracts by
$\frac{L (b - a)^2}{L (b - a)^2 + 4 K_0} < 1$. -/
theorem steadyLRichards_variational_contraction {a b L K₀ : ℝ} {ψStar ψCurr ψNext : ℝ → ℝ}
    (hab : a < b) (hL : 0 < L) (hK₀ : 0 < K₀)
    (hStar_reg : ContDiff ℝ 2 ψStar) (hCurr_cont : Continuous ψCurr)
    (hNext_reg : ContDiff ℝ 2 ψNext)
    (hStar_eq : ∀ z ∈ Set.Icc a b, deriv (fun ζ ↦ K₀ * (deriv ψStar ζ - 1)) z = 0)
    (hStep_eq : ∀ z ∈ Set.Icc a b, steadyLRichardsResidual (fun _ ↦ K₀) L ψCurr ψNext z = 0)
    (hLeftBC : -K₀ * (deriv ψNext a - 1) = -K₀ * (deriv ψStar a - 1))
    (hRightBC : ψNext b = ψStar b) :
    let γ : ℝ := L * (b - a) ^ 2 / (L * (b - a) ^ 2 + 4 * K₀)
    0 < γ ∧ γ < 1 ∧
      ∫ z in a..b, (ψNext z - ψStar z) ^ 2 ≤ γ * ∫ z in a..b, (ψCurr z - ψStar z) ^ 2 := by
  set Kθ : ℝ≥0 := ⟨L, hL.le⟩
  have hlip : LipschitzWith Kθ (fun _ : ℝ ↦ (0 : ℝ)) :=
    LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp only [dist_self]; positivity
  simpa only [mul_one] using listRadu_lScheme_variational_contraction
    (θ := fun _ ↦ 0) (D := fun _ ↦ K₀) (ψPrev := fun _ ↦ 0) (f := fun _ ↦ 0)
    (τ := 1) (Kmin := K₀) (Kθ := Kθ) hab zero_lt_one hK₀ hL (by change L / 2 ≤ L; linarith)
    monotone_const hlip contDiff_const (fun _ _ ↦ le_rfl) hStar_reg hCurr_cont hNext_reg
    (fun z hz ↦ by simp [hStar_eq z hz])
    (fun z hz ↦ by simpa [steadyLRichardsResidual_apply] using hStep_eq z hz)
    hLeftBC hRightBC

/-! #### Classical Exponential Gardner Hydraulic Conductivity Closure -/

/-- Classical exponential Gardner hydraulic conductivity closure: $K(\psi) = a \exp(-c \psi)$. -/
noncomputable def gardnerConductivity (a c ψ : ℝ) : ℝ :=
  a * Real.exp (-c * ψ)
theorem gardnerConductivity_def (a c : ℝ) :
    gardnerConductivity a c = fun ψ : ℝ ↦ a * Real.exp (-c * ψ) := by rfl
@[simp, grind =] theorem gardnerConductivity_apply (a c ψ : ℝ) :
    gardnerConductivity a c ψ = a * Real.exp (-c * ψ) := by rfl

/-- Strict positivity of `gardnerConductivity a c ψ` for $a > 0$. -/
theorem gardnerConductivity_pos {a : ℝ} (ha : 0 < a) (c ψ : ℝ) :
    0 < gardnerConductivity a c ψ :=
  mul_pos ha (Real.exp_pos _)

/-- Non-vanishing of `gardnerConductivity a c ψ` whenever $a \neq 0$. -/
theorem gardnerConductivity_ne_zero {a : ℝ} (ha : a ≠ 0) (c ψ : ℝ) :
    gardnerConductivity a c ψ ≠ 0 :=
  mul_ne_zero ha (Real.exp_ne_zero _)

/-- Global $C^\infty$ smoothness of `gardnerConductivity a c`. -/
theorem contDiff_gardnerConductivity (a c : ℝ) :
    ContDiff ℝ ⊤ (gardnerConductivity a c) :=
  contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)

/-- Exact derivative of `gardnerConductivity a c`: $K'(\psi) = -a c \exp(-c \psi)$. -/
theorem hasDerivAt_gardnerConductivity (a c ψ : ℝ) :
    HasDerivAt (gardnerConductivity a c) (-a * c * Real.exp (-c * ψ)) ψ :=
  ((((hasDerivAt_id' ψ).const_mul (-c)).congr_deriv (mul_one (-c))).exp.const_mul a).congr_deriv
    (by ring)

/-- Closed-form `deriv` formula for `gardnerConductivity a c`. -/
@[simp] theorem deriv_gardnerConductivity (a c ψ : ℝ) :
    deriv (gardnerConductivity a c) ψ = -a * c * Real.exp (-c * ψ) :=
  (hasDerivAt_gardnerConductivity a c ψ).deriv

private lemma gardnerConductivity_mul_exp (a c ψ : ℝ) :
    gardnerConductivity a c ψ * Real.exp (c * ψ) = a := by
  rw [gardnerConductivity_apply, mul_assoc, ← Real.exp_add]; simp

/-! ### Part 2: Gardner Nonlinear BVP, Equivalence, Newton--Fréchet Linearization, and L-Scheme -/

/-- Homogeneous interior differential operator for the Gardner model:
$\Phi(u)(x) = u''(x) - c u'(x)(u'(x) + 1)$. -/
noncomputable def gardnerHomogOp (c : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 2 u x - c * deriv u x * (deriv u x + 1)
theorem gardnerHomogOp_def (c : ℝ) (u : ℝ → ℝ) :
    gardnerHomogOp c u = fun x : ℝ ↦ iteratedDeriv 2 u x - c * deriv u x * (deriv u x + 1) := by
  rfl
@[simp, grind =] theorem gardnerHomogOp_apply (c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    gardnerHomogOp c u x = iteratedDeriv 2 u x - c * deriv u x * (deriv u x + 1) := by rfl

/-- Non-homogeneous uptake interior differential operator for the Gardner model:
$\Phi_f(u)(x) = u''(x) - c u'(x)(u'(x) + 1) + \exp(c u(x)) f(x) / a$. -/
noncomputable def gardnerUptakeOp (a c : ℝ) (f u : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 2 u x - c * deriv u x * (deriv u x + 1) + Real.exp (c * u x) * f x / a
theorem gardnerUptakeOp_def (a c : ℝ) (f u : ℝ → ℝ) :
    gardnerUptakeOp a c f u = fun x : ℝ ↦
      iteratedDeriv 2 u x - c * deriv u x * (deriv u x + 1) + Real.exp (c * u x) * f x / a := by
  rfl
@[simp, grind =] theorem gardnerUptakeOp_apply (a c : ℝ) (f u : ℝ → ℝ) (x : ℝ) :
    gardnerUptakeOp a c f u x =
      iteratedDeriv 2 u x - c * deriv u x * (deriv u x + 1) + Real.exp (c * u x) * f x / a := by
  rfl

/-- Reduction of `gardnerUptakeOp` to `gardnerHomogOp` when $f = 0$. -/
theorem gardnerUptakeOp_zero (a c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    gardnerUptakeOp a c 0 u x = gardnerHomogOp c u x := by
  simp [gardnerUptakeOp_apply, gardnerHomogOp_apply]
/-- Function-level reduction of `gardnerUptakeOp` to `gardnerHomogOp` at $f = 0$. -/
@[simp] theorem gardnerUptakeOp_zero_fun (a c : ℝ) :
    gardnerUptakeOp a c 0 = gardnerHomogOp c :=
  funext₂ fun u x ↦ gardnerUptakeOp_zero a c u x

/-- Left constant-flux boundary operator for the Gardner BVP:
$\alpha(u)(x) = a (u'(x) + 1) - q \exp(c u(x))$. -/
noncomputable def gardnerLeftBC (a c q : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  a * (deriv u x + 1) - q * Real.exp (c * u x)
theorem gardnerLeftBC_def (a c q : ℝ) (u : ℝ → ℝ) :
    gardnerLeftBC a c q u = fun x : ℝ ↦ a * (deriv u x + 1) - q * Real.exp (c * u x) := by rfl
@[simp, grind =] theorem gardnerLeftBC_apply (a c q : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    gardnerLeftBC a c q u x = a * (deriv u x + 1) - q * Real.exp (c * u x) := by rfl

/-- Right Dirichlet boundary operator for the Gardner BVP: $\beta(u)(x) = u(x) - b_{\mathrm{val}}$.
-/
def gardnerRightBC (bVal : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x - bVal
theorem gardnerRightBC_def (bVal : ℝ) (u : ℝ → ℝ) :
    gardnerRightBC bVal u = fun x : ℝ ↦ u x - bVal := by rfl
@[simp, grind =] theorem gardnerRightBC_apply (bVal : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    gardnerRightBC bVal u x = u x - bVal := by rfl

/-! #### Equivalence Between Steady-State Richards Conservation and the Gardner BVP -/

private lemma iteratedDeriv_two_eq_deriv_deriv (w : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 w x = deriv (deriv w) x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- Exact derivative of the Gardner Darcy flux `potentialFlux (gardnerConductivity a c) u`. -/
theorem hasDerivAt_potentialFlux_gardnerConductivity (a c : ℝ) {u : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u x) :
    HasDerivAt (potentialFlux (gardnerConductivity a c) u)
      (a * Real.exp (-c * u x) * gardnerHomogOp c u x) x := by
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hu2 : DifferentiableAt ℝ (deriv u) x :=
    (hu.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdK : HasDerivAt (fun z ↦ gardnerConductivity a c (u z))
      ((-a * c * Real.exp (-c * u x)) * deriv u x) x :=
    (((hu1.hasDerivAt.const_mul (-c)).exp).const_mul a).congr_deriv (by ring)
  have hdU : HasDerivAt (fun z ↦ deriv u z + 1) (iteratedDeriv 2 u x) x := by
    rw [iteratedDeriv_two_eq_deriv_deriv]; exact hu2.hasDerivAt.add_const 1
  exact (hdK.mul hdU).congr_deriv (by rw [gardnerConductivity_apply, gardnerHomogOp_apply]; ring)

/-- Factorization of `steadyRichardsOp (gardnerConductivity a c) u x` as
$a \exp(-c u(x)) \cdot \mathrm{gardnerHomogOp}\;c\;u\;x$. -/
theorem steadyRichardsOp_gardner_eq_mul (a c : ℝ) {u : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u x) :
    steadyRichardsOp (gardnerConductivity a c) u x =
      a * Real.exp (-c * u x) * gardnerHomogOp c u x :=
  (hasDerivAt_potentialFlux_gardnerConductivity a c hu).deriv

/-- **Equivalence between steady-state Richards with uptake and `gardnerUptakeOp`**: for locally
$C^2$ potential $u$ at $x$ and $a \neq 0$, `steadyRichardsOp (gardnerConductivity a c) u x = -f x`
iff `gardnerUptakeOp a c f u x = 0`. -/
theorem steadyRichardsOp_gardner_eq_neg_iff {a : ℝ} (ha : a ≠ 0) (c : ℝ) (f : ℝ → ℝ)
    {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 2 u x) :
    steadyRichardsOp (gardnerConductivity a c) u x = -f x ↔
      gardnerUptakeOp a c f u x = 0 := by
  rw [steadyRichardsOp_gardner_eq_mul a c hu, gardnerUptakeOp_apply, ← gardnerHomogOp_apply]
  have hK := gardnerConductivity_mul_exp a c (u x)
  rw [gardnerConductivity_apply] at hK
  constructor
  · intro h
    have h1 := congrArg (fun s ↦ s * (Real.exp (c * u x) / a)) h
    change a * Real.exp (-c * u x) * gardnerHomogOp c u x * (Real.exp (c * u x) / a) =
      -f x * (Real.exp (c * u x) / a) at h1
    have hlhs : a * Real.exp (-c * u x) * gardnerHomogOp c u x * (Real.exp (c * u x) / a) =
        gardnerHomogOp c u x := by
      calc a * Real.exp (-c * u x) * gardnerHomogOp c u x * (Real.exp (c * u x) / a)
          = ((a * Real.exp (-c * u x) * Real.exp (c * u x)) / a) * gardnerHomogOp c u x := by ring
        _ = gardnerHomogOp c u x := by rw [hK, div_self ha, one_mul]
    rw [hlhs] at h1
    linarith [show -f x * (Real.exp (c * u x) / a) = -(Real.exp (c * u x) * f x / a) by ring]
  · intro h
    rw [show gardnerHomogOp c u x = -(Real.exp (c * u x) * f x / a) by linarith]
    calc a * Real.exp (-c * u x) * -(Real.exp (c * u x) * f x / a)
        = -((a * Real.exp (-c * u x) * Real.exp (c * u x)) / a) * f x := by ring
      _ = -f x := by rw [hK, div_self ha]; ring

/-- **Homogeneous steady-state Richards equivalence**: for locally $C^2$ potential $u$ at $x$ and
$a \neq 0$, `steadyRichardsOp (gardnerConductivity a c) u x = 0 ↔ gardnerHomogOp c u x = 0`. -/
theorem steadyRichardsOp_gardner_eq_zero_iff {a : ℝ} (ha : a ≠ 0) (c : ℝ) {u : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u x) :
    steadyRichardsOp (gardnerConductivity a c) u x = 0 ↔ gardnerHomogOp c u x = 0 := by
  simpa using steadyRichardsOp_gardner_eq_neg_iff ha c 0 hu

/-- **Darcy flux boundary equivalence**: `potentialFlux (gardnerConductivity a c) u x = q` iff
`gardnerLeftBC a c q u x = 0` (in particular at $x = 0$). -/
theorem potentialFlux_gardner_eq_iff (a c q : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    potentialFlux (gardnerConductivity a c) u x = q ↔ gardnerLeftBC a c q u x = 0 := by
  rw [potentialFlux_apply, gardnerLeftBC_apply]
  have hK := gardnerConductivity_mul_exp a c (u x)
  constructor
  · intro h
    have hmul := congrArg (fun s ↦ s * Real.exp (c * u x)) h
    change gardnerConductivity a c (u x) * (deriv u x + 1) * Real.exp (c * u x) =
      q * Real.exp (c * u x) at hmul
    have hlhs : gardnerConductivity a c (u x) * (deriv u x + 1) * Real.exp (c * u x) =
        a * (deriv u x + 1) := by
      calc gardnerConductivity a c (u x) * (deriv u x + 1) * Real.exp (c * u x)
          = (gardnerConductivity a c (u x) * Real.exp (c * u x)) * (deriv u x + 1) := by ring
        _ = a * (deriv u x + 1) := by rw [hK]
    linarith
  · intro h
    have hexp : Real.exp (-c * u x) * Real.exp (c * u x) = 1 := by rw [← Real.exp_add]; simp
    rw [gardnerConductivity_apply]
    calc a * Real.exp (-c * u x) * (deriv u x + 1)
        = (a * (deriv u x + 1)) * Real.exp (-c * u x) := by ring
      _ = q * (Real.exp (-c * u x) * Real.exp (c * u x)) := by
          rw [show a * (deriv u x + 1) = q * Real.exp (c * u x) by linarith]; ring
      _ = q := by rw [hexp, mul_one]

/-- **Full interval BVP equivalence on $[0, 2]$** between steady-state Richards conservation with
flux/Dirichlet conditions and `IsBVPSolution` for the Gardner uptake operators. -/
theorem steadyRichards_gardner_iff_isBVPSolution {a : ℝ} (ha : a ≠ 0) (c q bVal : ℝ)
    (f : ℝ → ℝ) {u : ℝ → ℝ} (hu : ∀ x ∈ Set.Icc 0 2, ContDiffAt ℝ 2 u x) :
    ((∀ x ∈ Set.Icc 0 2, steadyRichardsOp (gardnerConductivity a c) u x = -f x) ∧
        potentialFlux (gardnerConductivity a c) u 0 = q ∧ u 2 = bVal) ↔
      IsBVPSolution (gardnerUptakeOp a c f) (gardnerLeftBC a c q) (gardnerRightBC bVal) 0 2 u := by
  rw [isBVPSolution_iff, potentialFlux_gardner_eq_iff, gardnerRightBC_apply, sub_eq_zero]
  exact and_congr_left' (forall₂_congr fun x hx ↦
    steadyRichardsOp_gardner_eq_neg_iff ha c f (hu x hx))

/-! #### Explicit Newton--Fréchet Linearization and Exact Taylor Remainders -/

/-- Explicit Fréchet-linearized interior operator:
$d\Phi(u)(v)(x) = v''(x) - c (2 u'(x) + 1) v'(x)$. -/
noncomputable def gardnerFrechetOp (c : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 2 v x - c * (2 * deriv u x + 1) * deriv v x
theorem gardnerFrechetOp_def (c : ℝ) (u v : ℝ → ℝ) :
    gardnerFrechetOp c u v = fun x : ℝ ↦
      iteratedDeriv 2 v x - c * (2 * deriv u x + 1) * deriv v x := by rfl
@[simp, grind =] theorem gardnerFrechetOp_apply (c : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    gardnerFrechetOp c u v x = iteratedDeriv 2 v x - c * (2 * deriv u x + 1) * deriv v x := by rfl

/-- Explicit Fréchet-linearized interior operator with uptake $f$:
$d\Phi_f(u)(v)(x) = v''(x) - c (2 u'(x) + 1) v'(x) + c \exp(c u(x)) f(x) v(x) / a$. -/
noncomputable def gardnerFrechetUptakeOp (a c : ℝ) (f u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 2 v x - c * (2 * deriv u x + 1) * deriv v x +
    c * Real.exp (c * u x) * f x / a * v x
theorem gardnerFrechetUptakeOp_def (a c : ℝ) (f u v : ℝ → ℝ) :
    gardnerFrechetUptakeOp a c f u v = fun x : ℝ ↦
      iteratedDeriv 2 v x - c * (2 * deriv u x + 1) * deriv v x +
        c * Real.exp (c * u x) * f x / a * v x := by rfl
@[simp, grind =] theorem gardnerFrechetUptakeOp_apply (a c : ℝ) (f u v : ℝ → ℝ) (x : ℝ) :
    gardnerFrechetUptakeOp a c f u v x =
      iteratedDeriv 2 v x - c * (2 * deriv u x + 1) * deriv v x +
        c * Real.exp (c * u x) * f x / a * v x := by rfl
/-- Reduction of `gardnerFrechetUptakeOp` to `gardnerFrechetOp` when $f = 0$. -/
theorem gardnerFrechetUptakeOp_zero (a c : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    gardnerFrechetUptakeOp a c 0 u v x = gardnerFrechetOp c u v x := by
  simp [gardnerFrechetUptakeOp_apply, gardnerFrechetOp_apply]

/-- Explicit Fréchet-linearized left constant-flux boundary operator:
$d\alpha(u)(v)(x) = a v'(x) - q \exp(c u(x))(c v(x))$. -/
noncomputable def gardnerFrechetLeftBC (a c q : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  a * deriv v x - q * Real.exp (c * u x) * (c * v x)
theorem gardnerFrechetLeftBC_def (a c q : ℝ) (u v : ℝ → ℝ) :
    gardnerFrechetLeftBC a c q u v = fun x : ℝ ↦
      a * deriv v x - q * Real.exp (c * u x) * (c * v x) := by rfl
@[simp, grind =] theorem gardnerFrechetLeftBC_apply (a c q : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    gardnerFrechetLeftBC a c q u v x = a * deriv v x - q * Real.exp (c * u x) * (c * v x) := by rfl

/-- Explicit Fréchet-linearized right Dirichlet boundary operator: $d\beta(v)(x) = v(x)$. -/
def gardnerFrechetRightBC (v : ℝ → ℝ) (x : ℝ) : ℝ := v x
theorem gardnerFrechetRightBC_def (v : ℝ → ℝ) :
    gardnerFrechetRightBC v = fun x : ℝ ↦ v x := by rfl
@[simp, grind =] theorem gardnerFrechetRightBC_apply (v : ℝ → ℝ) (x : ℝ) :
    gardnerFrechetRightBC v x = v x := by rfl

private lemma hasDerivAt_lin_zero (u₀ v₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ u₀ + t * v₀) v₀ 0 :=
  (((hasDerivAt_id (0 : ℝ)).mul_const v₀).const_add u₀).congr_deriv (one_mul v₀)

private lemma deriv_add_smul {u v : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (t : ℝ) :
    deriv (u + t • v) x = deriv u x + t * deriv v x := by
  simpa only [smul_eq_mul] using (hu.hasDerivAt.add (hv.hasDerivAt.const_smul t)).deriv

private lemma iteratedDeriv_two_add_smul {u v : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (t : ℝ) :
    iteratedDeriv 2 (u + t • v) x = iteratedDeriv 2 u x + t * iteratedDeriv 2 v x := by
  have hu_ev := (hu.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hv_ev := (hv.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hd_ev : deriv (u + t • v) =ᶠ[𝓝 x] deriv u + t • deriv v :=
    (hu_ev.and hv_ev).mono fun _ ⟨huy, hvy⟩ ↦
      (huy.hasDerivAt.add (hvy.hasDerivAt.const_smul t)).deriv
  have hu2 := (hu.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hv2 := (hv.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [iteratedDeriv_two_eq_deriv_deriv, hd_ev.deriv_eq, deriv_add_smul hu2 hv2 t,
    ← iteratedDeriv_two_eq_deriv_deriv, ← iteratedDeriv_two_eq_deriv_deriv]

/-- **Exact Gateaux derivative of `gardnerHomogOp`** along $t \mapsto u + t v$ at $t = 0$. -/
theorem hasDerivAt_gardnerHomogOp (c : ℝ) {u v : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    HasDerivAt (fun t : ℝ ↦ gardnerHomogOp c (u + t • v) x)
      (gardnerFrechetOp c u v x) 0 := by
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hv1 : DifferentiableAt ℝ v x := hv.differentiableAt (by norm_num)
  have hfn : (fun t : ℝ ↦ gardnerHomogOp c (u + t • v) x) =
      fun t : ℝ ↦ (iteratedDeriv 2 u x + t * iteratedDeriv 2 v x) -
        c * (deriv u x + t * deriv v x) * ((deriv u x + t * deriv v x) + 1) := by
    ext t
    rw [gardnerHomogOp_apply, iteratedDeriv_two_add_smul hu hv t, deriv_add_smul hu1 hv1 t]
  rw [hfn, gardnerFrechetOp_apply]
  have hd1 := hasDerivAt_lin_zero (deriv u x) (deriv v x)
  refine ((hasDerivAt_lin_zero (iteratedDeriv 2 u x) (iteratedDeriv 2 v x)).sub
    ((hd1.const_mul c).mul (hd1.add_const 1))).congr_deriv ?_
  simp only [zero_mul, add_zero]; ring

/-- **Exact Gateaux derivative of `gardnerUptakeOp`** along $t \mapsto u + t v$ at $t = 0$. -/
theorem hasDerivAt_gardnerUptakeOp (a c : ℝ) (f : ℝ → ℝ) {u v : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    HasDerivAt (fun t : ℝ ↦ gardnerUptakeOp a c f (u + t • v) x)
      (gardnerFrechetUptakeOp a c f u v x) 0 := by
  have hfn : (fun t : ℝ ↦ gardnerUptakeOp a c f (u + t • v) x) =
      fun t : ℝ ↦ gardnerHomogOp c (u + t • v) x +
        Real.exp (c * (u x + t * v x)) * f x / a := by
    ext t; simp [gardnerUptakeOp_apply, gardnerHomogOp_apply]
  rw [hfn, gardnerFrechetUptakeOp_apply, ← gardnerFrechetOp_apply]
  have hexp := ((((hasDerivAt_lin_zero (u x) (v x)).const_mul c).exp).mul_const (f x)).div_const a
  refine ((hasDerivAt_gardnerHomogOp c hu hv).add hexp).congr_deriv ?_
  simp only [zero_mul, add_zero]; ring

/-- **Exact Gateaux derivative of `gardnerLeftBC`** along $t \mapsto u + t v$ at $t = 0$. -/
theorem hasDerivAt_gardnerLeftBC (a c q : ℝ) {u v : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    HasDerivAt (fun t : ℝ ↦ gardnerLeftBC a c q (u + t • v) x)
      (gardnerFrechetLeftBC a c q u v x) 0 := by
  have hfn : (fun t : ℝ ↦ gardnerLeftBC a c q (u + t • v) x) =
      fun t : ℝ ↦ a * ((deriv u x + t * deriv v x) + 1) -
        q * Real.exp (c * (u x + t * v x)) := by
    ext t; simp [gardnerLeftBC_apply, deriv_add_smul hu hv t]
  rw [hfn, gardnerFrechetLeftBC_apply]
  have hd_u1 := ((hasDerivAt_lin_zero (deriv u x) (deriv v x)).add_const 1).const_mul a
  have hd_exp := (((hasDerivAt_lin_zero (u x) (v x)).const_mul c).exp).const_mul q
  refine (hd_u1.sub hd_exp).congr_deriv ?_
  simp only [zero_mul, add_zero]; ring

/-- **Exact Gateaux derivative of `gardnerRightBC`** along $t \mapsto u + t v$ at $t = 0$. -/
theorem hasDerivAt_gardnerRightBC (bVal : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ gardnerRightBC bVal (u + t • v) x)
      (gardnerFrechetRightBC v x) 0 := by
  have hfn : (fun t : ℝ ↦ gardnerRightBC bVal (u + t • v) x) =
      fun t : ℝ ↦ (u x - bVal) + t * v x := by ext t; simp [gardnerRightBC_apply]; ring
  rw [hfn, gardnerFrechetRightBC_apply]
  exact hasDerivAt_lin_zero (u x - bVal) (v x)

/-- **Exact quadratic Taylor remainder of `gardnerHomogOp`**:
`gardnerHomogOp c (u + v) x - gardnerHomogOp c u x - gardnerFrechetOp c u v x = -c * (deriv v x)^2`.
-/
theorem gardnerHomogOp_taylor_remainder (c : ℝ) {u v : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    gardnerHomogOp c (u + v) x - gardnerHomogOp c u x - gardnerFrechetOp c u v x =
      -c * (deriv v x) ^ 2 := by
  have hd1 : deriv (u + v) x = deriv u x + deriv v x :=
    ((hu.differentiableAt (by norm_num)).hasDerivAt.add
      (hv.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hd2 : iteratedDeriv 2 (u + v) x = iteratedDeriv 2 u x + iteratedDeriv 2 v x := by
    simpa only [one_smul, one_mul] using iteratedDeriv_two_add_smul hu hv 1
  simp only [gardnerHomogOp_apply, gardnerFrechetOp_apply, hd1, hd2]; ring

/-- **Exact exponential linearization remainder of `gardnerLeftBC`**. -/
theorem gardnerLeftBC_taylor_remainder (a c q : ℝ) {u v : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    gardnerLeftBC a c q (u + v) x - gardnerLeftBC a c q u x - gardnerFrechetLeftBC a c q u v x =
      -q * Real.exp (c * u x) * (Real.exp (c * v x) - 1 - c * v x) := by
  have hd1 : deriv (u + v) x = deriv u x + deriv v x := (hu.hasDerivAt.add hv.hasDerivAt).deriv
  simp only [gardnerLeftBC_apply, gardnerFrechetLeftBC_apply, Pi.add_apply, hd1, mul_add,
    Real.exp_add]
  ring

/-- Exact zero linearization remainder of the affine right boundary operator `gardnerRightBC`. -/
theorem gardnerRightBC_taylor_remainder (bVal : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    gardnerRightBC bVal (u + v) x - gardnerRightBC bVal u x - gardnerFrechetRightBC v x = 0 := by
  simp only [gardnerRightBC_apply, gardnerFrechetRightBC_apply, Pi.add_apply]; ring

/-- Explicit Newton--Fréchet linearized step predicate on $[0, 2]$ for the homogeneous Gardner
BVP. -/
def IsGardnerNewtonStep (a c q bVal : ℝ) (u v : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc 0 2, gardnerFrechetOp c u v x + gardnerHomogOp c u x = 0) ∧
    gardnerFrechetLeftBC a c q u v 0 + gardnerLeftBC a c q u 0 = 0 ∧
    gardnerFrechetRightBC v 2 + gardnerRightBC bVal u 2 = 0
theorem isGardnerNewtonStep_def (a c q bVal : ℝ) (u v : ℝ → ℝ) :
    IsGardnerNewtonStep a c q bVal u v =
      ((∀ x ∈ Set.Icc 0 2, gardnerFrechetOp c u v x + gardnerHomogOp c u x = 0) ∧
        gardnerFrechetLeftBC a c q u v 0 + gardnerLeftBC a c q u 0 = 0 ∧
        gardnerFrechetRightBC v 2 + gardnerRightBC bVal u 2 = 0) := by rfl
@[simp, grind =] theorem isGardnerNewtonStep_iff (a c q bVal : ℝ) (u v : ℝ → ℝ) :
    IsGardnerNewtonStep a c q bVal u v ↔
      (∀ x ∈ Set.Icc 0 2, gardnerFrechetOp c u v x + gardnerHomogOp c u x = 0) ∧
        gardnerFrechetLeftBC a c q u v 0 + gardnerLeftBC a c q u 0 = 0 ∧
        gardnerFrechetRightBC v 2 + gardnerRightBC bVal u 2 = 0 := Iff.rfl

/-- Zero Newton correction $v = 0$ solves `IsGardnerNewtonStep` iff $u$ solves the Gardner BVP. -/
theorem isGardnerNewtonStep_zero_iff (a c q bVal : ℝ) (u : ℝ → ℝ) :
    IsGardnerNewtonStep a c q bVal u 0 ↔
      IsBVPSolution (gardnerHomogOp c) (gardnerLeftBC a c q) (gardnerRightBC bVal) 0 2 u := by
  have hd0 : deriv (0 : ℝ → ℝ) = 0 := funext fun y ↦ deriv_const y (0 : ℝ)
  have hi0 : ∀ x, iteratedDeriv 2 (0 : ℝ → ℝ) x = 0 := fun x ↦ by
    rw [iteratedDeriv_two_eq_deriv_deriv, hd0]; exact deriv_const x (0 : ℝ)
  rw [isGardnerNewtonStep_iff, isBVPSolution_iff]
  simp [gardnerFrechetOp_apply, gardnerFrechetLeftBC_apply, gardnerFrechetRightBC_apply, hd0, hi0]

/-! #### Implicit $L$-Scheme for the Gardner BVP -/

/-- Interior differential operator of the Gardner implicit $L$-scheme at previous iterate $u_0$:
$L(u(x) - u_0(x)) - (u''(x) - c u_0'(x)(u'(x) + 1))$. -/
noncomputable def gardnerImplicitLOp (L c : ℝ) (u₀ u : ℝ → ℝ) (x : ℝ) : ℝ :=
  L * (u x - u₀ x) - (iteratedDeriv 2 u x - c * deriv u₀ x * (deriv u x + 1))
theorem gardnerImplicitLOp_def (L c : ℝ) (u₀ u : ℝ → ℝ) :
    gardnerImplicitLOp L c u₀ u = fun x : ℝ ↦
      L * (u x - u₀ x) - (iteratedDeriv 2 u x - c * deriv u₀ x * (deriv u x + 1)) := by rfl
@[simp, grind =] theorem gardnerImplicitLOp_apply (L c : ℝ) (u₀ u : ℝ → ℝ) (x : ℝ) :
    gardnerImplicitLOp L c u₀ u x =
      L * (u x - u₀ x) - (iteratedDeriv 2 u x - c * deriv u₀ x * (deriv u x + 1)) := by rfl

/-- Left boundary operator of the Gardner implicit $L$-scheme lagging the exponential at $u_0$. -/
noncomputable def gardnerImplicitLLeftBC (a c q : ℝ) (u₀ u : ℝ → ℝ) (x : ℝ) : ℝ :=
  a * (deriv u x + 1) - q * Real.exp (c * u₀ x)
theorem gardnerImplicitLLeftBC_def (a c q : ℝ) (u₀ u : ℝ → ℝ) :
    gardnerImplicitLLeftBC a c q u₀ u = fun x : ℝ ↦
      a * (deriv u x + 1) - q * Real.exp (c * u₀ x) := by rfl
@[simp, grind =] theorem gardnerImplicitLLeftBC_apply (a c q : ℝ) (u₀ u : ℝ → ℝ) (x : ℝ) :
    gardnerImplicitLLeftBC a c q u₀ u x = a * (deriv u x + 1) - q * Real.exp (c * u₀ x) := by rfl

/-- One-step predicate for the Gardner implicit $L$-scheme on $[0, 2]$. -/
def IsGardnerImplicitLStep (L a c q bVal : ℝ) (u₀ u : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc 0 2, gardnerImplicitLOp L c u₀ u x = 0) ∧
    gardnerImplicitLLeftBC a c q u₀ u 0 = 0 ∧
    gardnerRightBC bVal u 2 = 0
theorem isGardnerImplicitLStep_def (L a c q bVal : ℝ) (u₀ u : ℝ → ℝ) :
    IsGardnerImplicitLStep L a c q bVal u₀ u =
      ((∀ x ∈ Set.Icc 0 2, gardnerImplicitLOp L c u₀ u x = 0) ∧
        gardnerImplicitLLeftBC a c q u₀ u 0 = 0 ∧
        gardnerRightBC bVal u 2 = 0) := by rfl
@[simp, grind =] theorem isGardnerImplicitLStep_iff (L a c q bVal : ℝ) (u₀ u : ℝ → ℝ) :
    IsGardnerImplicitLStep L a c q bVal u₀ u ↔
      (∀ x ∈ Set.Icc 0 2, gardnerImplicitLOp L c u₀ u x = 0) ∧
        gardnerImplicitLLeftBC a c q u₀ u 0 = 0 ∧
        gardnerRightBC bVal u 2 = 0 := Iff.rfl

/-- `IsGardnerImplicitLStep` is an `IsBVPSolution` for the lagged linear BVP on $[0, 2]$. -/
theorem isGardnerImplicitLStep_iff_isBVPSolution (L a c q bVal : ℝ) (u₀ u : ℝ → ℝ) :
    IsGardnerImplicitLStep L a c q bVal u₀ u ↔
      IsBVPSolution (gardnerImplicitLOp L c u₀) (gardnerImplicitLLeftBC a c q u₀)
        (gardnerRightBC bVal) 0 2 u := by
  rw [isGardnerImplicitLStep_iff, isBVPSolution_iff]

/-- **Exact fixed-point equivalence for the Gardner implicit $L$-scheme**: a stationary iterate
$u = u_0$ satisfies `IsGardnerImplicitLStep` on $[0, 2]$ iff $u$ satisfies
`IsBVPSolution (gardnerHomogOp c) (gardnerLeftBC a c q) (gardnerRightBC bVal) 0 2 u`. -/
theorem isGardnerImplicitLStep_self_iff (L a c q bVal : ℝ) (u : ℝ → ℝ) :
    IsGardnerImplicitLStep L a c q bVal u u ↔
      IsBVPSolution (gardnerHomogOp c) (gardnerLeftBC a c q) (gardnerRightBC bVal) 0 2 u := by
  rw [isGardnerImplicitLStep_iff, isBVPSolution_iff]
  simp only [gardnerImplicitLOp_apply, sub_self, mul_zero, zero_sub, neg_eq_zero,
    gardnerImplicitLLeftBC_apply, gardnerHomogOp_apply, gardnerLeftBC_apply]

/-! ### Part 3: Kirchhoff--Gardner Exact Solution, Uniqueness, Benchmark Family, and Root Uptake -/

/-- Kirchhoff potential $W(x) = \frac{q}{a} + (\exp(-c b_{\mathrm{val}}) - \frac{q}{a})
\exp(c (x - 2))$ associated with the homogeneous Gardner BVP on $[0, 2]$. -/
noncomputable def gardnerKirchhoff (a c q bVal x : ℝ) : ℝ :=
  q / a + (Real.exp (-c * bVal) - q / a) * Real.exp (c * (x - 2))
theorem gardnerKirchhoff_def (a c q bVal : ℝ) :
    gardnerKirchhoff a c q bVal = fun x : ℝ ↦
      q / a + (Real.exp (-c * bVal) - q / a) * Real.exp (c * (x - 2)) := by rfl
@[simp, grind =] theorem gardnerKirchhoff_apply (a c q bVal x : ℝ) :
    gardnerKirchhoff a c q bVal x =
      q / a + (Real.exp (-c * bVal) - q / a) * Real.exp (c * (x - 2)) := by rfl

/-- Closed-form exact solution $u^*(x) = -c^{-1} \ln(W(x))$ of the homogeneous Gardner BVP. -/
noncomputable def gardnerExactSol (a c q bVal x : ℝ) : ℝ :=
  -c⁻¹ * Real.log (gardnerKirchhoff a c q bVal x)
theorem gardnerExactSol_def (a c q bVal : ℝ) :
    gardnerExactSol a c q bVal = fun x : ℝ ↦
      -c⁻¹ * Real.log (gardnerKirchhoff a c q bVal x) := by rfl
@[simp, grind =] theorem gardnerExactSol_apply (a c q bVal x : ℝ) :
    gardnerExactSol a c q bVal x = -c⁻¹ * Real.log (gardnerKirchhoff a c q bVal x) := by rfl

/-- **Convex-combination identity for `gardnerKirchhoff`**. -/
theorem gardnerKirchhoff_convex_comb (a c q bVal x : ℝ) :
    gardnerKirchhoff a c q bVal x =
      (1 - Real.exp (c * (x - 2))) * (q / a) +
        Real.exp (c * (x - 2)) * Real.exp (-c * bVal) := by
  rw [gardnerKirchhoff_apply]; ring

/-- Right-endpoint evaluation `gardnerKirchhoff a c q bVal 2 = Real.exp (-c * bVal)`. -/
theorem gardnerKirchhoff_two (a c q bVal : ℝ) :
    gardnerKirchhoff a c q bVal 2 = Real.exp (-c * bVal) := by
  simp [gardnerKirchhoff_apply]

/-- **Unconditional positivity of `gardnerKirchhoff` on $(-\infty, 2]$** for all $a, c, q > 0$. -/
theorem gardnerKirchhoff_pos_of_le_two {a c q : ℝ} (ha : 0 < a) (hc : 0 < c) (hq : 0 < q)
    (bVal : ℝ) {x : ℝ} (hx : x ≤ 2) :
    0 < gardnerKirchhoff a c q bVal x := by
  rw [gardnerKirchhoff_convex_comb]
  have hexp_le : Real.exp (c * (x - 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr hx))
  have h1 : 0 ≤ (1 - Real.exp (c * (x - 2))) * (q / a) :=
    mul_nonneg (sub_nonneg.mpr hexp_le) (div_pos hq ha).le
  linarith [mul_pos (Real.exp_pos (c * (x - 2))) (Real.exp_pos (-c * bVal))]

/-- Global $C^\infty$ smoothness of `gardnerKirchhoff a c q bVal`. -/
theorem contDiff_gardnerKirchhoff (a c q bVal : ℝ) :
    ContDiff ℝ ⊤ (gardnerKirchhoff a c q bVal) :=
  contDiff_const.add
    (contDiff_const.mul ((contDiff_const.mul (contDiff_id.sub contDiff_const)).exp))

/-- Exact derivative of `gardnerKirchhoff`: $W'(x) = c (W(x) - q / a)$. -/
theorem hasDerivAt_gardnerKirchhoff (a c q bVal x : ℝ) :
    HasDerivAt (gardnerKirchhoff a c q bVal)
      (c * (gardnerKirchhoff a c q bVal x - q / a)) x := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * (s - 2)) c x :=
    (((hasDerivAt_id x).sub_const 2).const_mul c).congr_deriv (mul_one c)
  exact ((hlin.exp.const_mul (Real.exp (-c * bVal) - q / a)).const_add (q / a)).congr_deriv
    (by rw [gardnerKirchhoff_apply]; ring)

/-- Openness of the positivity locus $\{x \in \mathbb{R} \mid 0 < W(x)\}$. -/
theorem isOpen_gardnerKirchhoff_pos (a c q bVal : ℝ) :
    IsOpen {x : ℝ | 0 < gardnerKirchhoff a c q bVal x} :=
  isOpen_lt continuous_const (contDiff_gardnerKirchhoff a c q bVal).continuous

/-- Local $C^\infty$ smoothness of `gardnerExactSol` wherever `gardnerKirchhoff` is positive. -/
theorem contDiffAt_gardnerExactSol_of_pos {a c q bVal x : ℝ}
    (hpos : 0 < gardnerKirchhoff a c q bVal x) :
    ContDiffAt ℝ ⊤ (gardnerExactSol a c q bVal) x :=
  contDiffAt_const.mul (((contDiff_gardnerKirchhoff a c q bVal).contDiffAt).log hpos.ne')

/-- Local $C^\infty$ smoothness of `gardnerExactSol` at every $x \le 2$. -/
theorem contDiffAt_gardnerExactSol_of_le_two {a c q : ℝ} (ha : 0 < a) (hc : 0 < c) (hq : 0 < q)
    (bVal : ℝ) {x : ℝ} (hx : x ≤ 2) :
    ContDiffAt ℝ ⊤ (gardnerExactSol a c q bVal) x :=
  contDiffAt_gardnerExactSol_of_pos (gardnerKirchhoff_pos_of_le_two ha hc hq bVal hx)

/-- Smoothness of `gardnerExactSol` on $(-\infty, 2]$ and on an open neighborhood of $[0, 2]$. -/
theorem exists_isOpen_Iic_subset_contDiffOn_gardnerExactSol {a c q : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hq : 0 < q) (bVal : ℝ) :
    ContDiffOn ℝ ⊤ (gardnerExactSol a c q bVal) (Set.Iic 2) ∧
      ∃ U : Set ℝ, IsOpen U ∧ Set.Iic 2 ⊆ U ∧ Set.Icc 0 2 ⊆ U ∧
        (∀ x ∈ U, 0 < gardnerKirchhoff a c q bVal x) ∧
        ContDiffOn ℝ ⊤ (gardnerExactSol a c q bVal) U := by
  have hsub : Set.Iic 2 ⊆ {x : ℝ | 0 < gardnerKirchhoff a c q bVal x} :=
    fun _ hx ↦ gardnerKirchhoff_pos_of_le_two ha hc hq bVal hx
  have hcd_U : ContDiffOn ℝ ⊤ (gardnerExactSol a c q bVal)
      {x : ℝ | 0 < gardnerKirchhoff a c q bVal x} :=
    fun _ hx ↦ (contDiffAt_gardnerExactSol_of_pos hx).contDiffWithinAt
  exact ⟨hcd_U.mono hsub, {x : ℝ | 0 < gardnerKirchhoff a c q bVal x},
    isOpen_gardnerKirchhoff_pos a c q bVal, hsub, fun _ hx ↦ hsub hx.2, fun _ hx ↦ hx, hcd_U⟩

/-- Exact first derivative of `gardnerExactSol`: $(u^*)'(x) = \frac{q}{a W(x)} - 1$. -/
theorem hasDerivAt_gardnerExactSol_of_pos {a c q bVal x : ℝ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hpos : 0 < gardnerKirchhoff a c q bVal x) :
    HasDerivAt (gardnerExactSol a c q bVal)
      (q / (a * gardnerKirchhoff a c q bVal x) - 1) x := by
  refine (((hasDerivAt_gardnerKirchhoff a c q bVal x).log hpos.ne').const_mul (-c⁻¹)).congr_deriv ?_
  have hW : gardnerKirchhoff a c q bVal x ≠ 0 := hpos.ne'
  field_simp [ha, hc, hW]; ring

/-- Exact second derivative of `gardnerExactSol`:
$(u^*)''(x) = -\frac{q c (W(x) - q / a)}{a W(x)^2}$. -/
theorem iteratedDeriv_two_gardnerExactSol_of_pos {a c q bVal x : ℝ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hpos : 0 < gardnerKirchhoff a c q bVal x) :
    iteratedDeriv 2 (gardnerExactSol a c q bVal) x =
      -(q * c * (gardnerKirchhoff a c q bVal x - q / a)) /
        (a * (gardnerKirchhoff a c q bVal x) ^ 2) := by
  have hev_pos : ∀ᶠ y in 𝓝 x, 0 < gardnerKirchhoff a c q bVal y :=
    (isOpen_gardnerKirchhoff_pos a c q bVal).mem_nhds hpos
  have hev_d1 : deriv (gardnerExactSol a c q bVal) =ᶠ[𝓝 x]
      fun y ↦ (q / a) * (gardnerKirchhoff a c q bVal)⁻¹ y - 1 := by
    refine hev_pos.mono fun y hy ↦ ?_
    rw [(hasDerivAt_gardnerExactSol_of_pos ha hc hy).deriv]; simp only [Pi.inv_apply]
    field_simp [ha, hy.ne']
  rw [iteratedDeriv_two_eq_deriv_deriv, hev_d1.deriv_eq]
  have hd_all := (((hasDerivAt_gardnerKirchhoff a c q bVal x).inv hpos.ne').const_mul
    (q / a)).sub_const 1
  rw [hd_all.deriv]
  have hW : gardnerKirchhoff a c q bVal x ≠ 0 := hpos.ne'
  field_simp [ha, hW]

/-- **Exact BVP verification for `gardnerExactSol` on $[0, 2]$** for all $a, c, q > 0$. -/
theorem isBVPSolution_gardnerExactSol {a c q : ℝ} (ha : 0 < a) (hc : 0 < c) (hq : 0 < q)
    (bVal : ℝ) :
    IsBVPSolution (gardnerHomogOp c) (gardnerLeftBC a c q) (gardnerRightBC bVal) 0 2
      (gardnerExactSol a c q bVal) := by
  rw [isBVPSolution_iff]
  refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
  · have hpos := gardnerKirchhoff_pos_of_le_two ha hc hq bVal hx.2
    rw [gardnerHomogOp_apply, (hasDerivAt_gardnerExactSol_of_pos ha.ne' hc.ne' hpos).deriv,
      iteratedDeriv_two_gardnerExactSol_of_pos ha.ne' hc.ne' hpos]
    have hW : gardnerKirchhoff a c q bVal x ≠ 0 := hpos.ne'
    field_simp [ha.ne', hW]; ring
  · have hpos0 := gardnerKirchhoff_pos_of_le_two ha hc hq bVal (x := 0) (by norm_num)
    rw [gardnerLeftBC_apply, (hasDerivAt_gardnerExactSol_of_pos ha.ne' hc.ne' hpos0).deriv]
    have hmul : c * gardnerExactSol a c q bVal 0 = -Real.log (gardnerKirchhoff a c q bVal 0) := by
      change c * (-c⁻¹ * Real.log (gardnerKirchhoff a c q bVal 0)) = _; field_simp [hc.ne']
    rw [hmul, Real.exp_neg, Real.exp_log hpos0]; field_simp [ha.ne', hpos0.ne']; ring
  · rw [gardnerRightBC_apply]
    change -c⁻¹ * Real.log (gardnerKirchhoff a c q bVal 2) - bVal = 0
    rw [gardnerKirchhoff_two, Real.log_exp]; field_simp [hc.ne']; ring

private lemma eq_of_hasDerivAt_zero_on_Icc {F : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt F 0 x) {x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) : F x = F y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rfl
  · have hsub : Set.Icc x y ⊆ Set.Icc a b := fun z hz ↦ ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ (0 : ℝ)) hlt
      (fun z hz ↦ (hd z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hd z (hsub ⟨hz.1.le, hz.2.le⟩))
    have h0 := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
    linarith

/-- **Uniqueness of $C^2$ solutions to the homogeneous Gardner BVP on $[0, 2]$**: for $a > 0$,
$c > 0$, and arbitrary $q, b_{\mathrm{val}} \in \mathbb{R}$, every locally $C^2$ solution on
$[0, 2]$ equals `gardnerExactSol a c q bVal` on $[0, 2]$ (with positive Kirchhoff argument
$\exp(-c u(x)) > 0$). -/
theorem eq_gardnerExactSol_of_isBVPSolution {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (q bVal : ℝ)
    {u : ℝ → ℝ} (hu : ∀ x ∈ Set.Icc 0 2, ContDiffAt ℝ 2 u x)
    (hsol : IsBVPSolution (gardnerHomogOp c) (gardnerLeftBC a c q) (gardnerRightBC bVal) 0 2 u) :
    ∀ x ∈ Set.Icc 0 2, u x = gardnerExactSol a c q bVal x := by
  rcases (isBVPSolution_iff _ _ _ 0 2 u).mp hsol with ⟨hop, hlbc, hrbc⟩
  set Q : ℝ → ℝ := potentialFlux (gardnerConductivity a c) u
  have hQ_deriv : ∀ x ∈ Set.Icc 0 2, HasDerivAt Q 0 x := fun x hx ↦ by
    simpa only [hop x hx, mul_zero] using hasDerivAt_potentialFlux_gardnerConductivity a c (hu x hx)
  have hQ0 : Q 0 = q := (potentialFlux_gardner_eq_iff a c q u 0).mpr hlbc
  set G : ℝ → ℝ := fun x ↦ (Real.exp (-c * u x) - q / a) * Real.exp (-c * (x - 2))
  have hG_deriv : ∀ x ∈ Set.Icc 0 2, HasDerivAt G 0 x := by
    intro x hx
    have hu1 : DifferentiableAt ℝ u x := (hu x hx).differentiableAt (by norm_num)
    have hd1 := ((hu1.hasDerivAt.const_mul (-c)).exp).sub_const (q / a)
    have hd2 := ((((hasDerivAt_id' x).sub_const 2).const_mul (-c)).congr_deriv (mul_one (-c))).exp
    have hQx : Q x = q :=
      (eq_of_hasDerivAt_zero_on_Icc hQ_deriv ⟨le_rfl, by norm_num⟩ hx hx.1).symm.trans hQ0
    have hflux_x : Real.exp (-c * u x) * (deriv u x + 1) = q / a := by
      dsimp [Q] at hQx; rw [potentialFlux_apply, gardnerConductivity_apply] at hQx
      field_simp [ha.ne'] at hQx ⊢; linarith
    refine (hd1.mul hd2).congr_deriv ?_
    rw [show Real.exp (-c * u x) * (-c * deriv u x) * Real.exp (-c * (x - 2)) +
        (Real.exp (-c * u x) - q / a) * (Real.exp (-c * (x - 2)) * (-c)) =
        -c * (Real.exp (-c * u x) * (deriv u x + 1) - q / a) * Real.exp (-c * (x - 2)) by ring,
      hflux_x, sub_self, mul_zero, zero_mul]
  intro x hx
  have hGx : G x = Real.exp (-c * bVal) - q / a := by
    rw [eq_of_hasDerivAt_zero_on_Icc hG_deriv hx ⟨by norm_num, le_rfl⟩ hx.2]
    dsimp [G]; simp [sub_eq_zero.mp hrbc]
  have hexp_eq : Real.exp (-c * u x) = gardnerKirchhoff a c q bVal x := by
    have hmul := congrArg (fun s ↦ s * Real.exp (c * (x - 2))) hGx
    change (Real.exp (-c * u x) - q / a) * Real.exp (-c * (x - 2)) * Real.exp (c * (x - 2)) =
      (Real.exp (-c * bVal) - q / a) * Real.exp (c * (x - 2)) at hmul
    have hexp_cancel : Real.exp (-c * (x - 2)) * Real.exp (c * (x - 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have hlhs : (Real.exp (-c * u x) - q / a) * Real.exp (-c * (x - 2)) *
        Real.exp (c * (x - 2)) = Real.exp (-c * u x) - q / a := by
      calc (Real.exp (-c * u x) - q / a) * Real.exp (-c * (x - 2)) * Real.exp (c * (x - 2))
          = (Real.exp (-c * u x) - q / a) *
              (Real.exp (-c * (x - 2)) * Real.exp (c * (x - 2))) := by ring
        _ = Real.exp (-c * u x) - q / a := by rw [hexp_cancel, mul_one]
    rw [hlhs] at hmul; rw [gardnerKirchhoff_apply]; linarith
  have hlog := congrArg Real.log hexp_eq
  rw [Real.log_exp] at hlog
  change u x = -c⁻¹ * Real.log (gardnerKirchhoff a c q bVal x)
  rw [← hlog]; field_simp [hc.ne']

/-- Uniqueness corollary for globally $C^2$ solutions on $\mathbb{R}$. -/
theorem eq_gardnerExactSol_of_contDiff_isBVPSolution {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (q bVal : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hsol : IsBVPSolution (gardnerHomogOp c) (gardnerLeftBC a c q) (gardnerRightBC bVal) 0 2 u) :
    ∀ x ∈ Set.Icc 0 2, u x = gardnerExactSol a c q bVal x :=
  eq_gardnerExactSol_of_isBVPSolution ha hc q bVal (fun _ _ ↦ hu.contDiffAt) hsol

/-! #### Benchmark Parameter Family and Verbatim Code Discrepancy Witness -/

/-- The four benchmark exponent parameters $c \in \{1 / 2, 1, 3 / 2, 2\}$. -/
noncomputable def gardnerBenchmarkParams : Set ℝ := {1 / 2, 1, 3 / 2, 2}
theorem gardnerBenchmarkParams_def :
    gardnerBenchmarkParams = ({1 / 2, 1, 3 / 2, 2} : Set ℝ) := by rfl
@[simp, grind =] theorem mem_gardnerBenchmarkParams_iff (c : ℝ) :
    c ∈ gardnerBenchmarkParams ↔ c = 1 / 2 ∨ c = 1 ∨ c = 3 / 2 ∨ c = 2 := by
  simp [gardnerBenchmarkParams]

private lemma one_tenth_lt_exp_neg_of_le_two {c : ℝ} (hc : c ≤ 2) :
    (1 / 10 : ℝ) < Real.exp (-c) := by
  have he2 : Real.exp 2 < 10 := by
    rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
    nlinarith [Real.exp_pos 1, Real.exp_one_lt_three]
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (Real.exp_pos c) ((Real.exp_le_exp.mpr hc).trans_lt he2)

/-- **Global smoothness, exact BVP satisfaction, and uniqueness on the Gardner benchmark family**
$a = 1$, $q = 1 / 10$, $b_{\mathrm{val}} = 1$, $c \in \{1 / 2, 1, 3 / 2, 2\}$. -/
theorem isBVPSolution_gardnerBenchmark {c : ℝ} (hc : c ∈ gardnerBenchmarkParams) :
    (∀ x : ℝ, (1 / 10 : ℝ) < gardnerKirchhoff 1 c (1 / 10) 1 x) ∧
      ContDiff ℝ ⊤ (gardnerExactSol 1 c (1 / 10) 1) ∧
      IsBVPSolution (gardnerHomogOp c) (gardnerLeftBC 1 c (1 / 10)) (gardnerRightBC 1) 0 2
        (gardnerExactSol 1 c (1 / 10) 1) ∧
      ∀ u : ℝ → ℝ, (∀ x ∈ Set.Icc 0 2, ContDiffAt ℝ 2 u x) →
        IsBVPSolution (gardnerHomogOp c) (gardnerLeftBC 1 c (1 / 10)) (gardnerRightBC 1) 0 2 u →
        ∀ x ∈ Set.Icc 0 2, u x = gardnerExactSol 1 c (1 / 10) 1 x := by
  rw [mem_gardnerBenchmarkParams_iff] at hc
  have hc_pos : 0 < c := by rcases hc with rfl | rfl | rfl | rfl <;> norm_num
  have hc_le : c ≤ 2 := by rcases hc with rfl | rfl | rfl | rfl <;> norm_num
  have hexp_gt : (1 / 10 : ℝ) < Real.exp (-c * 1) := by
    simpa only [mul_one] using one_tenth_lt_exp_neg_of_le_two hc_le
  have hW_gt : ∀ x : ℝ, (1 / 10 : ℝ) < gardnerKirchhoff 1 c (1 / 10) 1 x := fun x ↦ by
    rw [gardnerKirchhoff_apply, div_one]
    linarith [mul_pos (sub_pos.mpr hexp_gt) (Real.exp_pos (c * (x - 2)))]
  exact ⟨hW_gt,
    contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_gardnerExactSol_of_pos (by linarith [hW_gt x]),
    isBVPSolution_gardnerExactSol zero_lt_one hc_pos (by norm_num) 1,
    fun _ hu hsol ↦ eq_gardnerExactSol_of_isBVPSolution zero_lt_one hc_pos (1 / 10) 1 hu hsol⟩

/-- Verbatim code operator $u(x) u''(x) - c u'(x)(u'(x) + 1)$ carrying the extraneous $u(x)$
factor. -/
noncomputable def verbatimChebopGardnerOp (c : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x * iteratedDeriv 2 u x - c * deriv u x * (deriv u x + 1)
@[simp, grind =] theorem verbatimChebopGardnerOp_apply (c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    verbatimChebopGardnerOp c u x =
      u x * iteratedDeriv 2 u x - c * deriv u x * (deriv u x + 1) := by rfl

/-- On `u = gardnerExactSol 1 1 (1 / 10) 1`, `gardnerHomogOp 1 u 0 = 0` whereas
`verbatimChebopGardnerOp 1 u 0 ≠ 0`. -/
theorem verbatimChebopGardnerOp_ne_zero_on_exactSol :
    let u := gardnerExactSol 1 1 (1 / 10) 1
    IsBVPSolution (gardnerHomogOp 1) (gardnerLeftBC 1 1 (1 / 10)) (gardnerRightBC 1) 0 2 u ∧
      verbatimChebopGardnerOp 1 u 0 ≠ 0 := by
  intro u
  have hbench := isBVPSolution_gardnerBenchmark (c := 1) (by simp [gardnerBenchmarkParams])
  refine ⟨hbench.2.2.1, ?_⟩
  have hop0 := ((isBVPSolution_iff _ _ _ 0 2 u).mp hbench.2.2.1).1 0 (by simp)
  rw [show verbatimChebopGardnerOp 1 u 0 = (u 0 - 1) * iteratedDeriv 2 u 0 by
    rw [verbatimChebopGardnerOp_apply]; rw [gardnerHomogOp_apply] at hop0; linarith]
  apply mul_ne_zero
  · have hW0_pos : 0 < gardnerKirchhoff 1 1 (1 / 10) 1 0 := by linarith [hbench.1 0]
    have hW0_lt : gardnerKirchhoff 1 1 (1 / 10) 1 0 < Real.exp (-1) := by
      rw [gardnerKirchhoff_apply, div_one]
      have hexp_gt := one_tenth_lt_exp_neg_of_le_two (c := 1) (by norm_num)
      have hexp_lt1 : Real.exp (1 * ((0 : ℝ) - 2)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hmul_lt := mul_lt_mul_of_pos_left hexp_lt1 (sub_pos.mpr hexp_gt)
      simp only [mul_one] at hmul_lt ⊢; linarith
    have hlog_lt : Real.log (gardnerKirchhoff 1 1 (1 / 10) 1 0) < -1 := by
      have := Real.log_lt_log hW0_pos hW0_lt; rwa [Real.log_exp] at this
    have hu0_gt : 1 < u 0 := by
      dsimp [u]; change 1 < -(1 : ℝ)⁻¹ * Real.log (gardnerKirchhoff 1 1 (1 / 10) 1 0); linarith
    linarith
  · have hW0_gt := hbench.1 0
    have hd2 := iteratedDeriv_two_gardnerExactSol_of_pos (a := 1) (c := 1) (q := 1 / 10)
      (bVal := 1) (x := 0) one_ne_zero one_ne_zero (by linarith)
    change iteratedDeriv 2 (gardnerExactSol 1 1 (1 / 10) 1) 0 ≠ 0
    rw [hd2, div_one]
    exact div_ne_zero (by linarith) (by positivity)

/-! #### Piecewise-Constant Root Water Uptake and Exact Integrated Flux Balance -/

/-- Piecewise-constant root water uptake profile $f(x) = q h$ for $x \le h$ and $0$ for $x > h$. -/
noncomputable def rootWaterUptake (q h x : ℝ) : ℝ :=
  if x ≤ h then q * h else 0
theorem rootWaterUptake_def (q h : ℝ) :
    rootWaterUptake q h = fun x : ℝ ↦ if x ≤ h then q * h else 0 := by rfl
theorem rootWaterUptake_apply (q h x : ℝ) :
    rootWaterUptake q h x = if x ≤ h then q * h else 0 := by rfl
@[simp, grind =] theorem rootWaterUptake_of_le (q h : ℝ) {x : ℝ} (hx : x ≤ h) :
    rootWaterUptake q h x = q * h := by simp [rootWaterUptake, hx]
@[simp, grind =] theorem rootWaterUptake_of_gt (q h : ℝ) {x : ℝ} (hx : h < x) :
    rootWaterUptake q h x = 0 := by
  rw [rootWaterUptake_apply, ite_eq_right_iff]; intro hle; linarith
@[simp] theorem rootWaterUptake_zero_depth (q : ℝ) :
    rootWaterUptake q 0 = 0 := by ext x; by_cases hx : x ≤ 0 <;> simp [rootWaterUptake, hx]

/-- Non-negativity of `rootWaterUptake q h x` for $q, h \ge 0$. -/
theorem rootWaterUptake_nonneg {q h : ℝ} (hq : 0 ≤ q) (hh : 0 ≤ h) (x : ℝ) :
    0 ≤ rootWaterUptake q h x := by
  rw [rootWaterUptake_apply]; split_ifs; exacts [mul_nonneg hq hh, le_rfl]

/-- Interval integrability of `rootWaterUptake q h` on every bounded interval `[a, b]`. -/
theorem intervalIntegrable_rootWaterUptake (q h a b : ℝ) :
    IntervalIntegrable (rootWaterUptake q h) volume a b := by
  rw [show rootWaterUptake q h = Set.indicator (Set.Iic h) (fun _ ↦ q * h) by
    ext x; simp [rootWaterUptake, Set.indicator]]
  exact ⟨(integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Iic,
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Iic⟩

/-- Closed-form cumulative uptake $\int_0^x f(t)\,\mathrm{d}t = q h \min(x, h)$ for $h, x \ge 0$. -/
theorem integral_rootWaterUptake {q h x : ℝ} (hh : 0 ≤ h) (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, rootWaterUptake q h t = q * h * min x h := by
  rcases le_or_gt x h with hxh | hhx
  · rw [min_eq_left hxh]
    have hcongr : ∀ t ∈ uIoc (0 : ℝ) x, rootWaterUptake q h t = q * h := fun t ht ↦ by
      rw [uIoc_of_le hx] at ht; exact rootWaterUptake_of_le q h (ht.2.trans hxh)
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ hcongr),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  · rw [min_eq_right hhx.le,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_rootWaterUptake q h 0 h)
        (intervalIntegrable_rootWaterUptake q h h x)]
    have hi1 : ∫ t in (0 : ℝ)..h, rootWaterUptake q h t = q * h * h := by
      have hc1 : ∀ t ∈ uIoc (0 : ℝ) h, rootWaterUptake q h t = q * h := fun t ht ↦ by
        rw [uIoc_of_le hh] at ht; exact rootWaterUptake_of_le q h ht.2
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ hc1),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    have hi2 : ∫ t in h..x, rootWaterUptake q h t = 0 := by
      have hc2 : ∀ t ∈ uIoc h x, rootWaterUptake q h t = 0 := fun t ht ↦ by
        rw [uIoc_of_le hhx.le] at ht; exact rootWaterUptake_of_gt q h ht.1
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ hc2), intervalIntegral.integral_zero]
    rw [hi1, hi2, add_zero]

/-- **General integrated Darcy-flux balance**: $K(u(x))(u'(x) + 1) = q - \int_0^x f(t)\,\mathrm{d}t$
when `steadyRichardsOp K u = -f` on `[[0, x]]` and `potentialFlux K u 0 = q`. -/
theorem potentialFlux_eq_sub_integral {K u f : ℝ → ℝ} {q x : ℝ}
    (hdiff : ∀ z ∈ uIcc 0 x, DifferentiableAt ℝ (potentialFlux K u) z)
    (hop : ∀ z ∈ uIcc 0 x, steadyRichardsOp K u z = -f z)
    (hint : IntervalIntegrable f volume 0 x)
    (hbc : potentialFlux K u 0 = q) :
    potentialFlux K u x = q - ∫ t in (0 : ℝ)..x, f t := by
  have hd : ∀ z ∈ uIcc 0 x, HasDerivAt (potentialFlux K u) (-f z) z := fun z hz ↦ by
    have h := (hdiff z hz).hasDerivAt; rwa [← steadyRichardsOp_apply, hop z hz] at h
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint.neg
  change ∫ t in (0 : ℝ)..x, -f t = potentialFlux K u x - potentialFlux K u 0 at hftc
  rw [intervalIntegral.integral_neg, hbc] at hftc; linarith

/-- **Integrated Darcy-flux balance for `gardnerUptakeOp`**. -/
theorem potentialFlux_gardnerUptakeOp_eq_sub_integral {a : ℝ} (ha : a ≠ 0) (c q : ℝ)
    {f u : ℝ → ℝ} {x : ℝ}
    (hu : ∀ z ∈ uIcc 0 x, ContDiffAt ℝ 2 u z)
    (hop : ∀ z ∈ uIcc 0 x, gardnerUptakeOp a c f u z = 0)
    (hint : IntervalIntegrable f volume 0 x)
    (hlbc : gardnerLeftBC a c q u 0 = 0) :
    potentialFlux (gardnerConductivity a c) u x = q - ∫ t in (0 : ℝ)..x, f t :=
  potentialFlux_eq_sub_integral
    (fun z hz ↦ (hasDerivAt_potentialFlux_gardnerConductivity a c (hu z hz)).differentiableAt)
    (fun z hz ↦ (steadyRichardsOp_gardner_eq_neg_iff ha c f (hu z hz)).mpr (hop z hz))
    hint
    ((potentialFlux_gardner_eq_iff a c q u 0).mpr hlbc)

/-- **Exact integrated Darcy-flux balance for piecewise-constant `rootWaterUptake`**:
$K(u(x))(u'(x) + 1) = q - \int_0^x f(t)\,\mathrm{d}t = q - q h \min(x, h)$. -/
theorem potentialFlux_eq_sub_integral_rootWaterUptake {K u : ℝ → ℝ} {q h x : ℝ}
    (hh : 0 ≤ h) (hx : 0 ≤ x)
    (hcont : ContinuousOn (potentialFlux K u) (Set.Icc 0 x))
    (hdiff : ∀ z ∈ Set.Ioo 0 x, z ≠ h →
      DifferentiableAt ℝ (potentialFlux K u) z ∧
        steadyRichardsOp K u z = -rootWaterUptake q h z)
    (hbc : potentialFlux K u 0 = q) :
    potentialFlux K u x = q - ∫ t in (0 : ℝ)..x, rootWaterUptake q h t ∧
      potentialFlux K u x = q - q * h * min x h := by
  set Q : ℝ → ℝ := potentialFlux K u
  set m : ℝ := min x h
  have hm0 : 0 ≤ m := le_min hx hh
  have hmx : m ≤ x := min_le_left x h
  have hmh : m ≤ h := min_le_right x h
  have hftc1 : ∫ t in (0 : ℝ)..m, (-rootWaterUptake q h) t = Q m - Q 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hm0
      (hcont.mono (Set.Icc_subset_Icc_right hmx)) (fun z hz ↦ ?_)
      (intervalIntegrable_rootWaterUptake q h 0 m).neg
    rcases hdiff z ⟨hz.1, hz.2.trans_le hmx⟩ (hz.2.trans_le hmh).ne with ⟨hdz, hopz⟩
    have hd := hdz.hasDerivAt; rwa [← steadyRichardsOp_apply, hopz] at hd
  have hftc2 : ∫ t in m..x, (-rootWaterUptake q h) t = Q x - Q m := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hmx
      (hcont.mono (Set.Icc_subset_Icc_left hm0)) (fun z hz ↦ ?_)
      (intervalIntegrable_rootWaterUptake q h m x).neg
    have hlt : h < x := by
      by_contra hle; push Not at hle; linarith [min_eq_left hle, hz.1, hz.2]
    have hm_eq : m = h := min_eq_right hlt.le
    rcases hdiff z ⟨hm0.trans_lt hz.1, hz.2⟩ (by rw [hm_eq] at hz; exact hz.1.ne') with ⟨hdz, hopz⟩
    have hd := hdz.hasDerivAt; rwa [← steadyRichardsOp_apply, hopz] at hd
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_rootWaterUptake q h 0 m).neg
    (intervalIntegrable_rootWaterUptake q h m x).neg
  rw [hftc1, hftc2] at hsum
  change Q m - Q 0 + (Q x - Q m) = ∫ t in (0 : ℝ)..x, -rootWaterUptake q h t at hsum
  rw [intervalIntegral.integral_neg, hbc] at hsum
  have heq1 : Q x = q - ∫ t in (0 : ℝ)..x, rootWaterUptake q h t := by linarith
  exact ⟨heq1, by rw [heq1, integral_rootWaterUptake hh hx]⟩

end Papers.arxiv_2606_18118

end
