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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_18118.SteadyRichardsGardner

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Steady-State Richards Infiltration with Basha Closure and Exact Quadrature Solution

This module formalizes the Basha hydraulic conductivity closure and the one-dimensional
steady-state unsaturated infiltration boundary value problem from Sections 3.1 and 3.4 of
Nicolae Suciu, *"Programming with Chebfun. Case study: Richards equation"*, `arXiv:2606.18118`,
under standard Lean axioms:

1. **Basha hydraulic conductivity closure**:
   - Rational conductivity model `bashaConductivity` $K(\psi) = (1 + \psi^n)^{-1}$, strict
     positivity, upper bound $K(\psi) \le 1$, strict antitone decay on $[0, \infty)$, analytic /
     $C^\infty$ smoothness away from $1 + \psi^n = 0$, and closed-form derivative
     $K'(\psi) = -n \psi^{n-1} / (1 + \psi^n)^2$ for $n \ge 1$.
2. **Basha nonlinear infiltration BVP, divergence-form equivalence, and root-uptake flux balance**:
   - Cleared-denominator interior operators `bashaUptakeOp` (with general root water uptake $f$)
     and `bashaHomogOp` ($f = 0$), constant-flux left boundary operator `bashaLeftBC`, and Dirichlet
     right boundary operator `bashaRightBC`.
   - Exact equivalence between the steady-state Richards flux equation
     $\frac{\mathrm{d}}{\mathrm{d}z}[K(u)(u' + 1)] = -f$ with surface flux $K(u(0))(u'(0) + 1) = q$
     and the polynomial-coefficient Basha BVP whenever $1 + u^n \neq 0$, together with integrated
     Darcy-flux balances for general uptake (`potentialFlux_bashaUptakeOp_eq_sub_integral`) and for
     Section 3.3's piecewise-constant `rootWaterUptake`
     (`potentialFlux_bashaUptakeOp_rootWaterUptake`).
3. **Explicit Newton--Fréchet linearization and implicit $L$-scheme**:
   - Exact Gateaux / directional derivatives `bashaFrechetUptakeOp`, `bashaFrechetHomogOp`,
     `bashaFrechetLeftBC`, and `bashaFrechetRightBC` along $t \mapsto u + t v$ at $t = 0$, together
     with zero-correction fixed-point consistency of `IsBashaFrechetStep`.
   - Frozen-conductivity Basha linearized operators and implicit $L$-scheme step predicate
     `IsBashaImplicitLStep`, exact link to the frozen-conductivity divergence operator, and
     stationary fixed-point equivalence with `IsBVPSolution`.
4. **Basha (1999) first-integral reduction, quadrature solution, and benchmark cases**:
   - Equivalence of the homogeneous Basha BVP on $[0, 2]$ with the first-order initial-value
     problem $u(2) = 1$, $u'(x) = q (1 + u(x)^n) - 1$.
   - Separation-of-variables quadrature `bashaQuadrature` against equilibrium potential
     `bashaEquilibrium` $u_{\mathrm{eq}} = (q^{-1} - 1)^{1/n}$ for $n \ge 1$ and
     $0 < q < 1 / 2$, explicit upper bracket `bashaUpperBracket`, and smooth strictly decreasing
     exact solution `bashaExactSol` on $[0, 2]$ with uniqueness among $C^2$ solutions satisfying
     $1 + u^n > 0$, instantiated on all four benchmark pairs
     $(n, q) \in \{(3, 1/100), (3, 1/10), (7, 1/10), (7, 1/100)\}$.

## Main declarations

* `Papers.arxiv_2606_18118.bashaConductivity`,
  `Papers.arxiv_2606_18118.bashaConductivity_pos`,
  `Papers.arxiv_2606_18118.bashaConductivity_le_one`,
  `Papers.arxiv_2606_18118.strictAntiOn_bashaConductivity`,
  `Papers.arxiv_2606_18118.contDiffAt_bashaConductivity`,
  `Papers.arxiv_2606_18118.hasDerivAt_bashaConductivity`
* `Papers.arxiv_2606_18118.bashaUptakeOp`, `Papers.arxiv_2606_18118.bashaHomogOp`,
  `Papers.arxiv_2606_18118.bashaLeftBC`, `Papers.arxiv_2606_18118.bashaRightBC`,
  `Papers.arxiv_2606_18118.deriv_bashaConductivity_mul_deriv_add_one_eq_neg_iff`,
  `Papers.arxiv_2606_18118.bashaConductivity_mul_deriv_add_one_eq_iff`,
  `Papers.arxiv_2606_18118.isBVPSolution_bashaUptakeOp_iff_richardsFlux`,
  `Papers.arxiv_2606_18118.potentialFlux_bashaUptakeOp_eq_sub_integral`,
  `Papers.arxiv_2606_18118.potentialFlux_bashaUptakeOp_rootWaterUptake`
* `Papers.arxiv_2606_18118.bashaFrechetUptakeOp`,
  `Papers.arxiv_2606_18118.bashaFrechetHomogOp`,
  `Papers.arxiv_2606_18118.bashaFrechetLeftBC`,
  `Papers.arxiv_2606_18118.bashaFrechetRightBC`,
  `Papers.arxiv_2606_18118.hasDerivAt_bashaUptakeOp`,
  `Papers.arxiv_2606_18118.hasDerivAt_bashaHomogOp`,
  `Papers.arxiv_2606_18118.hasDerivAt_bashaLeftBC`,
  `Papers.arxiv_2606_18118.hasDerivAt_bashaRightBC`,
  `Papers.arxiv_2606_18118.IsBashaFrechetStep`,
  `Papers.arxiv_2606_18118.IsBashaImplicitLStep`,
  `Papers.arxiv_2606_18118.isBashaImplicitLStep_self_iff`
* `Papers.arxiv_2606_18118.isBVPSolution_bashaHomogOp_iff_firstIntegral`,
  `Papers.arxiv_2606_18118.bashaEquilibrium`, `Papers.arxiv_2606_18118.bashaQuadrature`,
  `Papers.arxiv_2606_18118.bashaUpperBracket`, `Papers.arxiv_2606_18118.bashaExactSol`,
  `Papers.arxiv_2606_18118.isBVPSolution_bashaExactSol`,
  `Papers.arxiv_2606_18118.eqOn_bashaExactSol_of_isBVPSolution`,
  `Papers.arxiv_2606_18118.existsUnique_bashaHomogBVP_on_Icc`,
  `Papers.arxiv_2606_18118.bashaBenchmark_n3_q001`,
  `Papers.arxiv_2606_18118.bashaBenchmark_n3_q01`,
  `Papers.arxiv_2606_18118.bashaBenchmark_n7_q01`,
  `Papers.arxiv_2606_18118.bashaBenchmark_n7_q001`

## Source correspondence

`ProgammingChebfun_v3.tex`, Subsection 3.1 (Problem formulation,
lines 283--294) and Subsection 3.4 (Chebfun solutions with Basha model, lines 413--454):
* Line 292: `bashaConductivity`, `bashaConductivity_pos`,
  `bashaConductivity_le_one`, `strictAntiOn_bashaConductivity`, `contDiffAt_bashaConductivity`,
  `hasDerivAt_bashaConductivity`.
* Lines 284--287, 415--420 (Equations (16) and (25)--(27)):
  `bashaUptakeOp`, `bashaHomogOp`, `bashaLeftBC`, `bashaRightBC`,
  `deriv_bashaConductivity_mul_deriv_add_one_eq_neg_iff`,
  `bashaConductivity_mul_deriv_add_one_eq_iff`, `isBVPSolution_bashaUptakeOp_iff_richardsFlux`,
  `potentialFlux_bashaUptakeOp_eq_sub_integral`.
* Lines 312--314, 394--396, 450--455:
  `bashaFrechetUptakeOp`, `bashaFrechetHomogOp`, `bashaFrechetLeftBC`, `bashaFrechetRightBC`,
  `hasDerivAt_bashaUptakeOp`, `hasDerivAt_bashaHomogOp`, `hasDerivAt_bashaLeftBC`,
  `hasDerivAt_bashaRightBC`, `IsBashaFrechetStep`, `isBashaFrechetStep_zero_iff`,
  `bashaLinearizedUptakeOp`, `bashaImplicitLOp`, `IsBashaImplicitLStep`,
  `isBashaImplicitLStep_self_iff`, `potentialFlux_bashaUptakeOp_rootWaterUptake`.
* Lines 422, 436: `isBVPSolution_bashaHomogOp_iff_firstIntegral`,
  `bashaEquilibrium`, `bashaQuadrature`, `bashaUpperBracket`, `bashaExactSol`,
  `isBVPSolution_bashaExactSol`, `eqOn_bashaExactSol_of_isBVPSolution`,
  `existsUnique_bashaHomogBVP_on_Icc`, `bashaBenchmark_n3_q001`, `bashaBenchmark_n3_q01`,
  `bashaBenchmark_n7_q01`, `bashaBenchmark_n7_q001`.

## Formalization Notes

None (minor typographical notations in Equations (25) and (26)—parenthesized
algebraic power $n u^{(n-1)}$ for $n u^{n-1}$ and unclosed parenthesis in $(1 + u^n(0) * q$—and
figure caption equation cross-references in lines 432, 441, and 446 are formalized under their
intended mathematical meaning).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2606_18118

/-! ### Part 1: Basha Hydraulic Conductivity Closure -/

/-- The Basha rational hydraulic conductivity closure $K(\psi) = (1 + \psi^n)^{-1}$ as a function
of pressure potential $\psi \in \mathbb{R}$ and integer exponent $n \in \mathbb{N}$. -/
noncomputable def bashaConductivity (n : ℕ) (ψ : ℝ) : ℝ := (1 + ψ ^ n)⁻¹

/-- Function-level definitional equation for `bashaConductivity`. -/
theorem bashaConductivity_def (n : ℕ) : bashaConductivity n = fun ψ : ℝ ↦ (1 + ψ ^ n)⁻¹ := by rfl

/-- Pointwise evaluation formula for `bashaConductivity`. -/
@[simp, grind =] theorem bashaConductivity_apply (n : ℕ) (ψ : ℝ) :
    bashaConductivity n ψ = (1 + ψ ^ n)⁻¹ := by rfl

/-- At zero potential $\psi = 0$, `bashaConductivity n 0 = 1` for every $n \ge 1$. -/
theorem bashaConductivity_zero_right {n : ℕ} (hn : 1 ≤ n) : bashaConductivity n 0 = 1 := by
  rw [bashaConductivity_apply, zero_pow (Nat.pos_iff_ne_zero.mp hn), add_zero, inv_one]

/-- For exponent $n = 0$, `bashaConductivity 0 ψ = 2⁻¹` identically. -/
theorem bashaConductivity_zero_left (ψ : ℝ) : bashaConductivity 0 ψ = (2 : ℝ)⁻¹ := by
  rw [bashaConductivity_apply, pow_zero]; norm_num

/-- At unit potential $\psi = 1$, `bashaConductivity n 1 = 2⁻¹` for every $n \in \mathbb{N}$. -/
theorem bashaConductivity_one_right (n : ℕ) : bashaConductivity n 1 = (2 : ℝ)⁻¹ := by
  rw [bashaConductivity_apply, one_pow]; norm_num

/-- `bashaConductivity n ψ` is strictly positive whenever $1 + \psi^n > 0$. -/
theorem bashaConductivity_pos_of_add_pow_pos {n : ℕ} {ψ : ℝ} (h : 0 < 1 + ψ ^ n) :
    0 < bashaConductivity n ψ := inv_pos.mpr h

/-- `bashaConductivity n ψ` is strictly positive for all nonnegative potentials $\psi \ge 0$. -/
theorem bashaConductivity_pos {n : ℕ} {ψ : ℝ} (hψ : 0 ≤ ψ) : 0 < bashaConductivity n ψ :=
  bashaConductivity_pos_of_add_pow_pos (by positivity)

/-- `bashaConductivity n ψ` is bounded above by $1$ for all nonnegative potentials $\psi \ge 0$. -/
theorem bashaConductivity_le_one {n : ℕ} {ψ : ℝ} (hψ : 0 ≤ ψ) : bashaConductivity n ψ ≤ 1 := by
  rw [bashaConductivity_apply]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (pow_nonneg hψ n))

/-- For strictly positive potential $\psi > 0$, `bashaConductivity n ψ < 1`. -/
theorem bashaConductivity_lt_one {n : ℕ} {ψ : ℝ} (hψ : 0 < ψ) : bashaConductivity n ψ < 1 := by
  rw [bashaConductivity_apply]
  exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (pow_pos hψ n))

/-- For $n \ge 1$, `bashaConductivity n` is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_bashaConductivity {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (bashaConductivity n) (Set.Ici 0) := by
  intro x hx y _hy hxy
  rw [bashaConductivity_apply, bashaConductivity_apply]
  have hx_pos : 0 < 1 + x ^ n := by have : 0 ≤ x := hx; positivity
  exact inv_strictAnti₀ hx_pos
    (by linarith [pow_lt_pow_left₀ hxy hx (Nat.pos_iff_ne_zero.mp hn)])

/-- `bashaConductivity n` is smooth (`ContDiffAt ℝ ⊤`) at $\psi$ whenever $1 + \psi^n \neq 0$. -/
theorem contDiffAt_bashaConductivity {n : ℕ} {ψ : ℝ} (h : 1 + ψ ^ n ≠ 0) :
    ContDiffAt ℝ ⊤ (bashaConductivity n) ψ := by
  rw [bashaConductivity_def]
  exact (contDiffAt_const.add (contDiffAt_id.pow n)).inv h

/-- `bashaConductivity n` is differentiable at $\psi$ whenever $1 + \psi^n \neq 0$. -/
theorem differentiableAt_bashaConductivity {n : ℕ} {ψ : ℝ} (h : 1 + ψ ^ n ≠ 0) :
    DifferentiableAt ℝ (bashaConductivity n) ψ :=
  (contDiffAt_bashaConductivity h).differentiableAt (by simp)

/-- Closed-form derivative of `bashaConductivity n` at $\psi$ for $n \ge 1$ and
$1 + \psi^n \neq 0$: $K'(\psi) = -n \psi^{n-1} / (1 + \psi^n)^2$. -/
theorem hasDerivAt_bashaConductivity {n : ℕ} {ψ : ℝ} (hn : 1 ≤ n) (h : 1 + ψ ^ n ≠ 0) :
    HasDerivAt (bashaConductivity n) (-(n : ℝ) * ψ ^ (n - 1) / (1 + ψ ^ n) ^ 2) ψ := by
  rcases n with _ | k
  · omega
  · rw [bashaConductivity_def]
    exact (((hasDerivAt_pow (k + 1) ψ).const_add 1).inv h).congr_deriv (by push_cast; ring)

/-- Pointwise `deriv` formula for `bashaConductivity n` when $n \ge 1$ and $1 + \psi^n \neq 0$. -/
theorem deriv_bashaConductivity {n : ℕ} {ψ : ℝ} (hn : 1 ≤ n) (h : 1 + ψ ^ n ≠ 0) :
    deriv (bashaConductivity n) ψ = -(n : ℝ) * ψ ^ (n - 1) / (1 + ψ ^ n) ^ 2 :=
  (hasDerivAt_bashaConductivity hn h).deriv

/-- For $n = 0$, `bashaConductivity 0` has zero derivative everywhere. -/
theorem hasDerivAt_bashaConductivity_zero (ψ : ℝ) : HasDerivAt (bashaConductivity 0) 0 ψ := by
  have hfn : bashaConductivity 0 = fun _ : ℝ ↦ (2 : ℝ)⁻¹ := funext bashaConductivity_zero_left
  exact hfn ▸ hasDerivAt_const ψ (2 : ℝ)⁻¹

/-! ### Part 2: Basha Nonlinear Infiltration BVP and Divergence-Form Equivalence -/

/-- Non-homogeneous interior differential operator of the Basha infiltration BVP with uptake sink
$f : \mathbb{R} \to \mathbb{R}$:
$\Phi(u)(x) = (1 + u(x)^n) u''(x) - n u(x)^{n-1} u'(x) (u'(x) + 1) + (1 + u(x)^n)^2 f(x)$. -/
noncomputable def bashaUptakeOp (n : ℕ) (f u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 + (u x) ^ n) * iteratedDeriv 2 u x -
    (n : ℝ) * (u x) ^ (n - 1) * deriv u x * (deriv u x + 1) +
    (1 + (u x) ^ n) ^ 2 * f x

/-- Function-level definitional equation for `bashaUptakeOp`. -/
theorem bashaUptakeOp_def (n : ℕ) (f u : ℝ → ℝ) :
    bashaUptakeOp n f u = fun x : ℝ ↦
      (1 + (u x) ^ n) * iteratedDeriv 2 u x -
        (n : ℝ) * (u x) ^ (n - 1) * deriv u x * (deriv u x + 1) +
        (1 + (u x) ^ n) ^ 2 * f x := by rfl

/-- Pointwise evaluation formula for `bashaUptakeOp`. -/
@[simp, grind =] theorem bashaUptakeOp_apply (n : ℕ) (f u : ℝ → ℝ) (x : ℝ) :
    bashaUptakeOp n f u x =
      (1 + (u x) ^ n) * iteratedDeriv 2 u x -
        (n : ℝ) * (u x) ^ (n - 1) * deriv u x * (deriv u x + 1) +
        (1 + (u x) ^ n) ^ 2 * f x := by rfl

/-- Homogeneous interior differential operator of the Basha infiltration BVP ($f = 0$):
$\Phi_0(u)(x) = (1 + u(x)^n) u''(x) - n u(x)^{n-1} u'(x) (u'(x) + 1)$. -/
noncomputable def bashaHomogOp (n : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 + (u x) ^ n) * iteratedDeriv 2 u x -
    (n : ℝ) * (u x) ^ (n - 1) * deriv u x * (deriv u x + 1)

/-- Function-level definitional equation for `bashaHomogOp`. -/
theorem bashaHomogOp_def (n : ℕ) (u : ℝ → ℝ) :
    bashaHomogOp n u = fun x : ℝ ↦
      (1 + (u x) ^ n) * iteratedDeriv 2 u x -
        (n : ℝ) * (u x) ^ (n - 1) * deriv u x * (deriv u x + 1) := by rfl

/-- Pointwise evaluation formula for `bashaHomogOp`. -/
@[simp, grind =] theorem bashaHomogOp_apply (n : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    bashaHomogOp n u x =
      (1 + (u x) ^ n) * iteratedDeriv 2 u x -
        (n : ℝ) * (u x) ^ (n - 1) * deriv u x * (deriv u x + 1) := by rfl

/-- Operator-level reduction of `bashaUptakeOp` at zero uptake $f = 0$ to `bashaHomogOp`. -/
@[simp, grind =] theorem bashaUptakeOp_zero (n : ℕ) : bashaUptakeOp n 0 = bashaHomogOp n := by
  ext u x; simp

/-- Pointwise reduction of `bashaUptakeOp` at zero uptake $f = 0$ to `bashaHomogOp`. -/
theorem bashaUptakeOp_zero_apply (n : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    bashaUptakeOp n 0 u x = bashaHomogOp n u x := by simp

/-- Additive decomposition `bashaUptakeOp n f u x = bashaHomogOp n u x + (1 + u(x)^n)^2 f(x)`. -/
theorem bashaUptakeOp_eq_add_homog (n : ℕ) (f u : ℝ → ℝ) (x : ℝ) :
    bashaUptakeOp n f u x = bashaHomogOp n u x + (1 + (u x) ^ n) ^ 2 * f x := by rfl

/-- Left constant-flux boundary operator $\alpha(u)(x) = u'(x) - (1 + u(x)^n) q + 1$. -/
noncomputable def bashaLeftBC (n : ℕ) (q : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv u x - (1 + (u x) ^ n) * q + 1

/-- Function-level definitional equation for `bashaLeftBC`. -/
theorem bashaLeftBC_def (n : ℕ) (q : ℝ) (u : ℝ → ℝ) :
    bashaLeftBC n q u = fun x : ℝ ↦ deriv u x - (1 + (u x) ^ n) * q + 1 := by rfl

/-- Pointwise evaluation formula for `bashaLeftBC`. -/
@[simp, grind =] theorem bashaLeftBC_apply (n : ℕ) (q : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    bashaLeftBC n q u x = deriv u x - (1 + (u x) ^ n) * q + 1 := by rfl

/-- Right Dirichlet boundary operator $\beta(u)(x) = u(x) - b_{\mathrm{val}}$. -/
def bashaRightBC (bVal : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := u x - bVal

/-- Function-level definitional equation for `bashaRightBC`. -/
theorem bashaRightBC_def (bVal : ℝ) (u : ℝ → ℝ) :
    bashaRightBC bVal u = fun x : ℝ ↦ u x - bVal := by rfl

/-- Pointwise evaluation formula for `bashaRightBC`. -/
@[simp, grind =] theorem bashaRightBC_apply (bVal : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    bashaRightBC bVal u x = u x - bVal := by rfl

/-- Exact derivative of the steady-state Basha water flux
$\zeta \mapsto K(u(\zeta)) (u'(\zeta) + 1)$ at $x$: it equals
`bashaHomogOp n u x / (1 + (u x) ^ n) ^ 2`. -/
theorem hasDerivAt_bashaConductivity_mul_deriv_add_one {n : ℕ} (hn : 1 ≤ n) {u : ℝ → ℝ} {x : ℝ}
    (hu1 : HasDerivAt u (deriv u x) x) (hu2 : HasDerivAt (deriv u) (iteratedDeriv 2 u x) x)
    (hden : 1 + (u x) ^ n ≠ 0) :
    HasDerivAt (fun ζ : ℝ ↦ bashaConductivity n (u ζ) * (deriv u ζ + 1))
      (bashaHomogOp n u x / (1 + (u x) ^ n) ^ 2) x := by
  have hK := (hasDerivAt_bashaConductivity hn hden).comp x hu1
  have hprod : HasDerivAt (fun ζ : ℝ ↦ bashaConductivity n (u ζ) * (deriv u ζ + 1))
      ((-(n : ℝ) * (u x) ^ (n - 1) / (1 + (u x) ^ n) ^ 2 * deriv u x) * (deriv u x + 1) +
        bashaConductivity n (u x) * iteratedDeriv 2 u x) x :=
    hK.mul (hu2.add_const 1)
  refine hprod.congr_deriv ?_
  rw [bashaConductivity_apply, bashaHomogOp_apply]
  field_simp [hden]; ring

/-- **Pointwise equivalence of the steady-state Richards ODE with `bashaUptakeOp`**: for $n \ge 1$,
twice-differentiable $u$ at $x$, and $1 + u(x)^n \neq 0$, the divergence-form infiltration equation
$\frac{\mathrm{d}}{\mathrm{d}\zeta}[K(u(\zeta)) (u'(\zeta) + 1)]|_{\zeta = x} = -f(x)$ holds if and
only if `bashaUptakeOp n f u x = 0`. -/
theorem deriv_bashaConductivity_mul_deriv_add_one_eq_neg_iff {n : ℕ} (hn : 1 ≤ n)
    (f u : ℝ → ℝ) {x : ℝ} (hu1 : HasDerivAt u (deriv u x) x)
    (hu2 : HasDerivAt (deriv u) (iteratedDeriv 2 u x) x) (hden : 1 + (u x) ^ n ≠ 0) :
    deriv (fun ζ : ℝ ↦ bashaConductivity n (u ζ) * (deriv u ζ + 1)) x = -f x ↔
      bashaUptakeOp n f u x = 0 := by
  rw [(hasDerivAt_bashaConductivity_mul_deriv_add_one hn hu1 hu2 hden).deriv,
    div_eq_iff (pow_ne_zero 2 hden), bashaUptakeOp_eq_add_homog]
  constructor <;> intro h <;> linarith

/-- **Equivalence of the Basha constant-flux boundary condition**: at any $x$ with
$1 + u(x)^n \neq 0$, $K(u(x)) (u'(x) + 1) = q$ holds if and only if `bashaLeftBC n q u x = 0`. -/
theorem bashaConductivity_mul_deriv_add_one_eq_iff {n : ℕ} (q : ℝ) (u : ℝ → ℝ) {x : ℝ}
    (hden : 1 + (u x) ^ n ≠ 0) :
    bashaConductivity n (u x) * (deriv u x + 1) = q ↔ bashaLeftBC n q u x = 0 := by
  rw [bashaConductivity_apply, bashaLeftBC_apply, inv_mul_eq_div, div_eq_iff hden]
  constructor <;> intro h <;> linarith

/-- Specialization of `bashaConductivity_mul_deriv_add_one_eq_iff` at $x = 0$. -/
theorem bashaConductivity_mul_deriv_add_one_zero_eq_iff {n : ℕ} (q : ℝ) (u : ℝ → ℝ)
    (hden : 1 + (u 0) ^ n ≠ 0) :
    bashaConductivity n (u 0) * (deriv u 0 + 1) = q ↔ bashaLeftBC n q u 0 = 0 :=
  bashaConductivity_mul_deriv_add_one_eq_iff q u hden

private lemma hasDerivAt_of_contDiffAt_two {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 2 u x) :
    HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (iteratedDeriv 2 u x) x := by
  have hd1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ (deriv u) x :=
    (hu.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hi2 : iteratedDeriv 2 u x = deriv (deriv u) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact ⟨hd1.hasDerivAt, hi2 ▸ hd2.hasDerivAt⟩

/-- **Full interval BVP equivalence on $[0, 2]$**: for $n \ge 1$ and $u$ that is $C^2$ at each
point of $[0, 2]$ with $1 + u(x)^n \neq 0$ on $[0, 2]$, $u$ solves the cleared-denominator Basha
BVP on $[0, 2]$ if and only if it satisfies the divergence-form steady-state Richards ODE on
$[0, 2]$, the surface flux condition at $x = 0$, and the Dirichlet condition at $x = 2$. -/
theorem isBVPSolution_bashaUptakeOp_iff_richardsFlux {n : ℕ} (hn : 1 ≤ n) (q bVal : ℝ)
    (f : ℝ → ℝ) {u : ℝ → ℝ} (hu : ∀ x ∈ Set.Icc 0 2, ContDiffAt ℝ 2 u x)
    (hden : ∀ x ∈ Set.Icc 0 2, 1 + (u x) ^ n ≠ 0) :
    IsBVPSolution (bashaUptakeOp n f) (bashaLeftBC n q) (bashaRightBC bVal) 0 2 u ↔
      (∀ x ∈ Set.Icc 0 2,
        deriv (fun ζ : ℝ ↦ bashaConductivity n (u ζ) * (deriv u ζ + 1)) x = -f x) ∧
      bashaConductivity n (u 0) * (deriv u 0 + 1) = q ∧ u 2 = bVal := by
  rw [isBVPSolution_iff, bashaRightBC_apply, sub_eq_zero,
    bashaConductivity_mul_deriv_add_one_zero_eq_iff q u (hden 0 (by norm_num))]
  refine and_congr (forall₂_congr fun x hx ↦ ?_) Iff.rfl
  obtain ⟨hu1, hu2⟩ := hasDerivAt_of_contDiffAt_two (hu x hx)
  exact (deriv_bashaConductivity_mul_deriv_add_one_eq_neg_iff hn f u hu1 hu2 (hden x hx)).symm

/-- **Integrated Darcy-flux balance for `bashaUptakeOp`**: for $n \ge 1$ and $C^2$ potential $u$ on
`[[0, x]]` with $1 + u(z)^n \neq 0$, solving `bashaUptakeOp n f u z = 0` on `[[0, x]]` with left
flux condition `bashaLeftBC n q u 0 = 0` yields
$K(u(x))(u'(x) + 1) = q - \int_0^x f(t)\,\mathrm{d}t$. -/
theorem potentialFlux_bashaUptakeOp_eq_sub_integral {n : ℕ} (hn : 1 ≤ n) (q : ℝ)
    {f u : ℝ → ℝ} {x : ℝ}
    (hu : ∀ z ∈ uIcc 0 x, ContDiffAt ℝ 2 u z)
    (hden : ∀ z ∈ uIcc 0 x, 1 + (u z) ^ n ≠ 0)
    (hop : ∀ z ∈ uIcc 0 x, bashaUptakeOp n f u z = 0)
    (hint : IntervalIntegrable f volume 0 x)
    (hlbc : bashaLeftBC n q u 0 = 0) :
    potentialFlux (bashaConductivity n) u x = q - ∫ t in (0 : ℝ)..x, f t := by
  refine potentialFlux_eq_sub_integral (fun z hz ↦ ?_) (fun z hz ↦ ?_) hint ?_
  · obtain ⟨hu1, hu2⟩ := hasDerivAt_of_contDiffAt_two (hu z hz)
    rw [potentialFlux_def]
    exact (hasDerivAt_bashaConductivity_mul_deriv_add_one hn hu1 hu2 (hden z hz)).differentiableAt
  · obtain ⟨hu1, hu2⟩ := hasDerivAt_of_contDiffAt_two (hu z hz)
    rw [steadyRichardsOp_apply, potentialFlux_def]
    exact (deriv_bashaConductivity_mul_deriv_add_one_eq_neg_iff hn f u hu1 hu2
      (hden z hz)).mpr (hop z hz)
  · rw [potentialFlux_apply]
    exact (bashaConductivity_mul_deriv_add_one_zero_eq_iff q u
      (hden 0 left_mem_uIcc)).mpr hlbc

/-- **Exact integrated Darcy-flux balance for Basha infiltration with piecewise-constant
`rootWaterUptake`**: for $n \ge 1$, $h \ge 0$, $x \ge 0$, and a $C^1$ profile $u$ on $[0, x]$ that
is $C^2$ away from the root-zone boundary $z = h$ with $1 + u(z)^n \neq 0$ on $[0, x]$, if
`bashaUptakeOp n (rootWaterUptake q h) u z = 0` on $(0, x) \setminus \{h\}$ and
`bashaLeftBC n q u 0 = 0`, then
$K(u(x))(u'(x) + 1) = q - \int_0^x f(t)\,\mathrm{d}t = q - q h \min(x, h)$. -/
theorem potentialFlux_bashaUptakeOp_rootWaterUptake {n : ℕ} (hn : 1 ≤ n) {u : ℝ → ℝ}
    {q h x : ℝ} (hh : 0 ≤ h) (hx : 0 ≤ x)
    (hu_cont : ContinuousOn u (Set.Icc 0 x))
    (hdu_cont : ContinuousOn (deriv u) (Set.Icc 0 x))
    (hden : ∀ z ∈ Set.Icc 0 x, 1 + (u z) ^ n ≠ 0)
    (hdiff : ∀ z ∈ Set.Ioo 0 x, z ≠ h →
      ContDiffAt ℝ 2 u z ∧ bashaUptakeOp n (rootWaterUptake q h) u z = 0)
    (hlbc : bashaLeftBC n q u 0 = 0) :
    potentialFlux (bashaConductivity n) u x =
        q - ∫ t in (0 : ℝ)..x, rootWaterUptake q h t ∧
      potentialFlux (bashaConductivity n) u x = q - q * h * min x h := by
  have hflux_cont : ContinuousOn (potentialFlux (bashaConductivity n) u) (Set.Icc 0 x) := by
    rw [potentialFlux_def]
    simp_rw [bashaConductivity_apply]
    exact ((continuousOn_const.add (hu_cont.pow n)).inv₀ hden).mul
      (hdu_cont.add continuousOn_const)
  refine potentialFlux_eq_sub_integral_rootWaterUptake hh hx hflux_cont (fun z hz hzh ↦ ?_) ?_
  · obtain ⟨hu2z, hopz⟩ := hdiff z hz hzh
    obtain ⟨hu1, hu2⟩ := hasDerivAt_of_contDiffAt_two hu2z
    have hdz := hden z ⟨hz.1.le, hz.2.le⟩
    rw [steadyRichardsOp_apply, potentialFlux_def]
    exact ⟨(hasDerivAt_bashaConductivity_mul_deriv_add_one hn hu1 hu2 hdz).differentiableAt,
      (deriv_bashaConductivity_mul_deriv_add_one_eq_neg_iff hn (rootWaterUptake q h) u hu1 hu2
        hdz).mpr hopz⟩
  · rw [potentialFlux_apply]
    exact (bashaConductivity_mul_deriv_add_one_zero_eq_iff q u
      (hden 0 ⟨le_rfl, hx⟩)).mpr hlbc

/-! ### Part 3: Explicit Newton--Fréchet Linearization and Implicit $L$-Scheme -/

/-- Explicit Fréchet differential of `bashaUptakeOp n f` at $u$ applied to perturbation $v$ at $x$:
$\Phi'(u)(v)(x) = (1 + u^n) v'' - n u^{n-1} (2 u' + 1) v'
+ [n u^{n-1} u'' - n (n-1) u^{n-2} u' (u' + 1) + 2 n (1 + u^n) u^{n-1} f] v$. -/
noncomputable def bashaFrechetUptakeOp (n : ℕ) (f u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 + (u x) ^ n) * iteratedDeriv 2 v x -
    (n : ℝ) * (u x) ^ (n - 1) * (2 * deriv u x + 1) * deriv v x +
    ((n : ℝ) * (u x) ^ (n - 1) * iteratedDeriv 2 u x -
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (u x) ^ (n - 2) * deriv u x * (deriv u x + 1) +
      2 * (n : ℝ) * (1 + (u x) ^ n) * (u x) ^ (n - 1) * f x) * v x

/-- Function-level definitional equation for `bashaFrechetUptakeOp`. -/
theorem bashaFrechetUptakeOp_def (n : ℕ) (f u v : ℝ → ℝ) :
    bashaFrechetUptakeOp n f u v = fun x : ℝ ↦
      (1 + (u x) ^ n) * iteratedDeriv 2 v x -
        (n : ℝ) * (u x) ^ (n - 1) * (2 * deriv u x + 1) * deriv v x +
        ((n : ℝ) * (u x) ^ (n - 1) * iteratedDeriv 2 u x -
          (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (u x) ^ (n - 2) * deriv u x * (deriv u x + 1) +
          2 * (n : ℝ) * (1 + (u x) ^ n) * (u x) ^ (n - 1) * f x) * v x := by rfl

/-- Pointwise evaluation formula for `bashaFrechetUptakeOp`. -/
@[simp, grind =] theorem bashaFrechetUptakeOp_apply (n : ℕ) (f u v : ℝ → ℝ) (x : ℝ) :
    bashaFrechetUptakeOp n f u v x =
      (1 + (u x) ^ n) * iteratedDeriv 2 v x -
        (n : ℝ) * (u x) ^ (n - 1) * (2 * deriv u x + 1) * deriv v x +
        ((n : ℝ) * (u x) ^ (n - 1) * iteratedDeriv 2 u x -
          (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (u x) ^ (n - 2) * deriv u x * (deriv u x + 1) +
          2 * (n : ℝ) * (1 + (u x) ^ n) * (u x) ^ (n - 1) * f x) * v x := by rfl

/-- Explicit Fréchet differential of `bashaHomogOp n` at $u$ applied to perturbation $v$ at $x$. -/
noncomputable def bashaFrechetHomogOp (n : ℕ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 + (u x) ^ n) * iteratedDeriv 2 v x -
    (n : ℝ) * (u x) ^ (n - 1) * (2 * deriv u x + 1) * deriv v x +
    ((n : ℝ) * (u x) ^ (n - 1) * iteratedDeriv 2 u x -
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (u x) ^ (n - 2) * deriv u x * (deriv u x + 1)) * v x

/-- Function-level definitional equation for `bashaFrechetHomogOp`. -/
theorem bashaFrechetHomogOp_def (n : ℕ) (u v : ℝ → ℝ) :
    bashaFrechetHomogOp n u v = fun x : ℝ ↦
      (1 + (u x) ^ n) * iteratedDeriv 2 v x -
        (n : ℝ) * (u x) ^ (n - 1) * (2 * deriv u x + 1) * deriv v x +
        ((n : ℝ) * (u x) ^ (n - 1) * iteratedDeriv 2 u x -
          (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (u x) ^ (n - 2) * deriv u x * (deriv u x + 1)) * v x := by
  rfl

/-- Pointwise evaluation formula for `bashaFrechetHomogOp`. -/
@[simp, grind =] theorem bashaFrechetHomogOp_apply (n : ℕ) (u v : ℝ → ℝ) (x : ℝ) :
    bashaFrechetHomogOp n u v x =
      (1 + (u x) ^ n) * iteratedDeriv 2 v x -
        (n : ℝ) * (u x) ^ (n - 1) * (2 * deriv u x + 1) * deriv v x +
        ((n : ℝ) * (u x) ^ (n - 1) * iteratedDeriv 2 u x -
          (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (u x) ^ (n - 2) * deriv u x * (deriv u x + 1)) * v x := by
  rfl

/-- Operator-level reduction of `bashaFrechetUptakeOp` at $f = 0$ to `bashaFrechetHomogOp`. -/
@[simp, grind =] theorem bashaFrechetUptakeOp_zero (n : ℕ) :
    bashaFrechetUptakeOp n 0 = bashaFrechetHomogOp n := by ext u v x; simp

/-- Explicit Fréchet differential of `bashaLeftBC n q`:
$\alpha'(u)(v)(x) = v'(x) - n u(x)^{n-1} q v(x)$. -/
noncomputable def bashaFrechetLeftBC (n : ℕ) (q : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv v x - (n : ℝ) * (u x) ^ (n - 1) * q * v x

/-- Function-level definitional equation for `bashaFrechetLeftBC`. -/
theorem bashaFrechetLeftBC_def (n : ℕ) (q : ℝ) (u v : ℝ → ℝ) :
    bashaFrechetLeftBC n q u v = fun x : ℝ ↦
      deriv v x - (n : ℝ) * (u x) ^ (n - 1) * q * v x := by rfl

/-- Pointwise evaluation formula for `bashaFrechetLeftBC`. -/
@[simp, grind =] theorem bashaFrechetLeftBC_apply (n : ℕ) (q : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    bashaFrechetLeftBC n q u v x = deriv v x - (n : ℝ) * (u x) ^ (n - 1) * q * v x := by rfl

/-- Explicit Fréchet differential of `bashaRightBC bVal`: $\beta'(u)(v)(x) = v(x)$. -/
def bashaFrechetRightBC (_u v : ℝ → ℝ) (x : ℝ) : ℝ := v x

/-- Function-level definitional equation for `bashaFrechetRightBC`. -/
theorem bashaFrechetRightBC_def (u v : ℝ → ℝ) : bashaFrechetRightBC u v = fun x : ℝ ↦ v x := by rfl

/-- Pointwise evaluation formula for `bashaFrechetRightBC`. -/
@[simp, grind =] theorem bashaFrechetRightBC_apply (u v : ℝ → ℝ) (x : ℝ) :
    bashaFrechetRightBC u v x = v x := by rfl

private lemma iteratedDeriv_two_add_smul {u v : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (t : ℝ) :
    iteratedDeriv 2 (u + t • v) x = iteratedDeriv 2 u x + t * iteratedDeriv 2 v x := by
  have hd_ev : deriv (u + t • v) =ᶠ[𝓝 x] deriv u + t • deriv v := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with y hyu hyv
    exact ((hyu.differentiableAt (by norm_num)).hasDerivAt.add
      ((hyv.differentiableAt (by norm_num)).hasDerivAt.const_mul t)).deriv
  obtain ⟨_, hu2⟩ := hasDerivAt_of_contDiffAt_two hu
  obtain ⟨_, hv2⟩ := hasDerivAt_of_contDiffAt_two hv
  have hi2 : ∀ w : ℝ → ℝ, iteratedDeriv 2 w x = deriv (deriv w) x := fun w ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hi2, hd_ev.deriv_eq]
  exact (hu2.add (hv2.const_mul t)).deriv

/-- **Exact Gateaux directional derivative of `bashaUptakeOp`**: for functions $u, v$ that are
$C^2$ at $x$, differentiating $t \mapsto \Phi(u + t v)(x)$ at $t = 0$ yields
`bashaFrechetUptakeOp n f u v x`. -/
theorem hasDerivAt_bashaUptakeOp (n : ℕ) (f : ℝ → ℝ) {u v : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    HasDerivAt (fun t : ℝ ↦ bashaUptakeOp n f (u + t • v) x)
      (bashaFrechetUptakeOp n f u v x) 0 := by
  obtain ⟨hu1, _⟩ := hasDerivAt_of_contDiffAt_two hu
  obtain ⟨hv1, _⟩ := hasDerivAt_of_contDiffAt_two hv
  have hfn : (fun t : ℝ ↦ bashaUptakeOp n f (u + t • v) x) = fun t : ℝ ↦
      (1 + (u x + t * v x) ^ n) * (iteratedDeriv 2 u x + t * iteratedDeriv 2 v x) -
        (n : ℝ) * (u x + t * v x) ^ (n - 1) *
          ((deriv u x + t * deriv v x) * (deriv u x + t * deriv v x + 1)) +
        (1 + (u x + t * v x) ^ n) ^ 2 * f x := by
    ext t
    have hd1 : deriv (u + t • v) x = deriv u x + t * deriv v x :=
      (hu1.add (hv1.const_mul t)).deriv
    simp only [bashaUptakeOp_apply, iteratedDeriv_two_add_smul hu hv t, hd1, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  rw [hfn]
  have hlin_u : HasDerivAt (fun t : ℝ ↦ u x + t * v x) (v x) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const (v x)).const_add (u x)).congr_deriv (one_mul _)
  have hlin_du : HasDerivAt (fun t : ℝ ↦ deriv u x + t * deriv v x) (deriv v x) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const (deriv v x)).const_add (deriv u x)).congr_deriv
      (one_mul _)
  have hlin_d2u : HasDerivAt (fun t : ℝ ↦ iteratedDeriv 2 u x + t * iteratedDeriv 2 v x)
      (iteratedDeriv 2 v x) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const (iteratedDeriv 2 v x)).const_add
      (iteratedDeriv 2 u x)).congr_deriv (one_mul _)
  have hpow_n : HasDerivAt (fun t : ℝ ↦ 1 + (u x + t * v x) ^ n)
      ((n : ℝ) * (u x) ^ (n - 1) * v x) 0 :=
    (((hasDerivAt_pow n (u x + (0 : ℝ) * v x)).comp (0 : ℝ) hlin_u).const_add 1).congr_deriv
      (by simp only [zero_mul, add_zero])
  have hpow_nm1 : HasDerivAt (fun t : ℝ ↦ (u x + t * v x) ^ (n - 1))
      (((n - 1 : ℕ) : ℝ) * (u x) ^ (n - 2) * v x) 0 := by
    have hc := (hasDerivAt_pow (n - 1) (u x + (0 : ℝ) * v x)).comp (0 : ℝ) hlin_u
    exact hc.congr_deriv (by simp only [zero_mul, add_zero, show n - 1 - 1 = n - 2 by omega])
  have hquad_du : HasDerivAt
      (fun t : ℝ ↦ (deriv u x + t * deriv v x) * (deriv u x + t * deriv v x + 1))
      ((2 * deriv u x + 1) * deriv v x) 0 :=
    (hlin_du.mul (hlin_du.add_const 1)).congr_deriv (by simp only [zero_mul, add_zero]; ring)
  have hterm3 : HasDerivAt (fun t : ℝ ↦ (1 + (u x + t * v x) ^ n) ^ 2 * f x)
      (2 * (1 + (u x) ^ n) * ((n : ℝ) * (u x) ^ (n - 1) * v x) * f x) 0 := by
    have hsq := (hasDerivAt_pow 2 (1 + (u x + (0 : ℝ) * v x) ^ n)).comp (0 : ℝ) hpow_n
    exact (hsq.mul_const (f x)).congr_deriv (by simp only [zero_mul, add_zero]; ring)
  refine (((hpow_n.mul hlin_d2u).sub ((hpow_nm1.const_mul (n : ℝ)).mul hquad_du)).add
    hterm3).congr_deriv ?_
  rw [bashaFrechetUptakeOp_apply]; simp only [zero_mul, add_zero]; ring

/-- **Exact Gateaux directional derivative of `bashaHomogOp`**: differentiating
$t \mapsto \Phi_0(u + t v)(x)$ at $t = 0$ yields `bashaFrechetHomogOp n u v x`. -/
theorem hasDerivAt_bashaHomogOp (n : ℕ) {u v : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    HasDerivAt (fun t : ℝ ↦ bashaHomogOp n (u + t • v) x) (bashaFrechetHomogOp n u v x) 0 := by
  simpa only [bashaUptakeOp_zero, bashaFrechetUptakeOp_zero] using
    hasDerivAt_bashaUptakeOp n 0 hu hv

/-- **Exact Gateaux directional derivative of `bashaLeftBC`**: differentiating
$t \mapsto \alpha(u + t v)(x)$ at $t = 0$ yields `bashaFrechetLeftBC n q u v x`. -/
theorem hasDerivAt_bashaLeftBC (n : ℕ) (q : ℝ) {u v : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    HasDerivAt (fun t : ℝ ↦ bashaLeftBC n q (u + t • v) x)
      (bashaFrechetLeftBC n q u v x) 0 := by
  have hfn : (fun t : ℝ ↦ bashaLeftBC n q (u + t • v) x) = fun t : ℝ ↦
      (deriv u x + t * deriv v x) - (1 + (u x + t * v x) ^ n) * q + 1 := by
    ext t
    have hd : deriv (u + t • v) x = deriv u x + t * deriv v x :=
      (hu.hasDerivAt.add (hv.hasDerivAt.const_mul t)).deriv
    simp only [bashaLeftBC_apply, hd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfn]
  have hlin_u : HasDerivAt (fun t : ℝ ↦ u x + t * v x) (v x) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const (v x)).const_add (u x)).congr_deriv (one_mul _)
  have hlin_du : HasDerivAt (fun t : ℝ ↦ deriv u x + t * deriv v x) (deriv v x) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const (deriv v x)).const_add (deriv u x)).congr_deriv
      (one_mul _)
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 + (u x + t * v x) ^ n) * q)
      ((n : ℝ) * (u x) ^ (n - 1) * v x * q) 0 :=
    ((((hasDerivAt_pow n (u x + (0 : ℝ) * v x)).comp (0 : ℝ) hlin_u).const_add 1).mul_const
      q).congr_deriv (by simp only [zero_mul, add_zero])
  exact ((hlin_du.sub hpow).add_const 1).congr_deriv (by rw [bashaFrechetLeftBC_apply]; ring)

/-- **Exact Gateaux directional derivative of `bashaRightBC`**: differentiating
$t \mapsto \beta(u + t v)(x)$ at $t = 0$ yields `bashaFrechetRightBC u v x = v x`. -/
theorem hasDerivAt_bashaRightBC (bVal : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ bashaRightBC bVal (u + t • v) x)
      (bashaFrechetRightBC u v x) 0 := by
  have hfn : (fun t : ℝ ↦ bashaRightBC bVal (u + t • v) x) = fun t ↦ (u x + t * v x) - bVal := by
    ext t; simp [bashaRightBC_apply]
  rw [hfn, bashaFrechetRightBC_apply]
  exact ((((hasDerivAt_id' (0 : ℝ)).mul_const (v x)).const_add (u x)).sub_const bVal).congr_deriv
    (one_mul _)

/-- Explicit Newton--Fréchet linearized BVP step for the Basha infiltration model on $[a, b]$. -/
def IsBashaFrechetStep (n : ℕ) (q bVal : ℝ) (f : ℝ → ℝ) (a b : ℝ) (u v : ℝ → ℝ) : Prop :=
  IsBVPSolution (fun w x ↦ bashaFrechetUptakeOp n f u w x + bashaUptakeOp n f u x)
    (fun w x ↦ bashaFrechetLeftBC n q u w x + bashaLeftBC n q u x)
    (fun w x ↦ bashaFrechetRightBC u w x + bashaRightBC bVal u x) a b v

/-- Definitional unfolding of `IsBashaFrechetStep`. -/
theorem isBashaFrechetStep_def (n : ℕ) (q bVal : ℝ) (f : ℝ → ℝ) (a b : ℝ) (u v : ℝ → ℝ) :
    IsBashaFrechetStep n q bVal f a b u v =
      IsBVPSolution (fun w x ↦ bashaFrechetUptakeOp n f u w x + bashaUptakeOp n f u x)
        (fun w x ↦ bashaFrechetLeftBC n q u w x + bashaLeftBC n q u x)
        (fun w x ↦ bashaFrechetRightBC u w x + bashaRightBC bVal u x) a b v := by rfl

/-- Logical characterization of `IsBashaFrechetStep`. -/
@[simp, grind =] theorem isBashaFrechetStep_iff (n : ℕ) (q bVal : ℝ) (f : ℝ → ℝ) (a b : ℝ)
    (u v : ℝ → ℝ) :
    IsBashaFrechetStep n q bVal f a b u v ↔
      (∀ x ∈ Set.Icc a b, bashaFrechetUptakeOp n f u v x + bashaUptakeOp n f u x = 0) ∧
      bashaFrechetLeftBC n q u v a + bashaLeftBC n q u a = 0 ∧
      bashaFrechetRightBC u v b + bashaRightBC bVal u b = 0 :=
  isBVPSolution_iff _ _ _ a b v

/-- Zero-correction consistency of the Newton--Fréchet step: $v = 0$ solves
`IsBashaFrechetStep` at $u$ on $[0, 2]$ if and only if $u$ solves the Basha BVP on $[0, 2]$. -/
theorem isBashaFrechetStep_zero_iff (n : ℕ) (q bVal : ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ) :
    IsBashaFrechetStep n q bVal f 0 2 u 0 ↔
      IsBVPSolution (bashaUptakeOp n f) (bashaLeftBC n q) (bashaRightBC bVal) 0 2 u := by
  have hd1 : deriv (0 : ℝ → ℝ) = 0 := by ext y; exact deriv_const y 0
  have hd2 : ∀ y : ℝ, iteratedDeriv 2 (0 : ℝ → ℝ) y = 0 := fun y ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact congrFun hd1 y
  rw [isBashaFrechetStep_iff, isBVPSolution_iff]
  simp [bashaFrechetUptakeOp_apply, bashaFrechetLeftBC_apply, bashaFrechetRightBC_apply, hd1, hd2]

/-- Frozen-conductivity Basha interior operator at previous iterate $u_0$ applied to $u$:
$\mathrm{Op}(u, u_0)(x) = (1 + u_0^n) u'' - n u_0^{n-1} u_0' (u' + 1) + (1 + u_0^n)^2 f$. -/
noncomputable def bashaLinearizedUptakeOp (n : ℕ) (f u₀ u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 + (u₀ x) ^ n) * iteratedDeriv 2 u x -
    (n : ℝ) * (u₀ x) ^ (n - 1) * deriv u₀ x * (deriv u x + 1) +
    (1 + (u₀ x) ^ n) ^ 2 * f x

/-- Function-level definitional equation for `bashaLinearizedUptakeOp`. -/
theorem bashaLinearizedUptakeOp_def (n : ℕ) (f u₀ u : ℝ → ℝ) :
    bashaLinearizedUptakeOp n f u₀ u = fun x : ℝ ↦
      (1 + (u₀ x) ^ n) * iteratedDeriv 2 u x -
        (n : ℝ) * (u₀ x) ^ (n - 1) * deriv u₀ x * (deriv u x + 1) +
        (1 + (u₀ x) ^ n) ^ 2 * f x := by rfl

/-- Pointwise evaluation formula for `bashaLinearizedUptakeOp`. -/
@[simp, grind =] theorem bashaLinearizedUptakeOp_apply (n : ℕ) (f u₀ u : ℝ → ℝ) (x : ℝ) :
    bashaLinearizedUptakeOp n f u₀ u x =
      (1 + (u₀ x) ^ n) * iteratedDeriv 2 u x -
        (n : ℝ) * (u₀ x) ^ (n - 1) * deriv u₀ x * (deriv u x + 1) +
        (1 + (u₀ x) ^ n) ^ 2 * f x := by rfl

/-- Exact link between `bashaLinearizedUptakeOp` and the frozen-conductivity Richards divergence
operator $\frac{\mathrm{d}}{\mathrm{d}\zeta}[K(u_0(\zeta))(u'(\zeta) + 1)] + f$. -/
theorem deriv_frozen_bashaConductivity_mul_deriv_add_one {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ)
    {u₀ u : ℝ → ℝ} {x : ℝ} (hu₀ : HasDerivAt u₀ (deriv u₀ x) x)
    (hu2 : HasDerivAt (deriv u) (iteratedDeriv 2 u x) x) (hden : 1 + (u₀ x) ^ n ≠ 0) :
    deriv (fun ζ : ℝ ↦ bashaConductivity n (u₀ ζ) * (deriv u ζ + 1)) x + f x =
      bashaLinearizedUptakeOp n f u₀ u x / (1 + (u₀ x) ^ n) ^ 2 := by
  have hK := (hasDerivAt_bashaConductivity hn hden).comp x hu₀
  have hprod : HasDerivAt (fun ζ : ℝ ↦ bashaConductivity n (u₀ ζ) * (deriv u ζ + 1))
      ((-(n : ℝ) * (u₀ x) ^ (n - 1) / (1 + (u₀ x) ^ n) ^ 2 * deriv u₀ x) * (deriv u x + 1) +
        bashaConductivity n (u₀ x) * iteratedDeriv 2 u x) x :=
    hK.mul (hu2.add_const 1)
  rw [hprod.deriv, bashaConductivity_apply, bashaLinearizedUptakeOp_apply]
  field_simp [hden]; ring

/-- Interior stabilized operator of the Basha implicit $L$-scheme:
$L (u(x) - u_0(x)) - \mathrm{Op}(u, u_0)(x)$. -/
noncomputable def bashaImplicitLOp (n : ℕ) (L : ℝ) (f u₀ u : ℝ → ℝ) (x : ℝ) : ℝ :=
  L * (u x - u₀ x) - bashaLinearizedUptakeOp n f u₀ u x

/-- Function-level definitional equation for `bashaImplicitLOp`. -/
theorem bashaImplicitLOp_def (n : ℕ) (L : ℝ) (f u₀ u : ℝ → ℝ) :
    bashaImplicitLOp n L f u₀ u =
      fun x : ℝ ↦ L * (u x - u₀ x) - bashaLinearizedUptakeOp n f u₀ u x := by rfl

/-- Pointwise evaluation formula for `bashaImplicitLOp`. -/
@[simp, grind =] theorem bashaImplicitLOp_apply (n : ℕ) (L : ℝ) (f u₀ u : ℝ → ℝ) (x : ℝ) :
    bashaImplicitLOp n L f u₀ u x =
      L * (u x - u₀ x) - bashaLinearizedUptakeOp n f u₀ u x := by rfl

/-- Frozen-conductivity left boundary operator $\alpha_L(u, u_0)(x) = u'(x) - (1 + u_0(x)^n) q + 1$
for the Basha implicit $L$-scheme. -/
noncomputable def bashaLinearizedLeftBC (n : ℕ) (q : ℝ) (u₀ u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv u x - (1 + (u₀ x) ^ n) * q + 1

/-- Function-level definitional equation for `bashaLinearizedLeftBC`. -/
theorem bashaLinearizedLeftBC_def (n : ℕ) (q : ℝ) (u₀ u : ℝ → ℝ) :
    bashaLinearizedLeftBC n q u₀ u = fun x : ℝ ↦ deriv u x - (1 + (u₀ x) ^ n) * q + 1 := by rfl

/-- Pointwise evaluation formula for `bashaLinearizedLeftBC`. -/
@[simp, grind =] theorem bashaLinearizedLeftBC_apply (n : ℕ) (q : ℝ) (u₀ u : ℝ → ℝ) (x : ℝ) :
    bashaLinearizedLeftBC n q u₀ u x = deriv u x - (1 + (u₀ x) ^ n) * q + 1 := by rfl

/-- Basha implicit $L$-scheme iteration step on $[a, b]$: given previous iterate $u_0$, the next
iterate $u$ solves $L(u - u_0) - \mathrm{Op}(u, u_0) = 0$ on $[a, b]$ with frozen-conductivity
left flux condition at $x = a$ and Dirichlet condition at $x = b$. -/
def IsBashaImplicitLStep (n : ℕ) (L q bVal : ℝ) (f : ℝ → ℝ) (a b : ℝ) (u₀ u : ℝ → ℝ) : Prop :=
  IsBVPSolution (bashaImplicitLOp n L f u₀) (bashaLinearizedLeftBC n q u₀) (bashaRightBC bVal)
    a b u

/-- Definitional unfolding of `IsBashaImplicitLStep`. -/
theorem isBashaImplicitLStep_def (n : ℕ) (L q bVal : ℝ) (f : ℝ → ℝ) (a b : ℝ) (u₀ u : ℝ → ℝ) :
    IsBashaImplicitLStep n L q bVal f a b u₀ u =
      IsBVPSolution (bashaImplicitLOp n L f u₀) (bashaLinearizedLeftBC n q u₀)
        (bashaRightBC bVal) a b u := by rfl

/-- Logical characterization of `IsBashaImplicitLStep`. -/
@[simp, grind =] theorem isBashaImplicitLStep_iff (n : ℕ) (L q bVal : ℝ) (f : ℝ → ℝ) (a b : ℝ)
    (u₀ u : ℝ → ℝ) :
    IsBashaImplicitLStep n L q bVal f a b u₀ u ↔
      (∀ x ∈ Set.Icc a b, bashaImplicitLOp n L f u₀ u x = 0) ∧
      bashaLinearizedLeftBC n q u₀ u a = 0 ∧
      bashaRightBC bVal u b = 0 :=
  isBVPSolution_iff _ _ _ a b u

/-- **Fixed-point consistency of the Basha implicit $L$-scheme on $[0, 2]$**: a stationary iterate
$u = u_0$ satisfies `IsBashaImplicitLStep` for stabilization parameter $L$ if and only if $u$ is
an exact solution of the nonlinear Basha infiltration BVP on $[0, 2]$. -/
theorem isBashaImplicitLStep_self_iff (n : ℕ) (L q bVal : ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ) :
    IsBashaImplicitLStep n L q bVal f 0 2 u u ↔
      IsBVPSolution (bashaUptakeOp n f) (bashaLeftBC n q) (bashaRightBC bVal) 0 2 u := by
  rw [isBashaImplicitLStep_iff, isBVPSolution_iff]
  refine and_congr (forall₂_congr fun x _ ↦ ?_) (and_congr Iff.rfl Iff.rfl)
  simp only [bashaImplicitLOp_apply, sub_self, mul_zero, zero_sub,
    bashaLinearizedUptakeOp_apply, bashaUptakeOp_apply, neg_eq_zero]

/-- Homogeneous specialization ($f = 0$) of `isBashaImplicitLStep_self_iff` on $[0, 2]$. -/
theorem isBashaImplicitLStep_zero_self_iff (n : ℕ) (L q bVal : ℝ) (u : ℝ → ℝ) :
    IsBashaImplicitLStep n L q bVal 0 0 2 u u ↔
      IsBVPSolution (bashaHomogOp n) (bashaLeftBC n q) (bashaRightBC bVal) 0 2 u := by
  simpa only [bashaUptakeOp_zero] using isBashaImplicitLStep_self_iff n L q bVal 0 u

/-! ### Part 4: Basha First-Integral Reduction, Quadrature Solution, and Benchmark Cases -/

private lemma eq_on_Icc_of_deriv_eq_zero {F : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt F 0 x) {x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : F x = F y := by
  have hnorm : ‖F x - F y‖ ≤ (0 : ℝ) * ‖x - y‖ :=
    (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le (fun z hz ↦ (hd z hz).differentiableAt)
      (fun z hz ↦ by rw [(hd z hz).deriv, norm_zero]) hy hx
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm

/-- **Basha first-integral reduction on $[0, 2]$**: for $n \ge 1$ and any $u : \mathbb{R} \to
\mathbb{R}$ that is $C^2$ at each point of $[0, 2]$ with $1 + u(x)^n > 0$ on $[0, 2]$, $u$ solves
the homogeneous Basha BVP on $[0, 2]$ with surface flux $q$ and right boundary value $1$ if and
only if $u(2) = 1$ and $u'(x) = q (1 + u(x)^n) - 1$ for all $x \in [0, 2]$. -/
theorem isBVPSolution_bashaHomogOp_iff_firstIntegral {n : ℕ} (hn : 1 ≤ n) (q : ℝ) {u : ℝ → ℝ}
    (hu : ∀ x ∈ Set.Icc 0 2, ContDiffAt ℝ 2 u x)
    (hpos : ∀ x ∈ Set.Icc 0 2, 0 < 1 + (u x) ^ n) :
    IsBVPSolution (bashaHomogOp n) (bashaLeftBC n q) (bashaRightBC 1) 0 2 u ↔
      u 2 = 1 ∧ ∀ x ∈ Set.Icc 0 2, deriv u x = q * (1 + (u x) ^ n) - 1 := by
  have hden : ∀ x ∈ Set.Icc 0 2, 1 + (u x) ^ n ≠ 0 := fun x hx ↦ (hpos x hx).ne'
  constructor
  · intro hsol
    rw [← bashaUptakeOp_zero n,
      isBVPSolution_bashaUptakeOp_iff_richardsFlux hn q 1 0 hu hden] at hsol
    rcases hsol with ⟨hode, hflux0, hu2⟩
    refine ⟨hu2, fun x hx ↦ ?_⟩
    let F : ℝ → ℝ := fun ζ ↦ bashaConductivity n (u ζ) * (deriv u ζ + 1)
    have hdF : ∀ z ∈ Set.Icc 0 2, HasDerivAt F 0 z := fun z hz ↦ by
      obtain ⟨hz1, hz2⟩ := hasDerivAt_of_contDiffAt_two (hu z hz)
      have hdz := hasDerivAt_bashaConductivity_mul_deriv_add_one hn hz1 hz2 (hden z hz)
      have h0 : deriv F z = 0 := (hode z hz).trans (by simp)
      exact hdz.congr_deriv (hdz.deriv.symm.trans h0)
    have hFx : F x = q := (eq_on_Icc_of_deriv_eq_zero hdF hx (by norm_num)).trans hflux0
    dsimp only [F] at hFx
    rw [bashaConductivity_apply, inv_mul_eq_div, div_eq_iff (hden x hx)] at hFx
    linarith
  · rintro ⟨hu2, hode1⟩
    rw [isBVPSolution_iff]
    refine ⟨?_, by rw [bashaLeftBC_apply, hode1 0 (by norm_num)]; ring,
      by rw [bashaRightBC_apply, hu2, sub_self]⟩
    have hcont : ContinuousOn (bashaHomogOp n u) (Set.Icc 0 2) := fun x hx ↦ by
      refine ContinuousAt.continuousWithinAt ?_
      have hcu : ContinuousAt u x := (hu x hx).continuousAt
      have hcdu : ContinuousAt (deriv u) x :=
        ((hu x hx).derivWithin (m := 1) (by norm_num)).continuousAt
      have hcd2u : ContinuousAt (iteratedDeriv 2 u) x := by
        have h2 : iteratedDeriv 2 u = deriv (deriv u) := by
          ext z; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
        rw [h2]
        exact (((hu x hx).derivWithin (m := 1) (by norm_num)).derivWithin
          (m := 0) (by norm_num)).continuousAt
      unfold bashaHomogOp; fun_prop
    have hIoo : Set.EqOn (bashaHomogOp n u) 0 (Set.Ioo 0 2) := fun x hx ↦ by
      have hxIcc : x ∈ Set.Icc (0 : ℝ) 2 := Set.Ioo_subset_Icc_self hx
      obtain ⟨hu1, hu2'⟩ := hasDerivAt_of_contDiffAt_two (hu x hxIcc)
      have hev : deriv u =ᶠ[𝓝 x] fun ζ ↦ q * (1 + (u ζ) ^ n) - 1 := by
        filter_upwards [Icc_mem_nhds hx.1 hx.2] with ζ hζ using hode1 ζ hζ
      have hrhs : HasDerivAt (fun ζ ↦ q * (1 + (u ζ) ^ n) - 1)
          (q * ((n : ℝ) * (u x) ^ (n - 1) * deriv u x)) x :=
        ((((hasDerivAt_pow n (u x)).comp x hu1).const_add 1).const_mul q |>.sub_const
          1).congr_deriv (by ring)
      have hi2 : iteratedDeriv 2 u x = q * ((n : ℝ) * (u x) ^ (n - 1) * deriv u x) :=
        hu2'.unique (hrhs.congr_of_eventuallyEq hev)
      have hq_mul : (1 + (u x) ^ n) * q = deriv u x + 1 := by linarith [hode1 x hxIcc]
      rw [bashaHomogOp_apply, hi2]
      calc (1 + (u x) ^ n) * (q * ((n : ℝ) * (u x) ^ (n - 1) * deriv u x)) -
            (n : ℝ) * (u x) ^ (n - 1) * deriv u x * (deriv u x + 1)
          = ((1 + (u x) ^ n) * q) * ((n : ℝ) * (u x) ^ (n - 1) * deriv u x) -
            (n : ℝ) * (u x) ^ (n - 1) * deriv u x * (deriv u x + 1) := by ring
        _ = 0 := by rw [hq_mul]; ring
    have hclos : Set.Icc (0 : ℝ) 2 ⊆ closure (Set.Ioo (0 : ℝ) 2) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 2)]
    exact hIoo.of_subset_closure hcont continuousOn_const Set.Ioo_subset_Icc_self hclos

/-- Equilibrium potential $u_{\mathrm{eq}}(n, q) = (q^{-1} - 1)^{1/n}$ balancing drainage and
surface flux $q$. -/
noncomputable def bashaEquilibrium (n : ℕ) (q : ℝ) : ℝ := (q⁻¹ - 1) ^ ((n : ℝ)⁻¹)

/-- Function-level definitional equation for `bashaEquilibrium`. -/
theorem bashaEquilibrium_def (n : ℕ) :
    bashaEquilibrium n = fun q : ℝ ↦ (q⁻¹ - 1) ^ ((n : ℝ)⁻¹) := by rfl

/-- Pointwise evaluation formula for `bashaEquilibrium`. -/
@[simp, grind =] theorem bashaEquilibrium_apply (n : ℕ) (q : ℝ) :
    bashaEquilibrium n q = (q⁻¹ - 1) ^ ((n : ℝ)⁻¹) := by rfl

/-- For $n \ge 1$ and $0 < q < 1 / 2$, `1 < bashaEquilibrium n q`. -/
theorem one_lt_bashaEquilibrium {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    1 < bashaEquilibrium n q := by
  rw [bashaEquilibrium_apply]
  have hqinv : 2 < q⁻¹ := by have h := inv_strictAnti₀ hq0 hq1; norm_num at h; exact h
  exact Real.one_lt_rpow (by linarith) (inv_pos.mpr (Nat.cast_pos.mpr hn))

/-- Exact power identity $u_{\mathrm{eq}}(n, q)^n = q^{-1} - 1$ for $n \ge 1$ and $0 < q \le 1$. -/
theorem bashaEquilibrium_pow {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (bashaEquilibrium n q) ^ n = q⁻¹ - 1 := by
  rw [bashaEquilibrium_apply, ← Real.rpow_natCast]
  have hbase : 0 ≤ q⁻¹ - 1 := sub_nonneg.mpr (one_le_inv₀ hq0 |>.mpr hq1)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  rw [← Real.rpow_mul hbase, inv_mul_cancel₀ hn0, Real.rpow_one]

/-- Exact factorization $1 - q (1 + s^n) = q (u_{\mathrm{eq}}^n - s^n)$ for $n \ge 1$ and
$0 < q \le 1$. -/
theorem one_sub_mul_one_add_pow_eq {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (s : ℝ) : 1 - q * (1 + s ^ n) = q * ((bashaEquilibrium n q) ^ n - s ^ n) := by
  rw [bashaEquilibrium_pow hn hq0 hq1]; field_simp [hq0.ne']; ring

/-- Nonnegativity $0 \le 1 - q (1 + s^n)$ on $[1, u_{\mathrm{eq}}]$ for $n \ge 1$ and
$0 < q < 1 / 2$. -/
theorem one_sub_mul_one_add_pow_nonneg {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1 / 2) {s : ℝ} (hs : s ∈ Set.Icc 1 (bashaEquilibrium n q)) :
    0 ≤ 1 - q * (1 + s ^ n) := by
  rw [one_sub_mul_one_add_pow_eq hn hq0 (by linarith)]
  exact mul_nonneg hq0.le (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith [hs.1]) hs.2 n))

/-- Strict positivity $0 < 1 - q (1 + s^n)$ on $[0, u_{\mathrm{eq}})$ for $n \ge 1$ and
$0 < q < 1 / 2$. -/
theorem one_sub_mul_one_add_pow_pos_of_Ico_zero {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1 / 2) {s : ℝ} (hs : s ∈ Set.Ico 0 (bashaEquilibrium n q)) :
    0 < 1 - q * (1 + s ^ n) := by
  rw [one_sub_mul_one_add_pow_eq hn hq0 (by linarith)]
  exact mul_pos hq0 (sub_pos.mpr (pow_lt_pow_left₀ hs.2 hs.1 (Nat.pos_iff_ne_zero.mp hn)))

/-- Strict positivity $0 < 1 - q (1 + s^n)$ on $[1, u_{\mathrm{eq}})$ for $n \ge 1$ and
$0 < q < 1 / 2$. -/
theorem one_sub_mul_one_add_pow_pos {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1 / 2) {s : ℝ} (hs : s ∈ Set.Ico 1 (bashaEquilibrium n q)) :
    0 < 1 - q * (1 + s ^ n) :=
  one_sub_mul_one_add_pow_pos_of_Ico_zero hn hq0 hq1 ⟨by linarith [hs.1], hs.2⟩

/-- Separation-of-variables quadrature integral
$I_{n,q}(u) = \int_1^u (1 - q (1 + s^n))^{-1}\,\mathrm{d}s$. -/
noncomputable def bashaQuadrature (n : ℕ) (q u : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..u, (1 - q * (1 + s ^ n))⁻¹

/-- Function-level definitional equation for `bashaQuadrature`. -/
theorem bashaQuadrature_def (n : ℕ) (q : ℝ) :
    bashaQuadrature n q = fun u : ℝ ↦ ∫ s in (1 : ℝ)..u, (1 - q * (1 + s ^ n))⁻¹ := by rfl

/-- Pointwise evaluation formula for `bashaQuadrature`. -/
@[simp, grind =] theorem bashaQuadrature_apply (n : ℕ) (q u : ℝ) :
    bashaQuadrature n q u = ∫ s in (1 : ℝ)..u, (1 - q * (1 + s ^ n))⁻¹ := by rfl

/-- At the right boundary value $u = 1$, `bashaQuadrature n q 1 = 0`. -/
theorem bashaQuadrature_one (n : ℕ) (q : ℝ) : bashaQuadrature n q 1 = 0 := by
  simp

/-- Explicit upper potential bracket $u_{\max}(n, q) < u_{\mathrm{eq}}(n, q)$ ensuring
`bashaQuadrature n q (bashaUpperBracket n q) ≥ 3 > 2`. -/
noncomputable def bashaUpperBracket (n : ℕ) (q : ℝ) : ℝ :=
  let uEq := bashaEquilibrium n q
  uEq - (uEq - 1) * Real.exp (-3 * (q * (n : ℝ) * uEq ^ (n - 1)))

/-- Definitional formula for `bashaUpperBracket`. -/
theorem bashaUpperBracket_def (n : ℕ) (q : ℝ) :
    bashaUpperBracket n q =
      bashaEquilibrium n q -
        (bashaEquilibrium n q - 1) *
          Real.exp (-3 * (q * (n : ℝ) * (bashaEquilibrium n q) ^ (n - 1))) := by rfl

/-- Pointwise evaluation formula for `bashaUpperBracket`. -/
@[simp, grind =] theorem bashaUpperBracket_apply (n : ℕ) (q : ℝ) :
    bashaUpperBracket n q =
      bashaEquilibrium n q -
        (bashaEquilibrium n q - 1) *
          Real.exp (-3 * (q * (n : ℝ) * (bashaEquilibrium n q) ^ (n - 1))) := by rfl

private lemma pow_sub_pow_le_mul_sub (n : ℕ) {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) :
    a ^ n - b ^ n ≤ (n : ℝ) * a ^ (n - 1) * (a - b) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have ha0 : 0 ≤ a := hb0.trans hba
      have hsub : 0 ≤ a - b := sub_nonneg.mpr hba
      have h1 : a ^ (k + 1) - b ^ (k + 1) = a ^ k * (a - b) + b * (a ^ k - b ^ k) := by ring
      have h2 : b * (a ^ k - b ^ k) ≤ a * ((k : ℝ) * a ^ (k - 1) * (a - b)) :=
        (mul_le_mul_of_nonneg_left ih hb0).trans (mul_le_mul_of_nonneg_right hba (by positivity))
      have hak : a * a ^ (k - 1) = a ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)]
      have h3 : a * ((k : ℝ) * a ^ (k - 1) * (a - b)) = (k : ℝ) * a ^ k * (a - b) := by
        calc a * ((k : ℝ) * a ^ (k - 1) * (a - b))
            = (k : ℝ) * (a * a ^ (k - 1)) * (a - b) := by ring
          _ = (k : ℝ) * a ^ k * (a - b) := by rw [hak]
      rw [h1, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; linarith

/-- Logarithmic lower bound on `bashaQuadrature` for $u \in [1, u_{\mathrm{eq}})$ with guarded
strictly positive logarithm argument $(u_{\mathrm{eq}} - 1) / (u_{\mathrm{eq}} - u) > 0$. -/
theorem bashaQuadrature_ge_log {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {u : ℝ} (hu : u ∈ Set.Ico 1 (bashaEquilibrium n q)) :
    let uEq := bashaEquilibrium n q
    0 < (uEq - 1) / (uEq - u) ∧
      (q * (n : ℝ) * uEq ^ (n - 1))⁻¹ * Real.log ((uEq - 1) / (uEq - u)) ≤
        bashaQuadrature n q u := by
  intro uEq
  have huEq1 : 1 < uEq := one_lt_bashaEquilibrium hn hq0 hq1
  have huEq_pos : 0 < uEq := zero_lt_one.trans huEq1
  have hnum_pos : 0 < uEq - 1 := sub_pos.mpr huEq1
  have hden_pos : 0 < uEq - u := sub_pos.mpr hu.2
  refine ⟨div_pos hnum_pos hden_pos, ?_⟩
  set M : ℝ := q * (n : ℝ) * uEq ^ (n - 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hsub_pos : ∀ s ∈ Set.Icc 1 u, 0 < uEq - s := fun s hs ↦ by linarith [hs.2, hu.2]
  have hint_pos : ∀ s ∈ Set.Icc 1 u, 0 < 1 - q * (1 + s ^ n) := fun s hs ↦
    one_sub_mul_one_add_pow_pos hn hq0 hq1 ⟨hs.1, hs.2.trans_lt hu.2⟩
  have hpt : ∀ s ∈ Set.Icc 1 u, M⁻¹ * (uEq - s)⁻¹ ≤ (1 - q * (1 + s ^ n))⁻¹ := fun s hs ↦ by
    have h1 : 1 - q * (1 + s ^ n) ≤ M * (uEq - s) := by
      rw [one_sub_mul_one_add_pow_eq hn hq0 (by linarith)]
      dsimp only [M, uEq]
      have hp := pow_sub_pow_le_mul_sub n (by linarith [hs.1]) (hs.2.trans hu.2.le)
      exact (mul_le_mul_of_nonneg_left hp hq0.le).trans_eq (by ring)
    rw [← mul_inv]; exact inv_anti₀ (hint_pos s hs) h1
  have hci1 : ContinuousOn (fun s : ℝ ↦ M⁻¹ * (uEq - s)⁻¹) (Set.uIcc 1 u) := by
    rw [Set.uIcc_of_le hu.1]
    exact continuousOn_const.mul
      ((continuousOn_const.sub continuousOn_id).inv₀ fun s hs ↦ (hsub_pos s hs).ne')
  have hci2 : ContinuousOn (fun s : ℝ ↦ (1 - q * (1 + s ^ n))⁻¹) (Set.uIcc 1 u) := by
    rw [Set.uIcc_of_le hu.1]
    exact (continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_const.add (continuousOn_id.pow n)))).inv₀ fun s hs ↦ (hint_pos s hs).ne'
  have hmono : (∫ s in (1 : ℝ)..u, M⁻¹ * (uEq - s)⁻¹) ≤ bashaQuadrature n q u :=
    intervalIntegral.integral_mono_on hu.1 hci1.intervalIntegrable hci2.intervalIntegrable hpt
  let G : ℝ → ℝ := fun s ↦ -(M⁻¹ * Real.log (uEq - s))
  have hdG : ∀ s ∈ Set.uIcc 1 u, HasDerivAt G (M⁻¹ * (uEq - s)⁻¹) s := by
    rw [Set.uIcc_of_le hu.1]
    intro s hs
    have hds : HasDerivAt (fun z : ℝ ↦ uEq - z) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub uEq
    exact (((hds.log (hsub_pos s hs).ne').const_mul M⁻¹).neg).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdG hci1.intervalIntegrable
  have hval : G u - G 1 = M⁻¹ * Real.log ((uEq - 1) / (uEq - u)) := by
    dsimp only [G]; rw [Real.log_div hnum_pos.ne' hden_pos.ne']; ring
  linarith

/-- For $n \ge 1$ and $0 < q < 1 / 2$, `bashaUpperBracket n q ∈ (1, uEq)` and
`3 ≤ bashaQuadrature n q (bashaUpperBracket n q)`. -/
theorem bashaUpperBracket_mem_Ioo_and_quadrature_ge_three {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    bashaUpperBracket n q ∈ Set.Ioo 1 (bashaEquilibrium n q) ∧
      3 ≤ bashaQuadrature n q (bashaUpperBracket n q) := by
  set uEq := bashaEquilibrium n q
  have huEq1 : 1 < uEq := one_lt_bashaEquilibrium hn hq0 hq1
  have huEq_pos : 0 < uEq := zero_lt_one.trans huEq1
  have hsub1 : 0 < uEq - 1 := sub_pos.mpr huEq1
  set M : ℝ := q * (n : ℝ) * uEq ^ (n - 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hexp_lt : Real.exp (-3 * M) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hprod_lt : (uEq - 1) * Real.exp (-3 * M) < uEq - 1 := mul_lt_of_lt_one_right hsub1 hexp_lt
  have hprod_pos : 0 < (uEq - 1) * Real.exp (-3 * M) := mul_pos hsub1 (Real.exp_pos _)
  have hmem : bashaUpperBracket n q ∈ Set.Ioo 1 uEq := by
    rw [bashaUpperBracket_apply]; exact ⟨by linarith, by linarith⟩
  refine ⟨hmem, ?_⟩
  have hge := (bashaQuadrature_ge_log hn hq0 hq1 ⟨hmem.1.le, hmem.2⟩).2
  have hdiff : uEq - bashaUpperBracket n q = (uEq - 1) * Real.exp (-3 * M) := by
    rw [bashaUpperBracket_apply]; ring
  have hratio : (uEq - 1) / (uEq - bashaUpperBracket n q) = Real.exp (3 * M) := by
    rw [hdiff]
    calc (uEq - 1) / ((uEq - 1) * Real.exp (-3 * M))
        = (Real.exp (-3 * M))⁻¹ := by field_simp [hsub1.ne']
      _ = Real.exp (3 * M) := by rw [← Real.exp_neg, show -(-3 * M) = 3 * M by ring]
  rw [hratio, Real.log_exp] at hge
  have h3 : M⁻¹ * (3 * M) = 3 := by field_simp [hM_pos.ne']
  linarith

/-- Lower bracket at $u = 1 / 2$: `bashaQuadrature n q (1 / 2) ≤ -(1 / 2)` for $n \ge 1$ and
$0 < q < 1 / 2$. -/
theorem bashaQuadrature_half_le {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    bashaQuadrature n q (1 / 2) ≤ -(1 / 2) := by
  have huEq1 : 1 < bashaEquilibrium n q := one_lt_bashaEquilibrium hn hq0 hq1
  rw [bashaQuadrature_apply, intervalIntegral.integral_symm]
  have hint_pos : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, 0 < 1 - q * (1 + s ^ n) := fun s hs ↦
    one_sub_mul_one_add_pow_pos_of_Ico_zero hn hq0 hq1 ⟨by linarith [hs.1], hs.2.trans_lt huEq1⟩
  have hpt : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, (1 : ℝ) ≤ (1 - q * (1 + s ^ n))⁻¹ := fun s hs ↦ by
    have hs0 : 0 ≤ s := by linarith [hs.1]
    have hnn : 0 ≤ q * (1 + s ^ n) := by positivity
    exact one_le_inv₀ (hint_pos s hs) |>.mpr (by linarith)
  have hci : ContinuousOn (fun s : ℝ ↦ (1 - q * (1 + s ^ n))⁻¹) (Set.uIcc (1 / 2 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact (continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_const.add (continuousOn_id.pow n)))).inv₀ fun s hs ↦ (hint_pos s hs).ne'
  have hmono : (∫ _s in (1 / 2 : ℝ)..1, (1 : ℝ)) ≤
      ∫ s in (1 / 2 : ℝ)..1, (1 - q * (1 + s ^ n))⁻¹ :=
    intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      hci.intervalIntegrable hpt
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
  linarith

/-- On $(0, u_{\mathrm{eq}})$, `bashaQuadrature n q` has strict derivative
$(1 - q (1 + u^n))^{-1} > 0$. -/
theorem hasStrictDerivAt_bashaQuadrature {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1 / 2) {u : ℝ} (hu : u ∈ Set.Ioo 0 (bashaEquilibrium n q)) :
    HasStrictDerivAt (bashaQuadrature n q) ((1 - q * (1 + u ^ n))⁻¹) u := by
  set I := Set.Ioo (0 : ℝ) (bashaEquilibrium n q)
  have h1_mem : (1 : ℝ) ∈ I := ⟨zero_lt_one, one_lt_bashaEquilibrium hn hq0 hq1⟩
  have hsub_I : Set.uIcc 1 u ⊆ I := (convex_Ioo 0 _).ordConnected.uIcc_subset h1_mem hu
  have hg_pos : ∀ s ∈ I, 0 < 1 - q * (1 + s ^ n) := fun s hs ↦
    one_sub_mul_one_add_pow_pos_of_Ico_zero hn hq0 hq1 ⟨hs.1.le, hs.2⟩
  let g : ℝ → ℝ := fun s ↦ (1 - q * (1 + s ^ n))⁻¹
  have hg_cont : ContinuousOn g I :=
    (continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_const.add (continuousOn_id.pow n)))).inv₀ fun s hs ↦ (hg_pos s hs).ne'
  exact intervalIntegral.integral_hasStrictDerivAt_right
    (hg_cont.mono hsub_I).intervalIntegrable
    (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo u hu)
    (hg_cont.continuousAt (isOpen_Ioo.mem_nhds hu))

/-- `bashaQuadrature n q` is $C^\infty$ (`ContDiffOn ℝ ∞`) on $(0, u_{\mathrm{eq}})$ for $n \ge 1$
and $0 < q < 1 / 2$. -/
theorem contDiffOn_bashaQuadrature {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1 / 2) :
    ContDiffOn ℝ ∞ (bashaQuadrature n q) (Set.Ioo 0 (bashaEquilibrium n q)) := by
  set I := Set.Ioo (0 : ℝ) (bashaEquilibrium n q)
  have hg_pos : ∀ s ∈ I, 0 < 1 - q * (1 + s ^ n) := fun s hs ↦
    one_sub_mul_one_add_pow_pos_of_Ico_zero hn hq0 hq1 ⟨hs.1.le, hs.2⟩
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · exact (hasStrictDerivAt_bashaQuadrature hn hq0 hq1
      hu).hasDerivAt.differentiableAt.differentiableWithinAt
  · have hg_cd : ContDiffOn ℝ ∞ (fun u : ℝ ↦ (1 - q * (1 + u ^ n))⁻¹) I :=
      (contDiffOn_const.sub (contDiffOn_const.mul
        (contDiffOn_const.add (contDiffOn_id.pow n)))).inv fun u hu ↦ (hg_pos u hu).ne'
    exact hg_cd.congr fun u hu ↦ (hasStrictDerivAt_bashaQuadrature hn hq0 hq1 hu).hasDerivAt.deriv

/-- `bashaQuadrature n q` is strictly increasing on $(0, u_{\mathrm{eq}})$ for $n \ge 1$ and
$0 < q < 1 / 2$. -/
theorem strictMonoOn_bashaQuadrature {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1 / 2) :
    StrictMonoOn (bashaQuadrature n q) (Set.Ioo 0 (bashaEquilibrium n q)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 _)
    (contDiffOn_bashaQuadrature hn hq0 hq1).continuousOn fun u hu ↦ ?_
  rw [interior_Ioo] at hu
  rw [(hasStrictDerivAt_bashaQuadrature hn hq0 hq1 hu).hasDerivAt.deriv]
  exact inv_pos.mpr (one_sub_mul_one_add_pow_pos_of_Ico_zero hn hq0 hq1 ⟨hu.1.le, hu.2⟩)

/-- Exact solution $u_{n,q}(x)$ of the homogeneous Basha infiltration BVP on $[0, 2]$, defined via
the domain-restricted inverse of `bashaQuadrature n q` on $(0, u_{\mathrm{eq}})$ at $2 - x$. -/
noncomputable def bashaExactSol (n : ℕ) (q : ℝ) (x : ℝ) : ℝ :=
  Function.invFunOn (bashaQuadrature n q) (Set.Ioo 0 (bashaEquilibrium n q)) (2 - x)

/-- Definitional formula for `bashaExactSol`. -/
theorem bashaExactSol_def (n : ℕ) (q : ℝ) (x : ℝ) :
    bashaExactSol n q x =
      Function.invFunOn (bashaQuadrature n q) (Set.Ioo 0 (bashaEquilibrium n q)) (2 - x) := by rfl

/-- Pointwise evaluation formula for `bashaExactSol`. -/
@[simp, grind =] theorem bashaExactSol_apply (n : ℕ) (q : ℝ) (x : ℝ) :
    bashaExactSol n q x =
      Function.invFunOn (bashaQuadrature n q) (Set.Ioo 0 (bashaEquilibrium n q)) (2 - x) := by rfl

/-- Unique characterization of `bashaExactSol n q x`: any $u \in (0, u_{\mathrm{eq}})$ with
`bashaQuadrature n q u = 2 - x` equals `bashaExactSol n q x`. -/
theorem bashaExactSol_eq_of_quadrature {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1 / 2) {x u : ℝ} (hu : u ∈ Set.Ioo 0 (bashaEquilibrium n q))
    (hq_eq : bashaQuadrature n q u = 2 - x) :
    bashaExactSol n q x = u := by
  rw [bashaExactSol_apply, ← hq_eq]
  exact (strictMonoOn_bashaQuadrature hn hq0 hq1).injOn.leftInvOn_invFunOn hu

/-- On $(-1, 5 / 2) \supset [0, 2]$, `bashaExactSol n q x` lies in
$[1 / 2, u_{\max}] \subset (0, u_{\mathrm{eq}})$ and satisfies
`bashaQuadrature n q (bashaExactSol n q x) = 2 - x`. -/
theorem bashaExactSol_mem_and_quadrature {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1 / 2) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) (5 / 2)) :
    bashaExactSol n q x ∈ Set.Icc (1 / 2 : ℝ) (bashaUpperBracket n q) ∧
      bashaExactSol n q x ∈ Set.Ioo (0 : ℝ) (bashaEquilibrium n q) ∧
      bashaQuadrature n q (bashaExactSol n q x) = 2 - x := by
  obtain ⟨hbr_mem, hbr_ge⟩ := bashaUpperBracket_mem_Ioo_and_quadrature_ge_three hn hq0 hq1
  have hhalf_le := bashaQuadrature_half_le hn hq0 hq1
  have hle_br : (1 / 2 : ℝ) ≤ bashaUpperBracket n q := by linarith [hbr_mem.1]
  have hsub_I : Set.Icc (1 / 2 : ℝ) (bashaUpperBracket n q) ⊆
      Set.Ioo (0 : ℝ) (bashaEquilibrium n q) := fun w hw ↦
    ⟨by linarith [hw.1], hw.2.trans_lt hbr_mem.2⟩
  have hcont_sub : ContinuousOn (bashaQuadrature n q)
      (Set.Icc (1 / 2 : ℝ) (bashaUpperBracket n q)) :=
    (contDiffOn_bashaQuadrature hn hq0 hq1).continuousOn.mono hsub_I
  have hy_mem : 2 - x ∈
      Set.Icc (bashaQuadrature n q (1 / 2)) (bashaQuadrature n q (bashaUpperBracket n q)) :=
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨u, hu_Icc, hu_eq⟩ := intermediate_value_Icc hle_br hcont_sub hy_mem
  have hu_Ioo := hsub_I hu_Icc
  have hsol_eq := bashaExactSol_eq_of_quadrature hn hq0 hq1 hu_Ioo hu_eq
  exact ⟨hsol_eq ▸ hu_Icc, hsol_eq ▸ hu_Ioo, hsol_eq ▸ hu_eq⟩

/-- At the right endpoint $x = 2$, `bashaExactSol n q 2 = 1`. -/
theorem bashaExactSol_two {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    bashaExactSol n q 2 = 1 :=
  bashaExactSol_eq_of_quadrature hn hq0 hq1 ⟨zero_lt_one, one_lt_bashaEquilibrium hn hq0 hq1⟩
    (by simp)

/-- On $(-1, 5 / 2)$ (and hence at every point of $[0, 2]$), `bashaExactSol n q` is $C^\infty$
(`ContDiffAt ℝ ∞`). -/
theorem contDiffAt_bashaExactSol {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) (5 / 2)) :
    ContDiffAt ℝ ∞ (bashaExactSol n q) x := by
  obtain ⟨_, hu₀_mem, hu₀_eq⟩ := bashaExactSol_mem_and_quadrature hn hq0 hq1 hx
  set u₀ := bashaExactSol n q x
  have hf_cd : ContDiffAt ℝ ∞ (bashaQuadrature n q) u₀ :=
    (contDiffOn_bashaQuadrature hn hq0 hq1).contDiffAt (isOpen_Ioo.mem_nhds hu₀_mem)
  have hf_pos : 0 < 1 - q * (1 + u₀ ^ n) :=
    one_sub_mul_one_add_pow_pos_of_Ico_zero hn hq0 hq1 ⟨hu₀_mem.1.le, hu₀_mem.2⟩
  have hf_ne : (1 - q * (1 + u₀ ^ n))⁻¹ ≠ 0 := inv_ne_zero hf_pos.ne'
  have hf_sd := hasStrictDerivAt_bashaQuadrature hn hq0 hq1 hu₀_mem
  have hf_fd := (hf_sd.hasStrictFDerivAt_equiv hf_ne).hasFDerivAt
  have hn_top : (∞ : ℕ∞ω) ≠ 0 := by simp
  let locInv : ℝ → ℝ := hf_cd.localInverse hf_fd hn_top
  have hloc_cd : ContDiffAt ℝ ∞ locInv (bashaQuadrature n q u₀) :=
    hf_cd.to_localInverse hf_fd hn_top
  have hloc_val : locInv (bashaQuadrature n q u₀) = u₀ :=
    hf_cd.localInverse_apply_image hf_fd hn_top
  have hloc_rinv : ∀ᶠ y in 𝓝 (bashaQuadrature n q u₀), bashaQuadrature n q (locInv y) = y :=
    (hf_cd.hasStrictFDerivAt hf_fd hn_top).eventually_right_inverse
  have hloc_in_I : ∀ᶠ y in 𝓝 (bashaQuadrature n q u₀),
      locInv y ∈ Set.Ioo (0 : ℝ) (bashaEquilibrium n q) :=
    hloc_cd.continuousAt.eventually (hloc_val.symm ▸ isOpen_Ioo.mem_nhds hu₀_mem)
  have hsub_cont : ContinuousAt (fun z : ℝ ↦ 2 - z) x :=
    (continuous_const.sub continuous_id).continuousAt
  have hev_eq : bashaExactSol n q =ᶠ[𝓝 x] fun z : ℝ ↦ locInv (2 - z) := by
    have hboth := hloc_rinv.and hloc_in_I
    rw [hu₀_eq] at hboth
    filter_upwards [hsub_cont.eventually hboth] with z ⟨hz_eq, hz_mem⟩
    exact bashaExactSol_eq_of_quadrature hn hq0 hq1 hz_mem hz_eq
  have hloc_cd' : ContDiffAt ℝ ∞ locInv (2 - x) := hu₀_eq ▸ hloc_cd
  exact (hloc_cd'.comp x (contDiffAt_const.sub contDiffAt_id)).congr_of_eventuallyEq hev_eq

/-- Exact first-order ODE satisfied by `bashaExactSol n q` on $(-1, 5 / 2)$:
$u'(x) = q (1 + u(x)^n) - 1$. -/
theorem hasDerivAt_bashaExactSol {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) (5 / 2)) :
    HasDerivAt (bashaExactSol n q) (q * (1 + (bashaExactSol n q x) ^ n) - 1) x := by
  have hd_u : HasDerivAt (bashaExactSol n q) (deriv (bashaExactSol n q) x) x :=
    ((contDiffAt_bashaExactSol hn hq0 hq1 hx).differentiableAt (by simp)).hasDerivAt
  obtain ⟨_, hu₀_mem, _⟩ := bashaExactSol_mem_and_quadrature hn hq0 hq1 hx
  have hf_pos : 0 < 1 - q * (1 + (bashaExactSol n q x) ^ n) :=
    one_sub_mul_one_add_pow_pos_of_Ico_zero hn hq0 hq1 ⟨hu₀_mem.1.le, hu₀_mem.2⟩
  have hchain := (hasStrictDerivAt_bashaQuadrature hn hq0 hq1 hu₀_mem).hasDerivAt.comp x hd_u
  have hev : (fun z : ℝ ↦ 2 - z) =ᶠ[𝓝 x] bashaQuadrature n q ∘ bashaExactSol n q := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    exact (bashaExactSol_mem_and_quadrature hn hq0 hq1 hz).2.2.symm
  have hrhs : HasDerivAt (fun z : ℝ ↦ 2 - z) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 2
  have heq : (1 - q * (1 + (bashaExactSol n q x) ^ n))⁻¹ * deriv (bashaExactSol n q) x = -1 :=
    (hchain.congr_of_eventuallyEq hev).unique hrhs
  rw [inv_mul_eq_div, div_eq_iff hf_pos.ne'] at heq
  exact hd_u.congr_deriv (by linarith)

/-- `bashaExactSol n q` is strictly decreasing on $[0, 2]$ for $n \ge 1$ and $0 < q < 1 / 2$. -/
theorem strictAntiOn_bashaExactSol {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1 / 2) : StrictAntiOn (bashaExactSol n q) (Set.Icc 0 2) := by
  have hsub : Set.Icc (0 : ℝ) 2 ⊆ Set.Ioo (-1 : ℝ) (5 / 2) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont : ContinuousOn (bashaExactSol n q) (Set.Icc 0 2) := fun x hx ↦
    (contDiffAt_bashaExactSol hn hq0 hq1 (hsub hx)).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 2) hcont fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx' : x ∈ Set.Ioo (-1 : ℝ) (5 / 2) := hsub (Set.Ioo_subset_Icc_self hx)
  rw [(hasDerivAt_bashaExactSol hn hq0 hq1 hx').deriv]
  obtain ⟨_, hu_mem, _⟩ := bashaExactSol_mem_and_quadrature hn hq0 hq1 hx'
  linarith [one_sub_mul_one_add_pow_pos_of_Ico_zero hn hq0 hq1 ⟨hu_mem.1.le, hu_mem.2⟩]

/-- Pointwise potential bounds $1 \le u_{n,q}(x) < u_{\mathrm{eq}}(n, q)$ on $[0, 2]$ for $n \ge 1$
and $0 < q < 1 / 2$. -/
theorem bashaExactSol_bounds_on_Icc {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1 / 2) {x : ℝ} (hx : x ∈ Set.Icc 0 2) :
    1 ≤ bashaExactSol n q x ∧ bashaExactSol n q x < bashaEquilibrium n q := by
  have h2 := bashaExactSol_two hn hq0 hq1
  have hlo : 1 ≤ bashaExactSol n q x := by
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact h2.ge
    · exact h2 ▸ (strictAntiOn_bashaExactSol hn hq0 hq1 hx (by norm_num) hlt).le
  have hx' : x ∈ Set.Ioo (-1 : ℝ) (5 / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact ⟨hlo, (bashaExactSol_mem_and_quadrature hn hq0 hq1 hx').2.1.2⟩

/-- **Existence of an exact $C^\infty$ Basha infiltration solution on $[0, 2]$**: for every
$n \ge 1$ and $0 < q < 1 / 2$, `bashaExactSol n q` solves the homogeneous Basha BVP on $[0, 2]$. -/
theorem isBVPSolution_bashaExactSol {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1 / 2) :
    IsBVPSolution (bashaHomogOp n) (bashaLeftBC n q) (bashaRightBC 1) 0 2 (bashaExactSol n q) := by
  have hcd2 : ∀ x ∈ Set.Icc (0 : ℝ) 2, ContDiffAt ℝ 2 (bashaExactSol n q) x := fun x hx ↦
    (contDiffAt_bashaExactSol hn hq0 hq1 ⟨by linarith [hx.1], by linarith [hx.2]⟩).of_le (by simp)
  have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 2, 0 < 1 + (bashaExactSol n q x) ^ n := fun x hx ↦ by
    have h0 : 0 ≤ bashaExactSol n q x := by linarith [(bashaExactSol_bounds_on_Icc hn hq0 hq1 hx).1]
    positivity
  rw [isBVPSolution_bashaHomogOp_iff_firstIntegral hn q hcd2 hpos]
  exact ⟨bashaExactSol_two hn hq0 hq1, fun x hx ↦
    (hasDerivAt_bashaExactSol hn hq0 hq1 ⟨by linarith [hx.1], by linarith [hx.2]⟩).deriv⟩

/-- **Uniqueness of the homogeneous Basha BVP solution on $[0, 2]$**: for $n \ge 1$ and
$0 < q < 1 / 2$, every function $u : \mathbb{R} \to \mathbb{R}$ that is $C^2$ at each point of
$[0, 2]$ with $1 + u(x)^n > 0$ on $[0, 2]$ and solves the homogeneous Basha BVP coincides with
`bashaExactSol n q` everywhere on $[0, 2]$. -/
theorem eqOn_bashaExactSol_of_isBVPSolution {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1 / 2) {u : ℝ → ℝ} (hu : ∀ x ∈ Set.Icc 0 2, ContDiffAt ℝ 2 u x)
    (hpos : ∀ x ∈ Set.Icc 0 2, 0 < 1 + (u x) ^ n)
    (hsol : IsBVPSolution (bashaHomogOp n) (bashaLeftBC n q) (bashaRightBC 1) 0 2 u) :
    Set.EqOn u (bashaExactSol n q) (Set.Icc 0 2) := by
  obtain ⟨hu2, hode⟩ := (isBVPSolution_bashaHomogOp_iff_firstIntegral hn q hu hpos).mp hsol
  have hu_cont : ContinuousOn u (Set.Icc 0 2) := fun x hx ↦
    (hu x hx).continuousAt.continuousWithinAt
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min 2 t)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc (0 : ℝ) 2 := fun t ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_id : ∀ t ∈ Set.Icc (0 : ℝ) 2, clamp t = t := fun t ht ↦ by
    dsimp only [clamp]; rw [min_eq_right ht.2, max_eq_right ht.1]
  let h_ext : ℝ → ℝ := fun t ↦ q * (n : ℝ) * (u (clamp t)) ^ (n - 1)
  have hh_cont : Continuous h_ext :=
    continuous_const.mul
      ((hu_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        hclamp_mem).pow (n - 1))
  let H : ℝ → ℝ := fun x ↦ ∫ t in (2 : ℝ)..x, h_ext t
  let g : ℝ → ℝ := fun x ↦ 1 - q * (1 + (u x) ^ n)
  let Φ : ℝ → ℝ := fun x ↦ g x * Real.exp (-H x)
  have hdΦ : ∀ x ∈ Set.Icc (0 : ℝ) 2, HasDerivAt Φ 0 x := fun x hx ↦ by
    obtain ⟨hu1, _⟩ := hasDerivAt_of_contDiffAt_two (hu x hx)
    have hdg : HasDerivAt g (h_ext x * g x) x := by
      have hd1 := ((((hasDerivAt_pow n (u x)).comp x hu1).const_add 1).const_mul q).const_sub 1
      refine hd1.congr_deriv ?_
      dsimp only [h_ext, g]; rw [hclamp_id x hx, hode x hx]; ring
    have hdH : HasDerivAt H (h_ext x) x := (hh_cont.integral_hasStrictDerivAt 2 x).hasDerivAt
    have hdexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-H z)) (-h_ext x * Real.exp (-H x)) x :=
      hdH.neg.exp.congr_deriv (by simp only [Pi.neg_apply]; ring)
    exact (hdg.mul hdexp).congr_deriv (by ring)
  have hg_pos : ∀ x ∈ Set.Icc (0 : ℝ) 2, 0 < g x := fun x hx ↦ by
    have hΦ_eq : Φ x = Φ 2 := eq_on_Icc_of_deriv_eq_zero hdΦ hx (by norm_num)
    have hΦ2 : Φ 2 = 1 - 2 * q := by
      dsimp only [Φ, g, H]
      rw [hu2, one_pow, intervalIntegral.integral_same, neg_zero, Real.exp_zero]; ring
    have hΦ_pos : 0 < Φ x := by linarith
    exact pos_of_mul_pos_left hΦ_pos (Real.exp_pos _).le
  have hu_anti : StrictAntiOn u (Set.Icc 0 2) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 2) hu_cont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hxIcc := Set.Ioo_subset_Icc_self hx
    rw [hode x hxIcc]; have := hg_pos x hxIcc; dsimp only [g] at this; linarith
  have hu_in_I : ∀ x ∈ Set.Icc (0 : ℝ) 2, u x ∈ Set.Ioo (0 : ℝ) (bashaEquilibrium n q) := by
    intro x hx
    have h1_le : 1 ≤ u x := by
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact hu2.ge
      · exact hu2 ▸ (hu_anti hx (by norm_num) hlt).le
    have hgx := hg_pos x hx; dsimp only [g] at hgx
    rw [one_sub_mul_one_add_pow_eq hn hq0 (by linarith)] at hgx
    have hpow_lt : (u x) ^ n < (bashaEquilibrium n q) ^ n :=
      sub_pos.mp (pos_of_mul_pos_right hgx hq0.le)
    have hu_lt : u x < bashaEquilibrium n q := by
      by_contra hge; push Not at hge
      exact not_le_of_gt hpow_lt
        (pow_le_pow_left₀ (by linarith [one_lt_bashaEquilibrium hn hq0 hq1]) hge n)
    exact ⟨by linarith, hu_lt⟩
  let Ψ : ℝ → ℝ := fun x ↦ bashaQuadrature n q (u x) + x
  have hdΨ : ∀ x ∈ Set.Icc (0 : ℝ) 2, HasDerivAt Ψ 0 x := fun x hx ↦ by
    obtain ⟨hu1, _⟩ := hasDerivAt_of_contDiffAt_two (hu x hx)
    have hcomp := (hasStrictDerivAt_bashaQuadrature hn hq0 hq1 (hu_in_I x hx)).hasDerivAt.comp x
      hu1
    refine (hcomp.add (hasDerivAt_id x)).congr_deriv ?_
    rw [hode x hx, inv_mul_eq_div, div_add_one (hg_pos x hx).ne']; ring
  intro x hx
  have hΨ_eq : Ψ x = Ψ 2 := eq_on_Icc_of_deriv_eq_zero hdΨ hx (by norm_num)
  dsimp only [Ψ] at hΨ_eq; rw [hu2, bashaQuadrature_one, zero_add] at hΨ_eq
  exact (bashaExactSol_eq_of_quadrature hn hq0 hq1 (hu_in_I x hx) (by linarith)).symm

/-- **Combined existence, $C^\infty$ smoothness, strict monotonicity, bounds, and interval
uniqueness** for the homogeneous Basha infiltration BVP on $[0, 2]$ for $n \ge 1$ and
$0 < q < 1 / 2$. -/
theorem existsUnique_bashaHomogBVP_on_Icc {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1 / 2) :
    IsBVPSolution (bashaHomogOp n) (bashaLeftBC n q) (bashaRightBC 1) 0 2 (bashaExactSol n q) ∧
      (∀ x ∈ Set.Icc 0 2, ContDiffAt ℝ ∞ (bashaExactSol n q) x) ∧
      StrictAntiOn (bashaExactSol n q) (Set.Icc 0 2) ∧
      (∀ x ∈ Set.Icc 0 2,
        1 ≤ bashaExactSol n q x ∧ bashaExactSol n q x < bashaEquilibrium n q) ∧
      ∀ u : ℝ → ℝ, (∀ x ∈ Set.Icc 0 2, ContDiffAt ℝ 2 u x) →
        (∀ x ∈ Set.Icc 0 2, 0 < 1 + (u x) ^ n) →
        IsBVPSolution (bashaHomogOp n) (bashaLeftBC n q) (bashaRightBC 1) 0 2 u →
        Set.EqOn u (bashaExactSol n q) (Set.Icc 0 2) :=
  ⟨isBVPSolution_bashaExactSol hn hq0 hq1,
    fun _ hx ↦ contDiffAt_bashaExactSol hn hq0 hq1 ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    strictAntiOn_bashaExactSol hn hq0 hq1,
    fun _ hx ↦ bashaExactSol_bounds_on_Icc hn hq0 hq1 hx,
    fun _ hu hpos hsol ↦ eqOn_bashaExactSol_of_isBVPSolution hn hq0 hq1 hu hpos hsol⟩

/-- Benchmark instantiation 1: $n = 3$, $q = 1 / 100$ ($0.01$). -/
theorem bashaBenchmark_n3_q001 :
    IsBVPSolution (bashaHomogOp 3) (bashaLeftBC 3 (1 / 100)) (bashaRightBC 1) 0 2
        (bashaExactSol 3 (1 / 100)) ∧
      (∀ x ∈ Set.Icc 0 2, ContDiffAt ℝ ∞ (bashaExactSol 3 (1 / 100)) x) ∧
      StrictAntiOn (bashaExactSol 3 (1 / 100)) (Set.Icc 0 2) ∧
      (∀ x ∈ Set.Icc 0 2, 1 ≤ bashaExactSol 3 (1 / 100) x ∧
        bashaExactSol 3 (1 / 100) x < bashaEquilibrium 3 (1 / 100)) ∧
      ∀ u : ℝ → ℝ, (∀ x ∈ Set.Icc 0 2, ContDiffAt ℝ 2 u x) →
        (∀ x ∈ Set.Icc 0 2, 0 < 1 + (u x) ^ 3) →
        IsBVPSolution (bashaHomogOp 3) (bashaLeftBC 3 (1 / 100)) (bashaRightBC 1) 0 2 u →
        Set.EqOn u (bashaExactSol 3 (1 / 100)) (Set.Icc 0 2) :=
  existsUnique_bashaHomogBVP_on_Icc (by decide) (by norm_num) (by norm_num)

/-- Benchmark instantiation 2: $n = 3$, $q = 1 / 10$ ($0.1$). -/
theorem bashaBenchmark_n3_q01 :
    IsBVPSolution (bashaHomogOp 3) (bashaLeftBC 3 (1 / 10)) (bashaRightBC 1) 0 2
        (bashaExactSol 3 (1 / 10)) ∧
      (∀ x ∈ Set.Icc 0 2, ContDiffAt ℝ ∞ (bashaExactSol 3 (1 / 10)) x) ∧
      StrictAntiOn (bashaExactSol 3 (1 / 10)) (Set.Icc 0 2) ∧
      (∀ x ∈ Set.Icc 0 2, 1 ≤ bashaExactSol 3 (1 / 10) x ∧
        bashaExactSol 3 (1 / 10) x < bashaEquilibrium 3 (1 / 10)) ∧
      ∀ u : ℝ → ℝ, (∀ x ∈ Set.Icc 0 2, ContDiffAt ℝ 2 u x) →
        (∀ x ∈ Set.Icc 0 2, 0 < 1 + (u x) ^ 3) →
        IsBVPSolution (bashaHomogOp 3) (bashaLeftBC 3 (1 / 10)) (bashaRightBC 1) 0 2 u →
        Set.EqOn u (bashaExactSol 3 (1 / 10)) (Set.Icc 0 2) :=
  existsUnique_bashaHomogBVP_on_Icc (by decide) (by norm_num) (by norm_num)

/-- Benchmark instantiation 3: $n = 7$, $q = 1 / 10$ ($0.1$). -/
theorem bashaBenchmark_n7_q01 :
    IsBVPSolution (bashaHomogOp 7) (bashaLeftBC 7 (1 / 10)) (bashaRightBC 1) 0 2
        (bashaExactSol 7 (1 / 10)) ∧
      (∀ x ∈ Set.Icc 0 2, ContDiffAt ℝ ∞ (bashaExactSol 7 (1 / 10)) x) ∧
      StrictAntiOn (bashaExactSol 7 (1 / 10)) (Set.Icc 0 2) ∧
      (∀ x ∈ Set.Icc 0 2, 1 ≤ bashaExactSol 7 (1 / 10) x ∧
        bashaExactSol 7 (1 / 10) x < bashaEquilibrium 7 (1 / 10)) ∧
      ∀ u : ℝ → ℝ, (∀ x ∈ Set.Icc 0 2, ContDiffAt ℝ 2 u x) →
        (∀ x ∈ Set.Icc 0 2, 0 < 1 + (u x) ^ 7) →
        IsBVPSolution (bashaHomogOp 7) (bashaLeftBC 7 (1 / 10)) (bashaRightBC 1) 0 2 u →
        Set.EqOn u (bashaExactSol 7 (1 / 10)) (Set.Icc 0 2) :=
  existsUnique_bashaHomogBVP_on_Icc (by decide) (by norm_num) (by norm_num)

/-- Benchmark instantiation 4: $n = 7$, $q = 1 / 100$ ($0.01$). -/
theorem bashaBenchmark_n7_q001 :
    IsBVPSolution (bashaHomogOp 7) (bashaLeftBC 7 (1 / 100)) (bashaRightBC 1) 0 2
        (bashaExactSol 7 (1 / 100)) ∧
      (∀ x ∈ Set.Icc 0 2, ContDiffAt ℝ ∞ (bashaExactSol 7 (1 / 100)) x) ∧
      StrictAntiOn (bashaExactSol 7 (1 / 100)) (Set.Icc 0 2) ∧
      (∀ x ∈ Set.Icc 0 2, 1 ≤ bashaExactSol 7 (1 / 100) x ∧
        bashaExactSol 7 (1 / 100) x < bashaEquilibrium 7 (1 / 100)) ∧
      ∀ u : ℝ → ℝ, (∀ x ∈ Set.Icc 0 2, ContDiffAt ℝ 2 u x) →
        (∀ x ∈ Set.Icc 0 2, 0 < 1 + (u x) ^ 7) →
        IsBVPSolution (bashaHomogOp 7) (bashaLeftBC 7 (1 / 100)) (bashaRightBC 1) 0 2 u →
        Set.EqOn u (bashaExactSol 7 (1 / 100)) (Set.Icc 0 2) :=
  existsUnique_bashaHomogBVP_on_Icc (by decide) (by norm_num) (by norm_num)

end Papers.arxiv_2606_18118

end
