module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Webb, Georg Maierhofer, "Stable
   Hermite transforms via the Golub-Welsch algorithm", arXiv:2604.02041,
   https://arxiv.org/abs/2604.02041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Airy
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Analysis.SpecialFunctions.StirlingExpansion
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import PaperLib.Analysis.OrthogonalPolynomials.HermiteZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator

/-!
# Parabolic Cylinder Functions and Olver–Airy Asymptotic Phase

This module formalizes the special-function analytic bridge underlying Section 2.3 and Appendix A
of Marcus Webb and Georg Maierhofer, *Stable Hermite transforms via the Golub-Welsch algorithm*
(`arXiv:2604.02041`).

1. **Weber parabolic cylinder functions and Hermite connection**:
   Defines the standard even and odd Kummer–Weber basis solutions `parabolicCylinderEven` and
   `parabolicCylinderOdd` and the parabolic cylinder function `parabolicCylinderU` for all real
   parameters and arguments, proves their initial values at the origin, smoothness, Weber's ODE
   `U''(a, x) = (x^2 / 4 + a) * U(a, x)`, the Wronskian basis decomposition for Weber's ODE,
   DLMF 12.7.2 relating `U(-n - 1/2, z)` to `Polynomial.hermite n`, and the scaled Hermite-function
   representation of Equation (9).
2. **Olver–Airy Liouville–Green phase, Stirling prefactor, and Appendix A evaluator**:
   Defines `olverEta`, `olverZeta`, `olverPhi`, and `olverStirlingH`, proves positivity/sign laws,
   the defining phase relation `(2/3) * (-ζ)^(3/2) = (arccos t - t * √(1 - t^2)) / 2`, the
   Liouville–Green eikonal ODE `ζ * (ζ')^2 = t^2 - 1` and amplitude identity `φ^2 * ζ' = 1`, the
   exact Stirling–Robbins connection between `n!` and `olverStirlingH (√(2n + 1))` (showing the
   exact normalization ratio `(n! * √π)^(-1/2) * (2 * √π * √(μ / 2) * h(μ)) → 1`, while the
   unrescaled product tends to `0` like `√(2 / μ)`), the exact Appendix A prefactor factorization,
   and the explicit two-term Olver–Airy approximation `airyHermiteApprox` from Appendix A.

## Main declarations

* `parabolicCylinderEven`, `parabolicCylinderOdd`, `parabolicCylinderU`: Weber basis and `U(a, x)`.
* `parabolicCylinderU_zero`, `deriv_parabolicCylinderU_zero`, `deriv_deriv_parabolicCylinderU`,
  `wronskian_parabolicCylinderEven_Odd`,
  `eq_mul_parabolicCylinderEven_add_mul_parabolicCylinderOdd_of_deriv_deriv_eq`:
  initial conditions, Weber ODE, Wronskian, and general solution representation.
* `parabolicCylinderU_neg_nat_sub_half`, `hermiteFunction_eq_parabolicCylinderU`,
  `hermiteFunction_eq_parabolicCylinderU_mul_sqrt_two`:
  DLMF 12.7.2 and Hermite-function connection.
* `olverEta`, `olverZeta`, `olverPhi`, `hasDerivAt_olverEta`, `olverEta_pos`, `olverZeta_neg`,
  `two_thirds_neg_olverZeta_rpow`, `olverPhi_pos`, `olverZeta_mul_deriv_olverZeta_sq`,
  `olverPhi_sq_mul_deriv_olverZeta`: Liouville–Green phase and amplitude theory.
* `olverStirlingH`, `olverStirlingH_mul_prefactor_sq`, `factorial_eq_Gamma_one_half_add`,
  `factorial_mul_sqrt_pi_rpow_neg_half_mul_olverStirlingH`,
  `tendsto_hermite_olverStirlingH_ratio`, `appendixA_prefactor_eq`, `airyHermiteApprox`:
  Stirling prefactor theory and Appendix A two-term Airy evaluator.

## Source correspondence

* `main.tex`, Section 2.3 (lines 323–351) and Appendix A
  (lines 545–576).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology

namespace Papers.arxiv_2604_02041

/-! ### 1. Real Kummer Helpers and Weber Parabolic Cylinder Functions -/

section KummerHelpers

private lemma ofReal_add_nat_ne_zero {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    (β : ℂ) + n ≠ 0 := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
  positivity

private lemma ascPochhammer_eval_ofReal (α : ℝ) (n : ℕ) :
    (_root_.ascPochhammer ℂ n).eval (α : ℂ) =
      (((_root_.ascPochhammer ℝ n).eval α : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ascPochhammer_succ_eval, ih, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_natCast]

private lemma kummerM_ofReal_im (α β : ℝ) (hβ : 0 < β) (y : ℝ) :
    (Complex.kummerM (α : ℂ) (β : ℂ) (y : ℂ)).im = 0 := by
  have hb := ofReal_add_nat_ne_zero hβ
  have hs1 := Complex.hasSum_kummerM (α : ℂ) hb (y : ℂ)
  have hs2 := Complex.conjCLE.toContinuousLinearMap.hasSum hs1
  have hconj : Complex.kummerM (α : ℂ) (β : ℂ) (y : ℂ) =
      starRingEnd ℂ (Complex.kummerM (α : ℂ) (β : ℂ) (y : ℂ)) := by
    refine hs1.unique (hs2.congr_fun fun n ↦ ?_)
    have hnum : (_root_.ascPochhammer ℂ n).eval (α : ℂ) =
        (((_root_.ascPochhammer ℝ n).eval α : ℝ) : ℂ) := ascPochhammer_eval_ofReal α n
    have hden : (_root_.ascPochhammer ℂ n).eval (β : ℂ) =
        (((_root_.ascPochhammer ℝ n).eval β : ℝ) : ℂ) := ascPochhammer_eval_ofReal β n
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, map_div₀, map_pow,
      map_natCast, Complex.conj_ofReal]
    rw [hnum, hden, Complex.conj_ofReal, Complex.conj_ofReal]
  exact Complex.conj_eq_iff_im.mp hconj.symm

private lemma ofReal_kummerM_re (α β : ℝ) (hβ : 0 < β) (y : ℝ) :
    ((Complex.kummerM (α : ℂ) (β : ℂ) (y : ℂ)).re : ℂ) =
      Complex.kummerM (α : ℂ) (β : ℂ) (y : ℂ) :=
  Complex.ext rfl (kummerM_ofReal_im α β hβ y).symm

private def kummerReal (α β y : ℝ) : ℝ :=
  (Complex.kummerM (α : ℂ) (β : ℂ) (y : ℂ)).re

private lemma kummerReal_zero (α β : ℝ) : kummerReal α β 0 = 1 := by
  simp [kummerReal]

private lemma hasDerivAt_kummerReal (α β : ℝ) (hβ : 0 < β) (y : ℝ) :
    HasDerivAt (kummerReal α β) (α / β * kummerReal (α + 1) (β + 1) y) y := by
  have hc :=
    (Complex.hasDerivAt_kummerM (α : ℂ) (ofReal_add_nat_ne_zero hβ) (y : ℂ)).real_of_complex
  refine hc.congr_deriv ?_
  have h1 : ((α : ℂ) + 1) = ((α + 1 : ℝ) : ℂ) := by push_cast; rfl
  have h2 : ((β : ℂ) + 1) = ((β + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, h2, ← ofReal_kummerM_re (α + 1) (β + 1) (by positivity) y,
    show (α : ℂ) / (β : ℂ) = ((α / β : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  simp only [kummerReal, Complex.ofReal_re]

private lemma differentiable_kummerReal (α β : ℝ) (hβ : 0 < β) :
    Differentiable ℝ (kummerReal α β) := fun y ↦
  (hasDerivAt_kummerReal α β hβ y).differentiableAt

private lemma deriv_kummerReal_eq (α β : ℝ) (hβ : 0 < β) :
    deriv (kummerReal α β) = fun y ↦ α / β * kummerReal (α + 1) (β + 1) y :=
  funext fun y ↦ (hasDerivAt_kummerReal α β hβ y).deriv

private lemma hasDerivAt_deriv_kummerReal (α β : ℝ) (hβ : 0 < β) (y : ℝ) :
    HasDerivAt (deriv (kummerReal α β))
      (α / β * ((α + 1) / (β + 1) * kummerReal (α + 2) (β + 2) y)) y := by
  rw [deriv_kummerReal_eq α β hβ]
  simpa [add_assoc, one_add_one_eq_two] using
    (hasDerivAt_kummerReal (α + 1) (β + 1) (by positivity) y).const_mul (α / β)

private lemma differentiable_deriv_kummerReal (α β : ℝ) (hβ : 0 < β) :
    Differentiable ℝ (deriv (kummerReal α β)) := fun y ↦
  (hasDerivAt_deriv_kummerReal α β hβ y).differentiableAt

private lemma kummerM_deriv_ofReal (α β : ℝ) (hβ : 0 < β) (y : ℝ) :
    deriv (Complex.kummerM (α : ℂ) (β : ℂ)) (y : ℂ) =
      ((deriv (kummerReal α β) y : ℝ) : ℂ) := by
  rw [Complex.deriv_kummerM (α : ℂ) (ofReal_add_nat_ne_zero hβ) (y : ℂ),
    deriv_kummerReal_eq α β hβ]
  have h1 : ((α : ℂ) + 1) = ((α + 1 : ℝ) : ℂ) := by push_cast; rfl
  have h2 : ((β : ℂ) + 1) = ((β + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, h2, ← ofReal_kummerM_re (α + 1) (β + 1) (by positivity) y]
  simp only [kummerReal]; push_cast; rfl

private lemma kummerM_deriv_deriv_ofReal (α β : ℝ) (hβ : 0 < β) (y : ℝ) :
    deriv (deriv (Complex.kummerM (α : ℂ) (β : ℂ))) (y : ℂ) =
      ((deriv (deriv (kummerReal α β)) y : ℝ) : ℂ) := by
  have hd : deriv (Complex.kummerM (α : ℂ) (β : ℂ)) =
      fun w ↦ (α : ℂ) / (β : ℂ) * Complex.kummerM ((α + 1 : ℝ) : ℂ) ((β + 1 : ℝ) : ℂ) w := by
    ext w
    rw [Complex.deriv_kummerM (α : ℂ) (ofReal_add_nat_ne_zero hβ) w]
    push_cast; rfl
  rw [hd, deriv_const_mul _ ((Complex.analyticOnNhd_kummerM ((α + 1 : ℝ) : ℂ)
    (ofReal_add_nat_ne_zero (by positivity)) (y : ℂ) (mem_univ _)).differentiableAt),
    Complex.deriv_kummerM ((α + 1 : ℝ) : ℂ) (ofReal_add_nat_ne_zero (by positivity)) (y : ℂ),
    (hasDerivAt_deriv_kummerReal α β hβ y).deriv]
  have h1 : ((α + 1 : ℝ) : ℂ) + 1 = ((α + 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : ((β + 1 : ℝ) : ℂ) + 1 = ((β + 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, ← ofReal_kummerM_re (α + 2) (β + 2) (by positivity) y]
  simp only [kummerReal]; push_cast; rfl

private lemma kummerReal_ode (α β : ℝ) (hβ : 0 < β) (y : ℝ) :
    y * deriv (deriv (kummerReal α β)) y + (β - y) * deriv (kummerReal α β) y -
      α * kummerReal α β y = 0 := by
  have hode := congrArg Complex.re
    (Complex.kummerM_ode (α : ℂ) (ofReal_add_nat_ne_zero hβ) (y : ℂ))
  rw [kummerM_deriv_deriv_ofReal α β hβ y, kummerM_deriv_ofReal α β hβ y,
    ← ofReal_kummerM_re α β hβ y] at hode
  simpa [kummerReal] using hode

end KummerHelpers

/-- Standard even Weber–Kummer basis solution for the parabolic cylinder equation (DLMF 12.4.1):
`y₁(a, x) = exp(-x^2 / 4) * Re(₁F₁(a / 2 + 1 / 4; 1 / 2; x^2 / 2))`. -/
@[expose] def parabolicCylinderEven (a x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2 / 4)) *
    (Complex.kummerM (((a / 2 + 1 / 4 : ℝ) : ℂ)) (1 / 2) (((x ^ 2 / 2 : ℝ) : ℂ))).re

/-- Definitional unfolding of `parabolicCylinderEven`. -/
theorem parabolicCylinderEven_def (a x : ℝ) :
    parabolicCylinderEven a x =
      Real.exp (-(x ^ 2 / 4)) *
        (Complex.kummerM (((a / 2 + 1 / 4 : ℝ) : ℂ)) (1 / 2) (((x ^ 2 / 2 : ℝ) : ℂ))).re :=
  rfl

/-- Standard odd Weber–Kummer basis solution for the parabolic cylinder equation (DLMF 12.4.1):
`y₂(a, x) = x * exp(-x^2 / 4) * Re(₁F₁(a / 2 + 3 / 4; 3 / 2; x^2 / 2))`. -/
@[expose] def parabolicCylinderOdd (a x : ℝ) : ℝ :=
  x * Real.exp (-(x ^ 2 / 4)) *
    (Complex.kummerM (((a / 2 + 3 / 4 : ℝ) : ℂ)) (3 / 2) (((x ^ 2 / 2 : ℝ) : ℂ))).re

/-- Definitional unfolding of `parabolicCylinderOdd`. -/
theorem parabolicCylinderOdd_def (a x : ℝ) :
    parabolicCylinderOdd a x =
      x * Real.exp (-(x ^ 2 / 4)) *
        (Complex.kummerM (((a / 2 + 3 / 4 : ℝ) : ℂ)) (3 / 2) (((x ^ 2 / 2 : ℝ) : ℂ))).re :=
  rfl

/-- Weber's parabolic cylinder function `U(a, x)` (DLMF 12.2.6 / 12.4.2), defined uniformly for
all `a, x : ℝ` using Mathlib's totalized `Real.Gamma` (which vanishes at nonpositive integers,
automatically zeroing out the appropriate parity term when `a + 1/2` is an integer). -/
@[expose] def parabolicCylinderU (a x : ℝ) : ℝ :=
  Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 + 1 / 4) * Real.Gamma (3 / 4 + a / 2)) *
      parabolicCylinderEven a x -
    Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 - 1 / 4) * Real.Gamma (1 / 4 + a / 2)) *
      parabolicCylinderOdd a x

/-- Definitional unfolding of `parabolicCylinderU`. -/
theorem parabolicCylinderU_def (a x : ℝ) :
    parabolicCylinderU a x =
      Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 + 1 / 4) * Real.Gamma (3 / 4 + a / 2)) *
          parabolicCylinderEven a x -
        Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 - 1 / 4) * Real.Gamma (1 / 4 + a / 2)) *
          parabolicCylinderOdd a x :=
  rfl

private lemma parabolicCylinderEven_eq_kummerReal (a x : ℝ) :
    parabolicCylinderEven a x =
      Real.exp (-(x ^ 2 / 4)) * kummerReal (a / 2 + 1 / 4) (1 / 2) (x ^ 2 / 2) := by
  rw [parabolicCylinderEven_def, kummerReal]; norm_num

private lemma parabolicCylinderOdd_eq_kummerReal (a x : ℝ) :
    parabolicCylinderOdd a x =
      x * Real.exp (-(x ^ 2 / 4)) * kummerReal (a / 2 + 3 / 4) (3 / 2) (x ^ 2 / 2) := by
  rw [parabolicCylinderOdd_def, kummerReal]; norm_num

private lemma hasDerivAt_neg_sq_div_four (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 4)) (-(x / 2)) x := by
  have h := ((hasDerivAt_pow 2 x).div_const 4).neg
  refine h.congr_deriv ?_; ring

private lemma hasDerivAt_exp_neg_sq_div_four (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 4)))
      (-(x / 2) * Real.exp (-(x ^ 2 / 4))) x := by
  simpa [mul_comm] using (hasDerivAt_neg_sq_div_four x).exp

private lemma hasDerivAt_sq_div_two (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
  have h := (hasDerivAt_pow 2 x).div_const 2
  refine h.congr_deriv ?_; ring

private lemma hasDerivAt_parabolicCylinderEven (a x : ℝ) :
    HasDerivAt (parabolicCylinderEven a)
      (Real.exp (-(x ^ 2 / 4)) *
        (-(x / 2) * kummerReal (a / 2 + 1 / 4) (1 / 2) (x ^ 2 / 2) +
          x * deriv (kummerReal (a / 2 + 1 / 4) (1 / 2)) (x ^ 2 / 2))) x := by
  have he := hasDerivAt_exp_neg_sq_div_four x
  have hm := (hasDerivAt_kummerReal (a / 2 + 1 / 4) (1 / 2) (by norm_num) (x ^ 2 / 2)).comp x
    (hasDerivAt_sq_div_two x)
  rw [← (hasDerivAt_kummerReal (a / 2 + 1 / 4) (1 / 2) (by norm_num) (x ^ 2 / 2)).deriv] at hm
  have hprod := (he.mul hm).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ parabolicCylinderEven_eq_kummerReal a t)
  refine hprod.congr_deriv ?_
  dsimp only [Function.comp_def]; ring

/-- `parabolicCylinderEven a` is differentiable on `ℝ`. -/
theorem differentiable_parabolicCylinderEven (a : ℝ) :
    Differentiable ℝ (parabolicCylinderEven a) := fun x ↦
  (hasDerivAt_parabolicCylinderEven a x).differentiableAt

private lemma deriv_parabolicCylinderEven_eq (a : ℝ) :
    deriv (parabolicCylinderEven a) = fun x ↦ Real.exp (-(x ^ 2 / 4)) *
      (-(x / 2) * kummerReal (a / 2 + 1 / 4) (1 / 2) (x ^ 2 / 2) +
        x * deriv (kummerReal (a / 2 + 1 / 4) (1 / 2)) (x ^ 2 / 2)) :=
  funext fun x ↦ (hasDerivAt_parabolicCylinderEven a x).deriv

private lemma hasDerivAt_deriv_parabolicCylinderEven (a x : ℝ) :
    HasDerivAt (deriv (parabolicCylinderEven a))
      ((x ^ 2 / 4 + a) * parabolicCylinderEven a x) x := by
  rw [deriv_parabolicCylinderEven_eq]
  set α := a / 2 + 1 / 4
  set M := kummerReal α (1 / 2)
  have he := hasDerivAt_exp_neg_sq_div_four x
  have hm0 : HasDerivAt (fun t : ℝ ↦ M (t ^ 2 / 2)) (deriv M (x ^ 2 / 2) * x) x :=
    (((differentiable_kummerReal α (1 / 2) (by norm_num) (x ^ 2 / 2)).hasDerivAt).comp x
      (hasDerivAt_sq_div_two x)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hm1 : HasDerivAt (fun t : ℝ ↦ deriv M (t ^ 2 / 2))
      (deriv (deriv M) (x ^ 2 / 2) * x) x :=
    (((differentiable_deriv_kummerReal α (1 / 2) (by norm_num) (x ^ 2 / 2)).hasDerivAt).comp x
      (hasDerivAt_sq_div_two x)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have ht1 : HasDerivAt (fun t : ℝ ↦ -(t / 2) * M (t ^ 2 / 2))
      (-(1 / 2) * M (x ^ 2 / 2) + -(x / 2) * (deriv M (x ^ 2 / 2) * x)) x :=
    ((hasDerivAt_id x).div_const 2).neg.mul hm0
  have ht2 : HasDerivAt (fun t : ℝ ↦ t * deriv M (t ^ 2 / 2))
      (1 * deriv M (x ^ 2 / 2) + x * (deriv (deriv M) (x ^ 2 / 2) * x)) x :=
    (hasDerivAt_id x).mul hm1
  have hcomb := (he.mul (ht1.add ht2)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine hcomb.congr_deriv ?_
  dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
  rw [parabolicCylinderEven_eq_kummerReal]
  have hode := kummerReal_ode α (1 / 2) (by norm_num) (x ^ 2 / 2)
  dsimp only [α, M] at hode ⊢
  linear_combination 2 * Real.exp (-(x ^ 2 / 4)) * hode

/-- `deriv (parabolicCylinderEven a)` is differentiable on `ℝ`. -/
theorem differentiable_deriv_parabolicCylinderEven (a : ℝ) :
    Differentiable ℝ (deriv (parabolicCylinderEven a)) := fun x ↦
  (hasDerivAt_deriv_parabolicCylinderEven a x).differentiableAt

/-- Weber's parabolic cylinder ODE for `parabolicCylinderEven`. -/
theorem deriv_deriv_parabolicCylinderEven (a x : ℝ) :
    deriv (deriv (parabolicCylinderEven a)) x = (x ^ 2 / 4 + a) * parabolicCylinderEven a x :=
  (hasDerivAt_deriv_parabolicCylinderEven a x).deriv

private lemma hasDerivAt_parabolicCylinderOdd (a x : ℝ) :
    HasDerivAt (parabolicCylinderOdd a)
      (Real.exp (-(x ^ 2 / 4)) *
        ((1 - x ^ 2 / 2) * kummerReal (a / 2 + 3 / 4) (3 / 2) (x ^ 2 / 2) +
          x ^ 2 * deriv (kummerReal (a / 2 + 3 / 4) (3 / 2)) (x ^ 2 / 2))) x := by
  have hxe := (hasDerivAt_id x).mul (hasDerivAt_exp_neg_sq_div_four x)
  have hm := (hasDerivAt_kummerReal (a / 2 + 3 / 4) (3 / 2) (by norm_num) (x ^ 2 / 2)).comp x
    (hasDerivAt_sq_div_two x)
  rw [← (hasDerivAt_kummerReal (a / 2 + 3 / 4) (3 / 2) (by norm_num) (x ^ 2 / 2)).deriv] at hm
  have hprod := (hxe.mul hm).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ parabolicCylinderOdd_eq_kummerReal a t)
  refine hprod.congr_deriv ?_
  dsimp only [Function.comp_def, Pi.mul_def, id_eq]; ring

/-- `parabolicCylinderOdd a` is differentiable on `ℝ`. -/
theorem differentiable_parabolicCylinderOdd (a : ℝ) :
    Differentiable ℝ (parabolicCylinderOdd a) := fun x ↦
  (hasDerivAt_parabolicCylinderOdd a x).differentiableAt

private lemma deriv_parabolicCylinderOdd_eq (a : ℝ) :
    deriv (parabolicCylinderOdd a) = fun x ↦ Real.exp (-(x ^ 2 / 4)) *
      ((1 - x ^ 2 / 2) * kummerReal (a / 2 + 3 / 4) (3 / 2) (x ^ 2 / 2) +
        x ^ 2 * deriv (kummerReal (a / 2 + 3 / 4) (3 / 2)) (x ^ 2 / 2)) :=
  funext fun x ↦ (hasDerivAt_parabolicCylinderOdd a x).deriv

private lemma hasDerivAt_deriv_parabolicCylinderOdd (a x : ℝ) :
    HasDerivAt (deriv (parabolicCylinderOdd a)) ((x ^ 2 / 4 + a) * parabolicCylinderOdd a x) x := by
  rw [deriv_parabolicCylinderOdd_eq]
  set α := a / 2 + 3 / 4
  set M := kummerReal α (3 / 2)
  have he := hasDerivAt_exp_neg_sq_div_four x
  have hm0 : HasDerivAt (fun t : ℝ ↦ M (t ^ 2 / 2)) (deriv M (x ^ 2 / 2) * x) x :=
    (((differentiable_kummerReal α (3 / 2) (by norm_num) (x ^ 2 / 2)).hasDerivAt).comp x
      (hasDerivAt_sq_div_two x)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hm1 : HasDerivAt (fun t : ℝ ↦ deriv M (t ^ 2 / 2))
      (deriv (deriv M) (x ^ 2 / 2) * x) x :=
    (((differentiable_deriv_kummerReal α (3 / 2) (by norm_num) (x ^ 2 / 2)).hasDerivAt).comp x
      (hasDerivAt_sq_div_two x)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hc1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / 2) (-x) x := by
    simpa using (hasDerivAt_sq_div_two x).const_sub 1
  have ht1 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2 / 2) * M (t ^ 2 / 2))
      (-x * M (x ^ 2 / 2) + (1 - x ^ 2 / 2) * (deriv M (x ^ 2 / 2) * x)) x :=
    hc1.mul hm0
  have hx2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have ht2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * deriv M (t ^ 2 / 2))
      (2 * x * deriv M (x ^ 2 / 2) + x ^ 2 * (deriv (deriv M) (x ^ 2 / 2) * x)) x :=
    hx2.mul hm1
  have hcomb := (he.mul (ht1.add ht2)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine hcomb.congr_deriv ?_
  dsimp only [Pi.add_apply, Pi.mul_apply]
  rw [parabolicCylinderOdd_eq_kummerReal]
  have hode := kummerReal_ode α (3 / 2) (by norm_num) (x ^ 2 / 2)
  dsimp only [α, M] at hode ⊢
  linear_combination 2 * x * Real.exp (-(x ^ 2 / 4)) * hode

/-- `deriv (parabolicCylinderOdd a)` is differentiable on `ℝ`. -/
theorem differentiable_deriv_parabolicCylinderOdd (a : ℝ) :
    Differentiable ℝ (deriv (parabolicCylinderOdd a)) := fun x ↦
  (hasDerivAt_deriv_parabolicCylinderOdd a x).differentiableAt

/-- Weber's parabolic cylinder ODE for `parabolicCylinderOdd`. -/
theorem deriv_deriv_parabolicCylinderOdd (a x : ℝ) :
    deriv (deriv (parabolicCylinderOdd a)) x = (x ^ 2 / 4 + a) * parabolicCylinderOdd a x :=
  (hasDerivAt_deriv_parabolicCylinderOdd a x).deriv

/-- `parabolicCylinderEven a 0 = 1` for all `a : ℝ`. -/
@[simp, grind =]
theorem parabolicCylinderEven_zero (a : ℝ) : parabolicCylinderEven a 0 = 1 := by
  simp [parabolicCylinderEven_def]

/-- `deriv (parabolicCylinderEven a) 0 = 0` for all `a : ℝ`. -/
@[simp, grind =]
theorem deriv_parabolicCylinderEven_zero (a : ℝ) :
    deriv (parabolicCylinderEven a) 0 = 0 := by
  simp [deriv_parabolicCylinderEven_eq]

/-- `parabolicCylinderOdd a 0 = 0` for all `a : ℝ`. -/
@[simp, grind =]
theorem parabolicCylinderOdd_zero (a : ℝ) : parabolicCylinderOdd a 0 = 0 := by
  simp [parabolicCylinderOdd_def]

/-- `deriv (parabolicCylinderOdd a) 0 = 1` for all `a : ℝ`. -/
@[simp, grind =]
theorem deriv_parabolicCylinderOdd_zero (a : ℝ) :
    deriv (parabolicCylinderOdd a) 0 = 1 := by
  simp [deriv_parabolicCylinderOdd_eq, kummerReal_zero]

/-- `parabolicCylinderU a` is differentiable on `ℝ`. -/
theorem differentiable_parabolicCylinderU (a : ℝ) :
    Differentiable ℝ (parabolicCylinderU a) := by
  rw [show parabolicCylinderU a = fun x ↦
      Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 + 1 / 4) * Real.Gamma (3 / 4 + a / 2)) *
        parabolicCylinderEven a x -
      Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 - 1 / 4) * Real.Gamma (1 / 4 + a / 2)) *
        parabolicCylinderOdd a x from funext (parabolicCylinderU_def a)]
  exact ((differentiable_parabolicCylinderEven a).const_mul _).sub
    ((differentiable_parabolicCylinderOdd a).const_mul _)

private lemma deriv_parabolicCylinderU_eq (a x : ℝ) :
    deriv (parabolicCylinderU a) x =
      Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 + 1 / 4) * Real.Gamma (3 / 4 + a / 2)) *
          deriv (parabolicCylinderEven a) x -
        Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 - 1 / 4) * Real.Gamma (1 / 4 + a / 2)) *
          deriv (parabolicCylinderOdd a) x := by
  have hfn : parabolicCylinderU a = fun t ↦
      Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 + 1 / 4) * Real.Gamma (3 / 4 + a / 2)) *
        parabolicCylinderEven a t -
      Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 - 1 / 4) * Real.Gamma (1 / 4 + a / 2)) *
        parabolicCylinderOdd a t := funext (parabolicCylinderU_def a)
  rw [hfn]
  have hd1 := ((differentiable_parabolicCylinderEven a x).hasDerivAt.const_mul
    (Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 + 1 / 4) * Real.Gamma (3 / 4 + a / 2))))
  have hd2 := ((differentiable_parabolicCylinderOdd a x).hasDerivAt.const_mul
    (Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 - 1 / 4) * Real.Gamma (1 / 4 + a / 2))))
  exact (hd1.sub hd2).deriv

/-- `deriv (parabolicCylinderU a)` is differentiable on `ℝ`. -/
theorem differentiable_deriv_parabolicCylinderU (a : ℝ) :
    Differentiable ℝ (deriv (parabolicCylinderU a)) := by
  rw [show deriv (parabolicCylinderU a) = fun x ↦
      Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 + 1 / 4) * Real.Gamma (3 / 4 + a / 2)) *
        deriv (parabolicCylinderEven a) x -
      Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 - 1 / 4) * Real.Gamma (1 / 4 + a / 2)) *
        deriv (parabolicCylinderOdd a) x from funext (deriv_parabolicCylinderU_eq a)]
  exact ((differentiable_deriv_parabolicCylinderEven a).const_mul _).sub
    ((differentiable_deriv_parabolicCylinderOdd a).const_mul _)

/-- Initial value `U(a, 0)` of Weber's parabolic cylinder function (DLMF 12.2.6). -/
theorem parabolicCylinderU_zero (a : ℝ) :
    parabolicCylinderU a 0 =
      Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 + 1 / 4) * Real.Gamma (3 / 4 + a / 2)) := by
  simp [parabolicCylinderU_def]

/-- Initial derivative `U'(a, 0)` of Weber's parabolic cylinder function (DLMF 12.2.7). -/
theorem deriv_parabolicCylinderU_zero (a : ℝ) :
    deriv (parabolicCylinderU a) 0 =
      -(Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 - 1 / 4) * Real.Gamma (1 / 4 + a / 2))) := by
  simp [deriv_parabolicCylinderU_eq]

/-- **Weber's parabolic cylinder differential equation**:
`U''(a, x) = (x^2 / 4 + a) * U(a, x)` for all `a, x : ℝ`. -/
theorem deriv_deriv_parabolicCylinderU (a x : ℝ) :
    deriv (deriv (parabolicCylinderU a)) x = (x ^ 2 / 4 + a) * parabolicCylinderU a x := by
  have hd : deriv (parabolicCylinderU a) = fun t ↦
      Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 + 1 / 4) * Real.Gamma (3 / 4 + a / 2)) *
        deriv (parabolicCylinderEven a) t -
      Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 - 1 / 4) * Real.Gamma (1 / 4 + a / 2)) *
        deriv (parabolicCylinderOdd a) t := funext (deriv_parabolicCylinderU_eq a)
  rw [hd]
  have hd1 := ((differentiable_deriv_parabolicCylinderEven a x).hasDerivAt.const_mul
    (Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 + 1 / 4) * Real.Gamma (3 / 4 + a / 2))))
  have hd2 := ((differentiable_deriv_parabolicCylinderOdd a x).hasDerivAt.const_mul
    (Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 - 1 / 4) * Real.Gamma (1 / 4 + a / 2))))
  have hsub : HasDerivAt (fun t ↦
      Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 + 1 / 4) * Real.Gamma (3 / 4 + a / 2)) *
        deriv (parabolicCylinderEven a) t -
      Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 - 1 / 4) * Real.Gamma (1 / 4 + a / 2)) *
        deriv (parabolicCylinderOdd a) t)
      (Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 + 1 / 4) * Real.Gamma (3 / 4 + a / 2)) *
          deriv (deriv (parabolicCylinderEven a)) x -
        Real.sqrt Real.pi / ((2 : ℝ) ^ (a / 2 - 1 / 4) * Real.Gamma (1 / 4 + a / 2)) *
          deriv (deriv (parabolicCylinderOdd a)) x) x :=
    (hd1.sub hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hsub.deriv, deriv_deriv_parabolicCylinderEven, deriv_deriv_parabolicCylinderOdd,
    parabolicCylinderU_def]
  ring

private lemma weber_wronskian_const {a : ℝ} {u v : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hv : Differentiable ℝ v) (hv' : Differentiable ℝ (deriv v))
    (hode_u : ∀ x, deriv (deriv u) x = (x ^ 2 / 4 + a) * u x)
    (hode_v : ∀ x, deriv (deriv v) x = (x ^ 2 / 4 + a) * v x) (x : ℝ) :
    u x * deriv v x - deriv u x * v x = u 0 * deriv v 0 - deriv u 0 * v 0 := by
  let W : ℝ → ℝ := fun t ↦ u t * deriv v t - deriv u t * v t
  have hW_deriv (t : ℝ) : HasDerivAt W 0 t := by
    refine (((hu t).hasDerivAt.mul (hv' t).hasDerivAt).sub
      ((hu' t).hasDerivAt.mul (hv t).hasDerivAt)).congr_deriv ?_
    rw [hode_u t, hode_v t]; ring
  exact is_const_of_deriv_eq_zero (fun t ↦ (hW_deriv t).differentiableAt)
    (fun t ↦ (hW_deriv t).deriv) x 0

/-- Constant unit Wronskian of the standard Weber basis `(y₁, y₂)`:
`y₁(a, x) * y₂'(a, x) - y₁'(a, x) * y₂(a, x) = 1`. -/
theorem wronskian_parabolicCylinderEven_Odd (a x : ℝ) :
    parabolicCylinderEven a x * deriv (parabolicCylinderOdd a) x -
      deriv (parabolicCylinderEven a) x * parabolicCylinderOdd a x = 1 := by
  rw [weber_wronskian_const (differentiable_parabolicCylinderEven a)
    (differentiable_deriv_parabolicCylinderEven a) (differentiable_parabolicCylinderOdd a)
    (differentiable_deriv_parabolicCylinderOdd a) (deriv_deriv_parabolicCylinderEven a)
    (deriv_deriv_parabolicCylinderOdd a) x]
  simp

/-- **Wronskian basis decomposition for Weber's ODE**: any twice-differentiable solution `f` of
`f''(x) = (x^2 / 4 + a) * f(x)` is determined by its initial values at `0` as
`f(x) = f(0) * y₁(a, x) + f'(0) * y₂(a, x)`. -/
theorem eq_mul_parabolicCylinderEven_add_mul_parabolicCylinderOdd_of_deriv_deriv_eq
    {a : ℝ} {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hode : ∀ x, deriv (deriv f) x = (x ^ 2 / 4 + a) * f x) (x : ℝ) :
    f x = f 0 * parabolicCylinderEven a x + deriv f 0 * parabolicCylinderOdd a x := by
  have hW1 := weber_wronskian_const hf hf' (differentiable_parabolicCylinderOdd a)
    (differentiable_deriv_parabolicCylinderOdd a) hode (deriv_deriv_parabolicCylinderOdd a) x
  have hW2 := weber_wronskian_const (differentiable_parabolicCylinderEven a)
    (differentiable_deriv_parabolicCylinderEven a) hf hf'
    (deriv_deriv_parabolicCylinderEven a) hode x
  have hW12 := wronskian_parabolicCylinderEven_Odd a x
  simp only [parabolicCylinderEven_zero, deriv_parabolicCylinderEven_zero,
    parabolicCylinderOdd_zero, deriv_parabolicCylinderOdd_zero, mul_one, mul_zero,
    sub_zero, one_mul] at hW1 hW2
  linear_combination
    parabolicCylinderEven a x * hW1 + parabolicCylinderOdd a x * hW2 - f x * hW12

/-! ### 2. DLMF 12.7.2 and Hermite-Function Connection (Equation 9) -/

private lemma aeval_zero_hermite_two_mul (m : ℕ) :
    Polynomial.aeval (0 : ℝ) (Polynomial.hermite (2 * m)) =
      (-1 : ℝ) ^ m * ((2 * m - 1)‼ : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, Polynomial.hermite_add_two, map_sub, map_mul,
      Polynomial.aeval_X, map_nsmul, nsmul_eq_mul, zero_mul, zero_sub, ih]
    have hd : (2 * (m + 1) - 1)‼ = (2 * m + 1) * (2 * m - 1)‼ := by
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.doubleFactorial_add_one]
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hd
    push_cast [hd, pow_succ]
    ring

private lemma aeval_zero_hermite_two_mul_add_one (m : ℕ) :
    Polynomial.aeval (0 : ℝ) (Polynomial.hermite (2 * m + 1)) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega, Polynomial.hermite_add_two, map_sub,
      map_mul, Polynomial.aeval_X, map_nsmul, nsmul_eq_mul, zero_mul, ih, mul_zero, sub_self]

private lemma gamma_half_sub_nat (m : ℕ) :
    Real.Gamma (1 / 2 - (m : ℝ)) =
      (-2 : ℝ) ^ m * Real.sqrt Real.pi / ((2 * m - 1)‼ : ℝ) := by
  induction m with
  | zero => simpa using Real.Gamma_one_half_eq
  | succ m ih =>
    have hne : (1 / 2 - ((m + 1 : ℕ) : ℝ)) ≠ 0 := by
      intro h
      have h2 : (1 : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by linarith
      norm_cast at h2; omega
    have hrec := Real.Gamma_add_one hne
    rw [show (1 / 2 - ((m + 1 : ℕ) : ℝ)) + 1 = 1 / 2 - (m : ℝ) by push_cast; ring] at hrec
    have hd : (2 * (m + 1) - 1)‼ = (2 * m + 1) * (2 * m - 1)‼ := by
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.doubleFactorial_add_one]
    have hdouble_pos : ((2 * m - 1)‼ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    have h2m1_pos : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    rw [ih, show (1 / 2 - ((m + 1 : ℕ) : ℝ)) = -((2 * (m : ℝ) + 1) / 2) by push_cast; ring] at hrec
    have hdiv : Real.Gamma (-((2 * (m : ℝ) + 1) / 2)) =
        ((-2 : ℝ) ^ m * Real.sqrt Real.pi / ((2 * m - 1)‼ : ℝ)) /
          (-((2 * (m : ℝ) + 1) / 2)) :=
      eq_div_of_mul_eq (neg_ne_zero.mpr (by positivity)) (by linear_combination -hrec)
    rw [show 1 / 2 - ((m + 1 : ℕ) : ℝ) = -((2 * (m : ℝ) + 1) / 2) by push_cast; ring, hdiv, hd,
      pow_succ]
    push_cast
    field_simp [hdouble_pos, h2m1_pos]

private lemma hermite_gauss_eq_scaled_hermiteFunction (n : ℕ) (z : ℝ) :
    Real.exp (-(z ^ 2 / 4)) * Polynomial.aeval z (Polynomial.hermite n) =
      Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) *
        TauCeti.hermiteFunction n ((Real.sqrt 2)⁻¹ * z) := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hnorm : Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) ≠ 0 :=
    TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero n
  rw [TauCeti.hermiteFunction_def, mul_div_cancel₀ _ hnorm,
    show (Real.sqrt 2)⁻¹ * z * Real.sqrt 2 = z by field_simp [hs2],
    show ((Real.sqrt 2)⁻¹ * z) ^ 2 / 2 = z ^ 2 / 4 by
      rw [mul_pow, inv_pow, Real.sq_sqrt zero_le_two]; ring]
  ring

private lemma hasDerivAt_hermite_gauss (n : ℕ) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 4)) * Polynomial.aeval t (Polynomial.hermite n))
      (-(z / 2) * Real.exp (-(z ^ 2 / 4)) * Polynomial.aeval z (Polynomial.hermite n) +
        Real.exp (-(z ^ 2 / 4)) *
          ((n : ℝ) * Polynomial.aeval z (Polynomial.hermite (n - 1)))) z := by
  have hP := (Polynomial.hasDerivAt_aeval (Polynomial.hermite n) z)
  rw [Polynomial.derivative_hermite, map_nsmul, nsmul_eq_mul] at hP
  refine ((hasDerivAt_exp_neg_sq_div_four z).mul hP).congr_deriv ?_; ring

/-- **DLMF 12.7.2**: at negative half-integer order `a = -n - 1/2`, Weber's parabolic cylinder
function reduces to the Gaussian-weighted probabilists' Hermite polynomial `Heₙ`:
`U(-n - 1/2, z) = exp(-z^2 / 4) * Heₙ(z)`. -/
theorem parabolicCylinderU_neg_nat_sub_half (n : ℕ) (z : ℝ) :
    parabolicCylinderU (-(n : ℝ) - 1 / 2) z =
      Real.exp (-(z ^ 2 / 4)) * Polynomial.aeval z (Polynomial.hermite n) := by
  set a : ℝ := -(n : ℝ) - 1 / 2
  set f : ℝ → ℝ := fun t ↦ Real.exp (-(t ^ 2 / 4)) * Polynomial.aeval t (Polynomial.hermite n)
  set N : ℝ := Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)
  set c : ℝ := (Real.sqrt 2)⁻¹
  have hf_eq : f = fun t ↦ N * TauCeti.hermiteFunction n (c * t) :=
    funext (hermite_gauss_eq_scaled_hermiteFunction n)
  have hf_diff : Differentiable ℝ f := fun t ↦ (hasDerivAt_hermite_gauss n t).differentiableAt
  have hf_deriv : deriv f = fun t ↦ (N * c) * deriv (TauCeti.hermiteFunction n) (c * t) := by
    ext t
    rw [hf_eq]
    have hd := ((TauCeti.hasDerivAt_hermiteFunction n (c * t)).comp t
      ((hasDerivAt_id t).const_mul c)).const_mul N
    refine hd.deriv.trans ?_; simp; ring
  have hf'_diff : Differentiable ℝ (deriv f) := by
    rw [hf_deriv]
    intro t
    have hd := ((TauCeti.hasDerivAt_deriv_hermiteFunction n (c * t)).comp t
      ((hasDerivAt_id t).const_mul c)).const_mul (N * c)
    exact hd.differentiableAt
  have hf_ode : ∀ t, deriv (deriv f) t = (t ^ 2 / 4 + a) * f t := fun t ↦ by
    rw [hf_eq]
    have hd1 : deriv (fun y ↦ N * TauCeti.hermiteFunction n (c * y)) =
        fun y ↦ N * deriv (fun s ↦ TauCeti.hermiteFunction n (c * s)) y := by
      ext y; exact deriv_const_mul _ ((TauCeti.hasDerivAt_hermiteFunction n (c * y)).comp y
        ((hasDerivAt_id y).const_mul c)).differentiableAt
    have hd_inv : deriv (fun s ↦ TauCeti.hermiteFunction n (c * s)) =
        fun s ↦ N⁻¹ * deriv f s := by
      ext s
      have heq : (fun u ↦ TauCeti.hermiteFunction n (c * u)) = fun u ↦ N⁻¹ * f u := by
        ext u; rw [hf_eq]
        have hN : N ≠ 0 := TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero n
        field_simp [hN]
      rw [heq, deriv_const_mul _ (hf_diff s)]
    rw [hd1, deriv_const_mul _ (by rw [hd_inv]; exact (hf'_diff t).const_mul N⁻¹),
      TauCeti.deriv_deriv_hermiteFunction_comp_mul]
    have hc2 : c ^ 2 = 1 / 2 := by
      dsimp only [c]; rw [inv_pow, Real.sq_sqrt zero_le_two]; norm_num
    dsimp only [a]; rw [show (c * t) ^ 2 = c ^ 2 * t ^ 2 by ring, hc2]; ring
  have hU_eq := eq_mul_parabolicCylinderEven_add_mul_parabolicCylinderOdd_of_deriv_deriv_eq
    (differentiable_parabolicCylinderU a) (differentiable_deriv_parabolicCylinderU a)
    (deriv_deriv_parabolicCylinderU a) z
  have hf_repr := eq_mul_parabolicCylinderEven_add_mul_parabolicCylinderOdd_of_deriv_deriv_eq
    hf_diff hf'_diff hf_ode z
  have hf0 : f 0 = Polynomial.aeval (0 : ℝ) (Polynomial.hermite n) := by simp [f]
  have hf'0 : deriv f 0 = (n : ℝ) * Polynomial.aeval (0 : ℝ) (Polynomial.hermite (n - 1)) := by
    rw [(hasDerivAt_hermite_gauss n 0).deriv]; simp
  have h0_eq : parabolicCylinderU a 0 = f 0 := by
    rw [parabolicCylinderU_zero, hf0]
    rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
    · subst hm
      rw [aeval_zero_hermite_two_mul]
      have ha1 : a / 2 + 1 / 4 = -(m : ℝ) := by dsimp only [a]; push_cast; ring
      have ha2 : 3 / 4 + a / 2 = 1 / 2 - (m : ℝ) := by dsimp only [a]; push_cast; ring
      rw [ha1, ha2, gamma_half_sub_nat m, Real.rpow_neg zero_le_two, Real.rpow_natCast]
      have hpow2 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
      have hpow_neg2 : (-2 : ℝ) ^ m = (-1 : ℝ) ^ m * (2 : ℝ) ^ m := by
        rw [← mul_pow]; norm_num
      have hden_eq : ((2 : ℝ) ^ m)⁻¹ * ((-2 : ℝ) ^ m * Real.sqrt Real.pi / ((2 * m - 1)‼ : ℝ)) =
          (-1 : ℝ) ^ m * Real.sqrt Real.pi / ((2 * m - 1)‼ : ℝ) := by
        rw [hpow_neg2, ← mul_div_assoc]
        field_simp [hpow2]
      have hsign2 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hden_ne : (-1 : ℝ) ^ m * Real.sqrt Real.pi / ((2 * m - 1)‼ : ℝ) ≠ 0 := by
        have hdouble_pos : ((2 * m - 1)‼ : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
        exact div_ne_zero (mul_ne_zero (pow_ne_zero m (by norm_num))
          (Real.sqrt_pos.mpr Real.pi_pos).ne') hdouble_pos
      rw [hden_eq, div_eq_iff hden_ne]
      calc
        Real.sqrt Real.pi
          = (((-1 : ℝ) ^ m) ^ 2 * ((2 * m - 1)‼ : ℝ)) *
              Real.sqrt Real.pi / ((2 * m - 1)‼ : ℝ) := by
            have hdouble_pos : ((2 * m - 1)‼ : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
            rw [hsign2, one_mul, mul_comm, mul_div_assoc, div_self hdouble_pos, mul_one]
        _ = (-1 : ℝ) ^ m * ((2 * m - 1)‼ : ℝ) *
              ((-1 : ℝ) ^ m * Real.sqrt Real.pi / ((2 * m - 1)‼ : ℝ)) := by ring
    · subst hm
      rw [aeval_zero_hermite_two_mul_add_one]
      have ha2 : 3 / 4 + a / 2 = -((m : ℝ)) := by dsimp only [a]; push_cast; ring
      rw [ha2, Real.Gamma_neg_nat_eq_zero, mul_zero, div_zero]
  have h1_eq : deriv (parabolicCylinderU a) 0 = deriv f 0 := by
    rw [deriv_parabolicCylinderU_zero, hf'0]
    rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
    · subst hm
      have ha2 : 1 / 4 + a / 2 = -(m : ℝ) := by dsimp only [a]; push_cast; ring
      rw [ha2, Real.Gamma_neg_nat_eq_zero, mul_zero, div_zero, neg_zero]
      rcases m with _ | m
      · simp
      · rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, aeval_zero_hermite_two_mul_add_one,
          mul_zero]
    · subst hm
      simp only [Nat.add_sub_cancel]
      rw [aeval_zero_hermite_two_mul]
      have ha1 : a / 2 - 1 / 4 = -((m + 1 : ℕ) : ℝ) := by dsimp only [a]; push_cast; ring
      have ha2 : 1 / 4 + a / 2 = 1 / 2 - ((m + 1 : ℕ) : ℝ) := by dsimp only [a]; push_cast; ring
      rw [ha1, ha2, gamma_half_sub_nat (m + 1), Real.rpow_neg zero_le_two, Real.rpow_natCast]
      have hd : (2 * (m + 1) - 1)‼ = (2 * m + 1) * (2 * m - 1)‼ := by
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.doubleFactorial_add_one]
      rw [hd]
      have hdouble_pos : ((2 * m - 1)‼ : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
      have h2m1_pos : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      have hpow2 : (2 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) two_ne_zero
      have hpow_neg2 : (-2 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) := by
        rw [← mul_pow]; norm_num
      have hden_eq : ((2 : ℝ) ^ (m + 1))⁻¹ *
            ((-2 : ℝ) ^ (m + 1) * Real.sqrt Real.pi / (((2 * m + 1) * (2 * m - 1)‼ : ℕ) : ℝ)) =
          (-1 : ℝ) ^ (m + 1) * Real.sqrt Real.pi / (((2 * m + 1) * (2 * m - 1)‼ : ℕ) : ℝ) := by
        rw [hpow_neg2, ← mul_div_assoc]
        field_simp [hpow2]
      have hsign2 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hden_ne : (-1 : ℝ) ^ (m + 1) * Real.sqrt Real.pi /
          (((2 * m + 1) * (2 * m - 1)‼ : ℕ) : ℝ) ≠ 0 := by
        refine div_ne_zero (mul_ne_zero (pow_ne_zero (m + 1) (by norm_num))
          (Real.sqrt_pos.mpr Real.pi_pos).ne')
          (by push_cast; exact mul_ne_zero h2m1_pos hdouble_pos)
      rw [hden_eq, neg_eq_iff_eq_neg, div_eq_iff hden_ne]
      push_cast
      rw [pow_succ]
      calc
        Real.sqrt Real.pi
          = (((-1 : ℝ) ^ m) ^ 2 * ((2 * (m : ℝ) + 1) * ((2 * m - 1)‼ : ℝ))) *
              Real.sqrt Real.pi / ((2 * (m : ℝ) + 1) * ((2 * m - 1)‼ : ℝ)) := by
            rw [hsign2, one_mul, mul_comm, mul_div_assoc,
              div_self (mul_ne_zero h2m1_pos hdouble_pos), mul_one]
        _ = -((2 * (m : ℝ) + 1) * ((-1 : ℝ) ^ m * ((2 * m - 1)‼ : ℝ))) *
              ((-1 : ℝ) ^ m * (-1 : ℝ) * Real.sqrt Real.pi /
                ((2 * (m : ℝ) + 1) * ((2 * m - 1)‼ : ℝ))) := by ring
  rw [hU_eq, h0_eq, h1_eq, ← hf_repr]

/-- Direct simplified form of Equation (9):
`ψₙ(x) = (n! * √π)^(-1/2) * U(-n - 1/2, x * √2)`. -/
theorem hermiteFunction_eq_parabolicCylinderU_mul_sqrt_two (n : ℕ) (x : ℝ) :
    TauCeti.hermiteFunction n x =
      ((n.factorial : ℝ) * Real.sqrt Real.pi) ^ (-(1 / 2 : ℝ)) *
        parabolicCylinderU (-(n : ℝ) - 1 / 2) (x * Real.sqrt 2) := by
  rw [parabolicCylinderU_neg_nat_sub_half, TauCeti.hermiteFunction_def,
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
    show (x * Real.sqrt 2) ^ 2 / 4 = x ^ 2 / 2 by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; ring]
  ring

/-- **Equation (9)** (`main.tex` line 325): with `μ = √(2n + 1)` and `t = x / μ`,
`ψₙ(x) = (n! * √π)^(-1/2) * U(-(1/2) * μ^2, μ * t * √2)`. -/
theorem hermiteFunction_eq_parabolicCylinderU (n : ℕ) (x : ℝ) :
    let μ := Real.sqrt (2 * (n : ℝ) + 1)
    let t := x / μ
    TauCeti.hermiteFunction n x =
      ((n.factorial : ℝ) * Real.sqrt Real.pi) ^ (-(1 / 2 : ℝ)) *
        parabolicCylinderU (-(1 / 2 : ℝ) * μ ^ 2) (μ * t * Real.sqrt 2) := by
  dsimp only
  have hμ_pos : 0 < Real.sqrt (2 * (n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hμ_sq : Real.sqrt (2 * (n : ℝ) + 1) ^ 2 = 2 * (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  rw [show -(1 / 2 : ℝ) * Real.sqrt (2 * (n : ℝ) + 1) ^ 2 = -(n : ℝ) - 1 / 2 by
      rw [hμ_sq]; ring,
    mul_div_cancel₀ _ hμ_pos.ne']
  exact hermiteFunction_eq_parabolicCylinderU_mul_sqrt_two n x

/-! ### 3. Olver–Airy Liouville–Green Phase, Amplitude, and Stirling Prefactor -/

/-- Auxiliary Olver phase function `η(t) = (arccos t - t * √(1 - t^2)) / 2` (DLMF 12.10.23). -/
@[expose] def olverEta (t : ℝ) : ℝ :=
  (Real.arccos t - t * Real.sqrt (1 - t ^ 2)) / 2

/-- Definitional unfolding of `olverEta`. -/
theorem olverEta_def (t : ℝ) :
    olverEta t = (Real.arccos t - t * Real.sqrt (1 - t ^ 2)) / 2 :=
  rfl

/-- Olver–Airy turning-point phase coordinate `ζ(t) = -(3/2 * η(t))^(2/3)` (DLMF 12.10.39). -/
@[expose] def olverZeta (t : ℝ) : ℝ :=
  -((3 / 2 : ℝ) * olverEta t) ^ (2 / 3 : ℝ)

/-- Definitional unfolding of `olverZeta`. -/
theorem olverZeta_def (t : ℝ) :
    olverZeta t = -((3 / 2 : ℝ) * olverEta t) ^ (2 / 3 : ℝ) :=
  rfl

/-- Olver–Airy Liouville–Green amplitude factor `φ(t) = (ζ(t) / (t^2 - 1))^(1/4)`
(DLMF 12.10.40). -/
@[expose] def olverPhi (t : ℝ) : ℝ :=
  (olverZeta t / (t ^ 2 - 1)) ^ (1 / 4 : ℝ)

/-- Definitional unfolding of `olverPhi`. -/
theorem olverPhi_def (t : ℝ) :
    olverPhi t = (olverZeta t / (t ^ 2 - 1)) ^ (1 / 4 : ℝ) :=
  rfl

/-- Value of `olverEta` at the turning point `t = 1`. -/
@[simp, grind =]
theorem olverEta_one : olverEta 1 = 0 := by
  simp [olverEta_def]

/-- Value of `olverEta` at `t = 0`. -/
@[simp, grind =]
theorem olverEta_zero : olverEta 0 = Real.pi / 4 := by
  rw [olverEta_def, Real.arccos_zero, zero_mul, sub_zero]; ring

/-- Value of `olverEta` at the left turning point `t = -1`. -/
@[simp, grind =]
theorem olverEta_neg_one : olverEta (-1) = Real.pi / 2 := by
  simp [olverEta_def]

/-- `olverEta` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_olverEta : Continuous olverEta := by
  rw [funext olverEta_def]
  have hsqrt : Continuous fun t : ℝ ↦ Real.sqrt (1 - t ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  exact (Real.continuous_arccos.sub (continuous_id.mul hsqrt)).div_const 2

/-- Derivative of `olverEta` on the oscillatory interval `(-1, 1)`:
`η'(t) = -√(1 - t^2)`. -/
theorem hasDerivAt_olverEta {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt olverEta (-Real.sqrt (1 - t ^ 2)) t := by
  have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hsqrt_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t2_pos
  have hsqrt_sq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t2_pos.le
  have harc : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - t ^ 2))) t :=
    Real.hasDerivAt_arccos ht.1.ne' ht.2.ne
  have hsub_sq : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by ring)
  have hsq : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
      ((-2 * t) / (2 * Real.sqrt (1 - t ^ 2))) t :=
    hsub_sq.sqrt h1t2_pos.ne'
  have hmul := (hasDerivAt_id t).mul hsq
  have hcomb := ((harc.sub hmul).div_const 2).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (olverEta_def x).symm)
  refine hcomb.congr_deriv ?_
  dsimp only [id_eq]
  field_simp [hsqrt_pos.ne']
  linear_combination hsqrt_sq

/-- Explicit `deriv` formula for `olverEta` on `(-1, 1)`. -/
theorem deriv_olverEta {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv olverEta t = -Real.sqrt (1 - t ^ 2) :=
  (hasDerivAt_olverEta ht).deriv

/-- `olverEta` is strictly decreasing on `[-1, 1]`. -/
theorem strictAntiOn_olverEta : StrictAntiOn olverEta (Set.Icc (-1 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (-1) 1) continuous_olverEta.continuousOn ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [deriv_olverEta ht]
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  exact neg_neg_of_pos (Real.sqrt_pos.mpr h1t2)

/-- `olverEta t > 0` for all `t ∈ (-1, 1)`. -/
theorem olverEta_pos {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : 0 < olverEta t := by
  rw [← olverEta_one]
  exact strictAntiOn_olverEta ⟨ht.1.le, ht.2.le⟩ ⟨by norm_num, le_rfl⟩ ht.2

/-- `olverEta t ≥ 0` for all `t ∈ [-1, 1]`. -/
theorem olverEta_nonneg {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ olverEta t := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · simp
  · rw [← olverEta_one]
    exact (strictAntiOn_olverEta ht ⟨by norm_num, le_rfl⟩ hlt).le

/-- `olverZeta t < 0` on the oscillatory turning-point interval `(-1, 1)`. -/
theorem olverZeta_neg {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : olverZeta t < 0 := by
  rw [olverZeta_def]
  exact neg_neg_of_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) (olverEta_pos ht)) _)

/-- Defining phase relation (`main.tex` lines 339–340) on `[-1, 1]`:
`(2 / 3) * (-ζ(t))^(3/2) = (1/2) * arccos t - (1/2) * t * √(1 - t^2)`. -/
theorem two_thirds_neg_olverZeta_rpow {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (2 / 3 : ℝ) * (-olverZeta t) ^ (3 / 2 : ℝ) =
      (1 / 2 : ℝ) * Real.arccos t - (1 / 2 : ℝ) * t * Real.sqrt (1 - t ^ 2) := by
  have hη : 0 ≤ (3 / 2 : ℝ) * olverEta t := mul_nonneg (by norm_num) (olverEta_nonneg ht)
  rw [olverZeta_def, neg_neg, ← Real.rpow_mul hη,
    show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, olverEta_def]
  ring

/-- `olverPhi t > 0` for all `t ∈ (-1, 1)`. -/
theorem olverPhi_pos {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : 0 < olverPhi t := by
  have hden : t ^ 2 - 1 < 0 := by nlinarith [ht.1, ht.2]
  rw [olverPhi_def]
  exact Real.rpow_pos_of_pos (div_pos_of_neg_of_neg (olverZeta_neg ht) hden) _

/-- Derivative of `olverZeta` on `(-1, 1)`:
`ζ'(t) = (3/2 * η(t))^(-1/3) * √(1 - t^2)`. -/
theorem hasDerivAt_olverZeta {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt olverZeta
      (((3 / 2 : ℝ) * olverEta t) ^ (-(1 / 3 : ℝ)) * Real.sqrt (1 - t ^ 2)) t := by
  have hu_pos : 0 < (3 / 2 : ℝ) * olverEta t := mul_pos (by norm_num) (olverEta_pos ht)
  have hu_deriv : HasDerivAt (fun x : ℝ ↦ (3 / 2 : ℝ) * olverEta x)
      ((3 / 2 : ℝ) * (-Real.sqrt (1 - t ^ 2))) t :=
    (hasDerivAt_olverEta ht).const_mul (3 / 2 : ℝ)
  have hrpow := ((Real.hasDerivAt_rpow_const (p := (2 / 3 : ℝ))
    (Or.inl hu_pos.ne')).comp t hu_deriv).neg
  refine (hrpow.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (olverZeta_def x).symm)).congr_deriv ?_
  rw [show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num]
  ring

/-- `deriv olverZeta t > 0` for all `t ∈ (-1, 1)`. -/
theorem deriv_olverZeta_pos {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : 0 < deriv olverZeta t := by
  rw [(hasDerivAt_olverZeta ht).deriv]
  have hu_pos : 0 < (3 / 2 : ℝ) * olverEta t := mul_pos (by norm_num) (olverEta_pos ht)
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  exact mul_pos (Real.rpow_pos_of_pos hu_pos _) (Real.sqrt_pos.mpr h1t2)

/-- **Liouville–Green eikonal ODE** on `(-1, 1)`:
`ζ(t) * (ζ'(t))^2 = t^2 - 1`. -/
theorem olverZeta_mul_deriv_olverZeta_sq {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    olverZeta t * (deriv olverZeta t) ^ 2 = t ^ 2 - 1 := by
  have hu_pos : 0 < (3 / 2 : ℝ) * olverEta t := mul_pos (by norm_num) (olverEta_pos ht)
  have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rw [olverZeta_def, (hasDerivAt_olverZeta ht).deriv, mul_pow, Real.sq_sqrt h1t2,
    ← Real.rpow_natCast (((3 / 2 : ℝ) * olverEta t) ^ (-(1 / 3 : ℝ))) 2,
    ← Real.rpow_mul hu_pos.le,
    show -(1 / 3 : ℝ) * (2 : ℕ) = -(2 / 3 : ℝ) by norm_num]
  calc
    -((3 / 2 : ℝ) * olverEta t) ^ (2 / 3 : ℝ) *
        (((3 / 2 : ℝ) * olverEta t) ^ (-(2 / 3 : ℝ)) * (1 - t ^ 2))
      = -(((3 / 2 : ℝ) * olverEta t) ^ (2 / 3 : ℝ) *
          ((3 / 2 : ℝ) * olverEta t) ^ (-(2 / 3 : ℝ))) * (1 - t ^ 2) := by ring
    _ = -((3 / 2 : ℝ) * olverEta t) ^ ((2 / 3 : ℝ) + -(2 / 3 : ℝ)) * (1 - t ^ 2) := by
      rw [← Real.rpow_add hu_pos]
    _ = t ^ 2 - 1 := by simp

/-- **Liouville–Green Jacobian relation** on `(-1, 1)`:
`φ(t)^2 * ζ'(t) = 1`. -/
theorem olverPhi_sq_mul_deriv_olverZeta {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    olverPhi t ^ 2 * deriv olverZeta t = 1 := by
  have hdz_pos : 0 < deriv olverZeta t := deriv_olverZeta_pos ht
  have hden : t ^ 2 - 1 ≠ 0 := by nlinarith [ht.1, ht.2]
  have hratio : olverZeta t / (t ^ 2 - 1) = (deriv olverZeta t) ^ (-(2 : ℝ)) := by
    have heik := olverZeta_mul_deriv_olverZeta_sq ht
    rw [Real.rpow_neg hdz_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hden, hdz_pos.ne']
    exact heik
  rw [olverPhi_def, hratio, ← Real.rpow_mul hdz_pos.le,
    show -(2 : ℝ) * (1 / 4 : ℝ) = -(1 / 2 : ℝ) by norm_num,
    ← Real.rpow_natCast ((deriv olverZeta t) ^ (-(1 / 2 : ℝ))) 2,
    ← Real.rpow_mul hdz_pos.le,
    show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num,
    Real.rpow_neg_one]
  exact inv_mul_cancel₀ hdz_pos.ne'

/-- Fourth-power amplitude identity `φ(t)^4 = ζ(t) / (t^2 - 1)` on `(-1, 1)`. -/
theorem olverPhi_pow_four {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    olverPhi t ^ 4 = olverZeta t / (t ^ 2 - 1) := by
  have hden : t ^ 2 - 1 < 0 := by nlinarith [ht.1, ht.2]
  have hq : 0 < olverZeta t / (t ^ 2 - 1) := div_pos_of_neg_of_neg (olverZeta_neg ht) hden
  rw [olverPhi_def, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hq.le,
    show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]

/-- Leading Stirling factor `h(μ) = 2^(-(1/4)*μ^2 - 1/4) * exp(-(1/4)*μ^2) * μ^((1/2)*μ^2 - 1/2)`
in DLMF 12.10.14 (`main.tex` line 343). -/
@[expose] def olverStirlingH (μ : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(1 / 4 : ℝ) * μ ^ 2 - 1 / 4) * Real.exp (-(1 / 4 : ℝ) * μ ^ 2) *
    μ ^ ((1 / 2 : ℝ) * μ ^ 2 - 1 / 2)

/-- Definitional unfolding of `olverStirlingH`. -/
theorem olverStirlingH_def (μ : ℝ) :
    olverStirlingH μ =
      (2 : ℝ) ^ (-(1 / 4 : ℝ) * μ ^ 2 - 1 / 4) * Real.exp (-(1 / 4 : ℝ) * μ ^ 2) *
        μ ^ ((1 / 2 : ℝ) * μ ^ 2 - 1 / 2) :=
  rfl

/-- `olverStirlingH μ` is strictly positive for all `μ > 0`. -/
theorem olverStirlingH_pos {μ : ℝ} (hμ : 0 < μ) : 0 < olverStirlingH μ := by
  rw [olverStirlingH_def]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.exp_pos _))
    (Real.rpow_pos_of_pos hμ _)

/-- Exact algebraic Stirling identity for `olverStirlingH μ`: for `μ > 0` and `z = (1/2) * μ^2`,
`(2 * √π * h(μ))^2 = (2 / μ) * (√(2π) * exp(-z) * z^z * √π)`. -/
theorem olverStirlingH_mul_prefactor_sq {μ : ℝ} (hμ : 0 < μ) :
    let z := (1 / 2 : ℝ) * μ ^ 2
    (2 * Real.sqrt Real.pi * olverStirlingH μ) ^ 2 =
      (2 / μ) * (Real.sqrt (2 * Real.pi) * Real.exp (-z) * z ^ z * Real.sqrt Real.pi) := by
  dsimp only
  set z : ℝ := (1 / 2 : ℝ) * μ ^ 2
  have hz : 0 < z := by dsimp only [z]; positivity
  have hμ_sq : μ ^ 2 = 2 * z := by dsimp only [z]; ring
  have hμ_eq : μ = (2 * z) ^ (1 / 2 : ℝ) := by
    rw [← hμ_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq hμ.le]
  have h2_pow : ((2 : ℝ) ^ (-(1 / 4 : ℝ) * μ ^ 2 - 1 / 4)) ^ 2 = (2 : ℝ) ^ (-z - 1 / 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two, hμ_sq]
    congr 1; push_cast; ring
  have hexp_pow : (Real.exp (-(1 / 4 : ℝ) * μ ^ 2)) ^ 2 = Real.exp (-z) := by
    rw [← Real.exp_nat_mul, hμ_sq]; congr 1; push_cast; ring
  have hμ_pow : (μ ^ ((1 / 2 : ℝ) * μ ^ 2 - 1 / 2)) ^ 2 =
      (2 : ℝ) ^ (z - 1 / 2) * z ^ (z - 1 / 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hμ.le, hμ_sq, hμ_eq,
      ← Real.rpow_mul (by positivity), Real.mul_rpow zero_le_two hz.le]
    congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring
  have h2_comb : (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (-z - 1 / 2) * (2 : ℝ) ^ (z - 1 / 2) = 2 := by
    rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two,
      show (2 : ℝ) + (-z - 1 / 2) + (z - 1 / 2) = 1 by ring, Real.rpow_one]
  have hsqrt_pi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hsqrt_2pi : Real.sqrt (2 * Real.pi) * Real.sqrt Real.pi = Real.sqrt 2 * Real.pi := by
    rw [Real.sqrt_mul zero_le_two, mul_assoc, ← sq, hsqrt_pi_sq]
  have hμ_inv : μ⁻¹ = (Real.sqrt 2)⁻¹ * z ^ (-(1 / 2 : ℝ)) := by
    rw [hμ_eq, Real.mul_rpow zero_le_two hz.le, mul_inv, Real.sqrt_eq_rpow, Real.rpow_neg hz.le]
  have hz_pow : z ^ (-(1 / 2 : ℝ)) * z ^ z = z ^ (z - 1 / 2) := by
    rw [← Real.rpow_add hz]; congr 1; ring
  rw [olverStirlingH_def, mul_pow, mul_pow, mul_pow, mul_pow, h2_pow, hexp_pow, hμ_pow,
    hsqrt_pi_sq, show (2 : ℝ) ^ 2 = (2 : ℝ) ^ (2 : ℝ) by norm_num]
  calc
    (2 : ℝ) ^ (2 : ℝ) * Real.pi * ((2 : ℝ) ^ (-z - 1 / 2) * Real.exp (-z) *
        ((2 : ℝ) ^ (z - 1 / 2) * z ^ (z - 1 / 2)))
      = ((2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (-z - 1 / 2) * (2 : ℝ) ^ (z - 1 / 2)) *
          Real.pi * Real.exp (-z) * z ^ (z - 1 / 2) := by ring
    _ = 2 * Real.pi * Real.exp (-z) * z ^ (z - 1 / 2) := by rw [h2_comb]
    _ = (2 * ((Real.sqrt 2)⁻¹ * z ^ (-(1 / 2 : ℝ)))) *
          (Real.sqrt 2 * Real.pi * Real.exp (-z) * z ^ z) := by
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      calc
        2 * Real.pi * Real.exp (-z) * z ^ (z - 1 / 2)
          = 2 * Real.pi * Real.exp (-z) * (z ^ (-(1 / 2 : ℝ)) * z ^ z) := by rw [hz_pow]
        _ = (2 * ((Real.sqrt 2)⁻¹ * z ^ (-(1 / 2 : ℝ)))) *
              (Real.sqrt 2 * Real.pi * Real.exp (-z) * z ^ z) := by
          field_simp [hs2]
    _ = (2 / μ) * (Real.sqrt (2 * Real.pi) * Real.exp (-z) * z ^ z * Real.sqrt Real.pi) := by
      rw [← hμ_inv, div_eq_mul_inv]
      linear_combination (2 * μ⁻¹ * Real.exp (-z) * z ^ z) * hsqrt_2pi.symm

/-- Unsquared Stirling identity for `olverStirlingH μ`: for `μ > 0` and `z = (1/2) * μ^2`,
`2 * √π * √(μ / 2) * h(μ) = (√(2π) * exp(-z) * z^z * √π)^(1/2)`. -/
theorem two_mul_sqrt_pi_mul_sqrt_half_mul_olverStirlingH {μ : ℝ} (hμ : 0 < μ) :
    let z := (1 / 2 : ℝ) * μ ^ 2
    2 * Real.sqrt Real.pi * Real.sqrt (μ / 2) * olverStirlingH μ =
      (Real.sqrt (2 * Real.pi) * Real.exp (-z) * z ^ z * Real.sqrt Real.pi) ^ (1 / 2 : ℝ) := by
  dsimp only
  set z := (1 / 2 : ℝ) * μ ^ 2
  have hsq := olverStirlingH_mul_prefactor_sq hμ
  dsimp only at hsq
  have hLHS_pos : 0 < 2 * Real.sqrt Real.pi * Real.sqrt (μ / 2) * olverStirlingH μ :=
    mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos))
      (Real.sqrt_pos.mpr (by positivity))) (olverStirlingH_pos hμ)
  have hRHS_pos : 0 < Real.sqrt (2 * Real.pi) * Real.exp (-z) * z ^ z * Real.sqrt Real.pi := by
    have hz : 0 < z := by dsimp only [z]; positivity
    exact mul_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _))
      (Real.rpow_pos_of_pos hz _)) (Real.sqrt_pos.mpr Real.pi_pos)
  rw [← Real.sqrt_eq_rpow]
  refine (sq_eq_sq₀ hLHS_pos.le (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt hRHS_pos.le,
    show (2 * Real.sqrt Real.pi * Real.sqrt (μ / 2) * olverStirlingH μ) ^ 2 =
      (Real.sqrt (μ / 2)) ^ 2 * (2 * Real.sqrt Real.pi * olverStirlingH μ) ^ 2 by ring,
    Real.sq_sqrt (by positivity), hsq]
  dsimp only [z]
  field_simp [hμ.ne']

/-- Half-integer Gamma evaluation `n! = Γ(1/2 + (n + 1/2))` (`main.tex` line 347). -/
theorem factorial_eq_Gamma_one_half_add (n : ℕ) :
    (n.factorial : ℝ) = Real.Gamma (1 / 2 + ((n : ℝ) + 1 / 2)) := by
  rw [show (1 / 2 : ℝ) + ((n : ℝ) + 1 / 2) = (n : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial]

/-- Exact Robbins–Stirling ratio identity connecting `(n! * √π)^(-1/2)` and
`2 * √π * √(μ / 2) * olverStirlingH μ` (`μ = √(2n + 1)`) for every `n ≥ 1`. -/
theorem factorial_mul_sqrt_pi_rpow_neg_half_mul_olverStirlingH {n : ℕ} (hn : 1 ≤ n) :
    let μ := Real.sqrt (2 * (n : ℝ) + 1)
    ((n.factorial : ℝ) * Real.sqrt Real.pi) ^ (-(1 / 2 : ℝ)) *
        (2 * Real.sqrt Real.pi * Real.sqrt (μ / 2) * olverStirlingH μ) =
      ((1 + 1 / (2 * (n : ℝ))) ^ n * Real.exp (-(1 / 2 : ℝ)) *
        Real.sqrt (1 + 1 / (2 * (n : ℝ))) * Real.exp (-Real.robbinsRem n)) ^ (1 / 2 : ℝ) := by
  dsimp only
  set μ := Real.sqrt (2 * (n : ℝ) + 1)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (by positivity)
  have hμ_sq : μ ^ 2 = 2 * (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  set z : ℝ := (1 / 2 : ℝ) * μ ^ 2
  have hz_eq : z = (n : ℝ) + 1 / 2 := by dsimp only [z]; rw [hμ_sq]; ring
  have hz_pos : 0 < z := by linarith
  have hfac_pos : 0 < (n.factorial : ℝ) * Real.sqrt Real.pi := by positivity
  rw [two_mul_sqrt_pi_mul_sqrt_half_mul_olverStirlingH hμ_pos]
  rw [Real.rpow_neg hfac_pos.le, ← Real.inv_rpow hfac_pos.le,
    ← Real.mul_rpow (inv_nonneg.mpr hfac_pos.le) (by positivity)]
  congr 1
  rw [Real.factorial_eq_stirling_mul_exp_robbinsRem hn]
  have hst : Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
      Real.exp (Real.robbinsRem n) * Real.sqrt Real.pi =
      Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) * (n : ℝ) ^ n * Real.exp (-(n : ℝ)) *
        Real.exp (Real.robbinsRem n) * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by positivity), div_pow, ← Real.exp_nat_mul, mul_one,
      div_eq_mul_inv, ← Real.exp_neg]
    ring
  rw [hst]
  have hsqrt_z : z ^ z = (n : ℝ) ^ n * (1 + 1 / (2 * (n : ℝ))) ^ n *
      Real.sqrt (n : ℝ) * Real.sqrt (1 + 1 / (2 * (n : ℝ))) := by
    have hdiv : z = (n : ℝ) * (1 + 1 / (2 * (n : ℝ))) := by
      rw [hz_eq]; field_simp [hn_pos.ne']
    nth_rw 2 [hz_eq]
    rw [Real.rpow_add hz_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow,
      hdiv, mul_pow, Real.sqrt_mul hn_pos.le]
    ring
  rw [inv_mul_eq_div, hsqrt_z,
    show -(1 / 2 * μ ^ 2) = -(n : ℝ) + -(1 / 2 : ℝ) by rw [hμ_sq]; ring, Real.exp_add]
  have hs2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hnp : (n : ℝ) ^ n ≠ 0 := pow_ne_zero n hn_pos.ne'
  have hexpn : Real.exp (-(n : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
  have hexpr : Real.exp (Real.robbinsRem n) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hs2pi, hspi, hsn, hnp, hexpn, hexpr]
  rw [← Real.exp_add]; simp

/-- **Asymptotic normalization ratio**:
`(n! * √π)^(-1/2) * (2 * √π * √(μ / 2) * h(μ)) → 1` as `n → ∞` (with `μ = √(2n + 1)`). -/
theorem tendsto_hermite_olverStirlingH_ratio :
    Tendsto (fun n : ℕ ↦
      let μ := Real.sqrt (2 * (n : ℝ) + 1)
      ((n.factorial : ℝ) * Real.sqrt Real.pi) ^ (-(1 / 2 : ℝ)) *
        (2 * Real.sqrt Real.pi * Real.sqrt (μ / 2) * olverStirlingH μ)) atTop (𝓝 1) := by
  have hpow : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + 1 / (2 * (n : ℝ))) ^ n)
      atTop (𝓝 (Real.exp (1 / 2))) := by
    have hlog := (Real.tendsto_mul_log_one_add_div_atTop (1 / 2)).comp tendsto_natCast_atTop_atTop
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1_pos : 0 < (1 : ℝ) + (1 / 2 : ℝ) / (n : ℝ) := by positivity
    dsimp only [Function.comp_apply]
    rw [Real.exp_nat_mul, Real.exp_log h1_pos,
      show (1 / 2 : ℝ) / (n : ℝ) = 1 / (2 * (n : ℝ)) by ring]
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (1 + 1 / (2 * (n : ℝ)))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (2 * (n : ℝ))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_one_div_atTop_nhds_zero_nat).const_mul (1 / 2 : ℝ) |>.congr (fun n ↦ by ring))
    have hc := (Real.continuous_sqrt.continuousAt.tendsto.comp h1).congr
      (fun n ↦ rfl)
    simpa [Function.comp_def] using hc
  have hrem : Tendsto (fun n : ℕ ↦ Real.exp (-Real.robbinsRem n)) atTop (𝓝 1) := by
    have h0 : Tendsto Real.robbinsRem atTop (𝓝 0) := by
      have h12 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (12 * (n : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_atTop_nhds_zero_nat).const_mul (1 / 12 : ℝ)
          |>.congr (fun n ↦ by ring)
      have h144 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (144 * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
        have hsq := ((tendsto_one_div_atTop_nhds_zero_nat).pow 2).const_mul (1 / 144 : ℝ)
        simpa [one_div, mul_inv_rev] using (hsq.congr fun n ↦ by ring)
      have hd : Tendsto (fun n : ℕ ↦ Real.robbinsRem n - 1 / (12 * (n : ℝ))) atTop (𝓝 0) :=
        squeeze_zero_norm' (a := fun n : ℕ ↦ 1 / (144 * (n : ℝ) ^ 2))
          (by filter_upwards [eventually_ge_atTop 1] with n hn
              simpa [Real.norm_eq_abs] using Real.robbinsRem_sub_inv_twelve_mul_abs_le hn) h144
      simpa using hd.add h12
    have hc := (Real.continuous_exp.continuousAt.tendsto.comp h0.neg).congr (fun n ↦ rfl)
    simpa [Function.comp_def] using hc
  have hinner : Tendsto (fun n : ℕ ↦
      (1 + 1 / (2 * (n : ℝ))) ^ n * Real.exp (-(1 / 2 : ℝ)) *
        Real.sqrt (1 + 1 / (2 * (n : ℝ))) * Real.exp (-Real.robbinsRem n)) atTop (𝓝 1) := by
    have hmul := ((hpow.mul_const (Real.exp (-(1 / 2 : ℝ)))).mul hsqrt).mul hrem
    refine hmul.trans (by rw [← Real.exp_add]; simp)
  have hrpow : Tendsto (fun n : ℕ ↦
      ((1 + 1 / (2 * (n : ℝ))) ^ n * Real.exp (-(1 / 2 : ℝ)) *
        Real.sqrt (1 + 1 / (2 * (n : ℝ))) * Real.exp (-Real.robbinsRem n)) ^ (1 / 2 : ℝ))
      atTop (𝓝 1) := by
    have hc := ((Real.continuousAt_rpow_const (1 : ℝ) (1 / 2 : ℝ)
      (Or.inl one_ne_zero)).tendsto.comp hinner).congr (fun n ↦ rfl)
    simpa [Function.comp_def] using hc
  refine hrpow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (factorial_mul_sqrt_pi_rpow_neg_half_mul_olverStirlingH hn).symm

/-- The unrescaled product `(n! * √π)^(-1/2) * (2 * √π * h(μ))` decays as `~ √(2 / μ) → 0`. -/
theorem tendsto_hermite_olverStirlingH_raw :
    Tendsto (fun n : ℕ ↦
      let μ := Real.sqrt (2 * (n : ℝ) + 1)
      ((n.factorial : ℝ) * Real.sqrt Real.pi) ^ (-(1 / 2 : ℝ)) *
        (2 * Real.sqrt Real.pi * olverStirlingH μ)) atTop (𝓝 0) := by
  have hμ : Tendsto (fun n : ℕ ↦ Real.sqrt (2 * (n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
  have hdiv : Tendsto (fun n : ℕ ↦ Real.sqrt (2 / Real.sqrt (2 * (n : ℝ) + 1))) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ 2 / Real.sqrt (2 * (n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hμ
    have hc := (Real.continuous_sqrt.continuousAt.tendsto.comp ht).congr (fun n ↦ rfl)
    simpa [Function.comp_def] using hc
  have hmul := tendsto_hermite_olverStirlingH_ratio.mul hdiv
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards with n
  set μ := Real.sqrt (2 * (n : ℝ) + 1)
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_id : Real.sqrt (μ / 2) * Real.sqrt (2 / μ) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show μ / 2 * (2 / μ) = 1 by field_simp [hμ_pos.ne'],
      Real.sqrt_one]
  calc
    ((n.factorial : ℝ) * Real.sqrt Real.pi) ^ (-(1 / 2 : ℝ)) *
        (2 * Real.sqrt Real.pi * Real.sqrt (μ / 2) * olverStirlingH μ) * Real.sqrt (2 / μ)
      = ((n.factorial : ℝ) * Real.sqrt Real.pi) ^ (-(1 / 2 : ℝ)) *
          (2 * Real.sqrt Real.pi * olverStirlingH μ) * (Real.sqrt (μ / 2) * Real.sqrt (2 / μ)) := by
        ring
    _ = ((n.factorial : ℝ) * Real.sqrt Real.pi) ^ (-(1 / 2 : ℝ)) *
          (2 * Real.sqrt Real.pi * olverStirlingH μ) := by rw [hsqrt_id, mul_one]

/-- **Exact Appendix A prefactor factorization** (`main.tex` lines 573–574):
rewrites the MATLAB logarithmic prefactor in terms of `(n! * √π)^(-1/2)`, `2 * √π * μ^(1/3)`,
and `olverStirlingH μ` (`μ = √(2n + 1)`). -/
theorem appendixA_prefactor_eq (n : ℕ) :
    let μ2 := 2 * (n : ℝ) + 1
    let μ := Real.sqrt μ2
    Real.pi ^ (1 / 4 : ℝ) * Real.exp (-Real.log (Real.Gamma ((n : ℝ) + 1)) / 2 +
        (μ2 / 4 - 1 / 12) * Real.log μ2 - (μ2 - 3) * Real.log 2 / 4 - μ2 / 4) =
      ((n.factorial : ℝ) * Real.sqrt Real.pi) ^ (-(1 / 2 : ℝ)) *
        (2 * Real.sqrt Real.pi * μ ^ (1 / 3 : ℝ) * olverStirlingH μ) := by
  dsimp only
  set μ2 : ℝ := 2 * (n : ℝ) + 1
  set μ : ℝ := Real.sqrt μ2
  have hμ2_pos : 0 < μ2 := by dsimp only [μ2]; positivity
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hμ2_pos
  have hμ_sq : μ ^ 2 = μ2 := Real.sq_sqrt hμ2_pos.le
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
  rw [Real.Gamma_nat_eq_factorial, show -Real.log (n.factorial : ℝ) / 2 +
      (μ2 / 4 - 1 / 12) * Real.log μ2 - (μ2 - 3) * Real.log 2 / 4 - μ2 / 4 =
      Real.log (n.factorial : ℝ) * -(1 / 2 : ℝ) +
        (Real.log μ2 * (μ2 / 4 - 1 / 12) +
          (Real.log 2 * (-(μ2 - 3) / 4) + -(μ2 / 4))) by ring,
    Real.exp_add, Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos hfac_pos,
    ← Real.rpow_def_of_pos hμ2_pos, ← Real.rpow_def_of_pos zero_lt_two]
  have hpi : Real.pi ^ (1 / 4 : ℝ) =
      (Real.sqrt Real.pi) ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_add Real.pi_pos]
    congr 1; norm_num
  have hfac_sqrt : ((n.factorial : ℝ) * Real.sqrt Real.pi) ^ (-(1 / 2 : ℝ)) =
      (n.factorial : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt Real.pi) ^ (-(1 / 2 : ℝ)) :=
    Real.mul_rpow hfac_pos.le (Real.sqrt_nonneg _)
  have hμ_rpow : μ2 ^ (μ2 / 4 - 1 / 12) =
      μ ^ (1 / 3 : ℝ) * μ ^ ((1 / 2 : ℝ) * μ ^ 2 - 1 / 2) := by
    have hμ_eq : μ = μ2 ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow μ2
    rw [← Real.rpow_add hμ_pos,
      show (1 / 3 : ℝ) + ((1 / 2 : ℝ) * μ ^ 2 - 1 / 2) = (1 / 2 : ℝ) * μ2 - 1 / 6 by
        rw [hμ_sq]; ring,
      hμ_eq, ← Real.rpow_mul hμ2_pos.le]
    congr 1; ring
  have h2_rpow : (2 : ℝ) ^ (-(μ2 - 3) / 4) = 2 * (2 : ℝ) ^ (-(1 / 4 : ℝ) * μ ^ 2 - 1 / 4) := by
    rw [show -(μ2 - 3) / 4 = 1 + (-(1 / 4 : ℝ) * μ ^ 2 - 1 / 4) by rw [hμ_sq]; ring,
      Real.rpow_add zero_lt_two, Real.rpow_one]
  rw [olverStirlingH_def, hpi, hfac_sqrt, hμ_rpow, h2_rpow,
    show -(μ2 / 4) = -(1 / 4 : ℝ) * μ ^ 2 by rw [hμ_sq]; ring]
  ring

/-- Explicit two-term Olver–Airy asymptotic evaluator `airyHermiteApprox n x` from Appendix A
(`main.tex` lines 546–574, `herm_func` `else` branch using `Real.airyAi` and `deriv Real.airyAi`).
Evaluates the DLMF 12.10.35 Airy expansion in terms of `olverZeta` and `olverPhi`. -/
@[expose] def airyHermiteApprox (n : ℕ) (x : ℝ) : ℝ :=
  let μ2 : ℝ := 2 * (n : ℝ) + 1
  let t : ℝ := x / Real.sqrt μ2
  let t2 : ℝ := t ^ 2
  let ζ : ℝ := olverZeta t
  let phi : ℝ := olverPhi t
  let a1 : ℝ := 15 / 144
  let b1 : ℝ := -(7 / 5) * a1
  let a2 : ℝ := 5 * 7 * 9 * 11 / 2 / 144 ^ 2
  let b2 : ℝ := -(13 / 11) * a2
  let a3 : ℝ := 7 * 9 * 11 * 13 * 15 * 17 / 6 / 144 ^ 3
  let u1 : ℝ := (t2 - 6) * t / 24
  let u2 : ℝ := ((-9 * t2 + 249) * t2 + 145) / 1152
  let u3 : ℝ :=
    ((((-4042 * t2 + 18189) * t2 - 28287) * t2 - 151995) * t2 - 259290) * t / 414720
  let phi6 : ℝ := phi ^ 6
  let A0 : ℝ := 1
  let B0 : ℝ := -(phi6 * u1 + a1) / ζ ^ 2
  let A1 : ℝ := ((phi6 * u2 + b1 * u1) * phi6 + b2) / ζ ^ 3
  let B1 : ℝ := -(((phi6 * u3 + a1 * u2) * phi6 + a2 * u1) * phi6 + a3) / ζ ^ 5
  let airy0 : ℝ := Real.airyAi (μ2 ^ (2 / 3 : ℝ) * ζ)
  let airy1 : ℝ := deriv Real.airyAi (μ2 ^ (2 / 3 : ℝ) * ζ)
  let val : ℝ := airy0 * (A0 + A1 / μ2 ^ 2) + (airy1 / μ2 ^ (4 / 3 : ℝ)) * (B0 + B1 / μ2 ^ 2)
  let gPoly : ℝ :=
    (((-4027 / 4976640 / μ2 + 1003 / 103680) / μ2 + 1 / 576) / μ2 - 1 / 24) / μ2 + 1
  let g : ℝ := gPoly * Real.exp (-Real.log (Real.Gamma ((n : ℝ) + 1)) / 2 +
    (μ2 / 4 - 1 / 12) * Real.log μ2 - (μ2 - 3) * Real.log 2 / 4 - μ2 / 4)
  (Real.pi ^ (1 / 4 : ℝ) * g) * phi * val

/-- Definitional unfolding of `airyHermiteApprox`. -/
theorem airyHermiteApprox_def (n : ℕ) (x : ℝ) :
    airyHermiteApprox n x =
      let μ2 : ℝ := 2 * (n : ℝ) + 1
      let t : ℝ := x / Real.sqrt μ2
      let t2 : ℝ := t ^ 2
      let ζ : ℝ := olverZeta t
      let phi : ℝ := olverPhi t
      let a1 : ℝ := 15 / 144
      let b1 : ℝ := -(7 / 5) * a1
      let a2 : ℝ := 5 * 7 * 9 * 11 / 2 / 144 ^ 2
      let b2 : ℝ := -(13 / 11) * a2
      let a3 : ℝ := 7 * 9 * 11 * 13 * 15 * 17 / 6 / 144 ^ 3
      let u1 : ℝ := (t2 - 6) * t / 24
      let u2 : ℝ := ((-9 * t2 + 249) * t2 + 145) / 1152
      let u3 : ℝ :=
        ((((-4042 * t2 + 18189) * t2 - 28287) * t2 - 151995) * t2 - 259290) * t / 414720
      let phi6 : ℝ := phi ^ 6
      let A0 : ℝ := 1
      let B0 : ℝ := -(phi6 * u1 + a1) / ζ ^ 2
      let A1 : ℝ := ((phi6 * u2 + b1 * u1) * phi6 + b2) / ζ ^ 3
      let B1 : ℝ := -(((phi6 * u3 + a1 * u2) * phi6 + a2 * u1) * phi6 + a3) / ζ ^ 5
      let airy0 : ℝ := Real.airyAi (μ2 ^ (2 / 3 : ℝ) * ζ)
      let airy1 : ℝ := deriv Real.airyAi (μ2 ^ (2 / 3 : ℝ) * ζ)
      let val : ℝ := airy0 * (A0 + A1 / μ2 ^ 2) + (airy1 / μ2 ^ (4 / 3 : ℝ)) * (B0 + B1 / μ2 ^ 2)
      let gPoly : ℝ :=
        (((-4027 / 4976640 / μ2 + 1003 / 103680) / μ2 + 1 / 576) / μ2 - 1 / 24) / μ2 + 1
      let g : ℝ := gPoly * Real.exp (-Real.log (Real.Gamma ((n : ℝ) + 1)) / 2 +
        (μ2 / 4 - 1 / 12) * Real.log μ2 - (μ2 - 3) * Real.log 2 / 4 - μ2 / 4)
      (Real.pi ^ (1 / 4 : ℝ) * g) * phi * val :=
  rfl

end Papers.arxiv_2604_02041

end
