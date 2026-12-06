module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariadna Ribes Metidieri, Béatrice Bonga,
   Badri Krishnan, José Luis Jaramillo, "Universality in the Transition from Inspiral to Plunge
   for Extreme-Mass-Ratio-Inspirals: High-Accuracy Analytic Solutions and Catastrophe Theory",
   arXiv:2606.13786 (v2), https://arxiv.org/abs/2606.13786. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Kerr Geodesics, Equilibria, and Multiscale Reduction to Painlevé I

Standard Lean axioms formalization of Kerr timelike geodesic potentials, circular and
innermost stable spherical orbits (ISSO/ISCO), triple-root factorization, Schwarzschild and
equatorial Kerr ISCO formulas (with a verified repair to Eq. (11b)), and the
multiscale reduction of near-ISSO dynamics to the first Painlevé equation.

## Main declarations

- **Geodesic potentials**: `kerrDelta`, `kerrRadialPot`, `kerrRadialPoly`, `kerrPolarPot`,
  `kerrPolarZetaPot`, `kerrPhiPot`, `kerrTPot`, `carter_nonneg_of_bound_polar`,
  `carter_pos_of_nonEquatorial`.
- **Circularity, inclination, and ISSO**: `IsCircularOrbit`, `IsISSO`, `inclinationThetaMin`,
  `inclinationThetaMax`, `vieta_const_kerrRadialPoly`, `kerrRadialPot_tripleRoot`,
  `isISSO_of_tripleRoot`, `fourthRoot_eq_of_tripleRoot`, `kerrRadialPot_eq_tripleRoot_of_isISSO`.
- **Schwarzschild and Kerr equatorial ISCO**: `schwarzschildCircularEnergy`,
  `schwarzschildCircularL`, `schwarzschildCircularQ`, `schwarzschildCircular_isCircularOrbit`,
  `schwarzschildISCO_isISSO`, `kerrZ1`, `kerrZ2`, `kerrEquatorialISCORadius`,
  `kerrEquatorialEnergyPrinted`, `kerrEquatorialEnergy`, `kerrEquatorialL`,
  `erratum_eq11b_counterexample`, `kerrEquatorialCircular_repaired`,
  `kerrEquatorialISCO_repaired`, `kerrEquatorialISCORadius_isISSO`.
- **Multiscale reduction to Painlevé I**: `secondOrderRadialODE`, `circular_frequency_ratio`,
  `transitionCoeffA`, `transitionCoeffB`, `kerrRadialPot_taylor_ISSO`,
  `half_deriv_kerrRadialPot_taylor_ISSO`, `painleveI_rescaling`,
  `schwarzschild_transition_witness`, `kerr_equatorial_81_169_witness`.

## Source correspondence

Formalizes `main.tex`, Sec. II.A–II.B (lines 192–420):
- Eq. (1), lines 199–212: `kerrDelta`, `kerrRadialPot`, `kerrPolarPot`, `kerrPhiPot`, `kerrTPot`.
- Eq. (2), lines 216–218: `kerrRadialPoly`, `vieta_const_kerrRadialPoly`.
- Eq. (3), lines 223–225: `kerrPolarZetaPot`, `kerrPolarZetaPot_cos`,
  `carter_nonneg_of_bound_polar`, `carter_pos_of_nonEquatorial`.
- Eqs. (4)–(9), lines 235–269: `IsCircularOrbit`, `inclinationThetaMin`, `IsISSO`,
  `kerrRadialPot_tripleRoot`, `isISSO_of_tripleRoot`, `fourthRoot_eq_of_tripleRoot`.
- Eqs. (10a)–(10d), lines 278–283: `schwarzschildCircularEnergy`, `schwarzschildCircularL`,
  `schwarzschildCircularQ`, `schwarzschildCircular_isCircularOrbit`, `schwarzschildISCO_isISSO`.
- Eqs. (11a)–(12b), lines 286–297: `kerrZ1`, `kerrZ2`, `kerrEquatorialISCORadius`,
  `kerrEquatorialEnergy`, `kerrEquatorialL`, `kerrEquatorialCircular_repaired`,
  `kerrEquatorialISCO_repaired`.
- Eqs. (13)–(25), lines 334–418: `secondOrderRadialODE`, `circular_frequency_ratio`,
  `transitionCoeffA`, `transitionCoeffB`, `kerrRadialPot_taylor_ISSO`,
  `half_deriv_kerrRadialPot_taylor_ISSO`, `painleveI_rescaling`.

## Formalization notes

- **Eq. (11b) (`main.tex:288`)**: The printed denominator
  `\sqrt{1 - 3v^2 \pm \chi v^3}` omits a factor of `2` in the spin-orbit term; the sharp
  repair is `\sqrt{1 - 3v^2 \pm 2 \chi v^3}`. Disproved at `M = 1`, `χ = 81 / 169`,
  `r₀ = 729 / 169` (`erratum_eq11b_counterexample`) and repaired uniformly in
  `kerrEquatorialCircular_repaired` and `kerrEquatorialISCO_repaired`.
-/

public section

namespace Papers.arxiv_2606_13786

open Polynomial Set
open scoped Topology

private lemma hasDerivAt_quartic (c₄ c₃ c₂ c₁ c₀ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c₄ * t ^ 4 + c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀)
      (4 * c₄ * x ^ 3 + 3 * c₃ * x ^ 2 + 2 * c₂ * x + c₁) x := by
  have hx := hasDerivAt_id' x
  have h := (((((hasDerivAt_const x c₄).fun_mul (hx.fun_pow 4)).fun_add
    ((hasDerivAt_const x c₃).fun_mul (hx.fun_pow 3))).fun_add
    ((hasDerivAt_const x c₂).fun_mul (hx.fun_pow 2))).fun_add
    ((hasDerivAt_const x c₁).fun_mul hx)).fun_add (hasDerivAt_const x c₀)
  exact h.congr_deriv (by ring)

private lemma deriv_quartic {f : ℝ → ℝ} (c₄ c₃ c₂ c₁ c₀ : ℝ)
    (hf : ∀ t, f t = c₄ * t ^ 4 + c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀) (x : ℝ) :
    deriv f x = 4 * c₄ * x ^ 3 + 3 * c₃ * x ^ 2 + 2 * c₂ * x + c₁ := by
  rw [show f = fun t ↦ c₄ * t ^ 4 + c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀ from funext hf]
  exact (hasDerivAt_quartic c₄ c₃ c₂ c₁ c₀ x).deriv

/-! ### 1. Kerr Geodesic Potentials and Polar Carter Positivity -/

/-- Kerr horizon function $\Delta(r) = r^2 - 2 M r + a^2$. -/
def kerrDelta (M a r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2
theorem kerrDelta_def (M a : ℝ) :
    kerrDelta M a = fun r ↦ r ^ 2 - 2 * M * r + a ^ 2 := by rfl
@[simp, grind =] theorem kerrDelta_apply (M a r : ℝ) :
    kerrDelta M a r = r ^ 2 - 2 * M * r + a ^ 2 := by rfl

/-- Kerr radial geodesic potential $R(r)$ in Mino time. -/
def kerrRadialPot (M a E L Q r : ℝ) : ℝ :=
  (E * (r ^ 2 + a ^ 2) - a * L) ^ 2 - kerrDelta M a r * (r ^ 2 + (L - a * E) ^ 2 + Q)
theorem kerrRadialPot_def (M a E L Q : ℝ) :
    kerrRadialPot M a E L Q = fun r ↦
      (E * (r ^ 2 + a ^ 2) - a * L) ^ 2 - kerrDelta M a r * (r ^ 2 + (L - a * E) ^ 2 + Q) := by
  rfl
@[simp, grind =] theorem kerrRadialPot_apply (M a E L Q r : ℝ) :
    kerrRadialPot M a E L Q r =
      (E * (r ^ 2 + a ^ 2) - a * L) ^ 2 - kerrDelta M a r * (r ^ 2 + (L - a * E) ^ 2 + Q) := by
  rfl

/-- Kerr radial geodesic potential as an explicit quartic polynomial in $r$. -/
noncomputable def kerrRadialPoly (M a E L Q : ℝ) : ℝ[X] :=
  C (E ^ 2 - 1) * X ^ 4 + C (2 * M) * X ^ 3 + C (a ^ 2 * (E ^ 2 - 1) - L ^ 2 - Q) * X ^ 2 +
    C (2 * M * ((L - a * E) ^ 2 + Q)) * X - C (a ^ 2 * Q)
theorem kerrRadialPoly_def (M a E L : ℝ) :
    kerrRadialPoly M a E L = fun Q ↦
      C (E ^ 2 - 1) * X ^ 4 + C (2 * M) * X ^ 3 + C (a ^ 2 * (E ^ 2 - 1) - L ^ 2 - Q) * X ^ 2 +
        C (2 * M * ((L - a * E) ^ 2 + Q)) * X - C (a ^ 2 * Q) := by rfl
@[simp, grind =] theorem kerrRadialPoly_apply (M a E L Q : ℝ) :
    kerrRadialPoly M a E L Q =
      C (E ^ 2 - 1) * X ^ 4 + C (2 * M) * X ^ 3 + C (a ^ 2 * (E ^ 2 - 1) - L ^ 2 - Q) * X ^ 2 +
        C (2 * M * ((L - a * E) ^ 2 + Q)) * X - C (a ^ 2 * Q) := by rfl

/-- Evaluation of `kerrRadialPoly` coincides pointwise with `kerrRadialPot`. -/
theorem eval_kerrRadialPoly (M a E L Q r : ℝ) :
    (kerrRadialPoly M a E L Q).eval r = kerrRadialPot M a E L Q r := by
  simp only [kerrRadialPoly_apply, kerrRadialPot_apply, kerrDelta_apply,
    eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

/-- Constant term of `kerrRadialPoly` equals $-a^2 Q$. -/
theorem coeff_zero_kerrRadialPoly (M a E L Q : ℝ) :
    (kerrRadialPoly M a E L Q).coeff 0 = -(a ^ 2 * Q) := by
  simp only [kerrRadialPoly_apply, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X,
    coeff_C, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_sub]

/-- First radial derivative of `kerrRadialPot`. -/
def kerrRadialPotDr (M a E L Q r : ℝ) : ℝ :=
  4 * (E ^ 2 - 1) * r ^ 3 + 6 * M * r ^ 2 + 2 * (a ^ 2 * (E ^ 2 - 1) - L ^ 2 - Q) * r +
    2 * M * ((L - a * E) ^ 2 + Q)
theorem kerrRadialPotDr_def (M a E L Q : ℝ) :
    kerrRadialPotDr M a E L Q = fun r ↦
      4 * (E ^ 2 - 1) * r ^ 3 + 6 * M * r ^ 2 + 2 * (a ^ 2 * (E ^ 2 - 1) - L ^ 2 - Q) * r +
        2 * M * ((L - a * E) ^ 2 + Q) := by rfl
@[simp, grind =] theorem kerrRadialPotDr_apply (M a E L Q r : ℝ) :
    kerrRadialPotDr M a E L Q r =
      4 * (E ^ 2 - 1) * r ^ 3 + 6 * M * r ^ 2 + 2 * (a ^ 2 * (E ^ 2 - 1) - L ^ 2 - Q) * r +
        2 * M * ((L - a * E) ^ 2 + Q) := by rfl

/-- Second radial derivative of `kerrRadialPot`. -/
def kerrRadialPotDr2 (M a E L Q r : ℝ) : ℝ :=
  12 * (E ^ 2 - 1) * r ^ 2 + 12 * M * r + 2 * (a ^ 2 * (E ^ 2 - 1) - L ^ 2 - Q)
theorem kerrRadialPotDr2_def (M a E L Q : ℝ) :
    kerrRadialPotDr2 M a E L Q = fun r ↦
      12 * (E ^ 2 - 1) * r ^ 2 + 12 * M * r + 2 * (a ^ 2 * (E ^ 2 - 1) - L ^ 2 - Q) := by rfl
@[simp, grind =] theorem kerrRadialPotDr2_apply (M a E L Q r : ℝ) :
    kerrRadialPotDr2 M a E L Q r =
      12 * (E ^ 2 - 1) * r ^ 2 + 12 * M * r + 2 * (a ^ 2 * (E ^ 2 - 1) - L ^ 2 - Q) := by rfl

/-- Third radial derivative of `kerrRadialPot`. -/
def kerrRadialPotDr3 (M E r : ℝ) : ℝ := 24 * (E ^ 2 - 1) * r + 12 * M
theorem kerrRadialPotDr3_def (M E : ℝ) :
    kerrRadialPotDr3 M E = fun r ↦ 24 * (E ^ 2 - 1) * r + 12 * M := by rfl
@[simp, grind =] theorem kerrRadialPotDr3_apply (M E r : ℝ) :
    kerrRadialPotDr3 M E r = 24 * (E ^ 2 - 1) * r + 12 * M := by rfl

/-- Formal polynomial derivative of `kerrRadialPoly` evaluates to `kerrRadialPotDr`. -/
theorem eval_derivative_kerrRadialPoly (M a E L Q r : ℝ) :
    (Polynomial.derivative (kerrRadialPoly M a E L Q)).eval r = kerrRadialPotDr M a E L Q r := by
  simp only [kerrRadialPoly_apply, kerrRadialPotDr_apply, derivative_sub, derivative_add,
    derivative_C_mul, derivative_X_pow, derivative_X, derivative_C, Nat.cast_ofNat,
    eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero]
  ring

/-- Second formal polynomial derivative of `kerrRadialPoly` evaluates to `kerrRadialPotDr2`. -/
theorem eval_derivative_derivative_kerrRadialPoly (M a E L Q r : ℝ) :
    (Polynomial.derivative (Polynomial.derivative (kerrRadialPoly M a E L Q))).eval r =
      kerrRadialPotDr2 M a E L Q r := by
  simp only [kerrRadialPoly_apply, kerrRadialPotDr2_apply, derivative_sub, derivative_add,
    derivative_C_mul, derivative_X_pow, derivative_X, derivative_C, derivative_one,
    derivative_zero, Nat.cast_ofNat, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    eval_zero]
  ring

/-- Smoothness (`ContDiff ℝ ⊤`) of the Kerr radial potential in $r$. -/
theorem contDiff_kerrRadialPot (M a E L Q : ℝ) : ContDiff ℝ ⊤ (kerrRadialPot M a E L Q) := by
  rw [show kerrRadialPot M a E L Q = fun r ↦
      (E * (r ^ 2 + a ^ 2) - a * L) ^ 2 -
        (r ^ 2 - 2 * M * r + a ^ 2) * (r ^ 2 + (L - a * E) ^ 2 + Q) from
    funext fun r ↦ by simp only [kerrRadialPot_apply, kerrDelta_apply]]
  exact (((contDiff_const.mul ((contDiff_id.pow 2).add contDiff_const)).sub
    contDiff_const).pow 2).sub
    ((((contDiff_id.pow 2).sub (contDiff_const.mul contDiff_id)).add contDiff_const).mul
      (((contDiff_id.pow 2).add contDiff_const).add contDiff_const))

/-- Exact `HasDerivAt` formula for `kerrRadialPot` in $r$. -/
theorem hasDerivAt_kerrRadialPot (M a E L Q r : ℝ) :
    HasDerivAt (kerrRadialPot M a E L Q) (kerrRadialPotDr M a E L Q r) r := by
  rw [show kerrRadialPot M a E L Q = fun t ↦
      (E ^ 2 - 1) * t ^ 4 + (2 * M) * t ^ 3 + (a ^ 2 * (E ^ 2 - 1) - L ^ 2 - Q) * t ^ 2 +
        (2 * M * ((L - a * E) ^ 2 + Q)) * t + (-(a ^ 2 * Q)) from
    funext fun t ↦ by simp only [kerrRadialPot_apply, kerrDelta_apply]; ring]
  exact (hasDerivAt_quartic _ _ _ _ _ r).congr_deriv (by rw [kerrRadialPotDr_apply]; ring)

/-- First derivative of `kerrRadialPot`. -/
@[simp] theorem deriv_kerrRadialPot (M a E L Q r : ℝ) :
    deriv (kerrRadialPot M a E L Q) r = kerrRadialPotDr M a E L Q r :=
  (hasDerivAt_kerrRadialPot M a E L Q r).deriv

/-- Second derivative of `kerrRadialPot`. -/
@[simp] theorem deriv_deriv_kerrRadialPot (M a E L Q r : ℝ) :
    deriv (deriv (kerrRadialPot M a E L Q)) r = kerrRadialPotDr2 M a E L Q r := by
  rw [deriv_quartic 0 (4 * (E ^ 2 - 1)) (6 * M) (2 * (a ^ 2 * (E ^ 2 - 1) - L ^ 2 - Q))
    (2 * M * ((L - a * E) ^ 2 + Q)) (fun t ↦ by
      rw [deriv_kerrRadialPot, kerrRadialPotDr_apply]; ring) r, kerrRadialPotDr2_apply]
  ring

/-- Third derivative of `kerrRadialPot`. -/
@[simp] theorem deriv_deriv_deriv_kerrRadialPot (M a E L Q r : ℝ) :
    deriv (deriv (deriv (kerrRadialPot M a E L Q))) r = kerrRadialPotDr3 M E r := by
  rw [deriv_quartic 0 0 (12 * (E ^ 2 - 1)) (12 * M) (2 * (a ^ 2 * (E ^ 2 - 1) - L ^ 2 - Q))
    (fun t ↦ by rw [deriv_deriv_kerrRadialPot, kerrRadialPotDr2_apply]; ring) r,
    kerrRadialPotDr3_apply]
  ring

/-- Kerr polar geodesic potential $\Theta(\theta)$ in Mino time. -/
noncomputable def kerrPolarPot (a E L Q θ : ℝ) : ℝ :=
  Q - L ^ 2 * (Real.cos θ / Real.sin θ) ^ 2 - a ^ 2 * Real.cos θ ^ 2 * (1 - E ^ 2)
theorem kerrPolarPot_def (a E L Q : ℝ) :
    kerrPolarPot a E L Q = fun θ ↦
      Q - L ^ 2 * (Real.cos θ / Real.sin θ) ^ 2 - a ^ 2 * Real.cos θ ^ 2 * (1 - E ^ 2) := by rfl
@[simp, grind =] theorem kerrPolarPot_apply (a E L Q θ : ℝ) :
    kerrPolarPot a E L Q θ =
      Q - L ^ 2 * (Real.cos θ / Real.sin θ) ^ 2 - a ^ 2 * Real.cos θ ^ 2 * (1 - E ^ 2) := by rfl

/-- Kerr polar geodesic potential in $\zeta = \cos\theta$. -/
def kerrPolarZetaPot (a E L Q ζ : ℝ) : ℝ :=
  (1 - ζ ^ 2) * Q - ζ ^ 2 * (L ^ 2 + (1 - E ^ 2) * (1 - ζ ^ 2) * a ^ 2)
theorem kerrPolarZetaPot_def (a E L Q : ℝ) :
    kerrPolarZetaPot a E L Q = fun ζ ↦
      (1 - ζ ^ 2) * Q - ζ ^ 2 * (L ^ 2 + (1 - E ^ 2) * (1 - ζ ^ 2) * a ^ 2) := by rfl
@[simp, grind =] theorem kerrPolarZetaPot_apply (a E L Q ζ : ℝ) :
    kerrPolarZetaPot a E L Q ζ =
      (1 - ζ ^ 2) * Q - ζ ^ 2 * (L ^ 2 + (1 - E ^ 2) * (1 - ζ ^ 2) * a ^ 2) := by rfl

/-- At the equatorial plane $\zeta = 0$, the $\zeta$-potential reduces to $Q$. -/
theorem kerrPolarZetaPot_zero (a E L Q : ℝ) : kerrPolarZetaPot a E L Q 0 = Q := by simp

/-- Relating `kerrPolarPot` to `kerrPolarZetaPot` via $\zeta = \cos\theta$ when
$\sin\theta \ne 0$. -/
theorem kerrPolarZetaPot_cos {a E L Q θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    Real.sin θ ^ 2 * kerrPolarPot a E L Q θ = kerrPolarZetaPot a E L Q (Real.cos θ) := by
  simp only [kerrPolarPot_apply, kerrPolarZetaPot_apply]
  field_simp; rw [Real.sin_sq θ]; ring

/-- Kerr azimuthal geodesic rate $\Phi(r, \theta) = d\phi/d\lambda$. -/
noncomputable def kerrPhiPot (M a E L r θ : ℝ) : ℝ :=
  L / Real.sin θ ^ 2 + 2 * M * r * a * E / kerrDelta M a r - a ^ 2 * L / kerrDelta M a r
theorem kerrPhiPot_def (M a E L r : ℝ) :
    kerrPhiPot M a E L r = fun θ ↦
      L / Real.sin θ ^ 2 + 2 * M * r * a * E / kerrDelta M a r - a ^ 2 * L / kerrDelta M a r := by
  rfl
@[simp, grind =] theorem kerrPhiPot_apply (M a E L r θ : ℝ) :
    kerrPhiPot M a E L r θ =
      L / Real.sin θ ^ 2 + 2 * M * r * a * E / kerrDelta M a r - a ^ 2 * L / kerrDelta M a r := by
  rfl

/-- Kerr coordinate-time geodesic rate $T(r, \theta) = dt/d\lambda$. -/
noncomputable def kerrTPot (M a E L r θ : ℝ) : ℝ :=
  E * ((r ^ 2 + a ^ 2) ^ 2 / kerrDelta M a r - a ^ 2 * Real.sin θ ^ 2) -
    2 * M * r * a * L / kerrDelta M a r
theorem kerrTPot_def (M a E L r : ℝ) :
    kerrTPot M a E L r = fun θ ↦
      E * ((r ^ 2 + a ^ 2) ^ 2 / kerrDelta M a r - a ^ 2 * Real.sin θ ^ 2) -
        2 * M * r * a * L / kerrDelta M a r := by rfl
@[simp, grind =] theorem kerrTPot_apply (M a E L r θ : ℝ) :
    kerrTPot M a E L r θ =
      E * ((r ^ 2 + a ^ 2) ^ 2 / kerrDelta M a r - a ^ 2 * Real.sin θ ^ 2) -
        2 * M * r * a * L / kerrDelta M a r := by rfl

/-- Bound motion ($E^2 < 1$) with $|\zeta| < 1$ forces $Q \ge 0$. -/
theorem carter_nonneg_of_bound_polar {a E L Q ζ : ℝ} (hE : E ^ 2 < 1)
    (hζ : ζ ∈ Ioo (-1) 1) (hpot : 0 ≤ kerrPolarZetaPot a E L Q ζ) : 0 ≤ Q := by
  have h1z : 0 < 1 - ζ ^ 2 := by nlinarith [hζ.1, hζ.2]
  have h1E : 0 < 1 - E ^ 2 := sub_pos.mpr hE
  rw [kerrPolarZetaPot_apply] at hpot
  have hnn : 0 ≤ ζ ^ 2 * (L ^ 2 + (1 - E ^ 2) * (1 - ζ ^ 2) * a ^ 2) := by positivity
  exact nonneg_of_mul_nonneg_right (by linarith) h1z

/-- Bound non-equatorial motion ($\zeta \ne 0$, $|\zeta| < 1$, and $L \ne 0 \lor a \ne 0$) forces
$Q > 0$. -/
theorem carter_pos_of_nonEquatorial {a E L Q ζ : ℝ} (hE : E ^ 2 < 1)
    (hζ : ζ ∈ Ioo (-1) 1) (hζ0 : ζ ≠ 0) (hLa : L ≠ 0 ∨ a ≠ 0)
    (hpot : 0 ≤ kerrPolarZetaPot a E L Q ζ) : 0 < Q := by
  have h1z : 0 < 1 - ζ ^ 2 := by nlinarith [hζ.1, hζ.2]
  have h1E : 0 < 1 - E ^ 2 := sub_pos.mpr hE
  have hz2 : 0 < ζ ^ 2 := sq_pos_of_ne_zero hζ0
  have hbr : 0 < L ^ 2 + (1 - E ^ 2) * (1 - ζ ^ 2) * a ^ 2 := by
    rcases hLa with hL | ha
    · have : 0 < L ^ 2 := sq_pos_of_ne_zero hL
      have : 0 ≤ (1 - E ^ 2) * (1 - ζ ^ 2) * a ^ 2 := by positivity
      linarith
    · have : 0 < (1 - E ^ 2) * (1 - ζ ^ 2) * a ^ 2 :=
        mul_pos (mul_pos h1E h1z) (sq_pos_of_ne_zero ha)
      linarith [sq_nonneg L]
  rw [kerrPolarZetaPot_apply] at hpot
  exact pos_of_mul_pos_right (by nlinarith [mul_pos hz2 hbr]) h1z.le

/-! ### 2. Circular Orbits, Inclination, ISSO, and Triple-Root Factorization -/

/-- Circularity condition $R(r_0) = 0$ and $R'(r_0) = 0$ at radius $r_0$. -/
def IsCircularOrbit (M a E L Q r₀ : ℝ) : Prop :=
  kerrRadialPot M a E L Q r₀ = 0 ∧ deriv (kerrRadialPot M a E L Q) r₀ = 0
theorem isCircularOrbit_def (M a E L Q r₀ : ℝ) :
    IsCircularOrbit M a E L Q r₀ =
      (kerrRadialPot M a E L Q r₀ = 0 ∧ deriv (kerrRadialPot M a E L Q) r₀ = 0) := by rfl
@[simp, grind =] theorem isCircularOrbit_iff {M a E L Q r₀ : ℝ} :
    IsCircularOrbit M a E L Q r₀ ↔
      kerrRadialPot M a E L Q r₀ = 0 ∧ deriv (kerrRadialPot M a E L Q) r₀ = 0 := by rfl

/-- Marginal stability (ISSO) condition: circularity together with $R''(r_0) = 0$. -/
def IsISSO (M a E L Q r₀ : ℝ) : Prop :=
  IsCircularOrbit M a E L Q r₀ ∧ deriv (deriv (kerrRadialPot M a E L Q)) r₀ = 0
theorem isISSO_def (M a E L Q r₀ : ℝ) :
    IsISSO M a E L Q r₀ =
      (IsCircularOrbit M a E L Q r₀ ∧ deriv (deriv (kerrRadialPot M a E L Q)) r₀ = 0) := by rfl
@[simp, grind =] theorem isISSO_iff {M a E L Q r₀ : ℝ} :
    IsISSO M a E L Q r₀ ↔
      IsCircularOrbit M a E L Q r₀ ∧ deriv (deriv (kerrRadialPot M a E L Q)) r₀ = 0 := by rfl

/-- Minimum polar turning angle $\theta_{\min} = \mathrm{sgn}(L)(\pi / 2 - I)$. -/
noncomputable def inclinationThetaMin (L I : ℝ) : ℝ :=
  (SignType.sign L : ℝ) * (Real.pi / 2 - I)
theorem inclinationThetaMin_def (L : ℝ) :
    inclinationThetaMin L = fun I ↦ (SignType.sign L : ℝ) * (Real.pi / 2 - I) := by rfl
@[simp, grind =] theorem inclinationThetaMin_apply (L I : ℝ) :
    inclinationThetaMin L I = (SignType.sign L : ℝ) * (Real.pi / 2 - I) := by rfl

/-- Maximum polar turning angle $\theta_{\max} = \pi - \theta_{\min}$. -/
noncomputable def inclinationThetaMax (L I : ℝ) : ℝ := Real.pi - inclinationThetaMin L I
theorem inclinationThetaMax_def (L : ℝ) :
    inclinationThetaMax L = fun I ↦ Real.pi - inclinationThetaMin L I := by rfl
@[simp, grind =] theorem inclinationThetaMax_apply (L I : ℝ) :
    inclinationThetaMax L I = Real.pi - inclinationThetaMin L I := by rfl

/-- Evaluating the polar potential at $\theta_{\min}$ gives the $\zeta$-potential at $\sin I$. -/
theorem kerrPolarPot_inclinationThetaMin {a E L Q I : ℝ} (hL : L ≠ 0) (hcos : Real.cos I ≠ 0) :
    Real.cos I ^ 2 * kerrPolarPot a E L Q (inclinationThetaMin L I) =
      kerrPolarZetaPot a E L Q (Real.sin I) := by
  have hth : Real.cos (inclinationThetaMin L I) = Real.sin I ∧
      Real.sin (inclinationThetaMin L I) ^ 2 = Real.cos I ^ 2 := by
    rw [inclinationThetaMin_apply]
    rcases lt_or_gt_of_ne hL with hneg | hpos
    · rw [sign_neg hneg, show ((-1 : SignType) : ℝ) = -1 by norm_num, neg_one_mul,
        Real.cos_neg, Real.sin_neg, neg_sq, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
      exact ⟨rfl, rfl⟩
    · rw [sign_pos hpos, show ((1 : SignType) : ℝ) = 1 by norm_num, one_mul,
        Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
      exact ⟨rfl, rfl⟩
  have hsin : Real.sin (inclinationThetaMin L I) ≠ 0 := fun h0 ↦
    hcos (sq_eq_zero_iff.mp (by rw [← hth.2, h0, sq, mul_zero]))
  rw [← hth.2, kerrPolarZetaPot_cos hsin, hth.1]

/-- Polar turning-point equivalence $\Theta(\theta_{\min}) = 0 \iff \Theta_\zeta(\sin I) = 0$. -/
theorem kerrPolarPot_inclinationThetaMin_eq_zero_iff {a E L Q I : ℝ} (hL : L ≠ 0)
    (hcos : Real.cos I ≠ 0) :
    kerrPolarPot a E L Q (inclinationThetaMin L I) = 0 ↔
      kerrPolarZetaPot a E L Q (Real.sin I) = 0 := by
  rw [← kerrPolarPot_inclinationThetaMin hL hcos, mul_eq_zero]; simp [hcos]

/-- Vieta constant-term relation from the four-root factorization of `kerrRadialPoly`. -/
theorem vieta_const_kerrRadialPoly {M a E L Q r₁ r₂ r₃ r₄ : ℝ}
    (hfac : kerrRadialPoly M a E L Q =
      C (1 - E ^ 2) * (C r₁ - X) * (C r₂ - X) * (C r₃ - X) * (X - C r₄)) :
    (1 - E ^ 2) * r₁ * r₂ * r₃ * r₄ = a ^ 2 * Q := by
  have h := congrArg (fun p : ℝ[X] ↦ p.eval 0) hfac
  simp only [eval_kerrRadialPoly, kerrRadialPot_apply, kerrDelta_apply,
    eval_mul, eval_sub, eval_C, eval_X] at h
  linarith

/-- ISSO triple-root potential formula from a degenerate factorization $r_1 = r_2 = r_3 = r_0$. -/
theorem kerrRadialPot_tripleRoot {M a E L Q r₀ r₄ : ℝ}
    (hfac : kerrRadialPoly M a E L Q = C (1 - E ^ 2) * (C r₀ - X) ^ 3 * (X - C r₄)) (r : ℝ) :
    kerrRadialPot M a E L Q r = (1 - E ^ 2) * (r₀ - r) ^ 3 * (r - r₄) := by
  rw [← eval_kerrRadialPoly, hfac]; simp only [eval_mul, eval_pow, eval_sub, eval_C, eval_X]

/-- Any triple-root factorization at $r_0$ satisfies `IsISSO M a E L Q r₀`. -/
theorem isISSO_of_tripleRoot {M a E L Q r₀ r₄ : ℝ}
    (hfac : kerrRadialPoly M a E L Q = C (1 - E ^ 2) * (C r₀ - X) ^ 3 * (X - C r₄)) :
    IsISSO M a E L Q r₀ := by
  have hpot := funext (kerrRadialPot_tripleRoot hfac)
  have hd : ∀ r, deriv (kerrRadialPot M a E L Q) r =
      (1 - E ^ 2) * (-3 * (r₀ - r) ^ 2 * (r - r₄) + (r₀ - r) ^ 3) := fun r ↦ by
    rw [deriv_quartic (-(1 - E ^ 2)) ((1 - E ^ 2) * (3 * r₀ + r₄))
      (-3 * (1 - E ^ 2) * r₀ * (r₀ + r₄)) ((1 - E ^ 2) * r₀ ^ 2 * (r₀ + 3 * r₄))
      (-(1 - E ^ 2) * r₀ ^ 3 * r₄) (fun t ↦ by rw [hpot]; ring) r]
    ring
  have hd2 : deriv (deriv (kerrRadialPot M a E L Q)) r₀ = 0 := by
    rw [deriv_quartic 0 (-4 * (1 - E ^ 2)) (3 * (1 - E ^ 2) * (3 * r₀ + r₄))
      (-6 * (1 - E ^ 2) * r₀ * (r₀ + r₄)) ((1 - E ^ 2) * r₀ ^ 2 * (r₀ + 3 * r₄))
      (fun t ↦ by rw [hd]; ring) r₀]
    ring
  exact ⟨⟨by rw [hpot]; ring, by rw [hd]; ring⟩, hd2⟩

/-- Fourth root $r_4$ determined by the ISSO triple-root factorization. -/
theorem fourthRoot_eq_of_tripleRoot {M a E L Q r₀ r₄ : ℝ} (hE : E ^ 2 < 1) (hr₀ : r₀ ≠ 0)
    (hfac : kerrRadialPoly M a E L Q = C (1 - E ^ 2) * (C r₀ - X) ^ 3 * (X - C r₄)) :
    r₄ = a ^ 2 * Q / ((1 - E ^ 2) * r₀ ^ 3) := by
  have hv := vieta_const_kerrRadialPoly (r₁ := r₀) (r₂ := r₀) (r₃ := r₀) (r₄ := r₄)
    (by rw [hfac]; ring)
  have hden : (1 - E ^ 2) * r₀ ^ 3 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hE.ne') (pow_ne_zero 3 hr₀)
  rw [eq_div_iff hden]; linear_combination hv

/-- Under $E^2 < 1$ and $r_0 \ne 0$, the fourth root vanishes iff $a = 0$ or $Q = 0$. -/
theorem fourthRoot_eq_zero_iff {a E Q r₀ : ℝ} (hE : E ^ 2 < 1) (hr₀ : r₀ ≠ 0) :
    a ^ 2 * Q / ((1 - E ^ 2) * r₀ ^ 3) = 0 ↔ a = 0 ∨ Q = 0 := by
  have hden : (1 - E ^ 2) * r₀ ^ 3 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hE.ne') (pow_ne_zero 3 hr₀)
  rw [div_eq_zero_iff, or_iff_left hden, mul_eq_zero, sq_eq_zero_iff]

/-- Conversely, every bound ISSO with $r_0 \ne 0$ factors as a triple root at $r_0$. -/
theorem kerrRadialPoly_eq_tripleRoot_of_isISSO {M a E L Q r₀ : ℝ} (hE : E ^ 2 < 1)
    (hr₀ : r₀ ≠ 0) (hisso : IsISSO M a E L Q r₀) :
    kerrRadialPoly M a E L Q =
      C (1 - E ^ 2) * (C r₀ - X) ^ 3 * (X - C (a ^ 2 * Q / ((1 - E ^ 2) * r₀ ^ 3))) := by
  set r₄ := a ^ 2 * Q / ((1 - E ^ 2) * r₀ ^ 3)
  have h1E : 1 - E ^ 2 ≠ 0 := sub_ne_zero.mpr hE.ne'
  have hr₀3 : r₀ ^ 3 ≠ 0 := pow_ne_zero 3 hr₀
  have hr4 : (1 - E ^ 2) * r₀ ^ 3 * r₄ = a ^ 2 * Q := by dsimp only [r₄]; field_simp
  rcases hisso with ⟨⟨hR0, hR1⟩, hR2⟩
  rw [kerrRadialPot_apply, kerrDelta_apply] at hR0
  rw [deriv_kerrRadialPot, kerrRadialPotDr_apply] at hR1
  rw [deriv_deriv_kerrRadialPot, kerrRadialPotDr2_apply] at hR2
  set d₃ := 2 * M - (1 - E ^ 2) * (3 * r₀ + r₄)
  set d₂ := a ^ 2 * (E ^ 2 - 1) - L ^ 2 - Q + 3 * (1 - E ^ 2) * r₀ * (r₀ + r₄)
  set d₁ := 2 * M * ((L - a * E) ^ 2 + Q) - (1 - E ^ 2) * r₀ ^ 2 * (r₀ + 3 * r₄)
  have hd0 : d₃ * r₀ ^ 3 + d₂ * r₀ ^ 2 + d₁ * r₀ = 0 := by
    dsimp only [d₃, d₂, d₁]; linear_combination hR0 - hr4
  have hd1 : 3 * d₃ * r₀ ^ 2 + 2 * d₂ * r₀ + d₁ = 0 := by
    dsimp only [d₃, d₂, d₁]; linear_combination hR1
  have hd2 : 6 * d₃ * r₀ + 2 * d₂ = 0 := by dsimp only [d₃, d₂]; linear_combination hR2
  have hd3 : d₃ = 0 := (mul_eq_zero.mp (by
    linear_combination hd0 - r₀ * hd1 + (1 / 2 : ℝ) * r₀ ^ 2 * hd2)).resolve_right hr₀3
  have hd2' : d₂ = 0 := by linear_combination (1 / 2 : ℝ) * hd2 - 3 * r₀ * hd3
  have hd1' : d₁ = 0 := by linear_combination hd1 - 3 * r₀ ^ 2 * hd3 - 2 * r₀ * hd2'
  have h1_eq : 2 * M * ((L - a * E) ^ 2 + Q) = (1 - E ^ 2) * r₀ ^ 2 * (r₀ + 3 * r₄) := by
    linear_combination hd1'
  have hM_eq : 2 * M = (1 - E ^ 2) * (3 * r₀ + r₄) := by linear_combination hd3
  have h2_eq : a ^ 2 * (E ^ 2 - 1) - L ^ 2 - Q = -3 * (1 - E ^ 2) * r₀ * (r₀ + r₄) := by
    linear_combination hd2'
  rw [kerrRadialPoly_apply, h1_eq, hM_eq, h2_eq, ← hr4]
  simp only [C_mul, C_add, C_sub, C_pow, C_neg, C_ofNat]; ring

/-- Pointwise ISSO triple-root identity for `kerrRadialPot`. -/
theorem kerrRadialPot_eq_tripleRoot_of_isISSO {M a E L Q r₀ : ℝ} (hE : E ^ 2 < 1)
    (hr₀ : r₀ ≠ 0) (hisso : IsISSO M a E L Q r₀) (r : ℝ) :
    kerrRadialPot M a E L Q r =
      (1 - E ^ 2) * (r₀ - r) ^ 3 * (r - a ^ 2 * Q / ((1 - E ^ 2) * r₀ ^ 3)) :=
  kerrRadialPot_tripleRoot (kerrRadialPoly_eq_tripleRoot_of_isISSO hE hr₀ hisso) r

/-! ### 3. Schwarzschild ISCO, Kerr Equatorial ISCO, and Erratum 1 -/

/-- Schwarzschild circular-orbit energy $E$ in terms of $v = \sqrt{M / r_0}$. -/
noncomputable def schwarzschildCircularEnergy (v : ℝ) : ℝ :=
  (1 - 2 * v ^ 2) / Real.sqrt (1 - 3 * v ^ 2)
theorem schwarzschildCircularEnergy_def :
    schwarzschildCircularEnergy = fun v ↦ (1 - 2 * v ^ 2) / Real.sqrt (1 - 3 * v ^ 2) := by rfl
@[simp, grind =] theorem schwarzschildCircularEnergy_apply (v : ℝ) :
    schwarzschildCircularEnergy v = (1 - 2 * v ^ 2) / Real.sqrt (1 - 3 * v ^ 2) := by rfl

/-- Schwarzschild circular-orbit $z$-angular momentum $L_z$ in terms of $(M, v, I)$. -/
noncomputable def schwarzschildCircularL (M v I : ℝ) : ℝ :=
  Real.cos I * (M / (v * Real.sqrt (1 - 3 * v ^ 2)))
theorem schwarzschildCircularL_def (M v : ℝ) :
    schwarzschildCircularL M v = fun I ↦ Real.cos I * (M / (v * Real.sqrt (1 - 3 * v ^ 2))) := by
  rfl
@[simp, grind =] theorem schwarzschildCircularL_apply (M v I : ℝ) :
    schwarzschildCircularL M v I = Real.cos I * (M / (v * Real.sqrt (1 - 3 * v ^ 2))) := by rfl

/-- Schwarzschild circular-orbit Carter constant $Q$ in terms of $(M, v, I)$. -/
noncomputable def schwarzschildCircularQ (M v I : ℝ) : ℝ :=
  Real.sin I ^ 2 * (M ^ 2 / (v ^ 2 * (1 - 3 * v ^ 2)))
theorem schwarzschildCircularQ_def (M v : ℝ) :
    schwarzschildCircularQ M v = fun I ↦
      Real.sin I ^ 2 * (M ^ 2 / (v ^ 2 * (1 - 3 * v ^ 2))) := by rfl
@[simp, grind =] theorem schwarzschildCircularQ_apply (M v I : ℝ) :
    schwarzschildCircularQ M v I = Real.sin I ^ 2 * (M ^ 2 / (v ^ 2 * (1 - 3 * v ^ 2))) := by rfl

/-- Every Schwarzschild orbit with $0 < M < r_0 / 3$ and the parametrization above is circular.
-/
theorem schwarzschildCircular_isCircularOrbit {M r₀ I : ℝ} (hM : 0 < M) (hr : 3 * M < r₀) :
    IsCircularOrbit M 0 (schwarzschildCircularEnergy (Real.sqrt (M / r₀)))
      (schwarzschildCircularL M (Real.sqrt (M / r₀)) I)
      (schwarzschildCircularQ M (Real.sqrt (M / r₀)) I) r₀ := by
  set v := Real.sqrt (M / r₀)
  have hr₀ : 0 < r₀ := by linarith
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (div_pos hM hr₀)
  have hv2 : v ^ 2 = M / r₀ := Real.sq_sqrt (div_pos hM hr₀).le
  have hM_eq : M = v ^ 2 * r₀ := by rw [hv2]; field_simp
  set D := 1 - 3 * v ^ 2
  have hD_pos : 0 < D := by
    dsimp only [D]; rw [hv2, sub_pos, ← mul_div_assoc, div_lt_iff₀ hr₀]; linarith
  set sqD := Real.sqrt D
  have hsqD2 : sqD ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hL2Q : schwarzschildCircularL M v I ^ 2 + schwarzschildCircularQ M v I =
      M ^ 2 / (v ^ 2 * D) := by
    rw [schwarzschildCircularL_apply, schwarzschildCircularQ_apply,
      show Real.sqrt (1 - 3 * v ^ 2) = sqD from rfl,
      show 1 - 3 * v ^ 2 = D from rfl, mul_pow, div_pow, mul_pow, hsqD2]
    rw [show Real.cos I ^ 2 * (M ^ 2 / (v ^ 2 * D)) + Real.sin I ^ 2 * (M ^ 2 / (v ^ 2 * D)) =
      (Real.cos I ^ 2 + Real.sin I ^ 2) * (M ^ 2 / (v ^ 2 * D)) by ring,
      Real.cos_sq_add_sin_sq, one_mul]
  have hE2 : schwarzschildCircularEnergy v ^ 2 = (1 - 2 * v ^ 2) ^ 2 / D := by
    rw [schwarzschildCircularEnergy_apply, div_pow, show Real.sqrt (1 - 3 * v ^ 2) = sqD from rfl,
      hsqD2]
  have hv0 : v ≠ 0 := hv_pos.ne'
  have hD0 : D ≠ 0 := hD_pos.ne'
  rw [isCircularOrbit_iff, deriv_kerrRadialPot]
  constructor
  · simp only [kerrRadialPot_apply, kerrDelta_apply, zero_mul, sub_zero]
    rw [add_assoc (r₀ ^ 2), hL2Q, mul_pow, hE2, hM_eq]; field_simp; dsimp only [D]; ring
  · simp only [kerrRadialPotDr_apply, zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero,
      zero_sub]
    rw [show 2 * (-(schwarzschildCircularL M v I) ^ 2 - schwarzschildCircularQ M v I) * r₀ =
        -2 * (schwarzschildCircularL M v I ^ 2 + schwarzschildCircularQ M v I) * r₀ by ring,
      hL2Q, hE2, hM_eq]; field_simp; dsimp only [D]; ring

/-- The Schwarzschild circular orbit at $r_0 = 6 M$ is marginally stable (`IsISSO`). -/
theorem schwarzschildISCO_isISSO {M I : ℝ} (hM : 0 < M) :
    IsISSO M 0 (schwarzschildCircularEnergy (Real.sqrt (M / (6 * M))))
      (schwarzschildCircularL M (Real.sqrt (M / (6 * M))) I)
      (schwarzschildCircularQ M (Real.sqrt (M / (6 * M))) I) (6 * M) := by
  refine ⟨schwarzschildCircular_isCircularOrbit hM (by linarith), ?_⟩
  rw [deriv_deriv_kerrRadialPot, kerrRadialPotDr2_apply, schwarzschildCircularEnergy_apply,
    schwarzschildCircularL_apply, schwarzschildCircularQ_apply]
  set v := Real.sqrt (M / (6 * M))
  have hv2 : v ^ 2 = 1 / 6 := by dsimp only [v]; rw [Real.sq_sqrt (by positivity)]; field_simp
  set D := 1 - 3 * v ^ 2
  have hD : D = 1 / 2 := by dsimp only [D]; rw [hv2]; norm_num
  set sqD := Real.sqrt D
  have hsqD2 : sqD ^ 2 = 1 / 2 := by
    dsimp only [sqD]; rw [Real.sq_sqrt (by rw [hD]; norm_num), hD]
  have hv0 : v ≠ 0 := fun h ↦ by rw [h] at hv2; norm_num at hv2
  have hsqD0 : sqD ≠ 0 := fun h ↦ by rw [h] at hsqD2; norm_num at hsqD2
  rw [zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_sub]
  field_simp; rw [hsqD2, hD, hv2, Real.cos_sq' I]; ring

/-- The Schwarzschild circular parameters annihilate the polar potential at $\zeta = \sin I$. -/
theorem schwarzschildCircular_polarZetaPot {M r₀ I : ℝ} (hM : 0 < M) (hr : 3 * M < r₀) :
    kerrPolarZetaPot 0 (schwarzschildCircularEnergy (Real.sqrt (M / r₀)))
      (schwarzschildCircularL M (Real.sqrt (M / r₀)) I)
      (schwarzschildCircularQ M (Real.sqrt (M / r₀)) I) (Real.sin I) = 0 := by
  set v := Real.sqrt (M / r₀)
  have hr₀ : 0 < r₀ := by linarith
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (div_pos hM hr₀)
  set D := 1 - 3 * v ^ 2
  have hD_pos : 0 < D := by
    dsimp only [D]; rw [Real.sq_sqrt (div_pos hM hr₀).le, sub_pos, ← mul_div_assoc,
      div_lt_iff₀ hr₀]; linarith
  set sqD := Real.sqrt D
  have hsqD2 : sqD ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hsqD0 : sqD ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
  rw [kerrPolarZetaPot_apply, schwarzschildCircularL_apply, schwarzschildCircularQ_apply,
    show Real.sqrt (1 - 3 * v ^ 2) = sqD from rfl, show 1 - 3 * v ^ 2 = D from rfl,
    zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, ← Real.cos_sq' I]
  field_simp; rw [hsqD2]; ring

/-- Bardeen–Press–Teukolsky auxiliary $Z_1(\chi)$. -/
noncomputable def kerrZ1 (χ : ℝ) : ℝ :=
  1 + (1 - χ ^ 2) ^ (1 / 3 : ℝ) * ((1 + χ) ^ (1 / 3 : ℝ) + (1 - χ) ^ (1 / 3 : ℝ))
theorem kerrZ1_def :
    kerrZ1 = fun χ ↦
      1 + (1 - χ ^ 2) ^ (1 / 3 : ℝ) * ((1 + χ) ^ (1 / 3 : ℝ) + (1 - χ) ^ (1 / 3 : ℝ)) := by rfl
@[simp, grind =] theorem kerrZ1_apply (χ : ℝ) :
    kerrZ1 χ =
      1 + (1 - χ ^ 2) ^ (1 / 3 : ℝ) * ((1 + χ) ^ (1 / 3 : ℝ) + (1 - χ) ^ (1 / 3 : ℝ)) := by rfl

/-- Bardeen–Press–Teukolsky auxiliary $Z_2(\chi) = \sqrt{3\chi^2 + Z_1(\chi)^2}$. -/
noncomputable def kerrZ2 (χ : ℝ) : ℝ := Real.sqrt (3 * χ ^ 2 + kerrZ1 χ ^ 2)
theorem kerrZ2_def : kerrZ2 = fun χ ↦ Real.sqrt (3 * χ ^ 2 + kerrZ1 χ ^ 2) := by rfl
@[simp, grind =] theorem kerrZ2_apply (χ : ℝ) :
    kerrZ2 χ = Real.sqrt (3 * χ ^ 2 + kerrZ1 χ ^ 2) := by rfl

/-- Equatorial Kerr ISCO radius $r_{\mathrm{ISCO}}^{I=0}$ (`prograde = true` gives `-`, `false`
gives `+`). -/
noncomputable def kerrEquatorialISCORadius (M χ : ℝ) (prograde : Bool) : ℝ :=
  M * (3 + kerrZ2 χ +
    (if prograde then -1 else 1) * Real.sqrt ((3 - kerrZ1 χ) * (3 + kerrZ1 χ + 2 * kerrZ2 χ)))
theorem kerrEquatorialISCORadius_def (M χ : ℝ) :
    kerrEquatorialISCORadius M χ = fun prograde ↦
      M * (3 + kerrZ2 χ +
        (if prograde then -1 else 1) *
          Real.sqrt ((3 - kerrZ1 χ) * (3 + kerrZ1 χ + 2 * kerrZ2 χ))) := by rfl
@[simp, grind =] theorem kerrEquatorialISCORadius_apply (M χ : ℝ) (prograde : Bool) :
    kerrEquatorialISCORadius M χ prograde =
      M * (3 + kerrZ2 χ +
        (if prograde then -1 else 1) *
          Real.sqrt ((3 - kerrZ1 χ) * (3 + kerrZ1 χ + 2 * kerrZ2 χ))) := by rfl

/-- Printed equatorial Kerr ISCO energy formula with missing factor `2` in denominator. -/
noncomputable def kerrEquatorialEnergyPrinted (χ v : ℝ) (prograde : Bool) : ℝ :=
  (1 - 2 * v ^ 2 + (if prograde then 1 else -1) * χ * v ^ 3) /
    Real.sqrt (1 - 3 * v ^ 2 + (if prograde then 1 else -1) * χ * v ^ 3)
theorem kerrEquatorialEnergyPrinted_def (χ v : ℝ) :
    kerrEquatorialEnergyPrinted χ v = fun prograde ↦
      (1 - 2 * v ^ 2 + (if prograde then 1 else -1) * χ * v ^ 3) /
        Real.sqrt (1 - 3 * v ^ 2 + (if prograde then 1 else -1) * χ * v ^ 3) := by rfl
@[simp, grind =] theorem kerrEquatorialEnergyPrinted_apply (χ v : ℝ) (prograde : Bool) :
    kerrEquatorialEnergyPrinted χ v prograde =
      (1 - 2 * v ^ 2 + (if prograde then 1 else -1) * χ * v ^ 3) /
        Real.sqrt (1 - 3 * v ^ 2 + (if prograde then 1 else -1) * χ * v ^ 3) := by rfl

/-- Repaired equatorial Kerr circular-orbit energy with denominator
$\sqrt{1 - 3v^2 \pm 2\chi v^3}$. -/
noncomputable def kerrEquatorialEnergy (χ v : ℝ) (prograde : Bool) : ℝ :=
  (1 - 2 * v ^ 2 + (if prograde then 1 else -1) * χ * v ^ 3) /
    Real.sqrt (1 - 3 * v ^ 2 + (if prograde then 2 else -2) * χ * v ^ 3)
theorem kerrEquatorialEnergy_def (χ v : ℝ) :
    kerrEquatorialEnergy χ v = fun prograde ↦
      (1 - 2 * v ^ 2 + (if prograde then 1 else -1) * χ * v ^ 3) /
        Real.sqrt (1 - 3 * v ^ 2 + (if prograde then 2 else -2) * χ * v ^ 3) := by rfl
@[simp, grind =] theorem kerrEquatorialEnergy_apply (χ v : ℝ) (prograde : Bool) :
    kerrEquatorialEnergy χ v prograde =
      (1 - 2 * v ^ 2 + (if prograde then 1 else -1) * χ * v ^ 3) /
        Real.sqrt (1 - 3 * v ^ 2 + (if prograde then 2 else -2) * χ * v ^ 3) := by rfl

/-- Equatorial Kerr circular-orbit angular momentum $L_z$. -/
noncomputable def kerrEquatorialL (M χ v : ℝ) (prograde : Bool) : ℝ :=
  (if prograde then 1 else -1) * (M / v) *
    ((1 - (if prograde then 2 else -2) * χ * v ^ 3 + χ ^ 2 * v ^ 4) /
      Real.sqrt (1 - 3 * v ^ 2 + (if prograde then 2 else -2) * χ * v ^ 3))
theorem kerrEquatorialL_def (M χ v : ℝ) :
    kerrEquatorialL M χ v = fun prograde ↦
      (if prograde then 1 else -1) * (M / v) *
        ((1 - (if prograde then 2 else -2) * χ * v ^ 3 + χ ^ 2 * v ^ 4) /
          Real.sqrt (1 - 3 * v ^ 2 + (if prograde then 2 else -2) * χ * v ^ 3)) := by rfl
@[simp, grind =] theorem kerrEquatorialL_apply (M χ v : ℝ) (prograde : Bool) :
    kerrEquatorialL M χ v prograde =
      (if prograde then 1 else -1) * (M / v) *
        ((1 - (if prograde then 2 else -2) * χ * v ^ 3 + χ ^ 2 * v ^ 4) /
          Real.sqrt (1 - 3 * v ^ 2 + (if prograde then 2 else -2) * χ * v ^ 3)) := by rfl

private lemma kerrEquatorial_sign_identities {M χ r₀ : ℝ} (prograde : Bool) (hM : 0 < M)
    (hr₀ : 0 < r₀)
    (hD : 0 < 1 - 3 * Real.sqrt (M / r₀) ^ 2 +
      (if prograde then 2 else -2) * χ * Real.sqrt (M / r₀) ^ 3) :
    let v := Real.sqrt (M / r₀)
    let E := kerrEquatorialEnergy χ v prograde
    let L := kerrEquatorialL M χ v prograde
    IsCircularOrbit M (M * χ) E L 0 r₀ ∧
      deriv (deriv (kerrRadialPot M (M * χ) E L 0)) r₀ =
        -2 * r₀ ^ 2 * v ^ 2 / (1 - 3 * v ^ 2 + (if prograde then 2 else -2) * χ * v ^ 3) *
          (1 - 6 * v ^ 2 + (if prograde then 8 else -8) * χ * v ^ 3 - 3 * χ ^ 2 * v ^ 4) := by
  set v := Real.sqrt (M / r₀)
  have hv0 : v ≠ 0 := (Real.sqrt_pos.mpr (div_pos hM hr₀)).ne'
  have hM_eq : M = v ^ 2 * r₀ := by rw [Real.sq_sqrt (div_pos hM hr₀).le]; field_simp
  set D := 1 - 3 * v ^ 2 + (if prograde then 2 else -2) * χ * v ^ 3
  set sqD := Real.sqrt D
  have hsqD : sqD ^ 2 = D := Real.sq_sqrt hD.le
  have hsqD0 : sqD ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hD0 : D ≠ 0 := hD.ne'
  simp only [kerrEquatorialEnergy_apply, kerrEquatorialL_apply,
    show 1 - 3 * v ^ 2 + (if prograde then 2 else -2) * χ * v ^ 3 = D from rfl]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [kerrRadialPot_apply, kerrDelta_apply, add_zero]
    field_simp; rw [hsqD, hM_eq]; dsimp only [D]; cases prograde <;> simp <;> ring
  · rw [deriv_kerrRadialPot]; simp only [kerrRadialPotDr_apply, add_zero, sub_zero]
    field_simp; rw [hsqD, hM_eq]; dsimp only [D]; cases prograde <;> simp <;> ring
  · rw [deriv_deriv_kerrRadialPot]; simp only [kerrRadialPotDr2_apply, sub_zero]
    field_simp; rw [hsqD, hM_eq]; dsimp only [D]; cases prograde <;> simp <;> ring

/-- Repaired equatorial Kerr circularity theorem: holds for all $M > 0$, $r_0 > 0$, and
$1 - 3v^2 \pm 2\chi v^3 > 0$. -/
theorem kerrEquatorialCircular_repaired {M χ r₀ : ℝ} {prograde : Bool} (hM : 0 < M)
    (hr₀ : 0 < r₀)
    (hD : 0 < 1 - 3 * (Real.sqrt (M / r₀)) ^ 2 +
      (if prograde then 2 else -2) * χ * (Real.sqrt (M / r₀)) ^ 3) :
    IsCircularOrbit M (M * χ) (kerrEquatorialEnergy χ (Real.sqrt (M / r₀)) prograde)
      (kerrEquatorialL M χ (Real.sqrt (M / r₀)) prograde) 0 r₀ :=
  (kerrEquatorial_sign_identities prograde hM hr₀ hD).1

/-- Repaired equatorial Kerr ISCO theorem: whenever $1 - 6v^2 \pm 8\chi v^3 - 3\chi^2 v^4 = 0$
holds, `IsISSO` holds. -/
theorem kerrEquatorialISCO_repaired {M χ r₀ : ℝ} {prograde : Bool} (hM : 0 < M)
    (hr₀ : 0 < r₀)
    (hD : 0 < 1 - 3 * (Real.sqrt (M / r₀)) ^ 2 +
      (if prograde then 2 else -2) * χ * (Real.sqrt (M / r₀)) ^ 3)
    (hISCO : 1 - 6 * (Real.sqrt (M / r₀)) ^ 2 +
      (if prograde then 8 else -8) * χ * (Real.sqrt (M / r₀)) ^ 3 -
      3 * χ ^ 2 * (Real.sqrt (M / r₀)) ^ 4 = 0) :
    IsISSO M (M * χ) (kerrEquatorialEnergy χ (Real.sqrt (M / r₀)) prograde)
      (kerrEquatorialL M χ (Real.sqrt (M / r₀)) prograde) 0 r₀ :=
  have h := kerrEquatorial_sign_identities prograde hM hr₀ hD
  ⟨h.1, by rw [h.2, hISCO, mul_zero]⟩

private lemma kerrZ1_bounds_and_cubic {χ : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    1 ≤ kerrZ1 χ ∧ kerrZ1 χ ≤ 3 ∧
      kerrZ1 χ ^ 3 - 3 * kerrZ1 χ ^ 2 + 3 * χ ^ 2 * kerrZ1 χ - χ ^ 2 = 0 := by
  have h1m : 0 ≤ 1 - χ := by linarith
  have h1p : 0 ≤ 1 + χ := by linarith
  have h1m2 : 0 ≤ 1 - χ ^ 2 := by nlinarith
  set c := (1 - χ ^ 2) ^ (1 / 3 : ℝ)
  set p := (1 + χ) ^ (1 / 3 : ℝ)
  set q := (1 - χ) ^ (1 / 3 : ℝ)
  have hc0 : 0 ≤ c := Real.rpow_nonneg h1m2 _
  have hp0 : 0 ≤ p := Real.rpow_nonneg h1p _
  have hq0 : 0 ≤ q := Real.rpow_nonneg h1m _
  have hc3 : c ^ 3 = 1 - χ ^ 2 := by
    dsimp only [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul h1m2]; norm_num
  have hp3 : p ^ 3 = 1 + χ := by
    dsimp only [p]; rw [← Real.rpow_natCast, ← Real.rpow_mul h1p]; norm_num
  have hq3 : q ^ 3 = 1 - χ := by
    dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul h1m]; norm_num
  have hpq : p * q = c := by dsimp only [p, q, c]; rw [← Real.mul_rpow h1p h1m]; ring_nf
  have hcpq : (p + q) ^ 3 ≤ 8 := by
    have h4 : 4 * (p * q) ≤ (p + q) ^ 2 := by nlinarith [sq_nonneg (p - q)]
    have hmul : 3 * (p * q) * (p + q) ≤ (3 / 4 : ℝ) * (p + q) ^ 3 := by
      rw [show (3 / 4 : ℝ) * (p + q) ^ 3 = (3 / 4 : ℝ) * (p + q) ^ 2 * (p + q) by ring]
      nlinarith
    have hcub : (p + q) ^ 3 = p ^ 3 + q ^ 3 + 3 * (p * q) * (p + q) := by ring
    linarith [hp3, hq3]
  have hpq_le : p + q ≤ 2 := by by_contra h; push Not at h; nlinarith [sq_nonneg (p + q)]
  have hc_le : c ≤ 1 := by
    by_contra h; push Not at h; have : 1 < c ^ 3 := by nlinarith [sq_nonneg c]
    linarith [hc3, sq_nonneg χ]
  have hcub : (kerrZ1 χ - 1) ^ 3 = 2 * (1 - χ ^ 2) + 3 * (1 - χ ^ 2) * (kerrZ1 χ - 1) := by
    rw [kerrZ1_apply, show 1 + c * (p + q) - 1 = c * (p + q) by ring]
    calc (c * (p + q)) ^ 3
      _ = c ^ 3 * (p ^ 3 + q ^ 3 + 3 * (p * q) * (p + q)) := by ring
      _ = 2 * (1 - χ ^ 2) + 3 * (1 - χ ^ 2) * (c * (p + q)) := by
          rw [hc3, hp3, hq3, hpq]; ring
  refine ⟨by rw [kerrZ1_apply]; nlinarith, by rw [kerrZ1_apply]; nlinarith, ?_⟩
  linear_combination hcub

private lemma bpt_quartic_of_radius {χ : ℝ} (prograde : Bool) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    let rhat := 3 + kerrZ2 χ +
      (if prograde then -1 else 1) * Real.sqrt ((3 - kerrZ1 χ) * (3 + kerrZ1 χ + 2 * kerrZ2 χ))
    let u := Real.sqrt rhat; let s : ℝ := if prograde then 1 else -1
    0 < rhat ∧ u ^ 4 - 6 * u ^ 2 + 8 * s * χ * u - 3 * χ ^ 2 = 0 := by
  obtain ⟨hz1_lo, hz1_hi, hcub⟩ := kerrZ1_bounds_and_cubic hχ0 hχ1
  have hz2_nn : 0 ≤ kerrZ2 χ := Real.sqrt_nonneg _
  have hz2_sq : kerrZ2 χ ^ 2 = 3 * χ ^ 2 + kerrZ1 χ ^ 2 := by
    rw [kerrZ2_apply, Real.sq_sqrt (by positivity)]
  have hz2_ge1 : 1 ≤ kerrZ2 χ := by by_contra h; push Not at h; nlinarith [sq_nonneg χ]
  have hrel : kerrZ2 χ * Real.sqrt (2 * (3 - kerrZ1 χ)) = 4 * χ := by
    refine (sq_eq_sq₀ (by positivity) (by linarith)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by linarith), hz2_sq]; linear_combination -2 * hcub
  set s : ℝ := if prograde then 1 else -1
  have hs2 : s ^ 2 = 1 := by cases prograde <;> dsimp only [s] <;> norm_num
  set A := Real.sqrt ((3 + kerrZ1 χ + 2 * kerrZ2 χ) / 2)
  set B := Real.sqrt ((3 - kerrZ1 χ) / 2)
  have hA2 : A ^ 2 = (3 + kerrZ1 χ + 2 * kerrZ2 χ) / 2 := Real.sq_sqrt (by linarith)
  have hB2 : B ^ 2 = (3 - kerrZ1 χ) / 2 := Real.sq_sqrt (by linarith)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by linarith)
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hB_lt_A : B < A := by by_contra h; push Not at h; nlinarith
  have hu0_pos : 0 < A - s * B := by cases prograde <;> dsimp only [s] <;> norm_num <;> linarith
  have hrad : 0 ≤ (3 - kerrZ1 χ) * (3 + kerrZ1 χ + 2 * kerrZ2 χ) :=
    mul_nonneg (by linarith) (by linarith)
  have hAB : 2 * A * B = Real.sqrt ((3 - kerrZ1 χ) * (3 + kerrZ1 χ + 2 * kerrZ2 χ)) := by
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, mul_pow, hA2, hB2, Real.sq_sqrt hrad]; ring
  have hu0_sq : (A - s * B) ^ 2 = 3 + kerrZ2 χ + (if prograde then -1 else 1) *
      Real.sqrt ((3 - kerrZ1 χ) * (3 + kerrZ1 χ + 2 * kerrZ2 χ)) := by
    rw [show (A - s * B) ^ 2 = A ^ 2 + s ^ 2 * B ^ 2 - s * (2 * A * B) by ring,
      hs2, hA2, hB2, hAB]
    cases prograde <;> dsimp only [s] <;> norm_num <;> ring
  refine ⟨by rw [← hu0_sq]; exact sq_pos_of_pos hu0_pos, ?_⟩
  rw [← hu0_sq, Real.sqrt_sq hu0_pos.le]
  set u := A - s * B
  have h2AB : Real.sqrt (2 * (3 - kerrZ1 χ)) * A = 2 * A * B := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by linarith), mul_pow, mul_pow, hA2, hB2]; ring
  have h2BB : Real.sqrt (2 * (3 - kerrZ1 χ)) * B = 3 - kerrZ1 χ := by
    refine (sq_eq_sq₀ (by positivity) (by linarith)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by linarith), hB2]; ring
  have hfac_zero : u ^ 2 - kerrZ1 χ - kerrZ2 χ + s * Real.sqrt (2 * (3 - kerrZ1 χ)) * u = 0 := by
    have h1 : u ^ 2 = 3 + kerrZ2 χ - s * (2 * A * B) := by
      rw [show u ^ 2 = A ^ 2 + s ^ 2 * B ^ 2 - s * (2 * A * B) from by dsimp only [u]; ring,
        hs2, hA2, hB2]; ring
    have h2 : s * Real.sqrt (2 * (3 - kerrZ1 χ)) * u =
        s * (2 * A * B) - s ^ 2 * (3 - kerrZ1 χ) :=
      calc s * Real.sqrt (2 * (3 - kerrZ1 χ)) * u
        _ = s * (Real.sqrt (2 * (3 - kerrZ1 χ)) * A) -
            s ^ 2 * (Real.sqrt (2 * (3 - kerrZ1 χ)) * B) := by dsimp only [u]; ring
        _ = s * (2 * A * B) - s ^ 2 * (3 - kerrZ1 χ) := by rw [h2AB, h2BB]
    rw [h1, h2, hs2]; ring
  have hsq_rhs : (s * Real.sqrt (2 * (3 - kerrZ1 χ)) * u - kerrZ2 χ) ^ 2 =
      2 * (3 - kerrZ1 χ) * u ^ 2 - 8 * s * χ * u + (3 * χ ^ 2 + kerrZ1 χ ^ 2) := by
    have hsq : Real.sqrt (2 * (3 - kerrZ1 χ)) ^ 2 = 2 * (3 - kerrZ1 χ) :=
      Real.sq_sqrt (by linarith)
    calc (s * Real.sqrt (2 * (3 - kerrZ1 χ)) * u - kerrZ2 χ) ^ 2
      _ = s ^ 2 * Real.sqrt (2 * (3 - kerrZ1 χ)) ^ 2 * u ^ 2 -
          2 * s * (kerrZ2 χ * Real.sqrt (2 * (3 - kerrZ1 χ))) * u + kerrZ2 χ ^ 2 := by ring
      _ = 2 * (3 - kerrZ1 χ) * u ^ 2 - 8 * s * χ * u + (3 * χ ^ 2 + kerrZ1 χ ^ 2) := by
          rw [hs2, hsq, hrel, hz2_sq]; ring
  have hquartic : u ^ 4 - 6 * u ^ 2 + 8 * s * χ * u - 3 * χ ^ 2 =
      (u ^ 2 - kerrZ1 χ) ^ 2 - (s * Real.sqrt (2 * (3 - kerrZ1 χ)) * u - kerrZ2 χ) ^ 2 := by
    rw [hsq_rhs]; ring
  rw [hquartic]
  linear_combination (u ^ 2 - kerrZ1 χ - (s * Real.sqrt (2 * (3 - kerrZ1 χ)) * u - kerrZ2 χ)) *
    hfac_zero

/-- Positivity of `kerrEquatorialISCORadius` for $M > 0$ and $0 \le \chi \le 1$. -/
theorem kerrEquatorialISCORadius_pos {M χ : ℝ} {prograde : Bool} (hM : 0 < M)
    (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) : 0 < kerrEquatorialISCORadius M χ prograde := by
  rw [kerrEquatorialISCORadius_apply]
  exact mul_pos hM (bpt_quartic_of_radius prograde hχ0 hχ1).1

/-- The BPT radius satisfies the equatorial ISCO quartic and positive denominator condition for
all subextremal spins (and extremal retrograde). -/
theorem kerrEquatorialISCORadius_quartic {M χ : ℝ} {prograde : Bool} (hM : 0 < M) (hχ0 : 0 ≤ χ)
    (hχ : if prograde then χ < 1 else χ ≤ 1) :
    let r₀ := kerrEquatorialISCORadius M χ prograde
    let v := Real.sqrt (M / r₀)
    0 < r₀ ∧
      0 < 1 - 3 * v ^ 2 + (if prograde then 2 else -2) * χ * v ^ 3 ∧
      1 - 6 * v ^ 2 + (if prograde then 8 else -8) * χ * v ^ 3 - 3 * χ ^ 2 * v ^ 4 = 0 := by
  have hχ1 : χ ≤ 1 := by cases prograde <;> simp at hχ <;> linarith
  obtain ⟨hrhat_pos, hq⟩ := bpt_quartic_of_radius prograde hχ0 hχ1
  set rhat := 3 + kerrZ2 χ +
    (if prograde then -1 else 1) * Real.sqrt ((3 - kerrZ1 χ) * (3 + kerrZ1 χ + 2 * kerrZ2 χ))
  set u := Real.sqrt rhat
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hrhat_pos
  have hu2 : u ^ 2 = rhat := Real.sq_sqrt hrhat_pos.le
  have hr₀_eq : kerrEquatorialISCORadius M χ prograde = M * rhat :=
    kerrEquatorialISCORadius_apply M χ prograde
  have hr₀_pos : 0 < kerrEquatorialISCORadius M χ prograde := by
    rw [hr₀_eq]; exact mul_pos hM hrhat_pos
  set v := Real.sqrt (M / kerrEquatorialISCORadius M χ prograde)
  have hv_eq : v = 1 / u := by
    dsimp only [v]
    rw [hr₀_eq, show M / (M * rhat) = 1 / rhat by field_simp, ← hu2, one_div,
      Real.sqrt_inv, Real.sqrt_sq hu_pos.le, one_div]
  have hquar :
      1 - 6 * v ^ 2 + (if prograde then 8 else -8) * χ * v ^ 3 - 3 * χ ^ 2 * v ^ 4 = 0 := by
    rw [hv_eq]
    cases prograde <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq ⊢ <;>
      · field_simp; linear_combination hq
  refine ⟨hr₀_pos, ?_, hquar⟩
  set s : ℝ := if prograde then 1 else -1
  have hv_pos : 0 < v := by rw [hv_eq]; positivity
  have hden_id : 1 - 3 * v ^ 2 + (if prograde then 2 else -2) * χ * v ^ 3 =
      (1 - 6 * v ^ 2 + (if prograde then 8 else -8) * χ * v ^ 3 - 3 * χ ^ 2 * v ^ 4) +
        3 * v ^ 2 * (1 - s * χ * v) ^ 2 := by
    cases prograde <;> dsimp only [s] <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  rw [hden_id, hquar, zero_add]
  have hne : 1 - s * χ * v ≠ 0 := by
    cases prograde
    · dsimp only [s]; norm_num; linarith [mul_nonneg hχ0 hv_pos.le]
    · simp only [↓reduceIte] at hχ hquar; dsimp only [s]; norm_num
      intro heq
      have hχv : χ * v = 1 := by linarith
      have hq' : 1 - 6 * v ^ 2 + 8 * (χ * v) * v ^ 2 - 3 * (χ * v) ^ 2 * v ^ 2 = 0 := by
        linear_combination hquar
      rw [hχv] at hq'; have hv1 : v = 1 := by nlinarith
      rw [hv1, mul_one] at hχv; linarith
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hv_pos.ne')) (sq_pos_of_ne_zero hne)

/-- The BPT equatorial ISCO radius satisfies `IsISSO` for all $M > 0$ and $0 \le \chi < 1$ (and
$\chi = 1$ retrograde). -/
theorem kerrEquatorialISCORadius_isISSO {M χ : ℝ} {prograde : Bool} (hM : 0 < M) (hχ0 : 0 ≤ χ)
    (hχ : if prograde then χ < 1 else χ ≤ 1) :
    let r₀ := kerrEquatorialISCORadius M χ prograde
    let v := Real.sqrt (M / r₀)
    IsISSO M (M * χ) (kerrEquatorialEnergy χ v prograde)
      (kerrEquatorialL M χ v prograde) 0 r₀ := by
  obtain ⟨hr₀, hD, hquar⟩ := kerrEquatorialISCORadius_quartic (prograde := prograde) hM hχ0 hχ
  exact kerrEquatorialISCO_repaired hM hr₀ hD hquar

/-- Exact rational ISCO witness: for $\chi = 81/169$ and $M = 1$, the prograde BPT radius is
$729/169$. -/
theorem kerrEquatorialISCORadius_81_169 :
    kerrEquatorialISCORadius 1 (81 / 169) true = 729 / 169 := by
  set χ : ℝ := 81 / 169
  obtain ⟨hr₀, _, hq⟩ := kerrEquatorialISCORadius_quartic (M := 1) (χ := χ) (prograde := true)
    one_pos (by norm_num) (by norm_num)
  set r₁ := kerrEquatorialISCORadius 1 χ true
  set u₁ := Real.sqrt r₁
  have hu1_pos : 0 < u₁ := Real.sqrt_pos.mpr hr₀
  have hu1_sq : u₁ ^ 2 = r₁ := Real.sq_sqrt hr₀.le
  have hv1 : Real.sqrt (1 / r₁) = 1 / u₁ := by
    rw [← hu1_sq, Real.sqrt_div' 1 (sq_nonneg u₁), Real.sqrt_one, Real.sqrt_sq hu1_pos.le]
  have hf1 : u₁ ^ 4 - 6 * u₁ ^ 2 + 8 * χ * u₁ - 3 * χ ^ 2 = 0 := by
    rw [hv1] at hq; simp only [↓reduceIte] at hq; field_simp at hq; linarith
  have hu1_gt1 : 1 < u₁ := by
    by_contra hle; push Not at hle
    rcases le_or_gt u₁ (3 / 4) with hu34 | hu34
    · have hsq : u₁ ^ 2 ≤ 9 / 16 := by nlinarith
      have hneg : u₁ ^ 2 * (u₁ ^ 2 - 2 / 3) < 0 :=
        mul_neg_of_pos_of_neg (sq_pos_of_pos hu1_pos) (by linarith)
      have hsum : 3 * (χ - 4 * u₁ / 3) ^ 2 - u₁ ^ 2 * (u₁ ^ 2 - 2 / 3) = 0 := by
        linear_combination -hf1
      nlinarith [sq_nonneg (χ - 4 * u₁ / 3)]
    · have h1 : 0 ≤ (1 - u₁) ^ 3 * (u₁ + 3) :=
        mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)
      have h2 : 0 < (1 - χ) * (8 * u₁ - 3 * (1 + χ)) := by dsimp only [χ]; nlinarith
      have hsum : (1 - u₁) ^ 3 * (u₁ + 3) + (1 - χ) * (8 * u₁ - 3 * (1 + χ)) = 0 := by
        linear_combination -hf1
      linarith
  have hfac : (u₁ - 27 / 13) * (u₁ ^ 3 + (27 / 13) * u₁ ^ 2 - (285 / 169) * u₁ + 729 / 2197) =
      0 := by
    dsimp only [χ] at hf1; linear_combination hf1
  have hcub : 0 < u₁ ^ 3 + (27 / 13) * u₁ ^ 2 - (285 / 169) * u₁ + 729 / 2197 := by nlinarith
  have hu_eq : u₁ = 27 / 13 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hcub.ne')
  rw [← hu1_sq, hu_eq]; norm_num

/-- Counterexample showing the printed equatorial Kerr energy formula fails radial equilibrium at
$M = 1$, $\chi = 81/169$, $r_0 = 729/169$ (prograde) while all physical and ISCO hypotheses hold.
-/
theorem erratum_eq11b_counterexample :
    let M : ℝ := 1
    let χ : ℝ := 81 / 169
    let r₀ : ℝ := 729 / 169
    let v := Real.sqrt (M / r₀)
    let E_printed := kerrEquatorialEnergyPrinted χ v true
    let L_true := kerrEquatorialL M χ v true
    0 < M ∧ 0 < χ ∧ χ < 1 ∧ r₀ = kerrEquatorialISCORadius M χ true ∧
      1 - 6 * v ^ 2 + 8 * χ * v ^ 3 - 3 * χ ^ 2 * v ^ 4 = 0 ∧
      0 < 1 - 3 * v ^ 2 + χ * v ^ 3 ∧
      0 < E_printed ∧ E_printed < 1 ∧
      kerrRadialPot M (M * χ) E_printed L_true 0 r₀ ≠ 0 ∧
      ¬ IsCircularOrbit M (M * χ) E_printed L_true 0 r₀ := by
  have hv_val : Real.sqrt (1 / (729 / 169 : ℝ)) = 13 / 27 := by
    rw [show (1 / (729 / 169 : ℝ)) = (13 / 27) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hE_pos : 0 < kerrEquatorialEnergyPrinted (81 / 169) (13 / 27) true := by
    rw [kerrEquatorialEnergyPrinted_apply]; norm_num
  have hE_lt1 : kerrEquatorialEnergyPrinted (81 / 169) (13 / 27) true < 1 := by
    rw [kerrEquatorialEnergyPrinted_apply]; simp only [↓reduceIte]
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : ((1 - 2 * (13 / 27 : ℝ) ^ 2 + 81 / 169 * (13 / 27) ^ 3)) ^ 2 <
        Real.sqrt (1 - 3 * (13 / 27 : ℝ) ^ 2 + 81 / 169 * (13 / 27) ^ 3) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (1 - 3 * (13 / 27 : ℝ) ^ 2 + 81 / 169 * (13 / 27) ^ 3)]
  have hR_ne : kerrRadialPot 1 (1 * (81 / 169))
      (kerrEquatorialEnergyPrinted (81 / 169) (13 / 27) true)
      (kerrEquatorialL 1 (81 / 169) (13 / 27) true) 0 (729 / 169) ≠ 0 := by
    intro hzero
    have hEp : kerrEquatorialEnergyPrinted (81 / 169) (13 / 27) true =
        (430 / 81) / Real.sqrt 29 := by
      rw [kerrEquatorialEnergyPrinted_apply]; norm_num
      rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; field_simp; ring
    have hLt : kerrEquatorialL 1 (81 / 169) (13 / 27) true = (22 / 13) * Real.sqrt 3 := by
      rw [kerrEquatorialL_apply]; norm_num
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, show (243 : ℝ) = 9 ^ 2 * 3 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
      have h3 : Real.sqrt 3 ≠ 0 := by positivity
      field_simp; ring
    rw [hEp, hLt] at hzero
    set r29 := Real.sqrt 29; set r3 := Real.sqrt 3
    have hr29_ne : r29 ≠ 0 := by positivity
    have hr29_sq : r29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
    have hr3_sq : r3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    set a : ℝ := 81 / 169; set r₀ : ℝ := 729 / 169
    set Δ := r₀ ^ 2 - 2 * r₀ + a ^ 2
    set A := ((r₀ ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Δ) * (430 / 81) ^ 2 / 29 +
      (a ^ 2 - Δ) * (22 / 13) ^ 2 * 3 - r₀ ^ 2 * Δ
    set B := -4 * a * r₀ * (430 / 81) * (22 / 13)
    have hmul : r29 ^ 2 * kerrRadialPot 1 (1 * a) ((430 / 81) / r29) ((22 / 13) * r3) 0 r₀ =
        29 * A + B * (r29 * r3) := by
      simp only [kerrRadialPot_apply, kerrDelta_apply, add_zero]
      field_simp; ring_nf; rw [hr29_sq, hr3_sq]; dsimp only [A, B, Δ, a, r₀]; ring
    rw [hzero, mul_zero] at hmul
    have hAB : (29 * A) ^ 2 = (B * (r29 * r3)) ^ 2 := by
      rw [show 29 * A = -(B * (r29 * r3)) by linarith, neg_sq]
    rw [mul_pow, mul_pow, show (r29 * r3) ^ 2 = 29 * 3 by rw [mul_pow, hr29_sq, hr3_sq]] at hAB
    dsimp only [A, B, Δ, r₀, a] at hAB; norm_num at hAB
  refine ⟨one_pos, by norm_num, by norm_num, kerrEquatorialISCORadius_81_169.symm, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hv_val]; norm_num
  · rw [hv_val]; norm_num
  · rw [hv_val]; exact hE_pos
  · rw [hv_val]; exact hE_lt1
  · rw [hv_val]; exact hR_ne
  · intro hcirc; exact hR_ne (by rw [hv_val] at hcirc; exact hcirc.1)

/-! ### 4. Multiscale Reduction to Painlevé I -/

/-- Partial derivative $\partial_E R$ of `kerrRadialPot`. -/
def kerrRadialPotDE (M a E L r : ℝ) : ℝ :=
  2 * E * r ^ 4 + 2 * a ^ 2 * E * r ^ 2 - 4 * M * a * (L - a * E) * r
theorem kerrRadialPotDE_def (M a E L : ℝ) :
    kerrRadialPotDE M a E L = fun r ↦
      2 * E * r ^ 4 + 2 * a ^ 2 * E * r ^ 2 - 4 * M * a * (L - a * E) * r := by rfl
@[simp, grind =] theorem kerrRadialPotDE_apply (M a E L r : ℝ) :
    kerrRadialPotDE M a E L r =
      2 * E * r ^ 4 + 2 * a ^ 2 * E * r ^ 2 - 4 * M * a * (L - a * E) * r := by rfl

/-- Partial derivative $\partial_L R$ of `kerrRadialPot`. -/
def kerrRadialPotDL (M a E L r : ℝ) : ℝ := -2 * L * r ^ 2 + 4 * M * (L - a * E) * r
theorem kerrRadialPotDL_def (M a E L : ℝ) :
    kerrRadialPotDL M a E L = fun r ↦ -2 * L * r ^ 2 + 4 * M * (L - a * E) * r := by rfl
@[simp, grind =] theorem kerrRadialPotDL_apply (M a E L r : ℝ) :
    kerrRadialPotDL M a E L r = -2 * L * r ^ 2 + 4 * M * (L - a * E) * r := by rfl

/-- Partial derivative $\partial_Q R = -\Delta(r)$ of `kerrRadialPot`. -/
def kerrRadialPotDQ (M a r : ℝ) : ℝ := -kerrDelta M a r
theorem kerrRadialPotDQ_def (M a : ℝ) :
    kerrRadialPotDQ M a = fun r ↦ -kerrDelta M a r := by rfl
@[simp, grind =] theorem kerrRadialPotDQ_apply (M a r : ℝ) :
    kerrRadialPotDQ M a r = -kerrDelta M a r := by rfl

/-- First partial derivative $\partial_E R$. -/
theorem deriv_kerrRadialPot_E (M a E L Q r : ℝ) :
    deriv (fun e ↦ kerrRadialPot M a e L Q r) E = kerrRadialPotDE M a E L r := by
  rw [deriv_quartic 0 0 ((r ^ 2 + a ^ 2) ^ 2 - kerrDelta M a r * a ^ 2)
    (-2 * a * L * (r ^ 2 + a ^ 2) + 2 * kerrDelta M a r * a * L)
    (a ^ 2 * L ^ 2 - kerrDelta M a r * (r ^ 2 + L ^ 2 + Q))
    (fun e ↦ by simp only [kerrRadialPot_apply]; ring) E, kerrRadialPotDE_apply, kerrDelta_apply]
  ring

/-- First partial derivative $\partial_L R$. -/
theorem deriv_kerrRadialPot_L (M a E L Q r : ℝ) :
    deriv (fun l ↦ kerrRadialPot M a E l Q r) L = kerrRadialPotDL M a E L r := by
  rw [deriv_quartic 0 0 (a ^ 2 - kerrDelta M a r)
    (-2 * a * E * (r ^ 2 + a ^ 2) + 2 * kerrDelta M a r * a * E)
    (E ^ 2 * (r ^ 2 + a ^ 2) ^ 2 - kerrDelta M a r * (r ^ 2 + a ^ 2 * E ^ 2 + Q))
    (fun l ↦ by simp only [kerrRadialPot_apply]; ring) L, kerrRadialPotDL_apply, kerrDelta_apply]
  ring

/-- First partial derivative $\partial_Q R$. -/
theorem deriv_kerrRadialPot_Q (M a E L Q r : ℝ) :
    deriv (fun q ↦ kerrRadialPot M a E L q r) Q = kerrRadialPotDQ M a r := by
  rw [deriv_quartic 0 0 0 (-kerrDelta M a r)
    ((E * (r ^ 2 + a ^ 2) - a * L) ^ 2 - kerrDelta M a r * (r ^ 2 + (L - a * E) ^ 2))
    (fun q ↦ by simp only [kerrRadialPot_apply]; ring) Q, kerrRadialPotDQ_apply]
  ring

/-- Equatorial relation $\partial_E R = 2 \Delta \, T(r, \pi/2)$ when $\Delta \ne 0$. -/
theorem kerrRadialPotDE_eq_kerrTPot {M a E L r : ℝ} (hΔ : kerrDelta M a r ≠ 0) :
    kerrRadialPotDE M a E L r = 2 * kerrDelta M a r * kerrTPot M a E L r (Real.pi / 2) := by
  set Δ := kerrDelta M a r
  rw [kerrRadialPotDE_apply, kerrTPot_apply]
  change 2 * E * r ^ 4 + 2 * a ^ 2 * E * r ^ 2 - 4 * M * a * (L - a * E) * r =
    2 * Δ * (E * ((r ^ 2 + a ^ 2) ^ 2 / Δ - a ^ 2 * Real.sin (Real.pi / 2) ^ 2) -
      2 * M * r * a * L / Δ)
  rw [Real.sin_pi_div_two]; field_simp; dsimp only [Δ]; rw [kerrDelta_apply]; ring

/-- Equatorial relation $\partial_L R = -2 \Delta \, \Phi(r, \pi/2)$ when $\Delta \ne 0$. -/
theorem kerrRadialPotDL_eq_kerrPhiPot {M a E L r : ℝ} (hΔ : kerrDelta M a r ≠ 0) :
    kerrRadialPotDL M a E L r = -2 * kerrDelta M a r * kerrPhiPot M a E L r (Real.pi / 2) := by
  set Δ := kerrDelta M a r
  rw [kerrRadialPotDL_apply, kerrPhiPot_apply]
  change -2 * L * r ^ 2 + 4 * M * (L - a * E) * r =
    -2 * Δ * (L / Real.sin (Real.pi / 2) ^ 2 + 2 * M * r * a * E / Δ - a ^ 2 * L / Δ)
  rw [Real.sin_pi_div_two]; field_simp; dsimp only [Δ]; rw [kerrDelta_apply]; ring

private lemma hasDerivAt_kerrRadialPot_along {M a lam₀ : ℝ} {r E L Q : ℝ → ℝ}
    {r' E' L' Q' : ℝ} (hr : HasDerivAt r r' lam₀) (hE : HasDerivAt E E' lam₀)
    (hL : HasDerivAt L L' lam₀) (hQ : HasDerivAt Q Q' lam₀) :
    HasDerivAt (fun t ↦ kerrRadialPot M a (E t) (L t) (Q t) (r t))
      (kerrRadialPotDr M a (E lam₀) (L lam₀) (Q lam₀) (r lam₀) * r' +
        kerrRadialPotDE M a (E lam₀) (L lam₀) (r lam₀) * E' +
        kerrRadialPotDL M a (E lam₀) (L lam₀) (r lam₀) * L' +
        kerrRadialPotDQ M a (r lam₀) * Q') lam₀ := by
  have hP := (hE.fun_mul ((hr.fun_pow 2).fun_add (hasDerivAt_const lam₀ (a ^ 2)))).fun_sub
    ((hasDerivAt_const lam₀ a).fun_mul hL)
  have hΔ := ((hr.fun_pow 2).fun_sub ((hasDerivAt_const lam₀ (2 * M)).fun_mul hr)).fun_add
    (hasDerivAt_const lam₀ (a ^ 2))
  have hK := ((hr.fun_pow 2).fun_add
    ((hL.fun_sub ((hasDerivAt_const lam₀ a).fun_mul hE)).fun_pow 2)).fun_add hQ
  have hall := (hP.fun_pow 2).fun_sub (hΔ.fun_mul hK)
  rw [show (fun t ↦ kerrRadialPot M a (E t) (L t) (Q t) (r t)) =
      fun t ↦ (E t * (r t ^ 2 + a ^ 2) - a * L t) ^ 2 -
        (r t ^ 2 - 2 * M * r t + a ^ 2) * (r t ^ 2 + (L t - a * E t) ^ 2 + Q t) from
    funext fun t ↦ by simp only [kerrRadialPot_apply, kerrDelta_apply]]
  refine hall.congr_deriv ?_
  simp only [kerrRadialPotDr_apply, kerrRadialPotDE_apply, kerrRadialPotDL_apply,
    kerrRadialPotDQ_apply, kerrDelta_apply]
  ring

/-- Second-order radial geodesic ODE for slowly evolving constants $(E, L, Q)$. -/
theorem secondOrderRadialODE {M a lam₀ : ℝ} {s : Set ℝ} {r r' E L Q : ℝ → ℝ}
    {r'' E' L' Q' : ℝ} (hs : IsOpen s) (hlam₀ : lam₀ ∈ s)
    (hr : ∀ t ∈ s, HasDerivAt r (r' t) t) (hr' : HasDerivAt r' r'' lam₀)
    (hE : HasDerivAt E E' lam₀) (hL : HasDerivAt L L' lam₀) (hQ : HasDerivAt Q Q' lam₀)
    (hode : ∀ t ∈ s, (r' t) ^ 2 = kerrRadialPot M a (E t) (L t) (Q t) (r t))
    (hne : r' lam₀ ≠ 0) :
    r'' = (1 / 2 : ℝ) * deriv (kerrRadialPot M a (E lam₀) (L lam₀) (Q lam₀)) (r lam₀) +
      (1 / (2 * r' lam₀)) *
        (deriv (fun e ↦ kerrRadialPot M a e (L lam₀) (Q lam₀) (r lam₀)) (E lam₀) * E' +
         deriv (fun l ↦ kerrRadialPot M a (E lam₀) l (Q lam₀) (r lam₀)) (L lam₀) * L' +
         deriv (fun q ↦ kerrRadialPot M a (E lam₀) (L lam₀) q (r lam₀)) (Q lam₀) * Q') := by
  have hLHS : HasDerivAt (fun t ↦ (r' t) ^ 2) (2 * r' lam₀ * r'') lam₀ :=
    (hr'.fun_pow 2).congr_deriv (by ring)
  have hRHS := hasDerivAt_kerrRadialPot_along (M := M) (a := a) (hr lam₀ hlam₀) hE hL hQ
  have hnhds : (fun t ↦ (r' t) ^ 2) =ᶠ[𝓝 lam₀]
      fun t ↦ kerrRadialPot M a (E t) (L t) (Q t) (r t) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hlam₀, hode⟩
  have heq := (hLHS.congr_of_eventuallyEq hnhds.symm).unique hRHS
  rw [deriv_kerrRadialPot, deriv_kerrRadialPot_E, deriv_kerrRadialPot_L, deriv_kerrRadialPot_Q]
  field_simp; linarith

/-- Circular-orbit frequency ratio $\Omega^{-1} \dot E - \dot L = 0$ with
$\Omega^{-1} = -\partial_E R / \partial_L R$ along a family of equatorial circular orbits. -/
theorem circular_frequency_ratio {M a lam₀ : ℝ} {s : Set ℝ} {r E L : ℝ → ℝ}
    {r' E' L' : ℝ} (hs : IsOpen s) (hlam₀ : lam₀ ∈ s)
    (hr : HasDerivAt r r' lam₀) (hE : HasDerivAt E E' lam₀) (hL : HasDerivAt L L' lam₀)
    (hcirc_fam : ∀ t ∈ s, kerrRadialPot M a (E t) (L t) 0 (r t) = 0)
    (hcirc : IsCircularOrbit M a (E lam₀) (L lam₀) 0 (r lam₀))
    (hDL : deriv (fun l ↦ kerrRadialPot M a (E lam₀) l 0 (r lam₀)) (L lam₀) ≠ 0) :
    (-deriv (fun e ↦ kerrRadialPot M a e (L lam₀) 0 (r lam₀)) (E lam₀) /
        deriv (fun l ↦ kerrRadialPot M a (E lam₀) l 0 (r lam₀)) (L lam₀)) * E' - L' = 0 ∧
      (E' ≠ 0 →
        L' / E' = -deriv (fun e ↦ kerrRadialPot M a e (L lam₀) 0 (r lam₀)) (E lam₀) /
          deriv (fun l ↦ kerrRadialPot M a (E lam₀) l 0 (r lam₀)) (L lam₀)) := by
  have hR := hasDerivAt_kerrRadialPot_along (M := M) (a := a) hr hE hL
    (hasDerivAt_const lam₀ (0 : ℝ))
  have hnhds : (fun t ↦ kerrRadialPot M a (E t) (L t) 0 (r t)) =ᶠ[𝓝 lam₀] fun _ ↦ 0 :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hlam₀, hcirc_fam⟩
  have h0 := (hR.congr_of_eventuallyEq hnhds.symm).unique (hasDerivAt_const lam₀ (0 : ℝ))
  have hdr0 : kerrRadialPotDr M a (E lam₀) (L lam₀) 0 (r lam₀) = 0 := by
    have := hcirc.2; rwa [deriv_kerrRadialPot] at this
  rw [hdr0, zero_mul, zero_add, mul_zero, add_zero] at h0
  rw [deriv_kerrRadialPot_L] at hDL
  rw [deriv_kerrRadialPot_E, deriv_kerrRadialPot_L]
  refine ⟨?_, fun hE' ↦ ?_⟩ <;> · field_simp; linarith

/-- Transition coefficient $A \equiv -\frac{1}{4} \partial_r^3 R$. -/
noncomputable def transitionCoeffA (M a E₀ L₀ Q₀ r₀ : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * deriv (deriv (deriv (kerrRadialPot M a E₀ L₀ Q₀))) r₀
theorem transitionCoeffA_def (M a E₀ L₀ Q₀ : ℝ) :
    transitionCoeffA M a E₀ L₀ Q₀ = fun r₀ ↦
      -(1 / 4 : ℝ) * deriv (deriv (deriv (kerrRadialPot M a E₀ L₀ Q₀))) r₀ := by rfl
@[simp, grind =] theorem transitionCoeffA_apply (M a E₀ L₀ Q₀ r₀ : ℝ) :
    transitionCoeffA M a E₀ L₀ Q₀ r₀ =
      -(1 / 4 : ℝ) * deriv (deriv (deriv (kerrRadialPot M a E₀ L₀ Q₀))) r₀ := by rfl

/-- Closed-form evaluation $A = 6(1 - E_0^2) r_0 - 3 M$. -/
theorem transitionCoeffA_eq (M a E₀ L₀ Q₀ r₀ : ℝ) :
    transitionCoeffA M a E₀ L₀ Q₀ r₀ = 6 * (1 - E₀ ^ 2) * r₀ - 3 * M := by
  rw [transitionCoeffA_apply, deriv_deriv_deriv_kerrRadialPot, kerrRadialPotDr3_apply]; ring

/-- At any bound ISSO with $r_0 \ne 0$, $A = \frac{3}{2}(1 - E_0^2)(r_0 - r_4)$. -/
theorem transitionCoeffA_eq_tripleRoot {M a E₀ L₀ Q₀ r₀ : ℝ} (hE : E₀ ^ 2 < 1) (hr₀ : r₀ ≠ 0)
    (hisso : IsISSO M a E₀ L₀ Q₀ r₀) :
    transitionCoeffA M a E₀ L₀ Q₀ r₀ =
      (3 / 2 : ℝ) * (1 - E₀ ^ 2) * (r₀ - a ^ 2 * Q₀ / ((1 - E₀ ^ 2) * r₀ ^ 3)) := by
  have hfac := kerrRadialPoly_eq_tripleRoot_of_isISSO hE hr₀ hisso
  set r₄ := a ^ 2 * Q₀ / ((1 - E₀ ^ 2) * r₀ ^ 3)
  have hcoeff3 := congrArg (·.coeff 3) hfac
  have hLHS : (kerrRadialPoly M a E₀ L₀ Q₀).coeff 3 = 2 * M := by
    simp only [kerrRadialPoly_apply, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X,
      coeff_C, Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero]; ring
  have hRHS : (C (1 - E₀ ^ 2) * (C r₀ - X) ^ 3 * (X - C r₄)).coeff 3 =
      (1 - E₀ ^ 2) * (3 * r₀ + r₄) := by
    have hexp : C (1 - E₀ ^ 2) * (C r₀ - X) ^ 3 * (X - C r₄) =
        C (-(1 - E₀ ^ 2)) * X ^ 4 + C ((1 - E₀ ^ 2) * (3 * r₀ + r₄)) * X ^ 3 +
          C (-3 * (1 - E₀ ^ 2) * r₀ * (r₀ + r₄)) * X ^ 2 +
          C ((1 - E₀ ^ 2) * r₀ ^ 2 * (r₀ + 3 * r₄)) * X - C ((1 - E₀ ^ 2) * r₀ ^ 3 * r₄) := by
      simp only [C_mul, C_add, C_sub, C_pow, C_neg, C_ofNat]; ring
    rw [hexp]
    simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero]; ring
  rw [hLHS, hRHS] at hcoeff3; rw [transitionCoeffA_eq]; linear_combination -(3 / 2 : ℝ) * hcoeff3

/-- Transition forcing coefficient $B \equiv \frac{1}{2}(\partial_{rE}^2 R \, \kappa_E +
\partial_{rL}^2 R \, \kappa_L + \partial_{rQ}^2 R \, \kappa_Q)$. -/
noncomputable def transitionCoeffB (M a E₀ L₀ Q₀ r₀ κE κL κQ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (deriv (fun e ↦ deriv (kerrRadialPot M a e L₀ Q₀) r₀) E₀ * κE +
     deriv (fun l ↦ deriv (kerrRadialPot M a E₀ l Q₀) r₀) L₀ * κL +
     deriv (fun q ↦ deriv (kerrRadialPot M a E₀ L₀ q) r₀) Q₀ * κQ)
theorem transitionCoeffB_def (M a E₀ L₀ Q₀ r₀ κE κL : ℝ) :
    transitionCoeffB M a E₀ L₀ Q₀ r₀ κE κL = fun κQ ↦
      (1 / 2 : ℝ) *
        (deriv (fun e ↦ deriv (kerrRadialPot M a e L₀ Q₀) r₀) E₀ * κE +
         deriv (fun l ↦ deriv (kerrRadialPot M a E₀ l Q₀) r₀) L₀ * κL +
         deriv (fun q ↦ deriv (kerrRadialPot M a E₀ L₀ q) r₀) Q₀ * κQ) := by rfl
@[simp, grind =] theorem transitionCoeffB_apply (M a E₀ L₀ Q₀ r₀ κE κL κQ : ℝ) :
    transitionCoeffB M a E₀ L₀ Q₀ r₀ κE κL κQ =
      (1 / 2 : ℝ) *
        (deriv (fun e ↦ deriv (kerrRadialPot M a e L₀ Q₀) r₀) E₀ * κE +
         deriv (fun l ↦ deriv (kerrRadialPot M a E₀ l Q₀) r₀) L₀ * κL +
         deriv (fun q ↦ deriv (kerrRadialPot M a E₀ L₀ q) r₀) Q₀ * κQ) := by rfl

private lemma deriv_dr_E (M a E₀ L₀ Q₀ r₀ : ℝ) :
    deriv (fun e ↦ deriv (kerrRadialPot M a e L₀ Q₀) r₀) E₀ =
      8 * E₀ * r₀ ^ 3 + 4 * a ^ 2 * E₀ * r₀ - 4 * M * a * (L₀ - a * E₀) := by
  rw [deriv_quartic 0 0 (4 * r₀ ^ 3 + 2 * a ^ 2 * r₀ + 2 * M * a ^ 2) (-4 * M * a * L₀)
    (-4 * r₀ ^ 3 + 6 * M * r₀ ^ 2 - 2 * (a ^ 2 + L₀ ^ 2 + Q₀) * r₀ + 2 * M * (L₀ ^ 2 + Q₀))
    (fun e ↦ by rw [deriv_kerrRadialPot, kerrRadialPotDr_apply]; ring) E₀]
  ring

private lemma deriv_dr_L (M a E₀ L₀ Q₀ r₀ : ℝ) :
    deriv (fun l ↦ deriv (kerrRadialPot M a E₀ l Q₀) r₀) L₀ =
      -4 * L₀ * r₀ + 4 * M * (L₀ - a * E₀) := by
  rw [deriv_quartic 0 0 (-2 * r₀ + 2 * M) (-4 * M * a * E₀)
    (4 * (E₀ ^ 2 - 1) * r₀ ^ 3 + 6 * M * r₀ ^ 2 + 2 * (a ^ 2 * (E₀ ^ 2 - 1) - Q₀) * r₀ +
      2 * M * (a ^ 2 * E₀ ^ 2 + Q₀))
    (fun l ↦ by rw [deriv_kerrRadialPot, kerrRadialPotDr_apply]; ring) L₀]
  ring

private lemma deriv_dr_Q (M a E₀ L₀ Q₀ r₀ : ℝ) :
    deriv (fun q ↦ deriv (kerrRadialPot M a E₀ L₀ q) r₀) Q₀ = -2 * (r₀ - M) := by
  rw [deriv_quartic 0 0 0 (-2 * r₀ + 2 * M)
    (4 * (E₀ ^ 2 - 1) * r₀ ^ 3 + 6 * M * r₀ ^ 2 + 2 * (a ^ 2 * (E₀ ^ 2 - 1) - L₀ ^ 2) * r₀ +
      2 * M * (L₀ - a * E₀) ^ 2)
    (fun q ↦ by rw [deriv_kerrRadialPot, kerrRadialPotDr_apply]; ring) Q₀]
  ring

/-- Closed-form evaluation of `transitionCoeffB`. -/
theorem transitionCoeffB_eq (M a E₀ L₀ Q₀ r₀ κE κL κQ : ℝ) :
    transitionCoeffB M a E₀ L₀ Q₀ r₀ κE κL κQ =
      (4 * E₀ * r₀ ^ 3 + 2 * a ^ 2 * E₀ * r₀ - 2 * M * a * (L₀ - a * E₀)) * κE +
        (-2 * L₀ * r₀ + 2 * M * (L₀ - a * E₀)) * κL - (r₀ - M) * κQ := by
  rw [transitionCoeffB_apply, deriv_dr_E, deriv_dr_L, deriv_dr_Q]; ring

/-- Exact radial-potential Taylor expansion around an ISSO `(r₀, E₀, L₀, Q₀)`. -/
theorem kerrRadialPot_taylor_ISSO {M a E₀ L₀ Q₀ r₀ : ℝ} (hisso : IsISSO M a E₀ L₀ Q₀ r₀)
    (x δE δL δQ : ℝ) :
    kerrRadialPot M a (E₀ + δE) (L₀ + δL) (Q₀ + δQ) (r₀ + x) =
      -(2 / 3 : ℝ) * transitionCoeffA M a E₀ L₀ Q₀ r₀ * x ^ 3 +
        (deriv (fun e ↦ deriv (kerrRadialPot M a e L₀ Q₀) r₀) E₀ * δE +
         deriv (fun l ↦ deriv (kerrRadialPot M a E₀ l Q₀) r₀) L₀ * δL +
         deriv (fun q ↦ deriv (kerrRadialPot M a E₀ L₀ q) r₀) Q₀ * δQ) * x +
        kerrRadialPot M a (E₀ + δE) (L₀ + δL) (Q₀ + δQ) r₀ +
        ((r₀ * (2 * r₀ ^ 2 + a ^ 2) * δE ^ 2 - r₀ * δL ^ 2 + M * (δL - a * δE) ^ 2) * 2 * x +
          ((2 * E₀ * δE + δE ^ 2) * (6 * r₀ ^ 2 + a ^ 2) - δL ^ 2 - 2 * L₀ * δL - δQ) * x ^ 2 +
          4 * r₀ * (2 * E₀ * δE + δE ^ 2) * x ^ 3 + ((E₀ + δE) ^ 2 - 1) * x ^ 4) := by
  rcases hisso with ⟨⟨_, hR1⟩, hR2⟩
  rw [deriv_kerrRadialPot, kerrRadialPotDr_apply] at hR1
  rw [deriv_deriv_kerrRadialPot, kerrRadialPotDr2_apply] at hR2
  rw [transitionCoeffA_eq, deriv_dr_E, deriv_dr_L, deriv_dr_Q]
  simp only [kerrRadialPot_apply, kerrDelta_apply]
  linear_combination x * hR1 + (1 / 2 : ℝ) * x ^ 2 * hR2

/-- Exact half-derivative expansion around an ISSO:
$\frac{1}{2}\partial_r R(r_0 + x, \mathcal{C}_0 + \delta\mathcal{C}) =
-A x^2 + B_{\mathrm{lin}} + \text{higher-order terms}$. -/
theorem half_deriv_kerrRadialPot_taylor_ISSO {M a E₀ L₀ Q₀ r₀ : ℝ}
    (hisso : IsISSO M a E₀ L₀ Q₀ r₀) (x δE δL δQ : ℝ) :
    (1 / 2 : ℝ) * deriv (kerrRadialPot M a (E₀ + δE) (L₀ + δL) (Q₀ + δQ)) (r₀ + x) =
      -transitionCoeffA M a E₀ L₀ Q₀ r₀ * x ^ 2 +
        (1 / 2 : ℝ) *
          (deriv (fun e ↦ deriv (kerrRadialPot M a e L₀ Q₀) r₀) E₀ * δE +
           deriv (fun l ↦ deriv (kerrRadialPot M a E₀ l Q₀) r₀) L₀ * δL +
           deriv (fun q ↦ deriv (kerrRadialPot M a E₀ L₀ q) r₀) Q₀ * δQ) +
        ((r₀ * (2 * r₀ ^ 2 + a ^ 2) * δE ^ 2 - r₀ * δL ^ 2 + M * (δL - a * δE) ^ 2) +
          ((2 * E₀ * δE + δE ^ 2) * (6 * r₀ ^ 2 + a ^ 2) - δL ^ 2 - 2 * L₀ * δL - δQ) * x +
          6 * r₀ * (2 * E₀ * δE + δE ^ 2) * x ^ 2 + 2 * ((E₀ + δE) ^ 2 - 1) * x ^ 3) := by
  rcases hisso with ⟨⟨_, hR1⟩, hR2⟩
  rw [deriv_kerrRadialPot, kerrRadialPotDr_apply] at hR1
  rw [deriv_deriv_kerrRadialPot, kerrRadialPotDr2_apply] at hR2
  rw [deriv_kerrRadialPot, kerrRadialPotDr_apply, transitionCoeffA_eq,
    deriv_dr_E, deriv_dr_L, deriv_dr_Q]
  linear_combination (1 / 2 : ℝ) * hR1 + (1 / 2 : ℝ) * x * hR2

/-- Under linear drift $\delta\mathcal{C} = \eta \kappa_{\mathcal{C}} (t - t_0)$, the linear
forcing term equals $B\eta(t - t_0)$. -/
theorem linear_forcing_eq_transitionCoeffB (M a E₀ L₀ Q₀ r₀ η κE κL κQ lam lam₀ : ℝ) :
    (1 / 2 : ℝ) *
      (deriv (fun e ↦ deriv (kerrRadialPot M a e L₀ Q₀) r₀) E₀ * (η * κE * (lam - lam₀)) +
       deriv (fun l ↦ deriv (kerrRadialPot M a E₀ l Q₀) r₀) L₀ * (η * κL * (lam - lam₀)) +
       deriv (fun q ↦ deriv (kerrRadialPot M a E₀ L₀ q) r₀) Q₀ * (η * κQ * (lam - lam₀))) =
      transitionCoeffB M a E₀ L₀ Q₀ r₀ κE κL κQ * η * (lam - lam₀) := by
  rw [transitionCoeffB_apply]; ring

/-- Openness of the preimage of an open set under $T(t) = -(\eta A B)^{1/5}(t - t_0)$. -/
theorem isOpen_painleveIRescale_preimage {S : Set ℝ} (hS : IsOpen S) (η A B lam₀ : ℝ) :
    IsOpen ((fun t ↦ -(η * A * B) ^ (1 / 5 : ℝ) * (t - lam₀)) ⁻¹' S) :=
  hS.preimage ((continuous_id.sub continuous_const).const_mul _)

private lemma deriv_comp_affine {c β lam₀ : ℝ} (hc : c ≠ 0) (hβ : β ≠ 0) (F : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ c * F (β * (s - lam₀))) t = c * β * deriv F (β * (t - lam₀)) := by
  by_cases hdiff : DifferentiableAt ℝ F (β * (t - lam₀))
  · have hT : HasDerivAt (fun s ↦ β * (s - lam₀)) β t :=
      (((hasDerivAt_id' t).sub_const lam₀).const_mul β).congr_deriv (by ring)
    exact ((((hdiff.hasDerivAt).comp t hT).const_mul c).congr_deriv (by ring)).deriv
  · have hndiff : ¬ DifferentiableAt ℝ (fun s ↦ c * F (β * (s - lam₀))) t := by
      intro hd; apply hdiff
      have hinv : HasDerivAt (fun u ↦ u / β + lam₀) (1 / β) (β * (t - lam₀)) :=
        (((hasDerivAt_id' (β * (t - lam₀))).div_const β).add_const lam₀).congr_deriv (by ring)
      have hd' : DifferentiableAt ℝ (fun s ↦ c * F (β * (s - lam₀)))
          ((β * (t - lam₀)) / β + lam₀) := by
        rwa [mul_div_cancel_left₀ _ hβ, sub_add_cancel]
      have hsub : F = fun u ↦ c⁻¹ * ((fun s ↦ c * F (β * (s - lam₀))) ∘
          (fun w ↦ w / β + lam₀)) u := by
        funext u; dsimp only [Function.comp_def]
        rw [add_sub_cancel_right, mul_div_cancel₀ u hβ, inv_mul_cancel_left₀ hc]
      rw [hsub]
      exact (hd'.comp (β * (t - lam₀)) hinv.differentiableAt).const_mul c⁻¹
    rw [deriv_zero_of_not_differentiableAt hndiff, deriv_zero_of_not_differentiableAt hdiff,
      mul_zero]

/-- Smoothness preservation under the multiscale Painlevé I rescaling. -/
theorem contDiffOn_painleveI_rescaling {X : ℝ → ℝ} {S : Set ℝ} {n : WithTop ℕ∞}
    (η A B lam₀ : ℝ) (hX : ContDiffOn ℝ n X S) :
    let T := fun t : ℝ ↦ -(η * A * B) ^ (1 / 5 : ℝ) * (t - lam₀)
    ContDiffOn ℝ n (fun t ↦ η ^ (2 / 5 : ℝ) * B ^ (2 / 5 : ℝ) * A ^ (-3 / 5 : ℝ) * X (T t))
      (T ⁻¹' S) := by
  intro T
  exact contDiff_const.contDiffOn.mul
    (hX.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffOn fun _ h ↦ h)

/-- **Multiscale Painlevé I rescaling:** if $X \in C^2(S)$ solves $X''(T) = -X(T)^2 - T$ on an open
set $S$, then $x(\lambda) = \eta^{2/5} B^{2/5} A^{-3/5} X(-(\eta A B)^{1/5}(\lambda - \lambda_0))$
is $C^2$ and solves $x''(\lambda) = -A x(\lambda)^2 + B \eta (\lambda - \lambda_0)$ on the
preimage open set. -/
theorem painleveI_rescaling {X : ℝ → ℝ} {S : Set ℝ} {η A B lam₀ : ℝ}
    (hη : 0 < η) (hA : 0 < A) (hB : 0 < B) (hS : IsOpen S)
    (hX : ContDiffOn ℝ 2 X S)
    (hPI : ∀ T ∈ S, deriv (deriv X) T = -(X T) ^ 2 - T) :
    let T := fun t : ℝ ↦ -(η * A * B) ^ (1 / 5 : ℝ) * (t - lam₀)
    let x := fun t : ℝ ↦ η ^ (2 / 5 : ℝ) * B ^ (2 / 5 : ℝ) * A ^ (-3 / 5 : ℝ) * X (T t)
    IsOpen (T ⁻¹' S) ∧ ContDiffOn ℝ 2 x (T ⁻¹' S) ∧
      ∀ t ∈ T ⁻¹' S, deriv (deriv x) t = -A * (x t) ^ 2 + B * η * (t - lam₀) := by
  refine ⟨isOpen_painleveIRescale_preimage hS η A B lam₀,
    contDiffOn_painleveI_rescaling η A B lam₀ hX, fun t ht ↦ ?_⟩
  set α := η ^ (2 / 5 : ℝ) * B ^ (2 / 5 : ℝ) * A ^ (-3 / 5 : ℝ)
  set β := -(η * A * B) ^ (1 / 5 : ℝ)
  have hα_pos : 0 < α := by positivity
  have hβ_neg : β < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (mul_pos (mul_pos hη hA) hB) _)
  have h1 : deriv (fun s ↦ α * X (β * (s - lam₀))) =
      fun s ↦ α * β * deriv X (β * (s - lam₀)) :=
    funext fun s ↦ deriv_comp_affine hα_pos.ne' hβ_neg.ne X s
  have h2 : deriv (deriv (fun s ↦ α * X (β * (s - lam₀)))) t =
      α * β ^ 2 * deriv (deriv X) (β * (t - lam₀)) := by
    rw [h1, deriv_comp_affine (mul_ne_zero hα_pos.ne' hβ_neg.ne) hβ_neg.ne (deriv X) t]; ring
  have hβ2 : β ^ 2 = η ^ (2 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * B ^ (2 / 5 : ℝ) := by
    dsimp only [β]
    rw [neg_sq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num; rw [Real.mul_rpow (mul_pos hη hA).le hB.le, Real.mul_rpow hη.le hA.le]
  have hA2 : A ^ (2 / 5 : ℝ) = A * A ^ (-3 / 5 : ℝ) := by
    conv_rhs => lhs; rw [← Real.rpow_one A]
    rw [← Real.rpow_add hA]; norm_num
  have hA_fac : α * β ^ 2 = A * α ^ 2 := by dsimp only [α]; rw [hβ2, hA2]; ring
  have hβ3 : -β ^ 3 = η ^ (3 / 5 : ℝ) * A ^ (3 / 5 : ℝ) * B ^ (3 / 5 : ℝ) := by
    dsimp only [β]
    rw [neg_pow, show ((-1 : ℝ) ^ 3) = -1 by norm_num, neg_one_mul, neg_neg,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num; rw [Real.mul_rpow (mul_pos hη hA).le hB.le, Real.mul_rpow hη.le hA.le]
  have hB_fac : -α * β ^ 3 = B * η := by
    have hη1 : η ^ (2 / 5 : ℝ) * η ^ (3 / 5 : ℝ) = η := by rw [← Real.rpow_add hη]; norm_num
    have hB1 : B ^ (2 / 5 : ℝ) * B ^ (3 / 5 : ℝ) = B := by rw [← Real.rpow_add hB]; norm_num
    have hA0 : A ^ (-3 / 5 : ℝ) * A ^ (3 / 5 : ℝ) = 1 := by rw [← Real.rpow_add hA]; norm_num
    calc -α * β ^ 3
      _ = α * (-β ^ 3) := by ring
      _ = (η ^ (2 / 5 : ℝ) * η ^ (3 / 5 : ℝ)) * (B ^ (2 / 5 : ℝ) * B ^ (3 / 5 : ℝ)) *
          (A ^ (-3 / 5 : ℝ) * A ^ (3 / 5 : ℝ)) := by dsimp only [α]; rw [hβ3]; ring
      _ = B * η := by rw [hη1, hB1, hA0]; ring
  change deriv (deriv (fun s ↦ α * X (β * (s - lam₀)))) t =
    -A * (α * X (β * (t - lam₀))) ^ 2 + B * η * (t - lam₀)
  rw [h2, hPI (β * (t - lam₀)) ht]
  linear_combination -(X (β * (t - lam₀))) ^ 2 * hA_fac + (t - lam₀) * hB_fac

/-- Genuine non-vacuity witness at the Schwarzschild ISCO ($M = 1$, $a = 0$, $r_0 = 6$). -/
theorem schwarzschild_transition_witness :
    let M : ℝ := 1; let a : ℝ := 0; let r₀ : ℝ := 6
    let E₀ : ℝ := 2 * Real.sqrt 2 / 3; let L₀ : ℝ := 2 * Real.sqrt 3; let Q₀ : ℝ := 0
    let κE : ℝ := 1; let κL : ℝ := 6 * Real.sqrt 6; let κQ : ℝ := 0
    IsISSO M a E₀ L₀ Q₀ r₀ ∧
      deriv (fun e ↦ kerrRadialPot M a e L₀ Q₀ r₀) E₀ * κE +
        deriv (fun l ↦ kerrRadialPot M a E₀ l Q₀ r₀) L₀ * κL = 0 ∧
      transitionCoeffA M a E₀ L₀ Q₀ r₀ = 1 ∧ 0 < transitionCoeffA M a E₀ L₀ Q₀ r₀ ∧
      transitionCoeffB M a E₀ L₀ Q₀ r₀ κE κL κQ = 216 * Real.sqrt 2 ∧
      0 < transitionCoeffB M a E₀ L₀ Q₀ r₀ κE κL κQ := by
  have hisso := schwarzschildISCO_isISSO (M := 1) (I := 0) one_pos
  have hv : Real.sqrt (1 / (6 * 1 : ℝ)) = 1 / Real.sqrt 6 := by
    rw [mul_one, Real.sqrt_div one_pos.le, Real.sqrt_one]
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hE : schwarzschildCircularEnergy (1 / Real.sqrt 6) = 2 * Real.sqrt 2 / 3 := by
    simp only [schwarzschildCircularEnergy_apply, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    rw [show (1 - 3 * (1 / 6 : ℝ)) = 1 / 2 by norm_num, Real.sqrt_div one_pos.le, Real.sqrt_one]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; norm_num
  have hL : schwarzschildCircularL 1 (1 / Real.sqrt 6) 0 = 2 * Real.sqrt 3 := by
    simp only [schwarzschildCircularL_apply, Real.cos_zero, one_mul, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    rw [show (1 - 3 * (1 / 6 : ℝ)) = 1 / 2 by norm_num, Real.sqrt_div one_pos.le,
      Real.sqrt_one, h6]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; rw [h2_sq]
  have hQ : schwarzschildCircularQ 1 (1 / Real.sqrt 6) 0 = 0 := by
    simp [schwarzschildCircularQ_apply]
  rw [hv, hE, hL, hQ, mul_one] at hisso
  have hqc : deriv (fun e ↦ kerrRadialPot 1 0 e (2 * Real.sqrt 3) 0 6) (2 * Real.sqrt 2 / 3) * 1 +
      deriv (fun l ↦ kerrRadialPot 1 0 (2 * Real.sqrt 2 / 3) l 0 6) (2 * Real.sqrt 3) *
        (6 * Real.sqrt 6) = 0 := by
    simp only [deriv_kerrRadialPot_E, deriv_kerrRadialPot_L, kerrRadialPotDE_apply,
      kerrRadialPotDL_apply, h6]
    ring_nf; rw [h3_sq]; ring
  have hA : transitionCoeffA 1 0 (2 * Real.sqrt 2 / 3) (2 * Real.sqrt 3) 0 6 = 1 := by
    rw [transitionCoeffA_eq]; ring_nf; rw [h2_sq]; norm_num
  have hB :
      transitionCoeffB 1 0 (2 * Real.sqrt 2 / 3) (2 * Real.sqrt 3) 0 6 1 (6 * Real.sqrt 6) 0 =
      216 * Real.sqrt 2 := by
    rw [transitionCoeffB_eq, h6]; ring_nf; rw [h3_sq]; ring
  exact ⟨hisso, hqc, hA, by linarith, hB, by rw [hB]; positivity⟩

/-- Genuine Kerr equatorial transition witness at $M = 1$, $\chi = 81/169$, $r_0 = 729/169$. -/
theorem kerr_equatorial_81_169_witness :
    let M : ℝ := 1; let χ : ℝ := 81 / 169; let r₀ : ℝ := 729 / 169
    let v := Real.sqrt (M / r₀)
    let E₀ := kerrEquatorialEnergy χ v true
    let L₀ := kerrEquatorialL M χ v true
    IsISSO M (M * χ) E₀ L₀ 0 r₀ ∧
      transitionCoeffA M (M * χ) E₀ L₀ 0 r₀ = 1 ∧
      0 < transitionCoeffA M (M * χ) E₀ L₀ 0 r₀ ∧
      0 < transitionCoeffB M (M * χ) E₀ L₀ 0 r₀ 1 1 0 := by
  have hisso := kerrEquatorialISCORadius_isISSO (M := 1) (χ := 81 / 169) (prograde := true)
    one_pos (by norm_num) (by norm_num)
  rw [kerrEquatorialISCORadius_81_169] at hisso
  have hv : Real.sqrt (1 / (729 / 169 : ℝ)) = 13 / 27 := by
    rw [show (1 / (729 / 169 : ℝ)) = (13 / 27) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hE2 : kerrEquatorialEnergy (81 / 169) (13 / 27) true ^ 2 = 1849 / 2187 := by
    simp only [kerrEquatorialEnergy_apply, ↓reduceIte, div_pow]
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hA : transitionCoeffA 1 (1 * (81 / 169))
      (kerrEquatorialEnergy (81 / 169) (Real.sqrt (1 / (729 / 169))) true)
      (kerrEquatorialL 1 (81 / 169) (Real.sqrt (1 / (729 / 169))) true) 0 (729 / 169) = 1 := by
    rw [transitionCoeffA_eq, hv, hE2]; norm_num
  have hE_gt : (9 / 10 : ℝ) < kerrEquatorialEnergy (81 / 169) (13 / 27) true := by
    have hEp : 0 < kerrEquatorialEnergy (81 / 169) (13 / 27) true := by
      simp only [kerrEquatorialEnergy_apply, ↓reduceIte]; positivity
    have : (81 / 100 : ℝ) < kerrEquatorialEnergy (81 / 169) (13 / 27) true ^ 2 := by
      rw [hE2]; norm_num
    nlinarith
  have hL_lt : kerrEquatorialL 1 (81 / 169) (13 / 27) true < 3 := by
    have hLp : 0 < kerrEquatorialL 1 (81 / 169) (13 / 27) true := by
      simp only [kerrEquatorialL_apply, ↓reduceIte]; positivity
    have hL2 : kerrEquatorialL 1 (81 / 169) (13 / 27) true ^ 2 < 9 := by
      simp only [kerrEquatorialL_apply, ↓reduceIte, mul_pow, div_pow]
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  have hL_pos : 0 < kerrEquatorialL 1 (81 / 169) (13 / 27) true := by
    simp only [kerrEquatorialL_apply, ↓reduceIte]; positivity
  have hB : 0 < transitionCoeffB 1 (1 * (81 / 169))
      (kerrEquatorialEnergy (81 / 169) (Real.sqrt (1 / (729 / 169))) true)
      (kerrEquatorialL 1 (81 / 169) (Real.sqrt (1 / (729 / 169))) true) 0 (729 / 169) 1 1 0 := by
    rw [transitionCoeffB_eq, hv]; nlinarith
  exact ⟨hisso, hA, by linarith, hB⟩

end Papers.arxiv_2606_13786
