module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Alexandrov, "Duck hunting with
   quantum mechanics", arXiv:2608.00579 (v3), https://arxiv.org/abs/2608.00579v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2608_00579.Defs
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Elliptic Curve Weierstrass Reduction, Residues at `±i`, and Biholomorphism

This module formalizes Appendix B ("Elliptic curve analysis") of
`main.tex` (`arXiv:2608.00579v3`).

## Main declarations

* `Papers.arxiv_2608_00579.rsjUZeroSq`,
  `Papers.arxiv_2608_00579.rsjUInfSq`,
  `Papers.arxiv_2608_00579.rsjCurveConst`,
  `Papers.arxiv_2608_00579.rsjActionFormConst`: branch points $u_0^2, u_\infty^2$, curve
  constant $C_0$, and repaired action-form constant $C = 2 \sqrt{(A - B)^2 - 1}$.
* `Papers.arxiv_2608_00579.cos_eq_weierstrass`,
  `Papers.arxiv_2608_00579.twoFold_branchPoints_pos`,
  `Papers.arxiv_2608_00579.rsjCurve_weierstrass_eq`,
  `Papers.arxiv_2608_00579.rsjCurve_legendre_eq`,
  `Papers.arxiv_2608_00579.rsjNegPotential_weierstrass_eq`,
  `Papers.arxiv_2608_00579.rsjActionIntegrand_weierstrass_eq`: Weierstrass half-angle
  parametrization $u = \tan(\tau/2)$ of the critical curve and action 1-form $\Omega$.
* `Papers.arxiv_2608_00579.rsjActionPoly`,
  `Papers.arxiv_2608_00579.rsjActionPoly_values_at_I`,
  `Papers.arxiv_2608_00579.rsjActionPoly_factored`,
  `Papers.arxiv_2608_00579.rsjActionForm_residue_at_I`,
  `Papers.arxiv_2608_00579.rsjActionForm_residue_at_neg_I`,
  `Papers.arxiv_2608_00579.rsjActionForm_circleIntegral_at_poles`: local Cauchy residues
  $\mathrm{Res}_{u=\pm i}\Omega = \pm B$ and explicit local analytic branch construction.
* `Papers.arxiv_2608_00579.rsjBiholomorphism_momentum`: algebraic curve isomorphism
  $(u, \Phi) \mapsto (u, p_0)$ between $\Phi^2 = f_- / f_+$ and $p_0^2 = -f_- f_+$.

## Source correspondence

* `main.tex` (`\label{eq:crit-ell-curve}`, lines 193–204, and
  Appendix B `\label{app:ell-curve}`, lines 763–814; repaired prefactor at lines 970–972).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00579

open scoped Real Topology Interval
open Complex Filter MeasureTheory intervalIntegral Metric Set

/-! ### 1. Branch points and Weierstrass critical-curve identities (`main.tex:771–786`) -/

/-- Squared branch point `u₀² = (A + B - 1) / (A - B + 1)` of the critical elliptic curve. -/
def rsjUZeroSq (A B : ℝ) : ℝ := (A + B - 1) / (A - B + 1)

/-- Unfolding definition of `rsjUZeroSq`. -/
theorem rsjUZeroSq_def : rsjUZeroSq = fun A B ↦ (A + B - 1) / (A - B + 1) := by
  unfold rsjUZeroSq; rfl

/-- Pointwise evaluation of `rsjUZeroSq`. -/
@[simp] theorem rsjUZeroSq_apply (A B : ℝ) :
    rsjUZeroSq A B = (A + B - 1) / (A - B + 1) := by
  unfold rsjUZeroSq; rfl

/-- Squared branch point `u_∞² = (A + B + 1) / (A - B - 1)` of the critical elliptic curve. -/
def rsjUInfSq (A B : ℝ) : ℝ := (A + B + 1) / (A - B - 1)

/-- Unfolding definition of `rsjUInfSq`. -/
theorem rsjUInfSq_def : rsjUInfSq = fun A B ↦ (A + B + 1) / (A - B - 1) := by
  unfold rsjUInfSq; rfl

/-- Pointwise evaluation of `rsjUInfSq`. -/
@[simp] theorem rsjUInfSq_apply (A B : ℝ) :
    rsjUInfSq A B = (A + B + 1) / (A - B - 1) := by
  unfold rsjUInfSq; rfl

/-- Critical-curve normalization constant `C₀ = (1 + u_∞²) / (1 + u₀²)` (`main.tex:785`). -/
def rsjCurveConst (A B : ℝ) : ℝ := (1 + rsjUInfSq A B) / (1 + rsjUZeroSq A B)

/-- Unfolding definition of `rsjCurveConst`. -/
theorem rsjCurveConst_def :
    rsjCurveConst = fun A B ↦ (1 + rsjUInfSq A B) / (1 + rsjUZeroSq A B) := by
  unfold rsjCurveConst; rfl

/-- Action 1-form prefactor `C = 2 √((A - B)² - 1)` in the `2FP` Weierstrass representation
(repaired from `main.tex:804` `√(1 - (A - B)²)` to match `main.tex:970–972`). -/
def rsjActionFormConst (A B : ℝ) : ℝ := 2 * Real.sqrt ((A - B) ^ 2 - 1)

/-- Unfolding definition of `rsjActionFormConst`. -/
theorem rsjActionFormConst_def :
    rsjActionFormConst = fun A B ↦ 2 * Real.sqrt ((A - B) ^ 2 - 1) := by
  unfold rsjActionFormConst; rfl

/-- Pointwise evaluation of `rsjActionFormConst`. -/
@[simp] theorem rsjActionFormConst_apply (A B : ℝ) :
    rsjActionFormConst A B = 2 * Real.sqrt ((A - B) ^ 2 - 1) := by
  unfold rsjActionFormConst; rfl

/-- Half-angle cosine identity `cos τ = (1 - tan²(τ/2)) / (1 + tan²(τ/2))` away from
`cos(τ/2) = 0`. -/
theorem cos_eq_weierstrass {τ : ℝ} (hcos : Real.cos (τ / 2) ≠ 0) :
    Real.cos τ = (1 - Real.tan (τ / 2) ^ 2) / (1 + Real.tan (τ / 2) ^ 2) := by
  have h1 : 1 + Real.tan (τ / 2) ^ 2 = (Real.cos (τ / 2) ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos),
      Real.cos_sq_add_sin_sq, one_div]
  have hcos_τ : Real.cos τ = 2 * Real.cos (τ / 2) ^ 2 - 1 := by
    conv_lhs => rw [show τ = 2 * (τ / 2) by ring, Real.cos_two_mul]
  rw [h1, div_inv_eq_mul, Real.tan_eq_sin_div_cos, div_pow, hcos_τ]
  field_simp [hcos]
  rw [← Real.cos_sq_add_sin_sq (τ / 2)]
  ring

/-- In the 2FP positive-`A` regime `1 + |B| < A`, both `u₀²` and `u_∞²` satisfy `0 < u₀² < u_∞²`
and `C₀ = (A - B + 1) / (A - B - 1)`. -/
theorem twoFold_branchPoints_pos {A B : ℝ} (hA : 1 + |B| < A) :
    0 < rsjUZeroSq A B ∧ rsjUZeroSq A B < rsjUInfSq A B ∧
      rsjCurveConst A B = (A - B + 1) / (A - B - 1) := by
  have hB1 : -|B| ≤ B := neg_abs_le B
  have hB2 : B ≤ |B| := le_abs_self B
  have hd0 : 0 < A - B + 1 := by linarith
  have hd1 : 0 < A - B - 1 := by linarith
  have hn0 : 0 < A + B - 1 := by linarith
  have h1u0 : 1 + rsjUZeroSq A B = 2 * A / (A - B + 1) := by
    rw [rsjUZeroSq_apply]; field_simp [hd0.ne']; ring
  have h1ui : 1 + rsjUInfSq A B = 2 * A / (A - B - 1) := by
    rw [rsjUInfSq_apply]; field_simp [hd1.ne']; ring
  have hAp : 0 < A := by linarith [abs_nonneg B]
  refine ⟨div_pos hn0 hd0, ?_, ?_⟩
  · rw [rsjUZeroSq_apply, rsjUInfSq_apply, div_lt_div_iff₀ hd0 hd1]
    nlinarith [abs_nonneg B]
  · rw [rsjCurveConst, h1ui, h1u0]
    field_simp [hd0.ne', hd1.ne', hAp.ne']

/-- Rational Weierstrass form of `f₋(τ) / f₊(τ)` (`main.tex:771`). -/
theorem rsjCurve_weierstrass_eq {A B τ : ℝ} (hcos : Real.cos (τ / 2) ≠ 0) :
    let u := Real.tan (τ / 2)
    rsjFMinus A B τ / rsjFPlus A B τ =
      ((1 - A - B) + (1 + A - B) * u ^ 2) / ((1 + A + B) + (1 + B - A) * u ^ 2) := by
  intro u
  have hpos : 0 < 1 + u ^ 2 := by positivity
  simp only [rsjFMinus_apply, rsjFPlus_apply, cos_eq_weierstrass hcos]
  change ((1 - (B + A * ((1 - u ^ 2) / (1 + u ^ 2)))) / 2) /
      ((1 + (B + A * ((1 - u ^ 2) / (1 + u ^ 2)))) / 2) =
    ((1 - A - B) + (1 + A - B) * u ^ 2) / ((1 + A + B) + (1 + B - A) * u ^ 2)
  field_simp [hpos.ne']
  ring

/-- Factored form `C₀ * (u² - u₀²) / (u_∞² - u²)` of the critical elliptic curve
(`main.tex:785`). -/
theorem rsjCurve_legendre_eq {A B τ : ℝ} (hcos : Real.cos (τ / 2) ≠ 0)
    (hd0 : A - B + 1 ≠ 0) (hd1 : A - B - 1 ≠ 0) (hA0 : A ≠ 0) :
    let u := Real.tan (τ / 2)
    rsjFMinus A B τ / rsjFPlus A B τ =
      rsjCurveConst A B * (u ^ 2 - rsjUZeroSq A B) / (rsjUInfSq A B - u ^ 2) := by
  intro u
  rw [rsjCurve_weierstrass_eq hcos, rsjCurveConst, rsjUZeroSq_apply, rsjUInfSq_apply]
  have h1u0 : 1 + (A + B - 1) / (A - B + 1) = 2 * A / (A - B + 1) := by
    field_simp [hd0]; ring
  have h1ui : 1 + (A + B + 1) / (A - B - 1) = 2 * A / (A - B - 1) := by
    field_simp [hd1]; ring
  rw [h1ui, h1u0]
  field_simp [hd0, hd1, hA0]
  ring

/-- Algebraic identity for `-f₋(τ) f₊(τ)` in the Weierstrass coordinate `u = tan(τ/2)`:
`4 (-f₋ f₊) = ((A - B)² - 1) (u² - u₀²)(u² - u_∞²) / (1 + u²)²` (`main.tex:802, 970`). -/
theorem rsjNegPotential_weierstrass_eq {A B τ : ℝ} (hcos : Real.cos (τ / 2) ≠ 0)
    (hd0 : A - B + 1 ≠ 0) (hd1 : A - B - 1 ≠ 0) :
    let u := Real.tan (τ / 2);
    4 * (-rsjFMinus A B τ * rsjFPlus A B τ) =
      ((A - B) ^ 2 - 1) * (u ^ 2 - rsjUZeroSq A B) * (u ^ 2 - rsjUInfSq A B) /
        (1 + u ^ 2) ^ 2 := by
  intro u
  have hpos : 0 < 1 + u ^ 2 := by positivity
  simp only [rsjFMinus_apply, rsjFPlus_apply, cos_eq_weierstrass hcos, rsjUZeroSq_apply,
    rsjUInfSq_apply]
  change 4 * (-((1 - (B + A * ((1 - u ^ 2) / (1 + u ^ 2)))) / 2) *
      ((1 + (B + A * ((1 - u ^ 2) / (1 + u ^ 2)))) / 2)) =
    ((A - B) ^ 2 - 1) * (u ^ 2 - (A + B - 1) / (A - B + 1)) *
      (u ^ 2 - (A + B + 1) / (A - B - 1)) / (1 + u ^ 2) ^ 2
  field_simp [hpos.ne', hd0, hd1]
  ring

/-- Action integrand identity in the Weierstrass coordinate `u = tan(τ/2)` in the 2FP regime
(`main.tex:802, 970`):
`(2 / (1 + u²)) * √((B + A cos τ)² - 1) =`
`  rsjActionFormConst A B * √((u₀² - u²)(u_∞² - u²)) / (1 + u²)²`,
matching `C = 2 √((A - B)² - 1)` in `main.tex:970` under `dτ = 2 du / (1 + u²)`. -/
theorem rsjActionIntegrand_weierstrass_eq {A B τ : ℝ} (hA : 1 + |B| < A)
    (hcos : Real.cos (τ / 2) ≠ 0) :
    let u := Real.tan (τ / 2)
    (2 / (1 + u ^ 2)) * Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) =
      rsjActionFormConst A B *
        (Real.sqrt ((rsjUZeroSq A B - u ^ 2) * (rsjUInfSq A B - u ^ 2)) / (1 + u ^ 2) ^ 2) := by
  intro u
  rw [rsjActionFormConst_apply]
  have hB1 : -|B| ≤ B := neg_abs_le B
  have hB2 : B ≤ |B| := le_abs_self B
  have hd0 : 0 < A - B + 1 := by linarith
  have hd1 : 0 < A - B - 1 := by linarith
  have hAB : 0 < (A - B) ^ 2 - 1 := by nlinarith
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hsq_eq : (B + A * Real.cos τ) ^ 2 - 1 =
      (((A - B) ^ 2 - 1) * ((rsjUZeroSq A B - u ^ 2) * (rsjUInfSq A B - u ^ 2))) /
        (1 + u ^ 2) ^ 2 := by
    have hcos_u : B + A * Real.cos τ = (B * (1 + u ^ 2) + A * (1 - u ^ 2)) / (1 + u ^ 2) := by
      change B + A * Real.cos τ =
        (B * (1 + Real.tan (τ / 2) ^ 2) + A * (1 - Real.tan (τ / 2) ^ 2)) /
          (1 + Real.tan (τ / 2) ^ 2)
      rw [cos_eq_weierstrass hcos]
      field_simp [hpos.ne']
    rw [hcos_u, rsjUZeroSq_apply, rsjUInfSq_apply]
    field_simp [hpos.ne', hd0.ne', hd1.ne']
    ring
  by_cases hneg : 0 ≤ (B + A * Real.cos τ) ^ 2 - 1
  · have h0 : 0 ≤ (((A - B) ^ 2 - 1) *
        ((rsjUZeroSq A B - u ^ 2) * (rsjUInfSq A B - u ^ 2))) / (1 + u ^ 2) ^ 2 :=
      hsq_eq ▸ hneg
    have h1 : 0 ≤ ((A - B) ^ 2 - 1) *
        ((rsjUZeroSq A B - u ^ 2) * (rsjUInfSq A B - u ^ 2)) :=
      (div_nonneg_iff.mp h0).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_le.mpr (by positivity)))
    have hprod_nn : 0 ≤ (rsjUZeroSq A B - u ^ 2) * (rsjUInfSq A B - u ^ 2) :=
      nonneg_of_mul_nonneg_right h1 hAB
    rw [hsq_eq, Real.sqrt_div (by positivity), Real.sqrt_mul hAB.le, Real.sqrt_sq hpos.le,
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sq (1 + u ^ 2), mul_inv]
    ring
  · have hlt : (B + A * Real.cos τ) ^ 2 - 1 < 0 := lt_of_not_ge hneg
    have h0 : (((A - B) ^ 2 - 1) *
        ((rsjUZeroSq A B - u ^ 2) * (rsjUInfSq A B - u ^ 2))) / (1 + u ^ 2) ^ 2 < 0 :=
      hsq_eq ▸ hlt
    have h1 : ((A - B) ^ 2 - 1) *
        ((rsjUZeroSq A B - u ^ 2) * (rsjUInfSq A B - u ^ 2)) < 0 :=
      (div_neg_iff.mp h0).elim (fun ⟨_, h⟩ ↦ absurd h (not_lt.mpr (by positivity)))
        (fun ⟨h, _⟩ ↦ h)
    have hneg_prod : (rsjUZeroSq A B - u ^ 2) * (rsjUInfSq A B - u ^ 2) < 0 :=
      neg_of_mul_neg_right h1 hAB.le
    rw [Real.sqrt_eq_zero_of_nonpos hlt.le, Real.sqrt_eq_zero_of_nonpos hneg_prod.le]
    ring

/-- Real holomorphic differential integrand `C₀ / √((u₀² - u²)(u_∞² - u²))` along the
real `α`-interval `(-u₀, u₀)` (`main.tex:789–793`). -/
def rsjHolomorphicFormReal (A B u : ℝ) : ℝ :=
  rsjCurveConst A B / Real.sqrt ((rsjUZeroSq A B - u ^ 2) * (rsjUInfSq A B - u ^ 2))

theorem rsjHolomorphicFormReal_def :
    rsjHolomorphicFormReal = fun A B u ↦
      rsjCurveConst A B / Real.sqrt ((rsjUZeroSq A B - u ^ 2) * (rsjUInfSq A B - u ^ 2)) := by
  unfold rsjHolomorphicFormReal; rfl

/-- Holomorphic $\alpha$-period `Ω_α = 2 ∫_{-u₀}^{u₀} rsjHolomorphicFormReal A B u du`
(`main.tex:793`). -/
def rsjHolomorphicPeriodAlpha (A B : ℝ) : ℝ :=
  2 * ∫ u in (-Real.sqrt (rsjUZeroSq A B))..Real.sqrt (rsjUZeroSq A B),
    rsjHolomorphicFormReal A B u

theorem rsjHolomorphicPeriodAlpha_def :
    rsjHolomorphicPeriodAlpha = fun A B ↦
      2 * ∫ u in (-Real.sqrt (rsjUZeroSq A B))..Real.sqrt (rsjUZeroSq A B),
        rsjHolomorphicFormReal A B u := by
  unfold rsjHolomorphicPeriodAlpha; rfl

/-- Holomorphic $\beta$-period `Ω_β = 2 i ∫_{u₀}^{u_∞} C₀ / √((u² - u₀²)(u_∞² - u²)) du`
(`main.tex:794`). -/
def rsjHolomorphicPeriodBeta (A B : ℝ) : ℂ :=
  Complex.I * ((2 * ∫ u in Real.sqrt (rsjUZeroSq A B)..Real.sqrt (rsjUInfSq A B),
    rsjCurveConst A B / Real.sqrt ((u ^ 2 - rsjUZeroSq A B) * (rsjUInfSq A B - u ^ 2)) : ℝ) : ℂ)

theorem rsjHolomorphicPeriodBeta_def :
    rsjHolomorphicPeriodBeta = fun A B ↦
      Complex.I * ((2 * ∫ u in Real.sqrt (rsjUZeroSq A B)..Real.sqrt (rsjUInfSq A B),
        rsjCurveConst A B /
          Real.sqrt ((u ^ 2 - rsjUZeroSq A B) * (rsjUInfSq A B - u ^ 2)) : ℝ) : ℂ) := by
  unfold rsjHolomorphicPeriodBeta; rfl

/-- Complex torus modulus `𝒯 = Ω_β / Ω_α` (`main.tex:798`). -/
def rsjTorusModulus (A B : ℝ) : ℂ :=
  rsjHolomorphicPeriodBeta A B / (rsjHolomorphicPeriodAlpha A B : ℂ)

theorem rsjTorusModulus_def :
    rsjTorusModulus = fun A B ↦
      rsjHolomorphicPeriodBeta A B / (rsjHolomorphicPeriodAlpha A B : ℂ) := by
  unfold rsjTorusModulus; rfl

/-- Complete elliptic evaluation of `Ω_α`, `Ω_β`, and `𝒯` in the positive-`A` 2FP regime
(`1 + |B| < A`, `main.tex:793–799`), using `k² = u₀² / u_∞²` and `(k')² = 1 - k²`. -/
theorem rsjHolomorphicPeriods_and_torusModulus_2FP {A B : ℝ} (hA : 1 + |B| < A) :
    let k := Real.sqrt (rsjUZeroSq A B / rsjUInfSq A B)
    let k' := Real.sqrt (1 - rsjUZeroSq A B / rsjUInfSq A B)
    rsjHolomorphicPeriodAlpha A B =
        4 * rsjCurveConst A B / Real.sqrt (rsjUInfSq A B) * TauCeti.Real.legendreK k ∧
      rsjHolomorphicPeriodBeta A B =
        Complex.I *
          ((2 * rsjCurveConst A B / Real.sqrt (rsjUInfSq A B) * TauCeti.Real.legendreK k' :
            ℝ) : ℂ) ∧
      rsjTorusModulus A B =
        Complex.I * ((TauCeti.Real.legendreK k' / (2 * TauCeti.Real.legendreK k) : ℝ) : ℂ) := by
  intro k k'
  have ⟨hu0_pos, hu0_lt, _⟩ := twoFold_branchPoints_pos hA
  have hui_pos : 0 < rsjUInfSq A B := hu0_pos.trans hu0_lt
  set u0 : ℝ := Real.sqrt (rsjUZeroSq A B)
  set ui : ℝ := Real.sqrt (rsjUInfSq A B)
  have hu0_gt0 : 0 < u0 := Real.sqrt_pos.mpr hu0_pos
  have hui_gt0 : 0 < ui := Real.sqrt_pos.mpr hui_pos
  have hu0_sq : u0 ^ 2 = rsjUZeroSq A B := Real.sq_sqrt hu0_pos.le
  have hui_sq : ui ^ 2 = rsjUInfSq A B := Real.sq_sqrt hui_pos.le
  have hksq_pos : 0 < rsjUZeroSq A B / rsjUInfSq A B := div_pos hu0_pos hui_pos
  have hksq_lt : rsjUZeroSq A B / rsjUInfSq A B < 1 := (div_lt_one hui_pos).mpr hu0_lt
  have hk_sq : k ^ 2 = rsjUZeroSq A B / rsjUInfSq A B := Real.sq_sqrt hksq_pos.le
  have hk'_sq : k' ^ 2 = 1 - rsjUZeroSq A B / rsjUInfSq A B := Real.sq_sqrt (by linarith)
  have hk_lt : k ^ 2 < 1 := hk_sq ▸ hksq_lt
  have hk'_lt : k' ^ 2 < 1 := by rw [hk'_sq]; linarith
  have hB1 : -|B| ≤ B := neg_abs_le B
  have hB2 : B ≤ |B| := le_abs_self B
  have hC0_pos : 0 < rsjCurveConst A B := by
    rw [(twoFold_branchPoints_pos hA).2.2]
    exact div_pos (by linarith) (by linarith)
  have hK_pos : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos hk_lt
  have hone_sub_sin : ∀ s : ℝ, s < 1 → ∀ θ : ℝ, 0 < 1 - s * Real.sin θ ^ 2 :=
    fun s hs θ ↦ TauCeti.one_sub_mul_sin_sq_pos hs θ
  have hα_half :
      (∫ u in (0 : ℝ)..u0,
        rsjCurveConst A B / Real.sqrt ((rsjUZeroSq A B - u ^ 2) * (rsjUInfSq A B - u ^ 2))) =
        rsjCurveConst A B / ui * TauCeti.Real.legendreK k := by
    let φ : ℝ → ℝ := fun θ ↦ u0 * Real.sin θ
    let φ' : ℝ → ℝ := fun θ ↦ u0 * Real.cos θ
    let g : ℝ → ℝ := fun u ↦
      rsjCurveConst A B / Real.sqrt ((rsjUZeroSq A B - u ^ 2) * (rsjUInfSq A B - u ^ 2))
    have hφ_cont : ContinuousOn φ [[(0 : ℝ), π / 2]] := by fun_prop
    have hφ_deriv : ∀ θ ∈ Ioo (min (0 : ℝ) (π / 2)) (max 0 (π / 2)),
        HasDerivAt φ (φ' θ) θ := fun θ _ ↦ (Real.hasDerivAt_sin θ).const_mul u0
    have hφ_nn : ∀ θ ∈ Ioo (min (0 : ℝ) (π / 2)) (max 0 (π / 2)), 0 ≤ φ' θ := fun θ hθ ↦ by
      rw [min_eq_left Real.pi_div_two_pos.le, max_eq_right Real.pi_div_two_pos.le] at hθ
      exact mul_nonneg hu0_gt0.le
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩)
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g)
      hφ_cont hφ_deriv hφ_nn
    simp only [φ, mul_zero, Real.sin_zero, Real.sin_pi_div_two, mul_one] at hsub
    rw [← hsub, TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_uIoo fun θ hθ ↦ ?_
    rw [uIoo_of_le Real.pi_div_two_pos.le] at hθ
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hrad_k := hone_sub_sin (k ^ 2) hk_lt θ
    have hu0_sub : rsjUZeroSq A B - (u0 * Real.sin θ) ^ 2 = (u0 * Real.cos θ) ^ 2 := by
      rw [mul_pow, ← hu0_sq]
      calc u0 ^ 2 - u0 ^ 2 * Real.sin θ ^ 2 = u0 ^ 2 * Real.cos θ ^ 2 := by
            linear_combination u0 ^ 2 * (Real.sin_sq_add_cos_sq θ).symm
        _ = (u0 * Real.cos θ) ^ 2 := by ring
    have hui_sub : rsjUInfSq A B - (u0 * Real.sin θ) ^ 2 =
        ui ^ 2 * (1 - k ^ 2 * Real.sin θ ^ 2) := by
      rw [mul_pow, hu0_sq, hk_sq, hui_sq]; field_simp [hui_pos.ne']
    dsimp only [g, φ', Function.comp_apply, smul_eq_mul]
    rw [hu0_sub, hui_sub, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg ui),
      Real.sqrt_sq (mul_nonneg hu0_gt0.le hcos_pos.le), Real.sqrt_sq hui_gt0.le,
      ← Real.inv_sqrt_eq_rpow (1 - k ^ 2 * Real.sin θ ^ 2)]
    have hs_pos : 0 < Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := Real.sqrt_pos.mpr hrad_k
    field_simp [hu0_gt0.ne', hui_gt0.ne', hcos_pos.ne', hs_pos.ne']
  have hα : rsjHolomorphicPeriodAlpha A B =
      4 * rsjCurveConst A B / ui * TauCeti.Real.legendreK k := by
    let g : ℝ → ℝ := fun u ↦
      rsjCurveConst A B / Real.sqrt ((rsjUZeroSq A B - u ^ 2) * (rsjUInfSq A B - u ^ 2))
    have hg_even : ∀ u, g (-u) = g u := fun u ↦ by dsimp [g]; rw [neg_sq]
    have hneg : ∫ u in (-u0)..0, g u = ∫ u in (0 : ℝ)..u0, g u := by
      have hc := intervalIntegral.integral_comp_neg g (a := -u0) (b := 0)
      rw [neg_neg, neg_zero] at hc
      calc ∫ u in (-u0)..0, g u = ∫ u in (-u0)..0, g (-u) :=
            intervalIntegral.integral_congr fun u _ ↦ (hg_even u).symm
        _ = ∫ u in (0 : ℝ)..u0, g u := hc
    have h_int_pos : IntervalIntegrable g volume 0 u0 := by
      let φ : ℝ → ℝ := fun θ ↦ u0 * Real.sin θ
      let φ' : ℝ → ℝ := fun θ ↦ u0 * Real.cos θ
      have hφ_cont : ContinuousOn φ [[(0 : ℝ), π / 2]] := by fun_prop
      have hφ_deriv : ∀ θ ∈ Ioo (min (0 : ℝ) (π / 2)) (max 0 (π / 2)),
          HasDerivAt φ (φ' θ) θ := fun θ _ ↦ (Real.hasDerivAt_sin θ).const_mul u0
      have hφ_nn : ∀ θ ∈ Ioo (min (0 : ℝ) (π / 2)) (max 0 (π / 2)), 0 ≤ φ' θ := fun θ hθ ↦ by
        rw [min_eq_left Real.pi_div_two_pos.le, max_eq_right Real.pi_div_two_pos.le] at hθ
        exact mul_nonneg hu0_gt0.le
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩)
      have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (g := g)
        hφ_cont hφ_deriv hφ_nn
      simp only [φ, mul_zero, Real.sin_zero, Real.sin_pi_div_two, mul_one] at hiff
      rw [← hiff]
      refine ((TauCeti.Real.intervalIntegrable_legendreF_integrand hk_lt 0 (π / 2)).const_mul
        (rsjCurveConst A B / ui)).congr_uIoo fun θ hθ ↦ ?_
      rw [uIoo_of_le Real.pi_div_two_pos.le] at hθ
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hrad_k := hone_sub_sin (k ^ 2) hk_lt θ
      have hu0_sub : rsjUZeroSq A B - (u0 * Real.sin θ) ^ 2 = (u0 * Real.cos θ) ^ 2 := by
        rw [mul_pow, ← hu0_sq]
        calc u0 ^ 2 - u0 ^ 2 * Real.sin θ ^ 2 = u0 ^ 2 * Real.cos θ ^ 2 := by
              linear_combination u0 ^ 2 * (Real.sin_sq_add_cos_sq θ).symm
          _ = (u0 * Real.cos θ) ^ 2 := by ring
      have hui_sub : rsjUInfSq A B - (u0 * Real.sin θ) ^ 2 =
          ui ^ 2 * (1 - k ^ 2 * Real.sin θ ^ 2) := by
        rw [mul_pow, hu0_sq, hk_sq, hui_sq]; field_simp [hui_pos.ne']
      dsimp only [g, φ', Function.comp_apply, smul_eq_mul]
      rw [hu0_sub, hui_sub, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg ui),
        Real.sqrt_sq (mul_nonneg hu0_gt0.le hcos_pos.le), Real.sqrt_sq hui_gt0.le,
        ← Real.inv_sqrt_eq_rpow (1 - k ^ 2 * Real.sin θ ^ 2)]
      have hs_pos : 0 < Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := Real.sqrt_pos.mpr hrad_k
      field_simp [hu0_gt0.ne', hui_gt0.ne', hcos_pos.ne', hs_pos.ne']
    have h_int_neg : IntervalIntegrable g volume (-u0) 0 :=
      (IntervalIntegrable.iff_comp_neg (a := -u0) (b := (0 : ℝ)) (f := g)).mpr
        (by simpa [neg_zero, neg_neg] using h_int_pos.symm.congr fun u _ ↦ (hg_even u).symm)
    rw [rsjHolomorphicPeriodAlpha_def]
    simp_rw [rsjHolomorphicFormReal_def]
    change 2 * ∫ u in (-u0)..u0, g u = _
    rw [← intervalIntegral.integral_add_adjacent_intervals h_int_neg h_int_pos, hneg, hα_half]
    ring
  have hβ_real :
      (∫ u in u0..ui,
        rsjCurveConst A B / Real.sqrt ((u ^ 2 - rsjUZeroSq A B) * (rsjUInfSq A B - u ^ 2))) =
        rsjCurveConst A B / ui * TauCeti.Real.legendreK k' := by
    let φ : ℝ → ℝ := fun θ ↦ ui * Real.sqrt (1 - k' ^ 2 * Real.sin θ ^ 2)
    let φ' : ℝ → ℝ := fun θ ↦
      -(ui * k' ^ 2 * Real.sin θ * Real.cos θ / Real.sqrt (1 - k' ^ 2 * Real.sin θ ^ 2))
    let g : ℝ → ℝ := fun u ↦
      rsjCurveConst A B / Real.sqrt ((u ^ 2 - rsjUZeroSq A B) * (rsjUInfSq A B - u ^ 2))
    have hk'_pos : ∀ θ : ℝ, 0 < 1 - k' ^ 2 * Real.sin θ ^ 2 := hone_sub_sin (k' ^ 2) hk'_lt
    have hφ_cont : ContinuousOn φ [[(0 : ℝ), π / 2]] := by
      refine (continuous_const.mul (Continuous.sqrt (by fun_prop))).continuousOn
    have hφ_deriv : ∀ θ ∈ Ioo (min (0 : ℝ) (π / 2)) (max 0 (π / 2)),
        HasDerivAt φ (φ' θ) θ := fun θ _ ↦ by
      have hd : HasDerivAt (fun x ↦ 1 - k' ^ 2 * Real.sin x ^ 2)
          (-(2 * k' ^ 2 * Real.sin θ * Real.cos θ)) θ := by
        simpa using ((((Real.hasDerivAt_sin θ).pow 2).const_mul (k' ^ 2)).const_sub 1).congr_deriv
          (by ring)
      refine ((hd.sqrt (hk'_pos θ).ne').const_mul ui).congr_deriv ?_
      dsimp [φ']; ring
    have hφ_np : ∀ θ ∈ Ioo (min (0 : ℝ) (π / 2)) (max 0 (π / 2)), φ' θ ≤ 0 := fun θ hθ ↦ by
      rw [min_eq_left Real.pi_div_two_pos.le, max_eq_right Real.pi_div_two_pos.le] at hθ
      have hsin_nn : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos])
      have hcos_nn : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
      dsimp [φ']
      exact neg_nonpos.mpr (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hui_gt0.le (sq_nonneg _))
        hsin_nn) hcos_nn) (Real.sqrt_pos.mpr (hk'_pos θ)).le)
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g := g)
      hφ_cont hφ_deriv hφ_np
    have hφ0 : φ 0 = ui := by simp [φ]
    have hφpi : φ (π / 2) = u0 := by
      have heq : 1 - k' ^ 2 = rsjUZeroSq A B / rsjUInfSq A B := by rw [hk'_sq]; ring
      dsimp [φ]
      rw [Real.sin_pi_div_two, one_pow, mul_one, heq,
        ← Real.sqrt_mul hui_pos.le, mul_div_cancel₀ _ hui_pos.ne']
    rw [hφ0, hφpi, intervalIntegral.integral_symm u0 ui] at hsub
    have hneg_eq : ∫ u in u0..ui, g u = -∫ θ in (0 : ℝ)..π / 2, φ' θ • g (φ θ) := by
      have hsub_smul : ∫ θ in (0 : ℝ)..π / 2, φ' θ • g (φ θ) = -∫ u in u0..ui, g u := by
        rw [← hsub]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        dsimp [Function.comp_apply]; exact mul_comm _ _
      linarith
    rw [hneg_eq, ← intervalIntegral.integral_neg, TauCeti.Real.legendreK_def,
      TauCeti.Real.legendreF_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_uIoo fun θ hθ ↦ ?_
    rw [uIoo_of_le Real.pi_div_two_pos.le] at hθ
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hrad := hk'_pos θ
    have hφ_sq : φ θ ^ 2 = ui ^ 2 * (1 - k' ^ 2 * Real.sin θ ^ 2) := by
      dsimp [φ]; rw [mul_pow, Real.sq_sqrt hrad.le]
    have hu0_sub : φ θ ^ 2 - rsjUZeroSq A B = (ui * k' * Real.cos θ) ^ 2 := by
      rw [hφ_sq, hk'_sq, hui_sq]
      calc rsjUInfSq A B * (1 - (1 - rsjUZeroSq A B / rsjUInfSq A B) * Real.sin θ ^ 2) -
            rsjUZeroSq A B
          = (rsjUInfSq A B - rsjUZeroSq A B) * (1 - Real.sin θ ^ 2) := by
              field_simp [hui_pos.ne']; ring
        _ = rsjUInfSq A B * (1 - rsjUZeroSq A B / rsjUInfSq A B) * Real.cos θ ^ 2 := by
              rw [← Real.cos_sq']; field_simp [hui_pos.ne']
        _ = (ui * k' * Real.cos θ) ^ 2 := by
              rw [mul_pow, mul_pow, hui_sq, hk'_sq]
    have hui_sub : rsjUInfSq A B - φ θ ^ 2 = (ui * k' * Real.sin θ) ^ 2 := by
      rw [hφ_sq, ← hui_sq, mul_pow, mul_pow, hk'_sq]
      field_simp [hui_pos.ne']
      ring
    have hk'_gt0 : 0 < k' := Real.sqrt_pos.mpr (by linarith)
    dsimp only [g, φ', Function.comp_apply, smul_eq_mul]
    rw [neg_mul, neg_neg, hu0_sub, hui_sub, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg (mul_nonneg hui_gt0.le hk'_gt0.le) hcos_pos.le),
      Real.sqrt_sq (mul_nonneg (mul_nonneg hui_gt0.le hk'_gt0.le) hsin_pos.le),
      ← Real.inv_sqrt_eq_rpow (1 - k' ^ 2 * Real.sin θ ^ 2)]
    have hs_pos : 0 < Real.sqrt (1 - k' ^ 2 * Real.sin θ ^ 2) := Real.sqrt_pos.mpr hrad
    field_simp [hui_gt0.ne', hk'_gt0.ne', hsin_pos.ne', hcos_pos.ne', hs_pos.ne']
  have hβ : rsjHolomorphicPeriodBeta A B =
      Complex.I * ((2 * rsjCurveConst A B / ui * TauCeti.Real.legendreK k' : ℝ) : ℂ) := by
    rw [rsjHolomorphicPeriodBeta_def]
    dsimp only
    rw [hβ_real]
    congr 2; ring
  have hmod : rsjTorusModulus A B =
      Complex.I * ((TauCeti.Real.legendreK k' / (2 * TauCeti.Real.legendreK k) : ℝ) : ℂ) := by
    rw [rsjTorusModulus_def]
    dsimp only
    rw [hα, hβ]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hui_gt0.ne',
      Complex.ofReal_ne_zero.mpr hC0_pos.ne', Complex.ofReal_ne_zero.mpr hK_pos.ne']
    ring
  exact ⟨hα, hβ, hmod⟩

/-! ### 2. Complex residues of `Ω` at `u = ±i` and biholomorphism (`main.tex:804–814`) -/

/-- Polynomial numerator under the square root of the action 1-form `Ω` in the Weierstrass
variable `u` (`main.tex:802`):
`P(u) = (1 + u²)² - (B (1 + u²) + A (1 - u²))²`.
Note `4 P(u) / (1 + u²)² = 4 (1 - (B + A cos τ)²) = 16 f₋ f₊`. -/
def rsjActionPoly (A B : ℝ) (u : ℂ) : ℂ :=
  (1 + u ^ 2) ^ 2 - ((B : ℂ) * (1 + u ^ 2) + (A : ℂ) * (1 - u ^ 2)) ^ 2

/-- Unfolding definition of `rsjActionPoly`. -/
theorem rsjActionPoly_def :
    rsjActionPoly = fun (A B : ℝ) (u : ℂ) ↦
      (1 + u ^ 2) ^ 2 - ((B : ℂ) * (1 + u ^ 2) + (A : ℂ) * (1 - u ^ 2)) ^ 2 := by
  unfold rsjActionPoly; rfl

@[simp] theorem rsjActionPoly_apply (A B : ℝ) (u : ℂ) :
    rsjActionPoly A B u =
      (1 + u ^ 2) ^ 2 - ((B : ℂ) * (1 + u ^ 2) + (A : ℂ) * (1 - u ^ 2)) ^ 2 := by
  unfold rsjActionPoly; rfl

/-- Evaluation and derivative of `rsjActionPoly` at `u = ±i`:
`P(±i) = -4 A²` and `P'(±i) = ∓ 8 i A (B - A)`. -/
theorem rsjActionPoly_values_at_I (A B : ℝ) :
    rsjActionPoly A B I = -4 * (A : ℂ) ^ 2 ∧
      rsjActionPoly A B (-I) = -4 * (A : ℂ) ^ 2 ∧
      HasDerivAt (rsjActionPoly A B) (-8 * I * (A : ℂ) * ((B : ℂ) - (A : ℂ))) I ∧
      HasDerivAt (rsjActionPoly A B) (8 * I * (A : ℂ) * ((B : ℂ) - (A : ℂ))) (-I) := by
  have hderiv : ∀ u : ℂ, HasDerivAt (rsjActionPoly A B)
      (4 * u * (1 + u ^ 2) -
        2 * ((B : ℂ) * (1 + u ^ 2) + (A : ℂ) * (1 - u ^ 2)) *
          (2 * ((B : ℂ) - (A : ℂ)) * u)) u := by
    intro u
    have hpoly : rsjActionPoly A B =
        fun z : ℂ ↦ (1 - ((B : ℂ) + (A : ℂ)) ^ 2) +
          (2 - 2 * ((B : ℂ) + (A : ℂ)) * ((B : ℂ) - (A : ℂ))) * z ^ 2 +
          (1 - ((B : ℂ) - (A : ℂ)) ^ 2) * z ^ 4 := by
      ext z; simp only [rsjActionPoly_apply]; ring
    rw [hpoly]
    have h1 := ((hasDerivAt_pow 2 u).const_mul
      (2 - 2 * ((B : ℂ) + (A : ℂ)) * ((B : ℂ) - (A : ℂ)))).const_add
      (1 - ((B : ℂ) + (A : ℂ)) ^ 2)
    have h2 := (hasDerivAt_pow 4 u).const_mul (1 - ((B : ℂ) - (A : ℂ)) ^ 2)
    exact (h1.add h2).congr_deriv (by norm_num; ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [rsjActionPoly, I_sq]; ring
  · simp [rsjActionPoly, I_sq]; ring
  · convert hderiv I using 1
    simp [I_sq]; ring
  · convert hderiv (-I) using 1
    simp [I_sq]; ring

/-- Factorization `P(u) = (1 - (A - B)²) (u² - u₀²) (u² - u_∞²)` when `A - B ± 1 ≠ 0`. -/
theorem rsjActionPoly_factored (A B : ℝ) (u : ℂ) (hd0 : A - B + 1 ≠ 0) (hd1 : A - B - 1 ≠ 0) :
    rsjActionPoly A B u =
      ((1 - (A - B) ^ 2 : ℝ) : ℂ) *
        (u ^ 2 - (rsjUZeroSq A B : ℂ)) * (u ^ 2 - (rsjUInfSq A B : ℂ)) := by
  simp only [rsjActionPoly_apply, rsjUZeroSq_apply, rsjUInfSq_apply]
  have hc0 : ((A - B + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0
  have hc1 : ((A - B - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd1
  have hc0' : (A : ℂ) - (B : ℂ) + 1 ≠ 0 := by simpa using hc0
  have hc1' : (A : ℂ) - (B : ℂ) - 1 ≠ 0 := by simpa using hc1
  push_cast
  field_simp [hc0', hc1']
  ring

/-- **Residue of the action 1-form at `u = +i`** (`eq:res-at-i`, `main.tex:806`):
for any holomorphic branch `N` near `i` satisfying `N(u)² = 4 P(u)` on a neighborhood of `i` and
`N(i) = 4 i A` (with `A ≠ 0`), the coefficient of `(u - i)⁻¹` in `N(u) / (1 + u²)²` is
`deriv (fun u ↦ N u / (u + i)²) i = B`. -/
theorem rsjActionForm_residue_at_I {A B : ℝ} (hA : A ≠ 0) {N : ℂ → ℂ}
    (hNd : DifferentiableAt ℂ N I)
    (hNsq : ∀ᶠ u in 𝓝 I, N u ^ 2 = 4 * rsjActionPoly A B u)
    (hNI : N I = 4 * I * (A : ℂ)) :
    deriv (fun u : ℂ ↦ N u / (u + I) ^ 2) I = (B : ℂ) := by
  have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  have hP := (rsjActionPoly_values_at_I A B).2.2.1
  have hsq_deriv : HasDerivAt (fun u : ℂ ↦ N u ^ 2) (2 * N I * deriv N I) I := by
    have h := hNd.hasDerivAt.pow 2
    convert h using 1; ring
  have hrhs_deriv : HasDerivAt (fun u : ℂ ↦ 4 * rsjActionPoly A B u)
      (-32 * I * (A : ℂ) * ((B : ℂ) - (A : ℂ))) I := by
    convert hP.const_mul 4 using 1; ring
  have heq_deriv : 2 * N I * deriv N I = -32 * I * (A : ℂ) * ((B : ℂ) - (A : ℂ)) :=
    (hsq_deriv.congr_of_eventuallyEq (Filter.Eventually.mono hNsq fun _ h ↦ h.symm)).unique
      hrhs_deriv
  have hN' : deriv N I = -4 * ((B : ℂ) - (A : ℂ)) := by
    rw [hNI] at heq_deriv
    have h8I : (8 * I * (A : ℂ)) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hAc
    apply mul_left_cancel₀ h8I
    linear_combination heq_deriv
  have hden : HasDerivAt (fun u : ℂ ↦ (u + I) ^ 2) (4 * I) I :=
    (((hasDerivAt_id I).add (hasDerivAt_const I I)).pow 2).congr_deriv (by
      simp; ring)
  have hq : HasDerivAt (fun u : ℂ ↦ N u / (u + I) ^ 2)
      ((deriv N I * (I + I) ^ 2 - N I * (4 * I)) / ((I + I) ^ 2) ^ 2) I :=
    hNd.hasDerivAt.div hden (by simp [show I + I = 2 * I by ring, I_ne_zero])
  rw [hq.deriv, hN', hNI]
  have hI2 : (I + I) ^ 2 = -4 := by
    rw [show I + I = 2 * I by ring, mul_pow, I_sq]; ring
  rw [hI2]
  have hI_sq : I * I = -1 := by rw [← pow_two, I_sq]
  calc (-4 * ((B : ℂ) - (A : ℂ)) * (-4) - 4 * I * (A : ℂ) * (4 * I)) / (-4) ^ 2
      = (16 * ((B : ℂ) - (A : ℂ)) - 16 * (A : ℂ) * (I * I)) / 16 := by ring
    _ = (16 * (B : ℂ) - 16 * (A : ℂ) + 16 * (A : ℂ)) / 16 := by rw [hI_sq]; ring
    _ = (B : ℂ) := by ring

/-- **Residue of the action 1-form at `u = -i`** (`eq:res-at-i`, `main.tex:806`):
for any holomorphic branch `N` near `-i` satisfying `N(u)² = 4 P(u)` on a neighborhood of `-i`
and `N(-i) = 4 i A` (even continuation of the sheet across the real axis, with `A ≠ 0`), the
coefficient of `(u + i)⁻¹` in `N(u) / (1 + u²)²` is
`deriv (fun u ↦ N u / (u - i)²) (-i) = -B`. -/
theorem rsjActionForm_residue_at_neg_I {A B : ℝ} (hA : A ≠ 0) {N : ℂ → ℂ}
    (hNd : DifferentiableAt ℂ N (-I))
    (hNsq : ∀ᶠ u in 𝓝 (-I), N u ^ 2 = 4 * rsjActionPoly A B u)
    (hNnegI : N (-I) = 4 * I * (A : ℂ)) :
    deriv (fun u : ℂ ↦ N u / (u - I) ^ 2) (-I) = -(B : ℂ) := by
  have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  have hP := (rsjActionPoly_values_at_I A B).2.2.2
  have hsq_deriv : HasDerivAt (fun u : ℂ ↦ N u ^ 2) (2 * N (-I) * deriv N (-I)) (-I) := by
    have h := hNd.hasDerivAt.pow 2
    convert h using 1; ring
  have hrhs_deriv : HasDerivAt (fun u : ℂ ↦ 4 * rsjActionPoly A B u)
      (32 * I * (A : ℂ) * ((B : ℂ) - (A : ℂ))) (-I) := by
    convert hP.const_mul 4 using 1; ring
  have heq_deriv : 2 * N (-I) * deriv N (-I) = 32 * I * (A : ℂ) * ((B : ℂ) - (A : ℂ)) :=
    (hsq_deriv.congr_of_eventuallyEq (Filter.Eventually.mono hNsq fun _ h ↦ h.symm)).unique
      hrhs_deriv
  have hN' : deriv N (-I) = 4 * ((B : ℂ) - (A : ℂ)) := by
    rw [hNnegI] at heq_deriv
    have h8I : (8 * I * (A : ℂ)) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hAc
    apply mul_left_cancel₀ h8I
    linear_combination heq_deriv
  have hden : HasDerivAt (fun u : ℂ ↦ (u - I) ^ 2) (-4 * I) (-I) :=
    (((hasDerivAt_id (-I)).sub (hasDerivAt_const (-I) I)).pow 2).congr_deriv (by
      simp; ring)
  have hq : HasDerivAt (fun u : ℂ ↦ N u / (u - I) ^ 2)
      ((deriv N (-I) * (-I - I) ^ 2 - N (-I) * (-4 * I)) / ((-I - I) ^ 2) ^ 2) (-I) :=
    hNd.hasDerivAt.div hden (by simp [show -I - I = -2 * I by ring, I_ne_zero])
  rw [hq.deriv, hN', hNnegI]
  have hI2 : (-I - I) ^ 2 = -4 := by
    rw [show -I - I = (-2 : ℂ) * I by ring, mul_pow, I_sq]; ring
  rw [hI2]
  have hI_sq : I * I = -1 := by rw [← pow_two, I_sq]
  calc (4 * ((B : ℂ) - (A : ℂ)) * (-4) - 4 * I * (A : ℂ) * (-4 * I)) / (-4) ^ 2
      = (-16 * ((B : ℂ) - (A : ℂ)) + 16 * (A : ℂ) * (I * I)) / 16 := by ring
    _ = (-16 * (B : ℂ) + 16 * (A : ℂ) - 16 * (A : ℂ)) / 16 := by rw [hI_sq]; ring
    _ = -(B : ℂ) := by ring

/-- Explicit analytic branch construction near `u₀ ∈ {I, -I}` for `A ≠ 0`, and Cauchy's integral
evaluation giving `∮_{|u - I| = r} (N(u) / (1 + u²)²) du = 2 π i B` (and `-2 π i B` at `-I`)
for all sufficiently small `r > 0` (`main.tex:806`). -/
theorem rsjActionForm_circleIntegral_at_poles {A B : ℝ} (hA : A ≠ 0) :
    ∃ r₀ > (0 : ℝ), ∃ Np Nm : ℂ → ℂ,
      DifferentiableOn ℂ Np (ball I r₀) ∧
      DifferentiableOn ℂ Nm (ball (-I) r₀) ∧
      (∀ u ∈ ball I r₀, Np u ^ 2 = 4 * rsjActionPoly A B u) ∧
      (∀ u ∈ ball (-I) r₀, Nm u ^ 2 = 4 * rsjActionPoly A B u) ∧
      (∀ r : ℝ, 0 < r → r < r₀ →
        (∮ u in C(I, r), Np u / (1 + u ^ 2) ^ 2) = 2 * ↑π * I * (B : ℂ)) ∧
      (∀ r : ℝ, 0 < r → r < r₀ →
        (∮ u in C(-I, r), Nm u / (1 + u ^ 2) ^ 2) = -(2 * ↑π * I * (B : ℂ))) := by
  let c₀ : ℂ := -16 * (A : ℂ) ^ 2
  have hc0 : c₀ ≠ 0 := by
    simp only [c₀, ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, false_or,
      sq_eq_zero_iff, Complex.ofReal_eq_zero, hA, not_false_eq_true]
  have hcont_P : Continuous (fun u : ℂ ↦ 4 * rsjActionPoly A B u / c₀) := by
    unfold rsjActionPoly
    fun_prop
  have hval_I : 4 * rsjActionPoly A B I / c₀ = 1 := by
    rw [(rsjActionPoly_values_at_I A B).1]
    dsimp [c₀]
    field_simp [Complex.ofReal_ne_zero.mpr hA]
    norm_num
  have hval_negI : 4 * rsjActionPoly A B (-I) / c₀ = 1 := by
    rw [(rsjActionPoly_values_at_I A B).2.1]
    dsimp [c₀]
    field_simp [Complex.ofReal_ne_zero.mpr hA]
    norm_num
  have hnhds_I : ∀ᶠ u in 𝓝 I, 4 * rsjActionPoly A B u / c₀ ∈ Complex.slitPlane := by
    have h1 : (1 : ℂ) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
    rw [← hval_I] at h1
    exact hcont_P.continuousAt.tendsto (Complex.isOpen_slitPlane.mem_nhds h1)
  have hnhds_negI : ∀ᶠ u in 𝓝 (-I), 4 * rsjActionPoly A B u / c₀ ∈ Complex.slitPlane := by
    have h1 : (1 : ℂ) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
    rw [← hval_negI] at h1
    exact hcont_P.continuousAt.tendsto (Complex.isOpen_slitPlane.mem_nhds h1)
  rcases Metric.mem_nhds_iff.mp hnhds_I with ⟨r₁, hr1, hsub1⟩
  rcases Metric.mem_nhds_iff.mp hnhds_negI with ⟨r₂, hr2, hsub2⟩
  refine ⟨min (min r₁ r₂) 1, lt_min (lt_min hr1 hr2) one_pos,
    fun u ↦ (4 * I * (A : ℂ)) * (4 * rsjActionPoly A B u / c₀) ^ (1 / 2 : ℂ),
    fun u ↦ (4 * I * (A : ℂ)) * (4 * rsjActionPoly A B u / c₀) ^ (1 / 2 : ℂ),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hu1 : u ∈ ball I r₁ := mem_ball.mpr ((mem_ball.mp hu).trans_le
      ((min_le_left _ _).trans (min_le_left _ _)))
    have hdiff_ratio : DifferentiableAt ℂ (fun z : ℂ ↦ 4 * rsjActionPoly A B z / c₀) u := by
      unfold rsjActionPoly; fun_prop
    exact (DifferentiableAt.cpow hdiff_ratio (differentiableAt_const _) (hsub1 hu1)).const_mul
      (4 * I * (A : ℂ)) |>.differentiableWithinAt
  · intro u hu
    have hu2 : u ∈ ball (-I) r₂ := mem_ball.mpr ((mem_ball.mp hu).trans_le
      ((min_le_left _ _).trans (min_le_right _ _)))
    have hdiff_ratio : DifferentiableAt ℂ (fun z : ℂ ↦ 4 * rsjActionPoly A B z / c₀) u := by
      unfold rsjActionPoly; fun_prop
    exact (DifferentiableAt.cpow hdiff_ratio (differentiableAt_const _) (hsub2 hu2)).const_mul
      (4 * I * (A : ℂ)) |>.differentiableWithinAt
  · intro u hu
    have hu1 : u ∈ ball I r₁ := mem_ball.mpr ((mem_ball.mp hu).trans_le
      ((min_le_left _ _).trans (min_le_left _ _)))
    have hne : 4 * rsjActionPoly A B u / c₀ ≠ 0 := Complex.slitPlane_ne_zero (hsub1 hu1)
    rw [mul_pow, ← Complex.cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 2 : ℂ) = 1 by norm_num,
      Complex.cpow_one]
    have hc4 : (4 * I * (A : ℂ)) ^ 2 = c₀ := by
      dsimp [c₀]; rw [mul_pow, mul_pow, I_sq]; ring
    rw [hc4, mul_div_cancel₀ _ hc0]
  · intro u hu
    have hu2 : u ∈ ball (-I) r₂ := mem_ball.mpr ((mem_ball.mp hu).trans_le
      ((min_le_left _ _).trans (min_le_right _ _)))
    have hne : 4 * rsjActionPoly A B u / c₀ ≠ 0 := Complex.slitPlane_ne_zero (hsub2 hu2)
    rw [mul_pow, ← Complex.cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 2 : ℂ) = 1 by norm_num,
      Complex.cpow_one]
    have hc4 : (4 * I * (A : ℂ)) ^ 2 = c₀ := by
      dsimp [c₀]; rw [mul_pow, mul_pow, I_sq]; ring
    rw [hc4, mul_div_cancel₀ _ hc0]
  · intro r hr0 hr
    set N : ℂ → ℂ := fun u ↦ (4 * I * (A : ℂ)) * (4 * rsjActionPoly A B u / c₀) ^ (1 / 2 : ℂ)
    set g : ℂ → ℂ := fun u ↦ N u / (u + I) ^ 2
    have hsub_ball : closedBall I r ⊆ ball I (min (min r₁ r₂) 1) := by
      intro z hz; exact mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hr)
    have hdiff_N : DifferentiableOn ℂ N (ball I (min (min r₁ r₂) 1)) := by
      intro u hu
      have hu1 : u ∈ ball I r₁ := mem_ball.mpr ((mem_ball.mp hu).trans_le
        ((min_le_left _ _).trans (min_le_left _ _)))
      have hdiff_ratio : DifferentiableAt ℂ (fun z : ℂ ↦ 4 * rsjActionPoly A B z / c₀) u := by
        unfold rsjActionPoly; fun_prop
      exact (DifferentiableAt.cpow hdiff_ratio (differentiableAt_const _) (hsub1 hu1)).const_mul
        (4 * I * (A : ℂ)) |>.differentiableWithinAt
    have hne_add : ∀ u ∈ closedBall I r, u + I ≠ 0 := by
      intro u hu h0
      have hu_eq : u = -I := eq_neg_of_add_eq_zero_left h0
      have hdist : dist u I < 1 := (mem_closedBall.mp hu).trans_lt (hr.trans_le (min_le_right _ _))
      rw [hu_eq, dist_eq_norm, show -I - I = (-2 : ℂ) * I by ring, norm_mul,
        _root_.norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one] at hdist
      linarith
    have hg_diff : DifferentiableOn ℂ g (closedBall I r) := by
      intro u hu
      have hNu_at : DifferentiableAt ℂ N u :=
        hdiff_N.differentiableAt (isOpen_ball.mem_nhds (hsub_ball hu))
      have hden_at : DifferentiableAt ℂ (fun z : ℂ ↦ (z + I) ^ 2) u := by fun_prop
      exact (hNu_at.div hden_at (by simp [hne_add u hu])).differentiableWithinAt
    have hci_int : CircleIntegrable g I r :=
      (hg_diff.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr0.le
    have hI_not_sph : I ∉ sphere I |r| := by
      rw [mem_sphere_iff_norm, sub_self, norm_zero]
      exact ne_of_lt (abs_pos.mpr hr0.ne')
    have hderiv_ci := Complex.hasDerivAt_circleIntegral_sub_inv_smul hci_int hI_not_sph
    have hcint_eq : ∀ w ∈ ball I r, (∮ z in C(I, r), (z - w)⁻¹ • g z) = (2 * π * I : ℂ) * g w := by
      intro w hw
      simpa only [smul_eq_mul] using hg_diff.circleIntegral_sub_inv_smul hw
    have hev_eq : (fun w ↦ ∮ z in C(I, r), (z - w)⁻¹ • g z) =ᶠ[𝓝 I]
        fun w ↦ (2 * π * I : ℂ) * g w :=
      Filter.eventually_of_mem (ball_mem_nhds I hr0) hcint_eq
    have hg_diff_I : DifferentiableAt ℂ g I := by
      have hNI_ball : I ∈ ball I (min (min r₁ r₂) 1) :=
        mem_ball_self (lt_min (lt_min hr1 hr2) one_pos)
      have hNu_at := hdiff_N.differentiableAt (isOpen_ball.mem_nhds hNI_ball)
      exact hNu_at.div (by fun_prop) (by simp [show I + I = 2 * I by ring, I_ne_zero])
    have hres_g : deriv g I = (B : ℂ) := by
      refine rsjActionForm_residue_at_I hA ?_ ?_ ?_
      · exact hdiff_N.differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_self (lt_min (lt_min hr1 hr2) one_pos)))
      · filter_upwards [ball_mem_nhds I (lt_min (lt_min hr1 hr2) one_pos)] with u hu
        have hu1 : u ∈ ball I r₁ := mem_ball.mpr ((mem_ball.mp hu).trans_le
          ((min_le_left _ _).trans (min_le_left _ _)))
        have hne : 4 * rsjActionPoly A B u / c₀ ≠ 0 := Complex.slitPlane_ne_zero (hsub1 hu1)
        dsimp [N]
        rw [mul_pow, ← Complex.cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 2 : ℂ) = 1 by norm_num,
          Complex.cpow_one]
        have hc4 : (4 * I * (A : ℂ)) ^ 2 = c₀ := by
          dsimp [c₀]; rw [mul_pow, mul_pow, I_sq]; ring
        rw [hc4, mul_div_cancel₀ _ hc0]
      · dsimp [N]; rw [hval_I, Complex.one_cpow, mul_one]
    have hderiv_rhs : HasDerivAt (fun w ↦ (2 * π * I : ℂ) * g w)
        ((2 * π * I : ℂ) * (B : ℂ)) I := by
      simpa only [hres_g] using hg_diff_I.hasDerivAt.const_mul (2 * π * I : ℂ)
    have hci_fin := (hderiv_ci.congr_of_eventuallyEq hev_eq.symm).unique hderiv_rhs
    convert hci_fin using 1
    refine circleIntegral.integral_congr hr0.le fun u hu ↦ ?_
    have h1u2 : (1 + u ^ 2) ^ 2 = (u - I) ^ 2 * (u + I) ^ 2 := by
      rw [show (1 + u ^ 2) = (u - I) * (u + I) by rw [mul_comm]; ring_nf; rw [I_sq]; ring]
      ring
    dsimp only [g]
    rw [h1u2, smul_eq_mul, show (u - I) ^ (-2 : ℤ) = ((u - I) ^ 2)⁻¹ by norm_num [zpow_neg],
      div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  · intro r hr0 hr
    set N : ℂ → ℂ := fun u ↦ (4 * I * (A : ℂ)) * (4 * rsjActionPoly A B u / c₀) ^ (1 / 2 : ℂ)
    set g : ℂ → ℂ := fun u ↦ N u / (u - I) ^ 2
    have hsub_ball : closedBall (-I) r ⊆ ball (-I) (min (min r₁ r₂) 1) := by
      intro z hz; exact mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hr)
    have hdiff_N : DifferentiableOn ℂ N (ball (-I) (min (min r₁ r₂) 1)) := by
      intro u hu
      have hu2 : u ∈ ball (-I) r₂ := mem_ball.mpr ((mem_ball.mp hu).trans_le
        ((min_le_left _ _).trans (min_le_right _ _)))
      have hdiff_ratio : DifferentiableAt ℂ (fun z : ℂ ↦ 4 * rsjActionPoly A B z / c₀) u := by
        unfold rsjActionPoly; fun_prop
      exact (DifferentiableAt.cpow hdiff_ratio (differentiableAt_const _) (hsub2 hu2)).const_mul
        (4 * I * (A : ℂ)) |>.differentiableWithinAt
    have hne_sub : ∀ u ∈ closedBall (-I) r, u - I ≠ 0 := by
      intro u hu h0
      have hu_eq : u = I := eq_of_sub_eq_zero h0
      have hdist : dist u (-I) < 1 :=
        (mem_closedBall.mp hu).trans_lt (hr.trans_le (min_le_right _ _))
      rw [hu_eq, dist_eq_norm, show I - (-I) = (2 : ℂ) * I by ring, norm_mul,
        Complex.norm_ofNat, Complex.norm_I, mul_one] at hdist
      linarith
    have hg_diff : DifferentiableOn ℂ g (closedBall (-I) r) := by
      intro u hu
      have hNu_at : DifferentiableAt ℂ N u :=
        hdiff_N.differentiableAt (isOpen_ball.mem_nhds (hsub_ball hu))
      have hden_at : DifferentiableAt ℂ (fun z : ℂ ↦ (z - I) ^ 2) u := by fun_prop
      exact (hNu_at.div hden_at (by simp [hne_sub u hu])).differentiableWithinAt
    have hci_int : CircleIntegrable g (-I) r :=
      (hg_diff.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr0.le
    have hnegI_not_sph : (-I) ∉ sphere (-I) |r| := by
      rw [mem_sphere_iff_norm, sub_self, norm_zero]
      exact ne_of_lt (abs_pos.mpr hr0.ne')
    have hderiv_ci := Complex.hasDerivAt_circleIntegral_sub_inv_smul hci_int hnegI_not_sph
    have hcint_eq : ∀ w ∈ ball (-I) r,
        (∮ z in C(-I, r), (z - w)⁻¹ • g z) = (2 * π * I : ℂ) * g w := by
      intro w hw
      simpa only [smul_eq_mul] using hg_diff.circleIntegral_sub_inv_smul hw
    have hev_eq : (fun w ↦ ∮ z in C(-I, r), (z - w)⁻¹ • g z) =ᶠ[𝓝 (-I)]
        fun w ↦ (2 * π * I : ℂ) * g w :=
      Filter.eventually_of_mem (ball_mem_nhds (-I) hr0) hcint_eq
    have hg_diff_negI : DifferentiableAt ℂ g (-I) := by
      have hNI_ball : (-I) ∈ ball (-I) (min (min r₁ r₂) 1) :=
        mem_ball_self (lt_min (lt_min hr1 hr2) one_pos)
      have hNu_at := hdiff_N.differentiableAt (isOpen_ball.mem_nhds hNI_ball)
      exact hNu_at.div (by fun_prop) (by simp [show -I - I = -2 * I by ring, I_ne_zero])
    have hres_g : deriv g (-I) = -(B : ℂ) := by
      refine rsjActionForm_residue_at_neg_I hA ?_ ?_ ?_
      · exact hdiff_N.differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_self (lt_min (lt_min hr1 hr2) one_pos)))
      · filter_upwards [ball_mem_nhds (-I) (lt_min (lt_min hr1 hr2) one_pos)] with u hu
        have hu2 : u ∈ ball (-I) r₂ := mem_ball.mpr ((mem_ball.mp hu).trans_le
          ((min_le_left _ _).trans (min_le_right _ _)))
        have hne : 4 * rsjActionPoly A B u / c₀ ≠ 0 := Complex.slitPlane_ne_zero (hsub2 hu2)
        dsimp [N]
        rw [mul_pow, ← Complex.cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 2 : ℂ) = 1 by norm_num,
          Complex.cpow_one]
        have hc4 : (4 * I * (A : ℂ)) ^ 2 = c₀ := by
          dsimp [c₀]; rw [mul_pow, mul_pow, I_sq]; ring
        rw [hc4, mul_div_cancel₀ _ hc0]
      · dsimp [N]; rw [hval_negI, Complex.one_cpow, mul_one]
    have hderiv_rhs : HasDerivAt (fun w ↦ (2 * π * I : ℂ) * g w)
        (-(2 * π * I * (B : ℂ))) (-I) := by
      have h := hg_diff_negI.hasDerivAt.const_mul (2 * π * I : ℂ)
      rw [hres_g] at h
      convert h using 1; ring
    have hci_fin := (hderiv_ci.congr_of_eventuallyEq hev_eq.symm).unique hderiv_rhs
    convert hci_fin using 1
    refine circleIntegral.integral_congr hr0.le fun u hu ↦ ?_
    have h1u2 : (1 + u ^ 2) ^ 2 = (u + I) ^ 2 * (u - I) ^ 2 := by
      rw [show (1 + u ^ 2) = (u + I) * (u - I) by ring_nf; rw [I_sq]; ring]
      ring
    dsimp only [g]
    rw [h1u2, smul_eq_mul,
      show (u - (-I)) ^ (-2 : ℤ) = ((u + I) ^ 2)⁻¹ by norm_num [sub_neg_eq_add, zpow_neg],
      div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring

/-- **Biholomorphic / algebraic equivalence between the critical curve and the QM momentum curve**
(`eq:QM-elliptic-curve`, `main.tex:811–813`):
Writing `f₊(u) = ((1 + A + B) + (1 + B - A) u²) / (2 (1 + u²))` and
`f₋(u) = ((1 - A - B) + (1 + A - B) u²) / (2 (1 + u²))` away from `1 + u² = 0`, the birational
map `(u, Φ) ↦ (u, p₀)` with `p₀ = i f₊(u) Φ` (inverse `Φ = -i p₀ / f₊(u)` when `f₊(u) ≠ 0`)
exchanges `Φ² = f₋(u) / f₊(u)` and `p₀² = -f₋(u) f₊(u)`. -/
theorem rsjBiholomorphism_momentum (A B : ℝ) {u Φ p₀ : ℂ}
    (hu : 1 + u ^ 2 ≠ 0)
    (hfplus_ne : ((1 + (A : ℂ) + (B : ℂ)) + (1 + (B : ℂ) - (A : ℂ)) * u ^ 2) ≠ 0) :
    let fp : ℂ := ((1 + (A : ℂ) + (B : ℂ)) + (1 + (B : ℂ) - (A : ℂ)) * u ^ 2) / (2 * (1 + u ^ 2))
    let fm : ℂ := ((1 - (A : ℂ) - (B : ℂ)) + (1 + (A : ℂ) - (B : ℂ)) * u ^ 2) / (2 * (1 + u ^ 2))
    (p₀ = I * fp * Φ ∧ Φ ^ 2 = fm / fp) ↔ (Φ = -I * p₀ / fp ∧ p₀ ^ 2 = -fm * fp) := by
  intro fp fm
  have hfp_ne : fp ≠ 0 := div_ne_zero hfplus_ne (mul_ne_zero (by norm_num) hu)
  constructor
  · rintro ⟨rfl, hΦ⟩
    refine ⟨?_, ?_⟩
    · field_simp [hfp_ne]
      rw [I_sq]
      ring
    · rw [mul_pow, mul_pow, I_sq, hΦ]
      field_simp [hfp_ne]
  · rintro ⟨rfl, hp₀⟩
    refine ⟨?_, ?_⟩
    · field_simp [hfp_ne]
      rw [I_sq]
      ring
    · rw [div_pow, mul_pow, neg_sq, I_sq, hp₀]
      field_simp [hfp_ne]

end Papers.arxiv_2608_00579

end
