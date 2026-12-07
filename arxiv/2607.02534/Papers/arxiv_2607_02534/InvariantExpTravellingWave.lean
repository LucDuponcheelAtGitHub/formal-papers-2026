module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjit Singh, Radhika, "Exact self similar
   solutions for nonlinear coupled heat elastic wave systems with temperature dependent material
   properties", arXiv:2607.02534, https://arxiv.org/abs/2607.02534v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_02534.SimilarityReductions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Exponential `∂_t + ε ∂_w` Travelling-Wave Solutions

This module formalizes the exponential travelling-wave solutions in Section 5 of Manjit Singh and
Radhika (`arXiv:2607.02534` (`v1`)):

1. **Thermal first integrals (Eq. (100)–(104))**: `expTwPhiA`, `expTwFA`
   (`ν ≠ 1`) and `expTwPhiB`, `expTwFB` (`ν = 1`), proving exact satisfaction of the first reduced
   thermal ODE (`expTwFA_solves_first`, `expTwFB_solves_first`) and regularity simplification
   `A₁ = 0`.
2. **General-`r` displacement quadrature (Eq. (106))**: `expTwGQuad`, proving
   `hasDerivAt_expTwGQuad`, `expTwGQuad_solves_second`, and complete ODE and PDE reconstruction
   theorems for arbitrary `r : ℝ` (`expTwFA_GQuad_solvesThermoelastic`,
   `expTwFB_GQuad_solvesThermoelastic`).
3. **Closed-form displacement (Eq. (107))**: `expTwGA` via `Real.artanh` (`ν ≠ 1`, `A₁ = 0`,
   `r = 0`), proving `expTwGA_solves_redOdeTwExp` and `expTwGA_solvesThermoelastic`.
4. **Cylindrical quadrature (Eq. (108))**: `expTwGBWith` (explicit lower limit `z₀ > 0`) and
   `expTwGB` (`z₀ = 0`), proving `expTwGBWith_solvesThermoelastic`, Lebesgue integrability and PDE
   validity of `expTwGB` when `q A₁ / K₀ < 0` (`expTwGB_solvesThermoelastic`), and an explicit
   interior zero obstruction on `(0, z)` when `0 < q A₁ / K₀` (`expTwPhiB_has_zero_of_pos_coeff`).

## Main declarations

* `Papers.arxiv_2607_02534.expTwLambda`, `expTwPhiA`, `expTwFA`, `expTwPhiB`, `expTwFB`,
  `expTwFA_solves_first`, `expTwFB_solves_first`.
* `Papers.arxiv_2607_02534.expTwGQuad`, `hasDerivAt_expTwGQuad`, `expTwGQuad_solves_second`,
  `expTwFA_GQuad_solvesThermoelastic`, `expTwFB_GQuad_solvesThermoelastic`.
* `Papers.arxiv_2607_02534.expTwGA`, `hasDerivAt_expTwGA`, `expTwGA_solves_redOdeTwExp`,
  `expTwGA_solvesThermoelastic`.
* `Papers.arxiv_2607_02534.expTwGBIntegrand`, `expTwGBWith`, `expTwGB`,
  `expTwGBWith_solvesThermoelastic`, `expTwGB_solvesThermoelastic`,
  `expTwPhiB_has_zero_of_pos_coeff`.

## Source correspondence

* `main.tex` (`arXiv:2607.02534` (`v1`), Section 5):
  - Eq. (100)–(101), Eq. (104): `expTwPhiA`, `expTwFA`, `expTwPhiB`,
    `expTwFB`, `expTwFA_solves_first`, `expTwFB_solves_first`.
  - Eq. (106): `expTwGQuad`, `hasDerivAt_expTwGQuad`, `expTwGQuad_solves_second`,
    `expTwFA_GQuad_solvesThermoelastic`, `expTwFB_GQuad_solvesThermoelastic`.
  - Eq. (107): `expTwGA`, `expTwGA_solves_redOdeTwExp`, `expTwGA_solvesThermoelastic`.
  - Eq. (108): `expTwGBWith`, `expTwGB`, `expTwGBWith_solvesThermoelastic`,
    `expTwGB_solvesThermoelastic`.

## Formalization Notes

* In Eq. (100)–(107), `ν ≠ -1` (and for `G_A`, positivity `0 < A₂, 0 < λ,
  λ z² < A₂`) is required.
* In Eq. (108), when `q A₁ / K₀ > 0` and `Ψ(z) > 0`, `Ψ` necessarily vanishes on `(0, z)`
  (`expTwPhiB_has_zero_of_pos_coeff`), so the integral requires a positive basepoint `z₀`
  (`expTwGBWith`) unless `q A₁ / K₀ < 0` (`expTwGB_solvesThermoelastic`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_02534

open Filter MeasureTheory Set Topology

/-! ### 1. Thermal First Integrals and Regularity Condition -/
section ExpTravellingWave

/-- Characteristic decay parameter `λ = q γ ε / (2 K₀ (ν + 1))` for exponential travelling-wave
solutions. -/
@[expose] def expTwLambda (K₀ ν γ q ε : ℝ) : ℝ := q * γ * ε / (2 * K₀ * (ν + 1))

@[simp] theorem expTwLambda_apply (K₀ ν γ q ε : ℝ) :
    expTwLambda K₀ ν γ q ε = q * γ * ε / (2 * K₀ * (ν + 1)) := rfl

/-- Auxiliary flux variable `Φ_A(z)` for `ν ≠ 1` (Eq. (104)). -/
def expTwPhiA (K₀ ν γ q ε A₁ A₂ z : ℝ) : ℝ :=
  A₂ - expTwLambda K₀ ν γ q ε * z ^ 2 + q * A₁ / (K₀ * (1 - ν)) * z ^ (1 - ν)

/-- Thermal profile `F_A(z) = (1 / q) ln Φ_A(z)` for `ν ≠ 1` (Eq. (104)). -/
def expTwFA (K₀ ν γ q ε A₁ A₂ z : ℝ) : ℝ :=
  Real.log (expTwPhiA K₀ ν γ q ε A₁ A₂ z) / q

/-- Auxiliary cylindrical flux variable `Φ_B(z)` for `ν = 1` (Eq. (104)). -/
def expTwPhiB (K₀ γ q ε A₁ A₂ z : ℝ) : ℝ :=
  A₂ - q * γ * ε / (4 * K₀) * z ^ 2 + q * A₁ / K₀ * Real.log z

/-- Cylindrical thermal profile `F_B(z) = (1 / q) ln Φ_B(z)` for `ν = 1`
(Eq. (104)). -/
def expTwFB (K₀ γ q ε A₁ A₂ z : ℝ) : ℝ :=
  Real.log (expTwPhiB K₀ γ q ε A₁ A₂ z) / q

theorem expTwPhiA_at_A1_zero (K₀ ν γ q ε A₂ z : ℝ) :
    expTwPhiA K₀ ν γ q ε 0 A₂ z = A₂ - expTwLambda K₀ ν γ q ε * z ^ 2 := by
  simp [expTwPhiA]

theorem expTwPhiB_at_A1_zero (K₀ γ q ε A₂ z : ℝ) :
    expTwPhiB K₀ γ q ε 0 A₂ z = A₂ - q * γ * ε / (4 * K₀) * z ^ 2 := by
  simp [expTwPhiB]

/-- Substituting `A₁ = 0` first gives `Φ_A|_{A₁=0}(z) = A₂ - λ(ν) z²`, which agrees with
`Φ_B|_{A₁=0}(z)` when `ν = 1` is substituted into `λ` (`K₀ ≠ 0`). -/
theorem expTwPhiA_at_A1_zero_eq_PhiB {K₀ γ q ε A₂ z : ℝ} (hK₀ : K₀ ≠ 0) :
    A₂ - expTwLambda K₀ 1 γ q ε * z ^ 2 = expTwPhiB K₀ γ q ε 0 A₂ z := by
  rw [expTwPhiB_at_A1_zero, expTwLambda]
  field_simp [hK₀]
  ring

/-- As `ν → 1` (`ν ≠ 1`), `expTwPhiA` at `A₁ = 0` converges to `expTwPhiB` at `A₁ = 0`
(`K₀ ≠ 0`). -/
theorem expTwPhiA_at_A1_zero_tendsto_PhiB (K₀ γ q ε A₂ z : ℝ) (hK₀ : K₀ ≠ 0) :
    Tendsto (fun ν ↦ expTwPhiA K₀ ν γ q ε 0 A₂ z) (𝓝[≠] 1)
      (𝓝 (expTwPhiB K₀ γ q ε 0 A₂ z)) := by
  have hcont : ContinuousAt (fun ν : ℝ ↦ A₂ - expTwLambda K₀ ν γ q ε * z ^ 2) 1 := by
    have hden : (2 * K₀ * ((1 : ℝ) + 1)) ≠ 0 := by
      intro h; apply hK₀; linarith
    refine continuousAt_const.sub (ContinuousAt.mul ?_ continuousAt_const)
    exact continuousAt_const.div (continuousAt_const.mul (continuousAt_id.add continuousAt_const))
      hden
  have heq : (fun ν ↦ expTwPhiA K₀ ν γ q ε 0 A₂ z) =
      fun ν ↦ A₂ - expTwLambda K₀ ν γ q ε * z ^ 2 := by
    ext ν; exact expTwPhiA_at_A1_zero K₀ ν γ q ε A₂ z
  rw [heq, ← expTwPhiA_at_A1_zero_eq_PhiB (γ := γ) (q := q) (ε := ε) (A₂ := A₂) (z := z) hK₀]
  exact hcont.continuousWithinAt

theorem hasDerivAt_expTwPhiA {K₀ ν γ q ε A₁ A₂ z : ℝ} (hK₀ : K₀ ≠ 0) (hν : ν ≠ 1)
    (hν1 : ν + 1 ≠ 0) (hz : 0 < z) :
    HasDerivAt (expTwPhiA K₀ ν γ q ε A₁ A₂)
      ((q / K₀) * (-(γ * ε / (ν + 1)) * z + A₁ * z ^ (-ν))) z := by
  have h1 : HasDerivAt (fun y : ℝ ↦ A₂ - expTwLambda K₀ ν γ q ε * y ^ 2)
      (-2 * expTwLambda K₀ ν γ q ε * z) z := by
    have hp := (hasDerivAt_pow 2 z).const_mul (expTwLambda K₀ ν γ q ε)
    refine (hasDerivAt_const z A₂ |>.sub hp).congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  have h2 : HasDerivAt (fun y : ℝ ↦ q * A₁ / (K₀ * (1 - ν)) * y ^ (1 - ν))
      (q * A₁ / (K₀ * (1 - ν)) * ((1 - ν) * z ^ (-ν))) z := by
    have hp := Real.hasDerivAt_rpow_const (p := 1 - ν) (Or.inl hz.ne')
    refine (hp.const_mul _).congr_deriv ?_
    rw [show 1 - ν - 1 = -ν by ring]
  refine (h1.add h2).congr_deriv ?_
  have h1ν : 1 - ν ≠ 0 := sub_ne_zero.mpr hν.symm
  simp only [expTwLambda]
  field_simp [hK₀, h1ν, hν1]

theorem continuousAt_expTwPhiA {K₀ ν γ q ε A₁ A₂ z : ℝ} (hz : 0 < z) :
    ContinuousAt (expTwPhiA K₀ ν γ q ε A₁ A₂) z := by
  have hpow : ContinuousAt (fun y : ℝ ↦ y ^ (1 - ν)) z :=
    Real.continuousAt_rpow_const z (1 - ν) (Or.inl hz.ne')
  exact (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))).add
    (continuousAt_const.mul hpow)

theorem hasDerivAt_expTwFA {K₀ ν γ q ε A₁ A₂ z : ℝ} (hK₀ : K₀ ≠ 0) (hν : ν ≠ 1) (hν1 : ν + 1 ≠ 0)
    (hq : q ≠ 0) (hz : 0 < z) (hΦ : 0 < expTwPhiA K₀ ν γ q ε A₁ A₂ z) :
    HasDerivAt (expTwFA K₀ ν γ q ε A₁ A₂)
      ((-(γ * ε / (ν + 1)) * z + A₁ * z ^ (-ν)) / (K₀ * expTwPhiA K₀ ν γ q ε A₁ A₂ z)) z := by
  have hd := ((hasDerivAt_expTwPhiA hK₀ hν hν1 hz).log hΦ.ne').div_const q
  refine hd.congr_deriv ?_
  field_simp [hK₀, hq, hΦ.ne']

theorem hasDerivAt_expTwPhiB {K₀ γ q ε A₁ A₂ z : ℝ} (hK₀ : K₀ ≠ 0) (hz : 0 < z) :
    HasDerivAt (expTwPhiB K₀ γ q ε A₁ A₂)
      ((q / K₀) * (-(γ * ε / 2) * z + A₁ * z⁻¹)) z := by
  have h1 : HasDerivAt (fun y : ℝ ↦ A₂ - q * γ * ε / (4 * K₀) * y ^ 2)
      (-(q * γ * ε / (2 * K₀)) * z) z := by
    have hp := (hasDerivAt_pow 2 z).const_mul (q * γ * ε / (4 * K₀))
    refine ((hasDerivAt_const z A₂).sub hp).congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  have h2 : HasDerivAt (fun y : ℝ ↦ q * A₁ / K₀ * Real.log y) (q * A₁ / K₀ * z⁻¹) z :=
    (Real.hasDerivAt_log hz.ne').const_mul _
  refine (h1.add h2).congr_deriv ?_
  field_simp [hK₀, hz.ne']

theorem continuousAt_expTwPhiB {K₀ γ q ε A₁ A₂ z : ℝ} (hz : 0 < z) :
    ContinuousAt (expTwPhiB K₀ γ q ε A₁ A₂) z :=
  (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))).add
    (continuousAt_const.mul (Real.continuousAt_log hz.ne'))

theorem hasDerivAt_expTwFB {K₀ γ q ε A₁ A₂ z : ℝ} (hK₀ : K₀ ≠ 0) (hq : q ≠ 0) (hz : 0 < z)
    (hΦ : 0 < expTwPhiB K₀ γ q ε A₁ A₂ z) :
    HasDerivAt (expTwFB K₀ γ q ε A₁ A₂)
      ((-(γ * ε / 2) * z + A₁ * z⁻¹) / (K₀ * expTwPhiB K₀ γ q ε A₁ A₂ z)) z := by
  have hd := ((hasDerivAt_expTwPhiB hK₀ hz).log hΦ.ne').div_const q
  refine hd.congr_deriv ?_
  field_simp [hK₀, hq, hΦ.ne']

/-- First reduced thermal equation satisfied identically by `expTwFA` for `ν ≠ 1`, `ν + 1 ≠ 0`,
`K₀ ≠ 0`, `q ≠ 0`, `0 < z`, and `0 < expTwPhiA`. -/
theorem expTwFA_solves_first {K₀ ν γ q ε A₁ A₂ z : ℝ} (hK₀ : K₀ ≠ 0) (hν : ν ≠ 1)
    (hν1 : ν + 1 ≠ 0) (hq : q ≠ 0) (hz : 0 < z) (hΦ : 0 < expTwPhiA K₀ ν γ q ε A₁ A₂ z) :
    (z ^ ν)⁻¹ *
        deriv (fun z' ↦ K₀ * Real.exp (q * expTwFA K₀ ν γ q ε A₁ A₂ z') * z' ^ ν *
          deriv (expTwFA K₀ ν γ q ε A₁ A₂) z') z + γ * ε = 0 := by
  have hev_pos : ∀ᶠ z' in nhds z, 0 < z' ∧ 0 < expTwPhiA K₀ ν γ q ε A₁ A₂ z' :=
    Filter.eventually_and.mpr ⟨eventually_gt_nhds hz,
      (continuousAt_expTwPhiA hz).eventually (Ioi_mem_nhds hΦ)⟩
  have hev : (fun z' ↦ K₀ * Real.exp (q * expTwFA K₀ ν γ q ε A₁ A₂ z') * z' ^ ν *
        deriv (expTwFA K₀ ν γ q ε A₁ A₂) z') =ᶠ[nhds z]
      fun z' ↦ -(γ * ε / (ν + 1)) * z' ^ (ν + 1) + A₁ := by
    filter_upwards [hev_pos] with z' ⟨hz', hΦ'⟩
    have hexp : Real.exp (q * expTwFA K₀ ν γ q ε A₁ A₂ z') =
        expTwPhiA K₀ ν γ q ε A₁ A₂ z' := by
      rw [expTwFA, mul_div_cancel₀ _ hq, Real.exp_log hΦ']
    rw [hexp, (hasDerivAt_expTwFA hK₀ hν hν1 hq hz' hΦ').deriv]
    have hpow_neg : z' ^ ν * z' ^ (-ν) = 1 := by
      rw [← Real.rpow_add hz', add_neg_cancel, Real.rpow_zero]
    have hpow_succ : z' ^ ν * z' = z' ^ (ν + 1) := by
      rw [Real.rpow_add hz', Real.rpow_one]
    calc K₀ * expTwPhiA K₀ ν γ q ε A₁ A₂ z' * z' ^ ν *
          ((-(γ * ε / (ν + 1)) * z' + A₁ * z' ^ (-ν)) /
            (K₀ * expTwPhiA K₀ ν γ q ε A₁ A₂ z'))
        = -(γ * ε / (ν + 1)) * (z' ^ ν * z') + A₁ * (z' ^ ν * z' ^ (-ν)) := by
          field_simp [hK₀, hΦ'.ne']
      _ = -(γ * ε / (ν + 1)) * z' ^ (ν + 1) + A₁ := by rw [hpow_succ, hpow_neg, mul_one]
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun z' : ℝ ↦ -(γ * ε / (ν + 1)) * z' ^ (ν + 1) + A₁)
      (-(γ * ε) * z ^ ν) z := by
    have hp := (Real.hasDerivAt_rpow_const (p := ν + 1) (Or.inl hz.ne')).const_mul
      (-(γ * ε / (ν + 1)))
    refine (hp.add_const A₁).congr_deriv ?_
    rw [add_sub_cancel_right]
    field_simp [hν1]
  rw [hd.deriv]
  have hzn : z ^ ν ≠ 0 := (Real.rpow_pos_of_pos hz ν).ne'
  field_simp [hzn]; ring

/-- First reduced thermal equation satisfied identically by `expTwFB` for `ν = 1`, `K₀ ≠ 0`,
`q ≠ 0`, `0 < z`, and `0 < expTwPhiB`. -/
theorem expTwFB_solves_first {K₀ γ q ε A₁ A₂ z : ℝ} (hK₀ : K₀ ≠ 0) (hq : q ≠ 0) (hz : 0 < z)
    (hΦ : 0 < expTwPhiB K₀ γ q ε A₁ A₂ z) :
    (z ^ (1 : ℝ))⁻¹ *
        deriv (fun z' ↦ K₀ * Real.exp (q * expTwFB K₀ γ q ε A₁ A₂ z') * z' ^ (1 : ℝ) *
          deriv (expTwFB K₀ γ q ε A₁ A₂) z') z + γ * ε = 0 := by
  have hev_pos : ∀ᶠ z' in nhds z, 0 < z' ∧ 0 < expTwPhiB K₀ γ q ε A₁ A₂ z' :=
    Filter.eventually_and.mpr ⟨eventually_gt_nhds hz,
      (continuousAt_expTwPhiB hz).eventually (Ioi_mem_nhds hΦ)⟩
  have hev : (fun z' ↦ K₀ * Real.exp (q * expTwFB K₀ γ q ε A₁ A₂ z') * z' ^ (1 : ℝ) *
        deriv (expTwFB K₀ γ q ε A₁ A₂) z') =ᶠ[nhds z]
      fun z' ↦ -(γ * ε / 2) * z' ^ 2 + A₁ := by
    filter_upwards [hev_pos] with z' ⟨hz', hΦ'⟩
    have hexp : Real.exp (q * expTwFB K₀ γ q ε A₁ A₂ z') = expTwPhiB K₀ γ q ε A₁ A₂ z' := by
      rw [expTwFB, mul_div_cancel₀ _ hq, Real.exp_log hΦ']
    rw [hexp, (hasDerivAt_expTwFB hK₀ hq hz' hΦ').deriv, Real.rpow_one]
    field_simp [hK₀, hΦ'.ne', hz'.ne']
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun z' : ℝ ↦ -(γ * ε / 2) * z' ^ 2 + A₁) (-(γ * ε) * z) z := by
    have hp := (hasDerivAt_pow 2 z).const_mul (-(γ * ε / 2))
    refine (hp.add_const A₁).congr_deriv ?_; simp only [Nat.cast_ofNat]; ring
  rw [hd.deriv, Real.rpow_one]
  field_simp [hz.ne']; ring

end ExpTravellingWave

/-! ### 2. General-`r` Displacement Quadrature (Eq. (106)) -/
section GeneralRQuadrature

/-- General-`r` elastic displacement quadrature Eq. (106):
`G(z) = (∫ ζ in z₀..z, (B₁ - β * F(ζ)) * exp(-r * F(ζ)) dζ) / E₀ + B₂`. -/
@[expose] def expTwGQuad (E₀ r β B₁ B₂ : ℝ) (F : ℝ → ℝ) (z₀ z : ℝ) : ℝ :=
  (∫ ζ in z₀..z, (B₁ - β * F ζ) * Real.exp (-r * F ζ)) / E₀ + B₂

@[simp] theorem expTwGQuad_apply (E₀ r β B₁ B₂ : ℝ) (F : ℝ → ℝ) (z₀ z : ℝ) :
    expTwGQuad E₀ r β B₁ B₂ F z₀ z =
      (∫ ζ in z₀..z, (B₁ - β * F ζ) * Real.exp (-r * F ζ)) / E₀ + B₂ := rfl

private lemma uIcc_subset_ball_of_mem {z δ z' : ℝ} (hδ : 0 < δ) (hz' : z' ∈ Metric.ball z δ) :
    Set.uIcc z z' ⊆ Metric.ball z δ := by
  intro ζ hζ
  rw [Metric.mem_ball, Real.dist_eq] at hz' ⊢
  rcases le_total z z' with hle | hge
  · rw [Set.uIcc_of_le hle] at hζ
    rw [abs_lt] at hz' ⊢
    exact ⟨by linarith [hζ.1], by linarith [hζ.2, hz'.2]⟩
  · rw [Set.uIcc_of_ge hge] at hζ
    rw [abs_lt] at hz' ⊢
    exact ⟨by linarith [hζ.1, hz'.1], by linarith [hζ.2]⟩

private lemma continuousAt_expTwGQuadIntegrand {r β B₁ z : ℝ} {F : ℝ → ℝ}
    (hF : ContinuousAt F z) :
    ContinuousAt (fun ζ ↦ (B₁ - β * F ζ) * Real.exp (-r * F ζ)) z :=
  (continuousAt_const.sub (continuousAt_const.mul hF)).mul
    (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hF))

private lemma continuousOn_expTwGQuadIntegrand {r β B₁ : ℝ} {F : ℝ → ℝ} {s : Set ℝ}
    (hF : ContinuousOn F s) :
    ContinuousOn (fun ζ ↦ (B₁ - β * F ζ) * Real.exp (-r * F ζ)) s :=
  (continuousOn_const.sub (continuousOn_const.mul hF)).mul
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hF))

private lemma hasDerivAt_expTwGQuad_of_integrable {E₀ r β B₁ B₂ z₀ z : ℝ} {F : ℝ → ℝ}
    (hint : IntervalIntegrable (fun ζ ↦ (B₁ - β * F ζ) * Real.exp (-r * F ζ)) volume z₀ z)
    (hF_nhds : ∀ᶠ z' in 𝓝 z, ContinuousAt F z') :
    HasDerivAt (expTwGQuad E₀ r β B₁ B₂ F z₀)
      (((B₁ - β * F z) * Real.exp (-r * F z)) / E₀) z := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hF_nhds
  have hg_ball : ∀ x ∈ Metric.ball z δ,
      ContinuousAt (fun ζ ↦ (B₁ - β * F ζ) * Real.exp (-r * F ζ)) x :=
    fun x hx ↦ continuousAt_expTwGQuadIntegrand (hδ_sub hx)
  have hg_cont : ContinuousAt (fun ζ ↦ (B₁ - β * F ζ) * Real.exp (-r * F ζ)) z :=
    hg_ball z (Metric.mem_ball_self hδ_pos)
  have hg_meas : StronglyMeasurableAtFilter
      (fun ζ ↦ (B₁ - β * F ζ) * Real.exp (-r * F ζ)) (𝓝 z) :=
    ContinuousAt.stronglyMeasurableAtFilter Metric.isOpen_ball hg_ball z
      (Metric.mem_ball_self hδ_pos)
  have hint_deriv : HasDerivAt
      (fun y ↦ ∫ ζ in z₀..y, (B₁ - β * F ζ) * Real.exp (-r * F ζ))
      ((B₁ - β * F z) * Real.exp (-r * F z)) z :=
    intervalIntegral.integral_hasDerivAt_right hint hg_meas hg_cont
  exact (hint_deriv.div_const E₀).add_const B₂

/-- Exact derivative of the general-`r` displacement quadrature `expTwGQuad` when `F` is
continuous on `Set.uIcc z₀ z` and continuous on a neighborhood of `z`. -/
theorem hasDerivAt_expTwGQuad {E₀ r β B₁ B₂ z₀ z : ℝ} {F : ℝ → ℝ}
    (hF_uIcc : ContinuousOn F (Set.uIcc z₀ z))
    (hF_nhds : ∀ᶠ z' in 𝓝 z, ContinuousAt F z') :
    HasDerivAt (expTwGQuad E₀ r β B₁ B₂ F z₀)
      (((B₁ - β * F z) * Real.exp (-r * F z)) / E₀) z :=
  hasDerivAt_expTwGQuad_of_integrable
    (continuousOn_expTwGQuadIntegrand hF_uIcc).intervalIntegrable hF_nhds

private lemma eventually_deriv_expTwGQuad {E₀ r β B₁ B₂ z₀ z : ℝ} {F : ℝ → ℝ}
    (hF_uIcc : ContinuousOn F (Set.uIcc z₀ z))
    (hF_nhds : ∀ᶠ z' in 𝓝 z, ContinuousAt F z') :
    deriv (expTwGQuad E₀ r β B₁ B₂ F z₀) =ᶠ[𝓝 z]
      fun z' ↦ ((B₁ - β * F z') * Real.exp (-r * F z')) / E₀ := by
  have hint0 : IntervalIntegrable
      (fun ζ ↦ (B₁ - β * F ζ) * Real.exp (-r * F ζ)) volume z₀ z :=
    (continuousOn_expTwGQuadIntegrand hF_uIcc).intervalIntegrable
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hF_nhds
  filter_upwards [Metric.ball_mem_nhds z hδ_pos] with z' hz'
  have hsub_ball := uIcc_subset_ball_of_mem hδ_pos hz'
  have hcont_zz' : ContinuousOn F (Set.uIcc z z') :=
    fun ζ hζ ↦ (hδ_sub (hsub_ball hζ)).continuousWithinAt
  have hint_zz' : IntervalIntegrable
      (fun ζ ↦ (B₁ - β * F ζ) * Real.exp (-r * F ζ)) volume z z' :=
    (continuousOn_expTwGQuadIntegrand hcont_zz').intervalIntegrable
  have hnhds' : ∀ᶠ y in 𝓝 z', ContinuousAt F y :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz') hδ_sub
  exact (hasDerivAt_expTwGQuad_of_integrable (hint0.trans hint_zz') hnhds').deriv

/-- When `E₀ ≠ 0`, `F` is continuous on `Set.uIcc z₀ z`, continuous near `z`, and differentiable
at `z`, `expTwGQuad E₀ r β B₁ B₂ F z₀` satisfies the second reduced elastic equation
`(E₀ exp(r F) G')' + β F' = 0` of `RedOdeTwExp`. -/
theorem expTwGQuad_solves_second {E₀ r β B₁ B₂ z₀ z : ℝ} {F : ℝ → ℝ}
    (hE₀ : E₀ ≠ 0) (hF_uIcc : ContinuousOn F (Set.uIcc z₀ z))
    (hF_nhds : ∀ᶠ z' in 𝓝 z, ContinuousAt F z') (hF_diff : DifferentiableAt ℝ F z) :
    deriv (fun z' ↦ E₀ * Real.exp (r * F z') *
      deriv (expTwGQuad E₀ r β B₁ B₂ F z₀) z') z + β * deriv F z = 0 := by
  have hev : (fun z' ↦ E₀ * Real.exp (r * F z') *
        deriv (expTwGQuad E₀ r β B₁ B₂ F z₀) z') =ᶠ[𝓝 z]
      fun z' ↦ B₁ - β * F z' := by
    filter_upwards [eventually_deriv_expTwGQuad hF_uIcc hF_nhds] with z' hz'
    rw [hz']
    have hexp_cancel : Real.exp (r * F z') * Real.exp (-r * F z') = 1 := by
      rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    calc E₀ * Real.exp (r * F z') * (((B₁ - β * F z') * Real.exp (-r * F z')) / E₀)
        = (B₁ - β * F z') * (Real.exp (r * F z') * Real.exp (-r * F z')) * (E₀ / E₀) := by ring
      _ = B₁ - β * F z' := by rw [hexp_cancel, div_self hE₀]; ring
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun z' ↦ B₁ - β * F z') (-β * deriv F z) z := by
    refine ((hasDerivAt_const z B₁).sub (hF_diff.hasDerivAt.const_mul β)).congr_deriv ?_; ring
  rw [hd.deriv]; ring

private lemma differentiableAt_deriv_expTwGQuad {E₀ r β B₁ B₂ z₀ z : ℝ} {F : ℝ → ℝ}
    (hF_uIcc : ContinuousOn F (Set.uIcc z₀ z))
    (hF_nhds : ∀ᶠ z' in 𝓝 z, ContinuousAt F z') (hF_diff : DifferentiableAt ℝ F z) :
    DifferentiableAt ℝ (deriv (expTwGQuad E₀ r β B₁ B₂ F z₀)) z := by
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (eventually_deriv_expTwGQuad hF_uIcc hF_nhds)
  exact (((differentiableAt_const B₁).sub (hF_diff.const_mul β)).mul
    (Real.differentiable_exp.differentiableAt.comp z (hF_diff.const_mul (-r)))).div_const E₀

/-- For `ν ≠ 1`, `ν + 1 ≠ 0`, `K₀ ≠ 0`, `E₀ ≠ 0`, `q ≠ 0`, arbitrary `r : ℝ`, and any positive
basepoint `0 < z₀` and evaluation point `0 < z` with `0 < expTwPhiA` throughout `Set.uIcc z₀ z`,
`(expTwFA, expTwGQuad ...)` solves `RedOdeTwExp`, `SolvesThermoelasticDiv`, and
`SolvesThermoelastic` at `(z, t)`. -/
theorem expTwFA_GQuad_solvesThermoelastic
    {C₀ K₀ E₀ ν γ ρ β p q r ε A₁ A₂ B₁ B₂ z₀ z t : ℝ}
    (hν : ν ≠ 1) (hν1 : ν + 1 ≠ 0) (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0) (hq : q ≠ 0)
    (hz₀ : 0 < z₀) (hz : 0 < z)
    (hΦ_all : ∀ ζ ∈ Set.uIcc z₀ z, 0 < expTwPhiA K₀ ν γ q ε A₁ A₂ ζ) :
    let F := expTwFA K₀ ν γ q ε A₁ A₂
    let G := expTwGQuad E₀ r β B₁ B₂ F z₀
    RedOdeTwExp K₀ E₀ ν γ β q r ε F G z ∧
    SolvesThermoelasticDiv (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ r)
      ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t ∧
    SolvesThermoelastic (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ r)
      ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t := by
  intro F G
  have hΦz : 0 < expTwPhiA K₀ ν γ q ε A₁ A₂ z := hΦ_all z Set.right_mem_uIcc
  have hF_uIcc : ContinuousOn F (Set.uIcc z₀ z) := by
    intro ζ hζ
    have hζ_pos : 0 < ζ := lt_of_lt_of_le (lt_min hz₀ hz) hζ.1
    exact (((Real.continuousAt_log (hΦ_all ζ hζ).ne').comp
      (continuousAt_expTwPhiA hζ_pos)).div_const q).continuousWithinAt
  have hev_pos : ∀ᶠ z' in 𝓝 z, 0 < z' ∧ 0 < expTwPhiA K₀ ν γ q ε A₁ A₂ z' :=
    Filter.eventually_and.mpr ⟨eventually_gt_nhds hz,
      (continuousAt_expTwPhiA hz).eventually (Ioi_mem_nhds hΦz)⟩
  have hF_nhds : ∀ᶠ z' in 𝓝 z, ContinuousAt F z' :=
    hev_pos.mono fun _ ⟨hz', hΦ'⟩ ↦ (hasDerivAt_expTwFA hK₀ hν hν1 hq hz' hΦ').continuousAt
  have hF1 : DifferentiableAt ℝ F z :=
    (hasDerivAt_expTwFA hK₀ hν hν1 hq hz hΦz).differentiableAt
  have hF2 : DifferentiableAt ℝ (deriv F) z := by
    have hev_dF : deriv F =ᶠ[𝓝 z] fun z' ↦
        (-(γ * ε / (ν + 1)) * z' + A₁ * z' ^ (-ν)) / (K₀ * expTwPhiA K₀ ν γ q ε A₁ A₂ z') := by
      filter_upwards [hev_pos] with z' ⟨hz', hΦ'⟩
      exact (hasDerivAt_expTwFA hK₀ hν hν1 hq hz' hΦ').deriv
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev_dF
    exact ((differentiableAt_id.const_mul _).add
      ((Real.hasDerivAt_rpow_const (p := -ν) (Or.inl hz.ne')).differentiableAt.const_mul A₁)).div
      ((hasDerivAt_expTwPhiA hK₀ hν hν1 hz).differentiableAt.const_mul K₀)
      (mul_ne_zero hK₀ hΦz.ne')
  have hG2 : DifferentiableAt ℝ (deriv G) z :=
    differentiableAt_deriv_expTwGQuad hF_uIcc hF_nhds hF1
  have hode : RedOdeTwExp K₀ E₀ ν γ β q r ε F G z :=
    ⟨expTwFA_solves_first hK₀ hν hν1 hq hz hΦz, expTwGQuad_solves_second hE₀ hF_uIcc hF_nhds hF1⟩
  exact ⟨hode, redOdeTwExp_implies_solvesThermoelasticDiv hode,
    redOdeTwExp_implies_solvesThermoelastic hz hF1 hF2 hG2 hode⟩

/-- Cylindrical (`ν = 1`) counterpart of `expTwFA_GQuad_solvesThermoelastic` for `K₀ ≠ 0`,
`E₀ ≠ 0`, `q ≠ 0`, arbitrary `r : ℝ`, and `0 < z₀`, `0 < z` with `0 < expTwPhiB` throughout
`Set.uIcc z₀ z`. -/
theorem expTwFB_GQuad_solvesThermoelastic
    {C₀ K₀ E₀ γ ρ β p q r ε A₁ A₂ B₁ B₂ z₀ z t : ℝ}
    (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0) (hq : q ≠ 0) (hz₀ : 0 < z₀) (hz : 0 < z)
    (hΦ_all : ∀ ζ ∈ Set.uIcc z₀ z, 0 < expTwPhiB K₀ γ q ε A₁ A₂ ζ) :
    let F := expTwFB K₀ γ q ε A₁ A₂
    let G := expTwGQuad E₀ r β B₁ B₂ F z₀
    RedOdeTwExp K₀ E₀ 1 γ β q r ε F G z ∧
    SolvesThermoelasticDiv (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ r)
      1 γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t ∧
    SolvesThermoelastic (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ r)
      1 γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t := by
  intro F G
  have hΦz : 0 < expTwPhiB K₀ γ q ε A₁ A₂ z := hΦ_all z Set.right_mem_uIcc
  have hF_uIcc : ContinuousOn F (Set.uIcc z₀ z) := by
    intro ζ hζ
    have hζ_pos : 0 < ζ := lt_of_lt_of_le (lt_min hz₀ hz) hζ.1
    exact (((Real.continuousAt_log (hΦ_all ζ hζ).ne').comp
      (continuousAt_expTwPhiB hζ_pos)).div_const q).continuousWithinAt
  have hev_pos : ∀ᶠ z' in 𝓝 z, 0 < z' ∧ 0 < expTwPhiB K₀ γ q ε A₁ A₂ z' :=
    Filter.eventually_and.mpr ⟨eventually_gt_nhds hz,
      (continuousAt_expTwPhiB hz).eventually (Ioi_mem_nhds hΦz)⟩
  have hF_nhds : ∀ᶠ z' in 𝓝 z, ContinuousAt F z' :=
    hev_pos.mono fun _ ⟨hz', hΦ'⟩ ↦ (hasDerivAt_expTwFB hK₀ hq hz' hΦ').continuousAt
  have hF1 : DifferentiableAt ℝ F z :=
    (hasDerivAt_expTwFB hK₀ hq hz hΦz).differentiableAt
  have hF2 : DifferentiableAt ℝ (deriv F) z := by
    have hev_dF : deriv F =ᶠ[𝓝 z]
        fun z' ↦ (-(γ * ε / 2) * z' + A₁ * z'⁻¹) / (K₀ * expTwPhiB K₀ γ q ε A₁ A₂ z') := by
      filter_upwards [hev_pos] with z' ⟨hz', hΦ'⟩
      exact (hasDerivAt_expTwFB hK₀ hq hz' hΦ').deriv
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev_dF
    exact ((differentiableAt_id.const_mul _).add
      ((differentiableAt_inv hz.ne').const_mul A₁)).div
      ((hasDerivAt_expTwPhiB hK₀ hz).differentiableAt.const_mul K₀)
      (mul_ne_zero hK₀ hΦz.ne')
  have hG2 : DifferentiableAt ℝ (deriv G) z :=
    differentiableAt_deriv_expTwGQuad hF_uIcc hF_nhds hF1
  have hode : RedOdeTwExp K₀ E₀ 1 γ β q r ε F G z :=
    ⟨expTwFB_solves_first hK₀ hq hz hΦz, expTwGQuad_solves_second hE₀ hF_uIcc hF_nhds hF1⟩
  exact ⟨hode, redOdeTwExp_implies_solvesThermoelasticDiv hode,
    redOdeTwExp_implies_solvesThermoelastic hz hF1 hF2 hG2 hode⟩

end GeneralRQuadrature

/-! ### 3. Closed-Form Displacement `G_A` (`ν ≠ 1`, `A₁ = 0`, `r = 0`) -/
section ClosedFormGA

/-- Closed-form elastic displacement Eq. (107) for `ν ≠ 1`, `A₁ = 0`, `r = 0`:
`G_A(z) = (B₁ z - (β / q) * (z ln(A₂ - λ z²) + 2 √(A₂ / λ) artanh(√(λ / A₂) z) - 2 z)) / E₀ + B₂`.
-/
@[expose] def expTwGA (K₀ E₀ ν γ β q ε A₂ B₁ B₂ z : ℝ) : ℝ :=
  let lam := expTwLambda K₀ ν γ q ε
  (B₁ * z - (β / q) * (z * Real.log (A₂ - lam * z ^ 2) +
    2 * Real.sqrt (A₂ / lam) * Real.artanh (Real.sqrt (lam / A₂) * z) - 2 * z)) / E₀ + B₂

@[simp] theorem expTwGA_apply (K₀ E₀ ν γ β q ε A₂ B₁ B₂ z : ℝ) :
    expTwGA K₀ E₀ ν γ β q ε A₂ B₁ B₂ z =
      let lam := expTwLambda K₀ ν γ q ε
      (B₁ * z - (β / q) * (z * Real.log (A₂ - lam * z ^ 2) +
        2 * Real.sqrt (A₂ / lam) * Real.artanh (Real.sqrt (lam / A₂) * z) - 2 * z)) / E₀ + B₂ :=
  rfl

/-- Exact derivative of `expTwGA` on `0 < A₂`, `0 < λ`, `λ z² < A₂`. -/
theorem hasDerivAt_expTwGA {K₀ E₀ ν γ β q ε A₂ B₁ B₂ z : ℝ}
    (hE₀ : E₀ ≠ 0) (hq : q ≠ 0) (hA₂ : 0 < A₂) (hlam : 0 < expTwLambda K₀ ν γ q ε)
    (hz : expTwLambda K₀ ν γ q ε * z ^ 2 < A₂) :
    HasDerivAt (expTwGA K₀ E₀ ν γ β q ε A₂ B₁ B₂)
      ((B₁ - β * expTwFA K₀ ν γ q ε 0 A₂ z) / E₀) z := by
  set lam : ℝ := expTwLambda K₀ ν γ q ε
  have hA_pos : 0 < A₂ - lam * z ^ 2 := sub_pos.mpr hz
  have hlin : HasDerivAt (fun y : ℝ ↦ B₁ * y) B₁ z := by
    simpa using (hasDerivAt_id z).const_mul B₁
  have harg_log : HasDerivAt (fun y : ℝ ↦ A₂ - lam * y ^ 2) (-2 * lam * z) z := by
    have hp := (hasDerivAt_pow 2 z).const_mul lam
    refine ((hasDerivAt_const z A₂).sub hp).congr_deriv ?_; simp only [Nat.cast_ofNat]; ring
  have hlog : HasDerivAt (fun y : ℝ ↦ y * Real.log (A₂ - lam * y ^ 2))
      (Real.log (A₂ - lam * z ^ 2) - 2 * lam * z ^ 2 / (A₂ - lam * z ^ 2)) z := by
    refine ((hasDerivAt_id z).mul (harg_log.log hA_pos.ne')).congr_deriv ?_
    simp only [id_eq]; ring
  have hsqrt_sq : (Real.sqrt (lam / A₂) * z) ^ 2 < 1 := by
    rw [mul_pow, Real.sq_sqrt (div_pos hlam hA₂).le, div_mul_eq_mul_div, div_lt_one hA₂]
    exact hz
  have harg_artanh_mem : Real.sqrt (lam / A₂) * z ∈ Ioo (-1 : ℝ) 1 := by
    refine mem_Ioo.mpr (abs_lt.mp ?_)
    nlinarith [sq_abs (Real.sqrt (lam / A₂) * z), abs_nonneg (Real.sqrt (lam / A₂) * z)]
  have harg_artanh : HasDerivAt (fun y : ℝ ↦ Real.sqrt (lam / A₂) * y)
      (Real.sqrt (lam / A₂)) z := by
    simpa using (hasDerivAt_id z).const_mul (Real.sqrt (lam / A₂))
  have hartanh : HasDerivAt
      (fun y : ℝ ↦ 2 * Real.sqrt (A₂ / lam) * Real.artanh (Real.sqrt (lam / A₂) * y))
      (2 * A₂ / (A₂ - lam * z ^ 2)) z := by
    refine ((harg_artanh.artanh harg_artanh_mem).const_mul _).congr_deriv ?_
    have hmul_sqrt : Real.sqrt (A₂ / lam) * Real.sqrt (lam / A₂) = 1 := by
      rw [← Real.sqrt_mul (div_pos hA₂ hlam).le, div_mul_div_cancel₀ hlam.ne',
        div_self hA₂.ne', Real.sqrt_one]
    have hsq_id : 1 - (Real.sqrt (lam / A₂) * z) ^ 2 = (A₂ - lam * z ^ 2) / A₂ := by
      rw [mul_pow, Real.sq_sqrt (div_pos hlam hA₂).le]; field_simp [hA₂.ne']
    rw [hsq_id]
    calc 2 * Real.sqrt (A₂ / lam) * (((A₂ - lam * z ^ 2) / A₂)⁻¹ * Real.sqrt (lam / A₂))
        = 2 * (Real.sqrt (A₂ / lam) * Real.sqrt (lam / A₂)) *
            ((A₂ - lam * z ^ 2) / A₂)⁻¹ := by ring
      _ = 2 * A₂ / (A₂ - lam * z ^ 2) := by
          rw [hmul_sqrt, inv_div]; ring
  have htwo : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 z := by
    simpa using (hasDerivAt_id z).const_mul 2
  have hbracket : HasDerivAt
      (fun y : ℝ ↦ y * Real.log (A₂ - lam * y ^ 2) +
        2 * Real.sqrt (A₂ / lam) * Real.artanh (Real.sqrt (lam / A₂) * y) - 2 * y)
      ((Real.log (A₂ - lam * z ^ 2) - 2 * lam * z ^ 2 / (A₂ - lam * z ^ 2)) +
        2 * A₂ / (A₂ - lam * z ^ 2) - 2) z := (hlog.add hartanh).sub htwo
  have hbracket_val :
      (Real.log (A₂ - lam * z ^ 2) - 2 * lam * z ^ 2 / (A₂ - lam * z ^ 2)) +
          2 * A₂ / (A₂ - lam * z ^ 2) - 2 =
        Real.log (A₂ - lam * z ^ 2) := by
    have hcan : 2 * A₂ / (A₂ - lam * z ^ 2) - 2 * lam * z ^ 2 / (A₂ - lam * z ^ 2) - 2 = 0 := by
      field_simp [hA_pos.ne']; ring
    linarith
  have hfull : HasDerivAt (expTwGA K₀ E₀ ν γ β q ε A₂ B₁ B₂)
      ((B₁ - (β / q) * ((Real.log (A₂ - lam * z ^ 2) - 2 * lam * z ^ 2 / (A₂ - lam * z ^ 2)) +
        2 * A₂ / (A₂ - lam * z ^ 2) - 2)) / E₀) z :=
    ((hlin.sub (hbracket.const_mul (β / q))).div_const E₀).add_const B₂
  refine hfull.congr_deriv ?_
  rw [hbracket_val, expTwFA, expTwPhiA_at_A1_zero]
  change (B₁ - β / q * Real.log (A₂ - lam * z ^ 2)) / E₀ =
    (B₁ - β * (Real.log (A₂ - lam * z ^ 2) / q)) / E₀
  field_simp [hE₀, hq]

/-- Closed-form pair `(expTwFA, expTwGA)` satisfies `RedOdeTwExp` at `A₁ = 0`, `r = 0`. -/
theorem expTwGA_solves_redOdeTwExp {K₀ E₀ ν γ β q ε A₂ B₁ B₂ z : ℝ}
    (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0) (hν : ν ≠ 1) (hν1 : ν + 1 ≠ 0) (hq : q ≠ 0)
    (hz_pos : 0 < z) (hA₂ : 0 < A₂) (hlam : 0 < expTwLambda K₀ ν γ q ε)
    (hz : expTwLambda K₀ ν γ q ε * z ^ 2 < A₂) :
    RedOdeTwExp K₀ E₀ ν γ β q 0 ε (expTwFA K₀ ν γ q ε 0 A₂)
      (expTwGA K₀ E₀ ν γ β q ε A₂ B₁ B₂) z := by
  have hΦ : 0 < expTwPhiA K₀ ν γ q ε 0 A₂ z := by
    rw [expTwPhiA_at_A1_zero]; exact sub_pos.mpr hz
  refine ⟨expTwFA_solves_first hK₀ hν hν1 hq hz_pos hΦ, ?_⟩
  have hev : (fun z' ↦ E₀ * Real.exp (0 * expTwFA K₀ ν γ q ε 0 A₂ z') *
        deriv (expTwGA K₀ E₀ ν γ β q ε A₂ B₁ B₂) z') =ᶠ[nhds z]
      fun z' ↦ B₁ - β * expTwFA K₀ ν γ q ε 0 A₂ z' := by
    have hcont : ContinuousAt (fun z' : ℝ ↦ expTwLambda K₀ ν γ q ε * z' ^ 2) z :=
      continuousAt_const.mul (continuousAt_id.pow 2)
    filter_upwards [hcont.eventually (Iio_mem_nhds hz)] with z' hz'
    rw [zero_mul, Real.exp_zero, mul_one,
      (hasDerivAt_expTwGA hE₀ hq hA₂ hlam hz').deriv, mul_div_cancel₀ _ hE₀]
  rw [hev.deriv_eq]
  have hF1 : DifferentiableAt ℝ (expTwFA K₀ ν γ q ε 0 A₂) z :=
    (hasDerivAt_expTwFA hK₀ hν hν1 hq hz_pos hΦ).differentiableAt
  have hd : HasDerivAt (fun z' ↦ B₁ - β * expTwFA K₀ ν γ q ε 0 A₂ z')
      (-β * deriv (expTwFA K₀ ν γ q ε 0 A₂) z) z := by
    refine ((hasDerivAt_const z B₁).sub (hF1.hasDerivAt.const_mul β)).congr_deriv ?_; ring
  rw [hd.deriv]; ring

/-- Closed-form travelling-wave fields `u = expTwFA` and `w = ε t + expTwGA` satisfy both
`SolvesThermoelasticDiv` and `SolvesThermoelastic` for `r = 0`, `ν ≠ 1`. -/
theorem expTwGA_solvesThermoelastic {C₀ K₀ E₀ ν γ ρ β p q ε A₂ B₁ B₂ z t : ℝ}
    (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0) (hν : ν ≠ 1) (hν1 : ν + 1 ≠ 0) (hq : q ≠ 0)
    (hz_pos : 0 < z) (hA₂ : 0 < A₂) (hlam : 0 < expTwLambda K₀ ν γ q ε)
    (hz : expTwLambda K₀ ν γ q ε * z ^ 2 < A₂) :
    let F := expTwFA K₀ ν γ q ε 0 A₂
    let G := expTwGA K₀ E₀ ν γ β q ε A₂ B₁ B₂
    SolvesThermoelasticDiv (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ 0)
      ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t ∧
    SolvesThermoelastic (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ 0)
      ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t := by
  intro F G
  have hode := expTwGA_solves_redOdeTwExp (β := β) (B₁ := B₁) (B₂ := B₂)
    hK₀ hE₀ hν hν1 hq hz_pos hA₂ hlam hz
  have hΦ : 0 < expTwPhiA K₀ ν γ q ε 0 A₂ z := by
    rw [expTwPhiA_at_A1_zero]; exact sub_pos.mpr hz
  have hF1 : DifferentiableAt ℝ F z :=
    (hasDerivAt_expTwFA hK₀ hν hν1 hq hz_pos hΦ).differentiableAt
  have hcont_lam : ContinuousAt (fun z' : ℝ ↦ expTwLambda K₀ ν γ q ε * z' ^ 2) z :=
    continuousAt_const.mul (continuousAt_id.pow 2)
  have hF2 : DifferentiableAt ℝ (deriv F) z := by
    have hev : deriv F =ᶠ[nhds z] fun z' ↦
        (-(γ * ε / (ν + 1)) * z') / (K₀ * (A₂ - expTwLambda K₀ ν γ q ε * z' ^ 2)) := by
      filter_upwards [Ioi_mem_nhds hz_pos, hcont_lam.eventually (Iio_mem_nhds hz)] with z' hz' hlt'
      have hΦ' : 0 < expTwPhiA K₀ ν γ q ε 0 A₂ z' := by
        rw [expTwPhiA_at_A1_zero]; exact sub_pos.mpr hlt'
      rw [(hasDerivAt_expTwFA hK₀ hν hν1 hq hz' hΦ').deriv, expTwPhiA_at_A1_zero]
      simp
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact (differentiableAt_id.const_mul _).div
      ((differentiableAt_const A₂ |>.sub ((differentiableAt_id.pow 2).const_mul _)).const_mul K₀)
      (mul_ne_zero hK₀ (sub_pos.mpr hz).ne')
  have hG2 : DifferentiableAt ℝ (deriv G) z := by
    have hev : deriv G =ᶠ[nhds z] fun z' ↦ (B₁ - β * F z') / E₀ := by
      filter_upwards [hcont_lam.eventually (Iio_mem_nhds hz)] with z' hlt'
      exact (hasDerivAt_expTwGA hE₀ hq hA₂ hlam hlt').deriv
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact ((differentiableAt_const B₁).sub (hF1.const_mul β)).div_const E₀
  exact ⟨redOdeTwExp_implies_solvesThermoelasticDiv hode,
    redOdeTwExp_implies_solvesThermoelastic hz_pos hF1 hF2 hG2 hode⟩

end ClosedFormGA

/-! ### 4. Cylindrical Quadrature `G_B` (`ν = 1`, `r = 0`) and Singularity Analysis -/
section CylindricalGB

/-- Integrand of the cylindrical quadrature Eq. (108):
`(q A₁ / K₀ - q γ ε / (2 K₀) ζ²) / Φ_B(ζ)`. -/
def expTwGBIntegrand (K₀ γ q ε A₁ A₂ ζ : ℝ) : ℝ :=
  (q * A₁ / K₀ - q * γ * ε / (2 * K₀) * ζ ^ 2) / expTwPhiB K₀ γ q ε A₁ A₂ ζ

/-- Cylindrical displacement quadrature Eq. (108) with explicit lower limit `z₀`. -/
def expTwGBWith (K₀ E₀ γ β q ε A₁ A₂ B₁ B₂ z₀ z : ℝ) : ℝ :=
  (B₁ * z - (β / q) * (z * Real.log (expTwPhiB K₀ γ q ε A₁ A₂ z) -
    ∫ ζ in z₀..z, expTwGBIntegrand K₀ γ q ε A₁ A₂ ζ)) / E₀ + B₂

/-- Literal cylindrical displacement formula Eq. (108) with lower limit `0`. -/
def expTwGB (K₀ E₀ γ β q ε A₁ A₂ B₁ B₂ z : ℝ) : ℝ :=
  expTwGBWith K₀ E₀ γ β q ε A₁ A₂ B₁ B₂ 0 z

private lemma continuousOn_expTwGBIntegrand {K₀ γ q ε A₁ A₂ : ℝ} {s : Set ℝ}
    (hs_pos : ∀ ζ ∈ s, 0 < ζ) (hs_Φ : ∀ ζ ∈ s, 0 < expTwPhiB K₀ γ q ε A₁ A₂ ζ) :
    ContinuousOn (expTwGBIntegrand K₀ γ q ε A₁ A₂) s := by
  refine ContinuousOn.div ?_ ?_ (fun ζ hζ ↦ (hs_Φ ζ hζ).ne')
  · exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))
  · exact (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))).add
      (continuousOn_const.mul (Real.continuousOn_log.mono fun ζ hζ ↦ (hs_pos ζ hζ).ne'))

private lemma hasDerivAt_expTwGBWith_of_integrable {K₀ E₀ γ β q ε A₁ A₂ B₁ B₂ z₀ z : ℝ}
    (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0) (hq : q ≠ 0) (hz : 0 < z)
    (hΦ : 0 < expTwPhiB K₀ γ q ε A₁ A₂ z)
    (hint : IntervalIntegrable (expTwGBIntegrand K₀ γ q ε A₁ A₂) volume z₀ z) :
    HasDerivAt (expTwGBWith K₀ E₀ γ β q ε A₁ A₂ B₁ B₂ z₀)
      ((B₁ - β * expTwFB K₀ γ q ε A₁ A₂ z) / E₀) z := by
  have hlog_Phi : HasDerivAt (fun y ↦ y * Real.log (expTwPhiB K₀ γ q ε A₁ A₂ y))
      (Real.log (expTwPhiB K₀ γ q ε A₁ A₂ z) +
        z * (((q / K₀) * (-(γ * ε / 2) * z + A₁ * z⁻¹)) / expTwPhiB K₀ γ q ε A₁ A₂ z)) z := by
    exact ((hasDerivAt_id z).mul ((hasDerivAt_expTwPhiB hK₀ hz).log hΦ.ne')).congr_deriv
      (by simp)
  have hev_pos : ∀ᶠ z' in nhds z, 0 < z' ∧ 0 < expTwPhiB K₀ γ q ε A₁ A₂ z' :=
    Filter.eventually_and.mpr ⟨eventually_gt_nhds hz,
      (continuousAt_expTwPhiB hz).eventually (Ioi_mem_nhds hΦ)⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hev_pos
  have hf_cont_ball : ContinuousOn (expTwGBIntegrand K₀ γ q ε A₁ A₂) (Metric.ball z δ) :=
    continuousOn_expTwGBIntegrand (fun ζ hζ ↦ (hδ_sub hζ).1) (fun ζ hζ ↦ (hδ_sub hζ).2)
  have hf_cont : ContinuousAt (expTwGBIntegrand K₀ γ q ε A₁ A₂) z :=
    hf_cont_ball.continuousAt (Metric.ball_mem_nhds z hδ_pos)
  have hf_meas : StronglyMeasurableAtFilter (expTwGBIntegrand K₀ γ q ε A₁ A₂) (𝓝 z) :=
    ContinuousAt.stronglyMeasurableAtFilter Metric.isOpen_ball
      (fun x hx ↦ hf_cont_ball.continuousAt (Metric.isOpen_ball.mem_nhds hx)) z
      (Metric.mem_ball_self hδ_pos)
  have hint_deriv : HasDerivAt (fun y ↦ ∫ ζ in z₀..y, expTwGBIntegrand K₀ γ q ε A₁ A₂ ζ)
      (expTwGBIntegrand K₀ γ q ε A₁ A₂ z) z :=
    intervalIntegral.integral_hasDerivAt_right hint hf_meas hf_cont
  have hsub : HasDerivAt
      (fun y ↦ y * Real.log (expTwPhiB K₀ γ q ε A₁ A₂ y) -
        ∫ ζ in z₀..y, expTwGBIntegrand K₀ γ q ε A₁ A₂ ζ)
      ((Real.log (expTwPhiB K₀ γ q ε A₁ A₂ z) +
          z * (((q / K₀) * (-(γ * ε / 2) * z + A₁ * z⁻¹)) / expTwPhiB K₀ γ q ε A₁ A₂ z)) -
        expTwGBIntegrand K₀ γ q ε A₁ A₂ z) z := hlog_Phi.sub hint_deriv
  have hsub_val :
      (Real.log (expTwPhiB K₀ γ q ε A₁ A₂ z) +
          z * (((q / K₀) * (-(γ * ε / 2) * z + A₁ * z⁻¹)) / expTwPhiB K₀ γ q ε A₁ A₂ z)) -
        expTwGBIntegrand K₀ γ q ε A₁ A₂ z = Real.log (expTwPhiB K₀ γ q ε A₁ A₂ z) := by
    simp only [expTwGBIntegrand]
    field_simp [hK₀, hz.ne', hΦ.ne']; ring
  have hlin : HasDerivAt (fun y : ℝ ↦ B₁ * y) B₁ z := by
    simpa using (hasDerivAt_id z).const_mul B₁
  have hfull : HasDerivAt (expTwGBWith K₀ E₀ γ β q ε A₁ A₂ B₁ B₂ z₀)
      ((B₁ - (β / q) * ((Real.log (expTwPhiB K₀ γ q ε A₁ A₂ z) +
          z * (((q / K₀) * (-(γ * ε / 2) * z + A₁ * z⁻¹)) / expTwPhiB K₀ γ q ε A₁ A₂ z)) -
        expTwGBIntegrand K₀ γ q ε A₁ A₂ z)) / E₀) z :=
    ((hlin.sub (hsub.const_mul (β / q))).div_const E₀).add_const B₂
  refine hfull.congr_deriv ?_
  rw [hsub_val, expTwFB]
  field_simp [hE₀, hq]

private lemma expTwGBWith_ode_and_reg {K₀ E₀ γ β q ε A₁ A₂ B₁ B₂ z₀ z : ℝ}
    (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0) (hq : q ≠ 0) (hz : 0 < z)
    (hΦ : 0 < expTwPhiB K₀ γ q ε A₁ A₂ z)
    (hint : IntervalIntegrable (expTwGBIntegrand K₀ γ q ε A₁ A₂) volume z₀ z) :
    let F := expTwFB K₀ γ q ε A₁ A₂
    let G := expTwGBWith K₀ E₀ γ β q ε A₁ A₂ B₁ B₂ z₀
    RedOdeTwExp K₀ E₀ 1 γ β q 0 ε F G z ∧
    DifferentiableAt ℝ F z ∧
    DifferentiableAt ℝ (deriv F) z ∧
    DifferentiableAt ℝ (deriv G) z := by
  intro F G
  have hev_pos : ∀ᶠ z' in nhds z, 0 < z' ∧ 0 < expTwPhiB K₀ γ q ε A₁ A₂ z' :=
    Filter.eventually_and.mpr ⟨eventually_gt_nhds hz,
      (continuousAt_expTwPhiB hz).eventually (Ioi_mem_nhds hΦ)⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hev_pos
  have hev_G : ∀ z' ∈ Metric.ball z δ,
      HasDerivAt G ((B₁ - β * F z') / E₀) z' := by
    intro z' hz'
    have ⟨hz'_pos, hΦ'⟩ := hδ_sub hz'
    have hsub_ball := uIcc_subset_ball_of_mem hδ_pos hz'
    have hint_zz' : IntervalIntegrable (expTwGBIntegrand K₀ γ q ε A₁ A₂) volume z z' :=
      (continuousOn_expTwGBIntegrand (fun ζ hζ ↦ (hδ_sub (hsub_ball hζ)).1)
        (fun ζ hζ ↦ (hδ_sub (hsub_ball hζ)).2)).intervalIntegrable
    exact hasDerivAt_expTwGBWith_of_integrable hK₀ hE₀ hq hz'_pos hΦ' (hint.trans hint_zz')
  have hev_derivG : deriv G =ᶠ[nhds z] fun z' ↦ (B₁ - β * F z') / E₀ := by
    filter_upwards [Metric.ball_mem_nhds z hδ_pos] with z' hz'
    exact (hev_G z' hz').deriv
  have hF1 : DifferentiableAt ℝ F z := (hasDerivAt_expTwFB hK₀ hq hz hΦ).differentiableAt
  have hF2 : DifferentiableAt ℝ (deriv F) z := by
    have hev_dF : deriv F =ᶠ[nhds z]
        fun z' ↦ (-(γ * ε / 2) * z' + A₁ * z'⁻¹) / (K₀ * expTwPhiB K₀ γ q ε A₁ A₂ z') := by
      filter_upwards [hev_pos] with z' ⟨hz', hΦ'⟩
      exact (hasDerivAt_expTwFB hK₀ hq hz' hΦ').deriv
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev_dF
    refine ((differentiableAt_id.const_mul _).add
      ((differentiableAt_inv hz.ne').const_mul A₁)).div
      (((differentiableAt_const A₂).sub ((differentiableAt_id.pow 2).const_mul _)).add
        ((Real.differentiableAt_log hz.ne').const_mul _) |>.const_mul K₀)
      (mul_ne_zero hK₀ hΦ.ne')
  have hG2 : DifferentiableAt ℝ (deriv G) z :=
    DifferentiableAt.congr_of_eventuallyEq (((differentiableAt_const B₁).sub
      (hF1.const_mul β)).div_const E₀) hev_derivG
  have hode2 : deriv (fun z' ↦ E₀ * Real.exp (0 * F z') * deriv G z') z + β * deriv F z = 0 := by
    have hev_eq : (fun z' ↦ E₀ * Real.exp (0 * F z') * deriv G z') =ᶠ[nhds z]
        fun z' ↦ B₁ - β * F z' := by
      filter_upwards [hev_derivG] with z' hz'
      rw [hz', zero_mul, Real.exp_zero, mul_one, mul_div_cancel₀ _ hE₀]
    rw [hev_eq.deriv_eq]
    have hd : HasDerivAt (fun z' ↦ B₁ - β * F z') (-β * deriv F z) z := by
      refine ((hasDerivAt_const z B₁).sub (hF1.hasDerivAt.const_mul β)).congr_deriv ?_; ring
    rw [hd.deriv]; ring
  exact ⟨⟨expTwFB_solves_first hK₀ hq hz hΦ, hode2⟩, hF1, hF2, hG2⟩

/-- For any positive basepoint `z₀ > 0` such that `0 < expTwPhiB` throughout `Set.uIcc z₀ z`,
`(expTwFB, expTwGBWith ... z₀)` solves `RedOdeTwExp`, `SolvesThermoelasticDiv`, and
`SolvesThermoelastic` at `(z, t)`. -/
theorem expTwGBWith_solvesThermoelastic {C₀ K₀ E₀ γ ρ β p q ε A₁ A₂ B₁ B₂ z₀ z t : ℝ}
    (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0) (hq : q ≠ 0) (hz₀ : 0 < z₀) (hz : 0 < z)
    (hΦ_all : ∀ ζ ∈ Set.uIcc z₀ z, 0 < expTwPhiB K₀ γ q ε A₁ A₂ ζ) :
    let F := expTwFB K₀ γ q ε A₁ A₂
    let G := expTwGBWith K₀ E₀ γ β q ε A₁ A₂ B₁ B₂ z₀
    RedOdeTwExp K₀ E₀ 1 γ β q 0 ε F G z ∧
    SolvesThermoelasticDiv (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ 0)
      1 γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t ∧
    SolvesThermoelastic (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ 0)
      1 γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t := by
  have hpos_all : ∀ ζ ∈ Set.uIcc z₀ z, 0 < ζ := fun ζ hζ ↦
    lt_of_lt_of_le (lt_min hz₀ hz) hζ.1
  have hint : IntervalIntegrable (expTwGBIntegrand K₀ γ q ε A₁ A₂) volume z₀ z :=
    (continuousOn_expTwGBIntegrand hpos_all hΦ_all).intervalIntegrable
  obtain ⟨hode, hF1, hF2, hG2⟩ :=
    expTwGBWith_ode_and_reg hK₀ hE₀ hq hz (hΦ_all z Set.right_mem_uIcc) hint
  exact ⟨hode, redOdeTwExp_implies_solvesThermoelasticDiv hode,
    redOdeTwExp_implies_solvesThermoelastic hz hF1 hF2 hG2 hode⟩

/-- When `q A₁ / K₀ < 0` and `0 < expTwPhiB` on `Set.Ioc 0 z`, the improper integral at `0⁺` in
Eq. (108) is Lebesgue integrable on `[0, z]`, so the literal formula `expTwGB` solves
`RedOdeTwExp`, `SolvesThermoelasticDiv`, and `SolvesThermoelastic` at `(z, t)`. -/
theorem expTwGB_solvesThermoelastic {C₀ K₀ E₀ γ ρ β p q ε A₁ A₂ B₁ B₂ z t : ℝ}
    (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0) (hq : q ≠ 0) (hz : 0 < z) (hneg : q * A₁ / K₀ < 0)
    (hΦ_ioc : ∀ ζ ∈ Set.Ioc 0 z, 0 < expTwPhiB K₀ γ q ε A₁ A₂ ζ) :
    let F := expTwFB K₀ γ q ε A₁ A₂
    let G := expTwGB K₀ E₀ γ β q ε A₁ A₂ B₁ B₂
    RedOdeTwExp K₀ E₀ 1 γ β q 0 ε F G z ∧
    SolvesThermoelasticDiv (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ 0)
      1 γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t ∧
    SolvesThermoelastic (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ 0)
      1 γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t := by
  have htend_Phi : Tendsto (expTwPhiB K₀ γ q ε A₁ A₂) (𝓝[>] 0) atTop := by
    have h1_cont : ContinuousAt (fun ζ : ℝ ↦ A₂ - q * γ * ε / (4 * K₀) * ζ ^ 2) 0 :=
      continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))
    have h1_bdd : ∀ᶠ ζ : ℝ in 𝓝[>] 0, A₂ - 1 ≤ A₂ - q * γ * ε / (4 * K₀) * ζ ^ 2 := by
      have hnhds : ∀ᶠ ζ : ℝ in 𝓝 0, A₂ - 1 < A₂ - q * γ * ε / (4 * K₀) * ζ ^ 2 :=
        h1_cont.eventually (Ioi_mem_nhds (by simp : A₂ - 1 < A₂ - q * γ * ε / (4 * K₀) * 0 ^ 2))
      have hw : ∀ᶠ ζ : ℝ in 𝓝[>] 0, A₂ - 1 < A₂ - q * γ * ε / (4 * K₀) * ζ ^ 2 :=
        nhdsWithin_le_nhds hnhds
      exact hw.mono fun _ h ↦ h.le
    have h2 : Tendsto (fun ζ : ℝ ↦ q * A₁ / K₀ * Real.log ζ) (𝓝[>] 0) atTop :=
      (tendsto_const_mul_atTop_of_neg hneg).mpr Real.tendsto_log_nhdsGT_zero
    exact tendsto_atTop_add_left_of_le' _ (A₂ - 1) h1_bdd h2
  have htend_int : Tendsto (expTwGBIntegrand K₀ γ q ε A₁ A₂) (𝓝[>] 0) (𝓝 0) := by
    have hnum : Tendsto (fun ζ : ℝ ↦ q * A₁ / K₀ - q * γ * ε / (2 * K₀) * ζ ^ 2)
        (𝓝[>] 0) (𝓝 (q * A₁ / K₀)) := by
      have hc : ContinuousAt (fun ζ : ℝ ↦ q * A₁ / K₀ - q * γ * ε / (2 * K₀) * ζ ^ 2) 0 :=
        continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))
      have hc' : ContinuousWithinAt (fun ζ : ℝ ↦ q * A₁ / K₀ - q * γ * ε / (2 * K₀) * ζ ^ 2)
          (Ioi 0) 0 := hc.continuousWithinAt
      simpa using hc'.tendsto
    exact hnum.div_atTop htend_Phi
  have hsmall : ∀ᶠ ζ in 𝓝[>] 0, ‖expTwGBIntegrand K₀ γ q ε A₁ A₂ ζ‖ ≤ 1 := by
    have hn : Tendsto (fun ζ ↦ ‖expTwGBIntegrand K₀ γ q ε A₁ A₂ ζ‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using htend_int.norm
    exact hn.eventually (ge_mem_nhds zero_lt_one)
  obtain ⟨δ, hδ_pos, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hsmall
  set δ' : ℝ := min δ z
  have hδ'_pos : 0 < δ' := lt_min hδ_pos hz
  have hcont_Icc : ContinuousOn (expTwGBIntegrand K₀ γ q ε A₁ A₂) (Icc δ' z) :=
    continuousOn_expTwGBIntegrand (fun ζ hζ ↦ lt_of_lt_of_le hδ'_pos hζ.1)
      (fun ζ hζ ↦ hΦ_ioc ζ ⟨lt_of_lt_of_le hδ'_pos hζ.1, hζ.2⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc.bddAbove_image hcont_Icc.norm)
  have hbound : ∀ ζ ∈ Ioc 0 z, ‖expTwGBIntegrand K₀ γ q ε A₁ A₂ ζ‖ ≤ max 1 M := by
    intro ζ hζ
    rcases le_or_gt ζ δ' with hle | hgt
    · exact (hδ ⟨hζ.1, hle.trans (min_le_left δ z)⟩).trans (le_max_left 1 M)
    · exact (hM ⟨ζ, ⟨hgt.le, hζ.2⟩, rfl⟩).trans (le_max_right 1 M)
  have hcont_Ioc : ContinuousOn (expTwGBIntegrand K₀ γ q ε A₁ A₂) (Ioc 0 z) :=
    continuousOn_expTwGBIntegrand (fun _ hζ ↦ hζ.1) hΦ_ioc
  have hmeas : AEStronglyMeasurable (expTwGBIntegrand K₀ γ q ε A₁ A₂)
      (volume.restrict (Set.uIoc 0 z)) := by
    rw [Set.uIoc_of_le hz.le]
    exact hcont_Ioc.aestronglyMeasurable measurableSet_Ioc
  have hint : IntervalIntegrable (expTwGBIntegrand K₀ γ q ε A₁ A₂) volume 0 z :=
    (intervalIntegrable_const (c := max 1 M)).mono_fun' hmeas
      ((ae_restrict_mem measurableSet_uIoc).mono fun ζ hζ ↦ by
        rw [Set.uIoc_of_le hz.le] at hζ; exact hbound ζ hζ)
  obtain ⟨hode, hF1, hF2, hG2⟩ :=
    expTwGBWith_ode_and_reg hK₀ hE₀ hq hz (hΦ_ioc z ⟨hz, le_rfl⟩) hint
  exact ⟨hode, redOdeTwExp_implies_solvesThermoelasticDiv hode,
    redOdeTwExp_implies_solvesThermoelastic hz hF1 hF2 hG2 hode⟩

/-- Interior singularity obstruction for Eq. (108): whenever `0 < q * A₁ / K₀` and
`0 < expTwPhiB ... z` at `0 < z`, `expTwPhiB` must vanish at some `ζ₀ ∈ (0, z)`. -/
theorem expTwPhiB_has_zero_of_pos_coeff {K₀ γ q ε A₁ A₂ z : ℝ} (hz : 0 < z)
    (hpos : 0 < q * A₁ / K₀) (hΦz : 0 < expTwPhiB K₀ γ q ε A₁ A₂ z) :
    ∃ ζ₀ ∈ Set.Ioo 0 z, expTwPhiB K₀ γ q ε A₁ A₂ ζ₀ = 0 := by
  have htend : Tendsto (expTwPhiB K₀ γ q ε A₁ A₂) (𝓝[>] 0) atBot := by
    have h1_cont : ContinuousAt (fun ζ : ℝ ↦ A₂ - q * γ * ε / (4 * K₀) * ζ ^ 2) 0 :=
      continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))
    have h1_bdd : ∀ᶠ ζ : ℝ in 𝓝[>] 0, A₂ - q * γ * ε / (4 * K₀) * ζ ^ 2 ≤ A₂ + 1 := by
      have hnhds : ∀ᶠ ζ : ℝ in 𝓝 0, A₂ - q * γ * ε / (4 * K₀) * ζ ^ 2 < A₂ + 1 :=
        h1_cont.eventually (Iio_mem_nhds (by simp : A₂ - q * γ * ε / (4 * K₀) * 0 ^ 2 < A₂ + 1))
      have hw : ∀ᶠ ζ : ℝ in 𝓝[>] 0, A₂ - q * γ * ε / (4 * K₀) * ζ ^ 2 < A₂ + 1 :=
        nhdsWithin_le_nhds hnhds
      exact hw.mono fun _ h ↦ h.le
    have h2 : Tendsto (fun ζ : ℝ ↦ q * A₁ / K₀ * Real.log ζ) (𝓝[>] 0) atBot :=
      (tendsto_const_mul_atBot_of_pos hpos).mpr Real.tendsto_log_nhdsGT_zero
    exact tendsto_atBot_add_left_of_ge' _ (A₂ + 1) h1_bdd h2
  have hmem : ∀ᶠ ζ : ℝ in 𝓝[>] 0, 0 < ζ ∧ ζ < z ∧ expTwPhiB K₀ γ q ε A₁ A₂ ζ < 0 := by
    have hgt0 : ∀ᶠ ζ : ℝ in 𝓝[>] 0, 0 < ζ := eventually_mem_nhdsWithin
    have hltz : ∀ᶠ ζ : ℝ in 𝓝[>] 0, ζ < z := nhdsWithin_le_nhds (Iio_mem_nhds hz)
    exact hgt0.and (hltz.and (htend.eventually_lt_atBot 0))
  obtain ⟨ζ₁, hζ₁_pos, hζ₁_lt, hΦ₁⟩ := hmem.exists
  have hcont : ContinuousOn (expTwPhiB K₀ γ q ε A₁ A₂) (Icc ζ₁ z) := fun ζ hζ ↦
    (continuousAt_expTwPhiB (lt_of_lt_of_le hζ₁_pos hζ.1)).continuousWithinAt
  obtain ⟨ζ₀, hζ₀_mem, hζ₀_eq⟩ :=
    intermediate_value_Icc hζ₁_lt.le hcont ⟨hΦ₁.le, hΦz.le⟩
  refine ⟨ζ₀, ⟨lt_of_lt_of_le hζ₁_pos hζ₀_mem.1, ?_⟩, hζ₀_eq⟩
  exact lt_of_le_of_ne hζ₀_mem.2 fun hEq ↦ hΦz.ne' (hEq ▸ hζ₀_eq)

end CylindricalGB

end Papers.arxiv_2607_02534
