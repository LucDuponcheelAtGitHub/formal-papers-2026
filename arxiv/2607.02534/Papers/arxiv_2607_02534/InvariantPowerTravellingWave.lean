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

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.BinomialQuadrature
public import Papers.arxiv_2607_02534.SimilarityReductions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Power-Law `∂_t + ε ∂_w` Travelling-Wave Solutions and Special Limits

This module formalizes the power-law travelling-wave solutions in Section 5 of Manjit Singh and
Radhika (`arXiv:2607.02534`, `main.tex:1823-2055`):

1. **General `ν ≠ 1` and `ν = 1` quadrature solutions**: `powerTwPsiA`, `powerTwFA`, `powerTwGAWith`
   (`ν ≠ 1`) and `powerTwPsiB`, `powerTwFB`, `powerTwGBWith` (`ν = 1`), proving satisfaction of
   `RedOdeTwPower`, `SolvesThermoelasticDiv`, and `SolvesThermoelastic`, together with the
   cylindrical singularity obstruction `powerTwPsiB_has_zero_of_pos_coeff`.
2. **Regular `A₁ = 0` hypergeometric closed form**: `powerTwGHyp` (built on
   `PaperLib.Analysis.SpecialFunctions.Hypergeometric.BinomialQuadrature`), equivalence with the
   `z₀ = 0` quadrature `powerTwGAWith`, full PDE satisfaction for all `ν ≠ -1`, and the prefactor
   erratum `powerTwHypPrintedPrefactor_eq_true_iff` / `powerTwGHypPrinted_fails_redOde`.
3. **Special cases `p = 0`, `p = 1`, and isothermal limit `p → ∞`**:
   - `p = 0`: reduction of `powerTwGHyp` to the cubic polynomial `powerTwG0` and global PDE
     validity outside the hypergeometric disk of convergence.
   - `p = 1`: exact odd power-series expansion `powerTwG1_hasSum` and verification of the
     printed series coefficient discrepancies (`-1/9` vs `-1/5`, `-1/45` vs `-1/40`).
   - `p → ∞`: dominated-convergence isothermal limit `F_p → 1`, `G_p → (B₁ - β)/E₀ · z + B₂`,
     and PDE consistency `γ * ε = 0`.

## Main declarations

* `Papers.arxiv_2607_02534.powerTwLambda`, `powerTwPsiA`, `powerTwFA`, `powerTwPsiB`, `powerTwFB`,
  `powerTwGAWith`, `powerTwGBWith`, `powerTwGAWith_solvesThermoelastic`,
  `powerTwGBWith_solvesThermoelastic`, `powerTwPsiB_has_zero_of_pos_coeff`.
* `Papers.arxiv_2607_02534.powerTwGHyp`, `powerTwGHyp_eq_GAWith_zero`,
  `powerTwGHyp_solvesThermoelastic`, `powerTwHypPrintedPrefactor`,
  `powerTwHypPrintedPrefactor_eq_true_iff`, `powerTwGHypPrinted_fails_redOde`.
* `Papers.arxiv_2607_02534.powerTwF0`, `powerTwG0`, `powerTwGHyp_at_zero_eq_G0`,
  `powerTwP0_solvesThermoelastic`.
* `Papers.arxiv_2607_02534.powerTwG1_hasSum`, `powerTwG1_printed_series_erratum`.
* `Papers.arxiv_2607_02534.powerTwIsothermalF`, `powerTwIsothermalG`,
  `powerTwIsothermalF_tendsto_one`, `powerTwIsothermalG_tendsto_linear`,
  `powerTwIsothermalLimit_solvesThermoelastic_iff`.

## Source correspondence

* `main.tex` (`arXiv:2607.02534`, Section 5, `main.tex:1823-2055`).

## Formalization Notes

* In `main.tex:1900-1901`, the hypergeometric prefactor is printed as
  `A₂^((2p + 2)/(2p + 1)) / √(A₂ λ)` instead of `A₂^(1/(2p + 1))`, matching only when `A₂ = λ`
  (`powerTwHypPrintedPrefactor_eq_true_iff`, `powerTwGHypPrinted_fails_redOde`).
* In `main.tex:2001-2003` (`p = 1`), the `z³` and `z⁵` Taylor coefficients are printed as `-1/5` and
  `-1/40` instead of `-1/9` and `-1/45` (`powerTwG1_printed_series_erratum`).
* In `main.tex:2041-2053` (`p → ∞`), the limiting profile `(1, ε t + (B₁ - β)/E₀ · z + B₂)` solves
  the governing PDEs iff `γ ε = 0`, matching `γ_p ε = 2 K₀ (ν + 1) λ / (2p + 1) → 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_02534

open Filter MeasureTheory Polynomial Set Topology
open scoped Nat

/-! ### 1. Power-Law Travelling-Wave First Integrals and Quadratures -/
section PowerTwQuadrature

/-- Characteristic parameter `λ = (2 * p + 1) * γ * ε / (2 * K₀ * (ν + 1))` for power-law
travelling-wave solutions. -/
@[expose] def powerTwLambda (K₀ ν γ p ε : ℝ) : ℝ :=
  (2 * p + 1) * γ * ε / (2 * K₀ * (ν + 1))

@[simp] theorem powerTwLambda_apply (K₀ ν γ p ε : ℝ) :
    powerTwLambda K₀ ν γ p ε = (2 * p + 1) * γ * ε / (2 * K₀ * (ν + 1)) := rfl

/-- Auxiliary flux variable `Ψ_A(z)` for `ν ≠ 1` (`main.tex:1828-1832`). -/
def powerTwPsiA (K₀ ν γ p ε A₁ A₂ z : ℝ) : ℝ :=
  A₂ - powerTwLambda K₀ ν γ p ε * z ^ 2 + (2 * p + 1) * A₁ / (K₀ * (1 - ν)) * z ^ (1 - ν)

/-- Power-law travelling-wave thermal profile `F_A(z) = Ψ_A(z) ^ (1 / (2 * p + 1))` for
`ν ≠ 1`. -/
def powerTwFA (K₀ ν γ p ε A₁ A₂ z : ℝ) : ℝ :=
  powerTwPsiA K₀ ν γ p ε A₁ A₂ z ^ (1 / (2 * p + 1))

/-- Auxiliary cylindrical flux variable `Ψ_B(z)` for `ν = 1` (`main.tex:1853-1857`). -/
def powerTwPsiB (K₀ γ p ε A₁ A₂ z : ℝ) : ℝ :=
  A₂ - (2 * p + 1) * γ * ε / (4 * K₀) * z ^ 2 + (2 * p + 1) * A₁ / K₀ * Real.log z

/-- Cylindrical power-law thermal profile `F_B(z) = Ψ_B(z) ^ (1 / (2 * p + 1))` for `ν = 1`. -/
def powerTwFB (K₀ γ p ε A₁ A₂ z : ℝ) : ℝ :=
  powerTwPsiB K₀ γ p ε A₁ A₂ z ^ (1 / (2 * p + 1))

/-- Displacement quadrature `G_A(z)` for `ν ≠ 1` with lower basepoint `z₀`. -/
def powerTwGAWith (K₀ E₀ ν γ β p ε A₁ A₂ B₁ B₂ z₀ z : ℝ) : ℝ :=
  (B₁ * z - β * ∫ ζ in z₀..z, powerTwFA K₀ ν γ p ε A₁ A₂ ζ) / E₀ + B₂

/-- Cylindrical displacement quadrature `G_B(z)` for `ν = 1` with lower basepoint `z₀`. -/
def powerTwGBWith (K₀ E₀ γ β p ε A₁ A₂ B₁ B₂ z₀ z : ℝ) : ℝ :=
  (B₁ * z - β * ∫ ζ in z₀..z, powerTwFB K₀ γ p ε A₁ A₂ ζ) / E₀ + B₂

theorem powerTwPsiA_at_A1_zero (K₀ ν γ p ε A₂ z : ℝ) :
    powerTwPsiA K₀ ν γ p ε 0 A₂ z = A₂ - powerTwLambda K₀ ν γ p ε * z ^ 2 := by
  simp [powerTwPsiA]

theorem powerTwPsiB_at_A1_zero (K₀ γ p ε A₂ z : ℝ) :
    powerTwPsiB K₀ γ p ε 0 A₂ z = A₂ - (2 * p + 1) * γ * ε / (4 * K₀) * z ^ 2 := by
  simp [powerTwPsiB]

theorem hasDerivAt_powerTwPsiA_at_A1_zero {K₀ ν γ p ε A₂ z : ℝ}
    (hK₀ : K₀ ≠ 0) (hν1 : ν + 1 ≠ 0) :
    HasDerivAt (powerTwPsiA K₀ ν γ p ε 0 A₂)
      (((2 * p + 1) / K₀) * (-(γ * ε / (ν + 1)) * z)) z := by
  have hfn : powerTwPsiA K₀ ν γ p ε 0 A₂ =
      fun y : ℝ ↦ A₂ - powerTwLambda K₀ ν γ p ε * y ^ 2 := by
    ext y; exact powerTwPsiA_at_A1_zero K₀ ν γ p ε A₂ y
  rw [hfn]
  have hp := (hasDerivAt_pow 2 z).const_mul (powerTwLambda K₀ ν γ p ε)
  refine ((hasDerivAt_const z A₂).sub hp).congr_deriv ?_
  simp only [Nat.cast_ofNat, powerTwLambda]
  field_simp [hK₀, hν1]; ring

theorem hasDerivAt_powerTwPsiA {K₀ ν γ p ε A₁ A₂ z : ℝ}
    (hK₀ : K₀ ≠ 0) (hν : ν ≠ 1) (hν1 : ν + 1 ≠ 0) (hz : 0 < z) :
    HasDerivAt (powerTwPsiA K₀ ν γ p ε A₁ A₂)
      (((2 * p + 1) / K₀) * (-(γ * ε / (ν + 1)) * z + A₁ * z ^ (-ν))) z := by
  have h1 : HasDerivAt (fun y : ℝ ↦ A₂ - powerTwLambda K₀ ν γ p ε * y ^ 2)
      (-2 * powerTwLambda K₀ ν γ p ε * z) z := by
    have hp := (hasDerivAt_pow 2 z).const_mul (powerTwLambda K₀ ν γ p ε)
    refine ((hasDerivAt_const z A₂).sub hp).congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  have h2 : HasDerivAt (fun y : ℝ ↦ (2 * p + 1) * A₁ / (K₀ * (1 - ν)) * y ^ (1 - ν))
      ((2 * p + 1) * A₁ / (K₀ * (1 - ν)) * ((1 - ν) * z ^ (-ν))) z := by
    have hp := Real.hasDerivAt_rpow_const (p := 1 - ν) (Or.inl hz.ne')
    refine (hp.const_mul _).congr_deriv ?_
    rw [show 1 - ν - 1 = -ν by ring]
  refine (h1.add h2).congr_deriv ?_
  have h1ν : 1 - ν ≠ 0 := sub_ne_zero.mpr hν.symm
  simp only [powerTwLambda]
  field_simp [hK₀, h1ν, hν1]

theorem continuousAt_powerTwPsiA {K₀ ν γ p ε A₁ A₂ z : ℝ} (hz : 0 < z) :
    ContinuousAt (powerTwPsiA K₀ ν γ p ε A₁ A₂) z := by
  have hpow : ContinuousAt (fun y : ℝ ↦ y ^ (1 - ν)) z :=
    Real.continuousAt_rpow_const z (1 - ν) (Or.inl hz.ne')
  exact (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))).add
    (continuousAt_const.mul hpow)

theorem hasDerivAt_powerTwPsiB {K₀ γ p ε A₁ A₂ z : ℝ} (hK₀ : K₀ ≠ 0) (hz : 0 < z) :
    HasDerivAt (powerTwPsiB K₀ γ p ε A₁ A₂)
      (((2 * p + 1) / K₀) * (-(γ * ε / 2) * z + A₁ * z⁻¹)) z := by
  have h1 : HasDerivAt (fun y : ℝ ↦ A₂ - (2 * p + 1) * γ * ε / (4 * K₀) * y ^ 2)
      (-((2 * p + 1) * γ * ε / (2 * K₀)) * z) z := by
    have hp := (hasDerivAt_pow 2 z).const_mul ((2 * p + 1) * γ * ε / (4 * K₀))
    refine ((hasDerivAt_const z A₂).sub hp).congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  have h2 : HasDerivAt (fun y : ℝ ↦ (2 * p + 1) * A₁ / K₀ * Real.log y)
      ((2 * p + 1) * A₁ / K₀ * z⁻¹) z :=
    (Real.hasDerivAt_log hz.ne').const_mul _
  refine (h1.add h2).congr_deriv ?_
  field_simp [hK₀, hz.ne']

theorem continuousAt_powerTwPsiB {K₀ γ p ε A₁ A₂ z : ℝ} (hz : 0 < z) :
    ContinuousAt (powerTwPsiB K₀ γ p ε A₁ A₂) z :=
  (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))).add
    (continuousAt_const.mul (Real.continuousAt_log hz.ne'))

private lemma hasDerivAt_rpow_flux_core {Ψ : ℝ → ℝ} {K₀ p q_rhs z : ℝ}
    (hK₀ : K₀ ≠ 0) (hp : 2 * p + 1 ≠ 0) (hΨ : 0 < Ψ z)
    (hΨ' : HasDerivAt Ψ (((2 * p + 1) / K₀) * q_rhs) z) :
    HasDerivAt (fun y ↦ Ψ y ^ (1 / (2 * p + 1)))
      ((q_rhs / K₀) * Ψ z ^ (1 / (2 * p + 1) - 1)) z := by
  have hd := (Real.hasDerivAt_rpow_const (p := 1 / (2 * p + 1)) (Or.inl hΨ.ne')).comp z hΨ'
  refine hd.congr_deriv ?_
  field_simp [hK₀, hp]

theorem hasDerivAt_powerTwFA {K₀ ν γ p ε A₁ A₂ z : ℝ}
    (hK₀ : K₀ ≠ 0) (hν : ν ≠ 1) (hν1 : ν + 1 ≠ 0) (hp : 2 * p + 1 ≠ 0)
    (hz : 0 < z) (hΨ : 0 < powerTwPsiA K₀ ν γ p ε A₁ A₂ z) :
    HasDerivAt (powerTwFA K₀ ν γ p ε A₁ A₂)
      (((-(γ * ε / (ν + 1)) * z + A₁ * z ^ (-ν)) / K₀) *
        powerTwPsiA K₀ ν γ p ε A₁ A₂ z ^ (1 / (2 * p + 1) - 1)) z :=
  hasDerivAt_rpow_flux_core hK₀ hp hΨ (hasDerivAt_powerTwPsiA hK₀ hν hν1 hz)

theorem hasDerivAt_powerTwFA_at_A1_zero {K₀ ν γ p ε A₂ z : ℝ}
    (hK₀ : K₀ ≠ 0) (hν1 : ν + 1 ≠ 0) (hp : 2 * p + 1 ≠ 0)
    (hΨ : 0 < powerTwPsiA K₀ ν γ p ε 0 A₂ z) :
    HasDerivAt (powerTwFA K₀ ν γ p ε 0 A₂)
      ((-(γ * ε / (ν + 1)) * z / K₀) *
        powerTwPsiA K₀ ν γ p ε 0 A₂ z ^ (1 / (2 * p + 1) - 1)) z :=
  hasDerivAt_rpow_flux_core hK₀ hp hΨ (hasDerivAt_powerTwPsiA_at_A1_zero hK₀ hν1)

theorem hasDerivAt_powerTwFB {K₀ γ p ε A₁ A₂ z : ℝ}
    (hK₀ : K₀ ≠ 0) (hp : 2 * p + 1 ≠ 0) (hz : 0 < z) (hΨ : 0 < powerTwPsiB K₀ γ p ε A₁ A₂ z) :
    HasDerivAt (powerTwFB K₀ γ p ε A₁ A₂)
      (((-(γ * ε / 2) * z + A₁ * z⁻¹) / K₀) *
        powerTwPsiB K₀ γ p ε A₁ A₂ z ^ (1 / (2 * p + 1) - 1)) z :=
  hasDerivAt_rpow_flux_core hK₀ hp hΨ (hasDerivAt_powerTwPsiB hK₀ hz)

private lemma rpow_2p_mul_sub_one {ψ p : ℝ} (hp : 2 * p + 1 ≠ 0) (hψ : 0 < ψ) :
    (ψ ^ (1 / (2 * p + 1))) ^ (2 * p) * ψ ^ (1 / (2 * p + 1) - 1) = 1 := by
  rw [← Real.rpow_mul hψ.le, ← Real.rpow_add hψ]
  have hexp : 1 / (2 * p + 1) * (2 * p) + (1 / (2 * p + 1) - 1) = 0 := by
    field_simp [hp]; ring
  rw [hexp, Real.rpow_zero]

/-- First reduced thermal equation satisfied identically by `powerTwFA` for `ν ≠ 1`. -/
theorem powerTwFA_solves_first {K₀ ν γ p ε A₁ A₂ z : ℝ}
    (hK₀ : K₀ ≠ 0) (hν : ν ≠ 1) (hν1 : ν + 1 ≠ 0) (hp : 2 * p + 1 ≠ 0)
    (hz : 0 < z) (hΨ : 0 < powerTwPsiA K₀ ν γ p ε A₁ A₂ z) :
    (z ^ ν)⁻¹ *
        deriv (fun z' ↦ K₀ * powerTwFA K₀ ν γ p ε A₁ A₂ z' ^ (2 * p) * z' ^ ν *
          deriv (powerTwFA K₀ ν γ p ε A₁ A₂) z') z + γ * ε = 0 := by
  have hev_pos : ∀ᶠ z' in nhds z, 0 < z' ∧ 0 < powerTwPsiA K₀ ν γ p ε A₁ A₂ z' :=
    Filter.eventually_and.mpr ⟨eventually_gt_nhds hz,
      (continuousAt_powerTwPsiA hz).eventually (Ioi_mem_nhds hΨ)⟩
  have hev : (fun z' ↦ K₀ * powerTwFA K₀ ν γ p ε A₁ A₂ z' ^ (2 * p) * z' ^ ν *
        deriv (powerTwFA K₀ ν γ p ε A₁ A₂) z') =ᶠ[nhds z]
      fun z' ↦ -(γ * ε / (ν + 1)) * z' ^ (ν + 1) + A₁ := by
    filter_upwards [hev_pos] with z' ⟨hz', hΨ'⟩
    rw [(hasDerivAt_powerTwFA hK₀ hν hν1 hp hz' hΨ').deriv, powerTwFA]
    have hcomb := rpow_2p_mul_sub_one hp hΨ'
    have hzn : z' ^ ν * z' ^ (-ν) = 1 := by
      rw [← Real.rpow_add hz', add_neg_cancel, Real.rpow_zero]
    have hzs : z' ^ ν * z' = z' ^ (ν + 1) := by rw [Real.rpow_add hz', Real.rpow_one]
    set P1 := (powerTwPsiA K₀ ν γ p ε A₁ A₂ z' ^ (1 / (2 * p + 1))) ^ (2 * p)
    set P2 := powerTwPsiA K₀ ν γ p ε A₁ A₂ z' ^ (1 / (2 * p + 1) - 1)
    have hP12 : P1 * P2 = 1 := hcomb
    calc K₀ * P1 * z' ^ ν * (((-(γ * ε / (ν + 1)) * z' + A₁ * z' ^ (-ν)) / K₀) * P2)
        = (P1 * P2) * (-(γ * ε / (ν + 1)) * (z' ^ ν * z') + A₁ * (z' ^ ν * z' ^ (-ν))) *
            (K₀ / K₀) := by ring
      _ = -(γ * ε / (ν + 1)) * z' ^ (ν + 1) + A₁ := by
          rw [hP12, hzs, hzn, div_self hK₀]; ring
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun z' : ℝ ↦ -(γ * ε / (ν + 1)) * z' ^ (ν + 1) + A₁)
      (-(γ * ε) * z ^ ν) z := by
    have h1 := (Real.hasDerivAt_rpow_const (p := ν + 1) (Or.inl hz.ne')).const_mul
      (-(γ * ε / (ν + 1)))
    refine (h1.add_const A₁).congr_deriv ?_
    rw [add_sub_cancel_right]; field_simp [hν1]
  rw [hd.deriv]
  have hzn : z ^ ν ≠ 0 := (Real.rpow_pos_of_pos hz ν).ne'
  field_simp [hzn]; ring

/-- First reduced thermal equation satisfied identically by `powerTwFA` at `A₁ = 0` for arbitrary
`ν` with `ν + 1 ≠ 0` (including `ν = 1`). -/
theorem powerTwFA_at_A1_zero_solves_first {K₀ ν γ p ε A₂ z : ℝ}
    (hK₀ : K₀ ≠ 0) (hν1 : ν + 1 ≠ 0) (hp : 2 * p + 1 ≠ 0)
    (hz : 0 < z) (hΨ : 0 < powerTwPsiA K₀ ν γ p ε 0 A₂ z) :
    (z ^ ν)⁻¹ *
        deriv (fun z' ↦ K₀ * powerTwFA K₀ ν γ p ε 0 A₂ z' ^ (2 * p) * z' ^ ν *
          deriv (powerTwFA K₀ ν γ p ε 0 A₂) z') z + γ * ε = 0 := by
  have hev_pos : ∀ᶠ z' in nhds z, 0 < z' ∧ 0 < powerTwPsiA K₀ ν γ p ε 0 A₂ z' := by
    have hcont : ContinuousAt (powerTwPsiA K₀ ν γ p ε 0 A₂) z :=
      (hasDerivAt_powerTwPsiA_at_A1_zero hK₀ hν1).continuousAt
    exact Filter.eventually_and.mpr ⟨eventually_gt_nhds hz, hcont.eventually (Ioi_mem_nhds hΨ)⟩
  have hev : (fun z' ↦ K₀ * powerTwFA K₀ ν γ p ε 0 A₂ z' ^ (2 * p) * z' ^ ν *
        deriv (powerTwFA K₀ ν γ p ε 0 A₂) z') =ᶠ[nhds z]
      fun z' ↦ -(γ * ε / (ν + 1)) * z' ^ (ν + 1) := by
    filter_upwards [hev_pos] with z' ⟨hz', hΨ'⟩
    rw [(hasDerivAt_powerTwFA_at_A1_zero hK₀ hν1 hp hΨ').deriv, powerTwFA]
    have hcomb := rpow_2p_mul_sub_one hp hΨ'
    have hzs : z' ^ ν * z' = z' ^ (ν + 1) := by rw [Real.rpow_add hz', Real.rpow_one]
    set P1 := (powerTwPsiA K₀ ν γ p ε 0 A₂ z' ^ (1 / (2 * p + 1))) ^ (2 * p)
    set P2 := powerTwPsiA K₀ ν γ p ε 0 A₂ z' ^ (1 / (2 * p + 1) - 1)
    have hP12 : P1 * P2 = 1 := hcomb
    calc K₀ * P1 * z' ^ ν * ((-(γ * ε / (ν + 1)) * z' / K₀) * P2)
        = (P1 * P2) * (-(γ * ε / (ν + 1)) * (z' ^ ν * z')) * (K₀ / K₀) := by ring
      _ = -(γ * ε / (ν + 1)) * z' ^ (ν + 1) := by rw [hP12, hzs, div_self hK₀]; ring
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun z' : ℝ ↦ -(γ * ε / (ν + 1)) * z' ^ (ν + 1)) (-(γ * ε) * z ^ ν) z := by
    have h1 := (Real.hasDerivAt_rpow_const (p := ν + 1) (Or.inl hz.ne')).const_mul
      (-(γ * ε / (ν + 1)))
    refine h1.congr_deriv ?_; rw [add_sub_cancel_right]; field_simp [hν1]
  rw [hd.deriv]
  have hzn : z ^ ν ≠ 0 := (Real.rpow_pos_of_pos hz ν).ne'
  field_simp [hzn]; ring

/-- First reduced thermal equation satisfied identically by cylindrical `powerTwFB` (`ν = 1`). -/
theorem powerTwFB_solves_first {K₀ γ p ε A₁ A₂ z : ℝ}
    (hK₀ : K₀ ≠ 0) (hp : 2 * p + 1 ≠ 0) (hz : 0 < z) (hΨ : 0 < powerTwPsiB K₀ γ p ε A₁ A₂ z) :
    (z ^ (1 : ℝ))⁻¹ *
        deriv (fun z' ↦ K₀ * powerTwFB K₀ γ p ε A₁ A₂ z' ^ (2 * p) * z' ^ (1 : ℝ) *
          deriv (powerTwFB K₀ γ p ε A₁ A₂) z') z + γ * ε = 0 := by
  have hev_pos : ∀ᶠ z' in nhds z, 0 < z' ∧ 0 < powerTwPsiB K₀ γ p ε A₁ A₂ z' :=
    Filter.eventually_and.mpr ⟨eventually_gt_nhds hz,
      (continuousAt_powerTwPsiB hz).eventually (Ioi_mem_nhds hΨ)⟩
  have hev : (fun z' ↦ K₀ * powerTwFB K₀ γ p ε A₁ A₂ z' ^ (2 * p) * z' ^ (1 : ℝ) *
        deriv (powerTwFB K₀ γ p ε A₁ A₂) z') =ᶠ[nhds z]
      fun z' ↦ -(γ * ε / 2) * z' ^ 2 + A₁ := by
    filter_upwards [hev_pos] with z' ⟨hz', hΨ'⟩
    rw [(hasDerivAt_powerTwFB hK₀ hp hz' hΨ').deriv, powerTwFB, Real.rpow_one]
    have hcomb := rpow_2p_mul_sub_one hp hΨ'
    set P1 := (powerTwPsiB K₀ γ p ε A₁ A₂ z' ^ (1 / (2 * p + 1))) ^ (2 * p)
    set P2 := powerTwPsiB K₀ γ p ε A₁ A₂ z' ^ (1 / (2 * p + 1) - 1)
    have hP12 : P1 * P2 = 1 := hcomb
    calc K₀ * P1 * z' * (((-(γ * ε / 2) * z' + A₁ * z'⁻¹) / K₀) * P2)
        = (P1 * P2) * (-(γ * ε / 2) * z' ^ 2 + A₁ * (z' * z'⁻¹)) * (K₀ / K₀) := by ring
      _ = -(γ * ε / 2) * z' ^ 2 + A₁ := by
          rw [hP12, mul_inv_cancel₀ hz'.ne', div_self hK₀]; ring
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun z' : ℝ ↦ -(γ * ε / 2) * z' ^ 2 + A₁) (-(γ * ε) * z) z := by
    have h1 := (hasDerivAt_pow 2 z).const_mul (-(γ * ε / 2))
    refine (h1.add_const A₁).congr_deriv ?_; simp only [Nat.cast_ofNat]; ring
  rw [hd.deriv, Real.rpow_one]
  field_simp [hz.ne']; ring

private lemma powerTw_solves_core {C₀ K₀ E₀ ν γ ρ β p ε B₁ z t : ℝ} {F G : ℝ → ℝ}
    (hE₀ : E₀ ≠ 0) (hz : 0 < z) (hFz : F z ≠ 0)
    (hF1 : DifferentiableAt ℝ F z) (hF2 : DifferentiableAt ℝ (deriv F) z)
    (hfirst : (z ^ ν)⁻¹ * deriv (fun z' ↦ K₀ * F z' ^ (2 * p) * z' ^ ν * deriv F z') z +
        γ * ε = 0)
    (hev_G : deriv G =ᶠ[nhds z] fun z' ↦ (B₁ - β * F z') / E₀) :
    RedOdeTwPower K₀ E₀ ν γ β p ε F G z ∧
    SolvesThermoelasticDiv (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p))
      (fun _ ↦ E₀) ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t ∧
    SolvesThermoelastic (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p))
      (fun _ ↦ E₀) ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t := by
  have hG2 : DifferentiableAt ℝ (deriv G) z :=
    DifferentiableAt.congr_of_eventuallyEq
      (((differentiableAt_const B₁).sub (hF1.const_mul β)).div_const E₀) hev_G
  have hsecond : E₀ * deriv (deriv G) z + β * deriv F z = 0 := by
    have h1 : deriv (deriv G) z = -(β / E₀) * deriv F z := by
      have hev2 : deriv G =ᶠ[nhds z] fun z' ↦ B₁ / E₀ - (β / E₀) * F z' := by
        filter_upwards [hev_G] with z' hz'
        rw [hz']; ring
      rw [hev2.deriv_eq]
      have hd : HasDerivAt (fun z' ↦ B₁ / E₀ - (β / E₀) * F z') (0 - (β / E₀) * deriv F z) z :=
        (hasDerivAt_const z (B₁ / E₀)).sub (hF1.hasDerivAt.const_mul (β / E₀))
      rw [hd.deriv]; ring
    rw [h1]; field_simp [hE₀]; ring
  have hode : RedOdeTwPower K₀ E₀ ν γ β p ε F G z := ⟨hfirst, hsecond⟩
  exact ⟨hode, redOdeTwPower_implies_solvesThermoelasticDiv hode,
    redOdeTwPower_implies_solvesThermoelastic hz hFz hF1 hF2 hG2 hode⟩

private lemma uIcc_subset_ball_of_mem {z δ z' : ℝ} (hz' : z' ∈ Metric.ball z δ) :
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

private lemma deriv_quadrature_eventuallyEq {F : ℝ → ℝ} {z₀ z : ℝ} (β E₀ B₁ B₂ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hcont_ball : ContinuousOn F (Metric.ball z δ))
    (hint : IntervalIntegrable F volume z₀ z) :
    deriv (fun z' ↦ (B₁ * z' - β * ∫ ζ in z₀..z', F ζ) / E₀ + B₂) =ᶠ[nhds z]
      fun z' ↦ (B₁ - β * F z') / E₀ := by
  filter_upwards [Metric.ball_mem_nhds z hδ] with z' hz'
  have hcont_at : ContinuousAt F z' :=
    hcont_ball.continuousAt (Metric.isOpen_ball.mem_nhds hz')
  have hint_zz' : IntervalIntegrable F volume z z' :=
    (hcont_ball.mono (uIcc_subset_ball_of_mem hz')).intervalIntegrable
  have hf_meas : StronglyMeasurableAtFilter F (𝓝 z') :=
    ContinuousAt.stronglyMeasurableAtFilter Metric.isOpen_ball
      (fun x hx ↦ hcont_ball.continuousAt (Metric.isOpen_ball.mem_nhds hx)) z' hz'
  have hd_int : HasDerivAt (fun y ↦ ∫ ζ in z₀..y, F ζ) (F z') z' :=
    intervalIntegral.integral_hasDerivAt_right (hint.trans hint_zz') hf_meas hcont_at
  have hlin : HasDerivAt (fun y : ℝ ↦ B₁ * y) B₁ z' := by
    simpa using (hasDerivAt_id z').const_mul B₁
  exact (((hlin.sub (hd_int.const_mul β)).div_const E₀).add_const B₂).deriv

/-- Travelling-wave quadrature `(powerTwFA, powerTwGAWith)` solves `RedOdeTwPower`,
`SolvesThermoelasticDiv`, and `SolvesThermoelastic` for `ν ≠ 1`, `z₀ > 0`, `z > 0`, and
`0 < powerTwPsiA` on `Set.uIcc z₀ z`. -/
theorem powerTwGAWith_solvesThermoelastic
    {C₀ K₀ E₀ ν γ ρ β p ε A₁ A₂ B₁ B₂ z₀ z t : ℝ}
    (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0) (hν : ν ≠ 1) (hν1 : ν + 1 ≠ 0) (hp : 2 * p + 1 ≠ 0)
    (hz₀ : 0 < z₀) (hz : 0 < z)
    (hΨ_all : ∀ ζ ∈ Set.uIcc z₀ z, 0 < powerTwPsiA K₀ ν γ p ε A₁ A₂ ζ) :
    let F := powerTwFA K₀ ν γ p ε A₁ A₂
    let G := powerTwGAWith K₀ E₀ ν γ β p ε A₁ A₂ B₁ B₂ z₀
    RedOdeTwPower K₀ E₀ ν γ β p ε F G z ∧
    SolvesThermoelasticDiv (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p))
      (fun _ ↦ E₀) ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t ∧
    SolvesThermoelastic (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p))
      (fun _ ↦ E₀) ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t := by
  intro F G
  have hΨz : 0 < powerTwPsiA K₀ ν γ p ε A₁ A₂ z := hΨ_all z Set.right_mem_uIcc
  have hev_pos : ∀ᶠ z' in nhds z, 0 < z' ∧ 0 < powerTwPsiA K₀ ν γ p ε A₁ A₂ z' :=
    Filter.eventually_and.mpr ⟨eventually_gt_nhds hz,
      (continuousAt_powerTwPsiA hz).eventually (Ioi_mem_nhds hΨz)⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hev_pos
  have hcont_ball : ContinuousOn F (Metric.ball z δ) := fun ζ hζ ↦
    ((continuousAt_powerTwPsiA (hδ hζ).1).rpow_const (Or.inl (hδ hζ).2.ne')).continuousWithinAt
  have hcont_uIcc : ContinuousOn F (Set.uIcc z₀ z) := fun ζ hζ ↦
    ((continuousAt_powerTwPsiA (lt_of_lt_of_le (lt_min hz₀ hz) hζ.1)).rpow_const
      (Or.inl (hΨ_all ζ hζ).ne')).continuousWithinAt
  have hF1 : DifferentiableAt ℝ F z :=
    (hasDerivAt_powerTwFA hK₀ hν hν1 hp hz hΨz).differentiableAt
  have hF2 : DifferentiableAt ℝ (deriv F) z := by
    have hev : deriv F =ᶠ[nhds z] fun z' ↦
        ((-(γ * ε / (ν + 1)) * z' + A₁ * z' ^ (-ν)) / K₀) *
          powerTwPsiA K₀ ν γ p ε A₁ A₂ z' ^ (1 / (2 * p + 1) - 1) := by
      filter_upwards [hev_pos] with z' ⟨hz', hΨ'⟩
      exact (hasDerivAt_powerTwFA hK₀ hν hν1 hp hz' hΨ').deriv
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact (((differentiableAt_id.const_mul _).add
      ((differentiableAt_id.rpow_const (Or.inl hz.ne')).const_mul A₁)).div_const K₀).mul
      ((hasDerivAt_powerTwPsiA hK₀ hν hν1 hz).differentiableAt.rpow_const (Or.inl hΨz.ne'))
  exact powerTw_solves_core hE₀ hz (Real.rpow_pos_of_pos hΨz _).ne' hF1 hF2
    (powerTwFA_solves_first hK₀ hν hν1 hp hz hΨz)
    (deriv_quadrature_eventuallyEq β E₀ B₁ B₂ hδ_pos hcont_ball hcont_uIcc.intervalIntegrable)

/-- Cylindrical travelling-wave quadrature `(powerTwFB, powerTwGBWith)` (`ν = 1`) solves
`RedOdeTwPower`, `SolvesThermoelasticDiv`, and `SolvesThermoelastic` for `z₀ > 0`, `z > 0`, and
`0 < powerTwPsiB` on `Set.uIcc z₀ z`. -/
theorem powerTwGBWith_solvesThermoelastic
    {C₀ K₀ E₀ γ ρ β p ε A₁ A₂ B₁ B₂ z₀ z t : ℝ}
    (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0) (hp : 2 * p + 1 ≠ 0)
    (hz₀ : 0 < z₀) (hz : 0 < z)
    (hΨ_all : ∀ ζ ∈ Set.uIcc z₀ z, 0 < powerTwPsiB K₀ γ p ε A₁ A₂ ζ) :
    let F := powerTwFB K₀ γ p ε A₁ A₂
    let G := powerTwGBWith K₀ E₀ γ β p ε A₁ A₂ B₁ B₂ z₀
    RedOdeTwPower K₀ E₀ 1 γ β p ε F G z ∧
    SolvesThermoelasticDiv (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p))
      (fun _ ↦ E₀) 1 γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t ∧
    SolvesThermoelastic (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p))
      (fun _ ↦ E₀) 1 γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t := by
  intro F G
  have hΨz : 0 < powerTwPsiB K₀ γ p ε A₁ A₂ z := hΨ_all z Set.right_mem_uIcc
  have hev_pos : ∀ᶠ z' in nhds z, 0 < z' ∧ 0 < powerTwPsiB K₀ γ p ε A₁ A₂ z' :=
    Filter.eventually_and.mpr ⟨eventually_gt_nhds hz,
      (continuousAt_powerTwPsiB hz).eventually (Ioi_mem_nhds hΨz)⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hev_pos
  have hcont_ball : ContinuousOn F (Metric.ball z δ) := fun ζ hζ ↦
    ((continuousAt_powerTwPsiB (hδ hζ).1).rpow_const (Or.inl (hδ hζ).2.ne')).continuousWithinAt
  have hcont_uIcc : ContinuousOn F (Set.uIcc z₀ z) := fun ζ hζ ↦
    ((continuousAt_powerTwPsiB (lt_of_lt_of_le (lt_min hz₀ hz) hζ.1)).rpow_const
      (Or.inl (hΨ_all ζ hζ).ne')).continuousWithinAt
  have hF1 : DifferentiableAt ℝ F z := (hasDerivAt_powerTwFB hK₀ hp hz hΨz).differentiableAt
  have hF2 : DifferentiableAt ℝ (deriv F) z := by
    have hev : deriv F =ᶠ[nhds z] fun z' ↦
        ((-(γ * ε / 2) * z' + A₁ * z'⁻¹) / K₀) *
          powerTwPsiB K₀ γ p ε A₁ A₂ z' ^ (1 / (2 * p + 1) - 1) := by
      filter_upwards [hev_pos] with z' ⟨hz', hΨ'⟩
      exact (hasDerivAt_powerTwFB hK₀ hp hz' hΨ').deriv
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact (((differentiableAt_id.const_mul _).add
      ((differentiableAt_inv hz.ne').const_mul A₁)).div_const K₀).mul
      ((hasDerivAt_powerTwPsiB hK₀ hz).differentiableAt.rpow_const (Or.inl hΨz.ne'))
  exact powerTw_solves_core hE₀ hz (Real.rpow_pos_of_pos hΨz _).ne' hF1 hF2
    (powerTwFB_solves_first hK₀ hp hz hΨz)
    (deriv_quadrature_eventuallyEq β E₀ B₁ B₂ hδ_pos hcont_ball hcont_uIcc.intervalIntegrable)

/-- Interior zero obstruction for cylindrical `powerTwPsiB`: when `0 < (2 * p + 1) * A₁ / K₀` and
`0 < powerTwPsiB ... z` at `0 < z`, `powerTwPsiB` vanishes at some `ζ₀ ∈ (0, z)`. -/
theorem powerTwPsiB_has_zero_of_pos_coeff {K₀ γ p ε A₁ A₂ z : ℝ}
    (hz : 0 < z) (hpos : 0 < (2 * p + 1) * A₁ / K₀)
    (hΨz : 0 < powerTwPsiB K₀ γ p ε A₁ A₂ z) :
    ∃ ζ₀ ∈ Set.Ioo 0 z, powerTwPsiB K₀ γ p ε A₁ A₂ ζ₀ = 0 := by
  have htend : Tendsto (powerTwPsiB K₀ γ p ε A₁ A₂) (𝓝[>] 0) atBot := by
    have h1_cont : ContinuousAt (fun ζ : ℝ ↦ A₂ - (2 * p + 1) * γ * ε / (4 * K₀) * ζ ^ 2) 0 :=
      continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))
    have h1_bdd : ∀ᶠ ζ : ℝ in 𝓝[>] 0, A₂ - (2 * p + 1) * γ * ε / (4 * K₀) * ζ ^ 2 ≤ A₂ + 1 := by
      have hnhds : ∀ᶠ ζ : ℝ in 𝓝 0, A₂ - (2 * p + 1) * γ * ε / (4 * K₀) * ζ ^ 2 < A₂ + 1 :=
        h1_cont.eventually (Iio_mem_nhds
          (by simp : A₂ - (2 * p + 1) * γ * ε / (4 * K₀) * 0 ^ 2 < A₂ + 1))
      have hw : ∀ᶠ ζ : ℝ in 𝓝[>] 0, A₂ - (2 * p + 1) * γ * ε / (4 * K₀) * ζ ^ 2 < A₂ + 1 :=
        nhdsWithin_le_nhds hnhds
      exact hw.mono fun _ h ↦ h.le
    have h2 : Tendsto (fun ζ : ℝ ↦ (2 * p + 1) * A₁ / K₀ * Real.log ζ) (𝓝[>] 0) atBot :=
      (tendsto_const_mul_atBot_of_pos hpos).mpr Real.tendsto_log_nhdsGT_zero
    exact tendsto_atBot_add_left_of_ge' _ (A₂ + 1) h1_bdd h2
  have hmem : ∀ᶠ ζ : ℝ in 𝓝[>] 0, 0 < ζ ∧ ζ < z ∧ powerTwPsiB K₀ γ p ε A₁ A₂ ζ < 0 := by
    have hgt0 : ∀ᶠ ζ : ℝ in 𝓝[>] 0, 0 < ζ := eventually_mem_nhdsWithin
    have hltz : ∀ᶠ ζ : ℝ in 𝓝[>] 0, ζ < z := nhdsWithin_le_nhds (Iio_mem_nhds hz)
    exact hgt0.and (hltz.and (htend.eventually_lt_atBot 0))
  obtain ⟨ζ₁, hζ₁_pos, hζ₁_lt, hΨ₁⟩ := hmem.exists
  have hcont : ContinuousOn (powerTwPsiB K₀ γ p ε A₁ A₂) (Icc ζ₁ z) := fun ζ hζ ↦
    (continuousAt_powerTwPsiB (lt_of_lt_of_le hζ₁_pos hζ.1)).continuousWithinAt
  obtain ⟨ζ₀, hζ₀_mem, hζ₀_eq⟩ :=
    intermediate_value_Icc hζ₁_lt.le hcont ⟨hΨ₁.le, hΨz.le⟩
  refine ⟨ζ₀, ⟨lt_of_lt_of_le hζ₁_pos hζ₀_mem.1, ?_⟩, hζ₀_eq⟩
  exact lt_of_le_of_ne hζ₀_mem.2 fun hEq ↦ hΨz.ne' (hEq ▸ hζ₀_eq)

end PowerTwQuadrature

/-! ### 2. Regular `A₁ = 0` Gauss Hypergeometric Solution and Prefactor Erratum -/
section HypergeometricSolution

/-- Repaired Gauss hypergeometric displacement profile for `A₁ = 0`:
`G(z) = (B₁ * z - β * A₂ ^ (1 / (2 * p + 1)) * z * ₂F₁(1/2, -1/(2p + 1); 3/2; λ z² / A₂)) / E₀
+ B₂`. -/
def powerTwGHyp (K₀ E₀ ν γ β p ε A₂ B₁ B₂ z : ℝ) : ℝ :=
  let lam := powerTwLambda K₀ ν γ p ε
  (B₁ * z - β * (A₂ ^ (1 / (2 * p + 1)) * z *
    ordinaryHypergeometric (1 / 2 : ℝ) (-(1 / (2 * p + 1))) (3 / 2) (lam * z ^ 2 / A₂))) / E₀ + B₂

/-- Printed hypergeometric prefactor in `main.tex:1900-1901`:
`A₂ ^ ((2 * p + 2) / (2 * p + 1)) / Real.sqrt (A₂ * lam)`. -/
def powerTwHypPrintedPrefactor (p A₂ lam : ℝ) : ℝ :=
  A₂ ^ ((2 * p + 2) / (2 * p + 1)) / Real.sqrt (A₂ * lam)

/-- Printed hypergeometric displacement formula `main.tex:1897-1910`. -/
def powerTwGHypPrinted (K₀ E₀ ν γ β p ε A₂ B₁ B₂ z : ℝ) : ℝ :=
  let lam := powerTwLambda K₀ ν γ p ε
  (B₁ * z - β * (powerTwHypPrintedPrefactor p A₂ lam * z *
    ordinaryHypergeometric (1 / 2 : ℝ) (-(1 / (2 * p + 1))) (3 / 2) (lam * z ^ 2 / A₂))) / E₀ + B₂

/-- Agreement between `powerTwGHyp` and the `z₀ = 0` quadrature `powerTwGAWith` on
`|λ z² / A₂| < 1`. -/
theorem powerTwGHyp_eq_GAWith_zero {K₀ E₀ ν γ β p ε A₂ B₁ B₂ z : ℝ}
    (hA₂ : 0 < A₂) (hz : |powerTwLambda K₀ ν γ p ε * z ^ 2 / A₂| < 1) :
    powerTwGHyp K₀ E₀ ν γ β p ε A₂ B₁ B₂ z =
      powerTwGAWith K₀ E₀ ν γ β p ε 0 A₂ B₁ B₂ 0 z := by
  let lam := powerTwLambda K₀ ν γ p ε
  have hball : ∀ ζ ∈ Set.uIcc 0 z, |lam * ζ ^ 2 / A₂| < 1 := by
    intro ζ hζ
    have hζ_abs : |ζ| ≤ |z| := by
      rcases le_total 0 z with h0z | hz0
      · rw [Set.uIcc_of_le h0z] at hζ
        rw [abs_of_nonneg hζ.1, abs_of_nonneg h0z]; exact hζ.2
      · rw [Set.uIcc_of_ge hz0] at hζ
        rw [abs_of_nonpos hζ.2, abs_of_nonpos hz0]; linarith [hζ.1]
    have hsq : ζ ^ 2 ≤ z ^ 2 := sq_le_sq.mpr hζ_abs
    have hid : ∀ x : ℝ, |lam * x ^ 2 / A₂| = |lam / A₂| * x ^ 2 := fun x ↦ by
      rw [← div_mul_eq_mul_div, abs_mul, abs_of_nonneg (sq_nonneg x)]
    calc |lam * ζ ^ 2 / A₂|
        = |lam / A₂| * ζ ^ 2 := hid ζ
      _ ≤ |lam / A₂| * z ^ 2 := mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
      _ = |lam * z ^ 2 / A₂| := (hid z).symm
      _ < 1 := hz
  have hint_eq : ∫ ζ in (0 : ℝ)..z, powerTwFA K₀ ν γ p ε 0 A₂ ζ =
      ∫ ζ in (0 : ℝ)..z, (A₂ - lam * ζ ^ 2) ^ (1 / (2 * p + 1)) := by
    refine intervalIntegral.integral_congr fun ζ _ ↦ ?_
    simp [powerTwFA, powerTwPsiA_at_A1_zero, lam]
  rw [powerTwGAWith, hint_eq, Real.integral_sub_mul_sq_rpow (1 / (2 * p + 1)) lam hA₂ hball]
  simp [powerTwGHyp, lam, mul_assoc]

theorem hasDerivAt_powerTwGHyp {K₀ E₀ ν γ β p ε A₂ B₁ B₂ z : ℝ}
    (hA₂ : 0 < A₂) (hz : |powerTwLambda K₀ ν γ p ε * z ^ 2 / A₂| < 1) :
    HasDerivAt (powerTwGHyp K₀ E₀ ν γ β p ε A₂ B₁ B₂)
      ((B₁ - β * powerTwFA K₀ ν γ p ε 0 A₂ z) / E₀) z := by
  have hhyp := Real.hasDerivAt_rpow_mul_ordinaryHypergeometric_sub_sq
    (α := 1 / (2 * p + 1)) hA₂ hz
  have hlin : HasDerivAt (fun y : ℝ ↦ B₁ * y) B₁ z := by
    simpa using (hasDerivAt_id z).const_mul B₁
  refine (((hlin.sub (hhyp.const_mul β)).div_const E₀).add_const B₂).congr_deriv ?_
  simp [powerTwFA, powerTwPsiA_at_A1_zero]

/-- Regular hypergeometric pair `(powerTwFA ... 0 A₂, powerTwGHyp)` solves `RedOdeTwPower`,
`SolvesThermoelasticDiv`, and `SolvesThermoelastic` on `0 < z`, `0 < A₂`, and
`|λ z² / A₂| < 1` for arbitrary `ν ≠ -1` (both `ν ≠ 1` and `ν = 1`). -/
theorem powerTwGHyp_solvesThermoelastic
    {C₀ K₀ E₀ ν γ ρ β p ε A₂ B₁ B₂ z t : ℝ}
    (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0) (hν1 : ν + 1 ≠ 0) (hp : 2 * p + 1 ≠ 0)
    (hz_pos : 0 < z) (hA₂ : 0 < A₂)
    (hz : |powerTwLambda K₀ ν γ p ε * z ^ 2 / A₂| < 1) :
    let F := powerTwFA K₀ ν γ p ε 0 A₂
    let G := powerTwGHyp K₀ E₀ ν γ β p ε A₂ B₁ B₂
    RedOdeTwPower K₀ E₀ ν γ β p ε F G z ∧
    SolvesThermoelasticDiv (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p))
      (fun _ ↦ E₀) ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t ∧
    SolvesThermoelastic (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p))
      (fun _ ↦ E₀) ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t := by
  intro F G
  have hΨ : 0 < powerTwPsiA K₀ ν γ p ε 0 A₂ z := by
    rw [powerTwPsiA_at_A1_zero]
    have hlt := (abs_lt.mp hz).2
    have hmul : powerTwLambda K₀ ν γ p ε * z ^ 2 < A₂ := (div_lt_one hA₂).mp hlt
    linarith
  have hcont_ball : ContinuousAt (fun z' : ℝ ↦ |powerTwLambda K₀ ν γ p ε * z' ^ 2 / A₂|) z :=
    ((continuousAt_const.mul (continuousAt_id.pow 2)).div_const A₂).abs
  have hev_ball : ∀ᶠ z' in nhds z, |powerTwLambda K₀ ν γ p ε * z' ^ 2 / A₂| < 1 :=
    hcont_ball.eventually (Iio_mem_nhds hz)
  have hev_Ψ : ∀ᶠ z' in nhds z, 0 < powerTwPsiA K₀ ν γ p ε 0 A₂ z' :=
    (hasDerivAt_powerTwPsiA_at_A1_zero hK₀ hν1).continuousAt.eventually (Ioi_mem_nhds hΨ)
  have hF1 : DifferentiableAt ℝ F z :=
    (hasDerivAt_powerTwFA_at_A1_zero hK₀ hν1 hp hΨ).differentiableAt
  have hF2 : DifferentiableAt ℝ (deriv F) z := by
    have hev : deriv F =ᶠ[nhds z] fun z' ↦
        (-(γ * ε / (ν + 1)) * z' / K₀) *
          powerTwPsiA K₀ ν γ p ε 0 A₂ z' ^ (1 / (2 * p + 1) - 1) := by
      filter_upwards [hev_Ψ] with z' hΨ'
      exact (hasDerivAt_powerTwFA_at_A1_zero hK₀ hν1 hp hΨ').deriv
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact ((differentiableAt_id.const_mul _).div_const K₀).mul
      ((hasDerivAt_powerTwPsiA_at_A1_zero hK₀ hν1).differentiableAt.rpow_const (Or.inl hΨ.ne'))
  have hev_G : deriv G =ᶠ[nhds z] fun z' ↦ (B₁ - β * F z') / E₀ := by
    filter_upwards [hev_ball] with z' hz'
    exact (hasDerivAt_powerTwGHyp hA₂ hz').deriv
  exact powerTw_solves_core hE₀ hz_pos (Real.rpow_pos_of_pos hΨ _).ne' hF1 hF2
    (powerTwFA_at_A1_zero_solves_first hK₀ hν1 hp hz_pos hΨ) hev_G

/-- For `0 < A₂`, `0 < lam`, and `2 * p + 1 ≠ 0`, the printed hypergeometric prefactor
`A₂^((2p + 2)/(2p + 1)) / √(A₂ * lam)` equals the true prefactor `A₂^(1/(2p + 1))` iff `A₂ = lam`.
-/
theorem powerTwHypPrintedPrefactor_eq_true_iff {p A₂ lam : ℝ}
    (hp : 2 * p + 1 ≠ 0) (hA₂ : 0 < A₂) (hlam : 0 < lam) :
    powerTwHypPrintedPrefactor p A₂ lam = A₂ ^ (1 / (2 * p + 1)) ↔ A₂ = lam := by
  have hexp : (2 * p + 2) / (2 * p + 1) = 1 / (2 * p + 1) + 1 := by field_simp [hp]; ring
  have hsqrt_pos : 0 < Real.sqrt (A₂ * lam) := Real.sqrt_pos.mpr (mul_pos hA₂ hlam)
  have hAp_pos : 0 < A₂ ^ (1 / (2 * p + 1)) := Real.rpow_pos_of_pos hA₂ _
  rw [powerTwHypPrintedPrefactor, hexp, Real.rpow_add hA₂, Real.rpow_one,
    div_eq_iff hsqrt_pos.ne']
  constructor <;> intro h
  · have hA_eq : A₂ = Real.sqrt (A₂ * lam) := mul_left_cancel₀ hAp_pos.ne' (by linarith)
    have hsq := congrArg (· ^ 2) hA_eq
    rw [Real.sq_sqrt (mul_pos hA₂ hlam).le] at hsq
    exact mul_left_cancel₀ hA₂.ne' (by linarith)
  · subst h
    rw [Real.sqrt_mul_self hA₂.le]

/-- Concrete counterexample for `main.tex:1900-1901`: at `p = 0, K₀ = 1, E₀ = 1, ν = 0, γ = 2,
β = 1, ε = 1, A₂ = 4, B₁ = 0, B₂ = 0` (so `λ = 1 ≠ A₂` and `|λ z² / A₂| = 1/4 < 1` at `z = 1`),
the printed hypergeometric formula `powerTwGHypPrinted` violates `RedOdeTwPower` at `z = 1`. -/
theorem powerTwGHypPrinted_fails_redOde :
    ¬ RedOdeTwPower 1 1 0 2 1 0 1 (powerTwFA 1 0 2 0 1 0 4)
        (powerTwGHypPrinted 1 1 0 2 1 0 1 4 0 0) 1 := by
  intro hode
  have hlam : powerTwLambda 1 0 2 0 1 = 1 := by simp [powerTwLambda]
  have hpre : powerTwHypPrintedPrefactor 0 4 1 = 8 := by
    rw [powerTwHypPrintedPrefactor, show ((2 * (0 : ℝ) + 2) / (2 * 0 + 1)) = 2 by norm_num,
      Real.rpow_two, show (4 : ℝ) * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hG_eq : powerTwGHypPrinted 1 1 0 2 1 0 1 4 0 0 =
      fun z : ℝ ↦ -8 * z + (2 / 3 : ℝ) * z ^ 3 := by
    ext z
    simp only [powerTwGHypPrinted, hlam, hpre, zero_mul, add_zero, div_one, zero_sub]
    rw [show (1 / (2 * (0 : ℝ) + 1)) = 1 by norm_num,
      Real.ordinaryHypergeometric_half_neg_one_three_halves]
    ring
  have hF_eq : powerTwFA 1 0 2 0 1 0 4 = fun z : ℝ ↦ 4 - z ^ 2 := by
    ext z; simp [powerTwFA, powerTwPsiA]
  have h2 := (redOdeTwPower_iff 1 1 0 2 1 0 1 _ _ 1).mp hode |>.2
  rw [hG_eq, hF_eq] at h2
  have hdF : deriv (fun z : ℝ ↦ 4 - z ^ 2) 1 = -2 := by
    have hd : HasDerivAt (fun z : ℝ ↦ 4 - z ^ 2) (0 - ↑2 * (1 : ℝ) ^ (2 - 1)) 1 :=
      (hasDerivAt_const (1 : ℝ) (4 : ℝ)).sub (hasDerivAt_pow 2 (1 : ℝ))
    rw [hd.deriv]; norm_num
  have hd2G : deriv (deriv (fun z : ℝ ↦ -8 * z + (2 / 3 : ℝ) * z ^ 3)) 1 = 4 := by
    have hd1 : deriv (fun z : ℝ ↦ -8 * z + (2 / 3 : ℝ) * z ^ 3) =
        fun z : ℝ ↦ -8 + 2 * z ^ 2 := by
      ext y
      have h : HasDerivAt (fun z : ℝ ↦ -8 * z + (2 / 3 : ℝ) * z ^ 3)
          (-8 * 1 + 2 / 3 * (↑3 * y ^ (3 - 1))) y :=
        ((hasDerivAt_id y).const_mul (-8 : ℝ)).add
          ((hasDerivAt_pow 3 y).const_mul (2 / 3 : ℝ))
      rw [h.deriv]; norm_num; ring
    rw [hd1]
    have h : HasDerivAt (fun z : ℝ ↦ -8 + 2 * z ^ 2) (0 + 2 * (↑2 * (1 : ℝ) ^ (2 - 1))) 1 :=
      (hasDerivAt_const (1 : ℝ) (-8 : ℝ)).add ((hasDerivAt_pow 2 (1 : ℝ)).const_mul 2)
    rw [h.deriv]; norm_num
  rw [hdF, hd2G] at h2
  norm_num at h2

end HypergeometricSolution

/-! ### 3. Special Cases `p = 0`, `p = 1`, and Isothermal Limit `p → ∞` -/
section SpecialCasesAndLimits

/-- Linear-heat (`p = 0`) temperature profile `F(z) = A₂ - λ₀ z²` (`main.tex:1920`). -/
def powerTwF0 (K₀ ν γ ε A₂ z : ℝ) : ℝ :=
  A₂ - (γ * ε / (2 * K₀ * (ν + 1))) * z ^ 2

/-- Linear-heat (`p = 0`) cubic polynomial displacement profile `G(z)` (`main.tex:1937-1945`). -/
def powerTwG0 (K₀ E₀ ν γ β ε A₂ B₁ B₂ z : ℝ) : ℝ :=
  ((B₁ - β * A₂) * z + (β * (γ * ε / (2 * K₀ * (ν + 1))) / 3) * z ^ 3) / E₀ + B₂

/-- At `p = 0` and `A₂ ≠ 0`, `powerTwGHyp` reduces everywhere to the cubic polynomial
`powerTwG0` via `₂F₁(1/2, -1; 3/2; w) = 1 - w / 3`. -/
theorem powerTwGHyp_at_zero_eq_G0 {K₀ E₀ ν γ β ε A₂ B₁ B₂ : ℝ} (hA₂ : A₂ ≠ 0) (z : ℝ) :
    powerTwGHyp K₀ E₀ ν γ β 0 ε A₂ B₁ B₂ z = powerTwG0 K₀ E₀ ν γ β ε A₂ B₁ B₂ z := by
  simp only [powerTwGHyp, powerTwG0, powerTwLambda]
  rw [show (1 / (2 * (0 : ℝ) + 1)) = 1 by norm_num, Real.rpow_one,
    Real.ordinaryHypergeometric_half_neg_one_three_halves]
  have h1 : (2 * (0 : ℝ) + 1) * γ * ε / (2 * K₀ * (ν + 1)) = γ * ε / (2 * K₀ * (ν + 1)) := by ring
  rw [h1]
  field_simp [hA₂]; ring

/-- For `p = 0`, `(powerTwF0, powerTwG0)` solves `RedOdeTwPower`, `SolvesThermoelasticDiv`, and
`SolvesThermoelastic` globally on `0 < z` with `powerTwF0 ... z ≠ 0` (without any `|λ₀ z² / A₂| < 1`
restriction). -/
theorem powerTwP0_solvesThermoelastic
    {C₀ K₀ E₀ ν γ ρ β ε A₂ B₁ B₂ z t : ℝ}
    (hK₀ : K₀ ≠ 0) (hE₀ : E₀ ≠ 0) (hν1 : ν + 1 ≠ 0)
    (hz : 0 < z) (hFz : powerTwF0 K₀ ν γ ε A₂ z ≠ 0) :
    let F := powerTwF0 K₀ ν γ ε A₂
    let G := powerTwG0 K₀ E₀ ν γ β ε A₂ B₁ B₂
    RedOdeTwPower K₀ E₀ ν γ β 0 ε F G z ∧
    SolvesThermoelasticDiv (powerConstitutive C₀ 0) (powerConstitutive K₀ 0)
      (fun _ ↦ E₀) ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t ∧
    SolvesThermoelastic (powerConstitutive C₀ 0) (powerConstitutive K₀ 0)
      (fun _ ↦ E₀) ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t := by
  intro F G
  set lam₀ : ℝ := γ * ε / (2 * K₀ * (ν + 1))
  have hdF : ∀ y : ℝ, HasDerivAt F (-2 * lam₀ * y) y := fun y ↦ by
    refine ((hasDerivAt_const y A₂).sub ((hasDerivAt_pow 2 y).const_mul lam₀)).congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  have hF1 : DifferentiableAt ℝ F z := (hdF z).differentiableAt
  have hF2 : DifferentiableAt ℝ (deriv F) z := by
    have heq : deriv F = fun y ↦ -2 * lam₀ * y := funext fun y ↦ (hdF y).deriv
    rw [heq]; exact differentiableAt_id.const_mul _
  have hfirst : (z ^ ν)⁻¹ * deriv (fun z' ↦ K₀ * F z' ^ (2 * (0 : ℝ)) * z' ^ ν *
      deriv F z') z + γ * ε = 0 := by
    have hev : (fun z' : ℝ ↦ K₀ * F z' ^ (2 * (0 : ℝ)) * z' ^ ν * deriv F z') =ᶠ[nhds z]
        fun z' ↦ -(γ * ε / (ν + 1)) * z' ^ (ν + 1) := by
      filter_upwards [Ioi_mem_nhds hz] with z' hz'
      rw [mul_zero, Real.rpow_zero, mul_one, (hdF z').deriv]
      have hzs : z' ^ ν * z' = z' ^ (ν + 1) := by rw [Real.rpow_add hz', Real.rpow_one]
      calc K₀ * z' ^ ν * (-2 * lam₀ * z') = (-2 * K₀ * lam₀) * (z' ^ ν * z') := by ring
        _ = -(γ * ε / (ν + 1)) * z' ^ (ν + 1) := by
            rw [hzs]; dsimp [lam₀]; field_simp [hK₀, hν1]
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun z' : ℝ ↦ -(γ * ε / (ν + 1)) * z' ^ (ν + 1)) (-(γ * ε) * z ^ ν) z := by
      refine ((Real.hasDerivAt_rpow_const (p := ν + 1) (Or.inl hz.ne')).const_mul
        (-(γ * ε / (ν + 1)))).congr_deriv ?_
      rw [add_sub_cancel_right]; field_simp [hν1]
    rw [hd.deriv]
    have hzn : z ^ ν ≠ 0 := (Real.rpow_pos_of_pos hz ν).ne'
    field_simp [hzn]; ring
  have hdG : ∀ y : ℝ, HasDerivAt G ((B₁ - β * F y) / E₀) y := fun y ↦ by
    have h1 := ((hasDerivAt_id y).const_mul (B₁ - β * A₂)).add
      ((hasDerivAt_pow 3 y).const_mul (β * lam₀ / 3))
    refine ((h1.div_const E₀).add_const B₂).congr_deriv ?_
    simp only [Nat.cast_ofNat, F, powerTwF0, lam₀]; ring
  have hev_G : deriv G =ᶠ[nhds z] fun z' ↦ (B₁ - β * F z') / E₀ :=
    .of_forall fun y ↦ (hdG y).deriv
  simpa using powerTw_solves_core (C₀ := C₀) (p := 0) (ρ := ρ) (t := t)
    hE₀ hz hFz hF1 hF2 hfirst hev_G

/-- Exact odd power-series expansion of the `p = 1` hypergeometric displacement term on
`|λ z² / A₂| < 1`:
`z * ₂F₁(1/2, -1/3; 3/2; λ z² / A₂) = ∑' n, (-1/3)_n / ((2n + 1) n!) * (λ / A₂)^n * z^(2n + 1)`.
-/
theorem powerTwG1_hasSum {K₀ ν γ ε A₂ z : ℝ}
    (hz : |powerTwLambda K₀ ν γ 1 ε * z ^ 2 / A₂| < 1) :
    let lam := powerTwLambda K₀ ν γ 1 ε
    HasSum
      (fun n : ℕ ↦
        (ascPochhammer ℝ n).eval (-(1 / 3 : ℝ)) /
          ((2 * (n : ℝ) + 1) * (n ! : ℝ)) * (lam / A₂) ^ n * z ^ (2 * n + 1))
      (z * ordinaryHypergeometric (1 / 2 : ℝ) (-(1 / 3 : ℝ)) (3 / 2) (lam * z ^ 2 / A₂)) := by
  intro lam
  have hsum := Real.hasSum_mul_ordinaryHypergeometric_half_three_halves (1 / 3 : ℝ)
    (lam / A₂) (z := z) (by simpa only [div_mul_eq_mul_div] using hz)
  simpa only [div_mul_eq_mul_div] using hsum

/-- Exact leading Taylor coefficients of `₂F₁(1/2, -1/3; 3/2; w)` at `n = 0, 1, 2` are
`1`, `-1 / 9`, and `-1 / 45`, refuting the printed coefficients `-1 / 5` and `-1 / 40` in
`main.tex:2001-2003`. -/
theorem powerTwG1_printed_series_erratum :
    ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (-(1 / 3 : ℝ)) (3 / 2) 0 = 1 ∧
    ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (-(1 / 3 : ℝ)) (3 / 2) 1 = -(1 / 9 : ℝ) ∧
    ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (-(1 / 3 : ℝ)) (3 / 2) 2 = -(1 / 45 : ℝ) ∧
    (-(1 / 9 : ℝ) ≠ -(1 / 5 : ℝ) ∧ -(1 / 45 : ℝ) ≠ -(1 / 40 : ℝ)) := by
  rw [Real.ordinaryHypergeometricCoefficient_half_three_halves_zero,
    Real.ordinaryHypergeometricCoefficient_half_three_halves_one,
    Real.ordinaryHypergeometricCoefficient_half_three_halves_two]
  norm_num

/-- Fixed-`λ` temperature profile `(A₂ - lam * z ^ 2) ^ (1 / (2 * p + 1))` studied in the
isothermal `p → ∞` limit (`main.tex:2018-2025`). -/
def powerTwIsothermalF (A₂ lam p z : ℝ) : ℝ :=
  (A₂ - lam * z ^ 2) ^ (1 / (2 * p + 1))

/-- Fixed-`λ` displacement profile `(B₁ * z - β * ∫ ζ in 0..z, (A₂ - lam * ζ ^ 2)^(1/(2p+1))) / E₀
+ B₂` studied in the isothermal `p → ∞` limit (`main.tex:2026-2053`). -/
def powerTwIsothermalG (E₀ β A₂ lam B₁ B₂ p z : ℝ) : ℝ :=
  (B₁ * z - β * ∫ ζ in (0 : ℝ)..z, powerTwIsothermalF A₂ lam p ζ) / E₀ + B₂

/-- Pointwise isothermal limit `powerTwIsothermalF A₂ lam p z → 1` as `p → ∞` when
`lam * z ^ 2 < A₂`. -/
theorem powerTwIsothermalF_tendsto_one {A₂ lam z : ℝ} (hz : lam * z ^ 2 < A₂) :
    Tendsto (fun p : ℝ ↦ powerTwIsothermalF A₂ lam p z) atTop (𝓝 1) := by
  have hbase_pos : 0 < A₂ - lam * z ^ 2 := sub_pos.mpr hz
  have hexp : Tendsto (fun p : ℝ ↦ 1 / (2 * p + 1)) atTop (𝓝 0) := by
    have hat : Tendsto (fun p : ℝ ↦ 2 * p + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 (tendsto_id.const_mul_atTop (by norm_num))
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hat
  have hrpow := Tendsto.rpow tendsto_const_nhds hexp (Or.inl hbase_pos.ne')
  simpa [powerTwIsothermalF] using hrpow

/-- Dominated-convergence isothermal limit `powerTwIsothermalG E₀ β A₂ lam B₁ B₂ p z →
(B₁ - β) / E₀ * z + B₂` as `p → ∞` when `lam * ζ ^ 2 < A₂` throughout `Set.uIcc 0 z`. -/
theorem powerTwIsothermalG_tendsto_linear {E₀ β A₂ lam B₁ B₂ z : ℝ}
    (hpos_all : ∀ ζ ∈ Set.uIcc 0 z, lam * ζ ^ 2 < A₂) :
    Tendsto (fun p : ℝ ↦ powerTwIsothermalG E₀ β A₂ lam B₁ B₂ p z) atTop
      (𝓝 (((B₁ - β) / E₀) * z + B₂)) := by
  let M : ℝ := max 1 (A₂ + |lam| * z ^ 2)
  have hint_lim : Tendsto (fun p : ℝ ↦ ∫ ζ in (0 : ℝ)..z, powerTwIsothermalF A₂ lam p ζ)
      atTop (𝓝 (∫ _ in (0 : ℝ)..z, (1 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p _
      have hcont : ContinuousOn (powerTwIsothermalF A₂ lam p) (Set.uIcc 0 z) := by
        refine ContinuousOn.rpow_const ?_ fun ζ hζ ↦ Or.inl (sub_pos.mpr (hpos_all ζ hζ)).ne'
        exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))
      exact (hcont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with p hp
      refine .of_forall fun ζ hζ ↦ ?_
      have hζ_cc : ζ ∈ Set.uIcc 0 z := uIoc_subset_uIcc hζ
      have hbase_pos : 0 < A₂ - lam * ζ ^ 2 := sub_pos.mpr (hpos_all ζ hζ_cc)
      have hexp_nonneg : 0 ≤ 1 / (2 * p + 1) := by positivity
      have hexp_le_one : 1 / (2 * p + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      rw [powerTwIsothermalF, Real.norm_of_nonneg (Real.rpow_nonneg hbase_pos.le _)]
      rcases le_or_gt (A₂ - lam * ζ ^ 2) 1 with hle1 | hgt1
      · calc (A₂ - lam * ζ ^ 2) ^ (1 / (2 * p + 1))
            ≤ 1 ^ (1 / (2 * p + 1)) := Real.rpow_le_rpow hbase_pos.le hle1 hexp_nonneg
          _ = 1 := Real.one_rpow _
          _ ≤ M := le_max_left _ _
      · have hζ_abs : |ζ| ≤ |z| := by
          rcases le_total 0 z with h0z | hz0
          · rw [Set.uIcc_of_le h0z] at hζ_cc
            rw [abs_of_nonneg hζ_cc.1, abs_of_nonneg h0z]; exact hζ_cc.2
          · rw [Set.uIcc_of_ge hz0] at hζ_cc
            rw [abs_of_nonpos hζ_cc.2, abs_of_nonpos hz0]; linarith [hζ_cc.1]
        have hsq : ζ ^ 2 ≤ z ^ 2 := sq_le_sq.mpr hζ_abs
        have hlam_bound : -(lam * ζ ^ 2) ≤ |lam| * z ^ 2 := by
          calc -(lam * ζ ^ 2) ≤ |lam * ζ ^ 2| := neg_le_abs _
            _ = |lam| * ζ ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg ζ)]
            _ ≤ |lam| * z ^ 2 := mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
        calc (A₂ - lam * ζ ^ 2) ^ (1 / (2 * p + 1))
            ≤ (A₂ - lam * ζ ^ 2) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hgt1.le hexp_le_one
          _ = A₂ - lam * ζ ^ 2 := Real.rpow_one _
          _ ≤ A₂ + |lam| * z ^ 2 := by linarith
          _ ≤ M := le_max_right _ _
    · exact .of_forall fun ζ hζ ↦ powerTwIsothermalF_tendsto_one (hpos_all ζ (uIoc_subset_uIcc hζ))
  have hint_val : ∫ _ in (0 : ℝ)..z, (1 : ℝ) = z := by simp
  rw [hint_val] at hint_lim
  have hfull : Tendsto (fun p : ℝ ↦ powerTwIsothermalG E₀ β A₂ lam B₁ B₂ p z) atTop
      (𝓝 ((B₁ * z - β * z) / E₀ + B₂)) :=
    (((tendsto_const_nhds (x := B₁ * z)).sub
      (hint_lim.const_mul β)).div_const E₀).add tendsto_const_nhds
  have heq : (B₁ * z - β * z) / E₀ + B₂ = ((B₁ - β) / E₀) * z + B₂ := by ring
  rwa [← heq]

/-- The isothermal limiting state `u(z, t) = 1`, `w(z, t) = ε t + ((B₁ - β) / E₀) z + B₂` solves
`SolvesThermoelastic` (and `SolvesThermoelasticDiv`) iff `γ * ε = 0`, matching the asymptotic decay
`γ_p * ε = 2 * K₀ * (ν + 1) * lam / (2 * p + 1) → 0` when `lam` is held fixed as `p → ∞`. -/
theorem powerTwIsothermalLimit_solvesThermoelastic_iff
    {C K : ℝ → ℝ} {E₀ ν γ ρ β ε B₁ B₂ z t : ℝ} :
    SolvesThermoelastic C K (fun _ ↦ E₀) ν γ ρ β
      (fun _ _ ↦ 1) (fun z' t' ↦ ε * t' + (((B₁ - β) / E₀) * z' + B₂)) z t ↔
      γ * ε = 0 := by
  rw [solvesThermoelastic_iff]
  have hwt : deriv (fun t' ↦ ε * t' + (((B₁ - β) / E₀) * z + B₂)) t = ε := by
    have hd : HasDerivAt (fun t' ↦ ε * t' + (((B₁ - β) / E₀) * z + B₂)) (ε * 1 + 0) t :=
      ((hasDerivAt_id t).const_mul ε).add (hasDerivAt_const t (((B₁ - β) / E₀) * z + B₂))
    rw [hd.deriv]; ring
  have hwtt : deriv (fun t' ↦ deriv (fun t'' ↦ ε * t'' + (((B₁ - β) / E₀) * z + B₂)) t') t = 0 := by
    have heq : (fun t' ↦ deriv (fun t'' ↦ ε * t'' + (((B₁ - β) / E₀) * z + B₂)) t') =
        fun _ ↦ ε := by
      ext t'
      have hd : HasDerivAt (fun t'' ↦ ε * t'' + (((B₁ - β) / E₀) * z + B₂)) (ε * 1 + 0) t' :=
        ((hasDerivAt_id t').const_mul ε).add (hasDerivAt_const t' (((B₁ - β) / E₀) * z + B₂))
      rw [hd.deriv]; ring
    rw [heq, deriv_const']
  have hwzz : deriv (fun z' ↦ deriv (fun z'' ↦ ε * t + (((B₁ - β) / E₀) * z'' + B₂)) z') z = 0 := by
    have heq : (fun z' ↦ deriv (fun z'' ↦ ε * t + (((B₁ - β) / E₀) * z'' + B₂)) z') =
        fun _ ↦ (B₁ - β) / E₀ := by
      ext z'
      have hd : HasDerivAt (fun z'' ↦ ε * t + (((B₁ - β) / E₀) * z'' + B₂))
          (0 + ((B₁ - β) / E₀ * 1 + 0)) z' :=
        (hasDerivAt_const z' (ε * t)).add
          (((hasDerivAt_id z').const_mul ((B₁ - β) / E₀)).add (hasDerivAt_const z' B₂))
      rw [hd.deriv]; ring
    rw [heq, deriv_const']
  simp only [deriv_const', mul_zero, zero_mul, sq, zero_add, add_zero, hwt, hwtt, hwzz, and_true]
  exact eq_comm

end SpecialCasesAndLimits

end Papers.arxiv_2607_02534
