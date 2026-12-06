module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar E. Ortiz, Javier Peraza, "Periodic
   Analogs of Multiple Black Holes Solutions", arXiv:2602.22501 (v1),
   https://arxiv.org/abs/2602.22501v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22501.AsymptoticsAndMass
public import Papers.arxiv_2602_22501.PeriodicTwoHorizon

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Joint Non-Vacuity Witness for the Periodic Smarr Formula

Proves that the explicit static two-horizon periodic Weyl solution
`(periodicTwoHorizonSigma, 0, periodicTwoHorizonQ, 0)` on `periodicHorizonsTwoWitness` jointly
satisfies every hypothesis of `smarr_formula_of_periodic_data` and `smarr_formula_of_const`
(including constant surface gravity along each horizon and dominated-convergence bounds).

## Main declarations

* `Papers.arxiv_2602_22501.periodicTwoHorizonGammaH_const_left`,
  `periodicTwoHorizonGammaH_eq_const`: constancy of the horizon conformal factor $\gamma_H$ on
  the open horizons `(-3, -1)` and `(1, 3)` with identical value $\gamma_H(0, -2)$.
* `Papers.arxiv_2602_22501.periodicTwoHorizonSigma_rho_partialRho_bound`: uniform dominated bound
  for `|ρ * partialRho periodicTwoHorizonSigma (ρ, z)|` across the full period `[-4, 4]`.
* `Papers.arxiv_2602_22501.smarr_formula_nonvacuity`: joint non-vacuity witness for
  `smarr_formula_of_periodic_data` and `smarr_formula_of_const` yielding `M = 2`.

## Source correspondence

* `double_periodic_Kerr.tex:376-395` (`Eq. (28)`): Smarr identity and constant horizon surface
  gravity instantiated on the static periodic two-horizon solution (`Eq. (38)`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_22501

open Filter MeasureTheory Set TauCeti.PDE
open scoped Interval Topology

/-! ### 1. Constancy of the Horizon Limit `γ_H` and Uniform `ρ ∂_ρ σ` Bound -/

section SmarrWitnessHelpers

/-- On `H₀ = (-3, -1)`, `periodicTwoHorizonGammaH 0 z` is constant and equals
`periodicTwoHorizonGammaH 0 (-2)`. -/
theorem periodicTwoHorizonGammaH_const_left {z : ℝ} (hz : z ∈ Ioo (-3 : ℝ) (-1)) :
    periodicTwoHorizonGammaH 0 z = periodicTwoHorizonGammaH 0 (-2) := by
  let a : ℝ := min z (-2)
  let b : ℝ := max z (-2)
  have ha : -3 < a := lt_min hz.1 (by norm_num)
  have hb : b < -1 := max_lt hz.2 (by norm_num)
  have hab : a ≤ b := min_le_max
  obtain ⟨C, _, hbd⟩ := horizon_periodicTwoHorizonSigma_bounds_Icc ha hab hb
  have hdiff_le : ∀ ρ ∈ Ioc (0 : ℝ) 1,
      |wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (ρ, z) -
          wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (ρ, -2)| ≤
        ((C ^ 2 / 2) * |z - (-2)|) * ρ ^ 2 := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hρ.1
    let g : ℝ → ℝ := fun w ↦ wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (ρ, w)
    let g' : ℝ → ℝ := fun w ↦
      (ρ / 2) * partialZ periodicTwoHorizonSigma (ρ, w) *
        (partialRho periodicTwoHorizonSigma (ρ, w) + 2 / ρ)
    have hderiv : ∀ w ∈ Icc a b, HasDerivAt g (g' w) w := fun w _ ↦ by
      have hp : (ρ, w) ∈ meridionalHalfPlane := hρ0
      have hdq := (contDiffOn_periodicTwoHorizonQ.differentiableAt_snd
        isOpen_meridionalHalfPlane (by norm_num) hp).hasDerivAt
      have hdσ := (contDiffOn_periodicTwoHorizonSigma.differentiableAt_snd
        isOpen_meridionalHalfPlane (by norm_num) hp).hasDerivAt
      have hquad := ((isQQuadratureOn_def _ _ _ _).mp
        isQQuadratureOn_periodicTwoHorizonQ (ρ, w) hp).2
      rw [partialZ_def] at hquad
      have hq_eq : deriv (fun y ↦ periodicTwoHorizonQ (ρ, y)) w =
          (ρ / 2) * partialZ periodicTwoHorizonSigma (ρ, w) *
            partialRho periodicTwoHorizonSigma (ρ, w) := by
        rw [hquad, qOneFormZ_def]
        have h0r : partialRho (0 : ℝ × ℝ → ℝ) (ρ, w) = 0 := by rw [partialRho_def]; simp
        have h0z : partialZ (0 : ℝ × ℝ → ℝ) (ρ, w) = 0 := by rw [partialZ_def]; simp
        dsimp only
        rw [h0r, h0z]
        ring
      have heq_fn : g = fun y ↦
          periodicTwoHorizonQ (ρ, y) + Real.log ρ + periodicTwoHorizonSigma (ρ, y) :=
        funext fun y ↦ wlpGamma_def _ _ (ρ, y)
      rw [heq_fn]
      refine ((hdq.add_const (Real.log ρ)).fun_add hdσ).congr_deriv ?_
      rw [hq_eq, ← partialZ_def]
      dsimp [g']
      field_simp [hρ0.ne']
    have hnorm : ∀ w ∈ Icc a b, ‖deriv g w‖ ≤ (C ^ 2 / 2) * ρ ^ 2 := fun w hw ↦ by
      rw [(hderiv w hw).deriv]
      have hw_bd := hbd ρ hρ w hw
      rw [Real.norm_eq_abs]
      dsimp [g']
      rw [abs_mul, abs_mul, abs_of_pos (half_pos hρ0)]
      calc (ρ / 2) * |partialZ periodicTwoHorizonSigma (ρ, w)| *
            |partialRho periodicTwoHorizonSigma (ρ, w) + 2 / ρ|
          ≤ (ρ / 2) * C * (C * ρ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw_bd.2 (half_pos hρ0).le) hw_bd.1
              (abs_nonneg _) (by positivity)
        _ = (C ^ 2 / 2) * ρ ^ 2 := by ring
    have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ (hderiv w hw).differentiableAt) hnorm
      (show (-2 : ℝ) ∈ Icc a b from ⟨min_le_right _ _, le_max_right _ _⟩)
      (show z ∈ Icc a b from ⟨min_le_left _ _, le_max_left _ _⟩)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    calc |g z - g (-2)|
        ≤ (C ^ 2 / 2) * ρ ^ 2 * |z - (-2)| := hmvt
      _ = ((C ^ 2 / 2) * |z - (-2)|) * ρ ^ 2 := by ring
  have hpole := periodicHorizons_two_witness_poles
  have hlim_z : Tendsto (fun ρ ↦ wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (ρ, z))
      (𝓝[>] 0) (𝓝 (periodicTwoHorizonGammaH 0 z)) :=
    tendsto_wlpGamma_periodicTwoHorizon 0 (by rw [hpole.1, hpole.2.1]; exact hz)
  have hlim_neg2 : Tendsto
      (fun ρ ↦ wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (ρ, -2))
      (𝓝[>] 0) (𝓝 (periodicTwoHorizonGammaH 0 (-2))) :=
    tendsto_wlpGamma_periodicTwoHorizon 0
      (by rw [hpole.1, hpole.2.1]; exact ⟨by norm_num, by norm_num⟩)
  have hlim_lhs : Tendsto
      (fun ρ ↦ |wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (ρ, z) -
        wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (ρ, -2)|)
      (𝓝[>] 0) (𝓝 |periodicTwoHorizonGammaH 0 z - periodicTwoHorizonGammaH 0 (-2)|) :=
    (hlim_z.sub hlim_neg2).abs
  have hlim_rhs : Tendsto (fun ρ : ℝ ↦ ((C ^ 2 / 2) * |z - (-2)|) * ρ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun ρ : ℝ ↦ ρ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    simpa using hpow.const_mul ((C ^ 2 / 2) * |z - (-2)|)
  have hle0 : |periodicTwoHorizonGammaH 0 z - periodicTwoHorizonGammaH 0 (-2)| ≤ 0 :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Filter.eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun ρ hρ ↦ hdiff_le ρ hρ)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- On both open horizons `H₀ = (-3, -1)` and `H₁ = (1, 3)`, `periodicTwoHorizonGammaH i z` takes
the constant value `periodicTwoHorizonGammaH 0 (-2)`. -/
theorem periodicTwoHorizonGammaH_eq_const (i : Fin 2) {z : ℝ}
    (hz : z ∈ Ioo (southPole periodicHorizonsTwoWitness i)
      (northPole periodicHorizonsTwoWitness i)) :
    periodicTwoHorizonGammaH i z = periodicTwoHorizonGammaH 0 (-2) := by
  have hpole := periodicHorizons_two_witness_poles
  fin_cases i
  · change z ∈ Ioo (southPole periodicHorizonsTwoWitness 0)
      (northPole periodicHorizonsTwoWitness 0) at hz
    rw [hpole.1, hpole.2.1] at hz
    exact periodicTwoHorizonGammaH_const_left hz
  · change z ∈ Ioo (southPole periodicHorizonsTwoWitness 1)
      (northPole periodicHorizonsTwoWitness 1) at hz
    have hlim1 : Tendsto (fun ρ ↦ wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (ρ, z))
        (𝓝[>] 0) (𝓝 (periodicTwoHorizonGammaH 1 z)) :=
      tendsto_wlpGamma_periodicTwoHorizon 1 hz
    rw [hpole.2.2.1, hpole.2.2.2.1] at hz
    have hneg : -z ∈ Ioo (-3 : ℝ) (-1) := ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hev : (fun ρ ↦ wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (ρ, z)) =ᶠ[𝓝[>] 0]
        fun ρ ↦ wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (ρ, -z) := by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      rw [mem_Ioi] at hρ
      rw [wlpGamma_def, wlpGamma_def, periodicTwoHorizonQ_neg_z hρ]
      have hσ : periodicTwoHorizonSigma (ρ, -z) = periodicTwoHorizonSigma (ρ, z) := by
        simpa using ((isZEvenAt_def _ _).mp isZEvenAt_periodicTwoHorizonSigma_zero ρ z).symm
      rw [hσ]
    have hlim0 : Tendsto (fun ρ ↦ wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (ρ, -z))
        (𝓝[>] 0) (𝓝 (periodicTwoHorizonGammaH 0 (-z))) :=
      tendsto_wlpGamma_periodicTwoHorizon 0 (by rw [hpole.1, hpole.2.1]; exact hneg)
    have heq : periodicTwoHorizonGammaH 1 z = periodicTwoHorizonGammaH 0 (-z) :=
      tendsto_nhds_unique hlim1 (hlim0.congr' hev.symm)
    change periodicTwoHorizonGammaH 1 z = periodicTwoHorizonGammaH 0 (-2)
    rw [heq]
    exact periodicTwoHorizonGammaH_const_left hneg

private lemma periodicRod8_rho_partialRho_bound {ρ w : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (hw : w ∈ Icc (-6 : ℝ) 6) :
    |ρ * partialRho (periodicRod 8 1) (ρ, w)| ≤
      2 + 2 * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
  have hρ0 : 0 < ρ := hρ.1
  have hp : (ρ, w) ∈ meridionalHalfPlane := hρ0
  rw [partialRho_periodicRod (by norm_num) one_pos hp, mul_add]
  have hpot : |ρ * partialRho (rodPot 1) (ρ, w)| ≤ 2 := by
    rw [partialRho_rodPot 1 hp]
    have hp_eq : ρ * (((w - 1) / rodRMinus 1 (ρ, w) -
        (w + 1) / rodRPlus 1 (ρ, w)) / ρ) =
        (w - 1) / rodRMinus 1 (ρ, w) - (w + 1) / rodRPlus 1 (ρ, w) := by
      field_simp [hρ0.ne']
    rw [hp_eq]
    have hm_pos : 0 < rodRMinus 1 (ρ, w) := rodRMinus_pos hp
    have hp_pos : 0 < rodRPlus 1 (ρ, w) := rodRPlus_pos hp
    have h1 : |(w - 1) / rodRMinus 1 (ρ, w)| ≤ 1 := by
      rw [abs_div, abs_of_pos hm_pos, div_le_one hm_pos]
      exact (abs_sub_lt_rodRMinus (m := 1) hp).le
    have h2 : |(w + 1) / rodRPlus 1 (ρ, w)| ≤ 1 := by
      rw [abs_div, abs_of_pos hp_pos, div_le_one hp_pos]
      exact (abs_add_lt_rodRPlus (m := 1) hp).le
    calc |(w - 1) / rodRMinus 1 (ρ, w) - (w + 1) / rodRPlus 1 (ρ, w)|
        ≤ |(w - 1) / rodRMinus 1 (ρ, w)| + |(w + 1) / rodRPlus 1 (ρ, w)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ = 2 := by norm_num
  have hterm : ∀ n : ℕ, |partialRho (periodicRodTerm 8 1 n) (ρ, w)| ≤
      2 * ρ / ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    rw [partialRho_periodicRodTerm n hp]
    let s : ℝ := 2 * ((n : ℝ) + 1)
    have hs : 0 < s := by positivity
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hplus : |partialRho (rodPot 1) (ρ, w + (n + 1 : ℝ) * 8)| ≤
        ρ / ((n : ℝ) + 1) ^ 2 := by
      have h := abs_partialRho_rodPot_pos_le (m := 1) (ρ := ρ)
        (w := w + (n + 1 : ℝ) * 8) (s := s) one_pos hρ0 hs (by dsimp [s]; linarith [hw.1, hn0])
      refine h.trans_eq ?_
      dsimp [s]
      field_simp
      ring
    have hminus : |partialRho (rodPot 1) (ρ, w - (n + 1 : ℝ) * 8)| ≤
        ρ / ((n : ℝ) + 1) ^ 2 := by
      rw [show (ρ, w - (n + 1 : ℝ) * 8) = (ρ, -((n + 1 : ℝ) * 8 - w)) by ext <;> simp,
        partialRho_rodPot_neg_z hρ0]
      have h := abs_partialRho_rodPot_pos_le (m := 1) (ρ := ρ)
        (w := (n + 1 : ℝ) * 8 - w) (s := s) one_pos hρ0 hs (by dsimp [s]; linarith [hw.2, hn0])
      refine h.trans_eq ?_
      dsimp [s]
      field_simp
      ring
    calc |partialRho (rodPot 1) (ρ, w - (n + 1 : ℝ) * 8) +
          partialRho (rodPot 1) (ρ, w + (n + 1 : ℝ) * 8)|
        ≤ |partialRho (rodPot 1) (ρ, w - (n + 1 : ℝ) * 8)| +
            |partialRho (rodPot 1) (ρ, w + (n + 1 : ℝ) * 8)| := abs_add_le _ _
      _ ≤ ρ / ((n : ℝ) + 1) ^ 2 + ρ / ((n : ℝ) + 1) ^ 2 := add_le_add hminus hplus
      _ = 2 * ρ / ((n : ℝ) + 1) ^ 2 := by ring
  have hsumm : Summable (fun n : ℕ ↦ 2 * ρ / ((n : ℝ) + 1) ^ 2) :=
    summable_inv_nat_add_one_sq (2 * ρ)
  have hsumm_norm : Summable (fun n : ℕ ↦ ‖partialRho (periodicRodTerm 8 1 n) (ρ, w)‖) :=
    hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa only [Real.norm_eq_abs] using hterm n)
  have hsumm_abs : Summable (fun n : ℕ ↦ |partialRho (periodicRodTerm 8 1 n) (ρ, w)|) := by
    simpa only [Real.norm_eq_abs] using hsumm_norm
  have htsum_abs : |∑' n : ℕ, partialRho (periodicRodTerm 8 1 n) (ρ, w)| ≤
      (2 * ρ) * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
    calc |∑' n : ℕ, partialRho (periodicRodTerm 8 1 n) (ρ, w)|
        ≤ ∑' n : ℕ, |partialRho (periodicRodTerm 8 1 n) (ρ, w)| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsumm_norm
      _ ≤ ∑' n : ℕ, 2 * ρ / ((n : ℝ) + 1) ^ 2 := hsumm_abs.tsum_le_tsum hterm hsumm
      _ = (2 * ρ) * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
            rw [show (fun n : ℕ ↦ 2 * ρ / ((n : ℝ) + 1) ^ 2) =
                fun n : ℕ ↦ (2 * ρ) * ((1 : ℝ) / ((n : ℝ) + 1) ^ 2) by ext n; ring,
              tsum_mul_left]
  have hS_nn : 0 ≤ ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := tsum_nonneg fun _ ↦ by positivity
  have hρ_sq : ρ * ρ ≤ 1 := by nlinarith [hρ.1, hρ.2]
  have htail : |ρ * ∑' n : ℕ, partialRho (periodicRodTerm 8 1 n) (ρ, w)| ≤
      2 * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
    rw [abs_mul, abs_of_pos hρ0]
    calc ρ * |∑' n : ℕ, partialRho (periodicRodTerm 8 1 n) (ρ, w)|
        ≤ ρ * ((2 * ρ) * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left htsum_abs hρ0.le
      _ = (ρ * ρ) * (2 * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by ring
      _ ≤ 1 * (2 * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_right hρ_sq (by positivity)
      _ = 2 * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := one_mul _
  exact (abs_add_le _ _).trans (add_le_add hpot htail)

/-- Uniform dominated bound for `|ρ * partialRho periodicTwoHorizonSigma (ρ, z)|` over
`ρ ∈ (0, 1]` and `z ∈ [-4, 4]`. -/
theorem periodicTwoHorizonSigma_rho_partialRho_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ z ∈ Icc (-4 : ℝ) 4,
      |ρ * partialRho periodicTwoHorizonSigma (ρ, z)| ≤ B := by
  refine ⟨4 + 4 * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2, ?_, fun ρ hρ z hz ↦ ?_⟩
  · have hnn : 0 ≤ ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := tsum_nonneg fun _ ↦ by positivity
    linarith
  · rw [partialRho_periodicTwoHorizonSigma hρ.1, mul_add]
    have h1 := periodicRod8_rho_partialRho_bound hρ
      (show z + 2 ∈ Icc (-6 : ℝ) 6 from ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    have h2 := periodicRod8_rho_partialRho_bound hρ
      (show z - 2 ∈ Icc (-6 : ℝ) 6 from ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end SmarrWitnessHelpers

/-! ### 2. Joint Non-Vacuity of the Periodic Smarr Formula -/

section SmarrNonVacuity

/-- **Joint non-vacuity witness for the periodic Smarr formula**: the static periodic two-horizon
solution `(periodicTwoHorizonSigma, 0, periodicTwoHorizonQ, 0)` on `periodicHorizonsTwoWitness`
simultaneously inhabits all hypotheses of `smarr_formula_of_periodic_data` and
`smarr_formula_of_const` with uniform surface gravity `κ₀ = exp (-periodicTwoHorizonGammaH 0 (-2))`,
`ΩH = 0`, `J = 0`, and constant Komar mass `M = 2` (matching `m₀ + m₁ = 1 + 1 = 2`). -/
theorem smarr_formula_nonvacuity :
    let ph := periodicHorizonsTwoWitness
    let A0 : ℝ := horizonArea (periodicTwoHorizonGammaH 0) (southPole ph 0) (northPole ph 0)
    let κ0 : ℝ := Real.exp (-periodicTwoHorizonGammaH 0 (-2))
    IsPeriodicStationaryAxisymmetric ph (fun _ ↦ A0) (fun _ ↦ 0) (fun _ ↦ 0)
        periodicTwoHorizonGammaH periodicTwoHorizonSigma 0 periodicTwoHorizonQ ∧
      (∀ i : Fin 2, ∀ z ∈ Ioo (southPole ph i) (northPole ph i),
        κ0 * Real.exp (periodicTwoHorizonGammaH i z) = 1) ∧
      Tendsto (komarMassFn ph.L periodicTwoHorizonSigma 0 0) (𝓝[>] 0) (𝓝 2) ∧
      (∀ ρ > 0, komarMassFn ph.L periodicTwoHorizonSigma 0 0 ρ = 2) ∧
      (2 : ℝ) = ∑ _i : Fin 2, (κ0 * A0 / (4 * Real.pi) + 2 * 0 * 0) := by
  dsimp only
  set ph := periodicHorizonsTwoWitness
  set A0 : ℝ := horizonArea (periodicTwoHorizonGammaH 0) (southPole ph 0) (northPole ph 0)
  set κ0 : ℝ := Real.exp (-periodicTwoHorizonGammaH 0 (-2))
  have hpole := periodicHorizons_two_witness_poles
  have hstat : IsPeriodicStationaryAxisymmetric ph (fun _ ↦ A0) (fun _ ↦ 0) (fun _ ↦ 0)
      periodicTwoHorizonGammaH periodicTwoHorizonSigma 0 periodicTwoHorizonQ :=
    stationary_two_horizon_nonvacuity.1
  have hκ : ∀ i : Fin 2, ∀ z ∈ Ioo (southPole ph i) (northPole ph i),
      κ0 * Real.exp (periodicTwoHorizonGammaH i z) = 1 := fun i z hz ↦ by
    rw [periodicTwoHorizonGammaH_eq_const i hz, ← Real.exp_add]
    simp
  have hA0_eval : A0 = 4 * Real.pi * Real.exp (periodicTwoHorizonGammaH 0 (-2)) := by
    dsimp [A0]
    rw [horizonArea_def, hpole.1, hpole.2.1]
    have hne : ∀ᵐ z : ℝ ∂volume, z ≠ -3 ∧ z ≠ -1 :=
      (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
    have hae : ∀ᵐ z : ℝ ∂volume, z ∈ uIoc (-3 : ℝ) (-1) →
        Real.exp (periodicTwoHorizonGammaH 0 z) = Real.exp (periodicTwoHorizonGammaH 0 (-2)) := by
      filter_upwards [hne] with z ⟨_, hne1⟩ hz
      rw [uIoc_of_le (by norm_num)] at hz
      rw [periodicTwoHorizonGammaH_const_left ⟨hz.1, lt_of_le_of_ne hz.2 hne1⟩]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hsmarr_sum : (2 : ℝ) = ∑ i : Fin 2, (κ0 * A0 / (4 * Real.pi) + 2 * 0 * 0) := by
    have hterm : κ0 * A0 / (4 * Real.pi) = 1 := by
      rw [hA0_eval]
      have hexp : κ0 * Real.exp (periodicTwoHorizonGammaH 0 (-2)) = 1 := by
        rw [← Real.exp_add]; simp
      calc κ0 * (4 * Real.pi * Real.exp (periodicTwoHorizonGammaH 0 (-2))) / (4 * Real.pi)
          = (κ0 * Real.exp (periodicTwoHorizonGammaH 0 (-2))) * (4 * Real.pi) / (4 * Real.pi) := by
              ring
        _ = 1 := by rw [hexp]; field_simp [Real.pi_ne_zero]
    simp [hterm]
  have h0 : -ph.L / 2 < southPole ph ⟨0, ph.hn⟩ := by
    rw [periodicHorizons_two_witness_L, show (⟨0, ph.hn⟩ : Fin 2) = 0 from rfl, hpole.1]
    norm_num
  have hL : northPole ph ⟨2 - 1, Nat.sub_lt ph.hn zero_lt_one⟩ < ph.L / 2 := by
    rw [periodicHorizons_two_witness_L, show (⟨2 - 1, Nat.sub_lt ph.hn zero_lt_one⟩ : Fin 2) = 1
      from rfl, hpole.2.2.2.1]
    norm_num
  have hΩ_cd : ContDiffOn ℝ 1 (0 : ℝ × ℝ → ℝ) meridionalHalfPlane := contDiffOn_const
  have hΩ_lim : ∀ i : Fin 2, ∀ z ∈ Ioo (southPole ph i) (northPole ph i),
      Tendsto (fun ρ ↦ (0 : ℝ × ℝ → ℝ) (ρ, z)) (𝓝[>] 0) (𝓝 0) :=
    fun _ _ _ ↦ tendsto_const_nhds
  have hΩ_bd : ∃ CΩ : ℝ, ∀ᶠ ρ in 𝓝[>] 0, ∀ z ∈ Icc (-ph.L / 2) (ph.L / 2),
      |(0 : ℝ × ℝ → ℝ) (ρ, z)| ≤ CΩ :=
    ⟨0, Filter.Eventually.of_forall fun _ _ _ ↦ by simp⟩
  have hgap_lim : ∀ z ∈ Icc (-ph.L / 2) (ph.L / 2), (∀ i : Fin 2, z ∉ horizonInterval ph i) →
      Tendsto (fun ρ ↦ (0 : ℝ × ℝ → ℝ) (ρ, z) * partialZ (0 : ℝ × ℝ → ℝ) (ρ, z))
        (𝓝[>] 0) (𝓝 0) :=
    fun _ _ _ ↦ by simp
  obtain ⟨B, _, hB⟩ := periodicTwoHorizonSigma_rho_partialRho_bound
  have hσ_bd : ∃ Bσ : ℝ → ℝ, IntervalIntegrable Bσ volume (-ph.L / 2) (ph.L / 2) ∧
      ∀ᶠ ρ in 𝓝[>] 0, ∀ z ∈ Icc (-ph.L / 2) (ph.L / 2),
        |ρ * partialRho periodicTwoHorizonSigma (ρ, z)| ≤ Bσ z := by
    refine ⟨fun _ ↦ B, intervalIntegrable_const, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT one_pos] with ρ hρ z hz
    rw [periodicHorizons_two_witness_L] at hz
    exact hB ρ hρ z ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hωz_bd : ∃ Bω : ℝ → ℝ, IntervalIntegrable Bω volume (-ph.L / 2) (ph.L / 2) ∧
      ∀ᶠ ρ in 𝓝[>] 0, ∀ z ∈ Icc (-ph.L / 2) (ph.L / 2),
        |partialZ (0 : ℝ × ℝ → ℝ) (ρ, z)| ≤ Bω z := by
    refine ⟨0, intervalIntegrable_const, Filter.Eventually.of_forall fun ρ z _ ↦ ?_⟩
    have h0z : partialZ (0 : ℝ × ℝ → ℝ) (ρ, z) = 0 := by rw [partialZ_def]; simp
    simp [h0z]
  have hlim : Tendsto (komarMassFn ph.L periodicTwoHorizonSigma 0 0) (𝓝[>] 0) (𝓝 2) := by
    have h := smarr_formula_of_periodic_data ph hstat h0 hL hΩ_cd hκ hΩ_lim hΩ_bd hgap_lim
      hσ_bd hωz_bd
    rwa [← hsmarr_sum] at h
  have hconst_mass : ∀ ρ > 0, komarMassFn ph.L periodicTwoHorizonSigma 0 0 ρ = 2 := by
    have hree1 : ∀ p ∈ meridionalHalfPlane, IsREE1At periodicTwoHorizonSigma (0 : ℝ × ℝ → ℝ) p :=
      fun p hp ↦ ((isReducedEinsteinOn_def _ _ _).mp
        isReducedEinsteinOn_periodicTwoHorizonSigma p hp).1
    have hΩ0 : IsOmegaQuadratureOn periodicTwoHorizonSigma (0 : ℝ × ℝ → ℝ) (0 : ℝ × ℝ → ℝ)
        meridionalHalfPlane := (isOmegaQuadratureOn_def _ _ _ _).mpr fun p _ ↦ by
      have h0r : partialRho (0 : ℝ × ℝ → ℝ) p = 0 := by rw [partialRho_def]; simp
      have h0z : partialZ (0 : ℝ × ℝ → ℝ) p = 0 := by rw [partialZ_def]; simp
      simp [h0r, h0z]
    have hω_per : ∀ ρ z : ℝ, 0 < ρ →
        partialRho (0 : ℝ × ℝ → ℝ) (ρ, z + ph.L) = partialRho (0 : ℝ × ℝ → ℝ) (ρ, z) :=
      fun ρ z _ ↦ by
        have h0r : partialRho (0 : ℝ × ℝ → ℝ) = 0 := by ext q; rw [partialRho_def]; simp
        simp [h0r]
    have hconst_fn : ∀ ρ > 0,
        komarMassFn ph.L periodicTwoHorizonSigma 0 0 ρ =
          komarMassFn ph.L periodicTwoHorizonSigma 0 0 1 := fun ρ hρ ↦
      komarMassFn_const contDiffOn_periodicTwoHorizonSigma contDiffOn_const contDiffOn_const
        hree1 hΩ0 (fun ρ' z' _ ↦ by
          rw [periodicHorizons_two_witness_L]
          exact periodicTwoHorizonSigma_add_period ρ' z')
        hω_per (fun _ _ ↦ rfl) hρ one_pos
    have hlim_const : Tendsto (komarMassFn ph.L periodicTwoHorizonSigma 0 0) (𝓝[>] 0)
        (𝓝 (komarMassFn ph.L periodicTwoHorizonSigma 0 0 1)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact (hconst_fn ρ hρ).symm
    have hval1 : komarMassFn ph.L periodicTwoHorizonSigma 0 0 1 = 2 :=
      tendsto_nhds_unique hlim_const hlim
    intro ρ hρ
    rw [hconst_fn ρ hρ, hval1]
  exact ⟨hstat, hκ, hlim, hconst_mass, hsmarr_sum⟩

end SmarrNonVacuity

end Papers.arxiv_2602_22501

end
