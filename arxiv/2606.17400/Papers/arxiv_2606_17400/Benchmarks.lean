module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takara Sakai, Riki Kawase, "Coarse
   Preference Reporting in the Bottleneck Model: Approximate Strategyproofness and Efficiency",
   arXiv:2606.17400v1, https://arxiv.org/abs/2606.17400v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17400.DiscreteConcavity
public import Papers.arxiv_2606_17400.Efficiency
public import Papers.arxiv_2606_17400.NoTolling

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Benchmark Primitives, Regime Checks, and Non-Vacuity Witnesses

This module constructs the canonical numerical benchmark models of Section 6.1 and Appendix C of
`arXiv:2606.17400v1`, verifies the Appendix C curvature-regime calculations, and instantiates the
paper's headline theorems on the actual baseline and sloped models under standard Lean axioms.

## Main declarations

- `asymmetricQuadraticCost`, `asymmetricQuadraticCost_cost`, `baselineCost`: asymmetric quadratic
  schedule delay cost (`eq:quadratic_cost`, `tab:baseline_parameters`).
- `uniformDemand`, `uniformDemand_peakRate`, `baselineUniformDemand`: uniform arrival-rate density
  on $[\theta^-, \theta^+]$ and baseline uniform prior.
- `triangularDemand`, `triangularDemand_peakRate`, `baselineTriangularDemand`: symmetric triangular
  arrival-rate density and baseline triangular prior (`tab:baseline_parameters`).
- `linearRampDemand`: mildly sloped Lipschitz arrival-rate density ($L_\nu = 1/4000$) satisfying
  both the curvature regime and the exact factor-$1$ smoothness threshold.
- `baselineUniform_cc_regime`, `baselineTriangular_outside_cc_regime`: Appendix C peakedness and
  curvature-regime checks (`paper.tex:3470-3480, 3505-3508`).
- `nonvacuity_eps_quadratic_uniform`, `nonvacuity_eps_quadratic_triangular`,
  `nonvacuity_eff_loss_quadratic`, `nonvacuity_noToll_lower_bound`, `nonvacuity_toll_convergence`,
  `nonvacuity_concavity_uniform_nonzero_lip`, `nonvacuity_optimal_flow_sorted_ae`,
  `nonvacuity_toll_lipschitz_and_end`, `nonvacuity_within_slot_mean_error`,
  `nonvacuity_contDecisionCost_strict`, `nonvacuity_efficiencyLoss_linear`: joint intended-domain
  instantiations of the headline theorems.
-/

namespace Papers.arxiv_2606_17400

open Set MeasureTheory Filter
open scoped BigOperators

public section

/-! ### Private Calculus and Integration Helpers -/

private lemma hasDerivAt_zero_of_sq_bound {f : ℝ → ℝ} {x₀ C : ℝ}
    (h0 : f x₀ = 0) (hb : ∀ᶠ x in nhds x₀, |f x| ≤ C * (x - x₀) ^ 2) :
    HasDerivAt f 0 x₀ := by
  rw [hasDerivAt_iff_tendsto]
  have hlim : Tendsto (fun x : ℝ ↦ C * |x - x₀|) (nhds x₀) (nhds 0) := by
    have hcont : Continuous (fun x : ℝ ↦ C * |x - x₀|) :=
      continuous_const.mul (continuous_id.sub continuous_const).abs
    simpa [sub_self, abs_zero, mul_zero] using hcont.tendsto x₀
  refine squeeze_zero' (Eventually.of_forall fun x ↦ by positivity) ?_ hlim
  filter_upwards [hb] with x hx
  simp only [h0, sub_zero, smul_zero, Real.norm_eq_abs]
  by_cases hne : x - x₀ = 0
  · simp [hne]
  · have hpos : 0 < |x - x₀| := abs_pos.mpr hne
    calc |x - x₀|⁻¹ * |f x|
        ≤ |x - x₀|⁻¹ * (C * (x - x₀) ^ 2) :=
          mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr (le_of_lt hpos))
      _ = C * |x - x₀| := by
          rw [← sq_abs (x - x₀), sq]
          field_simp [ne_of_gt hpos]

private lemma integral_tent_eq {a b H : ℝ} (hab : a < b) :
    (∫ θ in a..b, H * (1 - 2 * |θ - (a + b) / 2| / (b - a))) = H * (b - a) / 2 := by
  set m := (a + b) / 2
  set S := b - a
  have hS : 0 < S := sub_pos.mpr hab
  have hS0 : S ≠ 0 := ne_of_gt hS
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [m]; linarith
  let f : ℝ → ℝ := fun θ ↦ H * (1 - 2 * |θ - m| / S)
  have hf_cont : Continuous f :=
    continuous_const.mul (continuous_const.sub
      ((continuous_const.mul (continuous_id.sub continuous_const).abs).div_const S))
  have hL : (∫ θ in a..m, f θ) = H * S / 4 := by
    have hcongr : ∀ θ ∈ uIcc a m, f θ = (2 * H / S) * (θ - a) := by
      intro θ hθ
      rw [uIcc_of_le ham] at hθ
      dsimp only [f]
      rw [abs_of_nonpos (sub_nonpos.mpr hθ.2)]
      field_simp [hS0]
      dsimp [m, S]; ring
    have hd : ∀ θ ∈ uIcc a m,
        HasDerivAt (fun x ↦ (H / S) * (x - a) ^ 2) ((2 * H / S) * (θ - a)) θ := by
      intro θ _
      have hp : HasDerivAt (fun x : ℝ ↦ (x - a) ^ 2) (2 * (θ - a) ^ 1 * 1) θ := by
        simpa [Function.comp_def] using
          (hasDerivAt_pow 2 (θ - a)).comp θ ((hasDerivAt_id θ).sub_const a)
      convert hp.const_mul (H / S) using 1; ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a m)]
    have hmS : m - a = S / 2 := by dsimp [m, S]; ring
    rw [hmS, sub_self]; field_simp [hS0]; ring
  have hR : (∫ θ in m..b, f θ) = H * S / 4 := by
    have hcongr : ∀ θ ∈ uIcc m b, f θ = (2 * H / S) * (b - θ) := by
      intro θ hθ
      rw [uIcc_of_le hmb] at hθ
      dsimp only [f]
      rw [abs_of_nonneg (sub_nonneg.mpr hθ.1)]
      field_simp [hS0]
      dsimp [m, S]; ring
    have hd : ∀ θ ∈ uIcc m b,
        HasDerivAt (fun x ↦ -(H / S) * (b - x) ^ 2) ((2 * H / S) * (b - θ)) θ := by
      intro θ _
      have hsub : HasDerivAt (fun x : ℝ ↦ b - x) (-1) θ := by
        simpa using (hasDerivAt_id θ).const_sub b
      have hp : HasDerivAt (fun x : ℝ ↦ (b - x) ^ 2) (2 * (b - θ) ^ 1 * (-1)) θ := by
        simpa [Function.comp_def] using (hasDerivAt_pow 2 (b - θ)).comp θ hsub
      convert hp.const_mul (-(H / S)) using 1; ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable m b)]
    have hbm : b - m = S / 2 := by dsimp [m, S]; ring
    rw [hbm, sub_self]; field_simp [hS0]; ring
  change (∫ θ in a..b, f θ) = H * S / 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable a m) (hf_cont.intervalIntegrable m b), hL, hR]
  ring

/-! ### Part 1: Canonical Benchmark Primitives (`eq:quadratic_cost`, `tab:baseline_parameters`) -/

private lemma hasDerivAt_asymmetricQuadratic (β γ : ℝ) (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ if 0 ≤ x then β * x ^ 2 else γ * x ^ 2)
      (if 0 ≤ z then 2 * β * z else 2 * γ * z) z := by
  rcases lt_trichotomy z 0 with hlt | rfl | hgt
  · have hnot : ¬ (0 ≤ z) := not_le.mpr hlt
    rw [ite_eq_right hnot]
    have hd : HasDerivAt (fun x : ℝ ↦ γ * x ^ 2) (2 * γ * z) z := by
      convert (hasDerivAt_pow 2 z).const_mul γ using 1; ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with x hx
    exact ite_eq_right (not_le.mpr hx)
  · simp only [le_refl, ↓reduceIte, mul_zero]
    refine hasDerivAt_zero_of_sq_bound (C := max |β| |γ|) (by simp)
      (Eventually.of_forall fun x ↦ ?_)
    rw [sub_zero]
    split_ifs
    · rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg x)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg x)
  · rw [ite_eq_left (le_of_lt hgt)]
    have hd : HasDerivAt (fun x : ℝ ↦ β * x ^ 2) (2 * β * z) z := by
      convert (hasDerivAt_pow 2 z).const_mul β using 1; ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    exact ite_eq_left (le_of_lt hx)

private lemma asymmetricQuadratic_deriv_eq (β γ : ℝ) :
    deriv (fun x : ℝ ↦ if 0 ≤ x then β * x ^ 2 else γ * x ^ 2) =
      fun z ↦ 2 * β * max z 0 + 2 * γ * min z 0 := by
  ext z
  rw [(hasDerivAt_asymmetricQuadratic β γ z).deriv]
  by_cases hz : 0 ≤ z
  · rw [ite_eq_left hz, max_eq_left hz, min_eq_right hz]; ring
  · have hlt : z ≤ 0 := le_of_not_ge hz
    rw [ite_eq_right hz, max_eq_right hlt, min_eq_left hlt]; ring

/-- Asymmetric quadratic schedule delay cost (`eq:quadratic_cost`):
$c(\theta, t) = \beta (\theta - t)^2$ for early arrival ($t \le \theta$) and
$\gamma (t - \theta)^2$ for late arrival ($t > \theta$), with $0 < \beta \le \gamma$,
curvature bounds $\ddot{c}_{\min} = 2\beta$, $\ddot{c}_{\max} = 2\gamma$, kink set $\{0\}$,
and derivative bound $\dot{c}_{\max} = 2\gamma T$ on $[-T, T]$. -/
@[expose]
noncomputable def asymmetricQuadraticCost (β γ T : ℝ) (hβ : 0 < β) (hβγ : β ≤ γ) (hT : 0 < T) :
    ScheduleDelayCost T where
  profile z := if 0 ≤ z then β * z ^ 2 else γ * z ^ 2
  contDiff_profile := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun z ↦ (hasDerivAt_asymmetricQuadratic β γ z).differentiableAt, ?_⟩
    rw [asymmetricQuadratic_deriv_eq]
    exact (continuous_const.mul (continuous_id.max continuous_const)).add
      (continuous_const.mul (continuous_id.min continuous_const))
  profile_zero := by simp
  profile_nonneg z := by
    split_ifs
    · exact mul_nonneg (le_of_lt hβ) (sq_nonneg z)
    · exact mul_nonneg (le_of_lt (lt_of_lt_of_le hβ hβγ)) (sq_nonneg z)
  convex_profile := by
    have hdiff : Differentiable ℝ (fun x : ℝ ↦ if 0 ≤ x then β * x ^ 2 else γ * x ^ 2) :=
      fun z ↦ (hasDerivAt_asymmetricQuadratic β γ z).differentiableAt
    have hmono : Monotone (deriv (fun x : ℝ ↦ if 0 ≤ x then β * x ^ 2 else γ * x ^ 2)) := by
      rw [asymmetricQuadratic_deriv_eq]
      intro x y hxy
      have hγ : 0 < γ := lt_of_lt_of_le hβ hβγ
      have h1 : 2 * β * max x 0 ≤ 2 * β * max y 0 :=
        mul_le_mul_of_nonneg_left (max_le_max_right 0 hxy) (by linarith)
      have h2 : 2 * γ * min x 0 ≤ 2 * γ * min y 0 :=
        mul_le_mul_of_nonneg_left (min_le_min_right 0 hxy) (by linarith)
      linarith
    exact (hmono.monotoneOn _).convexOn_of_deriv convex_univ hdiff.continuous.continuousOn
      (fun x _ ↦ (hdiff x).differentiableWithinAt)
  cDotMax := 2 * γ * T
  cDotMax_nonneg := by
    have hγ : 0 < γ := lt_of_lt_of_le hβ hβγ
    positivity
  profileDeriv_bound z hz := by
    rw [(hasDerivAt_asymmetricQuadratic β γ z).deriv]
    have hγ : 0 < γ := lt_of_lt_of_le hβ hβγ
    split_ifs with h0
    · rw [abs_of_nonneg (by positivity)]
      nlinarith [hz.2]
    · have hneg : z ≤ 0 := le_of_not_ge h0
      rw [abs_of_nonpos (by nlinarith)]
      nlinarith [hz.1]
  ddotMin := 2 * β
  ddotMax := 2 * γ
  ddotMin_pos := by linarith
  kinks := {0}
  piecewise_c2 z _ hz := by
    have hne : z ≠ 0 := by simpa using hz
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : (fun x : ℝ ↦ if 0 ≤ x then β * x ^ 2 else γ * x ^ 2) =ᶠ[nhds z]
          fun x ↦ γ * x ^ 2 := by
        filter_upwards [Iio_mem_nhds hlt] with x hx
        exact ite_eq_right (not_le.mpr hx)
      have hcd : ContDiffAt ℝ 2 (fun x : ℝ ↦ if 0 ≤ x then β * x ^ 2 else γ * x ^ 2) z :=
        ((contDiff_const.mul (contDiff_id.pow 2)).contDiffAt).congr_of_eventuallyEq hev
      have hderiv_ev : deriv (fun x : ℝ ↦ if 0 ≤ x then β * x ^ 2 else γ * x ^ 2) =ᶠ[nhds z]
          fun x ↦ 2 * γ * x := by
        filter_upwards [Iio_mem_nhds hlt] with x hx
        rw [(hasDerivAt_asymmetricQuadratic β γ x).deriv, ite_eq_right (not_le.mpr hx)]
      have hd2 : iteratedDeriv 2 (fun x : ℝ ↦ if 0 ≤ x then β * x ^ 2 else γ * x ^ 2) z =
          2 * γ := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq]
        have hlin : HasDerivAt (fun x : ℝ ↦ 2 * γ * x) (2 * γ) z := by
          simpa using (hasDerivAt_id z).const_mul (2 * γ)
        exact hlin.deriv
      exact ⟨hcd, by linarith, by linarith⟩
    · have hev : (fun x : ℝ ↦ if 0 ≤ x then β * x ^ 2 else γ * x ^ 2) =ᶠ[nhds z]
          fun x ↦ β * x ^ 2 := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx
        exact ite_eq_left (le_of_lt hx)
      have hcd : ContDiffAt ℝ 2 (fun x : ℝ ↦ if 0 ≤ x then β * x ^ 2 else γ * x ^ 2) z :=
        ((contDiff_const.mul (contDiff_id.pow 2)).contDiffAt).congr_of_eventuallyEq hev
      have hderiv_ev : deriv (fun x : ℝ ↦ if 0 ≤ x then β * x ^ 2 else γ * x ^ 2) =ᶠ[nhds z]
          fun x ↦ 2 * β * x := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx
        rw [(hasDerivAt_asymmetricQuadratic β γ x).deriv, ite_eq_left (le_of_lt hx)]
      have hd2 : iteratedDeriv 2 (fun x : ℝ ↦ if 0 ≤ x then β * x ^ 2 else γ * x ^ 2) z =
          2 * β := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq]
        have hlin : HasDerivAt (fun x : ℝ ↦ 2 * β * x) (2 * β) z := by
          simpa using (hasDerivAt_id z).const_mul (2 * β)
        exact hlin.deriv
      exact ⟨hcd, by linarith, by linarith⟩

/-- Explicit schedule delay cost formula matching `eq:quadratic_cost` verbatim:
$\beta (\theta - t)^2$ for $t \le \theta$ and $\gamma (t - \theta)^2$ for $t > \theta$. -/
theorem asymmetricQuadraticCost_cost (β γ T : ℝ) (hβ : 0 < β) (hβγ : β ≤ γ) (hT : 0 < T)
    (θ t : ℝ) :
    (asymmetricQuadraticCost β γ T hβ hβγ hT).cost θ t =
      if t ≤ θ then β * (θ - t) ^ 2 else γ * (t - θ) ^ 2 := by
  rw [ScheduleCostBase.cost_def]
  change (if 0 ≤ θ - t then β * (θ - t) ^ 2 else γ * (θ - t) ^ 2) = _
  by_cases h : t ≤ θ
  · rw [ite_eq_left (sub_nonneg.mpr h), ite_eq_left h]
  · rw [ite_eq_right (by linarith), ite_eq_right h]
    ring

/-- Baseline asymmetric quadratic schedule delay cost (`tab:baseline_parameters`):
$\beta = 0.3 / 3600$, $\gamma = 0.6 / 3600$, $T = 480$. -/
@[expose]
noncomputable def baselineCost : ScheduleDelayCost 480 :=
  asymmetricQuadraticCost (3 / 36000) (6 / 36000) 480
    (by norm_num) (by norm_num) (by norm_num)

/-- Uniform arrival-rate density supported on $[\theta^-, \theta^+] \subseteq [0, T]$ with
constant arrival rate $\mu T / (\theta^+ - \theta^-)$ and zero Lipschitz constant. -/
@[expose]
noncomputable def uniformDemand (T θMin θMax mu : ℝ) (h0 : 0 ≤ θMin) (hMinMax : θMin < θMax)
    (hMaxT : θMax ≤ T) (hmu : 0 < mu) : DemandDensity T where
  thetaMin := θMin
  thetaMax := θMax
  thetaMin_nonneg := h0
  thetaMin_lt_thetaMax := hMinMax
  thetaMax_le_T := hMaxT
  nu θ := if θ ∈ Icc θMin θMax then mu * T / (θMax - θMin) else 0
  nu_nonneg θ := by
    have hT : 0 < T := lt_of_le_of_lt h0 (lt_of_lt_of_le hMinMax hMaxT)
    have hS : 0 < θMax - θMin := sub_pos.mpr hMinMax
    split_ifs
    · positivity
    · exact le_rfl
  nu_support θ hθ := ite_eq_right hθ
  lipConst := 0
  lipConst_nonneg := le_rfl
  nu_lipschitz θ hθ θ' hθ' := by simp [hθ, hθ']
  mu := mu
  mu_pos := hmu
  binding_capacity := by
    have hS : θMax - θMin ≠ 0 := ne_of_gt (sub_pos.mpr hMinMax)
    have hcongr : ∀ θ ∈ uIcc θMin θMax,
        (if θ ∈ Icc θMin θMax then mu * T / (θMax - θMin) else 0) =
          mu * T / (θMax - θMin) := fun θ hθ ↦ by
      rw [uIcc_of_le (le_of_lt hMinMax)] at hθ
      exact ite_eq_left hθ
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hS]

private lemma peakRate_eq_of_le_of_eq {T : ℝ} (d : DemandDensity T) {C θ₀ : ℝ}
    (hmem : θ₀ ∈ Icc d.thetaMin d.thetaMax) (hub : ∀ θ ∈ Icc d.thetaMin d.thetaMax, d.nu θ ≤ C)
    (heq : d.nu θ₀ = C) : d.peakRate = C := by
  rw [DemandDensity.peakRate_def]
  exact le_antisymm
    (csSup_le ⟨_, mem_image_of_mem _ hmem⟩ (by rintro y ⟨θ, hθ, rfl⟩; exact hub θ hθ))
    (le_csSup ⟨C, by rintro y ⟨θ, hθ, rfl⟩; exact hub θ hθ⟩ ⟨θ₀, hmem, heq⟩)

/-- Peak arrival rate of `uniformDemand`: $\nu^{\mathrm{peak}} = \mu T / (\theta^+ - \theta^-)$. -/
theorem uniformDemand_peakRate (T θMin θMax mu : ℝ) (h0 : 0 ≤ θMin) (hMinMax : θMin < θMax)
    (hMaxT : θMax ≤ T) (hmu : 0 < mu) :
    (uniformDemand T θMin θMax mu h0 hMinMax hMaxT hmu).peakRate =
      mu * T / (θMax - θMin) :=
  peakRate_eq_of_le_of_eq _ (θ₀ := θMin) ⟨le_rfl, le_of_lt hMinMax⟩
    (fun θ hθ ↦ by
      change θ ∈ Icc θMin θMax at hθ
      change (if θ ∈ Icc θMin θMax then _ else 0) ≤ _
      rw [ite_eq_left hθ])
    (by
      change (if θMin ∈ Icc θMin θMax then _ else 0) = _
      exact ite_eq_left ⟨le_rfl, le_of_lt hMinMax⟩)

/-- Baseline uniform demand prior (`tab:baseline_parameters`, `app:regime`):
$[\theta^-, \theta^+] = [60, 420] \subseteq [0, 480]$, $\mu = 3/2$, $N = 720$, $\nu^{\mathrm{peak}}
= 2$, $\nu^{\mathrm{peak}}/\mu = 4/3$. -/
@[expose]
noncomputable def baselineUniformDemand : DemandDensity 480 :=
  uniformDemand 480 60 420 (3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Symmetric triangular arrival-rate density supported on $[\theta^-, \theta^+] \subseteq [0, T]$
with peak $2\mu T / (\theta^+ - \theta^-)$ at $(\theta^- + \theta^+)/2$ and Lipschitz constant
$4\mu T / (\theta^+ - \theta^-)^2$. -/
noncomputable def triangularDemand (T θMin θMax mu : ℝ) (h0 : 0 ≤ θMin) (hMinMax : θMin < θMax)
    (hMaxT : θMax ≤ T) (hmu : 0 < mu) : DemandDensity T where
  thetaMin := θMin
  thetaMax := θMax
  thetaMin_nonneg := h0
  thetaMin_lt_thetaMax := hMinMax
  thetaMax_le_T := hMaxT
  nu θ :=
    if θ ∈ Icc θMin θMax then
      (2 * mu * T / (θMax - θMin)) *
        (1 - 2 * |θ - (θMin + θMax) / 2| / (θMax - θMin))
    else 0
  nu_nonneg θ := by
    have hT : 0 < T := lt_of_le_of_lt h0 (lt_of_lt_of_le hMinMax hMaxT)
    have hS : 0 < θMax - θMin := sub_pos.mpr hMinMax
    split_ifs with hθ
    · have habs : |θ - (θMin + θMax) / 2| ≤ (θMax - θMin) / 2 :=
        abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hle : 2 * |θ - (θMin + θMax) / 2| / (θMax - θMin) ≤ 1 :=
        (div_le_one hS).mpr (by linarith)
      exact mul_nonneg (by positivity) (by linarith)
    · exact le_rfl
  nu_support θ hθ := ite_eq_right hθ
  lipConst := 4 * mu * T / (θMax - θMin) ^ 2
  lipConst_nonneg := by
    have hT : 0 < T := lt_of_le_of_lt h0 (lt_of_lt_of_le hMinMax hMaxT)
    have hS : 0 < θMax - θMin := sub_pos.mpr hMinMax
    positivity
  nu_lipschitz θ hθ θ' hθ' := by
    have hT : 0 < T := lt_of_le_of_lt h0 (lt_of_lt_of_le hMinMax hMaxT)
    have hS : 0 < θMax - θMin := sub_pos.mpr hMinMax
    have hS0 : θMax - θMin ≠ 0 := ne_of_gt hS
    rw [ite_eq_left hθ, ite_eq_left hθ']
    have hdiff :
        (2 * mu * T / (θMax - θMin)) *
            (1 - 2 * |θ - (θMin + θMax) / 2| / (θMax - θMin)) -
          (2 * mu * T / (θMax - θMin)) *
            (1 - 2 * |θ' - (θMin + θMax) / 2| / (θMax - θMin)) =
        (4 * mu * T / (θMax - θMin) ^ 2) *
          (|θ' - (θMin + θMax) / 2| - |θ - (θMin + θMax) / 2|) := by
      field_simp [hS0]; ring
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * mu * T / (θMax - θMin) ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have htri := abs_abs_sub_abs_le_abs_sub (θ' - (θMin + θMax) / 2) (θ - (θMin + θMax) / 2)
    simpa [sub_sub_sub_cancel_right, abs_sub_comm] using htri
  mu := mu
  mu_pos := hmu
  binding_capacity := by
    have hS : θMax - θMin ≠ 0 := ne_of_gt (sub_pos.mpr hMinMax)
    have hcongr : ∀ θ ∈ uIcc θMin θMax,
        (if θ ∈ Icc θMin θMax then
            (2 * mu * T / (θMax - θMin)) *
              (1 - 2 * |θ - (θMin + θMax) / 2| / (θMax - θMin))
          else 0) =
          (2 * mu * T / (θMax - θMin)) *
            (1 - 2 * |θ - (θMin + θMax) / 2| / (θMax - θMin)) := fun θ hθ ↦ by
      rw [uIcc_of_le (le_of_lt hMinMax)] at hθ; exact ite_eq_left hθ
    rw [intervalIntegral.integral_congr hcongr, integral_tent_eq hMinMax]
    field_simp [hS]

/-- Peak arrival rate of `triangularDemand`:
$\nu^{\mathrm{peak}} = 2\mu T / (\theta^+ - \theta^-)$. -/
theorem triangularDemand_peakRate (T θMin θMax mu : ℝ) (h0 : 0 ≤ θMin) (hMinMax : θMin < θMax)
    (hMaxT : θMax ≤ T) (hmu : 0 < mu) :
    (triangularDemand T θMin θMax mu h0 hMinMax hMaxT hmu).peakRate =
      2 * mu * T / (θMax - θMin) := by
  have hT : 0 < T := lt_of_le_of_lt h0 (lt_of_lt_of_le hMinMax hMaxT)
  have hS : 0 < θMax - θMin := sub_pos.mpr hMinMax
  have hm : (θMin + θMax) / 2 ∈ Icc θMin θMax := ⟨by linarith, by linarith⟩
  refine peakRate_eq_of_le_of_eq _ hm (fun θ hθ ↦ ?_) ?_
  · change θ ∈ Icc θMin θMax at hθ
    change (if θ ∈ Icc θMin θMax then (2 * mu * T / (θMax - θMin)) *
      (1 - 2 * |θ - (θMin + θMax) / 2| / (θMax - θMin)) else 0) ≤ _
    rw [ite_eq_left hθ]
    have hnn : 0 ≤ 2 * |θ - (θMin + θMax) / 2| / (θMax - θMin) := by positivity
    have hH : 0 ≤ 2 * mu * T / (θMax - θMin) := by positivity
    nlinarith
  · change (if (θMin + θMax) / 2 ∈ Icc θMin θMax then (2 * mu * T / (θMax - θMin)) *
      (1 - 2 * |(θMin + θMax) / 2 - (θMin + θMax) / 2| / (θMax - θMin)) else 0) = _
    rw [ite_eq_left hm]; simp

/-- Baseline symmetric triangular demand prior (`tab:baseline_parameters`):
$[\theta^-, \theta^+] = [60, 420] \subseteq [0, 480]$, $\mu = 3/2$, $N = 720$, $\nu^{\mathrm{peak}}
= 4$, $\nu^{\mathrm{peak}}/\mu = 8/3$. -/
noncomputable def baselineTriangularDemand : DemandDensity 480 :=
  triangularDemand 480 60 420 (3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Mildly sloped linear ramp arrival-rate density supported on $[60, 420] \subseteq [0, 480]$ with
$\nu(\theta) = 2 + (\theta - 240)/4000$ on $[60, 420]$, bottleneck capacity $\mu = 3/2$, total
mass $N = 720$, positive Lipschitz constant $L_\nu = 1/4000$, and peak rate
$\nu^{\mathrm{peak}} = 409/200$. Lies inside both the curvature regime `eq:cc_regime` and the exact
factor-$1$ smoothness threshold `eq:smoothness_threshold` of `cor:g_concavity_uniform`. -/
noncomputable def linearRampDemand : DemandDensity 480 where
  thetaMin := 60
  thetaMax := 420
  thetaMin_nonneg := by norm_num
  thetaMin_lt_thetaMax := by norm_num
  thetaMax_le_T := by norm_num
  nu θ := if θ ∈ Icc (60 : ℝ) 420 then 2 + (θ - 240) / 4000 else 0
  nu_nonneg θ := by
    split_ifs with hθ
    · linarith [hθ.1]
    · exact le_rfl
  nu_support θ hθ := ite_eq_right hθ
  lipConst := 1 / 4000
  lipConst_nonneg := by norm_num
  nu_lipschitz θ hθ θ' hθ' := by
    rw [ite_eq_left hθ, ite_eq_left hθ',
      show (2 + (θ - 240) / 4000) - (2 + (θ' - 240) / 4000) = (1 / 4000) * (θ - θ') by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4000)]
  mu := 3 / 2
  mu_pos := by norm_num
  binding_capacity := by
    have hcongr : ∀ θ ∈ uIcc (60 : ℝ) 420,
        (if θ ∈ Icc (60 : ℝ) 420 then 2 + (θ - 240) / 4000 else 0) =
          2 + (θ - 240) / 4000 := fun θ hθ ↦ by
      rw [uIcc_of_le (by norm_num)] at hθ; exact ite_eq_left hθ
    have hd : ∀ θ ∈ uIcc (60 : ℝ) 420,
        HasDerivAt (fun x : ℝ ↦ 2 * x + (x - 240) ^ 2 / 8000) (2 + (θ - 240) / 4000) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 θ := by
        simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ ↦ (x - 240) ^ 2 / 8000) ((θ - 240) / 4000) θ := by
        have hp : HasDerivAt (fun x : ℝ ↦ (x - 240) ^ 2) (2 * (θ - 240) ^ 1 * 1) θ := by
          simpa [Function.comp_def] using
            (hasDerivAt_pow 2 (θ - 240)).comp θ ((hasDerivAt_id θ).sub_const (240 : ℝ))
        convert hp.div_const (8000 : ℝ) using 1; ring
      exact h1.add h2
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.add
          ((continuous_id.sub continuous_const).div_const 4000)).intervalIntegrable 60 420)]
    norm_num

/-! ### Part 2: Appendix C Regime Checks and Joint Intended-Domain Non-Vacuity -/

private lemma baselineUniformDemand_peakRate : baselineUniformDemand.peakRate = 2 := by
  have h := uniformDemand_peakRate 480 60 420 (3 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h; exact h

private lemma baselineTriangularDemand_peakRate : baselineTriangularDemand.peakRate = 4 := by
  have h := triangularDemand_peakRate 480 60 420 (3 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h; exact h

private lemma linearRampDemand_peakRate : linearRampDemand.peakRate = 409 / 200 :=
  peakRate_eq_of_le_of_eq _ (θ₀ := 420) (by change (420 : ℝ) ∈ Icc 60 420; norm_num)
    (fun θ hθ ↦ by
      change θ ∈ Icc (60 : ℝ) 420 at hθ
      change (if θ ∈ Icc (60 : ℝ) 420 then 2 + (θ - 240) / 4000 else 0) ≤ 409 / 200
      rw [ite_eq_left hθ]; linarith [hθ.2])
    (by
      change (if (420 : ℝ) ∈ Icc (60 : ℝ) 420 then 2 + (420 - 240) / 4000 else 0) = 409 / 200
      rw [ite_eq_left (by norm_num)]; norm_num)

private lemma baselineUniformDemand_integral_mid {a b : ℝ} (ha : 60 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 420) :
    (∫ θ in a..b, baselineUniformDemand.nu θ) = 2 * (b - a) := by
  have hcongr : ∀ θ ∈ uIcc a b, baselineUniformDemand.nu θ = 2 := fun θ hθ ↦ by
    rw [uIcc_of_le hab] at hθ
    change (if θ ∈ Icc (60 : ℝ) 420 then (3 / 2 : ℝ) * 480 / (420 - 60) else 0) = 2
    rw [ite_eq_left ⟨le_trans ha hθ.1, le_trans hθ.2 hb⟩]; norm_num
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Appendix C regime check for the baseline uniform prior (`paper.tex:3470-3475, 3505-3508`):
$\nu^{\mathrm{peak}}/\mu = 4/3$, $\eta = 1/4$, $\ddot{c}_{\min}/\ddot{c}_{\max} = 1/2$,
$\phi(4/3) = 5/16$, and $\bar{k} = \lceil (1 - 1/4) / (1/2 - 5/16) \rceil = 4$. -/
theorem baselineUniform_cc_regime :
    baselineUniformDemand.peakRate / baselineUniformDemand.mu = 4 / 3 ∧
    1 - baselineUniformDemand.mu / baselineUniformDemand.peakRate = 1 / 4 ∧
    baselineCost.ddotMin / baselineCost.ddotMax = 1 / 2 ∧
    phi (baselineUniformDemand.peakRate / baselineUniformDemand.mu) = 5 / 16 ∧
    Nat.ceil ((1 - (1 / 4 : ℝ)) / (1 / 2 - (1 / 4 + (1 / 4) ^ 2))) = 4 := by
  have hpr : baselineUniformDemand.peakRate = 2 := baselineUniformDemand_peakRate
  have hmu : baselineUniformDemand.mu = 3 / 2 := rfl
  have hmin : baselineCost.ddotMin = 2 * (3 / 36000) := rfl
  have hmax : baselineCost.ddotMax = 2 * (6 / 36000) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpr, hmu]; norm_num
  · rw [hpr, hmu]; norm_num
  · rw [hmin, hmax]; norm_num
  · rw [hpr, hmu, phi_def]; norm_num
  · rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num

/-- Appendix C regime check for the baseline triangular prior (`paper.tex:3476-3480`):
$\nu^{\mathrm{peak}}/\mu = 8/3$, $\eta = 5/8$, $\phi(8/3) = 65/64$, and
$\ddot{c}_{\min}/\ddot{c}_{\max} = 1/2 < \phi(8/3)$, placing the triangular baseline outside
the curvature regime `eq:cc_regime`. -/
theorem baselineTriangular_outside_cc_regime :
    baselineTriangularDemand.peakRate / baselineTriangularDemand.mu = 8 / 3 ∧
    1 - baselineTriangularDemand.mu / baselineTriangularDemand.peakRate = 5 / 8 ∧
    phi (baselineTriangularDemand.peakRate / baselineTriangularDemand.mu) = 65 / 64 ∧
    baselineCost.ddotMin / baselineCost.ddotMax <
      phi (baselineTriangularDemand.peakRate / baselineTriangularDemand.mu) := by
  have hpr : baselineTriangularDemand.peakRate = 4 := baselineTriangularDemand_peakRate
  have hmu : baselineTriangularDemand.mu = 3 / 2 := rfl
  have hmin : baselineCost.ddotMin = 2 * (3 / 36000) := rfl
  have hmax : baselineCost.ddotMax = 2 * (6 / 36000) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpr, hmu]; norm_num
  · rw [hpr, hmu]; norm_num
  · rw [hpr, hmu, phi_def]; norm_num
  · rw [hpr, hmu, hmin, hmax, phi_def]; norm_num

private lemma interior_congested_witness {d : DemandDensity 480} (hmin : d.thetaMin = 60)
    (hmax : d.thetaMax = 420) (hmu : d.mu = 3 / 2)
    (hnu : ∀ θ ∈ Icc (60 : ℝ) 420, (3 / 2 : ℝ) ≤ d.nu θ) {Δmax : ℝ} (hΔ : 0 < Δmax) :
    ∃ (g : SlotGrid 480) (θ : ℝ) (k : ℕ),
      g.delta ≤ Δmax ∧ θ ∈ Icc (0 : ℝ) 480 ∧ 1 ≤ k ∧ k + 1 < g.M ∧
        d.thetaMin ≤ g.slotLeft (k - 1) ∧ g.slotRight (k + 1) ≤ d.thetaMax ∧
        g.delta ≤ g.slotWidth d k := by
  set M := max 16 (Nat.ceil (480 / Δmax))
  have hM16 : 16 ≤ M := le_max_left _ _
  set g : SlotGrid 480 := ⟨M, by omega, by norm_num⟩
  have hM_ge : (480 : ℝ) / Δmax ≤ (M : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 16 (Nat.ceil (480 / Δmax)))
  have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hg_le : g.delta ≤ Δmax := by
    rw [g.delta_def, div_le_iff₀ hM_real]; linarith [(div_le_iff₀ hΔ).mp hM_ge]
  set k := M / 2
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hkM : k + 1 < g.M := by change M / 2 + 1 < M; omega
  have hL : d.thetaMin ≤ g.slotLeft (k - 1) := by
    rw [hmin, g.slotLeft_def, g.delta_def]
    have h1 : (M : ℝ) ≤ 8 * ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by dsimp [k]; omega : M ≤ 8 * (k - 1))
    rw [mul_div_assoc', le_div_iff₀ hM_real]; linarith
  have hR : g.slotRight (k + 1) ≤ d.thetaMax := by
    rw [hmax, g.slotRight_def, g.delta_def]
    have h1 : 8 * (((k + 1 + 1 : ℕ) : ℝ)) ≤ 7 * (M : ℝ) := by
      exact_mod_cast (by dsimp [k]; omega : 8 * (k + 2) ≤ 7 * M)
    rw [mul_div_assoc', div_le_iff₀ hM_real]; linarith
  have hkL : 60 ≤ g.slotLeft k := by
    rw [← hmin]; exact le_trans hL (by
      rw [g.slotLeft_def, g.slotLeft_def]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) (le_of_lt g.delta_pos))
  have hkR : g.slotRight k ≤ 420 := by
    rw [← hmax]; exact le_trans (by
      rw [g.slotRight_def, g.slotRight_def]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (k + 1))
        (le_of_lt g.delta_pos)) hR
  have hcong : g.delta ≤ g.slotWidth d k := by
    have hle : (∫ _ in g.slotLeft k..g.slotRight k, (3 / 2 : ℝ)) ≤
        ∫ θ in g.slotLeft k..g.slotRight k, d.nu θ :=
      intervalIntegral.integral_mono_on (g.slotLeft_le_slotRight k) intervalIntegrable_const
        (d.intervalIntegrable_nu _ _) fun θ hθ ↦ hnu θ ⟨le_trans hkL hθ.1, le_trans hθ.2 hkR⟩
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show g.slotRight k - g.slotLeft k = g.delta by
        rw [g.slotLeft_eq_slotCenter_sub, g.slotRight_eq_slotCenter_add]; ring] at hle
    rw [g.slotWidth_def, g.slotDemand_def, hmu]; linarith
  exact ⟨g, 240, k, hg_le, by norm_num, hk1, hkM, hL, hR, hcong⟩

/-- Joint intended-domain non-vacuity of `SlotGrid.epsStrategyproofParam_le_quadratic`
(`thm:eps_quadratic_global`) and `SlotGrid.marginalGain_second_diff_uniform`
(`cor:g_concavity_uniform`) on `(baselineUniformDemand, baselineCost)`, including an explicit
witness of an interior congested slot satisfying all premises of the uniform discrete concavity
bound. -/
theorem nonvacuity_eps_quadratic_uniform :
    (∀ g : SlotGrid 480,
      g.epsStrategyproofParam baselineUniformDemand baselineCost.toScheduleCostBase 0 ≤
        (1 / 225 : ℝ) * g.delta ^ 2) ∧
    (∃ Δmax > 0,
      (∀ (g : SlotGrid 480), g.delta ≤ Δmax →
        ∀ θ ∈ Icc (0 : ℝ) 480, ∀ k : ℕ, 1 ≤ k → k + 1 < g.M →
          baselineUniformDemand.thetaMin ≤ g.slotLeft (k - 1) →
          g.slotRight (k + 1) ≤ baselineUniformDemand.thetaMax →
          g.delta ≤ g.slotWidth baselineUniformDemand k →
          g.marginalGain baselineUniformDemand baselineCost.toScheduleCostBase 0 θ k -
              g.marginalGain baselineUniformDemand baselineCost.toScheduleCostBase 0 θ (k - 1) ≤
            -(1 / 32000 : ℝ) * g.delta ^ 2) ∧
      (∃ (g : SlotGrid 480) (θ : ℝ) (k : ℕ),
        g.delta ≤ Δmax ∧ θ ∈ Icc (0 : ℝ) 480 ∧ 1 ≤ k ∧ k + 1 < g.M ∧
          baselineUniformDemand.thetaMin ≤ g.slotLeft (k - 1) ∧
          g.slotRight (k + 1) ≤ baselineUniformDemand.thetaMax ∧
          g.delta ≤ g.slotWidth baselineUniformDemand k)) := by
  obtain ⟨hpr_mu, heta, hcurv_eq, hphi_eq, hceil_eq⟩ := baselineUniform_cc_regime
  have hcurv_eta :
      (1 - baselineUniformDemand.mu / baselineUniformDemand.peakRate) +
        (1 - baselineUniformDemand.mu / baselineUniformDemand.peakRate) ^ 2 <
        baselineCost.ddotMin / baselineCost.ddotMax := by
    rw [heta, hcurv_eq]; norm_num
  have hcurv_phi :
      phi (baselineUniformDemand.peakRate / baselineUniformDemand.mu) <
        baselineCost.ddotMin / baselineCost.ddotMax := by
    rw [hphi_eq, hcurv_eq]; norm_num
  have hlip0 : baselineUniformDemand.lipConst = 0 := rfl
  have hdmax : baselineCost.ddotMax = 1 / 3000 := by
    change 2 * (6 / 36000 : ℝ) = 1 / 3000; norm_num
  have hsmooth :
      baselineCost.cDotMax * baselineUniformDemand.lipConst / baselineUniformDemand.mu <
        baselineCost.ddotMax *
          (baselineCost.ddotMin / baselineCost.ddotMax -
            phi (baselineUniformDemand.peakRate / baselineUniformDemand.mu)) := by
    rw [hlip0, hcurv_eq, hphi_eq, hdmax]; norm_num
  constructor
  · intro g
    have hq := SlotGrid.epsStrategyproofParam_le_quadratic baselineUniformDemand baselineCost
      hcurv_eta
    have hkBar :
        Nat.ceil ((1 - (1 - baselineUniformDemand.mu / baselineUniformDemand.peakRate)) /
          (baselineCost.ddotMin / baselineCost.ddotMax -
            ((1 - baselineUniformDemand.mu / baselineUniformDemand.peakRate) +
              (1 - baselineUniformDemand.mu / baselineUniformDemand.peakRate) ^ 2))) = 4 := by
      rw [heta, hcurv_eq]; exact hceil_eq
    have hconst : SlotGrid.epsConstant baselineUniformDemand baselineCost 4 = 1 / 225 := by
      rw [SlotGrid.epsConstant_def, hdmax, hpr_mu]; norm_num
    have hbound := hq.2 g
    rw [hkBar, hconst] at hbound
    exact hbound
  · obtain ⟨Δmax, hΔmax_pos, hunif⟩ :=
      SlotGrid.marginalGain_second_diff_uniform baselineUniformDemand baselineCost hcurv_phi hsmooth
    refine ⟨Δmax, hΔmax_pos, ?_, interior_congested_witness rfl rfl rfl (fun θ hθ ↦ by
      change (3 / 2 : ℝ) ≤ if θ ∈ Icc (60 : ℝ) 420 then (3 / 2 : ℝ) * 480 / (420 - 60) else 0
      rw [ite_eq_left hθ]; norm_num) hΔmax_pos⟩
    intro g hg θ hθ k hk1 hkM hL hR hcong
    have hsec := hunif g hg θ hθ k hk1 hkM hL hR hcong
    have hcoef :
        -((baselineCost.ddotMax *
            (baselineCost.ddotMin / baselineCost.ddotMax -
              phi (baselineUniformDemand.peakRate / baselineUniformDemand.mu)) -
            baselineCost.cDotMax * baselineUniformDemand.lipConst /
              baselineUniformDemand.mu) / 2) = -(1 / 32000 : ℝ) := by
      rw [hlip0, hcurv_eq, hphi_eq, hdmax]; norm_num
    rwa [hcoef] at hsec

/-- Joint intended-domain non-vacuity of `SlotGrid.epsStrategyproofParam_le_quarter_quadratic` on
`(baselineTriangularDemand, baselineCost)`: even outside the curvature regime `eq:cc_regime`,
$\varepsilon^*(\Delta) \le \frac{1}{4500}\Delta^2$ holds for every uniform slot grid `g` at
`t₀ = 0`. -/
theorem nonvacuity_eps_quadratic_triangular (g : SlotGrid 480) :
    g.epsStrategyproofParam baselineTriangularDemand baselineCost.toScheduleCostBase 0 ≤
      (1 / 4500 : ℝ) * g.delta ^ 2 := by
  have hbound :=
    g.epsStrategyproofParam_le_quarter_quadratic baselineTriangularDemand baselineCost
  have hpr : baselineTriangularDemand.peakRate / baselineTriangularDemand.mu = 8 / 3 :=
    baselineTriangular_outside_cc_regime.1
  have hdmax : baselineCost.ddotMax = 1 / 3000 := by
    change 2 * (6 / 36000 : ℝ) = 1 / 3000; norm_num
  have hconst :
      (1 / 4 : ℝ) * baselineCost.ddotMax *
          (baselineTriangularDemand.peakRate / baselineTriangularDemand.mu) = 1 / 4500 := by
    rw [hdmax, hpr]; norm_num
  rwa [hconst] at hbound

/-- Joint intended-domain non-vacuity of `SlotGrid.efficiencyLoss_quadratic` and
`SlotGrid.efficiencyLoss_le_explicit` (`thm:eff_loss_quadratic`) on
`(baselineTriangularDemand, baselineCost)`, with explicit constant $N C_L = 191/180$ for all
sufficiently small $\Delta$. -/
theorem nonvacuity_eff_loss_quadratic :
    (∃ C_L > 0, ∀ g : SlotGrid 480,
      g.efficiencyLoss baselineTriangularDemand baselineCost ≤
        baselineTriangularDemand.totalMass * C_L * g.delta ^ 2) ∧
    (∃ Δ₀ > 0, ∀ g : SlotGrid 480, g.delta ≤ Δ₀ →
      g.efficiencyLoss baselineTriangularDemand baselineCost ≤ (191 / 180 : ℝ) * g.delta ^ 2) := by
  obtain ⟨Δ₀, hΔ₀_pos, hexp⟩ :=
    SlotGrid.efficiencyLoss_le_explicit baselineTriangularDemand baselineCost
  refine ⟨SlotGrid.efficiencyLoss_quadratic baselineTriangularDemand baselineCost,
    Δ₀, hΔ₀_pos, fun g hδ ↦ ?_⟩
  have hbound := hexp g hδ
  have hpr : baselineTriangularDemand.peakRate / baselineTriangularDemand.mu = 8 / 3 :=
    baselineTriangular_outside_cc_regime.1
  have hdmax : baselineCost.ddotMax = 1 / 3000 := by
    change 2 * (6 / 36000 : ℝ) = 1 / 3000; norm_num
  have hmass : baselineTriangularDemand.totalMass = 720 := by
    rw [baselineTriangularDemand.totalMass_eq]
    change (3 / 2 : ℝ) * 480 = 720
    norm_num
  have hconst :
      baselineTriangularDemand.totalMass * effLossConst baselineTriangularDemand baselineCost =
        191 / 180 := by
    rw [hmass, effLossConst_def, hdmax, hpr]
    norm_num
  rwa [hconst] at hbound

/-- Joint intended-domain non-vacuity of `SlotGrid.noTollEpsParam_lower_bound_of_peakRate_gt_mu`
(`prop:NP_lower_bound`) on both `(baselineUniformDemand, baselineCost)` and
`(baselineTriangularDemand, baselineCost)`. -/
theorem nonvacuity_noToll_lower_bound :
    (∃ c₀ > 0, ∃ Δ₀ > 0, ∀ g : SlotGrid 480, g.delta ≤ Δ₀ →
      c₀ ≤ g.noTollEpsParam baselineUniformDemand baselineCost.toScheduleCostBase
        (g.slotOptStart baselineUniformDemand baselineCost)) ∧
    (∃ c₀ > 0, ∃ Δ₀ > 0, ∀ g : SlotGrid 480, g.delta ≤ Δ₀ →
      c₀ ≤ g.noTollEpsParam baselineTriangularDemand baselineCost.toScheduleCostBase
        (g.slotOptStart baselineTriangularDemand baselineCost)) := by
  have hu : baselineUniformDemand.mu < baselineUniformDemand.peakRate := by
    rw [baselineUniformDemand_peakRate]
    change (3 / 2 : ℝ) < 2; norm_num
  have ht : baselineTriangularDemand.mu < baselineTriangularDemand.peakRate := by
    rw [baselineTriangularDemand_peakRate]
    change (3 / 2 : ℝ) < 4; norm_num
  exact ⟨SlotGrid.noTollEpsParam_lower_bound_of_peakRate_gt_mu
      baselineUniformDemand baselineCost hu,
    SlotGrid.noTollEpsParam_lower_bound_of_peakRate_gt_mu
      baselineTriangularDemand baselineCost ht⟩

/-- Joint intended-domain non-vacuity of `SlotGrid.abs_toll_sub_contToll_le` (Section 7.2):
unconditionally on both `(baselineUniformDemand, baselineCost)` and
`(baselineTriangularDemand, baselineCost)`, $|p^*_\Delta(t) - p^*_0(t)| \le \frac{2}{25}\Delta$
for every uniform slot grid `g` and $t \in [0, 480]$ at $t_0 = 0$. -/
theorem nonvacuity_toll_convergence (g : SlotGrid 480) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 480) :
    |g.toll baselineUniformDemand baselineCost.toScheduleCostBase 0 t -
        contToll baselineUniformDemand baselineCost.toScheduleCostBase 0 t| ≤
      (2 / 25 : ℝ) * g.delta ∧
    |g.toll baselineTriangularDemand baselineCost.toScheduleCostBase 0 t -
        contToll baselineTriangularDemand baselineCost.toScheduleCostBase 0 t| ≤
      (2 / 25 : ℝ) * g.delta := by
  have hconst : baselineCost.ddotMax * 480 / 2 = 2 / 25 := by
    change (2 * (6 / 36000 : ℝ)) * 480 / 2 = 2 / 25; norm_num
  have hu := g.abs_toll_sub_contToll_le baselineUniformDemand baselineCost ht
  have htr := g.abs_toll_sub_contToll_le baselineTriangularDemand baselineCost ht
  rw [hconst] at hu htr
  exact ⟨hu, htr⟩

/-- Joint intended-domain non-vacuity of `SlotGrid.marginalGain_second_diff_uniform`
(`cor:g_concavity_uniform`, `eq:smoothness_threshold`) with strictly positive density Lipschitz
constant on `(linearRampDemand, baselineCost)`: verifies $L_\nu = 1/4000 > 0$, the curvature
margin $\phi(\nu^{\mathrm{peak}}/\mu) < \ddot{c}_{\min}/\ddot{c}_{\max}$, the exact factor-$1$
smoothness threshold $\dot{c}_{\max} L_\nu / \mu < \ddot{c}_{\max} m$, and an explicit interior
congested slot witness. -/
theorem nonvacuity_concavity_uniform_nonzero_lip :
    0 < linearRampDemand.lipConst ∧
    phi (linearRampDemand.peakRate / linearRampDemand.mu) <
      baselineCost.ddotMin / baselineCost.ddotMax ∧
    baselineCost.cDotMax * linearRampDemand.lipConst / linearRampDemand.mu <
      baselineCost.ddotMax *
        (baselineCost.ddotMin / baselineCost.ddotMax -
          phi (linearRampDemand.peakRate / linearRampDemand.mu)) ∧
    (∃ Δmax > 0,
      (∀ (g : SlotGrid 480), g.delta ≤ Δmax →
        ∀ θ ∈ Icc (0 : ℝ) 480, ∀ k : ℕ, 1 ≤ k → k + 1 < g.M →
          linearRampDemand.thetaMin ≤ g.slotLeft (k - 1) →
          g.slotRight (k + 1) ≤ linearRampDemand.thetaMax →
          g.delta ≤ g.slotWidth linearRampDemand k →
          g.marginalGain linearRampDemand baselineCost.toScheduleCostBase 0 θ k -
              g.marginalGain linearRampDemand baselineCost.toScheduleCostBase 0 θ (k - 1) ≤
            -(1 / 100000 : ℝ) * g.delta ^ 2) ∧
      (∃ (g : SlotGrid 480) (θ : ℝ) (k : ℕ),
        g.delta ≤ Δmax ∧ θ ∈ Icc (0 : ℝ) 480 ∧ 1 ≤ k ∧ k + 1 < g.M ∧
          linearRampDemand.thetaMin ≤ g.slotLeft (k - 1) ∧
          g.slotRight (k + 1) ≤ linearRampDemand.thetaMax ∧
          g.delta ≤ g.slotWidth linearRampDemand k)) := by
  have hpr : linearRampDemand.peakRate = 409 / 200 := linearRampDemand_peakRate
  have hmu : linearRampDemand.mu = 3 / 2 := rfl
  have hlip : linearRampDemand.lipConst = 1 / 4000 := rfl
  have hdmin : baselineCost.ddotMin = 2 * (3 / 36000) := rfl
  have hdmax : baselineCost.ddotMax = 2 * (6 / 36000) := rfl
  have hcdot : baselineCost.cDotMax = 2 * (6 / 36000) * 480 := rfl
  have hlip_pos : 0 < linearRampDemand.lipConst := by rw [hlip]; norm_num
  have hcurv : phi (linearRampDemand.peakRate / linearRampDemand.mu) <
      baselineCost.ddotMin / baselineCost.ddotMax := by
    rw [hpr, hmu, hdmin, hdmax, phi_def]; norm_num
  have hsmooth :
      baselineCost.cDotMax * linearRampDemand.lipConst / linearRampDemand.mu <
        baselineCost.ddotMax *
          (baselineCost.ddotMin / baselineCost.ddotMax -
            phi (linearRampDemand.peakRate / linearRampDemand.mu)) := by
    rw [hpr, hmu, hlip, hdmin, hdmax, hcdot, phi_def]; norm_num
  obtain ⟨Δmax, hΔmax_pos, hunif⟩ :=
    SlotGrid.marginalGain_second_diff_uniform linearRampDemand baselineCost hcurv hsmooth
  refine ⟨hlip_pos, hcurv, hsmooth, Δmax, hΔmax_pos, ?_,
    interior_congested_witness rfl rfl rfl (fun θ hθ ↦ by
      change (3 / 2 : ℝ) ≤ if θ ∈ Icc (60 : ℝ) 420 then 2 + (θ - 240) / 4000 else 0
      rw [ite_eq_left hθ]; linarith [hθ.1]) hΔmax_pos⟩
  intro g hg θ hθ k hk1 hkM hL hR hcong
  have hsec := hunif g hg θ hθ k hk1 hkM hL hR hcong
  have hgap_ge : (1 / 100000 : ℝ) ≤
      (baselineCost.ddotMax *
        (baselineCost.ddotMin / baselineCost.ddotMax -
          phi (linearRampDemand.peakRate / linearRampDemand.mu)) -
        baselineCost.cDotMax * linearRampDemand.lipConst / linearRampDemand.mu) / 2 := by
    rw [hpr, hmu, hlip, hdmin, hdmax, hcdot, phi_def]; norm_num
  nlinarith [sq_nonneg g.delta]

/-- Joint intended-domain non-vacuity of `SlotGrid.optimal_flow_sorted_ae_window` and
`SlotGrid.sortedFlow_isOptimal` on `(baselineUniformDemand, baselineCost)` with six slots
($M = 6$, $\Delta = 80$): `sortedFlow` is feasible, globally optimal, and almost-everywhere
sorted under strict convexity of `baselineCost` on $[-480, 480]$. -/
theorem nonvacuity_optimal_flow_sorted_ae :
    let g : SlotGrid 480 := ⟨6, by omega, by norm_num⟩
    let q := g.sortedFlow baselineUniformDemand 0
    g.IsFeasibleFlow baselineUniformDemand 0 q ∧
    (∀ q', g.IsFeasibleFlow baselineUniformDemand 0 q' →
      g.dsoObjective baselineCost.toScheduleCostBase 0 q ≤
        g.dsoObjective baselineCost.toScheduleCostBase 0 q') ∧
    (∃ N ⊆ Ioc (0 : ℝ) (0 + 480), volume N = 0 ∧
      ∀ ⦃i j : Fin g.M⦄, i.1 < j.1 →
        ∀ ⦃t⦄, t ∈ Ioc 0 (0 + 480) \ N → 0 < q i t →
        ∀ ⦃t'⦄, t' ∈ Ioc 0 (0 + 480) \ N → 0 < q j t' → t ≤ t') := by
  let g : SlotGrid 480 := ⟨6, by omega, by norm_num⟩
  have hfeas := g.sortedFlow_isFeasible baselineUniformDemand 0
  have hopt : ∀ q', g.IsFeasibleFlow baselineUniformDemand 0 q' →
      g.dsoObjective baselineCost.toScheduleCostBase 0 (g.sortedFlow baselineUniformDemand 0) ≤
        g.dsoObjective baselineCost.toScheduleCostBase 0 q' :=
    fun _ hq' ↦ g.sortedFlow_isOptimal baselineUniformDemand baselineCost.toScheduleCostBase 0 hq'
  have hsort := g.optimal_flow_sorted_ae_window baselineUniformDemand
    baselineCost.toScheduleCostBase baselineCost.strictConvexOn_profile hfeas
    (hopt _ hfeas)
  exact ⟨hfeas, hopt, by simpa only [zero_add] using hsort⟩

/-- Joint intended-domain non-vacuity of `SlotGrid.toll_lipschitz_window` and
`SlotGrid.toll_slotOptStart_end` on `(baselineUniformDemand, baselineCost)` with sixteen slots
($M = 16$, $\Delta = 30$): verifies $|p^*_\Delta(60) - p^*_\Delta(420)| \le 288/5$ on $[0, 480]$
and right-endpoint vanishing $p^*_\Delta(\tilde{a} + 480) = 0$. -/
theorem nonvacuity_toll_lipschitz_and_end :
    let g : SlotGrid 480 := ⟨16, by omega, by norm_num⟩
    |g.toll baselineUniformDemand baselineCost.toScheduleCostBase 0 60 -
        g.toll baselineUniformDemand baselineCost.toScheduleCostBase 0 420| ≤ 288 / 5 ∧
    g.toll baselineUniformDemand baselineCost.toScheduleCostBase
        (g.slotOptStart baselineUniformDemand baselineCost)
        (g.slotOptStart baselineUniformDemand baselineCost + 480) = 0 := by
  let g : SlotGrid 480 := ⟨16, by omega, by norm_num⟩
  have hlip := g.toll_lipschitz_window baselineUniformDemand baselineCost
    (t := 60) (t' := 420) (by norm_num) (by norm_num)
  have hval : baselineCost.cDotMax * |(60 : ℝ) - 420| = 288 / 5 := by
    change (2 * (6 / 36000 : ℝ) * 480) * |(60 : ℝ) - 420| = 288 / 5
    norm_num
  rw [hval] at hlip
  exact ⟨hlip, g.toll_slotOptStart_end baselineUniformDemand baselineCost⟩

/-- Joint intended-domain non-vacuity of `SlotGrid.within_slot_mean_error_delta_sq` on
`(baselineUniformDemand, baselineCost)` with sixteen slots ($M = 16$, $\Delta = 30$): slot $3$
covers $[90, 120] \subseteq [60, 420]$ with integer demand $d(s_3) = 60 \ge 1$, and at
$\theta = 105 \in [90, 120]$ the discrete-to-continuous mean error on $[0, 480]$ ($t_0 = 0$) is at
most $2/45$. -/
theorem nonvacuity_within_slot_mean_error :
    let g : SlotGrid 480 := ⟨16, by omega, by norm_num⟩
    g.slotDemand baselineUniformDemand 3 = (60 : ℕ) ∧
    (105 : ℝ) ∈ Icc (g.slotLeft 3) (g.slotRight 3) ∧
    |g.discreteDecisionCost baselineUniformDemand baselineCost.toScheduleCostBase 0 3 60 105 -
        g.decisionCost baselineUniformDemand baselineCost.toScheduleCostBase 0 3 105| ≤
      2 / 45 := by
  let g : SlotGrid 480 := ⟨16, by omega, by norm_num⟩
  have hδ : g.delta = 30 := by rw [g.delta_def]; norm_num
  have hL : g.slotLeft 3 = 90 := by rw [g.slotLeft_def, hδ]; norm_num
  have hR : g.slotRight 3 = 120 := by rw [g.slotRight_def, hδ]; norm_num
  have hdem : g.slotDemand baselineUniformDemand 3 = (60 : ℕ) := by
    rw [g.slotDemand_def, hL, hR,
      baselineUniformDemand_integral_mid (a := 90) (b := 120)
        (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have herr := g.within_slot_mean_error_delta_sq baselineUniformDemand baselineCost
    (i := 3) (by dsimp [g]; omega) (m := 60) (by omega) hdem (θ := 105) (by norm_num)
  have hpr : baselineUniformDemand.peakRate / baselineUniformDemand.mu = 4 / 3 :=
    baselineUniform_cc_regime.1
  have hconst : (baselineCost.ddotMax / 12) *
      (baselineUniformDemand.peakRate / baselineUniformDemand.mu) ^ 2 * g.delta ^ 2 = 2 / 45 := by
    rw [hpr, hδ]
    change (2 * (6 / 36000 : ℝ) / 12) * (4 / 3) ^ 2 * 30 ^ 2 = 2 / 45
    norm_num
  rw [hconst] at herr
  exact ⟨hdem, by rw [hL, hR]; norm_num, herr⟩

/-- Joint intended-domain non-vacuity of `contDecisionCost_lt_of_nu_pos` on
`(baselineUniformDemand, baselineCost)`: since $\nu(\xi) = 2 > 0$ on $(60, 420)$, truthful
reporting at $\theta = 120$ strictly beats misreporting $\hat{\theta} = 300$ at $t_0 = 0$. -/
theorem nonvacuity_contDecisionCost_strict :
    contDecisionCost baselineUniformDemand baselineCost.toScheduleCostBase 0 120 120 <
      contDecisionCost baselineUniformDemand baselineCost.toScheduleCostBase 0 300 120 := by
  refine contDecisionCost_lt_of_nu_pos baselineUniformDemand baselineCost ?_
    (θ := 120) (θhat := 300)
    (by change (120 : ℝ) ∈ Icc 60 420; norm_num)
    (by change (300 : ℝ) ∈ Icc 60 420; norm_num) (by norm_num)
  intro ξ hξ
  change ξ ∈ Ioo (60 : ℝ) 420 at hξ
  change 0 < if ξ ∈ Icc (60 : ℝ) 420 then (3 / 2 : ℝ) * 480 / (420 - 60) else 0
  rw [ite_eq_left ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩]
  norm_num

/-- Joint intended-domain non-vacuity of `SlotGrid.efficiencyLoss_le_linear` on
`(baselineUniformDemand, baselineCost)`. -/
theorem nonvacuity_efficiencyLoss_linear :
    ∃ C_lin > 0, ∀ g : SlotGrid 480,
      g.efficiencyLoss baselineUniformDemand baselineCost ≤
        baselineUniformDemand.totalMass * C_lin * g.delta :=
  SlotGrid.efficiencyLoss_le_linear baselineUniformDemand baselineCost

end

end Papers.arxiv_2606_17400
