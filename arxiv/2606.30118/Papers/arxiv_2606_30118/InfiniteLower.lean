module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-hun Kim, Vianney Perchet, "Effective
   Horizons for Prophet Inequalities with Discounted I.I.D. Rewards", arXiv:2606.30118 (v2),
   https://arxiv.org/abs/2606.30118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30118.EffectiveHorizon
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Infinite-Horizon Continuous-Decay Lower Bound

Formalization of the infinite-horizon continuous-decay lower bound ($S = n = \infty$, common
discount factor $\widetilde{\gamma} \in [0, 1)$): effective-horizon truncation, survival power
integrability, monotone convergence to `infProphetSup`, stopping-time reward evaluation for
`infFirstAcceptTime`, and probability-space competitive-ratio lower bounds.

## Main declarations
- `infThresholdExpectedReward`, `unitPhaseDecayedMaxIntegral`,
  `infContinuousDecayProphetIntegral`.
- `integrableOn_one_sub_cdf_rpow_of_ge_one`, `integrable_infProphetSup_of_iid`,
  `tendsto_expectedProphetMax_infDecayedReward`, `isStoppingTime_infFirstAcceptTime`,
  `expectedInfProphetSup_le_effectiveHorizonMaxIntegral`,
  `expectedInfStoppedReward_infFirstAcceptTime_eq`.
- `infThresholdBound_le_continuousDecay_competitiveRatio_of_iid_continuous`,
  `infThresholdBound_le_continuousDecay_competitiveRatio_of_iid_tieBreak`.

## Source correspondence
- `infinite.tex` (Section 7, Theorem 9) and `proof_continuous_decay_lower.tex` (Appendix B.8);
  source discrepancies: None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2606_30118

/-! ### Analytic infinite-horizon continuous-decay lower bound -/

/-- Positivity of $B_\infty(\widetilde{\gamma}) = (1 - \widetilde{\gamma})^{-1}$. -/
theorem infEffectiveHorizon_pos {g : ℝ} (hg1 : g < 1) : 0 < infEffectiveHorizon g := by
  rw [infEffectiveHorizon_def]; exact inv_pos.mpr (sub_pos.mpr hg1)

/-- For $\widetilde{\gamma} \in [0, 1)$, $B_\infty(\widetilde{\gamma}) \ge 1$. -/
theorem one_le_infEffectiveHorizon {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) :
    1 ≤ infEffectiveHorizon g := by
  rw [infEffectiveHorizon_def]; exact one_le_inv₀ (sub_pos.mpr hg1) |>.mpr (sub_le_self 1 hg0)

/-- Geometric series $\sum_i \widetilde{\gamma}^i$ sums to $B_\infty(\widetilde{\gamma})$. -/
theorem hasSum_geom_infEffectiveHorizon {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) :
    HasSum (fun i : ℕ ↦ g ^ i) (infEffectiveHorizon g) := by
  rw [infEffectiveHorizon_def]; exact hasSum_geometric_of_lt_one hg0 hg1

/-- Identity $\sum_{i=0}^\infty \widetilde{\gamma}^i = B_\infty(\widetilde{\gamma})$. -/
theorem tsum_geom_eq_infEffectiveHorizon {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) :
    (∑' i : ℕ, g ^ i) = infEffectiveHorizon g :=
  (hasSum_geom_infEffectiveHorizon hg0 hg1).tsum_eq

/-- For $\widetilde{\gamma} \ge 0$, $(1 + \widetilde{\gamma})^{-1} > 0$. -/
theorem infThresholdBound_pos {g : ℝ} (hg0 : 0 ≤ g) : 0 < infThresholdBound g := by
  rw [infThresholdBound_def]; exact inv_pos.mpr (by linarith)

/-- Identity $(1 + \widetilde{\gamma})^{-1} B_\infty(\widetilde{\gamma}) =
(1 - \widetilde{\gamma}^2)^{-1}$. -/
theorem infThresholdBound_mul_infEffectiveHorizon (g : ℝ) :
    infThresholdBound g * infEffectiveHorizon g = (1 - g ^ 2)⁻¹ := by
  rw [infThresholdBound_def, infEffectiveHorizon_def, ← mul_inv]; congr 1; ring

/-- Infinite-horizon threshold expected reward series $\sum_i (\widetilde{\gamma}^2)^i m$. -/
noncomputable def infThresholdExpectedReward (g tailMoment : ℝ) : ℝ :=
  ∑' i : ℕ, (g * g) ^ i * tailMoment

/-- Unfolding lemma for `infThresholdExpectedReward`. -/
theorem infThresholdExpectedReward_def (g tailMoment : ℝ) :
    infThresholdExpectedReward g tailMoment = ∑' i : ℕ, (g * g) ^ i * tailMoment := by rfl

/-- Geometric series convergence of `infThresholdExpectedReward`. -/
theorem hasSum_infThresholdExpectedReward {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (tailMoment : ℝ) :
    HasSum (fun i : ℕ ↦ (g * g) ^ i * tailMoment) ((1 - g ^ 2)⁻¹ * tailMoment) := by
  rw [show g ^ 2 = g * g by ring]
  exact (hasSum_geometric_of_lt_one (mul_nonneg hg0 hg0) (by nlinarith)).mul_right tailMoment

/-- Closed-form evaluation of `infThresholdExpectedReward` for $\widetilde{\gamma} \in [0, 1)$. -/
theorem infThresholdExpectedReward_eq_inv_one_sub_sq_mul {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (tailMoment : ℝ) :
    infThresholdExpectedReward g tailMoment = (1 - g ^ 2)⁻¹ * tailMoment :=
  (hasSum_infThresholdExpectedReward hg0 hg1 tailMoment).tsum_eq

/-- Factorization of `infThresholdExpectedReward` via $(1 + \widetilde{\gamma})^{-1}$ and
$B_\infty(\widetilde{\gamma})$. -/
theorem infThresholdExpectedReward_eq_infThresholdBound_mul {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (tailMoment : ℝ) :
    infThresholdExpectedReward g tailMoment =
      infThresholdBound g * (infEffectiveHorizon g * tailMoment) := by
  rw [infThresholdExpectedReward_eq_inv_one_sub_sq_mul hg0 hg1,
    ← infThresholdBound_mul_infEffectiveHorizon, mul_assoc]

/-- Fractional survival-integral truncation bound at $B_\infty(\widetilde{\gamma})$. -/
theorem effectiveHorizonMaxIntegral_infEffectiveHorizon_le_mul_tail {F : ℝ → ℝ}
    {g α₁ tailMoment : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hα₁ : 0 ≤ α₁)
    (hF0 : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ F z) (hF1 : ∀ z ∈ Ioi (0 : ℝ), F z ≤ 1)
    (hInt : IntegrableOn (fun z ↦ 1 - F z) (Ioi α₁))
    (hTail : (1 - g) * α₁ + (∫ z in Ioi α₁, (1 - F z)) ≤ tailMoment) :
    effectiveHorizonMaxIntegral F (infEffectiveHorizon g) ≤
      infEffectiveHorizon g * tailMoment := by
  have h2 : α₁ + infEffectiveHorizon g * ∫ z in Ioi α₁, (1 - F z) =
      infEffectiveHorizon g * ((1 - g) * α₁ + ∫ z in Ioi α₁, (1 - F z)) := by
    have hne := ne_of_gt (sub_pos.mpr hg1); rw [infEffectiveHorizon_def]; field_simp
  exact le_trans (effectiveHorizonMaxIntegral_le_add_mul_tail
      (one_le_infEffectiveHorizon hg0 hg1) hα₁ hF0 hF1 hInt)
    (h2 ▸ mul_le_mul_of_nonneg_left hTail (infEffectiveHorizon_pos hg1).le)

/-- Equality-hypothesis variant of the fractional survival-integral truncation bound. -/
theorem effectiveHorizonMaxIntegral_infEffectiveHorizon_le_mul_tail_of_eq {F : ℝ → ℝ}
    {g α₁ tailMoment : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hα₁ : 0 ≤ α₁)
    (hF0 : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ F z) (hF1 : ∀ z ∈ Ioi (0 : ℝ), F z ≤ 1)
    (hInt : IntegrableOn (fun z ↦ 1 - F z) (Ioi α₁))
    (hTail : tailMoment = (1 - g) * α₁ + ∫ z in Ioi α₁, (1 - F z)) :
    effectiveHorizonMaxIntegral F (infEffectiveHorizon g) ≤
      infEffectiveHorizon g * tailMoment :=
  effectiveHorizonMaxIntegral_infEffectiveHorizon_le_mul_tail hg0 hg1 hα₁ hF0 hF1 hInt hTail.ge

/-- $S$-stage unit-phase continuous-decay prophet survival integral. -/
noncomputable def unitPhaseDecayedMaxIntegral (F : ℝ → ℝ) (g : ℝ) (S : ℕ) : ℝ :=
  decayedMaxIntegral F (fun _ ↦ g) (fun _ ↦ 1) S

/-- Unfolding lemma for `unitPhaseDecayedMaxIntegral`. -/
theorem unitPhaseDecayedMaxIntegral_def (F : ℝ → ℝ) (g : ℝ) (S : ℕ) :
    unitPhaseDecayedMaxIntegral F g S = decayedMaxIntegral F (fun _ ↦ g) (fun _ ↦ 1) S := by rfl

/-- Infinite-horizon continuous-decay prophet survival integral. -/
noncomputable def infContinuousDecayProphetIntegral (F : ℝ → ℝ) (g : ℝ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), (1 - ∏' s : ℕ, scaledCdf F (g ^ s) z)

/-- Unfolding lemma for `infContinuousDecayProphetIntegral`. -/
theorem infContinuousDecayProphetIntegral_def (F : ℝ → ℝ) (g : ℝ) :
    infContinuousDecayProphetIntegral F g =
      ∫ z in Ioi (0 : ℝ), (1 - ∏' s : ℕ, scaledCdf F (g ^ s) z) := by rfl

/-- The $S$-stage unit-phase effective horizon equals $\sum_{s=0}^{S-1} g^s$. -/
theorem genEffectiveHorizon_unitPhase (g : ℝ) (S : ℕ) :
    genEffectiveHorizon (fun _ ↦ g) (fun _ ↦ 1) S = ∑ s ∈ Finset.range S, g ^ s := by
  simp [genEffectiveHorizon_def]

/-- Partial geometric sum $\sum_{s < S} \widetilde{\gamma}^s \le B_\infty(\widetilde{\gamma})$. -/
theorem sum_geom_le_infEffectiveHorizon {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (S : ℕ) :
    ∑ s ∈ Finset.range S, g ^ s ≤ infEffectiveHorizon g := by
  rw [← tsum_geom_eq_infEffectiveHorizon hg0 hg1]
  exact Summable.sum_le_tsum (Finset.range S) (fun s _ ↦ pow_nonneg hg0 s)
    (hasSum_geom_infEffectiveHorizon hg0 hg1).summable

/-- Monotonicity of `effectiveHorizonMaxIntegral F b` in $b \ge 0$ for CDFs in $[0, 1]$. -/
theorem effectiveHorizonMaxIntegral_mono {F : ℝ → ℝ} {b B : ℝ}
    (hF0 : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ F z) (hF1 : ∀ z ∈ Ioi (0 : ℝ), F z ≤ 1)
    (hFmono : MonotoneOn F (Ioi (0 : ℝ))) (hb0 : 0 ≤ b) (hbB : b ≤ B)
    (hInt : IntegrableOn (fun z ↦ 1 - F z ^ B) (Ioi (0 : ℝ))) :
    effectiveHorizonMaxIntegral F b ≤ effectiveHorizonMaxIntegral F B := by
  rw [effectiveHorizonMaxIntegral_def, effectiveHorizonMaxIntegral_def]
  exact setIntegral_mono_on (integrableOn_one_sub_rpow_of_le hF0 hF1 hFmono hb0 hbB hInt) hInt
    measurableSet_Ioi fun z hz ↦ one_sub_rpow_le_one_sub_rpow (hF0 z hz) (hF1 z hz) hb0 hbB

/-- Finite-truncation multistage upper bound at $\sum_{s=0}^{S-1} \widetilde{\gamma}^s$. -/
theorem unitPhaseDecayedMaxIntegral_le_effectiveHorizonMaxIntegral_sum {F : ℝ → ℝ} {g : ℝ}
    {S : ℕ} (hS : 0 < S) (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hF0 : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ F z) (hF1 : ∀ z ∈ Ioi (0 : ℝ), F z ≤ 1)
    (hFmono : MonotoneOn F (Ioi (0 : ℝ)))
    (hInt : IntegrableOn (fun z ↦ 1 - F z ^ (S : ℝ)) (Ioi (0 : ℝ))) :
    unitPhaseDecayedMaxIntegral F g S ≤
      effectiveHorizonMaxIntegral F (∑ s ∈ Finset.range S, g ^ s) := by
  rw [unitPhaseDecayedMaxIntegral_def, ← genEffectiveHorizon_unitPhase]
  exact decayedMaxIntegral_le_effectiveHorizonMaxIntegral hS (fun _ ↦ hg0) (fun _ ↦ hg1)
    hF0 hF1 hFmono (by simpa [cumPhaseLen_const] using hInt)

/-- Effective-horizon monotonicity from partial geometric sums to $B_\infty$. -/
theorem effectiveHorizonMaxIntegral_sum_le_infEffectiveHorizon {F : ℝ → ℝ} {g : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g < 1) (S : ℕ)
    (hF0 : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ F z) (hF1 : ∀ z ∈ Ioi (0 : ℝ), F z ≤ 1)
    (hFmono : MonotoneOn F (Ioi (0 : ℝ)))
    (hInt : IntegrableOn (fun z ↦ 1 - F z ^ (infEffectiveHorizon g)) (Ioi (0 : ℝ))) :
    effectiveHorizonMaxIntegral F (∑ s ∈ Finset.range S, g ^ s) ≤
      effectiveHorizonMaxIntegral F (infEffectiveHorizon g) :=
  effectiveHorizonMaxIntegral_mono hF0 hF1 hFmono
    (Finset.sum_nonneg fun s _ ↦ pow_nonneg hg0 s)
    (sum_geom_le_infEffectiveHorizon hg0 hg1 S) hInt

/-- Finite truncation bound at $B_\infty(\widetilde{\gamma})$. -/
theorem unitPhaseDecayedMaxIntegral_le_infEffectiveHorizon {F : ℝ → ℝ} {g : ℝ} {S : ℕ}
    (hS : 0 < S) (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hF0 : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ F z) (hF1 : ∀ z ∈ Ioi (0 : ℝ), F z ≤ 1)
    (hFmono : MonotoneOn F (Ioi (0 : ℝ)))
    (hIntS : IntegrableOn (fun z ↦ 1 - F z ^ (S : ℝ)) (Ioi (0 : ℝ)))
    (hIntInf : IntegrableOn (fun z ↦ 1 - F z ^ (infEffectiveHorizon g)) (Ioi (0 : ℝ))) :
    unitPhaseDecayedMaxIntegral F g S ≤ effectiveHorizonMaxIntegral F (infEffectiveHorizon g) :=
  le_trans (unitPhaseDecayedMaxIntegral_le_effectiveHorizonMaxIntegral_sum hS hg0 hg1.le hF0
      hF1 hFmono hIntS)
    (effectiveHorizonMaxIntegral_sum_le_infEffectiveHorizon hg0 hg1 S hF0 hF1 hFmono hIntInf)

/-- Limiting multistage comparison bound as $S \to \infty$. -/
theorem le_effectiveHorizonMaxIntegral_of_tendsto_unitPhaseDecayedMaxIntegral {F : ℝ → ℝ}
    {g opt : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hF0 : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ F z) (hF1 : ∀ z ∈ Ioi (0 : ℝ), F z ≤ 1)
    (hFmono : MonotoneOn F (Ioi (0 : ℝ)))
    (hIntS : ∀ S : ℕ, 0 < S → IntegrableOn (fun z ↦ 1 - F z ^ (S : ℝ)) (Ioi (0 : ℝ)))
    (hIntInf : IntegrableOn (fun z ↦ 1 - F z ^ (infEffectiveHorizon g)) (Ioi (0 : ℝ)))
    (hTendsto : Tendsto (unitPhaseDecayedMaxIntegral F g) atTop (𝓝 opt)) :
    opt ≤ effectiveHorizonMaxIntegral F (infEffectiveHorizon g) :=
  le_of_tendsto hTendsto (eventually_gt_atTop 0 |>.mono fun S hS ↦
    unitPhaseDecayedMaxIntegral_le_infEffectiveHorizon hS hg0 hg1 hF0 hF1 hFmono (hIntS S hS)
      hIntInf)

/-- Lower bound $\frac{1}{1 + \widetilde{\gamma}} \mathrm{OPT} \le \mathrm{ALG}$. -/
theorem infThresholdBound_mul_opt_le_infThresholdExpectedReward {F : ℝ → ℝ}
    {g tailMoment opt : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hopt : opt ≤ effectiveHorizonMaxIntegral F (infEffectiveHorizon g))
    (htrunc : effectiveHorizonMaxIntegral F (infEffectiveHorizon g) ≤
      infEffectiveHorizon g * tailMoment) :
    infThresholdBound g * opt ≤ infThresholdExpectedReward g tailMoment := by
  rw [infThresholdExpectedReward_eq_infThresholdBound_mul hg0 hg1]
  exact mul_le_mul_of_nonneg_left (le_trans hopt htrunc) (infThresholdBound_pos hg0).le

/-- Infinite-horizon continuous-decay ratio lower bound from survival-integral bounds. -/
theorem infThresholdBound_le_div_opt {F : ℝ → ℝ} {g tailMoment opt : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g < 1) (hopt_pos : 0 < opt)
    (hopt : opt ≤ effectiveHorizonMaxIntegral F (infEffectiveHorizon g))
    (htrunc : effectiveHorizonMaxIntegral F (infEffectiveHorizon g) ≤
      infEffectiveHorizon g * tailMoment) :
    infThresholdBound g ≤ infThresholdExpectedReward g tailMoment / opt := by
  rw [le_div_iff₀ hopt_pos]
  exact infThresholdBound_mul_opt_le_infThresholdExpectedReward hg0 hg1 hopt htrunc

/-- End-to-end analytic infinite-horizon continuous-decay competitive-ratio lower bound. -/
theorem infThresholdBound_le_continuousDecay_competitiveRatio {F : ℝ → ℝ}
    {g α₁ tailMoment opt : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hα₁ : 0 ≤ α₁)
    (hF0 : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ F z) (hF1 : ∀ z ∈ Ioi (0 : ℝ), F z ≤ 1)
    (hInt : IntegrableOn (fun z ↦ 1 - F z) (Ioi α₁))
    (hTail : (1 - g) * α₁ + (∫ z in Ioi α₁, (1 - F z)) ≤ tailMoment) (hopt_pos : 0 < opt)
    (hopt : opt ≤ effectiveHorizonMaxIntegral F (infEffectiveHorizon g)) :
    infThresholdBound g ≤ infThresholdExpectedReward g tailMoment / opt :=
  infThresholdBound_le_div_opt hg0 hg1 hopt_pos hopt
    (effectiveHorizonMaxIntegral_infEffectiveHorizon_le_mul_tail hg0 hg1 hα₁ hF0 hF1 hInt hTail)

/-! ### Probability-space prophet convergence and survival power integrability -/

/-- Integrability of $1 - F_{Y_0}(z)^B$ on $(0, \infty)$ for $B \ge 1$. -/
theorem integrableOn_one_sub_cdf_rpow_of_ge_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y₀ : Ω → ℝ} (hY₀_meas : Measurable Y₀)
    (hY₀_nn : ∀ ω, 0 ≤ Y₀ ω) (hY₀_int : Integrable Y₀ μ) {B : ℝ} (hB : 1 ≤ B) :
    IntegrableOn (fun z ↦ 1 - ProbabilityTheory.cdf (μ.map Y₀) z ^ B) (Ioi (0 : ℝ)) := by
  let F := ProbabilityTheory.cdf (μ.map Y₀)
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hanti : AntitoneOn (fun z ↦ 1 - F z ^ B) (Ioi (0 : ℝ)) := fun x _ y _ hxy ↦
    sub_le_sub_left (Real.rpow_le_rpow (ProbabilityTheory.cdf_nonneg _ x)
      (ProbabilityTheory.monotone_cdf _ hxy) hB0) 1
  refine ((integrableOn_one_sub_cdf_Ioi μ hY₀_meas hY₀_nn hY₀_int le_rfl).const_mul B).mono'
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi hanti).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun z _ ↦ ?_))
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.rpow_le_one
    (ProbabilityTheory.cdf_nonneg _ z) (ProbabilityTheory.cdf_le_one _ z) hB0))]
  exact one_sub_rpow_le_mul_one_sub (ProbabilityTheory.cdf_nonneg _ z)
    (ProbabilityTheory.cdf_le_one _ z) hB

private theorem infDecayedReward_nonneg {Ω : Type*} {g : ℝ} (hg0 : 0 ≤ g) {Y : ℕ → Ω → ℝ}
    (hY_nn : ∀ i ω, 0 ≤ Y i ω) (i : ℕ) (ω : Ω) : 0 ≤ infDecayedReward g Y i ω :=
  infDecayedReward_def g Y i ω ▸ mul_nonneg (pow_nonneg hg0 i) (hY_nn i ω)

private theorem infProphetSup_nonneg {Ω : Type*} {X : ℕ → Ω → ℝ} (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (ω : Ω) : 0 ≤ infProphetSup X ω := by
  rw [infProphetSup_def]; by_cases hbdd : BddAbove (Set.range fun i ↦ X i ω)
  · exact le_trans (hX_nn 0 ω) (le_ciSup hbdd 0)
  · rw [Real.iSup_of_not_bddAbove hbdd]

private theorem prophetMax_le_sum {Ω : Type*} {X : ℕ → Ω → ℝ} (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (S : ℕ) (ω : Ω) : prophetMax X S ω ≤ ∑ i ∈ Finset.range S, X i ω := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [prophetMax_succ, Finset.sum_range_succ]
    exact max_le (le_add_of_le_of_nonneg ih (hX_nn S ω))
      (le_add_of_nonneg_of_le (Finset.sum_nonneg fun i _ ↦ hX_nn i ω) le_rfl)

private theorem infProphetSup_props_of_iid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {g : ℝ} {Y : ℕ → Ω → ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_nn : ∀ i ω, 0 ≤ Y i ω)
    (hY0_int : Integrable (Y 0) μ) :
    Integrable (infProphetSup (infDecayedReward g Y)) μ ∧
      Tendsto (expectedProphetMax μ (infDecayedReward g Y)) atTop
        (𝓝 (expectedInfProphetSup μ (infDecayedReward g Y))) ∧
      (Y 0 ≤ᵐ[μ] infProphetSup (infDecayedReward g Y)) := by
  let X := infDecayedReward g Y
  let M : Ω → ℝ≥0∞ := fun ω ↦ ⨆ S : ℕ, ENNReal.ofReal (prophetMax X S ω)
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ (hY_meas i).const_mul (g ^ i)
  have hX_nn : ∀ i ω, 0 ≤ X i ω := infDecayedReward_nonneg hg0 hY_nn
  have hX_int (i) : Integrable (X i) μ := ((hY_ident i).symm.integrable_snd hY0_int).const_mul _
  have hmeas_enn (S) := (measurable_prophetMax fun i (_ : i < S) ↦ hX_meas i).ennreal_ofReal
  have hmono_enn : Monotone (fun S ω ↦ ENNReal.ofReal (prophetMax X S ω)) :=
    monotone_nat_of_le_succ fun S ω ↦ ENNReal.ofReal_le_ofReal (by rw [prophetMax_succ]; simp)
  have hM_meas : Measurable M := Measurable.iSup hmeas_enn
  have hM_lt : (∫⁻ ω, M ω ∂μ) < ⊤ :=
    lt_of_le_of_lt (b := ENNReal.ofReal (infEffectiveHorizon g * ∫ ω, Y 0 ω ∂μ)) (by
      rw [show M = fun ω ↦ ⨆ S : ℕ, ENNReal.ofReal (prophetMax X S ω) from rfl,
        lintegral_iSup hmeas_enn hmono_enn]
      refine iSup_le fun S ↦ ?_
      have hP_int := integrable_prophetMax (μ := μ) fun i (_ : i < S) ↦ hX_int i
      rw [← ofReal_integral_eq_lintegral_ofReal hP_int
        (Eventually.of_forall (prophetMax_nonneg X S))]
      refine ENNReal.ofReal_le_ofReal (le_trans (integral_mono hP_int
        (integrable_finsetSum _ fun i _ ↦ hX_int i) (prophetMax_le_sum hX_nn S)) ?_)
      rw [integral_finsetSum _ fun i _ ↦ hX_int i]
      have hsum : (∑ i ∈ Finset.range S, ∫ ω, X i ω ∂μ) =
          (∑ i ∈ Finset.range S, g ^ i) * ∫ ω, Y 0 ω ∂μ := (Finset.sum_congr rfl fun i _ ↦ by
        simp only [X, infDecayedReward_def, integral_const_mul, (hY_ident i).integral_eq]).trans
        (Finset.sum_mul _ _ _).symm
      exact hsum ▸ mul_le_mul_of_nonneg_right (sum_geom_le_infEffectiveHorizon hg0 hg1 S)
        (integral_nonneg (hY_nn 0))) ENNReal.ofReal_lt_top
  have hae_lt : ∀ᵐ ω ∂μ, M ω < ⊤ := ae_lt_top hM_meas hM_lt.ne
  have hpoint : ∀ ω, M ω < ⊤ → infProphetSup X ω = (M ω).toReal ∧
      ENNReal.ofReal (infProphetSup X ω) = M ω ∧ Y 0 ω ≤ infProphetSup X ω := fun ω hω ↦ by
    have hle_M (i) : X i ω ≤ (M ω).toReal := (ENNReal.ofReal_le_iff_le_toReal hω.ne).mp <|
      le_trans (ENNReal.ofReal_le_ofReal (le_prophetMax X (Nat.lt_succ_self i) ω))
        (le_iSup (fun S ↦ ENNReal.ofReal (prophetMax X S ω)) (i + 1))
    have hbdd : BddAbove (Set.range fun i ↦ X i ω) := ⟨_, Set.forall_mem_range.mpr hle_M⟩
    have hM_sup : M ω ≤ ENNReal.ofReal (infProphetSup X ω) := iSup_le fun S ↦
      ENNReal.ofReal_le_ofReal <| Nat.rec (prophetMax_zero X ω ▸ infProphetSup_nonneg hX_nn ω)
        (fun S ih ↦ by
          rw [prophetMax_succ]; exact max_le ih (infProphetSup_def X ω ▸ le_ciSup hbdd S)) S
    have heq : infProphetSup X ω = (M ω).toReal := le_antisymm
      (infProphetSup_def X ω ▸ ciSup_le hle_M)
      (ENNReal.toReal_le_of_le_ofReal (infProphetSup_nonneg hX_nn ω) hM_sup)
    exact ⟨heq, heq ▸ ENNReal.ofReal_toReal hω.ne, by
      rw [show Y 0 ω = X 0 ω by simp [X, infDecayedReward_def], infProphetSup_def]
      exact le_ciSup hbdd 0⟩
  have hSup_int : Integrable (infProphetSup X) μ :=
    ⟨hM_meas.ennreal_toReal.aestronglyMeasurable.congr
      (hae_lt.mono fun ω h ↦ (hpoint ω h).1.symm),
      by rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (infProphetSup_nonneg hX_nn)),
          lintegral_congr_ae (hae_lt.mono fun ω h ↦ (hpoint ω h).2.1)]; exact hM_lt⟩
  have heq_iSup : ENNReal.ofReal (expectedInfProphetSup μ X) =
      ⨆ S : ℕ, ENNReal.ofReal (expectedProphetMax μ X S) := by
    rw [expectedInfProphetSup_def, ofReal_integral_eq_lintegral_ofReal hSup_int
        (Eventually.of_forall (infProphetSup_nonneg hX_nn)),
      lintegral_congr_ae (hae_lt.mono fun ω h ↦ (hpoint ω h).2.1),
      show M = fun ω ↦ ⨆ S : ℕ, ENNReal.ofReal (prophetMax X S ω) from rfl,
      lintegral_iSup hmeas_enn hmono_enn]
    exact iSup_congr fun S ↦ by
      rw [expectedProphetMax_def, ← ofReal_integral_eq_lintegral_ofReal
        (integrable_prophetMax fun i _ ↦ hX_int i) (Eventually.of_forall (prophetMax_nonneg X S))]
  have htend := ((ENNReal.tendsto_toReal_iff (fun _ ↦ ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top).mpr (heq_iSup ▸ tendsto_atTop_iSup (monotone_nat_of_le_succ fun S ↦
    ENNReal.ofReal_le_ofReal <| integral_mono (integrable_prophetMax fun i _ ↦ hX_int i)
      (integrable_prophetMax fun i _ ↦ hX_int i)
      fun ω ↦ by rw [prophetMax_succ]; exact le_max_left _ _))).congr
    fun S ↦ ENNReal.toReal_ofReal (integral_nonneg (prophetMax_nonneg X S))
  rw [ENNReal.toReal_ofReal (expectedInfProphetSup_def μ X ▸
    integral_nonneg (μ := μ) (infProphetSup_nonneg hX_nn))] at htend
  exact ⟨hSup_int, htend, hae_lt.mono fun ω h ↦ (hpoint ω h).2.2⟩

/-- Integrability of `infProphetSup (infDecayedReward g Y)` for i.i.d. nonnegative rewards. -/
theorem integrable_infProphetSup_of_iid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {g : ℝ} {Y : ℕ → Ω → ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_nn : ∀ i ω, 0 ≤ Y i ω)
    (hY0_int : Integrable (Y 0) μ) :
    Integrable (infProphetSup (infDecayedReward g Y)) μ :=
  (infProphetSup_props_of_iid μ hg0 hg1 hY_ident hY_meas hY_nn hY0_int).1

/-- Monotone convergence of finite-horizon expected prophet maxima to `expectedInfProphetSup`. -/
theorem tendsto_expectedProphetMax_infDecayedReward {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {g : ℝ} {Y : ℕ → Ω → ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_nn : ∀ i ω, 0 ≤ Y i ω)
    (hY0_int : Integrable (Y 0) μ) :
    Tendsto (expectedProphetMax μ (infDecayedReward g Y)) atTop
      (𝓝 (expectedInfProphetSup μ (infDecayedReward g Y))) :=
  (infProphetSup_props_of_iid μ hg0 hg1 hY_ident hY_meas hY_nn hY0_int).2.1

private theorem expectedProphetMax_infDecayedReward_eq_unitPhase {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {g : ℝ} {Y : ℕ → Ω → ℝ} (hg0 : 0 ≤ g)
    (hY_indep : ProbabilityTheory.iIndepFun Y μ)
    (hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ)
    (hY_meas : ∀ i, Measurable (Y i)) (hY0_int : Integrable (Y 0) μ) (S : ℕ) :
    expectedProphetMax μ (infDecayedReward g Y) S =
      unitPhaseDecayedMaxIntegral (ProbabilityTheory.cdf (μ.map (Y 0))) g S := by
  have hmax_eq : ∀ m ≤ S, prophetMax (infDecayedReward g Y) m =
      prophetMax (decayedReward (fun _ ↦ g) (fun _ ↦ 1) S Y) m := fun m hm ↦ by
    induction m with
    | zero => ext ω; simp
    | succ m ih => ext ω; rw [prophetMax_succ, prophetMax_succ, ih (Nat.le_of_lt hm),
        decayedReward_of_mem_phaseInterval (fun _ ↦ g) Y ω (by simp [mem_phaseInterval]) hm,
        cumDecay_const, infDecayedReward_def]
  rw [expectedProphetMax_def, hmax_eq S le_rfl]
  nth_rw 2 [show S = cumPhaseLen (fun _ ↦ 1) S by rw [cumPhaseLen_const, mul_one]]
  rw [← expectedProphetMax_def, expectedProphetMax_decayedReward_eq_decayedMaxIntegral_cdf
      μ hY_indep hY_ident hY_meas hY0_int (fun _ ↦ hg0) (fun _ ↦ 1) S,
    unitPhaseDecayedMaxIntegral_def]

/-- Probability-space multistage upper bound on `expectedInfProphetSup`. -/
theorem expectedInfProphetSup_le_effectiveHorizonMaxIntegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {g : ℝ} {Y : ℕ → Ω → ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hY_indep : ProbabilityTheory.iIndepFun Y μ)
    (hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_nn : ∀ i ω, 0 ≤ Y i ω)
    (hY0_int : Integrable (Y 0) μ) :
    expectedInfProphetSup μ (infDecayedReward g Y) ≤
      effectiveHorizonMaxIntegral (ProbabilityTheory.cdf (μ.map (Y 0)))
        (infEffectiveHorizon g) :=
  le_effectiveHorizonMaxIntegral_of_tendsto_unitPhaseDecayedMaxIntegral hg0 hg1
    (fun z _ ↦ ProbabilityTheory.cdf_nonneg _ z) (fun z _ ↦ ProbabilityTheory.cdf_le_one _ z)
    ((ProbabilityTheory.monotone_cdf _).monotoneOn (Ioi (0 : ℝ)))
    (fun _ hS ↦ integrableOn_one_sub_cdf_rpow_of_ge_one μ (hY_meas 0) (hY_nn 0) hY0_int
      (Nat.one_le_cast.mpr hS))
    (integrableOn_one_sub_cdf_rpow_of_ge_one μ (hY_meas 0) (hY_nn 0) hY0_int
      (one_le_infEffectiveHorizon hg0 hg1))
    ((tendsto_expectedProphetMax_infDecayedReward μ hg0 hg1 hY_ident hY_meas hY_nn hY0_int).congr
      (expectedProphetMax_infDecayedReward_eq_unitPhase μ hg0 hY_indep hY_ident hY_meas hY0_int))

/-- Positivity of `expectedInfProphetSup μ (infDecayedReward g Y)` when $\mathbb{E}[Y_0] > 0$. -/
theorem expectedInfProphetSup_pos_of_iid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {g : ℝ} {Y : ℕ → Ω → ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_nn : ∀ i ω, 0 ≤ Y i ω)
    (hY0_int : Integrable (Y 0) μ) (hY0_pos : 0 < ∫ ω, Y 0 ω ∂μ) :
    0 < expectedInfProphetSup μ (infDecayedReward g Y) :=
  have h := infProphetSup_props_of_iid μ hg0 hg1 hY_ident hY_meas hY_nn hY0_int
  lt_of_lt_of_le hY0_pos (integral_mono_ae hY0_int h.1 h.2.2)

/-! ### Infinite-horizon stopping-time adaptability and expected reward -/

/-- Stopping-time adaptability of `infFirstAcceptTime`. -/
theorem isStoppingTime_infFirstAcceptTime {Ω : Type*} {m : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m) {A : ℕ → Set Ω} (hA : ∀ i, MeasurableSet[ℱ i] (A i)) :
    IsStoppingTime ℱ (infFirstAcceptTime A) := by
  intro i; change MeasurableSet[ℱ i] {ω : Ω | infFirstAcceptTime A ω ≤ (i : WithTop ℕ)}
  have hunion : {ω : Ω | infFirstAcceptTime A ω ≤ (i : WithTop ℕ)} =
      ⋃ k ∈ Finset.range (i + 1), A k := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · intro hle; cases hτ : infFirstAcceptTime A ω with
      | top => exact absurd (hτ ▸ hle) (not_le_of_gt (WithTop.coe_lt_top i))
      | coe k => exact ⟨k, WithTop.coe_le_coe.mp (le_of_eq_of_le hτ.symm hle),
          ((infFirstAcceptTime_eq_coe_iff A k ω).mp hτ).1⟩
    · rintro ⟨k, hki, hk⟩; cases hτ : infFirstAcceptTime A ω with
      | top => exact absurd hk ((infFirstAcceptTime_eq_top_iff A ω).mp hτ k)
      | coe m =>
        refine WithTop.coe_le_coe.mpr ?_; by_contra! him
        exact ((infFirstAcceptTime_eq_coe_iff A m ω).mp hτ).2 k (lt_of_le_of_lt hki him) hk
  exact hunion ▸ Finset.measurableSet_biUnion (Finset.range (i + 1)) fun k hk ↦
    ℱ.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) _ (hA k)

/-- Stopping-time adaptability of `infFirstAcceptTime (thresholdAcceptEvent X α)`. -/
theorem isStoppingTime_infThreshold {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, StronglyMeasurable (X i)) (α : ℕ → ℝ) :
    IsStoppingTime (Filtration.natural X hX) (infFirstAcceptTime (thresholdAcceptEvent X α)) :=
  isStoppingTime_infFirstAcceptTime (Filtration.natural X hX) fun i ↦ by
    rw [show thresholdAcceptEvent X α i = X i ⁻¹' Ioi (α i) by
      ext ω; simp [thresholdAcceptEvent_def]]
    exact (Filtration.stronglyAdapted_natural hX i).measurable measurableSet_Ioi

/-- Stopping-time adaptability of `infFirstAcceptTime (tieBreakAcceptEvent X U α θ)`. -/
theorem isStoppingTime_infTieBreak {Ω : Type*} [MeasurableSpace Ω] {X U : ℕ → Ω → ℝ}
    (hXU : ∀ i, StronglyMeasurable (fun ω ↦ (X i ω, U i ω))) (α θ : ℕ → ℝ) :
    IsStoppingTime (Filtration.natural (fun i ω ↦ (X i ω, U i ω)) hXU)
      (infFirstAcceptTime (tieBreakAcceptEvent X U α θ)) :=
  isStoppingTime_infFirstAcceptTime _ fun i ↦ by
    rw [show tieBreakAcceptEvent X U α θ i = (fun ω ↦ (X i ω, U i ω)) ⁻¹'
        ((Ioi (α i) ×ˢ (univ : Set ℝ)) ∪ ({α i} ×ˢ Iic (θ i))) by
      ext ω; simp [tieBreakAcceptEvent_def]]
    exact (Filtration.stronglyAdapted_natural hXU i).measurable
      ((measurableSet_Ioi.prod MeasurableSet.univ).union
        ((measurableSet_singleton (α i)).prod measurableSet_Iic))

private theorem infFirstAcceptTime_eq_coe_set {Ω : Type*} (A : ℕ → Set Ω) (i : ℕ) :
    {ω | infFirstAcceptTime A ω = (i : ℕ∞)} = A i ∩ ⋂ j ∈ Finset.range i, (A j)ᶜ := by
  ext ω; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_range, mem_compl_iff]
  exact infFirstAcceptTime_eq_coe_iff A i ω

private theorem stageIntegral_infFirstAcceptTime_preimage
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : ℕ → Ω → β} {π : β → ℝ} {S_acc : Set β} {p : ℝ}
    (hZ_indep : ProbabilityTheory.iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i))
    (hπ_meas : Measurable π) (hS_acc : MeasurableSet S_acc)
    (hprob : ∀ j, μ.real (Z j ⁻¹' S_acc) = p) (i : ℕ) :
    (∫ ω, ({ω' | infFirstAcceptTime (fun k ↦ Z k ⁻¹' S_acc) ω' = (i : ℕ∞)}.indicator
        (fun ω' ↦ π (Z i ω'))) ω ∂μ) =
      (1 - p) ^ i * ∫ ω in Z i ⁻¹' S_acc, π (Z i ω) ∂μ := by
  have hA_meas : ∀ k, MeasurableSet (Z k ⁻¹' S_acc) := fun k ↦ hS_acc.preimage (hZ_meas k)
  let f_i : Ω → ℝ := (Z i ⁻¹' S_acc).indicator (fun ω ↦ π (Z i ω))
  let g_i : Ω → ℝ := (⋂ j ∈ Finset.range i, (Z j ⁻¹' S_acc)ᶜ).indicator (fun _ ↦ (1 : ℝ))
  have hpt : ({ω' | infFirstAcceptTime (fun k ↦ Z k ⁻¹' S_acc) ω' = (i : ℕ∞)}.indicator
      (fun ω' ↦ π (Z i ω'))) = fun ω ↦ f_i ω * g_i ω := by
    rw [infFirstAcceptTime_eq_coe_set]; ext ω
    simp only [f_i, g_i, ← Set.inter_indicator_mul, mul_one]
  have hind_fg : ProbabilityTheory.IndepFun f_i g_i μ := by
    let φ : (({i} : Finset ℕ) → β) → ℝ := fun v ↦ S_acc.indicator π (v ⟨i, by simp⟩)
    let ψ : (Finset.range i → β) → ℝ := fun w ↦ ∏ j, S_accᶜ.indicator (fun _ ↦ (1 : ℝ)) (w j)
    have hcomp := (hZ_indep.indepFun_finset ({i} : Finset ℕ) (Finset.range i) (by simp)
      hZ_meas).comp ((hπ_meas.indicator hS_acc).comp (measurable_pi_apply ⟨i, by simp⟩))
      (Finset.measurable_prod Finset.univ fun j (_ : j ∈ Finset.univ) ↦
        ((measurable_const (a := (1 : ℝ))).indicator hS_acc.compl).comp (measurable_pi_apply j))
    have hφ_eq : (φ ∘ fun ω (k : ({i} : Finset ℕ)) ↦ Z k ω) = f_i := by
      ext ω; by_cases hmem : Z i ω ∈ S_acc <;> simp [φ, f_i, Set.indicator, hmem]
    have hψ_eq : (ψ ∘ fun ω (j : Finset.range i) ↦ Z j ω) = g_i := by
      ext ω; simp only [Function.comp_apply, ψ, g_i]
      by_cases hall : ω ∈ ⋂ j ∈ Finset.range i, (Z j ⁻¹' S_acc)ᶜ
      · rw [Set.indicator_of_mem hall]; exact Finset.prod_eq_one fun j _ ↦
          Set.indicator_of_mem (by simpa using (mem_iInter₂.mp hall) j.1 j.2) _
      · rw [Set.indicator_of_notMem hall]; simp only [mem_iInter, not_forall] at hall
        rcases hall with ⟨j, hj, hnot⟩; exact Finset.prod_eq_zero (Finset.mem_univ ⟨j, hj⟩)
          (Set.indicator_of_notMem (fun (h : Z j ω ∈ S_accᶜ) ↦ hnot h) _)
    change ProbabilityTheory.IndepFun (φ ∘ fun ω (k : ({i} : Finset ℕ)) ↦ Z k ω)
      (ψ ∘ fun ω (j : Finset.range i) ↦ Z j ω) μ at hcomp
    rwa [hφ_eq, hψ_eq] at hcomp
  have hmeas_inter := Finset.measurableSet_biInter (Finset.range i) fun j _ ↦ (hA_meas j).compl
  have hg_val : (∫ ω, g_i ω ∂μ) = (1 - p) ^ i := by
    rw [integral_indicator hmeas_inter, setIntegral_const, smul_eq_mul, mul_one]
    change (μ (⋂ j ∈ Finset.range i, Z j ⁻¹' S_accᶜ)).toReal = (1 - p) ^ i
    rw [hZ_indep.measure_inter_preimage_eq_mul (Finset.range i) (sets := fun _ ↦ S_accᶜ)
        (fun _ _ ↦ hS_acc.compl), ENNReal.toReal_prod, Finset.prod_congr rfl fun j _ ↦ by
        rw [← measureReal_def, show Z j ⁻¹' S_accᶜ = (Z j ⁻¹' S_acc)ᶜ from rfl,
          probReal_compl_eq_one_sub (hA_meas j), hprob j], Finset.prod_const, Finset.card_range]
  rw [hpt, hind_fg.integral_fun_mul_eq_mul_integral
      ((hπ_meas.comp (hZ_meas i)).indicator (hA_meas i)).aestronglyMeasurable
      ((measurable_const (a := (1 : ℝ))).indicator hmeas_inter).aestronglyMeasurable,
    integral_indicator (hA_meas i), hg_val, mul_comm]

/-- Geometric-series evaluation of `expectedInfStoppedReward` under `infFirstAcceptTime`. -/
theorem expectedInfStoppedReward_infFirstAcceptTime_eq
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g α₁ : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hα₁ : 0 ≤ α₁)
    {Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → β} {π : β → ℝ} {S_acc : Set β}
    (hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_nn : ∀ i ω, 0 ≤ Y i ω) (hY0_int : Integrable (Y 0) μ)
    (hZ_indep : ProbabilityTheory.iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i))
    (hπ_meas : Measurable π) (hπZ : ∀ i ω, π (Z i ω) = Y i ω) (hS_acc : MeasurableSet S_acc)
    (hsub1 : ∀ i, {ω | α₁ < Y i ω} ⊆ Z i ⁻¹' S_acc)
    (hsub2 : ∀ i, Z i ⁻¹' S_acc ⊆ {ω | α₁ ≤ Y i ω})
    (hprob : ∀ i, μ.real (Z i ⁻¹' S_acc) = 1 - g) :
    expectedInfStoppedReward μ (infDecayedReward g Y)
        (infFirstAcceptTime (fun i ↦ Z i ⁻¹' S_acc)) =
      infThresholdExpectedReward g (∫ ω in Z 0 ⁻¹' S_acc, Y 0 ω ∂μ) := by
  let X := infDecayedReward g Y; let A : ℕ → Set Ω := fun i ↦ Z i ⁻¹' S_acc
  let τ : Ω → ℕ∞ := infFirstAcceptTime A
  let F : ℕ → Ω → ℝ := fun i ↦ ({ω' | τ ω' = (i : ℕ∞)}.indicator (X i))
  have hYi_int : ∀ i, Integrable (Y i) μ := fun i ↦ (hY_ident i).symm.integrable_snd hY0_int
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ hS_acc.preimage (hZ_meas i)
  have hB_ne : infEffectiveHorizon g ≠ 0 := ne_of_gt (infEffectiveHorizon_pos hg1)
  have hprobB : ∀ i, μ.real (A i) = (infEffectiveHorizon g)⁻¹ := fun i ↦ by
    rw [infEffectiveHorizon_def, inv_inv, hprob i]
  have htail_eq (i) : (∫ ω in A i, Y i ω ∂μ) = ∫ ω in A 0, Y 0 ω ∂μ :=
    mul_left_cancel₀ hB_ne <| by
      have hmax_id : (∫ ω, max (Y i ω - α₁) 0 ∂μ) = ∫ ω, max (Y 0 ω - α₁) 0 ∂μ :=
        ((hY_ident i).comp
          ((measurable_id.sub measurable_const).max measurable_const)).integral_eq
      rw [mul_setIntegral_eq_add_of_subset μ (hA_meas i) (hsub1 i) (hsub2 i)
          (integrable_max_sub_of_nonneg (hY_meas i) (hY_nn i) (hYi_int i) hα₁) hB_ne (hprobB i),
        mul_setIntegral_eq_add_of_subset μ (hA_meas 0) (hsub1 0) (hsub2 0)
          (integrable_max_sub_of_nonneg (hY_meas 0) (hY_nn 0) (hYi_int 0) hα₁) hB_ne (hprobB 0),
        hmax_id]
  have hpt : infStoppedReward X τ = fun ω ↦ ∑' i : ℕ, F i ω := by
    ext ω; cases hτ : τ ω with
    | top => exact (infStoppedReward_top X τ ω hτ).trans ((tsum_congr fun i ↦
        Set.indicator_of_notMem (fun h ↦ WithTop.top_ne_coe (hτ.symm.trans h)) _).trans
      tsum_zero).symm
    | coe k => exact (infStoppedReward_coe X τ ω k hτ).trans ((tsum_eq_single k fun i hik ↦
        Set.indicator_of_notMem (fun h ↦ hik (Nat.cast_injective (hτ.symm.trans h).symm))
          _).trans (Set.indicator_of_mem hτ _)).symm
  have hF_int (i) : Integrable (F i) μ := ((hYi_int i).const_mul (g ^ i)).indicator
    (infFirstAcceptTime_eq_coe_set A i ▸ (hA_meas i).inter
      (Finset.measurableSet_biInter _ fun j _ ↦ (hA_meas j).compl))
  have hF_eval (i) : (∫ ω, F i ω ∂μ) = (g * g) ^ i * ∫ ω in A 0, Y 0 ω ∂μ := by
    have hcongr : F i = fun ω ↦
        g ^ i * ({ω' | τ ω' = (i : ℕ∞)}.indicator (fun ω' ↦ π (Z i ω'))) ω := by
      funext ω; by_cases h : τ ω = (i : ℕ∞) <;> simp [F, X, infDecayedReward_def, hπZ i ω, h]
    rw [hcongr, integral_const_mul,
      stageIntegral_infFirstAcceptTime_preimage μ hZ_indep hZ_meas hπ_meas hS_acc hprob i,
      sub_sub_cancel, show (∫ ω in A i, π (Z i ω) ∂μ) = ∫ ω in A 0, Y 0 ω ∂μ by
        rw [show (fun ω ↦ π (Z i ω)) = Y i from funext (hπZ i), htail_eq i],
      ← mul_assoc, ← mul_pow]
  have hF_sum : Summable fun i ↦ ∫ ω, ‖F i ω‖ ∂μ := by
    simp_rw [fun i ↦ show (fun ω ↦ ‖F i ω‖) = F i from funext fun ω ↦ Real.norm_of_nonneg
      (Set.indicator_nonneg (fun _ _ ↦ infDecayedReward_nonneg hg0 hY_nn i ω) _), hF_eval]
    exact (hasSum_infThresholdExpectedReward hg0 hg1 _).summable
  rw [expectedInfStoppedReward_def, hpt, ← integral_tsum_of_summable_integral_norm hF_int hF_sum,
    infThresholdExpectedReward_def]
  exact tsum_congr hF_eval

private theorem infFirstAcceptTime_ae_eq_of_zero_or_pos {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {g : ℝ} (hg0 : 0 ≤ g) {A₁ A₂ : ℕ → Set Ω}
    (hA₀ : A₁ 0 = A₂ 0) (hA₀_meas : MeasurableSet (A₂ 0))
    (hpos : 0 < g → ∀ i, A₁ i = A₂ i) (hzero : g = 0 → μ.real (A₂ 0) = 1) :
    infFirstAcceptTime A₁ =ᵐ[μ] infFirstAcceptTime A₂ := by
  rcases eq_or_lt_of_le hg0 with rfl | hgpos
  · have hcr : (μ (A₂ 0)ᶜ).toReal = 0 := by
      change μ.real (A₂ 0)ᶜ = 0; rw [probReal_compl_eq_one_sub hA₀_meas, hzero rfl, sub_self]
    refine (ae_iff.mpr ((ENNReal.toReal_eq_zero_iff _).mp hcr
      |>.resolve_right (measure_ne_top _ _))).mono fun ω hω ↦ ?_
    rw [(infFirstAcceptTime_eq_coe_iff A₁ 0 ω).mpr
        ⟨hA₀ ▸ hω, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
      (infFirstAcceptTime_eq_coe_iff A₂ 0 ω).mpr ⟨hω, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩]
  · exact Eventually.of_forall fun ω ↦ by rw [funext (hpos hgpos)]

private theorem infThresholdBound_le_continuousDecay_competitiveRatio_of_baseAccept
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g : ℝ} {Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → β} {π : β → ℝ}
    {S_acc : Set β} {α₁ : ℝ} {τ : Ω → ℕ∞} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hY_indep : ProbabilityTheory.iIndepFun Y μ)
    (hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_nn : ∀ i ω, 0 ≤ Y i ω)
    (hY0_int : Integrable (Y 0) μ) (hY0_pos : 0 < ∫ ω, Y 0 ω ∂μ)
    (hZ_indep : ProbabilityTheory.iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i))
    (hπ_meas : Measurable π) (hπZ : ∀ i ω, π (Z i ω) = Y i ω) (hS_acc : MeasurableSet S_acc)
    (hα₁ : 0 ≤ α₁) (hsub1 : ∀ i, {ω | α₁ < Y i ω} ⊆ Z i ⁻¹' S_acc)
    (hsub2 : ∀ i, Z i ⁻¹' S_acc ⊆ {ω | α₁ ≤ Y i ω})
    (hprob : ∀ i, μ.real (Z i ⁻¹' S_acc) = 1 - g)
    (hτ_ae : τ =ᵐ[μ] infFirstAcceptTime (fun i ↦ Z i ⁻¹' S_acc)) :
    0 < expectedInfProphetSup μ (infDecayedReward g Y) ∧
      infThresholdBound g ≤ infCompetitiveRatio μ (infDecayedReward g Y) τ := by
  have hopt_pos :=
    expectedInfProphetSup_pos_of_iid μ hg0 hg1 hY_ident hY_meas hY_nn hY0_int hY0_pos
  have hopt_le := expectedInfProphetSup_le_effectiveHorizonMaxIntegral μ hg0 hg1 hY_indep hY_ident
    hY_meas hY_nn hY0_int
  have htail_eq : (1 - g) * α₁ + ∫ z in Ioi α₁, (1 - ProbabilityTheory.cdf (μ.map (Y 0)) z) =
      ∫ ω in Z 0 ⁻¹' S_acc, Y 0 ω ∂μ := by
    have hmul := mul_setIntegral_eq_add_of_subset μ (hS_acc.preimage (hZ_meas 0))
      (hsub1 0) (hsub2 0) (integrable_max_sub_of_nonneg (hY_meas 0) (hY_nn 0) hY0_int hα₁)
      (ne_of_gt (infEffectiveHorizon_pos hg1)) (by rw [infEffectiveHorizon_def, inv_inv, hprob 0])
    rw [integral_max_sub_eq_setIntegral_one_sub_cdf μ (hY_meas 0) (hY_nn 0) hY0_int hα₁] at hmul
    have h1 := congr_arg ((1 - g) * ·) hmul
    rw [mul_add, ← mul_assoc, ← mul_assoc, infEffectiveHorizon_def,
      mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr hg1)), one_mul, one_mul] at h1; linarith
  have hrew : expectedInfStoppedReward μ (infDecayedReward g Y) τ =
      infThresholdExpectedReward g (∫ ω in Z 0 ⁻¹' S_acc, Y 0 ω ∂μ) := by
    rw [expectedInfStoppedReward_def, integral_congr_ae (hτ_ae.mono fun ω hω ↦ show
        infStoppedReward (infDecayedReward g Y) τ ω =
          infStoppedReward (infDecayedReward g Y) (infFirstAcceptTime fun i ↦ Z i ⁻¹' S_acc) ω
        from by simp only [infStoppedReward_def, hω]), ← expectedInfStoppedReward_def]
    exact expectedInfStoppedReward_infFirstAcceptTime_eq μ hg0 hg1 hα₁ hY_ident hY_meas hY_nn
      hY0_int hZ_indep hZ_meas hπ_meas hπZ hS_acc hsub1 hsub2 hprob
  refine ⟨hopt_pos, ?_⟩; rw [infCompetitiveRatio_def, hrew]
  exact infThresholdBound_le_continuousDecay_competitiveRatio hg0 hg1 hα₁
    (fun z _ ↦ ProbabilityTheory.cdf_nonneg _ z) (fun z _ ↦ ProbabilityTheory.cdf_le_one _ z)
    (integrableOn_one_sub_cdf_Ioi μ (hY_meas 0) (hY_nn 0) hY0_int hα₁)
    (le_of_eq htail_eq) hopt_pos hopt_le

/-! ### Probability-space infinite-horizon continuous-decay lower bounds -/

/-- Infinite-horizon continuous-decay competitive-ratio lower bound for continuous CDFs. -/
theorem infThresholdBound_le_continuousDecay_competitiveRatio_of_iid_continuous
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g : ℝ} {Y : ℕ → Ω → ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hY_indep : ProbabilityTheory.iIndepFun Y μ)
    (hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_nn : ∀ i ω, 0 ≤ Y i ω)
    (hY0_int : Integrable (Y 0) μ) (hY0_pos : 0 < ∫ ω, Y 0 ω ∂μ)
    (hcont : Continuous (ProbabilityTheory.cdf (μ.map (Y 0)))) :
    let α₁ := baseQuantileThreshold μ (Y 0) (infEffectiveHorizon g)
    let X := infDecayedReward g Y
    let τ := infFirstAcceptTime (thresholdAcceptEvent X (fun i ↦ g ^ i * α₁))
    IsStoppingTime
        (Filtration.natural X fun i ↦ ((hY_meas i).const_mul (g ^ i)).stronglyMeasurable) τ ∧
      0 < expectedInfProphetSup μ X ∧ infThresholdBound g ≤ infCompetitiveRatio μ X τ := by
  dsimp only; set α₁ := baseQuantileThreshold μ (Y 0) (infEffectiveHorizon g)
  have hB : 1 ≤ infEffectiveHorizon g := one_le_infEffectiveHorizon hg0 hg1
  have hprob (i) : μ.real (Y i ⁻¹' Ioi α₁) = 1 - g := by
    rw [show μ.real (Y i ⁻¹' Ioi α₁) = μ.real {ω | α₁ < Y 0 ω} from
        congrArg ENNReal.toReal ((hY_ident i).measure_mem_eq measurableSet_Ioi),
      measureReal_gt_baseQuantileThreshold_of_continuous μ (hY_meas 0) (hY_nn 0) hcont hB,
      infEffectiveHorizon_def, inv_inv]
  have hτ_ae : infFirstAcceptTime (thresholdAcceptEvent (infDecayedReward g Y)
      (fun i ↦ g ^ i * α₁)) =ᵐ[μ] infFirstAcceptTime (fun i ↦ Y i ⁻¹' Ioi α₁) := by
    refine infFirstAcceptTime_ae_eq_of_zero_or_pos μ hg0
      (by ext ω; simp [thresholdAcceptEvent_def, infDecayedReward_def])
      (measurableSet_Ioi.preimage (hY_meas 0)) (fun hgpos i ↦ ?_)
      (fun h0 ↦ by simpa [h0] using hprob 0)
    ext ω; simp only [thresholdAcceptEvent_def, infDecayedReward_def, mem_ofPred_eq, mem_preimage,
      mem_Ioi]
    exact ⟨fun h ↦ lt_of_mul_lt_mul_left h (pow_nonneg hg0 i),
      fun h ↦ mul_lt_mul_of_pos_left h (pow_pos hgpos i)⟩
  exact ⟨isStoppingTime_infThreshold _ _,
    infThresholdBound_le_continuousDecay_competitiveRatio_of_baseAccept μ hg0 hg1 hY_indep
      hY_ident hY_meas hY_nn hY0_int hY0_pos hY_indep hY_meas measurable_id (fun _ _ ↦ rfl)
      measurableSet_Ioi (baseQuantileThreshold_nonneg μ (hY_meas 0) (hY_nn 0) hB)
      (fun _ ↦ Subset.rfl) (fun _ _ h ↦ mem_ofPred.mpr (le_of_lt h)) hprob hτ_ae⟩

/-- Infinite-horizon continuous-decay competitive-ratio lower bound with randomized tie-breaking.
-/
theorem infThresholdBound_le_continuousDecay_competitiveRatio_of_iid_tieBreak
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g : ℝ} {Y U : ℕ → Ω → ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hYU_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ (Y i ω, U i ω)) μ)
    (hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ)
    (hY_meas : ∀ i, Measurable (Y i)) (hU_meas : ∀ i, Measurable (U i))
    (hYU_stage_indep : ∀ i, ProbabilityTheory.IndepFun (Y i) (U i) μ)
    (hU_unif : ∀ i, ∀ θ ∈ Icc (0 : ℝ) 1, μ.real {ω | U i ω ≤ θ} = θ)
    (hY_nn : ∀ i ω, 0 ≤ Y i ω) (hY0_int : Integrable (Y 0) μ) (hY0_pos : 0 < ∫ ω, Y 0 ω ∂μ) :
    let α₁ := baseQuantileThreshold μ (Y 0) (infEffectiveHorizon g)
    let θ := baseTieBreakProb μ (Y 0) (infEffectiveHorizon g)
    let X := infDecayedReward g Y
    let τ := infFirstAcceptTime (tieBreakAcceptEvent X U (fun i ↦ g ^ i * α₁) (fun _ ↦ θ))
    IsStoppingTime
        (Filtration.natural (fun i ω ↦ (X i ω, U i ω))
          fun i ↦ (((hY_meas i).const_mul (g ^ i)).prodMk (hU_meas i)).stronglyMeasurable) τ ∧
      0 < expectedInfProphetSup μ X ∧ infThresholdBound g ≤ infCompetitiveRatio μ X τ := by
  dsimp only; set α₁ := baseQuantileThreshold μ (Y 0) (infEffectiveHorizon g)
  set θ := baseTieBreakProb μ (Y 0) (infEffectiveHorizon g)
  have hB : 1 ≤ infEffectiveHorizon g := one_le_infEffectiveHorizon hg0 hg1
  let S_acc : Set (ℝ × ℝ) := (Ioi α₁ ×ˢ (univ : Set ℝ)) ∪ ({α₁} ×ˢ Iic θ)
  have hS_acc : MeasurableSet S_acc := (measurableSet_Ioi.prod MeasurableSet.univ).union
    ((measurableSet_singleton α₁).prod measurableSet_Iic)
  have hprob (i) : μ.real ((fun ω ↦ (Y i ω, U i ω)) ⁻¹' S_acc) = 1 - g := by
    rw [show (fun ω ↦ (Y i ω, U i ω)) ⁻¹' S_acc =
          tieBreakAcceptEvent Y U (fun _ ↦ α₁) (fun _ ↦ θ) i by ext ω; simp [S_acc,
            tieBreakAcceptEvent_def],
      measureReal_tieBreakAcceptEvent_baseQuantileThreshold μ hY_ident hY_meas hU_meas
        hYU_stage_indep hU_unif (hY_nn 0) hB i, infEffectiveHorizon_def, inv_inv]
  have hτ_ae : infFirstAcceptTime (tieBreakAcceptEvent (infDecayedReward g Y) U
      (fun i ↦ g ^ i * α₁) (fun _ ↦ θ)) =ᵐ[μ]
      infFirstAcceptTime (fun i ↦ (fun ω ↦ (Y i ω, U i ω)) ⁻¹' S_acc) := by
    refine infFirstAcceptTime_ae_eq_of_zero_or_pos μ hg0
      (by ext ω; simp [S_acc, tieBreakAcceptEvent_def, infDecayedReward_def])
      (hS_acc.preimage ((hY_meas 0).prodMk (hU_meas 0))) (fun hgpos i ↦ ?_)
      (fun h0 ↦ by simpa [h0] using hprob 0)
    ext ω; have hgp : 0 < g ^ i := pow_pos hgpos i
    simp only [S_acc, tieBreakAcceptEvent_def, infDecayedReward_def, mem_union, mem_inter_iff,
      mem_ofPred_eq, mem_preimage, mem_prod, mem_Ioi, mem_univ, and_true, mem_singleton_iff,
      mem_Iic]
    exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (lt_of_mul_lt_mul_left h hgp.le))
        fun ⟨h1, h2⟩ ↦ Or.inr ⟨mul_left_cancel₀ hgp.ne' h1, h2⟩,
      fun h ↦ h.elim (fun h ↦ Or.inl (mul_lt_mul_of_pos_left h hgp))
        fun ⟨h1, h2⟩ ↦ Or.inr ⟨by rw [h1], h2⟩⟩
  exact ⟨isStoppingTime_infTieBreak _ _ _,
    infThresholdBound_le_continuousDecay_competitiveRatio_of_baseAccept μ hg0 hg1
      (hYU_indep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)) hY_ident hY_meas hY_nn hY0_int
      hY0_pos hYU_indep (fun i ↦ (hY_meas i).prodMk (hU_meas i)) measurable_fst (fun _ _ ↦ rfl)
      hS_acc (baseQuantileThreshold_nonneg μ (hY_meas 0) (hY_nn 0) hB)
      (fun _ _ hlt ↦ Or.inl ⟨hlt, trivial⟩) (fun _ _ hmem ↦ by
        rcases hmem with ⟨hlt, _⟩ | ⟨heq, _⟩ <;> [exact le_of_lt hlt; exact le_of_eq heq.symm])
      hprob hτ_ae⟩

end Papers.arxiv_2606_30118
