module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Vrins, Damiano Brigo, "Exact
   calibration of structural models via time-change", arXiv:2609.12666 (v2),
   https://arxiv.org/abs/2609.12666. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12666.DriftedBrownian

import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# AT1P Structural Model Calibration and Piecewise-Constant Volatility Grid Fit

This module formalizes Section 4.2 (`\label{sec:AT1P}`), Section 4.3, Appendix A.2
(`\label{app:AT1PasTC}`), and Appendix A.3 (`\label{app:CalAT1P}`) of Frédéric Vrins and Damiano
Brigo, *Exact calibration of structural models via time-change* (`arXiv:2609.12666v2`), under
standard Lean axioms:

1. **AT1P firm-value and barrier reduction (Eqs. (14)–(15) & Appendix A.2)**: `at1pFirmValue`,
   `at1pBarrier`, `at1pLogRatio`, `at1pFirmValue_le_at1pBarrier_iff` (cancellation of the
   risk-free rate `r` and payout ratio `p`), and `barrierFirstPassage_at1p_eq_firstPassageBelow`.
2. **Closed-form AT1P survival curve (Eq. (16) & Appendix A.2)**: `at1pSurvival`,
   `at1pSurvival_eq_explicit`, and `barrierSurvival_at1p_eq` identifying `G^{\mathrm{AT1P}}(t)`
   with `G_{\log(K_0/S_0)}^{\tilde{W}}(\Sigma^2(t))` where `μ = B - 1/2`.
3. **Time-changed constant-volatility AT1P and continuous AT1P calibration (Section 4.2)**:
   regularity `isRegularSurvival_at1pConstVolSurvival`, time-changed constant-volatility AT1P
   calibration `barrierSurvival_clockTimeChange_at1pConstVol_eq`, exact continuous AT1P
   calibration via `Σ^2(t) = Θ_{\log(K_0/S_0)}^{G,\tilde{W}}(t)` (`at1pSurvival_calibrated_eq`),
   and short-end implied variance explosion `tendsto_driftedBmImpliedClockRate_nhdsGT_zero`.
4. **Random-barrier SBTV scenario mixtures (Section 4.3, Eq. (18))**:
   `sbtvScenarioSurvival`, `isRegularSurvival_convex_comb`, and `isRegularSurvival_sbtvMixture`.
5. **Grid-point fit under piecewise-constant volatility (Lemma 4, `\label{th:pwcAT1P}`)**:
   `pwcGridClock`, `pwcGridVol`, `intervalIntegrable_pwcGridVol_sq`, `integral_pwcGridVol_sq_eq`,
   and `pwcAT1P_grid_fit` constructing a strictly positive piecewise-constant volatility schedule
   on `0 = t_0 < t_1 < \dots < t_n` whose AT1P survival curve matches any regular survival curve
   `G` at every grid point `t_i`.

## Main declarations

* `at1pFirmValue`, `at1pBarrier`, `at1pLogRatio`, `at1pFirmValue_le_at1pBarrier_iff`
* `barrierFirstPassage_at1p_eq_firstPassageBelow`, `at1pSurvival`, `at1pSurvival_eq_explicit`,
  `barrierSurvival_at1p_eq`
* `at1pConstVolSurvival`, `isRegularSurvival_at1pConstVolSurvival`, `at1pConstVolImpliedClock`,
  `barrierSurvival_clockTimeChange_at1pConstVol_eq`
* `at1pImpliedCumVar`, `isClock_at1pImpliedCumVar`, `at1pSurvival_calibrated_eq`,
  `tendsto_driftedBmImpliedClockRate_nhdsGT_zero`
* `sbtvScenarioSurvival`, `isRegularSurvival_convex_comb`, `isRegularSurvival_sbtvMixture`
* `pwcGridClock`, `pwcGridVol`, `intervalIntegrable_pwcGridVol_sq`, `integral_pwcGridVol_sq_eq`,
  `pwcAT1P_grid_fit`
* `exists_at1pCalibration_wiener_witness`

## Source correspondence

* Frédéric Vrins and Damiano Brigo, *Exact calibration of structural models via time-change*,
  `arXiv:2609.12666v2`, Section 4.2, Section 4.3, Appendix A.2, and Appendix A.3:
  * AT1P firm value and barrier (Eqs. (14)–(15)): `at1pFirmValue`, `at1pBarrier`,
    `at1pFirmValue_le_at1pBarrier_iff`, `barrierFirstPassage_at1p_eq_firstPassageBelow`.
  * AT1P survival probability (Eq. (16), Appendix A.2): `at1pSurvival`,
    `at1pSurvival_eq_explicit`, `barrierSurvival_at1p_eq`.
  * Time-changed constant-volatility AT1P and continuous AT1P calibration (Section 4.2):
    `isRegularSurvival_at1pConstVolSurvival`, `at1pConstVolImpliedClock`,
    `barrierSurvival_clockTimeChange_at1pConstVol_eq`, `at1pImpliedCumVar`,
    `at1pSurvival_calibrated_eq`.
  * Short-end explosion of implied clock rate (Section 4.2):
    `tendsto_driftedBmImpliedClockRate_nhdsGT_zero`.
  * Random-barrier SBTV scenario mixture regularity (Section 4.3, Eq. (18)):
    `sbtvScenarioSurvival`, `isRegularSurvival_convex_comb`, `isRegularSurvival_sbtvMixture`.
  * Grid-point fit with piecewise-constant volatility (Appendix A.3, Lemma 4):
    `pwcGridClock`, `pwcGridVol`, `integral_pwcGridVol_sq_eq`, `pwcAT1P_grid_fit`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_12666

/-! ### 1. AT1P Firm-Value, Barrier, and Log-Ratio Reduction (Eqs. (14)–(15) & Appendix A.2) -/

section AT1PProcess

/-- **AT1P firm-value process** (Eq. (14)):
`S_t^{AT1P} = S_0 exp(∫_0^t (r_u - p_u - σ²(u)/2) du + X_t)`, where `X_t = ∫_0^t σ(u) dW_u` is
the stochastic volatility integral. -/
def at1pFirmValue {Ω : Type*} (S₀ : ℝ) (r p σ : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  S₀ * Real.exp ((∫ u in (0 : ℝ)..(t : ℝ), (r u - p u - (1 / 2 : ℝ) * σ u ^ 2)) + X t ω)

/-- **AT1P time-dependent default barrier** (Eq. (15)):
`k(t) = K_0 exp(∫_0^t (r_u - p_u - B σ²(u)) du)`. -/
def at1pBarrier (K₀ B : ℝ) (r p σ : ℝ → ℝ) (t : ℝ) : ℝ :=
  K₀ * Real.exp (∫ u in (0 : ℝ)..t, (r u - p u - B * σ u ^ 2))

/-- **AT1P log firm-to-barrier ratio** (Appendix A.2):
`log(S_0 / K_0) + (B - 1/2) ∫_0^t σ²(u) du + X_t`. -/
def at1pLogRatio {Ω : Type*} (S₀ K₀ B : ℝ) (σ : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.log (S₀ / K₀) + (B - 1 / 2 : ℝ) * (∫ u in (0 : ℝ)..(t : ℝ), σ u ^ 2) + X t ω

/-- **Cancellation of drift rates `r` and `p` in AT1P default**: for `0 < S₀`, `0 < K₀`, and
interval-integrable `r, p, σ²` on `[0, t]`, `S_t^{AT1P}(ω) ≤ k(t)` holds if and only if
`at1pLogRatio S₀ K₀ B σ X t ω ≤ 0`, equivalently
`(B - 1/2) ∫_0^t σ²(u) du + X_t(ω) ≤ log(K_0 / S_0)`. -/
theorem at1pFirmValue_le_at1pBarrier_iff {Ω : Type*} {S₀ K₀ : ℝ} (hS₀ : 0 < S₀) (hK₀ : 0 < K₀)
    (B : ℝ) {r p σ : ℝ → ℝ} {t : ℝ≥0}
    (hr : IntervalIntegrable r volume 0 (t : ℝ))
    (hp : IntervalIntegrable p volume 0 (t : ℝ))
    (hσ : IntervalIntegrable (fun u ↦ σ u ^ 2) volume 0 (t : ℝ))
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    at1pFirmValue S₀ r p σ X t ω ≤ at1pBarrier K₀ B r p σ (t : ℝ) ↔
      (B - 1 / 2 : ℝ) * (∫ u in (0 : ℝ)..(t : ℝ), σ u ^ 2) + X t ω ≤ Real.log (K₀ / S₀) := by
  have hint1 : IntervalIntegrable (fun u ↦ r u - p u - (1 / 2 : ℝ) * σ u ^ 2) volume 0 (t : ℝ) :=
    (hr.sub hp).sub (hσ.const_mul (1 / 2 : ℝ))
  have hint2 : IntervalIntegrable (fun u ↦ r u - p u - B * σ u ^ 2) volume 0 (t : ℝ) :=
    (hr.sub hp).sub (hσ.const_mul B)
  have hdiff : (∫ u in (0 : ℝ)..(t : ℝ), (r u - p u - (1 / 2 : ℝ) * σ u ^ 2)) -
      (∫ u in (0 : ℝ)..(t : ℝ), (r u - p u - B * σ u ^ 2)) =
      (B - 1 / 2 : ℝ) * (∫ u in (0 : ℝ)..(t : ℝ), σ u ^ 2) := by
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hfun : (fun u ↦ (r u - p u - (1 / 2 : ℝ) * σ u ^ 2) - (r u - p u - B * σ u ^ 2)) =
        fun u ↦ (B - 1 / 2 : ℝ) * σ u ^ 2 := by
      ext u; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [at1pFirmValue, at1pBarrier]
  have hlhs :
      S₀ * Real.exp ((∫ u in (0 : ℝ)..(t : ℝ), (r u - p u - (1 / 2 : ℝ) * σ u ^ 2)) + X t ω) =
      Real.exp (Real.log S₀ +
        ((∫ u in (0 : ℝ)..(t : ℝ), (r u - p u - (1 / 2 : ℝ) * σ u ^ 2)) + X t ω)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hS₀, ← Real.exp_add]
  have hrhs : K₀ * Real.exp (∫ u in (0 : ℝ)..(t : ℝ), (r u - p u - B * σ u ^ 2)) =
      Real.exp (Real.log K₀ + (∫ u in (0 : ℝ)..(t : ℝ), (r u - p u - B * σ u ^ 2))) := by
    rw [Real.exp_add, Real.exp_log hK₀]
  rw [hlhs, hrhs, Real.exp_le_exp, Real.log_div hK₀.ne' hS₀.ne']
  constructor <;> intro h <;> linarith

/-- **Pathwise equivalence of AT1P default time and drifted Brownian first-passage time**
(Appendix A.2): the first-passage time of `S_t^{AT1P} - k(t)` below `0` coincides pathwise with
the first-passage time of `μ Θ(t) + X_t` below `log(K_0 / S_0)`, where `μ = B - 1/2` and
`Θ(t) = ∫_0^t σ²(u) du`. -/
theorem barrierFirstPassage_at1p_eq_firstPassageBelow {Ω : Type*} {S₀ K₀ : ℝ}
    (hS₀ : 0 < S₀) (hK₀ : 0 < K₀) (B : ℝ) {r p σ : ℝ → ℝ}
    (hr : ∀ t ≥ 0, IntervalIntegrable r volume 0 t)
    (hp : ∀ t ≥ 0, IntervalIntegrable p volume 0 t)
    (hσ : ∀ t ≥ 0, IntervalIntegrable (fun u ↦ σ u ^ 2) volume 0 t)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    barrierFirstPassage (at1pFirmValue S₀ r p σ X) (at1pBarrier K₀ B r p σ) ω =
      firstPassageBelow
        (fun s ω' ↦ (B - 1 / 2 : ℝ) * (∫ u in (0 : ℝ)..(s : ℝ), σ u ^ 2) + X s ω')
        (Real.log (K₀ / S₀)) ω := by
  have hset : {s : ℝ≥0 | at1pFirmValue S₀ r p σ X s ω - at1pBarrier K₀ B r p σ (s : ℝ) ≤ 0} =
      {s : ℝ≥0 | (B - 1 / 2 : ℝ) * (∫ u in (0 : ℝ)..(s : ℝ), σ u ^ 2) + X s ω ≤
        Real.log (K₀ / S₀)} := by
    refine Set.ext fun s ↦ ?_
    simp only [mem_ofPred_eq, sub_nonpos]
    exact at1pFirmValue_le_at1pBarrier_iff hS₀ hK₀ B
      (hr (s : ℝ) s.coe_nonneg) (hp (s : ℝ) s.coe_nonneg) (hσ (s : ℝ) s.coe_nonneg) X ω
  classical
  rw [barrierFirstPassage_def, firstPassageBelow_def, hittingAfter_def, hittingAfter_def]
  refine ite_congr (propext (exists_congr fun j ↦ ?_))
    (fun _ ↦ by simp only [mem_Iic, zero_le, true_and, hset]) (fun _ ↦ rfl)
  simp only [mem_Iic, zero_le, true_and]
  exact Set.ext_iff.mp hset j

end AT1PProcess

/-! ### 2. AT1P Survival Probability Curve (Eq. (16) & Appendix A.2) -/

section AT1PSurvival

/-- **AT1P survival probability curve** (Eq. (16)):
`G^{AT1P}(t) = G_{\log(K_0 / S_0)}^{\tilde{W}}(\Sigma^2(t))` where `μ = B - 1/2`. -/
def at1pSurvival (B S₀ K₀ : ℝ) (cumVar : ℝ → ℝ) (t : ℝ) : ℝ :=
  driftedBmSurvival (B - 1 / 2 : ℝ) (Real.log (K₀ / S₀)) (cumVar t)

/-- **Explicit closed-form AT1P survival curve (Eq. (16))**: whenever `0 < S₀`, `0 < K₀`, and
`0 < cumVar t`, `G^{AT1P}(t)` equals
`Φ((μ Σ²(t) - log(K_0/S_0)) / √(Σ²(t))) - (K_0/S_0)^{2μ} Φ((μ Σ²(t) + log(K_0/S_0)) / √(Σ²(t)))`
with `μ = B - 1/2`. -/
theorem at1pSurvival_eq_explicit {B S₀ K₀ : ℝ} (hS₀ : 0 < S₀) (hK₀ : 0 < K₀)
    {cumVar : ℝ → ℝ} {t : ℝ} (hV : 0 < cumVar t) :
    at1pSurvival B S₀ K₀ cumVar t =
      stdNormCdf (((B - 1 / 2 : ℝ) * cumVar t - Real.log (K₀ / S₀)) / √(cumVar t)) -
        (K₀ / S₀) ^ (2 * (B - 1 / 2 : ℝ)) *
          stdNormCdf (((B - 1 / 2 : ℝ) * cumVar t + Real.log (K₀ / S₀)) / √(cumVar t)) := by
  rw [at1pSurvival, driftedBmSurvival_of_pos _ _ hV,
    Real.rpow_def_of_pos (div_pos hK₀ hS₀), mul_comm (Real.log (K₀ / S₀))]

/-- **AT1P survival probability equals time-changed drifted Brownian survival (Appendix A.2)**:
for a continuous filtered Brownian motion `W`, `0 < K₀ < S₀`, `B ≤ 1/2`, and a deterministic clock
`Θ(t) = ∫_0^t σ²(u) du` with measurable `σ`, the AT1P survival probability matches
`at1pSurvival B S₀ K₀ Θ t` at every `t ≥ 0`. -/
theorem barrierSurvival_at1p_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcontW : ∀ ω, Continuous (W · ω))
    {S₀ K₀ B : ℝ} (hK₀ : 0 < K₀) (hKS : K₀ < S₀) (hB : B ≤ (1 / 2 : ℝ))
    {r p σ Θ : ℝ → ℝ} (hΘ : IsClock Θ) (hσ_meas : Measurable σ)
    (hr : ∀ t ≥ 0, IntervalIntegrable r volume 0 t)
    (hp : ∀ t ≥ 0, IntervalIntegrable p volume 0 t)
    (hσ_sq : ∀ t ≥ 0, IntervalIntegrable (fun u ↦ σ u ^ 2) volume 0 t)
    (hΘ_eq : ∀ t ≥ 0, ∫ u in (0 : ℝ)..t, σ u ^ 2 = Θ t)
    {t : ℝ} (ht : 0 ≤ t) :
    barrierSurvival P
        (at1pFirmValue S₀ r p σ (hW.itoIntegral (fun u _ ↦ σ (u : ℝ))))
        (at1pBarrier K₀ B r p σ) t =
      at1pSurvival B S₀ K₀ Θ t := by
  have hS₀ : 0 < S₀ := lt_trans hK₀ hKS
  have hk_neg : Real.log (K₀ / S₀) < 0 :=
    Real.log_neg (div_pos hK₀ hS₀) ((div_lt_one hS₀).mpr hKS)
  have hμ_le : B - 1 / 2 ≤ (0 : ℝ) := sub_nonpos.mpr hB
  have hproc_eq :
      (fun (s : ℝ≥0) (ω : Ω) ↦ (B - 1 / 2 : ℝ) * (∫ u in (0 : ℝ)..(s : ℝ), σ u ^ 2) +
        hW.itoIntegral (fun u _ ↦ σ (u : ℝ)) s ω) =
      (fun (s : ℝ≥0) (ω : Ω) ↦ (B - 1 / 2 : ℝ) * Θ (s : ℝ) +
        hW.itoIntegral (fun u _ ↦ σ (u : ℝ)) s ω) := by
    ext s ω
    rw [hΘ_eq (s : ℝ) s.2]
  have hbar_eq :
      barrierSurvival P
          (at1pFirmValue S₀ r p σ (hW.itoIntegral (fun u _ ↦ σ (u : ℝ))))
          (at1pBarrier K₀ B r p σ) t =
        fptSurvival P
          (fun (s : ℝ≥0) (ω : Ω) ↦ (B - 1 / 2 : ℝ) * Θ (s : ℝ) +
            hW.itoIntegral (fun u _ ↦ σ (u : ℝ)) s ω)
          (Real.log (K₀ / S₀)) t := by
    rw [barrierSurvival_def, fptSurvival_def, survivalProb_def, survivalProb_def]
    congr 1
    ext ω
    simp only [mem_ofPred_eq, barrierFirstPassage_at1p_eq_firstPassageBelow hS₀ hK₀ B hr hp hσ_sq]
    rw [hproc_eq]
  rw [hbar_eq, fptSurvival_driftedDiffusion_eq hW hcontW hΘ hσ_meas hσ_sq hΘ_eq hμ_le hk_neg ht,
    at1pSurvival]

end AT1PSurvival

/-! ### 3. Time-Changed Constant-Volatility AT1P & Continuous Calibration (Section 4.2) -/

section AT1PCalibration

private lemma isClock_mul_left {c : ℝ} (hc : 0 < c) : IsClock (fun s ↦ c * s) :=
  ⟨fun _ ↦ c,
    ⟨fun _ _ ↦ intervalIntegrable_const,
      Eventually.of_forall fun _ ↦ hc,
      (tendsto_id.const_mul_atTop hc).congr' (Eventually.of_forall fun t ↦ by simp [mul_comm])⟩,
    fun s _ ↦ by simp [mul_comm]⟩

private lemma continuous_primitive_of_nonneg {f : ℝ → ℝ}
    (hf : ∀ t ≥ 0, IntervalIntegrable f volume 0 t) :
    Continuous (fun s : ℝ≥0 ↦ ∫ u in (0 : ℝ)..(s : ℝ), f u) := by
  let f₀ : ℝ → ℝ := fun u ↦ if 0 ≤ u then f u else 0
  have hf₀_int : ∀ a b : ℝ, IntervalIntegrable f₀ volume a b := by
    have h0 : ∀ T : ℝ, IntervalIntegrable f₀ volume 0 T := by
      intro T
      by_cases hT : 0 ≤ T
      · have hae : f =ᵐ[volume.restrict (Set.Ioc 0 T)] f₀ := by
          rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
          refine Eventually.of_forall fun u hu ↦ ?_
          dsimp only [f₀]
          rw [ite_eq_left hu.1.le]
        exact ⟨(hf T hT).1.congr_fun_ae hae,
          by rw [Set.Ioc_eq_empty (not_lt.mpr hT)]; exact integrableOn_empty⟩
      · push Not at hT
        have hae : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[volume.restrict (Set.Ioc T 0)] f₀ := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, Filter.EventuallyEq,
            ae_restrict_iff' measurableSet_Ioo]
          refine Eventually.of_forall fun u hu ↦ ?_
          dsimp only [f₀]
          rw [ite_eq_right (not_le.mpr hu.2)]
        have h0_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 T :=
          intervalIntegrable_const
        exact ⟨by rw [Set.Ioc_eq_empty (not_lt.mpr hT.le)]; exact integrableOn_empty,
          h0_const.2.congr_fun_ae hae⟩
    intro a b
    exact (h0 a).symm.trans (h0 b)
  have hcont : Continuous (fun s : ℝ≥0 ↦ ∫ u in (0 : ℝ)..(s : ℝ), f₀ u) :=
    (intervalIntegral.continuous_primitive hf₀_int 0).comp NNReal.continuous_coe
  refine hcont.congr fun s ↦ ?_
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  have hu0 : 0 ≤ u := (min_eq_left s.2).symm.trans_le hu.1
  dsimp only [f₀]
  rw [ite_eq_left hu0]

/-- **Constant-volatility AT1P survival curve** (`Σ²(t) = σ₀² t`, Section 4.2). -/
def at1pConstVolSurvival (B σ₀ S₀ K₀ t : ℝ) : ℝ :=
  at1pSurvival B S₀ K₀ (fun s ↦ σ₀ ^ 2 * s) t

/-- **Regularity of constant-volatility AT1P survival curve (Section 4.2)**: for `0 < K₀ < S₀`,
`B ≤ 1/2`, and `σ₀ ≠ 0`, `at1pConstVolSurvival B σ₀ S₀ K₀` is a regular survival function. -/
theorem isRegularSurvival_at1pConstVolSurvival {B σ₀ S₀ K₀ : ℝ}
    (hK₀ : 0 < K₀) (hKS : K₀ < S₀) (hB : B ≤ (1 / 2 : ℝ)) (hσ₀ : σ₀ ≠ 0) :
    IsRegularSurvival (at1pConstVolSurvival B σ₀ S₀ K₀) := by
  have hS₀ : 0 < S₀ := lt_trans hK₀ hKS
  have hk_neg : Real.log (K₀ / S₀) < 0 :=
    Real.log_neg (div_pos hK₀ hS₀) ((div_lt_one hS₀).mpr hKS)
  have hμ_le : B - 1 / 2 ≤ (0 : ℝ) := sub_nonpos.mpr hB
  exact (isRegularSurvival_driftedBmSurvival hμ_le hk_neg).comp_isClock
    (isClock_mul_left (sq_pos_of_ne_zero hσ₀))

/-- **Implied clock for time-changed constant-volatility AT1P** (Section 4.2):
`Θ^{G, AT1P} = (G^{AT1P})⁻¹ ∘ G`. -/
def at1pConstVolImpliedClock (G : ℝ → ℝ) (B σ₀ S₀ K₀ t : ℝ) : ℝ :=
  impliedClock G (at1pConstVolSurvival B σ₀ S₀ K₀) t

/-- Under `IsRegularSurvival G`, `0 < K₀ < S₀`, `B ≤ 1/2`, and `σ₀ ≠ 0`,
`at1pConstVolImpliedClock G B σ₀ S₀ K₀` is a deterministic clock (`IsClock`). -/
theorem isClock_at1pConstVolImpliedClock {G : ℝ → ℝ} (hG : IsRegularSurvival G)
    {B σ₀ S₀ K₀ : ℝ} (hK₀ : 0 < K₀) (hKS : K₀ < S₀) (hB : B ≤ (1 / 2 : ℝ)) (hσ₀ : σ₀ ≠ 0) :
    IsClock (at1pConstVolImpliedClock G B σ₀ S₀ K₀) :=
  impliedClock_isClock ⟨hG, isRegularSurvival_at1pConstVolSurvival hK₀ hKS hB hσ₀⟩

/-- **Exact calibration of time-changed constant-volatility AT1P (Section 4.2)**: time-changing
both the constant-volatility AT1P firm value `S_t^{AT1P}` and barrier `k(t)` by
`Θ = at1pConstVolImpliedClock G B σ₀ S₀ K₀` matches `G(t)` at every `t ≥ 0`. -/
theorem barrierSurvival_clockTimeChange_at1pConstVol_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcontW : ∀ ω, Continuous (W · ω))
    {G : ℝ → ℝ} (hG : IsRegularSurvival G)
    {S₀ K₀ B σ₀ : ℝ} (hK₀ : 0 < K₀) (hKS : K₀ < S₀) (hB : B ≤ (1 / 2 : ℝ)) (hσ₀ : σ₀ ≠ 0)
    {r p : ℝ → ℝ} (hr : ∀ t ≥ 0, IntervalIntegrable r volume 0 t)
    (hp : ∀ t ≥ 0, IntervalIntegrable p volume 0 t)
    {t : ℝ} (ht : 0 ≤ t) :
    let Θ := at1pConstVolImpliedClock G B σ₀ S₀ K₀
    let S := at1pFirmValue S₀ r p (fun _ ↦ σ₀) (hW.itoIntegral (fun _ _ ↦ σ₀))
    let k := at1pBarrier K₀ B r p (fun _ ↦ σ₀)
    barrierSurvival P (clockTimeChange S Θ) (fun s ↦ k (Θ s)) t = G t := by
  intro Θ S k
  have hS₀ : 0 < S₀ := lt_trans hK₀ hKS
  have hΘ := isClock_at1pConstVolImpliedClock hG hK₀ hKS hB hσ₀
  have hΘ_lin := isClock_mul_left (sq_pos_of_ne_zero hσ₀)
  have hH : BrownianIntegrable ℱ P (fun _ (_ : Ω) ↦ σ₀) :=
    brownianIntegrable_of_intervalIntegrable_sq measurable_const
      (fun T _ ↦ intervalIntegrable_const)
  have hcont_ito := hW.ae_continuous_itoIntegral (Eventually.of_forall hcontW) hH
  have hcont_S : ∀ᵐ ω ∂P, Continuous (S · ω) := by
    filter_upwards [hcont_ito] with ω hω
    have hint_cont : Continuous (fun s : ℝ≥0 ↦
        ∫ u in (0 : ℝ)..(s : ℝ), (r u - p u - (1 / 2 : ℝ) * σ₀ ^ 2)) :=
      continuous_primitive_of_nonneg fun T hT ↦
        ((hr T hT).sub (hp T hT)).sub intervalIntegrable_const
    exact continuous_const.mul (Real.continuous_exp.comp (hint_cont.add hω))
  have hcont_k : Continuous (fun s : ℝ≥0 ↦ k (s : ℝ)) := by
    have hint_cont : Continuous (fun s : ℝ≥0 ↦
        ∫ u in (0 : ℝ)..(s : ℝ), (r u - p u - B * σ₀ ^ 2)) :=
      continuous_primitive_of_nonneg fun T hT ↦
        ((hr T hT).sub (hp T hT)).sub intervalIntegrable_const
    exact continuous_const.mul (Real.continuous_exp.comp hint_cont)
  have hbar_tc : barrierSurvival P (clockTimeChange S Θ) (fun s ↦ k (Θ s)) t =
      barrierSurvival P S k (Θ t) := by
    have hcont_tc : ∀ᵐ ω ∂P, Continuous (fun s : ℝ≥0 ↦
        clockTimeChange S Θ s ω - k (Θ (s : ℝ))) := by
      filter_upwards [hcont_S] with ω hω
      have hΘ_nn : Continuous (fun s : ℝ≥0 ↦ (Θ (s : ℝ)).toNNReal) :=
        continuous_real_toNNReal.comp
          (hΘ.continuousOn.comp_continuous NNReal.continuous_coe fun s ↦ s.coe_nonneg)
      have hsub_eq : (fun s : ℝ≥0 ↦ clockTimeChange S Θ s ω - k (Θ (s : ℝ))) =
          fun s : ℝ≥0 ↦ S (Θ (s : ℝ)).toNNReal ω - k (((Θ (s : ℝ)).toNNReal : ℝ)) := by
        ext s
        simp only [clockTimeChange_apply]
        rw [Real.coe_toNNReal _ (hΘ.nonneg s.coe_nonneg)]
      rw [hsub_eq]
      exact (hω.comp hΘ_nn).sub (hcont_k.comp hΘ_nn)
    have hcont_base : ∀ᵐ ω ∂P, Continuous (fun s : ℝ≥0 ↦ S s ω - k (s : ℝ)) := by
      filter_upwards [hcont_S] with ω hω
      exact hω.sub hcont_k
    have hlhs_fpt : barrierSurvival P (clockTimeChange S Θ) (fun s ↦ k (Θ s)) t =
        fptSurvival P (fun s ω' ↦ clockTimeChange S Θ s ω' - k (Θ (s : ℝ))) 0 t := rfl
    have hrhs_fpt : barrierSurvival P S k (Θ t) =
        fptSurvival P (fun s ω' ↦ S s ω' - k (s : ℝ)) 0 (Θ t) := rfl
    rw [hlhs_fpt, hrhs_fpt,
      fptSurvival_eq_prob_lt_runningInf hcont_tc 0 ht,
      fptSurvival_eq_prob_lt_runningInf hcont_base 0 (hΘ.nonneg ht)]
    refine measureReal_congr ?_
    refine Eventually.of_forall fun ω ↦ ?_
    have hsub : clockTimeChange (fun s ω' ↦ S s ω' - k (s : ℝ)) Θ =
        fun s ω' ↦ clockTimeChange S Θ s ω' - k (Θ (s : ℝ)) := by
      ext s ω'
      simp only [clockTimeChange_apply]
      rw [Real.coe_toNNReal _ (hΘ.nonneg s.coe_nonneg)]
    have hrun_eq := runningInf_clockTimeChange_eq (fun s ω' ↦ S s ω' - k (s : ℝ))
      hΘ.isClockWeak.1 hΘ.continuousOn hΘ.isClockWeak.2.1.monotoneOn t.toNNReal ω
    have hθ_nn : (Θ ((t.toNNReal : ℝ))).toNNReal = (Θ t).toNNReal := by
      rw [Real.coe_toNNReal t ht]
    have ht_nn : (⟨t, ht⟩ : ℝ≥0) = t.toNNReal := Subtype.ext (max_eq_left ht).symm
    have hΘt_nn : (⟨Θ t, hΘ.nonneg ht⟩ : ℝ≥0) = (Θ t).toNNReal :=
      Subtype.ext (max_eq_left (hΘ.nonneg ht)).symm
    rw [hθ_nn] at hrun_eq
    simp only [mem_ofPred_eq]
    rw [← hsub, ht_nn, hΘt_nn, hrun_eq]
  rw [hbar_tc, barrierSurvival_at1p_eq hW hcontW hK₀ hKS hB hΘ_lin measurable_const hr hp
      (fun _ _ ↦ intervalIntegrable_const)
      (fun s _ ↦ by simp [mul_comm]) (hΘ.nonneg ht)]
  exact impliedClock_isImpliedClock ⟨hG, isRegularSurvival_at1pConstVolSurvival hK₀ hKS hB hσ₀⟩ t ht

/-- **Implied cumulative variance for continuous AT1P calibration** (Section 4.2, Eq. (17)):
`Σ²(t) = Θ_{\log(K_0/S_0)}^{G,\tilde{W}}(t)`. -/
def at1pImpliedCumVar (G : ℝ → ℝ) (B S₀ K₀ t : ℝ) : ℝ :=
  driftedBmImpliedClock G (B - 1 / 2 : ℝ) (Real.log (K₀ / S₀)) t

/-- Under `IsRegularSurvival G`, `0 < K₀ < S₀`, and `B ≤ 1/2`, `at1pImpliedCumVar G B S₀ K₀` is a
deterministic clock (`IsClock`). -/
theorem isClock_at1pImpliedCumVar {G : ℝ → ℝ} (hG : IsRegularSurvival G)
    {B S₀ K₀ : ℝ} (hK₀ : 0 < K₀) (hKS : K₀ < S₀) (hB : B ≤ (1 / 2 : ℝ)) :
    IsClock (at1pImpliedCumVar G B S₀ K₀) := by
  have hS₀ : 0 < S₀ := lt_trans hK₀ hKS
  exact isClock_driftedBmImpliedClock hG (sub_nonpos.mpr hB)
    (Real.log_neg (div_pos hK₀ hS₀) ((div_lt_one hS₀).mpr hKS))

/-- **Exact continuous calibration of the original AT1P model (Section 4.2)**: setting the
cumulative variance `Σ²(t) = at1pImpliedCumVar G B S₀ K₀ t` makes `at1pSurvival` match `G(t)`
at every `t ≥ 0`. -/
theorem at1pSurvival_calibrated_eq {G : ℝ → ℝ} (hG : IsRegularSurvival G)
    {B S₀ K₀ : ℝ} (hK₀ : 0 < K₀) (hKS : K₀ < S₀) (hB : B ≤ (1 / 2 : ℝ))
    {t : ℝ} (ht : 0 ≤ t) :
    at1pSurvival B S₀ K₀ (at1pImpliedCumVar G B S₀ K₀) t = G t := by
  have hS₀ : 0 < S₀ := lt_trans hK₀ hKS
  exact impliedClock_isImpliedClock
    ⟨hG, isRegularSurvival_driftedBmSurvival (sub_nonpos.mpr hB)
      (Real.log_neg (div_pos hK₀ hS₀) ((div_lt_one hS₀).mpr hKS))⟩ t ht

/-- **Vanishing of drifted Brownian first-passage density at operational time zero (Section 4.2)**:
for any `μ : ℝ` and `k < 0`, `g_k^{\tilde{W}}(u) → 0` as `u ↓ 0`. -/
theorem tendsto_driftedBmFirstPassageDensity_nhdsGT_zero (μ : ℝ) {k : ℝ} (hk : k < 0) :
    Tendsto (driftedBmFirstPassageDensity μ k) (𝓝[>] 0) (𝓝 0) := by
  have ha_pos : 0 < -k := neg_pos.mpr hk
  have hc_pos : 0 < k ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hk.ne) two_pos
  have hcore : Tendsto (fun y : ℝ ↦ y ^ (3 / 2 : ℝ) * Real.exp (-(k ^ 2 / 2) * y)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2 : ℝ) (k ^ 2 / 2) hc_pos
  let C : ℝ := (-k / Real.sqrt (2 * Real.pi)) * Real.exp (μ * k)
  have hdom : Tendsto (fun u : ℝ ↦
      C * ((u⁻¹) ^ (3 / 2 : ℝ) * Real.exp (-(k ^ 2 / 2) * u⁻¹))) (𝓝[>] 0) (𝓝 0) := by
    have h := (hcore.comp tendsto_inv_nhdsGT_zero).const_mul C
    simpa only [mul_zero, Function.comp_apply] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (eventually_nhdsWithin_of_forall fun u hu ↦
      (driftedBmFirstPassageDensity_pos μ hk hu).le)
    (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
  rw [driftedBmFirstPassageDensity_of_pos μ k hu, stdNormPdf_eq]
  have hpow : (u⁻¹) ^ (3 / 2 : ℝ) = (u ^ (3 / 2 : ℝ))⁻¹ := Real.inv_rpow hu.le _
  have hexp_le : Real.exp (-(((μ * u - k) / √u) ^ 2 / 2)) ≤
      Real.exp (μ * k) * Real.exp (-(k ^ 2 / 2) * u⁻¹) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [div_pow, Real.sq_sqrt hu.le]
    have hu_ne : u ≠ 0 := hu.ne'
    have hdiff : (μ * k + -(k ^ 2 / 2) * u⁻¹) - -((μ * u - k) ^ 2 / u / 2) =
        μ ^ 2 * u / 2 := by
      field_simp [hu_ne]; ring
    have hnonneg : 0 ≤ μ ^ 2 * u / 2 := div_nonneg (mul_nonneg (sq_nonneg μ) hu.le) two_pos.le
    linarith
  calc (-k / u ^ (3 / 2 : ℝ)) * ((Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(((μ * u - k) / √u) ^ 2 / 2)))
      = (-k / Real.sqrt (2 * Real.pi)) *
          ((u⁻¹) ^ (3 / 2 : ℝ) * Real.exp (-(((μ * u - k) / √u) ^ 2 / 2))) := by
        rw [hpow]; ring
    _ ≤ (-k / Real.sqrt (2 * Real.pi)) *
          ((u⁻¹) ^ (3 / 2 : ℝ) * (Real.exp (μ * k) * Real.exp (-(k ^ 2 / 2) * u⁻¹))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg (inv_nonneg.mpr hu.le) _)) ?_
        exact div_nonneg ha_pos.le (Real.sqrt_nonneg _)
    _ = C * ((u⁻¹) ^ (3 / 2 : ℝ) * Real.exp (-(k ^ 2 / 2) * u⁻¹)) := by
        dsimp only [C]; ring

/-- **Short-end implied variance explosion for drifted Brownian / AT1P models (Section 4.2)**:
if `G` is regular with `lim_{t ↓ 0} h(t) = h₀ > 0`, `μ ≤ 0`, `k < 0`,
`Θ = driftedBmImpliedClock G μ k`, and `θ(t) = (-G'(t)) / g_k^{\tilde{W}}(Θ(t))` on `(0, δ)`,
then `θ(t) → +∞` as `t ↓ 0`. -/
theorem tendsto_driftedBmImpliedClockRate_nhdsGT_zero {G : ℝ → ℝ} (hG : IsRegularSurvival G)
    {μ k h₀ : ℝ} (hμ : μ ≤ 0) (hk : k < 0) (hh₀ : 0 < h₀)
    (hhaz : Tendsto (hazardRate G) (𝓝[>] 0) (𝓝 h₀))
    {θ : ℝ → ℝ} (hθ_eq : ∀ᶠ t in 𝓝[>] 0,
      θ t = (-deriv G t) / driftedBmFirstPassageDensity μ k (driftedBmImpliedClock G μ k t)) :
    Tendsto θ (𝓝[>] 0) atTop := by
  have hΘ := isClock_driftedBmImpliedClock hG hμ hk
  have hΘ_gt : Tendsto (driftedBmImpliedClock G μ k) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ hΘ.pos ht⟩
    have hc := hΘ.continuousOn 0 self_mem_Ici
    exact (hc.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)).trans_eq
      (congrArg 𝓝 hΘ.isClockWeak.1)
  have hden_tend : Tendsto
      (fun t ↦ driftedBmFirstPassageDensity μ k (driftedBmImpliedClock G μ k t))
      (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_driftedBmFirstPassageDensity_nhdsGT_zero μ hk).comp hΘ_gt,
        eventually_nhdsWithin_of_forall fun t ht ↦
          driftedBmFirstPassageDensity_pos μ hk (hΘ.pos ht)⟩
  have hG_tend : Tendsto G (𝓝[>] 0) (𝓝 1) := by
    have hc := hG.continuousOn 0 self_mem_Ici
    exact (hc.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)).trans_eq
      (congrArg 𝓝 hG.2.1)
  have hnum_tend : Tendsto (fun t ↦ -deriv G t) (𝓝[>] 0) (𝓝 h₀) := by
    have hmul := hhaz.mul hG_tend
    rw [mul_one] at hmul
    refine hmul.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    dsimp only
    rw [hazardRate_def, neg_div, neg_mul, div_mul_cancel₀ _ (hG.pos (le_of_lt ht)).ne']
  have hdiv : Tendsto (fun t ↦ (-deriv G t) /
      driftedBmFirstPassageDensity μ k (driftedBmImpliedClock G μ k t)) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using
      hnum_tend.pos_mul_atTop hh₀ (tendsto_inv_nhdsGT_zero.comp hden_tend)
  exact hdiv.congr' (hθ_eq.mono fun _ h ↦ h.symm)

end AT1PCalibration

/-! ### 4. Random-Barrier SBTV Scenario Mixtures (Section 4.3, Eq. (18)) -/

section SBTVMixture

/-- **Single-scenario SBTV survival curve** (Section 4.3, Eq. (18)): for log-distance to default
`h̃ = log(S_0 / K_0) > 0`, drift `μ ≤ 0`, and volatility `γ > 0`,
`G_scenario(t) = Φ((μ γ² t + h̃) / (γ √t)) - exp(-2 μ h̃) Φ((μ γ² t - h̃) / (γ √t))` for `t > 0`
(`1` for `t ≤ 0`). -/
def sbtvScenarioSurvival (μ γ h_tilde t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else
    stdNormCdf ((μ * γ ^ 2 * t + h_tilde) / (γ * √t)) -
      Real.exp (-2 * μ * h_tilde) * stdNormCdf ((μ * γ ^ 2 * t - h_tilde) / (γ * √t))

/-- Identification of `sbtvScenarioSurvival μ γ h_tilde` with
`driftedBmSurvival (μ * γ) (-h_tilde / γ)` for `0 < γ`. -/
theorem sbtvScenarioSurvival_eq_driftedBmSurvival {μ γ h_tilde : ℝ} (hγ : 0 < γ) (t : ℝ) :
    sbtvScenarioSurvival μ γ h_tilde t = driftedBmSurvival (μ * γ) (-h_tilde / γ) t := by
  by_cases ht : t ≤ 0
  · rw [sbtvScenarioSurvival, ite_eq_left ht, driftedBmSurvival_of_nonpos _ _ ht]
  · have ht_pos : 0 < t := not_le.mp ht
    rw [sbtvScenarioSurvival, ite_eq_right ht, driftedBmSurvival_of_pos _ _ ht_pos]
    have hγ_ne : γ ≠ 0 := hγ.ne'
    have hsqrt_ne : √t ≠ 0 := Real.sqrt_ne_zero'.mpr ht_pos
    have h1 : (μ * γ ^ 2 * t + h_tilde) / (γ * √t) = (μ * γ * t - -h_tilde / γ) / √t := by
      field_simp [hγ_ne, hsqrt_ne]; ring
    have h2 : (μ * γ ^ 2 * t - h_tilde) / (γ * √t) = (μ * γ * t + -h_tilde / γ) / √t := by
      field_simp [hγ_ne, hsqrt_ne]; ring
    have hexp : -2 * μ * h_tilde = 2 * (μ * γ) * (-h_tilde / γ) := by
      field_simp [hγ_ne]
    rw [h1, h2, hexp]

/-- Regularity of a single SBTV scenario survival curve when `μ ≤ 0`, `0 < γ`, and `0 < h_tilde`. -/
theorem isRegularSurvival_sbtvScenarioSurvival {μ γ h_tilde : ℝ}
    (hμ : μ ≤ 0) (hγ : 0 < γ) (hh : 0 < h_tilde) :
    IsRegularSurvival (sbtvScenarioSurvival μ γ h_tilde) := by
  have hreg := isRegularSurvival_driftedBmSurvival
    (mul_nonpos_of_nonpos_of_nonneg hμ hγ.le) (div_neg_of_neg_of_pos (neg_lt_zero.mpr hh) hγ)
  exact hreg.congr_Ici fun t _ ↦ (sbtvScenarioSurvival_eq_driftedBmSurvival hγ t).symm

/-- **Finite convex combinations of regular survival functions are regular**: if `ι` is finite
and nonempty, `0 < p i` with `∑ i, p i = 1`, and each `G i` is regular, then
`t ↦ ∑ i, p i * G i t` is a regular survival function. -/
theorem isRegularSurvival_convex_comb {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    {G : ι → ℝ → ℝ} (hG : ∀ i, IsRegularSurvival (G i)) :
    IsRegularSurvival (fun t ↦ ∑ i, p i * G i t) := by
  classical
  refine ⟨fun t ht ↦ ?_, ?_, ?_, fun T hT ↦ ?_, ?_⟩
  · refine ⟨Finset.sum_pos (fun i _ ↦ mul_pos (hp_pos i) ((hG i).pos ht)) Finset.univ_nonempty, ?_⟩
    calc ∑ i, p i * G i t ≤ ∑ i, p i * 1 :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left ((hG i).le_one ht) (hp_pos i).le
      _ = 1 := by simp [hp_sum]
  · simp [hp_sum, fun i ↦ (hG i).2.1]
  · have hsum_tend : ∀ s : Finset ι,
        Tendsto (fun t ↦ ∑ i ∈ s, p i * G i t) atTop (𝓝 (∑ i ∈ s, p i * 0)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((hG a).2.2.1.const_mul (p a)).add ih
    simpa using hsum_tend Finset.univ
  · have hsum_ac : ∀ s : Finset ι,
        AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, p i * G i t) 0 T := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
      | @insert a s ha ih =>
        have hcongr : EqOn (fun t ↦ ∑ i ∈ insert a s, p i * G i t)
            (fun t ↦ p a * G a t + ∑ i ∈ s, p i * G i t) (uIcc 0 T) :=
          fun t _ ↦ Finset.sum_insert ha
        exact (((hG a).2.2.2.1 T hT).const_mul (p a) |>.add ih).congr hcongr.symm
    exact hsum_ac Finset.univ
  · have hae_all : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
        ∀ i : ι, HasDerivAt (G i) (deriv (G i) t) t ∧ deriv (G i) t < 0 :=
      ae_all_iff.mpr fun i ↦ ((hG i).ae_hasDerivAt.and (hG i).2.2.2.2)
    filter_upwards [hae_all] with t ht
    have hsum_deriv : HasDerivAt (fun s ↦ ∑ i, p i * G i s) (∑ i, p i * deriv (G i) t) t :=
      HasDerivAt.fun_sum fun i _ ↦ (ht i).1.const_mul (p i)
    rw [hsum_deriv.deriv]
    exact Finset.sum_neg (fun i _ ↦ mul_neg_of_pos_of_neg (hp_pos i) (ht i).2) Finset.univ_nonempty

/-- **Regularity of finite-scenario SBTV survival curves (Section 4.3, Eq. (18))**: if `μ ≤ 0`,
`0 < γ`, and the random log-barrier `h̃` takes strictly positive values `h̃_i > 0` with strictly
positive weights `p_i > 0` (`∑ i, p_i = 1`), then the scenario-averaged survival curve
`G^X(t) = ∑ i, p_i G_{h̃_i}(t)` is regular. -/
theorem isRegularSurvival_sbtvMixture {ι : Type*} [Fintype ι] [Nonempty ι]
    {μ γ : ℝ} (hμ : μ ≤ 0) (hγ : 0 < γ)
    {p h_tilde : ι → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    (hh_pos : ∀ i, 0 < h_tilde i) :
    IsRegularSurvival (fun t ↦ ∑ i, p i * sbtvScenarioSurvival μ γ (h_tilde i) t) :=
  isRegularSurvival_convex_comb hp_pos hp_sum fun i ↦
    isRegularSurvival_sbtvScenarioSurvival hμ hγ (hh_pos i)

end SBTVMixture

/-! ### 5. Grid-Point Fit Under Piecewise-Constant Volatility (Appendix A.3, Lemma 4) -/

section PiecewiseConstantAT1P

/-- **Piecewise-linear grid clock interpolating a target clock `Θ₀` on `0 = t_0 < t_1 < ... < t_n`**
(Appendix A.3, Lemma 4): linear on each `[t_{i-1}, t_i)` with slope
`(Θ₀(t_i) - Θ₀(t_{i-1})) / (t_i - t_{i-1})`, `0` for `s ≤ 0`, and slope `1` on `[t_n, ∞)`. -/
def pwcGridClock {n : ℕ} (t : Fin (n + 1) → ℝ) (Θ₀ : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ 0 then 0
  else if h : ∃ i : Fin n, t i.castSucc ≤ s ∧ s < t i.succ then
    let i := Classical.choose h
    Θ₀ (t i.castSucc) +
      ((Θ₀ (t i.succ) - Θ₀ (t i.castSucc)) / (t i.succ - t i.castSucc)) * (s - t i.castSucc)
  else
    Θ₀ (t (Fin.last n)) + (s - t (Fin.last n))

/-- **Piecewise-constant volatility schedule associated with `pwcGridClock`** (Appendix A.3,
Lemma 4): `σ(s) = √θ_i` on `[t_{i-1}, t_i)`, `0` for `s < 0`, and `1` for `s ≥ t_n`. -/
def pwcGridVol {n : ℕ} (t : Fin (n + 1) → ℝ) (Θ₀ : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s < 0 then 0
  else if h : ∃ i : Fin n, t i.castSucc ≤ s ∧ s < t i.succ then
    let i := Classical.choose h
    Real.sqrt ((Θ₀ (t i.succ) - Θ₀ (t i.castSucc)) / (t i.succ - t i.castSucc))
  else
    1

private lemma exists_unique_grid_interval {n : ℕ} {t : Fin (n + 1) → ℝ} (ht_mono : StrictMono t)
    {s : ℝ} (hs0 : t 0 ≤ s) (hsn : s < t (Fin.last n)) :
    ∃! i : Fin n, t i.castSucc ≤ s ∧ s < t i.succ := by
  induction n with
  | zero =>
    exfalso
    have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [h0] at hsn
    linarith
  | succ m ih =>
    by_cases hs_mid : s < t (Fin.last m).castSucc
    · obtain ⟨i₀, hi₀, huniq⟩ := ih (fun a b hab ↦ ht_mono (Fin.castSucc_lt_castSucc_iff.mpr hab))
        hs0 hs_mid
      refine ⟨i₀.castSucc, hi₀, fun j hj ↦ ?_⟩
      by_cases hj_last : j = Fin.last m
      · subst hj_last
        linarith [hj.1]
      · obtain ⟨j₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hj_last
        exact congrArg Fin.castSucc (huniq j₀ hj)
    · push Not at hs_mid
      refine ⟨Fin.last m, ⟨hs_mid, hsn⟩, fun j hj ↦ ?_⟩
      by_contra hne
      obtain ⟨j₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      have hle : j₀.castSucc.succ ≤ (Fin.last m).castSucc :=
        Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j₀.succ)
      linarith [hj.2, ht_mono.monotone hle]

private lemma pwcGridClock_of_mem_Ico {n : ℕ} {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0)
    (ht_mono : StrictMono t) {Θ₀ : ℝ → ℝ} (hΘ₀_0 : Θ₀ 0 = 0) (i : Fin n) {s : ℝ}
    (hs1 : t i.castSucc ≤ s) (hs2 : s < t i.succ) :
    pwcGridClock t Θ₀ s =
      Θ₀ (t i.castSucc) +
        ((Θ₀ (t i.succ) - Θ₀ (t i.castSucc)) / (t i.succ - t i.castSucc)) * (s - t i.castSucc) := by
  have h0_le : (0 : ℝ) ≤ t i.castSucc := ht0 ▸ ht_mono.monotone (Fin.zero_le _)
  by_cases hs0 : s ≤ 0
  · have hs_eq0 : s = 0 := le_antisymm hs0 (le_trans h0_le hs1)
    have hti_eq0 : t i.castSucc = 0 := le_antisymm (le_trans hs1 hs0) h0_le
    rw [pwcGridClock, ite_eq_left hs0, hti_eq0, hs_eq0, hΘ₀_0]
    ring
  · have hex : ∃ j : Fin n, t j.castSucc ≤ s ∧ s < t j.succ := ⟨i, hs1, hs2⟩
    rw [pwcGridClock, ite_eq_right hs0, dite_eq_left hex]
    have hsn : s < t (Fin.last n) := lt_of_lt_of_le hs2 (ht_mono.monotone (Fin.le_last _))
    obtain ⟨_, _, huniq⟩ := exists_unique_grid_interval ht_mono (ht0.symm ▸ (not_le.mp hs0).le) hsn
    have hi_eq : Classical.choose hex = i :=
      (huniq _ (Classical.choose_spec hex)).trans (huniq i ⟨hs1, hs2⟩).symm
    simp only [hi_eq]

private lemma pwcGridClock_of_ge_last {n : ℕ} {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0)
    (ht_mono : StrictMono t) {Θ₀ : ℝ → ℝ} (hΘ₀_0 : Θ₀ 0 = 0) {s : ℝ}
    (hsn : t (Fin.last n) ≤ s) :
    pwcGridClock t Θ₀ s = Θ₀ (t (Fin.last n)) + (s - t (Fin.last n)) := by
  have h0_le : (0 : ℝ) ≤ t (Fin.last n) := ht0 ▸ ht_mono.monotone (Fin.zero_le _)
  by_cases hs0 : s ≤ 0
  · have hlast0 : t (Fin.last n) = 0 := le_antisymm (le_trans hsn hs0) h0_le
    have hs_eq0 : s = 0 := le_antisymm hs0 (le_trans h0_le hsn)
    rw [pwcGridClock, ite_eq_left hs0, hlast0, hs_eq0, hΘ₀_0]
    ring
  · have hno : ¬ ∃ i : Fin n, t i.castSucc ≤ s ∧ s < t i.succ := by
      rintro ⟨i, _, hi2⟩
      linarith [ht_mono.monotone (Fin.le_last i.succ)]
    rw [pwcGridClock, ite_eq_right hs0, dite_eq_right hno]

private lemma pwcGridVol_of_mem_Ico {n : ℕ} {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0)
    (ht_mono : StrictMono t) (Θ₀ : ℝ → ℝ) (i : Fin n) {s : ℝ}
    (hs1 : t i.castSucc ≤ s) (hs2 : s < t i.succ) :
    pwcGridVol t Θ₀ s =
      Real.sqrt ((Θ₀ (t i.succ) - Θ₀ (t i.castSucc)) / (t i.succ - t i.castSucc)) := by
  have hs_nonneg : 0 ≤ s := le_trans (ht0 ▸ ht_mono.monotone (Fin.zero_le _)) hs1
  have hex : ∃ j : Fin n, t j.castSucc ≤ s ∧ s < t j.succ := ⟨i, hs1, hs2⟩
  rw [pwcGridVol, ite_eq_right (not_lt.mpr hs_nonneg), dite_eq_left hex]
  have hsn : s < t (Fin.last n) := lt_of_lt_of_le hs2 (ht_mono.monotone (Fin.le_last _))
  obtain ⟨_, _, huniq⟩ := exists_unique_grid_interval ht_mono (ht0.symm ▸ hs_nonneg) hsn
  have hi_eq : Classical.choose hex = i :=
    (huniq _ (Classical.choose_spec hex)).trans (huniq i ⟨hs1, hs2⟩).symm
  simp only [hi_eq]

private lemma pwcGridVol_of_ge_last {n : ℕ} {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0)
    (ht_mono : StrictMono t) (Θ₀ : ℝ → ℝ) {s : ℝ} (hsn : t (Fin.last n) ≤ s) :
    pwcGridVol t Θ₀ s = 1 := by
  have hs_nonneg : 0 ≤ s := le_trans (ht0 ▸ ht_mono.monotone (Fin.zero_le _)) hsn
  have hno : ¬ ∃ i : Fin n, t i.castSucc ≤ s ∧ s < t i.succ := by
    rintro ⟨i, _, hi2⟩
    linarith [ht_mono.monotone (Fin.le_last i.succ)]
  rw [pwcGridVol, ite_eq_right (not_lt.mpr hs_nonneg), dite_eq_right hno]

private lemma measurable_pwcGridVol {n : ℕ} {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0)
    (ht_mono : StrictMono t) (Θ₀ : ℝ → ℝ) :
    Measurable (pwcGridVol t Θ₀) := by
  let term : Fin n → ℝ → ℝ := fun i ↦
    (Set.Ico (t i.castSucc) (t i.succ)).indicator
      (fun _ ↦ Real.sqrt ((Θ₀ (t i.succ) - Θ₀ (t i.castSucc)) / (t i.succ - t i.castSucc)))
  let tail : ℝ → ℝ := (Set.Ici (t (Fin.last n))).indicator (fun _ ↦ (1 : ℝ))
  let f : ℝ → ℝ := fun s ↦ if s < 0 then 0 else (∑ i : Fin n, term i s) + tail s
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_Iio measurable_const
      ((Finset.measurable_sum Finset.univ fun _ _ ↦
          measurable_const.indicator measurableSet_Ico).add
        (measurable_const.indicator measurableSet_Ici))
  have heq : pwcGridVol t Θ₀ = f := by
    ext s
    by_cases hs0 : s < 0
    · simp [pwcGridVol, f, hs0]
    · have hs_nonneg : 0 ≤ s := not_lt.mp hs0
      by_cases hsn : s < t (Fin.last n)
      · obtain ⟨i, hi, huniq⟩ := exists_unique_grid_interval ht_mono (ht0.symm ▸ hs_nonneg) hsn
        rw [pwcGridVol_of_mem_Ico ht0 ht_mono Θ₀ i hi.1 hi.2]
        have hnot_ici : s ∉ Set.Ici (t (Fin.last n)) := not_le.mpr hsn
        have hmem_ico : s ∈ Set.Ico (t i.castSucc) (t i.succ) := hi
        rw [show f s = (∑ i : Fin n, term i s) + tail s from ite_eq_right hs0]
        have htail0 : tail s = 0 := Set.indicator_of_notMem hnot_ici _
        rw [htail0, add_zero, Finset.sum_eq_single i]
        · dsimp only [term]
          rw [Set.indicator_of_mem hmem_ico]
        · intro j _ hji
          exact Set.indicator_of_notMem (fun hj ↦ hji (huniq j hj)) _
        · intro hi_mem
          exact False.elim (hi_mem (Finset.mem_univ i))
      · have hs_ge : t (Fin.last n) ≤ s := not_lt.mp hsn
        rw [pwcGridVol_of_ge_last ht0 ht_mono Θ₀ hs_ge]
        have hmem_ici : s ∈ Set.Ici (t (Fin.last n)) := hs_ge
        rw [show f s = (∑ i : Fin n, term i s) + tail s from ite_eq_right hs0]
        have htail1 : tail s = 1 := Set.indicator_of_mem hmem_ici _
        have hsum0 : (∑ i : Fin n, term i s) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (fun hi ↦ ?_) _
          linarith [hi.2, ht_mono.monotone (Fin.le_last i.succ)]
        rw [hsum0, htail1, zero_add]
  rw [heq]
  exact hf_meas

/-- **Grid-point evaluation of `pwcGridClock`**: for every grid index `i : Fin (n + 1)`,
`pwcGridClock t Θ₀ (t i) = Θ₀ (t i)` whenever `Θ₀ 0 = 0`. -/
theorem pwcGridClock_at_grid {n : ℕ} {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0)
    (ht_mono : StrictMono t) {Θ₀ : ℝ → ℝ} (hΘ₀_0 : Θ₀ 0 = 0) (i : Fin (n + 1)) :
    pwcGridClock t Θ₀ (t i) = Θ₀ (t i) := by
  by_cases hi_last : i = Fin.last n
  · subst hi_last
    rw [pwcGridClock_of_ge_last ht0 ht_mono hΘ₀_0 le_rfl]
    ring
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi_last
    rw [pwcGridClock_of_mem_Ico ht0 ht_mono hΘ₀_0 j le_rfl (ht_mono j.castSucc_lt_succ)]
    ring

private lemma pwcGridVol_sq_integrable_and_eq {n : ℕ} {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0)
    (ht_mono : StrictMono t) {Θ₀ : ℝ → ℝ} (hΘ₀_0 : Θ₀ 0 = 0)
    (hΘ₀_mono : StrictMonoOn Θ₀ (Set.Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    IntervalIntegrable (fun u ↦ (pwcGridVol t Θ₀ u) ^ 2) volume 0 s ∧
      ∫ u in (0 : ℝ)..s, (pwcGridVol t Θ₀ u) ^ 2 = pwcGridClock t Θ₀ s := by
  have hrate_nonneg (j : Fin n) :
      0 ≤ (Θ₀ (t j.succ) - Θ₀ (t j.castSucc)) / (t j.succ - t j.castSucc) :=
    div_nonneg (sub_nonneg.mpr (hΘ₀_mono.monotoneOn
      (ht0 ▸ ht_mono.monotone (Fin.zero_le _)) (ht0 ▸ ht_mono.monotone (Fin.zero_le _))
      (ht_mono j.castSucc_lt_succ).le)) (sub_nonneg.mpr (ht_mono j.castSucc_lt_succ).le)
  have hstep (j : Fin n) {a b : ℝ} (ha : t j.castSucc ≤ a) (hab : a ≤ b) (hb : b ≤ t j.succ) :
      IntervalIntegrable (fun u ↦ (pwcGridVol t Θ₀ u) ^ 2) volume a b ∧
        ∫ u in a..b, (pwcGridVol t Θ₀ u) ^ 2 =
          ((Θ₀ (t j.succ) - Θ₀ (t j.castSucc)) / (t j.succ - t j.castSucc)) * (b - a) := by
    let c : ℝ := (Θ₀ (t j.succ) - Θ₀ (t j.castSucc)) / (t j.succ - t j.castSucc)
    have hcongr : EqOn (fun u ↦ (pwcGridVol t Θ₀ u) ^ 2) (fun _ ↦ c) (Set.Ioo a b) := by
      intro u hu
      dsimp only
      rw [pwcGridVol_of_mem_Ico ht0 ht_mono Θ₀ j (le_trans ha hu.1.le) (lt_of_lt_of_le hu.2 hb),
        Real.sq_sqrt (hrate_nonneg j)]
    have hae_uIoc : (fun u ↦ (pwcGridVol t Θ₀ u) ^ 2) =ᵐ[volume.restrict (uIoc a b)] fun _ ↦ c := by
      rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, Filter.EventuallyEq,
        ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun u hu ↦ hcongr hu
    have hae_Ioc : (fun u ↦ (pwcGridVol t Θ₀ u) ^ 2) =ᵐ[volume.restrict (Set.Ioc a b)]
        fun _ ↦ c := by
      rw [← uIoc_of_le hab]
      exact hae_uIoc
    have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ c) volume a b := intervalIntegrable_const
    refine ⟨⟨hconst_int.1.congr_fun_ae hae_Ioc.symm,
      by rw [Set.Ioc_eq_empty (not_lt.mpr hab)]; exact integrableOn_empty⟩, ?_⟩
    rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae_uIoc),
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hprefix (k : ℕ) (hk : k ≤ n) :
      IntervalIntegrable (fun u ↦ (pwcGridVol t Θ₀ u) ^ 2) volume 0
        (t ⟨k, Nat.lt_succ_of_le hk⟩) ∧
      ∫ u in (0 : ℝ)..t ⟨k, Nat.lt_succ_of_le hk⟩, (pwcGridVol t Θ₀ u) ^ 2 =
        Θ₀ (t ⟨k, Nat.lt_succ_of_le hk⟩) := by
    induction k with
    | zero =>
      have hz : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = 0 := rfl
      rw [hz, ht0, intervalIntegral.integral_same, hΘ₀_0]
      exact ⟨IntervalIntegrable.refl, rfl⟩
    | succ m ihm =>
      have hm_le : m ≤ n := Nat.le_of_succ_le hk
      let j : Fin n := ⟨m, Nat.lt_of_succ_le hk⟩
      have hj_cast : j.castSucc = ⟨m, Nat.lt_succ_of_le hm_le⟩ := rfl
      have hj_succ : j.succ = ⟨m + 1, Nat.lt_succ_of_le hk⟩ := rfl
      obtain ⟨hint1, heq1⟩ := ihm hm_le
      rw [← hj_cast] at hint1 heq1
      obtain ⟨hint2, heq2⟩ := hstep j le_rfl (ht_mono j.castSucc_lt_succ).le le_rfl
      rw [← hj_succ]
      refine ⟨hint1.trans hint2, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, heq1, heq2,
        div_mul_cancel₀ _ (sub_ne_zero.mpr (ht_mono j.castSucc_lt_succ).ne')]
      ring
  by_cases hsn : s < t (Fin.last n)
  · obtain ⟨j, hj, _⟩ := exists_unique_grid_interval ht_mono (ht0.symm ▸ hs) hsn
    have hj_le : j.val ≤ n := j.isLt.le
    have hj_cast : j.castSucc = ⟨j.val, Nat.lt_succ_of_le hj_le⟩ := rfl
    obtain ⟨hint1, heq1⟩ := hprefix j.val hj_le
    rw [← hj_cast] at hint1 heq1
    obtain ⟨hint2, heq2⟩ := hstep j le_rfl hj.1 hj.2.le
    refine ⟨hint1.trans hint2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, heq1, heq2,
      pwcGridClock_of_mem_Ico ht0 ht_mono hΘ₀_0 j hj.1 hj.2]
  · have hs_ge : t (Fin.last n) ≤ s := not_lt.mp hsn
    have hlast_idx : Fin.last n = ⟨n, Nat.lt_succ_of_le le_rfl⟩ := rfl
    obtain ⟨hint1, heq1⟩ := hprefix n le_rfl
    rw [← hlast_idx] at hint1 heq1
    have hcongr_tail : EqOn (fun u ↦ (pwcGridVol t Θ₀ u) ^ 2) (fun _ ↦ (1 : ℝ))
        (Set.Ioo (t (Fin.last n)) s) := by
      intro u hu
      dsimp only
      rw [pwcGridVol_of_ge_last ht0 ht_mono Θ₀ hu.1.le, one_pow]
    have hae_tail : (fun u ↦ (pwcGridVol t Θ₀ u) ^ 2) =ᵐ[volume.restrict (uIoc (t (Fin.last n)) s)]
        fun _ ↦ (1 : ℝ) := by
      rw [uIoc_of_le hs_ge, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, Filter.EventuallyEq,
        ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun u hu ↦ hcongr_tail hu
    have hae_tail_Ioc :
        (fun u ↦ (pwcGridVol t Θ₀ u) ^ 2) =ᵐ[volume.restrict (Set.Ioc (t (Fin.last n)) s)]
          fun _ ↦ (1 : ℝ) := by
      rw [← uIoc_of_le hs_ge]
      exact hae_tail
    have hconst_one : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume (t (Fin.last n)) s :=
      intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun u ↦ (pwcGridVol t Θ₀ u) ^ 2) volume (t (Fin.last n)) s :=
      ⟨hconst_one.1.congr_fun_ae hae_tail_Ioc.symm,
        by rw [Set.Ioc_eq_empty (not_lt.mpr hs_ge)]; exact integrableOn_empty⟩
    refine ⟨hint1.trans hint2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, heq1,
      intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae_tail),
      intervalIntegral.integral_const, smul_eq_mul, mul_one,
      pwcGridClock_of_ge_last ht0 ht_mono hΘ₀_0 hs_ge]

/-- **Interval integrability of `pwcGridVol ^ 2`**: if `Θ₀` is strictly increasing on `[0, ∞)`
with `Θ₀ 0 = 0`, then `u ↦ (pwcGridVol t Θ₀ u) ^ 2` is interval integrable on `[0, s]` for every
`s ≥ 0`. -/
theorem intervalIntegrable_pwcGridVol_sq {n : ℕ} {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0)
    (ht_mono : StrictMono t) {Θ₀ : ℝ → ℝ} (hΘ₀_0 : Θ₀ 0 = 0)
    (hΘ₀_mono : StrictMonoOn Θ₀ (Set.Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    IntervalIntegrable (fun u ↦ (pwcGridVol t Θ₀ u) ^ 2) volume 0 s :=
  (pwcGridVol_sq_integrable_and_eq ht0 ht_mono hΘ₀_0 hΘ₀_mono hs).1

/-- **Fundamental theorem of calculus for `pwcGridClock` and `pwcGridVol`**: if `Θ₀` is strictly
increasing on `[0, ∞)` with `Θ₀ 0 = 0`, then `∫_0^s (pwcGridVol t Θ₀ u)^2 du = pwcGridClock t Θ₀ s`
for every `s ≥ 0`. -/
theorem integral_pwcGridVol_sq_eq {n : ℕ} {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0)
    (ht_mono : StrictMono t) {Θ₀ : ℝ → ℝ} (hΘ₀_0 : Θ₀ 0 = 0)
    (hΘ₀_mono : StrictMonoOn Θ₀ (Set.Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    ∫ u in (0 : ℝ)..s, (pwcGridVol t Θ₀ u) ^ 2 = pwcGridClock t Θ₀ s :=
  (pwcGridVol_sq_integrable_and_eq ht0 ht_mono hΘ₀_0 hΘ₀_mono hs).2

/-- **Lemma 4 (`\label{th:pwcAT1P}`, Appendix A.3): Grid-point fit of `G` using AT1P with
piecewise-constant volatility**: given any grid `0 = t_0 < t_1 < ... < t_n` (`n ≥ 1`), regular
survival curve `G`, and AT1P parameters `0 < K_0 < S_0`, `B ≤ 1/2`, there exists a deterministic
clock `Θ` with strictly positive piecewise-constant volatility `σ` on `[t_{i-1}, t_i)` (`1` on
`[t_n, ∞)`) such that `Θ(s) = ∫_0^s σ²(u) du` for all `s ≥ 0` and
`G^{AT1P}(t_i) = G(t_i)` for every grid point `t_i` (`i = 0, ..., n`). -/
theorem pwcAT1P_grid_fit {n : ℕ} (_hn : 1 ≤ n) {t : Fin (n + 1) → ℝ}
    (ht0 : t 0 = 0) (ht_mono : StrictMono t)
    {G : ℝ → ℝ} (hG : IsRegularSurvival G)
    {S₀ K₀ B : ℝ} (hK₀ : 0 < K₀) (hKS : K₀ < S₀) (hB : B ≤ (1 / 2 : ℝ)) :
    ∃ (Θ σ : ℝ → ℝ),
      IsClock Θ ∧
      Measurable σ ∧
      (∀ i : Fin n, ∀ s ∈ Set.Ico (t i.castSucc) (t i.succ),
        0 < σ s ∧ σ s = σ (t i.castSucc)) ∧
      (∀ s ≥ 0, IntervalIntegrable (fun u ↦ σ u ^ 2) volume 0 s) ∧
      (∀ s ≥ 0, ∫ u in (0 : ℝ)..s, σ u ^ 2 = Θ s) ∧
      (∀ i : Fin (n + 1), at1pSurvival B S₀ K₀ Θ (t i) = G (t i)) := by
  let Θ₀ := at1pImpliedCumVar G B S₀ K₀
  have hΘ₀ : IsClock Θ₀ := isClock_at1pImpliedCumVar hG hK₀ hKS hB
  have hΘ₀_0 : Θ₀ 0 = 0 := hΘ₀.isClockWeak.1
  have hΘ₀_mono : StrictMonoOn Θ₀ (Set.Ici 0) := hΘ₀.isClockWeak.2.1
  let Θ := pwcGridClock t Θ₀
  let σ := pwcGridVol t Θ₀
  have hσ_pos_all : ∀ s ≥ 0, 0 < σ s := fun s hs ↦ by
    by_cases hsn : s < t (Fin.last n)
    · obtain ⟨i, hi, _⟩ := exists_unique_grid_interval ht_mono (ht0.symm ▸ hs) hsn
      rw [show σ s = pwcGridVol t Θ₀ s from rfl,
        pwcGridVol_of_mem_Ico ht0 ht_mono Θ₀ i hi.1 hi.2]
      refine Real.sqrt_pos.mpr (div_pos (sub_pos.mpr (hΘ₀_mono
        (ht0 ▸ ht_mono.monotone (Fin.zero_le _)) (ht0 ▸ ht_mono.monotone (Fin.zero_le _))
        (ht_mono i.castSucc_lt_succ))) (sub_pos.mpr (ht_mono i.castSucc_lt_succ)))
    · rw [show σ s = pwcGridVol t Θ₀ s from rfl,
        pwcGridVol_of_ge_last ht0 ht_mono Θ₀ (not_lt.mp hsn)]
      exact zero_lt_one
  have hΘ_top : Tendsto (fun s ↦ ∫ u in (0 : ℝ)..s, σ u ^ 2) atTop atTop := by
    have hlim : Tendsto (fun s ↦ Θ₀ (t (Fin.last n)) + (s - t (Fin.last n))) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_id.atTop_add tendsto_const_nhds)
    refine hlim.congr' ((eventually_ge_atTop (max 0 (t (Fin.last n)))).mono fun s hs ↦ ?_)
    have hs0 : 0 ≤ s := le_trans (le_max_left _ _) hs
    have hsn : t (Fin.last n) ≤ s := le_trans (le_max_right _ _) hs
    dsimp only
    rw [integral_pwcGridVol_sq_eq ht0 ht_mono hΘ₀_0 hΘ₀_mono hs0,
      pwcGridClock_of_ge_last ht0 ht_mono hΘ₀_0 hsn]
  refine ⟨Θ, σ,
    ⟨fun u ↦ σ u ^ 2, ⟨fun T hT ↦ intervalIntegrable_pwcGridVol_sq ht0 ht_mono hΘ₀_0 hΘ₀_mono hT,
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          exact sq_pos_of_pos (hσ_pos_all s (le_of_lt hs))), hΘ_top⟩,
      fun s hs ↦ (integral_pwcGridVol_sq_eq ht0 ht_mono hΘ₀_0 hΘ₀_mono hs).symm⟩,
    measurable_pwcGridVol ht0 ht_mono Θ₀,
    fun i s hs ↦ ⟨hσ_pos_all s (le_trans (ht0 ▸ ht_mono.monotone (Fin.zero_le _)) hs.1), ?_⟩,
    fun s hs ↦ intervalIntegrable_pwcGridVol_sq ht0 ht_mono hΘ₀_0 hΘ₀_mono hs,
    fun s hs ↦ integral_pwcGridVol_sq_eq ht0 ht_mono hΘ₀_0 hΘ₀_mono hs,
    fun i ↦ ?_⟩
  · change pwcGridVol t Θ₀ s = pwcGridVol t Θ₀ (t i.castSucc)
    rw [pwcGridVol_of_mem_Ico ht0 ht_mono Θ₀ i hs.1 hs.2,
      pwcGridVol_of_mem_Ico ht0 ht_mono Θ₀ i le_rfl (ht_mono i.castSucc_lt_succ)]
  · have hti_nonneg : 0 ≤ t i := ht0 ▸ ht_mono.monotone (Fin.zero_le i)
    change at1pSurvival B S₀ K₀ (pwcGridClock t Θ₀) (t i) = G (t i)
    rw [at1pSurvival, pwcGridClock_at_grid ht0 ht_mono hΘ₀_0 i]
    exact at1pSurvival_calibrated_eq hG hK₀ hKS hB hti_nonneg

end PiecewiseConstantAT1P

/-! ### 6. Domain-Authentic Wiener-Space Witness -/

section Witness

/-- **Intended-domain Wiener-space witness for AT1P calibration (Section 5.2)**: on
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` with `gluedWienerProcess`, `S₀ = 1`, `K₀ = 2 / 5`
(`0.4`), `σ₀ = 3 / 20` (`0.15`), `B = 0`, and `G(t) = exp(-t / 10)` (`r = p = 0`), the
time-changed constant-volatility AT1P survival curve matches `G(t)` at every `t ≥ 0`. -/
theorem exists_at1pCalibration_wiener_witness :
    let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let hfilt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
    let G : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 10 : ℝ) * t)
    let Θ := at1pConstVolImpliedClock G 0 (3 / 20 : ℝ) 1 (2 / 5 : ℝ)
    let S := at1pFirmValue 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ (3 / 20 : ℝ))
      (hfilt.itoIntegral (fun _ _ ↦ (3 / 20 : ℝ)))
    let k := at1pBarrier (2 / 5 : ℝ) 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ (3 / 20 : ℝ))
    IsRegularSurvival (at1pConstVolSurvival 0 (3 / 20 : ℝ) 1 (2 / 5 : ℝ)) ∧
      IsClock Θ ∧
      (∀ t ≥ 0, barrierSurvival stdWienerInfinitePi
        (clockTimeChange S Θ) (fun s ↦ k (Θ s)) t = G t) := by
  intro hm hfilt G Θ S k
  have hG : IsRegularSurvival G := isRegularSurvival_exp_neg_mul (by norm_num)
  refine ⟨isRegularSurvival_at1pConstVolSurvival (B := 0) (σ₀ := 3 / 20) (S₀ := 1) (K₀ := 2 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    isClock_at1pConstVolImpliedClock hG (B := 0) (σ₀ := 3 / 20) (S₀ := 1) (K₀ := 2 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fun t ht ↦ barrierSurvival_clockTimeChange_at1pConstVol_eq hfilt continuous_gluedWienerProcess
      hG (S₀ := 1) (K₀ := 2 / 5) (B := 0) (σ₀ := 3 / 20) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun _ _ ↦ intervalIntegrable_const) (fun _ _ ↦ intervalIntegrable_const) ht⟩

end Witness

end Papers.arxiv_2609_12666
