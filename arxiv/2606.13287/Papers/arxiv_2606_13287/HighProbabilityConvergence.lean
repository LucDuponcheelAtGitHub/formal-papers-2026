module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Erickson, Mikael Johansson,
   "Clipping Makes Distributed and Federated Asynchronous SGD Robust to Stragglers",
   arXiv:2606.13287 (v1), https://arxiv.org/abs/2606.13287. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13287.ClippedASGDModel
public import Papers.arxiv_2606_13287.HighProbabilityMartingale

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# High-Probability Convergence of Clipped Asynchronous SGD

This module formalizes the end-to-end delay-independent high-probability convergence guarantees
and wall-clock complexity bounds for Clipped Asynchronous Stochastic Gradient Descent (Clipped
ASGD) under heavy-tailed sub-Weibull gradient noise from Samuel Erickson and Mikael Johansson,
*Clipping Makes Distributed and Federated Asynchronous SGD Robust to Stragglers*
(`arXiv:2606.13287v1`).

## Main declarations

* `Papers.arxiv_2606_13287.ClippedASGDRun.lemma_b5_high_prob_descent`,
  `Papers.arxiv_2606_13287.ClippedASGDRun.freedman_maskedMartingaleDiff_sum_bound`,
  `Papers.arxiv_2606_13287.ClippedASGDRun.case_one_high_prob_descent_sum`,
  `Papers.arxiv_2606_13287.ClippedASGDRun.case_two_high_prob_descent_sum`,
  `Papers.arxiv_2606_13287.ClippedASGDRun.combined_high_prob_telescoping_bound`,
  `Papers.arxiv_2606_13287.ClippedASGDRun.average_grad_norm_high_prob_le`,
  `Papers.arxiv_2606_13287.ClippedASGDRun.high_prob_convergence_of_rate_le`:
  high-probability descent, Freedman concentration, and stationarity bridges on `ClippedASGDRun`.
* `Papers.arxiv_2606_13287.highProbClipLog`, `Papers.arxiv_2606_13287.highProbLogFactor`,
  `Papers.arxiv_2606_13287.highProbClipRadius`, `Papers.arxiv_2606_13287.highProbStepSize`,
  `Papers.arxiv_2606_13287.highProbHorizon`, `Papers.arxiv_2606_13287.highProbEffectiveLog`:
  closed-form polylogarithmic fixed-point parameter schedule `(M, c, η, T)` and effective log
  factor.
* `Papers.arxiv_2606_13287.highProbEffectiveLog_le_log`,
  `Papers.arxiv_2606_13287.highProbHorizon_le_tildeO`:
  explicit logarithmic upper bound on `highProbEffectiveLog` and explicit $\widetilde{O}$ upper
  bound on `highProbHorizon`.
* `Papers.arxiv_2606_13287.high_prob_convergence_clipped_asgd`,
  `Papers.arxiv_2606_13287.high_prob_convergence_heterogeneous`,
  `Papers.arxiv_2606_13287.high_prob_convergence_homogeneous`,
  `Papers.arxiv_2606_13287.high_prob_wall_clock_convergence_homogeneous`,
  `Papers.arxiv_2606_13287.exists_optimal_worker_pool_high_prob_wall_clock`:
  main delay-independent high-probability convergence theorems and wall-clock complexity bounds.

## Source correspondence

* Section 4 Freedman concentration (`main.tex:616-630`):
  `ClippedASGDRun.isMartingaleDifference_highProbMartingaleDiff`,
  `ClippedASGDRun.isMartingaleDifference_maskedMartingaleDiff`,
  `ClippedASGDRun.freedman_maskedMartingaleDiff_sum_bound`.
* Lemma B.5 (`main.tex:1352-1396`): `ClippedASGDRun.lemma_b5_high_prob_descent`.
* Theorem B.6 (`main.tex:1398-1548`): `ClippedASGDRun.case_one_high_prob_descent_sum`,
  `ClippedASGDRun.case_two_high_prob_descent_sum`,
  `ClippedASGDRun.combined_high_prob_telescoping_bound`,
  `ClippedASGDRun.average_grad_norm_high_prob_le`,
  `ClippedASGDRun.high_prob_convergence_of_rate_le`,
  `log_four_mul_highProbHorizon_div_le`, `highProbHorizon_le_tildeO`,
  `high_prob_convergence_clipped_asgd`, `high_prob_convergence_clipped_asgd_of_x_tilde`.
* Theorem 5.2 (`main.tex:724-735`): `high_prob_convergence_heterogeneous`,
  `high_prob_convergence_heterogeneous_of_x_tilde`.
* Theorem 4.3 (`main.tex:604-614`): `high_prob_convergence_homogeneous`,
  `high_prob_convergence_homogeneous_of_x_tilde`.
* Remark 4.1 (`main.tex:637-653`): `high_prob_wall_clock_convergence_homogeneous`,
  `exists_optimal_worker_pool_high_prob_wall_clock`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Real
open scoped InnerProductSpace RealInnerProductSpace Gradient ENNReal NNReal Nat Topology

namespace Papers.arxiv_2606_13287

/-! ### Section 1: `ClippedASGDBase` and `ClippedASGDRun` High-Probability Descent Bridges -/

private lemma measureReal_mono_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {s t : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ s → ω ∈ t) :
    μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae h)

/-- Monotonicity of `highProbRateRHS` in the initial suboptimality gap parameter $\Delta$. -/
theorem highProbRateRHS_mono_left {Δ₁ Δ₂ η c L : ℝ} {τ_C : ℕ} {B_clip δ : ℝ} {T : ℕ}
    (hΔ : Δ₁ ≤ Δ₂) (hη : 0 ≤ η) :
    highProbRateRHS Δ₁ η c L τ_C B_clip δ T ≤ highProbRateRHS Δ₂ η c L τ_C B_clip δ T := by
  rw [highProbRateRHS_def, highProbRateRHS_def]
  linarith [div_le_div_of_nonneg_right hΔ (mul_nonneg hη (Nat.cast_nonneg T))]

namespace ClippedASGDBase

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {n τ_C : ℕ} (run : ClippedASGDBase Ω E n τ_C)

/-- Pointwise agreement between the indicator of `run.smallGradSet t` and `smallGradIndicator`. -/
theorem smallGradSet_indicator_eq (t : ℕ) (ω : Ω) :
    (run.smallGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω =
      smallGradIndicator run.gradF run.x run.c t ω := by
  rw [run.smallGradSet_def, smallGradIndicator_def]

/-- Pointwise agreement between the indicator of `run.largeGradSet t` and `largeGradIndicator`. -/
theorem largeGradSet_indicator_eq (t : ℕ) (ω : Ω) :
    (run.largeGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω =
      largeGradIndicator run.gradF run.x run.c t ω := by
  rw [run.largeGradSet_def, largeGradIndicator_def]

/-- Any pathwise upper bound $\Delta$ on $f(\tilde{x}_0(\omega)) - f^\star$ is nonnegative. -/
theorem nonneg_of_init_x_tilde_gap_le {Δ : ℝ}
    (hΔ : ∀ ω, run.f (run.xTilde 0 ω) - run.fStar ≤ Δ) : 0 ≤ Δ := by
  have hne : Nonempty Ω := by
    by_contra! h
    have h1 : run.μ univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hne
  exact (sub_nonneg.mpr (run.smooth.f_star_le (run.xTilde 0 ω₀))).trans (hΔ ω₀)

/-- On any `ClippedASGDRun`, $Z_t$ forms a martingale difference sequence. -/
theorem isMartingaleDifference_highProbMartingaleDiff :
    IsMartingaleDifference
      (highProbMartingaleDiff run.gradF run.x run.xTilde run.g run.ℱ run.μ run.η)
      run.ℱ run.μ :=
  Papers.arxiv_2606_13287.isMartingaleDifference_highProbMartingaleDiff
    run.stronglyMeasurable_x_tilde run.stronglyMeasurable_g run.smooth.continuous_grad
    run.integrable_grad_x_tilde run.norm_g_le

/-- On any `ClippedASGDRun`, $\psi_t Z_t$ forms a martingale difference sequence. -/
theorem isMartingaleDifference_maskedMartingaleDiff :
    IsMartingaleDifference
      (maskedMartingaleDiff run.gradF run.x run.xTilde run.g run.ℱ run.μ run.η run.c)
      run.ℱ run.μ :=
  Papers.arxiv_2606_13287.isMartingaleDifference_maskedMartingaleDiff
    run.stronglyMeasurable_x run.stronglyMeasurable_x_tilde run.stronglyMeasurable_g
    run.smooth.norm_grad_sub_le run.norm_x_tilde_sub_x_le run.norm_g_le

/-- Pathwise one-step virtual-iterate descent inequality on a `ClippedASGDRun`. -/
theorem lemma_b5_high_prob_descent (t : ℕ) (ω : Ω) :
    run.f (run.xTilde (t + 1) ω) - run.f (run.xTilde t ω) ≤
      -(run.η / 2) * ‖run.gradF (run.x t ω)‖ ^ 2 +
        (run.η / 2) * ‖run.μ[run.g t | run.ℱ t] ω - run.gradF (run.x t ω)‖ ^ 2 +
        (run.η ^ 3 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2) / 2 +
        (run.η ^ 2 * run.L / 2) * ‖run.g t ω‖ ^ 2 +
        highProbMartingaleDiff run.gradF run.x run.xTilde run.g run.ℱ run.μ run.η t ω :=
  run.smooth.lemma_b5_high_prob_descent run.η_nonneg run.x_tilde_succ
    run.norm_x_tilde_sub_x_le t ω

/-- Freedman martingale concentration bound for $\sum_{t=0}^{T-1} \psi_t Z_t$ on `run` holding
with probability at least $1 - \delta / 2$ whenever $\eta \le 1 / (4 \tau_C L)$ and $\delta > 0$. -/
theorem freedman_maskedMartingaleDiff_sum_bound {δ : ℝ} {T : ℕ}
    (hη_le : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L)) (hδ : 0 < δ) :
    1 - δ / 2 ≤ run.μ.real {ω | ∑ t ∈ Finset.range T,
        maskedMartingaleDiff run.gradF run.x run.xTilde run.g run.ℱ run.μ run.η run.c t ω ≤
      (1 / 4) * (∑ t ∈ Finset.range T,
        (run.η * smallGradIndicator run.gradF run.x run.c t ω * ‖run.gradF (run.x t ω)‖ ^ 2 +
          run.η ^ 3 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2)) +
        32 * run.η * run.c ^ 2 * Real.log (2 / δ)} :=
  Papers.arxiv_2606_13287.freedman_maskedMartingaleDiff_sum_bound
    run.stronglyMeasurable_x run.stronglyMeasurable_x_tilde run.stronglyMeasurable_g
    run.η_pos run.c_pos run.L_pos (ClippedASGDBase.τ_C_pos run) hδ hη_le
    run.smooth.norm_grad_sub_le run.norm_x_tilde_sub_x_le run.norm_g_le

/-- Almost-everywhere small-gradient clipping bias bound on `run`. -/
theorem smallGradIndicator_mul_norm_condExp_g_sub_grad_sq_le
    (hcζ : 2 * run.ζ < run.c) (t : ℕ) :
    ∀ᵐ ω ∂run.μ,
      smallGradIndicator run.gradF run.x run.c t ω *
        ‖run.μ[run.g t | run.ℱ t] ω - run.gradF (run.x t ω)‖ ^ 2 ≤
      highProbClipBiasBound run.σ run.θ run.ζ run.c := by
  filter_upwards [run.smallGrad_mul_norm_condExp_g_sub_grad_sq_le hcζ t] with ω hω
  rwa [← run.smallGradSet_indicator_eq t ω, highProbClipBiasBound_def]

/-- Small-gradient regime high-probability descent sum on a `ClippedASGDBase` with
$B_{\mathrm{clip}} = \mathrm{highProbClipBiasBound}(\sigma, \theta, \zeta, c)$. -/
theorem case_one_high_prob_descent_sum {δ : ℝ} {T : ℕ}
    (hcζ : 2 * run.ζ < run.c) (hη_le : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L)) (hδ : 0 < δ) :
    1 - δ / 2 ≤ run.μ.real {ω |
      (1 / 4) * (∑ t ∈ Finset.range T,
          smallGradIndicator run.gradF run.x run.c t ω * ‖run.gradF (run.x t ω)‖ ^ 2) ≤
        (∑ t ∈ Finset.range T,
          smallGradIndicator run.gradF run.x run.c t ω *
            ((run.f (run.xTilde t ω) - run.f (run.xTilde (t + 1) ω)) / run.η)) +
        (T : ℝ) * ((1 / 2) * highProbClipBiasBound run.σ run.θ run.ζ run.c +
          (3 / 4) * run.η ^ 2 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2 +
          (1 / 2) * run.η * run.c ^ 2 * run.L) +
        32 * run.c ^ 2 * Real.log (2 / δ)} :=
  Papers.arxiv_2606_13287.case_one_high_prob_descent_sum
    run.smooth.hasGradientAt run.smooth.norm_grad_sub_le
    run.stronglyMeasurable_x run.stronglyMeasurable_x_tilde run.stronglyMeasurable_g
    run.η_pos run.c_pos run.L_pos (ClippedASGDBase.τ_C_pos run) hδ hη_le
    run.x_tilde_succ run.norm_x_tilde_sub_x_le run.norm_g_le
    (fun t _ ↦ run.smallGradIndicator_mul_norm_condExp_g_sub_grad_sq_le hcζ t)

/-- Large-gradient regime high-probability descent sum on a `ClippedASGDBase`. -/
theorem case_two_high_prob_descent_sum {δ : ℝ} {T : ℕ}
    (hT : 0 < T) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hB_le : 4 * Real.sqrt (highProbNoiseBound run.σ run.θ run.ζ T δ) ≤ run.c) :
    1 - δ / 2 ≤ run.μ.real {ω |
      (1 / 8) * (∑ t ∈ Finset.range T,
          largeGradIndicator run.gradF run.x run.c t ω * (run.c * ‖run.gradF (run.x t ω)‖)) ≤
        ∑ t ∈ Finset.range T,
          largeGradIndicator run.gradF run.x run.c t ω *
            ((run.f (run.xTilde t ω) - run.f (run.xTilde (t + 1) ω)) / run.η +
              (run.η ^ 2 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2) / 2 +
              (run.η * run.c ^ 2 * run.L) / 2)} :=
  Papers.arxiv_2606_13287.case_two_high_prob_descent_sum
    (localGrad := fun t ω ↦ run.gradFi (run.worker t ω) (run.x t ω))
    run.smooth.hasGradientAt run.smooth.norm_grad_sub_le
    run.η_pos run.c_pos run.L_nonneg hT hδ0 hδ2 hB_le
    run.x_tilde_succ run.g_eq_clip run.norm_x_tilde_sub_x_le
    (fun t _ ↦ run.isSubWeibull_noise t)
    (fun t _ ω ↦ run.het.norm_grad_fi_sub_sq_le (run.worker t ω) (run.x t ω))

/-- Combined high-probability mixed quadratic-linear telescoping bound on a `ClippedASGDBase`
under a pathwise initial virtual suboptimality bound $f(\tilde{x}_0(\omega)) - f^\star \le \Delta$.
-/
theorem combined_high_prob_telescoping_bound_of_x_tilde {Δ δ : ℝ} {T : ℕ}
    (hT : 0 < T) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hcζ : 2 * run.ζ < run.c) (hη_le : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L))
    (hB_le : 4 * Real.sqrt (highProbNoiseBound run.σ run.θ run.ζ T δ) ≤ run.c)
    (hΔ : ∀ ω, run.f (run.xTilde 0 ω) - run.fStar ≤ Δ) :
    1 - δ ≤ run.μ.real {ω |
      (1 / (8 * (T : ℝ))) *
        (∑ t ∈ Finset.range T,
          (smallGradIndicator run.gradF run.x run.c t ω * ‖run.gradF (run.x t ω)‖ ^ 2 +
            largeGradIndicator run.gradF run.x run.c t ω *
              (run.c * ‖run.gradF (run.x t ω)‖))) ≤
      highProbRateRHS Δ run.η run.c run.L τ_C
        (highProbClipBiasBound run.σ run.θ run.ζ run.c) δ T} := by
  let localGrad : ℕ → Ω → E := fun t ω ↦ run.gradFi (run.worker t ω) (run.x t ω)
  let E_freedman : Set Ω := {ω | ∑ t ∈ Finset.range T,
      maskedMartingaleDiff run.gradF run.x run.xTilde run.g run.ℱ run.μ run.η run.c t ω ≤
    (1 / 4) * (∑ t ∈ Finset.range T,
      (run.η * smallGradIndicator run.gradF run.x run.c t ω * ‖run.gradF (run.x t ω)‖ ^ 2 +
        run.η ^ 3 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2)) +
      32 * run.η * run.c ^ 2 * Real.log (2 / δ)}
  let q : ℝ := run.σ * (Real.log (4 * (T : ℝ) / δ)) ^ run.θ
  let E_subW : Set Ω := {ω | ∀ t < T, |‖run.rawGrad t ω - localGrad t ω‖| ≤ q}
  have hZ_md := run.isMartingaleDifference_maskedMartingaleDiff
  have hE1_meas : NullMeasurableSet E_freedman run.μ := by
    have hLHS : Measurable (fun ω ↦ ∑ t ∈ Finset.range T,
        maskedMartingaleDiff run.gradF run.x run.xTilde run.g run.ℱ run.μ run.η run.c t ω) :=
      Finset.measurable_sum (Finset.range T) fun t _ ↦
        ((hZ_md.stronglyMeasurable_succ t).mono (run.ℱ.le (t + 1))).measurable
    have hRHS : Measurable (fun ω ↦ (1 / 4) * (∑ t ∈ Finset.range T,
        (run.η * smallGradIndicator run.gradF run.x run.c t ω * ‖run.gradF (run.x t ω)‖ ^ 2 +
          run.η ^ 3 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2)) +
        32 * run.η * run.c ^ 2 * Real.log (2 / δ)) := by
      refine ((Finset.measurable_sum (Finset.range T) fun t _ ↦ ?_).const_mul (1 / 4)).add
        measurable_const
      have hψ := ((Papers.arxiv_2606_13287.stronglyMeasurable_smallGradIndicator
        run.smooth.continuous_grad run.c (run.stronglyMeasurable_x t)).mono (run.ℱ.le t)).measurable
      have hgn := (((run.stronglyMeasurable_grad_x t).mono (run.ℱ.le t)).norm.pow 2).measurable
      exact ((hψ.const_mul run.η).mul hgn).add measurable_const
    exact (measurableSet_le hLHS hRHS).nullMeasurableSet
  have hE2_meas : NullMeasurableSet E_subW run.μ := by
    have heq : E_subW =
        ⋂ t ∈ (Finset.range T : Set ℕ), {ω | |‖run.rawGrad t ω - localGrad t ω‖| ≤ q} := by
      ext ω; simp only [E_subW, mem_ofPred_eq, mem_iInter, Finset.mem_coe, Finset.mem_range]
    rw [heq]
    exact NullMeasurableSet.biInter (Finset.countable_toSet (Finset.range T)) fun t _ ↦
      (run.isSubWeibull_noise t).aemeasurable_abs.nullMeasurable measurableSet_Iic
  have hinter := measureReal_inter_ge_one_sub hE1_meas hE2_meas
    (run.freedman_maskedMartingaleDiff_sum_bound hη_le hδ0)
    (IsSubWeibull.measureReal_forall_lt_abs_le_ge_one_sub_half
      (X := fun t ω ↦ ‖run.rawGrad t ω - localGrad t ω‖) hT hδ0 hδ2
      (fun t _ ↦ run.isSubWeibull_noise t))
  have hbias_all : ∀ᵐ ω ∂run.μ, ∀ t ∈ Finset.range T,
      smallGradIndicator run.gradF run.x run.c t ω *
        ‖run.μ[run.g t | run.ℱ t] ω - run.gradF (run.x t ω)‖ ^ 2 ≤
      highProbClipBiasBound run.σ run.θ run.ζ run.c :=
    (ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr fun t _ ↦
      run.smallGradIndicator_mul_norm_condExp_g_sub_grad_sq_le hcζ t
  have hB_nn := highProbNoiseBound_nonneg (σ := run.σ) (θ := run.θ) (ζ := run.ζ)
    hT hδ0 (hδ2.trans (by norm_num))
  have hlog_nn : 0 ≤ Real.log (4 * (T : ℝ) / δ) := Real.log_nonneg ((one_le_div hδ0).mpr
    (by linarith [show (1 : ℝ) ≤ (T : ℝ) from Nat.one_le_cast.mpr hT]))
  refine hinter.trans (measureReal_mono_ae ?_)
  filter_upwards [hbias_all] with ω hbias ⟨hω1, hω2⟩
  have hcase1 := case_one_descent_sum_kept_indicator_of_freedman_bound
    run.smooth.hasGradientAt run.smooth.norm_grad_sub_le run.η_pos run.L_nonneg
    run.x_tilde_succ run.norm_x_tilde_sub_x_le run.norm_g_le hbias hω1
  have hnoise : ∀ t < T, ‖run.rawGrad t ω - run.gradF (run.x t ω)‖ ^ 2 ≤
      2 * highProbNoiseBound run.σ run.θ run.ζ T δ := fun t ht ↦ by
    have hnorm_le : ‖run.rawGrad t ω - localGrad t ω‖ ≤ q := by simpa only [abs_norm] using hω2 t ht
    have hsq1 : ‖run.rawGrad t ω - localGrad t ω‖ ^ 2 ≤
        run.σ ^ 2 * (Real.log (4 * (T : ℝ) / δ)) ^ (2 * run.θ) := by
      calc ‖run.rawGrad t ω - localGrad t ω‖ ^ 2
          ≤ q ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ = run.σ ^ 2 * (Real.log (4 * (T : ℝ) / δ)) ^ (2 * run.θ) := by
            dsimp [q]; rw [mul_pow, ← Real.rpow_two ((Real.log (4 * (T : ℝ) / δ)) ^ run.θ),
              ← Real.rpow_mul hlog_nn, mul_comm run.θ 2]
    have hpara := run.norm_rawGrad_sub_grad_sq_le t ω
    rw [highProbNoiseBound_def]; dsimp [localGrad] at hsq1; linarith
  have hcase2 := case_two_pathwise_descent_sum
    run.smooth.hasGradientAt run.smooth.norm_grad_sub_le run.η_pos run.c_pos run.L_nonneg
    hB_nn hB_le run.x_tilde_succ run.g_eq_clip run.norm_x_tilde_sub_x_le hnoise
  have htel := combined_pathwise_telescoping_bound run.η_pos hT
    (run.smooth.f_star_le (run.xTilde T ω)) hcase1 hcase2
  exact htel.trans (highProbRateRHS_mono_left (hΔ ω) run.η_nonneg)

/-- Finite-horizon high-probability average-gradient bound on a `ClippedASGDBase`
under $f(\tilde{x}_0(\omega)) - f^\star \le \Delta$. -/
theorem average_grad_norm_high_prob_le_of_x_tilde {Δ δ : ℝ} {T : ℕ}
    (hT : 0 < T) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hcζ : 2 * run.ζ < run.c) (hη_le : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L))
    (hB_le : 4 * Real.sqrt (highProbNoiseBound run.σ run.θ run.ζ T δ) ≤ run.c)
    (hΔ : ∀ ω, run.f (run.xTilde 0 ω) - run.fStar ≤ Δ) :
    1 - δ ≤ run.μ.real {ω |
      (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖run.gradF (run.x t ω)‖) ≤
        Real.sqrt (8 * highProbRateRHS Δ run.η run.c run.L τ_C
          (highProbClipBiasBound run.σ run.θ run.ζ run.c) δ T) +
        (8 * highProbRateRHS Δ run.η run.c run.L τ_C
          (highProbClipBiasBound run.σ run.θ run.ζ run.c) δ T) / run.c} :=
  (run.combined_high_prob_telescoping_bound_of_x_tilde hT hδ0 hδ2 hcζ hη_le hB_le hΔ).trans
    (measureReal_mono fun _ hω ↦ avg_grad_norm_le_sqrt_add_div_of_mixed_bound run.c_pos hT hω)

/-- High-probability $\epsilon$-stationarity from $R \le \epsilon^2 / 32$ and $\epsilon \le c$
on a `ClippedASGDBase` with $f(\tilde{x}_0(\omega)) - f^\star \le \Delta$. -/
theorem high_prob_convergence_of_rate_le_of_x_tilde {Δ ε δ : ℝ} {T : ℕ}
    (hT : 0 < T) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hcε : ε ≤ run.c) (hcζ : 2 * run.ζ < run.c)
    (hB_le : 4 * Real.sqrt (highProbNoiseBound run.σ run.θ run.ζ T δ) ≤ run.c)
    (hη_le : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L))
    (hΔ : ∀ ω, run.f (run.xTilde 0 ω) - run.fStar ≤ Δ)
    (hR : highProbRateRHS Δ run.η run.c run.L τ_C
      (highProbClipBiasBound run.σ run.θ run.ζ run.c) δ T ≤ ε ^ 2 / 32) :
    1 - δ ≤ run.μ.real {ω |
      (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖run.gradF (run.x t ω)‖) ≤ ε} := by
  let R := highProbRateRHS Δ run.η run.c run.L τ_C
    (highProbClipBiasBound run.σ run.θ run.ζ run.c) δ T
  have h8R : 8 * R ≤ (ε / 2) ^ 2 := by dsimp [R]; linarith
  have hsqrt : Real.sqrt (8 * R) ≤ ε / 2 := (Real.sqrt_le_left (by positivity)).mpr h8R
  have hdiv : (8 * R) / run.c ≤ ε / 2 := by
    rw [div_le_iff₀ run.c_pos]; linarith [mul_le_mul_of_nonneg_left hcε hε.le, mul_pos hε run.c_pos]
  refine (run.average_grad_norm_high_prob_le_of_x_tilde hT hδ0 hδ2 hcζ hη_le hB_le hΔ).trans
    (measureReal_mono fun ω hω ↦ ?_)
  change (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖run.gradF (run.x t ω)‖) ≤
    Real.sqrt (8 * R) + (8 * R) / run.c at hω
  exact hω.trans (by linarith)

end ClippedASGDBase

namespace ClippedASGDRun

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {n τ_C : ℕ} (run : ClippedASGDRun Ω E n τ_C)

private theorem init_x_tilde_gap_le {Δ : ℝ} (hΔ : ∀ ω, run.f (run.x 0 ω) - run.fStar ≤ Δ) :
    ∀ ω, run.f (run.xTilde 0 ω) - run.fStar ≤ Δ := fun ω ↦ by rw [run.x_tilde_zero ω]; exact hΔ ω
/-- Any pathwise upper bound $\Delta$ on $f(x_0(\omega)) - f^\star$ is nonnegative. -/
theorem nonneg_of_init_gap_le {Δ : ℝ} (hΔ : ∀ ω, run.f (run.x 0 ω) - run.fStar ≤ Δ) :
    0 ≤ Δ := run.toClippedASGDBase.nonneg_of_init_x_tilde_gap_le (run.init_x_tilde_gap_le hΔ)
/-- On any `ClippedASGDRun`, $Z_t$ forms a martingale difference sequence. -/
theorem isMartingaleDifference_highProbMartingaleDiff : IsMartingaleDifference
    (highProbMartingaleDiff run.gradF run.x run.xTilde run.g run.ℱ run.μ run.η) run.ℱ run.μ :=
  run.toClippedASGDBase.isMartingaleDifference_highProbMartingaleDiff
/-- On any `ClippedASGDRun`, $\psi_t Z_t$ forms a martingale difference sequence. -/
theorem isMartingaleDifference_maskedMartingaleDiff : IsMartingaleDifference
    (maskedMartingaleDiff run.gradF run.x run.xTilde run.g run.ℱ run.μ run.η run.c)
    run.ℱ run.μ := run.toClippedASGDBase.isMartingaleDifference_maskedMartingaleDiff
/-- Pathwise one-step virtual-iterate descent inequality on a `ClippedASGDRun`. -/
theorem lemma_b5_high_prob_descent (t : ℕ) (ω : Ω) :
    run.f (run.xTilde (t + 1) ω) - run.f (run.xTilde t ω) ≤
      -(run.η / 2) * ‖run.gradF (run.x t ω)‖ ^ 2 +
        (run.η / 2) * ‖run.μ[run.g t | run.ℱ t] ω - run.gradF (run.x t ω)‖ ^ 2 +
        (run.η ^ 3 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2) / 2 +
        (run.η ^ 2 * run.L / 2) * ‖run.g t ω‖ ^ 2 +
        highProbMartingaleDiff run.gradF run.x run.xTilde run.g run.ℱ run.μ run.η t ω :=
  run.toClippedASGDBase.lemma_b5_high_prob_descent t ω
/-- Freedman martingale concentration bound for $\sum_{t=0}^{T-1} \psi_t Z_t$ on `run`. -/
theorem freedman_maskedMartingaleDiff_sum_bound {δ : ℝ} {T : ℕ}
    (hη_le : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L)) (hδ : 0 < δ) :
    1 - δ / 2 ≤ run.μ.real {ω | ∑ t ∈ Finset.range T,
        maskedMartingaleDiff run.gradF run.x run.xTilde run.g run.ℱ run.μ run.η run.c t ω ≤
      (1 / 4) * (∑ t ∈ Finset.range T,
        (run.η * smallGradIndicator run.gradF run.x run.c t ω * ‖run.gradF (run.x t ω)‖ ^ 2 +
          run.η ^ 3 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2)) +
        32 * run.η * run.c ^ 2 * Real.log (2 / δ)} :=
  run.toClippedASGDBase.freedman_maskedMartingaleDiff_sum_bound hη_le hδ
/-- Almost-everywhere small-gradient clipping bias bound on `run`. -/
theorem smallGradIndicator_mul_norm_condExp_g_sub_grad_sq_le
    (hcζ : 2 * run.ζ < run.c) (t : ℕ) : ∀ᵐ ω ∂run.μ, smallGradIndicator run.gradF run.x
      run.c t ω * ‖run.μ[run.g t | run.ℱ t] ω - run.gradF (run.x t ω)‖ ^ 2 ≤
      highProbClipBiasBound run.σ run.θ run.ζ run.c :=
  run.toClippedASGDBase.smallGradIndicator_mul_norm_condExp_g_sub_grad_sq_le hcζ t
/-- Small-gradient regime high-probability descent sum on a `ClippedASGDRun`. -/
theorem case_one_high_prob_descent_sum {δ : ℝ} {T : ℕ}
    (hcζ : 2 * run.ζ < run.c) (hη_le : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L)) (hδ : 0 < δ) :
    1 - δ / 2 ≤ run.μ.real {ω |
      (1 / 4) * (∑ t ∈ Finset.range T,
          smallGradIndicator run.gradF run.x run.c t ω * ‖run.gradF (run.x t ω)‖ ^ 2) ≤
        (∑ t ∈ Finset.range T, smallGradIndicator run.gradF run.x run.c t ω *
          ((run.f (run.xTilde t ω) - run.f (run.xTilde (t + 1) ω)) / run.η)) +
        (T : ℝ) * ((1 / 2) * highProbClipBiasBound run.σ run.θ run.ζ run.c +
          (3 / 4) * run.η ^ 2 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2 +
          (1 / 2) * run.η * run.c ^ 2 * run.L) +
        32 * run.c ^ 2 * Real.log (2 / δ)} :=
  run.toClippedASGDBase.case_one_high_prob_descent_sum hcζ hη_le hδ
/-- Large-gradient regime high-probability descent sum on a `ClippedASGDRun`. -/
theorem case_two_high_prob_descent_sum {δ : ℝ} {T : ℕ}
    (hT : 0 < T) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hB_le : 4 * Real.sqrt (highProbNoiseBound run.σ run.θ run.ζ T δ) ≤ run.c) :
    1 - δ / 2 ≤ run.μ.real {ω |
      (1 / 8) * (∑ t ∈ Finset.range T,
          largeGradIndicator run.gradF run.x run.c t ω * (run.c * ‖run.gradF (run.x t ω)‖)) ≤
        ∑ t ∈ Finset.range T, largeGradIndicator run.gradF run.x run.c t ω *
          ((run.f (run.xTilde t ω) - run.f (run.xTilde (t + 1) ω)) / run.η +
            (run.η ^ 2 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2) / 2 +
            (run.η * run.c ^ 2 * run.L) / 2)} :=
  run.toClippedASGDBase.case_two_high_prob_descent_sum hT hδ0 hδ2 hB_le
/-- Combined high-probability mixed quadratic-linear telescoping bound on a `ClippedASGDRun`. -/
theorem combined_high_prob_telescoping_bound {Δ δ : ℝ} {T : ℕ}
    (hT : 0 < T) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hcζ : 2 * run.ζ < run.c) (hη_le : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L))
    (hB_le : 4 * Real.sqrt (highProbNoiseBound run.σ run.θ run.ζ T δ) ≤ run.c)
    (hΔ : ∀ ω, run.f (run.x 0 ω) - run.fStar ≤ Δ) :
    1 - δ ≤ run.μ.real {ω |
      (1 / (8 * (T : ℝ))) * (∑ t ∈ Finset.range T,
          (smallGradIndicator run.gradF run.x run.c t ω * ‖run.gradF (run.x t ω)‖ ^ 2 +
            largeGradIndicator run.gradF run.x run.c t ω * (run.c * ‖run.gradF (run.x t ω)‖))) ≤
      highProbRateRHS Δ run.η run.c run.L τ_C
        (highProbClipBiasBound run.σ run.θ run.ζ run.c) δ T} :=
  run.toClippedASGDBase.combined_high_prob_telescoping_bound_of_x_tilde hT hδ0 hδ2 hcζ hη_le hB_le
    (run.init_x_tilde_gap_le hΔ)
/-- Deterministic-initialization specialization of `combined_high_prob_telescoping_bound`. -/
theorem combined_high_prob_telescoping_bound_of_init {δ : ℝ} {T : ℕ} {x₀ : E}
    (hT : 0 < T) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hcζ : 2 * run.ζ < run.c) (hη_le : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L))
    (hB_le : 4 * Real.sqrt (highProbNoiseBound run.σ run.θ run.ζ T δ) ≤ run.c)
    (hx₀ : ∀ ω, run.x 0 ω = x₀) :
    1 - δ ≤ run.μ.real {ω |
      (1 / (8 * (T : ℝ))) * (∑ t ∈ Finset.range T,
          (smallGradIndicator run.gradF run.x run.c t ω * ‖run.gradF (run.x t ω)‖ ^ 2 +
            largeGradIndicator run.gradF run.x run.c t ω * (run.c * ‖run.gradF (run.x t ω)‖))) ≤
      highProbRateRHS (initialGap run.f run.fStar x₀) run.η run.c run.L τ_C
        (highProbClipBiasBound run.σ run.θ run.ζ run.c) δ T} :=
  run.combined_high_prob_telescoping_bound hT hδ0 hδ2 hcζ hη_le hB_le fun ω ↦ by
    rw [hx₀ ω, initialGap_def]
/-- Finite-horizon high-probability average-gradient bound on a `ClippedASGDRun`. -/
theorem average_grad_norm_high_prob_le {Δ δ : ℝ} {T : ℕ}
    (hT : 0 < T) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hcζ : 2 * run.ζ < run.c) (hη_le : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L))
    (hB_le : 4 * Real.sqrt (highProbNoiseBound run.σ run.θ run.ζ T δ) ≤ run.c)
    (hΔ : ∀ ω, run.f (run.x 0 ω) - run.fStar ≤ Δ) :
    1 - δ ≤ run.μ.real {ω |
      (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖run.gradF (run.x t ω)‖) ≤
        Real.sqrt (8 * highProbRateRHS Δ run.η run.c run.L τ_C
          (highProbClipBiasBound run.σ run.θ run.ζ run.c) δ T) +
        (8 * highProbRateRHS Δ run.η run.c run.L τ_C
          (highProbClipBiasBound run.σ run.θ run.ζ run.c) δ T) / run.c} :=
  run.toClippedASGDBase.average_grad_norm_high_prob_le_of_x_tilde hT hδ0 hδ2 hcζ hη_le hB_le
    (run.init_x_tilde_gap_le hΔ)
/-- Deterministic-initialization specialization of `average_grad_norm_high_prob_le`. -/
theorem average_grad_norm_high_prob_le_of_init {δ : ℝ} {T : ℕ} {x₀ : E}
    (hT : 0 < T) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hcζ : 2 * run.ζ < run.c) (hη_le : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L))
    (hB_le : 4 * Real.sqrt (highProbNoiseBound run.σ run.θ run.ζ T δ) ≤ run.c)
    (hx₀ : ∀ ω, run.x 0 ω = x₀) :
    1 - δ ≤ run.μ.real {ω |
      (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖run.gradF (run.x t ω)‖) ≤
        Real.sqrt (8 * highProbRateRHS (initialGap run.f run.fStar x₀) run.η run.c run.L τ_C
          (highProbClipBiasBound run.σ run.θ run.ζ run.c) δ T) +
        (8 * highProbRateRHS (initialGap run.f run.fStar x₀) run.η run.c run.L τ_C
          (highProbClipBiasBound run.σ run.θ run.ζ run.c) δ T) / run.c} :=
  run.average_grad_norm_high_prob_le hT hδ0 hδ2 hcζ hη_le hB_le fun ω ↦ by
    rw [hx₀ ω, initialGap_def]

/-- High-probability $\epsilon$-stationarity from $R \le \epsilon^2 / 32$ and $\epsilon \le c$. -/
theorem high_prob_convergence_of_rate_le {Δ ε δ : ℝ} {T : ℕ}
    (hT : 0 < T) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hcε : ε ≤ run.c) (hcζ : 2 * run.ζ < run.c)
    (hB_le : 4 * Real.sqrt (highProbNoiseBound run.σ run.θ run.ζ T δ) ≤ run.c)
    (hη_le : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L))
    (hΔ : ∀ ω, run.f (run.x 0 ω) - run.fStar ≤ Δ)
    (hR : highProbRateRHS Δ run.η run.c run.L τ_C
      (highProbClipBiasBound run.σ run.θ run.ζ run.c) δ T ≤ ε ^ 2 / 32) :
    1 - δ ≤ run.μ.real {ω |
      (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖run.gradF (run.x t ω)‖) ≤ ε} :=
  run.toClippedASGDBase.high_prob_convergence_of_rate_le_of_x_tilde hT hε hδ0 hδ2 hcε hcζ hB_le
    hη_le (run.init_x_tilde_gap_le hΔ) hR

end ClippedASGDRun

/-! ### Section 2: Closed-Form Polylogarithmic Fixed-Point Parameter Schedule -/

/-- Variance proxy $V_1(\theta, \sigma, \zeta) = 4\sigma^2 \Gamma(2\theta + 1) + 2\zeta^2$. -/
def highProbVarianceProxy (θ σ ζ : ℝ) : ℝ := 4 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 2 * ζ ^ 2
theorem highProbVarianceProxy_def :
    highProbVarianceProxy = fun θ σ ζ ↦ 4 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 2 * ζ ^ 2 := by rfl
theorem highProbVarianceProxy_apply (θ σ ζ : ℝ) :
    highProbVarianceProxy θ σ ζ = 4 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 2 * ζ ^ 2 := by rfl
theorem highProbVarianceProxy_pos {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (ζ : ℝ) :
    0 < highProbVarianceProxy θ σ ζ := by
  rw [highProbVarianceProxy_apply]
  have hgam : 0 < Real.Gamma (2 * θ + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h1 : 0 < 4 * σ ^ 2 * Real.Gamma (2 * θ + 1) := by positivity
  linarith [sq_nonneg ζ]

/-- Logarithmic factor $L_{\mathrm{clip}} = \max\{1, \log(160 V_1 / \epsilon^2)\}$. -/
def highProbClipLog (θ σ ζ ε : ℝ) : ℝ :=
  max 1 (Real.log (160 * highProbVarianceProxy θ σ ζ / ε ^ 2))
theorem highProbClipLog_def :
    highProbClipLog =
      fun θ σ ζ ε ↦ max 1 (Real.log (160 * highProbVarianceProxy θ σ ζ / ε ^ 2)) := by rfl
theorem highProbClipLog_apply (θ σ ζ ε : ℝ) :
    highProbClipLog θ σ ζ ε =
      max 1 (Real.log (160 * highProbVarianceProxy θ σ ζ / ε ^ 2)) := by rfl
theorem one_le_highProbClipLog (θ σ ζ ε : ℝ) : 1 ≤ highProbClipLog θ σ ζ ε := by
  rw [highProbClipLog_apply]; exact le_max_left 1 _
theorem highProbClipLog_pos (θ σ ζ ε : ℝ) : 0 < highProbClipLog θ σ ζ ε :=
  zero_lt_one.trans_le (one_le_highProbClipLog θ σ ζ ε)

/-- Candidate clipping radius parameterized by a log-quantile bound $M \ge 1$. -/
def highProbClipRadiusOf (θ σ ζ ε M : ℝ) : ℝ :=
  max ε (max (2 * ζ + 4 * σ * (highProbClipLog θ σ ζ ε) ^ θ)
    (4 * Real.sqrt (σ ^ 2 * M ^ (2 * θ) + ζ ^ 2)))
theorem highProbClipRadiusOf_def :
    highProbClipRadiusOf = fun θ σ ζ ε M ↦
      max ε (max (2 * ζ + 4 * σ * (highProbClipLog θ σ ζ ε) ^ θ)
        (4 * Real.sqrt (σ ^ 2 * M ^ (2 * θ) + ζ ^ 2))) := by rfl
theorem highProbClipRadiusOf_apply (θ σ ζ ε M : ℝ) :
    highProbClipRadiusOf θ σ ζ ε M =
      max ε (max (2 * ζ + 4 * σ * (highProbClipLog θ σ ζ ε) ^ θ)
        (4 * Real.sqrt (σ ^ 2 * M ^ (2 * θ) + ζ ^ 2))) := by rfl

/-- Step-size schedule $\eta(L, c, \epsilon, \tau_C)$ for high-probability Clipped ASGD. -/
def highProbStepSize (L c ε : ℝ) (τ_C : ℕ) : ℝ :=
  min (1 / (4 * (τ_C : ℝ) * L))
    (min (ε / (11 * c * (τ_C : ℝ) * L)) (ε ^ 2 / (80 * c ^ 2 * L)))
theorem highProbStepSize_def :
    highProbStepSize = fun L c ε (τ_C : ℕ) ↦
      min (1 / (4 * (τ_C : ℝ) * L))
        (min (ε / (11 * c * (τ_C : ℝ) * L)) (ε ^ 2 / (80 * c ^ 2 * L))) := by rfl
theorem highProbStepSize_apply (L c ε : ℝ) (τ_C : ℕ) :
    highProbStepSize L c ε τ_C =
      min (1 / (4 * (τ_C : ℝ) * L))
        (min (ε / (11 * c * (τ_C : ℝ) * L)) (ε ^ 2 / (80 * c ^ 2 * L))) := by rfl
theorem highProbStepSize_pos {L c ε : ℝ} {τ_C : ℕ}
    (hL : 0 < L) (hc : 0 < c) (hε : 0 < ε) (hτ : 1 ≤ τ_C) :
    0 < highProbStepSize L c ε τ_C := by
  have : (0 : ℝ) < (τ_C : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hτ)
  rw [highProbStepSize_apply]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

/-- Iteration horizon $T(\Delta, c, \eta, \epsilon, \delta)$ as a function of $(c, \eta)$. -/
def highProbHorizonOf (Δ c η ε δ : ℝ) : ℕ :=
  Nat.ceil (max (5120 * c ^ 2 * Real.log (2 / δ) / ε ^ 2) (160 * Δ / (η * ε ^ 2))) + 1
theorem highProbHorizonOf_def :
    highProbHorizonOf = fun Δ c η ε δ ↦
      Nat.ceil (max (5120 * c ^ 2 * Real.log (2 / δ) / ε ^ 2) (160 * Δ / (η * ε ^ 2))) + 1 := by rfl
theorem highProbHorizonOf_apply (Δ c η ε δ : ℝ) :
    highProbHorizonOf Δ c η ε δ =
      Nat.ceil (max (5120 * c ^ 2 * Real.log (2 / δ) / ε ^ 2) (160 * Δ / (η * ε ^ 2))) + 1 := by rfl

private def highProbRadiusScale (θ σ ζ ε : ℝ) : ℝ :=
  ε + 6 * ζ + 4 * σ * (highProbClipLog θ σ ζ ε) ^ θ + 4 * σ
private def highProbInvStepScale (θ σ ζ L ε : ℝ) (τ_C : ℕ) : ℝ :=
  let C₀ := highProbRadiusScale θ σ ζ ε
  4 * (τ_C : ℝ) * L + 11 * C₀ * (τ_C : ℝ) * L / ε + 80 * C₀ ^ 2 * L / ε ^ 2
private def highProbHorizonBase (θ σ ζ L Δ ε δ : ℝ) (τ_C : ℕ) : ℝ :=
  let C₀ := highProbRadiusScale θ σ ζ ε; let K_η := highProbInvStepScale θ σ ζ L ε τ_C
  (4 / δ) * ((5120 * C₀ ^ 2 * Real.log (2 / δ) + 160 * Δ * K_η) / ε ^ 2 + 2)

/-- Closed-form polylogarithmic fixed-point log factor $M$ solving $\log(4T/\delta) \le M$. -/
def highProbLogFactor (θ σ ζ L Δ ε δ : ℝ) (τ_C : ℕ) : ℝ :=
  let a := max 1 (2 * θ); let B₀ := highProbHorizonBase θ σ ζ L Δ ε δ τ_C
  max 1 (2 * Real.log B₀ + 2 * a * Real.log (2 * a))
theorem highProbLogFactor_def :
    highProbLogFactor = fun θ σ ζ L Δ ε δ (τ_C : ℕ) ↦
      let a := max 1 (2 * θ); let C₀ := ε + 6 * ζ + 4 * σ * (highProbClipLog θ σ ζ ε) ^ θ + 4 * σ
      let K_η := 4 * (τ_C : ℝ) * L + 11 * C₀ * (τ_C : ℝ) * L / ε + 80 * C₀ ^ 2 * L / ε ^ 2
      let B₀ := (4 / δ) * ((5120 * C₀ ^ 2 * Real.log (2 / δ) + 160 * Δ * K_η) / ε ^ 2 + 2)
      max 1 (2 * Real.log B₀ + 2 * a * Real.log (2 * a)) := by rfl
theorem highProbLogFactor_apply (θ σ ζ L Δ ε δ : ℝ) (τ_C : ℕ) :
    highProbLogFactor θ σ ζ L Δ ε δ τ_C =
      let a := max 1 (2 * θ); let C₀ := ε + 6 * ζ + 4 * σ * (highProbClipLog θ σ ζ ε) ^ θ + 4 * σ
      let K_η := 4 * (τ_C : ℝ) * L + 11 * C₀ * (τ_C : ℝ) * L / ε + 80 * C₀ ^ 2 * L / ε ^ 2
      let B₀ := (4 / δ) * ((5120 * C₀ ^ 2 * Real.log (2 / δ) + 160 * Δ * K_η) / ε ^ 2 + 2)
      max 1 (2 * Real.log B₀ + 2 * a * Real.log (2 * a)) := by rfl
theorem one_le_highProbLogFactor (θ σ ζ L Δ ε δ : ℝ) (τ_C : ℕ) :
    1 ≤ highProbLogFactor θ σ ζ L Δ ε δ τ_C := le_max_left 1 _

/-- Closed-form delay-independent clipping radius $c$ for high-probability Clipped ASGD. -/
def highProbClipRadius (θ σ ζ L Δ ε δ : ℝ) (τ_C : ℕ) : ℝ :=
  highProbClipRadiusOf θ σ ζ ε (highProbLogFactor θ σ ζ L Δ ε δ τ_C)
theorem highProbClipRadius_def :
    highProbClipRadius = fun θ σ ζ L Δ ε δ (τ_C : ℕ) ↦
      highProbClipRadiusOf θ σ ζ ε (highProbLogFactor θ σ ζ L Δ ε δ τ_C) := by rfl
theorem highProbClipRadius_apply (θ σ ζ L Δ ε δ : ℝ) (τ_C : ℕ) :
    highProbClipRadius θ σ ζ L Δ ε δ τ_C =
      highProbClipRadiusOf θ σ ζ ε (highProbLogFactor θ σ ζ L Δ ε δ τ_C) := by rfl

/-- Closed-form delay-independent iteration horizon $T$ for high-probability Clipped ASGD. -/
def highProbHorizon (θ σ ζ L Δ ε δ : ℝ) (τ_C : ℕ) : ℕ :=
  let c := highProbClipRadius θ σ ζ L Δ ε δ τ_C
  highProbHorizonOf Δ c (highProbStepSize L c ε τ_C) ε δ
theorem highProbHorizon_def :
    highProbHorizon = fun θ σ ζ L Δ ε δ (τ_C : ℕ) ↦
      highProbHorizonOf Δ (highProbClipRadius θ σ ζ L Δ ε δ τ_C)
        (highProbStepSize L (highProbClipRadius θ σ ζ L Δ ε δ τ_C) ε τ_C) ε δ := by rfl
theorem highProbHorizon_apply (θ σ ζ L Δ ε δ : ℝ) (τ_C : ℕ) :
    highProbHorizon θ σ ζ L Δ ε δ τ_C =
      highProbHorizonOf Δ (highProbClipRadius θ σ ζ L Δ ε δ τ_C)
        (highProbStepSize L (highProbClipRadius θ σ ζ L Δ ε δ τ_C) ε τ_C) ε δ := by rfl

/-- Effective logarithmic factor $L_{\mathrm{eff}} = \max\{M, L_{\mathrm{clip}}\}$. -/
def highProbEffectiveLog (θ σ ζ L Δ ε δ : ℝ) (τ_C : ℕ) : ℝ :=
  max (highProbLogFactor θ σ ζ L Δ ε δ τ_C) (highProbClipLog θ σ ζ ε)
theorem highProbEffectiveLog_def :
    highProbEffectiveLog = fun θ σ ζ L Δ ε δ (τ_C : ℕ) ↦
      max (highProbLogFactor θ σ ζ L Δ ε δ τ_C) (highProbClipLog θ σ ζ ε) := by rfl
theorem highProbEffectiveLog_apply (θ σ ζ L Δ ε δ : ℝ) (τ_C : ℕ) :
    highProbEffectiveLog θ σ ζ L Δ ε δ τ_C =
      max (highProbLogFactor θ σ ζ L Δ ε δ τ_C) (highProbClipLog θ σ ζ ε) := by rfl
theorem one_le_highProbEffectiveLog (θ σ ζ L Δ ε δ : ℝ) (τ_C : ℕ) :
    1 ≤ highProbEffectiveLog θ σ ζ L Δ ε δ τ_C :=
  (one_le_highProbLogFactor θ σ ζ L Δ ε δ τ_C).trans (le_max_left _ _)

private lemma sqrt_sigma_sq_rpow_add_zeta_sq_le (θ : ℝ) {σ ζ M : ℝ}
    (hσ : 0 ≤ σ) (hζ : 0 ≤ ζ) (hM : 0 ≤ M) :
    Real.sqrt (σ ^ 2 * M ^ (2 * θ) + ζ ^ 2) ≤ σ * M ^ θ + ζ := by
  have hMθ_nn : 0 ≤ M ^ θ := Real.rpow_nonneg hM θ
  have hrpow_sq : (M ^ θ) ^ 2 = M ^ (2 * θ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hM, mul_comm θ 2]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [← hrpow_sq]; linarith [mul_nonneg (mul_nonneg hσ hMθ_nn) hζ,
    show (σ * M ^ θ + ζ) ^ 2 = σ ^ 2 * (M ^ θ) ^ 2 + 2 * (σ * M ^ θ) * ζ + ζ ^ 2 by ring]

private lemma highProbClipRadiusOf_le_scale_mul_rpow {θ σ ζ ε M : ℝ}
    (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hε : 0 < ε) (hM : 1 ≤ M) :
    highProbClipRadiusOf θ σ ζ ε M ≤ highProbRadiusScale θ σ ζ ε * M ^ θ := by
  have h1Mθ : 1 ≤ M ^ θ := Real.one_le_rpow hM hθ.le
  have hMθ_nn : 0 ≤ M ^ θ := zero_le_one.trans h1Mθ
  have hL_nn : 0 ≤ (highProbClipLog θ σ ζ ε) ^ θ :=
    Real.rpow_nonneg (highProbClipLog_pos θ σ ζ ε).le θ
  have hsqrt := sqrt_sigma_sq_rpow_add_zeta_sq_le θ hσ.le hζ (zero_le_one.trans hM)
  rw [highProbClipRadiusOf_apply]; refine max_le ?_ (max_le ?_ ?_)
  · refine (le_mul_of_one_le_right hε.le h1Mθ).trans (mul_le_mul_of_nonneg_right ?_ hMθ_nn)
    dsimp [highProbRadiusScale]; linarith [mul_nonneg hσ.le hL_nn]
  · refine (le_mul_of_one_le_right (by positivity) h1Mθ).trans
      (mul_le_mul_of_nonneg_right ?_ hMθ_nn)
    dsimp [highProbRadiusScale]; linarith
  · have h1 : 4 * Real.sqrt (σ ^ 2 * M ^ (2 * θ) + ζ ^ 2) ≤ (4 * σ + 4 * ζ) * M ^ θ := by
      linarith [le_mul_of_one_le_right (by positivity : 0 ≤ 4 * ζ) h1Mθ,
        mul_le_mul_of_nonneg_left hsqrt (by positivity : (0 : ℝ) ≤ 4)]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hMθ_nn)
    dsimp [highProbRadiusScale]; linarith [mul_nonneg hσ.le hL_nn]

/-- Explicit upper bound on the inverse step size $1 / \eta(L, c, \epsilon, \tau_C)$. -/
theorem one_div_highProbStepSize_le {L c ε : ℝ} {τ_C : ℕ}
    (hL : 0 < L) (hc : 0 < c) (hε : 0 < ε) (hτ : 1 ≤ τ_C) :
    1 / highProbStepSize L c ε τ_C ≤
      4 * (τ_C : ℝ) * L + 11 * c * (τ_C : ℝ) * L / ε + 80 * c ^ 2 * L / ε ^ 2 := by
  have hτ_pos : (0 : ℝ) < (τ_C : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hτ)
  let p := 1 / (4 * (τ_C : ℝ) * L); let q := ε / (11 * c * (τ_C : ℝ) * L)
  let r := ε ^ 2 / (80 * c ^ 2 * L)
  have hp_inv : 1 / p = 4 * (τ_C : ℝ) * L := one_div_one_div _
  have hq_inv : 1 / q = 11 * c * (τ_C : ℝ) * L / ε := one_div_div _ _
  have hr_inv : 1 / r = 80 * c ^ 2 * L / ε ^ 2 := one_div_div _ _
  have hp_nn : 0 ≤ 1 / p := by dsimp [p]; positivity
  have hq_nn : 0 ≤ 1 / q := by dsimp [q]; positivity
  have hr_nn : 0 ≤ 1 / r := by dsimp [r]; positivity
  rw [highProbStepSize_apply]; change 1 / min p (min q r) ≤ _
  rcases min_choice p (min q r) with h1 | h1
  · rw [h1, ← hp_inv, ← hq_inv, ← hr_inv]; linarith
  · rw [h1]; rcases min_choice q r with h2 | h2 <;> rw [h2, ← hp_inv, ← hq_inv, ← hr_inv] <;>
      linarith

private lemma one_div_highProbStepSize_le_scale_mul_rpow {θ σ ζ L ε M : ℝ} {τ_C : ℕ}
    (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hL : 0 < L) (hε : 0 < ε) (hτ : 1 ≤ τ_C)
    (hM : 1 ≤ M) :
    1 / highProbStepSize L (highProbClipRadiusOf θ σ ζ ε M) ε τ_C ≤
      highProbInvStepScale θ σ ζ L ε τ_C * M ^ (2 * θ) := by
  let c := highProbClipRadiusOf θ σ ζ ε M; let C₀ := highProbRadiusScale θ σ ζ ε
  have hc_pos : 0 < c := hε.trans_le (le_max_left ε _)
  have hc_le : c ≤ C₀ * M ^ θ := highProbClipRadiusOf_le_scale_mul_rpow hθ hσ hζ hε hM
  have h1M2θ : 1 ≤ M ^ (2 * θ) := Real.one_le_rpow hM (by positivity)
  have hMθ_le_2θ : M ^ θ ≤ M ^ (2 * θ) := Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  have hrpow_sq : (M ^ θ) ^ 2 = M ^ (2 * θ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (zero_le_one.trans hM), mul_comm θ 2]
  have hτ_pos : (0 : ℝ) < (τ_C : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hτ)
  have hC₀_pos : 0 < C₀ := by
    have : 0 ≤ (highProbClipLog θ σ ζ ε) ^ θ :=
      Real.rpow_nonneg (highProbClipLog_pos θ σ ζ ε).le θ
    dsimp [C₀, highProbRadiusScale]; positivity
  have hinv := one_div_highProbStepSize_le hL hc_pos hε hτ
  have hterm1 : 4 * (τ_C : ℝ) * L ≤ (4 * (τ_C : ℝ) * L) * M ^ (2 * θ) :=
    le_mul_of_one_le_right (by positivity) h1M2θ
  have hterm2 : 11 * c * (τ_C : ℝ) * L / ε ≤ (11 * C₀ * (τ_C : ℝ) * L / ε) * M ^ (2 * θ) :=
    ((by gcongr : 11 * c * (τ_C : ℝ) * L / ε ≤ 11 * (C₀ * M ^ θ) * (τ_C : ℝ) * L / ε).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_left hMθ_le_2θ (by positivity))
  have hterm3 : 80 * c ^ 2 * L / ε ^ 2 ≤ (80 * C₀ ^ 2 * L / ε ^ 2) * M ^ (2 * θ) := by
    have hc2 := (pow_le_pow_left₀ hc_pos.le hc_le 2).trans_eq (by rw [mul_pow, hrpow_sq])
    exact (by gcongr : 80 * c ^ 2 * L / ε ^ 2 ≤
      80 * (C₀ ^ 2 * M ^ (2 * θ)) * L / ε ^ 2).trans_eq (by ring)
  change 1 / highProbStepSize L c ε τ_C ≤
    (4 * (τ_C : ℝ) * L + 11 * C₀ * (τ_C : ℝ) * L / ε + 80 * C₀ ^ 2 * L / ε ^ 2) * M ^ (2 * θ)
  linarith

/-- Explicit real upper bound on `(highProbHorizonOf Δ c η ε δ : ℝ)`. -/
theorem highProbHorizonOf_cast_le {Δ c η ε δ : ℝ}
    (hΔ : 0 ≤ Δ) (hη : 0 < η) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    (highProbHorizonOf Δ c η ε δ : ℝ) ≤
      2 + 5120 * c ^ 2 * Real.log (2 / δ) / ε ^ 2 + 160 * Δ / (η * ε ^ 2) := by
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ2)
  let A := 5120 * c ^ 2 * Real.log (2 / δ) / ε ^ 2; let B := 160 * Δ / (η * ε ^ 2)
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hceil := Nat.ceil_lt_add_one (le_max_of_le_left hA_nn : 0 ≤ max A B)
  have hmax_le : max A B ≤ A + B := max_le (by linarith) (by linarith)
  rw [highProbHorizonOf_apply]; change ((Nat.ceil (max A B) + 1 : ℕ) : ℝ) ≤ 2 + A + B
  push_cast; linarith

private lemma four_mul_highProbHorizonOf_div_le_base_mul_rpow {θ σ ζ L Δ ε δ M : ℝ} {τ_C : ℕ}
    (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hL : 0 < L) (hΔ : 0 ≤ Δ)
    (hτ : 1 ≤ τ_C) (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hM : 1 ≤ M) :
    let c := highProbClipRadiusOf θ σ ζ ε M; let η := highProbStepSize L c ε τ_C
    4 * (highProbHorizonOf Δ c η ε δ : ℝ) / δ ≤
      highProbHorizonBase θ σ ζ L Δ ε δ τ_C * M ^ (2 * θ) := by
  dsimp only; obtain ⟨hδ0, hδ1⟩ := hδ
  let c := highProbClipRadiusOf θ σ ζ ε M; let η := highProbStepSize L c ε τ_C
  let C₀ := highProbRadiusScale θ σ ζ ε; let K_η := highProbInvStepScale θ σ ζ L ε τ_C
  have hc_pos : 0 < c := hε.trans_le (le_max_left ε _)
  have hη_pos : 0 < η := highProbStepSize_pos hL hc_pos hε hτ
  have hc_le : c ≤ C₀ * M ^ θ := highProbClipRadiusOf_le_scale_mul_rpow hθ hσ hζ hε hM
  have hinv_η := one_div_highProbStepSize_le_scale_mul_rpow hθ hσ hζ hL hε hτ hM
  have h1M2θ : 1 ≤ M ^ (2 * θ) := Real.one_le_rpow hM (by positivity)
  have hrpow_sq : (M ^ θ) ^ 2 = M ^ (2 * θ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (zero_le_one.trans hM), mul_comm θ 2]
  have hc2 : c ^ 2 ≤ C₀ ^ 2 * M ^ (2 * θ) :=
    (pow_le_pow_left₀ hc_pos.le hc_le 2).trans_eq (by rw [mul_pow, hrpow_sq])
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hT_le := highProbHorizonOf_cast_le (c := c) hΔ hη_pos hε hδ0 (by linarith)
  have hpart1 : 5120 * c ^ 2 * Real.log (2 / δ) / ε ^ 2 ≤
      (5120 * C₀ ^ 2 * Real.log (2 / δ) / ε ^ 2) * M ^ (2 * θ) :=
    (by gcongr : 5120 * c ^ 2 * Real.log (2 / δ) / ε ^ 2 ≤
      5120 * (C₀ ^ 2 * M ^ (2 * θ)) * Real.log (2 / δ) / ε ^ 2).trans_eq (by ring)
  have hpart2 : 160 * Δ / (η * ε ^ 2) ≤ (160 * Δ * K_η / ε ^ 2) * M ^ (2 * θ) :=
    (show 160 * Δ / (η * ε ^ 2) = (160 * Δ / ε ^ 2) * (1 / η) by ring).trans_le
      ((mul_le_mul_of_nonneg_left hinv_η (by positivity)).trans_eq (by ring))
  have hpart0 : (2 : ℝ) ≤ 2 * M ^ (2 * θ) := le_mul_of_one_le_right zero_le_two h1M2θ
  have hT_bound : (highProbHorizonOf Δ c η ε δ : ℝ) ≤
      ((5120 * C₀ ^ 2 * Real.log (2 / δ) + 160 * Δ * K_η) / ε ^ 2 + 2) * M ^ (2 * θ) := by
    have hsum : (2 + 5120 * C₀ ^ 2 * Real.log (2 / δ) / ε ^ 2 + 160 * Δ * K_η / ε ^ 2) *
        M ^ (2 * θ) =
        ((5120 * C₀ ^ 2 * Real.log (2 / δ) + 160 * Δ * K_η) / ε ^ 2 + 2) * M ^ (2 * θ) := by ring
    linarith
  calc 4 * (highProbHorizonOf Δ c η ε δ : ℝ) / δ
      = (4 / δ) * (highProbHorizonOf Δ c η ε δ : ℝ) := by ring
    _ ≤ (4 / δ) * (((5120 * C₀ ^ 2 * Real.log (2 / δ) + 160 * Δ * K_η) / ε ^ 2 + 2) *
          M ^ (2 * θ)) := mul_le_mul_of_nonneg_left hT_bound (by positivity)
    _ = highProbHorizonBase θ σ ζ L Δ ε δ τ_C * M ^ (2 * θ) := by
        dsimp [highProbHorizonBase, C₀, K_η]; ring

/-- Key closed-form fixed-point inequality: $\log(4T/\delta) \le M$. -/
theorem log_four_mul_highProbHorizon_div_le {θ σ ζ L Δ ε δ : ℝ} {τ_C : ℕ}
    (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hL : 0 < L) (hΔ : 0 ≤ Δ)
    (hτ : 1 ≤ τ_C) (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log (4 * (highProbHorizon θ σ ζ L Δ ε δ τ_C : ℝ) / δ) ≤
      highProbLogFactor θ σ ζ L Δ ε δ τ_C := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  let a := max 1 (2 * θ); let B₀ := highProbHorizonBase θ σ ζ L Δ ε δ τ_C
  let M := highProbLogFactor θ σ ζ L Δ ε δ τ_C; let T := highProbHorizon θ σ ζ L Δ ε δ τ_C
  have ha_pos : 0 < a := zero_lt_one.trans_le (le_max_left 1 _)
  have h2a_pos : 0 < 2 * a := by positivity
  have hM1 : 1 ≤ M := one_le_highProbLogFactor θ σ ζ L Δ ε δ τ_C
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have h4T_pos : 0 < 4 * (T : ℝ) / δ := by
    have : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _); positivity
  have hbase_le := four_mul_highProbHorizonOf_div_le_base_mul_rpow hθ hσ hζ hL hΔ hτ hε
    ⟨hδ0, hδ1⟩ hM1
  have hB₀_pos : 0 < B₀ :=
    pos_of_mul_pos_left (h4T_pos.trans_le hbase_le) (Real.rpow_pos_of_pos hM_pos (2 * θ)).le
  have hlog1 : Real.log (4 * (T : ℝ) / δ) ≤ Real.log B₀ + 2 * θ * Real.log M :=
    (Real.log_le_log h4T_pos hbase_le).trans_eq (by
      rw [Real.log_mul hB₀_pos.ne' (Real.rpow_pos_of_pos hM_pos (2 * θ)).ne', Real.log_rpow hM_pos])
  have hlog2 : 2 * θ * Real.log M ≤ a * Real.log M :=
    mul_le_mul_of_nonneg_right (le_max_right 1 (2 * θ)) (Real.log_nonneg hM1)
  have hlog3 : a * Real.log M ≤ a * Real.log (2 * a) + M / 2 := by
    have hsplit : M = (2 * a) * (M / (2 * a)) := by have : 2 * a ≠ 0 := h2a_pos.ne'; field_simp
    have hquot_pos : 0 < M / (2 * a) := div_pos hM_pos h2a_pos
    have hlog_eq : Real.log M = Real.log (2 * a) + Real.log (M / (2 * a)) := by
      conv_lhs => rw [hsplit]; exact Real.log_mul h2a_pos.ne' hquot_pos.ne'
    have hlog_quot : Real.log (M / (2 * a)) ≤ M / (2 * a) :=
      (Real.log_le_sub_one_of_pos hquot_pos).trans (by linarith)
    calc a * Real.log M = a * (Real.log (2 * a) + Real.log (M / (2 * a))) := by rw [hlog_eq]
      _ ≤ a * (Real.log (2 * a) + M / (2 * a)) := mul_le_mul_of_nonneg_left (by linarith) ha_pos.le
      _ = a * Real.log (2 * a) + M / 2 := by have : a ≠ 0 := ha_pos.ne'; field_simp
  have hM_ge : 2 * Real.log B₀ + 2 * a * Real.log (2 * a) ≤ M := le_max_right 1 _
  linarith

/-- The closed-form schedule `(c, T)` satisfies
$4\sqrt{\sigma^2 \log^{2\theta}(4T/\delta) + \zeta^2} \le c$. -/
theorem four_mul_sqrt_highProbNoiseBound_le_highProbClipRadius
    {θ σ ζ L Δ ε δ : ℝ} {τ_C : ℕ}
    (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hL : 0 < L) (hΔ : 0 ≤ Δ)
    (hτ : 1 ≤ τ_C) (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    4 * Real.sqrt (highProbNoiseBound σ θ ζ (highProbHorizon θ σ ζ L Δ ε δ τ_C) δ) ≤
      highProbClipRadius θ σ ζ L Δ ε δ τ_C := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  let M := highProbLogFactor θ σ ζ L Δ ε δ τ_C; let T := highProbHorizon θ σ ζ L Δ ε δ τ_C
  have h1_4T : 1 ≤ 4 * (T : ℝ) / δ := by
    rw [one_le_div hδ0]; linarith [show (1 : ℝ) ≤ (T : ℝ) from Nat.one_le_cast.mpr (Nat.succ_pos _)]
  have hlog_le := log_four_mul_highProbHorizon_div_le hθ hσ hζ hL hΔ hτ hε ⟨hδ0, hδ1⟩
  have hrpow_le : (Real.log (4 * (T : ℝ) / δ)) ^ (2 * θ) ≤ M ^ (2 * θ) :=
    Real.rpow_le_rpow (Real.log_nonneg h1_4T) hlog_le (by positivity)
  have hnoise_le : highProbNoiseBound σ θ ζ T δ ≤ σ ^ 2 * M ^ (2 * θ) + ζ ^ 2 := by
    rw [highProbNoiseBound_def]; gcongr
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnoise_le) (by positivity)).trans ?_
  rw [highProbClipRadius_apply, highProbClipRadiusOf_apply]
  exact (le_max_right _ _).trans (le_max_right ε _)

/-- Under `(c, η, T)`, all five error terms of `highProbRateRHS` are $\le \epsilon^2 / 160$. -/
theorem highProbRateRHS_le_eps_sq_div_32 {θ σ L Δ ε δ : ℝ} (ζ : ℝ) {τ_C : ℕ}
    (hθ : 0 < θ) (hσ : 0 < σ) (hL : 0 < L)
    (hτ : 1 ≤ τ_C) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    let c := highProbClipRadius θ σ ζ L Δ ε δ τ_C; let η := highProbStepSize L c ε τ_C
    let T := highProbHorizon θ σ ζ L Δ ε δ τ_C
    highProbRateRHS Δ η c L τ_C (highProbClipBiasBound σ θ ζ c) δ T ≤ ε ^ 2 / 32 := by
  dsimp only; let c := highProbClipRadius θ σ ζ L Δ ε δ τ_C
  let η := highProbStepSize L c ε τ_C; let T := highProbHorizon θ σ ζ L Δ ε δ τ_C
  let V₁ := highProbVarianceProxy θ σ ζ; let L_clip := highProbClipLog θ σ ζ ε
  have hV₁_pos : 0 < V₁ := highProbVarianceProxy_pos hθ hσ ζ
  have hL_clip_pos : 0 < L_clip := highProbClipLog_pos θ σ ζ ε
  have hτ_pos : (0 : ℝ) < (τ_C : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hτ)
  have hc_pos : 0 < c := hε.trans_le (le_max_left ε _)
  have hc_tail : 2 * ζ + 4 * σ * L_clip ^ θ ≤ c := (le_max_left _ _).trans (le_max_right ε _)
  have hη_pos : 0 < η := highProbStepSize_pos hL hc_pos hε hτ
  have hη_le2 : η ≤ ε / (11 * c * (τ_C : ℝ) * L) := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le3 : η ≤ ε ^ 2 / (80 * c ^ 2 * L) := (min_le_right _ _).trans (min_le_right _ _)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ2)
  let X_T := max (5120 * c ^ 2 * Real.log (2 / δ) / ε ^ 2) (160 * Δ / (η * ε ^ 2))
  have hX_T_le : X_T ≤ (T : ℝ) := by
    have h2 : (T : ℝ) = (Nat.ceil X_T : ℝ) + 1 := by
      dsimp [T, highProbHorizon, highProbHorizonOf, X_T, c, η]; push_cast; rfl
    linarith [Nat.le_ceil X_T]
  have hterm1 : Δ / (η * (T : ℝ)) ≤ ε ^ 2 / 160 := by
    rw [div_le_iff₀ (by positivity : 0 < η * (T : ℝ))]
    have hm := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hX_T_le)
      (by positivity : 0 ≤ (ε ^ 2 / 160) * η)
    have hid : ((ε ^ 2 / 160) * η) * (160 * Δ / (η * ε ^ 2)) = Δ := by
      have : η ≠ 0 := hη_pos.ne'; have : ε ≠ 0 := hε.ne'; field_simp
    linarith
  have hterm2 : (3 / 4) * η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2 ≤ ε ^ 2 / 160 := by
    have h1 : η * (c * (τ_C : ℝ) * L) ≤ ε / 11 := by
      refine (mul_le_mul_of_nonneg_right hη_le2 (by positivity : 0 ≤ c * (τ_C : ℝ) * L)).trans_eq ?_
      have : c ≠ 0 := hc_pos.ne'; have : (τ_C : ℝ) ≠ 0 := hτ_pos.ne'; have : L ≠ 0 := hL.ne'
      field_simp
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [show (η * (c * (τ_C : ℝ) * L)) ^ 2 = η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2 by ring,
      show (ε / 11) ^ 2 = ε ^ 2 / 121 by ring] at hsq
    linarith [sq_nonneg ε]
  have hterm3 : (1 / 2) * η * c ^ 2 * L ≤ ε ^ 2 / 160 := by
    have hm := mul_le_mul_of_nonneg_right hη_le3 (by positivity : 0 ≤ (1 / 2) * (c ^ 2 * L))
    have hid : (ε ^ 2 / (80 * c ^ 2 * L)) * ((1 / 2) * (c ^ 2 * L)) = ε ^ 2 / 160 := by
      have : c ≠ 0 := hc_pos.ne'; have : L ≠ 0 := hL.ne'; field_simp; ring
    linarith
  have hterm4 : (1 / 2) * highProbClipBiasBound σ θ ζ c ≤ ε ^ 2 / 160 := by
    have hbase : L_clip ^ θ ≤ (c - 2 * ζ) / (4 * σ) :=
      (le_div_iff₀ (by positivity : 0 < 4 * σ)).mpr (by linarith)
    have hrpow : L_clip ≤ ((c - 2 * ζ) / (4 * σ)) ^ (1 / θ) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hL_clip_pos.le θ) hbase
        (by positivity : 0 ≤ 1 / θ)
      rwa [← Real.rpow_mul hL_clip_pos.le, mul_one_div_cancel hθ.ne', Real.rpow_one] at h1
    have hlog_le : Real.log (160 * V₁ / ε ^ 2) ≤ ((c - 2 * ζ) / (4 * σ)) ^ (1 / θ) :=
      (le_max_right 1 _).trans hrpow
    have hexp : Real.exp (-((c - 2 * ζ) / (4 * σ)) ^ (1 / θ)) ≤ ε ^ 2 / (160 * V₁) := by
      have h1 := Real.exp_le_exp.mpr (neg_le_neg hlog_le)
      rwa [Real.exp_neg (Real.log (160 * V₁ / ε ^ 2)),
        Real.exp_log (by positivity : 0 < 160 * V₁ / ε ^ 2), inv_div] at h1
    rw [show (1 / 2) * highProbClipBiasBound σ θ ζ c =
        V₁ * Real.exp (-((c - 2 * ζ) / (4 * σ)) ^ (1 / θ)) by
      rw [highProbClipBiasBound_def]; dsimp [V₁, highProbVarianceProxy]; ring]
    refine (mul_le_mul_of_nonneg_left hexp hV₁_pos.le).trans_eq ?_
    have : V₁ ≠ 0 := hV₁_pos.ne'; field_simp
  have hterm5 : (32 * c ^ 2 * Real.log (2 / δ)) / (T : ℝ) ≤ ε ^ 2 / 160 := by
    rw [div_le_iff₀ hT_pos]
    have hm := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hX_T_le)
      (by positivity : 0 ≤ ε ^ 2 / 160)
    have hid : (ε ^ 2 / 160) * (5120 * c ^ 2 * Real.log (2 / δ) / ε ^ 2) =
        32 * c ^ 2 * Real.log (2 / δ) := by have : ε ≠ 0 := hε.ne'; field_simp; ring
    linarith
  rw [highProbRateRHS_def]; linarith

/-! ### Section 3: Explicit $\widetilde{O}$ Complexity Bound and Main High-Probability Theorems -/

/-- Absolute numerical constant $409600$ governing the explicit $\widetilde{O}$ bound. -/
def highProbComplexityConst : ℝ := 409600
theorem highProbComplexityConst_def : highProbComplexityConst = 409600 := by rfl
theorem highProbComplexityConst_apply :
    highProbComplexityConst = 409600 := by rfl
theorem highProbComplexityConst_pos : 0 < highProbComplexityConst := by
  rw [highProbComplexityConst_def]; norm_num
private def logConstK1 (θ : ℝ) : ℝ :=
  max 3 (Real.log (160 * (4 * Real.Gamma (2 * θ + 1) + 2)) + 3)
private def logConstK2 (θ : ℝ) : ℝ := 11 + 4 * (logConstK1 θ) ^ θ
private def logConstK3 (θ : ℝ) : ℝ := 4 + 11 * logConstK2 θ + 80 * (logConstK2 θ) ^ 2
private def logConstK4 (θ : ℝ) : ℝ := 4 * (10240 * (logConstK2 θ) ^ 2 + 160 * logConstK3 θ + 2)
/-- Explicit $\theta$-dependent constant $C_{\mathrm{log}}(\theta) > 0$ bounding
`highProbEffectiveLog`. -/
def highProbLogConst (θ : ℝ) : ℝ :=
  let a := max 1 (2 * θ)
  max (logConstK1 θ) (1 + 2 * Real.log (logConstK4 θ) + 2 * a * Real.log (2 * a) + (14 + 4 * θ))
theorem highProbLogConst_pos (θ : ℝ) : 0 < highProbLogConst θ := by
  change 0 < max (logConstK1 θ) _
  exact (by norm_num : (0 : ℝ) < 3).trans_le ((le_max_left 3 _).trans (le_max_left _ _))

private lemma highProbEffectiveLog_le_of_bounds {θ σ ζ L Δ ε δ P Q : ℝ} {τ_C : ℕ}
    (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hL : 0 < L) (hΔ : 0 ≤ Δ)
    (hτ1 : (1 : ℝ) ≤ (τ_C : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (h1_le_P : 1 ≤ P) (hσζ_le_P : 1 + σ + ζ ≤ P) (hτL_le_P : (τ_C : ℝ) * L ≤ P)
    (hL_le_P : L ≤ P) (hΔ_le_P : Δ ≤ P) (hinv_ε2_le_P : 1 / ε ^ 2 ≤ P)
    (hinv_ε_le_P : 1 / ε ≤ P) (hinv_δ_le_P : 1 / δ ≤ P) (hQ : Q = P * P ^ θ) :
    highProbEffectiveLog θ σ ζ L Δ ε δ τ_C ≤ highProbLogConst θ * (1 + Real.log P) := by
  have hP_pos : 0 < P := zero_lt_one.trans_le h1_le_P
  have hlogP_nn : 0 ≤ Real.log P := Real.log_nonneg h1_le_P
  have hlogP_plus_le_P : 1 + Real.log P ≤ P := by linarith [Real.log_le_sub_one_of_pos hP_pos]
  have hgam_pos : 0 < Real.Gamma (2 * θ + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hK₁_ge3 : 3 ≤ logConstK1 θ := le_max_left 3 _
  have hK₁_pos : 0 < logConstK1 θ := by linarith
  have hL_clip_le : highProbClipLog θ σ ζ ε ≤ logConstK1 θ * (1 + Real.log P) := by
    let G_θ := 4 * Real.Gamma (2 * θ + 1) + 2
    have hV_le : highProbVarianceProxy θ σ ζ ≤ G_θ * P ^ 2 := by
      rw [highProbVarianceProxy_apply]; dsimp [G_θ]
      nlinarith [pow_le_pow_left₀ hσ.le (by linarith : σ ≤ P) 2,
        pow_le_pow_left₀ hζ (by linarith : ζ ≤ P) 2]
    have hquot_pos : 0 < 160 * highProbVarianceProxy θ σ ζ / ε ^ 2 := by
      have := highProbVarianceProxy_pos hθ hσ ζ; positivity
    have hquot_le : 160 * highProbVarianceProxy θ σ ζ / ε ^ 2 ≤ 160 * G_θ * P ^ 3 :=
      (div_eq_mul_one_div _ _).trans_le ((mul_le_mul (mul_le_mul_of_nonneg_left hV_le
        (by positivity)) hinv_ε2_le_P (by positivity) (by positivity)).trans_eq (by ring))
    have hlog_quot : Real.log (160 * highProbVarianceProxy θ σ ζ / ε ^ 2) ≤
        Real.log (160 * G_θ) + 3 * Real.log P :=
      (Real.log_le_log hquot_pos hquot_le).trans_eq (by
        rw [Real.log_mul (by positivity) (pow_pos hP_pos 3).ne', Real.log_pow]; norm_num)
    rw [highProbClipLog_apply]; refine max_le ?_ ?_
    · linarith [le_mul_of_one_le_right hK₁_pos.le (by linarith : 1 ≤ 1 + Real.log P)]
    · have hK₁_log : Real.log (160 * G_θ) + 3 ≤ logConstK1 θ := le_max_right 3 _
      have hlog160_pos : 0 < Real.log (160 * G_θ) := Real.log_pos (by dsimp [G_θ]; linarith)
      have hmul_le := mul_le_mul_of_nonneg_right hK₁_log (by linarith : 0 ≤ 1 + Real.log P)
      have hexp : (Real.log (160 * G_θ) + 3) * (1 + Real.log P) = Real.log (160 * G_θ) +
          3 * Real.log P + (3 + Real.log (160 * G_θ) * Real.log P) := by ring
      linarith [mul_nonneg hlog160_pos.le hlogP_nn]
  have hL_clip_le_P : highProbClipLog θ σ ζ ε ≤ logConstK1 θ * P :=
    hL_clip_le.trans (mul_le_mul_of_nonneg_left hlogP_plus_le_P hK₁_pos.le)
  have hP_le_Q : P ≤ Q := by
    rw [hQ]; exact le_mul_of_one_le_right hP_pos.le (Real.one_le_rpow h1_le_P hθ.le)
  have h1_le_Q : 1 ≤ Q := h1_le_P.trans hP_le_Q
  have hC₀_pos : 0 < highProbRadiusScale θ σ ζ ε := by
    have : 0 ≤ (highProbClipLog θ σ ζ ε) ^ θ :=
      Real.rpow_nonneg (highProbClipLog_pos θ σ ζ ε).le θ
    dsimp [highProbRadiusScale]; positivity
  have hC₀_le : highProbRadiusScale θ σ ζ ε ≤ logConstK2 θ * Q := by
    have hrpow : (highProbClipLog θ σ ζ ε) ^ θ ≤ (logConstK1 θ) ^ θ * P ^ θ :=
      (Real.rpow_le_rpow (highProbClipLog_pos θ σ ζ ε).le hL_clip_le_P hθ.le).trans_eq
        (Real.mul_rpow hK₁_pos.le hP_pos.le)
    have hmid : 4 * σ * (highProbClipLog θ σ ζ ε) ^ θ ≤ (4 * (logConstK1 θ) ^ θ) * Q :=
      (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : σ ≤ P) (by positivity)) hrpow
        (Real.rpow_nonneg (highProbClipLog_pos θ σ ζ ε).le θ) (by positivity)).trans_eq
        (by rw [hQ]; ring)
    have hζQ : ζ ≤ Q := (by linarith : ζ ≤ P).trans hP_le_Q
    have hσQ : σ ≤ Q := (by linarith : σ ≤ P).trans hP_le_Q
    have hεQ : ε ≤ Q := hε1.trans h1_le_Q
    change ε + 6 * ζ + 4 * σ * (highProbClipLog θ σ ζ ε) ^ θ + 4 * σ ≤
      (11 + 4 * (logConstK1 θ) ^ θ) * Q; linarith
  have hK₂_pos : 0 < logConstK2 θ := by
    have : 0 ≤ (logConstK1 θ) ^ θ := Real.rpow_nonneg hK₁_pos.le θ
    dsimp [logConstK2]; positivity
  have hK_η_pos : 0 < highProbInvStepScale θ σ ζ L ε τ_C := by
    have hτ_pos : (0 : ℝ) < (τ_C : ℝ) := zero_lt_one.trans_le hτ1
    dsimp [highProbInvStepScale]; positivity
  have hK_η_le : highProbInvStepScale θ σ ζ L ε τ_C ≤ logConstK3 θ * (Q ^ 2 * P ^ 2) := by
    have hQ_le_Q2 : Q ≤ Q ^ 2 := le_self_pow₀ h1_le_Q (by decide)
    have hP_le_P2 : P ≤ P ^ 2 := le_self_pow₀ h1_le_P (by decide)
    have ht1 : 4 * (τ_C : ℝ) * L ≤ 4 * (Q ^ 2 * P ^ 2) := by
      have : P ≤ Q ^ 2 * P ^ 2 :=
        hP_le_P2.trans (le_mul_of_one_le_left (sq_nonneg P) (one_le_pow₀ h1_le_Q)); linarith
    have ht2 : 11 * highProbRadiusScale θ σ ζ ε * (τ_C : ℝ) * L / ε ≤
        11 * logConstK2 θ * (Q ^ 2 * P ^ 2) := by
      calc 11 * highProbRadiusScale θ σ ζ ε * (τ_C : ℝ) * L / ε
          = 11 * highProbRadiusScale θ σ ζ ε * ((τ_C : ℝ) * L) * (1 / ε) := by ring
        _ ≤ 11 * (logConstK2 θ * Q) * P * P := mul_le_mul (mul_le_mul
            (mul_le_mul_of_nonneg_left hC₀_le (by positivity)) hτL_le_P (by positivity)
            (by positivity)) hinv_ε_le_P (by positivity) (by positivity)
        _ ≤ 11 * logConstK2 θ * (Q ^ 2 * P ^ 2) := (show 11 * (logConstK2 θ * Q) * P * P =
              11 * logConstK2 θ * (Q * P ^ 2) by ring).trans_le (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hQ_le_Q2 (sq_nonneg P)) (by positivity))
    have ht3 : 80 * (highProbRadiusScale θ σ ζ ε) ^ 2 * L / ε ^ 2 ≤
        80 * (logConstK2 θ) ^ 2 * (Q ^ 2 * P ^ 2) := by
      have hC2 := (pow_le_pow_left₀ hC₀_pos.le hC₀_le 2).trans_eq (mul_pow _ _ 2)
      exact (show 80 * (highProbRadiusScale θ σ ζ ε) ^ 2 * L / ε ^ 2 =
          80 * (highProbRadiusScale θ σ ζ ε) ^ 2 * L * (1 / ε ^ 2) by ring).trans_le
        ((mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hC2 (by positivity))
          hL_le_P hL.le (by positivity)) hinv_ε2_le_P (by positivity) (by positivity)).trans_eq
          (by ring))
    change 4 * (τ_C : ℝ) * L + 11 * highProbRadiusScale θ σ ζ ε * (τ_C : ℝ) * L / ε +
        80 * (highProbRadiusScale θ σ ζ ε) ^ 2 * L / ε ^ 2 ≤
      (4 + 11 * logConstK2 θ + 80 * (logConstK2 θ) ^ 2) * (Q ^ 2 * P ^ 2); linarith
  have hK₃_pos : 0 < logConstK3 θ := by dsimp [logConstK3]; positivity
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hB₀_pos : 0 < highProbHorizonBase θ σ ζ L Δ ε δ τ_C := by
    dsimp [highProbHorizonBase]; positivity
  have hB₀_le : highProbHorizonBase θ σ ζ L Δ ε δ τ_C ≤ logConstK4 θ * (P ^ 7 * (P ^ θ) ^ 2) := by
    have hlog2δ_le : Real.log (2 / δ) ≤ 2 * P := by
      have h1 : Real.log (2 / δ) ≤ 2 / δ :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      linarith [mul_le_mul_of_nonneg_left hinv_δ_le_P zero_le_two, show 2 / δ = 2 * (1 / δ) by ring]
    have hC2 := (pow_le_pow_left₀ hC₀_pos.le hC₀_le 2).trans_eq (mul_pow _ _ 2)
    have hP2_le_P4 : P ^ 2 ≤ P ^ 4 := pow_le_pow_right₀ h1_le_P (by omega)
    have h1_le_Q2P4 : 1 ≤ Q ^ 2 * P ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1_le_Q) (one_le_pow₀ h1_le_P)
    have hb1 : 5120 * (highProbRadiusScale θ σ ζ ε) ^ 2 * Real.log (2 / δ) * (1 / ε ^ 2) ≤
        10240 * (logConstK2 θ) ^ 2 * (Q ^ 2 * P ^ 4) :=
      ((mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hC2 (by positivity))
        hlog2δ_le hlog_nn (by positivity)) hinv_ε2_le_P (by positivity) (by positivity)).trans_eq
        (by ring : 5120 * ((logConstK2 θ) ^ 2 * Q ^ 2) * (2 * P) * P =
          10240 * (logConstK2 θ) ^ 2 * Q ^ 2 * P ^ 2)).trans
        ((mul_le_mul_of_nonneg_left hP2_le_P4 (by positivity)).trans_eq (by ring))
    have hb2 : 160 * Δ * highProbInvStepScale θ σ ζ L ε τ_C * (1 / ε ^ 2) ≤
        160 * logConstK3 θ * (Q ^ 2 * P ^ 4) :=
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hΔ_le_P (by positivity))
        hK_η_le hK_η_pos.le (by positivity)) hinv_ε2_le_P (by positivity) (by positivity)).trans_eq
        (by ring)
    have hb_inner : (5120 * (highProbRadiusScale θ σ ζ ε) ^ 2 * Real.log (2 / δ) +
          160 * Δ * highProbInvStepScale θ σ ζ L ε τ_C) / ε ^ 2 + 2 ≤
        (10240 * (logConstK2 θ) ^ 2 + 160 * logConstK3 θ + 2) * (Q ^ 2 * P ^ 4) := by
      rw [show (5120 * (highProbRadiusScale θ σ ζ ε) ^ 2 * Real.log (2 / δ) +
          160 * Δ * highProbInvStepScale θ σ ζ L ε τ_C) / ε ^ 2 =
          5120 * (highProbRadiusScale θ σ ζ ε) ^ 2 * Real.log (2 / δ) * (1 / ε ^ 2) +
            160 * Δ * highProbInvStepScale θ σ ζ L ε τ_C * (1 / ε ^ 2) by ring]
      linarith [hb1, hb2, h1_le_Q2P4]
    have hb_lhs_nn : 0 ≤ (5120 * (highProbRadiusScale θ σ ζ ε) ^ 2 * Real.log (2 / δ) +
          160 * Δ * highProbInvStepScale θ σ ζ L ε τ_C) / ε ^ 2 + 2 :=
      add_nonneg (div_nonneg (add_nonneg (mul_nonneg (by positivity) hlog_nn)
        (mul_nonneg (by positivity) hK_η_pos.le)) (sq_nonneg ε)) zero_le_two
    have h4δ : 4 / δ ≤ 4 * P := by
      rw [show 4 / δ = 4 * (1 / δ) by ring]
      exact mul_le_mul_of_nonneg_left hinv_δ_le_P (by positivity)
    calc highProbHorizonBase θ σ ζ L Δ ε δ τ_C
        ≤ (4 * P) * ((10240 * (logConstK2 θ) ^ 2 + 160 * logConstK3 θ + 2) * (Q ^ 2 * P ^ 4)) :=
          mul_le_mul h4δ hb_inner hb_lhs_nn (by positivity)
      _ = logConstK4 θ * (Q ^ 2 * P ^ 5) := by dsimp [logConstK4]; ring
      _ = logConstK4 θ * (P ^ 7 * (P ^ θ) ^ 2) := by rw [hQ]; ring
  have hK₄_gt1 : 1 < logConstK4 θ := by
    have : 0 ≤ (logConstK2 θ) ^ 2 := sq_nonneg _; dsimp [logConstK4]; linarith
  have hlog_B₀ : Real.log (highProbHorizonBase θ σ ζ L Δ ε δ τ_C) ≤
      Real.log (logConstK4 θ) + (7 + 2 * θ) * Real.log P := by
    have hPθ_pos : 0 < P ^ θ := Real.rpow_pos_of_pos hP_pos θ
    calc Real.log (highProbHorizonBase θ σ ζ L Δ ε δ τ_C)
        ≤ Real.log (logConstK4 θ * (P ^ 7 * (P ^ θ) ^ 2)) := Real.log_le_log hB₀_pos hB₀_le
      _ = Real.log (logConstK4 θ) + (Real.log (P ^ 7) + Real.log ((P ^ θ) ^ 2)) := by
          rw [Real.log_mul (by linarith) (by positivity),
            Real.log_mul (pow_pos hP_pos 7).ne' (pow_pos hPθ_pos 2).ne']
      _ = Real.log (logConstK4 θ) + (7 + 2 * θ) * Real.log P := by
          rw [Real.log_pow, Real.log_pow, Real.log_rpow hP_pos]; push_cast; ring
  let a := max 1 (2 * θ)
  let C_M := 1 + 2 * Real.log (logConstK4 θ) + 2 * a * Real.log (2 * a) + (14 + 4 * θ)
  have ha_ge1 : 1 ≤ a := le_max_left 1 _
  have h2a_log_pos : 0 < 2 * a * Real.log (2 * a) :=
    mul_pos (by linarith) (Real.log_pos (by linarith))
  have hlogK₄_pos : 0 < Real.log (logConstK4 θ) := Real.log_pos hK₄_gt1
  have hM_le : highProbLogFactor θ σ ζ L Δ ε δ τ_C ≤ C_M * (1 + Real.log P) := by
    change max 1 (2 * Real.log (highProbHorizonBase θ σ ζ L Δ ε δ τ_C) +
      2 * a * Real.log (2 * a)) ≤ C_M * (1 + Real.log P)
    have hexp : C_M * (1 + Real.log P) =
        1 + 2 * Real.log (logConstK4 θ) + 2 * a * Real.log (2 * a) + (14 + 4 * θ) +
          (1 + 2 * Real.log (logConstK4 θ) + 2 * a * Real.log (2 * a)) * Real.log P +
          (14 + 4 * θ) * Real.log P := by dsimp [C_M]; ring
    have hprod_nn : 0 ≤
        (1 + 2 * Real.log (logConstK4 θ) + 2 * a * Real.log (2 * a)) * Real.log P :=
      mul_nonneg (by linarith) hlogP_nn
    have hθ_log_nn : 0 ≤ (14 + 4 * θ) * Real.log P := mul_nonneg (by linarith) hlogP_nn
    exact max_le (by linarith) (by linarith)
  rw [highProbEffectiveLog_apply]
  change max (highProbLogFactor θ σ ζ L Δ ε δ τ_C) (highProbClipLog θ σ ζ ε) ≤
    max (logConstK1 θ) C_M * (1 + Real.log P)
  exact max_le (hM_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)))
    (hL_clip_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))

/-- Explicit logarithmic growth bound on `highProbEffectiveLog`:
$$1 \le L_{\mathrm{eff}} \le C_{\mathrm{log}}(\theta) \left(1 + \log\frac{(1 + \sigma + \zeta)
  (1 + \tau_C L)(1 + \Delta)}{\epsilon^2 \delta}\right).$$ -/
theorem highProbEffectiveLog_le_log {θ σ ζ L Δ ε δ : ℝ} {τ_C : ℕ}
    (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hL : 0 < L) (hΔ : 0 ≤ Δ)
    (hτ : 1 ≤ τ_C) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let L_eff := highProbEffectiveLog θ σ ζ L Δ ε δ τ_C
    1 ≤ L_eff ∧
      L_eff ≤ highProbLogConst θ *
        (1 + Real.log ((1 + σ + ζ) * (1 + (τ_C : ℝ) * L) * (1 + Δ) / (ε ^ 2 * δ))) := by
  dsimp only; refine ⟨one_le_highProbEffectiveLog θ σ ζ L Δ ε δ τ_C, ?_⟩
  obtain ⟨hε0, hε1⟩ := hε; obtain ⟨hδ0, hδ1⟩ := hδ
  have hτ1 : (1 : ℝ) ≤ (τ_C : ℝ) := Nat.one_le_cast.mpr hτ
  let N := (1 + σ + ζ) * (1 + (τ_C : ℝ) * L) * (1 + Δ); let P := N / (ε ^ 2 * δ)
  have hN1_ge : 1 ≤ 1 + σ + ζ := by linarith
  have hN2_ge : 1 ≤ 1 + (τ_C : ℝ) * L := by linarith [mul_pos (zero_lt_one.trans_le hτ1) hL]
  have hN3_ge : 1 ≤ 1 + Δ := by linarith
  have hN_ge1 : 1 ≤ N :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1_ge hN2_ge) hN3_ge
  have hε2_lt1 : ε ^ 2 < 1 := by nlinarith
  have hden_pos : 0 < ε ^ 2 * δ := by positivity
  have hden_le1 : ε ^ 2 * δ ≤ 1 := (mul_le_of_le_one_right (sq_nonneg ε) hδ1.le).trans hε2_lt1.le
  have hN_le_P : N ≤ P :=
    (le_div_iff₀ hden_pos).mpr (mul_le_of_le_one_right (zero_le_one.trans hN_ge1) hden_le1)
  have hσζ_le_P : 1 + σ + ζ ≤ P := by
    refine (le_of_eq_of_le (by ring : 1 + σ + ζ = (1 + σ + ζ) * 1) ?_).trans hN_le_P
    dsimp [N]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hN2_ge hN3_ge) (by positivity)
  have hτL_le_P : (τ_C : ℝ) * L ≤ P := by
    have h1 : 1 + (τ_C : ℝ) * L ≤ N := (le_mul_of_one_le_left (by positivity) hN1_ge).trans
      (le_mul_of_one_le_right (by positivity) hN3_ge); linarith
  have hΔ_le_P : Δ ≤ P := by
    have h1 : 1 + Δ ≤ N := le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le hN1_ge hN2_ge); linarith
  have hinv_ε2_le_P : 1 / ε ^ 2 ≤ P := by
    dsimp [P]; rw [div_le_div_iff₀ (by positivity) hden_pos]
    nlinarith [hN_ge1, mul_le_of_le_one_right (sq_nonneg ε) hδ1.le]
  have hinv_δ_le_P : 1 / δ ≤ P := by
    dsimp [P]; rw [div_le_div_iff₀ hδ0 hden_pos]
    nlinarith [hN_ge1, mul_le_of_le_one_left hδ0.le hε2_lt1.le]
  exact highProbEffectiveLog_le_of_bounds hθ hσ hζ hL hΔ hτ1 hε0 hε1.le hδ0 hδ1.le
    (hN_ge1.trans hN_le_P) hσζ_le_P hτL_le_P ((le_mul_of_one_le_left hL.le hτ1).trans hτL_le_P)
    hΔ_le_P hinv_ε2_le_P
    ((div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)).trans hinv_ε2_le_P)
    hinv_δ_le_P rfl

/-- Explicit $\widetilde{O}$ upper bound on the closed-form iteration horizon `highProbHorizon`:
with $L_{\mathrm{eff}} = \mathrm{highProbEffectiveLog}(\theta, \sigma, \zeta, L, \Delta, \epsilon,
\delta, \tau_C)$,
$$T \le 2 + 409600 \left(
  \frac{(\sigma^2 L_{\mathrm{eff}}^{2\theta} + \zeta^2) L \Delta}{\epsilon^4}
  + \frac{(\sigma L_{\mathrm{eff}}^\theta + \zeta) \tau_C L \Delta}{\epsilon^3}
  + \frac{\tau_C L \Delta}{\epsilon^2}
  + \frac{(\sigma^2 L_{\mathrm{eff}}^{2\theta} + \zeta^2) \log(2/\delta)}{\epsilon^2}
  + \log\frac{2}{\delta}
\right).$$ -/
theorem highProbHorizon_le_tildeO {θ σ ζ L Δ ε δ : ℝ} {τ_C : ℕ}
    (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hL : 0 < L) (hΔ : 0 ≤ Δ)
    (hτ : 1 ≤ τ_C) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let T := highProbHorizon θ σ ζ L Δ ε δ τ_C
    let L_eff := highProbEffectiveLog θ σ ζ L Δ ε δ τ_C
    (T : ℝ) ≤ 2 + highProbComplexityConst *
      (((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * L * Δ) / ε ^ 4 +
        ((σ * L_eff ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
        ((τ_C : ℝ) * L * Δ) / ε ^ 2 +
        ((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * Real.log (2 / δ)) / ε ^ 2 +
        Real.log (2 / δ)) := by
  dsimp only; obtain ⟨hε0, _⟩ := hε; obtain ⟨hδ0, hδ1⟩ := hδ
  let M := highProbLogFactor θ σ ζ L Δ ε δ τ_C; let L_clip := highProbClipLog θ σ ζ ε
  let L_eff := highProbEffectiveLog θ σ ζ L Δ ε δ τ_C
  let c := highProbClipRadius θ σ ζ L Δ ε δ τ_C; let η := highProbStepSize L c ε τ_C
  have hτ1 : (1 : ℝ) ≤ (τ_C : ℝ) := Nat.one_le_cast.mpr hτ
  have hM_nn : 0 ≤ M := zero_le_one.trans (one_le_highProbLogFactor θ σ ζ L Δ ε δ τ_C)
  have hLc_nn : 0 ≤ L_clip := (highProbClipLog_pos θ σ ζ ε).le
  have hLe_nn : 0 ≤ L_eff := zero_le_one.trans (one_le_highProbEffectiveLog θ σ ζ L Δ ε δ τ_C)
  have hc_pos : 0 < c := hε0.trans_le (le_max_left ε _)
  have hη_pos : 0 < η := highProbStepSize_pos hL hc_pos hε0 hτ
  let R_lin := σ * L_eff ^ θ + ζ; let R_quad := σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2
  have hR_lin_nn : 0 ≤ R_lin := by
    have : 0 ≤ L_eff ^ θ := Real.rpow_nonneg hLe_nn θ; dsimp [R_lin]; positivity
  have hR_quad_nn : 0 ≤ R_quad := by
    have : 0 ≤ L_eff ^ (2 * θ) := Real.rpow_nonneg hLe_nn (2 * θ); dsimp [R_quad]; positivity
  have htail_max_le : max (2 * ζ + 4 * σ * L_clip ^ θ)
      (4 * Real.sqrt (σ ^ 2 * M ^ (2 * θ) + ζ ^ 2)) ≤ 4 * R_lin := by
    refine max_le ?_ ?_
    · have hr : L_clip ^ θ ≤ L_eff ^ θ := Real.rpow_le_rpow hLc_nn (le_max_right _ _) hθ.le
      dsimp [R_lin]; linarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 4 * σ)]
    · have hsq := sqrt_sigma_sq_rpow_add_zeta_sq_le θ hσ.le hζ hM_nn
      have hr : M ^ θ ≤ L_eff ^ θ := Real.rpow_le_rpow hM_nn (le_max_left _ _) hθ.le
      dsimp [R_lin]; linarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4),
        mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 4 * σ)]
  have hc_le : c ≤ ε + 4 * R_lin :=
    (max_le_max_left ε htail_max_le).trans (max_le (by linarith) (by linarith))
  have h4R_lin_sq : (4 * R_lin) ^ 2 ≤ 32 * R_quad := by
    have hrpow_sq : (L_eff ^ θ) ^ 2 = L_eff ^ (2 * θ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hLe_nn, mul_comm θ 2]
    have h2 : R_lin ^ 2 ≤ 2 * R_quad := by
      dsimp [R_lin, R_quad]; rw [← hrpow_sq]; linarith [sq_nonneg (σ * L_eff ^ θ - ζ)]
    linarith
  have hc2_le : c ^ 2 ≤ ε ^ 2 + 32 * R_quad := by
    have hsq := pow_le_pow_left₀ hc_pos.le (max_le_max_left ε htail_max_le) 2
    rcases max_choice ε (4 * R_lin) with hm | hm
    · rw [hm] at hsq; linarith
    · rw [hm] at hsq; linarith [sq_nonneg ε]
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hT_raw := highProbHorizonOf_cast_le (c := c) hΔ hη_pos hε0 hδ0 (by linarith)
  have hinv_η := one_div_highProbStepSize_le hL hc_pos hε0 hτ
  let T1 := (R_quad * L * Δ) / ε ^ 4; let T2 := (R_lin * (τ_C : ℝ) * L * Δ) / ε ^ 3
  let T3 := ((τ_C : ℝ) * L * Δ) / ε ^ 2; let T4 := (R_quad * Real.log (2 / δ)) / ε ^ 2
  let T5 := Real.log (2 / δ)
  have hA : 5120 * c ^ 2 * Real.log (2 / δ) / ε ^ 2 ≤ 5120 * T5 + 163840 * T4 := by
    calc 5120 * c ^ 2 * Real.log (2 / δ) / ε ^ 2
        ≤ 5120 * (ε ^ 2 + 32 * R_quad) * Real.log (2 / δ) / ε ^ 2 := by gcongr
      _ = 5120 * T5 + 163840 * T4 := by dsimp [T4, T5]; have : ε ≠ 0 := hε0.ne'; field_simp; ring
  have hB : 160 * Δ / (η * ε ^ 2) ≤ 15200 * T3 + 7040 * T2 + 409600 * T1 := by
    have h1 : 160 * Δ / (η * ε ^ 2) ≤ (160 * Δ / ε ^ 2) *
        (4 * (τ_C : ℝ) * L + 11 * c * (τ_C : ℝ) * L / ε + 80 * c ^ 2 * L / ε ^ 2) := by
      rw [show 160 * Δ / (η * ε ^ 2) = (160 * Δ / ε ^ 2) * (1 / η) by ring]
      exact mul_le_mul_of_nonneg_left hinv_η (by positivity)
    have h2 : (160 * Δ / ε ^ 2) * (11 * c * (τ_C : ℝ) * L / ε) ≤ 1760 * T3 + 7040 * T2 := by
      calc (160 * Δ / ε ^ 2) * (11 * c * (τ_C : ℝ) * L / ε)
          ≤ (160 * Δ / ε ^ 2) * (11 * (ε + 4 * R_lin) * (τ_C : ℝ) * L / ε) := by gcongr
        _ = 1760 * T3 + 7040 * T2 := by dsimp [T2, T3]; have : ε ≠ 0 := hε0.ne'; field_simp; ring
    have h3 : (160 * Δ / ε ^ 2) * (80 * c ^ 2 * L / ε ^ 2) ≤ 12800 * T3 + 409600 * T1 := by
      have hLΔ_le : (L * Δ) / ε ^ 2 ≤ T3 := by
        dsimp [T3]; exact div_le_div_of_nonneg_right
          (by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hτ1) (by positivity)
      calc (160 * Δ / ε ^ 2) * (80 * c ^ 2 * L / ε ^ 2)
          ≤ (160 * Δ / ε ^ 2) * (80 * (ε ^ 2 + 32 * R_quad) * L / ε ^ 2) := by gcongr
        _ = 12800 * ((L * Δ) / ε ^ 2) + 409600 * T1 := by
            dsimp [T1]; have : ε ≠ 0 := hε0.ne'; field_simp; ring
        _ ≤ 12800 * T3 + 409600 * T1 := by linarith
    have hexp : (160 * Δ / ε ^ 2) *
        (4 * (τ_C : ℝ) * L + 11 * c * (τ_C : ℝ) * L / ε + 80 * c ^ 2 * L / ε ^ 2) =
        640 * T3 + (160 * Δ / ε ^ 2) * (11 * c * (τ_C : ℝ) * L / ε) +
          (160 * Δ / ε ^ 2) * (80 * c ^ 2 * L / ε ^ 2) := by dsimp [T3]; ring
    linarith
  have hT1_nn : 0 ≤ T1 := by dsimp [T1]; positivity
  have hT2_nn : 0 ≤ T2 := by dsimp [T2]; positivity
  have hT3_nn : 0 ≤ T3 := by dsimp [T3]; positivity
  have hT4_nn : 0 ≤ T4 := by dsimp [T4]; positivity
  rw [highProbComplexityConst_def]
  change (highProbHorizonOf Δ c η ε δ : ℝ) ≤ 2 + 409600 * (T1 + T2 + T3 + T4 + T5); linarith

/-- **Unified delay-independent high-probability convergence for Clipped ASGD
(general $\tilde{x}_0$)** on `ClippedASGDBase` with
$f(\tilde{x}_0(\omega)) - f^\star \le \Delta$. -/
theorem high_prob_convergence_clipped_asgd_of_x_tilde
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} {θ σ ζ L Δ ε δ : ℝ}
    (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hL : 0 < L) (hΔ : 0 ≤ Δ)
    (hτ : 1 ≤ τ_C) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let c := highProbClipRadius θ σ ζ L Δ ε δ τ_C
    let η := highProbStepSize L c ε τ_C
    let T := highProbHorizon θ σ ζ L Δ ε δ τ_C
    let L_eff := highProbEffectiveLog θ σ ζ L Δ ε δ τ_C
    ε ≤ c ∧ 2 * ζ < c ∧ 4 * Real.sqrt (highProbNoiseBound σ θ ζ T δ) ≤ c ∧
      0 < η ∧ η ≤ 1 / (4 * (τ_C : ℝ) * L) ∧ 0 < T ∧
      highProbRateRHS Δ η c L τ_C (highProbClipBiasBound σ θ ζ c) δ T ≤ ε ^ 2 / 32 ∧
      (T : ℝ) ≤ 2 + highProbComplexityConst *
        (((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * L * Δ) / ε ^ 4 +
          ((σ * L_eff ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3 + ((τ_C : ℝ) * L * Δ) / ε ^ 2 +
          ((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * Real.log (2 / δ)) / ε ^ 2 + Real.log (2 / δ)) ∧
      ∀ (base : ClippedASGDBase Ω E n τ_C),
        base.θ = θ → base.σ = σ → base.ζ = ζ → base.L = L → base.c = c → base.η = η →
        (∀ ω, base.f (base.xTilde 0 ω) - base.fStar ≤ Δ) → 1 - δ ≤ base.μ.real {ω |
          (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖base.gradF (base.x t ω)‖) ≤ ε} := by
  dsimp only; obtain ⟨hε0, hε1⟩ := hε; obtain ⟨hδ0, hδ1⟩ := hδ
  let c := highProbClipRadius θ σ ζ L Δ ε δ τ_C
  let η := highProbStepSize L c ε τ_C; let T := highProbHorizon θ σ ζ L Δ ε δ τ_C
  have hcε : ε ≤ c := le_max_left ε _; have hc_pos : 0 < c := hε0.trans_le hcε
  have hc_tail : 2 * ζ + 4 * σ * (highProbClipLog θ σ ζ ε) ^ θ ≤ c :=
    (le_max_left _ _).trans (le_max_right ε _)
  have hcζ : 2 * ζ < c := by
    have : 0 < 4 * σ * (highProbClipLog θ σ ζ ε) ^ θ :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos (highProbClipLog_pos θ σ ζ ε) θ)
    linarith
  have hc_noise :=
    four_mul_sqrt_highProbNoiseBound_le_highProbClipRadius hθ hσ hζ hL hΔ hτ hε0 ⟨hδ0, hδ1⟩
  have hη_pos : 0 < η := highProbStepSize_pos hL hc_pos hε0 hτ
  have hη_le : η ≤ 1 / (4 * (τ_C : ℝ) * L) := min_le_left _ _
  have hT_pos : 0 < T := Nat.succ_pos _
  have hR_le := highProbRateRHS_le_eps_sq_div_32 ζ hθ hσ hL hτ hε0 hδ0 (by linarith) (Δ := Δ)
  have htildeO := highProbHorizon_le_tildeO hθ hσ hζ hL hΔ hτ ⟨hε0, hε1⟩ ⟨hδ0, hδ1⟩
  refine ⟨hcε, hcζ, hc_noise, hη_pos, hη_le, hT_pos, hR_le, htildeO, ?_⟩
  intro base hθ_eq hσ_eq hζ_eq hL_eq hc_eq hη_eq hΔ_run
  refine base.high_prob_convergence_of_rate_le_of_x_tilde hT_pos hε0 hδ0 (by linarith)
    (by rw [hc_eq]; exact hcε) (by rw [hζ_eq, hc_eq]; exact hcζ)
    (by rw [hσ_eq, hθ_eq, hζ_eq, hc_eq]; exact hc_noise) (by rw [hη_eq, hL_eq]; exact hη_le)
    hΔ_run (by rw [hη_eq, hc_eq, hL_eq, hσ_eq, hθ_eq, hζ_eq]; exact hR_le)

/-- **Unified delay-independent high-probability convergence for Clipped ASGD** on
`ClippedASGDRun`. -/
theorem high_prob_convergence_clipped_asgd
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} {θ σ ζ L Δ ε δ : ℝ}
    (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hL : 0 < L) (hΔ : 0 ≤ Δ)
    (hτ : 1 ≤ τ_C) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let c := highProbClipRadius θ σ ζ L Δ ε δ τ_C
    let η := highProbStepSize L c ε τ_C
    let T := highProbHorizon θ σ ζ L Δ ε δ τ_C
    let L_eff := highProbEffectiveLog θ σ ζ L Δ ε δ τ_C
    ε ≤ c ∧ 2 * ζ < c ∧ 4 * Real.sqrt (highProbNoiseBound σ θ ζ T δ) ≤ c ∧
      0 < η ∧ η ≤ 1 / (4 * (τ_C : ℝ) * L) ∧ 0 < T ∧
      highProbRateRHS Δ η c L τ_C (highProbClipBiasBound σ θ ζ c) δ T ≤ ε ^ 2 / 32 ∧
      (T : ℝ) ≤ 2 + highProbComplexityConst *
        (((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * L * Δ) / ε ^ 4 +
          ((σ * L_eff ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3 + ((τ_C : ℝ) * L * Δ) / ε ^ 2 +
          ((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * Real.log (2 / δ)) / ε ^ 2 + Real.log (2 / δ)) ∧
      ∀ (run : ClippedASGDRun Ω E n τ_C),
        run.θ = θ → run.σ = σ → run.ζ = ζ → run.L = L → run.c = c → run.η = η →
        (∀ ω, run.f (run.x 0 ω) - run.fStar ≤ Δ) → 1 - δ ≤ run.μ.real {ω |
          (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖run.gradF (run.x t ω)‖) ≤ ε} := by
  have h := high_prob_convergence_clipped_asgd_of_x_tilde (Ω := Ω) (E := E) (n := n) (τ_C := τ_C)
    hθ hσ hζ hL hΔ hτ hε hδ
  dsimp only at h ⊢; rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun run hθe hσe hζe hLe hce hηe hΔr ↦
    h9 run.toClippedASGDBase hθe hσe hζe hLe hce hηe
      fun ω ↦ by rw [run.x_tilde_zero ω]; exact hΔr ω⟩

/-- **Delay-independent high-probability convergence for heterogeneous Clipped ASGD
(general $\tilde{x}_0$)** on `ClippedASGDBase` with
$f(\tilde{x}_0(\omega)) - f^\star \le \Delta$. -/
theorem high_prob_convergence_heterogeneous_of_x_tilde
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (base : ClippedASGDBase Ω E n τ_C)
    {Δ ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : ∀ ω, base.f (base.xTilde 0 ω) - base.fStar ≤ Δ)
    (hc : base.c = highProbClipRadius base.θ base.σ base.ζ base.L Δ ε δ τ_C)
    (hη : base.η = highProbStepSize base.L base.c ε τ_C) :
    let T := highProbHorizon base.θ base.σ base.ζ base.L Δ ε δ τ_C
    let L_eff := highProbEffectiveLog base.θ base.σ base.ζ base.L Δ ε δ τ_C
    0 < T ∧ 1 - δ ≤ base.μ.real {ω |
        (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖base.gradF (base.x t ω)‖) ≤ ε} ∧
      (T : ℝ) ≤ 2 + highProbComplexityConst *
        (((base.σ ^ 2 * L_eff ^ (2 * base.θ) + base.ζ ^ 2) * base.L * Δ) / ε ^ 4 +
          ((base.σ * L_eff ^ base.θ + base.ζ) * (τ_C : ℝ) * base.L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * base.L * Δ) / ε ^ 2 +
          ((base.σ ^ 2 * L_eff ^ (2 * base.θ) + base.ζ ^ 2) * Real.log (2 / δ)) / ε ^ 2 +
          Real.log (2 / δ)) := by
  have hΔ_nn : 0 ≤ Δ := base.nonneg_of_init_x_tilde_gap_le hΔ
  have hmain := high_prob_convergence_clipped_asgd_of_x_tilde (Ω := Ω) (E := E) (n := n)
    (τ_C := τ_C) base.θ_pos base.σ_pos base.ζ_nonneg base.L_pos hΔ_nn
    (ClippedASGDBase.τ_C_pos base) hε hδ
  dsimp only at hmain ⊢; rcases hmain with ⟨_, _, _, _, _, hT_pos, _, htildeO, hconv⟩
  have hη' : base.η = highProbStepSize base.L
      (highProbClipRadius base.θ base.σ base.ζ base.L Δ ε δ τ_C) ε τ_C := by rw [← hc]; exact hη
  exact ⟨hT_pos, hconv base rfl rfl rfl rfl hc hη' hΔ, htildeO⟩

/-- **Delay-independent high-probability convergence for heterogeneous Clipped ASGD**. -/
theorem high_prob_convergence_heterogeneous
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (run : ClippedASGDRun Ω E n τ_C)
    {Δ ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : ∀ ω, run.f (run.x 0 ω) - run.fStar ≤ Δ)
    (hc : run.c = highProbClipRadius run.θ run.σ run.ζ run.L Δ ε δ τ_C)
    (hη : run.η = highProbStepSize run.L run.c ε τ_C) :
    let T := highProbHorizon run.θ run.σ run.ζ run.L Δ ε δ τ_C
    let L_eff := highProbEffectiveLog run.θ run.σ run.ζ run.L Δ ε δ τ_C
    0 < T ∧ 1 - δ ≤ run.μ.real {ω |
        (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖run.gradF (run.x t ω)‖) ≤ ε} ∧
      (T : ℝ) ≤ 2 + highProbComplexityConst *
        (((run.σ ^ 2 * L_eff ^ (2 * run.θ) + run.ζ ^ 2) * run.L * Δ) / ε ^ 4 +
          ((run.σ * L_eff ^ run.θ + run.ζ) * (τ_C : ℝ) * run.L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * run.L * Δ) / ε ^ 2 +
          ((run.σ ^ 2 * L_eff ^ (2 * run.θ) + run.ζ ^ 2) * Real.log (2 / δ)) / ε ^ 2 +
          Real.log (2 / δ)) :=
  high_prob_convergence_heterogeneous_of_x_tilde run.toClippedASGDBase hε hδ
    (fun ω ↦ by rw [run.x_tilde_zero ω]; exact hΔ ω) hc hη

/-- **Delay-independent high-probability convergence for homogeneous Clipped ASGD
(general $\tilde{x}_0$)** when `base.IsHomogeneous` holds and
$f(\tilde{x}_0(\omega)) - f^\star \le \Delta$. -/
theorem high_prob_convergence_homogeneous_of_x_tilde
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (base : ClippedASGDBase Ω E n τ_C) (hhom : base.IsHomogeneous)
    {Δ ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : ∀ ω, base.f (base.xTilde 0 ω) - base.fStar ≤ Δ)
    (hc : base.c = highProbClipRadius base.θ base.σ 0 base.L Δ ε δ τ_C)
    (hη : base.η = highProbStepSize base.L base.c ε τ_C) :
    let T := highProbHorizon base.θ base.σ 0 base.L Δ ε δ τ_C
    let L_eff := highProbEffectiveLog base.θ base.σ 0 base.L Δ ε δ τ_C
    0 < T ∧ 1 - δ ≤ base.μ.real {ω |
        (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖base.gradF (base.x t ω)‖) ≤ ε} ∧
      (T : ℝ) ≤ 2 + highProbComplexityConst *
        ((base.σ ^ 2 * L_eff ^ (2 * base.θ) * base.L * Δ) / ε ^ 4 +
          (base.σ * L_eff ^ base.θ * (τ_C : ℝ) * base.L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * base.L * Δ) / ε ^ 2 +
          (base.σ ^ 2 * L_eff ^ (2 * base.θ) * Real.log (2 / δ)) / ε ^ 2 +
          Real.log (2 / δ)) := by
  have hζ0 : base.ζ = 0 := (base.isHomogeneous_iff.mp hhom).1
  have hhet := high_prob_convergence_heterogeneous_of_x_tilde base hε hδ hΔ
    (by rw [hζ0]; exact hc) hη
  dsimp only at hhet ⊢; rw [hζ0] at hhet; rcases hhet with ⟨hT_pos, hprob, hbound⟩
  exact ⟨hT_pos, hprob, hbound.trans_eq (by ring)⟩

/-- **Delay-independent high-probability convergence for homogeneous Clipped ASGD**. -/
theorem high_prob_convergence_homogeneous
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (run : ClippedASGDRun Ω E n τ_C) (hhom : run.IsHomogeneous)
    {Δ ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : ∀ ω, run.f (run.x 0 ω) - run.fStar ≤ Δ)
    (hc : run.c = highProbClipRadius run.θ run.σ 0 run.L Δ ε δ τ_C)
    (hη : run.η = highProbStepSize run.L run.c ε τ_C) :
    let T := highProbHorizon run.θ run.σ 0 run.L Δ ε δ τ_C
    let L_eff := highProbEffectiveLog run.θ run.σ 0 run.L Δ ε δ τ_C
    0 < T ∧ 1 - δ ≤ run.μ.real {ω |
        (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖run.gradF (run.x t ω)‖) ≤ ε} ∧
      (T : ℝ) ≤ 2 + highProbComplexityConst *
        ((run.σ ^ 2 * L_eff ^ (2 * run.θ) * run.L * Δ) / ε ^ 4 +
          (run.σ * L_eff ^ run.θ * (τ_C : ℝ) * run.L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * run.L * Δ) / ε ^ 2 +
          (run.σ ^ 2 * L_eff ^ (2 * run.θ) * Real.log (2 / δ)) / ε ^ 2 +
          Real.log (2 / δ)) :=
  high_prob_convergence_homogeneous_of_x_tilde run.toClippedASGDBase
    (run.toClippedASGDBase.isHomogeneous_iff.mpr (run.isHomogeneous_iff.mp hhom)) hε hδ
    (fun ω ↦ by rw [run.x_tilde_zero ω]; exact hΔ ω) hc hη

/-- **High-probability wall-clock time complexity under the fixed computation model**:
for any homogeneous `ClippedASGDRun` on an active worker pool $C \subseteq \mathrm{Fin}\,n$ of
concurrency $|C| = \tau_C$ with $s_i > 0$, homogeneous Clipped ASGD reaches
$\epsilon$-stationarity with probability at least $1 - \delta$ in wall-clock time
$\mathrm{harmonicStepTime}(s, C) \cdot T$, dominating `minibatchStepTime`. -/
theorem high_prob_wall_clock_convergence_homogeneous
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (run : ClippedASGDRun Ω E n τ_C) (hhom : run.IsHomogeneous)
    {s : Fin n → ℝ} {C : Finset (Fin n)} (hC_ne : C.Nonempty)
    (hC_card : #C = τ_C) (hs : ∀ i ∈ C, 0 < s i)
    {Δ ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : ∀ ω, run.f (run.x 0 ω) - run.fStar ≤ Δ)
    (hc : run.c = highProbClipRadius run.θ run.σ 0 run.L Δ ε δ τ_C)
    (hη : run.η = highProbStepSize run.L run.c ε τ_C) :
    let T := highProbHorizon run.θ run.σ 0 run.L Δ ε δ τ_C
    let L_eff := highProbEffectiveLog run.θ run.σ 0 run.L Δ ε δ τ_C
    1 - δ ≤ run.μ.real {ω |
        (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖run.gradF (run.x t ω)‖) ≤ ε} ∧
      harmonicStepTime s C * (T : ℝ) ≤ harmonicStepTime s C *
          (2 + highProbComplexityConst *
            ((run.σ ^ 2 * L_eff ^ (2 * run.θ) * run.L * Δ) / ε ^ 4 +
              (run.σ * L_eff ^ run.θ * (#C : ℝ) * run.L * Δ) / ε ^ 3 +
              ((#C : ℝ) * run.L * Δ) / ε ^ 2 +
              (run.σ ^ 2 * L_eff ^ (2 * run.θ) * Real.log (2 / δ)) / ε ^ 2 +
              Real.log (2 / δ))) ∧
      harmonicStepTime s C * (T : ℝ) ≤ minibatchStepTime s C hC_ne * (T : ℝ) := by
  have hhom_conv := high_prob_convergence_homogeneous run hhom hε hδ hΔ hc hη
  dsimp only at hhom_conv ⊢; rcases hhom_conv with ⟨_, hprob, hT_le⟩
  have hharm_pos : 0 < harmonicStepTime s C := harmonicStepTime_pos hC_ne hs
  have hcard_cast : (#C : ℝ) = (τ_C : ℝ) := by exact_mod_cast hC_card
  refine ⟨hprob, by rw [hcard_cast]; exact mul_le_mul_of_nonneg_left hT_le hharm_pos.le,
    mul_le_mul_of_nonneg_right (harmonicStepTime_le_minibatchStepTime hC_ne hs)
      (Nat.cast_nonneg _)⟩

/-- **Optimal worker-pool selection for high-probability wall-clock complexity**:
when $n \ge 1$ and $s_i > 0$ are known beforehand, there exists a nonempty subset
$C_{\mathrm{opt}} \subseteq \mathrm{Fin}\,n$ minimizing
$\mathrm{harmonicStepTime}(s, C) \cdot T(|C|)$ across all nonempty pools $C$. -/
theorem exists_optimal_worker_pool_high_prob_wall_clock
    {n : ℕ} (hn : 1 ≤ n) {s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    {θ σ L Δ ε δ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (hL : 0 < L) (hΔ : 0 ≤ Δ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C_opt : Finset (Fin n), C_opt.Nonempty ∧
      (∀ C : Finset (Fin n), C.Nonempty →
        harmonicStepTime s C_opt * (highProbHorizon θ σ 0 L Δ ε δ #C_opt : ℝ) ≤
          harmonicStepTime s C * (highProbHorizon θ σ 0 L Δ ε δ #C : ℝ)) ∧
      ∀ C : Finset (Fin n), C.Nonempty →
        let L_eff := highProbEffectiveLog θ σ 0 L Δ ε δ #C
        harmonicStepTime s C_opt * (highProbHorizon θ σ 0 L Δ ε δ #C_opt : ℝ) ≤
          harmonicStepTime s C * (2 + highProbComplexityConst *
              ((σ ^ 2 * L_eff ^ (2 * θ) * L * Δ) / ε ^ 4 +
                (σ * L_eff ^ θ * (#C : ℝ) * L * Δ) / ε ^ 3 + ((#C : ℝ) * L * Δ) / ε ^ 2 +
                (σ ^ 2 * L_eff ^ (2 * θ) * Real.log (2 / δ)) / ε ^ 2 + Real.log (2 / δ))) := by
  let pools : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powerset.filter
    Finset.Nonempty
  have hpools_ne : pools.Nonempty :=
    ⟨{⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩}, by simp [pools]⟩
  let cost : Finset (Fin n) → ℝ := fun C ↦
    harmonicStepTime s C * (highProbHorizon θ σ 0 L Δ ε δ #C : ℝ)
  obtain ⟨C_opt, hC_mem, hC_min⟩ := Finset.exists_min_image pools cost hpools_ne
  have hC_opt_ne : C_opt.Nonempty := (Finset.mem_filter.mp hC_mem).2
  have hmin : ∀ C : Finset (Fin n), C.Nonempty → cost C_opt ≤ cost C := fun C hC_ne ↦
    hC_min C (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ C), hC_ne⟩)
  refine ⟨C_opt, hC_opt_ne, hmin, fun C hC_ne ↦ ?_⟩
  dsimp only
  have hharm_pos : 0 < harmonicStepTime s C := harmonicStepTime_pos hC_ne fun i _ ↦ hs i
  have hT_le := highProbHorizon_le_tildeO hθ hσ le_rfl hL hΔ
    (Finset.Nonempty.card_pos hC_ne) hε hδ
  dsimp only at hT_le
  exact (hmin C hC_ne).trans (mul_le_mul_of_nonneg_left (hT_le.trans_eq (by ring)) hharm_pos.le)

attribute [nolint defsWithUnderscore] highProbComplexityConst highProbLogConst highProbClipLog
  highProbVarianceProxy highProbClipRadiusOf highProbStepSize highProbHorizonOf highProbLogFactor
  highProbClipRadius highProbHorizon highProbEffectiveLog
end Papers.arxiv_2606_13287

end
