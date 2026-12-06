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

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Delay-Independent Convergence in Expectation and Wall-Clock Complexity

This module formalizes the delay-independent convergence guarantees in expectation, explicit
$\widetilde{O}$ oracle iteration complexity bounds, and fixed-computation wall-clock time
complexity bounds for Clipped Asynchronous Stochastic Gradient Descent (Clipped ASGD) under
heavy-tailed sub-Weibull gradient noise from Samuel Erickson and Mikael Johansson, *Clipping Makes
Distributed and Federated Asynchronous SGD Robust to Stragglers* (`arXiv:2606.13287v1`).

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_13287.ClippedASGDRun.ae_one_step_combined_descent_le` and
  `Papers.arxiv_2606_13287.ClippedASGDRun.one_step_combined_expectation_bound`: almost-everywhere
  and unconditional one-step descent bounds combining the small-gradient regime
  $\{\|\nabla f(x_t)\| \le c/2\}$ and the large-gradient regime $\{\|\nabla f(x_t)\| > c/2\}$.
* `Papers.arxiv_2606_13287.expectationRateRHS`,
  `Papers.arxiv_2606_13287.ClippedASGDRun.average_small_and_large_grad_expectation_bound`,
  `Papers.arxiv_2606_13287.ClippedASGDRun.average_expected_grad_norm_le`, and
  `Papers.arxiv_2606_13287.ClippedASGDRun.expectation_convergence_of_rate_le`: telescoped
  finite-horizon expectation rate bound and reduction to $\epsilon$-stationarity under $c \ge
  \epsilon$.
* `Papers.arxiv_2606_13287.expectationLogFactor`,
  `Papers.arxiv_2606_13287.expectationClipRadius`,
  `Papers.arxiv_2606_13287.expectationStepSize`,
  `Papers.arxiv_2606_13287.expectationHorizon`, and
  `Papers.arxiv_2606_13287.expectationComplexityConst`: explicit delay-independent parameter
  schedules preserving sharp scaling as $\sigma, \zeta \to 0$.
* `Papers.arxiv_2606_13287.expectationHorizon_le_tildeO`: explicit $\widetilde{O}$ iteration
  complexity bound
  $$T \le 2 + C_\theta \left(
    \frac{(\sigma^2 L_{\mathrm{log}}^{2\theta} + \zeta^2) L \Delta}{\epsilon^4}
    + \frac{(\sigma L_{\mathrm{log}}^\theta + \zeta) \tau_C L \Delta}{\epsilon^3}
    + \frac{\tau_C L \Delta}{\epsilon^2}\right).$$
* `Papers.arxiv_2606_13287.expectation_convergence_clipped_asgd`,
  `Papers.arxiv_2606_13287.expectation_convergence_heterogeneous`,
  `Papers.arxiv_2606_13287.expectation_convergence_heterogeneous_of_horizon_ge`, and
  `Papers.arxiv_2606_13287.expectation_convergence_homogeneous`: delay-independent
  $\epsilon$-stationarity and $\widetilde{O}$ iteration complexity guarantees in expectation for
  general, heterogeneous, and homogeneous Clipped ASGD.
* `Papers.arxiv_2606_13287.harmonicWallClockBound`,
  `Papers.arxiv_2606_13287.expectation_wall_clock_convergence_homogeneous`, and
  `Papers.arxiv_2606_13287.exists_optimal_worker_subset_wallClockBound`: wall-clock time
  complexity bounds under the fixed worker computation model, comparison with synchronous
  Minibatch SGD, and optimal active-worker subset selection.

## Source correspondence

* Theorem B.4 (`main.tex:1216-1348`): `ClippedASGDRun.ae_one_step_combined_descent_le`,
  `ClippedASGDRun.one_step_combined_expectation_bound`, `expectationRateRHS`,
  `ClippedASGDRun.average_small_and_large_grad_expectation_bound`,
  `ClippedASGDRun.average_expected_grad_norm_le`,
  `ClippedASGDRun.expectation_convergence_of_rate_le`, `expectationLogFactor`,
  `expectationClipRadius`, `expectationStepSize`, `expectationHorizon`,
  `expectationComplexityConst`, `expectationHorizon_le_tildeO`,
  `expectation_convergence_clipped_asgd`, `expectation_convergence_clipped_asgd_of_x_tilde`.
* Theorem 5.1 (`main.tex:702-711`): `expectation_convergence_heterogeneous`,
  `expectation_convergence_heterogeneous_of_x_tilde`.
* Theorem 4.2 (`main.tex:576-585`): `expectation_convergence_homogeneous`,
  `expectation_convergence_homogeneous_of_x_tilde`.
* Remark 4.1 (`main.tex:637-653`): `harmonicWallClockBound`,
  `harmonicStepTime_mul_expectationHorizon_le`,
  `expectation_wall_clock_convergence_homogeneous`,
  `exists_optimal_worker_subset_wallClockBound`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Real
open scoped InnerProductSpace RealInnerProductSpace Gradient ENNReal NNReal Nat Topology

namespace Papers.arxiv_2606_13287

/-! ### Section 1: One-Step Small/Large Gradient Descent Bounds in Expectation -/

namespace ClippedASGDBase

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {n τ_C : ℕ} (run : ClippedASGDBase Ω E n τ_C)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Elementary large-gradient scaling estimates for $\alpha = \mathrm{clipScale}_c(v)$ when
$c / 2 < \|v\|$:
$(c / 2) \|v\| \leq \alpha \|v\|^2$ and $1 / (2\alpha) \leq \|v\| / c$. -/
private theorem largeGrad_clipScale_bounds {c : ℝ} (hc : 0 < c) {v : E} (hv : c / 2 < ‖v‖) :
    (c / 2) * ‖v‖ ≤ clipScale c v * ‖v‖ ^ 2 ∧ 1 / (2 * clipScale c v) ≤ ‖v‖ / c := by
  have hv_pos : 0 < ‖v‖ := (half_pos hc).trans hv
  by_cases hle : ‖v‖ ≤ c
  · rw [clipScale_of_norm_le hle, one_mul, mul_one]
    exact ⟨by rw [sq]; exact mul_le_mul_of_nonneg_right hv.le hv_pos.le,
      by rw [div_le_div_iff₀ two_pos hc]; linarith⟩
  · push Not at hle; rw [clipScale_of_le_norm hc hle.le]
    have hv_ne : ‖v‖ ≠ 0 := hv_pos.ne'; have hc_ne : c ≠ 0 := hc.ne'
    exact ⟨by rw [show (c / ‖v‖) * ‖v‖ ^ 2 = c * ‖v‖ by field_simp]; nlinarith,
      by rw [show 1 / (2 * (c / ‖v‖)) = ‖v‖ / (2 * c) by field_simp,
        div_le_div_iff₀ (by positivity) hc]; nlinarith⟩

/-- Almost-everywhere one-step combined descent inequality across the small-gradient set
$\{\|\nabla f(x_t)\| \leq c/2\}$ and the large-gradient set $\{\|\nabla f(x_t)\| > c/2\}$. -/
theorem ae_one_step_combined_descent_le
    (hη : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L)) (hcζ : 2 * run.ζ < run.c)
    (hc_noise :
      2 * Real.sqrt (8 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) ≤ run.c)
    (t : ℕ) :
    (fun ω ↦ (1 / 8) *
        ((run.smallGradSet t).indicator (fun ω' ↦ ‖run.gradF (run.x t ω')‖ ^ 2) ω +
          (run.largeGradSet t).indicator (fun ω' ↦ run.c * ‖run.gradF (run.x t ω')‖) ω)) ≤ᵐ[run.μ]
      fun ω ↦
        (run.f (run.xTilde t ω) -
            run.μ[(fun ω' ↦ run.f (run.xTilde (t + 1) ω')) | run.ℱ t] ω) / run.η +
          (4 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 2 * run.ζ ^ 2) *
            Real.exp (-((run.c - 2 * run.ζ) / (4 * run.σ)) ^ (1 / run.θ)) +
          run.η * (12 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) * run.L +
          (run.η ^ 2 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2) / 2 +
          (run.η * run.c ^ 2 * run.L) / 2 := by
  have hη_pos := run.η_pos; have hc_pos := run.c_pos; have hL_pos := run.L_pos
  have hθ_pos := run.θ_pos; have hσ_pos := run.σ_pos
  have hgam_pos : 0 < Real.Gamma (2 * run.θ + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hτ1 : (1 : ℝ) ≤ (τ_C : ℝ) := run.one_le_τ_C_cast
  have hηL : run.η * run.L ≤ 1 / 4 := by
    have h1 : 4 * run.L ≤ 4 * (τ_C : ℝ) * run.L := by nlinarith
    have h3 : run.η ≤ 1 / (4 * run.L) := hη.trans (one_div_le_one_div_of_le (by positivity) h1)
    have h4 := mul_le_mul_of_nonneg_right h3 hL_pos.le
    have h5 : (1 / (4 * run.L)) * run.L = 1 / 4 := by have : run.L ≠ 0 := hL_pos.ne'; field_simp
    linarith
  have hc_sq_ge : 4 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 2 * run.ζ ^ 2 ≤ run.c ^ 2 / 8 := by
    have hnn : 0 ≤ 8 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2 := by positivity
    have hsq := pow_le_pow_left₀ (by positivity) hc_noise 2
    rw [mul_pow, Real.sq_sqrt hnn] at hsq; linarith
  filter_upwards [run.condExp_virtual_descent_le t,
    run.smallGrad_mul_norm_condExp_g_sub_clip_grad_sq_le hcζ t, run.condExp_norm_g_sq_le t,
    run.norm_condExp_g_sub_clip_grad_sq_le_unconditional t,
    run.condExp_norm_g_sq_le_c_sq t] with ω hdesc hbias_small hg2_small hbias_large hg2_large
  let G : ℝ := ‖run.gradF (run.x t ω)‖
  let α : ℝ := clipScale run.c (run.gradF (run.x t ω))
  let B : ℝ := ‖run.μ[run.g t | run.ℱ t] ω - clip run.c (run.gradF (run.x t ω))‖ ^ 2
  let V₁ : ℝ := 4 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 2 * run.ζ ^ 2
  let E_exp : ℝ := Real.exp (-((run.c - 2 * run.ζ) / (4 * run.σ)) ^ (1 / run.θ))
  have hterm_exp_nn : 0 ≤ V₁ * E_exp := by dsimp [V₁, E_exp]; positivity
  have hterm_L_nn :
      0 ≤ run.η * (12 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) * run.L := by
    positivity
  have hterm_c_nn : 0 ≤ (run.η * run.c ^ 2 * run.L) / 2 := by positivity
  by_cases hsmall : ω ∈ run.smallGradSet t
  · have hnot_large : ω ∉ run.largeGradSet t := by
      rw [← run.compl_smallGradSet t]; exact not_not.mpr hsmall
    simp only [indicator_of_mem hsmall, indicator_of_notMem hnot_large, add_zero, one_mul]
      at hbias_small ⊢
    have hα1 : α = 1 := run.clipScale_grad_eq_one_of_mem_smallGradSet hsmall
    change run.μ[(fun ω' ↦ run.f (run.xTilde (t + 1) ω')) | run.ℱ t] ω - run.f (run.xTilde t ω) ≤
      -(run.η * α / 2) * G ^ 2 + (run.η / (2 * α)) * B +
        (run.η ^ 2 * run.L / 2) * (run.η * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L +
          run.μ[(fun ω' ↦ ‖run.g t ω'‖ ^ 2) | run.ℱ t] ω) at hdesc
    rw [hα1, mul_one, mul_one] at hdesc
    have hB_le : (run.η / 2) * B ≤ run.η * V₁ * E_exp :=
      (mul_le_mul_of_nonneg_left hbias_small (by positivity : 0 ≤ run.η / 2)).trans_eq
        (by dsimp [V₁, E_exp]; ring)
    have hg2_le :
        (run.η ^ 2 * run.L / 2) * (run.η * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L +
            run.μ[(fun ω' ↦ ‖run.g t ω'‖ ^ 2) | run.ℱ t] ω) ≤
          (run.η ^ 3 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2) / 2 +
            run.η ^ 2 * (12 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) * run.L +
            run.η ^ 2 * run.L * G ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hg2_small (by positivity : 0 ≤ run.η ^ 2 * run.L / 2)
      dsimp [G]; linarith
    have hG_coeff : (1 / 8) * run.η * G ^ 2 ≤ (run.η / 2 - run.η ^ 2 * run.L) * G ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [hηL]) (sq_nonneg G)
    have hcomb : (1 / 8) * run.η * G ^ 2 ≤
        (run.f (run.xTilde t ω) -
            run.μ[(fun ω' ↦ run.f (run.xTilde (t + 1) ω')) | run.ℱ t] ω) +
          run.η * V₁ * E_exp +
          run.η ^ 2 * (12 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) * run.L +
          (run.η ^ 3 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2) / 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right hcomb hη_pos.le
    have hη_ne : run.η ≠ 0 := hη_pos.ne'
    rw [show ((1 / 8) * run.η * G ^ 2) / run.η = (1 / 8) * G ^ 2 by field_simp,
      show ((run.f (run.xTilde t ω) -
            run.μ[(fun ω' ↦ run.f (run.xTilde (t + 1) ω')) | run.ℱ t] ω) +
          run.η * V₁ * E_exp +
          run.η ^ 2 * (12 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) * run.L +
          (run.η ^ 3 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2) / 2) / run.η =
        (run.f (run.xTilde t ω) -
            run.μ[(fun ω' ↦ run.f (run.xTilde (t + 1) ω')) | run.ℱ t] ω) / run.η +
          V₁ * E_exp +
          run.η * (12 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) * run.L +
          (run.η ^ 2 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2) / 2 by field_simp] at hdiv
    dsimp [G, V₁, E_exp] at hdiv; linarith
  · have hlarge : ω ∈ run.largeGradSet t := by rw [← run.compl_smallGradSet t]; exact hsmall
    simp only [indicator_of_notMem hsmall, indicator_of_mem hlarge, zero_add]
    obtain ⟨hαG2, hinv_α⟩ := largeGrad_clipScale_bounds hc_pos (run.mem_largeGradSet_iff.mp hlarge)
    change run.μ[(fun ω' ↦ run.f (run.xTilde (t + 1) ω')) | run.ℱ t] ω - run.f (run.xTilde t ω) ≤
      -(run.η * α / 2) * G ^ 2 + (run.η / (2 * α)) * B +
        (run.η ^ 2 * run.L / 2) * (run.η * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L +
          run.μ[(fun ω' ↦ ‖run.g t ω'‖ ^ 2) | run.ℱ t] ω) at hdesc
    have h1 : -(run.η * α / 2) * G ^ 2 ≤ -(run.η * run.c / 4) * G := by
      linarith [mul_le_mul_of_nonneg_left hαG2 (by positivity : 0 ≤ run.η / 2)]
    have h2 : (run.η / (2 * α)) * B ≤ (run.η * run.c / 8) * G := by
      have ha : run.η / (2 * α) ≤ run.η * (G / run.c) := by
        simpa only [div_eq_mul_inv, one_mul, mul_assoc] using
          mul_le_mul_of_nonneg_left hinv_α hη_pos.le
      refine (mul_le_mul ha (hbias_large.trans hc_sq_ge) (sq_nonneg _) (by positivity)).trans_eq ?_
      have : run.c ≠ 0 := hc_pos.ne'; field_simp
    have h3 : (run.η ^ 2 * run.L / 2) * (run.η * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L +
          run.μ[(fun ω' ↦ ‖run.g t ω'‖ ^ 2) | run.ℱ t] ω) ≤
        (run.η ^ 3 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2) / 2 +
          (run.η ^ 2 * run.c ^ 2 * run.L) / 2 := by
      linarith [mul_le_mul_of_nonneg_left hg2_large (by positivity : 0 ≤ run.η ^ 2 * run.L / 2)]
    have hcomb : (1 / 8) * run.η * (run.c * G) ≤
        (run.f (run.xTilde t ω) -
            run.μ[(fun ω' ↦ run.f (run.xTilde (t + 1) ω')) | run.ℱ t] ω) +
          (run.η ^ 3 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2) / 2 +
          (run.η ^ 2 * run.c ^ 2 * run.L) / 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right hcomb hη_pos.le
    have hη_ne : run.η ≠ 0 := hη_pos.ne'
    rw [show ((1 / 8) * run.η * (run.c * G)) / run.η = (1 / 8) * (run.c * G) by field_simp,
      show ((run.f (run.xTilde t ω) -
            run.μ[(fun ω' ↦ run.f (run.xTilde (t + 1) ω')) | run.ℱ t] ω) +
          (run.η ^ 3 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2) / 2 +
          (run.η ^ 2 * run.c ^ 2 * run.L) / 2) / run.η =
        (run.f (run.xTilde t ω) -
            run.μ[(fun ω' ↦ run.f (run.xTilde (t + 1) ω')) | run.ℱ t] ω) / run.η +
          (run.η ^ 2 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2) / 2 +
          (run.η * run.c ^ 2 * run.L) / 2 by field_simp] at hdiv
    dsimp [G] at hdiv; linarith [hterm_exp_nn, hterm_L_nn]

/-- Integrability of $\mathbf{1}\{\|\nabla f(x_t)\| \le c/2\} \|\nabla f(x_t)\|^2$. -/
theorem integrable_smallGrad_norm_grad_sq (t : ℕ) :
    Integrable ((run.smallGradSet t).indicator (fun ω ↦ ‖run.gradF (run.x t ω)‖ ^ 2)) run.μ :=
  (run.integrable_norm_grad_x_sq t).indicator (run.ℱ.le t _ (run.measurableSet_smallGradSet t))

/-- Integrability of $\mathbf{1}\{\|\nabla f(x_t)\| \le c/2\} \|\nabla f(x_t)\|$. -/
theorem integrable_smallGrad_norm_grad (t : ℕ) :
    Integrable ((run.smallGradSet t).indicator (fun ω ↦ ‖run.gradF (run.x t ω)‖)) run.μ :=
  (run.integrable_grad_x t).norm.indicator (run.ℱ.le t _ (run.measurableSet_smallGradSet t))

/-- Integrability of $\mathbf{1}\{\|\nabla f(x_t)\| > c/2\} \|\nabla f(x_t)\|$. -/
theorem integrable_largeGrad_norm_grad (t : ℕ) :
    Integrable ((run.largeGradSet t).indicator (fun ω ↦ ‖run.gradF (run.x t ω)‖)) run.μ :=
  (run.integrable_grad_x t).norm.indicator (run.ℱ.le t _ (run.measurableSet_largeGradSet t))

/-- Integrability of $\mathbf{1}\{\|\nabla f(x_t)\| > c/2\} c \|\nabla f(x_t)\|$. -/
theorem integrable_largeGrad_c_mul_norm_grad (t : ℕ) :
    Integrable ((run.largeGradSet t).indicator (fun ω ↦ run.c * ‖run.gradF (run.x t ω)‖)) run.μ :=
  ((run.integrable_grad_x t).norm.const_mul run.c).indicator
    (run.ℱ.le t _ (run.measurableSet_largeGradSet t))

/-- **One-step unconditional expectation bound combining the small-gradient and large-gradient
regimes**:
when $\eta \leq 1 / (4 \tau_C L)$, $2\zeta < c$, and
$c \geq 2\sqrt{8\sigma^2 \Gamma(2\theta + 1) + 4\zeta^2}$,
$$\frac{1}{8}\,\mathbb{E}\bigl[\mathbf{1}\{\|\nabla f(x_t)\| \leq c/2\}\|\nabla f(x_t)\|^2 +
\mathbf{1}\{\|\nabla f(x_t)\| > c/2\} c\|\nabla f(x_t)\|\bigr] \leq
\frac{\mathbb{E}[f(\tilde{x}_t)] - \mathbb{E}[f(\tilde{x}_{t+1})]}{\eta} + \dots$$ -/
theorem one_step_combined_expectation_bound
    (hη : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L)) (hcζ : 2 * run.ζ < run.c)
    (hc_noise :
      2 * Real.sqrt (8 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) ≤ run.c)
    (t : ℕ) :
    (1 / 8) *
        (∫ ω, ((run.smallGradSet t).indicator (fun ω' ↦ ‖run.gradF (run.x t ω')‖ ^ 2) ω +
            (run.largeGradSet t).indicator
              (fun ω' ↦ run.c * ‖run.gradF (run.x t ω')‖) ω) ∂run.μ) ≤
      ((∫ ω, run.f (run.xTilde t ω) ∂run.μ) -
          (∫ ω, run.f (run.xTilde (t + 1) ω) ∂run.μ)) / run.η +
        (4 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 2 * run.ζ ^ 2) *
          Real.exp (-((run.c - 2 * run.ζ) / (4 * run.σ)) ^ (1 / run.θ)) +
        run.η * (12 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) * run.L +
        (run.η ^ 2 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2) / 2 +
        (run.η * run.c ^ 2 * run.L) / 2 := by
  let C_err : ℝ :=
    (4 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 2 * run.ζ ^ 2) *
        Real.exp (-((run.c - 2 * run.ζ) / (4 * run.σ)) ^ (1 / run.θ)) +
      run.η * (12 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) * run.L +
      (run.η ^ 2 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2) / 2 + (run.η * run.c ^ 2 * run.L) / 2
  have hlhs_int : Integrable (fun ω ↦ (1 / 8) *
      ((run.smallGradSet t).indicator (fun ω' ↦ ‖run.gradF (run.x t ω')‖ ^ 2) ω +
        (run.largeGradSet t).indicator
          (fun ω' ↦ run.c * ‖run.gradF (run.x t ω')‖) ω)) run.μ :=
    ((run.integrable_smallGrad_norm_grad_sq t).add
      (run.integrable_largeGrad_c_mul_norm_grad t)).const_mul (1 / 8)
  have hdiff_int : Integrable (fun ω ↦ (run.f (run.xTilde t ω) -
      run.μ[(fun ω' ↦ run.f (run.xTilde (t + 1) ω')) | run.ℱ t] ω) / run.η) run.μ :=
    ((run.integrable_f_x_tilde t).sub integrable_condExp).div_const run.η
  have hrhs_int : Integrable (fun ω ↦ (run.f (run.xTilde t ω) -
      run.μ[(fun ω' ↦ run.f (run.xTilde (t + 1) ω')) | run.ℱ t] ω) / run.η + C_err) run.μ :=
    hdiff_int.add (integrable_const C_err)
  have hae : (fun ω ↦ (1 / 8) *
      ((run.smallGradSet t).indicator (fun ω' ↦ ‖run.gradF (run.x t ω')‖ ^ 2) ω +
        (run.largeGradSet t).indicator
          (fun ω' ↦ run.c * ‖run.gradF (run.x t ω')‖) ω)) ≤ᵐ[run.μ]
      fun ω ↦ (run.f (run.xTilde t ω) -
        run.μ[(fun ω' ↦ run.f (run.xTilde (t + 1) ω')) | run.ℱ t] ω) / run.η + C_err := by
    filter_upwards [run.ae_one_step_combined_descent_le hη hcζ hc_noise t] with ω hω
    dsimp [C_err]; linarith
  have hint_le := integral_mono_ae hlhs_int hrhs_int hae
  rw [integral_const_mul, integral_add hdiff_int (integrable_const C_err), integral_div,
    integral_sub (run.integrable_f_x_tilde t) integrable_condExp,
    integral_condExp (run.ℱ.le t), integral_const, probReal_univ, one_smul] at hint_le
  dsimp [C_err] at hint_le; linarith

end ClippedASGDBase

namespace ClippedASGDRun

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {n τ_C : ℕ} (run : ClippedASGDRun Ω E n τ_C)

theorem ae_one_step_combined_descent_le
    (hη : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L)) (hcζ : 2 * run.ζ < run.c)
    (hc_noise :
      2 * Real.sqrt (8 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) ≤ run.c)
    (t : ℕ) :
    ∀ᵐ ω ∂run.μ,
      (1 / 8 : ℝ) *
        ((run.toClippedASGDBase.smallGradSet t).indicator
            (fun ω' ↦ ‖run.gradF (run.x t ω')‖ ^ 2) ω +
          (run.toClippedASGDBase.largeGradSet t).indicator
            (fun ω' ↦ run.c * ‖run.gradF (run.x t ω')‖) ω) ≤
      (run.f (run.xTilde t ω) -
        run.μ[(fun ω' ↦ run.f (run.xTilde (t + 1) ω')) | run.ℱ t] ω) / run.η +
        (4 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 2 * run.ζ ^ 2) *
          Real.exp (-((run.c - 2 * run.ζ) / (4 * run.σ)) ^ (1 / run.θ)) +
        run.η * (12 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) * run.L +
        (run.η ^ 2 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2) / 2 +
        (run.η * run.c ^ 2 * run.L) / 2 :=
  run.toClippedASGDBase.ae_one_step_combined_descent_le hη hcζ hc_noise t

theorem one_step_combined_expectation_bound
    (hη : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L)) (hcζ : 2 * run.ζ < run.c)
    (hc_noise :
      2 * Real.sqrt (8 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) ≤ run.c)
    (t : ℕ) :
    (1 / 8 : ℝ) *
        (∫ ω, ((run.toClippedASGDBase.smallGradSet t).indicator
              (fun ω' ↦ ‖run.gradF (run.x t ω')‖ ^ 2) ω +
            (run.toClippedASGDBase.largeGradSet t).indicator
              (fun ω' ↦ run.c * ‖run.gradF (run.x t ω')‖) ω) ∂run.μ) ≤
      ((∫ ω, run.f (run.xTilde t ω) ∂run.μ) -
        (∫ ω, run.f (run.xTilde (t + 1) ω) ∂run.μ)) / run.η +
        (4 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 2 * run.ζ ^ 2) *
          Real.exp (-((run.c - 2 * run.ζ) / (4 * run.σ)) ^ (1 / run.θ)) +
        run.η * (12 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) * run.L +
        (run.η ^ 2 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2) / 2 +
        (run.η * run.c ^ 2 * run.L) / 2 :=
  run.toClippedASGDBase.one_step_combined_expectation_bound hη hcζ hc_noise t

end ClippedASGDRun

/-! ### Section 2: Finite-Horizon Telescoped Rate Expression and Averaging Bounds -/

/-- The five-term upper-bound rate expression $R$ governing convergence in expectation:
$$R = \frac{\Delta}{\eta T}
+ \bigl(4\sigma^2 \Gamma(2\theta + 1) + 2\zeta^2\bigr)
  \exp\bigl(-((c - 2\zeta)/(4\sigma))^{1/\theta}\bigr)
+ \eta\bigl(12\sigma^2 \Gamma(2\theta + 1) + 4\zeta^2\bigr) L
+ \frac{\eta^2 c^2 \tau_C^2 L^2}{2} + \frac{\eta c^2 L}{2}.$$ -/
@[nolint defsWithUnderscore]
def expectationRateRHS (σ ζ θ c η L Δ : ℝ) (τ_C T : ℕ) : ℝ :=
  Δ / (η * (T : ℝ)) +
    (4 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 2 * ζ ^ 2) *
      Real.exp (-((c - 2 * ζ) / (4 * σ)) ^ (1 / θ)) +
    η * (12 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 4 * ζ ^ 2) * L +
    (η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η * c ^ 2 * L) / 2

/-- Unapplied definitional expansion of `expectationRateRHS`. -/
theorem expectationRateRHS_def :
    expectationRateRHS = fun (σ ζ θ c η L Δ : ℝ) (τ_C T : ℕ) ↦
      Δ / (η * (T : ℝ)) +
        (4 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 2 * ζ ^ 2) *
          Real.exp (-((c - 2 * ζ) / (4 * σ)) ^ (1 / θ)) +
        η * (12 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 4 * ζ ^ 2) * L +
        (η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η * c ^ 2 * L) / 2 := by rfl

/-- Pointwise evaluation formula for `expectationRateRHS`. -/
theorem expectationRateRHS_apply (σ ζ θ c η L Δ : ℝ) (τ_C T : ℕ) :
    expectationRateRHS σ ζ θ c η L Δ τ_C T =
      Δ / (η * (T : ℝ)) +
        (4 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 2 * ζ ^ 2) *
          Real.exp (-((c - 2 * ζ) / (4 * σ)) ^ (1 / θ)) +
        η * (12 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 4 * ζ ^ 2) * L +
        (η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η * c ^ 2 * L) / 2 := by rfl

/-- Antitonicity of `expectationRateRHS` in the positive iteration horizon $T$ when $\Delta \ge 0$
and $\eta > 0$. -/
theorem expectationRateRHS_anti_horizon {σ ζ θ c η L Δ : ℝ} {τ_C T₁ T₂ : ℕ}
    (hΔ : 0 ≤ Δ) (hη : 0 < η) (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    expectationRateRHS σ ζ θ c η L Δ τ_C T₂ ≤ expectationRateRHS σ ζ θ c η L Δ τ_C T₁ := by
  simp only [expectationRateRHS_apply]
  have hT₁_pos : (0 : ℝ) < (T₁ : ℝ) := Nat.cast_pos.mpr hT₁
  have hT_le : (T₁ : ℝ) ≤ (T₂ : ℝ) := Nat.cast_le.mpr hT
  have hdiv : Δ / (η * (T₂ : ℝ)) ≤ Δ / (η * (T₁ : ℝ)) :=
    div_le_div_of_nonneg_left hΔ (by positivity) (mul_le_mul_of_nonneg_left hT_le hη.le)
  linarith

namespace ClippedASGDBase

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {n τ_C : ℕ} (run : ClippedASGDBase Ω E n τ_C)

/-- **Telescoped finite-horizon combined expectation bound (general $\tilde{x}_0$)**:
averaging `one_step_combined_expectation_bound` over $t \in \{0, \dots, T - 1\}$ with $T > 0$ and
$\mathbb{E}[f(\tilde{x}_0)] - f^\star \leq \Delta$ bounds the average expected small/large
gradient moment by $8 R$. -/
theorem average_small_and_large_grad_expectation_bound_of_x_tilde
    {T : ℕ} (hT : 0 < T) {Δ : ℝ}
    (hΔ : (∫ ω, run.f (run.xTilde 0 ω) ∂run.μ) - run.fStar ≤ Δ)
    (hη : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L)) (hcζ : 2 * run.ζ < run.c)
    (hc_noise :
      2 * Real.sqrt (8 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) ≤ run.c) :
    (1 / (T : ℝ)) *
        ∑ t ∈ Finset.range T,
          (∫ ω, ((run.smallGradSet t).indicator (fun ω' ↦ ‖run.gradF (run.x t ω')‖ ^ 2) ω +
              (run.largeGradSet t).indicator
                (fun ω' ↦ run.c * ‖run.gradF (run.x t ω')‖) ω) ∂run.μ) ≤
      8 * expectationRateRHS run.σ run.ζ run.θ run.c run.η run.L Δ τ_C T := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hη_pos : 0 < run.η := run.η_pos
  let C_err : ℝ :=
    (4 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 2 * run.ζ ^ 2) *
        Real.exp (-((run.c - 2 * run.ζ) / (4 * run.σ)) ^ (1 / run.θ)) +
      run.η * (12 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) * run.L +
      (run.η ^ 2 * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L ^ 2) / 2 + (run.η * run.c ^ 2 * run.L) / 2
  let M_t : ℕ → ℝ := fun t ↦
    ∫ ω, ((run.smallGradSet t).indicator (fun ω' ↦ ‖run.gradF (run.x t ω')‖ ^ 2) ω +
      (run.largeGradSet t).indicator (fun ω' ↦ run.c * ‖run.gradF (run.x t ω')‖) ω) ∂run.μ
  let Ef : ℕ → ℝ := fun t ↦ ∫ ω, run.f (run.xTilde t ω) ∂run.μ
  have hstep (t : ℕ) : M_t t ≤ 8 * ((Ef t - Ef (t + 1)) / run.η + C_err) := by
    have h1 := run.one_step_combined_expectation_bound hη hcζ hc_noise t
    dsimp [M_t, Ef, C_err] at h1 ⊢; linarith
  have hsum_le : ∑ t ∈ Finset.range T, M_t t ≤
      ∑ t ∈ Finset.range T, 8 * ((Ef t - Ef (t + 1)) / run.η + C_err) :=
    Finset.sum_le_sum fun t _ ↦ hstep t
  have htele : ∑ t ∈ Finset.range T, ((Ef t - Ef (t + 1)) / run.η + C_err) =
      (Ef 0 - Ef T) / run.η + (T : ℝ) * C_err := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_range_sub' Ef T,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hEfT : run.fStar ≤ Ef T := by
    rw [show run.fStar = ∫ _ : Ω, run.fStar ∂run.μ by
      rw [integral_const, probReal_univ, one_smul]]
    exact integral_mono (integrable_const _) (run.integrable_f_x_tilde T)
      fun ω ↦ run.smooth.f_star_le (run.xTilde T ω)
  have hdiff_le : (Ef 0 - Ef T) / run.η ≤ Δ / run.η :=
    div_le_div_of_nonneg_right (by dsimp [Ef] at *; linarith [hEfT, hΔ]) hη_pos.le
  rw [← Finset.mul_sum, htele] at hsum_le
  have havg := mul_le_mul_of_nonneg_left
    (hsum_le.trans (mul_le_mul_of_nonneg_left (add_le_add_left hdiff_le _) (by positivity)))
    (by positivity : 0 ≤ 1 / (T : ℝ))
  refine havg.trans_eq ?_
  rw [expectationRateRHS_apply]; dsimp [C_err]
  have : (T : ℝ) ≠ 0 := hT_pos.ne'; have : run.η ≠ 0 := hη_pos.ne'
  field_simp; ring

/-- **Finite-horizon average expected gradient norm bound (general $\tilde{x}_0$)**:
when $\mathbb{E}[f(\tilde{x}_0)] - f^\star \leq \Delta$, $\eta \leq 1 / (4 \tau_C L)$,
$2\zeta < c$, and $c \geq 2\sqrt{8\sigma^2 \Gamma(2\theta + 1) + 4\zeta^2}$,
$$\frac{1}{T}\sum_{t=0}^{T-1}\mathbb{E}[\|\nabla f(x_t)\|] \leq
\sqrt{8R} + \frac{8R}{c}.$$ -/
theorem average_expected_grad_norm_le_of_x_tilde
    {T : ℕ} (hT : 0 < T) {Δ : ℝ}
    (hΔ : (∫ ω, run.f (run.xTilde 0 ω) ∂run.μ) - run.fStar ≤ Δ)
    (hη : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L)) (hcζ : 2 * run.ζ < run.c)
    (hc_noise :
      2 * Real.sqrt (8 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) ≤ run.c) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖run.gradF (run.x t ω)‖ ∂run.μ ≤
      Real.sqrt (8 * expectationRateRHS run.σ run.ζ run.θ run.c run.η run.L Δ τ_C T) +
        (8 * expectationRateRHS run.σ run.ζ run.θ run.c run.η run.L Δ τ_C T) / run.c := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hc_pos : 0 < run.c := run.c_pos
  let B : ℝ := 8 * expectationRateRHS run.σ run.ζ run.θ run.c run.η run.L Δ τ_C T
  let S : ℕ → Ω → ℝ := fun t ↦ (run.smallGradSet t).indicator (fun ω ↦ ‖run.gradF (run.x t ω)‖)
  let L_ind : ℕ → Ω → ℝ :=
    fun t ↦ (run.largeGradSet t).indicator (fun ω ↦ ‖run.gradF (run.x t ω)‖)
  have hS_sq_eq (t : ℕ) : (fun ω ↦ (S t ω) ^ 2) =
      (run.smallGradSet t).indicator (fun ω ↦ ‖run.gradF (run.x t ω)‖ ^ 2) := by
    funext ω; dsimp [S]; by_cases hω : ω ∈ run.smallGradSet t <;> simp [hω]
  have hL_c_eq (t : ℕ) : (fun ω ↦ run.c * L_ind t ω) =
      (run.largeGradSet t).indicator (fun ω ↦ run.c * ‖run.gradF (run.x t ω)‖) := by
    funext ω; dsimp [L_ind]; by_cases hω : ω ∈ run.largeGradSet t <;> simp [hω]
  have hcomb : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ((∫ ω, (S t ω) ^ 2 ∂run.μ) + run.c * (∫ ω, L_ind t ω ∂run.μ)) ≤ B := by
    have h1 := run.average_small_and_large_grad_expectation_bound_of_x_tilde hT hΔ hη hcζ hc_noise
    have h2 (t : ℕ) : (∫ ω, (S t ω) ^ 2 ∂run.μ) + run.c * (∫ ω, L_ind t ω ∂run.μ) =
        ∫ ω, ((run.smallGradSet t).indicator (fun ω' ↦ ‖run.gradF (run.x t ω')‖ ^ 2) ω +
          (run.largeGradSet t).indicator
            (fun ω' ↦ run.c * ‖run.gradF (run.x t ω')‖) ω) ∂run.μ := by
      rw [integral_add (run.integrable_smallGrad_norm_grad_sq t)
        (run.integrable_largeGrad_c_mul_norm_grad t), ← hS_sq_eq t, ← hL_c_eq t,
        integral_const_mul]
    simpa only [h2] using h1
  have hS_nn (t : ℕ) : 0 ≤ ∫ ω, (S t ω) ^ 2 ∂run.μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hL_nn (t : ℕ) : 0 ≤ ∫ ω, L_ind t ω ∂run.μ :=
    integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
  have hS_avg_le : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, (S t ω) ^ 2 ∂run.μ ≤ B := by
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)).trans hcomb
    linarith [mul_nonneg hc_pos.le (hL_nn t)]
  have hL_avg_le : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, L_ind t ω ∂run.μ ≤ B / run.c := by
    have hmul : run.c * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, L_ind t ω ∂run.μ) ≤ B := by
      rw [← mul_left_comm (1 / (T : ℝ)), Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)).trans hcomb
      linarith [hS_nn t]
    exact (le_div_iff₀' hc_pos).mpr hmul
  let M : ℝ := (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, S t ω ∂run.μ
  have hM_sq_le : M ^ 2 ≤ B := by
    have hpt_sq (t : ℕ) (ω : Ω) : 2 * M * S t ω - M ^ 2 ≤ (S t ω) ^ 2 := by
      linarith [sq_nonneg (S t ω - M)]
    have hint_sq (t : ℕ) : 2 * M * (∫ ω, S t ω ∂run.μ) - M ^ 2 ≤ ∫ ω, (S t ω) ^ 2 ∂run.μ := by
      have hS_int : Integrable (S t) run.μ := run.integrable_smallGrad_norm_grad t
      have hsub_int : Integrable (fun ω ↦ 2 * M * S t ω - M ^ 2) run.μ :=
        (hS_int.const_mul (2 * M)).sub (integrable_const (M ^ 2))
      have hS2_int : Integrable (fun ω ↦ (S t ω) ^ 2) run.μ := by
        rw [hS_sq_eq t]; exact run.integrable_smallGrad_norm_grad_sq t
      have h1 := integral_mono hsub_int hS2_int (hpt_sq t)
      rwa [integral_sub (hS_int.const_mul (2 * M)) (integrable_const (M ^ 2)),
        integral_const_mul, integral_const, probReal_univ, one_smul] at h1
    have hsum := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hint_sq t)
      (by positivity : 0 ≤ 1 / (T : ℝ))
    have hlhs :
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (2 * M * (∫ ω, S t ω ∂run.μ) - M ^ 2) = M ^ 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      dsimp [M]; have : (T : ℝ) ≠ 0 := hT_pos.ne'; field_simp; ring
    rw [hlhs] at hsum; exact hsum.trans hS_avg_le
  have hM_le : M ≤ Real.sqrt B := Real.le_sqrt_of_sq_le hM_sq_le
  have hdecomp :
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖run.gradF (run.x t ω)‖ ∂run.μ =
        M + (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, L_ind t ω ∂run.μ := by
    have hpt (t : ℕ) : (fun ω ↦ ‖run.gradF (run.x t ω)‖) = fun ω ↦ S t ω + L_ind t ω := by
      funext ω; dsimp [S, L_ind]
      by_cases hω : ω ∈ run.smallGradSet t
      · have hnot : ω ∉ run.largeGradSet t := by
          rw [← run.compl_smallGradSet t]; exact not_not.mpr hω
        simp [indicator_of_mem hω, indicator_of_notMem hnot]
      · have hmem : ω ∈ run.largeGradSet t := by rw [← run.compl_smallGradSet t]; exact hω
        simp [indicator_of_notMem hω, indicator_of_mem hmem]
    have hint (t : ℕ) : (∫ ω, ‖run.gradF (run.x t ω)‖ ∂run.μ) =
        (∫ ω, S t ω ∂run.μ) + (∫ ω, L_ind t ω ∂run.μ) := by
      rw [hpt t, integral_add (run.integrable_smallGrad_norm_grad t)
        (run.integrable_largeGrad_norm_grad t)]
    simp_rw [hint, Finset.sum_add_distrib, mul_add]; rfl
  rw [hdecomp]; linarith

/-- **$\epsilon$-stationarity in expectation from a rate bound $R \leq \epsilon^2 / 32$
(general $\tilde{x}_0$)**: when $\mathbb{E}[f(\tilde{x}_0)] - f^\star \leq \Delta$,
$0 < \epsilon \leq c$, and $R \leq \epsilon^2 / 32$,
$\frac{1}{T}\sum_{t=0}^{T-1}\mathbb{E}[\|\nabla f(x_t)\|] \leq \epsilon$. -/
theorem expectation_convergence_of_rate_le_of_x_tilde
    {T : ℕ} (hT : 0 < T) {Δ ε : ℝ} (hε_pos : 0 < ε)
    (hΔ : (∫ ω, run.f (run.xTilde 0 ω) ∂run.μ) - run.fStar ≤ Δ)
    (hη : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L))
    (hcε : ε ≤ run.c) (hcζ : 2 * run.ζ < run.c)
    (hc_noise :
      2 * Real.sqrt (8 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) ≤ run.c)
    (hR : expectationRateRHS run.σ run.ζ run.θ run.c run.η run.L Δ τ_C T ≤ ε ^ 2 / 32) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖run.gradF (run.x t ω)‖ ∂run.μ ≤ ε := by
  have havg := run.average_expected_grad_norm_le_of_x_tilde hT hΔ hη hcζ hc_noise
  let R := expectationRateRHS run.σ run.ζ run.θ run.c run.η run.L Δ τ_C T
  have h8R : 8 * R ≤ (ε / 2) ^ 2 := by dsimp [R]; linarith
  have hsqrt : Real.sqrt (8 * R) ≤ ε / 2 := (Real.sqrt_le_left (by positivity)).mpr h8R
  have hdiv : (8 * R) / run.c ≤ ε / 2 := by
    by_cases hR_nn : 0 ≤ 8 * R
    · have h1 : (8 * R) / run.c ≤ (8 * R) / ε :=
        div_le_div_of_nonneg_left hR_nn hε_pos hcε
      have h2 : (8 * R) / ε ≤ ((ε / 2) ^ 2) / ε :=
        div_le_div_of_nonneg_right h8R hε_pos.le
      have h3 : ((ε / 2) ^ 2) / ε = ε / 4 := by
        have : ε ≠ 0 := hε_pos.ne'; field_simp; ring
      linarith
    · push Not at hR_nn
      linarith [div_nonpos_of_nonpos_of_nonneg hR_nn.le run.c_nonneg]
  linarith

end ClippedASGDBase

namespace ClippedASGDRun

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {n τ_C : ℕ} (run : ClippedASGDRun Ω E n τ_C)

private theorem init_x_tilde_gap_le {Δ : ℝ}
    (hΔ : (∫ ω, run.f (run.x 0 ω) ∂run.μ) - run.fStar ≤ Δ) :
    (∫ ω, run.f (run.xTilde 0 ω) ∂run.μ) - run.fStar ≤ Δ := by
  simpa only [run.x_tilde_zero] using hΔ

/-- **Telescoped finite-horizon combined expectation bound**:
averaging `one_step_combined_expectation_bound` over $t \in \{0, \dots, T - 1\}$ with $T > 0$ and
$\mathbb{E}[f(x_0)] - f^\star \leq \Delta$ bounds the average expected small/large gradient moment
by $8 R$. -/
theorem average_small_and_large_grad_expectation_bound
    {T : ℕ} (hT : 0 < T) {Δ : ℝ}
    (hΔ : (∫ ω, run.f (run.x 0 ω) ∂run.μ) - run.fStar ≤ Δ)
    (hη : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L)) (hcζ : 2 * run.ζ < run.c)
    (hc_noise :
      2 * Real.sqrt (8 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) ≤ run.c) :
    (1 / (T : ℝ)) *
        ∑ t ∈ Finset.range T,
          (∫ ω, ((run.toClippedASGDBase.smallGradSet t).indicator
              (fun ω' ↦ ‖run.gradF (run.x t ω')‖ ^ 2) ω +
            (run.toClippedASGDBase.largeGradSet t).indicator
              (fun ω' ↦ run.c * ‖run.gradF (run.x t ω')‖) ω) ∂run.μ) ≤
      8 * expectationRateRHS run.σ run.ζ run.θ run.c run.η run.L Δ τ_C T :=
  run.toClippedASGDBase.average_small_and_large_grad_expectation_bound_of_x_tilde
    hT (run.init_x_tilde_gap_le hΔ) hη hcζ hc_noise

/-- **Finite-horizon average expected gradient norm bound**:
when $\eta \leq 1 / (4 \tau_C L)$, $2\zeta < c$, and
$c \geq 2\sqrt{8\sigma^2 \Gamma(2\theta + 1) + 4\zeta^2}$,
$$\frac{1}{T}\sum_{t=0}^{T-1}\mathbb{E}[\|\nabla f(x_t)\|] \leq
\sqrt{8R} + \frac{8R}{c}.$$ -/
theorem average_expected_grad_norm_le
    {T : ℕ} (hT : 0 < T) {Δ : ℝ}
    (hΔ : (∫ ω, run.f (run.x 0 ω) ∂run.μ) - run.fStar ≤ Δ)
    (hη : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L)) (hcζ : 2 * run.ζ < run.c)
    (hc_noise :
      2 * Real.sqrt (8 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) ≤ run.c) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖run.gradF (run.x t ω)‖ ∂run.μ ≤
      Real.sqrt (8 * expectationRateRHS run.σ run.ζ run.θ run.c run.η run.L Δ τ_C T) +
        (8 * expectationRateRHS run.σ run.ζ run.θ run.c run.η run.L Δ τ_C T) / run.c :=
  run.toClippedASGDBase.average_expected_grad_norm_le_of_x_tilde
    hT (run.init_x_tilde_gap_le hΔ) hη hcζ hc_noise

/-- **$\epsilon$-stationarity in expectation from a rate bound $R \leq \epsilon^2 / 32$**:
when $0 < \epsilon \leq c$ and $R \leq \epsilon^2 / 32$, both $\sqrt{8R} \leq \epsilon / 2$ and
$(8R) / c \leq \epsilon / 4 \leq \epsilon / 2$, so the average expected gradient norm satisfies
$\frac{1}{T}\sum_{t=0}^{T-1}\mathbb{E}[\|\nabla f(x_t)\|] \leq \epsilon$. -/
theorem expectation_convergence_of_rate_le
    {T : ℕ} (hT : 0 < T) {Δ ε : ℝ} (hε_pos : 0 < ε)
    (hΔ : (∫ ω, run.f (run.x 0 ω) ∂run.μ) - run.fStar ≤ Δ)
    (hη : run.η ≤ 1 / (4 * (τ_C : ℝ) * run.L))
    (hcε : ε ≤ run.c) (hcζ : 2 * run.ζ < run.c)
    (hc_noise :
      2 * Real.sqrt (8 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) ≤ run.c)
    (hR : expectationRateRHS run.σ run.ζ run.θ run.c run.η run.L Δ τ_C T ≤ ε ^ 2 / 32) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖run.gradF (run.x t ω)‖ ∂run.μ ≤ ε :=
  run.toClippedASGDBase.expectation_convergence_of_rate_le_of_x_tilde
    hT hε_pos (run.init_x_tilde_gap_le hΔ) hη hcε hcζ hc_noise hR

end ClippedASGDRun

/-! ### Section 3: Explicit Parameter Schedules and $\widetilde{O}$ Iteration Complexity -/

/-- Logarithmic tail factor
$L_{\mathrm{log}}(\theta, \sigma, \zeta, \epsilon) =
\max\bigl\{1,\, \log\bigl(160(4\sigma^2 \Gamma(2\theta + 1) + 2\zeta^2) / \epsilon^2\bigr)\bigr\}$
governing the clipping radius for convergence in expectation. -/
@[nolint defsWithUnderscore]
def expectationLogFactor (θ σ ζ ε : ℝ) : ℝ :=
  max 1 (Real.log (160 * (4 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 2 * ζ ^ 2) / ε ^ 2))

/-- Unapplied definitional expansion of `expectationLogFactor`. -/
theorem expectationLogFactor_def :
    expectationLogFactor = fun θ σ ζ ε ↦
      max 1 (Real.log (160 * (4 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 2 * ζ ^ 2) / ε ^ 2)) := by rfl

/-- Pointwise evaluation formula for `expectationLogFactor`. -/
theorem expectationLogFactor_apply (θ σ ζ ε : ℝ) :
    expectationLogFactor θ σ ζ ε =
      max 1 (Real.log (160 * (4 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 2 * ζ ^ 2) / ε ^ 2)) := by rfl

/-- The logarithmic factor `expectationLogFactor` is always at least $1$. -/
theorem one_le_expectationLogFactor (θ σ ζ ε : ℝ) :
    1 ≤ expectationLogFactor θ σ ζ ε := le_max_left 1 _

/-- Positivity of `expectationLogFactor`. -/
theorem expectationLogFactor_pos (θ σ ζ ε : ℝ) :
    0 < expectationLogFactor θ σ ζ ε :=
  zero_lt_one.trans_le (one_le_expectationLogFactor θ σ ζ ε)

/-- Explicit delay-independent clipping radius schedule $c(\theta, \sigma, \zeta, \epsilon)$ for
convergence in expectation, using $\max\{\epsilon, \dots\}$ so that $c = \widetilde{O}(\epsilon +
\sigma + \zeta)$ preserves sharp scaling as $\sigma, \zeta \to 0$. -/
@[nolint defsWithUnderscore]
def expectationClipRadius (θ σ ζ ε : ℝ) : ℝ :=
  let V₁ := 4 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 2 * ζ ^ 2
  let L_log := expectationLogFactor θ σ ζ ε
  max ε (max (2 * Real.sqrt (2 * V₁)) (2 * ζ + 4 * σ * L_log ^ θ))

/-- Unapplied definitional expansion of `expectationClipRadius`. -/
theorem expectationClipRadius_def :
    expectationClipRadius = fun θ σ ζ ε ↦
      let V₁ := 4 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 2 * ζ ^ 2
      let L_log := expectationLogFactor θ σ ζ ε
      max ε (max (2 * Real.sqrt (2 * V₁)) (2 * ζ + 4 * σ * L_log ^ θ)) := by rfl

/-- Pointwise evaluation formula for `expectationClipRadius`. -/
theorem expectationClipRadius_apply (θ σ ζ ε : ℝ) :
    expectationClipRadius θ σ ζ ε =
      max ε (max (2 * Real.sqrt (2 * (4 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 2 * ζ ^ 2)))
        (2 * ζ + 4 * σ * (expectationLogFactor θ σ ζ ε) ^ θ)) := by rfl

/-- Explicit step-size schedule $\eta(\theta, \sigma, \zeta, L, c, \epsilon, \tau_C)$ for
convergence in expectation. -/
@[nolint defsWithUnderscore]
def expectationStepSize (θ σ ζ L c ε : ℝ) (τ_C : ℕ) : ℝ :=
  let V₁ := 4 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 2 * ζ ^ 2
  min (1 / (4 * (τ_C : ℝ) * L))
    (min (ε ^ 2 / (480 * V₁ * L))
      (min (ε / (10 * c * (τ_C : ℝ) * L)) (ε ^ 2 / (80 * c ^ 2 * L))))

/-- Unapplied definitional expansion of `expectationStepSize`. -/
theorem expectationStepSize_def :
    expectationStepSize = fun (θ σ ζ L c ε : ℝ) (τ_C : ℕ) ↦
      let V₁ := 4 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 2 * ζ ^ 2
      min (1 / (4 * (τ_C : ℝ) * L))
        (min (ε ^ 2 / (480 * V₁ * L))
          (min (ε / (10 * c * (τ_C : ℝ) * L)) (ε ^ 2 / (80 * c ^ 2 * L)))) := by rfl

/-- Pointwise evaluation formula for `expectationStepSize`. -/
theorem expectationStepSize_apply (θ σ ζ L c ε : ℝ) (τ_C : ℕ) :
    expectationStepSize θ σ ζ L c ε τ_C =
      min (1 / (4 * (τ_C : ℝ) * L))
        (min (ε ^ 2 / (480 * (4 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 2 * ζ ^ 2) * L))
          (min (ε / (10 * c * (τ_C : ℝ) * L)) (ε ^ 2 / (80 * c ^ 2 * L)))) := by rfl

/-- Explicit iteration horizon $T(\Delta, \eta, \epsilon) = \lceil 160 \Delta / (\eta \epsilon^2)
\rceil + 1$ for convergence in expectation. -/
@[nolint defsWithUnderscore]
def expectationHorizon (Δ η ε : ℝ) : ℕ :=
  Nat.ceil (160 * Δ / (η * ε ^ 2)) + 1

/-- Unapplied definitional expansion of `expectationHorizon`. -/
theorem expectationHorizon_def :
    expectationHorizon = fun Δ η ε ↦ Nat.ceil (160 * Δ / (η * ε ^ 2)) + 1 := by rfl

/-- Pointwise evaluation formula for `expectationHorizon`. -/
theorem expectationHorizon_apply (Δ η ε : ℝ) :
    expectationHorizon Δ η ε = Nat.ceil (160 * Δ / (η * ε ^ 2)) + 1 := by rfl

/-- Positivity of `expectationHorizon`. -/
theorem expectationHorizon_pos (Δ η ε : ℝ) : 0 < expectationHorizon Δ η ε :=
  Nat.succ_pos _

/-- Monotonicity of `expectationHorizon` in the initial suboptimality gap bound $\Delta$. -/
theorem expectationHorizon_mono_left {Δ₁ Δ₂ η ε : ℝ}
    (hΔ : Δ₁ ≤ Δ₂) (hη : 0 < η) (hε : 0 < ε) :
    expectationHorizon Δ₁ η ε ≤ expectationHorizon Δ₂ η ε := by
  simp only [expectationHorizon_apply]
  exact Nat.add_le_add_right
    (Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) (by positivity))) 1

/-- Lower bound $160 \Delta / (\eta \epsilon^2) \leq T$ for $T = \mathrm{expectationHorizon}(\Delta,
\eta, \epsilon)$. -/
theorem le_expectationHorizon_cast {Δ η ε : ℝ} :
    160 * Δ / (η * ε ^ 2) ≤ (expectationHorizon Δ η ε : ℝ) :=
  (Nat.le_ceil _).trans (by rw [expectationHorizon_apply]; push_cast; linarith)

/-- Upper bound $(T : \mathbb{R}) \leq 2 + 160 \Delta / (\eta \epsilon^2)$ for
$T = \mathrm{expectationHorizon}(\Delta, \eta, \epsilon)$ when $\Delta \ge 0$, $\eta > 0$, and
$\epsilon > 0$. -/
theorem expectationHorizon_cast_le {Δ η ε : ℝ}
    (hΔ : 0 ≤ Δ) (hη : 0 < η) (hε : 0 < ε) :
    (expectationHorizon Δ η ε : ℝ) ≤ 2 + 160 * Δ / (η * ε ^ 2) := by
  have hnn : 0 ≤ 160 * Δ / (η * ε ^ 2) := div_nonneg (by linarith) (by positivity)
  have hceil : (⌈160 * Δ / (η * ε ^ 2)⌉₊ : ℝ) ≤ 160 * Δ / (η * ε ^ 2) + 1 :=
    (Nat.ceil_lt_add_one hnn).le
  rw [expectationHorizon_apply]; push_cast; linarith

/-- Explicit positive complexity prefactor depending solely on the sub-Weibull tail parameter
$\theta$. -/
@[nolint defsWithUnderscore]
def expectationComplexityConst (θ : ℝ) : ℝ :=
  60800 * max (32 * Real.Gamma (2 * θ + 1)) 16

/-- Unapplied definitional expansion of `expectationComplexityConst`. -/
theorem expectationComplexityConst_def :
    expectationComplexityConst = fun θ ↦ 60800 * max (32 * Real.Gamma (2 * θ + 1)) 16 := by rfl

/-- Pointwise evaluation formula for `expectationComplexityConst`. -/
theorem expectationComplexityConst_apply (θ : ℝ) :
    expectationComplexityConst θ = 60800 * max (32 * Real.Gamma (2 * θ + 1)) 16 := by rfl

/-- Strict positivity of `expectationComplexityConst`. -/
theorem expectationComplexityConst_pos (θ : ℝ) : 0 < expectationComplexityConst θ := by
  rw [expectationComplexityConst_apply]
  have : (16 : ℝ) ≤ max (32 * Real.Gamma (2 * θ + 1)) 16 := le_max_right _ 16
  linarith

/-- **Explicit $\widetilde{O}$ iteration complexity bound (for all $\epsilon > 0$)**:
for $\theta > 0$, $\sigma > 0$, $\zeta \ge 0$, $L > 0$, $\Delta \ge 0$, $\tau_C \ge 1$, and
$\epsilon > 0$, the explicit schedule $(c, \eta, T)$ satisfies
$$T \leq 2 + C_\theta \left(
  \frac{(\sigma^2 L_{\mathrm{log}}^{2\theta} + \zeta^2) L \Delta}{\epsilon^4}
  + \frac{(\sigma L_{\mathrm{log}}^\theta + \zeta) \tau_C L \Delta}{\epsilon^3}
  + \frac{\tau_C L \Delta}{\epsilon^2}\right).$$ -/
theorem expectationHorizon_le_tildeO_of_pos
    {τ_C : ℕ} {θ σ ζ L Δ ε : ℝ}
    (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hL : 0 < L) (hΔ_nn : 0 ≤ Δ)
    (hτ_C : 1 ≤ τ_C) (hε_pos : 0 < ε) :
    let L_log := expectationLogFactor θ σ ζ ε
    let c := expectationClipRadius θ σ ζ ε
    let η := expectationStepSize θ σ ζ L c ε τ_C
    let T := expectationHorizon Δ η ε
    (T : ℝ) ≤ 2 + expectationComplexityConst θ *
      (((σ ^ 2 * L_log ^ (2 * θ) + ζ ^ 2) * L * Δ) / ε ^ 4 +
        ((σ * L_log ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
        ((τ_C : ℝ) * L * Δ) / ε ^ 2) := by
  dsimp only
  have hgam_pos : 0 < Real.Gamma (2 * θ + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hτ_ge1 : (1 : ℝ) ≤ (τ_C : ℝ) := Nat.one_le_cast.mpr hτ_C
  have hτ_pos : (0 : ℝ) < (τ_C : ℝ) := zero_lt_one.trans_le hτ_ge1
  have hL_log_ge1' : 1 ≤ expectationLogFactor θ σ ζ ε := one_le_expectationLogFactor θ σ ζ ε
  generalize hc_eq : expectationClipRadius θ σ ζ ε = c
  generalize hη_eq : expectationStepSize θ σ ζ L c ε τ_C = η
  generalize hL_log_eq : expectationLogFactor θ σ ζ ε = L_log
  generalize hV₁_eq : 4 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 2 * ζ ^ 2 = V₁
  generalize hC_eq : expectationComplexityConst θ = C_θ
  generalize hM_eq : max (32 * Real.Gamma (2 * θ + 1)) 16 = M
  generalize hK_eq : Real.sqrt M = K
  have hC_M : C_θ = 60800 * M := by rw [← hC_eq, expectationComplexityConst_apply, hM_eq]
  have hV₁_pos : 0 < V₁ := by
    rw [← hV₁_eq]
    have h1 : 0 < 4 * σ ^ 2 * Real.Gamma (2 * θ + 1) := by positivity
    have h2 : 0 ≤ 2 * ζ ^ 2 := by positivity
    linarith
  have hM_ge16 : 16 ≤ M := by rw [← hM_eq]; exact le_max_right _ 16
  have hM_pos : 0 < M := by linarith
  have hM_gam : 32 * Real.Gamma (2 * θ + 1) ≤ M := by rw [← hM_eq]; exact le_max_left _ 16
  have hK_sq : K ^ 2 = M := by rw [← hK_eq]; exact Real.sq_sqrt hM_pos.le
  have hK_ge4 : 4 ≤ K := by
    rw [← hK_eq]
    exact (Real.le_sqrt (by norm_num) hM_pos.le).mpr (by linarith [hM_ge16])
  have hK_pos : 0 < K := by linarith
  have hL_log_ge1 : 1 ≤ L_log := by rwa [hL_log_eq] at hL_log_ge1'
  have hL_log_pos : 0 < L_log := zero_lt_one.trans_le hL_log_ge1
  have hrpow2 : 1 ≤ L_log ^ (2 * θ) := Real.one_le_rpow hL_log_ge1 (by positivity)
  have hrpow_pos : 0 < L_log ^ θ := Real.rpow_pos_of_pos hL_log_pos θ
  have hrpow_sq : (L_log ^ θ) ^ 2 = L_log ^ (2 * θ) := by
    rw [← Real.rpow_natCast (L_log ^ θ) 2, ← Real.rpow_mul hL_log_pos.le]
    congr 1; ring
  generalize hS₁_eq : σ * L_log ^ θ + ζ = S₁
  generalize hS₂_eq : σ ^ 2 * L_log ^ (2 * θ) + ζ ^ 2 = S₂
  have hS₁_pos : 0 < S₁ := by rw [← hS₁_eq]; positivity
  have hS₂_pos : 0 < S₂ := by rw [← hS₂_eq]; positivity
  have hS₂_le_S₁_sq : S₂ ≤ S₁ ^ 2 := by
    rw [← hS₁_eq, ← hS₂_eq]
    have hprod_nn : 0 ≤ 2 * (σ * L_log ^ θ) * ζ := by positivity
    have hexp : (σ * L_log ^ θ + ζ) ^ 2 =
        σ ^ 2 * (L_log ^ θ) ^ 2 + ζ ^ 2 + 2 * (σ * L_log ^ θ) * ζ := by ring
    rw [hrpow_sq] at hexp; linarith
  have hS₁_sq_le_two_S₂ : S₁ ^ 2 ≤ 2 * S₂ := by
    rw [← hS₁_eq, ← hS₂_eq]
    have hdiff_nn : 0 ≤ (σ * L_log ^ θ - ζ) ^ 2 := sq_nonneg _
    have hid : 2 * (σ ^ 2 * (L_log ^ θ) ^ 2 + ζ ^ 2) - (σ * L_log ^ θ + ζ) ^ 2 =
        (σ * L_log ^ θ - ζ) ^ 2 := by ring
    rw [hrpow_sq] at hid; linarith
  have hV₁_le : V₁ ≤ (M / 8) * S₂ := by
    rw [← hV₁_eq, ← hS₂_eq]
    have hσ_rpow : σ ^ 2 ≤ σ ^ 2 * L_log ^ (2 * θ) :=
      le_mul_of_one_le_right (sq_nonneg σ) hrpow2
    have h1 : 4 * σ ^ 2 * Real.Gamma (2 * θ + 1) ≤ (M / 8) * (σ ^ 2 * L_log ^ (2 * θ)) := by
      have ha : 4 * Real.Gamma (2 * θ + 1) ≤ M / 8 := by linarith
      calc 4 * σ ^ 2 * Real.Gamma (2 * θ + 1)
          = 4 * Real.Gamma (2 * θ + 1) * σ ^ 2 := by ring
        _ ≤ 4 * Real.Gamma (2 * θ + 1) * (σ ^ 2 * L_log ^ (2 * θ)) :=
            mul_le_mul_of_nonneg_left hσ_rpow (by positivity)
        _ ≤ (M / 8) * (σ ^ 2 * L_log ^ (2 * θ)) :=
            mul_le_mul_of_nonneg_right ha (by positivity)
    have h2 : 2 * ζ ^ 2 ≤ (M / 8) * ζ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ζ)
    linarith
  have hc_def' : c = max ε (max (2 * Real.sqrt (2 * V₁)) (2 * ζ + 4 * σ * L_log ^ θ)) := by
    rw [← hc_eq, expectationClipRadius_apply, hV₁_eq, hL_log_eq]
  have hc_pos : 0 < c := by
    have : ε ≤ c := by rw [hc_def']; exact le_max_left _ _
    linarith
  have hc_le : c ≤ ε + K * S₁ := by
    have hbr1 : 2 * Real.sqrt (2 * V₁) ≤ K * S₁ := by
      have hsq : (2 * Real.sqrt (2 * V₁)) ^ 2 ≤ (K * S₁) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * V₁), mul_pow, hK_sq]
        have h8V₁ : 4 * (2 * V₁) ≤ M * S₂ := by linarith [hV₁_le]
        have hMS : M * S₂ ≤ M * S₁ ^ 2 := mul_le_mul_of_nonneg_left hS₂_le_S₁_sq hM_pos.le
        linarith
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at habs
    have hbr2 : 2 * ζ + 4 * σ * L_log ^ θ ≤ K * S₁ := by
      have h4S : 2 * ζ + 4 * σ * L_log ^ θ ≤ 4 * S₁ := by rw [← hS₁_eq]; linarith
      exact h4S.trans (mul_le_mul_of_nonneg_right hK_ge4 hS₁_pos.le)
    rw [hc_def']
    exact max_le (by linarith [mul_pos hK_pos hS₁_pos]) (by linarith [max_le hbr1 hbr2])
  have hc_sq_le : c ^ 2 ≤ 2 * ε ^ 2 + 4 * M * S₂ := by
    have h1 : c ^ 2 ≤ (ε + K * S₁) ^ 2 := pow_le_pow_left₀ hc_pos.le hc_le 2
    have h2 : (ε + K * S₁) ^ 2 ≤ 2 * ε ^ 2 + 2 * (K * S₁) ^ 2 := by
      linarith [sq_nonneg (ε - K * S₁)]
    have h3 : 2 * (K * S₁) ^ 2 ≤ 4 * M * S₂ := by
      rw [mul_pow, hK_sq]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hS₁_sq_le_two_S₂ hM_pos.le) zero_le_two).trans_eq (by ring)
    linarith
  have hη_def' : η = min (1 / (4 * (τ_C : ℝ) * L))
      (min (ε ^ 2 / (480 * V₁ * L))
        (min (ε / (10 * c * (τ_C : ℝ) * L)) (ε ^ 2 / (80 * c ^ 2 * L)))) := by
    rw [← hη_eq, expectationStepSize_apply, hV₁_eq]
  have hη_pos : 0 < η := by
    rw [hη_def']
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hinv_η : 1 / η ≤
      4 * (τ_C : ℝ) * L + 480 * V₁ * L / ε ^ 2 +
        10 * c * (τ_C : ℝ) * L / ε + 80 * c ^ 2 * L / ε ^ 2 := by
    let a₁ := 1 / (4 * (τ_C : ℝ) * L)
    let a₂ := ε ^ 2 / (480 * V₁ * L)
    let a₃ := ε / (10 * c * (τ_C : ℝ) * L)
    let a₄ := ε ^ 2 / (80 * c ^ 2 * L)
    have hb₁ : 0 ≤ 4 * (τ_C : ℝ) * L := by positivity
    have hb₂ : 0 ≤ 480 * V₁ * L / ε ^ 2 := by positivity
    have hb₃ : 0 ≤ 10 * c * (τ_C : ℝ) * L / ε := by positivity
    have hb₄ : 0 ≤ 80 * c ^ 2 * L / ε ^ 2 := by positivity
    have heq₁ : 1 / a₁ = 4 * (τ_C : ℝ) * L := one_div_one_div _
    have heq₂ : 1 / a₂ = 480 * V₁ * L / ε ^ 2 := one_div_div _ _
    have heq₃ : 1 / a₃ = 10 * c * (τ_C : ℝ) * L / ε := one_div_div _ _
    have heq₄ : 1 / a₄ = 80 * c ^ 2 * L / ε ^ 2 := one_div_div _ _
    have hη_min : η = min a₁ (min a₂ (min a₃ a₄)) := hη_def'
    rw [hη_min]
    rcases min_choice a₁ (min a₂ (min a₃ a₄)) with h1 | h1
    · rw [h1, heq₁]; linarith
    · rw [h1]
      rcases min_choice a₂ (min a₃ a₄) with h2 | h2
      · rw [h2, heq₂]; linarith
      · rw [h2]
        rcases min_choice a₃ a₄ with h3 | h3
        · rw [h3, heq₃]; linarith
        · rw [h3, heq₄]; linarith
  have hscaled : 160 * Δ / (η * ε ^ 2) ≤
      (640 * (τ_C : ℝ) * L * Δ) / ε ^ 2 + (76800 * V₁ * L * Δ) / ε ^ 4 +
        (1600 * c * (τ_C : ℝ) * L * Δ) / ε ^ 3 + (12800 * c ^ 2 * L * Δ) / ε ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_left hinv_η (by positivity : 0 ≤ 160 * Δ / ε ^ 2)
    have hlhs : (160 * Δ / ε ^ 2) * (1 / η) = 160 * Δ / (η * ε ^ 2) := by ring
    have hrhs : (160 * Δ / ε ^ 2) *
        (4 * (τ_C : ℝ) * L + 480 * V₁ * L / ε ^ 2 +
          10 * c * (τ_C : ℝ) * L / ε + 80 * c ^ 2 * L / ε ^ 2) =
        (640 * (τ_C : ℝ) * L * Δ) / ε ^ 2 + (76800 * V₁ * L * Δ) / ε ^ 4 +
          (1600 * c * (τ_C : ℝ) * L * Δ) / ε ^ 3 + (12800 * c ^ 2 * L * Δ) / ε ^ 4 := by
      have : ε ≠ 0 := hε_pos.ne'; field_simp; ring
    rwa [hlhs, hrhs] at hmul
  generalize hX₄_eq : (S₂ * L * Δ) / ε ^ 4 = X₄
  generalize hX₃_eq : (S₁ * (τ_C : ℝ) * L * Δ) / ε ^ 3 = X₃
  generalize hX₂_eq : ((τ_C : ℝ) * L * Δ) / ε ^ 2 = X₂
  have hX₃_nn : 0 ≤ X₃ := by rw [← hX₃_eq]; positivity
  have hX₂_nn : 0 ≤ X₂ := by rw [← hX₂_eq]; positivity
  have hA : (640 * (τ_C : ℝ) * L * Δ) / ε ^ 2 = 640 * X₂ := by rw [← hX₂_eq]; ring
  have hB : (76800 * V₁ * L * Δ) / ε ^ 4 ≤ (9600 * M) * X₄ := by
    have h1 : 76800 * V₁ * L * Δ ≤ 9600 * M * S₂ * L * Δ := by
      have hv : 76800 * V₁ ≤ 9600 * M * S₂ := by linarith [hV₁_le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv hL.le) hΔ_nn
    refine (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [← hX₄_eq]; ring
  have hC : (1600 * c * (τ_C : ℝ) * L * Δ) / ε ^ 3 ≤ 1600 * X₂ + (1600 * K) * X₃ := by
    have h1 : 1600 * c * (τ_C : ℝ) * L * Δ ≤ 1600 * (ε + K * S₁) * (τ_C : ℝ) * L * Δ := by
      have hc' : 1600 * c ≤ 1600 * (ε + K * S₁) := by linarith [hc_le]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc' hτ_pos.le) hL.le) hΔ_nn
    refine (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [← hX₂_eq, ← hX₃_eq]; have : ε ≠ 0 := hε_pos.ne'; field_simp
  have hD : (12800 * c ^ 2 * L * Δ) / ε ^ 4 ≤ 25600 * X₂ + (51200 * M) * X₄ := by
    have h1 : 12800 * c ^ 2 * L * Δ ≤ 12800 * (2 * ε ^ 2 + 4 * M * S₂) * L * Δ := by
      have hc2' : 12800 * c ^ 2 ≤ 12800 * (2 * ε ^ 2 + 4 * M * S₂) := by linarith [hc_sq_le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2' hL.le) hΔ_nn
    have h2 : (12800 * (2 * ε ^ 2 + 4 * M * S₂) * L * Δ) / ε ^ 4 =
        25600 * ((L * Δ) / ε ^ 2) + (51200 * M) * X₄ := by
      rw [← hX₄_eq]; have : ε ≠ 0 := hε_pos.ne'; field_simp; ring
    have h3 : (L * Δ) / ε ^ 2 ≤ X₂ := by
      rw [← hX₂_eq]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      simpa only [one_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right hτ_ge1 (mul_nonneg hL.le hΔ_nn)
    linarith [div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ ε ^ 4)]
  have hK_le_M : 1600 * K ≤ 60800 * M := by
    have h4K : 4 * K ≤ M := by
      rw [← hK_sq, sq]; exact mul_le_mul_of_nonneg_right hK_ge4 hK_pos.le
    linarith [hM_pos]
  have hconst_X₂ : 27840 ≤ 60800 * M := by linarith [hM_ge16]
  have htotal : 160 * Δ / (η * ε ^ 2) ≤ C_θ * (X₄ + X₃ + X₂) := by
    rw [hC_M]
    have hsum1 : 160 * Δ / (η * ε ^ 2) ≤
        (60800 * M) * X₄ + (1600 * K) * X₃ + 27840 * X₂ := by linarith [hscaled, hA, hB, hC, hD]
    have hX₃_step : (1600 * K) * X₃ ≤ (60800 * M) * X₃ :=
      mul_le_mul_of_nonneg_right hK_le_M hX₃_nn
    have hX₂_step : 27840 * X₂ ≤ (60800 * M) * X₂ :=
      mul_le_mul_of_nonneg_right hconst_X₂ hX₂_nn
    linarith
  exact (expectationHorizon_cast_le hΔ_nn hη_pos hε_pos).trans (by linarith [htotal])

/-- **Explicit $\widetilde{O}$ iteration complexity bound for $\epsilon \in (0, 1)$**:
under $\theta > 0$, $\sigma > 0$, $\zeta \ge 0$, $L > 0$, $\Delta \ge 0$, $\tau_C \ge 1$, and
$\epsilon \in (0, 1)$, the explicit schedule $(c, \eta, T)$ satisfies
$$T \leq 2 + C_\theta \left(
  \frac{(\sigma^2 L_{\mathrm{log}}^{2\theta} + \zeta^2) L \Delta}{\epsilon^4}
  + \frac{(\sigma L_{\mathrm{log}}^\theta + \zeta) \tau_C L \Delta}{\epsilon^3}
  + \frac{\tau_C L \Delta}{\epsilon^2}\right).$$ -/
theorem expectationHorizon_le_tildeO
    {τ_C : ℕ} {θ σ ζ L Δ ε : ℝ}
    (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hL : 0 < L) (hΔ_nn : 0 ≤ Δ)
    (hτ_C : 1 ≤ τ_C) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    let L_log := expectationLogFactor θ σ ζ ε
    let c := expectationClipRadius θ σ ζ ε
    let η := expectationStepSize θ σ ζ L c ε τ_C
    let T := expectationHorizon Δ η ε
    (T : ℝ) ≤ 2 + expectationComplexityConst θ *
      (((σ ^ 2 * L_log ^ (2 * θ) + ζ ^ 2) * L * Δ) / ε ^ 4 +
        ((σ * L_log ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
        ((τ_C : ℝ) * L * Δ) / ε ^ 2) :=
  expectationHorizon_le_tildeO_of_pos hθ hσ hζ hL hΔ_nn hτ_C hε.1

/-! ### Section 4: Delay-Independent Convergence in Expectation (Heterogeneous & Homogeneous) -/

/-- **Unified delay-independent convergence in expectation for Clipped ASGD (general
$\tilde{x}_0$)**: for every `ClippedASGDBase` with $\mathbb{E}[f(\tilde{x}_0)] - f^\star \leq
\Delta$, the closed-form parameters $(c, \eta, T)$ achieve $\epsilon$-stationarity in expectation
within the explicit $\widetilde{O}$ bound. -/
theorem expectation_convergence_clipped_asgd_of_x_tilde
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} {θ σ ζ L Δ ε : ℝ}
    (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hL : 0 < L) (hΔ_nn : 0 ≤ Δ)
    (hτ_C : 1 ≤ τ_C) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    let L_log := expectationLogFactor θ σ ζ ε
    let c := expectationClipRadius θ σ ζ ε
    let η := expectationStepSize θ σ ζ L c ε τ_C
    let T := expectationHorizon Δ η ε
    ε ≤ c ∧ 2 * ζ < c ∧
      2 * Real.sqrt (8 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 4 * ζ ^ 2) ≤ c ∧
      0 < η ∧ η ≤ 1 / (4 * (τ_C : ℝ) * L) ∧ 0 < T ∧
      (T : ℝ) ≤ 2 + expectationComplexityConst θ *
        (((σ ^ 2 * L_log ^ (2 * θ) + ζ ^ 2) * L * Δ) / ε ^ 4 +
          ((σ * L_log ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * L * Δ) / ε ^ 2) ∧
      expectationRateRHS σ ζ θ c η L Δ τ_C T ≤ ε ^ 2 / 32 ∧
      ∀ (base : ClippedASGDBase Ω E n τ_C),
        base.θ = θ → base.σ = σ → base.ζ = ζ → base.L = L → base.c = c → base.η = η →
        (∫ ω, base.f (base.xTilde 0 ω) ∂base.μ) - base.fStar ≤ Δ →
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖base.gradF (base.x t ω)‖ ∂base.μ ≤ ε := by
  dsimp only
  have hε_pos : 0 < ε := hε.1
  let L_log := expectationLogFactor θ σ ζ ε
  let c := expectationClipRadius θ σ ζ ε
  let η := expectationStepSize θ σ ζ L c ε τ_C
  let T := expectationHorizon Δ η ε
  let V₁ := 4 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 2 * ζ ^ 2
  have hgam_pos : 0 < Real.Gamma (2 * θ + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hV₁_pos : 0 < V₁ := by
    have h1 : 0 < 4 * σ ^ 2 * Real.Gamma (2 * θ + 1) := by positivity
    have h2 : 0 ≤ 2 * (ζ * ζ) := mul_nonneg zero_le_two (mul_nonneg hζ hζ)
    dsimp [V₁]; linarith [show ζ ^ 2 = ζ * ζ from sq ζ]
  have hτ_pos : (0 : ℝ) < (τ_C : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hτ_C)
  have hL_log_pos : 0 < L_log := expectationLogFactor_pos θ σ ζ ε
  have hcε : ε ≤ c := by dsimp [c]; rw [expectationClipRadius_apply]; exact le_max_left ε _
  have hc_pos : 0 < c := hε_pos.trans_le hcε
  have hc_noise : 2 * Real.sqrt (8 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 4 * ζ ^ 2) ≤ c := by
    rw [show 8 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 4 * ζ ^ 2 = 2 * V₁ by dsimp [V₁]; ring]
    dsimp [c, V₁]; rw [expectationClipRadius_apply]
    exact (le_max_left _ _).trans (le_max_right ε _)
  have hc_tail : 2 * ζ + 4 * σ * L_log ^ θ ≤ c := by
    dsimp [c, L_log]; rw [expectationClipRadius_apply]
    exact (le_max_right _ _).trans (le_max_right ε _)
  have hcζ : 2 * ζ < c := by
    have : 0 < 4 * σ * L_log ^ θ := mul_pos (by positivity) (Real.rpow_pos_of_pos hL_log_pos θ)
    linarith
  have hη_pos : 0 < η := by
    dsimp [η]; rw [expectationStepSize_apply]
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hη_le1 : η ≤ 1 / (4 * (τ_C : ℝ) * L) := by
    dsimp [η]; rw [expectationStepSize_apply]; exact min_le_left _ _
  have hη_le2 : η ≤ ε ^ 2 / (480 * V₁ * L) := by
    dsimp [η, V₁]; rw [expectationStepSize_apply]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hη_le3 : η ≤ ε / (10 * c * (τ_C : ℝ) * L) := by
    dsimp [η]; rw [expectationStepSize_apply]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_le4 : η ≤ ε ^ 2 / (80 * c ^ 2 * L) := by
    dsimp [η]; rw [expectationStepSize_apply]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hT_pos : 0 < T := expectationHorizon_pos Δ η ε
  have hT_tildeO := expectationHorizon_le_tildeO hθ hσ hζ hL hΔ_nn hτ_C hε
  have hterm1 : Δ / (η * (T : ℝ)) ≤ ε ^ 2 / 160 := by
    have hT_ge : 160 * Δ / (η * ε ^ 2) ≤ (T : ℝ) := le_expectationHorizon_cast
    rw [div_le_iff₀ (by positivity : 0 < η * (T : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left hT_ge (by positivity : 0 ≤ (ε ^ 2 / 160) * η)
    have hleft : ((ε ^ 2 / 160) * η) * (160 * Δ / (η * ε ^ 2)) = Δ := by
      have : η ≠ 0 := hη_pos.ne'; have : ε ≠ 0 := hε_pos.ne'; field_simp
    linarith
  have hterm2 : V₁ * Real.exp (-((c - 2 * ζ) / (4 * σ)) ^ (1 / θ)) ≤ ε ^ 2 / 160 := by
    have hbase : L_log ^ θ ≤ (c - 2 * ζ) / (4 * σ) :=
      (le_div_iff₀ (by positivity : 0 < 4 * σ)).mpr (by linarith)
    have hrpow : L_log ≤ ((c - 2 * ζ) / (4 * σ)) ^ (1 / θ) := by
      have h1 := Real.rpow_le_rpow
        (Real.rpow_nonneg hL_log_pos.le θ) hbase (by positivity : 0 ≤ 1 / θ)
      rwa [← Real.rpow_mul hL_log_pos.le, mul_one_div_cancel hθ.ne', Real.rpow_one] at h1
    have hlog_le : Real.log (160 * V₁ / ε ^ 2) ≤ ((c - 2 * ζ) / (4 * σ)) ^ (1 / θ) := by
      have hmax : Real.log (160 * V₁ / ε ^ 2) ≤ L_log := by
        dsimp [L_log, V₁]; rw [expectationLogFactor_apply]; exact le_max_right 1 _
      exact hmax.trans hrpow
    have hexp : Real.exp (-((c - 2 * ζ) / (4 * σ)) ^ (1 / θ)) ≤ ε ^ 2 / (160 * V₁) := by
      have h1 := Real.exp_le_exp.mpr (neg_le_neg hlog_le)
      rwa [Real.exp_neg (Real.log (160 * V₁ / ε ^ 2)),
        Real.exp_log (by positivity : 0 < 160 * V₁ / ε ^ 2), inv_div] at h1
    refine (mul_le_mul_of_nonneg_left hexp hV₁_pos.le).trans_eq ?_
    have : V₁ ≠ 0 := hV₁_pos.ne'; field_simp
  have hterm3 : η * (12 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 4 * ζ ^ 2) * L ≤ ε ^ 2 / 160 := by
    have h1 : 12 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 4 * ζ ^ 2 ≤ 3 * V₁ := by
      dsimp [V₁]; linarith [sq_nonneg ζ]
    have h2 : η * (12 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 4 * ζ ^ 2) * L ≤ η * (3 * V₁ * L) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hη_pos.le) hL.le).trans_eq (by ring)
    have h3 : η * (3 * V₁ * L) ≤ (ε ^ 2 / (480 * V₁ * L)) * (3 * V₁ * L) :=
      mul_le_mul_of_nonneg_right hη_le2 (by positivity)
    have h4 : (ε ^ 2 / (480 * V₁ * L)) * (3 * V₁ * L) = ε ^ 2 / 160 := by
      have : V₁ ≠ 0 := hV₁_pos.ne'; have : L ≠ 0 := hL.ne'; field_simp; ring
    linarith
  have hterm4 : (η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 ≤ ε ^ 2 / 160 := by
    have h1 : η * (c * (τ_C : ℝ) * L) ≤ ε / 10 := by
      refine (mul_le_mul_of_nonneg_right hη_le3 (by positivity : 0 ≤ c * (τ_C : ℝ) * L)).trans_eq ?_
      have : c ≠ 0 := hc_pos.ne'; have : (τ_C : ℝ) ≠ 0 := hτ_pos.ne'; have : L ≠ 0 := hL.ne'
      field_simp
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [show (η * (c * (τ_C : ℝ) * L)) ^ 2 = η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2 by ring,
      show (ε / 10) ^ 2 = ε ^ 2 / 100 by ring] at hsq
    linarith [sq_nonneg ε]
  have hterm5 : (η * c ^ 2 * L) / 2 ≤ ε ^ 2 / 160 := by
    have hm := mul_le_mul_of_nonneg_right hη_le4 (by positivity : 0 ≤ c ^ 2 * L / 2)
    have hid : (ε ^ 2 / (80 * c ^ 2 * L)) * (c ^ 2 * L / 2) = ε ^ 2 / 160 := by
      have : c ≠ 0 := hc_pos.ne'; have : L ≠ 0 := hL.ne'; field_simp; ring
    linarith
  have hR_le : expectationRateRHS σ ζ θ c η L Δ τ_C T ≤ ε ^ 2 / 32 := by
    rw [expectationRateRHS_apply]; dsimp [V₁] at hterm2; linarith
  refine ⟨hcε, hcζ, hc_noise, hη_pos, hη_le1, hT_pos, hT_tildeO, hR_le, ?_⟩
  intro base hθ_eq hσ_eq hζ_eq hL_eq hc_eq hη_eq hΔ_run
  refine base.expectation_convergence_of_rate_le_of_x_tilde hT_pos hε_pos hΔ_run ?_ ?_ ?_ ?_ ?_
  · rw [hη_eq, hL_eq]; exact hη_le1
  · rw [hc_eq]; exact hcε
  · rw [hζ_eq, hc_eq]; exact hcζ
  · rw [hσ_eq, hθ_eq, hζ_eq, hc_eq]; exact hc_noise
  · rw [hσ_eq, hζ_eq, hθ_eq, hc_eq, hη_eq, hL_eq]; exact hR_le

/-- **Unified delay-independent convergence in expectation for Clipped ASGD**:
for any smoothness constant $L > 0$, suboptimality gap bound $\Delta \geq 0$, sub-Weibull
parameters $\theta, \sigma > 0$, heterogeneity bound $\zeta \geq 0$, concurrency bound
$\tau_C \geq 1$, and target accuracy $\epsilon \in (0, 1)$, the explicit delay-independent parameter
choices $c = \mathrm{expectationClipRadius}(\theta, \sigma, \zeta, \epsilon)$,
$\eta = \mathrm{expectationStepSize}(\theta, \sigma, \zeta, L, c, \epsilon, \tau_C)$, and
$T = \mathrm{expectationHorizon}(\Delta, \eta, \epsilon)$ achieve the $\widetilde{O}$ iteration
complexity bound and guarantee
$$\frac{1}{T}\sum_{t=0}^{T-1}\mathbb{E}\bigl[\|\nabla f(x_t)\|\bigr] \leq \epsilon$$
for every run of Clipped ASGD with parameters $(L, \theta, \sigma, \zeta, c, \eta)$ and initial
suboptimality $\mathbb{E}[f(x_0)] - f^\star \leq \Delta$. -/
theorem expectation_convergence_clipped_asgd
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} {θ σ ζ L Δ ε : ℝ}
    (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hL : 0 < L) (hΔ_nn : 0 ≤ Δ)
    (hτ_C : 1 ≤ τ_C) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    let L_log := expectationLogFactor θ σ ζ ε
    let c := expectationClipRadius θ σ ζ ε
    let η := expectationStepSize θ σ ζ L c ε τ_C
    let T := expectationHorizon Δ η ε
    ε ≤ c ∧ 2 * ζ < c ∧
      2 * Real.sqrt (8 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 4 * ζ ^ 2) ≤ c ∧
      0 < η ∧ η ≤ 1 / (4 * (τ_C : ℝ) * L) ∧ 0 < T ∧
      (T : ℝ) ≤ 2 + expectationComplexityConst θ *
        (((σ ^ 2 * L_log ^ (2 * θ) + ζ ^ 2) * L * Δ) / ε ^ 4 +
          ((σ * L_log ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * L * Δ) / ε ^ 2) ∧
      expectationRateRHS σ ζ θ c η L Δ τ_C T ≤ ε ^ 2 / 32 ∧
      ∀ (run : ClippedASGDRun Ω E n τ_C),
        run.θ = θ → run.σ = σ → run.ζ = ζ → run.L = L → run.c = c → run.η = η →
        (∫ ω, run.f (run.x 0 ω) ∂run.μ) - run.fStar ≤ Δ →
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖run.gradF (run.x t ω)‖ ∂run.μ ≤ ε := by
  have h := expectation_convergence_clipped_asgd_of_x_tilde (Ω := Ω) (E := E) (n := n) (τ_C := τ_C)
    hθ hσ hζ hL hΔ_nn hτ_C hε
  dsimp only at h ⊢
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun run hθe hσe hζe hLe hce hηe hΔ ↦
    h9 run.toClippedASGDBase hθe hσe hζe hLe hce hηe (by simpa only [run.x_tilde_zero] using hΔ)⟩

/-- **Delay-independent convergence in expectation for heterogeneous Clipped ASGD at any horizon
$T' \ge \mathrm{expectationHorizon}(\Delta, \eta, \epsilon)$**. -/
theorem expectation_convergence_heterogeneous_of_horizon_ge
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (run : ClippedASGDRun Ω E n τ_C)
    {Δ ε : ℝ} (hΔ_nn : 0 ≤ Δ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : (∫ ω, run.f (run.x 0 ω) ∂run.μ) - run.fStar ≤ Δ)
    (hc : run.c = expectationClipRadius run.θ run.σ run.ζ ε)
    (hη : run.η = expectationStepSize run.θ run.σ run.ζ run.L run.c ε τ_C)
    {T' : ℕ} (hTT' : expectationHorizon Δ run.η ε ≤ T') :
    (1 / (T' : ℝ)) * ∑ t ∈ Finset.range T', ∫ ω, ‖run.gradF (run.x t ω)‖ ∂run.μ ≤ ε := by
  have hmain :=
    expectation_convergence_clipped_asgd (Ω := Ω) (E := E) (n := n) (τ_C := τ_C)
      run.θ_pos run.σ_pos run.ζ_nonneg run.L_pos hΔ_nn run.τ_C_pos hε
  dsimp only at hmain
  rcases hmain with ⟨hcε, hcζ, hc_noise, hη_pos, hη_le1, hT_pos, _, hR_le, _⟩
  have hη' : run.η =
      expectationStepSize run.θ run.σ run.ζ run.L
        (expectationClipRadius run.θ run.σ run.ζ ε) ε τ_C := by rw [← hc]; exact hη
  rw [hη'] at hTT'
  have hT'_pos : 0 < T' := hT_pos.trans_le hTT'
  have hR_T' : expectationRateRHS run.σ run.ζ run.θ run.c run.η run.L Δ τ_C T' ≤ ε ^ 2 / 32 := by
    rw [hc, hη']
    exact (expectationRateRHS_anti_horizon hΔ_nn hη_pos hT_pos hTT').trans hR_le
  exact run.expectation_convergence_of_rate_le hT'_pos hε.1 hΔ
    (by rw [hη']; exact hη_le1) (by rw [hc]; exact hcε) (by rw [hc]; exact hcζ)
    (by rw [hc]; exact hc_noise) hR_T'

/-- **Delay-independent convergence in expectation for heterogeneous Clipped ASGD
(general $\tilde{x}_0$)** on a `ClippedASGDBase` with
$\mathbb{E}[f(\tilde{x}_0)] - f^\star \leq \Delta$. -/
theorem expectation_convergence_heterogeneous_of_x_tilde
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (base : ClippedASGDBase Ω E n τ_C)
    {Δ ε : ℝ} (hΔ_nn : 0 ≤ Δ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : (∫ ω, base.f (base.xTilde 0 ω) ∂base.μ) - base.fStar ≤ Δ)
    (hc : base.c = expectationClipRadius base.θ base.σ base.ζ ε)
    (hη : base.η = expectationStepSize base.θ base.σ base.ζ base.L base.c ε τ_C) :
    let L_log := expectationLogFactor base.θ base.σ base.ζ ε
    let T := expectationHorizon Δ base.η ε
    0 < T ∧
      (T : ℝ) ≤ 2 + expectationComplexityConst base.θ *
        (((base.σ ^ 2 * L_log ^ (2 * base.θ) + base.ζ ^ 2) * base.L * Δ) / ε ^ 4 +
          ((base.σ * L_log ^ base.θ + base.ζ) * (τ_C : ℝ) * base.L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * base.L * Δ) / ε ^ 2) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖base.gradF (base.x t ω)‖ ∂base.μ ≤ ε := by
  have hmain :=
    expectation_convergence_clipped_asgd_of_x_tilde (Ω := Ω) (E := E) (n := n) (τ_C := τ_C)
      base.θ_pos base.σ_pos base.ζ_nonneg base.L_pos hΔ_nn base.τ_C_pos hε
  dsimp only at hmain ⊢
  rcases hmain with ⟨_, _, _, _, _, hT_pos, hT_tildeO, _, hconv⟩
  have hη' : base.η =
      expectationStepSize base.θ base.σ base.ζ base.L
        (expectationClipRadius base.θ base.σ base.ζ ε) ε τ_C := by rw [← hc]; exact hη
  rw [hη']
  exact ⟨hT_pos, hT_tildeO, hconv base rfl rfl rfl rfl hc hη' hΔ⟩

/-- **Delay-independent convergence in expectation for heterogeneous Clipped ASGD**:
with clipping radius $c$, step size $\eta$, and horizon $T$ chosen via `expectationClipRadius`,
`expectationStepSize`, and `expectationHorizon`, heterogeneous Clipped ASGD achieves
$\frac{1}{T}\sum_{t=0}^{T-1}\mathbb{E}[\|\nabla f(x_t)\|] \leq \epsilon$ within
$$\widetilde{O}\left(\frac{(\sigma^2 + \zeta^2) L \Delta}{\epsilon^4}
+ \frac{(\sigma + \zeta) \tau_C L \Delta}{\epsilon^3}
+ \frac{\tau_C L \Delta}{\epsilon^2}\right)$$
iterations, independently of the maximum delay $\tau_{\max}$. -/
theorem expectation_convergence_heterogeneous
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (run : ClippedASGDRun Ω E n τ_C)
    {Δ ε : ℝ} (hΔ_nn : 0 ≤ Δ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : (∫ ω, run.f (run.x 0 ω) ∂run.μ) - run.fStar ≤ Δ)
    (hc : run.c = expectationClipRadius run.θ run.σ run.ζ ε)
    (hη : run.η = expectationStepSize run.θ run.σ run.ζ run.L run.c ε τ_C) :
    let L_log := expectationLogFactor run.θ run.σ run.ζ ε
    let T := expectationHorizon Δ run.η ε
    0 < T ∧
      (T : ℝ) ≤ 2 + expectationComplexityConst run.θ *
        (((run.σ ^ 2 * L_log ^ (2 * run.θ) + run.ζ ^ 2) * run.L * Δ) / ε ^ 4 +
          ((run.σ * L_log ^ run.θ + run.ζ) * (τ_C : ℝ) * run.L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * run.L * Δ) / ε ^ 2) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖run.gradF (run.x t ω)‖ ∂run.μ ≤ ε :=
  expectation_convergence_heterogeneous_of_x_tilde run.toClippedASGDBase hΔ_nn hε
    (by simpa only [run.x_tilde_zero] using hΔ) hc hη

/-- **Delay-independent convergence in expectation for homogeneous Clipped ASGD (general
$\tilde{x}_0$)** when `base.IsHomogeneous` holds and
$\mathbb{E}[f(\tilde{x}_0)] - f^\star \leq \Delta$. -/
theorem expectation_convergence_homogeneous_of_x_tilde
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (base : ClippedASGDBase Ω E n τ_C) (hhom : base.IsHomogeneous)
    {Δ ε : ℝ} (hΔ_nn : 0 ≤ Δ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : (∫ ω, base.f (base.xTilde 0 ω) ∂base.μ) - base.fStar ≤ Δ)
    (hc : base.c = expectationClipRadius base.θ base.σ 0 ε)
    (hη : base.η = expectationStepSize base.θ base.σ 0 base.L base.c ε τ_C) :
    let L_log := expectationLogFactor base.θ base.σ 0 ε
    let T := expectationHorizon Δ base.η ε
    0 < T ∧
      (T : ℝ) ≤ 2 + expectationComplexityConst base.θ *
        ((base.σ ^ 2 * L_log ^ (2 * base.θ) * base.L * Δ) / ε ^ 4 +
          (base.σ * L_log ^ base.θ * (τ_C : ℝ) * base.L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * base.L * Δ) / ε ^ 2) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖base.gradF (base.x t ω)‖ ∂base.μ ≤ ε := by
  have hζ0 : base.ζ = 0 := (base.isHomogeneous_iff.mp hhom).1
  have hhet := expectation_convergence_heterogeneous_of_x_tilde base hΔ_nn hε hΔ
    (by rw [hζ0]; exact hc) (by rw [hζ0]; exact hη)
  dsimp only at hhet ⊢
  rcases hhet with ⟨hT_pos, hT_le, hconv⟩
  rw [hζ0] at hT_le
  refine ⟨hT_pos, hT_le.trans_eq (by ring), hconv⟩

/-- **Delay-independent convergence in expectation for homogeneous Clipped ASGD**:
when `run.IsHomogeneous` holds ($\zeta = 0$ and $\nabla f_i = \nabla f$ for all workers), choosing
$c = \mathrm{expectationClipRadius}(\theta, \sigma, 0, \epsilon)$,
$\eta = \mathrm{expectationStepSize}(\theta, \sigma, 0, L, c, \epsilon, \tau_C)$, and
$T = \mathrm{expectationHorizon}(\Delta, \eta, \epsilon)$ achieves
$\frac{1}{T}\sum_{t=0}^{T-1}\mathbb{E}[\|\nabla f(x_t)\|] \leq \epsilon$ within
$$\widetilde{O}\left(\frac{\sigma^2 L \Delta}{\epsilon^4}
+ \frac{\sigma \tau_C L \Delta}{\epsilon^3}
+ \frac{\tau_C L \Delta}{\epsilon^2}\right)$$
iterations, independently of $\tau_{\max}$. -/
theorem expectation_convergence_homogeneous
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (run : ClippedASGDRun Ω E n τ_C) (hhom : run.IsHomogeneous)
    {Δ ε : ℝ} (hΔ_nn : 0 ≤ Δ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : (∫ ω, run.f (run.x 0 ω) ∂run.μ) - run.fStar ≤ Δ)
    (hc : run.c = expectationClipRadius run.θ run.σ 0 ε)
    (hη : run.η = expectationStepSize run.θ run.σ 0 run.L run.c ε τ_C) :
    let L_log := expectationLogFactor run.θ run.σ 0 ε
    let T := expectationHorizon Δ run.η ε
    0 < T ∧
      (T : ℝ) ≤ 2 + expectationComplexityConst run.θ *
        ((run.σ ^ 2 * L_log ^ (2 * run.θ) * run.L * Δ) / ε ^ 4 +
          (run.σ * L_log ^ run.θ * (τ_C : ℝ) * run.L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * run.L * Δ) / ε ^ 2) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖run.gradF (run.x t ω)‖ ∂run.μ ≤ ε :=
  expectation_convergence_homogeneous_of_x_tilde run.toClippedASGDBase
    (run.toClippedASGDBase.isHomogeneous_iff.mpr (run.isHomogeneous_iff.mp hhom)) hΔ_nn hε
    (by simpa only [run.x_tilde_zero] using hΔ) hc hη

/-! ### Section 5: Wall-Clock Time Complexity under Fixed Worker Computation Times -/

/-- Explicit $\widetilde{O}$ wall-clock time upper bound
$$\left(\sum_{i \in \mathcal{C}} \frac{1}{s_i}\right)^{-1}
\left(2 + C_\theta \left(
  \frac{\sigma^2 L_{\mathrm{log}}^{2\theta} L \Delta}{\epsilon^4}
  + \frac{\sigma L_{\mathrm{log}}^\theta |\mathcal{C}| L \Delta}{\epsilon^3}
  + \frac{|\mathcal{C}| L \Delta}{\epsilon^2}\right)\right)$$
for homogeneous Clipped ASGD over an active worker set $\mathcal{C}$ with per-gradient computation
time bounds $s_i > 0$. -/
@[nolint defsWithUnderscore]
def harmonicWallClockBound {n : ℕ} (s : Fin n → ℝ) (C : Finset (Fin n))
    (θ σ L Δ ε : ℝ) : ℝ :=
  let L_log := expectationLogFactor θ σ 0 ε
  harmonicStepTime s C *
    (2 + expectationComplexityConst θ *
      ((σ ^ 2 * L_log ^ (2 * θ) * L * Δ) / ε ^ 4 +
        (σ * L_log ^ θ * (#C : ℝ) * L * Δ) / ε ^ 3 +
        ((#C : ℝ) * L * Δ) / ε ^ 2))

/-- Unapplied definitional expansion of `harmonicWallClockBound`. -/
theorem harmonicWallClockBound_def {n : ℕ} :
    harmonicWallClockBound (n := n) = fun s C θ σ L Δ ε ↦
      let L_log := expectationLogFactor θ σ 0 ε
      harmonicStepTime s C *
        (2 + expectationComplexityConst θ *
          ((σ ^ 2 * L_log ^ (2 * θ) * L * Δ) / ε ^ 4 +
            (σ * L_log ^ θ * (#C : ℝ) * L * Δ) / ε ^ 3 +
            ((#C : ℝ) * L * Δ) / ε ^ 2)) := by rfl

/-- Pointwise evaluation formula for `harmonicWallClockBound`. -/
theorem harmonicWallClockBound_apply {n : ℕ} (s : Fin n → ℝ) (C : Finset (Fin n))
    (θ σ L Δ ε : ℝ) :
    harmonicWallClockBound s C θ σ L Δ ε =
      harmonicStepTime s C *
        (2 + expectationComplexityConst θ *
          ((σ ^ 2 * (expectationLogFactor θ σ 0 ε) ^ (2 * θ) * L * Δ) / ε ^ 4 +
            (σ * (expectationLogFactor θ σ 0 ε) ^ θ * (#C : ℝ) * L * Δ) / ε ^ 3 +
            ((#C : ℝ) * L * Δ) / ε ^ 2)) := by rfl

/-- Multiplying the homogeneous oracle horizon $T$ by the asynchronous harmonic step time
$(\sum_{i \in \mathcal{C}} 1 / s_i)^{-1}$ yields a wall-clock time bounded both by
`harmonicWallClockBound` and by the synchronous Minibatch SGD wall-clock time
`minibatchStepTime s C hne * T`. -/
theorem harmonicStepTime_mul_expectationHorizon_le
    {n τ_C : ℕ} {s : Fin n → ℝ} {C : Finset (Fin n)}
    (hne : C.Nonempty) (hs_pos : ∀ i ∈ C, 0 < s i) (hcard : #C = τ_C)
    {θ σ L Δ ε : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (hL : 0 < L) (hΔ_nn : 0 ≤ Δ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    let c := expectationClipRadius θ σ 0 ε
    let η := expectationStepSize θ σ 0 L c ε τ_C
    let T := expectationHorizon Δ η ε
    harmonicStepTime s C * (T : ℝ) ≤ harmonicWallClockBound s C θ σ L Δ ε ∧
      harmonicStepTime s C * (T : ℝ) ≤ minibatchStepTime s C hne * (T : ℝ) := by
  dsimp only
  have hτ_C : 1 ≤ τ_C := by
    rw [← hcard]; exact Finset.Nonempty.card_pos hne
  have hstep_pos : 0 < harmonicStepTime s C := harmonicStepTime_pos hne hs_pos
  have hT_le := expectationHorizon_le_tildeO hθ hσ (le_refl (0 : ℝ)) hL hΔ_nn hτ_C hε
  dsimp only at hT_le
  have hT_hom :
      (expectationHorizon Δ
          (expectationStepSize θ σ 0 L (expectationClipRadius θ σ 0 ε) ε τ_C) ε : ℝ) ≤
        2 + expectationComplexityConst θ *
          ((σ ^ 2 * (expectationLogFactor θ σ 0 ε) ^ (2 * θ) * L * Δ) / ε ^ 4 +
            (σ * (expectationLogFactor θ σ 0 ε) ^ θ * (#C : ℝ) * L * Δ) / ε ^ 3 +
            ((#C : ℝ) * L * Δ) / ε ^ 2) := by
    rw [hcard]; exact hT_le.trans_eq (by ring)
  refine ⟨?_, ?_⟩
  · rw [harmonicWallClockBound_apply]
    exact mul_le_mul_of_nonneg_left hT_hom hstep_pos.le
  · exact mul_le_mul_of_nonneg_right
      (harmonicStepTime_le_minibatchStepTime hne hs_pos) (Nat.cast_nonneg _)

/-- **Wall-clock time complexity for homogeneous Clipped ASGD**:
under the fixed computation model where each active worker $i \in \mathcal{C}$ ($|\mathcal{C}| =
\tau_C$) takes at most $s_i > 0$ seconds per gradient, homogeneous Clipped ASGD reaches
$\epsilon$-stationarity in expectation within wall-clock time
$\mathrm{harmonicStepTime}(s, \mathcal{C}) \cdot T \le \mathrm{harmonicWallClockBound}(s,
\mathcal{C}, \theta, \sigma, L, \Delta, \epsilon)$, and is at least as fast in wall-clock time as
$T$ oracle calls of synchronous Minibatch SGD over $\mathcal{C}$. -/
theorem expectation_wall_clock_convergence_homogeneous
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (run : ClippedASGDRun Ω E n τ_C) (hhom : run.IsHomogeneous)
    {s : Fin n → ℝ} {C : Finset (Fin n)}
    (hne : C.Nonempty) (hs_pos : ∀ i ∈ C, 0 < s i) (hcard : #C = τ_C)
    {Δ ε : ℝ} (hΔ_nn : 0 ≤ Δ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : (∫ ω, run.f (run.x 0 ω) ∂run.μ) - run.fStar ≤ Δ)
    (hc : run.c = expectationClipRadius run.θ run.σ 0 ε)
    (hη : run.η = expectationStepSize run.θ run.σ 0 run.L run.c ε τ_C) :
    let T := expectationHorizon Δ run.η ε
    0 < T ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖run.gradF (run.x t ω)‖ ∂run.μ ≤ ε ∧
      harmonicStepTime s C * (T : ℝ) ≤
        harmonicWallClockBound s C run.θ run.σ run.L Δ ε ∧
      harmonicStepTime s C * (T : ℝ) ≤ minibatchStepTime s C hne * (T : ℝ) := by
  obtain ⟨hT_pos, _, hconv⟩ :=
    expectation_convergence_homogeneous run hhom hΔ_nn hε hΔ hc hη
  have hwc := harmonicStepTime_mul_expectationHorizon_le hne hs_pos hcard
    run.θ_pos run.σ_pos run.L_pos hΔ_nn hε
  dsimp only at hwc ⊢
  have hη' : run.η =
      expectationStepSize run.θ run.σ 0 run.L
        (expectationClipRadius run.θ run.σ 0 ε) ε τ_C := by rw [← hc]; exact hη
  rw [← hη'] at hwc
  exact ⟨hT_pos, hconv, hwc.1, hwc.2⟩

/-- **Optimal concurrency and active-worker subset selection for wall-clock time**:
when $n \ge 1$ and worker computation times $s_i > 0$ are known beforehand, there exists a nonempty
active-worker subset $\mathcal{C}^\star \subseteq \mathrm{Fin}\,n$ (determining concurrency
$\tau_C^\star = |\mathcal{C}^\star| \ge 1$) that minimizes `harmonicWallClockBound` across all
nonempty worker subsets, strictly dominating or matching full concurrency $\mathcal{C} =
\mathrm{Finset.univ}$ as well as every partial-concurrency pool. -/
theorem exists_optimal_worker_subset_wallClockBound
    {n : ℕ} (hn : 0 < n) {s : Fin n → ℝ} (hs_pos : ∀ i : Fin n, 0 < s i)
    {θ σ L Δ ε : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (hL : 0 < L)
    (hΔ : 0 ≤ Δ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C_opt : Finset (Fin n),
      C_opt.Nonempty ∧
      0 < harmonicStepTime s C_opt ∧
      (∀ (C : Finset (Fin n)), C.Nonempty →
        harmonicWallClockBound s C_opt θ σ L Δ ε ≤ harmonicWallClockBound s C θ σ L Δ ε) ∧
      harmonicStepTime s C_opt *
          (expectationHorizon Δ
            (expectationStepSize θ σ 0 L (expectationClipRadius θ σ 0 ε) ε #C_opt) ε : ℝ) ≤
        harmonicWallClockBound s C_opt θ σ L Δ ε := by
  let pool : Finset (Finset (Fin n)) := Finset.univ.filter fun C ↦ C.Nonempty
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hpool_ne : pool.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv_ne⟩⟩
  obtain ⟨C_opt, hC_mem, hC_min⟩ :=
    Finset.exists_min_image pool (fun C ↦ harmonicWallClockBound s C θ σ L Δ ε) hpool_ne
  have hC_ne : C_opt.Nonempty := (Finset.mem_filter.mp hC_mem).2
  refine ⟨C_opt, hC_ne, harmonicStepTime_pos hC_ne (fun i _ ↦ hs_pos i),
    fun C hne ↦ hC_min C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩), ?_⟩
  exact (harmonicStepTime_mul_expectationHorizon_le hC_ne (fun i _ ↦ hs_pos i) rfl
    hθ hσ hL hΔ hε).1

end Papers.arxiv_2606_13287

end
