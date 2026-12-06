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

public import Papers.arxiv_2606_13287.ExpectationConvergence
public import Papers.arxiv_2606_13287.HighProbabilityConvergence
public import Papers.arxiv_2606_13287.StragglerRealization
public import Papers.arxiv_2606_13287.InitialPoolConvergence

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# End-to-End Algorithm Convergence Bridges and Uniform-in-Delay Straggler Guarantees

This module connects the sample-path asynchronous execution models (`AsyncSchedule`,
`InitialPoolSchedule`, and `HomogeneousWorkerSchedule`) and per-worker stochastic gradient oracle
bridges directly to the delay-independent expectation and high-probability convergence theorems of
Samuel Erickson and Mikael Johansson, *Clipping Makes Distributed and Federated Asynchronous SGD
Robust to Stragglers* (`arXiv:2606.13287v1`).

Beyond `AsyncSchedule` bridges (`ClippedASGDRun.ofAdaptedHomogeneousSchedule`,
`ClippedASGDRun.ofUniformHeterogeneousSchedule`, and `algorithm_*`), we provide (via
`Papers.arxiv_2606_13287.InitialPoolConvergence`) direct shifted-by-1 `ClippedASGDBase`
constructors (`ofHomogeneousWorkerSchedule`, `ofUniformInitialPoolSchedule`) and end-to-end
Algorithm 1 and Algorithm 2 convergence theorems (`algorithm1_*`, `algorithm2_*`) directly on
`HomogeneousWorkerSchedule` and `InitialPoolSchedule` with the exact active-pool virtual sequence
`virtualSeqEq557`, avoiding any factor-of-2 warm-up overhead in $\epsilon$. Finally, we instantiate
both convergence modes on `stragglerClippedASGDRun`, showing that one fixed delay-free schedule
`(c, η, T)` achieves $\epsilon$-stationarity uniformly across every straggler delay
$D \in \mathbb{N}$, and give joint-hypothesis non-vacuity witnesses for `InitialPoolSchedule`,
`HomogeneousWorkerSchedule`, and every `algorithm1_*` / `algorithm2_*` / `algorithm_*` theorem.

## Main declarations

* `Papers.arxiv_2606_13287.ClippedASGDRun.ofAdaptedHomogeneousSchedule` and
  `Papers.arxiv_2606_13287.ClippedASGDRun.ofUniformHeterogeneousSchedule`: `ClippedASGDRun` bridges
  for sample-path `AsyncSchedule` families.
* `Papers.arxiv_2606_13287.ClippedASGDBase.ofHomogeneousWorkerSchedule` and
  `Papers.arxiv_2606_13287.ClippedASGDBase.ofUniformInitialPoolSchedule`: shifted-by-1
  `ClippedASGDBase` bridges directly from `HomogeneousWorkerSchedule` and `InitialPoolSchedule`
  using the exact active-pool virtual sequence `virtualSeqEq557`.
* `Papers.arxiv_2606_13287.algorithm1_homogeneous_expectation_convergence` and
  `Papers.arxiv_2606_13287.algorithm1_homogeneous_high_prob_convergence`: direct Algorithm 1
  convergence in expectation and high probability on `HomogeneousWorkerSchedule`.
* `Papers.arxiv_2606_13287.algorithm2_heterogeneous_expectation_convergence` and
  `Papers.arxiv_2606_13287.algorithm2_heterogeneous_high_prob_convergence`: direct Algorithm 2
  convergence in expectation and high probability on `InitialPoolSchedule`.
* `Papers.arxiv_2606_13287.algorithm_homogeneous_expectation_convergence`,
  `Papers.arxiv_2606_13287.algorithm_homogeneous_high_prob_convergence`,
  `Papers.arxiv_2606_13287.algorithm_heterogeneous_expectation_convergence`, and
  `Papers.arxiv_2606_13287.algorithm_heterogeneous_high_prob_convergence`: `AsyncSchedule` bridges.
* `Papers.arxiv_2606_13287.InitialPoolSchedule.sum_norm_grad_le_toAsyncSchedule` and
  `Papers.arxiv_2606_13287.InitialPoolSchedule.avg_norm_grad_le_two_mul_toAsyncSchedule`:
  iterate-stationarity transfer via warm-up embeddings.
* `Papers.arxiv_2606_13287.straggler_expectation_convergence_uniform_in_delay` and
  `Papers.arxiv_2606_13287.straggler_high_prob_convergence_uniform_in_delay`: uniform-in-delay
  guarantees on `stragglerClippedASGDRun D` across all delays $D \in \mathbb{N}$.
* `Papers.arxiv_2606_13287.exists_initialPool_and_homogeneousWorkerSchedule_nondegenerate`,
  `Papers.arxiv_2606_13287.algorithm1_*_witness`, `Papers.arxiv_2606_13287.algorithm2_*_witness`,
  and `Papers.arxiv_2606_13287.algorithm_*_witness`: unconditional joint-hypothesis witnesses.

## Source correspondence

* Algorithm 1 (`main.tex:496-519`), Lemma 4.1 (`main.tex:563-570`), Theorem 4.2
  (`main.tex:576-585`), Theorem 4.3 (`main.tex:604-614`), and Remark 4.1 (`main.tex:637-654`):
  `ClippedASGDBase.ofHomogeneousWorkerSchedule`,
  `algorithm1_homogeneous_expectation_convergence`,
  `algorithm1_homogeneous_high_prob_convergence`,
  `algorithm_homogeneous_expectation_convergence`,
  `algorithm_homogeneous_high_prob_convergence`.
* Algorithm 2 (`main.tex:668-684`), Assumption 5.1 (`main.tex:697-700`), Theorem 5.1
  (`main.tex:702-711`), Theorem 5.2 (`main.tex:724-735`), and Remark 5.2 (`main.tex:750-756`):
  `ClippedASGDBase.ofUniformInitialPoolSchedule`,
  `algorithm2_heterogeneous_expectation_convergence`,
  `algorithm2_heterogeneous_high_prob_convergence`,
  `algorithm_heterogeneous_expectation_convergence`,
  `algorithm_heterogeneous_high_prob_convergence`,
  `straggler_expectation_convergence_uniform_in_delay`,
  `straggler_high_prob_convergence_uniform_in_delay`.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Real
open scoped InnerProductSpace RealInnerProductSpace Gradient ENNReal NNReal Nat Topology

namespace Papers.arxiv_2606_13287

/-! ### Section 1: Sample-Path Schedule Bounds and Per-Worker `ClippedASGDRun` Constructors -/

private lemma norm_virtualSeq_sub_x₀_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n τ_C : ℕ} (sched : AsyncSchedule E n τ_C) {x₀ : E} {η c : ℝ}
    (hx₀ : sched.x₀ = x₀) (hη : sched.η = η) (hc : sched.c = c) (hη_nn : 0 ≤ η) :
    ∀ t : ℕ, ‖virtualSeq sched.x₀ sched.η sched.g t - x₀‖ ≤ (t : ℝ) * (η * c)
  | 0 => by rw [virtualSeq_zero, hx₀, sub_self, norm_zero, Nat.cast_zero, zero_mul]
  | t + 1 => by
    have ih := norm_virtualSeq_sub_x₀_le sched hx₀ hη hc hη_nn t
    have hg : ‖sched.η • sched.g t‖ ≤ η * c := by
      rw [hη, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη_nn]
      exact mul_le_mul_of_nonneg_left ((sched.norm_g_le t).trans_eq hc) hη_nn
    rw [virtualSeq_succ, sub_right_comm]
    calc ‖(virtualSeq sched.x₀ sched.η sched.g t - x₀) - sched.η • sched.g t‖
        ≤ ‖virtualSeq sched.x₀ sched.η sched.g t - x₀‖ + ‖sched.η • sched.g t‖ := norm_sub_le _ _
      _ ≤ (t : ℝ) * (η * c) + η * c := add_le_add ih hg
      _ = ((t + 1 : ℕ) : ℝ) * (η * c) := by push_cast; ring

private lemma norm_sched_x_sub_x₀_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n τ_C : ℕ} (sched : AsyncSchedule E n τ_C) {x₀ : E} {η c : ℝ}
    (hx₀ : sched.x₀ = x₀) (hη : sched.η = η) (hc : sched.c = c) (hη_nn : 0 ≤ η) (t : ℕ) :
    ‖sched.x t - x₀‖ ≤ (t : ℝ) * (η * c) + η * c * (τ_C : ℝ) := by
  have hv : ‖sched.x t - virtualSeq sched.x₀ sched.η sched.g t‖ ≤ η * c * (τ_C : ℝ) := by
    rw [norm_sub_rev]; exact (sched.norm_virtualSeq_sub_le t).trans_eq (by rw [hη, hc])
  have hv0 := norm_virtualSeq_sub_x₀_le sched hx₀ hη hc hη_nn t
  have hsplit : sched.x t - x₀ =
      (sched.x t - virtualSeq sched.x₀ sched.η sched.g t) +
        (virtualSeq sched.x₀ sched.η sched.g t - x₀) := by abel
  rw [hsplit]
  linarith [norm_add_le (sched.x t - virtualSeq sched.x₀ sched.η sched.g t)
    (virtualSeq sched.x₀ sched.η sched.g t - x₀)]

private lemma stronglyMeasurable_virtualSeq_of_sched
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n τ_C : ℕ} (ℱ : Filtration ℕ mΩ) (sched : Ω → AsyncSchedule E n τ_C)
    {x₀ : E} {η c : ℝ} (hx₀ : ∀ ω, (sched ω).x₀ = x₀)
    (hη : ∀ ω, (sched ω).η = η) (hc : ∀ ω, (sched ω).c = c) (hc_nn : 0 ≤ c)
    (hmeas_raw : ∀ t, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ (sched ω).rawGrad t)) :
    ∀ t : ℕ, StronglyMeasurable[ℱ t]
      (fun ω ↦ virtualSeq (sched ω).x₀ (sched ω).η (sched ω).g t)
  | 0 => by simp_rw [virtualSeq_zero, hx₀]; exact stronglyMeasurable_const
  | t + 1 => by
    have ih := (stronglyMeasurable_virtualSeq_of_sched ℱ sched hx₀ hη hc hc_nn hmeas_raw t).mono
      (ℱ.mono (Nat.le_succ t))
    have hg_eq : (fun ω ↦ (sched ω).g t) = fun ω ↦ clip c ((sched ω).rawGrad t) :=
      funext fun ω ↦ by rw [(sched ω).g_eq_clip t, hc ω]
    have hg_meas : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ (sched ω).g t) := by
      rw [hg_eq]; exact (continuous_clip hc_nn).comp_stronglyMeasurable (hmeas_raw t)
    have hstep_eq :
        (fun ω ↦ virtualSeq (sched ω).x₀ (sched ω).η (sched ω).g (t + 1)) =
          fun ω ↦ virtualSeq (sched ω).x₀ (sched ω).η (sched ω).g t - η • (sched ω).g t :=
      funext fun ω ↦ by rw [virtualSeq_succ, hη ω]
    rw [hstep_eq]
    exact ih.sub (hg_meas.const_smul η)

namespace ClippedASGDRun

/-- Construct a homogeneous `ClippedASGDRun` directly from a sample-path family
`sched : Ω → AsyncSchedule E n τ_C` with deterministic initial point `x₀`, an $L$-smooth objective
`IsSmoothObjective f grad_f L f_star`, an arbitrary `ℱ t`-adapted worker-selection rule
`worker t`, and per-worker unbiased stochastic gradients `localRaw t i` with conditional
sub-Weibull noise `(θ, σ)`. The virtual-iterate perturbation bound, global conditional
unbiasedness, sampled sub-Weibull tail bound, and all moment integrability conditions are derived
automatically. -/
@[nolint defsWithUnderscore]
def ofAdaptedHomogeneousSchedule
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (f : E → ℝ) (grad_f : E → E) (L f_star θ σ η c : ℝ) (x₀ : E)
    (sched : Ω → AsyncSchedule E n τ_C) (localRaw : ℕ → Fin n → Ω → E)
    (hx₀_eq : ∀ ω, (sched ω).x₀ = x₀)
    (hη_eq : ∀ ω, (sched ω).η = η) (hc_eq : ∀ ω, (sched ω).c = c)
    (hraw_eq : ∀ t ω, (sched ω).rawGrad t = localRaw t ((sched ω).worker t) ω)
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hη_pos : 0 < η) (hc_pos : 0 < c) (hτ_C_pos : 1 ≤ τ_C)
    (hmeas_x : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ (sched ω).x t))
    (hworker_meas : ∀ t, Measurable[ℱ t] (fun ω ↦ (sched ω).worker t))
    (hlocal_meas : ∀ t i, StronglyMeasurable[ℱ (t + 1)] (localRaw t i))
    (hlocal_int : ∀ t i, Integrable (localRaw t i) μ)
    (hunbiased : ∀ t i, μ[localRaw t i | ℱ t] =ᵐ[μ] fun ω ↦ grad_f ((sched ω).x t))
    (hsw : ∀ t i, IsCondSubWeibull (ℱ t)
      (fun ω ↦ ‖localRaw t i ω - grad_f ((sched ω).x t)‖) μ θ σ) :
    ClippedASGDRun Ω E n τ_C := by
  have hmeas_raw : ∀ t, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ (sched ω).rawGrad t) := fun t ↦ by
    rw [show (fun ω ↦ (sched ω).rawGrad t) = fun ω ↦ localRaw t ((sched ω).worker t) ω from
      funext (hraw_eq t)]
    exact stronglyMeasurable_worker_select
      ((hworker_meas t).mono (ℱ.mono (Nat.le_succ t)) le_rfl) (hlocal_meas t)
  have hmeas_tilde := stronglyMeasurable_virtualSeq_of_sched ℱ sched hx₀_eq hη_eq hc_eq
    hc_pos.le hmeas_raw
  have hmeas_noise : ∀ t,
      Measurable (fun ω ↦ ‖(sched ω).rawGrad t - grad_f ((sched ω).x t)‖) := fun t ↦
    (((hmeas_raw t).mono (ℱ.le (t + 1))).sub
      ((hsmooth.continuous_grad.comp_stronglyMeasurable (hmeas_x t)).mono (ℱ.le t))).norm.measurable
  have horacle := fun t ↦ condExp_rawGrad_of_adapted_homogeneous (ℱ t) (ℱ.le t)
    (hworker_meas t) (hlocal_int t) (hunbiased t)
  have hint_raw : ∀ t, Integrable (fun ω ↦ (sched ω).rawGrad t) μ := fun t ↦ by
    rw [show (fun ω ↦ (sched ω).rawGrad t) = fun ω ↦ localRaw t ((sched ω).worker t) ω from
      funext (hraw_eq t)]
    exact (horacle t).1
  have hcond_raw : ∀ t,
      μ[(fun ω ↦ (sched ω).rawGrad t) | ℱ t] =ᵐ[μ] fun ω ↦ grad_f ((sched ω).x t) := fun t ↦ by
    rw [show (fun ω ↦ (sched ω).rawGrad t) = fun ω ↦ localRaw t ((sched ω).worker t) ω from
      funext (hraw_eq t)]
    exact (horacle t).2
  have hcond_sw : ∀ t, IsCondSubWeibull (ℱ t)
      (fun ω ↦ ‖(sched ω).rawGrad t - grad_f ((sched ω).x t)‖) μ θ σ := fun t ↦ by
    rw [show (fun ω ↦ ‖(sched ω).rawGrad t - grad_f ((sched ω).x t)‖) =
        fun ω ↦ ‖localRaw t ((sched ω).worker t) ω - grad_f ((sched ω).x t)‖ from
      funext fun ω ↦ by rw [hraw_eq t ω]]
    exact isCondSubWeibull_of_adapted_worker (ℱ t) (ℱ.le t) (grad_fi := fun _ ↦ grad_f)
      (hworker_meas t) (hsw t)
  have hint_x := fun t ↦ integrable_grad_and_sq_of_bound (μ := μ) hsmooth
    ((hmeas_x t).mono (ℱ.le t))
    (fun ω ↦ norm_sched_x_sub_x₀_le (sched ω) (hx₀_eq ω) (hη_eq ω) (hc_eq ω) hη_pos.le t)
  have hint_ft := fun t ↦ integrable_obj_of_bound (μ := μ) hsmooth
    ((hmeas_tilde t).mono (ℱ.le t))
    (fun ω ↦ norm_virtualSeq_sub_x₀_le (sched ω) (hx₀_eq ω) (hη_eq ω) (hc_eq ω) hη_pos.le t)
  exact
    { μ := μ, ℱ := ℱ, f := f, gradF := grad_f, gradFi := fun _ ↦ grad_f
      L := L, fStar := f_star, θ := θ, σ := σ, ζ := 0, η := η, c := c
      x := fun t ω ↦ (sched ω).x t
      xTilde := fun t ω ↦ virtualSeq (sched ω).x₀ (sched ω).η (sched ω).g t
      worker := fun t ω ↦ (sched ω).worker t
      rawGrad := fun t ω ↦ (sched ω).rawGrad t
      g := fun t ω ↦ (sched ω).g t
      smooth := hsmooth, het := isBoundedHeterogeneity_homogeneous grad_f
      η_pos := hη_pos, c_pos := hc_pos, τ_C_pos := hτ_C_pos
      stronglyMeasurable_x := hmeas_x, stronglyMeasurable_x_tilde := hmeas_tilde
      stronglyMeasurable_rawGrad := hmeas_raw, measurable_noiseNorm := hmeas_noise
      integrable_rawGrad := hint_raw, integrable_grad_x := fun t ↦ (hint_x t).1
      integrable_norm_grad_x_sq := fun t ↦ (hint_x t).2, integrable_f_x_tilde := hint_ft
      g_eq_clip := fun t ω ↦ by rw [(sched ω).g_eq_clip t, hc_eq ω]
      x_tilde_zero := fun ω ↦ by simp [virtualSeq_zero, (sched ω).x_zero]
      x_tilde_succ := fun t ω ↦ by simp [virtualSeq_succ, hη_eq ω]
      norm_x_tilde_sub_x_le := fun t ω ↦ by
        simpa only [hη_eq ω, hc_eq ω] using (sched ω).norm_virtualSeq_sub_le t
      condExp_rawGrad := hcond_raw, condSubWeibull_noise := hcond_sw }

/-- Every run built by `ofAdaptedHomogeneousSchedule` satisfies `IsHomogeneous`. -/
theorem isHomogeneous_ofAdaptedHomogeneousSchedule
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (f : E → ℝ) (grad_f : E → E) (L f_star θ σ η c : ℝ) (x₀ : E)
    (sched : Ω → AsyncSchedule E n τ_C) (localRaw : ℕ → Fin n → Ω → E)
    (hx₀_eq : ∀ ω, (sched ω).x₀ = x₀)
    (hη_eq : ∀ ω, (sched ω).η = η) (hc_eq : ∀ ω, (sched ω).c = c)
    (hraw_eq : ∀ t ω, (sched ω).rawGrad t = localRaw t ((sched ω).worker t) ω)
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hη_pos : 0 < η) (hc_pos : 0 < c) (hτ_C_pos : 1 ≤ τ_C)
    (hmeas_x : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ (sched ω).x t))
    (hworker_meas : ∀ t, Measurable[ℱ t] (fun ω ↦ (sched ω).worker t))
    (hlocal_meas : ∀ t i, StronglyMeasurable[ℱ (t + 1)] (localRaw t i))
    (hlocal_int : ∀ t i, Integrable (localRaw t i) μ)
    (hunbiased : ∀ t i, μ[localRaw t i | ℱ t] =ᵐ[μ] fun ω ↦ grad_f ((sched ω).x t))
    (hsw : ∀ t i, IsCondSubWeibull (ℱ t)
      (fun ω ↦ ‖localRaw t i ω - grad_f ((sched ω).x t)‖) μ θ σ) :
    (ofAdaptedHomogeneousSchedule μ ℱ f grad_f L f_star θ σ η c x₀ sched localRaw
      hx₀_eq hη_eq hc_eq hraw_eq hsmooth hη_pos hc_pos hτ_C_pos hmeas_x hworker_meas
      hlocal_meas hlocal_int hunbiased hsw).IsHomogeneous := by
  rw [ClippedASGDRun.isHomogeneous_iff]; exact ⟨rfl, fun _ ↦ rfl⟩

/-- Construct a heterogeneous `ClippedASGDRun` directly from a sample-path family
`sched : Ω → AsyncSchedule E n τ_C` with deterministic initial point `x₀`, an $L$-smooth global
objective `IsSmoothObjective f grad_f L f_star`, bounded first-order worker heterogeneity
`IsBoundedHeterogeneity grad_f grad_fi ζ`, independent uniform worker sampling `worker t` relative
to step-data σ-algebras `mData t` (`ℱ t ≤ mData t ≤ ℱ (t + 1)`), and per-worker unbiased
stochastic gradients `localRaw t i` with conditional sub-Weibull noise `(θ, σ)`. -/
@[nolint defsWithUnderscore]
def ofUniformHeterogeneousSchedule
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (hn : 1 ≤ n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (mData : ℕ → MeasurableSpace Ω)
    (hmG : ∀ t, ℱ t ≤ mData t) (hmData : ∀ t, mData t ≤ ℱ (t + 1))
    (f : E → ℝ) (grad_f : E → E) (grad_fi : Fin n → E → E)
    (L f_star θ σ ζ η c : ℝ) (x₀ : E)
    (sched : Ω → AsyncSchedule E n τ_C) (localRaw : ℕ → Fin n → Ω → E)
    (hx₀_eq : ∀ ω, (sched ω).x₀ = x₀)
    (hη_eq : ∀ ω, (sched ω).η = η) (hc_eq : ∀ ω, (sched ω).c = c)
    (hraw_eq : ∀ t ω, (sched ω).rawGrad t = localRaw t ((sched ω).worker t) ω)
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hhet : IsBoundedHeterogeneity grad_f grad_fi ζ)
    (hcont_fi : ∀ i : Fin n, Continuous (grad_fi i))
    (hη_pos : 0 < η) (hc_pos : 0 < c) (hτ_C_pos : 1 ≤ τ_C)
    (hmeas_x : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ (sched ω).x t))
    (hworker_meas : ∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ (sched ω).worker t))
    (hindep : ∀ t,
      Indep (MeasurableSpace.comap (fun ω ↦ (sched ω).worker t) inferInstance) (mData t) μ)
    (hunif : ∀ t (i : Fin n), μ.real {ω | (sched ω).worker t = i} = 1 / (n : ℝ))
    (hlocal_meas : ∀ t i, StronglyMeasurable[mData t] (localRaw t i))
    (hlocal_int : ∀ t i, Integrable (localRaw t i) μ)
    (hunbiased : ∀ t i, μ[localRaw t i | ℱ t] =ᵐ[μ] fun ω ↦ grad_fi i ((sched ω).x t))
    (hsw : ∀ t i, IsCondSubWeibull (ℱ t)
      (fun ω ↦ ‖localRaw t i ω - grad_fi i ((sched ω).x t)‖) μ θ σ) :
    ClippedASGDRun Ω E n τ_C := by
  have hmeas_raw : ∀ t, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ (sched ω).rawGrad t) := fun t ↦ by
    rw [show (fun ω ↦ (sched ω).rawGrad t) = fun ω ↦ localRaw t ((sched ω).worker t) ω from
      funext (hraw_eq t)]
    exact stronglyMeasurable_worker_select (hworker_meas t) fun i ↦
      (hlocal_meas t i).mono (hmData t)
  have hmeas_tilde := stronglyMeasurable_virtualSeq_of_sched ℱ sched hx₀_eq hη_eq hc_eq
    hc_pos.le hmeas_raw
  have hnoise_mData : ∀ t i,
      StronglyMeasurable[mData t]
        (fun ω ↦ localRaw t i ω - grad_fi i ((sched ω).x t)) := fun t i ↦
    (hlocal_meas t i).sub
      (((hcont_fi i).comp_stronglyMeasurable (hmeas_x t)).mono (hmG t))
  have hmeas_noise : ∀ t, Measurable
      (fun ω ↦ ‖(sched ω).rawGrad t - grad_fi ((sched ω).worker t) ((sched ω).x t)‖) := fun t ↦ by
    have hvec : StronglyMeasurable[ℱ (t + 1)]
        (fun ω ↦ (sched ω).rawGrad t - grad_fi ((sched ω).worker t) ((sched ω).x t)) := by
      rw [show (fun ω ↦ (sched ω).rawGrad t - grad_fi ((sched ω).worker t) ((sched ω).x t)) =
          fun ω ↦ localRaw t ((sched ω).worker t) ω -
            grad_fi ((sched ω).worker t) ((sched ω).x t) from
        funext fun ω ↦ by rw [hraw_eq t ω]]
      exact stronglyMeasurable_worker_select (hworker_meas t) fun i ↦
        (hnoise_mData t i).mono (hmData t)
    exact (hvec.mono (ℱ.le (t + 1))).norm.measurable
  have hworker_mΩ : ∀ t, Measurable (fun ω ↦ (sched ω).worker t) := fun t ↦
    (hworker_meas t).mono (ℱ.le (t + 1)) le_rfl
  have horacle := fun t ↦ condExp_rawGrad_of_indep_uniform_worker (ℱ t) (mData t)
    (hmG t) ((hmData t).trans (ℱ.le (t + 1))) hn hhet (hworker_mΩ t) (hindep t) (hunif t)
    (hlocal_meas t) (hlocal_int t) (hunbiased t)
  have hint_raw : ∀ t, Integrable (fun ω ↦ (sched ω).rawGrad t) μ := fun t ↦ by
    rw [show (fun ω ↦ (sched ω).rawGrad t) = fun ω ↦ localRaw t ((sched ω).worker t) ω from
      funext (hraw_eq t)]
    exact (horacle t).1
  have hcond_raw : ∀ t,
      μ[(fun ω ↦ (sched ω).rawGrad t) | ℱ t] =ᵐ[μ] fun ω ↦ grad_f ((sched ω).x t) := fun t ↦ by
    rw [show (fun ω ↦ (sched ω).rawGrad t) = fun ω ↦ localRaw t ((sched ω).worker t) ω from
      funext (hraw_eq t)]
    exact (horacle t).2
  have hcond_sw : ∀ t, IsCondSubWeibull (ℱ t)
      (fun ω ↦ ‖(sched ω).rawGrad t - grad_fi ((sched ω).worker t) ((sched ω).x t)‖) μ θ σ :=
    fun t ↦ by
      rw [show (fun ω ↦ ‖(sched ω).rawGrad t - grad_fi ((sched ω).worker t) ((sched ω).x t)‖) =
          fun ω ↦ ‖localRaw t ((sched ω).worker t) ω -
            grad_fi ((sched ω).worker t) ((sched ω).x t)‖ from
        funext fun ω ↦ by rw [hraw_eq t ω]]
      exact isCondSubWeibull_of_indep_uniform_worker (ℱ t) (mData t)
        (hmG t) ((hmData t).trans (ℱ.le (t + 1))) hn (hworker_mΩ t) (hindep t) (hunif t)
        (fun i ↦ (hnoise_mData t i).norm.measurable) (hsw t)
  have hint_x := fun t ↦ integrable_grad_and_sq_of_bound (μ := μ) hsmooth
    ((hmeas_x t).mono (ℱ.le t))
    (fun ω ↦ norm_sched_x_sub_x₀_le (sched ω) (hx₀_eq ω) (hη_eq ω) (hc_eq ω) hη_pos.le t)
  have hint_ft := fun t ↦ integrable_obj_of_bound (μ := μ) hsmooth
    ((hmeas_tilde t).mono (ℱ.le t))
    (fun ω ↦ norm_virtualSeq_sub_x₀_le (sched ω) (hx₀_eq ω) (hη_eq ω) (hc_eq ω) hη_pos.le t)
  exact
    { μ := μ, ℱ := ℱ, f := f, gradF := grad_f, gradFi := grad_fi
      L := L, fStar := f_star, θ := θ, σ := σ, ζ := ζ, η := η, c := c
      x := fun t ω ↦ (sched ω).x t
      xTilde := fun t ω ↦ virtualSeq (sched ω).x₀ (sched ω).η (sched ω).g t
      worker := fun t ω ↦ (sched ω).worker t
      rawGrad := fun t ω ↦ (sched ω).rawGrad t
      g := fun t ω ↦ (sched ω).g t
      smooth := hsmooth, het := hhet, η_pos := hη_pos, c_pos := hc_pos, τ_C_pos := hτ_C_pos
      stronglyMeasurable_x := hmeas_x, stronglyMeasurable_x_tilde := hmeas_tilde
      stronglyMeasurable_rawGrad := hmeas_raw, measurable_noiseNorm := hmeas_noise
      integrable_rawGrad := hint_raw, integrable_grad_x := fun t ↦ (hint_x t).1
      integrable_norm_grad_x_sq := fun t ↦ (hint_x t).2, integrable_f_x_tilde := hint_ft
      g_eq_clip := fun t ω ↦ by rw [(sched ω).g_eq_clip t, hc_eq ω]
      x_tilde_zero := fun ω ↦ by simp [virtualSeq_zero, (sched ω).x_zero]
      x_tilde_succ := fun t ω ↦ by simp [virtualSeq_succ, hη_eq ω]
      norm_x_tilde_sub_x_le := fun t ω ↦ by
        simpa only [hη_eq ω, hc_eq ω] using (sched ω).norm_virtualSeq_sub_le t
      condExp_rawGrad := hcond_raw, condSubWeibull_noise := hcond_sw }

end ClippedASGDRun

/-! ### Section 2: Direct End-to-End Convergence for Homogeneous & Heterogeneous Algorithms -/

/-- **End-to-end convergence in expectation for homogeneous Clipped ASGD**:
starting directly from `IsSmoothObjective f grad_f L f_star`, per-worker unbiased stochastic
gradients with conditional sub-Weibull noise `(θ, σ)`, and an arbitrary adapted worker-selection
schedule `sched : Ω → AsyncSchedule E n τ_C` initialized at `x₀` with `f x₀ - f_star ≤ Δ`, the
delay-independent schedule `(c, η, T)` achieves
$\frac{1}{T}\sum_{t=0}^{T-1}\mathbb{E}[\|\nabla f(x_t)\|] \le \epsilon$ within the homogeneous
$\widetilde{O}$ oracle complexity bound. -/
theorem algorithm_homogeneous_expectation_convergence
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {f : E → ℝ} {grad_f : E → E} {L f_star θ σ Δ ε : ℝ} {x₀ : E}
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hθ : 0 < θ) (hσ : 0 < σ) (hτ_C : 1 ≤ τ_C) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : f x₀ - f_star ≤ Δ)
    (sched : Ω → AsyncSchedule E n τ_C) (localRaw : ℕ → Fin n → Ω → E)
    (hx₀_eq : ∀ ω, (sched ω).x₀ = x₀)
    (hc_eq : ∀ ω, (sched ω).c = expectationClipRadius θ σ 0 ε)
    (hη_eq : ∀ ω, (sched ω).η =
      expectationStepSize θ σ 0 L (expectationClipRadius θ σ 0 ε) ε τ_C)
    (hraw_eq : ∀ t ω, (sched ω).rawGrad t = localRaw t ((sched ω).worker t) ω)
    (hmeas_x : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ (sched ω).x t))
    (hworker_meas : ∀ t, Measurable[ℱ t] (fun ω ↦ (sched ω).worker t))
    (hlocal_meas : ∀ t i, StronglyMeasurable[ℱ (t + 1)] (localRaw t i))
    (hlocal_int : ∀ t i, Integrable (localRaw t i) μ)
    (hunbiased : ∀ t i, μ[localRaw t i | ℱ t] =ᵐ[μ] fun ω ↦ grad_f ((sched ω).x t))
    (hsw : ∀ t i, IsCondSubWeibull (ℱ t)
      (fun ω ↦ ‖localRaw t i ω - grad_f ((sched ω).x t)‖) μ θ σ) :
    let L_log := expectationLogFactor θ σ 0 ε
    let c := expectationClipRadius θ σ 0 ε
    let η := expectationStepSize θ σ 0 L c ε τ_C
    let T := expectationHorizon Δ η ε
    0 < T ∧
      (T : ℝ) ≤ 2 + expectationComplexityConst θ *
        ((σ ^ 2 * L_log ^ (2 * θ) * L * Δ) / ε ^ 4 +
          (σ * L_log ^ θ * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * L * Δ) / ε ^ 2) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖grad_f ((sched ω).x t)‖ ∂μ ≤ ε := by
  have hΔ_nn : 0 ≤ Δ := (sub_nonneg.mpr (hsmooth.f_star_le x₀)).trans hΔ
  have hmain := expectation_convergence_clipped_asgd (Ω := Ω) (E := E) (n := n) (τ_C := τ_C)
    hθ hσ le_rfl hsmooth.L_pos hΔ_nn hτ_C hε
  dsimp only at hmain ⊢
  rcases hmain with ⟨hcε, _, _, hη_pos, _, _, _, _, _⟩
  let c := expectationClipRadius θ σ 0 ε
  let η := expectationStepSize θ σ 0 L c ε τ_C
  have hc_pos : 0 < c := hε.1.trans_le hcε
  let run := ClippedASGDRun.ofAdaptedHomogeneousSchedule μ ℱ f grad_f L f_star θ σ η c x₀
    sched localRaw hx₀_eq hη_eq hc_eq hraw_eq hsmooth hη_pos hc_pos hτ_C
    hmeas_x hworker_meas hlocal_meas hlocal_int hunbiased hsw
  have hhom : run.IsHomogeneous := ClippedASGDRun.isHomogeneous_ofAdaptedHomogeneousSchedule
    μ ℱ f grad_f L f_star θ σ η c x₀ sched localRaw hx₀_eq hη_eq hc_eq hraw_eq hsmooth
    hη_pos hc_pos hτ_C hmeas_x hworker_meas hlocal_meas hlocal_int hunbiased hsw
  have hΔ_run : (∫ ω, run.f (run.x 0 ω) ∂run.μ) - run.fStar ≤ Δ := by
    change (∫ ω, f ((sched ω).x 0) ∂μ) - f_star ≤ Δ
    have hx0 : (fun ω ↦ f ((sched ω).x 0)) = fun _ ↦ f x₀ :=
      funext fun ω ↦ congrArg f ((sched ω).x_zero.trans (hx₀_eq ω))
    rw [hx0, integral_const, probReal_univ, one_smul]
    exact hΔ
  exact expectation_convergence_homogeneous run hhom hΔ_nn hε hΔ_run rfl rfl

/-- **End-to-end high-probability convergence for homogeneous Clipped ASGD**:
starting directly from `IsSmoothObjective f grad_f L f_star`, per-worker unbiased stochastic
gradients with conditional sub-Weibull noise `(θ, σ)`, and an arbitrary adapted worker-selection
schedule `sched : Ω → AsyncSchedule E n τ_C` initialized at `x₀` with `f x₀ - f_star ≤ Δ`, the
delay-independent schedule `(c, η, T)` achieves
$\mathbb{P}(\frac{1}{T}\sum_{t=0}^{T-1}\|\nabla f(x_t)\| \le \epsilon) \ge 1 - \delta$ within the
homogeneous $\widetilde{O}$ oracle complexity bound. -/
theorem algorithm_homogeneous_high_prob_convergence
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {f : E → ℝ} {grad_f : E → E} {L f_star θ σ Δ ε δ : ℝ} {x₀ : E}
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hθ : 0 < θ) (hσ : 0 < σ) (hτ_C : 1 ≤ τ_C)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : f x₀ - f_star ≤ Δ)
    (sched : Ω → AsyncSchedule E n τ_C) (localRaw : ℕ → Fin n → Ω → E)
    (hx₀_eq : ∀ ω, (sched ω).x₀ = x₀)
    (hc_eq : ∀ ω, (sched ω).c = highProbClipRadius θ σ 0 L Δ ε δ τ_C)
    (hη_eq : ∀ ω, (sched ω).η =
      highProbStepSize L (highProbClipRadius θ σ 0 L Δ ε δ τ_C) ε τ_C)
    (hraw_eq : ∀ t ω, (sched ω).rawGrad t = localRaw t ((sched ω).worker t) ω)
    (hmeas_x : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ (sched ω).x t))
    (hworker_meas : ∀ t, Measurable[ℱ t] (fun ω ↦ (sched ω).worker t))
    (hlocal_meas : ∀ t i, StronglyMeasurable[ℱ (t + 1)] (localRaw t i))
    (hlocal_int : ∀ t i, Integrable (localRaw t i) μ)
    (hunbiased : ∀ t i, μ[localRaw t i | ℱ t] =ᵐ[μ] fun ω ↦ grad_f ((sched ω).x t))
    (hsw : ∀ t i, IsCondSubWeibull (ℱ t)
      (fun ω ↦ ‖localRaw t i ω - grad_f ((sched ω).x t)‖) μ θ σ) :
    let T := highProbHorizon θ σ 0 L Δ ε δ τ_C
    let L_eff := highProbEffectiveLog θ σ 0 L Δ ε δ τ_C
    0 < T ∧
      1 - δ ≤ μ.real {ω |
        (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖grad_f ((sched ω).x t)‖) ≤ ε} ∧
      (T : ℝ) ≤ 2 + highProbComplexityConst *
        ((σ ^ 2 * L_eff ^ (2 * θ) * L * Δ) / ε ^ 4 +
          (σ * L_eff ^ θ * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * L * Δ) / ε ^ 2 +
          (σ ^ 2 * L_eff ^ (2 * θ) * Real.log (2 / δ)) / ε ^ 2 +
          Real.log (2 / δ)) := by
  have hΔ_nn : 0 ≤ Δ := (sub_nonneg.mpr (hsmooth.f_star_le x₀)).trans hΔ
  have hmain := high_prob_convergence_clipped_asgd (Ω := Ω) (E := E) (n := n) (τ_C := τ_C)
    hθ hσ le_rfl hsmooth.L_pos hΔ_nn hτ_C hε hδ
  dsimp only at hmain ⊢
  rcases hmain with ⟨hcε, _, _, hη_pos, _, _, _, _, _⟩
  let c := highProbClipRadius θ σ 0 L Δ ε δ τ_C
  let η := highProbStepSize L c ε τ_C
  have hc_pos : 0 < c := hε.1.trans_le hcε
  let run := ClippedASGDRun.ofAdaptedHomogeneousSchedule μ ℱ f grad_f L f_star θ σ η c x₀
    sched localRaw hx₀_eq hη_eq hc_eq hraw_eq hsmooth hη_pos hc_pos hτ_C
    hmeas_x hworker_meas hlocal_meas hlocal_int hunbiased hsw
  have hhom : run.IsHomogeneous := ClippedASGDRun.isHomogeneous_ofAdaptedHomogeneousSchedule
    μ ℱ f grad_f L f_star θ σ η c x₀ sched localRaw hx₀_eq hη_eq hc_eq hraw_eq hsmooth
    hη_pos hc_pos hτ_C hmeas_x hworker_meas hlocal_meas hlocal_int hunbiased hsw
  have hΔ_run : ∀ ω, run.f (run.x 0 ω) - run.fStar ≤ Δ := fun ω ↦ by
    change f ((sched ω).x 0) - f_star ≤ Δ
    rw [(sched ω).x_zero, hx₀_eq ω]; exact hΔ
  exact high_prob_convergence_homogeneous run hhom hε hδ hΔ_run rfl rfl

/-- **End-to-end convergence in expectation for heterogeneous Clipped ASGD**:
starting directly from `IsSmoothObjective f grad_f L f_star`, bounded first-order worker
heterogeneity `IsBoundedHeterogeneity grad_f grad_fi ζ`, independent uniform worker sampling, and
per-worker unbiased stochastic gradients with conditional sub-Weibull noise `(θ, σ)`, the
delay-independent schedule `(c, η, T)` achieves
$\frac{1}{T}\sum_{t=0}^{T-1}\mathbb{E}[\|\nabla f(x_t)\|] \le \epsilon$ within the heterogeneous
$\widetilde{O}$ oracle complexity bound. -/
theorem algorithm_heterogeneous_expectation_convergence
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (hn : 1 ≤ n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (mData : ℕ → MeasurableSpace Ω)
    (hmG : ∀ t, ℱ t ≤ mData t) (hmData : ∀ t, mData t ≤ ℱ (t + 1))
    {f : E → ℝ} {grad_f : E → E} {grad_fi : Fin n → E → E}
    {L f_star θ σ ζ Δ ε : ℝ} {x₀ : E}
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hhet : IsBoundedHeterogeneity grad_f grad_fi ζ)
    (hcont_fi : ∀ i : Fin n, Continuous (grad_fi i))
    (hθ : 0 < θ) (hσ : 0 < σ) (hτ_C : 1 ≤ τ_C) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : f x₀ - f_star ≤ Δ)
    (sched : Ω → AsyncSchedule E n τ_C) (localRaw : ℕ → Fin n → Ω → E)
    (hx₀_eq : ∀ ω, (sched ω).x₀ = x₀)
    (hc_eq : ∀ ω, (sched ω).c = expectationClipRadius θ σ ζ ε)
    (hη_eq : ∀ ω, (sched ω).η =
      expectationStepSize θ σ ζ L (expectationClipRadius θ σ ζ ε) ε τ_C)
    (hraw_eq : ∀ t ω, (sched ω).rawGrad t = localRaw t ((sched ω).worker t) ω)
    (hmeas_x : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ (sched ω).x t))
    (hworker_meas : ∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ (sched ω).worker t))
    (hindep : ∀ t,
      Indep (MeasurableSpace.comap (fun ω ↦ (sched ω).worker t) inferInstance) (mData t) μ)
    (hunif : ∀ t (i : Fin n), μ.real {ω | (sched ω).worker t = i} = 1 / (n : ℝ))
    (hlocal_meas : ∀ t i, StronglyMeasurable[mData t] (localRaw t i))
    (hlocal_int : ∀ t i, Integrable (localRaw t i) μ)
    (hunbiased : ∀ t i, μ[localRaw t i | ℱ t] =ᵐ[μ] fun ω ↦ grad_fi i ((sched ω).x t))
    (hsw : ∀ t i, IsCondSubWeibull (ℱ t)
      (fun ω ↦ ‖localRaw t i ω - grad_fi i ((sched ω).x t)‖) μ θ σ) :
    let L_log := expectationLogFactor θ σ ζ ε
    let c := expectationClipRadius θ σ ζ ε
    let η := expectationStepSize θ σ ζ L c ε τ_C
    let T := expectationHorizon Δ η ε
    0 < T ∧
      (T : ℝ) ≤ 2 + expectationComplexityConst θ *
        (((σ ^ 2 * L_log ^ (2 * θ) + ζ ^ 2) * L * Δ) / ε ^ 4 +
          ((σ * L_log ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * L * Δ) / ε ^ 2) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖grad_f ((sched ω).x t)‖ ∂μ ≤ ε := by
  have hΔ_nn : 0 ≤ Δ := (sub_nonneg.mpr (hsmooth.f_star_le x₀)).trans hΔ
  have hmain := expectation_convergence_clipped_asgd (Ω := Ω) (E := E) (n := n) (τ_C := τ_C)
    hθ hσ hhet.zeta_nonneg hsmooth.L_pos hΔ_nn hτ_C hε
  dsimp only at hmain ⊢
  rcases hmain with ⟨hcε, _, _, hη_pos, _, _, _, _, _⟩
  let c := expectationClipRadius θ σ ζ ε
  let η := expectationStepSize θ σ ζ L c ε τ_C
  have hc_pos : 0 < c := hε.1.trans_le hcε
  let run := ClippedASGDRun.ofUniformHeterogeneousSchedule hn μ ℱ mData hmG hmData
    f grad_f grad_fi L f_star θ σ ζ η c x₀ sched localRaw hx₀_eq hη_eq hc_eq hraw_eq
    hsmooth hhet hcont_fi hη_pos hc_pos hτ_C hmeas_x hworker_meas hindep hunif
    hlocal_meas hlocal_int hunbiased hsw
  have hΔ_run : (∫ ω, run.f (run.x 0 ω) ∂run.μ) - run.fStar ≤ Δ := by
    change (∫ ω, f ((sched ω).x 0) ∂μ) - f_star ≤ Δ
    have hx0 : (fun ω ↦ f ((sched ω).x 0)) = fun _ ↦ f x₀ :=
      funext fun ω ↦ congrArg f ((sched ω).x_zero.trans (hx₀_eq ω))
    rw [hx0, integral_const, probReal_univ, one_smul]
    exact hΔ
  exact expectation_convergence_heterogeneous run hΔ_nn hε hΔ_run rfl rfl

/-- **End-to-end high-probability convergence for heterogeneous Clipped ASGD**:
starting directly from `IsSmoothObjective f grad_f L f_star`, bounded first-order worker
heterogeneity `IsBoundedHeterogeneity grad_f grad_fi ζ`, independent uniform worker sampling, and
per-worker unbiased stochastic gradients with conditional sub-Weibull noise `(θ, σ)`, the
delay-independent schedule `(c, η, T)` achieves
$\mathbb{P}(\frac{1}{T}\sum_{t=0}^{T-1}\|\nabla f(x_t)\| \le \epsilon) \ge 1 - \delta$ within the
heterogeneous $\widetilde{O}$ oracle complexity bound. -/
theorem algorithm_heterogeneous_high_prob_convergence
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (hn : 1 ≤ n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (mData : ℕ → MeasurableSpace Ω)
    (hmG : ∀ t, ℱ t ≤ mData t) (hmData : ∀ t, mData t ≤ ℱ (t + 1))
    {f : E → ℝ} {grad_f : E → E} {grad_fi : Fin n → E → E}
    {L f_star θ σ ζ Δ ε δ : ℝ} {x₀ : E}
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hhet : IsBoundedHeterogeneity grad_f grad_fi ζ)
    (hcont_fi : ∀ i : Fin n, Continuous (grad_fi i))
    (hθ : 0 < θ) (hσ : 0 < σ) (hτ_C : 1 ≤ τ_C)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : f x₀ - f_star ≤ Δ)
    (sched : Ω → AsyncSchedule E n τ_C) (localRaw : ℕ → Fin n → Ω → E)
    (hx₀_eq : ∀ ω, (sched ω).x₀ = x₀)
    (hc_eq : ∀ ω, (sched ω).c = highProbClipRadius θ σ ζ L Δ ε δ τ_C)
    (hη_eq : ∀ ω, (sched ω).η =
      highProbStepSize L (highProbClipRadius θ σ ζ L Δ ε δ τ_C) ε τ_C)
    (hraw_eq : ∀ t ω, (sched ω).rawGrad t = localRaw t ((sched ω).worker t) ω)
    (hmeas_x : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ (sched ω).x t))
    (hworker_meas : ∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ (sched ω).worker t))
    (hindep : ∀ t,
      Indep (MeasurableSpace.comap (fun ω ↦ (sched ω).worker t) inferInstance) (mData t) μ)
    (hunif : ∀ t (i : Fin n), μ.real {ω | (sched ω).worker t = i} = 1 / (n : ℝ))
    (hlocal_meas : ∀ t i, StronglyMeasurable[mData t] (localRaw t i))
    (hlocal_int : ∀ t i, Integrable (localRaw t i) μ)
    (hunbiased : ∀ t i, μ[localRaw t i | ℱ t] =ᵐ[μ] fun ω ↦ grad_fi i ((sched ω).x t))
    (hsw : ∀ t i, IsCondSubWeibull (ℱ t)
      (fun ω ↦ ‖localRaw t i ω - grad_fi i ((sched ω).x t)‖) μ θ σ) :
    let T := highProbHorizon θ σ ζ L Δ ε δ τ_C
    let L_eff := highProbEffectiveLog θ σ ζ L Δ ε δ τ_C
    0 < T ∧
      1 - δ ≤ μ.real {ω |
        (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖grad_f ((sched ω).x t)‖) ≤ ε} ∧
      (T : ℝ) ≤ 2 + highProbComplexityConst *
        (((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * L * Δ) / ε ^ 4 +
          ((σ * L_eff ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * L * Δ) / ε ^ 2 +
          ((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * Real.log (2 / δ)) / ε ^ 2 +
          Real.log (2 / δ)) := by
  have hΔ_nn : 0 ≤ Δ := (sub_nonneg.mpr (hsmooth.f_star_le x₀)).trans hΔ
  have hmain := high_prob_convergence_clipped_asgd (Ω := Ω) (E := E) (n := n) (τ_C := τ_C)
    hθ hσ hhet.zeta_nonneg hsmooth.L_pos hΔ_nn hτ_C hε hδ
  dsimp only at hmain ⊢
  rcases hmain with ⟨hcε, _, _, hη_pos, _, _, _, _, _⟩
  let c := highProbClipRadius θ σ ζ L Δ ε δ τ_C
  let η := highProbStepSize L c ε τ_C
  have hc_pos : 0 < c := hε.1.trans_le hcε
  let run := ClippedASGDRun.ofUniformHeterogeneousSchedule hn μ ℱ mData hmG hmData
    f grad_f grad_fi L f_star θ σ ζ η c x₀ sched localRaw hx₀_eq hη_eq hc_eq hraw_eq
    hsmooth hhet hcont_fi hη_pos hc_pos hτ_C hmeas_x hworker_meas hindep hunif
    hlocal_meas hlocal_int hunbiased hsw
  have hΔ_run : ∀ ω, run.f (run.x 0 ω) - run.fStar ≤ Δ := fun ω ↦ by
    change f ((sched ω).x 0) - f_star ≤ Δ
    rw [(sched ω).x_zero, hx₀_eq ω]; exact hΔ
  exact high_prob_convergence_heterogeneous run hε hδ hΔ_run rfl rfl

/-! ### Section 3: Stationarity Transfer for `InitialPoolSchedule` Warm-Up Embeddings -/

namespace InitialPoolSchedule

/-- For any `InitialPoolSchedule`, the sum of gradient norms along `sched.x 0, ..., sched.x (T - 1)`
is bounded by the sum along the first `(τ_C - 1) + T` iterates of its warm-up embedding
`sched.toAsyncSchedule`. -/
theorem sum_norm_grad_le_toAsyncSchedule
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n τ_C : ℕ} (sched : InitialPoolSchedule E n τ_C) (hτ : 1 ≤ τ_C)
    (grad_f : E → E) (rawGrad₀ : Fin n → E)
    (hclip₀ : ∀ i ∈ sched.C₀, sched.g₀ i = clip sched.c (rawGrad₀ i))
    (worker : ℕ → Fin n) (rawGrad : ℕ → E)
    (hclip : ∀ t, sched.g (t + 1) = clip sched.c (rawGrad (t + 1))) (T : ℕ) :
    (∑ t ∈ Finset.range T, ‖grad_f (sched.x t)‖) ≤
      ∑ s ∈ Finset.range (τ_C - 1 + T),
        ‖grad_f ((sched.toAsyncSchedule hτ rawGrad₀ hclip₀ worker rawGrad hclip).x s)‖ := by
  let emb := sched.toAsyncSchedule hτ rawGrad₀ hclip₀ worker rawGrad hclip
  rw [Finset.sum_range_add]
  have htail :
      (∑ t ∈ Finset.range T, ‖grad_f (emb.x (τ_C - 1 + t))‖) =
        ∑ t ∈ Finset.range T, ‖grad_f (sched.x t)‖ :=
    Finset.sum_congr rfl fun t _ ↦ by
      dsimp [emb]; rw [sched.toAsyncSchedule_x_add hτ rawGrad₀ hclip₀ worker rawGrad hclip t]
  rw [htail]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- When the horizon satisfies `1 ≤ T` and `τ_C - 1 ≤ T`, the average gradient norm over `T`
iterations of an `InitialPoolSchedule` is at most twice the average gradient norm over
`(τ_C - 1) + T` iterations of `sched.toAsyncSchedule`. -/
theorem avg_norm_grad_le_two_mul_toAsyncSchedule
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n τ_C : ℕ} (sched : InitialPoolSchedule E n τ_C) (hτ : 1 ≤ τ_C)
    (grad_f : E → E) (rawGrad₀ : Fin n → E)
    (hclip₀ : ∀ i ∈ sched.C₀, sched.g₀ i = clip sched.c (rawGrad₀ i))
    (worker : ℕ → Fin n) (rawGrad : ℕ → E)
    (hclip : ∀ t, sched.g (t + 1) = clip sched.c (rawGrad (t + 1)))
    {T : ℕ} (hT : 1 ≤ T) (hτT : τ_C - 1 ≤ T) :
    (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖grad_f (sched.x t)‖) ≤
      2 * ((1 / ((τ_C - 1 + T : ℕ) : ℝ)) *
        ∑ s ∈ Finset.range (τ_C - 1 + T),
          ‖grad_f ((sched.toAsyncSchedule hτ rawGrad₀ hclip₀ worker rawGrad hclip).x s)‖) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have htot_pos : (0 : ℝ) < ((τ_C - 1 + T : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have htot_le : ((τ_C - 1 + T : ℕ) : ℝ) ≤ 2 * (T : ℝ) := by
    have : τ_C - 1 + T ≤ 2 * T := by omega
    exact_mod_cast this
  have hinv_le : 1 / (T : ℝ) ≤ 2 * (1 / ((τ_C - 1 + T : ℕ) : ℝ)) := by
    rw [mul_one_div, div_le_div_iff₀ hT_pos htot_pos]; linarith
  let S_emb := ∑ s ∈ Finset.range (τ_C - 1 + T),
    ‖grad_f ((sched.toAsyncSchedule hτ rawGrad₀ hclip₀ worker rawGrad hclip).x s)‖
  have hS_nn : 0 ≤ S_emb := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsum := sched.sum_norm_grad_le_toAsyncSchedule hτ grad_f rawGrad₀ hclip₀ worker rawGrad
    hclip T
  calc (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖grad_f (sched.x t)‖)
      ≤ (1 / (T : ℝ)) * S_emb := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (2 * (1 / ((τ_C - 1 + T : ℕ) : ℝ))) * S_emb := mul_le_mul_of_nonneg_right hinv_le hS_nn
    _ = 2 * ((1 / ((τ_C - 1 + T : ℕ) : ℝ)) * S_emb) := mul_assoc _ _ _

end InitialPoolSchedule

/-! ### Section 4: Uniform-in-Delay Convergence on the Heavy-Tailed Straggler Realization -/

/-- **Uniform-in-delay expectation convergence on `stragglerClippedASGDRun`**:
for any heavy-tailed sub-Weibull parameters `θ, σ > 0`, worker heterogeneity `ζ ≥ 0` (covering both
homogeneous `ζ = 0` and strictly heterogeneous `ζ > 0` regimes), and target accuracy
`ε ∈ (0, 1)`, one single delay-free choice of `(c, η, T)` guarantees
$\frac{1}{T}\sum_{t=0}^{T-1}\mathbb{E}[\|\nabla f(x_t)\|] \le \epsilon$ simultaneously for **every**
straggler delay $D \in \mathbb{N}$ on the non-degenerate product-measure realization
`stragglerClippedASGDRun D`. -/
theorem straggler_expectation_convergence_uniform_in_delay
    {θ σ ζ ε : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    let L_log := expectationLogFactor θ σ ζ ε
    let c := expectationClipRadius θ σ ζ ε
    let η := expectationStepSize θ σ ζ 1 c ε 2
    let T := expectationHorizon (1 / 2) η ε
    0 < c ∧ 0 < η ∧ 0 < T ∧
      (T : ℝ) ≤ 2 + expectationComplexityConst θ *
        (((σ ^ 2 * L_log ^ (2 * θ) + ζ ^ 2) * 1 * (1 / 2)) / ε ^ 4 +
          ((σ * L_log ^ θ + ζ) * 2 * 1 * (1 / 2)) / ε ^ 3 +
          (2 * 1 * (1 / 2)) / ε ^ 2) ∧
      ∀ (D : ℕ) (hc : 0 < c) (hη : 0 < η),
        let run := stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc
        (∀ ω, run.x 0 ω ≠ 0 ∧ run.f (run.x 0 ω) - run.fStar = 1 / 2) ∧
          (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖run.gradF (run.x t ω)‖ ∂run.μ ≤ ε := by
  have hmain := expectation_convergence_clipped_asgd
    (Ω := StragglerSampleSpace) (E := EuclideanVec 2) (n := 2) (τ_C := 2)
    hθ hσ hζ zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by omega : 1 ≤ 2) hε
  dsimp only at hmain ⊢
  rcases hmain with ⟨hcε, _, _, hη_pos, _, hT_pos, htildeO, _, hconv⟩
  have hc_pos : 0 < expectationClipRadius θ σ ζ ε := hε.1.trans_le hcε
  refine ⟨hc_pos, hη_pos, hT_pos, by simpa using htildeO, fun D hc hη ↦ ?_⟩
  let run := stragglerClippedASGDRun D θ σ ζ
    (expectationStepSize θ σ ζ 1 (expectationClipRadius θ σ ζ ε) ε 2)
    (expectationClipRadius θ σ ζ ε) hθ hσ hζ hη hc
  have hinit : ∀ ω, run.x 0 ω ≠ 0 ∧ run.f (run.x 0 ω) - run.fStar = 1 / 2 :=
    stragglerClippedASGDRun_initial_nondegenerate D θ σ ζ _ _ hθ hσ hζ hη hc
  have hΔ : (∫ ω, run.f (run.x 0 ω) ∂run.μ) - run.fStar ≤ 1 / 2 := by
    have hf0 : ∀ ω, run.f (run.x 0 ω) = 1 / 2 := fun ω ↦ by
      have h := (hinit ω).2; simp only [run, stragglerClippedASGDRun_f_star, sub_zero] at h; exact h
    simp_rw [hf0]
    simp [run]
  exact ⟨hinit, hconv run (by simp [run]) (by simp [run]) (by simp [run]) (by simp [run])
    (by simp [run]) (by simp [run]) hΔ⟩

/-- **Uniform-in-delay high-probability convergence on `stragglerClippedASGDRun`**:
for any heavy-tailed sub-Weibull parameters `θ, σ > 0`, worker heterogeneity `ζ ≥ 0`, target
accuracy `ε ∈ (0, 1)`, and failure probability `δ ∈ (0, 1)`, one single delay-free choice of
`(c, η, T)` guarantees
$\mathbb{P}(\frac{1}{T}\sum_{t=0}^{T-1}\|\nabla f(x_t)\| \le \epsilon) \ge 1 - \delta$
simultaneously for **every** straggler delay $D \in \mathbb{N}$ on `stragglerClippedASGDRun D`. -/
theorem straggler_high_prob_convergence_uniform_in_delay
    {θ σ ζ ε δ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let c := highProbClipRadius θ σ ζ 1 (1 / 2) ε δ 2
    let η := highProbStepSize 1 c ε 2
    let T := highProbHorizon θ σ ζ 1 (1 / 2) ε δ 2
    let L_eff := highProbEffectiveLog θ σ ζ 1 (1 / 2) ε δ 2
    0 < c ∧ 0 < η ∧ 0 < T ∧
      (T : ℝ) ≤ 2 + highProbComplexityConst *
        (((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * 1 * (1 / 2)) / ε ^ 4 +
          ((σ * L_eff ^ θ + ζ) * 2 * 1 * (1 / 2)) / ε ^ 3 +
          (2 * 1 * (1 / 2)) / ε ^ 2 +
          ((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * Real.log (2 / δ)) / ε ^ 2 +
          Real.log (2 / δ)) ∧
      ∀ (D : ℕ) (hc : 0 < c) (hη : 0 < η),
        let run := stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc
        (∀ ω, run.x 0 ω ≠ 0 ∧ run.f (run.x 0 ω) - run.fStar = 1 / 2) ∧
          1 - δ ≤ run.μ.real {ω |
            (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖run.gradF (run.x t ω)‖) ≤ ε} := by
  have hmain := high_prob_convergence_clipped_asgd
    (Ω := StragglerSampleSpace) (E := EuclideanVec 2) (n := 2) (τ_C := 2)
    hθ hσ hζ zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by omega : 1 ≤ 2) hε hδ
  dsimp only at hmain ⊢
  rcases hmain with ⟨hcε, _, _, hη_pos, _, hT_pos, _, htildeO, hconv⟩
  have hc_pos : 0 < highProbClipRadius θ σ ζ 1 (1 / 2) ε δ 2 := hε.1.trans_le hcε
  refine ⟨hc_pos, hη_pos, hT_pos, by simpa using htildeO, fun D hc hη ↦ ?_⟩
  let run := stragglerClippedASGDRun D θ σ ζ
    (highProbStepSize 1 (highProbClipRadius θ σ ζ 1 (1 / 2) ε δ 2) ε 2)
    (highProbClipRadius θ σ ζ 1 (1 / 2) ε δ 2) hθ hσ hζ hη hc
  have hinit : ∀ ω, run.x 0 ω ≠ 0 ∧ run.f (run.x 0 ω) - run.fStar = 1 / 2 :=
    stragglerClippedASGDRun_initial_nondegenerate D θ σ ζ _ _ hθ hσ hζ hη hc
  exact ⟨hinit, hconv run (by simp [run]) (by simp [run]) (by simp [run]) (by simp [run])
    (by simp [run]) (by simp [run]) (fun ω ↦ (hinit ω).2.le)⟩

/-! ### Section 5: Non-Degenerate Initial-Pool and Algorithm 1–2 Witnesses -/

private def initialPoolDoneD (D t : ℕ) : Fin 2 ⊕ ℕ :=
  if t = 0 then Sum.inl 0 else if t = D then Sum.inl 1 else Sum.inr (t - 1)

private def initialPoolNextWorkerD (D t : ℕ) : Fin 2 := if t < D then 0 else 1

private def initialPoolInFlightD (D t : ℕ) : Finset (Fin 2 ⊕ ℕ) :=
  if t = 0 then {Sum.inl 0, Sum.inl 1}
  else if t ≤ D then {Sum.inl 1, Sum.inr (t - 1)}
  else {Sum.inr (D - 1), Sum.inr (t - 1)}

private lemma taskWorker_initialPoolDoneD {D : ℕ} (hD : 1 ≤ D) (t : ℕ) :
    Sum.elim id (initialPoolNextWorkerD D) (initialPoolDoneD D t) =
      initialPoolNextWorkerD D t := by
  dsimp [initialPoolDoneD]
  by_cases ht0 : t = 0
  · subst ht0; simp [initialPoolNextWorkerD, Nat.pos_of_ne_zero (by omega : D ≠ 0)]
  · by_cases htD : t = D
    · subst htD; simp [initialPoolNextWorkerD, ht0]
    · have hlt : t - 1 < D ↔ t < D := by omega
      simp [initialPoolNextWorkerD, ht0, htD, hlt]

private def initialPoolX (D : ℕ) (θ σ ζ η c : ℝ)
    (worker : ℕ → StragglerSampleSpace → Fin 2) (ω : StragglerSampleSpace) :
    ℕ → EuclideanVec 2
  | 0 => stragglerE0
  | t + 1 =>
    let x_t := initialPoolX D θ σ ζ η c worker ω t
    let stepGrad :=
      if t = 0 then clip c (stragglerGradFi ζ 0 stragglerE0 + stragglerNoiseVec θ σ (ω 0))
      else if t = D then clip c (stragglerGradFi ζ 1 stragglerE0 + stragglerNoiseVec θ σ (ω 0))
      else clip c (stragglerGradFi ζ (worker t ω) x_t + stragglerNoiseVec θ σ (ω t))
    x_t - η • stepGrad

private def initialPoolHomogeneousSchedule {D : ℕ} (hD : 1 ≤ D) (θ σ ζ η c : ℝ)
    (hη : 0 ≤ η) (hc : 0 ≤ c) (worker : ℕ → StragglerSampleSpace → Fin 2)
    (ω : StragglerSampleSpace) : HomogeneousWorkerSchedule (EuclideanVec 2) 2 2 where
  x₀ := stragglerE0
  η := η
  c := c
  η_nonneg := hη
  c_nonneg := hc
  C₀ := Finset.univ
  card_C₀ := by simp
  g₀ := fun i ↦ clip c (stragglerGradFi ζ i stragglerE0 + stragglerNoiseVec θ σ (ω 0))
  g := fun k ↦ match k with
    | 0 => 0
    | s + 1 => clip c
      (stragglerGradFi ζ (worker (s + 1) ω)
        (initialPoolX D θ σ ζ η c worker ω (s + 1)) + stragglerNoiseVec θ σ (ω (s + 1)))
  x := initialPoolX D θ σ ζ η c worker ω
  inFlight := initialPoolInFlightD D
  done := initialPoolDoneD D
  norm_g₀_le := fun _ _ ↦ norm_clip_le hc _
  norm_g_le := fun k hk ↦ by cases k with | zero => omega | succ _ => exact norm_clip_le hc _
  x_zero := rfl
  inFlight_zero := by
    ext k; rcases k with i | s
    · fin_cases i <;> simp [initialPoolInFlightD]
    · simp [initialPoolInFlightD]
  done_mem := fun t ↦ by
    dsimp [initialPoolDoneD, initialPoolInFlightD]; split_ifs <;> simp; omega
  inFlight_succ := fun t ↦ by
    dsimp [initialPoolInFlightD, initialPoolDoneD]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [↓reduceIte, show (1 : ℕ) ≤ D from hD]
      ext k; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      rcases k with i | s <;> [fin_cases i; skip] <;> simp
    · by_cases htD : t = D
      · subst htD
        simp only [ht0, ↓reduceIte, le_rfl, show ¬ (t + 1 ≤ t) by omega]
        ext k; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
        rcases k with i | s <;> [fin_cases i; skip] <;> simp; omega
      · by_cases hlt : t < D
        · simp only [ht0, htD, ↓reduceIte, show t ≤ D by omega, show t + 1 ≤ D by omega]
          ext k; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
          rcases k with i | s <;> [fin_cases i; skip] <;> simp
        · simp only [ht0, htD, ↓reduceIte, show ¬ (t ≤ D) by omega, show ¬ (t + 1 ≤ D) by omega]
          ext k; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
          rcases k with i | s <;> [fin_cases i; skip] <;> simp; omega
  x_succ := fun t ↦ by
    by_cases ht0 : t = 0
    · subst ht0; simp [initialPoolX, initialPoolDoneD]
    · by_cases htD : t = D
      · subst htD; simp [initialPoolX, initialPoolDoneD, ht0]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
        simp [initialPoolX, initialPoolDoneD, htD]
  activeWorkers := fun _ ↦ Finset.univ
  nextWorker := initialPoolNextWorkerD D
  activeWorkers_zero := rfl
  nextWorker_notMem := fun t ↦ by
    rw [taskWorker_initialPoolDoneD hD t]; exact Finset.notMem_erase _ _
  activeWorkers_succ := fun t ↦ by
    rw [taskWorker_initialPoolDoneD hD t, updateActiveWorkers_def,
      Finset.insert_erase (Finset.mem_univ _)]

/-- Unconditional non-degenerate witness for `HomogeneousWorkerSchedule` and `InitialPoolSchedule`
(`n = 2`, `τ_C = 2`, arbitrary delay `D ≥ 1`, `x 0 ≠ 0`). -/
theorem exists_initialPool_and_homogeneousWorkerSchedule_nondegenerate
    {D : ℕ} (hD : 1 ≤ D) {η c : ℝ} (hη : 0 ≤ η) (hc : 0 ≤ c) :
    ∃ hsched : HomogeneousWorkerSchedule (EuclideanVec 2) 2 2,
      hsched.x 0 ≠ 0 ∧ hsched.C₀.Nonempty ∧
      (∀ t, #(hsched.inFlight t) = 2) ∧ (∀ t, #(hsched.activeWorkers t) = 2) ∧
      (∀ t, ‖virtualSeqEq557 hsched.x₀ hsched.η hsched.C₀ hsched.g₀ hsched.g t - hsched.x t‖ ≤
        η * c * 2) := by
  let ω₀ : StragglerSampleSpace := fun _ ↦ (false, false, false)
  let hsched := initialPoolHomogeneousSchedule hD 1 1 0 η c hη hc
    (fun t _ ↦ initialPoolNextWorkerD D t) ω₀
  exact ⟨hsched, stragglerE0_ne_zero, ⟨0, Finset.mem_univ _⟩,
    hsched.card_inFlight, hsched.card_activeWorkers, fun t ↦ by
      simpa only [hsched, initialPoolHomogeneousSchedule, Nat.cast_ofNat] using
        hsched.toInitialPoolSchedule.norm_virtualSeqEq557_sub_le t⟩

private lemma stragglerGradFi_zero_param (i : Fin 2) (x : EuclideanVec 2) :
    stragglerGradFi 0 i x = x := by
  fin_cases i <;> simp [stragglerGradFi_zero_worker, stragglerGradFi_one_worker]

private lemma measurable_stragglerNoiseVec (θ σ : ℝ) {k t : ℕ} (hkt : k < t) :
    StronglyMeasurable[stragglerFiltration t]
      (fun ω : StragglerSampleSpace ↦ stragglerNoiseVec θ σ (ω k)) := by
  have hk : Measurable[stragglerFiltration t] (fun ω : StragglerSampleSpace ↦ ω k) := by
    rw [stragglerFiltration_apply]
    exact Measurable.of_comap_le (le_iSup₂_of_le k hkt le_rfl)
  exact ((continuous_of_discreteTopology
    (f := stragglerNoiseVec θ σ)).stronglyMeasurable).comp_measurable hk

private lemma measurable_stragglerWorker (s : ℕ) {t : ℕ} (hst : s < t) :
    Measurable[stragglerFiltration t] (stragglerWorker s) := by
  rw [show stragglerWorker s = fun ω ↦ if (ω s).1 then (1 : Fin 2) else 0 from
    funext (stragglerWorker_def s)]
  have hk : Measurable[stragglerFiltration t] (fun ω : StragglerSampleSpace ↦ ω s) := by
    rw [stragglerFiltration_apply]
    exact Measurable.of_comap_le (le_iSup₂_of_le s hst le_rfl)
  exact (measurable_of_countable (α := StepSample)
    (fun p : StepSample ↦ if p.1 then (1 : Fin 2) else 0)).comp hk

private lemma stronglyMeasurable_initialPoolX (D : ℕ) (θ σ ζ η c : ℝ) (hc : 0 ≤ c)
    {worker : ℕ → StragglerSampleSpace → Fin 2}
    (hw : ∀ s, Measurable[stragglerFiltration (s + 1)] (worker s)) :
    ∀ t : ℕ, StronglyMeasurable[stragglerFiltration t] (initialPoolX D θ σ ζ η c worker · t)
  | 0 => stronglyMeasurable_const
  | t + 1 => by
    have ih := (stronglyMeasurable_initialPoolX D θ σ ζ η c hc hw t).mono
      (stragglerFiltration.mono (Nat.le_succ t))
    have hclip0 : ∀ i : Fin 2, StronglyMeasurable[stragglerFiltration (t + 1)] (fun ω ↦
        clip c (stragglerGradFi ζ i stragglerE0 + stragglerNoiseVec θ σ (ω 0))) := fun i ↦
      (continuous_clip hc).comp_stronglyMeasurable
        ((stronglyMeasurable_const : StronglyMeasurable[stragglerFiltration (t + 1)]
          (fun _ : StragglerSampleSpace ↦ stragglerGradFi ζ i stragglerE0)).add
          (measurable_stragglerNoiseVec θ σ (Nat.zero_lt_succ t)))
    have hg_sel : StronglyMeasurable[stragglerFiltration (t + 1)]
        (fun ω ↦ stragglerGradFi ζ (worker t ω) (initialPoolX D θ σ ζ η c worker ω t)) :=
      stronglyMeasurable_worker_select (hw t) fun i ↦
        (continuous_stragglerGradFi ζ i).comp_stronglyMeasurable ih
    have hclipt := (continuous_clip hc).comp_stronglyMeasurable
      (hg_sel.add (measurable_stragglerNoiseVec θ σ (Nat.lt_succ_self t)))
    change StronglyMeasurable[stragglerFiltration (t + 1)] (fun ω ↦
      initialPoolX D θ σ ζ η c worker ω t -
        η • if t = 0 then clip c (stragglerGradFi ζ 0 stragglerE0 + stragglerNoiseVec θ σ (ω 0))
        else if t = D then clip c (stragglerGradFi ζ 1 stragglerE0 + stragglerNoiseVec θ σ (ω 0))
        else clip c (stragglerGradFi ζ (worker t ω) (initialPoolX D θ σ ζ η c worker ω t) +
          stragglerNoiseVec θ σ (ω t)))
    split_ifs
    · exact ih.sub ((hclip0 0).const_smul η)
    · exact ih.sub ((hclip0 1).const_smul η)
    · exact ih.sub (hclipt.const_smul η)

private lemma initialPoolX_integrable (D : ℕ) (θ σ ζ η c : ℝ) (hη : 0 ≤ η) (hc : 0 ≤ c)
    {worker : ℕ → StragglerSampleSpace → Fin 2}
    (hw : ∀ s, Measurable[stragglerFiltration (s + 1)] (worker s)) (t : ℕ) :
    Integrable (initialPoolX D θ σ ζ η c worker · t) stragglerMeasure := by
  have hmeas :=
    (stronglyMeasurable_initialPoolX D θ σ ζ η c hc hw t).mono (stragglerFiltration.le t)
  have hstep : ∀ {s : ℕ} {x v : EuclideanVec 2},
      ‖x‖ ≤ 1 + (s : ℝ) * (η * c) → ‖x - η • clip c v‖ ≤ 1 + ((s + 1 : ℕ) : ℝ) * (η * c) := by
    intro s x v hx
    have hsm : ‖η • clip c v‖ ≤ η * c := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
      exact mul_le_mul_of_nonneg_left (norm_clip_le hc v) hη
    push_cast; linarith [norm_sub_le x (η • clip c v)]
  have hbd : ∀ (t' : ℕ) (ω : StragglerSampleSpace),
      ‖initialPoolX D θ σ ζ η c worker ω t'‖ ≤ 1 + (t' : ℝ) * (η * c) := by
    intro t' ω; induction t' with
    | zero => simp [initialPoolX]
    | succ s ih =>
      change ‖initialPoolX D θ σ ζ η c worker ω s - η • _‖ ≤ 1 + ((s + 1 : ℕ) : ℝ) * (η * c)
      split_ifs <;> exact hstep ih
  exact Integrable.of_bound hmeas.aestronglyMeasurable (1 + (t : ℝ) * (η * c))
    (ae_of_all _ (hbd t))

private lemma stronglyMeasurable_initialPool_sum0 (θ σ ζ c : ℝ) (hc : 0 ≤ c) :
    StronglyMeasurable[stragglerFiltration 1]
      (fun ω : StragglerSampleSpace ↦
        ∑ i : Fin 2, clip c (stragglerGradFi ζ i stragglerE0 + stragglerNoiseVec θ σ (ω 0))) :=
  Finset.stronglyMeasurable_sum (Finset.univ : Finset (Fin 2)) fun i _ ↦
    (continuous_clip hc).comp_stronglyMeasurable
      ((stronglyMeasurable_const : StronglyMeasurable[stragglerFiltration 1]
        (fun _ : StragglerSampleSpace ↦ stragglerGradFi ζ i stragglerE0)).add
        (measurable_stragglerNoiseVec θ σ Nat.zero_lt_one))

private lemma stronglyMeasurable_homStragglerX (D : ℕ) (θ σ η c : ℝ) (hc : 0 ≤ c) :
    ∀ t : ℕ, StronglyMeasurable[stragglerFiltration t]
      (fun ω : StragglerSampleSpace ↦
        stragglerIterates D stragglerE0 η c (fun s x ↦ x + stragglerNoiseVec θ σ (ω s)) t)
  | 0 => by
    simp_rw [stragglerIterates_zero]; exact stronglyMeasurable_const
  | t + 1 => by
    let xF : ℕ → StragglerSampleSpace → EuclideanVec 2 := fun k ω ↦
      stragglerIterates D stragglerE0 η c (fun s x ↦ x + stragglerNoiseVec θ σ (ω s)) k
    have ih := (stronglyMeasurable_homStragglerX D θ σ η c hc t).mono
      (stragglerFiltration.mono (Nat.le_succ t))
    have hst := ih.sub (((continuous_clip hc).comp_stronglyMeasurable
      (ih.add (measurable_stragglerNoiseVec θ σ (Nat.lt_succ_self t)))).const_smul η)
    have hbase : StronglyMeasurable[stragglerFiltration (t + 1)]
        (fun _ : StragglerSampleSpace ↦ stragglerE0) := stronglyMeasurable_const
    have hs0 := ih.sub (((continuous_clip hc).comp_stronglyMeasurable
      (hbase.add (measurable_stragglerNoiseVec θ σ (Nat.zero_lt_succ t)))).const_smul η)
    simp_rw [stragglerIterates_succ]
    change StronglyMeasurable[stragglerFiltration (t + 1)] (fun ω ↦
      if D = 0 then xF t ω - η • clip c (xF t ω + stragglerNoiseVec θ σ (ω t))
      else if t = 0 then stragglerE0
      else if t = D then xF t ω - η • clip c (stragglerE0 + stragglerNoiseVec θ σ (ω 0))
      else xF t ω - η • clip c (xF t ω + stragglerNoiseVec θ σ (ω t)))
    split_ifs
    · exact hst
    · exact stronglyMeasurable_const
    · exact hs0
    · exact hst

private lemma homStragglerX_integrable (D : ℕ) (θ σ η c : ℝ) (hη : 0 ≤ η) (hc : 0 ≤ c) (t : ℕ) :
    Integrable (fun ω : StragglerSampleSpace ↦
      stragglerIterates D stragglerE0 η c (fun s x ↦ x + stragglerNoiseVec θ σ (ω s)) t)
      stragglerMeasure := by
  have hmeas := (stronglyMeasurable_homStragglerX D θ σ η c hc t).mono (stragglerFiltration.le t)
  have hstep : ∀ {s : ℕ} {x v : EuclideanVec 2},
      ‖x‖ ≤ 1 + (s : ℝ) * (η * c) → ‖x - η • clip c v‖ ≤ 1 + ((s + 1 : ℕ) : ℝ) * (η * c) := by
    intro s x v hx
    have hsm : ‖η • clip c v‖ ≤ η * c := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
      exact mul_le_mul_of_nonneg_left (norm_clip_le hc v) hη
    push_cast; linarith [norm_sub_le x (η • clip c v)]
  have hbd : ∀ (t' : ℕ) (ω : StragglerSampleSpace), ‖stragglerIterates D stragglerE0 η c
      (fun s x ↦ x + stragglerNoiseVec θ σ (ω s)) t'‖ ≤ 1 + (t' : ℝ) * (η * c) := by
    intro t' ω; induction t' with
    | zero => simp
    | succ s ih =>
      rw [stragglerIterates_succ]
      split_ifs
      · exact hstep ih
      · rw [norm_stragglerE0]; linarith [show 0 ≤ ((s + 1 : ℕ) : ℝ) * (η * c) by positivity]
      · exact hstep ih
      · exact hstep ih
  exact Integrable.of_bound hmeas.aestronglyMeasurable (1 + (t : ℝ) * (η * c))
    (ae_of_all _ (hbd t))

/-- Joint-hypothesis witness instantiating `algorithm1_homogeneous_expectation_convergence` on
`StragglerSampleSpace` (`n = 2`, `τ_C = 2`, delay `D ≥ 1`, `x₀ = (1, 0) ≠ 0`). -/
theorem algorithm1_homogeneous_expectation_witness
    {D : ℕ} (hD : 1 ≤ D) {θ σ ε : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    let T := if (1 : ℝ) * (1 / 2) ≤ ε ^ 2 / 100 then 1
      else expectationHorizon (2 * (1 / 2))
        (expectationStepSize θ σ 0 1 (expectationClipRadius θ σ 0 (ε / 2)) (ε / 2) 2) (ε / 2) + 1
    ∃ hsched : StragglerSampleSpace → HomogeneousWorkerSchedule (EuclideanVec 2) 2 2,
      (∀ ω, (hsched ω).x 0 ≠ 0 ∧ (1 / 2 : ℝ) * ‖(hsched ω).x 0‖ ^ 2 - 0 = 1 / 2) ∧ 0 < T ∧
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖(hsched ω).x t‖ ∂stragglerMeasure ≤ ε := by
  have hε2 : ε / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  obtain ⟨hcε, _, _, hη_pos, _⟩ := expectation_convergence_clipped_asgd_of_x_tilde
    (Ω := StragglerSampleSpace) (E := EuclideanVec 2) (n := 2) (τ_C := 2)
    hθ hσ le_rfl zero_lt_one (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2)) (by omega : 1 ≤ 2) hε2
  let c := expectationClipRadius θ σ 0 (ε / 2)
  let η := expectationStepSize θ σ 0 1 c (ε / 2) 2
  have hc_pos : 0 < c := hε2.1.trans_le hcε
  let worker : ℕ → StragglerSampleSpace → Fin 2 := fun t _ ↦ initialPoolNextWorkerD D t
  have hw_meas : ∀ s, Measurable[stragglerFiltration (s + 1)] (worker s) := fun _ ↦ measurable_const
  let hsched := initialPoolHomogeneousSchedule hD θ σ 0 η c hη_pos.le hc_pos.le worker
  let localRaw : ℕ → Fin 2 → StragglerSampleSpace → EuclideanVec 2 := fun t _ ω ↦
    initialPoolX D θ σ 0 η c worker ω t + stragglerNoiseVec θ σ (ω t)
  have hor := fun s i ↦ oracle_unbiased_and_subWeibull_straggler (ζ := 0) hθ hσ (s + 1) i
    (stronglyMeasurable_initialPoolX D θ σ 0 η c hc_pos.le hw_meas (s + 1))
    (initialPoolX_integrable D θ σ 0 η c hη_pos.le hc_pos.le hw_meas (s + 1))
  have hconv := algorithm1_homogeneous_expectation_convergence (x₀ := stragglerE0) (Δ := 1 / 2)
    stragglerMeasure stragglerFiltration isSmoothObjective_half_norm_sq hθ hσ (by omega : 1 ≤ 2)
    hε (by simp) hsched localRaw
    (fun _ ↦ by dsimp only [hsched, initialPoolHomogeneousSchedule])
    (fun _ ↦ by dsimp only [hsched, initialPoolHomogeneousSchedule])
    (fun _ ↦ by dsimp only [hsched, initialPoolHomogeneousSchedule])
    (fun _ _ ↦ by
      dsimp only [hsched, localRaw, initialPoolHomogeneousSchedule]
      rw [stragglerGradFi_zero_param])
    (fun s ↦ stronglyMeasurable_initialPoolX D θ σ 0 η c hc_pos.le hw_meas (s + 1))
    (stronglyMeasurable_initialPool_sum0 θ σ 0 c hc_pos.le) (fun _ ↦ measurable_const)
    (fun s _ ↦ ((stronglyMeasurable_initialPoolX D θ σ 0 η c hc_pos.le hw_meas (s + 1)).mono
      (stragglerFiltration.mono (Nat.le_succ (s + 1)))).add
      (measurable_stragglerNoiseVec θ σ (Nat.lt_succ_self (s + 1))))
    (fun s i ↦ by
      simpa only [localRaw, hsched, initialPoolHomogeneousSchedule, stragglerGradFi_zero_param]
        using (hor s i).1)
    (fun s i ↦ by
      simpa only [localRaw, hsched, initialPoolHomogeneousSchedule, stragglerGradFi_zero_param]
        using (hor s i).2.1)
    (fun s i ↦ by
      simpa only [localRaw, hsched, initialPoolHomogeneousSchedule, stragglerGradFi_zero_param]
        using (hor s i).2.2)
  exact ⟨hsched, fun _ ↦ ⟨stragglerE0_ne_zero, by simp [hsched, initialPoolHomogeneousSchedule,
    initialPoolX]⟩, hconv.1, hconv.2.2⟩

/-- Joint-hypothesis witness instantiating `algorithm1_homogeneous_high_prob_convergence` on
`StragglerSampleSpace` (`n = 2`, `τ_C = 2`, delay `D ≥ 1`, `x₀ = (1, 0) ≠ 0`). -/
theorem algorithm1_homogeneous_high_prob_witness
    {D : ℕ} (hD : 1 ≤ D) {θ σ ε δ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let T := if (1 : ℝ) * (1 / 2) ≤ ε ^ 2 / 100 then 1
      else highProbHorizon θ σ 0 1 (2 * (1 / 2)) (ε / 2) δ 2 + 1
    ∃ hsched : StragglerSampleSpace → HomogeneousWorkerSchedule (EuclideanVec 2) 2 2,
      (∀ ω, (hsched ω).x 0 ≠ 0 ∧ (1 / 2 : ℝ) * ‖(hsched ω).x 0‖ ^ 2 - 0 = 1 / 2) ∧
        0 < T ∧ 1 - δ ≤ stragglerMeasure.real {ω |
          (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖(hsched ω).x t‖) ≤ ε} := by
  have hε2 : ε / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  obtain ⟨hcε, _, _, hη_pos, _⟩ := high_prob_convergence_clipped_asgd_of_x_tilde
    (Ω := StragglerSampleSpace) (E := EuclideanVec 2) (n := 2) (τ_C := 2)
    hθ hσ le_rfl zero_lt_one (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2)) (by omega : 1 ≤ 2) hε2 hδ
  let c := highProbClipRadius θ σ 0 1 (2 * (1 / 2)) (ε / 2) δ 2
  let η := highProbStepSize 1 c (ε / 2) 2
  have hc_pos : 0 < c := hε2.1.trans_le hcε
  let worker : ℕ → StragglerSampleSpace → Fin 2 := fun t _ ↦ initialPoolNextWorkerD D t
  have hw_meas : ∀ s, Measurable[stragglerFiltration (s + 1)] (worker s) := fun _ ↦ measurable_const
  let hsched := initialPoolHomogeneousSchedule hD θ σ 0 η c hη_pos.le hc_pos.le worker
  let localRaw : ℕ → Fin 2 → StragglerSampleSpace → EuclideanVec 2 := fun t _ ω ↦
    initialPoolX D θ σ 0 η c worker ω t + stragglerNoiseVec θ σ (ω t)
  have hor := fun s i ↦ oracle_unbiased_and_subWeibull_straggler (ζ := 0) hθ hσ (s + 1) i
    (stronglyMeasurable_initialPoolX D θ σ 0 η c hc_pos.le hw_meas (s + 1))
    (initialPoolX_integrable D θ σ 0 η c hη_pos.le hc_pos.le hw_meas (s + 1))
  have hconv := algorithm1_homogeneous_high_prob_convergence (x₀ := stragglerE0) (Δ := 1 / 2)
    stragglerMeasure stragglerFiltration isSmoothObjective_half_norm_sq hθ hσ (by omega : 1 ≤ 2)
    hε hδ (by simp) hsched localRaw
    (fun _ ↦ by dsimp only [hsched, initialPoolHomogeneousSchedule])
    (fun _ ↦ by dsimp only [hsched, initialPoolHomogeneousSchedule])
    (fun _ ↦ by dsimp only [hsched, initialPoolHomogeneousSchedule])
    (fun _ _ ↦ by
      dsimp only [hsched, localRaw, initialPoolHomogeneousSchedule]
      rw [stragglerGradFi_zero_param])
    (fun s ↦ stronglyMeasurable_initialPoolX D θ σ 0 η c hc_pos.le hw_meas (s + 1))
    (stronglyMeasurable_initialPool_sum0 θ σ 0 c hc_pos.le) (fun _ ↦ measurable_const)
    (fun s _ ↦ ((stronglyMeasurable_initialPoolX D θ σ 0 η c hc_pos.le hw_meas (s + 1)).mono
      (stragglerFiltration.mono (Nat.le_succ (s + 1)))).add
      (measurable_stragglerNoiseVec θ σ (Nat.lt_succ_self (s + 1))))
    (fun s i ↦ by
      simpa only [localRaw, hsched, initialPoolHomogeneousSchedule, stragglerGradFi_zero_param]
        using (hor s i).1)
    (fun s i ↦ by
      simpa only [localRaw, hsched, initialPoolHomogeneousSchedule, stragglerGradFi_zero_param]
        using (hor s i).2.1)
    (fun s i ↦ by
      simpa only [localRaw, hsched, initialPoolHomogeneousSchedule, stragglerGradFi_zero_param]
        using (hor s i).2.2)
  exact ⟨hsched, fun _ ↦ ⟨stragglerE0_ne_zero, by simp [hsched, initialPoolHomogeneousSchedule,
    initialPoolX]⟩, hconv.1, hconv.2.1⟩

/-- Joint-hypothesis witness instantiating `algorithm2_heterogeneous_expectation_convergence` on
`StragglerSampleSpace` (`n = 2`, `τ_C = 2`, delay `D ≥ 1`, `ζ ≥ 0`, `x₀ = (1, 0) ≠ 0`). -/
theorem algorithm2_heterogeneous_expectation_witness
    {D : ℕ} (hD : 1 ≤ D) {θ σ ζ ε : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    let T := if (1 : ℝ) * (1 / 2) ≤ ε ^ 2 / 100 then 1
      else expectationHorizon (2 * (1 / 2))
        (expectationStepSize θ σ ζ 1 (expectationClipRadius θ σ ζ (ε / 2)) (ε / 2) 2) (ε / 2) + 1
    ∃ sched : StragglerSampleSpace → InitialPoolSchedule (EuclideanVec 2) 2 2,
      (∀ ω, (sched ω).x 0 ≠ 0 ∧ (1 / 2 : ℝ) * ‖(sched ω).x 0‖ ^ 2 - 0 = 1 / 2) ∧ 0 < T ∧
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖(sched ω).x t‖ ∂stragglerMeasure ≤ ε := by
  have hε2 : ε / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  obtain ⟨hcε, _, _, hη_pos, _⟩ := expectation_convergence_clipped_asgd_of_x_tilde
    (Ω := StragglerSampleSpace) (E := EuclideanVec 2) (n := 2) (τ_C := 2)
    hθ hσ hζ zero_lt_one (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2)) (by omega : 1 ≤ 2) hε2
  let c := expectationClipRadius θ σ ζ (ε / 2)
  let η := expectationStepSize θ σ ζ 1 c (ε / 2) 2
  have hc_pos : 0 < c := hε2.1.trans_le hcε
  let mData : ℕ → MeasurableSpace StragglerSampleSpace := fun t ↦
    stragglerFiltration t ⊔ MeasurableSpace.comap (fun ω ↦ (ω t).2) inferInstance
  have hw_meas : ∀ s, Measurable[stragglerFiltration (s + 1)] (stragglerWorker s) :=
    fun s ↦ measurable_stragglerWorker s (Nat.lt_succ_self s)
  let sched : StragglerSampleSpace → InitialPoolSchedule (EuclideanVec 2) 2 2 := fun ω ↦
    (initialPoolHomogeneousSchedule hD θ σ ζ η c hη_pos.le hc_pos.le stragglerWorker
      ω).toInitialPoolSchedule
  let localRaw : ℕ → Fin 2 → StragglerSampleSpace → EuclideanVec 2 := fun t i ω ↦
    stragglerGradFi ζ i (initialPoolX D θ σ ζ η c stragglerWorker ω t) +
      stragglerNoiseVec θ σ (ω t)
  have hor := fun s i ↦ oracle_unbiased_and_subWeibull_straggler (ζ := ζ) hθ hσ (s + 1) i
    (stronglyMeasurable_initialPoolX D θ σ ζ η c hc_pos.le hw_meas (s + 1))
    (initialPoolX_integrable D θ σ ζ η c hη_pos.le hc_pos.le hw_meas (s + 1))
  have hconv := algorithm2_heterogeneous_expectation_convergence (x₀ := stragglerE0) (Δ := 1 / 2)
    (by omega : 1 ≤ 2) stragglerMeasure stragglerFiltration mData (fun _ ↦ le_sup_left)
    (fun s ↦ sup_le (stragglerFiltration.mono (Nat.le_succ (s + 1))) (by
      rw [stragglerFiltration_apply]
      exact (measurable_snd.comp (Measurable.of_comap_le
        (le_iSup₂_of_le (s + 1) (Nat.lt_succ_self (s + 1)) le_rfl))).comap_le))
    isSmoothObjective_half_norm_sq (isBoundedHeterogeneity_stragglerGradFi hζ)
    (continuous_stragglerGradFi ζ) hθ hσ (by omega : 1 ≤ 2) hε (by simp)
    sched stragglerWorker localRaw
    (fun _ ↦ by dsimp only [sched, initialPoolHomogeneousSchedule])
    (fun _ ↦ by dsimp only [sched, initialPoolHomogeneousSchedule])
    (fun _ ↦ by dsimp only [sched, initialPoolHomogeneousSchedule])
    (fun _ _ ↦ by dsimp only [sched, localRaw, initialPoolHomogeneousSchedule])
    (fun s ↦ stronglyMeasurable_initialPoolX D θ σ ζ η c hc_pos.le hw_meas (s + 1))
    (stronglyMeasurable_initialPool_sum0 θ σ ζ c hc_pos.le)
    (fun s ↦ hw_meas (s + 1)) (fun s ↦ indep_stragglerWorker_filtration_sup_snd (s + 1))
    (fun s i ↦ by simpa only [Nat.cast_ofNat] using measureReal_stragglerWorker_eq (s + 1) i)
    (fun s i ↦ (((continuous_stragglerGradFi ζ i).comp_stronglyMeasurable
        (stronglyMeasurable_initialPoolX D θ σ ζ η c hc_pos.le hw_meas (s + 1))).mono
        le_sup_left).add ((stronglyMeasurable_stragglerNoiseVec_snd θ σ (s + 1)).mono le_sup_right))
    (fun s i ↦ (hor s i).1)
    (fun s i ↦ by
      simpa only [localRaw, sched, initialPoolHomogeneousSchedule] using (hor s i).2.1)
    (fun s i ↦ by
      simpa only [localRaw, sched, initialPoolHomogeneousSchedule] using (hor s i).2.2)
  exact ⟨sched, fun _ ↦ ⟨stragglerE0_ne_zero, by simp [sched, initialPoolHomogeneousSchedule,
    initialPoolX]⟩, hconv.1, hconv.2.2⟩

/-- Joint-hypothesis witness instantiating `algorithm2_heterogeneous_high_prob_convergence` on
`StragglerSampleSpace` (`n = 2`, `τ_C = 2`, delay `D ≥ 1`, `ζ ≥ 0`, `x₀ = (1, 0) ≠ 0`). -/
theorem algorithm2_heterogeneous_high_prob_witness
    {D : ℕ} (hD : 1 ≤ D) {θ σ ζ ε δ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let T := if (1 : ℝ) * (1 / 2) ≤ ε ^ 2 / 100 then 1
      else highProbHorizon θ σ ζ 1 (2 * (1 / 2)) (ε / 2) δ 2 + 1
    ∃ sched : StragglerSampleSpace → InitialPoolSchedule (EuclideanVec 2) 2 2,
      (∀ ω, (sched ω).x 0 ≠ 0 ∧ (1 / 2 : ℝ) * ‖(sched ω).x 0‖ ^ 2 - 0 = 1 / 2) ∧
        0 < T ∧ 1 - δ ≤ stragglerMeasure.real {ω |
          (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖(sched ω).x t‖) ≤ ε} := by
  have hε2 : ε / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  obtain ⟨hcε, _, _, hη_pos, _⟩ := high_prob_convergence_clipped_asgd_of_x_tilde
    (Ω := StragglerSampleSpace) (E := EuclideanVec 2) (n := 2) (τ_C := 2)
    hθ hσ hζ zero_lt_one (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2)) (by omega : 1 ≤ 2) hε2 hδ
  let c := highProbClipRadius θ σ ζ 1 (2 * (1 / 2)) (ε / 2) δ 2
  let η := highProbStepSize 1 c (ε / 2) 2
  have hc_pos : 0 < c := hε2.1.trans_le hcε
  let mData : ℕ → MeasurableSpace StragglerSampleSpace := fun t ↦
    stragglerFiltration t ⊔ MeasurableSpace.comap (fun ω ↦ (ω t).2) inferInstance
  have hw_meas : ∀ s, Measurable[stragglerFiltration (s + 1)] (stragglerWorker s) :=
    fun s ↦ measurable_stragglerWorker s (Nat.lt_succ_self s)
  let sched : StragglerSampleSpace → InitialPoolSchedule (EuclideanVec 2) 2 2 := fun ω ↦
    (initialPoolHomogeneousSchedule hD θ σ ζ η c hη_pos.le hc_pos.le stragglerWorker
      ω).toInitialPoolSchedule
  let localRaw : ℕ → Fin 2 → StragglerSampleSpace → EuclideanVec 2 := fun t i ω ↦
    stragglerGradFi ζ i (initialPoolX D θ σ ζ η c stragglerWorker ω t) +
      stragglerNoiseVec θ σ (ω t)
  have hor := fun s i ↦ oracle_unbiased_and_subWeibull_straggler (ζ := ζ) hθ hσ (s + 1) i
    (stronglyMeasurable_initialPoolX D θ σ ζ η c hc_pos.le hw_meas (s + 1))
    (initialPoolX_integrable D θ σ ζ η c hη_pos.le hc_pos.le hw_meas (s + 1))
  have hconv := algorithm2_heterogeneous_high_prob_convergence (x₀ := stragglerE0) (Δ := 1 / 2)
    (by omega : 1 ≤ 2) stragglerMeasure stragglerFiltration mData (fun _ ↦ le_sup_left)
    (fun s ↦ sup_le (stragglerFiltration.mono (Nat.le_succ (s + 1))) (by
      rw [stragglerFiltration_apply]
      exact (measurable_snd.comp (Measurable.of_comap_le
        (le_iSup₂_of_le (s + 1) (Nat.lt_succ_self (s + 1)) le_rfl))).comap_le))
    isSmoothObjective_half_norm_sq (isBoundedHeterogeneity_stragglerGradFi hζ)
    (continuous_stragglerGradFi ζ) hθ hσ (by omega : 1 ≤ 2) hε hδ (by simp)
    sched stragglerWorker localRaw
    (fun _ ↦ by dsimp only [sched, initialPoolHomogeneousSchedule])
    (fun _ ↦ by dsimp only [sched, initialPoolHomogeneousSchedule])
    (fun _ ↦ by dsimp only [sched, initialPoolHomogeneousSchedule])
    (fun _ _ ↦ by dsimp only [sched, localRaw, initialPoolHomogeneousSchedule])
    (fun s ↦ stronglyMeasurable_initialPoolX D θ σ ζ η c hc_pos.le hw_meas (s + 1))
    (stronglyMeasurable_initialPool_sum0 θ σ ζ c hc_pos.le)
    (fun s ↦ hw_meas (s + 1)) (fun s ↦ indep_stragglerWorker_filtration_sup_snd (s + 1))
    (fun s i ↦ by simpa only [Nat.cast_ofNat] using measureReal_stragglerWorker_eq (s + 1) i)
    (fun s i ↦ (((continuous_stragglerGradFi ζ i).comp_stronglyMeasurable
        (stronglyMeasurable_initialPoolX D θ σ ζ η c hc_pos.le hw_meas (s + 1))).mono
        le_sup_left).add ((stronglyMeasurable_stragglerNoiseVec_snd θ σ (s + 1)).mono le_sup_right))
    (fun s i ↦ (hor s i).1)
    (fun s i ↦ by
      simpa only [localRaw, sched, initialPoolHomogeneousSchedule] using (hor s i).2.1)
    (fun s i ↦ by
      simpa only [localRaw, sched, initialPoolHomogeneousSchedule] using (hor s i).2.2)
  exact ⟨sched, fun _ ↦ ⟨stragglerE0_ne_zero, by simp [sched, initialPoolHomogeneousSchedule,
    initialPoolX]⟩, hconv.1, hconv.2.1⟩

/-- Joint-hypothesis witness instantiating `algorithm_homogeneous_expectation_convergence` on
`StragglerSampleSpace` (`n = 2`, `τ_C = 2`, delay `D : ℕ`, `x₀ = (1, 0) ≠ 0`). -/
theorem algorithm_homogeneous_expectation_witness
    (D : ℕ) {θ σ ε : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    let T := expectationHorizon (1 / 2)
      (expectationStepSize θ σ 0 1 (expectationClipRadius θ σ 0 ε) ε 2) ε
    ∃ sched : StragglerSampleSpace → AsyncSchedule (EuclideanVec 2) 2 2,
      (∀ ω, (sched ω).x 0 ≠ 0 ∧ (1 / 2 : ℝ) * ‖(sched ω).x 0‖ ^ 2 - 0 = 1 / 2) ∧ 0 < T ∧
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖(sched ω).x t‖ ∂stragglerMeasure ≤ ε := by
  obtain ⟨hcε, _, _, hη_pos, _⟩ := expectation_convergence_clipped_asgd
    (Ω := StragglerSampleSpace) (E := EuclideanVec 2) (n := 2) (τ_C := 2)
    hθ hσ le_rfl zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by omega : 1 ≤ 2) hε
  let c := expectationClipRadius θ σ 0 ε
  let η := expectationStepSize θ σ 0 1 c ε 2
  have hc_pos : 0 < c := hε.1.trans_le hcε
  let workerD : ℕ → Fin 2 := fun t ↦ if t % 2 = 0 then 0 else 1
  let sched : StragglerSampleSpace → AsyncSchedule (EuclideanVec 2) 2 2 := fun ω ↦
    stragglerAsyncSchedule D stragglerE0 η c hη_pos.le hc_pos.le workerD
      (fun s x ↦ x + stragglerNoiseVec θ σ (ω s))
  let localRaw : ℕ → Fin 2 → StragglerSampleSpace → EuclideanVec 2 := fun t _ ω ↦
    (sched ω).x t + stragglerNoiseVec θ σ (ω t)
  have hx_pt : ∀ t ω, (sched ω).x t =
      stragglerIterates D stragglerE0 η c (fun s x ↦ x + stragglerNoiseVec θ σ (ω s)) t :=
    fun t ω ↦ stragglerAsyncSchedule_x D stragglerE0 η c _ _ workerD _ t
  have hx_meas : ∀ t, StronglyMeasurable[stragglerFiltration t] (fun ω ↦ (sched ω).x t) :=
    fun t ↦ by simp_rw [hx_pt t]; exact stronglyMeasurable_homStragglerX D θ σ η c hc_pos.le t
  have hor := fun t i ↦ oracle_unbiased_and_subWeibull_straggler (ζ := 0) hθ hσ t i
    (stronglyMeasurable_homStragglerX D θ σ η c hc_pos.le t)
    (homStragglerX_integrable D θ σ η c hη_pos.le hc_pos.le t)
  have hconv := algorithm_homogeneous_expectation_convergence (x₀ := stragglerE0) (Δ := 1 / 2)
    stragglerMeasure stragglerFiltration isSmoothObjective_half_norm_sq hθ hσ (by omega : 1 ≤ 2)
    hε (by simp) sched localRaw
    (fun _ ↦ by dsimp only [sched]; rw [stragglerAsyncSchedule_x₀])
    (fun _ ↦ by dsimp only [sched]; rw [stragglerAsyncSchedule_c])
    (fun _ ↦ by dsimp only [sched]; rw [stragglerAsyncSchedule_η])
    (fun t ω ↦ by
      dsimp only [sched, localRaw]
      rw [stragglerAsyncSchedule_rawGrad, stragglerAsyncSchedule_x])
    hx_meas
    (fun t ↦ by dsimp only [sched]; simp_rw [stragglerAsyncSchedule_worker]; exact measurable_const)
    (fun t _ ↦ ((hx_meas t).mono (stragglerFiltration.mono (Nat.le_succ t))).add
      (measurable_stragglerNoiseVec θ σ (Nat.lt_succ_self t)))
    (fun t i ↦ by simpa only [localRaw, hx_pt t, stragglerGradFi_zero_param] using (hor t i).1)
    (fun t i ↦ by simpa only [localRaw, hx_pt t, stragglerGradFi_zero_param] using (hor t i).2.1)
    (fun t i ↦ by simpa only [localRaw, hx_pt t, stragglerGradFi_zero_param] using (hor t i).2.2)
  exact ⟨sched, fun _ ↦ ⟨by simpa [sched] using stragglerE0_ne_zero, by simp [sched]⟩,
    hconv.1, hconv.2.2⟩

/-- Joint-hypothesis witness instantiating `algorithm_homogeneous_high_prob_convergence` on
`StragglerSampleSpace` (`n = 2`, `τ_C = 2`, delay `D : ℕ`, `x₀ = (1, 0) ≠ 0`). -/
theorem algorithm_homogeneous_high_prob_witness
    (D : ℕ) {θ σ ε δ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let T := highProbHorizon θ σ 0 1 (1 / 2) ε δ 2
    ∃ sched : StragglerSampleSpace → AsyncSchedule (EuclideanVec 2) 2 2,
      (∀ ω, (sched ω).x 0 ≠ 0 ∧ (1 / 2 : ℝ) * ‖(sched ω).x 0‖ ^ 2 - 0 = 1 / 2) ∧
        0 < T ∧ 1 - δ ≤ stragglerMeasure.real {ω |
          (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖(sched ω).x t‖) ≤ ε} := by
  obtain ⟨hcε, _, _, hη_pos, _⟩ := high_prob_convergence_clipped_asgd
    (Ω := StragglerSampleSpace) (E := EuclideanVec 2) (n := 2) (τ_C := 2)
    hθ hσ le_rfl zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by omega : 1 ≤ 2) hε hδ
  let c := highProbClipRadius θ σ 0 1 (1 / 2) ε δ 2
  let η := highProbStepSize 1 c ε 2
  have hc_pos : 0 < c := hε.1.trans_le hcε
  let workerD : ℕ → Fin 2 := fun t ↦ if t % 2 = 0 then 0 else 1
  let sched : StragglerSampleSpace → AsyncSchedule (EuclideanVec 2) 2 2 := fun ω ↦
    stragglerAsyncSchedule D stragglerE0 η c hη_pos.le hc_pos.le workerD
      (fun s x ↦ x + stragglerNoiseVec θ σ (ω s))
  let localRaw : ℕ → Fin 2 → StragglerSampleSpace → EuclideanVec 2 := fun t _ ω ↦
    (sched ω).x t + stragglerNoiseVec θ σ (ω t)
  have hx_pt : ∀ t ω, (sched ω).x t =
      stragglerIterates D stragglerE0 η c (fun s x ↦ x + stragglerNoiseVec θ σ (ω s)) t :=
    fun t ω ↦ stragglerAsyncSchedule_x D stragglerE0 η c _ _ workerD _ t
  have hx_meas : ∀ t, StronglyMeasurable[stragglerFiltration t] (fun ω ↦ (sched ω).x t) :=
    fun t ↦ by simp_rw [hx_pt t]; exact stronglyMeasurable_homStragglerX D θ σ η c hc_pos.le t
  have hor := fun t i ↦ oracle_unbiased_and_subWeibull_straggler (ζ := 0) hθ hσ t i
    (stronglyMeasurable_homStragglerX D θ σ η c hc_pos.le t)
    (homStragglerX_integrable D θ σ η c hη_pos.le hc_pos.le t)
  have hconv := algorithm_homogeneous_high_prob_convergence (x₀ := stragglerE0) (Δ := 1 / 2)
    stragglerMeasure stragglerFiltration isSmoothObjective_half_norm_sq hθ hσ (by omega : 1 ≤ 2)
    hε hδ (by simp) sched localRaw
    (fun _ ↦ by dsimp only [sched]; rw [stragglerAsyncSchedule_x₀])
    (fun _ ↦ by dsimp only [sched]; rw [stragglerAsyncSchedule_c])
    (fun _ ↦ by dsimp only [sched]; rw [stragglerAsyncSchedule_η])
    (fun t ω ↦ by
      dsimp only [sched, localRaw]
      rw [stragglerAsyncSchedule_rawGrad, stragglerAsyncSchedule_x])
    hx_meas
    (fun t ↦ by dsimp only [sched]; simp_rw [stragglerAsyncSchedule_worker]; exact measurable_const)
    (fun t _ ↦ ((hx_meas t).mono (stragglerFiltration.mono (Nat.le_succ t))).add
      (measurable_stragglerNoiseVec θ σ (Nat.lt_succ_self t)))
    (fun t i ↦ by simpa only [localRaw, hx_pt t, stragglerGradFi_zero_param] using (hor t i).1)
    (fun t i ↦ by simpa only [localRaw, hx_pt t, stragglerGradFi_zero_param] using (hor t i).2.1)
    (fun t i ↦ by simpa only [localRaw, hx_pt t, stragglerGradFi_zero_param] using (hor t i).2.2)
  exact ⟨sched, fun _ ↦ ⟨by simpa [sched] using stragglerE0_ne_zero, by simp [sched]⟩,
    hconv.1, hconv.2.1⟩

/-- Joint-hypothesis witness instantiating `algorithm_heterogeneous_expectation_convergence` on
`StragglerSampleSpace` via `stragglerPathSchedule` (`n = 2`, `τ_C = 2`, delay `D : ℕ`, `ζ ≥ 0`). -/
theorem algorithm_heterogeneous_expectation_witness
    (D : ℕ) {θ σ ζ ε : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    let T := expectationHorizon (1 / 2)
      (expectationStepSize θ σ ζ 1 (expectationClipRadius θ σ ζ ε) ε 2) ε
    ∃ sched : StragglerSampleSpace → AsyncSchedule (EuclideanVec 2) 2 2,
      (∀ ω, (sched ω).x 0 ≠ 0 ∧ (1 / 2 : ℝ) * ‖(sched ω).x 0‖ ^ 2 - 0 = 1 / 2) ∧ 0 < T ∧
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖(sched ω).x t‖ ∂stragglerMeasure ≤ ε := by
  obtain ⟨hcε, _, _, hη_pos, _⟩ := expectation_convergence_clipped_asgd
    (Ω := StragglerSampleSpace) (E := EuclideanVec 2) (n := 2) (τ_C := 2)
    hθ hσ hζ zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by omega : 1 ≤ 2) hε
  let c := expectationClipRadius θ σ ζ ε
  let η := expectationStepSize θ σ ζ 1 c ε 2
  have hc_pos : 0 < c := hε.1.trans_le hcε
  let mData : ℕ → MeasurableSpace StragglerSampleSpace := fun t ↦
    stragglerFiltration t ⊔ MeasurableSpace.comap (fun ω ↦ (ω t).2) inferInstance
  let run := stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη_pos hc_pos
  let sched := stragglerPathSchedule D θ σ ζ η c hη_pos.le hc_pos.le
  let localRaw : ℕ → Fin 2 → StragglerSampleSpace → EuclideanVec 2 := fun t i ω ↦
    stragglerGradFi ζ i ((sched ω).x t) + stragglerNoiseVec θ σ (ω t)
  have hx_eq : ∀ t, (fun ω ↦ (sched ω).x t) = fun ω ↦ run.x t ω := fun t ↦ funext fun ω ↦ by
    dsimp only [sched, run]
    rw [stragglerPathSchedule_def, stragglerAsyncSchedule_x, stragglerClippedASGDRun_x]
  have hx_meas : ∀ t, StronglyMeasurable[stragglerFiltration t] (fun ω ↦ (sched ω).x t) :=
    fun t ↦ by
      rw [hx_eq t]
      have h := run.stronglyMeasurable_x t
      rw [show run.ℱ t = stragglerFiltration t from by
        dsimp only [run]; exact stragglerClippedASGDRun_ℱ_apply D θ σ ζ η c hθ hσ hζ hη_pos
          hc_pos t] at h
      exact h
  have hx_int : ∀ t, Integrable (fun ω ↦ (sched ω).x t) stragglerMeasure := fun t ↦ by
    rw [hx_eq t]
    have h := run.integrable_grad_x t
    simpa only [run, stragglerClippedASGDRun_μ, stragglerClippedASGDRun_grad_f_apply] using h
  have hor := fun t i ↦ oracle_unbiased_and_subWeibull_straggler (ζ := ζ) hθ hσ t i
    (hx_meas t) (hx_int t)
  have hconv := algorithm_heterogeneous_expectation_convergence (x₀ := stragglerE0) (Δ := 1 / 2)
    (by omega : 1 ≤ 2) stragglerMeasure stragglerFiltration mData (fun _ ↦ le_sup_left)
    (fun t ↦ sup_le (stragglerFiltration.mono (Nat.le_succ t)) (by
      rw [stragglerFiltration_apply]
      exact (measurable_snd.comp (Measurable.of_comap_le
        (le_iSup₂_of_le t (Nat.lt_succ_self t) le_rfl))).comap_le))
    isSmoothObjective_half_norm_sq (isBoundedHeterogeneity_stragglerGradFi hζ)
    (continuous_stragglerGradFi ζ) hθ hσ (by omega : 1 ≤ 2) hε (by simp)
    sched localRaw
    (fun _ ↦ by dsimp only [sched]; rw [stragglerPathSchedule_def, stragglerAsyncSchedule_x₀])
    (fun _ ↦ by dsimp only [sched]; rw [stragglerPathSchedule_def, stragglerAsyncSchedule_c])
    (fun _ ↦ by dsimp only [sched]; rw [stragglerPathSchedule_def, stragglerAsyncSchedule_η])
    (fun t ω ↦ by
      dsimp only [sched, localRaw]
      rw [stragglerPathSchedule_def, stragglerAsyncSchedule_rawGrad, stragglerAsyncSchedule_worker,
        stragglerAsyncSchedule_x, stragglerOracle_def])
    hx_meas
    (fun t ↦ by
      rw [show (fun ω ↦ (sched ω).worker t) = stragglerWorker t from funext fun ω ↦ by
        dsimp only [sched]; rw [stragglerPathSchedule_def, stragglerAsyncSchedule_worker]]
      exact measurable_stragglerWorker t (Nat.lt_succ_self t))
    (fun t ↦ by
      simpa only [sched, stragglerPathSchedule_def, stragglerAsyncSchedule_worker] using
        indep_stragglerWorker_filtration_sup_snd t)
    (fun t i ↦ by
      simpa only [sched, stragglerPathSchedule_def, stragglerAsyncSchedule_worker,
        Nat.cast_ofNat] using measureReal_stragglerWorker_eq t i)
    (fun t i ↦ (((continuous_stragglerGradFi ζ i).comp_stronglyMeasurable (hx_meas t)).mono
        le_sup_left).add ((stronglyMeasurable_stragglerNoiseVec_snd θ σ t).mono le_sup_right))
    (fun t i ↦ (hor t i).1) (fun t i ↦ (hor t i).2.1) (fun t i ↦ (hor t i).2.2)
  exact ⟨sched, fun ω ↦ ⟨by
    simpa only [sched, stragglerPathSchedule_def, stragglerAsyncSchedule_x,
      stragglerIterates_zero] using stragglerE0_ne_zero, by
    simp [sched, stragglerPathSchedule_def]⟩, hconv.1, hconv.2.2⟩

/-- Joint-hypothesis witness instantiating `algorithm_heterogeneous_high_prob_convergence` on
`StragglerSampleSpace` via `stragglerPathSchedule` (`n = 2`, `τ_C = 2`, delay `D : ℕ`, `ζ ≥ 0`). -/
theorem algorithm_heterogeneous_high_prob_witness
    (D : ℕ) {θ σ ζ ε δ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let T := highProbHorizon θ σ ζ 1 (1 / 2) ε δ 2
    ∃ sched : StragglerSampleSpace → AsyncSchedule (EuclideanVec 2) 2 2,
      (∀ ω, (sched ω).x 0 ≠ 0 ∧ (1 / 2 : ℝ) * ‖(sched ω).x 0‖ ^ 2 - 0 = 1 / 2) ∧
        0 < T ∧ 1 - δ ≤ stragglerMeasure.real {ω |
          (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖(sched ω).x t‖) ≤ ε} := by
  obtain ⟨hcε, _, _, hη_pos, _⟩ := high_prob_convergence_clipped_asgd
    (Ω := StragglerSampleSpace) (E := EuclideanVec 2) (n := 2) (τ_C := 2)
    hθ hσ hζ zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by omega : 1 ≤ 2) hε hδ
  let c := highProbClipRadius θ σ ζ 1 (1 / 2) ε δ 2
  let η := highProbStepSize 1 c ε 2
  have hc_pos : 0 < c := hε.1.trans_le hcε
  let mData : ℕ → MeasurableSpace StragglerSampleSpace := fun t ↦
    stragglerFiltration t ⊔ MeasurableSpace.comap (fun ω ↦ (ω t).2) inferInstance
  let run := stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη_pos hc_pos
  let sched := stragglerPathSchedule D θ σ ζ η c hη_pos.le hc_pos.le
  let localRaw : ℕ → Fin 2 → StragglerSampleSpace → EuclideanVec 2 := fun t i ω ↦
    stragglerGradFi ζ i ((sched ω).x t) + stragglerNoiseVec θ σ (ω t)
  have hx_eq : ∀ t, (fun ω ↦ (sched ω).x t) = fun ω ↦ run.x t ω := fun t ↦ funext fun ω ↦ by
    dsimp only [sched, run]
    rw [stragglerPathSchedule_def, stragglerAsyncSchedule_x, stragglerClippedASGDRun_x]
  have hx_meas : ∀ t, StronglyMeasurable[stragglerFiltration t] (fun ω ↦ (sched ω).x t) :=
    fun t ↦ by
      rw [hx_eq t]
      have h := run.stronglyMeasurable_x t
      rw [show run.ℱ t = stragglerFiltration t from by
        dsimp only [run]; exact stragglerClippedASGDRun_ℱ_apply D θ σ ζ η c hθ hσ hζ hη_pos
          hc_pos t] at h
      exact h
  have hx_int : ∀ t, Integrable (fun ω ↦ (sched ω).x t) stragglerMeasure := fun t ↦ by
    rw [hx_eq t]
    have h := run.integrable_grad_x t
    simpa only [run, stragglerClippedASGDRun_μ, stragglerClippedASGDRun_grad_f_apply] using h
  have hor := fun t i ↦ oracle_unbiased_and_subWeibull_straggler (ζ := ζ) hθ hσ t i
    (hx_meas t) (hx_int t)
  have hconv := algorithm_heterogeneous_high_prob_convergence (x₀ := stragglerE0) (Δ := 1 / 2)
    (by omega : 1 ≤ 2) stragglerMeasure stragglerFiltration mData (fun _ ↦ le_sup_left)
    (fun t ↦ sup_le (stragglerFiltration.mono (Nat.le_succ t)) (by
      rw [stragglerFiltration_apply]
      exact (measurable_snd.comp (Measurable.of_comap_le
        (le_iSup₂_of_le t (Nat.lt_succ_self t) le_rfl))).comap_le))
    isSmoothObjective_half_norm_sq (isBoundedHeterogeneity_stragglerGradFi hζ)
    (continuous_stragglerGradFi ζ) hθ hσ (by omega : 1 ≤ 2) hε hδ (by simp)
    sched localRaw
    (fun _ ↦ by dsimp only [sched]; rw [stragglerPathSchedule_def, stragglerAsyncSchedule_x₀])
    (fun _ ↦ by dsimp only [sched]; rw [stragglerPathSchedule_def, stragglerAsyncSchedule_c])
    (fun _ ↦ by dsimp only [sched]; rw [stragglerPathSchedule_def, stragglerAsyncSchedule_η])
    (fun t ω ↦ by
      dsimp only [sched, localRaw]
      rw [stragglerPathSchedule_def, stragglerAsyncSchedule_rawGrad, stragglerAsyncSchedule_worker,
        stragglerAsyncSchedule_x, stragglerOracle_def])
    hx_meas
    (fun t ↦ by
      rw [show (fun ω ↦ (sched ω).worker t) = stragglerWorker t from funext fun ω ↦ by
        dsimp only [sched]; rw [stragglerPathSchedule_def, stragglerAsyncSchedule_worker]]
      exact measurable_stragglerWorker t (Nat.lt_succ_self t))
    (fun t ↦ by
      simpa only [sched, stragglerPathSchedule_def, stragglerAsyncSchedule_worker] using
        indep_stragglerWorker_filtration_sup_snd t)
    (fun t i ↦ by
      simpa only [sched, stragglerPathSchedule_def, stragglerAsyncSchedule_worker,
        Nat.cast_ofNat] using measureReal_stragglerWorker_eq t i)
    (fun t i ↦ (((continuous_stragglerGradFi ζ i).comp_stronglyMeasurable (hx_meas t)).mono
        le_sup_left).add ((stronglyMeasurable_stragglerNoiseVec_snd θ σ t).mono le_sup_right))
    (fun t i ↦ (hor t i).1) (fun t i ↦ (hor t i).2.1) (fun t i ↦ (hor t i).2.2)
  exact ⟨sched, fun ω ↦ ⟨by
    simpa only [sched, stragglerPathSchedule_def, stragglerAsyncSchedule_x,
      stragglerIterates_zero] using stragglerE0_ne_zero, by
    simp [sched, stragglerPathSchedule_def]⟩, hconv.1, hconv.2.1⟩

end Papers.arxiv_2606_13287

end
