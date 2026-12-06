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

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Direct Algorithm 1–2 Convergence on `HomogeneousWorkerSchedule` and `InitialPoolSchedule`

This module provides direct shifted-by-1 `ClippedASGDBase` bridges and end-to-end convergence
theorems directly on the literal initial-pool execution models `HomogeneousWorkerSchedule`
(Algorithm 1) and `InitialPoolSchedule` (Algorithm 2) with the active-pool virtual sequence
`virtualSeqEq557` (`main.tex:496-519, 668-684`), avoiding any warm-up embedding factor-of-2
overhead in the target accuracy $\epsilon$.

The $t = 0$ initial point $x_0$ is handled directly via smoothness
($\|\nabla f(x_0)\|^2 \le 2 L \Delta$), while steps $t = 1, \dots, T_{\mathrm{shift}}$ are
analyzed through the shifted filtration `shiftFiltration ℱ` and `virtualSeqEq557 ... (s + 1)`
with target accuracy $\epsilon / 2$ and initial gap budget $2\Delta$.

## Main declarations

* `Papers.arxiv_2606_13287.ClippedASGDBase.ofHomogeneousWorkerSchedule` and
  `Papers.arxiv_2606_13287.ClippedASGDBase.ofUniformInitialPoolSchedule`: shifted-by-1
  `ClippedASGDBase` bridges directly from `HomogeneousWorkerSchedule` and `InitialPoolSchedule`.
* `Papers.arxiv_2606_13287.algorithm1_homogeneous_expectation_convergence` and
  `Papers.arxiv_2606_13287.algorithm1_homogeneous_high_prob_convergence`: direct Algorithm 1
  (`Theorem 4.2` and `Theorem 4.3`) convergence in expectation and high probability on
  `HomogeneousWorkerSchedule`.
* `Papers.arxiv_2606_13287.algorithm2_heterogeneous_expectation_convergence` and
  `Papers.arxiv_2606_13287.algorithm2_heterogeneous_high_prob_convergence`: direct Algorithm 2
  (`Theorem 5.1` and `Theorem 5.2`) convergence in expectation and high probability on
  `InitialPoolSchedule`.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Real
open scoped InnerProductSpace RealInnerProductSpace Gradient ENNReal NNReal Nat Topology

namespace Papers.arxiv_2606_13287

/-! ### Section 1: Measurability, Integrability, and Shifted `ClippedASGDBase` Bridges -/

private lemma sum_indicator_worker_select {Ω F : Type*} [AddCommMonoid F] {n : ℕ}
    (worker_t : Ω → Fin n) (H : Fin n → Ω → F) (ω : Ω) :
    (∑ i : Fin n, ({ω' | worker_t ω' = i} : Set Ω).indicator (H i) ω) = H (worker_t ω) ω := by
  rw [Finset.sum_eq_single (worker_t ω)]
  · simp
  · exact fun i _ hi ↦ indicator_of_notMem (by simp [hi.symm]) _
  · exact fun hnot ↦ absurd (Finset.mem_univ (worker_t ω)) hnot

private lemma stronglyMeasurable_sum_finset {ι Ω F : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup F] (s : Finset ι) {g : ι → Ω → F}
    (hg : ∀ i ∈ s, StronglyMeasurable[m] (g i)) :
    StronglyMeasurable[m] (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stronglyMeasurable_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Strong measurability of selecting a worker-indexed random vector via a measurable worker
index. -/
theorem stronglyMeasurable_worker_select {Ω F : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup F] {n : ℕ} {worker_t : Ω → Fin n} (hworker : Measurable[m] worker_t)
    {H : Fin n → Ω → F} (hH : ∀ i : Fin n, StronglyMeasurable[m] (H i)) :
    StronglyMeasurable[m] (fun ω ↦ H (worker_t ω) ω) := by
  have hdecomp : (fun ω ↦ H (worker_t ω) ω) =
      ∑ i : Fin n, ({ω | worker_t ω = i} : Set Ω).indicator (H i) := by
    ext ω; rw [Finset.sum_apply, sum_indicator_worker_select]
  rw [hdecomp]
  exact stronglyMeasurable_sum_finset Finset.univ fun i _ ↦
    (hH i).indicator (hworker (measurableSet_singleton i))

/-- Integrability of `grad_f (Y ω)` and `‖grad_f (Y ω)‖ ^ 2` when `‖Y ω - x₀‖` is uniformly
bounded on a finite measure space. -/
theorem integrable_grad_and_sq_of_bound
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : E → ℝ} {grad_f : E → E} {L f_star : ℝ} (hsmooth : IsSmoothObjective f grad_f L f_star)
    {x₀ : E} {R : ℝ} {Y : Ω → E} (hY_meas : StronglyMeasurable Y)
    (hY_bound : ∀ ω, ‖Y ω - x₀‖ ≤ R) :
    Integrable (fun ω ↦ grad_f (Y ω)) μ ∧ Integrable (fun ω ↦ ‖grad_f (Y ω)‖ ^ 2) μ := by
  have hgrad_meas : StronglyMeasurable (fun ω ↦ grad_f (Y ω)) :=
    hsmooth.continuous_grad.comp_stronglyMeasurable hY_meas
  have hnorm_le : ∀ ω, ‖grad_f (Y ω)‖ ≤ ‖grad_f x₀‖ + L * R := fun ω ↦ by
    have hlip := (hsmooth.norm_grad_sub_le (Y ω) x₀).trans
      (mul_le_mul_of_nonneg_left (hY_bound ω) hsmooth.L_nonneg)
    have htri : ‖grad_f (Y ω)‖ ≤ ‖grad_f (Y ω) - grad_f x₀‖ + ‖grad_f x₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (grad_f (Y ω) - grad_f x₀) (grad_f x₀)
    linarith
  refine ⟨Integrable.of_bound hgrad_meas.aestronglyMeasurable (‖grad_f x₀‖ + L * R)
    (ae_of_all _ hnorm_le),
    Integrable.of_bound (hgrad_meas.norm.pow 2).aestronglyMeasurable ((‖grad_f x₀‖ + L * R) ^ 2)
      (ae_of_all _ fun ω ↦ ?_)⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_le ω) 2

/-- Integrability of `f (Y ω)` when `‖Y ω - x₀‖` is uniformly bounded on a finite measure space. -/
theorem integrable_obj_of_bound
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : E → ℝ} {grad_f : E → E} {L f_star : ℝ} (hsmooth : IsSmoothObjective f grad_f L f_star)
    {x₀ : E} {R : ℝ} {Y : Ω → E} (hY_meas : StronglyMeasurable Y)
    (hY_bound : ∀ ω, ‖Y ω - x₀‖ ≤ R) :
    Integrable (fun ω ↦ f (Y ω)) μ := by
  have hf_meas : StronglyMeasurable (fun ω ↦ f (Y ω)) :=
    hsmooth.continuous.comp_stronglyMeasurable hY_meas
  let U : ℝ := f x₀ + R * ‖grad_f x₀‖ + (L / 2) * R ^ 2
  let B : ℝ := max |f_star| |U|
  refine Integrable.of_bound hf_meas.aestronglyMeasurable B (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hlow : -B ≤ f (Y ω) := by
    have h1 : -|f_star| ≤ f_star := neg_abs_le f_star
    have h2 : |f_star| ≤ B := le_max_left _ _
    linarith [hsmooth.f_star_le (Y ω)]
  have hupp : f (Y ω) ≤ B := by
    have hquad := smooth_quadratic_upper_bound hsmooth.hasGradientAt hsmooth.norm_grad_sub_le
      (Y ω) x₀
    have hinn : ⟪Y ω - x₀, grad_f x₀⟫_ℝ ≤ R * ‖grad_f x₀‖ :=
      (real_inner_le_norm (Y ω - x₀) (grad_f x₀)).trans
        (mul_le_mul_of_nonneg_right (hY_bound ω) (norm_nonneg _))
    have hsq : (L / 2) * ‖Y ω - x₀‖ ^ 2 ≤ (L / 2) * R ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hY_bound ω) 2)
        (div_nonneg hsmooth.L_nonneg zero_le_two)
    have hle_U : f (Y ω) ≤ U := by dsimp [U]; linarith
    exact hle_U.trans ((le_abs_self U).trans (le_max_right _ _))
  exact abs_le.mpr ⟨hlow, hupp⟩

private def shiftFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) : Filtration ℕ mΩ where
  seq s := ℱ (s + 1)
  mono' _ _ hst := ℱ.mono (Nat.add_le_add_right hst 1)
  le' s := ℱ.le (s + 1)

private lemma norm_virtualSeqEq557_one_sub_x₀_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n τ_C : ℕ} (sched : InitialPoolSchedule E n τ_C)
    {x₀ : E} {η c : ℝ} (hx₀ : sched.x₀ = x₀) (hη : sched.η = η) (hc : sched.c = c)
    (hη_nn : 0 ≤ η) :
    ‖virtualSeqEq557 sched.x₀ sched.η sched.C₀ sched.g₀ sched.g 1 - x₀‖ ≤
      η * c * (τ_C : ℝ) := by
  rw [virtualSeqEq557_one, hx₀, hη, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg hη_nn]
  have hsum : ‖∑ i ∈ sched.C₀, sched.g₀ i‖ ≤ c * (τ_C : ℝ) := by
    calc ‖∑ i ∈ sched.C₀, sched.g₀ i‖ ≤ ∑ i ∈ sched.C₀, ‖sched.g₀ i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ sched.C₀, c := Finset.sum_le_sum fun i hi ↦ (sched.norm_g₀_le i hi).trans_eq hc
      _ = (#sched.C₀ : ℝ) * c := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = c * (τ_C : ℝ) := by rw [sched.card_C₀, mul_comm]
  calc η * ‖∑ i ∈ sched.C₀, sched.g₀ i‖ ≤ η * (c * (τ_C : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum hη_nn
    _ = η * c * (τ_C : ℝ) := by ring

private lemma norm_virtualSeqEq557_succ_sub_x₀_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n τ_C : ℕ} (sched : InitialPoolSchedule E n τ_C)
    {x₀ : E} {η c : ℝ} (hx₀ : sched.x₀ = x₀) (hη : sched.η = η) (hc : sched.c = c)
    (hη_nn : 0 ≤ η) (hτ : 1 ≤ τ_C) :
    ∀ s : ℕ, ‖virtualSeqEq557 sched.x₀ sched.η sched.C₀ sched.g₀ sched.g (s + 1) - x₀‖ ≤
      (s : ℝ) * (η * c) + η * c * (τ_C : ℝ)
  | 0 => by
    simpa only [Nat.cast_zero, zero_mul, zero_add] using
      norm_virtualSeqEq557_one_sub_x₀_le sched hx₀ hη hc hη_nn
  | s + 1 => by
    have ih := norm_virtualSeqEq557_succ_sub_x₀_le sched hx₀ hη hc hη_nn hτ s
    have hg : ‖sched.η • sched.g (s + 1)‖ ≤ η * c := by
      rw [hη, norm_smul, Real.norm_of_nonneg hη_nn]
      exact mul_le_mul_of_nonneg_left
        ((sched.norm_g_le (s + 1) (Nat.succ_pos s)).trans_eq hc) hη_nn
    rw [virtualSeqEq557_add_one _ _ _ _ _ (Nat.succ_pos s), sub_right_comm]
    calc ‖(virtualSeqEq557 sched.x₀ sched.η sched.C₀ sched.g₀ sched.g (s + 1) - x₀) -
          sched.η • sched.g (s + 1)‖
        ≤ ‖virtualSeqEq557 sched.x₀ sched.η sched.C₀ sched.g₀ sched.g (s + 1) - x₀‖ +
            ‖sched.η • sched.g (s + 1)‖ := norm_sub_le _ _
      _ ≤ ((s : ℝ) * (η * c) + η * c * (τ_C : ℝ)) + η * c := add_le_add ih hg
      _ = ((s + 1 : ℕ) : ℝ) * (η * c) + η * c * (τ_C : ℝ) := by push_cast; ring

private lemma norm_initialPool_x_succ_sub_x₀_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n τ_C : ℕ} (sched : InitialPoolSchedule E n τ_C)
    {x₀ : E} {η c : ℝ} (hx₀ : sched.x₀ = x₀) (hη : sched.η = η) (hc : sched.c = c)
    (hη_nn : 0 ≤ η) (hτ : 1 ≤ τ_C) (s : ℕ) :
    ‖sched.x (s + 1) - x₀‖ ≤ (s : ℝ) * (η * c) + 2 * (η * c * (τ_C : ℝ)) := by
  have hv : ‖sched.x (s + 1) - virtualSeqEq557 sched.x₀ sched.η sched.C₀ sched.g₀ sched.g
      (s + 1)‖ ≤ η * c * (τ_C : ℝ) := by
    rw [norm_sub_rev]
    exact (sched.norm_virtualSeqEq557_sub_le (s + 1)).trans_eq (by rw [hη, hc])
  have hv0 := norm_virtualSeqEq557_succ_sub_x₀_le sched hx₀ hη hc hη_nn hτ s
  have hsplit : sched.x (s + 1) - x₀ =
      (sched.x (s + 1) - virtualSeqEq557 sched.x₀ sched.η sched.C₀ sched.g₀ sched.g (s + 1)) +
        (virtualSeqEq557 sched.x₀ sched.η sched.C₀ sched.g₀ sched.g (s + 1) - x₀) := by abel
  rw [hsplit]
  linarith [norm_add_le
    (sched.x (s + 1) - virtualSeqEq557 sched.x₀ sched.η sched.C₀ sched.g₀ sched.g (s + 1))
    (virtualSeqEq557 sched.x₀ sched.η sched.C₀ sched.g₀ sched.g (s + 1) - x₀)]

private lemma stronglyMeasurable_virtualSeqEq557_succ
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n τ_C : ℕ} (ℱ : Filtration ℕ mΩ) (sched : Ω → InitialPoolSchedule E n τ_C)
    {x₀ : E} {η c : ℝ} (hx₀ : ∀ ω, (sched ω).x₀ = x₀)
    (hη : ∀ ω, (sched ω).η = η) (hc : ∀ ω, (sched ω).c = c) (hc_nn : 0 ≤ c)
    (hsum₀ : StronglyMeasurable[ℱ 1] (fun ω ↦ ∑ i ∈ (sched ω).C₀, (sched ω).g₀ i))
    {rawSucc : ℕ → Ω → E}
    (hg_eq : ∀ s ω, (sched ω).g (s + 1) = clip c (rawSucc s ω))
    (hmeas_raw : ∀ s, StronglyMeasurable[ℱ (s + 2)] (rawSucc s)) :
    ∀ s : ℕ, StronglyMeasurable[ℱ (s + 1)]
      (fun ω ↦ virtualSeqEq557 (sched ω).x₀ (sched ω).η (sched ω).C₀ (sched ω).g₀
        (sched ω).g (s + 1))
  | 0 => by
    have hstep : (fun ω ↦ virtualSeqEq557 (sched ω).x₀ (sched ω).η (sched ω).C₀
        (sched ω).g₀ (sched ω).g 1) =
        fun ω ↦ x₀ - η • ∑ i ∈ (sched ω).C₀, (sched ω).g₀ i :=
      funext fun ω ↦ by rw [virtualSeqEq557_one, hx₀ ω, hη ω]
    rw [hstep]
    exact stronglyMeasurable_const.sub (hsum₀.const_smul η)
  | s + 1 => by
    have ih := (stronglyMeasurable_virtualSeqEq557_succ ℱ sched hx₀ hη hc hc_nn hsum₀ hg_eq
      hmeas_raw s).mono (ℱ.mono (Nat.le_succ (s + 1)))
    have hg_meas : StronglyMeasurable[ℱ (s + 2)] (fun ω ↦ (sched ω).g (s + 1)) := by
      rw [show (fun ω ↦ (sched ω).g (s + 1)) = fun ω ↦ clip c (rawSucc s ω) from
        funext (hg_eq s)]
      exact (continuous_clip hc_nn).comp_stronglyMeasurable (hmeas_raw s)
    have hstep : (fun ω ↦ virtualSeqEq557 (sched ω).x₀ (sched ω).η (sched ω).C₀
        (sched ω).g₀ (sched ω).g (s + 2)) =
        fun ω ↦ virtualSeqEq557 (sched ω).x₀ (sched ω).η (sched ω).C₀ (sched ω).g₀
          (sched ω).g (s + 1) - η • (sched ω).g (s + 1) :=
      funext fun ω ↦ by rw [virtualSeqEq557_add_one _ _ _ _ _ (Nat.succ_pos s), hη ω]
    rw [hstep]
    exact ih.sub (hg_meas.const_smul η)

namespace ClippedASGDBase

/-- Construct a shifted-by-1 homogeneous `ClippedASGDBase` directly from a sample-path
`HomogeneousWorkerSchedule` family `hsched : Ω → HomogeneousWorkerSchedule E n τ_C`, where step
`s` of the base corresponds to iteration `s + 1` of `hsched` (`x' s = x (s + 1)`,
`x_tilde' s = virtualSeqEq557 ... (s + 1)`), using the exact active-pool virtual sequence (Eq. 2).
-/
@[nolint defsWithUnderscore]
def ofHomogeneousWorkerSchedule
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (f : E → ℝ) (grad_f : E → E) (L f_star θ σ η c : ℝ) (x₀ : E)
    (hsched : Ω → HomogeneousWorkerSchedule E n τ_C) (localRaw : ℕ → Fin n → Ω → E)
    (hx₀_eq : ∀ ω, (hsched ω).x₀ = x₀)
    (hη_eq : ∀ ω, (hsched ω).η = η) (hc_eq : ∀ ω, (hsched ω).c = c)
    (hclip_eq : ∀ s ω, (hsched ω).g (s + 1) =
      clip c (localRaw (s + 1) ((hsched ω).nextWorker s) ω))
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hη_pos : 0 < η) (hc_pos : 0 < c) (hτ_C_pos : 1 ≤ τ_C)
    (hmeas_x : ∀ s, StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ (hsched ω).x (s + 1)))
    (hsum₀_meas : StronglyMeasurable[ℱ 1]
      (fun ω ↦ ∑ i ∈ (hsched ω).C₀, (hsched ω).g₀ i))
    (hworker_meas : ∀ s, Measurable[ℱ (s + 1)] (fun ω ↦ (hsched ω).nextWorker s))
    (hlocal_meas : ∀ s i, StronglyMeasurable[ℱ (s + 2)] (localRaw (s + 1) i))
    (hlocal_int : ∀ s i, Integrable (localRaw (s + 1) i) μ)
    (hunbiased : ∀ s i,
      μ[localRaw (s + 1) i | ℱ (s + 1)] =ᵐ[μ] fun ω ↦ grad_f ((hsched ω).x (s + 1)))
    (hsw : ∀ s i, IsCondSubWeibull (ℱ (s + 1))
      (fun ω ↦ ‖localRaw (s + 1) i ω - grad_f ((hsched ω).x (s + 1))‖) μ θ σ) :
    ClippedASGDBase Ω E n τ_C := by
  let ℱ' := shiftFiltration ℱ
  let sched : Ω → InitialPoolSchedule E n τ_C := fun ω ↦ (hsched ω).toInitialPoolSchedule
  let rawSucc : ℕ → Ω → E := fun s ω ↦ localRaw (s + 1) ((hsched ω).nextWorker s) ω
  have hmeas_raw : ∀ s, StronglyMeasurable[ℱ' (s + 1)] (rawSucc s) := fun s ↦
    stronglyMeasurable_worker_select
      ((hworker_meas s).mono (ℱ.mono (Nat.le_succ (s + 1))) le_rfl) (hlocal_meas s)
  have hmeas_tilde : ∀ s, StronglyMeasurable[ℱ' s]
      (fun ω ↦ virtualSeqEq557 (sched ω).x₀ (sched ω).η (sched ω).C₀ (sched ω).g₀
        (sched ω).g (s + 1)) :=
    stronglyMeasurable_virtualSeqEq557_succ ℱ sched hx₀_eq hη_eq hc_eq hc_pos.le
      hsum₀_meas hclip_eq hmeas_raw
  have hmeas_noise : ∀ s,
      Measurable (fun ω ↦ ‖rawSucc s ω - grad_f ((sched ω).x (s + 1))‖) := fun s ↦
    (((hmeas_raw s).mono (ℱ'.le (s + 1))).sub
      ((hsmooth.continuous_grad.comp_stronglyMeasurable (hmeas_x s)).mono
        (ℱ'.le s))).norm.measurable
  have horacle := fun s ↦ condExp_rawGrad_of_adapted_homogeneous (ℱ' s) (ℱ'.le s)
    (hworker_meas s) (hlocal_int s) (hunbiased s)
  have hcond_sw : ∀ s, IsCondSubWeibull (ℱ' s)
      (fun ω ↦ ‖rawSucc s ω - grad_f ((sched ω).x (s + 1))‖) μ θ σ := fun s ↦
    isCondSubWeibull_of_adapted_worker (ℱ' s) (ℱ'.le s) (grad_fi := fun _ ↦ grad_f)
      (hworker_meas s) (hsw s)
  have hint_x := fun s ↦ integrable_grad_and_sq_of_bound (μ := μ) hsmooth
    ((hmeas_x s).mono (ℱ'.le s))
    (fun ω ↦ norm_initialPool_x_succ_sub_x₀_le (sched ω) (hx₀_eq ω) (hη_eq ω) (hc_eq ω)
      hη_pos.le hτ_C_pos s)
  have hint_ft := fun s ↦ integrable_obj_of_bound (μ := μ) hsmooth
    ((hmeas_tilde s).mono (ℱ'.le s))
    (fun ω ↦ norm_virtualSeqEq557_succ_sub_x₀_le (sched ω) (hx₀_eq ω) (hη_eq ω) (hc_eq ω)
      hη_pos.le hτ_C_pos s)
  have hη' : ∀ ω, (sched ω).η = η := hη_eq
  have hc' : ∀ ω, (sched ω).c = c := hc_eq
  exact
    { μ := μ, ℱ := ℱ', f := f, gradF := grad_f, gradFi := fun _ ↦ grad_f
      L := L, fStar := f_star, θ := θ, σ := σ, ζ := 0, η := η, c := c
      x := fun s ω ↦ (sched ω).x (s + 1)
      xTilde := fun s ω ↦ virtualSeqEq557 (sched ω).x₀ (sched ω).η (sched ω).C₀
        (sched ω).g₀ (sched ω).g (s + 1)
      worker := fun s ω ↦ (hsched ω).nextWorker s
      rawGrad := rawSucc, g := fun s ω ↦ (sched ω).g (s + 1)
      smooth := hsmooth, het := isBoundedHeterogeneity_homogeneous grad_f
      η_pos := hη_pos, c_pos := hc_pos, τ_C_pos := hτ_C_pos
      stronglyMeasurable_x := hmeas_x, stronglyMeasurable_x_tilde := hmeas_tilde
      stronglyMeasurable_rawGrad := hmeas_raw, measurable_noiseNorm := hmeas_noise
      integrable_rawGrad := fun s ↦ (horacle s).1, integrable_grad_x := fun s ↦ (hint_x s).1
      integrable_norm_grad_x_sq := fun s ↦ (hint_x s).2, integrable_f_x_tilde := hint_ft
      g_eq_clip := hclip_eq
      x_tilde_succ := fun s ω ↦ by
        change virtualSeqEq557 (sched ω).x₀ (sched ω).η (sched ω).C₀ (sched ω).g₀
          (sched ω).g (s + 2) = _
        rw [virtualSeqEq557_add_one _ _ _ _ _ (Nat.succ_pos s), hη' ω]
      norm_x_tilde_sub_x_le := fun s ω ↦ by
        simpa only [hη' ω, hc' ω] using (sched ω).norm_virtualSeqEq557_sub_le (s + 1)
      condExp_rawGrad := fun s ↦ (horacle s).2, condSubWeibull_noise := hcond_sw }

/-- Every `ClippedASGDBase` built by `ofHomogeneousWorkerSchedule` satisfies `IsHomogeneous`. -/
theorem isHomogeneous_ofHomogeneousWorkerSchedule
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (f : E → ℝ) (grad_f : E → E) (L f_star θ σ η c : ℝ) (x₀ : E)
    (hsched : Ω → HomogeneousWorkerSchedule E n τ_C) (localRaw : ℕ → Fin n → Ω → E)
    (hx₀_eq : ∀ ω, (hsched ω).x₀ = x₀)
    (hη_eq : ∀ ω, (hsched ω).η = η) (hc_eq : ∀ ω, (hsched ω).c = c)
    (hclip_eq : ∀ s ω, (hsched ω).g (s + 1) =
      clip c (localRaw (s + 1) ((hsched ω).nextWorker s) ω))
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hη_pos : 0 < η) (hc_pos : 0 < c) (hτ_C_pos : 1 ≤ τ_C)
    (hmeas_x : ∀ s, StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ (hsched ω).x (s + 1)))
    (hsum₀_meas : StronglyMeasurable[ℱ 1]
      (fun ω ↦ ∑ i ∈ (hsched ω).C₀, (hsched ω).g₀ i))
    (hworker_meas : ∀ s, Measurable[ℱ (s + 1)] (fun ω ↦ (hsched ω).nextWorker s))
    (hlocal_meas : ∀ s i, StronglyMeasurable[ℱ (s + 2)] (localRaw (s + 1) i))
    (hlocal_int : ∀ s i, Integrable (localRaw (s + 1) i) μ)
    (hunbiased : ∀ s i,
      μ[localRaw (s + 1) i | ℱ (s + 1)] =ᵐ[μ] fun ω ↦ grad_f ((hsched ω).x (s + 1)))
    (hsw : ∀ s i, IsCondSubWeibull (ℱ (s + 1))
      (fun ω ↦ ‖localRaw (s + 1) i ω - grad_f ((hsched ω).x (s + 1))‖) μ θ σ) :
    (ofHomogeneousWorkerSchedule μ ℱ f grad_f L f_star θ σ η c x₀ hsched localRaw
      hx₀_eq hη_eq hc_eq hclip_eq hsmooth hη_pos hc_pos hτ_C_pos hmeas_x hsum₀_meas
      hworker_meas hlocal_meas hlocal_int hunbiased hsw).IsHomogeneous := by
  rw [ClippedASGDBase.isHomogeneous_iff]; exact ⟨rfl, fun _ ↦ rfl⟩

/-- Construct a shifted-by-1 heterogeneous `ClippedASGDBase` directly from a sample-path
`InitialPoolSchedule` family `sched : Ω → InitialPoolSchedule E n τ_C` under independent uniform
worker sampling `worker (s + 1)` and bounded first-order heterogeneity, using `virtualSeqEq557`.
-/
@[nolint defsWithUnderscore]
def ofUniformInitialPoolSchedule
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (hn : 1 ≤ n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (mData : ℕ → MeasurableSpace Ω)
    (hmG : ∀ s, ℱ (s + 1) ≤ mData (s + 1)) (hmData : ∀ s, mData (s + 1) ≤ ℱ (s + 2))
    (f : E → ℝ) (grad_f : E → E) (grad_fi : Fin n → E → E)
    (L f_star θ σ ζ η c : ℝ) (x₀ : E)
    (sched : Ω → InitialPoolSchedule E n τ_C) (worker : ℕ → Ω → Fin n)
    (localRaw : ℕ → Fin n → Ω → E)
    (hx₀_eq : ∀ ω, (sched ω).x₀ = x₀)
    (hη_eq : ∀ ω, (sched ω).η = η) (hc_eq : ∀ ω, (sched ω).c = c)
    (hclip_eq : ∀ s ω, (sched ω).g (s + 1) =
      clip c (localRaw (s + 1) (worker (s + 1) ω) ω))
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hhet : IsBoundedHeterogeneity grad_f grad_fi ζ)
    (hcont_fi : ∀ i : Fin n, Continuous (grad_fi i))
    (hη_pos : 0 < η) (hc_pos : 0 < c) (hτ_C_pos : 1 ≤ τ_C)
    (hmeas_x : ∀ s, StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ (sched ω).x (s + 1)))
    (hsum₀_meas : StronglyMeasurable[ℱ 1] (fun ω ↦ ∑ i ∈ (sched ω).C₀, (sched ω).g₀ i))
    (hworker_meas : ∀ s, Measurable[ℱ (s + 2)] (worker (s + 1)))
    (hindep : ∀ s,
      Indep (MeasurableSpace.comap (worker (s + 1)) inferInstance) (mData (s + 1)) μ)
    (hunif : ∀ s (i : Fin n), μ.real {ω | worker (s + 1) ω = i} = 1 / (n : ℝ))
    (hlocal_meas : ∀ s i, StronglyMeasurable[mData (s + 1)] (localRaw (s + 1) i))
    (hlocal_int : ∀ s i, Integrable (localRaw (s + 1) i) μ)
    (hunbiased : ∀ s i,
      μ[localRaw (s + 1) i | ℱ (s + 1)] =ᵐ[μ] fun ω ↦ grad_fi i ((sched ω).x (s + 1)))
    (hsw : ∀ s i, IsCondSubWeibull (ℱ (s + 1))
      (fun ω ↦ ‖localRaw (s + 1) i ω - grad_fi i ((sched ω).x (s + 1))‖) μ θ σ) :
    ClippedASGDBase Ω E n τ_C := by
  let ℱ' := shiftFiltration ℱ
  let rawSucc : ℕ → Ω → E := fun s ω ↦ localRaw (s + 1) (worker (s + 1) ω) ω
  have hmeas_raw : ∀ s, StronglyMeasurable[ℱ' (s + 1)] (rawSucc s) := fun s ↦
    stronglyMeasurable_worker_select (hworker_meas s) fun i ↦
      (hlocal_meas s i).mono (hmData s)
  have hmeas_tilde : ∀ s, StronglyMeasurable[ℱ' s]
      (fun ω ↦ virtualSeqEq557 (sched ω).x₀ (sched ω).η (sched ω).C₀ (sched ω).g₀
        (sched ω).g (s + 1)) :=
    stronglyMeasurable_virtualSeqEq557_succ ℱ sched hx₀_eq hη_eq hc_eq hc_pos.le
      hsum₀_meas hclip_eq hmeas_raw
  have hnoise_mData : ∀ s i, StronglyMeasurable[mData (s + 1)]
      (fun ω ↦ localRaw (s + 1) i ω - grad_fi i ((sched ω).x (s + 1))) := fun s i ↦
    (hlocal_meas s i).sub (((hcont_fi i).comp_stronglyMeasurable (hmeas_x s)).mono (hmG s))
  have hmeas_noise : ∀ s, Measurable
      (fun ω ↦ ‖rawSucc s ω - grad_fi (worker (s + 1) ω) ((sched ω).x (s + 1))‖) := fun s ↦ by
    have hvec : StronglyMeasurable[ℱ' (s + 1)]
        (fun ω ↦ rawSucc s ω - grad_fi (worker (s + 1) ω) ((sched ω).x (s + 1))) :=
      stronglyMeasurable_worker_select (hworker_meas s) fun i ↦ (hnoise_mData s i).mono (hmData s)
    exact (hvec.mono (ℱ'.le (s + 1))).norm.measurable
  have hworker_mΩ : ∀ s, Measurable (worker (s + 1)) := fun s ↦
    (hworker_meas s).mono (ℱ'.le (s + 1)) le_rfl
  have horacle := fun s ↦ condExp_rawGrad_of_indep_uniform_worker (ℱ' s) (mData (s + 1))
    (hmG s) ((hmData s).trans (ℱ'.le (s + 1))) hn hhet (hworker_mΩ s) (hindep s) (hunif s)
    (hlocal_meas s) (hlocal_int s) (hunbiased s)
  have hcond_sw : ∀ s, IsCondSubWeibull (ℱ' s)
      (fun ω ↦ ‖rawSucc s ω - grad_fi (worker (s + 1) ω) ((sched ω).x (s + 1))‖) μ θ σ :=
    fun s ↦ isCondSubWeibull_of_indep_uniform_worker (ℱ' s) (mData (s + 1))
      (hmG s) ((hmData s).trans (ℱ'.le (s + 1))) hn (hworker_mΩ s) (hindep s) (hunif s)
      (fun i ↦ (hnoise_mData s i).norm.measurable) (hsw s)
  have hint_x := fun s ↦ integrable_grad_and_sq_of_bound (μ := μ) hsmooth
    ((hmeas_x s).mono (ℱ'.le s))
    (fun ω ↦ norm_initialPool_x_succ_sub_x₀_le (sched ω) (hx₀_eq ω) (hη_eq ω) (hc_eq ω)
      hη_pos.le hτ_C_pos s)
  have hint_ft := fun s ↦ integrable_obj_of_bound (μ := μ) hsmooth
    ((hmeas_tilde s).mono (ℱ'.le s))
    (fun ω ↦ norm_virtualSeqEq557_succ_sub_x₀_le (sched ω) (hx₀_eq ω) (hη_eq ω) (hc_eq ω)
      hη_pos.le hτ_C_pos s)
  exact
    { μ := μ, ℱ := ℱ', f := f, gradF := grad_f, gradFi := grad_fi
      L := L, fStar := f_star, θ := θ, σ := σ, ζ := ζ, η := η, c := c
      x := fun s ω ↦ (sched ω).x (s + 1)
      xTilde := fun s ω ↦ virtualSeqEq557 (sched ω).x₀ (sched ω).η (sched ω).C₀
        (sched ω).g₀ (sched ω).g (s + 1)
      worker := fun s ω ↦ worker (s + 1) ω
      rawGrad := rawSucc, g := fun s ω ↦ (sched ω).g (s + 1)
      smooth := hsmooth, het := hhet, η_pos := hη_pos, c_pos := hc_pos, τ_C_pos := hτ_C_pos
      stronglyMeasurable_x := hmeas_x, stronglyMeasurable_x_tilde := hmeas_tilde
      stronglyMeasurable_rawGrad := hmeas_raw, measurable_noiseNorm := hmeas_noise
      integrable_rawGrad := fun s ↦ (horacle s).1, integrable_grad_x := fun s ↦ (hint_x s).1
      integrable_norm_grad_x_sq := fun s ↦ (hint_x s).2, integrable_f_x_tilde := hint_ft
      g_eq_clip := hclip_eq
      x_tilde_succ := fun s ω ↦ by
        simp only [virtualSeqEq557_add_one _ _ _ _ _ (Nat.succ_pos s), hη_eq ω]
      norm_x_tilde_sub_x_le := fun s ω ↦ by
        simpa only [hη_eq ω, hc_eq ω] using (sched ω).norm_virtualSeqEq557_sub_le (s + 1)
      condExp_rawGrad := fun s ↦ (horacle s).2, condSubWeibull_noise := hcond_sw }

end ClippedASGDBase

/-! ### Section 2: Initial-Step Estimates and Direct Algorithm 1–2 Theorems -/

private lemma norm_grad_sq_le_two_mul_L_mul_gap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {grad_f : E → E} {L f_star : ℝ}
    (hsmooth : IsSmoothObjective f grad_f L f_star) (x : E) :
    ‖grad_f x‖ ^ 2 ≤ 2 * L * (f x - f_star) := by
  have hL := hsmooth.L_pos
  have hquad := smooth_quadratic_upper_bound hsmooth.hasGradientAt hsmooth.norm_grad_sub_le
    (x - (1 / L) • grad_f x) x
  have hsub : (x - (1 / L) • grad_f x) - x = -((1 / L) • grad_f x) := by abel
  rw [hsub, inner_neg_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / L), mul_pow] at hquad
  have hf := hsmooth.f_star_le (x - (1 / L) • grad_f x)
  have hid : (L / 2) * ((1 / L) ^ 2 * ‖grad_f x‖ ^ 2) - (1 / L) * ‖grad_f x‖ ^ 2 =
      -(‖grad_f x‖ ^ 2 / (2 * L)) := by
    have : L ≠ 0 := hL.ne'; field_simp; ring
  have hle : ‖grad_f x‖ ^ 2 / (2 * L) ≤ f x - f_star := by linarith [hid, hquad, hf]
  exact ((div_le_iff₀ (by positivity : 0 < 2 * L)).mp hle).trans_eq (by ring)

private lemma norm_grad_x₀_le_of_L_mul_delta_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {grad_f : E → E} {L f_star Δ ε : ℝ}
    {x₀ : E} (hsmooth : IsSmoothObjective f grad_f L f_star) (hΔ : f x₀ - f_star ≤ Δ)
    (hsmall : L * Δ ≤ ε ^ 2 / 100) (hε : 0 < ε) :
    ‖grad_f x₀‖ ≤ ε := by
  have hsq : ‖grad_f x₀‖ ^ 2 ≤ ε ^ 2 := by
    have := (norm_grad_sq_le_two_mul_L_mul_gap hsmooth x₀).trans
      (mul_le_mul_of_nonneg_left hΔ (mul_nonneg zero_le_two hsmooth.L_pos.le))
    linarith [sq_nonneg ε]
  nlinarith [norm_nonneg (grad_f x₀), hε.le]

private lemma f_virtualSeqEq557_one_sub_le_two_mul_delta {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {grad_f : E → E} {L f_star Δ ε η c : ℝ}
    {x₀ : E} {n τ_C : ℕ} (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hΔ : f x₀ - f_star ≤ Δ) (hlarge : ε ^ 2 / 100 < L * Δ)
    (hη_nn : 0 ≤ η) (hη_le : η ≤ ε / (20 * c * (τ_C : ℝ) * L))
    (hc_pos : 0 < c) (hτ_pos : 1 ≤ τ_C) (hε : 0 < ε)
    (sched : InitialPoolSchedule E n τ_C) (hx₀ : sched.x₀ = x₀) (hη : sched.η = η)
    (hc : sched.c = c) :
    f (virtualSeqEq557 sched.x₀ sched.η sched.C₀ sched.g₀ sched.g 1) - f_star ≤ 2 * Δ := by
  have hL := hsmooth.L_pos
  have hτ_r : (0 : ℝ) < (τ_C : ℝ) := Nat.cast_pos.mpr hτ_pos
  have hLΔ_pos : 0 < L * Δ := lt_of_le_of_lt (by positivity) hlarge
  let r := Real.sqrt (L * Δ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hLΔ_pos
  have hr_sq : r ^ 2 = L * Δ := Real.sq_sqrt hLΔ_pos.le
  have hε_lt : ε < 10 * r := by
    have h1 : ε ^ 2 < (10 * r) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (10 * r - ε)]
  have hg_le : ‖grad_f x₀‖ ≤ (3 / 2) * r := by
    have hsq := (norm_grad_sq_le_two_mul_L_mul_gap hsmooth x₀).trans
      (mul_le_mul_of_nonneg_left hΔ (mul_nonneg zero_le_two hL.le))
    have hsq' : ‖grad_f x₀‖ ^ 2 ≤ ((3 / 2) * r) ^ 2 := by nlinarith [hr_sq]
    nlinarith [norm_nonneg (grad_f x₀)]
  let y := virtualSeqEq557 sched.x₀ sched.η sched.C₀ sched.g₀ sched.g 1
  have hy_norm : ‖y - x₀‖ ≤ η * c * (τ_C : ℝ) :=
    norm_virtualSeqEq557_one_sub_x₀_le sched hx₀ hη hc hη_nn
  have hLu_le : L * ‖y - x₀‖ ≤ r / 2 := by
    have h1 : L * ‖y - x₀‖ ≤ η * (c * (τ_C : ℝ) * L) := by
      calc L * ‖y - x₀‖ ≤ L * (η * c * (τ_C : ℝ)) := mul_le_mul_of_nonneg_left hy_norm hL.le
        _ = η * (c * (τ_C : ℝ) * L) := by ring
    have h2 : η * (c * (τ_C : ℝ) * L) ≤ ε / 20 := by
      refine (mul_le_mul_of_nonneg_right hη_le (by positivity)).trans_eq ?_
      have hc0 : c ≠ 0 := hc_pos.ne'
      have hτ0 : (τ_C : ℝ) ≠ 0 := hτ_r.ne'
      have hL0 : L ≠ 0 := hL.ne'
      field_simp
    linarith
  have hquad := smooth_quadratic_upper_bound hsmooth.hasGradientAt hsmooth.norm_grad_sub_le y x₀
  have hinn : ⟪y - x₀, grad_f x₀⟫_ℝ ≤ ‖y - x₀‖ * ‖grad_f x₀‖ := real_inner_le_norm _ _
  have hLdiff : L * (f y - f x₀) ≤ L * Δ := by
    have h1 : L * (f y - f x₀) ≤
        (L * ‖y - x₀‖) * ‖grad_f x₀‖ + (1 / 2) * (L * ‖y - x₀‖) ^ 2 := by
      have hdiff : f y - f x₀ ≤ ‖y - x₀‖ * ‖grad_f x₀‖ + L / 2 * ‖y - x₀‖ ^ 2 := by
        linarith [hquad, hinn]
      calc L * (f y - f x₀) ≤ L * (‖y - x₀‖ * ‖grad_f x₀‖ + L / 2 * ‖y - x₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hdiff hL.le
        _ = (L * ‖y - x₀‖) * ‖grad_f x₀‖ + (1 / 2) * (L * ‖y - x₀‖) ^ 2 := by ring
    have h2 : (L * ‖y - x₀‖) * ‖grad_f x₀‖ ≤ (r / 2) * ((3 / 2) * r) :=
      mul_le_mul hLu_le hg_le (norm_nonneg _) (by positivity)
    have h3 : (1 / 2) * (L * ‖y - x₀‖) ^ 2 ≤ (1 / 2) * (r / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLu_le 2) (by positivity)
    linarith [hr_sq]
  have hf_diff : f y - f x₀ ≤ Δ := le_of_mul_le_mul_left hLdiff hL
  linarith

private lemma norm_grad_x₀_div_succ_le_half_eps {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {grad_f : E → E} {L f_star Δ ε η : ℝ}
    {x₀ : E} {τ_C T_shift : ℕ} (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hΔ : f x₀ - f_star ≤ Δ) (hlarge : ε ^ 2 / 100 < L * Δ) (hη_pos : 0 < η)
    (hη_le : η ≤ 1 / (4 * (τ_C : ℝ) * L)) (hτ_pos : 1 ≤ τ_C) (hε : 0 < ε)
    (hT_shift : 160 * (2 * Δ) / (η * (ε / 2) ^ 2) ≤ (T_shift : ℝ)) :
    ‖grad_f x₀‖ / ((T_shift + 1 : ℕ) : ℝ) ≤ ε / 2 := by
  have hL := hsmooth.L_pos
  have hτ_r : (1 : ℝ) ≤ (τ_C : ℝ) := Nat.one_le_cast.mpr hτ_pos
  have hLΔ_pos : 0 < L * Δ := lt_of_le_of_lt (by positivity) hlarge
  have hΔ_nn : 0 ≤ Δ := by
    have hdiv := div_nonneg hLΔ_pos.le hL.le
    rwa [mul_div_cancel_left₀ _ hL.ne'] at hdiv
  let r := Real.sqrt (L * Δ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hLΔ_pos
  have hr_sq : r ^ 2 = L * Δ := Real.sq_sqrt hLΔ_pos.le
  have hε_lt : ε < 10 * r := by
    have h1 : ε ^ 2 < (10 * r) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (10 * r - ε)]
  have hg_le : ‖grad_f x₀‖ ≤ (3 / 2) * r := by
    have hsq := (norm_grad_sq_le_two_mul_L_mul_gap hsmooth x₀).trans
      (mul_le_mul_of_nonneg_left hΔ (mul_nonneg zero_le_two hL.le))
    have hsq' : ‖grad_f x₀‖ ^ 2 ≤ ((3 / 2) * r) ^ 2 := by nlinarith [hr_sq]
    nlinarith [norm_nonneg (grad_f x₀)]
  have hη_le_4L : η ≤ 1 / (4 * L) :=
    hη_le.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hinv_η : 4 * L ≤ 1 / η :=
    (le_div_iff₀ hη_pos).mpr (by nlinarith [(le_div_iff₀ (by positivity : 0 < 4 * L)).mp hη_le_4L])
  have hT_ge : 5120 * r ^ 2 / ε ^ 2 ≤ ((T_shift + 1 : ℕ) : ℝ) := by
    have h1 : 5120 * r ^ 2 / ε ^ 2 = 1280 * Δ * (4 * L) / ε ^ 2 := by rw [hr_sq]; ring
    have h2 : 1280 * Δ * (4 * L) / ε ^ 2 ≤ 1280 * Δ * (1 / η) / ε ^ 2 := by gcongr
    have h3 : 1280 * Δ * (1 / η) / ε ^ 2 = 160 * (2 * Δ) / (η * (ε / 2) ^ 2) := by
      have hε0 : ε ≠ 0 := hε.ne'; have hη0 : η ≠ 0 := hη_pos.ne'; field_simp; ring
    have h4 : (T_shift : ℝ) ≤ ((T_shift + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith
  have hT_pos : (0 : ℝ) < ((T_shift + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [div_le_iff₀ hT_pos]
  have hmul : 3 * r ≤ ε * ((T_shift + 1 : ℕ) : ℝ) := by
    have h1 : 5120 * r ^ 2 / ε ≤ ε * ((T_shift + 1 : ℕ) : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hT_ge hε.le
      have heq : ε * (5120 * r ^ 2 / ε ^ 2) = 5120 * r ^ 2 / ε := by
        have : ε ≠ 0 := hε.ne'; field_simp
      rwa [heq] at hm
    have h2 : 3 * r * ε ≤ 5120 * r ^ 2 := by nlinarith
    have h3 : 3 * r ≤ 5120 * r ^ 2 / ε := (le_div_iff₀ hε).mpr h2
    linarith
  linarith

private lemma initialPool_shifted_expectation_avg_le {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {grad_f : E → E} {x₀ : E} {x : Ω → ℕ → E} {ε : ℝ} {T_shift : ℕ}
    (hx0 : ∀ ω, x ω 0 = x₀) (hT_shift : 0 < T_shift) (hε : 0 ≤ ε)
    (hhead : ‖grad_f x₀‖ / ((T_shift + 1 : ℕ) : ℝ) ≤ ε / 2)
    (htail : (1 / (T_shift : ℝ)) * ∑ s ∈ Finset.range T_shift,
      ∫ ω, ‖grad_f (x ω (s + 1))‖ ∂μ ≤ ε / 2) :
    (1 / ((T_shift + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (T_shift + 1),
      ∫ ω, ‖grad_f (x ω t)‖ ∂μ ≤ ε := by
  have hT1_pos : (0 : ℝ) < ((T_shift + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hTs_pos : (0 : ℝ) < (T_shift : ℝ) := Nat.cast_pos.mpr hT_shift
  have hsplit : ∑ t ∈ Finset.range (T_shift + 1), ∫ ω, ‖grad_f (x ω t)‖ ∂μ =
      ‖grad_f x₀‖ + ∑ s ∈ Finset.range T_shift, ∫ ω, ‖grad_f (x ω (s + 1))‖ ∂μ := by
    rw [Finset.sum_range_succ']
    have h0 : ∫ ω, ‖grad_f (x ω 0)‖ ∂μ = ‖grad_f x₀‖ := by
      simp_rw [hx0, integral_const, probReal_univ, one_smul]
    linarith
  have htail_sum : ∑ s ∈ Finset.range T_shift, ∫ ω, ‖grad_f (x ω (s + 1))‖ ∂μ ≤
      (T_shift : ℝ) * (ε / 2) := by
    have hmul := mul_le_mul_of_nonneg_left htail hTs_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hTs_pos.ne', one_mul] at hmul
  have htail_le : (∑ s ∈ Finset.range T_shift, ∫ ω, ‖grad_f (x ω (s + 1))‖ ∂μ) /
      ((T_shift + 1 : ℕ) : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hT1_pos]
    have hle : (T_shift : ℝ) * (ε / 2) ≤ (ε / 2) * ((T_shift + 1 : ℕ) : ℝ) := by
      have : (T_shift : ℝ) ≤ ((T_shift + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    exact htail_sum.trans hle
  rw [one_div_mul_eq_div, hsplit, add_div]
  linarith

private lemma initialPool_shifted_high_prob_avg_le {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {grad_f : E → E} {x₀ : E} {x : Ω → ℕ → E} {ε δ : ℝ} {T_shift : ℕ}
    (hx0 : ∀ ω, x ω 0 = x₀) (hT_shift : 0 < T_shift) (hε : 0 ≤ ε)
    (hhead : ‖grad_f x₀‖ / ((T_shift + 1 : ℕ) : ℝ) ≤ ε / 2)
    (htail : 1 - δ ≤ μ.real {ω | (1 / (T_shift : ℝ)) *
      ∑ s ∈ Finset.range T_shift, ‖grad_f (x ω (s + 1))‖ ≤ ε / 2}) :
    1 - δ ≤ μ.real {ω | (1 / ((T_shift + 1 : ℕ) : ℝ)) *
      ∑ t ∈ Finset.range (T_shift + 1), ‖grad_f (x ω t)‖ ≤ ε} := by
  have hT1_pos : (0 : ℝ) < ((T_shift + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hTs_pos : (0 : ℝ) < (T_shift : ℝ) := Nat.cast_pos.mpr hT_shift
  refine htail.trans (measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred_eq] at hω ⊢
  have htail_sum :
      ∑ s ∈ Finset.range T_shift, ‖grad_f (x ω (s + 1))‖ ≤ (T_shift : ℝ) * (ε / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hω hTs_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hTs_pos.ne', one_mul] at hmul
  have hhead' : ‖grad_f x₀‖ ≤ (ε / 2) * ((T_shift + 1 : ℕ) : ℝ) :=
    (div_le_iff₀ hT1_pos).mp hhead
  have hTs_le : (T_shift : ℝ) ≤ ((T_shift + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hε2_nn : 0 ≤ ε / 2 := div_nonneg hε zero_le_two
  have hsum : ∑ t ∈ Finset.range (T_shift + 1), ‖grad_f (x ω t)‖ ≤
      ε * ((T_shift + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_range_succ', hx0 ω]; nlinarith
  rw [one_div_mul_eq_div, div_le_iff₀ hT1_pos]
  exact hsum

private lemma initialPool_expectation_shifted_core
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : E → ℝ} {grad_f : E → E} {L f_star θ σ ζ Δ ε : ℝ} {x₀ : E}
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hτ_C : 1 ≤ τ_C)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hΔ : f x₀ - f_star ≤ Δ)
    (sched : Ω → InitialPoolSchedule E n τ_C)
    (hx₀_eq : ∀ ω, (sched ω).x₀ = x₀)
    (hc_eq : ∀ ω, (sched ω).c = expectationClipRadius θ σ ζ (ε / 2))
    (hη_eq : ∀ ω, (sched ω).η =
      expectationStepSize θ σ ζ L (expectationClipRadius θ σ ζ (ε / 2)) (ε / 2) τ_C)
    (hint_ft0 :
      Integrable (fun ω ↦ f (virtualSeqEq557 (sched ω).x₀ (sched ω).η (sched ω).C₀
        (sched ω).g₀ (sched ω).g 1)) μ)
    (htail_fn :
      ((∫ ω, f (virtualSeqEq557 (sched ω).x₀ (sched ω).η (sched ω).C₀
        (sched ω).g₀ (sched ω).g 1) ∂μ) - f_star ≤ 2 * Δ) →
      let c := expectationClipRadius θ σ ζ (ε / 2)
      let η := expectationStepSize θ σ ζ L c (ε / 2) τ_C
      0 < expectationHorizon (2 * Δ) η (ε / 2) ∧
        (1 / (expectationHorizon (2 * Δ) η (ε / 2) : ℝ)) *
          ∑ s ∈ Finset.range (expectationHorizon (2 * Δ) η (ε / 2)),
            ∫ ω, ‖grad_f ((sched ω).x (s + 1))‖ ∂μ ≤ ε / 2) :
    let L_log := expectationLogFactor θ σ ζ (ε / 2)
    let c := expectationClipRadius θ σ ζ (ε / 2)
    let η := expectationStepSize θ σ ζ L c (ε / 2) τ_C
    let T := if L * Δ ≤ ε ^ 2 / 100 then 1 else expectationHorizon (2 * Δ) η (ε / 2) + 1
    0 < T ∧
      (T : ℝ) ≤ 3 + (32 * expectationComplexityConst θ) *
        (((σ ^ 2 * L_log ^ (2 * θ) + ζ ^ 2) * L * Δ) / ε ^ 4 +
          ((σ * L_log ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * L * Δ) / ε ^ 2) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖grad_f ((sched ω).x t)‖ ∂μ ≤ ε := by
  dsimp only
  have hΔ_nn : 0 ≤ Δ := (sub_nonneg.mpr (hsmooth.f_star_le x₀)).trans hΔ
  have hε2 : ε / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  let L_log := expectationLogFactor θ σ ζ (ε / 2)
  let c := expectationClipRadius θ σ ζ (ε / 2)
  let η := expectationStepSize θ σ ζ L c (ε / 2) τ_C
  have hmain := expectation_convergence_clipped_asgd_of_x_tilde (Ω := Ω) (E := E) (n := n)
    (τ_C := τ_C) hθ hσ hζ hsmooth.L_pos (by linarith : 0 ≤ 2 * Δ) hτ_C hε2
  dsimp only at hmain
  rcases hmain with ⟨hcε, _, _, hη_pos, hη_le1, _, _, _, _⟩
  have hT_tilde := expectationHorizon_le_tildeO_of_pos (τ_C := τ_C) hθ hσ hζ
    hsmooth.L_pos (by linarith : 0 ≤ 2 * Δ) hτ_C hε2.1
  dsimp only at hT_tilde
  have hLlog_nn : 0 ≤ L_log := (expectationLogFactor_pos θ σ ζ (ε / 2)).le
  have hC_nn : 0 ≤ expectationComplexityConst θ := (expectationComplexityConst_pos θ).le
  have htilde_scaled : (expectationHorizon (2 * Δ) η (ε / 2) + 1 : ℝ) ≤
      3 + (32 * expectationComplexityConst θ) *
        (((σ ^ 2 * L_log ^ (2 * θ) + ζ ^ 2) * L * Δ) / ε ^ 4 +
          ((σ * L_log ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * L * Δ) / ε ^ 2) := by
    have h1 : ((σ ^ 2 * L_log ^ (2 * θ) + ζ ^ 2) * L * (2 * Δ)) / (ε / 2) ^ 4 =
        32 * (((σ ^ 2 * L_log ^ (2 * θ) + ζ ^ 2) * L * Δ) / ε ^ 4) := by ring
    have h2 : ((σ * L_log ^ θ + ζ) * (τ_C : ℝ) * L * (2 * Δ)) / (ε / 2) ^ 3 ≤
        32 * (((σ * L_log ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3) := by
      have : ((σ * L_log ^ θ + ζ) * (τ_C : ℝ) * L * (2 * Δ)) / (ε / 2) ^ 3 =
          16 * (((σ * L_log ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3) := by ring
      have hnn : 0 ≤ ((σ * L_log ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3 := by
        have := Real.rpow_nonneg hLlog_nn θ; have := hsmooth.L_pos; have := hε.1; positivity
      linarith
    have h3 : ((τ_C : ℝ) * L * (2 * Δ)) / (ε / 2) ^ 2 ≤
        32 * (((τ_C : ℝ) * L * Δ) / ε ^ 2) := by
      have : ((τ_C : ℝ) * L * (2 * Δ)) / (ε / 2) ^ 2 =
          8 * (((τ_C : ℝ) * L * Δ) / ε ^ 2) := by ring
      have hnn : 0 ≤ ((τ_C : ℝ) * L * Δ) / ε ^ 2 := by
        have := hsmooth.L_pos; have := hε.1; positivity
      linarith
    dsimp [L_log, c, η] at h1 h2 h3 ⊢
    nlinarith [hT_tilde]
  by_cases hsmall : L * Δ ≤ ε ^ 2 / 100
  · simp only [hsmall, ↓reduceIte]
    have hsum_nn : 0 ≤ (32 * expectationComplexityConst θ) *
        (((σ ^ 2 * L_log ^ (2 * θ) + ζ ^ 2) * L * Δ) / ε ^ 4 +
          ((σ * L_log ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * L * Δ) / ε ^ 2) := by
      have := Real.rpow_nonneg hLlog_nn (2 * θ); have := Real.rpow_nonneg hLlog_nn θ
      have := hsmooth.L_pos; have := hε.1; positivity
    refine ⟨Nat.one_pos, ?_, ?_⟩
    · exact le_add_of_le_of_nonneg (by norm_num : ((1 : ℕ) : ℝ) ≤ 3) hsum_nn
    · simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, div_one, one_mul]
      have hx0 : ∀ ω, (sched ω).x 0 = x₀ := fun ω ↦ (sched ω).x_zero.trans (hx₀_eq ω)
      simp_rw [hx0, integral_const, probReal_univ, one_smul]
      exact norm_grad_x₀_le_of_L_mul_delta_le hsmooth hΔ hsmall hε.1
  · simp only [hsmall, ↓reduceIte]
    have hlarge : ε ^ 2 / 100 < L * Δ := lt_of_not_ge hsmall
    have hc_pos : 0 < c := hε2.1.trans_le hcε
    have hη_le_step : η ≤ (ε / 2) / (10 * c * (τ_C : ℝ) * L) := by
      dsimp [η]; rw [expectationStepSize_apply]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hη_le_20 : η ≤ ε / (20 * c * (τ_C : ℝ) * L) := hη_le_step.trans_eq (by ring)
    have hΔ_base :
        (∫ ω, f (virtualSeqEq557 (sched ω).x₀ (sched ω).η (sched ω).C₀ (sched ω).g₀
          (sched ω).g 1) ∂μ) - f_star ≤ 2 * Δ := by
      have hpw : ∀ ω, f (virtualSeqEq557 (sched ω).x₀ (sched ω).η (sched ω).C₀ (sched ω).g₀
          (sched ω).g 1) - f_star ≤ 2 * Δ := fun ω ↦
        f_virtualSeqEq557_one_sub_le_two_mul_delta hsmooth hΔ hlarge hη_pos.le hη_le_20
          hc_pos hτ_C hε.1 (sched ω) (hx₀_eq ω) (hη_eq ω) (hc_eq ω)
      have hle : ∫ ω, (f (virtualSeqEq557 (sched ω).x₀ (sched ω).η (sched ω).C₀ (sched ω).g₀
            (sched ω).g 1) - f_star) ∂μ ≤ ∫ _ : Ω, 2 * Δ ∂μ :=
        integral_mono (hint_ft0.sub (integrable_const _)) (integrable_const _) hpw
      rw [integral_sub hint_ft0 (integrable_const _), integral_const, integral_const,
        probReal_univ, one_smul, smul_eq_mul, mul_comm (1 : ℝ), mul_one] at hle
      exact hle
    obtain ⟨hT_shift_pos, htail⟩ := htail_fn hΔ_base
    have hhead := norm_grad_x₀_div_succ_le_half_eps hsmooth hΔ hlarge hη_pos hη_le1 hτ_C hε.1
      (le_expectationHorizon_cast (Δ := 2 * Δ) (η := η) (ε := ε / 2))
    refine ⟨Nat.succ_pos _, by push_cast; exact htilde_scaled, ?_⟩
    exact initialPool_shifted_expectation_avg_le (x := fun ω t ↦ (sched ω).x t)
      (fun ω ↦ (sched ω).x_zero.trans (hx₀_eq ω)) hT_shift_pos hε.1.le hhead htail

private lemma initialPool_high_prob_shifted_core
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : E → ℝ} {grad_f : E → E} {L f_star θ σ ζ Δ ε δ : ℝ} {x₀ : E}
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hτ_C : 1 ≤ τ_C)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hΔ : f x₀ - f_star ≤ Δ)
    (sched : Ω → InitialPoolSchedule E n τ_C)
    (hx₀_eq : ∀ ω, (sched ω).x₀ = x₀)
    (hc_eq : ∀ ω, (sched ω).c = highProbClipRadius θ σ ζ L (2 * Δ) (ε / 2) δ τ_C)
    (hη_eq : ∀ ω, (sched ω).η =
      highProbStepSize L (highProbClipRadius θ σ ζ L (2 * Δ) (ε / 2) δ τ_C) (ε / 2) τ_C)
    (htail_fn :
      (∀ ω, f (virtualSeqEq557 (sched ω).x₀ (sched ω).η (sched ω).C₀
        (sched ω).g₀ (sched ω).g 1) - f_star ≤ 2 * Δ) →
      let T := highProbHorizon θ σ ζ L (2 * Δ) (ε / 2) δ τ_C
      0 < T ∧ 1 - δ ≤ μ.real {ω |
        (1 / (T : ℝ)) * ∑ s ∈ Finset.range T, ‖grad_f ((sched ω).x (s + 1))‖ ≤ ε / 2}) :
    let L_eff := highProbEffectiveLog θ σ ζ L (2 * Δ) (ε / 2) δ τ_C
    let T := if L * Δ ≤ ε ^ 2 / 100 then 1
      else highProbHorizon θ σ ζ L (2 * Δ) (ε / 2) δ τ_C + 1
    0 < T ∧
      1 - δ ≤ μ.real {ω |
        (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖grad_f ((sched ω).x t)‖) ≤ ε} ∧
      (T : ℝ) ≤ 3 + (32 * highProbComplexityConst) *
        (((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * L * Δ) / ε ^ 4 +
          ((σ * L_eff ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * L * Δ) / ε ^ 2 +
          ((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * Real.log (2 / δ)) / ε ^ 2 +
          Real.log (2 / δ)) := by
  dsimp only
  have hΔ_nn : 0 ≤ Δ := (sub_nonneg.mpr (hsmooth.f_star_le x₀)).trans hΔ
  have hε2 : ε / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  let c := highProbClipRadius θ σ ζ L (2 * Δ) (ε / 2) δ τ_C
  let η := highProbStepSize L c (ε / 2) τ_C
  let L_eff := highProbEffectiveLog θ σ ζ L (2 * Δ) (ε / 2) δ τ_C
  have hmain := high_prob_convergence_clipped_asgd_of_x_tilde (Ω := Ω) (E := E) (n := n)
    (τ_C := τ_C) hθ hσ hζ hsmooth.L_pos (by linarith : 0 ≤ 2 * Δ) hτ_C hε2 hδ
  dsimp only at hmain
  rcases hmain with ⟨hcε, _, _, hη_pos, hη_le1, _, _, htildeO, _⟩
  have hLe_nn : 0 ≤ L_eff := zero_le_one.trans (one_le_highProbEffectiveLog _ _ _ _ _ _ _ _)
  have hlog2δ_nn : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ.1).mpr (by linarith [hδ.2]))
  have htilde_scaled : (highProbHorizon θ σ ζ L (2 * Δ) (ε / 2) δ τ_C + 1 : ℝ) ≤
      3 + (32 * highProbComplexityConst) *
        (((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * L * Δ) / ε ^ 4 +
          ((σ * L_eff ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * L * Δ) / ε ^ 2 +
          ((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * Real.log (2 / δ)) / ε ^ 2 +
          Real.log (2 / δ)) := by
    have h1 : ((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * L * (2 * Δ)) / (ε / 2) ^ 4 =
        32 * (((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * L * Δ) / ε ^ 4) := by ring
    have h2 : ((σ * L_eff ^ θ + ζ) * (τ_C : ℝ) * L * (2 * Δ)) / (ε / 2) ^ 3 ≤
        32 * (((σ * L_eff ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3) := by
      have : ((σ * L_eff ^ θ + ζ) * (τ_C : ℝ) * L * (2 * Δ)) / (ε / 2) ^ 3 =
          16 * (((σ * L_eff ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3) := by ring
      have hnn : 0 ≤ ((σ * L_eff ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3 := by
        have := Real.rpow_nonneg hLe_nn θ; have := hsmooth.L_pos; have := hε.1; positivity
      linarith
    have h3 : ((τ_C : ℝ) * L * (2 * Δ)) / (ε / 2) ^ 2 ≤
        32 * (((τ_C : ℝ) * L * Δ) / ε ^ 2) := by
      have : ((τ_C : ℝ) * L * (2 * Δ)) / (ε / 2) ^ 2 =
          8 * (((τ_C : ℝ) * L * Δ) / ε ^ 2) := by ring
      have hnn : 0 ≤ ((τ_C : ℝ) * L * Δ) / ε ^ 2 := by
        have := hsmooth.L_pos; have := hε.1; positivity
      linarith
    have h4 : ((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * Real.log (2 / δ)) / (ε / 2) ^ 2 ≤
        32 * (((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * Real.log (2 / δ)) / ε ^ 2) := by
      have : ((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * Real.log (2 / δ)) / (ε / 2) ^ 2 =
          4 * (((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * Real.log (2 / δ)) / ε ^ 2) := by ring
      have hnn : 0 ≤ ((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * Real.log (2 / δ)) / ε ^ 2 := by
        have := Real.rpow_nonneg hLe_nn (2 * θ); have := hε.1; positivity
      linarith
    have hC_nn : 0 ≤ highProbComplexityConst := highProbComplexityConst_pos.le
    dsimp [c, η, L_eff] at h1 h2 h3 h4 ⊢
    nlinarith [htildeO]
  by_cases hsmall : L * Δ ≤ ε ^ 2 / 100
  · simp only [hsmall, ↓reduceIte]
    have hsum_nn : 0 ≤ (32 * highProbComplexityConst) *
        (((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * L * Δ) / ε ^ 4 +
          ((σ * L_eff ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * L * Δ) / ε ^ 2 +
          ((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * Real.log (2 / δ)) / ε ^ 2 +
          Real.log (2 / δ)) := by
      have := Real.rpow_nonneg hLe_nn (2 * θ); have := Real.rpow_nonneg hLe_nn θ
      have := hsmooth.L_pos; have := hε.1; have := highProbComplexityConst_pos; positivity
    refine ⟨Nat.one_pos, ?_, le_add_of_le_of_nonneg (by norm_num : ((1 : ℕ) : ℝ) ≤ 3) hsum_nn⟩
    calc 1 - δ ≤ μ.real (Set.univ : Set Ω) := by rw [probReal_univ]; linarith [hδ.1]
      _ ≤ μ.real {ω | (1 / ((1 : ℕ) : ℝ)) *
          (∑ t ∈ Finset.range 1, ‖grad_f ((sched ω).x t)‖) ≤ ε} := by
        refine measureReal_mono fun ω _ ↦ ?_
        simp only [Set.mem_ofPred_eq, Finset.range_one, Finset.sum_singleton,
          Nat.cast_one, div_one, one_mul, (sched ω).x_zero, hx₀_eq ω]
        exact norm_grad_x₀_le_of_L_mul_delta_le hsmooth hΔ hsmall hε.1
  · simp only [hsmall, ↓reduceIte]
    have hlarge : ε ^ 2 / 100 < L * Δ := lt_of_not_ge hsmall
    have hc_pos : 0 < c := hε2.1.trans_le hcε
    have hη_le_step : η ≤ (ε / 2) / (11 * c * (τ_C : ℝ) * L) := by
      dsimp [η]; rw [highProbStepSize_apply]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hη_le_20 : η ≤ ε / (20 * c * (τ_C : ℝ) * L) := by
      have hτr : (0 : ℝ) < (τ_C : ℝ) := Nat.cast_pos.mpr hτ_C
      have hLpos := hsmooth.L_pos
      refine hη_le_step.trans ?_
      have heq : (ε / 2) / (11 * c * (τ_C : ℝ) * L) = ε / (22 * c * (τ_C : ℝ) * L) := by ring
      rw [heq]
      exact div_le_div_of_nonneg_left hε.1.le (by positivity)
        (by nlinarith [mul_pos (mul_pos hc_pos hτr) hLpos])
    have hΔ_base : ∀ ω, f (virtualSeqEq557 (sched ω).x₀ (sched ω).η (sched ω).C₀ (sched ω).g₀
        (sched ω).g 1) - f_star ≤ 2 * Δ := fun ω ↦
      f_virtualSeqEq557_one_sub_le_two_mul_delta hsmooth hΔ hlarge hη_pos.le hη_le_20
        hc_pos hτ_C hε.1 (sched ω) (hx₀_eq ω) (hη_eq ω) (hc_eq ω)
    obtain ⟨hT_shift_pos, hprob_tail⟩ := htail_fn hΔ_base
    have hT_cast_ge : 160 * (2 * Δ) / (η * (ε / 2) ^ 2) ≤
        (highProbHorizon θ σ ζ L (2 * Δ) (ε / 2) δ τ_C : ℝ) := by
      rw [highProbHorizon_apply, highProbHorizonOf_apply]
      have hmax : 160 * (2 * Δ) / (η * (ε / 2) ^ 2) ≤
          max (5120 * c ^ 2 * Real.log (2 / δ) / (ε / 2) ^ 2)
            (160 * (2 * Δ) / (η * (ε / 2) ^ 2)) := le_max_right _ _
      have hle : (Nat.ceil (max (5120 * c ^ 2 * Real.log (2 / δ) / (ε / 2) ^ 2)
          (160 * (2 * Δ) / (η * (ε / 2) ^ 2))) : ℝ) ≤
          ((Nat.ceil (max (5120 * c ^ 2 * Real.log (2 / δ) / (ε / 2) ^ 2)
            (160 * (2 * Δ) / (η * (ε / 2) ^ 2))) + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact hmax.trans ((Nat.le_ceil _).trans hle)
    have hhead := norm_grad_x₀_div_succ_le_half_eps hsmooth hΔ hlarge hη_pos hη_le1 hτ_C hε.1
      hT_cast_ge
    refine ⟨Nat.succ_pos _, ?_, by push_cast; exact htilde_scaled⟩
    exact initialPool_shifted_high_prob_avg_le (x := fun ω t ↦ (sched ω).x t)
      (fun ω ↦ (sched ω).x_zero.trans (hx₀_eq ω)) hT_shift_pos hε.1.le hhead hprob_tail

/-- **Algorithm 1 (`main.tex:496-519`, Theorem 4.2)**: end-to-end convergence in expectation for
homogeneous Clipped ASGD directly on a `HomogeneousWorkerSchedule` (with initial active pool `C₀`
and virtual sequence `virtualSeqEq557`). -/
theorem algorithm1_homogeneous_expectation_convergence
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {f : E → ℝ} {grad_f : E → E} {L f_star θ σ Δ ε : ℝ} {x₀ : E}
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hθ : 0 < θ) (hσ : 0 < σ) (hτ_C : 1 ≤ τ_C) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : f x₀ - f_star ≤ Δ)
    (hsched : Ω → HomogeneousWorkerSchedule E n τ_C) (localRaw : ℕ → Fin n → Ω → E)
    (hx₀_eq : ∀ ω, (hsched ω).x₀ = x₀)
    (hc_eq : ∀ ω, (hsched ω).c = expectationClipRadius θ σ 0 (ε / 2))
    (hη_eq : ∀ ω, (hsched ω).η =
      expectationStepSize θ σ 0 L (expectationClipRadius θ σ 0 (ε / 2)) (ε / 2) τ_C)
    (hclip_eq : ∀ s ω, (hsched ω).g (s + 1) =
      clip (expectationClipRadius θ σ 0 (ε / 2)) (localRaw (s + 1) ((hsched ω).nextWorker s) ω))
    (hmeas_x : ∀ s, StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ (hsched ω).x (s + 1)))
    (hsum₀_meas : StronglyMeasurable[ℱ 1] (fun ω ↦ ∑ i ∈ (hsched ω).C₀, (hsched ω).g₀ i))
    (hworker_meas : ∀ s, Measurable[ℱ (s + 1)] (fun ω ↦ (hsched ω).nextWorker s))
    (hlocal_meas : ∀ s i, StronglyMeasurable[ℱ (s + 2)] (localRaw (s + 1) i))
    (hlocal_int : ∀ s i, Integrable (localRaw (s + 1) i) μ)
    (hunbiased : ∀ s i,
      μ[localRaw (s + 1) i | ℱ (s + 1)] =ᵐ[μ] fun ω ↦ grad_f ((hsched ω).x (s + 1)))
    (hsw : ∀ s i, IsCondSubWeibull (ℱ (s + 1))
      (fun ω ↦ ‖localRaw (s + 1) i ω - grad_f ((hsched ω).x (s + 1))‖) μ θ σ) :
    let L_log := expectationLogFactor θ σ 0 (ε / 2)
    let c := expectationClipRadius θ σ 0 (ε / 2)
    let η := expectationStepSize θ σ 0 L c (ε / 2) τ_C
    let T := if L * Δ ≤ ε ^ 2 / 100 then 1 else expectationHorizon (2 * Δ) η (ε / 2) + 1
    0 < T ∧
      (T : ℝ) ≤ 3 + (32 * expectationComplexityConst θ) *
        ((σ ^ 2 * L_log ^ (2 * θ) * L * Δ) / ε ^ 4 +
          (σ * L_log ^ θ * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * L * Δ) / ε ^ 2) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖grad_f ((hsched ω).x t)‖ ∂μ ≤ ε := by
  have hΔ_nn : 0 ≤ Δ := (sub_nonneg.mpr (hsmooth.f_star_le x₀)).trans hΔ
  have hε2 : ε / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hmain := expectation_convergence_clipped_asgd_of_x_tilde (Ω := Ω) (E := E) (n := n)
    (τ_C := τ_C) hθ hσ le_rfl hsmooth.L_pos (by linarith : 0 ≤ 2 * Δ) hτ_C hε2
  dsimp only at hmain
  rcases hmain with ⟨hcε, _, _, hη_pos, _, _, _, _, _⟩
  let c := expectationClipRadius θ σ 0 (ε / 2)
  let η := expectationStepSize θ σ 0 L c (ε / 2) τ_C
  have hc_pos : 0 < c := hε2.1.trans_le hcε
  let base := ClippedASGDBase.ofHomogeneousWorkerSchedule μ ℱ f grad_f L f_star θ σ η c x₀
    hsched localRaw hx₀_eq hη_eq hc_eq hclip_eq hsmooth hη_pos hc_pos hτ_C hmeas_x hsum₀_meas
    hworker_meas hlocal_meas hlocal_int hunbiased hsw
  have hhom := ClippedASGDBase.isHomogeneous_ofHomogeneousWorkerSchedule μ ℱ f grad_f L f_star
    θ σ η c x₀ hsched localRaw hx₀_eq hη_eq hc_eq hclip_eq hsmooth hη_pos hc_pos hτ_C hmeas_x
    hsum₀_meas hworker_meas hlocal_meas hlocal_int hunbiased hsw
  have hcore := initialPool_expectation_shifted_core μ hsmooth hθ hσ le_rfl hτ_C hε hΔ
    (fun ω ↦ (hsched ω).toInitialPoolSchedule) hx₀_eq hc_eq hη_eq (base.integrable_f_x_tilde 0)
    fun hΔ_base ↦ by
      obtain ⟨hT, _, htail⟩ := expectation_convergence_homogeneous_of_x_tilde base hhom
        (by linarith : 0 ≤ 2 * Δ) hε2 hΔ_base rfl rfl
      exact ⟨hT, htail⟩
  simpa only [zero_pow two_ne_zero, add_zero] using hcore

/-- **Algorithm 1 (`main.tex:496-519`, Theorem 4.3)**: end-to-end high-probability convergence for
homogeneous Clipped ASGD directly on a `HomogeneousWorkerSchedule` (with initial active pool `C₀`
and virtual sequence `virtualSeqEq557`). -/
theorem algorithm1_homogeneous_high_prob_convergence
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {f : E → ℝ} {grad_f : E → E} {L f_star θ σ Δ ε δ : ℝ} {x₀ : E}
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hθ : 0 < θ) (hσ : 0 < σ) (hτ_C : 1 ≤ τ_C)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : f x₀ - f_star ≤ Δ)
    (hsched : Ω → HomogeneousWorkerSchedule E n τ_C) (localRaw : ℕ → Fin n → Ω → E)
    (hx₀_eq : ∀ ω, (hsched ω).x₀ = x₀)
    (hc_eq : ∀ ω, (hsched ω).c = highProbClipRadius θ σ 0 L (2 * Δ) (ε / 2) δ τ_C)
    (hη_eq : ∀ ω, (hsched ω).η =
      highProbStepSize L (highProbClipRadius θ σ 0 L (2 * Δ) (ε / 2) δ τ_C) (ε / 2) τ_C)
    (hclip_eq : ∀ s ω, (hsched ω).g (s + 1) =
      clip (highProbClipRadius θ σ 0 L (2 * Δ) (ε / 2) δ τ_C)
        (localRaw (s + 1) ((hsched ω).nextWorker s) ω))
    (hmeas_x : ∀ s, StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ (hsched ω).x (s + 1)))
    (hsum₀_meas : StronglyMeasurable[ℱ 1] (fun ω ↦ ∑ i ∈ (hsched ω).C₀, (hsched ω).g₀ i))
    (hworker_meas : ∀ s, Measurable[ℱ (s + 1)] (fun ω ↦ (hsched ω).nextWorker s))
    (hlocal_meas : ∀ s i, StronglyMeasurable[ℱ (s + 2)] (localRaw (s + 1) i))
    (hlocal_int : ∀ s i, Integrable (localRaw (s + 1) i) μ)
    (hunbiased : ∀ s i,
      μ[localRaw (s + 1) i | ℱ (s + 1)] =ᵐ[μ] fun ω ↦ grad_f ((hsched ω).x (s + 1)))
    (hsw : ∀ s i, IsCondSubWeibull (ℱ (s + 1))
      (fun ω ↦ ‖localRaw (s + 1) i ω - grad_f ((hsched ω).x (s + 1))‖) μ θ σ) :
    let L_eff := highProbEffectiveLog θ σ 0 L (2 * Δ) (ε / 2) δ τ_C
    let T := if L * Δ ≤ ε ^ 2 / 100 then 1
      else highProbHorizon θ σ 0 L (2 * Δ) (ε / 2) δ τ_C + 1
    0 < T ∧
      1 - δ ≤ μ.real {ω |
        (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖grad_f ((hsched ω).x t)‖) ≤ ε} ∧
      (T : ℝ) ≤ 3 + (32 * highProbComplexityConst) *
        ((σ ^ 2 * L_eff ^ (2 * θ) * L * Δ) / ε ^ 4 +
          (σ * L_eff ^ θ * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * L * Δ) / ε ^ 2 +
          (σ ^ 2 * L_eff ^ (2 * θ) * Real.log (2 / δ)) / ε ^ 2 +
          Real.log (2 / δ)) := by
  have hΔ_nn : 0 ≤ Δ := (sub_nonneg.mpr (hsmooth.f_star_le x₀)).trans hΔ
  have hε2 : ε / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hmain := high_prob_convergence_clipped_asgd_of_x_tilde (Ω := Ω) (E := E) (n := n)
    (τ_C := τ_C) hθ hσ le_rfl hsmooth.L_pos (by linarith : 0 ≤ 2 * Δ) hτ_C hε2 hδ
  dsimp only at hmain
  rcases hmain with ⟨hcε, _, _, hη_pos, _, _, _, _, _⟩
  let c := highProbClipRadius θ σ 0 L (2 * Δ) (ε / 2) δ τ_C
  let η := highProbStepSize L c (ε / 2) τ_C
  have hc_pos : 0 < c := hε2.1.trans_le hcε
  let base := ClippedASGDBase.ofHomogeneousWorkerSchedule μ ℱ f grad_f L f_star θ σ η c x₀
    hsched localRaw hx₀_eq hη_eq hc_eq hclip_eq hsmooth hη_pos hc_pos hτ_C hmeas_x hsum₀_meas
    hworker_meas hlocal_meas hlocal_int hunbiased hsw
  have hhom := ClippedASGDBase.isHomogeneous_ofHomogeneousWorkerSchedule μ ℱ f grad_f L f_star
    θ σ η c x₀ hsched localRaw hx₀_eq hη_eq hc_eq hclip_eq hsmooth hη_pos hc_pos hτ_C hmeas_x
    hsum₀_meas hworker_meas hlocal_meas hlocal_int hunbiased hsw
  have hcore := initialPool_high_prob_shifted_core μ hsmooth hθ hσ le_rfl hτ_C hε hδ hΔ
    (fun ω ↦ (hsched ω).toInitialPoolSchedule) hx₀_eq hc_eq hη_eq fun hΔ_base ↦ by
      obtain ⟨hT, hprob, _⟩ := high_prob_convergence_homogeneous_of_x_tilde base hhom
        hε2 hδ hΔ_base rfl rfl
      exact ⟨hT, hprob⟩
  simpa only [zero_pow two_ne_zero, add_zero] using hcore

/-- **Algorithm 2 (`main.tex:668-684`, Theorem 5.1)**: end-to-end convergence in expectation for
heterogeneous Clipped ASGD directly on an `InitialPoolSchedule` under independent uniform worker
sampling and bounded first-order heterogeneity. -/
theorem algorithm2_heterogeneous_expectation_convergence
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (hn : 1 ≤ n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (mData : ℕ → MeasurableSpace Ω)
    (hmG : ∀ s, ℱ (s + 1) ≤ mData (s + 1)) (hmData : ∀ s, mData (s + 1) ≤ ℱ (s + 2))
    {f : E → ℝ} {grad_f : E → E} {grad_fi : Fin n → E → E}
    {L f_star θ σ ζ Δ ε : ℝ} {x₀ : E}
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hhet : IsBoundedHeterogeneity grad_f grad_fi ζ)
    (hcont_fi : ∀ i : Fin n, Continuous (grad_fi i))
    (hθ : 0 < θ) (hσ : 0 < σ) (hτ_C : 1 ≤ τ_C) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : f x₀ - f_star ≤ Δ)
    (sched : Ω → InitialPoolSchedule E n τ_C) (worker : ℕ → Ω → Fin n)
    (localRaw : ℕ → Fin n → Ω → E)
    (hx₀_eq : ∀ ω, (sched ω).x₀ = x₀)
    (hc_eq : ∀ ω, (sched ω).c = expectationClipRadius θ σ ζ (ε / 2))
    (hη_eq : ∀ ω, (sched ω).η =
      expectationStepSize θ σ ζ L (expectationClipRadius θ σ ζ (ε / 2)) (ε / 2) τ_C)
    (hclip_eq : ∀ s ω, (sched ω).g (s + 1) =
      clip (expectationClipRadius θ σ ζ (ε / 2)) (localRaw (s + 1) (worker (s + 1) ω) ω))
    (hmeas_x : ∀ s, StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ (sched ω).x (s + 1)))
    (hsum₀_meas : StronglyMeasurable[ℱ 1] (fun ω ↦ ∑ i ∈ (sched ω).C₀, (sched ω).g₀ i))
    (hworker_meas : ∀ s, Measurable[ℱ (s + 2)] (worker (s + 1)))
    (hindep : ∀ s,
      Indep (MeasurableSpace.comap (worker (s + 1)) inferInstance) (mData (s + 1)) μ)
    (hunif : ∀ s (i : Fin n), μ.real {ω | worker (s + 1) ω = i} = 1 / (n : ℝ))
    (hlocal_meas : ∀ s i, StronglyMeasurable[mData (s + 1)] (localRaw (s + 1) i))
    (hlocal_int : ∀ s i, Integrable (localRaw (s + 1) i) μ)
    (hunbiased : ∀ s i,
      μ[localRaw (s + 1) i | ℱ (s + 1)] =ᵐ[μ] fun ω ↦ grad_fi i ((sched ω).x (s + 1)))
    (hsw : ∀ s i, IsCondSubWeibull (ℱ (s + 1))
      (fun ω ↦ ‖localRaw (s + 1) i ω - grad_fi i ((sched ω).x (s + 1))‖) μ θ σ) :
    let L_log := expectationLogFactor θ σ ζ (ε / 2)
    let c := expectationClipRadius θ σ ζ (ε / 2)
    let η := expectationStepSize θ σ ζ L c (ε / 2) τ_C
    let T := if L * Δ ≤ ε ^ 2 / 100 then 1 else expectationHorizon (2 * Δ) η (ε / 2) + 1
    0 < T ∧
      (T : ℝ) ≤ 3 + (32 * expectationComplexityConst θ) *
        (((σ ^ 2 * L_log ^ (2 * θ) + ζ ^ 2) * L * Δ) / ε ^ 4 +
          ((σ * L_log ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * L * Δ) / ε ^ 2) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖grad_f ((sched ω).x t)‖ ∂μ ≤ ε := by
  have hΔ_nn : 0 ≤ Δ := (sub_nonneg.mpr (hsmooth.f_star_le x₀)).trans hΔ
  have hε2 : ε / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hmain := expectation_convergence_clipped_asgd_of_x_tilde (Ω := Ω) (E := E) (n := n)
    (τ_C := τ_C) hθ hσ hhet.zeta_nonneg hsmooth.L_pos (by linarith : 0 ≤ 2 * Δ) hτ_C hε2
  dsimp only at hmain
  rcases hmain with ⟨hcε, _, _, hη_pos, _, _, _, _, _⟩
  let c := expectationClipRadius θ σ ζ (ε / 2)
  let η := expectationStepSize θ σ ζ L c (ε / 2) τ_C
  have hc_pos : 0 < c := hε2.1.trans_le hcε
  let base := ClippedASGDBase.ofUniformInitialPoolSchedule hn μ ℱ mData hmG hmData
    f grad_f grad_fi L f_star θ σ ζ η c x₀ sched worker localRaw hx₀_eq hη_eq hc_eq hclip_eq
    hsmooth hhet hcont_fi hη_pos hc_pos hτ_C hmeas_x hsum₀_meas hworker_meas hindep hunif
    hlocal_meas hlocal_int hunbiased hsw
  exact initialPool_expectation_shifted_core μ hsmooth hθ hσ hhet.zeta_nonneg hτ_C hε hΔ
    sched hx₀_eq hc_eq hη_eq (base.integrable_f_x_tilde 0) fun hΔ_base ↦ by
      obtain ⟨hT, _, htail⟩ := expectation_convergence_heterogeneous_of_x_tilde base
        (by linarith : 0 ≤ 2 * Δ) hε2 hΔ_base rfl rfl
      exact ⟨hT, htail⟩

/-- **Algorithm 2 (`main.tex:668-684`, Theorem 5.2)**: end-to-end high-probability convergence for
heterogeneous Clipped ASGD directly on an `InitialPoolSchedule` under independent uniform worker
sampling and bounded first-order heterogeneity. -/
theorem algorithm2_heterogeneous_high_prob_convergence
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (hn : 1 ≤ n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (mData : ℕ → MeasurableSpace Ω)
    (hmG : ∀ s, ℱ (s + 1) ≤ mData (s + 1)) (hmData : ∀ s, mData (s + 1) ≤ ℱ (s + 2))
    {f : E → ℝ} {grad_f : E → E} {grad_fi : Fin n → E → E}
    {L f_star θ σ ζ Δ ε δ : ℝ} {x₀ : E}
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hhet : IsBoundedHeterogeneity grad_f grad_fi ζ)
    (hcont_fi : ∀ i : Fin n, Continuous (grad_fi i))
    (hθ : 0 < θ) (hσ : 0 < σ) (hτ_C : 1 ≤ τ_C)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : f x₀ - f_star ≤ Δ)
    (sched : Ω → InitialPoolSchedule E n τ_C) (worker : ℕ → Ω → Fin n)
    (localRaw : ℕ → Fin n → Ω → E)
    (hx₀_eq : ∀ ω, (sched ω).x₀ = x₀)
    (hc_eq : ∀ ω, (sched ω).c = highProbClipRadius θ σ ζ L (2 * Δ) (ε / 2) δ τ_C)
    (hη_eq : ∀ ω, (sched ω).η =
      highProbStepSize L (highProbClipRadius θ σ ζ L (2 * Δ) (ε / 2) δ τ_C) (ε / 2) τ_C)
    (hclip_eq : ∀ s ω, (sched ω).g (s + 1) =
      clip (highProbClipRadius θ σ ζ L (2 * Δ) (ε / 2) δ τ_C)
        (localRaw (s + 1) (worker (s + 1) ω) ω))
    (hmeas_x : ∀ s, StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ (sched ω).x (s + 1)))
    (hsum₀_meas : StronglyMeasurable[ℱ 1] (fun ω ↦ ∑ i ∈ (sched ω).C₀, (sched ω).g₀ i))
    (hworker_meas : ∀ s, Measurable[ℱ (s + 2)] (worker (s + 1)))
    (hindep : ∀ s,
      Indep (MeasurableSpace.comap (worker (s + 1)) inferInstance) (mData (s + 1)) μ)
    (hunif : ∀ s (i : Fin n), μ.real {ω | worker (s + 1) ω = i} = 1 / (n : ℝ))
    (hlocal_meas : ∀ s i, StronglyMeasurable[mData (s + 1)] (localRaw (s + 1) i))
    (hlocal_int : ∀ s i, Integrable (localRaw (s + 1) i) μ)
    (hunbiased : ∀ s i,
      μ[localRaw (s + 1) i | ℱ (s + 1)] =ᵐ[μ] fun ω ↦ grad_fi i ((sched ω).x (s + 1)))
    (hsw : ∀ s i, IsCondSubWeibull (ℱ (s + 1))
      (fun ω ↦ ‖localRaw (s + 1) i ω - grad_fi i ((sched ω).x (s + 1))‖) μ θ σ) :
    let L_eff := highProbEffectiveLog θ σ ζ L (2 * Δ) (ε / 2) δ τ_C
    let T := if L * Δ ≤ ε ^ 2 / 100 then 1
      else highProbHorizon θ σ ζ L (2 * Δ) (ε / 2) δ τ_C + 1
    0 < T ∧
      1 - δ ≤ μ.real {ω |
        (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖grad_f ((sched ω).x t)‖) ≤ ε} ∧
      (T : ℝ) ≤ 3 + (32 * highProbComplexityConst) *
        (((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * L * Δ) / ε ^ 4 +
          ((σ * L_eff ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * L * Δ) / ε ^ 2 +
          ((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * Real.log (2 / δ)) / ε ^ 2 +
          Real.log (2 / δ)) := by
  have hΔ_nn : 0 ≤ Δ := (sub_nonneg.mpr (hsmooth.f_star_le x₀)).trans hΔ
  have hε2 : ε / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hmain := high_prob_convergence_clipped_asgd_of_x_tilde (Ω := Ω) (E := E) (n := n)
    (τ_C := τ_C) hθ hσ hhet.zeta_nonneg hsmooth.L_pos (by linarith : 0 ≤ 2 * Δ) hτ_C hε2 hδ
  dsimp only at hmain
  rcases hmain with ⟨hcε, _, _, hη_pos, _, _, _, _, _⟩
  let c := highProbClipRadius θ σ ζ L (2 * Δ) (ε / 2) δ τ_C
  let η := highProbStepSize L c (ε / 2) τ_C
  have hc_pos : 0 < c := hε2.1.trans_le hcε
  let base := ClippedASGDBase.ofUniformInitialPoolSchedule hn μ ℱ mData hmG hmData
    f grad_f grad_fi L f_star θ σ ζ η c x₀ sched worker localRaw hx₀_eq hη_eq hc_eq hclip_eq
    hsmooth hhet hcont_fi hη_pos hc_pos hτ_C hmeas_x hsum₀_meas hworker_meas hindep hunif
    hlocal_meas hlocal_int hunbiased hsw
  exact initialPool_high_prob_shifted_core μ hsmooth hθ hσ hhet.zeta_nonneg hτ_C hε hδ hΔ
    sched hx₀_eq hc_eq hη_eq fun hΔ_base ↦ by
      obtain ⟨hT, hprob, _⟩ := high_prob_convergence_heterogeneous_of_x_tilde base
        hε2 hδ hΔ_base rfl rfl
      exact ⟨hT, hprob⟩

/-! ### Section 3: Product-Space Independence and Unbiased Sub-Weibull Oracle Lemmas -/

private lemma indep_eval_straggler (t : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : StragglerSampleSpace ↦ ω t) inferInstance)
      (stragglerFiltration t) stragglerMeasure := by
  have hind : iIndepFun (fun s (ω : StragglerSampleSpace) ↦ ω s) stragglerMeasure := by
    rw [stragglerMeasure_def]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ stepMeasure) (fun _ ↦ measurable_id)
  have hdisj : Disjoint ({t} : Set ℕ) (Set.Iio t) := Set.disjoint_singleton_left.mpr (lt_irrefl t)
  simpa [stragglerFiltration_apply, Set.mem_Iio] using
    indep_iSup_of_disjoint (fun s ↦ (measurable_pi_apply s).comap_le) hind hdisj

private lemma stepMeasure_fst_snd_inter (E₁ : Set Bool) (E₂ : Set (Bool × Bool)) :
    stepMeasure {s : StepSample | s.1 ∈ E₁ ∧ s.2 ∈ E₂} =
      stepMeasure {s : StepSample | s.1 ∈ E₁} * stepMeasure {s : StepSample | s.2 ∈ E₂} := by
  classical
  let F₁ : Finset Bool := Finset.univ.filter (fun x ↦ x ∈ E₁)
  let F₂ : Finset (Bool × Bool) := Finset.univ.filter (fun y ↦ y ∈ E₂)
  have hS12 : {s : StepSample | s.1 ∈ E₁ ∧ s.2 ∈ E₂} =
      ((F₁ ×ˢ F₂ : Finset StepSample) : Set _) := by ext ⟨x, y⟩; simp [F₁, F₂]
  have hS1 : {s : StepSample | s.1 ∈ E₁} =
      ((F₁ ×ˢ (Finset.univ : Finset (Bool × Bool)) : Finset StepSample) : Set _) := by
    ext ⟨x, y⟩; simp [F₁]
  have hS2 : {s : StepSample | s.2 ∈ E₂} =
      (((Finset.univ : Finset Bool) ×ˢ F₂ : Finset StepSample) : Set _) := by
    ext ⟨x, y⟩; simp [F₂]
  rw [stepMeasure_def, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
    smul_apply, smul_eq_mul, hS12, hS1, hS2, Measure.count_apply_finset,
    Measure.count_apply_finset, Measure.count_apply_finset, Finset.card_product,
    Finset.card_product, Finset.card_product]
  have hcb : #(Finset.univ : Finset Bool) = 2 := by decide
  have hcp : #(Finset.univ : Finset (Bool × Bool)) = 4 := by decide
  rw [hcb, hcp]; push_cast
  have h8 : ((4 : ℝ≥0∞) * (1 / 8 : ℝ≥0∞)) * ((2 : ℝ≥0∞) * (1 / 8 : ℝ≥0∞)) = 1 / 8 := by
    calc ((4 : ℝ≥0∞) * (1 / 8 : ℝ≥0∞)) * ((2 : ℝ≥0∞) * (1 / 8 : ℝ≥0∞))
        = ((8 : ℝ≥0∞) * 8⁻¹) * (1 / 8 : ℝ≥0∞) := by rw [one_div]; ring
      _ = 1 / 8 := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  calc (1 / 8 : ℝ≥0∞) * ((#F₁ : ℝ≥0∞) * (#F₂ : ℝ≥0∞))
      = (#F₁ : ℝ≥0∞) * (#F₂ : ℝ≥0∞) * (1 / 8 : ℝ≥0∞) := by ring
    _ = (#F₁ : ℝ≥0∞) * (#F₂ : ℝ≥0∞) *
        (((4 : ℝ≥0∞) * (1 / 8 : ℝ≥0∞)) * ((2 : ℝ≥0∞) * (1 / 8 : ℝ≥0∞))) := by rw [h8]
    _ = (1 / 8 : ℝ≥0∞) * ((#F₁ : ℝ≥0∞) * 4) * ((1 / 8 : ℝ≥0∞) * (2 * (#F₂ : ℝ≥0∞))) := by ring

private lemma stragglerMeasure_fst_snd_inter (t : ℕ) (E₁ : Set Bool) (E₂ : Set (Bool × Bool)) :
    stragglerMeasure (((fun ω : StragglerSampleSpace ↦ (ω t).1) ⁻¹' E₁) ∩
        ((fun ω : StragglerSampleSpace ↦ (ω t).2) ⁻¹' E₂)) =
      stragglerMeasure ((fun ω : StragglerSampleSpace ↦ (ω t).1) ⁻¹' E₁) *
        stragglerMeasure ((fun ω : StragglerSampleSpace ↦ (ω t).2) ⁻¹' E₂) := by
  have hmap : stragglerMeasure.map (fun ω : StragglerSampleSpace ↦ ω t) = stepMeasure := by
    rw [stragglerMeasure_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ stepMeasure) t
  have hS12 : MeasurableSet {s : StepSample | s.1 ∈ E₁ ∧ s.2 ∈ E₂} := MeasurableSet.of_discrete
  have hS1 : MeasurableSet {s : StepSample | s.1 ∈ E₁} := MeasurableSet.of_discrete
  have hS2 : MeasurableSet {s : StepSample | s.2 ∈ E₂} := MeasurableSet.of_discrete
  have heval : Measurable (fun ω : StragglerSampleSpace ↦ ω t) := measurable_pi_apply t
  have h1 := Measure.map_apply (μ := stragglerMeasure) heval hS12
  have h2 := Measure.map_apply (μ := stragglerMeasure) heval hS1
  have h3 := Measure.map_apply (μ := stragglerMeasure) heval hS2
  rw [hmap] at h1 h2 h3
  change stragglerMeasure ((fun ω : StragglerSampleSpace ↦ ω t) ⁻¹'
      {s : StepSample | s.1 ∈ E₁ ∧ s.2 ∈ E₂}) =
    stragglerMeasure ((fun ω : StragglerSampleSpace ↦ ω t) ⁻¹' {s : StepSample | s.1 ∈ E₁}) *
      stragglerMeasure ((fun ω : StragglerSampleSpace ↦ ω t) ⁻¹' {s : StepSample | s.2 ∈ E₂})
  rw [← h1, ← h2, ← h3]; exact stepMeasure_fst_snd_inter E₁ E₂

/-- On `StragglerSampleSpace`, `stragglerWorker t` is independent of
`stragglerFiltration t ⊔ comap (ω ↦ (ω t).2)`. -/
theorem indep_stragglerWorker_filtration_sup_snd (t : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : StragglerSampleSpace ↦ stragglerWorker t ω) inferInstance)
      (stragglerFiltration t ⊔
        MeasurableSpace.comap (fun ω : StragglerSampleSpace ↦ (ω t).2) inferInstance)
      stragglerMeasure := by
  have hind := (Indep_iff _ _ _).1 (indep_eval_straggler t)
  have hm_w : MeasurableSpace.comap (fun ω ↦ stragglerWorker t ω) inferInstance ≤
      MeasurableSpace.comap (fun ω : StragglerSampleSpace ↦ (ω t).1) inferInstance := by
    rintro s ⟨T, _, rfl⟩
    refine ⟨{b | (if b then (1 : Fin 2) else 0) ∈ T}, MeasurableSet.of_discrete, ?_⟩
    ext ω; simp [stragglerWorker_def]
  refine indep_of_indep_of_le_left ?_ hm_w
  have hm₁_le : MeasurableSpace.comap (fun ω : StragglerSampleSpace ↦ (ω t).1) inferInstance ≤
      MeasurableSpace.pi := (measurable_fst.comp (measurable_pi_apply t)).comap_le
  have hm₂₃_le : stragglerFiltration t ⊔
      MeasurableSpace.comap (fun ω : StragglerSampleSpace ↦ (ω t).2) inferInstance ≤
      MeasurableSpace.pi :=
    sup_le (stragglerFiltration.le t) (measurable_snd.comp (measurable_pi_apply t)).comap_le
  let m₁ := MeasurableSpace.comap (fun ω : StragglerSampleSpace ↦ (ω t).1) inferInstance
  let m₂ := stragglerFiltration t
  let m₃ := MeasurableSpace.comap (fun ω : StragglerSampleSpace ↦ (ω t).2) inferInstance
  let mT := MeasurableSpace.comap (fun ω : StragglerSampleSpace ↦ ω t) inferInstance
  let p₁ : Set (Set StragglerSampleSpace) := {s | MeasurableSet[m₁] s}
  let p₂ : Set (Set StragglerSampleSpace) :=
    {U | ∃ A B, MeasurableSet[m₂] A ∧ MeasurableSet[m₃] B ∧ U = A ∩ B}
  have hp₁ : IsPiSystem p₁ := fun _ hs _ ht' _ ↦ @MeasurableSet.inter _ m₁ _ _ hs ht'
  have hp₂ : IsPiSystem p₂ := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, by ext ω; simp; tauto⟩
  refine IndepSets.indep hm₁_le hm₂₃_le hp₁ hp₂
    (@MeasurableSpace.generateFrom_measurableSet _ m₁).symm ?_ ?_
  · refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro A hA
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨A, Set.univ, hA, MeasurableSet.univ, by simp⟩
    · intro B hB
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, B, MeasurableSet.univ, hB, by simp⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      exact @MeasurableSet.inter _ (m₂ ⊔ m₃) _ _
        ((le_sup_left (a := m₂) (b := m₃)) _ hA) ((le_sup_right (a := m₂) (b := m₃)) _ hB)
  · rw [IndepSets_iff]
    rintro C₁ _ ⟨E₁, _, rfl⟩ ⟨A, B, hA, ⟨E₂, _, rfl⟩, rfl⟩
    have hC₁_mT : MeasurableSet[mT] ((fun ω : StragglerSampleSpace ↦ (ω t).1) ⁻¹' E₁) :=
      ⟨{s | s.1 ∈ E₁}, MeasurableSet.of_discrete, rfl⟩
    have hB_mT : MeasurableSet[mT] ((fun ω : StragglerSampleSpace ↦ (ω t).2) ⁻¹' E₂) :=
      ⟨{s | s.2 ∈ E₂}, MeasurableSet.of_discrete, rfl⟩
    have h1 : stragglerMeasure (((fun ω ↦ (ω t).1) ⁻¹' E₁) ∩
        (A ∩ ((fun ω ↦ (ω t).2) ⁻¹' E₂))) =
        stragglerMeasure (((fun ω ↦ (ω t).1) ⁻¹' E₁) ∩ ((fun ω ↦ (ω t).2) ⁻¹' E₂)) *
          stragglerMeasure A := by
      rw [show (((fun ω ↦ (ω t).1) ⁻¹' E₁) ∩ (A ∩ ((fun ω ↦ (ω t).2) ⁻¹' E₂))) =
          (((fun ω ↦ (ω t).1) ⁻¹' E₁) ∩ ((fun ω ↦ (ω t).2) ⁻¹' E₂)) ∩ A by
        ext ω; simp; tauto]
      exact hind _ _ (hC₁_mT.inter hB_mT) hA
    have h2 : stragglerMeasure (A ∩ ((fun ω ↦ (ω t).2) ⁻¹' E₂)) =
        stragglerMeasure ((fun ω ↦ (ω t).2) ⁻¹' E₂) * stragglerMeasure A := by
      rw [Set.inter_comm]; exact hind _ _ hB_mT hA
    rw [h1, h2, stragglerMeasure_fst_snd_inter t E₁ E₂]; ring

/-- Under `stragglerMeasure`, `stragglerWorker t` is uniformly distributed on `Fin 2`. -/
theorem measureReal_stragglerWorker_eq (t : ℕ) (i : Fin 2) :
    stragglerMeasure.real {ω : StragglerSampleSpace | stragglerWorker t ω = i} = 1 / (2 : ℝ) := by
  have hmap : stragglerMeasure.map (fun ω : StragglerSampleSpace ↦ ω t) = stepMeasure := by
    rw [stragglerMeasure_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ stepMeasure) t
  have hpre : stragglerMeasure {ω : StragglerSampleSpace | stragglerWorker t ω = i} =
      stepMeasure {s : StepSample | (if s.1 then (1 : Fin 2) else 0) = i} := by
    rw [← hmap, Measure.map_apply (measurable_pi_apply t) MeasurableSet.of_discrete]
    simp_rw [stragglerWorker_def]; rfl
  rw [Measure.real, hpre, stepMeasure_def, smul_apply, smul_eq_mul]
  fin_cases i <;> dsimp
  · have heq : {s : StepSample | (if s.1 then (1 : Fin 2) else 0) = 0} =
        ((Finset.univ.filter (fun s : StepSample ↦ s.1 = false) : Finset StepSample) : Set _) := by
      ext s; simp
    have hcard : #(Finset.univ.filter (fun s : StepSample ↦ s.1 = false)) = 4 := by decide
    rw [heq, Measure.count_apply_finset, hcard]; norm_num
  · have heq : {s : StepSample | (if s.1 then (1 : Fin 2) else 0) = 1} =
        ((Finset.univ.filter (fun s : StepSample ↦ s.1 = true) : Finset StepSample) : Set _) := by
      ext s; simp
    have hcard : #(Finset.univ.filter (fun s : StepSample ↦ s.1 = true)) = 4 := by decide
    rw [heq, Measure.count_apply_finset, hcard]; norm_num

private lemma integral_stragglerNoiseVec (θ σ : ℝ) :
    ∫ s : StepSample, stragglerNoiseVec θ σ s ∂stepMeasure = 0 := by
  rw [integral_stepMeasure, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, stragglerNoiseVec_def]
  ext j; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, ↓reduceIte,
    Bool.false_eq_true]; ring

private lemma integral_orlicz_noiseVec {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) :
    ∫ s : StepSample,
      Real.exp ((|‖stragglerNoiseVec θ σ s‖| / σ) ^ (1 / θ)) ∂stepMeasure = 2 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hnn : ∀ b : Bool, 0 ≤ stragglerNoiseMag θ σ b := fun b ↦ by
    cases b <;> rw [stragglerNoiseMag_def]
    · simp
    · simpa using mul_nonneg hσ.le (Real.rpow_nonneg hlog3.le θ)
  have hnorm : ∀ s : StepSample, ‖stragglerNoiseVec θ σ s‖ = stragglerNoiseMag θ σ s.2.2 :=
    fun s ↦ by
      rw [stragglerNoiseVec_def, norm_smul, norm_stragglerE0, mul_one, Real.norm_eq_abs]
      cases s.2.1 <;> simp [abs_of_nonneg (hnn s.2.2)]
  have htrue : Real.exp ((|stragglerNoiseMag θ σ true| / σ) ^ (1 / θ)) = 3 := by
    rw [abs_of_nonneg (hnn true), stragglerNoiseMag_def]; simp only [↓reduceIte]
    rw [mul_div_cancel_left₀ _ hσ.ne', ← Real.rpow_mul hlog3.le,
      mul_one_div_cancel hθ.ne', Real.rpow_one, Real.exp_log (by norm_num)]
  have hfalse : Real.exp ((|stragglerNoiseMag θ σ false| / σ) ^ (1 / θ)) = 1 := by
    rw [stragglerNoiseMag_def]
    simp only [Bool.false_eq_true, ↓reduceIte, abs_zero, zero_div, one_div]
    rw [Real.zero_rpow (inv_pos.mpr hθ).ne', Real.exp_zero]
  simp_rw [hnorm]; rw [integral_stepMeasure, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, htrue, hfalse, smul_eq_mul]; norm_num

private lemma integrable_stepSample_eval {F : Type*} [NormedAddCommGroup F]
    (ψ : StepSample → F) (t : ℕ) :
    Integrable (fun ω : StragglerSampleSpace ↦ ψ (ω t)) stragglerMeasure :=
  Integrable.of_bound
    (((continuous_of_discreteTopology (f := ψ)).stronglyMeasurable).comp_measurable
      (measurable_pi_apply t)).aestronglyMeasurable
    (∑ s : StepSample, ‖ψ s‖)
    (ae_of_all _ fun ω ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (ω t)))

/-- Strong measurability of `stragglerNoiseVec` with respect to `comap (ω ↦ (ω t).2)`. -/
theorem stronglyMeasurable_stragglerNoiseVec_snd (θ σ : ℝ) (t : ℕ) :
    StronglyMeasurable[
        MeasurableSpace.comap (fun ω : StragglerSampleSpace ↦ (ω t).2) inferInstance]
      (fun ω : StragglerSampleSpace ↦ stragglerNoiseVec θ σ (ω t)) := by
  let ψ : Bool × Bool → EuclideanVec 2 := fun p ↦
    (if p.1 then stragglerNoiseMag θ σ p.2 else -stragglerNoiseMag θ σ p.2) • stragglerE0
  have heq : (fun ω : StragglerSampleSpace ↦ stragglerNoiseVec θ σ (ω t)) =
      fun ω ↦ ψ (ω t).2 := funext fun ω ↦ by rw [stragglerNoiseVec_def]
  rw [heq]
  exact ((continuous_of_discreteTopology (f := ψ)).stronglyMeasurable).comp_measurable
    (Measurable.of_comap_le le_rfl)

/-- Continuity of `stragglerGradFi ζ i`. -/
theorem continuous_stragglerGradFi (ζ : ℝ) (i : Fin 2) : Continuous (stragglerGradFi ζ i) := by
  fin_cases i <;> dsimp
  · rw [show stragglerGradFi ζ 0 = fun x ↦ x + ζ • stragglerE1 from
      funext (stragglerGradFi_zero_worker ζ)]
    exact continuous_id.add continuous_const
  · rw [show stragglerGradFi ζ 1 = fun x ↦ x - ζ • stragglerE1 from
      funext (stragglerGradFi_one_worker ζ)]
    exact continuous_id.sub continuous_const

/-- Conditional unbiasedness and conditional sub-Weibull tail bound for `stragglerGradFi` +
`stragglerNoiseVec` wrt `stragglerFiltration t`. -/
theorem oracle_unbiased_and_subWeibull_straggler {θ σ ζ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ)
    (t : ℕ) (i : Fin 2) {X : StragglerSampleSpace → EuclideanVec 2}
    (hX_meas : StronglyMeasurable[stragglerFiltration t] X)
    (hX_int : Integrable X stragglerMeasure) :
    let localRaw := fun ω : StragglerSampleSpace ↦
      stragglerGradFi ζ i (X ω) + stragglerNoiseVec θ σ (ω t)
    Integrable localRaw stragglerMeasure ∧
      stragglerMeasure[localRaw | stragglerFiltration t] =ᵐ[stragglerMeasure]
        (fun ω ↦ stragglerGradFi ζ i (X ω)) ∧
      IsCondSubWeibull (stragglerFiltration t)
        (fun ω ↦ ‖localRaw ω - stragglerGradFi ζ i (X ω)‖) stragglerMeasure θ σ := by
  intro localRaw
  have hX_meas' := (continuous_stragglerGradFi ζ i).comp_stronglyMeasurable hX_meas
  have hX_int' : Integrable (fun ω ↦ stragglerGradFi ζ i (X ω)) stragglerMeasure := by
    fin_cases i <;> dsimp
    · rw [show (fun ω ↦ stragglerGradFi ζ 0 (X ω)) = fun ω ↦ X ω + ζ • stragglerE1 from
        funext fun ω ↦ stragglerGradFi_zero_worker ζ (X ω)]
      exact hX_int.add (integrable_const _)
    · rw [show (fun ω ↦ stragglerGradFi ζ 1 (X ω)) = fun ω ↦ X ω - ζ • stragglerE1 from
        funext fun ω ↦ stragglerGradFi_one_worker ζ (X ω)]
      exact hX_int.sub (integrable_const _)
  have hN_int := integrable_stepSample_eval (stragglerNoiseVec θ σ) t
  refine ⟨hX_int'.add hN_int, ?_, ?_⟩
  · have hsplit : localRaw = (fun ω ↦ stragglerGradFi ζ i (X ω)) +
        fun ω ↦ stragglerNoiseVec θ σ (ω t) := rfl
    rw [hsplit]
    have hadd := condExp_add hX_int' hN_int (stragglerFiltration t)
    have hx_ce := condExp_of_stronglyMeasurable (stragglerFiltration.le t) hX_meas' hX_int'
    have hn_ce := (condExp_comp_eval_stragglerFiltration (stragglerNoiseVec θ σ) t).2
    rw [integral_stragglerNoiseVec] at hn_ce
    filter_upwards [hadd, hn_ce] with ω ha hn
    rw [ha, Pi.add_apply, hx_ce, hn, add_zero]
  · let ψ : StepSample → ℝ := fun s ↦ Real.exp ((|‖stragglerNoiseVec θ σ s‖| / σ) ^ (1 / θ))
    have heq : (fun ω ↦ Real.exp ((|‖localRaw ω - stragglerGradFi ζ i (X ω)‖| / σ) ^ (1 / θ))) =
        fun ω ↦ ψ (ω t) := funext fun ω ↦ by simp [ψ, localRaw]
    rw [isCondSubWeibull_iff]
    refine ⟨hθ, hσ, by rw [heq]; exact integrable_stepSample_eval ψ t, ?_⟩
    rw [heq]
    have hce := (condExp_comp_eval_stragglerFiltration ψ t).2
    rw [show ∫ s, ψ s ∂stepMeasure = 2 from integral_orlicz_noiseVec hθ hσ] at hce
    exact hce.le

end Papers.arxiv_2606_13287

end
