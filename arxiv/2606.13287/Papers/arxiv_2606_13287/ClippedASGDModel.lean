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

public import Papers.arxiv_2606_13287.ClippingAndVirtualIterates
public import Papers.arxiv_2606_13287.SubWeibullAndFreedman

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Stochastic Process Model, Clipping Bias Bounds, and Virtual-Iterate Descent

This module formalizes the filtered probability space model of Clipped Asynchronous Stochastic
Gradient Descent (Clipped ASGD), the conditional bias and second-moment bounds under heavy-tailed
sub-Weibull gradient noise, and the conditional expectation virtual-iterate descent lemma from
Samuel Erickson and Mikael Johansson, *Clipping Makes Distributed and Federated Asynchronous SGD
Robust to Stragglers* (`arXiv:2606.13287v1`).

## Main declarations

* `Papers.arxiv_2606_13287.ClippedASGDBase` and `Papers.arxiv_2606_13287.ClippedASGDRun`:
  stochastic run of Clipped ASGD on a filtered probability space $(\Omega, \mathcal{F}_t, \mu)$
  in a real Hilbert space $E$ with $n$ workers and concurrency bound $\tau_C$, bundling
  $L$-smoothness, bounded first-order heterogeneity, virtual-iterate perturbation bounds, unbiased
  stochastic gradients, and conditional sub-Weibull noise (`ClippedASGDRun` additionally enforces
  $\tilde{x}_0 = x_0$).
* `Papers.arxiv_2606_13287.ClippedASGDRun.IsHomogeneous` and
  `Papers.arxiv_2606_13287.ClippedASGDRun.ofAsyncSchedule`: homogeneous specialization and
  sample-path `AsyncSchedule` constructor.
* `Papers.arxiv_2606_13287.ClippedASGDBase.condExp_norm_rawGrad_sub_grad_sq_le`,
  `Papers.arxiv_2606_13287.ClippedASGDBase.smallGrad_mul_condExp_clipIndicator_le_exp`,
  `Papers.arxiv_2606_13287.ClippedASGDBase.smallGrad_mul_condExp_clipIndicator_le_markov`,
  `Papers.arxiv_2606_13287.ClippedASGDBase.smallGrad_mul_norm_condExp_g_sub_grad_sq_le`,
  `Papers.arxiv_2606_13287.ClippedASGDBase.smallGrad_mul_norm_condExp_g_sub_clip_grad_sq_le`,
  `Papers.arxiv_2606_13287.ClippedASGDBase.condExp_norm_g_sq_le`, and
  `Papers.arxiv_2606_13287.ClippedASGDBase.norm_condExp_g_sub_clip_grad_sq_le_unconditional`:
  conditional second-moment, clipping probability, and clipping bias bounds.
* `Papers.arxiv_2606_13287.ClippedASGDBase.condExp_virtual_descent_le`: main one-step conditional
  expectation descent inequality for the virtual iterate sequence.
* `Papers.arxiv_2606_13287.isSmoothObjective_half_norm_sq`: $1$-smoothness of the canonical
  quadratic objective $f(x) = \frac{1}{2}\|x\|^2$ on any real Hilbert space.

## Source correspondence

* Problem setup (Eq. (1), `main.tex:356-386`), Assumption 3.1 (`main.tex:368-372`), Assumption 3.2
  (`main.tex:448-455`), Algorithm 1 (`main.tex:496-562`), Algorithm 2 (`main.tex:668-684`),
  Assumption 5.1 (`main.tex:697-700`), and Appendix B filtration setup (`main.tex:1032-1042`):
  `ClippedASGDBase`, `ClippedASGDRun`, `ClippedASGDRun.IsHomogeneous`,
  `ClippedASGDRun.ofAsyncSchedule`.
* Lemma B.2 (`main.tex:1073-1172`): `condExp_norm_rawGrad_sub_grad_sq_le`,
  `smallGrad_mul_condExp_clipIndicator_le_exp`, `smallGrad_mul_condExp_clipIndicator_le_markov`,
  `smallGrad_mul_norm_condExp_g_sub_grad_sq_le`,
  `smallGrad_mul_norm_condExp_g_sub_clip_grad_sq_le`, `condExp_norm_g_sq_le`,
  `norm_condExp_g_sub_clip_grad_sq_le_unconditional`.
* Lemma B.3 (`main.tex:1179-1214`): `condExp_virtual_descent_le`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Real
open scoped InnerProductSpace RealInnerProductSpace Gradient ENNReal NNReal Nat Topology

namespace Papers.arxiv_2606_13287

/-! ### Section 1: Stochastic Process Model for Clipped ASGD -/

/-- Base stochastic process model for Clipped Asynchronous SGD on a filtered probability space
$(\Omega, \mathcal{F}_t, \mu)$ in a real Hilbert space $E$ with $n$ workers and concurrency
bound $\tau_C$, without requiring $\tilde{x}_0 = x_0$ (allowing shifted initial-pool sequences). -/
structure ClippedASGDBase (Ω E : Type*) [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (n τ_C : ℕ) where
  /-- Underlying probability measure $\mu$ on $\Omega$. -/
  μ : Measure Ω
  /-- Probability-measure instance for $\mu$. -/
  [isProb : IsProbabilityMeasure μ]
  /-- Discrete-time filtration $\{\mathcal{F}_t\}_{t \in \mathbb{N}}$ on $\Omega$. -/
  ℱ : Filtration ℕ mΩ
  /-- Global objective function $f \colon E \to \mathbb{R}$. -/
  f : E → ℝ
  /-- Global gradient $\nabla f \colon E \to E$. -/
  gradF : E → E
  /-- Worker-local gradients $\nabla f_i \colon E \to E$ for $i \in \{0, \dots, n - 1\}$. -/
  gradFi : Fin n → E → E
  /-- Smoothness constant $L > 0$ of $f$. -/
  L : ℝ
  /-- Finite lower bound $f^\star \le f(x)$ of $f$. -/
  fStar : ℝ
  /-- Sub-Weibull tail parameter $\theta > 0$ of the local gradient noise. -/
  θ : ℝ
  /-- Sub-Weibull scale parameter $\sigma > 0$ of the local gradient noise. -/
  σ : ℝ
  /-- First-order worker heterogeneity bound $\zeta \ge 0$. -/
  ζ : ℝ
  /-- Constant step size $\eta > 0$. -/
  η : ℝ
  /-- Gradient clipping radius $c > 0$. -/
  c : ℝ
  /-- Actual server iterate sequence $\{x_t\}_{t \in \mathbb{N}}$. -/
  x : ℕ → Ω → E
  /-- Perturbed-iterate virtual sequence $\{\tilde{x}_t\}_{t \in \mathbb{N}}$. -/
  xTilde : ℕ → Ω → E
  /-- Worker index $i_t(\omega) \in \mathrm{Fin}\,n$ queried at step $t$. -/
  worker : ℕ → Ω → Fin n
  /-- Unclipped stochastic gradient $\nabla F_{i_t}(x_t, \xi_t^{i_t})$ at step $t$. -/
  rawGrad : ℕ → Ω → E
  /-- Clipped stochastic gradient $g_t = \mathrm{clip}_c(\mathrm{rawGrad}_t)$ at step $t$. -/
  g : ℕ → Ω → E
  /-- Smoothness and lower-boundedness of $f$. -/
  smooth : IsSmoothObjective f gradF L fStar
  /-- Bounded first-order gradient heterogeneity across workers. -/
  het : IsBoundedHeterogeneity gradF gradFi ζ
  /-- Positivity of step size $\eta > 0$. -/
  η_pos : 0 < η
  /-- Positivity of clipping radius $c > 0$. -/
  c_pos : 0 < c
  /-- Positive concurrency $\tau_C \ge 1$. -/
  τ_C_pos : 1 ≤ τ_C
  /-- Adaptedness of $x_t$ to $\mathcal{F}_t$. -/
  stronglyMeasurable_x : ∀ t, StronglyMeasurable[ℱ t] (x t)
  /-- Adaptedness of $\tilde{x}_t$ to $\mathcal{F}_t$. -/
  stronglyMeasurable_x_tilde : ∀ t, StronglyMeasurable[ℱ t] (xTilde t)
  /-- Adaptedness of $\mathrm{rawGrad}_t$ to $\mathcal{F}_{t+1}$. -/
  stronglyMeasurable_rawGrad : ∀ t, StronglyMeasurable[ℱ (t + 1)] (rawGrad t)
  /-- Measurability of the local stochastic gradient noise norm. -/
  measurable_noiseNorm : ∀ t, Measurable (fun ω ↦ ‖rawGrad t ω - gradFi (worker t ω) (x t ω)‖)
  /-- Integrability of the unclipped stochastic gradient $\mathrm{rawGrad}_t$. -/
  integrable_rawGrad : ∀ t, Integrable (rawGrad t) μ
  /-- Integrability of $\nabla f(x_t)$. -/
  integrable_grad_x : ∀ t, Integrable (fun ω ↦ gradF (x t ω)) μ
  /-- Integrability of $\|\nabla f(x_t)\|^2$. -/
  integrable_norm_grad_x_sq : ∀ t, Integrable (fun ω ↦ ‖gradF (x t ω)‖ ^ 2) μ
  /-- Integrability of $f(\tilde{x}_t)$. -/
  integrable_f_x_tilde : ∀ t, Integrable (fun ω ↦ f (xTilde t ω)) μ
  /-- Pointwise identity $g_t = \mathrm{clip}_c(\mathrm{rawGrad}_t)$. -/
  g_eq_clip : ∀ t ω, g t ω = clip c (rawGrad t ω)
  /-- Virtual-sequence one-step recursion $\tilde{x}_{t+1} = \tilde{x}_t - \eta g_t$. -/
  x_tilde_succ : ∀ t ω, xTilde (t + 1) ω = xTilde t ω - η • g t ω
  /-- Delay-independent virtual-iterate bound $\|\tilde{x}_t - x_t\| \le \eta c \tau_C$. -/
  norm_x_tilde_sub_x_le : ∀ t ω, ‖xTilde t ω - x t ω‖ ≤ η * c * (τ_C : ℝ)
  /-- Conditional unbiasedness
  $\mathbb{E}[\mathrm{rawGrad}_t \mid \mathcal{F}_t] = \nabla f(x_t)$. -/
  condExp_rawGrad : ∀ t, μ[rawGrad t | ℱ t] =ᵐ[μ] fun ω ↦ gradF (x t ω)
  /-- Conditional sub-Weibull tail bound on the local gradient noise norm. -/
  condSubWeibull_noise :
    ∀ t, IsCondSubWeibull (ℱ t)
      (fun ω ↦ ‖rawGrad t ω - gradFi (worker t ω) (x t ω)‖) μ θ σ

attribute [scoped instance] ClippedASGDBase.isProb

attribute [nolint defsWithUnderscore]
  ClippedASGDBase.μ ClippedASGDBase.ℱ ClippedASGDBase.f ClippedASGDBase.gradF
  ClippedASGDBase.gradFi ClippedASGDBase.L ClippedASGDBase.fStar ClippedASGDBase.θ
  ClippedASGDBase.σ ClippedASGDBase.ζ ClippedASGDBase.η ClippedASGDBase.c
  ClippedASGDBase.x ClippedASGDBase.xTilde ClippedASGDBase.worker ClippedASGDBase.rawGrad
  ClippedASGDBase.g

/-- A stochastic run of Clipped Asynchronous SGD on a filtered probability space
$(\Omega, \mathcal{F}_t, \mu)$ in a real Hilbert space $E$ with $n$ workers and concurrency
bound $\tau_C$, satisfying $\tilde{x}_0 = x_0$. -/
structure ClippedASGDRun (Ω E : Type*) [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (n τ_C : ℕ) extends
    ClippedASGDBase Ω E n τ_C where
  /-- Virtual-sequence initialization $\tilde{x}_0 = x_0$. -/
  x_tilde_zero : ∀ ω, xTilde 0 ω = x 0 ω

namespace ClippedASGDBase

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {n τ_C : ℕ} (run : ClippedASGDBase Ω E n τ_C)

/-- Homogeneous setting predicate for a `ClippedASGDBase`: $\zeta = 0$ and every worker shares
the global gradient $\nabla f_i = \nabla f$. -/
@[nolint defsWithUnderscore]
def IsHomogeneous : Prop := run.ζ = 0 ∧ ∀ i : Fin n, run.gradFi i = run.gradF

theorem isHomogeneous_def :
    run.IsHomogeneous = (run.ζ = 0 ∧ ∀ i : Fin n, run.gradFi i = run.gradF) := by rfl
theorem isHomogeneous_iff :
    run.IsHomogeneous ↔ run.ζ = 0 ∧ ∀ i : Fin n, run.gradFi i = run.gradF := by rfl

theorem L_pos : 0 < run.L := run.smooth.L_pos
theorem L_nonneg : 0 ≤ run.L := run.smooth.L_nonneg
theorem η_nonneg : 0 ≤ run.η := run.η_pos.le
theorem c_nonneg : 0 ≤ run.c := run.c_pos.le
theorem ζ_nonneg : 0 ≤ run.ζ := run.het.zeta_nonneg
theorem θ_pos : 0 < run.θ := (run.condSubWeibull_noise 0).theta_pos
theorem σ_pos : 0 < run.σ := (run.condSubWeibull_noise 0).sigma_pos
theorem τ_C_cast_pos (run : ClippedASGDBase Ω E n τ_C) : (0 : ℝ) < (τ_C : ℝ) :=
  Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (ClippedASGDBase.τ_C_pos run))
theorem one_le_τ_C_cast (run : ClippedASGDBase Ω E n τ_C) : (1 : ℝ) ≤ (τ_C : ℝ) :=
  Nat.one_le_cast.mpr (ClippedASGDBase.τ_C_pos run)
theorem norm_g_le (t : ℕ) (ω : Ω) : ‖run.g t ω‖ ≤ run.c := by
  rw [run.g_eq_clip t ω]; exact norm_clip_le run.c_nonneg (run.rawGrad t ω)
theorem norm_g_sq_le (t : ℕ) (ω : Ω) : ‖run.g t ω‖ ^ 2 ≤ run.c ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (run.norm_g_le t ω) 2
theorem norm_g_le_norm_rawGrad (t : ℕ) (ω : Ω) : ‖run.g t ω‖ ≤ ‖run.rawGrad t ω‖ := by
  rw [run.g_eq_clip t ω]; exact norm_clip_le_norm run.c_nonneg (run.rawGrad t ω)
theorem stronglyMeasurable_g (t : ℕ) : StronglyMeasurable[run.ℱ (t + 1)] (run.g t) := by
  rw [show run.g t = (clip run.c : E → E) ∘ run.rawGrad t from funext (run.g_eq_clip t)]
  exact (continuous_clip run.c_nonneg).comp_stronglyMeasurable (run.stronglyMeasurable_rawGrad t)
theorem memLp_g (t : ℕ) : MemLp (run.g t) 2 run.μ :=
  MemLp.of_bound ((run.stronglyMeasurable_g t).mono (run.ℱ.le (t + 1))).aestronglyMeasurable
    run.c (ae_of_all _ (run.norm_g_le t))
theorem integrable_g (t : ℕ) : Integrable (run.g t) run.μ := (run.memLp_g t).integrable one_le_two
theorem integrable_norm_g_sq (t : ℕ) : Integrable (fun ω ↦ ‖run.g t ω‖ ^ 2) run.μ :=
  (run.memLp_g t).integrable_norm_pow (by norm_num)
theorem stronglyMeasurable_grad_x (t : ℕ) :
    StronglyMeasurable[run.ℱ t] (fun ω ↦ run.gradF (run.x t ω)) :=
  run.smooth.continuous_grad.comp_stronglyMeasurable (run.stronglyMeasurable_x t)
theorem stronglyMeasurable_grad_x_tilde (t : ℕ) :
    StronglyMeasurable[run.ℱ t] (fun ω ↦ run.gradF (run.xTilde t ω)) :=
  run.smooth.continuous_grad.comp_stronglyMeasurable (run.stronglyMeasurable_x_tilde t)
theorem stronglyMeasurable_f_x_tilde (t : ℕ) :
    StronglyMeasurable[run.ℱ t] (fun ω ↦ run.f (run.xTilde t ω)) :=
  run.smooth.continuous.comp_stronglyMeasurable (run.stronglyMeasurable_x_tilde t)

theorem integrable_grad_x_tilde (t : ℕ) :
    Integrable (fun ω ↦ run.gradF (run.xTilde t ω)) run.μ := by
  have hdiff_meas :
      StronglyMeasurable (fun ω ↦ run.gradF (run.xTilde t ω) - run.gradF (run.x t ω)) :=
    ((run.stronglyMeasurable_grad_x_tilde t).sub (run.stronglyMeasurable_grad_x t)).mono
      (run.ℱ.le t)
  have hdiff_int := Integrable.of_bound (μ := run.μ) hdiff_meas.aestronglyMeasurable
    (run.L * (run.η * run.c * (τ_C : ℝ)))
    (ae_of_all _ fun ω ↦ (run.smooth.norm_grad_sub_le (run.xTilde t ω) (run.x t ω)).trans
      (mul_le_mul_of_nonneg_left (run.norm_x_tilde_sub_x_le t ω) run.L_nonneg))
  rw [show (fun ω ↦ run.gradF (run.xTilde t ω)) =
    fun ω ↦ (run.gradF (run.xTilde t ω) - run.gradF (run.x t ω)) + run.gradF (run.x t ω) from
      funext fun _ ↦ (sub_add_cancel _ _).symm]
  exact hdiff_int.add (run.integrable_grad_x t)

theorem isSubWeibull_noise (t : ℕ) :
    IsSubWeibull
      (fun ω ↦ ‖run.rawGrad t ω - run.gradFi (run.worker t ω) (run.x t ω)‖) run.μ run.θ run.σ :=
  (run.condSubWeibull_noise t).isSubWeibull (run.ℱ.le t)

theorem integrable_norm_noise_sq (t : ℕ) :
    Integrable
      (fun ω ↦ ‖run.rawGrad t ω - run.gradFi (run.worker t ω) (run.x t ω)‖ ^ 2) run.μ :=
  (run.isSubWeibull_noise t).integrable_sq

/-- Pointwise quadratic decomposition of the global gradient error into local stochastic noise and
worker heterogeneity:
$\|\nabla F_{i_t}(x_t, \xi_t^{i_t}) - \nabla f(x_t)\|^2 \leq
2\|\nabla F_{i_t}(x_t, \xi_t^{i_t}) - \nabla f_{i_t}(x_t)\|^2 + 2\zeta^2$. -/
theorem norm_rawGrad_sub_grad_sq_le (t : ℕ) (ω : Ω) :
    ‖run.rawGrad t ω - run.gradF (run.x t ω)‖ ^ 2 ≤
      2 * ‖run.rawGrad t ω - run.gradFi (run.worker t ω) (run.x t ω)‖ ^ 2 + 2 * run.ζ ^ 2 := by
  have hsplit : run.rawGrad t ω - run.gradF (run.x t ω) =
      (run.rawGrad t ω - run.gradFi (run.worker t ω) (run.x t ω)) +
        (run.gradFi (run.worker t ω) (run.x t ω) - run.gradF (run.x t ω)) := by abel
  rw [hsplit]
  linarith [norm_add_sq_le_two_mul_norm_sq_add
      (run.rawGrad t ω - run.gradFi (run.worker t ω) (run.x t ω))
      (run.gradFi (run.worker t ω) (run.x t ω) - run.gradF (run.x t ω)),
    run.het.norm_grad_fi_sub_sq_le (run.worker t ω) (run.x t ω)]

theorem integrable_norm_rawGrad_sub_grad_sq (t : ℕ) :
    Integrable (fun ω ↦ ‖run.rawGrad t ω - run.gradF (run.x t ω)‖ ^ 2) run.μ := by
  have hmeas : StronglyMeasurable (fun ω ↦ ‖run.rawGrad t ω - run.gradF (run.x t ω)‖ ^ 2) :=
    (((run.stronglyMeasurable_rawGrad t).mono (run.ℱ.le (t + 1))).sub
      ((run.stronglyMeasurable_grad_x t).mono (run.ℱ.le t))).norm.pow 2
  refine (((run.integrable_norm_noise_sq t).const_mul 2).add
    (integrable_const (2 * run.ζ ^ 2))).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact run.norm_rawGrad_sub_grad_sq_le t ω

/-! ### Section 2: Bias and Moment Bounds for Clipped Sub-Weibull Gradients -/

/-- The small-gradient event $\{\omega \in \Omega : \|\nabla f(x_t(\omega))\| \leq c / 2\}$. -/
@[nolint defsWithUnderscore]
def smallGradSet (t : ℕ) : Set Ω := {ω | ‖run.gradF (run.x t ω)‖ ≤ run.c / 2}

/-- The large-gradient event $\{\omega \in \Omega : c / 2 < \|\nabla f(x_t(\omega))\|\}$. -/
@[nolint defsWithUnderscore]
def largeGradSet (t : ℕ) : Set Ω := {ω | run.c / 2 < ‖run.gradF (run.x t ω)‖}

/-- The clipping event indicator
$\chi_t(\omega) = \mathbf{1}\{\|\text{rawGrad}_t(\omega)\| \geq c\}$. -/
@[nolint defsWithUnderscore]
def clipIndicator (t : ℕ) (ω : Ω) : ℝ :=
  ({ω' | run.c ≤ ‖run.rawGrad t ω'‖} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω

theorem smallGradSet_def (t : ℕ) :
    run.smallGradSet t = {ω | ‖run.gradF (run.x t ω)‖ ≤ run.c / 2} := by rfl
theorem largeGradSet_def (t : ℕ) :
    run.largeGradSet t = {ω | run.c / 2 < ‖run.gradF (run.x t ω)‖} := by rfl
theorem clipIndicator_def (t : ℕ) (ω : Ω) : run.clipIndicator t ω =
    ({ω' | run.c ≤ ‖run.rawGrad t ω'‖} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω := by rfl
@[simp, grind =]
theorem mem_smallGradSet_iff {t : ℕ} {ω : Ω} :
    ω ∈ run.smallGradSet t ↔ ‖run.gradF (run.x t ω)‖ ≤ run.c / 2 := by rfl
@[simp, grind =]
theorem mem_largeGradSet_iff {t : ℕ} {ω : Ω} :
    ω ∈ run.largeGradSet t ↔ run.c / 2 < ‖run.gradF (run.x t ω)‖ := by rfl
theorem compl_smallGradSet (t : ℕ) : (run.smallGradSet t)ᶜ = run.largeGradSet t := by
  ext ω; simp [smallGradSet, largeGradSet, not_le]
theorem disjoint_smallGradSet_largeGradSet (t : ℕ) :
    Disjoint (run.smallGradSet t) (run.largeGradSet t) := by
  rw [← compl_smallGradSet]; exact disjoint_compl_right
theorem smallGradIndicator_add_largeGradIndicator (t : ℕ) (ω : Ω) :
    (run.smallGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω +
      (run.largeGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω = 1 := by
  by_cases hω : ω ∈ run.smallGradSet t
  · have hnot : ω ∉ run.largeGradSet t := by rw [← compl_smallGradSet]; exact not_not.mpr hω
    simp [indicator_of_mem hω, indicator_of_notMem hnot]
  · have hmem : ω ∈ run.largeGradSet t := by rw [← compl_smallGradSet]; exact hω
    simp [indicator_of_notMem hω, indicator_of_mem hmem]
theorem measurableSet_smallGradSet (t : ℕ) : MeasurableSet[run.ℱ t] (run.smallGradSet t) :=
  measurableSet_Iic.preimage (run.stronglyMeasurable_grad_x t).norm.measurable
theorem measurableSet_largeGradSet (t : ℕ) : MeasurableSet[run.ℱ t] (run.largeGradSet t) :=
  measurableSet_Ioi.preimage (run.stronglyMeasurable_grad_x t).norm.measurable
theorem stronglyMeasurable_smallGradIndicator (t : ℕ) :
    StronglyMeasurable[run.ℱ t] ((run.smallGradSet t).indicator (fun _ ↦ (1 : ℝ))) :=
  stronglyMeasurable_const.indicator (run.measurableSet_smallGradSet t)
theorem stronglyMeasurable_largeGradIndicator (t : ℕ) :
    StronglyMeasurable[run.ℱ t] ((run.largeGradSet t).indicator (fun _ ↦ (1 : ℝ))) :=
  stronglyMeasurable_const.indicator (run.measurableSet_largeGradSet t)
theorem clipIndicator_nonneg (t : ℕ) (ω : Ω) : 0 ≤ run.clipIndicator t ω :=
  indicator_nonneg (fun _ _ ↦ zero_le_one) ω
theorem clipIndicator_le_one (t : ℕ) (ω : Ω) : run.clipIndicator t ω ≤ 1 := by
  unfold clipIndicator; by_cases hω : ω ∈ {ω' | run.c ≤ ‖run.rawGrad t ω'‖} <;> simp [hω]
theorem clipIndicator_sq (t : ℕ) (ω : Ω) : (run.clipIndicator t ω) ^ 2 = run.clipIndicator t ω := by
  unfold clipIndicator; by_cases hω : ω ∈ {ω' | run.c ≤ ‖run.rawGrad t ω'‖} <;> simp [hω]
theorem smallGradIndicator_nonneg (t : ℕ) (ω : Ω) :
    0 ≤ (run.smallGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω :=
  indicator_nonneg (fun _ _ ↦ zero_le_one) ω
theorem smallGradIndicator_le_one (t : ℕ) (ω : Ω) :
    (run.smallGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω ≤ 1 := by
  by_cases hω : ω ∈ run.smallGradSet t <;> simp [hω]
theorem smallGradIndicator_sq (t : ℕ) (ω : Ω) :
    ((run.smallGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2 =
      (run.smallGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω := by
  by_cases hω : ω ∈ run.smallGradSet t <;> simp [hω]
theorem largeGradIndicator_nonneg (t : ℕ) (ω : Ω) :
    0 ≤ (run.largeGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω :=
  indicator_nonneg (fun _ _ ↦ zero_le_one) ω
theorem stronglyMeasurable_clipIndicator (t : ℕ) :
    StronglyMeasurable[run.ℱ (t + 1)] (run.clipIndicator t) :=
  stronglyMeasurable_const.indicator
    (measurableSet_Ici.preimage (run.stronglyMeasurable_rawGrad t).norm.measurable)
theorem integrable_clipIndicator (t : ℕ) : Integrable (run.clipIndicator t) run.μ :=
  Integrable.of_bound
    ((run.stronglyMeasurable_clipIndicator t).mono (run.ℱ.le (t + 1))).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (run.clipIndicator_nonneg t ω)]; exact run.clipIndicator_le_one t ω)
theorem integrable_smallGradIndicator_mul_clipIndicator (t : ℕ) :
    Integrable
      (fun ω ↦ (run.smallGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω * run.clipIndicator t ω)
      run.μ :=
  Integrable.of_bound
    ((((run.stronglyMeasurable_smallGradIndicator t).mono (run.ℱ.le t)).mul
      ((run.stronglyMeasurable_clipIndicator t).mono (run.ℱ.le (t + 1))))).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg
        (mul_nonneg (run.smallGradIndicator_nonneg t ω) (run.clipIndicator_nonneg t ω))]
      exact (mul_le_of_le_one_left (run.clipIndicator_nonneg t ω)
        (run.smallGradIndicator_le_one t ω)).trans (run.clipIndicator_le_one t ω))
theorem clip_grad_eq_of_mem_smallGradSet {t : ℕ} {ω : Ω} (hω : ω ∈ run.smallGradSet t) :
    clip run.c (run.gradF (run.x t ω)) = run.gradF (run.x t ω) :=
  clip_of_norm_le (by have : ‖run.gradF (run.x t ω)‖ ≤ run.c / 2 := hω; linarith [run.c_pos])
theorem clipScale_grad_eq_one_of_mem_smallGradSet {t : ℕ} {ω : Ω} (hω : ω ∈ run.smallGradSet t) :
    clipScale run.c (run.gradF (run.x t ω)) = 1 :=
  clipScale_of_norm_le (by have : ‖run.gradF (run.x t ω)‖ ≤ run.c / 2 := hω; linarith [run.c_pos])

/-- **Conditional second-moment bound on the global stochastic gradient error**:
$$\mathbb{E}_t\bigl[\|\nabla F_{i_t}(x_t, \xi_t^{i_t}) - \nabla f(x_t)\|^2\bigr] \leq
4\sigma^2 \Gamma(2\theta + 1) + 2\zeta^2 \quad \text{a.e.}$$ -/
theorem condExp_norm_rawGrad_sub_grad_sq_le (t : ℕ) :
    run.μ[(fun ω ↦ ‖run.rawGrad t ω - run.gradF (run.x t ω)‖ ^ 2) | run.ℱ t] ≤ᵐ[run.μ]
      fun _ ↦ 4 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 2 * run.ζ ^ 2 := by
  let N_sq : Ω → ℝ := fun ω ↦ ‖run.rawGrad t ω - run.gradFi (run.worker t ω) (run.x t ω)‖ ^ 2
  have hN_int : Integrable N_sq run.μ := run.integrable_norm_noise_sq t
  have hmono := condExp_mono (m := run.ℱ t) (run.integrable_norm_rawGrad_sub_grad_sq t)
    ((hN_int.const_mul 2).add (integrable_const (2 * run.ζ ^ 2)))
    (ae_of_all _ (run.norm_rawGrad_sub_grad_sq_le t))
  have hadd := condExp_add (hN_int.const_mul 2) (integrable_const (2 * run.ζ ^ 2)) (run.ℱ t)
  have hsmul : run.μ[(fun ω ↦ 2 * N_sq ω) | run.ℱ t] =ᵐ[run.μ] (2 : ℝ) • run.μ[N_sq | run.ℱ t] :=
    condExp_smul (2 : ℝ) N_sq (run.ℱ t)
  have hconst : run.μ[(fun _ : Ω ↦ 2 * run.ζ ^ 2) | run.ℱ t] = fun _ ↦ 2 * run.ζ ^ 2 :=
    condExp_const (run.ℱ.le t) (2 * run.ζ ^ 2)
  have hsw := (run.condSubWeibull_noise t).condExp_sq_le (run.ℱ.le t) (run.measurable_noiseNorm t)
  filter_upwards [hmono, hadd, hsmul, hsw] with ω hm ha hs hnoise
  rw [ha, Pi.add_apply, hconst] at hm
  simp only [Pi.smul_apply, smul_eq_mul] at hs
  dsimp only [N_sq] at hm hs hnoise; linarith

/-- **Sub-Weibull tail bound on the conditional clipping probability on the small-gradient set**:
when $2\zeta < c$,
$$\mathbf{1}\{\|\nabla f(x_t)\| \leq c/2\}\,\mathbb{P}_t(\chi_t = 1) \leq
2 \exp\bigl(-((c - 2\zeta)/(4\sigma))^{1/\theta}\bigr) \quad \text{a.e.}$$ -/
theorem smallGrad_mul_condExp_clipIndicator_le_exp (hcζ : 2 * run.ζ < run.c) (t : ℕ) :
    (fun ω ↦ (run.smallGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω *
        run.μ[run.clipIndicator t | run.ℱ t] ω) ≤ᵐ[run.μ]
      fun _ ↦ 2 * Real.exp (-((run.c - 2 * run.ζ) / (4 * run.σ)) ^ (1 / run.θ)) := by
  let I_t : Ω → ℝ := (run.smallGradSet t).indicator (fun _ ↦ (1 : ℝ))
  let X_t : Ω → ℝ := fun ω ↦ ‖run.rawGrad t ω - run.gradFi (run.worker t ω) (run.x t ω)‖
  let thresh : ℝ := (run.c - 2 * run.ζ) / 4
  have hthresh_pos : 0 < thresh := by dsimp [thresh]; linarith
  let tailInd : Ω → ℝ := ({ω | thresh ≤ |X_t ω|} : Set Ω).indicator (fun _ ↦ (1 : ℝ))
  have hpt (ω : Ω) : I_t ω * run.clipIndicator t ω ≤ tailInd ω := by
    by_cases hsmall : ω ∈ run.smallGradSet t
    · by_cases hclip : ω ∈ {ω' | run.c ≤ ‖run.rawGrad t ω'‖}
      · have hmem : ω ∈ {ω' | thresh ≤ |X_t ω'|} := by
          dsimp only [mem_ofPred_eq, X_t, thresh]; rw [abs_of_nonneg (norm_nonneg _)]
          have h1 : run.c ≤ ‖run.rawGrad t ω‖ := hclip
          have h2 : ‖run.gradF (run.x t ω)‖ ≤ run.c / 2 := hsmall
          have h3 := run.het.norm_grad_fi_sub_le (run.worker t ω) (run.x t ω)
          let a := run.rawGrad t ω - run.gradFi (run.worker t ω) (run.x t ω)
          let b := run.gradFi (run.worker t ω) (run.x t ω) - run.gradF (run.x t ω)
          let d := run.gradF (run.x t ω)
          have hdecomp : ‖run.rawGrad t ω‖ = ‖a + b + d‖ := by congr 1; dsimp [a, b, d]; abel
          linarith [hdecomp, norm_add_le (a + b) d, norm_add_le a b]
        simp [I_t, clipIndicator, tailInd, indicator_of_mem hsmall,
          indicator_of_mem hclip, indicator_of_mem hmem]
      · simp only [I_t, clipIndicator, indicator_of_notMem hclip, mul_zero]
        exact indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    · simp only [I_t, indicator_of_notMem hsmall, zero_mul]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hprod_int := run.integrable_smallGradIndicator_mul_clipIndicator t
  have htail_int : Integrable tailInd run.μ :=
    (integrable_const (1 : ℝ)).indicator
      (measurableSet_Ici.preimage (continuous_abs.measurable.comp (run.measurable_noiseNorm t)))
  have hpull : run.μ[I_t * run.clipIndicator t | run.ℱ t] =ᵐ[run.μ]
      I_t * run.μ[run.clipIndicator t | run.ℱ t] :=
    condExp_mul_of_stronglyMeasurable_left
      (run.stronglyMeasurable_smallGradIndicator t) hprod_int (run.integrable_clipIndicator t)
  have hmono : run.μ[I_t * run.clipIndicator t | run.ℱ t] ≤ᵐ[run.μ] run.μ[tailInd | run.ℱ t] :=
    condExp_mono hprod_int htail_int (ae_of_all _ hpt)
  have htail_bound := (run.condSubWeibull_noise t).condExp_indicator_ge_le
    (run.ℱ.le t) (run.measurable_noiseNorm t) hthresh_pos.le
  filter_upwards [hpull, hmono, htail_bound] with ω hp hm htb
  rw [show thresh / run.σ = (run.c - 2 * run.ζ) / (4 * run.σ) by dsimp [thresh]; rw [div_div]]
    at htb
  simpa only [Pi.mul_apply, hp] using hm.trans htb

/-- **Markov bound on the conditional clipping probability on the small-gradient set**:
$$\mathbf{1}\{\|\nabla f(x_t)\| \leq c/2\}\,\mathbb{P}_t(\chi_t = 1) \leq
\frac{16\Gamma(2\theta + 1)\sigma^2 + 8\zeta^2}{c^2} \quad \text{a.e.}$$ -/
theorem smallGrad_mul_condExp_clipIndicator_le_markov (t : ℕ) :
    (fun ω ↦ (run.smallGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω *
        run.μ[run.clipIndicator t | run.ℱ t] ω) ≤ᵐ[run.μ]
      fun _ ↦ (16 * Real.Gamma (2 * run.θ + 1) * run.σ ^ 2 + 8 * run.ζ ^ 2) / run.c ^ 2 := by
  let I_t : Ω → ℝ := (run.smallGradSet t).indicator (fun _ ↦ (1 : ℝ))
  let E_sq : Ω → ℝ := fun ω ↦ ‖run.rawGrad t ω - run.gradF (run.x t ω)‖ ^ 2
  have hc_pos : 0 < run.c := run.c_pos
  have hpt (ω : Ω) : I_t ω * run.clipIndicator t ω ≤ (4 / run.c ^ 2) * E_sq ω := by
    by_cases hsmall : ω ∈ run.smallGradSet t
    · by_cases hclip : ω ∈ {ω' | run.c ≤ ‖run.rawGrad t ω'‖}
      · have h1 : run.c ≤ ‖run.rawGrad t ω‖ := hclip
        have h2 : ‖run.gradF (run.x t ω)‖ ≤ run.c / 2 := hsmall
        have htri : ‖run.rawGrad t ω‖ ≤
            ‖run.rawGrad t ω - run.gradF (run.x t ω)‖ + ‖run.gradF (run.x t ω)‖ := by
          simpa only [sub_add_cancel] using
            norm_add_le (run.rawGrad t ω - run.gradF (run.x t ω)) (run.gradF (run.x t ω))
        have hmul := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) 2 : (run.c / 2) ^ 2 ≤ E_sq ω)
          (by positivity : 0 ≤ 4 / run.c ^ 2)
        rw [show (4 / run.c ^ 2) * (run.c / 2) ^ 2 = 1 by
          have : run.c ≠ 0 := hc_pos.ne'; field_simp; ring] at hmul
        simpa [I_t, clipIndicator, indicator_of_mem hsmall, indicator_of_mem hclip] using hmul
      · simp only [I_t, clipIndicator, indicator_of_notMem hclip, mul_zero]
        exact mul_nonneg (by positivity) (sq_nonneg _)
    · simp only [I_t, indicator_of_notMem hsmall, zero_mul]
      exact mul_nonneg (by positivity) (sq_nonneg _)
  have hprod_int := run.integrable_smallGradIndicator_mul_clipIndicator t
  have hE_int : Integrable E_sq run.μ := run.integrable_norm_rawGrad_sub_grad_sq t
  have hpull : run.μ[I_t * run.clipIndicator t | run.ℱ t] =ᵐ[run.μ]
      I_t * run.μ[run.clipIndicator t | run.ℱ t] :=
    condExp_mul_of_stronglyMeasurable_left
      (run.stronglyMeasurable_smallGradIndicator t) hprod_int (run.integrable_clipIndicator t)
  have hmono : run.μ[I_t * run.clipIndicator t | run.ℱ t] ≤ᵐ[run.μ]
      run.μ[(fun ω ↦ (4 / run.c ^ 2) * E_sq ω) | run.ℱ t] :=
    condExp_mono hprod_int (hE_int.const_mul (4 / run.c ^ 2)) (ae_of_all _ hpt)
  have hsmul : run.μ[(fun ω ↦ (4 / run.c ^ 2) * E_sq ω) | run.ℱ t] =ᵐ[run.μ]
      (4 / run.c ^ 2) • run.μ[E_sq | run.ℱ t] := condExp_smul (4 / run.c ^ 2) E_sq (run.ℱ t)
  filter_upwards [hpull, hmono, hsmul, run.condExp_norm_rawGrad_sub_grad_sq_le t] with ω hp hm hs he
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hp hs
  have h1 : I_t ω * run.μ[run.clipIndicator t | run.ℱ t] ω ≤
      (4 / run.c ^ 2) * run.μ[E_sq | run.ℱ t] ω := by rw [← hp, ← hs]; exact hm
  exact (h1.trans (mul_le_mul_of_nonneg_left he (by positivity))).trans_eq (by ring)

/-- Pointwise bound on the clipping residual on the small-gradient set:
$$\mathbf{1}\{\|\nabla f(x_t)\| \leq c/2\}\,\|g_t - \nabla F_{i_t}(x_t, \xi_t^{i_t})\| \leq
\|\nabla F_{i_t}(x_t, \xi_t^{i_t}) - \nabla f(x_t)\| \cdot
\bigl(\mathbf{1}\{\|\nabla f(x_t)\| \leq c/2\}\,\chi_t\bigr).$$ -/
theorem smallGrad_mul_norm_g_sub_rawGrad_le (t : ℕ) (ω : Ω) :
    (run.smallGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω * ‖run.g t ω - run.rawGrad t ω‖ ≤
      ‖run.rawGrad t ω - run.gradF (run.x t ω)‖ *
        ((run.smallGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω * run.clipIndicator t ω) := by
  by_cases hsmall : ω ∈ run.smallGradSet t
  · by_cases hclip : ω ∈ {ω' | run.c ≤ ‖run.rawGrad t ω'‖}
    · simp only [indicator_of_mem hsmall, clipIndicator, indicator_of_mem hclip, one_mul, mul_one]
      rw [run.g_eq_clip t ω, norm_sub_rev]
      refine norm_sub_clip_le_of_norm_le run.c_nonneg (run.rawGrad t ω) ?_
      have : ‖run.gradF (run.x t ω)‖ ≤ run.c / 2 := hsmall; linarith [run.c_pos]
    · have hlt : ‖run.rawGrad t ω‖ ≤ run.c := by
        have : ¬ (run.c ≤ ‖run.rawGrad t ω‖) := hclip; linarith
      rw [run.g_eq_clip t ω, clip_of_norm_le hlt, sub_self, norm_zero, mul_zero]
      exact mul_nonneg (norm_nonneg _)
        (mul_nonneg (run.smallGradIndicator_nonneg t ω) (run.clipIndicator_nonneg t ω))
  · simp [indicator_of_notMem hsmall]

/-- **Clipping bias bound on the small-gradient set (unclipped true gradient form)**:
when $2\zeta < c$,
$$\mathbf{1}\{\|\nabla f(x_t)\| \leq c/2\}\,\|\mathbb{E}_t[g_t] - \nabla f(x_t)\|^2 \leq
\bigl(8\sigma^2 \Gamma(2\theta + 1) + 4\zeta^2\bigr)
\exp\bigl(-((c - 2\zeta)/(4\sigma))^{1/\theta}\bigr) \quad \text{a.e.}$$ -/
theorem smallGrad_mul_norm_condExp_g_sub_grad_sq_le (hcζ : 2 * run.ζ < run.c) (t : ℕ) :
    (fun ω ↦ (run.smallGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω *
        ‖run.μ[run.g t | run.ℱ t] ω - run.gradF (run.x t ω)‖ ^ 2) ≤ᵐ[run.μ]
      fun _ ↦ (8 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) *
        Real.exp (-((run.c - 2 * run.ζ) / (4 * run.σ)) ^ (1 / run.θ)) := by
  let I_t : Ω → ℝ := (run.smallGradSet t).indicator (fun _ ↦ (1 : ℝ))
  let E_t : Ω → ℝ := fun ω ↦ ‖run.rawGrad t ω - run.gradF (run.x t ω)‖
  let J_t : Ω → ℝ := fun ω ↦ I_t ω * run.clipIndicator t ω
  let V : ℝ := 4 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 2 * run.ζ ^ 2
  let P : ℝ := 2 * Real.exp (-((run.c - 2 * run.ζ) / (4 * run.σ)) ^ (1 / run.θ))
  have hθ_pos := run.θ_pos; have hσ_pos := run.σ_pos
  have hgam_pos : 0 < Real.Gamma (2 * run.θ + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hV_pos : 0 < V := by
    have : 0 < 4 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) := by positivity
    have : 0 ≤ 2 * run.ζ ^ 2 := by positivity
    dsimp [V]; linarith
  have hP_pos : 0 < P := by dsimp [P]; positivity
  let r : ℝ := Real.sqrt (P / V)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hP_pos hV_pos)
  have hr_sq : r ^ 2 = P / V := Real.sq_sqrt (div_nonneg hP_pos.le hV_pos.le)
  have hpt (ω : Ω) :
      I_t ω * ‖run.g t ω - run.rawGrad t ω‖ ≤ (r / 2) * (E_t ω) ^ 2 + (1 / (2 * r)) * J_t ω := by
    have h1 := run.smallGrad_mul_norm_g_sub_rawGrad_le t ω
    have hamgm : E_t ω * J_t ω ≤ (r / 2) * (E_t ω) ^ 2 + (1 / (2 * r)) * (J_t ω) ^ 2 := by
      have hdiv := div_nonneg (sq_nonneg (r * E_t ω - J_t ω)) (by positivity : (0 : ℝ) ≤ 2 * r)
      have hid : (r / 2) * (E_t ω) ^ 2 + (1 / (2 * r)) * (J_t ω) ^ 2 - E_t ω * J_t ω =
          (r * E_t ω - J_t ω) ^ 2 / (2 * r) := by have : r ≠ 0 := hr_pos.ne'; field_simp; ring
      linarith
    have hJ_sq : (J_t ω) ^ 2 = J_t ω := by
      dsimp [J_t]; rw [mul_pow, run.smallGradIndicator_sq t ω, run.clipIndicator_sq t ω]
    rw [hJ_sq] at hamgm; exact h1.trans hamgm
  have hdiff_int : Integrable (fun ω ↦ ‖run.g t ω - run.rawGrad t ω‖) run.μ :=
    ((run.integrable_g t).sub (run.integrable_rawGrad t)).norm
  have hI_diff_int : Integrable (fun ω ↦ I_t ω * ‖run.g t ω - run.rawGrad t ω‖) run.μ := by
    refine hdiff_int.mono'
      (((run.stronglyMeasurable_smallGradIndicator t).mono (run.ℱ.le t)).mul
        (((run.stronglyMeasurable_g t).sub (run.stronglyMeasurable_rawGrad t)).mono
          (run.ℱ.le (t + 1))).norm).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (run.smallGradIndicator_nonneg t ω) (norm_nonneg _))]
    exact mul_le_of_le_one_left (norm_nonneg _) (run.smallGradIndicator_le_one t ω)
  have hJ_int : Integrable J_t run.μ := run.integrable_smallGradIndicator_mul_clipIndicator t
  have hE2_int : Integrable (fun ω ↦ (E_t ω) ^ 2) run.μ :=
    run.integrable_norm_rawGrad_sub_grad_sq t
  have hrhs_int : Integrable (fun ω ↦ (r / 2) * (E_t ω) ^ 2 + (1 / (2 * r)) * J_t ω) run.μ :=
    (hE2_int.const_mul (r / 2)).add (hJ_int.const_mul (1 / (2 * r)))
  have hpull_diff :
      run.μ[(fun ω ↦ I_t ω * ‖run.g t ω - run.rawGrad t ω‖) | run.ℱ t] =ᵐ[run.μ]
        fun ω ↦ I_t ω * run.μ[(fun ω' ↦ ‖run.g t ω' - run.rawGrad t ω'‖) | run.ℱ t] ω :=
    condExp_mul_of_stronglyMeasurable_left
      (run.stronglyMeasurable_smallGradIndicator t) hI_diff_int hdiff_int
  have hpull_J : run.μ[J_t | run.ℱ t] =ᵐ[run.μ]
      fun ω ↦ I_t ω * run.μ[run.clipIndicator t | run.ℱ t] ω :=
    condExp_mul_of_stronglyMeasurable_left
      (run.stronglyMeasurable_smallGradIndicator t) hJ_int (run.integrable_clipIndicator t)
  have hmono := condExp_mono (m := run.ℱ t) hI_diff_int hrhs_int (ae_of_all _ hpt)
  have hadd := condExp_add (hE2_int.const_mul (r / 2)) (hJ_int.const_mul (1 / (2 * r))) (run.ℱ t)
  have hsmul1 : run.μ[(fun ω ↦ (r / 2) * (E_t ω) ^ 2) | run.ℱ t] =ᵐ[run.μ]
      (r / 2) • run.μ[(fun ω ↦ (E_t ω) ^ 2) | run.ℱ t] :=
    condExp_smul (r / 2) (fun ω ↦ (E_t ω) ^ 2) (run.ℱ t)
  have hsmul2 : run.μ[(fun ω ↦ (1 / (2 * r)) * J_t ω) | run.ℱ t] =ᵐ[run.μ]
      (1 / (2 * r)) • run.μ[J_t | run.ℱ t] := condExp_smul (1 / (2 * r)) J_t (run.ℱ t)
  filter_upwards [hpull_diff, hpull_J, hmono, hadd, hsmul1, hsmul2,
    condExp_sub (run.integrable_g t) (run.integrable_rawGrad t) (run.ℱ t),
    norm_condExp_le (m := run.ℱ t) (μ := run.μ) (run.g t - run.rawGrad t),
    run.condExp_rawGrad t, run.condExp_norm_rawGrad_sub_grad_sq_le t,
    run.smallGrad_mul_condExp_clipIndicator_le_exp hcζ t] with
      ω hpd hpj hm ha hs1 hs2 hsb hn hrw he hp
  have hnorm_le : I_t ω * ‖run.μ[run.g t | run.ℱ t] ω - run.gradF (run.x t ω)‖ ≤
      I_t ω * run.μ[(fun ω' ↦ ‖run.g t ω' - run.rawGrad t ω'‖) | run.ℱ t] ω := by
    rw [← hrw, ← Pi.sub_apply, ← hsb]
    exact mul_le_mul_of_nonneg_left hn (run.smallGradIndicator_nonneg t ω)
  have hrhs_eq :
      run.μ[(fun ω' ↦ (r / 2) * (E_t ω') ^ 2 + (1 / (2 * r)) * J_t ω') | run.ℱ t] ω =
        (r / 2) * run.μ[(fun ω' ↦ (E_t ω') ^ 2) | run.ℱ t] ω +
          (1 / (2 * r)) * (I_t ω * run.μ[run.clipIndicator t | run.ℱ t] ω) := by
    change run.μ[(fun ω' ↦ (r / 2) * (E_t ω') ^ 2) +
      (fun ω' ↦ (1 / (2 * r)) * J_t ω') | run.ℱ t] ω = _
    rw [ha, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hpj]
  have htotal_1 : I_t ω * ‖run.μ[run.g t | run.ℱ t] ω - run.gradF (run.x t ω)‖ ≤
      (r / 2) * V + (1 / (2 * r)) * P := by
    have hm' : I_t ω * run.μ[(fun ω' ↦ ‖run.g t ω' - run.rawGrad t ω'‖) | run.ℱ t] ω ≤
        (r / 2) * run.μ[(fun ω' ↦ (E_t ω') ^ 2) | run.ℱ t] ω +
          (1 / (2 * r)) * (I_t ω * run.μ[run.clipIndicator t | run.ℱ t] ω) := by
      rw [← hpd, ← hrhs_eq]; exact hm
    linarith [hnorm_le.trans hm', mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ r / 2),
      mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 1 / (2 * r))]
  have hsq_le := pow_le_pow_left₀
    (mul_nonneg (run.smallGradIndicator_nonneg t ω) (norm_nonneg _)) htotal_1 2
  have hlhs_sq : (I_t ω * ‖run.μ[run.g t | run.ℱ t] ω - run.gradF (run.x t ω)‖) ^ 2 =
      I_t ω * ‖run.μ[run.g t | run.ℱ t] ω - run.gradF (run.x t ω)‖ ^ 2 := by
    rw [mul_pow, run.smallGradIndicator_sq t ω]
  have hrhs_sq : ((r / 2) * V + (1 / (2 * r)) * P) ^ 2 =
      (8 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) *
        Real.exp (-((run.c - 2 * run.ζ) / (4 * run.σ)) ^ (1 / run.θ)) := by
    have hP_eq : P = r ^ 2 * V := by rw [hr_sq, div_mul_cancel₀ _ hV_pos.ne']
    have hsum_eq : (r / 2) * V + (1 / (2 * r)) * P = r * V := by
      rw [hP_eq]; have : r ≠ 0 := hr_pos.ne'; field_simp; ring
    rw [hsum_eq, show (r * V) ^ 2 = (r ^ 2 * V) * V by ring, ← hP_eq]; dsimp [P, V]; ring
  rwa [hlhs_sq, hrhs_sq] at hsq_le

/-- **Clipping bias bound on the small-gradient set (clipped true gradient form)**:
when $2\zeta < c$,
$$\mathbf{1}\{\|\nabla f(x_t)\| \leq c/2\}\,\|\mathbb{E}_t[g_t] - \mathrm{clip}_c(\nabla f(x_t))\|^2
\leq \bigl(8\sigma^2 \Gamma(2\theta + 1) + 4\zeta^2\bigr)
\exp\bigl(-((c - 2\zeta)/(4\sigma))^{1/\theta}\bigr) \quad \text{a.e.}$$ -/
theorem smallGrad_mul_norm_condExp_g_sub_clip_grad_sq_le (hcζ : 2 * run.ζ < run.c) (t : ℕ) :
    (fun ω ↦ (run.smallGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω *
        ‖run.μ[run.g t | run.ℱ t] ω - clip run.c (run.gradF (run.x t ω))‖ ^ 2) ≤ᵐ[run.μ]
      fun _ ↦ (8 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) *
        Real.exp (-((run.c - 2 * run.ζ) / (4 * run.σ)) ^ (1 / run.θ)) := by
  have heq :
      (fun ω ↦ (run.smallGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω *
          ‖run.μ[run.g t | run.ℱ t] ω - clip run.c (run.gradF (run.x t ω))‖ ^ 2) =
        fun ω ↦ (run.smallGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω *
          ‖run.μ[run.g t | run.ℱ t] ω - run.gradF (run.x t ω)‖ ^ 2 := by
    funext ω; by_cases hω : ω ∈ run.smallGradSet t
    · rw [run.clip_grad_eq_of_mem_smallGradSet hω]
    · simp [indicator_of_notMem hω]
  rw [heq]; exact run.smallGrad_mul_norm_condExp_g_sub_grad_sq_le hcζ t

/-- **Conditional second-moment bound on the clipped gradient $g_t$**:
$$\mathbb{E}_t\bigl[\|g_t\|^2\bigr] \leq
24\sigma^2 \Gamma(2\theta + 1) + 8\zeta^2 + 2\|\nabla f(x_t)\|^2 \quad \text{a.e.}$$ -/
theorem condExp_norm_g_sq_le (t : ℕ) :
    run.μ[(fun ω ↦ ‖run.g t ω‖ ^ 2) | run.ℱ t] ≤ᵐ[run.μ]
      fun ω ↦ 24 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 8 * run.ζ ^ 2 +
        2 * ‖run.gradF (run.x t ω)‖ ^ 2 := by
  let E_sq : Ω → ℝ := fun ω ↦ ‖run.rawGrad t ω - run.gradF (run.x t ω)‖ ^ 2
  let G_sq : Ω → ℝ := fun ω ↦ ‖run.gradF (run.x t ω)‖ ^ 2
  have hpt (ω : Ω) : ‖run.g t ω‖ ^ 2 ≤ 2 * E_sq ω + 2 * G_sq ω := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (run.norm_g_le_norm_rawGrad t ω) 2
    have hsplit : run.rawGrad t ω =
        (run.rawGrad t ω - run.gradF (run.x t ω)) + run.gradF (run.x t ω) := by abel
    refine h1.trans ?_; conv_lhs => rw [hsplit]
    exact norm_add_sq_le_two_mul_norm_sq_add _ _
  have hE_int : Integrable E_sq run.μ := run.integrable_norm_rawGrad_sub_grad_sq t
  have hG_int : Integrable G_sq run.μ := run.integrable_norm_grad_x_sq t
  have hdom_int : Integrable (fun ω ↦ 2 * E_sq ω + 2 * G_sq ω) run.μ :=
    (hE_int.const_mul 2).add (hG_int.const_mul 2)
  have hmono := condExp_mono (m := run.ℱ t) (run.integrable_norm_g_sq t) hdom_int (ae_of_all _ hpt)
  have hadd := condExp_add (hE_int.const_mul 2) (hG_int.const_mul 2) (run.ℱ t)
  have hsmul1 : run.μ[(fun ω ↦ 2 * E_sq ω) | run.ℱ t] =ᵐ[run.μ] (2 : ℝ) • run.μ[E_sq | run.ℱ t] :=
    condExp_smul (2 : ℝ) E_sq (run.ℱ t)
  have hG_cond : run.μ[(fun ω ↦ 2 * G_sq ω) | run.ℱ t] = fun ω ↦ 2 * G_sq ω :=
    condExp_of_stronglyMeasurable (run.ℱ.le t)
      (((run.stronglyMeasurable_grad_x t).norm.pow 2).const_mul 2) (hG_int.const_mul 2)
  have hgam_pos : 0 < Real.Gamma (2 * run.θ + 1) :=
    Real.Gamma_pos_of_pos (by have := run.θ_pos; positivity)
  have hσ2_gam_nn : 0 ≤ run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) := by positivity
  have hζ2_nn : 0 ≤ run.ζ ^ 2 := sq_nonneg _
  filter_upwards [hmono, hadd, hsmul1, run.condExp_norm_rawGrad_sub_grad_sq_le t] with
    ω hm ha hs1 he
  have ha' : run.μ[(fun ω' ↦ 2 * E_sq ω' + 2 * G_sq ω') | run.ℱ t] ω =
      2 * run.μ[E_sq | run.ℱ t] ω + 2 * G_sq ω := by
    change run.μ[(fun ω' ↦ 2 * E_sq ω') + (fun ω' ↦ 2 * G_sq ω') | run.ℱ t] ω = _
    rw [ha, Pi.add_apply, hs1, Pi.smul_apply, smul_eq_mul, hG_cond]
  rw [ha'] at hm; dsimp only [G_sq] at hm; linarith

/-- **Unconditional (large-gradient regime) conditional Jensen bias bound**:
using conditional Jensen's inequality and $1$-Lipschitz nonexpansiveness of $\mathrm{clip}_c$,
$$\|\mathbb{E}_t[g_t] - \mathrm{clip}_c(\nabla f(x_t))\|^2 \leq
4\sigma^2 \Gamma(2\theta + 1) + 2\zeta^2 \quad \text{a.e.}$$ -/
theorem norm_condExp_g_sub_clip_grad_sq_le_unconditional (t : ℕ) :
    (fun ω ↦ ‖run.μ[run.g t | run.ℱ t] ω - clip run.c (run.gradF (run.x t ω))‖ ^ 2) ≤ᵐ[run.μ]
      fun _ ↦ 4 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 2 * run.ζ ^ 2 := by
  let u : Ω → E := fun ω ↦ clip run.c (run.gradF (run.x t ω))
  have hu_meas : StronglyMeasurable[run.ℱ t] u :=
    (continuous_clip run.c_nonneg).comp_stronglyMeasurable (run.stronglyMeasurable_grad_x t)
  have hu_int : Integrable u run.μ :=
    Integrable.of_bound (hu_meas.mono (run.ℱ.le t)).aestronglyMeasurable run.c
      (ae_of_all _ fun ω ↦ norm_clip_le run.c_nonneg (run.gradF (run.x t ω)))
  have hu_cond : run.μ[u | run.ℱ t] = u :=
    condExp_of_stronglyMeasurable (run.ℱ.le t) hu_meas hu_int
  have hpt_le (ω : Ω) :
      ‖(run.g t - u) ω‖ ^ 2 ≤ ‖run.rawGrad t ω - run.gradF (run.x t ω)‖ ^ 2 := by
    simp only [Pi.sub_apply, u, run.g_eq_clip t ω]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_clip_sub_clip_le run.c_nonneg (run.rawGrad t ω) (run.gradF (run.x t ω))) 2
  have hdiff_sq_int : Integrable (fun ω ↦ ‖(run.g t - u) ω‖ ^ 2) run.μ := by
    have hmeas : StronglyMeasurable (fun ω ↦ ‖(run.g t - u) ω‖ ^ 2) :=
      ((((run.stronglyMeasurable_g t).mono (run.ℱ.le (t + 1))).sub
        (hu_meas.mono (run.ℱ.le t))).norm).pow 2
    refine (run.integrable_norm_rawGrad_sub_grad_sq t).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_le ω)
  have hjensen := Integrable.norm_condExp_rpow_le (m := run.ℱ t) (f := run.g t - u)
    one_le_two (by simpa only [Real.rpow_two] using hdiff_sq_int)
  simp only [Real.rpow_two] at hjensen
  filter_upwards [condExp_sub (run.integrable_g t) hu_int (run.ℱ t), hjensen,
    condExp_mono (m := run.ℱ t) hdiff_sq_int
      (run.integrable_norm_rawGrad_sub_grad_sq t) (ae_of_all _ hpt_le),
    run.condExp_norm_rawGrad_sub_grad_sq_le t] with ω hsb hj hm he
  have hdiff_eq : run.μ[run.g t | run.ℱ t] ω - clip run.c (run.gradF (run.x t ω)) =
      run.μ[run.g t - u | run.ℱ t] ω := by rw [hsb, Pi.sub_apply, hu_cond]
  rw [hdiff_eq]; exact (hj.trans hm).trans he

/-! ### Section 3: Main Conditional Expectation Virtual-Iterate Descent Lemma -/

/-- Integrability of the inner product $\langle \nabla f(\tilde{x}_t), g_t \rangle$. -/
theorem integrable_inner_grad_x_tilde_g (t : ℕ) :
    Integrable (fun ω ↦ ⟪run.gradF (run.xTilde t ω), run.g t ω⟫_ℝ) run.μ := by
  have hmeas : StronglyMeasurable (fun ω ↦ ⟪run.gradF (run.xTilde t ω), run.g t ω⟫_ℝ) :=
    (((run.stronglyMeasurable_grad_x_tilde t).mono (run.ℱ.le t)).inner
      ((run.stronglyMeasurable_g t).mono (run.ℱ.le (t + 1))))
  refine ((run.integrable_grad_x_tilde t).norm.mul_const run.c).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (run.norm_g_le t ω) (norm_nonneg _))

/-- Pull-out property for the conditional expectation of
$\langle \nabla f(\tilde{x}_t), g_t \rangle$ given $\mathcal{F}_t$. -/
theorem condExp_inner_grad_x_tilde_g (t : ℕ) :
    run.μ[(fun ω ↦ ⟪run.gradF (run.xTilde t ω), run.g t ω⟫_ℝ) | run.ℱ t] =ᵐ[run.μ]
      fun ω ↦ ⟪run.gradF (run.xTilde t ω), run.μ[run.g t | run.ℱ t] ω⟫_ℝ :=
  condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ)
    (run.stronglyMeasurable_grad_x_tilde t)
    (run.integrable_inner_grad_x_tilde_g t) (run.integrable_g t)

/-- **Main conditional expectation descent inequality for the virtual iterate sequence**:
with $\alpha_t = \mathrm{clipScale}_c(\nabla f(x_t)) = \min\{1, c / \|\nabla f(x_t)\|\}$,
$$\mathbb{E}_t[f(\tilde{x}_{t+1})] - f(\tilde{x}_t) \leq
-\frac{\eta \alpha_t}{2}\|\nabla f(x_t)\|^2
+ \frac{\eta}{2\alpha_t}\|\mathbb{E}_t[g_t] - \mathrm{clip}_c(\nabla f(x_t))\|^2
+ \frac{\eta^2 L}{2}\bigl(\eta c^2 \tau_C^2 L + \mathbb{E}_t[\|g_t\|^2]\bigr)
\quad \text{a.e.}$$ -/
theorem condExp_virtual_descent_le (t : ℕ) :
    (fun ω ↦ run.μ[(fun ω' ↦ run.f (run.xTilde (t + 1) ω')) | run.ℱ t] ω -
        run.f (run.xTilde t ω)) ≤ᵐ[run.μ]
      fun ω ↦ -(run.η * clipScale run.c (run.gradF (run.x t ω)) / 2) *
          ‖run.gradF (run.x t ω)‖ ^ 2 +
        (run.η / (2 * clipScale run.c (run.gradF (run.x t ω)))) *
          ‖run.μ[run.g t | run.ℱ t] ω - clip run.c (run.gradF (run.x t ω))‖ ^ 2 +
        (run.η ^ 2 * run.L / 2) *
          (run.η * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L +
            run.μ[(fun ω' ↦ ‖run.g t ω'‖ ^ 2) | run.ℱ t] ω) := by
  let F_t : Ω → ℝ := fun ω ↦ run.f (run.xTilde t ω)
  let I_t : Ω → ℝ := fun ω ↦ ⟪run.gradF (run.xTilde t ω), run.g t ω⟫_ℝ
  let G2_t : Ω → ℝ := fun ω ↦ ‖run.g t ω‖ ^ 2
  have hpt (ω : Ω) : run.f (run.xTilde (t + 1) ω) ≤
      (F_t ω + (-run.η) * I_t ω) + (run.η ^ 2 * run.L / 2) * G2_t ω := by
    have hquad :=
      run.smooth.le_add_inner_add_half_mul_norm_sq (run.xTilde (t + 1) ω) (run.xTilde t ω)
    have hsub : run.xTilde (t + 1) ω - run.xTilde t ω = -(run.η • run.g t ω) := by
      rw [run.x_tilde_succ t ω, sub_right_comm, sub_self, zero_sub]
    rw [hsub, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg run.η_nonneg,
      real_inner_comm (run.gradF (run.xTilde t ω)) (run.g t ω)] at hquad
    dsimp [F_t, I_t, G2_t]; linarith
  have hF_int : Integrable F_t run.μ := run.integrable_f_x_tilde t
  have hI_int : Integrable I_t run.μ := run.integrable_inner_grad_x_tilde_g t
  have hG2_int : Integrable G2_t run.μ := run.integrable_norm_g_sq t
  have hrhs_int :
      Integrable (fun ω ↦ (F_t ω + (-run.η) * I_t ω) + (run.η ^ 2 * run.L / 2) * G2_t ω) run.μ :=
    (hF_int.add (hI_int.const_mul (-run.η))).add (hG2_int.const_mul (run.η ^ 2 * run.L / 2))
  have hmono :=
    condExp_mono (m := run.ℱ t) (run.integrable_f_x_tilde (t + 1)) hrhs_int (ae_of_all _ hpt)
  have hadd1 := condExp_add (hF_int.add (hI_int.const_mul (-run.η)))
    (hG2_int.const_mul (run.η ^ 2 * run.L / 2)) (run.ℱ t)
  have hadd2 := condExp_add hF_int (hI_int.const_mul (-run.η)) (run.ℱ t)
  have hF_cond : run.μ[F_t | run.ℱ t] = F_t :=
    condExp_of_stronglyMeasurable (run.ℱ.le t) (run.stronglyMeasurable_f_x_tilde t) hF_int
  have hsmul1 : run.μ[(fun ω ↦ (-run.η) * I_t ω) | run.ℱ t] =ᵐ[run.μ]
      (-run.η) • run.μ[I_t | run.ℱ t] := condExp_smul (-run.η) I_t (run.ℱ t)
  have hsmul2 : run.μ[(fun ω ↦ (run.η ^ 2 * run.L / 2) * G2_t ω) | run.ℱ t] =ᵐ[run.μ]
      (run.η ^ 2 * run.L / 2) • run.μ[G2_t | run.ℱ t] :=
    condExp_smul (run.η ^ 2 * run.L / 2) G2_t (run.ℱ t)
  filter_upwards [hmono, hadd1, hadd2, hsmul1, hsmul2, run.condExp_inner_grad_x_tilde_g t] with
    ω hm ha1 ha2 hs1 hs2 hin
  have hsmooth_cond :
      run.μ[(fun ω' ↦ run.f (run.xTilde (t + 1) ω')) | run.ℱ t] ω - run.f (run.xTilde t ω) ≤
        -run.η * ⟪run.μ[run.g t | run.ℱ t] ω, run.gradF (run.xTilde t ω)⟫_ℝ +
          (run.η ^ 2 * run.L / 2) * run.μ[G2_t | run.ℱ t] ω := by
    have hrhs_eq :
        run.μ[(fun ω' ↦ (F_t ω' + (-run.η) * I_t ω') +
            (run.η ^ 2 * run.L / 2) * G2_t ω') | run.ℱ t] ω =
          run.f (run.xTilde t ω) +
            (-run.η) * ⟪run.gradF (run.xTilde t ω), run.μ[run.g t | run.ℱ t] ω⟫_ℝ +
            (run.η ^ 2 * run.L / 2) * run.μ[G2_t | run.ℱ t] ω := by
      change run.μ[((F_t + fun ω' ↦ (-run.η) * I_t ω') +
        fun ω' ↦ (run.η ^ 2 * run.L / 2) * G2_t ω') | run.ℱ t] ω = _
      rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hF_cond, hs1, hs2,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hin]
    rw [hrhs_eq,
      real_inner_comm (run.μ[run.g t | run.ℱ t] ω) (run.gradF (run.xTilde t ω))] at hm
    linarith
  exact condExp_descent_step_of_smooth_bound
    run.η_nonneg run.c_pos run.L_nonneg hsmooth_cond
    (run.smooth.norm_grad_sub_le (run.x t ω) (run.xTilde t ω)) (run.norm_x_tilde_sub_x_le t ω)

/-! ### Section 4: Convergence in Expectation (Small and Large Gradient Regimes) -/

/-- Conditional boundedness of $\mathbb{E}_t[\|g_t\|^2] \leq c^2$ a.e. -/
theorem condExp_norm_g_sq_le_c_sq (t : ℕ) :
    run.μ[(fun ω ↦ ‖run.g t ω‖ ^ 2) | run.ℱ t] ≤ᵐ[run.μ] fun _ ↦ run.c ^ 2 := by
  have hmono := condExp_mono (m := run.ℱ t) (run.integrable_norm_g_sq t)
    (integrable_const (run.c ^ 2)) (ae_of_all _ (run.norm_g_sq_le t))
  rwa [condExp_const (run.ℱ.le t) (run.c ^ 2)] at hmono


end ClippedASGDBase

namespace ClippedASGDRun

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {n τ_C : ℕ} (run : ClippedASGDRun Ω E n τ_C)

scoped instance (run : ClippedASGDRun Ω E n τ_C) : IsProbabilityMeasure run.μ :=
  run.toClippedASGDBase.isProb

/-- Homogeneous setting predicate for a `ClippedASGDRun`: $\zeta = 0$ and every worker shares the
global gradient $\nabla f_i = \nabla f$. -/
@[nolint defsWithUnderscore]
def IsHomogeneous : Prop := run.toClippedASGDBase.IsHomogeneous

theorem isHomogeneous_def :
    run.IsHomogeneous = (run.ζ = 0 ∧ ∀ i : Fin n, run.gradFi i = run.gradF) := by rfl

theorem isHomogeneous_iff :
    run.IsHomogeneous ↔ run.ζ = 0 ∧ ∀ i : Fin n, run.gradFi i = run.gradF := by rfl

theorem L_pos : 0 < run.L := run.toClippedASGDBase.L_pos
theorem L_nonneg : 0 ≤ run.L := run.toClippedASGDBase.L_nonneg
theorem η_nonneg : 0 ≤ run.η := run.toClippedASGDBase.η_nonneg
theorem c_nonneg : 0 ≤ run.c := run.toClippedASGDBase.c_nonneg
theorem ζ_nonneg : 0 ≤ run.ζ := run.toClippedASGDBase.ζ_nonneg
theorem θ_pos : 0 < run.θ := run.toClippedASGDBase.θ_pos
theorem σ_pos : 0 < run.σ := run.toClippedASGDBase.σ_pos
theorem τ_C_cast_pos (run : ClippedASGDRun Ω E n τ_C) : (0 : ℝ) < (τ_C : ℝ) :=
  run.toClippedASGDBase.τ_C_cast_pos
theorem one_le_τ_C_cast (run : ClippedASGDRun Ω E n τ_C) : (1 : ℝ) ≤ (τ_C : ℝ) :=
  run.toClippedASGDBase.one_le_τ_C_cast

/-- Construct a `ClippedASGDRun` from a sample-path family `sched : Ω → AsyncSchedule E n τ_C`
sharing constant step size `η` and clipping radius `c`, deriving the virtual sequence equations and
the perturbation bound $\|\tilde{x}_t - x_t\| \leq \eta c \tau_C$ automatically from
`AsyncSchedule.norm_virtualSeq_sub_le`. -/
@[nolint defsWithUnderscore]
def ofAsyncSchedule
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (f : E → ℝ) (grad_f : E → E) (grad_fi : Fin n → E → E)
    (L f_star θ σ ζ η c : ℝ) (sched : Ω → AsyncSchedule E n τ_C)
    (hη_eq : ∀ ω, (sched ω).η = η) (hc_eq : ∀ ω, (sched ω).c = c)
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hhet : IsBoundedHeterogeneity grad_f grad_fi ζ)
    (hη_pos : 0 < η) (hc_pos : 0 < c) (hτ_C_pos : 1 ≤ τ_C)
    (hmeas_x : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ (sched ω).x t))
    (hmeas_x_tilde : ∀ t, StronglyMeasurable[ℱ t]
      (fun ω ↦ virtualSeq (sched ω).x₀ (sched ω).η (sched ω).g t))
    (hmeas_raw : ∀ t, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ (sched ω).rawGrad t))
    (hmeas_noise : ∀ t, Measurable
      (fun ω ↦ ‖(sched ω).rawGrad t - grad_fi ((sched ω).worker t) ((sched ω).x t)‖))
    (hint_raw : ∀ t, Integrable (fun ω ↦ (sched ω).rawGrad t) μ)
    (hint_grad : ∀ t, Integrable (fun ω ↦ grad_f ((sched ω).x t)) μ)
    (hint_grad_sq : ∀ t, Integrable (fun ω ↦ ‖grad_f ((sched ω).x t)‖ ^ 2) μ)
    (hint_f_tilde : ∀ t, Integrable
      (fun ω ↦ f (virtualSeq (sched ω).x₀ (sched ω).η (sched ω).g t)) μ)
    (hcond_raw : ∀ t, μ[(fun ω ↦ (sched ω).rawGrad t) | ℱ t] =ᵐ[μ]
      fun ω ↦ grad_f ((sched ω).x t))
    (hcond_sw : ∀ t, IsCondSubWeibull (ℱ t)
      (fun ω ↦ ‖(sched ω).rawGrad t - grad_fi ((sched ω).worker t) ((sched ω).x t)‖) μ θ σ) :
    ClippedASGDRun Ω E n τ_C where
  μ := μ; ℱ := ℱ; f := f; gradF := grad_f; gradFi := grad_fi
  L := L; fStar := f_star; θ := θ; σ := σ; ζ := ζ; η := η; c := c
  x := fun t ω ↦ (sched ω).x t
  xTilde := fun t ω ↦ virtualSeq (sched ω).x₀ (sched ω).η (sched ω).g t
  worker := fun t ω ↦ (sched ω).worker t
  rawGrad := fun t ω ↦ (sched ω).rawGrad t
  g := fun t ω ↦ (sched ω).g t
  smooth := hsmooth; het := hhet; η_pos := hη_pos; c_pos := hc_pos; τ_C_pos := hτ_C_pos
  stronglyMeasurable_x := hmeas_x; stronglyMeasurable_x_tilde := hmeas_x_tilde
  stronglyMeasurable_rawGrad := hmeas_raw; measurable_noiseNorm := hmeas_noise
  integrable_rawGrad := hint_raw; integrable_grad_x := hint_grad
  integrable_norm_grad_x_sq := hint_grad_sq; integrable_f_x_tilde := hint_f_tilde
  g_eq_clip := fun t ω ↦ by rw [(sched ω).g_eq_clip t, hc_eq ω]
  x_tilde_zero := fun ω ↦ by simp [virtualSeq_zero, (sched ω).x_zero]
  x_tilde_succ := fun t ω ↦ by simp [virtualSeq_succ, hη_eq ω]
  norm_x_tilde_sub_x_le := fun t ω ↦ by
    simpa only [hη_eq ω, hc_eq ω] using (sched ω).norm_virtualSeq_sub_le t
  condExp_rawGrad := hcond_raw; condSubWeibull_noise := hcond_sw

theorem condExp_norm_rawGrad_sub_grad_sq_le (t : ℕ) :
    run.μ[(fun ω ↦ ‖run.rawGrad t ω - run.gradF (run.x t ω)‖ ^ 2) | run.ℱ t] ≤ᵐ[run.μ]
      fun _ ↦ 4 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 2 * run.ζ ^ 2 :=
  run.toClippedASGDBase.condExp_norm_rawGrad_sub_grad_sq_le t

theorem smallGrad_mul_condExp_clipIndicator_le_exp (hcζ : 2 * run.ζ < run.c) (t : ℕ) :
    (fun ω ↦ (run.toClippedASGDBase.smallGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω *
        run.μ[run.toClippedASGDBase.clipIndicator t | run.ℱ t] ω) ≤ᵐ[run.μ]
      fun _ ↦ 2 * Real.exp (-((run.c - 2 * run.ζ) / (4 * run.σ)) ^ (1 / run.θ)) :=
  run.toClippedASGDBase.smallGrad_mul_condExp_clipIndicator_le_exp hcζ t

theorem smallGrad_mul_condExp_clipIndicator_le_markov (t : ℕ) :
    (fun ω ↦ (run.toClippedASGDBase.smallGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω *
        run.μ[run.toClippedASGDBase.clipIndicator t | run.ℱ t] ω) ≤ᵐ[run.μ]
      fun _ ↦ (16 * Real.Gamma (2 * run.θ + 1) * run.σ ^ 2 + 8 * run.ζ ^ 2) / run.c ^ 2 :=
  run.toClippedASGDBase.smallGrad_mul_condExp_clipIndicator_le_markov t

theorem smallGrad_mul_norm_condExp_g_sub_grad_sq_le (hcζ : 2 * run.ζ < run.c) (t : ℕ) :
    (fun ω ↦ (run.toClippedASGDBase.smallGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω *
        ‖run.μ[run.g t | run.ℱ t] ω - run.gradF (run.x t ω)‖ ^ 2) ≤ᵐ[run.μ]
      fun _ ↦ (8 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) *
        Real.exp (-((run.c - 2 * run.ζ) / (4 * run.σ)) ^ (1 / run.θ)) :=
  run.toClippedASGDBase.smallGrad_mul_norm_condExp_g_sub_grad_sq_le hcζ t

theorem smallGrad_mul_norm_condExp_g_sub_clip_grad_sq_le (hcζ : 2 * run.ζ < run.c) (t : ℕ) :
    (fun ω ↦ (run.toClippedASGDBase.smallGradSet t).indicator (fun _ ↦ (1 : ℝ)) ω *
        ‖run.μ[run.g t | run.ℱ t] ω - clip run.c (run.gradF (run.x t ω))‖ ^ 2) ≤ᵐ[run.μ]
      fun _ ↦ (8 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 4 * run.ζ ^ 2) *
        Real.exp (-((run.c - 2 * run.ζ) / (4 * run.σ)) ^ (1 / run.θ)) :=
  run.toClippedASGDBase.smallGrad_mul_norm_condExp_g_sub_clip_grad_sq_le hcζ t

theorem condExp_norm_g_sq_le (t : ℕ) :
    run.μ[(fun ω ↦ ‖run.g t ω‖ ^ 2) | run.ℱ t] ≤ᵐ[run.μ]
      fun ω ↦ 24 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 8 * run.ζ ^ 2 +
        2 * ‖run.gradF (run.x t ω)‖ ^ 2 :=
  run.toClippedASGDBase.condExp_norm_g_sq_le t

theorem norm_condExp_g_sub_clip_grad_sq_le_unconditional (t : ℕ) :
    (fun ω ↦ ‖run.μ[run.g t | run.ℱ t] ω - clip run.c (run.gradF (run.x t ω))‖ ^ 2) ≤ᵐ[run.μ]
      fun _ ↦ 4 * run.σ ^ 2 * Real.Gamma (2 * run.θ + 1) + 2 * run.ζ ^ 2 :=
  run.toClippedASGDBase.norm_condExp_g_sub_clip_grad_sq_le_unconditional t

theorem condExp_virtual_descent_le (t : ℕ) :
    (fun ω ↦ run.μ[(fun ω' ↦ run.f (run.xTilde (t + 1) ω')) | run.ℱ t] ω -
        run.f (run.xTilde t ω)) ≤ᵐ[run.μ]
      fun ω ↦ -(run.η * clipScale run.c (run.gradF (run.x t ω)) / 2) *
          ‖run.gradF (run.x t ω)‖ ^ 2 +
        (run.η / (2 * clipScale run.c (run.gradF (run.x t ω)))) *
          ‖run.μ[run.g t | run.ℱ t] ω - clip run.c (run.gradF (run.x t ω))‖ ^ 2 +
        (run.η ^ 2 * run.L / 2) *
          (run.η * run.c ^ 2 * (τ_C : ℝ) ^ 2 * run.L +
            run.μ[(fun ω' ↦ ‖run.g t ω'‖ ^ 2) | run.ℱ t] ω) :=
  run.toClippedASGDBase.condExp_virtual_descent_le t

end ClippedASGDRun

/-- The standard quadratic objective $f(x) = \frac{1}{2}\|x\|^2$ on a real Hilbert space $E$ is
$1$-smooth with gradient $\nabla f(x) = x$ and global minimum $f^\star = 0$. -/
theorem isSmoothObjective_half_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    IsSmoothObjective (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (fun x : E ↦ x) 1 0 := by
  rw [isSmoothObjective_iff]
  refine ⟨fun x ↦ ?_, zero_lt_one, fun x y ↦ by rw [one_mul], fun x ↦ by positivity⟩
  rw [hasGradientAt_iff_hasFDerivAt]
  have hid : HasFDerivAt (fun y : E ↦ y) (ContinuousLinearMap.id ℝ E) x := hasFDerivAt_id x
  have hinner := (HasFDerivAt.inner ℝ hid hid).const_mul (1 / 2 : ℝ)
  have hfun : (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) = fun y : E ↦ (1 / 2 : ℝ) * ⟪y, y⟫_ℝ := by
    ext y; rw [real_inner_self_eq_norm_sq]
  rw [hfun]; convert hinner using 1; ext v
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    smul_apply, smul_eq_mul, real_inner_comm v x]
  ring

end Papers.arxiv_2606_13287

end
