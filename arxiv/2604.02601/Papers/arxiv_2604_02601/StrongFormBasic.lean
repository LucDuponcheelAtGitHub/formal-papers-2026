module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Sur Richard Park, Auroni Huque Hashim,
   Siu Wun Cheung, Youngsoo Choi, Yeonjong Shin, "WGFINNs: Weak formulation-based GENERIC
   formalism informed neural networks", arXiv:2604.02601 (v2), https://arxiv.org/abs/2604.02601.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Probability.IdentDistribIndep
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.StrongLaw

/-!
# Foundations for 1D Strong-Form Parameter Estimation Analysis

This module provides the foundational definitions, algebraic decompositions, deterministic sum
limits, lag-1 autocovariance strong law of large numbers, and asymptotic bias limit expressions
for Section 4.1 (`Analysis.tex`, lines 1–80) and Appendix A.1 (`Appendix.tex`, lines 6–125) of
*WGFINNs: Weak formulation-based GENERIC formalism informed neural networks*
(`arXiv:2604.02601v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_02601.linearTraj`, `Papers.arxiv_2604_02601.eulerOneStep`,
  `Papers.arxiv_2604_02601.strongFormLoss1D`, `Papers.arxiv_2604_02601.thetaStrongStar`:
  1D linear ODE trajectory, forward Euler prediction, 1D strong-form loss, and its unique global
  minimizer (`thetaStrongStar_le_strongFormLoss1D`, `strongFormLoss1D_eq_min_iff`).
* `Papers.arxiv_2604_02601.eulerTruncationError`,
  `Papers.arxiv_2604_02601.thetaStrongStar_sub_eq`:
  Euler truncation error and exact strong-form estimator error decomposition.
* `Papers.arxiv_2604_02601.tendsto_inv_mul_sum_linearTraj_sq`,
  `Papers.arxiv_2604_02601.tendsto_cesaro_linearTraj_mul_of_cesaro_zero`:
  Geometric/Riemann sum limit and Abel summation-by-parts lemma.
* `Papers.arxiv_2604_02601.strong_law_lag_one_autocovariance`,
  `Papers.arxiv_2604_02601.ae_stdNoise_strong_laws`,
  `Papers.arxiv_2604_02601.tendsto_inv_mul_strongObsNormSq`,
  `Papers.arxiv_2604_02601.tendsto_inv_mul_strongNoiseCrossTerm`:
  Lag-1 autocovariance SLLN and sample-path numerator/denominator limits.
* `Papers.arxiv_2604_02601.strongLimitTrue`, `Papers.arxiv_2604_02601.strongLimitPrinted`,
  `Papers.arxiv_2604_02601.strongLimitTrue_ne_strongLimitPrinted`:
  True vs. printed asymptotic limit expressions and source discrepancies verification.

## Source correspondence

* Section 4.1 (`Analysis.tex:6-25`, Eq. (4.1)) $\leftrightarrow$
  `linearTraj`, `eulerOneStep`, `strongFormLoss1D`, `thetaStrongStar`.
* Appendix A.1 (`Appendix.tex:62-78`, Eq. (A.1)) and `Appendix.tex:119` $\leftrightarrow$
  `eulerTruncationError`, `noisyLinearSample`, `stdNoise`, `strongNoiseCrossTerm`,
  `strongObsNormSq`, `thetaStrongStar_sub_eq`, `mul_eulerTruncationError_pos`.
* Section 4.1, Theorem 4.1 (`Analysis.tex:33`, Eq. (4.2)) and Appendix A.1
  (`Appendix.tex:89-96`) $\leftrightarrow$ `strongLimitTrue`, `strongLimitPrinted`,
  `strongLimitTrue_ne_strongLimitPrinted`, `strongLimitTrue_ne_strongLimitPrinted_counterexample`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology MeasureTheory ProbabilityTheory ENNReal NNReal Function

namespace Papers.arxiv_2604_02601

/-! ### 1. 1D Linear Dynamics, Forward Euler Prediction & 1D Strong-Form Loss -/

/-- Exact analytical trajectory $x(t) = x_0 e^{\lambda t}$ of the one-dimensional linear
dynamical system $\dot{x}(t) = \lambda x(t)$ with initial state $x(0) = x_0$. -/
def linearTraj (x₀ lam t : ℝ) : ℝ :=
  x₀ * Real.exp (lam * t)

theorem linearTraj_def (x₀ lam t : ℝ) :
    linearTraj x₀ lam t = x₀ * Real.exp (lam * t) := by rfl

@[simp, grind =]
theorem linearTraj_zero (x₀ lam : ℝ) : linearTraj x₀ lam 0 = x₀ := by
  simp [linearTraj]

/-- The exact trajectory `linearTraj x₀ lam` satisfies the linear ODE
$\dot{x}(t) = \lambda x(t)$ at every time $t \in \mathbb{R}$. -/
theorem hasDerivAt_linearTraj (x₀ lam t : ℝ) :
    HasDerivAt (linearTraj x₀ lam) (lam * linearTraj x₀ lam t) t := by
  unfold linearTraj
  have h1 : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
    simpa using (hasDerivAt_id t).const_mul lam
  convert h1.exp.const_mul x₀ using 1
  ring

@[simp, grind =]
theorem deriv_linearTraj (x₀ lam t : ℝ) :
    deriv (linearTraj x₀ lam) t = lam * linearTraj x₀ lam t :=
  (hasDerivAt_linearTraj x₀ lam t).deriv

theorem linearTraj_add (x₀ lam s t : ℝ) :
    linearTraj x₀ lam (s + t) = linearTraj x₀ lam s * Real.exp (lam * t) := by
  simp only [linearTraj, mul_add, Real.exp_add]
  ring

theorem linearTraj_succ_mul (x₀ lam h : ℝ) (k : ℕ) :
    linearTraj x₀ lam (((k + 1 : ℕ) : ℝ) * h) =
      Real.exp (lam * h) * linearTraj x₀ lam ((k : ℝ) * h) := by
  push_cast
  rw [add_one_mul, linearTraj_add, mul_comm]

/-- Forward Euler one-step prediction $\widehat{x}_k(\theta) = (1 + \theta \Delta t) y_{k-1}$
for the candidate linear model $\dot{\widehat{x}} = \theta \widehat{x}$. -/
def eulerOneStep (θ dt y_prev : ℝ) : ℝ :=
  (1 + θ * dt) * y_prev

theorem eulerOneStep_def (θ dt y_prev : ℝ) :
    eulerOneStep θ dt y_prev = (1 + θ * dt) * y_prev := by rfl

@[simp, grind =]
theorem eulerOneStep_zero_dt (θ y_prev : ℝ) : eulerOneStep θ 0 y_prev = y_prev := by
  simp [eulerOneStep]

@[simp, grind =]
theorem eulerOneStep_zero_state (θ dt : ℝ) : eulerOneStep θ dt 0 = 0 := by
  simp [eulerOneStep]

/-- One-dimensional strong-form loss function
$\mathcal{L}^{\mathrm{strong}}(\theta) = \frac{1}{K}\sum_{k=0}^{K-1}
|\widehat{x}_{k+1}(\theta) - y_{k+1}|^2$ over $K$ forward Euler steps of step size $\Delta t$. -/
def strongFormLoss1D (K : ℕ) (dt : ℝ) (y : ℕ → ℝ) (θ : ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, |eulerOneStep θ dt (y k) - y (k + 1)| ^ 2

theorem strongFormLoss1D_def (K : ℕ) (dt : ℝ) (y : ℕ → ℝ) (θ : ℝ) :
    strongFormLoss1D K dt y θ =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, |eulerOneStep θ dt (y k) - y (k + 1)| ^ 2 := by rfl

@[simp, grind =]
theorem strongFormLoss1D_zero (dt : ℝ) (y : ℕ → ℝ) (θ : ℝ) :
    strongFormLoss1D 0 dt y θ = 0 := by
  simp [strongFormLoss1D]

theorem strongFormLoss1D_nonneg (K : ℕ) (dt : ℝ) (y : ℕ → ℝ) (θ : ℝ) :
    0 ≤ strongFormLoss1D K dt y θ := by
  unfold strongFormLoss1D
  positivity

/-- Closed-form optimal strong-form parameter estimator
$\theta_{\mathrm{strong}}^*(\Delta t) =
\frac{\sum_{k=0}^{K-1} y_k (y_{k+1} - y_k)}{\Delta t \sum_{k=0}^{K-1} y_k^2}$. -/
def thetaStrongStar (K : ℕ) (dt : ℝ) (y : ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range K, y k * (y (k + 1) - y k)) /
    (dt * ∑ k ∈ Finset.range K, (y k) ^ 2)

theorem thetaStrongStar_def (K : ℕ) (dt : ℝ) (y : ℕ → ℝ) :
    thetaStrongStar K dt y =
      (∑ k ∈ Finset.range K, y k * (y (k + 1) - y k)) /
        (dt * ∑ k ∈ Finset.range K, (y k) ^ 2) := by rfl

@[simp, grind =]
theorem thetaStrongStar_zero (dt : ℝ) (y : ℕ → ℝ) : thetaStrongStar 0 dt y = 0 := by
  simp [thetaStrongStar]

/-- Exact completion-of-squares decomposition of the 1D strong-form loss around
`thetaStrongStar K dt y`. -/
theorem strongFormLoss1D_eq_add_sq {K : ℕ} {dt : ℝ} {y : ℕ → ℝ}
    (hdt : dt ≠ 0) (hy : ∑ k ∈ Finset.range K, (y k) ^ 2 ≠ 0) (θ : ℝ) :
    strongFormLoss1D K dt y θ =
      strongFormLoss1D K dt y (thetaStrongStar K dt y) +
        (K : ℝ)⁻¹ * (dt ^ 2 * (∑ k ∈ Finset.range K, (y k) ^ 2) *
          (θ - thetaStrongStar K dt y) ^ 2) := by
  set S₂ := ∑ k ∈ Finset.range K, (y k) ^ 2
  set S₁ := ∑ k ∈ Finset.range K, y k * (y (k + 1) - y k)
  set θ₀ := thetaStrongStar K dt y
  have hθ₀ : θ₀ * dt * S₂ = S₁ := by
    change (S₁ / (dt * S₂)) * dt * S₂ = S₁
    calc
      (S₁ / (dt * S₂)) * dt * S₂ = (S₁ / (dt * S₂)) * (dt * S₂) := by ring
      _ = S₁ := div_mul_cancel₀ S₁ (mul_ne_zero hdt hy)
  have hsum :
      (∑ k ∈ Finset.range K, |eulerOneStep θ dt (y k) - y (k + 1)| ^ 2) =
        (∑ k ∈ Finset.range K, |eulerOneStep θ₀ dt (y k) - y (k + 1)| ^ 2) +
          2 * (θ - θ₀) * dt * (θ₀ * dt * S₂ - S₁) +
          dt ^ 2 * S₂ * (θ - θ₀) ^ 2 := by
    simp only [sq_abs, eulerOneStep]
    have hpoint : ∀ k,
        ((1 + θ * dt) * y k - y (k + 1)) ^ 2 =
          ((1 + θ₀ * dt) * y k - y (k + 1)) ^ 2 +
            (2 * (θ - θ₀) * dt * (θ₀ * dt * (y k) ^ 2 - y k * (y (k + 1) - y k)) +
              dt ^ 2 * (y k) ^ 2 * (θ - θ₀) ^ 2) := fun _ ↦ by ring
    simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  unfold strongFormLoss1D
  rw [hsum, hθ₀, sub_self, mul_zero, add_zero, mul_add]

/-- Whenever $\Delta t > 0$ and $\sum_{k=0}^{K-1} y_k^2 > 0$,
`thetaStrongStar K dt y` is a global minimizer of `strongFormLoss1D K dt y`. -/
theorem thetaStrongStar_le_strongFormLoss1D {K : ℕ} {dt : ℝ} {y : ℕ → ℝ}
    (hdt : 0 < dt) (hy : 0 < ∑ k ∈ Finset.range K, (y k) ^ 2) (θ : ℝ) :
    strongFormLoss1D K dt y (thetaStrongStar K dt y) ≤ strongFormLoss1D K dt y θ := by
  rw [strongFormLoss1D_eq_add_sq hdt.ne' hy.ne' θ]
  have hnonneg : 0 ≤ (K : ℝ)⁻¹ * (dt ^ 2 * (∑ k ∈ Finset.range K, (y k) ^ 2) *
      (θ - thetaStrongStar K dt y) ^ 2) := by positivity
  linarith

/-- Whenever $K > 0$, $\Delta t > 0$, and $\sum_{k=0}^{K-1} y_k^2 > 0$,
`thetaStrongStar K dt y` is the unique global minimizer of `strongFormLoss1D K dt y`. -/
theorem strongFormLoss1D_eq_min_iff {K : ℕ} {dt : ℝ} {y : ℕ → ℝ}
    (hK : 0 < K) (hdt : 0 < dt) (hy : 0 < ∑ k ∈ Finset.range K, (y k) ^ 2) (θ : ℝ) :
    strongFormLoss1D K dt y θ = strongFormLoss1D K dt y (thetaStrongStar K dt y) ↔
      θ = thetaStrongStar K dt y := by
  rw [strongFormLoss1D_eq_add_sq hdt.ne' hy.ne' θ]
  have hK' : (0 : ℝ) < (K : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hK)
  have hcoeff : 0 < (K : ℝ)⁻¹ * (dt ^ 2 * ∑ k ∈ Finset.range K, (y k) ^ 2) := by positivity
  constructor
  · intro h
    have hzero : (K : ℝ)⁻¹ * (dt ^ 2 * ∑ k ∈ Finset.range K, (y k) ^ 2) *
        (θ - thetaStrongStar K dt y) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact False.elim (hcoeff.ne' h1)
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
  · rintro rfl
    simp

/-! ### 2. Exact Error Decomposition & Truncation Error Asymptotics -/

/-- Deterministic forward Euler local truncation error
$\mathcal{E}_{\lambda,h} = \frac{e^{\lambda h} - 1}{h} - \lambda$. -/
def eulerTruncationError (lam h : ℝ) : ℝ :=
  (Real.exp (lam * h) - 1) / h - lam

theorem eulerTruncationError_def (lam h : ℝ) :
    eulerTruncationError lam h = (Real.exp (lam * h) - 1) / h - lam := by rfl

/-- As $h \to 0$ through nonzero values, the forward Euler truncation error
$\mathcal{E}_{\lambda,h}$ converges to $0$. -/
theorem eulerTruncationError_tendsto_zero_nhdsNE (lam : ℝ) :
    Tendsto (eulerTruncationError lam) (𝓝[≠] 0) (𝓝 0) := by
  unfold eulerTruncationError
  have hderiv : HasDerivAt (fun h : ℝ ↦ Real.exp (lam * h)) lam 0 := by
    have h1 : HasDerivAt (fun h : ℝ ↦ lam * h) lam 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul lam
    simpa using h1.exp
  have hslope : Tendsto (fun h : ℝ ↦ (Real.exp (lam * h) - 1) / h) (𝓝[≠] 0) (𝓝 lam) := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv
    simpa [smul_eq_mul, div_eq_inv_mul] using hderiv
  simpa using hslope.sub (tendsto_const_nhds (x := lam))

/-- As $h \to 0^+$, the forward Euler truncation error $\mathcal{E}_{\lambda,h}$
converges to $0$. -/
theorem eulerTruncationError_tendsto_zero (lam : ℝ) :
    Tendsto (eulerTruncationError lam) (𝓝[>] 0) (𝓝 0) :=
  (eulerTruncationError_tendsto_zero_nhdsNE lam).mono_left
    (nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt hx))

/-- For any $\lambda \ne 0$ and step size $t > 0$, the step-scaled Euler truncation error
$t \mathcal{E}_{\lambda,t} = e^{\lambda t} - 1 - \lambda t$ is strictly positive. -/
theorem mul_eulerTruncationError_pos {lam t : ℝ} (hlam : lam ≠ 0) (ht : 0 < t) :
    0 < t * eulerTruncationError lam t := by
  have hlt : lam * t + 1 < Real.exp (lam * t) :=
    Real.add_one_lt_exp (mul_ne_zero hlam ht.ne')
  have heq : t * eulerTruncationError lam t = Real.exp (lam * t) - 1 - lam * t := by
    unfold eulerTruncationError
    rw [mul_sub, mul_div_cancel₀ _ ht.ne', mul_comm t lam]
  linarith

/-- Noisy discrete trajectory observation $y_k = x(k h) + \varepsilon_k$. -/
def noisyLinearSample (x₀ lam h : ℝ) (ε : ℕ → ℝ) (k : ℕ) : ℝ :=
  linearTraj x₀ lam ((k : ℝ) * h) + ε k

theorem noisyLinearSample_def (x₀ lam h : ℝ) (ε : ℕ → ℝ) (k : ℕ) :
    noisyLinearSample x₀ lam h ε k = linearTraj x₀ lam ((k : ℝ) * h) + ε k := by rfl

/-- Standardized noise sequence $E_k = \sigma^{-1} \varepsilon_k$. -/
def stdNoise (σ : ℝ) (ε : ℕ → ℝ) (k : ℕ) : ℝ :=
  σ⁻¹ * ε k

theorem stdNoise_def (σ : ℝ) (ε : ℕ → ℝ) (k : ℕ) :
    stdNoise σ ε k = σ⁻¹ * ε k := by rfl

@[simp, grind =]
theorem mul_stdNoise {σ : ℝ} (hσ : σ ≠ 0) (ε : ℕ → ℝ) (k : ℕ) :
    σ * stdNoise σ ε k = ε k :=
  mul_inv_cancel_left₀ hσ (ε k)

/-- Numerator inner product
$G_K(\lambda h) = \langle \bm{Y}_K(\lambda h), \bm{E}_{1,K} - e^{\lambda h}\bm{E}_{0,K}\rangle
= \sum_{j=0}^{K-1} (x_0 e^{\lambda j h} + \sigma E_j)(E_{j+1} - e^{\lambda h} E_j)$
in the strong-form error decomposition. -/
def strongNoiseCrossTerm (x₀ lam h σ : ℝ) (E : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ j ∈ Finset.range K,
    (linearTraj x₀ lam ((j : ℝ) * h) + σ * E j) * (E (j + 1) - Real.exp (lam * h) * E j)

theorem strongNoiseCrossTerm_def (x₀ lam h σ : ℝ) (E : ℕ → ℝ) (K : ℕ) :
    strongNoiseCrossTerm x₀ lam h σ E K =
      ∑ j ∈ Finset.range K,
        (linearTraj x₀ lam ((j : ℝ) * h) + σ * E j) *
          (E (j + 1) - Real.exp (lam * h) * E j) := by rfl

/-- Denominator squared Euclidean norm
$\|\bm{Y}_K(\lambda h)\|_2^2 = \sum_{j=0}^{K-1} (x_0 e^{\lambda j h} + \sigma E_j)^2$
in the strong-form error decomposition. -/
def strongObsNormSq (x₀ lam h σ : ℝ) (E : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ j ∈ Finset.range K, (linearTraj x₀ lam ((j : ℝ) * h) + σ * E j) ^ 2

theorem strongObsNormSq_def (x₀ lam h σ : ℝ) (E : ℕ → ℝ) (K : ℕ) :
    strongObsNormSq x₀ lam h σ E K =
      ∑ j ∈ Finset.range K, (linearTraj x₀ lam ((j : ℝ) * h) + σ * E j) ^ 2 := by rfl

theorem strongObsNormSq_nonneg (x₀ lam h σ : ℝ) (E : ℕ → ℝ) (K : ℕ) :
    0 ≤ strongObsNormSq x₀ lam h σ E K :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem strongObsNormSq_eq_sum_noisyLinearSample {σ : ℝ} (hσ : σ ≠ 0)
    (x₀ lam h : ℝ) (ε : ℕ → ℝ) (K : ℕ) :
    strongObsNormSq x₀ lam h σ (stdNoise σ ε) K =
      ∑ j ∈ Finset.range K, (noisyLinearSample x₀ lam h ε j) ^ 2 := by
  unfold strongObsNormSq noisyLinearSample
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_stdNoise hσ]

/-- Exact error decomposition of the strong-form optimal estimator:
$\theta_{\mathrm{strong}}^* - \lambda = \mathcal{E}_{\lambda,h} +
\frac{\sigma}{h}\frac{G_K(\lambda h)}{\|\bm{Y}_K(\lambda h)\|_2^2}$. -/
theorem thetaStrongStar_sub_eq {x₀ lam h σ : ℝ} {ε : ℕ → ℝ} {K : ℕ}
    (hh : h ≠ 0) (hσ : σ ≠ 0)
    (hY : strongObsNormSq x₀ lam h σ (stdNoise σ ε) K ≠ 0) :
    thetaStrongStar K h (noisyLinearSample x₀ lam h ε) - lam =
      eulerTruncationError lam h +
        (σ / h) * (strongNoiseCrossTerm x₀ lam h σ (stdNoise σ ε) K /
          strongObsNormSq x₀ lam h σ (stdNoise σ ε) K) := by
  have hnum :
      (∑ j ∈ Finset.range K,
        noisyLinearSample x₀ lam h ε j *
          (noisyLinearSample x₀ lam h ε (j + 1) - noisyLinearSample x₀ lam h ε j)) =
      (Real.exp (lam * h) - 1) * strongObsNormSq x₀ lam h σ (stdNoise σ ε) K +
        σ * strongNoiseCrossTerm x₀ lam h σ (stdNoise σ ε) K := by
    unfold strongObsNormSq strongNoiseCrossTerm
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold noisyLinearSample
    rw [linearTraj_succ_mul, mul_stdNoise hσ]
    have hE :
        σ * ((linearTraj x₀ lam ((j : ℝ) * h) + ε j) *
          (stdNoise σ ε (j + 1) - Real.exp (lam * h) * stdNoise σ ε j)) =
        (linearTraj x₀ lam ((j : ℝ) * h) + ε j) *
          (σ * stdNoise σ ε (j + 1) - Real.exp (lam * h) * (σ * stdNoise σ ε j)) := by ring
    rw [hE, mul_stdNoise hσ, mul_stdNoise hσ]
    ring
  unfold thetaStrongStar eulerTruncationError
  rw [← strongObsNormSq_eq_sum_noisyLinearSample hσ, hnum]
  set Y := strongObsNormSq x₀ lam h σ (stdNoise σ ε) K
  set G := strongNoiseCrossTerm x₀ lam h σ (stdNoise σ ε) K
  field_simp [hh, hY]
  ring

/-! ### 3. Deterministic Geometric/Riemann Sum Limit & Abel Summation by Parts -/

/-- Closed-form geometric sum identity for the squared exact trajectory samples:
$\sum_{j=0}^{K-1} x(j h)^2 = x_0^2 \frac{e^{2\lambda h K} - 1}{e^{2\lambda h} - 1}$
whenever $\lambda \ne 0$ and $h \ne 0$. -/
theorem sum_linearTraj_sq_eq {x₀ lam h : ℝ} (hlam : lam ≠ 0) (hh : h ≠ 0) (K : ℕ) :
    (∑ j ∈ Finset.range K, (linearTraj x₀ lam ((j : ℝ) * h)) ^ 2) =
      x₀ ^ 2 * (Real.exp (2 * lam * h * (K : ℝ)) - 1) / (Real.exp (2 * lam * h) - 1) := by
  have hpoint : ∀ j : ℕ,
      (linearTraj x₀ lam ((j : ℝ) * h)) ^ 2 = x₀ ^ 2 * (Real.exp (2 * lam * h)) ^ j := by
    intro j
    unfold linearTraj
    rw [mul_pow, ← Real.exp_nat_mul (lam * ((j : ℝ) * h)) 2,
      ← Real.exp_nat_mul (2 * lam * h) j]
    congr 2
    push_cast
    ring
  simp_rw [hpoint, ← Finset.mul_sum]
  have hne : Real.exp (2 * lam * h) ≠ 1 := by
    rw [Ne, Real.exp_eq_one_iff]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hlam) hh
  rw [geom_sum_eq hne, ← Real.exp_nat_mul, mul_comm (K : ℝ) (2 * lam * h), mul_div_assoc]

/-- As $K \to \infty$ with step size $h = T / K$, the average deterministic signal energy
$\frac{1}{K}\sum_{j=0}^{K-1} x(j T / K)^2$ converges to
$x_0^2 \frac{e^{2\lambda T} - 1}{2\lambda T}$. -/
theorem tendsto_inv_mul_sum_linearTraj_sq (x₀ : ℝ) {lam T : ℝ}
    (hlam : lam ≠ 0) (hT : T ≠ 0) :
    Tendsto
      (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, (linearTraj x₀ lam ((j : ℝ) * (T / K))) ^ 2)
      atTop
      (𝓝 (x₀ ^ 2 * (Real.exp (2 * lam * T) - 1) / (2 * lam * T))) := by
  let c : ℝ := 2 * lam * T
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hlam) hT
  have hderiv : HasDerivAt (fun u : ℝ ↦ Real.exp (c * u)) c 0 := by
    have h1 : HasDerivAt (fun u : ℝ ↦ c * u) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
    simpa using h1.exp
  rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv
  have hinv_nhds : Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with K hK
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hK.ne')
  have hdenom :
      Tendsto (fun K : ℕ ↦ (Real.exp (c * (K : ℝ)⁻¹) - 1) / (K : ℝ)⁻¹) atTop (𝓝 c) := by
    refine (hderiv.comp hinv_nhds).congr fun K ↦ ?_
    simp [Function.comp_apply, div_eq_inv_mul, mul_comm]
  have hquot :
      Tendsto
        (fun K : ℕ ↦ (x₀ ^ 2 * (Real.exp c - 1)) /
          ((Real.exp (c * (K : ℝ)⁻¹) - 1) / (K : ℝ)⁻¹))
        atTop
        (𝓝 (x₀ ^ 2 * (Real.exp c - 1) / c)) :=
    tendsto_const_nhds.div hdenom hc
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hh : T / (K : ℝ) ≠ 0 := div_ne_zero hT hK'
  rw [sum_linearTraj_sq_eq hlam hh K]
  have h1 : 2 * lam * (T / (K : ℝ)) * (K : ℝ) = c := by dsimp [c]; field_simp [hK']
  have h2 : 2 * lam * (T / (K : ℝ)) = c * (K : ℝ)⁻¹ := by dsimp [c]; ring
  rw [h1, h2]
  field_simp [hK']

/-- Exact finite summation-by-parts identity for any sequence $e : \mathbb{N} \to \mathbb{R}$
with partial sums $S_n = \sum_{j=0}^{n-1} e_j$ and weights $a : \mathbb{N} \to \mathbb{R}$. -/
private theorem sum_range_mul_eq_sub_sum_diff (a e : ℕ → ℝ) (K : ℕ) :
    (∑ j ∈ Finset.range K, a j * e j) =
      a K * (∑ j ∈ Finset.range K, e j) -
        ∑ j ∈ Finset.range K, (a (j + 1) - a j) * (∑ i ∈ Finset.range (j + 1), e i) := by
  let S : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, e i
  have hS0 : S 0 = 0 := by simp [S]
  have hstep : ∀ j : ℕ,
      a j * e j + (a (j + 1) - a j) * S (j + 1) = a (j + 1) * S (j + 1) - a j * S j := by
    intro j
    have he : e j = S (j + 1) - S j := by simp [S, Finset.sum_range_succ]
    rw [he]
    ring
  have hsum :
      (∑ j ∈ Finset.range K, (a j * e j + (a (j + 1) - a j) * S (j + 1))) =
        a K * S K - a 0 * S 0 := by
    simp_rw [hstep]
    exact Finset.sum_range_sub (fun j ↦ a j * S j) K
  rw [Finset.sum_add_distrib, hS0, mul_zero, sub_zero] at hsum
  linarith

/-- Total variation bound for the exponential grid weights
$a_j = \exp(\lambda j (T / K))$ over $0 \le j < K$. -/
private theorem sum_abs_exp_step_sub_le (lam T : ℝ) (K : ℕ) :
    (∑ j ∈ Finset.range K,
      |Real.exp (lam * (((j + 1 : ℕ) : ℝ) * (T / (K : ℝ)))) -
        Real.exp (lam * ((j : ℝ) * (T / (K : ℝ))))|) ≤
      Real.exp |lam * T| + 1 := by
  let a : ℕ → ℝ := fun j ↦ Real.exp (lam * ((j : ℝ) * (T / (K : ℝ))))
  change (∑ j ∈ Finset.range K, |a (j + 1) - a j|) ≤ Real.exp |lam * T| + 1
  have ha0 : a 0 = 1 := by simp [a]
  have haK : a K ≤ Real.exp |lam * T| := by
    dsimp [a]
    apply Real.exp_le_exp.mpr
    by_cases hK : K = 0
    · subst hK; simpa using abs_nonneg (lam * T)
    · have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
      have heq : lam * ((K : ℝ) * (T / (K : ℝ))) = lam * T := by field_simp [hK']
      rw [heq]
      exact le_abs_self (lam * T)
  have haK_pos : 0 ≤ a K := (Real.exp_pos _).le
  rcases le_total 0 (lam * (T / (K : ℝ))) with hnonneg | hnonpos
  · have hmono : ∀ j : ℕ, a j ≤ a (j + 1) := by
      intro j
      dsimp [a]
      apply Real.exp_le_exp.mpr
      have hle : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
      have := mul_le_mul_of_nonneg_right hle hnonneg
      linarith
    have habs : ∀ j : ℕ, |a (j + 1) - a j| = a (j + 1) - a j := fun j ↦
      abs_of_nonneg (sub_nonneg.mpr (hmono j))
    simp_rw [habs, Finset.sum_range_sub a K, ha0]
    linarith
  · have hanti : ∀ j : ℕ, a (j + 1) ≤ a j := by
      intro j
      dsimp [a]
      apply Real.exp_le_exp.mpr
      have hle : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
      have := mul_le_mul_of_nonpos_right hle hnonpos
      linarith
    have habs : ∀ j : ℕ, |a (j + 1) - a j| = a j - a (j + 1) := by
      intro j
      rw [← abs_neg, neg_sub]
      exact abs_of_nonneg (sub_nonneg.mpr (hanti j))
    have htele : (∑ j ∈ Finset.range K, (a j - a (j + 1))) = a 0 - a K := by
      have h := Finset.sum_range_sub a K
      have : (∑ j ∈ Finset.range K, (a j - a (j + 1))) =
          - ∑ j ∈ Finset.range K, (a (j + 1) - a j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    simp_rw [habs, htele, ha0]
    linarith [Real.exp_pos |lam * T|]

/-- **Abel summation-by-parts limit lemma**: if a real sequence $e : \mathbb{N} \to \mathbb{R}$
has Cesàro mean tending to $0$, then the triangular weighted averages
$\frac{1}{K}\sum_{j=0}^{K-1} x(j T / K) e_j$ also converge to $0$ as $K \to \infty$. -/
theorem tendsto_cesaro_linearTraj_mul_of_cesaro_zero
    {e : ℕ → ℝ}
    (he : Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, e j) / (n : ℝ)) atTop (𝓝 0))
    (x₀ lam T : ℝ) :
    Tendsto
      (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, linearTraj x₀ lam ((j : ℝ) * (T / K)) * e j)
      atTop
      (𝓝 0) := by
  let S : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, e j
  let M : ℝ := (|x₀| + 1) * (2 * Real.exp |lam * T| + 1)
  have hM : 0 < M := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (2 * M)
  have hδ : 0 < δ := div_pos hε (mul_pos zero_lt_two hM)
  rw [Metric.tendsto_nhds] at he
  obtain ⟨N, hN⟩ := eventually_atTop.mp (he δ hδ)
  let C : ℝ := ∑ n ∈ Finset.range N, |S n|
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hS_bound : ∀ n : ℕ, |S n| ≤ C + δ * (n : ℝ) := by
    intro n
    by_cases hn : n < N
    · have hle : |S n| ≤ C :=
        Finset.single_le_sum (fun i _ ↦ abs_nonneg (S i)) (Finset.mem_range.mpr hn)
      have hdn : 0 ≤ δ * (n : ℝ) := by positivity
      linarith
    · push Not at hn
      have hdist := hN n hn
      rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast] at hdist
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
      · simp [S, hC_nonneg]
      · have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hlt : |S n| < δ * (n : ℝ) := (div_lt_iff₀ hn').mp hdist
        linarith
  have hCK : Tendsto (fun K : ℕ ↦ (M * C) * (K : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (M * C)
  rw [Metric.tendsto_nhds] at hCK
  filter_upwards [eventually_gt_atTop 0, hCK (ε / 2) (half_pos hε)] with K hK hCK_lt
  rw [Real.dist_eq, sub_zero] at hCK_lt ⊢
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let a : ℕ → ℝ := fun j ↦ Real.exp (lam * ((j : ℝ) * (T / (K : ℝ))))
  have hlin :
      (∑ j ∈ Finset.range K, linearTraj x₀ lam ((j : ℝ) * (T / (K : ℝ))) * e j) =
        x₀ * ∑ j ∈ Finset.range K, a j * e j := by
    unfold linearTraj
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlin, ← mul_assoc, abs_mul, abs_mul, abs_inv, Nat.abs_cast,
    sum_range_mul_eq_sub_sum_diff a e K]
  have haK : |a K| ≤ Real.exp |lam * T| := by
    dsimp [a]
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have heq : lam * ((K : ℝ) * (T / (K : ℝ))) = lam * T := by field_simp [hK_pos.ne']
    rw [heq]
    exact le_abs_self (lam * T)
  have hSK : |S K| ≤ C + δ * (K : ℝ) := hS_bound K
  have hSj : ∀ j ∈ Finset.range K, |S (j + 1)| ≤ C + δ * (K : ℝ) := by
    intro j hj
    have hjK : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    calc
      |S (j + 1)| ≤ C + δ * ((j + 1 : ℕ) : ℝ) := hS_bound (j + 1)
      _ ≤ C + δ * (K : ℝ) := by gcongr
  have hsum_bound :
      |a K * S K - ∑ j ∈ Finset.range K, (a (j + 1) - a j) * S (j + 1)| ≤
        (2 * Real.exp |lam * T| + 1) * (C + δ * (K : ℝ)) := by
    calc
      |a K * S K - ∑ j ∈ Finset.range K, (a (j + 1) - a j) * S (j + 1)|
        ≤ |a K * S K| + |∑ j ∈ Finset.range K, (a (j + 1) - a j) * S (j + 1)| := abs_sub _ _
      _ ≤ |a K| * |S K| + ∑ j ∈ Finset.range K, |(a (j + 1) - a j) * S (j + 1)| := by
          rw [abs_mul]; gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ = |a K| * |S K| + ∑ j ∈ Finset.range K, |a (j + 1) - a j| * |S (j + 1)| := by
          simp_rw [abs_mul]
      _ ≤ Real.exp |lam * T| * (C + δ * (K : ℝ)) +
            ∑ j ∈ Finset.range K, |a (j + 1) - a j| * (C + δ * (K : ℝ)) := by
          gcongr with j hj; exact hSj j hj
      _ = (Real.exp |lam * T| + ∑ j ∈ Finset.range K, |a (j + 1) - a j|) *
            (C + δ * (K : ℝ)) := by rw [← Finset.sum_mul]; ring
      _ ≤ (Real.exp |lam * T| + (Real.exp |lam * T| + 1)) * (C + δ * (K : ℝ)) := by
          have hCδ : 0 ≤ C + δ * (K : ℝ) := by positivity
          have htv := sum_abs_exp_step_sub_le lam T K
          nlinarith
      _ = (2 * Real.exp |lam * T| + 1) * (C + δ * (K : ℝ)) := by ring
  have htot :
      (K : ℝ)⁻¹ * |x₀| * |a K * S K - ∑ j ∈ Finset.range K, (a (j + 1) - a j) * S (j + 1)| ≤
        M * (C * (K : ℝ)⁻¹) + M * δ := by
    calc
      (K : ℝ)⁻¹ * |x₀| * |a K * S K - ∑ j ∈ Finset.range K, (a (j + 1) - a j) * S (j + 1)|
        ≤ (K : ℝ)⁻¹ * (|x₀| + 1) *
            ((2 * Real.exp |lam * T| + 1) * (C + δ * (K : ℝ))) := by
          have h1 : |x₀| ≤ |x₀| + 1 := le_add_of_nonneg_right zero_le_one
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hK_pos.le)) hsum_bound
            (abs_nonneg _) (by positivity)
      _ = M * (C * (K : ℝ)⁻¹) + M * δ := by dsimp [M]; field_simp [hK_pos.ne']
  have hMδ : M * δ = ε / 2 := by dsimp [δ]; field_simp [hM.ne']
  have hCK_le : M * (C * (K : ℝ)⁻¹) < ε / 2 := by
    calc
      M * (C * (K : ℝ)⁻¹) = (M * C) * (K : ℝ)⁻¹ := by ring
      _ ≤ |(M * C) * (K : ℝ)⁻¹| := le_abs_self _
      _ < ε / 2 := hCK_lt
  linarith

/-- Shifted Cesàro mean helper: if $\frac{1}{n}\sum_{j=0}^{n-1} e_j \to 0$, then
$\frac{1}{n}\sum_{j=0}^{n-1} e_{j+1} \to 0$. -/
theorem tendsto_cesaro_shift_of_cesaro_zero {e : ℕ → ℝ}
    (he : Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, e j) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, e (j + 1)) / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range (n + 1), e j) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 0) :=
    he.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) := by
    have hcongr :
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) =ᶠ[atTop] fun n : ℕ ↦ 1 + (n : ℝ)⁻¹ := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      push_cast
      field_simp [hn']
    exact (tendsto_const_nhds.add
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr' hcongr.symm
  have h0 : Tendsto (fun n : ℕ ↦ e 0 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (e 0)
  have hcomb := (h1.mul hratio).sub h0
  simp only [zero_mul, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n _
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_range_succ' e n]
  field_simp [hn1]
  ring

/-! ### 4. Lag-1 Sample Autocovariance SLLN & Sample-Path Limit Helpers -/

/-- Decomposition of $\sum_{j=0}^{K-1} a_j$ into even indices $j = 2m$ and odd indices
$j = 2m + 1$. -/
private theorem sum_range_split_even_odd (a : ℕ → ℝ) (K : ℕ) :
    (∑ j ∈ Finset.range K, a j) =
      (∑ m ∈ Finset.range ((K + 1) / 2), a (2 * m)) +
        (∑ m ∈ Finset.range (K / 2), a (2 * m + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' K with ⟨m, rfl | rfl⟩
    · have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have h2 : (2 * m + 1) / 2 = m := by omega
      have h3 : (2 * m) / 2 = m := by omega
      rw [h1, h2, h3, Finset.sum_range_succ]
      ring
    · have h1 : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
      have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have h3 : (2 * m + 1) / 2 = m := by omega
      rw [h1, h2, h3, Finset.sum_range_succ (fun k ↦ a (2 * k + 1)) m]
      ring

/-- If both the even-index and odd-index Cesàro means of $a : \mathbb{N} \to \mathbb{R}$
converge to $0$, then the full Cesàro mean $\frac{1}{K}\sum_{j=0}^{K-1} a_j$ converges to $0$. -/
private theorem tendsto_cesaro_of_even_odd_zero {a : ℕ → ℝ}
    (heven : Tendsto (fun M : ℕ ↦ (∑ m ∈ Finset.range M, a (2 * m)) / (M : ℝ)) atTop (𝓝 0))
    (hodd : Tendsto (fun M : ℕ ↦ (∑ m ∈ Finset.range M, a (2 * m + 1)) / (M : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, a j) atTop (𝓝 0) := by
  have hdiv1 : Tendsto (fun K : ℕ ↦ (K + 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun K hK ↦ by omega⟩
  have hdiv2 : Tendsto (fun K : ℕ ↦ K / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun K hK ↦ by omega⟩
  have h1 : Tendsto
      (fun K : ℕ ↦ |(∑ m ∈ Finset.range ((K + 1) / 2), a (2 * m)) / (((K + 1) / 2 : ℕ) : ℝ)|)
      atTop (𝓝 0) := by simpa using (heven.comp hdiv1).abs
  have h2 : Tendsto
      (fun K : ℕ ↦ |(∑ m ∈ Finset.range (K / 2), a (2 * m + 1)) / ((K / 2 : ℕ) : ℝ)|)
      atTop (𝓝 0) := by simpa using (hodd.comp hdiv2).abs
  have hadd : Tendsto
      (fun K : ℕ ↦
        |(∑ m ∈ Finset.range ((K + 1) / 2), a (2 * m)) / (((K + 1) / 2 : ℕ) : ℝ)| +
          |(∑ m ∈ Finset.range (K / 2), a (2 * m + 1)) / ((K / 2 : ℕ) : ℝ)|)
      atTop (𝓝 0) := by simpa using h1.add h2
  have habs : Tendsto (fun K : ℕ ↦ |(K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, a j|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hadd
    filter_upwards [eventually_ge_atTop 2] with K hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hM1_pos : (0 : ℝ) < (((K + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < (K + 1) / 2 by omega)
    have hM2_pos : (0 : ℝ) < ((K / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < K / 2 by omega)
    have hM1_le : (((K + 1) / 2 : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (show (K + 1) / 2 ≤ K by omega)
    have hM2_le : ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (show K / 2 ≤ K by omega)
    have hinv1 : (K : ℝ)⁻¹ ≤ (((K + 1) / 2 : ℕ) : ℝ)⁻¹ := inv_anti₀ hM1_pos hM1_le
    have hinv2 : (K : ℝ)⁻¹ ≤ ((K / 2 : ℕ) : ℝ)⁻¹ := inv_anti₀ hM2_pos hM2_le
    rw [sum_range_split_even_odd a K, mul_add]
    calc
      |(K : ℝ)⁻¹ * (∑ m ∈ Finset.range ((K + 1) / 2), a (2 * m)) +
          (K : ℝ)⁻¹ * (∑ m ∈ Finset.range (K / 2), a (2 * m + 1))|
        ≤ |(K : ℝ)⁻¹ * ∑ m ∈ Finset.range ((K + 1) / 2), a (2 * m)| +
            |(K : ℝ)⁻¹ * ∑ m ∈ Finset.range (K / 2), a (2 * m + 1)| := abs_add_le _ _
      _ = (K : ℝ)⁻¹ * |∑ m ∈ Finset.range ((K + 1) / 2), a (2 * m)| +
            (K : ℝ)⁻¹ * |∑ m ∈ Finset.range (K / 2), a (2 * m + 1)| := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hK_pos)]
      _ ≤ (((K + 1) / 2 : ℕ) : ℝ)⁻¹ * |∑ m ∈ Finset.range ((K + 1) / 2), a (2 * m)| +
            ((K / 2 : ℕ) : ℝ)⁻¹ * |∑ m ∈ Finset.range (K / 2), a (2 * m + 1)| := by gcongr
      _ = |(∑ m ∈ Finset.range ((K + 1) / 2), a (2 * m)) / (((K + 1) / 2 : ℕ) : ℝ)| +
            |(∑ m ∈ Finset.range (K / 2), a (2 * m + 1)) / ((K / 2 : ℕ) : ℝ)| := by
          rw [abs_div, abs_div, abs_of_pos hM1_pos, abs_of_pos hM2_pos,
            div_eq_inv_mul, div_eq_inv_mul]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using habs)

/-- Strong Law of Large Numbers for disjoint adjacent even-index products
$U_m = \varepsilon_{2m}\varepsilon_{2m+1}$ of an i.i.d. zero-mean integrable sequence. -/
private theorem strong_law_even_pair_products
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ε : ℕ → Ω → ℝ}
    (hindep : iIndepFun ε μ) (hident : ∀ i, IdentDistrib (ε i) (ε 0) μ μ)
    (hint₀ : Integrable (ε 0) μ) (hmean : ∫ ω, ε 0 ω ∂μ = 0) :
    ∀ᵐ ω ∂μ,
      Tendsto
        (fun M : ℕ ↦ (∑ m ∈ Finset.range M, ε (2 * m) ω * ε (2 * m + 1) ω) / (M : ℝ))
        atTop (𝓝 0) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let U : ℕ → Ω → ℝ := fun m ω ↦ ε (2 * m) ω * ε (2 * m + 1) ω
  have hmeas : ∀ i, AEMeasurable (ε i) μ := fun i ↦ (hident i).aemeasurable_fst
  have hint1 : Integrable (ε 1) μ := (hident 1).symm.integrable_snd hint₀
  have hind01 : ε 0 ⟂ᵢ[μ] ε 1 := hindep.indepFun (by decide)
  have hintU0 : Integrable (U 0) μ := hind01.integrable_mul hint₀ hint1
  have hindepU : Pairwise ((· ⟂ᵢ[μ] ·) on U) := fun m n hmn ↦
    hindep.indepFun_mul_mul₀ hmeas (2 * m) (2 * m + 1) (2 * n) (2 * n + 1)
      (by omega) (by omega) (by omega) (by omega)
  have hidentU : ∀ m, IdentDistrib (U m) (U 0) μ μ := fun m ↦
    (IdentDistrib.prodMk (hident (2 * m)) ((hident (2 * m + 1)).trans (hident 1).symm)
      (hindep.indepFun (by omega)) hind01).comp measurable_mul
  have hmeanU0 : ∫ ω, U 0 ω ∂μ = 0 := by
    change ∫ ω, ε 0 ω * ε 1 ω ∂μ = 0
    rw [hind01.integral_fun_mul_eq_mul_integral
      hint₀.aestronglyMeasurable hint1.aestronglyMeasurable, hmean, zero_mul]
  have hslln := strong_law_ae_real U hintU0 hindepU hidentU
  rwa [hmeanU0] at hslln

/-- **Lag-1 sample autocovariance Strong Law of Large Numbers**: for any mutually independent
identically distributed zero-mean random variables $\varepsilon_k$ in $L^2(\mu)$,
$\frac{1}{K}\sum_{j=0}^{K-1} \varepsilon_j \varepsilon_{j+1} \to 0$ almost surely. -/
theorem strong_law_lag_one_autocovariance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ε : ℕ → Ω → ℝ}
    (hindep : iIndepFun ε μ) (hident : ∀ i, IdentDistrib (ε i) (ε 0) μ μ)
    (hLp : MemLp (ε 0) 2 μ) (hmean : ∫ ω, ε 0 ω ∂μ = 0) :
    ∀ᵐ ω ∂μ,
      Tendsto
        (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, ε j ω * ε (j + 1) ω)
        atTop (𝓝 0) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hint₀ : Integrable (ε 0) μ := hLp.integrable one_le_two
  have heven := strong_law_even_pair_products hindep hident hint₀ hmean
  have hindep_shift : iIndepFun (fun i ↦ ε (i + 1)) μ :=
    hindep.precomp (g := fun i ↦ i + 1) (fun _ _ h ↦ Nat.succ.inj h)
  have hident_shift : ∀ i, IdentDistrib (ε (i + 1)) (ε (0 + 1)) μ μ :=
    fun i ↦ (hident (i + 1)).trans (hident 1).symm
  have hint_shift : Integrable (ε (0 + 1)) μ := (hident 1).symm.integrable_snd hint₀
  have hmean_shift : ∫ ω, ε (0 + 1) ω ∂μ = 0 := by rw [(hident 1).integral_eq, hmean]
  have hodd := strong_law_even_pair_products hindep_shift hident_shift hint_shift hmean_shift
  filter_upwards [heven, hodd] with ω hω_even hω_odd
  exact tendsto_cesaro_of_even_odd_zero (a := fun j ↦ ε j ω * ε (j + 1) ω) hω_even hω_odd

/-- Almost-sure SLLN properties for the standardized noise sequence
$E_j(\omega) = \sigma^{-1} \varepsilon_j(\omega)$:
1. Cesàro mean $\frac{1}{K}\sum_{j=0}^{K-1} E_j \to 0$,
2. Empirical second moment $\frac{1}{K}\sum_{j=0}^{K-1} E_j^2 \to 1$,
3. Empirical lag-1 autocovariance $\frac{1}{K}\sum_{j=0}^{K-1} E_j E_{j+1} \to 0$. -/
theorem ae_stdNoise_strong_laws
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ε : ℕ → Ω → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hindep : iIndepFun ε μ) (hident : ∀ i, IdentDistrib (ε i) (ε 0) μ μ)
    (hLp : MemLp (ε 0) 2 μ) (hmean : ∫ ω, ε 0 ω ∂μ = 0)
    (hvar : ∫ ω, (ε 0 ω) ^ 2 ∂μ = σ ^ 2) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun K : ℕ ↦ (∑ j ∈ Finset.range K, stdNoise σ (ε · ω) j) / (K : ℝ))
        atTop (𝓝 0) ∧
      Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, (stdNoise σ (ε · ω) j) ^ 2)
        atTop (𝓝 1) ∧
      Tendsto
        (fun K : ℕ ↦
          (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, stdNoise σ (ε · ω) j * stdNoise σ (ε · ω) (j + 1))
        atTop (𝓝 0) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hint₀ : Integrable (ε 0) μ := hLp.integrable one_le_two
  have h1_raw := strong_law_ae_real ε hint₀ (fun i j hij ↦ hindep.indepFun hij) hident
  rw [hmean] at h1_raw
  let ε_sq : ℕ → Ω → ℝ := fun i ↦ (fun x : ℝ ↦ x ^ 2) ∘ ε i
  have hint_sq : Integrable (ε_sq 0) μ := by
    have hmul : Integrable (ε 0 * ε 0) μ := hLp.integrable_mul hLp
    exact hmul.congr (Eventually.of_forall fun ω ↦ by simp [ε_sq, sq])
  have hindep_sq : Pairwise ((· ⟂ᵢ[μ] ·) on ε_sq) :=
    fun i j hij ↦ (hindep.indepFun hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hident_sq : ∀ i, IdentDistrib (ε_sq i) (ε_sq 0) μ μ := fun i ↦ (hident i).sq
  have h2_raw := strong_law_ae_real ε_sq hint_sq hindep_sq hident_sq
  have hvar' : ∫ ω, ε_sq 0 ω ∂μ = σ ^ 2 := hvar
  rw [hvar'] at h2_raw
  have h3_raw := strong_law_lag_one_autocovariance hindep hident hLp hmean
  filter_upwards [h1_raw, h2_raw, h3_raw] with ω hω1 hω2 hω3
  refine ⟨?_, ?_, ?_⟩
  · have hmul := hω1.const_mul σ⁻¹
    simp only [mul_zero] at hmul
    exact hmul.congr fun K ↦ by simp only [stdNoise, ← Finset.mul_sum, mul_div_assoc]
  · have hmul := hω2.const_mul (σ ^ 2)⁻¹
    rw [inv_mul_cancel₀ (sq_pos_of_pos hσ).ne'] at hmul
    refine hmul.congr fun K ↦ ?_
    have hsum :
        (∑ j ∈ Finset.range K, (stdNoise σ (ε · ω) j) ^ 2) =
          (σ ^ 2)⁻¹ * ∑ j ∈ Finset.range K, ε_sq j ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [stdNoise, ε_sq, Function.comp_apply]
      ring
    rw [hsum]
    ring
  · have hmul := hω3.const_mul (σ ^ 2)⁻¹
    simp only [mul_zero] at hmul
    refine hmul.congr fun K ↦ ?_
    have hsum :
        (∑ j ∈ Finset.range K, stdNoise σ (ε · ω) j * stdNoise σ (ε · ω) (j + 1)) =
          (σ ^ 2)⁻¹ * ∑ j ∈ Finset.range K, ε j ω * ε (j + 1) ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by unfold stdNoise; ring
    rw [hsum]
    ring

/-- Sample-path limit for the scaled denominator
$\frac{1}{K}\|\bm{Y}_K(\lambda T / K)\|_2^2 \to
x_0^2 \frac{e^{2\lambda T} - 1}{2\lambda T} + \sigma^2$. -/
theorem tendsto_inv_mul_strongObsNormSq
    (x₀ : ℝ) {lam T : ℝ} (σ : ℝ) {E : ℕ → ℝ} (hlam : lam ≠ 0) (hT : T ≠ 0)
    (hE_mean : Tendsto (fun K : ℕ ↦ (∑ j ∈ Finset.range K, E j) / (K : ℝ)) atTop (𝓝 0))
    (hE_sq : Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, (E j) ^ 2) atTop (𝓝 1)) :
    Tendsto
      (fun K : ℕ ↦ (K : ℝ)⁻¹ * strongObsNormSq x₀ lam (T / (K : ℝ)) σ E K)
      atTop
      (𝓝 (x₀ ^ 2 * (Real.exp (2 * lam * T) - 1) / (2 * lam * T) + σ ^ 2)) := by
  have h1 := tendsto_inv_mul_sum_linearTraj_sq x₀ hlam hT
  have h2 := (tendsto_cesaro_linearTraj_mul_of_cesaro_zero hE_mean x₀ lam T).const_mul (2 * σ)
  simp only [mul_zero] at h2
  have h3 := hE_sq.const_mul (σ ^ 2)
  simp only [mul_one] at h3
  have hcomb := (h1.add h2).add h3
  simp only [add_zero] at hcomb
  refine hcomb.congr fun K ↦ ?_
  unfold strongObsNormSq
  have hpoint : ∀ j : ℕ,
      (linearTraj x₀ lam ((j : ℝ) * (T / (K : ℝ))) + σ * E j) ^ 2 =
        (linearTraj x₀ lam ((j : ℝ) * (T / (K : ℝ)))) ^ 2 +
          2 * σ * (linearTraj x₀ lam ((j : ℝ) * (T / (K : ℝ))) * E j) +
          σ ^ 2 * (E j) ^ 2 := fun _ ↦ by ring
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Sample-path limit for the scaled numerator cross term
$\frac{1}{K} G_K(\lambda T / K) \to -\sigma$. -/
theorem tendsto_inv_mul_strongNoiseCrossTerm
    (x₀ lam T σ : ℝ) {E : ℕ → ℝ}
    (hE_mean : Tendsto (fun K : ℕ ↦ (∑ j ∈ Finset.range K, E j) / (K : ℝ)) atTop (𝓝 0))
    (hE_sq : Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, (E j) ^ 2) atTop (𝓝 1))
    (hE_lag :
      Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, E j * E (j + 1)) atTop (𝓝 0)) :
    Tendsto
      (fun K : ℕ ↦ (K : ℝ)⁻¹ * strongNoiseCrossTerm x₀ lam (T / (K : ℝ)) σ E K)
      atTop
      (𝓝 (- σ)) := by
  have hE_shift := tendsto_cesaro_shift_of_cesaro_zero hE_mean
  have hP1 := tendsto_cesaro_linearTraj_mul_of_cesaro_zero hE_shift x₀ lam T
  have hP0 := tendsto_cesaro_linearTraj_mul_of_cesaro_zero hE_mean x₀ lam T
  have hexp : Tendsto (fun K : ℕ ↦ Real.exp (lam * (T / (K : ℝ)))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun K : ℕ ↦ lam * (T / (K : ℝ))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_assoc] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (lam * T)
    simpa using h0.rexp
  have hcomb :=
    ((hP1.sub (hexp.mul hP0)).add (hE_lag.const_mul σ)).sub ((hexp.mul hE_sq).const_mul σ)
  have hlim : (0 - 1 * 0 + σ * 0) - σ * (1 * 1) = - σ := by ring
  rw [hlim] at hcomb
  refine hcomb.congr fun K ↦ ?_
  unfold strongNoiseCrossTerm
  have hpoint : ∀ j : ℕ,
      (linearTraj x₀ lam ((j : ℝ) * (T / (K : ℝ))) + σ * E j) *
        (E (j + 1) - Real.exp (lam * (T / (K : ℝ))) * E j) =
      (linearTraj x₀ lam ((j : ℝ) * (T / (K : ℝ))) * E (j + 1) +
        -(Real.exp (lam * (T / (K : ℝ))) *
          (linearTraj x₀ lam ((j : ℝ) * (T / (K : ℝ))) * E j))) +
        (σ * (E j * E (j + 1)) +
          -(σ * Real.exp (lam * (T / (K : ℝ))) * (E j) ^ 2)) := fun _ ↦ by ring
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-! ### 5. True vs Printed Limit Expressions & Source Discrepancy Counterexample -/

/-- The true almost-sure asymptotic scaled bias limit
$-\frac{\sigma^2}{x_0^2 \frac{e^{2\lambda T} - 1}{2\lambda T} + \sigma^2}$
of the 1D strong-form optimal estimator. -/
def strongLimitTrue (x₀ lam T σ : ℝ) : ℝ :=
  - σ ^ 2 / (x₀ ^ 2 * (Real.exp (2 * lam * T) - 1) / (2 * lam * T) + σ ^ 2)

theorem strongLimitTrue_def (x₀ lam T σ : ℝ) :
    strongLimitTrue x₀ lam T σ =
      - σ ^ 2 / (x₀ ^ 2 * (Real.exp (2 * lam * T) - 1) / (2 * lam * T) + σ ^ 2) := by rfl

/-- The literal printed expression
$-\frac{\sigma^2}{x_0^2 \frac{e^{\lambda T} - 1}{2\lambda T} + \sigma^2}$
omitting the factor of $2$ in the exponent $e^{2\lambda T} - 1$. -/
def strongLimitPrinted (x₀ lam T σ : ℝ) : ℝ :=
  - σ ^ 2 / (x₀ ^ 2 * (Real.exp (lam * T) - 1) / (2 * lam * T) + σ ^ 2)

theorem strongLimitPrinted_def (x₀ lam T σ : ℝ) :
    strongLimitPrinted x₀ lam T σ =
      - σ ^ 2 / (x₀ ^ 2 * (Real.exp (lam * T) - 1) / (2 * lam * T) + σ ^ 2) := by rfl

/-- For any nonzero $u \in \mathbb{R}$, the ratio $\frac{e^u - 1}{u}$ is strictly positive. -/
theorem exp_sub_one_div_pos {u : ℝ} (hu : u ≠ 0) :
    0 < (Real.exp u - 1) / u := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hneg)) hneg
  · exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)) hpos

theorem strongLimitTrue_denom_pos (x₀ : ℝ) {lam T σ : ℝ}
    (hlam : lam ≠ 0) (hT : 0 < T) (hσ : 0 < σ) :
    0 < x₀ ^ 2 * (Real.exp (2 * lam * T) - 1) / (2 * lam * T) + σ ^ 2 := by
  have hu : 2 * lam * T ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hlam) hT.ne'
  have h1 : 0 ≤ x₀ ^ 2 * ((Real.exp (2 * lam * T) - 1) / (2 * lam * T)) :=
    mul_nonneg (sq_nonneg x₀) (exp_sub_one_div_pos hu).le
  rw [mul_div_assoc]
  linarith [sq_pos_of_pos hσ]

theorem strongLimitTrue_neg (x₀ : ℝ) {lam T σ : ℝ}
    (hlam : lam ≠ 0) (hT : 0 < T) (hσ : 0 < σ) :
    strongLimitTrue x₀ lam T σ < 0 := by
  unfold strongLimitTrue
  rw [neg_div, neg_lt_zero]
  exact div_pos (sq_pos_of_pos hσ) (strongLimitTrue_denom_pos x₀ hlam hT hσ)

/-- For all non-degenerate parameters $x_0 \ne 0$, $\lambda \ne 0$, $T > 0$, $\sigma > 0$,
the true limit `strongLimitTrue x₀ lam T σ` and the literal printed expression
`strongLimitPrinted x₀ lam T σ` are strictly unequal. -/
theorem strongLimitTrue_ne_strongLimitPrinted {x₀ lam T σ : ℝ}
    (hx₀ : x₀ ≠ 0) (hlam : lam ≠ 0) (hT : 0 < T) (hσ : 0 < σ) :
    strongLimitTrue x₀ lam T σ ≠ strongLimitPrinted x₀ lam T σ := by
  unfold strongLimitTrue strongLimitPrinted
  have hD1 : 0 < x₀ ^ 2 * (Real.exp (2 * lam * T) - 1) / (2 * lam * T) + σ ^ 2 :=
    strongLimitTrue_denom_pos x₀ hlam hT hσ
  have hD2 : 0 < x₀ ^ 2 * (Real.exp (lam * T) - 1) / (2 * lam * T) + σ ^ 2 := by
    have hu : lam * T ≠ 0 := mul_ne_zero hlam hT.ne'
    have hpos : 0 < (Real.exp (lam * T) - 1) / (2 * lam * T) := by
      have : (Real.exp (lam * T) - 1) / (2 * lam * T) =
          ((Real.exp (lam * T) - 1) / (lam * T)) / 2 := by ring
      rw [this]
      exact half_pos (exp_sub_one_div_pos hu)
    have hnonneg : 0 ≤ x₀ ^ 2 * ((Real.exp (lam * T) - 1) / (2 * lam * T)) :=
      mul_nonneg (sq_nonneg x₀) hpos.le
    rw [mul_div_assoc]
    linarith [sq_pos_of_pos hσ]
  intro heq
  have hnum : - σ ^ 2 ≠ 0 := neg_ne_zero.mpr (sq_pos_of_pos hσ).ne'
  have hden_eq :
      x₀ ^ 2 * (Real.exp (2 * lam * T) - 1) / (2 * lam * T) + σ ^ 2 =
        x₀ ^ 2 * (Real.exp (lam * T) - 1) / (2 * lam * T) + σ ^ 2 := by
    have h1 := (div_eq_div_iff hD1.ne' hD2.ne').mp heq
    exact (mul_left_cancel₀ hnum h1).symm
  have h2lamT : 2 * lam * T ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hlam) hT.ne'
  have hx₀2 : x₀ ^ 2 ≠ 0 := pow_ne_zero 2 hx₀
  have hexp_eq : Real.exp (2 * lam * T) = Real.exp (lam * T) := by
    have hsub : x₀ ^ 2 * (Real.exp (2 * lam * T) - 1) / (2 * lam * T) =
        x₀ ^ 2 * (Real.exp (lam * T) - 1) / (2 * lam * T) := by linarith
    have hmul := congr_arg (· * (2 * lam * T)) hsub
    simp only [div_mul_cancel₀ _ h2lamT] at hmul
    have hcancel := mul_left_cancel₀ hx₀2 hmul
    linarith
  have harg_eq : 2 * lam * T = lam * T := Real.exp_injective hexp_eq
  have : lam * T = 0 := by linarith
  exact mul_ne_zero hlam hT.ne' this

/-- Concrete numerical counterexample at $x_0 = 1$, $\lambda = 1$, $T = 1$, $\sigma = 1$
witnessing `strongLimitTrue 1 1 1 1 ≠ strongLimitPrinted 1 1 1 1`. -/
theorem strongLimitTrue_ne_strongLimitPrinted_counterexample :
    strongLimitTrue 1 1 1 1 ≠ strongLimitPrinted 1 1 1 1 :=
  strongLimitTrue_ne_strongLimitPrinted one_ne_zero one_ne_zero zero_lt_one zero_lt_one

end Papers.arxiv_2604_02601
