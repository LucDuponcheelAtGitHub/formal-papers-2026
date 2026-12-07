module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noel Thomas, "No Subspace to Track:
   Non-Identifiability and Optimizer State in Low-Rank Training", arXiv:2607.05872 (v2),
   https://arxiv.org/abs/2607.05872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2607_05872.SubspaceGeometry

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.Compact

/-!
# Forgetting-Factor Bias-Variance Tradeoff and Interior-Optimum Threshold

Single-coordinate exponential moving average (EMA) bias-variance decomposition under periodic
target resets, component monotonicity, strict convexity on `[0, 1]`, sharp interior-minimizer
threshold, pre-saturation refresh-interval shift, rare-reset asymptotics, and boundary and
small-interval counterexamples from Noel Thomas, *No Subspace to Track: Non-Identifiability and
Optimizer State in Low-Rank Training* (`arXiv:2607.05872v2`).

## Main declarations
- `Papers.«arxiv-2607.05872».emaStep`, `Papers.«arxiv-2607.05872».emaRollout`,
  `Papers.«arxiv-2607.05872».emaRollout_sub_const`
- `Papers.«arxiv-2607.05872».forgettingNoiseTerm`, `Papers.«arxiv-2607.05872».forgettingLagTerm`,
  `Papers.«arxiv-2607.05872».forgettingMSE`,
  `Papers.«arxiv-2607.05872».mean_integral_emaRollout_sub_sq_eq_forgettingMSE`
- `Papers.«arxiv-2607.05872».strictAntiOn_forgettingNoiseTerm`,
  `Papers.«arxiv-2607.05872».strictMonoOn_forgettingLagTerm`,
  `Papers.«arxiv-2607.05872».no_reset_unique_minimizer`,
  `Papers.«arxiv-2607.05872».forgettingLagTerm_le_div_clock`,
  `Papers.«arxiv-2607.05872».tendsto_forgettingLagTerm_atTop`
- `Papers.«arxiv-2607.05872».forgettingLagDeriv`, `Papers.«arxiv-2607.05872».forgettingMSEDeriv`,
  `Papers.«arxiv-2607.05872».strictConvexOn_forgettingMSE`,
  `Papers.«arxiv-2607.05872».optimalBeta2`, `Papers.«arxiv-2607.05872».optimalBeta2_mem_Ioo_iff`,
  `Papers.«arxiv-2607.05872».optimalBeta2_eq_one_iff`
- `Papers.«arxiv-2607.05872».optimalBeta2_lt_of_lagDeriv_gt`,
  `Papers.«arxiv-2607.05872».optimalBeta2_three_lt_ten`,
  `Papers.«arxiv-2607.05872».tendsto_optimalBeta2_atTop_one`,
  `Papers.«arxiv-2607.05872».counterexample_optimalBeta2_not_interior`,
  `Papers.«arxiv-2607.05872».counterexample_optimalBeta2_rebounds_for_small_T`

## Source correspondence
- `sections/appendix.tex`: Appendix H (`\label{app:forgetting}`, lines 372–416) and steady-state
  refresh-interval decomposition (`\label{eq:ff_mse}`, lines 392–396).
- `sections/remedies.tex`: memory-shortening discussion and full-rank causal control
  (`\label{sec:remedies:beta2}`, `\label{sec:staleness:val}`, lines 91–141).

## Formalization notes
In `arXiv:2607.05872v2` (`sections/remedies.tex`, line 103; `sections/appendix.tex`, lines 378 and
411), prose states without parameter bounds that under periodic resets (`deltaSq > 0`, `T ≥ 2`) the
minimizer `β₂⋆` on `[0, 1]` lies in `(0, 1)` and decreases as `T` shrinks:
1. Since `forgettingMSEDeriv sSq deltaSq T 1 = -sSq / 2 + (T - 1) * deltaSq`, interiority
   `optimalBeta2 sSq deltaSq T ∈ (0, 1)` holds iff `sSq / 2 < (T - 1) * deltaSq`; when
   `(T - 1) * deltaSq ≤ sSq / 2`, `optimalBeta2 sSq deltaSq T = 1`
   (`counterexample_optimalBeta2_not_interior` at `sSq = 16, deltaSq = 1, T = 5`).
2. In the small-`T` saturation regime, shrinking `T` toward `1` reduces the lag slope and causes
   the interior minimizer to rebound (`counterexample_optimalBeta2_rebounds_for_small_T`:
   `optimalBeta2 1 1 3 < 2 / 3 < optimalBeta2 1 1 2`), whereas pre-saturation downward shift holds
   under `optimalBeta2_lt_of_lagDeriv_gt` (`optimalBeta2_three_lt_ten`) and asymptotically via
   `tendsto_optimalBeta2_atTop_one`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2607_05872

/-! ### Single-coordinate EMA recursion, tracking noise, and post-jump lag -/

/-- Single-coordinate exponential moving average update `β * v + (1 - β) * x`. -/
def emaStep (β v x : ℝ) : ℝ := β * v + (1 - β) * x
lemma emaStep_def (β v x : ℝ) : emaStep β v x = β * v + (1 - β) * x := by unfold emaStep; rfl
@[simp] lemma emaStep_const_target (β lam₀ : ℝ) : emaStep β lam₀ lam₀ = lam₀ := by
  rw [emaStep_def]; ring

/-- Multi-step rollout of the single-coordinate exponential moving average from initial state `v₀`
under reading sequence `x : ℕ → ℝ`. -/
def emaRollout (β v₀ : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => v₀
  | k + 1 => emaStep β (emaRollout β v₀ x k) (x k)
lemma emaRollout_def (β v₀ : ℝ) (x : ℕ → ℝ) (k : ℕ) :
    emaRollout β v₀ x k = Nat.rec v₀ (fun j acc ↦ emaStep β acc (x j)) k := by
  induction k with | zero => rfl | succ j ih => simp [emaRollout, ih]
@[simp] lemma emaRollout_zero (β v₀ : ℝ) (x : ℕ → ℝ) : emaRollout β v₀ x 0 = v₀ := by
  unfold emaRollout; rfl
@[simp] lemma emaRollout_succ (β v₀ : ℝ) (x : ℕ → ℝ) (k : ℕ) :
    emaRollout β v₀ x (k + 1) = emaStep β (emaRollout β v₀ x k) (x k) := by simp [emaRollout]
/-- Exact finite-step decomposition of `emaRollout β v₀ x k - lam₀` into exponentially damped
initial bias and exponentially weighted reading deviations around `lam₀`. -/
theorem emaRollout_sub_const (β v₀ lam₀ : ℝ) (x : ℕ → ℝ) (k : ℕ) :
    emaRollout β v₀ x k - lam₀ =
      β ^ k * (v₀ - lam₀) + (1 - β) * ∑ j ∈ Finset.range k, β ^ (k - 1 - j) * (x j - lam₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [emaRollout_succ, emaStep_def, show β * emaRollout β v₀ x k + (1 - β) * x k - lam₀ =
      β * (emaRollout β v₀ x k - lam₀) + (1 - β) * (x k - lam₀) by ring, ih, Finset.sum_range_succ]
    have hsum : β * ∑ j ∈ Finset.range k, β ^ (k - 1 - j) * (x j - lam₀) =
        ∑ j ∈ Finset.range k, β ^ (k - j) * (x j - lam₀) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk := Finset.mem_range.mp hj
      rw [← mul_assoc, ← pow_succ', show k - 1 - j + 1 = k - j by omega]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, pow_succ]
    linear_combination (1 - β) * hsum

/-- Stationary tracking-noise variance `(1 - β) / (1 + β) * sSq` of an exponential moving average
driven by uncorrelated readings of variance `sSq`. -/
noncomputable def forgettingNoiseTerm (sSq β : ℝ) : ℝ := (1 - β) / (1 + β) * sSq
lemma forgettingNoiseTerm_def (sSq β : ℝ) :
    forgettingNoiseTerm sSq β = (1 - β) / (1 + β) * sSq := by unfold forgettingNoiseTerm; rfl
@[simp] lemma forgettingNoiseTerm_zero (sSq : ℝ) : forgettingNoiseTerm sSq 0 = sSq := by
  simp [forgettingNoiseTerm_def]
@[simp] lemma forgettingNoiseTerm_one (sSq : ℝ) : forgettingNoiseTerm sSq 1 = 0 := by
  simp [forgettingNoiseTerm_def]
@[simp] lemma forgettingNoiseTerm_zero_left (β : ℝ) : forgettingNoiseTerm 0 β = 0 := by
  simp [forgettingNoiseTerm_def]
private lemma geom_sum_sq_eq {β : ℝ} (hβ : β ^ 2 ≠ 1) (k : ℕ) :
    (∑ j ∈ Finset.range k, β ^ (2 * j)) = (1 - β ^ (2 * k)) / (1 - β ^ 2) := by
  rw [show (∑ j ∈ Finset.range k, β ^ (2 * j)) = ∑ j ∈ Finset.range k, (β ^ 2) ^ j from
    Finset.sum_congr rfl fun _ _ ↦ by rw [pow_mul], geom_sum_eq hβ, ← pow_mul]
  have hsub : β ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hβ
  field_simp [hsub, show 1 - β ^ 2 ≠ 0 by intro h; exact hsub (by linarith)]; ring
/-- Finite-horizon tracking-noise variance identity for `k` uncorrelated steps when `β ≠ ±1`. -/
theorem ema_noise_variance_sum_eq (sSq : ℝ) {β : ℝ} (hneg : β ≠ -1) (hpos : β ≠ 1) (k : ℕ) :
    (1 - β) ^ 2 * sSq * (∑ j ∈ Finset.range k, β ^ (2 * j)) =
      (1 - β) / (1 + β) * (1 - β ^ (2 * k)) * sSq := by
  have hsq : β ^ 2 ≠ 1 := fun h ↦ by rcases sq_eq_one_iff.mp h with rfl | rfl <;> contradiction
  rw [geom_sum_sq_eq hsq]
  field_simp [show 1 + β ≠ 0 from fun h ↦ hneg (by linarith), sub_ne_zero.mpr hsq.symm]; ring
/-- As `k → ∞` with `|β| < 1`, the finite-horizon tracking-noise variance converges to
`forgettingNoiseTerm sSq β = (1 - β) / (1 + β) * sSq`. -/
theorem tendsto_ema_noise_variance (sSq : ℝ) {β : ℝ} (hβ : |β| < 1) :
    Tendsto (fun k : ℕ ↦ (1 - β) ^ 2 * sSq * ∑ j ∈ Finset.range k, β ^ (2 * j))
      atTop (𝓝 (forgettingNoiseTerm sSq β)) := by
  have hlt := abs_lt.mp hβ
  simp_rw [ema_noise_variance_sum_eq sSq (by linarith) (by linarith)]
  have hpow : Tendsto (fun k : ℕ ↦ β ^ (2 * k)) atTop (𝓝 0) := by
    simpa [pow_mul] using tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg β)
      (by rw [← sq_abs]; nlinarith [abs_nonneg β])
  rw [forgettingNoiseTerm_def, show (1 - β) / (1 + β) * sSq =
    (1 - β) / (1 + β) * (1 - 0) * sSq by ring]
  exact ((tendsto_const_nhds.sub hpow).const_mul ((1 - β) / (1 + β))).mul_const sSq

/-- Post-jump lag mean-squared error `(deltaSq / T) * ∑_{k=0}^{T-1} β^{2k}` averaged across a
`T`-step refresh interval, defined as a polynomial in `β` smooth across `β = 1`. -/
noncomputable def forgettingLagTerm (deltaSq : ℝ) (T : ℕ) (β : ℝ) : ℝ :=
  (deltaSq / (T : ℝ)) * ∑ k : Fin T, β ^ (2 * k.1)
lemma forgettingLagTerm_def (deltaSq : ℝ) (T : ℕ) (β : ℝ) :
    forgettingLagTerm deltaSq T β = (deltaSq / (T : ℝ)) * ∑ k : Fin T, β ^ (2 * k.1) := by
  unfold forgettingLagTerm; rfl
@[simp] lemma forgettingLagTerm_zero_left (T : ℕ) (β : ℝ) : forgettingLagTerm 0 T β = 0 := by
  simp [forgettingLagTerm_def]
@[simp] lemma forgettingLagTerm_zero_steps (deltaSq β : ℝ) : forgettingLagTerm deltaSq 0 β = 0 := by
  simp [forgettingLagTerm_def]
@[simp] lemma forgettingLagTerm_one_step (deltaSq β : ℝ) :
    forgettingLagTerm deltaSq 1 β = deltaSq := by simp [forgettingLagTerm_def]
/-- At `β = 1` with `1 ≤ T`, the refresh-averaged lag equals the full jump mean-square `deltaSq`. -/
theorem forgettingLagTerm_at_one {T : ℕ} (hT : 1 ≤ T) (deltaSq : ℝ) :
    forgettingLagTerm deltaSq T 1 = deltaSq := by
  rw [forgettingLagTerm_def]; simp [div_mul_cancel₀ deltaSq (Nat.cast_pos.mpr hT).ne']

/-- Steady-state refresh-averaged per-coordinate mean-squared error
`forgettingNoiseTerm sSq β + forgettingLagTerm deltaSq T β`. -/
noncomputable def forgettingMSE (sSq deltaSq : ℝ) (T : ℕ) (β : ℝ) : ℝ :=
  forgettingNoiseTerm sSq β + forgettingLagTerm deltaSq T β
lemma forgettingMSE_def (sSq deltaSq : ℝ) (T : ℕ) (β : ℝ) :
    forgettingMSE sSq deltaSq T β = forgettingNoiseTerm sSq β + forgettingLagTerm deltaSq T β := by
  unfold forgettingMSE; rfl
@[simp] lemma forgettingMSE_zero_params (T : ℕ) (β : ℝ) : forgettingMSE 0 0 T β = 0 := by
  simp [forgettingMSE_def]
/-- At `β = 1` with `1 ≤ T`, `forgettingMSE sSq deltaSq T 1 = deltaSq`. -/
theorem forgettingMSE_at_one {T : ℕ} (hT : 1 ≤ T) (sSq deltaSq : ℝ) :
    forgettingMSE sSq deltaSq T 1 = deltaSq := by
  rw [forgettingMSE_def, forgettingNoiseTerm_one, zero_add, forgettingLagTerm_at_one hT]
/-- Closed-form geometric-series identity for `forgettingLagTerm` whenever `1 ≤ T` and `β^2 ≠ 1`. -/
theorem forgettingLagTerm_eq_div {T : ℕ} (hT : 1 ≤ T) (deltaSq : ℝ) {β : ℝ} (hβ : β ^ 2 ≠ 1) :
    forgettingLagTerm deltaSq T β = deltaSq * (1 - β ^ (2 * T)) / ((T : ℝ) * (1 - β ^ 2)) := by
  rw [forgettingLagTerm_def, Fin.sum_univ_eq_sum_range (fun k ↦ β ^ (2 * k)) T, geom_sum_sq_eq hβ]
  field_simp [(Nat.cast_pos.mpr hT).ne', sub_ne_zero.mpr hβ.symm]
/-- Exact agreement of `forgettingMSE` with the rational noise-plus-lag closed form for all
`1 ≤ T` and `β^2 ≠ 1` (in particular for every `β ∈ [0, 1)`). -/
theorem forgettingMSE_eq_ff_mse {T : ℕ} (hT : 1 ≤ T) (sSq deltaSq : ℝ) {β : ℝ} (hβ : β ^ 2 ≠ 1) :
    forgettingMSE sSq deltaSq T β =
      (1 - β) / (1 + β) * sSq + deltaSq * (1 - β ^ (2 * T)) / ((T : ℝ) * (1 - β ^ 2)) := by
  rw [forgettingMSE_def, forgettingNoiseTerm_def, forgettingLagTerm_eq_div hT deltaSq hβ]

/-! ### Probability-space derivation over a `T`-step refresh cycle -/

private lemma integral_add_sq_of_orthog {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) (horth : ∫ ω, f ω * g ω ∂P = 0) :
    ∫ ω, (f ω + g ω) ^ 2 ∂P = (∫ ω, f ω ^ 2 ∂P) + ∫ ω, g ω ^ 2 ∂P := by
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) P := hf.integrable_sq
  have hg2 : Integrable (fun ω ↦ g ω ^ 2) P := hg.integrable_sq
  have hf2g2 : Integrable (fun ω ↦ f ω ^ 2 + g ω ^ 2) P := hf2.add hg2
  have h2fg : Integrable (fun ω ↦ 2 * (f ω * g ω)) P := (hf.integrable_mul hg).const_mul 2
  rw [show (fun ω ↦ (f ω + g ω) ^ 2) = fun ω ↦ (f ω ^ 2 + g ω ^ 2) + 2 * (f ω * g ω) by
    ext ω; ring, integral_add hf2g2 h2fg, integral_add hf2 hg2, integral_const_mul, horth,
    mul_zero, add_zero]
private lemma memLp_sum_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (f : ℕ → Ω → ℝ) :
    ∀ k : ℕ, (∀ j < k, MemLp (f j) 2 P) → MemLp (fun ω ↦ ∑ j ∈ Finset.range k, f j ω) 2 P
  | 0, _ => by simp
  | k + 1, hlp => by
    simp_rw [Finset.sum_range_succ]
    exact (memLp_sum_range f k fun j hj ↦ hlp j (Nat.lt_succ_of_lt hj)).add
      (hlp k (Nat.lt_succ_self k))
private lemma integral_sum_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (f : ℕ → Ω → ℝ) :
    ∀ k : ℕ, (∀ j < k, Integrable (f j) P) →
      ∫ ω, (∑ j ∈ Finset.range k, f j ω) ∂P = ∑ j ∈ Finset.range k, ∫ ω, f j ω ∂P
  | 0, _ => by simp
  | k + 1, hint => by
    simp_rw [Finset.sum_range_succ]
    have hprev : Integrable (fun ω ↦ ∑ j ∈ Finset.range k, f j ω) P := by
      induction k with
      | zero => simp
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        exact (ih fun j hj ↦ hint j (Nat.lt_succ_of_lt hj)).add
          (hint m (Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_succ_self _)))
    rw [integral_add hprev (hint k (Nat.lt_succ_self k)),
      integral_sum_range f k fun j hj ↦ hint j (Nat.lt_succ_of_lt hj)]
private lemma integral_sum_range_sq_of_orthog {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : ℕ → Ω → ℝ) : ∀ k : ℕ, (∀ j < k, MemLp (f j) 2 P) →
      (∀ i < k, ∀ j < k, i ≠ j → ∫ ω, f i ω * f j ω ∂P = 0) →
      ∫ ω, (∑ j ∈ Finset.range k, f j ω) ^ 2 ∂P = ∑ j ∈ Finset.range k, ∫ ω, f j ω ^ 2 ∂P
  | 0, _, _ => by simp
  | k + 1, hlp, horth => by
    simp_rw [Finset.sum_range_succ]
    have hsum_lp := memLp_sum_range f k fun j hj ↦ hlp j (Nat.lt_succ_of_lt hj)
    have hlast_lp := hlp k (Nat.lt_succ_self k)
    have hcross : ∫ ω, (∑ j ∈ Finset.range k, f j ω) * f k ω ∂P = 0 := by
      simp_rw [Finset.sum_mul]
      rw [integral_sum_range (fun j ω ↦ f j ω * f k ω) k fun j hj ↦
        (hlp j (Nat.lt_succ_of_lt hj)).integrable_mul hlast_lp]
      exact Finset.sum_eq_zero fun j hj ↦ horth j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)) k
        (Nat.lt_succ_self k) (Finset.mem_range.mp hj).ne
    rw [integral_add_sq_of_orthog hsum_lp hlast_lp hcross,
      integral_sum_range_sq_of_orthog f k (fun j hj ↦ hlp j (Nat.lt_succ_of_lt hj))
        (fun i hi j hj hij ↦ horth i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj) hij)]
private lemma integral_mul_sub_const_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u v : Ω → ℝ} {c : ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P)
    (hv_mean : ∫ ω, v ω ∂P = c) (hcov : cov[u, v; P] = 0) :
    ∫ ω, u ω * (v ω - c) ∂P = 0 := by
  have hc : cov[u, v; P] = (∫ ω, u ω * v ω ∂P) - (∫ ω, u ω ∂P) * ∫ ω, v ω ∂P :=
    covariance_eq_sub hu hv
  have huv : Integrable (fun ω ↦ u ω * v ω) P := hu.integrable_mul hv
  have huc : Integrable (fun ω ↦ c * u ω) P := (hu.integrable one_le_two).const_mul c
  rw [show (fun ω ↦ u ω * (v ω - c)) = fun ω ↦ u ω * v ω - c * u ω by ext ω; ring,
    integral_sub huv huc, integral_const_mul]
  rw [hcov, hv_mean] at hc; linarith

/-- Single-step per-coordinate mean-squared error `forgettingNoiseTerm sSq β + β^{2k} * deltaSq`
at step `k` after a refresh jump `Δ` with independent zero-mean stationary tracking error `η₀`
and uncorrelated readings `x_0, …, x_{k-1}` of mean `lam_new` and variance `sSq`. -/
theorem integral_emaRollout_sub_sq_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (lam_new sSq deltaSq : ℝ) {β : ℝ} (hβ : β ≠ -1) (k : ℕ)
    {Δ η₀ : Ω → ℝ} {x : ℕ → Ω → ℝ}
    (hΔ_lp : MemLp Δ 2 P) (hη_lp : MemLp η₀ 2 P) (hx_lp : ∀ j < k, MemLp (x j) 2 P)
    (hΔ_sq : ∫ ω, Δ ω ^ 2 ∂P = deltaSq)
    (hη_mean : ∫ ω, η₀ ω ∂P = 0) (hη_var : Var[η₀; P] = forgettingNoiseTerm sSq β)
    (hΔη_indep : Δ ⟂ᵢ[P] η₀)
    (hx_mean : ∀ j < k, ∫ ω, x j ω ∂P = lam_new) (hx_var : ∀ j < k, Var[x j; P] = sSq)
    (hΔx_uncorr : ∀ j < k, cov[Δ, x j; P] = 0) (hηx_uncorr : ∀ j < k, cov[η₀, x j; P] = 0)
    (hxx_uncorr : ∀ i < k, ∀ j < k, i ≠ j → cov[x i, x j; P] = 0) :
    ∫ ω, (emaRollout β (lam_new + Δ ω + η₀ ω) (fun j ↦ x j ω) k - lam_new) ^ 2 ∂P =
      forgettingNoiseTerm sSq β + β ^ (2 * k) * deltaSq := by
  let y : ℕ → Ω → ℝ := fun j ω ↦ x j ω - lam_new
  have hy_lp (j : ℕ) (hj : j < k) : MemLp (y j) 2 P := (hx_lp j hj).sub (memLp_const lam_new)
  have hy_mean (j : ℕ) (hj : j < k) : ∫ ω, y j ω ∂P = 0 := by
    dsimp only [y]; rw [integral_sub ((hx_lp j hj).integrable one_le_two)
      (integrable_const lam_new), hx_mean j hj, integral_const, probReal_univ, one_smul, sub_self]
  have hy_sq (j : ℕ) (hj : j < k) : ∫ ω, y j ω ^ 2 ∂P = sSq := by
    have hv : Var[y j; P] = (∫ ω, y j ω ^ 2 ∂P) - (∫ ω, y j ω ∂P) ^ 2 :=
      variance_eq_sub (hy_lp j hj)
    rw [variance_sub_const (hx_lp j hj).aestronglyMeasurable lam_new, hx_var j hj,
      hy_mean j hj] at hv; linarith
  have hη_sq : ∫ ω, η₀ ω ^ 2 ∂P = forgettingNoiseTerm sSq β := by
    have hv : Var[η₀; P] = (∫ ω, η₀ ω ^ 2 ∂P) - (∫ ω, η₀ ω ∂P) ^ 2 := variance_eq_sub hη_lp
    rw [hη_var, hη_mean] at hv; linarith
  have hy_y (i j : ℕ) (hi : i < k) (hj : j < k) (hij : i ≠ j) : ∫ ω, y i ω * y j ω ∂P = 0 := by
    have h1 := integral_mul_sub_const_eq_zero (hx_lp i hi) (hx_lp j hj) (hx_mean j hj)
      (hxx_uncorr i hi j hj hij)
    have h1_int : Integrable (fun ω ↦ x i ω * y j ω) P := (hx_lp i hi).integrable_mul (hy_lp j hj)
    have h2_int : Integrable (fun ω ↦ lam_new * y j ω) P :=
      ((hy_lp j hj).integrable one_le_two).const_mul lam_new
    rw [show (fun ω ↦ y i ω * y j ω) = fun ω ↦ x i ω * y j ω - lam_new * y j ω by
      ext ω; dsimp only [y]; ring, integral_sub h1_int h2_int, h1, integral_const_mul,
      hy_mean j hj, mul_zero, sub_self]
  let w : ℕ → Ω → ℝ := fun j ω ↦ (1 - β) * β ^ (k - 1 - j) * y j ω
  let S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range k, w j ω
  have hw_lp (j : ℕ) (hj : j < k) : MemLp (w j) 2 P :=
    (hy_lp j hj).const_mul ((1 - β) * β ^ (k - 1 - j))
  have hS_lp : MemLp S 2 P := memLp_sum_range w k hw_lp
  have hΔb_lp : MemLp (fun ω ↦ β ^ k * Δ ω) 2 P := hΔ_lp.const_mul (β ^ k)
  have hηb_lp : MemLp (fun ω ↦ β ^ k * η₀ ω) 2 P := hη_lp.const_mul (β ^ k)
  have hΔη_lp : MemLp (fun ω ↦ β ^ k * Δ ω + β ^ k * η₀ ω) 2 P := hΔb_lp.add hηb_lp
  have hdecomp (ω : Ω) : emaRollout β (lam_new + Δ ω + η₀ ω) (fun j ↦ x j ω) k - lam_new =
      (β ^ k * Δ ω + β ^ k * η₀ ω) + S ω := by
    rw [emaRollout_sub_const]; dsimp only [S, w, y]; rw [Finset.mul_sum]
    rw [show (∑ j ∈ Finset.range k, (1 - β) * (β ^ (k - 1 - j) * (x j ω - lam_new))) =
      ∑ j ∈ Finset.range k, (1 - β) * β ^ (k - 1 - j) * (x j ω - lam_new) from
      Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  simp_rw [hdecomp]
  have horth_Δη : ∫ ω, (β ^ k * Δ ω) * (β ^ k * η₀ ω) ∂P = 0 := by
    rw [show (fun ω ↦ (β ^ k * Δ ω) * (β ^ k * η₀ ω)) = fun ω ↦ β ^ (2 * k) * (Δ ω * η₀ ω) by
      ext ω; rw [pow_mul]; ring, integral_const_mul,
      hΔη_indep.integral_fun_mul_eq_mul_integral hΔ_lp.aestronglyMeasurable
        hη_lp.aestronglyMeasurable, hη_mean, mul_zero, mul_zero]
  have horth_S : ∫ ω, (β ^ k * Δ ω + β ^ k * η₀ ω) * S ω ∂P = 0 := by
    dsimp only [S]; simp_rw [Finset.mul_sum]
    rw [integral_sum_range (fun j ω ↦ (β ^ k * Δ ω + β ^ k * η₀ ω) * w j ω) k
      fun j hj ↦ hΔη_lp.integrable_mul (hw_lp j hj)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk := Finset.mem_range.mp hj
    have hd_int : Integrable (fun ω ↦ (β ^ k * ((1 - β) * β ^ (k - 1 - j))) * (Δ ω * y j ω)) P :=
      (hΔ_lp.integrable_mul (hy_lp j hjk)).const_mul _
    have he_int : Integrable (fun ω ↦ (β ^ k * ((1 - β) * β ^ (k - 1 - j))) * (η₀ ω * y j ω)) P :=
      (hη_lp.integrable_mul (hy_lp j hjk)).const_mul _
    rw [show (fun ω ↦ (β ^ k * Δ ω + β ^ k * η₀ ω) * w j ω) =
      fun ω ↦ (β ^ k * ((1 - β) * β ^ (k - 1 - j))) * (Δ ω * y j ω) +
        (β ^ k * ((1 - β) * β ^ (k - 1 - j))) * (η₀ ω * y j ω) by ext ω; dsimp only [w]; ring,
      integral_add hd_int he_int, integral_const_mul, integral_const_mul,
      integral_mul_sub_const_eq_zero hΔ_lp (hx_lp j hjk) (hx_mean j hjk) (hΔx_uncorr j hjk),
      integral_mul_sub_const_eq_zero hη_lp (hx_lp j hjk) (hx_mean j hjk) (hηx_uncorr j hjk),
      mul_zero, add_zero]
  rw [integral_add_sq_of_orthog hΔη_lp hS_lp horth_S,
    integral_add_sq_of_orthog hΔb_lp hηb_lp horth_Δη]
  have hS_sq : ∫ ω, S ω ^ 2 ∂P = (1 - β) ^ 2 * sSq * ∑ j ∈ Finset.range k, β ^ (2 * j) := by
    dsimp only [S]
    rw [integral_sum_range_sq_of_orthog w k hw_lp fun i hi j hj hij ↦ by
      rw [show (fun ω ↦ w i ω * w j ω) =
        fun ω ↦ ((1 - β) * β ^ (k - 1 - i) * ((1 - β) * β ^ (k - 1 - j))) * (y i ω * y j ω) by
        ext ω; dsimp only [w]; ring, integral_const_mul, hy_y i j hi hj hij, mul_zero]]
    have hterm : (∑ j ∈ Finset.range k, ∫ ω, w j ω ^ 2 ∂P) =
        (1 - β) ^ 2 * sSq * ∑ j ∈ Finset.range k, (β ^ (k - 1 - j)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [show (fun ω ↦ w j ω ^ 2) = fun ω ↦ ((1 - β) ^ 2 * (β ^ (k - 1 - j)) ^ 2) * y j ω ^ 2 by
        ext ω; dsimp only [w]; ring, integral_const_mul, hy_sq j (Finset.mem_range.mp hj)]; ring
    rw [hterm, Finset.sum_range_reflect (fun j ↦ (β ^ j) ^ 2) k]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm]
  rw [show (fun ω ↦ (β ^ k * Δ ω) ^ 2) = fun ω ↦ β ^ (2 * k) * Δ ω ^ 2 by
      ext ω; rw [pow_mul]; ring, integral_const_mul, hΔ_sq,
    show (fun ω ↦ (β ^ k * η₀ ω) ^ 2) = fun ω ↦ β ^ (2 * k) * η₀ ω ^ 2 by
      ext ω; rw [pow_mul]; ring, integral_const_mul, hη_sq, hS_sq]
  by_cases h1 : β = 1
  · subst h1; simp
  · rw [ema_noise_variance_sum_eq sSq hβ h1 k, forgettingNoiseTerm_def]; ring
/-- Refresh-interval average of the per-coordinate mean-squared error over a `T`-step cycle equals
`forgettingMSE sSq deltaSq T β`. -/
theorem mean_integral_emaRollout_sub_sq_eq_forgettingMSE {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (lam_new sSq deltaSq : ℝ) {β : ℝ} (hβ : β ≠ -1)
    {T : ℕ} (hT : 1 ≤ T) {Δ η₀ : Ω → ℝ} {x : ℕ → Ω → ℝ}
    (hΔ_lp : MemLp Δ 2 P) (hη_lp : MemLp η₀ 2 P) (hx_lp : ∀ j < T, MemLp (x j) 2 P)
    (hΔ_sq : ∫ ω, Δ ω ^ 2 ∂P = deltaSq)
    (hη_mean : ∫ ω, η₀ ω ∂P = 0) (hη_var : Var[η₀; P] = forgettingNoiseTerm sSq β)
    (hΔη_indep : Δ ⟂ᵢ[P] η₀)
    (hx_mean : ∀ j < T, ∫ ω, x j ω ∂P = lam_new) (hx_var : ∀ j < T, Var[x j; P] = sSq)
    (hΔx_uncorr : ∀ j < T, cov[Δ, x j; P] = 0) (hηx_uncorr : ∀ j < T, cov[η₀, x j; P] = 0)
    (hxx_uncorr : ∀ i < T, ∀ j < T, i ≠ j → cov[x i, x j; P] = 0) :
    (T : ℝ)⁻¹ * (∑ k : Fin T,
        ∫ ω, (emaRollout β (lam_new + Δ ω + η₀ ω) (fun j ↦ x j ω) k.1 - lam_new) ^ 2 ∂P) =
      forgettingMSE sSq deltaSq T β := by
  have hstep (k : Fin T) :
      ∫ ω, (emaRollout β (lam_new + Δ ω + η₀ ω) (fun j ↦ x j ω) k.1 - lam_new) ^ 2 ∂P =
        forgettingNoiseTerm sSq β + β ^ (2 * k.1) * deltaSq :=
    integral_emaRollout_sub_sq_eq P lam_new sSq deltaSq hβ k.1 hΔ_lp hη_lp
      (fun j hj ↦ hx_lp j (hj.trans k.2)) hΔ_sq hη_mean hη_var hΔη_indep
      (fun j hj ↦ hx_mean j (hj.trans k.2)) (fun j hj ↦ hx_var j (hj.trans k.2))
      (fun j hj ↦ hΔx_uncorr j (hj.trans k.2)) (fun j hj ↦ hηx_uncorr j (hj.trans k.2))
      (fun i hi j hj hij ↦ hxx_uncorr i (hi.trans k.2) j (hj.trans k.2) hij)
  simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul]
  rw [forgettingMSE_def, forgettingLagTerm_def]; field_simp [(Nat.cast_pos.mpr hT).ne']

/-! ### Component monotonicity, no-reset optimum, and `adamClock` decay bound -/

/-- For positive reading variance `0 < sSq`, `forgettingNoiseTerm sSq` is strictly decreasing on
`[0, 1]`. -/
theorem strictAntiOn_forgettingNoiseTerm {sSq : ℝ} (hs : 0 < sSq) :
    StrictAntiOn (forgettingNoiseTerm sSq) (Set.Icc 0 1) := by
  intro a ha b hb hab
  have ha1 : 0 < 1 + a := by linarith [ha.1]
  have hb1 : 0 < 1 + b := by linarith [hb.1]
  rw [← sub_pos, forgettingNoiseTerm_def, forgettingNoiseTerm_def,
    show (1 - a) / (1 + a) * sSq - (1 - b) / (1 + b) * sSq =
      2 * (b - a) * sSq / ((1 + a) * (1 + b)) by field_simp [ha1.ne', hb1.ne']; ring]
  exact div_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hab)) hs) (mul_pos ha1 hb1)
/-- For positive jump mean-square `0 < deltaSq` and refresh interval `2 ≤ T`,
`forgettingLagTerm deltaSq T` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_forgettingLagTerm {deltaSq : ℝ} (hd : 0 < deltaSq) {T : ℕ} (hT : 2 ≤ T) :
    StrictMonoOn (forgettingLagTerm deltaSq T) (Set.Icc 0 1) := by
  intro a ha b _ hab; rw [forgettingLagTerm_def, forgettingLagTerm_def]
  refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum
    (fun k _ ↦ pow_le_pow_left₀ ha.1 hab.le (2 * k.1)) ?_)
    (div_pos hd (Nat.cast_pos.mpr (by omega)))
  exact ⟨⟨1, by omega⟩, Finset.mem_univ _, pow_lt_pow_left₀ hab ha.1 (by norm_num)⟩
/-- Without target resets (`deltaSq = 0`) and for `0 < sSq`, `β = 1` is the unique minimizer of
`forgettingMSE sSq 0 T` on `[0, 1]`. -/
theorem no_reset_unique_minimizer {sSq : ℝ} (hs : 0 < sSq) (T : ℕ) :
    IsMinOn (forgettingMSE sSq 0 T) (Set.Icc 0 1) 1 ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1, IsMinOn (forgettingMSE sSq 0 T) (Set.Icc 0 1) β → β = 1 := by
  have heq (β : ℝ) : forgettingMSE sSq 0 T β = forgettingNoiseTerm sSq β := by
    simp [forgettingMSE_def]
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨isMinOn_iff.mpr fun β hβ ↦ ?_, fun β hβ hmin ↦ ?_⟩
  · rw [heq 1, heq β]
    rcases eq_or_lt_of_le hβ.2 with rfl | hlt
    · exact le_rfl
    · exact (strictAntiOn_forgettingNoiseTerm hs hβ h1_mem hlt).le
  · by_contra hne
    have hle : forgettingNoiseTerm sSq β ≤ forgettingNoiseTerm sSq 1 := by
      simpa [heq] using isMinOn_iff.mp hmin 1 h1_mem
    linarith [strictAntiOn_forgettingNoiseTerm hs hβ h1_mem (lt_of_le_of_ne hβ.2 hne)]
/-- For `β ∈ [0, 1)`, `0 ≤ deltaSq`, and `1 ≤ T`, the refresh-averaged lag satisfies
`forgettingLagTerm deltaSq T β ≤ deltaSq * adamClock β / T`. -/
theorem forgettingLagTerm_le_div_clock {deltaSq : ℝ} (hd : 0 ≤ deltaSq) {T : ℕ} (hT : 1 ≤ T)
    {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    forgettingLagTerm deltaSq T β ≤ deltaSq * adamClock β / (T : ℝ) := by
  have hsub : 0 < 1 - β := sub_pos.mpr hβ.2
  have hsq_pos : 0 < 1 - β ^ 2 := by nlinarith [hβ.1, hβ.2]
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [forgettingLagTerm_eq_div hT deltaSq (by nlinarith [hβ.1, hβ.2]), adamClock_def]
  calc deltaSq * (1 - β ^ (2 * T)) / ((T : ℝ) * (1 - β ^ 2))
      ≤ deltaSq / ((T : ℝ) * (1 - β ^ 2)) := div_le_div_of_nonneg_right
        (by nlinarith [pow_nonneg hβ.1 (2 * T)]) (mul_pos hT_pos hsq_pos).le
    _ ≤ deltaSq / ((T : ℝ) * (1 - β)) := div_le_div_of_nonneg_left hd (mul_pos hT_pos hsub)
        (mul_le_mul_of_nonneg_left (by nlinarith [hβ.1, hsub.le]) hT_pos.le)
    _ = deltaSq * (1 / (1 - β)) / (T : ℝ) := by field_simp [hT_pos.ne', hsub.ne']
/-- For any fixed `β ∈ [0, 1)`, `forgettingLagTerm deltaSq T β → 0` as `T → ∞`. -/
theorem tendsto_forgettingLagTerm_atTop (deltaSq : ℝ) {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun T : ℕ ↦ forgettingLagTerm deltaSq T β) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun T : ℕ ↦ |deltaSq| * adamClock β / (T : ℝ)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with T hT
    rw [Real.norm_eq_abs, forgettingLagTerm_def, abs_mul, abs_div, Nat.abs_cast,
      abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ pow_nonneg hβ.1 _)]
    simpa [forgettingLagTerm_def] using forgettingLagTerm_le_div_clock (abs_nonneg deltaSq) hT hβ
  · simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (|deltaSq| * adamClock β)

/-! ### Derivatives, strict convexity, unique minimizer, and interior-optimum threshold -/

/-- First derivative `(deltaSq / T) * ∑_{k=1}^{T-1} 2 k β^{2k - 1}` of
`forgettingLagTerm deltaSq T`. -/
noncomputable def forgettingLagDeriv (deltaSq : ℝ) (T : ℕ) (β : ℝ) : ℝ :=
  (deltaSq / (T : ℝ)) * ∑ k ∈ Finset.Ico 1 T, (2 * (k : ℝ)) * β ^ (2 * k - 1)
lemma forgettingLagDeriv_def (deltaSq : ℝ) (T : ℕ) (β : ℝ) :
    forgettingLagDeriv deltaSq T β =
      (deltaSq / (T : ℝ)) * ∑ k ∈ Finset.Ico 1 T, (2 * (k : ℝ)) * β ^ (2 * k - 1) := by
  unfold forgettingLagDeriv; rfl
@[simp] lemma forgettingLagDeriv_at_zero (deltaSq : ℝ) (T : ℕ) :
    forgettingLagDeriv deltaSq T 0 = 0 := by
  rw [forgettingLagDeriv_def, Finset.sum_eq_zero fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1; rw [zero_pow (by omega), mul_zero], mul_zero]
@[simp] lemma forgettingLagDeriv_one_step (deltaSq β : ℝ) :
    forgettingLagDeriv deltaSq 1 β = 0 := by simp [forgettingLagDeriv_def]
private lemma sum_Ico_two_mul_nat : ∀ T : ℕ, 1 ≤ T → (∑ k ∈ Finset.Ico 1 T, 2 * k) = T * (T - 1)
  | 0, hT => absurd hT (by omega)
  | 1, _ => by simp
  | T + 2, _ => by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ T + 1), sum_Ico_two_mul_nat (T + 1) (by omega),
      show T + 1 - 1 = T by omega, show T + 2 - 1 = T + 1 by omega]; ring
/-- At `β = 1` with `1 ≤ T`, `forgettingLagDeriv deltaSq T 1 = (T - 1) * deltaSq`. -/
theorem forgettingLagDeriv_at_one {T : ℕ} (hT : 1 ≤ T) (deltaSq : ℝ) :
    forgettingLagDeriv deltaSq T 1 = ((T : ℝ) - 1) * deltaSq := by
  have hsum : (∑ k ∈ Finset.Ico 1 T, (2 * (k : ℝ)) * (1 : ℝ) ^ (2 * k - 1)) =
      (T : ℝ) * ((T : ℝ) - 1) := by
    simp only [one_pow, mul_one]
    have hnat := congrArg (Nat.cast (R := ℝ)) (sum_Ico_two_mul_nat T hT)
    push_cast at hnat; rw [hnat, Nat.cast_sub hT, Nat.cast_one]
  rw [forgettingLagDeriv_def, hsum]; field_simp [(Nat.cast_pos.mpr hT).ne']

/-- First derivative `-2 * sSq / (1 + β)^2 + forgettingLagDeriv deltaSq T β` of
`forgettingMSE sSq deltaSq T` on `(-1, ∞)`. -/
noncomputable def forgettingMSEDeriv (sSq deltaSq : ℝ) (T : ℕ) (β : ℝ) : ℝ :=
  -2 * sSq / (1 + β) ^ 2 + forgettingLagDeriv deltaSq T β
lemma forgettingMSEDeriv_def (sSq deltaSq : ℝ) (T : ℕ) (β : ℝ) :
    forgettingMSEDeriv sSq deltaSq T β =
      -2 * sSq / (1 + β) ^ 2 + forgettingLagDeriv deltaSq T β := by
  unfold forgettingMSEDeriv; rfl
@[simp] lemma forgettingMSEDeriv_at_zero (sSq deltaSq : ℝ) (T : ℕ) :
    forgettingMSEDeriv sSq deltaSq T 0 = -2 * sSq := by simp [forgettingMSEDeriv_def]
/-- Endpoint slope `forgettingMSEDeriv sSq deltaSq T 1 = -sSq / 2 + (T - 1) * deltaSq` (`1 ≤ T`). -/
theorem forgettingMSEDeriv_at_one {T : ℕ} (hT : 1 ≤ T) (sSq deltaSq : ℝ) :
    forgettingMSEDeriv sSq deltaSq T 1 = -sSq / 2 + ((T : ℝ) - 1) * deltaSq := by
  rw [forgettingMSEDeriv_def, forgettingLagDeriv_at_one hT]; ring
private lemma hasDerivAt_sum_range_even_pow (β : ℝ) : ∀ T : ℕ,
    HasDerivAt (fun x : ℝ ↦ ∑ k ∈ Finset.range T, x ^ (2 * k))
      (∑ k ∈ Finset.Ico 1 T, (2 * (k : ℝ)) * β ^ (2 * k - 1)) β
  | 0 => by simpa using hasDerivAt_const β (0 : ℝ)
  | 1 => by simpa using hasDerivAt_const β (1 : ℝ)
  | T + 2 => by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ T + 1)]
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (2 * (T + 1)))
        ((2 * ((T + 1 : ℕ) : ℝ)) * β ^ (2 * (T + 1) - 1)) β := by
      simpa [Nat.cast_mul] using hasDerivAt_pow (2 * (T + 1)) β
    exact ((hasDerivAt_sum_range_even_pow β (T + 1)).add hpow).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ Finset.sum_range_succ (fun k ↦ x ^ (2 * k)) (T + 1))
/-- `forgettingLagTerm deltaSq T` has derivative `forgettingLagDeriv deltaSq T β` at all `β : ℝ`. -/
theorem hasDerivAt_forgettingLagTerm (deltaSq : ℝ) (T : ℕ) (β : ℝ) :
    HasDerivAt (forgettingLagTerm deltaSq T) (forgettingLagDeriv deltaSq T β) β := by
  rw [forgettingLagDeriv_def]
  exact ((hasDerivAt_sum_range_even_pow β T).const_mul (deltaSq / (T : ℝ))).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by
      rw [forgettingLagTerm_def, Fin.sum_univ_eq_sum_range (fun k ↦ x ^ (2 * k)) T])
/-- For `β > -1`, `forgettingMSE sSq deltaSq T` has derivative `forgettingMSEDeriv sSq deltaSq T β`
at `β`. -/
theorem hasDerivAt_forgettingMSE (sSq deltaSq : ℝ) (T : ℕ) {β : ℝ} (hβ : -1 < β) :
    HasDerivAt (forgettingMSE sSq deltaSq T) (forgettingMSEDeriv sSq deltaSq T β) β := by
  have h1 : 1 + β ≠ 0 := by linarith
  have hquot := (((hasDerivAt_const β (1 : ℝ)).sub (hasDerivAt_id β)).div
    ((hasDerivAt_const β (1 : ℝ)).add (hasDerivAt_id β)) h1).mul_const sSq
  have hnoise : HasDerivAt (forgettingNoiseTerm sSq) (-2 * sSq / (1 + β) ^ 2) β := by
    convert hquot using 1
    · ext x; exact forgettingNoiseTerm_def sSq x
    · change -2 * sSq / (1 + β) ^ 2 = ((0 - 1) * (1 + β) - (1 - β) * (0 + 1)) / (1 + β) ^ 2 * sSq
      field_simp [h1]; ring
  rw [forgettingMSEDeriv_def]
  exact (hnoise.add (hasDerivAt_forgettingLagTerm deltaSq T β)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (forgettingMSE_def sSq deltaSq T x).symm)
private lemma continuousOn_forgettingMSE (sSq deltaSq : ℝ) (T : ℕ) :
    ContinuousOn (forgettingMSE sSq deltaSq T) (Set.Icc 0 1) := fun _ hβ ↦
  (hasDerivAt_forgettingMSE sSq deltaSq T (by linarith [hβ.1])).continuousAt.continuousWithinAt
private lemma continuousAt_sum_Ico_odd_pow (β : ℝ) : ∀ T : ℕ,
    ContinuousAt (fun x : ℝ ↦ ∑ k ∈ Finset.Ico 1 T, (2 * (k : ℝ)) * x ^ (2 * k - 1)) β
  | 0 => by simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) β)
  | 1 => by simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) β)
  | T + 2 => by
    have h : ContinuousAt (fun x : ℝ ↦ (∑ k ∈ Finset.Ico 1 (T + 1), (2 * (k : ℝ)) * x ^ (2 * k - 1))
        + (2 * ((T + 1 : ℕ) : ℝ)) * x ^ (2 * (T + 1) - 1)) β :=
      (continuousAt_sum_Ico_odd_pow β (T + 1)).add
        (continuousAt_const.mul (continuousAt_id.pow (2 * (T + 1) - 1)))
    exact h.congr (Eventually.of_forall fun x ↦
      (Finset.sum_Ico_succ_top (by omega : 1 ≤ T + 1) _).symm)
private lemma continuousAt_forgettingMSEDeriv (sSq deltaSq : ℝ) (T : ℕ) {β : ℝ} (hβ : -1 < β) :
    ContinuousAt (forgettingMSEDeriv sSq deltaSq T) β := by
  have h1 : (1 + β) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have h : ContinuousAt (fun x : ℝ ↦ -2 * sSq / (1 + x) ^ 2 +
      (deltaSq / (T : ℝ)) * ∑ k ∈ Finset.Ico 1 T, (2 * (k : ℝ)) * x ^ (2 * k - 1)) β :=
    (continuousAt_const.div ((continuousAt_const.add continuousAt_id).pow 2)
      (by simpa using h1)).add (continuousAt_const.mul (continuousAt_sum_Ico_odd_pow β T))
  exact h.congr (Eventually.of_forall fun x ↦ by
    rw [forgettingMSEDeriv_def, forgettingLagDeriv_def])
/-- Continuous extension of the rational closed form of `forgettingMSE` as `β → 1⁻` (`1 ≤ T`). -/
theorem tendsto_ff_mse_nhdsWithin_one {T : ℕ} (hT : 1 ≤ T) (sSq deltaSq : ℝ) :
    Tendsto (fun β : ℝ ↦ (1 - β) / (1 + β) * sSq +
        deltaSq * (1 - β ^ (2 * T)) / ((T : ℝ) * (1 - β ^ 2)))
      (𝓝[<] 1) (𝓝 (forgettingMSE sSq deltaSq T 1)) := by
  have hcont : Tendsto (forgettingMSE sSq deltaSq T) (𝓝[<] 1) (𝓝 (forgettingMSE sSq deltaSq T 1)) :=
    (hasDerivAt_forgettingMSE sSq deltaSq T
      (by norm_num : (-1 : ℝ) < 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hcont.congr' (eventually_nhdsWithin_iff.mpr ?_)
  filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with β h0 h1
  exact forgettingMSE_eq_ff_mse hT sSq deltaSq (by nlinarith [Set.mem_Ioi.mp h0, Set.mem_Iio.mp h1])

private lemma monoOn_forgettingLagDeriv {deltaSq : ℝ} (hd : 0 ≤ deltaSq) (T : ℕ) :
    MonotoneOn (forgettingLagDeriv deltaSq T) (Set.Ici 0) := fun _ ha _ _ hab ↦ by
  rw [forgettingLagDeriv_def, forgettingLagDeriv_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (by positivity))
    (div_nonneg hd (Nat.cast_nonneg T))
/-- For `0 < sSq` and `0 ≤ deltaSq`, `forgettingMSEDeriv sSq deltaSq T` is strictly increasing on
`[0, ∞)`. -/
theorem strictMonoOn_forgettingMSEDeriv {sSq deltaSq : ℝ} (hs : 0 < sSq) (hd : 0 ≤ deltaSq)
    (T : ℕ) : StrictMonoOn (forgettingMSEDeriv sSq deltaSq T) (Set.Ici 0) := by
  intro a ha b hb hab; rw [forgettingMSEDeriv_def, forgettingMSEDeriv_def]
  refine add_lt_add_of_lt_of_le ?_ (monoOn_forgettingLagDeriv hd T ha hb hab.le)
  have ha0 : (0 : ℝ) ≤ 1 + a := by linarith [Set.mem_Ici.mp ha]
  have ha1 : 0 < (1 + a) ^ 2 := sq_pos_of_pos (by linarith [Set.mem_Ici.mp ha])
  have hinv := one_div_lt_one_div_of_lt ha1
    (pow_lt_pow_left₀ (by linarith : 1 + a < 1 + b) ha0 two_ne_zero)
  simpa [div_eq_mul_inv, mul_assoc] using mul_lt_mul_of_neg_left hinv (by linarith : -2 * sSq < 0)
/-- For `0 < sSq` and `0 ≤ deltaSq`, `forgettingMSE sSq deltaSq T` is strictly convex on
`[0, 1]`. -/
theorem strictConvexOn_forgettingMSE {sSq deltaSq : ℝ} (hs : 0 < sSq) (hd : 0 ≤ deltaSq) (T : ℕ) :
    StrictConvexOn ℝ (Set.Icc 0 1) (forgettingMSE sSq deltaSq T) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1)
    (continuousOn_forgettingMSE sSq deltaSq T) ?_
  rw [interior_Icc]; intro a ha b hb hab
  rw [(hasDerivAt_forgettingMSE sSq deltaSq T (by linarith [ha.1])).deriv,
    (hasDerivAt_forgettingMSE sSq deltaSq T (by linarith [hb.1])).deriv]
  exact strictMonoOn_forgettingMSEDeriv hs hd T ha.1.le hb.1.le hab

/-- Existence of a global minimizer of `forgettingMSE sSq deltaSq T` on `[0, 1]`. -/
theorem exists_isMinOn_forgettingMSE (sSq deltaSq : ℝ) (T : ℕ) :
    ∃ β ∈ Set.Icc (0 : ℝ) 1, IsMinOn (forgettingMSE sSq deltaSq T) (Set.Icc 0 1) β :=
  isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, zero_le_one⟩⟩ (continuousOn_forgettingMSE sSq deltaSq T)
/-- Global minimizer of `forgettingMSE sSq deltaSq T` over `[0, 1]`, uniquely determined whenever
`0 < sSq` and `0 ≤ deltaSq`. -/
noncomputable def optimalBeta2 (sSq deltaSq : ℝ) (T : ℕ) : ℝ :=
  (exists_isMinOn_forgettingMSE sSq deltaSq T).choose
lemma optimalBeta2_def (sSq deltaSq : ℝ) (T : ℕ) :
    optimalBeta2 sSq deltaSq T = (exists_isMinOn_forgettingMSE sSq deltaSq T).choose := by
  unfold optimalBeta2; rfl
/-- `optimalBeta2 sSq deltaSq T` always lies in `[0, 1]`. -/
theorem optimalBeta2_mem_Icc (sSq deltaSq : ℝ) (T : ℕ) :
    optimalBeta2 sSq deltaSq T ∈ Set.Icc (0 : ℝ) 1 :=
  (exists_isMinOn_forgettingMSE sSq deltaSq T).choose_spec.1
/-- `optimalBeta2 sSq deltaSq T` minimizes `forgettingMSE sSq deltaSq T` on `[0, 1]`. -/
theorem isMinOn_optimalBeta2 (sSq deltaSq : ℝ) (T : ℕ) :
    IsMinOn (forgettingMSE sSq deltaSq T) (Set.Icc 0 1) (optimalBeta2 sSq deltaSq T) :=
  (exists_isMinOn_forgettingMSE sSq deltaSq T).choose_spec.2
/-- Uniqueness of the global minimizer of `forgettingMSE sSq deltaSq T` on `[0, 1]` for `0 < sSq`
and `0 ≤ deltaSq`. -/
theorem eq_optimalBeta2_of_isMinOn {sSq deltaSq : ℝ} (hs : 0 < sSq) (hd : 0 ≤ deltaSq) (T : ℕ)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hmin : IsMinOn (forgettingMSE sSq deltaSq T) (Set.Icc 0 1) β) :
    β = optimalBeta2 sSq deltaSq T :=
  (strictConvexOn_forgettingMSE hs hd T).eq_of_isMinOn hmin
    (isMinOn_optimalBeta2 sSq deltaSq T) hβ (optimalBeta2_mem_Icc sSq deltaSq T)

/-- If `b ∈ [0, 1)` has `forgettingMSEDeriv sSq deltaSq T b < 0`, then
`b < optimalBeta2 sSq deltaSq T`. -/
theorem lt_optimalBeta2_of_deriv_neg {sSq deltaSq : ℝ} (hs : 0 < sSq) (hd : 0 ≤ deltaSq) (T : ℕ)
    {b : ℝ} (hb : b ∈ Set.Ico (0 : ℝ) 1) (hneg : forgettingMSEDeriv sSq deltaSq T b < 0) :
    b < optimalBeta2 sSq deltaSq T := by
  by_contra! hle
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
    (continuousAt_forgettingMSEDeriv sSq deltaSq T (β := b) (by linarith [hb.1]))
    (-forgettingMSEDeriv sSq deltaSq T b) (by linarith)
  set d := b + min (δ / 2) ((1 - b) / 2)
  have hmin_pos : 0 < min (δ / 2) ((1 - b) / 2) := lt_min (by linarith) (by linarith [hb.2])
  have hbd : b < d := lt_add_of_pos_right b hmin_pos
  have hd1 : d ≤ 1 := by linarith [min_le_right (δ / 2) ((1 - b) / 2), hb.2]
  have hdist : dist d b < δ := by
    rw [Real.dist_eq, show d - b = min (δ / 2) ((1 - b) / 2) by ring, abs_of_pos hmin_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hd_neg : forgettingMSEDeriv sSq deltaSq T d < 0 := by
    linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hclose hdist)).2]
  set βstar := optimalBeta2 sSq deltaSq T
  have hβ_mem := optimalBeta2_mem_Icc sSq deltaSq T
  have hβd : βstar < d := hle.trans_lt hbd
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (forgettingMSE sSq deltaSq T)
    (forgettingMSEDeriv sSq deltaSq T) hβd
    ((continuousOn_forgettingMSE sSq deltaSq T).mono (Set.Icc_subset_Icc hβ_mem.1 hd1))
    fun x hx ↦ hasDerivAt_forgettingMSE sSq deltaSq T (by linarith [hβ_mem.1, hx.1])
  have hc_neg : forgettingMSEDeriv sSq deltaSq T c < 0 :=
    (strictMonoOn_forgettingMSEDeriv hs hd T (by change 0 ≤ c; linarith [hβ_mem.1, hc.1])
      (by change 0 ≤ d; linarith [hb.1, hbd]) hc.2).trans hd_neg
  have hslope_nn : 0 ≤ (forgettingMSE sSq deltaSq T d - forgettingMSE sSq deltaSq T βstar) /
      (d - βstar) := div_nonneg (sub_nonneg.mpr (isMinOn_iff.mp (isMinOn_optimalBeta2 sSq deltaSq T)
        d ⟨by linarith [hb.1, hbd], hd1⟩)) (sub_pos.mpr hβd).le
  linarith
/-- If `b ∈ (0, 1]` has `0 < forgettingMSEDeriv sSq deltaSq T b`, then
`optimalBeta2 sSq deltaSq T < b`. -/
theorem optimalBeta2_lt_of_deriv_pos {sSq deltaSq : ℝ} (hs : 0 < sSq) (hd : 0 ≤ deltaSq) (T : ℕ)
    {b : ℝ} (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hpos : 0 < forgettingMSEDeriv sSq deltaSq T b) :
    optimalBeta2 sSq deltaSq T < b := by
  by_contra! hle
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
    (continuousAt_forgettingMSEDeriv sSq deltaSq T (β := b) (by linarith [hb.1]))
    (forgettingMSEDeriv sSq deltaSq T b) hpos
  set a := b - min (δ / 2) (b / 2)
  have hmin_pos : 0 < min (δ / 2) (b / 2) := lt_min (by linarith) (by linarith [hb.1])
  have hab : a < b := sub_lt_self b hmin_pos
  have ha0 : 0 ≤ a := by linarith [min_le_right (δ / 2) (b / 2), hb.1]
  have hdist : dist a b < δ := by
    rw [Real.dist_eq, show a - b = -min (δ / 2) (b / 2) by ring, abs_neg, abs_of_pos hmin_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  have ha_pos : 0 < forgettingMSEDeriv sSq deltaSq T a := by
    linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hclose hdist)).1]
  set βstar := optimalBeta2 sSq deltaSq T
  have hβ_mem := optimalBeta2_mem_Icc sSq deltaSq T
  have haβ : a < βstar := hab.trans_le hle
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (forgettingMSE sSq deltaSq T)
    (forgettingMSEDeriv sSq deltaSq T) haβ
    ((continuousOn_forgettingMSE sSq deltaSq T).mono (Set.Icc_subset_Icc ha0 hβ_mem.2))
    fun x hx ↦ hasDerivAt_forgettingMSE sSq deltaSq T (by linarith [ha0, hx.1])
  have hc_pos : 0 < forgettingMSEDeriv sSq deltaSq T c :=
    ha_pos.trans (strictMonoOn_forgettingMSEDeriv hs hd T ha0
      (by change 0 ≤ c; linarith [ha0, hc.1]) hc.1)
  have hslope_np : (forgettingMSE sSq deltaSq T βstar - forgettingMSE sSq deltaSq T a) /
      (βstar - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (isMinOn_iff.mp (isMinOn_optimalBeta2 sSq deltaSq T) a
          ⟨ha0, by linarith [hb.2]⟩)) (sub_pos.mpr haβ).le
  linarith

/-- For `0 < sSq` and `0 ≤ deltaSq`, `optimalBeta2 sSq deltaSq T` is strictly positive. -/
theorem optimalBeta2_pos {sSq deltaSq : ℝ} (hs : 0 < sSq) (hd : 0 ≤ deltaSq) (T : ℕ) :
    0 < optimalBeta2 sSq deltaSq T :=
  lt_optimalBeta2_of_deriv_neg hs hd T ⟨le_rfl, zero_lt_one⟩ (by simp; linarith)
/-- Whenever `optimalBeta2 sSq deltaSq T < 1`, `forgettingMSEDeriv` vanishes at `optimalBeta2`. -/
theorem forgettingMSEDeriv_optimalBeta2_eq_zero {sSq deltaSq : ℝ} (hs : 0 < sSq) (hd : 0 ≤ deltaSq)
    {T : ℕ} (hlt : optimalBeta2 sSq deltaSq T < 1) :
    forgettingMSEDeriv sSq deltaSq T (optimalBeta2 sSq deltaSq T) = 0 := by
  have hpos := optimalBeta2_pos hs hd T
  rcases lt_trichotomy (forgettingMSEDeriv sSq deltaSq T (optimalBeta2 sSq deltaSq T)) 0 with
    hneg | hzero | hgt
  · exact absurd (lt_optimalBeta2_of_deriv_neg hs hd T ⟨hpos.le, hlt⟩ hneg) (lt_irrefl _)
  · exact hzero
  · exact absurd (optimalBeta2_lt_of_deriv_pos hs hd T ⟨hpos, hlt.le⟩ hgt) (lt_irrefl _)
/-- Sharp characterization of `optimalBeta2 sSq deltaSq T < 1` (`0 < sSq`, `0 ≤ deltaSq`,
`1 ≤ T`). -/
theorem optimalBeta2_lt_one_iff {sSq deltaSq : ℝ} (hs : 0 < sSq) (hd : 0 ≤ deltaSq)
    {T : ℕ} (hT : 1 ≤ T) :
    optimalBeta2 sSq deltaSq T < 1 ↔ sSq / 2 < ((T : ℝ) - 1) * deltaSq := by
  refine ⟨fun hlt ↦ ?_, fun hcond ↦ optimalBeta2_lt_of_deriv_pos hs hd T ⟨zero_lt_one, le_rfl⟩
    (by rw [forgettingMSEDeriv_at_one hT]; linarith)⟩
  have hlt_deriv := strictMonoOn_forgettingMSEDeriv hs hd T
    (optimalBeta2_mem_Icc sSq deltaSq T).1 (by norm_num : (0 : ℝ) ≤ 1) hlt
  rw [forgettingMSEDeriv_optimalBeta2_eq_zero hs hd hlt, forgettingMSEDeriv_at_one hT] at hlt_deriv
  linarith
/-- Sharp interior-minimizer threshold: `optimalBeta2 sSq deltaSq T ∈ (0, 1)` iff
`sSq / 2 < (T - 1) * deltaSq` (`0 < sSq`, `0 ≤ deltaSq`, `1 ≤ T`). -/
theorem optimalBeta2_mem_Ioo_iff {sSq deltaSq : ℝ} (hs : 0 < sSq) (hd : 0 ≤ deltaSq)
    {T : ℕ} (hT : 1 ≤ T) :
    optimalBeta2 sSq deltaSq T ∈ Set.Ioo (0 : ℝ) 1 ↔ sSq / 2 < ((T : ℝ) - 1) * deltaSq :=
  ⟨fun h ↦ (optimalBeta2_lt_one_iff hs hd hT).mp h.2,
    fun h ↦ ⟨optimalBeta2_pos hs hd T, (optimalBeta2_lt_one_iff hs hd hT).mpr h⟩⟩
/-- Boundary-minimizer characterization: `optimalBeta2 sSq deltaSq T = 1` iff
`(T - 1) * deltaSq ≤ sSq / 2` (`0 < sSq`, `0 ≤ deltaSq`, `1 ≤ T`). -/
theorem optimalBeta2_eq_one_iff {sSq deltaSq : ℝ} (hs : 0 < sSq) (hd : 0 ≤ deltaSq)
    {T : ℕ} (hT : 1 ≤ T) :
    optimalBeta2 sSq deltaSq T = 1 ↔ ((T : ℝ) - 1) * deltaSq ≤ sSq / 2 := by
  have hle1 : optimalBeta2 sSq deltaSq T ≤ 1 := (optimalBeta2_mem_Icc sSq deltaSq T).2
  have hiff : optimalBeta2 sSq deltaSq T = 1 ↔ ¬ optimalBeta2 sSq deltaSq T < 1 :=
    ⟨fun h ↦ by rw [h]; exact lt_irrefl 1, fun h ↦ le_antisymm hle1 (not_lt.mp h)⟩
  rw [hiff, optimalBeta2_lt_one_iff hs hd hT, not_lt]
/-- When `sSq / 2 < (T - 1) * deltaSq`, `optimalBeta2 sSq deltaSq T` is the unique root of
`forgettingMSEDeriv sSq deltaSq T β = 0` in `(0, 1)`. -/
theorem existsUnique_Ioo_forgettingMSEDeriv_eq_zero {sSq deltaSq : ℝ} (hs : 0 < sSq)
    (hd : 0 ≤ deltaSq) {T : ℕ} (hT : 1 ≤ T) (hcond : sSq / 2 < ((T : ℝ) - 1) * deltaSq) :
    ∃! β, β ∈ Set.Ioo (0 : ℝ) 1 ∧ forgettingMSEDeriv sSq deltaSq T β = 0 := by
  have hmem := (optimalBeta2_mem_Ioo_iff hs hd hT).mpr hcond
  have h0 := forgettingMSEDeriv_optimalBeta2_eq_zero hs hd hmem.2
  refine ⟨optimalBeta2 sSq deltaSq T, ⟨hmem, h0⟩, fun β ⟨hβ, hzero⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [strictMonoOn_forgettingMSEDeriv hs hd T hβ.1.le hmem.1.le hlt]
  · linarith [strictMonoOn_forgettingMSEDeriv hs hd T hmem.1.le hβ.1.le hgt]

/-! ### Refresh-interval comparison, rare-reset limit, and sharpness counterexamples -/

/-- Pre-saturation downward-shift criterion: if `optimalBeta2 sSq deltaSq T₂ < 1` and the lag
derivative at `β₂ = optimalBeta2 sSq deltaSq T₂` strictly increases from `T₂` to `T₁`, then
`optimalBeta2 sSq deltaSq T₁ < optimalBeta2 sSq deltaSq T₂`. -/
theorem optimalBeta2_lt_of_lagDeriv_gt {sSq deltaSq : ℝ} (hs : 0 < sSq) (hd : 0 ≤ deltaSq)
    {T₁ T₂ : ℕ} (hlt₂ : optimalBeta2 sSq deltaSq T₂ < 1)
    (hlag : forgettingLagDeriv deltaSq T₂ (optimalBeta2 sSq deltaSq T₂) <
      forgettingLagDeriv deltaSq T₁ (optimalBeta2 sSq deltaSq T₂)) :
    optimalBeta2 sSq deltaSq T₁ < optimalBeta2 sSq deltaSq T₂ := by
  have h0 := forgettingMSEDeriv_optimalBeta2_eq_zero hs hd hlt₂
  refine optimalBeta2_lt_of_deriv_pos hs hd T₁ ⟨optimalBeta2_pos hs hd T₂, hlt₂.le⟩ ?_
  rw [forgettingMSEDeriv_def] at h0 ⊢; linarith
/-- Concrete verified pre-saturation shift: for `sSq = 1, deltaSq = 1`, shortening `T` from `10`
to `3` pushes the interior minimizer strictly across `7 / 10`. -/
theorem optimalBeta2_three_lt_ten :
    optimalBeta2 1 1 3 < 7 / 10 ∧ 7 / 10 < optimalBeta2 1 1 10 ∧ optimalBeta2 1 1 10 < 1 := by
  refine ⟨optimalBeta2_lt_of_deriv_pos zero_lt_one zero_le_one 3 ⟨by norm_num, by norm_num⟩ ?_,
    lt_optimalBeta2_of_deriv_neg zero_lt_one zero_le_one 10 ⟨by norm_num, by norm_num⟩ ?_,
    (optimalBeta2_lt_one_iff zero_lt_one zero_le_one (by decide)).mpr (by norm_num)⟩ <;>
    { rw [forgettingMSEDeriv_def, forgettingLagDeriv_def]; norm_num [Finset.sum_Ico_succ_top] }
/-- Rare-reset asymptotic limit: for any `0 < sSq` and `0 ≤ deltaSq`,
`optimalBeta2 sSq deltaSq T → 1` as `T → ∞`. -/
theorem tendsto_optimalBeta2_atTop_one {sSq deltaSq : ℝ} (hs : 0 < sSq) (hd : 0 ≤ deltaSq) :
    Tendsto (fun T : ℕ ↦ optimalBeta2 sSq deltaSq T) atTop (𝓝 1) := by
  have hlag_tendsto {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
      Tendsto (fun T : ℕ ↦ forgettingLagDeriv deltaSq T b) atTop (𝓝 0) := by
    set c := (b + 1) / 2
    have hbc : b < c := by dsimp only [c]; linarith [hb.2]
    have hc_mem : c ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨by dsimp only [c]; linarith [hb.1], by dsimp only [c]; linarith [hb.2]⟩
    refine squeeze_zero_norm' (a := fun T : ℕ ↦ (deltaSq * adamClock c / (c - b)) / (T : ℝ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with T hT
      have hnn : 0 ≤ forgettingLagDeriv deltaSq T b := by
        rw [forgettingLagDeriv_def]; exact mul_nonneg (div_nonneg hd (Nat.cast_nonneg T))
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (pow_nonneg hb.1.le _))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (forgettingLagTerm deltaSq T)
        (forgettingLagDeriv deltaSq T) hbc
        (fun x _ ↦ (hasDerivAt_forgettingLagTerm deltaSq T x).continuousAt.continuousWithinAt)
        fun x _ ↦ hasDerivAt_forgettingLagTerm deltaSq T x
      have hle_ξ := monoOn_forgettingLagDeriv hd T hb.1.le (hb.1.trans hξ.1).le hξ.1.le
      have hlag_b : 0 ≤ forgettingLagTerm deltaSq T b := by
        rw [forgettingLagTerm_def]; exact mul_nonneg (div_nonneg hd (Nat.cast_nonneg T))
          (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hb.1.le _)
      have hlag_c := forgettingLagTerm_le_div_clock hd hT hc_mem
      calc forgettingLagDeriv deltaSq T b
          ≤ (forgettingLagTerm deltaSq T c - forgettingLagTerm deltaSq T b) / (c - b) :=
            hle_ξ.trans_eq hslope
        _ ≤ (deltaSq * adamClock c / (T : ℝ)) / (c - b) :=
            div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hbc).le
        _ = (deltaSq * adamClock c / (c - b)) / (T : ℝ) := div_right_comm _ _ _
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        tendsto_natCast_atTop_atTop).const_mul (deltaSq * adamClock c / (c - b))
  rw [Metric.tendsto_atTop]; intro ε hε
  set b := max (1 / 2 : ℝ) (1 - ε / 2)
  have hb : b ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have hlim_neg : -2 * sSq / (1 + b) ^ 2 + 0 < 0 := by
    rw [add_zero]; exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (by linarith [hb.1]))
  have hev : ∀ᶠ T : ℕ in atTop, forgettingMSEDeriv sSq deltaSq T b < 0 :=
    ((tendsto_const_nhds.add (hlag_tendsto hb)).eventually (gt_mem_nhds hlim_neg)).mono
      fun T hT ↦ by rw [forgettingMSEDeriv_def]; exact hT
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun T hT ↦ ?_⟩
  have hlt := lt_optimalBeta2_of_deriv_neg hs hd T ⟨hb.1.le, hb.2⟩ (hN T hT)
  have hle1 := (optimalBeta2_mem_Icc sSq deltaSq T).2
  have hb_eps : 1 - ε / 2 ≤ b := le_max_right _ _
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
/-- Boundary-optimum counterexample: for `sSq = 16, deltaSq = 1, T = 5` (`0 < sSq`, `0 < deltaSq`,
`2 ≤ T`), `(T - 1) * deltaSq = 4 ≤ 8 = sSq / 2`, so `optimalBeta2 16 1 5 = 1 ∉ (0, 1)`. -/
theorem counterexample_optimalBeta2_not_interior :
    optimalBeta2 16 1 5 = 1 ∧ optimalBeta2 16 1 5 ∉ Set.Ioo (0 : ℝ) 1 := by
  have heq : optimalBeta2 16 1 5 = 1 :=
    (optimalBeta2_eq_one_iff (by norm_num) (by norm_num) (by decide)).mpr (by norm_num)
  exact ⟨heq, fun h ↦ by linarith [h.2]⟩
/-- Small-`T` rebound counterexample: for `sSq = 1, deltaSq = 1`, both `T = 3` and `T = 2` admit
interior minimizers in `(0, 1)`, yet shrinking `T` from `3` to `2` strictly increases the
minimizer (`optimalBeta2 1 1 3 < 2 / 3 < optimalBeta2 1 1 2`). -/
theorem counterexample_optimalBeta2_rebounds_for_small_T :
    optimalBeta2 1 1 3 ∈ Set.Ioo (0 : ℝ) 1 ∧
      optimalBeta2 1 1 2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      optimalBeta2 1 1 3 < 2 / 3 ∧ 2 / 3 < optimalBeta2 1 1 2 := by
  refine ⟨(optimalBeta2_mem_Ioo_iff zero_lt_one zero_le_one (by decide)).mpr (by norm_num),
    (optimalBeta2_mem_Ioo_iff zero_lt_one zero_le_one (by decide)).mpr (by norm_num),
    optimalBeta2_lt_of_deriv_pos zero_lt_one zero_le_one 3 ⟨by norm_num, by norm_num⟩ ?_,
    lt_optimalBeta2_of_deriv_neg zero_lt_one zero_le_one 2 ⟨by norm_num, by norm_num⟩ ?_⟩ <;>
    { rw [forgettingMSEDeriv_def, forgettingLagDeriv_def]; norm_num [Finset.sum_Ico_succ_top] }

end Papers.arxiv_2607_05872
