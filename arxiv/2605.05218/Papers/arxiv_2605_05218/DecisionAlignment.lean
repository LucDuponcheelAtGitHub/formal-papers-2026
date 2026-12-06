module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauri Kale, Rahul Vishwakarma, Holly
   Diamond, Ava Hedayatipour, Amin Rezaei, "Horizon-Constrained Rashomon Sets for Chaotic
   Forecasting", arXiv:2605.05218 (v1), https://arxiv.org/abs/2605.05218, DOI:
   https://doi.org/10.1063/5.0325059. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2605_05218.Defs
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Concentration.SubgaussianTail

/-!
# Horizon-Aware Decision Alignment and PAC Sample Complexity

Formalization of the effective decision horizon, Algorithm 1 (Horizon-Aware Decision Alignment),
and Theorem 3 (PAC validation sample complexity and covering-net dimension scaling) for chaotic
time-series forecasting.

## Main declarations

- `Papers.arxiv_2605_05218.horizonDiscountSum`, `Papers.arxiv_2605_05218.effectiveHorizon`:
  the Lyapunov-discounted horizon normalization sum and effective decision horizon, with
  positivity, exponential inversion identities, interval bounds, and Jensen's inequality against
  the expected horizon.
- `Papers.arxiv_2605_05218.normalizedHorizonWeight`,
  `Papers.arxiv_2605_05218.horizonAlignedUtility`,
  `Papers.arxiv_2605_05218.normalizedAlignedUtility`,
  `Papers.arxiv_2605_05218.horizonAlignedSelect`:
  horizon-aligned and normalized utilities, simplex weights, and argmax selection over finite
  hypothesis pools.
- `Papers.arxiv_2605_05218.hasSubgaussianMGF_normalizedSampleUtility`,
  `Papers.arxiv_2605_05218.hasSubgaussianMGF_normalizedSampleUtility_of_mem_Icc`:
  sub-Gaussian moment-generating function scaling across horizons without cross-horizon
  independence assumptions, together with the bounded-utility Hoeffding corollary.
- `Papers.arxiv_2605_05218.measureReal_abs_empiricalNormalizedUtility_sub_ge_le`,
  `Papers.arxiv_2605_05218.horizonAlignedSelect_pac_sample_complexity`,
  `Papers.arxiv_2605_05218.horizonAlignedSelect_covering_net_pac`:
  single-model validation concentration, finite-pool PAC sample complexity via union bound, and
  covering-net dimension scaling.
- `Papers.arxiv_2605_05218.pac_sample_complexity_nonvacuous_witness`,
  `Papers.arxiv_2605_05218.covering_net_pac_nonvacuous_witness`:
  concrete non-vacuity verifications on finite pools, Rademacher product validation samples,
  asymmetric newsvendor utility, and a `1`-dimensional Lipschitz covering net over `[0, 1]`.

## Source correspondence

From Section 4 and Section 7.3 of `main.tex` (`arXiv:2605.05218v1`):

- Equation `(39)`: `horizonDiscountSum`, `effectiveHorizon`, `dt_le_effectiveHorizon`,
  `effectiveHorizon_le_mul_dt`, `effectiveHorizon_le_expected_horizon`.
- Algorithm 1 and equation `(35)`: `normalizedHorizonWeight`,
  `horizonAlignedUtility`, `normalizedAlignedUtility`, `horizonAlignedSelect`,
  `isMaxOn_horizonAlignedUtility_iff_normalized`.
- Theorem 3, equations `(9)` and `(35)`–`(41)`: `normalizedSampleUtility`,
  `empiricalNormalizedUtility`, `hasSubgaussianMGF_normalizedSampleUtility`,
  `measureReal_abs_empiricalNormalizedUtility_sub_ge_le`,
  `horizonAlignedSelect_pac_sample_complexity`, `horizonAlignedSelect_covering_net_pac`.
-/

public section

namespace Papers.arxiv_2605_05218

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### Effective Decision Horizon -/

/-- Sum of Lyapunov-discounted horizon weights
$\sum_{k=1}^K p_k \exp(-\lambda k \Delta t)$. -/
@[nolint defsWithUnderscore]
noncomputable def horizonDiscountSum (K : ℕ) (p : ℕ → ℝ) (lam dt : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, p k * Real.exp (-lam * k * dt)

theorem horizonDiscountSum_def (K : ℕ) (p : ℕ → ℝ) (lam dt : ℝ) :
    horizonDiscountSum K p lam dt = ∑ k ∈ Finset.Icc 1 K, p k * Real.exp (-lam * k * dt) := by
  rfl

/-- Effective decision horizon
$-\frac{1}{\lambda} \log\bigl(\sum_{k=1}^K p_k \exp(-\lambda k \Delta t)\bigr)$. -/
@[nolint defsWithUnderscore]
noncomputable def effectiveHorizon (K : ℕ) (p : ℕ → ℝ) (lam dt : ℝ) : ℝ :=
  -(Real.log (horizonDiscountSum K p lam dt)) / lam

theorem effectiveHorizon_def (K : ℕ) (p : ℕ → ℝ) (lam dt : ℝ) :
    effectiveHorizon K p lam dt = -(Real.log (horizonDiscountSum K p lam dt)) / lam := by
  rfl

theorem horizonDiscountSum_nonneg {K : ℕ} {p : ℕ → ℝ} {lam dt : ℝ}
    (hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k) :
    0 ≤ horizonDiscountSum K p lam dt :=
  Finset.sum_nonneg fun k hk ↦ mul_nonneg (hp_nonneg k hk) (Real.exp_pos _).le

theorem horizonDiscountSum_pos {K : ℕ} {p : ℕ → ℝ} {lam dt : ℝ}
    (hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k)
    (hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1) :
    0 < horizonDiscountSum K p lam dt := by
  have hex : ∃ k ∈ Finset.Icc 1 K, 0 < p k := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ k ∈ Finset.Icc 1 K, p k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ le_antisymm (hnone k hk) (hp_nonneg k hk)
    linarith
  obtain ⟨k₀, hk₀, hpk₀⟩ := hex
  exact lt_of_lt_of_le (mul_pos hpk₀ (Real.exp_pos _))
    (Finset.single_le_sum (fun k hk ↦ mul_nonneg (hp_nonneg k hk) (Real.exp_pos _).le) hk₀)

theorem horizonDiscountSum_le_exp_neg {K : ℕ} {p : ℕ → ℝ} {lam dt : ℝ}
    (hlam : 0 ≤ lam) (hdt : 0 ≤ dt)
    (hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k)
    (hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1) :
    horizonDiscountSum K p lam dt ≤ Real.exp (-lam * dt) := by
  calc
    horizonDiscountSum K p lam dt
        ≤ ∑ k ∈ Finset.Icc 1 K, p k * Real.exp (-lam * dt) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hmul : lam * dt ≤ lam * (k : ℝ) * dt := by
          have h1 : lam ≤ lam * (k : ℝ) := le_mul_of_one_le_right hlam hk1
          exact mul_le_mul_of_nonneg_right h1 hdt
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (hp_nonneg k hk)
    _ = Real.exp (-lam * dt) := by rw [← Finset.sum_mul, hp_sum, one_mul]

theorem horizonDiscountSum_le_one {K : ℕ} {p : ℕ → ℝ} {lam dt : ℝ}
    (hlam : 0 ≤ lam) (hdt : 0 ≤ dt)
    (hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k)
    (hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1) :
    horizonDiscountSum K p lam dt ≤ 1 :=
  (horizonDiscountSum_le_exp_neg hlam hdt hp_nonneg hp_sum).trans
    (Real.exp_le_one_iff.mpr (by nlinarith))

theorem exp_neg_mul_le_horizonDiscountSum {K : ℕ} {p : ℕ → ℝ} {lam dt : ℝ}
    (hlam : 0 ≤ lam) (hdt : 0 ≤ dt)
    (hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k)
    (hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1) :
    Real.exp (-lam * K * dt) ≤ horizonDiscountSum K p lam dt := by
  calc
    Real.exp (-lam * K * dt)
        = ∑ k ∈ Finset.Icc 1 K, p k * Real.exp (-lam * K * dt) := by
          rw [← Finset.sum_mul, hp_sum, one_mul]
    _ ≤ horizonDiscountSum K p lam dt := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkK : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        have hmul : lam * (k : ℝ) * dt ≤ lam * (K : ℝ) * dt :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkK hlam) hdt
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (hp_nonneg k hk)

theorem exp_neg_mul_effectiveHorizon {K : ℕ} {p : ℕ → ℝ} {lam dt : ℝ}
    (hlam : lam ≠ 0)
    (hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k)
    (hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1) :
    Real.exp (-lam * effectiveHorizon K p lam dt) = horizonDiscountSum K p lam dt := by
  have harg : -lam * effectiveHorizon K p lam dt = Real.log (horizonDiscountSum K p lam dt) := by
    rw [effectiveHorizon]
    field_simp
  rw [harg, Real.exp_log (horizonDiscountSum_pos hp_nonneg hp_sum)]

theorem exp_mul_effectiveHorizon {K : ℕ} {p : ℕ → ℝ} {lam dt : ℝ}
    (hlam : lam ≠ 0)
    (hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k)
    (hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1) :
    Real.exp (lam * effectiveHorizon K p lam dt) = (horizonDiscountSum K p lam dt)⁻¹ := by
  have hneg : lam * effectiveHorizon K p lam dt = -(-lam * effectiveHorizon K p lam dt) := by ring
  rw [hneg, Real.exp_neg, exp_neg_mul_effectiveHorizon hlam hp_nonneg hp_sum]

theorem dt_le_effectiveHorizon {K : ℕ} {p : ℕ → ℝ} {lam dt : ℝ}
    (hlam : 0 < lam) (hdt : 0 ≤ dt)
    (hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k)
    (hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1) :
    dt ≤ effectiveHorizon K p lam dt := by
  have hlog : Real.log (horizonDiscountSum K p lam dt) ≤ -lam * dt :=
    (Real.log_le_log (horizonDiscountSum_pos hp_nonneg hp_sum)
      (horizonDiscountSum_le_exp_neg hlam.le hdt hp_nonneg hp_sum)).trans_eq (Real.log_exp _)
  rw [effectiveHorizon, le_div_iff₀ hlam]
  linarith

theorem effectiveHorizon_nonneg {K : ℕ} {p : ℕ → ℝ} {lam dt : ℝ}
    (hlam : 0 < lam) (hdt : 0 ≤ dt)
    (hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k)
    (hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1) :
    0 ≤ effectiveHorizon K p lam dt :=
  hdt.trans (dt_le_effectiveHorizon hlam hdt hp_nonneg hp_sum)

theorem effectiveHorizon_le_mul_dt {K : ℕ} {p : ℕ → ℝ} {lam dt : ℝ}
    (hlam : 0 < lam) (hdt : 0 ≤ dt)
    (hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k)
    (hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1) :
    effectiveHorizon K p lam dt ≤ (K : ℝ) * dt := by
  have hlog : -lam * K * dt ≤ Real.log (horizonDiscountSum K p lam dt) :=
    (Real.log_exp (-lam * K * dt)).symm.trans_le
      (Real.log_le_log (Real.exp_pos _)
        (exp_neg_mul_le_horizonDiscountSum hlam.le hdt hp_nonneg hp_sum))
  rw [effectiveHorizon, div_le_iff₀ hlam]
  linarith

theorem effectiveHorizon_le_expected_horizon {K : ℕ} {p : ℕ → ℝ} {lam dt : ℝ}
    (hlam : 0 < lam)
    (hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k)
    (hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1) :
    effectiveHorizon K p lam dt ≤ ∑ k ∈ Finset.Icc 1 K, p k * ((k : ℝ) * dt) := by
  have hjensen := convexOn_exp.map_sum_le (t := Finset.Icc 1 K) (w := p)
    (p := fun k : ℕ ↦ -lam * (k : ℝ) * dt) hp_nonneg hp_sum (fun _ _ ↦ Set.mem_univ _)
  have hsum :
      (∑ k ∈ Finset.Icc 1 K, p k • (-lam * (k : ℝ) * dt)) =
        -lam * ∑ k ∈ Finset.Icc 1 K, p k * ((k : ℝ) * dt) := by
    simp only [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hrhs :
      (∑ k ∈ Finset.Icc 1 K, p k • Real.exp (-lam * (k : ℝ) * dt)) =
        horizonDiscountSum K p lam dt := rfl
  rw [hsum, hrhs] at hjensen
  have hlog : -lam * ∑ k ∈ Finset.Icc 1 K, p k * ((k : ℝ) * dt) ≤
      Real.log (horizonDiscountSum K p lam dt) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hjensen)
  rw [effectiveHorizon, div_le_iff₀ hlam]
  linarith

/-! ### Horizon-Aware Decision Alignment -/

/-- Normalized Lyapunov-discounted horizon weight
$\tilde{w}_k = Z^{-1} p_k \exp(-\lambda k \Delta t)$. -/
@[nolint defsWithUnderscore]
noncomputable def normalizedHorizonWeight (K : ℕ) (p : ℕ → ℝ) (lam dt : ℝ) (k : ℕ) : ℝ :=
  (horizonDiscountSum K p lam dt)⁻¹ * (p k * Real.exp (-lam * k * dt))

theorem normalizedHorizonWeight_def (K : ℕ) (p : ℕ → ℝ) (lam dt : ℝ) (k : ℕ) :
    normalizedHorizonWeight K p lam dt k =
      (horizonDiscountSum K p lam dt)⁻¹ * (p k * Real.exp (-lam * k * dt)) := by
  rfl

theorem normalizedHorizonWeight_nonneg {K : ℕ} {p : ℕ → ℝ} {lam dt : ℝ} {k : ℕ}
    (hk : 0 ≤ p k) (hp_nonneg : ∀ j ∈ Finset.Icc 1 K, 0 ≤ p j) :
    0 ≤ normalizedHorizonWeight K p lam dt k :=
  mul_nonneg (inv_nonneg.mpr (horizonDiscountSum_nonneg hp_nonneg))
    (mul_nonneg hk (Real.exp_pos _).le)

theorem sum_normalizedHorizonWeight {K : ℕ} {p : ℕ → ℝ} {lam dt : ℝ}
    (hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k)
    (hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1) :
    ∑ k ∈ Finset.Icc 1 K, normalizedHorizonWeight K p lam dt k = 1 := by
  simp only [normalizedHorizonWeight, ← Finset.mul_sum]
  exact inv_mul_cancel₀ (horizonDiscountSum_pos hp_nonneg hp_sum).ne'

/-- Unnormalized Lyapunov-weighted horizon-aligned utility
$U(h) = \sum_{k=1}^K p_k \exp(-\lambda k \Delta t) U_k(h)$. -/
@[nolint defsWithUnderscore]
noncomputable def horizonAlignedUtility {H : Type*} (K : ℕ) (p : ℕ → ℝ) (lam dt : ℝ)
    (U : ℕ → H → ℝ) (h : H) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, p k * Real.exp (-lam * k * dt) * U k h

theorem horizonAlignedUtility_def {H : Type*} (K : ℕ) (p : ℕ → ℝ) (lam dt : ℝ)
    (U : ℕ → H → ℝ) (h : H) :
    horizonAlignedUtility K p lam dt U h =
      ∑ k ∈ Finset.Icc 1 K, p k * Real.exp (-lam * k * dt) * U k h := by
  rfl

/-- Normalized Lyapunov-weighted horizon-aligned utility
$\tilde{U}(h) = Z^{-1} U(h) = \sum_{k=1}^K \tilde{w}_k U_k(h)$. -/
@[nolint defsWithUnderscore]
noncomputable def normalizedAlignedUtility {H : Type*} (K : ℕ) (p : ℕ → ℝ) (lam dt : ℝ)
    (U : ℕ → H → ℝ) (h : H) : ℝ :=
  (horizonDiscountSum K p lam dt)⁻¹ * horizonAlignedUtility K p lam dt U h

theorem normalizedAlignedUtility_def {H : Type*} (K : ℕ) (p : ℕ → ℝ) (lam dt : ℝ)
    (U : ℕ → H → ℝ) (h : H) :
    normalizedAlignedUtility K p lam dt U h =
      (horizonDiscountSum K p lam dt)⁻¹ * horizonAlignedUtility K p lam dt U h := by
  rfl

theorem normalizedAlignedUtility_eq_sum {H : Type*} (K : ℕ) (p : ℕ → ℝ) (lam dt : ℝ)
    (U : ℕ → H → ℝ) (h : H) :
    normalizedAlignedUtility K p lam dt U h =
      ∑ k ∈ Finset.Icc 1 K, normalizedHorizonWeight K p lam dt k * U k h := by
  simp only [normalizedAlignedUtility, horizonAlignedUtility, normalizedHorizonWeight,
    Finset.mul_sum, mul_assoc]

theorem normalizedAlignedUtility_eq_exp_mul {H : Type*} {K : ℕ} {p : ℕ → ℝ} {lam dt : ℝ}
    (hlam : lam ≠ 0)
    (hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k)
    (hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1)
    (U : ℕ → H → ℝ) (h : H) :
    normalizedAlignedUtility K p lam dt U h =
      Real.exp (lam * effectiveHorizon K p lam dt) * horizonAlignedUtility K p lam dt U h := by
  rw [normalizedAlignedUtility, exp_mul_effectiveHorizon hlam hp_nonneg hp_sum]

theorem lipschitzWith_normalizedAlignedUtility_of_forall {H : Type*} [PseudoMetricSpace H]
    {K : ℕ} {p : ℕ → ℝ} {lam dt : ℝ} {U : ℕ → H → ℝ} {L_U : ℝ≥0}
    (hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k)
    (hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1)
    (hLip : ∀ k ∈ Finset.Icc 1 K, LipschitzWith L_U (U k)) :
    LipschitzWith L_U (normalizedAlignedUtility K p lam dt U) := by
  refine LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_
  simp only [Real.dist_eq, normalizedAlignedUtility_eq_sum]
  calc
    |∑ k ∈ Finset.Icc 1 K, normalizedHorizonWeight K p lam dt k * U k h₁ -
        ∑ k ∈ Finset.Icc 1 K, normalizedHorizonWeight K p lam dt k * U k h₂|
        = |∑ k ∈ Finset.Icc 1 K,
            normalizedHorizonWeight K p lam dt k * (U k h₁ - U k h₂)| := by
          simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    _ ≤ ∑ k ∈ Finset.Icc 1 K,
          |normalizedHorizonWeight K p lam dt k * (U k h₁ - U k h₂)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.Icc 1 K,
          normalizedHorizonWeight K p lam dt k * |U k h₁ - U k h₂| :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [abs_mul, abs_of_nonneg (normalizedHorizonWeight_nonneg (hp_nonneg k hk) hp_nonneg)]
    _ ≤ ∑ k ∈ Finset.Icc 1 K,
          normalizedHorizonWeight K p lam dt k * ((L_U : ℝ) * dist h₁ h₂) :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (by simpa [Real.dist_eq] using (hLip k hk).dist_le_mul h₁ h₂)
          (normalizedHorizonWeight_nonneg (hp_nonneg k hk) hp_nonneg)
    _ = (L_U : ℝ) * dist h₁ h₂ := by
      rw [← Finset.sum_mul, sum_normalizedHorizonWeight hp_nonneg hp_sum, one_mul]

/-- Deterministic model selection returning a maximizer of an empirical utility objective `empU`
over a nonempty finite candidate pool `S`. -/
@[nolint defsWithUnderscore]
noncomputable def horizonAlignedSelect {H : Type*} (S : Finset H) (hS : S.Nonempty)
    (empU : H → ℝ) : H :=
  Classical.choose (S.exists_max_image empU hS)

theorem horizonAlignedSelect_def {H : Type*} (S : Finset H) (hS : S.Nonempty)
    (empU : H → ℝ) :
    horizonAlignedSelect S hS empU = Classical.choose (S.exists_max_image empU hS) := by
  rfl

theorem horizonAlignedSelect_mem {H : Type*} {S : Finset H} (hS : S.Nonempty) (empU : H → ℝ) :
    horizonAlignedSelect S hS empU ∈ S :=
  (Classical.choose_spec (S.exists_max_image empU hS)).1

theorem horizonAlignedSelect_isMaxOn {H : Type*} {S : Finset H} (hS : S.Nonempty) (empU : H → ℝ) :
    ∀ h ∈ S, empU h ≤ empU (horizonAlignedSelect S hS empU) :=
  (Classical.choose_spec (S.exists_max_image empU hS)).2

theorem isMaxOn_horizonAlignedSelect {H : Type*} {S : Finset H} (hS : S.Nonempty) (empU : H → ℝ) :
    IsMaxOn empU (S : Set H) (horizonAlignedSelect S hS empU) :=
  fun h hh ↦ horizonAlignedSelect_isMaxOn hS empU h hh

theorem isMaxOn_horizonAlignedUtility_iff_normalized {H : Type*} {K : ℕ} {p : ℕ → ℝ}
    {lam dt : ℝ} (hZ : 0 < horizonDiscountSum K p lam dt) (U : ℕ → H → ℝ)
    (S : Set H) (hstar : H) :
    IsMaxOn (horizonAlignedUtility K p lam dt U) S hstar ↔
      IsMaxOn (normalizedAlignedUtility K p lam dt U) S hstar := by
  have hinv : 0 < (horizonDiscountSum K p lam dt)⁻¹ := inv_pos.mpr hZ
  constructor <;> intro hmax h hh
  · dsimp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.mem_ofPred_eq]
    rw [normalizedAlignedUtility, normalizedAlignedUtility]
    exact mul_le_mul_of_nonneg_left (hmax hh) hinv.le
  · have hmul := hmax hh
    simp only [normalizedAlignedUtility] at hmul
    exact (mul_le_mul_iff_right₀ hinv).mp hmul

/-! ### Empirical Utilities and Sub-Gaussian Concentration -/

/-- Single-rollout normalized horizon-aligned sample utility for model `h` on sample `j`. -/
@[nolint defsWithUnderscore]
noncomputable def normalizedSampleUtility {E A H Ω : Type*} (K : ℕ) (p : ℕ → ℝ) (lam dt : ℝ)
    (u : E → A → ℝ) (a : ℕ → H → A) (X : ℕ → ℕ → Ω → E) (h : H) (j : ℕ) (ω : Ω) : ℝ :=
  (horizonDiscountSum K p lam dt)⁻¹ *
    ∑ k ∈ Finset.Icc 1 K, p k * Real.exp (-lam * k * dt) * u (X j k ω) (a k h)

theorem normalizedSampleUtility_def {E A H Ω : Type*} (K : ℕ) (p : ℕ → ℝ) (lam dt : ℝ)
    (u : E → A → ℝ) (a : ℕ → H → A) (X : ℕ → ℕ → Ω → E) (h : H) (j : ℕ) (ω : Ω) :
    normalizedSampleUtility K p lam dt u a X h j ω =
      (horizonDiscountSum K p lam dt)⁻¹ *
        ∑ k ∈ Finset.Icc 1 K, p k * Real.exp (-lam * k * dt) * u (X j k ω) (a k h) := by
  rfl

theorem normalizedSampleUtility_eq_sum {E A H Ω : Type*} (K : ℕ) (p : ℕ → ℝ) (lam dt : ℝ)
    (u : E → A → ℝ) (a : ℕ → H → A) (X : ℕ → ℕ → Ω → E) (h : H) (j : ℕ) (ω : Ω) :
    normalizedSampleUtility K p lam dt u a X h j ω =
      ∑ k ∈ Finset.Icc 1 K, normalizedHorizonWeight K p lam dt k * u (X j k ω) (a k h) := by
  simp only [normalizedSampleUtility, normalizedHorizonWeight, Finset.mul_sum, mul_assoc]

/-- Empirical average of normalized horizon-aligned utility over `N` validation rollouts. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalNormalizedUtility {E A H Ω : Type*} (K N : ℕ) (p : ℕ → ℝ) (lam dt : ℝ)
    (u : E → A → ℝ) (a : ℕ → H → A) (X : ℕ → ℕ → Ω → E) (h : H) (ω : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, normalizedSampleUtility K p lam dt u a X h j ω

theorem empiricalNormalizedUtility_def {E A H Ω : Type*} (K N : ℕ) (p : ℕ → ℝ) (lam dt : ℝ)
    (u : E → A → ℝ) (a : ℕ → H → A) (X : ℕ → ℕ → Ω → E) (h : H) (ω : Ω) :
    empiricalNormalizedUtility K N p lam dt u a X h ω =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, normalizedSampleUtility K p lam dt u a X h j ω := by
  rfl

theorem hasSubgaussianMGF_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {c₁ c₂ : ℝ≥0} (hX : HasSubgaussianMGF X c₁ μ) (hc : c₁ ≤ c₂) :
    HasSubgaussianMGF X c₂ μ where
  integrable_exp_mul := hX.integrable_exp_mul
  mgf_le t := by
    refine (hX.mgf_le t).trans (Real.exp_le_exp.mpr ?_)
    have hle : (c₁ : ℝ) ≤ (c₂ : ℝ) := hc
    have ht : 0 ≤ t ^ 2 / 2 := by positivity
    nlinarith

private lemma hasSubgaussianMGF_sum_nonempty {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ι → Ω → ℝ} {c : ι → ℝ≥0} {s : Finset ι} (hs : s.Nonempty)
    (hf : ∀ i ∈ s, HasSubgaussianMGF (f i) (c i) μ) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, f i ω) ((∑ i ∈ s, (c i).sqrt) ^ 2) μ := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht_ne ih =>
    simp only [Finset.sum_cons]
    have ha : HasSubgaussianMGF (f a) (c a) μ := hf a (Finset.mem_cons_self a t)
    have hrest : HasSubgaussianMGF (fun ω ↦ ∑ i ∈ t, f i ω) ((∑ i ∈ t, (c i).sqrt) ^ 2) μ :=
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    simpa [NNReal.sqrt_sq] using ha.add hrest

theorem hasSubgaussianMGF_normalizedSampleUtility {E A H Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {K : ℕ} {p : ℕ → ℝ} {lam dt σ₀ : ℝ} {σ : ℕ → ℝ}
    {u : E → A → ℝ} {a : ℕ → H → A} {X : ℕ → ℕ → Ω → E} {U : ℕ → H → ℝ} {h : H} {j : ℕ}
    (hlam : lam ≠ 0)
    (hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k)
    (hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1)
    (hσ : ∀ k ∈ Finset.Icc 1 K, 0 ≤ σ k ∧ σ k ≤ σ₀ * Real.exp (lam * k * dt))
    (h_subG : ∀ k ∈ Finset.Icc 1 K,
      HasSubgaussianMGF (fun ω ↦ u (X j k ω) (a k h) - U k h) ⟨σ k ^ 2, sq_nonneg _⟩ μ) :
    HasSubgaussianMGF
      (fun ω ↦ normalizedSampleUtility K p lam dt u a X h j ω -
        normalizedAlignedUtility K p lam dt U h)
      ⟨(σ₀ * Real.exp (lam * effectiveHorizon K p lam dt)) ^ 2, sq_nonneg _⟩ μ := by
  have hIcc_ne : (Finset.Icc 1 K).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hp_sum
    linarith
  let w : ℕ → ℝ := normalizedHorizonWeight K p lam dt
  let c_term : ℕ → ℝ≥0 := fun k ↦ ⟨w k ^ 2, sq_nonneg _⟩ * ⟨σ k ^ 2, sq_nonneg _⟩
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      HasSubgaussianMGF (fun ω ↦ w k * (u (X j k ω) (a k h) - U k h)) (c_term k) μ :=
    fun k hk ↦ (h_subG k hk).const_mul (w k)
  have hsum := hasSubgaussianMGF_sum_nonempty hIcc_ne hterm
  have hfun : (fun ω ↦ ∑ k ∈ Finset.Icc 1 K, w k * (u (X j k ω) (a k h) - U k h)) =
      (fun ω ↦ normalizedSampleUtility K p lam dt u a X h j ω -
        normalizedAlignedUtility K p lam dt U h) := by
    ext ω
    rw [normalizedSampleUtility_eq_sum, normalizedAlignedUtility_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by dsimp [w]; ring
  rw [hfun] at hsum
  have hbound :
      ((∑ k ∈ Finset.Icc 1 K, (c_term k).sqrt) ^ 2 : ℝ≥0) ≤
        ⟨(σ₀ * Real.exp (lam * effectiveHorizon K p lam dt)) ^ 2, sq_nonneg _⟩ := by
    change ((∑ k ∈ Finset.Icc 1 K, (c_term k).sqrt : ℝ≥0) : ℝ) ^ 2 ≤
      (σ₀ * Real.exp (lam * effectiveHorizon K p lam dt)) ^ 2
    have hsqrt_le : (∑ k ∈ Finset.Icc 1 K, ((c_term k).sqrt : ℝ)) ≤
        σ₀ * Real.exp (lam * effectiveHorizon K p lam dt) := by
      calc
        ∑ k ∈ Finset.Icc 1 K, ((c_term k).sqrt : ℝ)
            = ∑ k ∈ Finset.Icc 1 K, Real.sqrt (w k ^ 2 * σ k ^ 2) :=
              Finset.sum_congr rfl fun k _ ↦ by
                have hsq : ((c_term k).sqrt : ℝ) ^ 2 = w k ^ 2 * σ k ^ 2 := by
                  rw [← NNReal.coe_pow, NNReal.sq_sqrt]; rfl
                rw [← hsq, Real.sqrt_sq (NNReal.coe_nonneg _)]
        _ = ∑ k ∈ Finset.Icc 1 K, w k * σ k :=
            Finset.sum_congr rfl fun k hk ↦ by
              have hw : 0 ≤ w k := normalizedHorizonWeight_nonneg (hp_nonneg k hk) hp_nonneg
              rw [← mul_pow, Real.sqrt_sq (mul_nonneg hw (hσ k hk).1)]
        _ ≤ ∑ k ∈ Finset.Icc 1 K, w k * (σ₀ * Real.exp (lam * k * dt)) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hσ k hk).2
              (normalizedHorizonWeight_nonneg (hp_nonneg k hk) hp_nonneg)
        _ = ∑ k ∈ Finset.Icc 1 K, (horizonDiscountSum K p lam dt)⁻¹ * σ₀ * p k :=
            Finset.sum_congr rfl fun k _ ↦ by
              dsimp [w, normalizedHorizonWeight]
              have hexp : Real.exp (-lam * k * dt) * Real.exp (lam * k * dt) = 1 := by
                rw [← Real.exp_add]; simp [add_comm]
              calc
                (horizonDiscountSum K p lam dt)⁻¹ * (p k * Real.exp (-lam * k * dt)) *
                    (σ₀ * Real.exp (lam * k * dt))
                    = (horizonDiscountSum K p lam dt)⁻¹ * σ₀ * p k *
                        (Real.exp (-lam * k * dt) * Real.exp (lam * k * dt)) := by ring
                _ = (horizonDiscountSum K p lam dt)⁻¹ * σ₀ * p k := by rw [hexp, mul_one]
        _ = (horizonDiscountSum K p lam dt)⁻¹ * σ₀ * ∑ k ∈ Finset.Icc 1 K, p k :=
          (Finset.mul_sum _ _ _).symm
        _ = σ₀ * Real.exp (lam * effectiveHorizon K p lam dt) := by
          rw [hp_sum, mul_one, ← exp_mul_effectiveHorizon hlam hp_nonneg hp_sum, mul_comm]
    have hnonneg_lhs : 0 ≤ (∑ k ∈ Finset.Icc 1 K, ((c_term k).sqrt : ℝ)) :=
      Finset.sum_nonneg fun k _ ↦ NNReal.coe_nonneg _
    have hcoe : ((∑ k ∈ Finset.Icc 1 K, (c_term k).sqrt : ℝ≥0) : ℝ) =
        ∑ k ∈ Finset.Icc 1 K, ((c_term k).sqrt : ℝ) := by push_cast; rfl
    rw [hcoe]
    exact pow_le_pow_left₀ hnonneg_lhs hsqrt_le 2
  exact hasSubgaussianMGF_mono hsum hbound

theorem hasSubgaussianMGF_normalizedSampleUtility_of_mem_Icc {E A H Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : ℕ} {p : ℕ → ℝ} {lam dt σ₀ : ℝ} {B : ℕ → ℝ}
    {u : E → A → ℝ} {a : ℕ → H → A} {X : ℕ → ℕ → Ω → E} {U : ℕ → H → ℝ} {h : H} {j : ℕ}
    (hlam : lam ≠ 0)
    (hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k)
    (hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1)
    (hm : ∀ k ∈ Finset.Icc 1 K, AEMeasurable (fun ω ↦ u (X j k ω) (a k h)) μ)
    (hb : ∀ k ∈ Finset.Icc 1 K, ∀ᵐ ω ∂μ, u (X j k ω) (a k h) ∈ Set.Icc (-B k) (B k))
    (hU : ∀ k ∈ Finset.Icc 1 K, U k h = ∫ ω, u (X j k ω) (a k h) ∂μ)
    (hB : ∀ k ∈ Finset.Icc 1 K, B k ≤ σ₀ * Real.exp (lam * k * dt)) :
    HasSubgaussianMGF
      (fun ω ↦ normalizedSampleUtility K p lam dt u a X h j ω -
        normalizedAlignedUtility K p lam dt U h)
      ⟨(σ₀ * Real.exp (lam * effectiveHorizon K p lam dt)) ^ 2, sq_nonneg _⟩ μ := by
  have hB_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ B k := fun k hk ↦ by
    obtain ⟨ω, hω⟩ := (hb k hk).exists
    linarith [hω.1, hω.2]
  refine hasSubgaussianMGF_normalizedSampleUtility hlam hp_nonneg hp_sum
    (fun k hk ↦ ⟨hB_nonneg k hk, hB k hk⟩) fun k hk ↦ ?_
  have h_hoeff := hasSubgaussianMGF_of_mem_Icc (hm k hk) (hb k hk)
  have h1 : (fun ω ↦ u (X j k ω) (a k h) - U k h) =
      (fun ω ↦ u (X j k ω) (a k h) - ∫ x, u (X j k x) (a k h) ∂μ) := by
    ext ω; rw [hU k hk]
  have h2 : (⟨B k ^ 2, sq_nonneg _⟩ : ℝ≥0) = (‖B k - -B k‖₊ / (2 : ℝ≥0)) ^ 2 := by
    apply NNReal.coe_injective
    change B k ^ 2 = (‖B k - -B k‖ / 2) ^ 2
    rw [Real.norm_of_nonneg (by linarith [hB_nonneg k hk])]; ring
  rw [h1, h2]
  exact h_hoeff

theorem iIndepFun_normalizedSampleUtility {E A H Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {K N : ℕ} {p : ℕ → ℝ} {lam dt : ℝ}
    {u : E → A → ℝ} {a : ℕ → H → A} {X : ℕ → ℕ → Ω → E} {h : H}
    (h_indep : iIndepFun (fun (j : Fin N) ω (k : ℕ) ↦ X j k ω) μ)
    (hu_meas : ∀ k ∈ Finset.Icc 1 K, Measurable (fun e ↦ u e (a k h))) :
    iIndepFun (fun (j : Fin N) ω ↦ normalizedSampleUtility K p lam dt u a X h j ω) μ := by
  let φ : (ℕ → E) → ℝ := fun traj ↦
    (horizonDiscountSum K p lam dt)⁻¹ *
      ∑ k ∈ Finset.Icc 1 K, p k * Real.exp (-lam * k * dt) * u (traj k) (a k h)
  have hφ : Measurable φ := measurable_const.mul (Finset.measurable_sum _ fun k hk ↦
    measurable_const.mul ((hu_meas k hk).comp (measurable_pi_apply k)))
  exact h_indep.comp (fun _ ↦ φ) (fun _ ↦ hφ)

theorem hasSubgaussianMGF_empiricalNormalizedUtility {E A H Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {K N : ℕ} {p : ℕ → ℝ} {lam dt σ₀ : ℝ} {σ : ℕ → ℝ}
    {u : E → A → ℝ} {a : ℕ → H → A} {X : ℕ → ℕ → Ω → E} {U : ℕ → H → ℝ} {h : H}
    (hN : 1 ≤ N) (hlam : lam ≠ 0)
    (hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k)
    (hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1)
    (hσ : ∀ k ∈ Finset.Icc 1 K, 0 ≤ σ k ∧ σ k ≤ σ₀ * Real.exp (lam * k * dt))
    (h_subG : ∀ j < N, ∀ k ∈ Finset.Icc 1 K,
      HasSubgaussianMGF (fun ω ↦ u (X j k ω) (a k h) - U k h) ⟨σ k ^ 2, sq_nonneg _⟩ μ)
    (h_indep : iIndepFun (fun (j : Fin N) ω ↦ normalizedSampleUtility K p lam dt u a X h j ω) μ) :
    HasSubgaussianMGF
      (fun ω ↦ empiricalNormalizedUtility K N p lam dt u a X h ω -
        normalizedAlignedUtility K p lam dt U h)
      (NNReal.mk ((σ₀ * Real.exp (lam * effectiveHorizon K p lam dt)) ^ 2 / (N : ℝ))
        (by positivity)) μ := by
  let c₀ : ℝ≥0 := NNReal.mk ((σ₀ * Real.exp (lam * effectiveHorizon K p lam dt)) ^ 2) (sq_nonneg _)
  let scale : ℝ := (N : ℝ)⁻¹
  let shift : ℝ := normalizedAlignedUtility K p lam dt U h
  let Y : Fin N → Ω → ℝ := fun j ω ↦
    scale * (normalizedSampleUtility K p lam dt u a X h j ω - shift)
  have hY_indep : iIndepFun Y μ :=
    h_indep.comp (fun _ x ↦ scale * (x - shift))
      (fun _ ↦ measurable_const.mul (measurable_id.sub_const shift))
  have hY_subG : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      HasSubgaussianMGF (Y j) (NNReal.mk (scale ^ 2) (sq_nonneg _) * c₀) μ := fun j _ ↦
    (hasSubgaussianMGF_normalizedSampleUtility hlam hp_nonneg hp_sum hσ
      (h_subG j j.isLt)).const_mul scale
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hY_indep hY_subG
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfun : (fun ω ↦ ∑ j : Fin N, Y j ω) =
      (fun ω ↦ empiricalNormalizedUtility K N p lam dt u a X h ω - shift) := by
    ext ω
    calc
      ∑ j : Fin N, Y j ω
          = ∑ j ∈ Finset.range N,
              scale * (normalizedSampleUtility K p lam dt u a X h j ω - shift) := by
            simpa [Y] using Fin.sum_univ_eq_sum_range
              (fun j ↦ scale * (normalizedSampleUtility K p lam dt u a X h j ω - shift)) N
      _ = scale * ((∑ j ∈ Finset.range N, normalizedSampleUtility K p lam dt u a X h j ω) -
            (N : ℝ) * shift) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
      _ = empiricalNormalizedUtility K N p lam dt u a X h ω - shift := by
          simp only [empiricalNormalizedUtility, scale, mul_sub]
          rw [← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
  have hparam :
      (∑ _j : Fin N, (NNReal.mk (scale ^ 2) (sq_nonneg _) * c₀) : ℝ≥0) =
        NNReal.mk ((σ₀ * Real.exp (lam * effectiveHorizon K p lam dt)) ^ 2 / (N : ℝ))
          (by positivity) := by
    apply NNReal.coe_injective
    have hcoe_c₀ : (c₀ : ℝ) = (σ₀ * Real.exp (lam * effectiveHorizon K p lam dt)) ^ 2 := rfl
    have hcoe_sc : (NNReal.mk (scale ^ 2) (sq_nonneg _) : ℝ) = scale ^ 2 := rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast]
    rw [hcoe_sc, hcoe_c₀]
    change (N : ℝ) * ((N : ℝ)⁻¹ ^ 2 * (σ₀ * Real.exp (lam * effectiveHorizon K p lam dt)) ^ 2) =
      (σ₀ * Real.exp (lam * effectiveHorizon K p lam dt)) ^ 2 / (N : ℝ)
    field_simp
  rw [hfun, hparam] at hsum
  exact hsum

private lemma exp_sq_eq_two_mul {x : ℝ} : Real.exp x ^ 2 = Real.exp (2 * x) := by
  rw [← Real.exp_nat_mul]; norm_num

theorem measureReal_abs_empiricalNormalizedUtility_sub_ge_le {E A H Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {K N : ℕ} {p : ℕ → ℝ} {lam dt σ₀ ε : ℝ} {σ : ℕ → ℝ}
    {u : E → A → ℝ} {a : ℕ → H → A} {X : ℕ → ℕ → Ω → E} {U : ℕ → H → ℝ} {h : H}
    (hN : 1 ≤ N) (hlam : lam ≠ 0)
    (hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k)
    (hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1)
    (hε : 0 < ε) (hσ₀ : 0 < σ₀)
    (hσ : ∀ k ∈ Finset.Icc 1 K, 0 ≤ σ k ∧ σ k ≤ σ₀ * Real.exp (lam * k * dt))
    (h_subG : ∀ j < N, ∀ k ∈ Finset.Icc 1 K,
      HasSubgaussianMGF (fun ω ↦ u (X j k ω) (a k h) - U k h) ⟨σ k ^ 2, sq_nonneg _⟩ μ)
    (h_indep : iIndepFun (fun (j : Fin N) ω ↦ normalizedSampleUtility K p lam dt u a X h j ω) μ) :
    μ.real {ω | ε / 2 ≤
      |empiricalNormalizedUtility K N p lam dt u a X h ω -
        normalizedAlignedUtility K p lam dt U h|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 /
        (8 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt))) := by
  have hG := hasSubgaussianMGF_empiricalNormalizedUtility hN hlam hp_nonneg hp_sum hσ h_subG h_indep
  have h1 := hG.measure_ge_le (ε := ε / 2) (by positivity)
  have h2 := hG.neg.measure_ge_le (ε := ε / 2) (by positivity)
  have hcoe_v :
      ((NNReal.mk ((σ₀ * Real.exp (lam * effectiveHorizon K p lam dt)) ^ 2 / (N : ℝ))
        (by positivity) : ℝ≥0) : ℝ) =
      (σ₀ * Real.exp (lam * effectiveHorizon K p lam dt)) ^ 2 / (N : ℝ) := rfl
  rw [hcoe_v] at h1 h2
  have hsplit := TauCeti.measureReal_le_abs_le_add (μ := μ)
    (f := fun ω ↦ empiricalNormalizedUtility K N p lam dt u a X h ω -
      normalizedAlignedUtility K p lam dt U h) (ε := ε / 2)
  refine (hsplit.trans (add_le_add h1 h2)).trans_eq ?_
  rw [← two_mul]; congr 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [mul_pow, exp_sq_eq_two_mul]; field_simp; norm_num

theorem measureReal_abs_empiricalNormalizedUtility_sub_target_ge_le {E A H Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {K N : ℕ} {p : ℕ → ℝ} {lam dt σ₀ ε t : ℝ}
    {σ : ℕ → ℝ} {u : E → A → ℝ} {a : ℕ → H → A} {X : ℕ → ℕ → Ω → E} {U : ℕ → H → ℝ} {h : H}
    (hN : 1 ≤ N) (hlam : lam ≠ 0)
    (hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k)
    (hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1)
    (hσ₀ : 0 < σ₀)
    (hσ : ∀ k ∈ Finset.Icc 1 K, 0 ≤ σ k ∧ σ k ≤ σ₀ * Real.exp (lam * k * dt))
    (h_subG : ∀ j < N, ∀ k ∈ Finset.Icc 1 K,
      HasSubgaussianMGF (fun ω ↦ u (X j k ω) (a k h) - U k h) ⟨σ k ^ 2, sq_nonneg _⟩ μ)
    (h_indep : iIndepFun (fun (j : Fin N) ω ↦ normalizedSampleUtility K p lam dt u a X h j ω) μ)
    (hct : |normalizedAlignedUtility K p lam dt U h - t| ≤ ε / 2) :
    μ.real {ω | ε ≤ |empiricalNormalizedUtility K N p lam dt u a X h ω - t|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 /
        (8 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt))) := by
  have hG := hasSubgaussianMGF_empiricalNormalizedUtility hN hlam hp_nonneg hp_sum hσ h_subG h_indep
  refine (TauCeti.Probability.measureReal_abs_sub_ge_le_of_hasSubgaussianMGF hG hct).trans_eq ?_
  congr 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcoe_v :
      ((NNReal.mk ((σ₀ * Real.exp (lam * effectiveHorizon K p lam dt)) ^ 2 / (N : ℝ))
        (by positivity) : ℝ≥0) : ℝ) =
      (σ₀ * Real.exp (lam * effectiveHorizon K p lam dt)) ^ 2 / (N : ℝ) := rfl
  rw [hcoe_v, mul_pow, exp_sq_eq_two_mul]; field_simp; norm_num

theorem horizonAlignedSelect_pac_sample_complexity {E A H Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K N : ℕ} {p : ℕ → ℝ} {lam dt σ₀ ε δ : ℝ} {σ : ℕ → ℝ}
    {u : E → A → ℝ} {a : ℕ → H → A} {X : ℕ → ℕ → Ω → E} {U : ℕ → H → ℝ}
    {S : Finset H} (hS : S.Nonempty)
    (hN : 1 ≤ N) (hlam : lam ≠ 0)
    (hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k)
    (hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1)
    (hε : 0 < ε) (hδ : 0 < δ) (hσ₀ : 0 < σ₀)
    (hσ : ∀ k ∈ Finset.Icc 1 K, 0 ≤ σ k ∧ σ k ≤ σ₀ * Real.exp (lam * k * dt))
    (h_subG : ∀ h ∈ S, ∀ j < N, ∀ k ∈ Finset.Icc 1 K,
      HasSubgaussianMGF (fun ω ↦ u (X j k ω) (a k h) - U k h) ⟨σ k ^ 2, sq_nonneg _⟩ μ)
    (h_indep : ∀ h ∈ S,
      iIndepFun (fun (j : Fin N) ω ↦ normalizedSampleUtility K p lam dt u a X h j ω) μ)
    (h_samples :
      (8 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt) / ε ^ 2) *
        (Real.log (S.card : ℝ) + Real.log (2 / δ)) ≤ (N : ℝ)) :
    1 - δ ≤ μ.real {ω | ∀ h ∈ S,
      normalizedAlignedUtility K p lam dt U h - ε ≤
        normalizedAlignedUtility K p lam dt U
          (horizonAlignedSelect S hS
            (fun h' ↦ empiricalNormalizedUtility K N p lam dt u a X h' ω))} := by
  let empU : H → Ω → ℝ := fun h ω ↦ empiricalNormalizedUtility K N p lam dt u a X h ω
  let trueU : H → ℝ := fun h ↦ normalizedAlignedUtility K p lam dt U h
  let bad : H → Set Ω := fun h ↦ {ω | ε / 2 ≤ |empU h ω - trueU h|}
  let fail : Set Ω := ⋃ h ∈ S, bad h
  have h_fail_nullMeas : NullMeasurableSet fail μ := by
    refine NullMeasurableSet.biUnion (Finset.countable_toSet S) fun h hh ↦ ?_
    have hG := hasSubgaussianMGF_empiricalNormalizedUtility hN hlam hp_nonneg hp_sum hσ
      (h_subG h hh) (h_indep h hh)
    exact (continuous_abs.measurable.comp_aemeasurable hG.aemeasurable).nullMeasurableSet_preimage
      measurableSet_Ici
  have h_single_le : ∀ h ∈ S, μ.real (bad h) ≤ δ / (S.card : ℝ) := by
    intro h hh
    refine (measureReal_abs_empiricalNormalizedUtility_sub_ge_le hN hlam hp_nonneg hp_sum
      hε hσ₀ hσ (h_subG h hh) (h_indep h hh)).trans ?_
    have hdenom : 0 < 8 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt) := by positivity
    have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
    have hexp_arg :
        Real.log (S.card : ℝ) + Real.log (2 / δ) ≤
          (N : ℝ) * ε ^ 2 / (8 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt)) := by
      have h1 := mul_le_mul_of_nonneg_right h_samples (by positivity : 0 ≤ ε ^ 2)
      have h2 :
          (8 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt) / ε ^ 2) *
              (Real.log (S.card : ℝ) + Real.log (2 / δ)) * ε ^ 2 =
            (8 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt)) *
              (Real.log (S.card : ℝ) + Real.log (2 / δ)) := by field_simp
      rw [h2] at h1
      exact (le_div_iff₀ hdenom).mpr (by linarith)
    have hlog_eq :
        Real.log (δ / (2 * (S.card : ℝ))) = -(Real.log (S.card : ℝ) + Real.log (2 / δ)) := by
      rw [Real.log_div hδ.ne' (by positivity), Real.log_mul two_ne_zero hScard_pos.ne',
        Real.log_div two_ne_zero hδ.ne']; ring
    have hlog :
        -(N : ℝ) * ε ^ 2 / (8 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt)) ≤
          Real.log (δ / (2 * (S.card : ℝ))) := by
      rw [hlog_eq]
      have hneg :
          -(N : ℝ) * ε ^ 2 / (8 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt)) =
            -((N : ℝ) * ε ^ 2 /
              (8 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt))) := by ring
      rw [hneg]; linarith
    have hexp_le :
        Real.exp (-(N : ℝ) * ε ^ 2 /
          (8 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt))) ≤
            δ / (2 * (S.card : ℝ)) :=
      (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (by positivity))
    calc
      2 * Real.exp (-(N : ℝ) * ε ^ 2 /
          (8 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt)))
          ≤ 2 * (δ / (2 * (S.card : ℝ))) := by gcongr
      _ = δ / (S.card : ℝ) := by field_simp
  have h_fail_le : μ.real fail ≤ δ := by
    have hScard_ne : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
    calc
      μ.real fail ≤ ∑ h ∈ S, μ.real (bad h) := measureReal_biUnion_finset_le S bad
      _ ≤ ∑ _h ∈ S, δ / (S.card : ℝ) := Finset.sum_le_sum h_single_le
      _ = δ := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ δ hScard_ne]
  have h_subset : failᶜ ⊆ {ω | ∀ h ∈ S,
      trueU h - ε ≤ trueU (horizonAlignedSelect S hS (fun h' ↦ empU h' ω))} := by
    intro ω hω h hh
    have hgood : ∀ x ∈ S, |empU x ω - trueU x| < ε / 2 := fun x hx ↦ by
      by_contra hbad; push Not at hbad; exact hω (Set.mem_biUnion hx hbad)
    let h_star := horizonAlignedSelect S hS (fun h' ↦ empU h' ω)
    have h1 : trueU h - empU h ω < ε / 2 :=
      lt_of_le_of_lt (le_abs_self _) (by simpa [abs_sub_comm] using hgood h hh)
    have h2 : empU h_star ω - trueU h_star < ε / 2 :=
      lt_of_le_of_lt (le_abs_self _) (hgood h_star (horizonAlignedSelect_mem hS _))
    linarith [horizonAlignedSelect_isMaxOn hS (fun h' ↦ empU h' ω) h hh]
  have hcompl : 1 - δ ≤ μ.real failᶜ := by
    rw [probReal_compl_eq_one_sub₀ h_fail_nullMeas]; linarith
  exact hcompl.trans (measureReal_mono h_subset (measure_ne_top μ _))

theorem horizonAlignedSelect_covering_net_pac {E A H Ω : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K N d : ℕ} {p : ℕ → ℝ} {lam dt σ₀ ε δ L_U C_net : ℝ} {σ : ℕ → ℝ}
    {u : E → A → ℝ} {a : ℕ → H → A} {X : ℕ → ℕ → Ω → E} {U : ℕ → H → ℝ}
    {M_ball : Set H} {S : Finset H} (hM : M_ball.Nonempty) (hS : S.Nonempty)
    (hN : 1 ≤ N) (hlam : lam ≠ 0)
    (hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k)
    (hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1)
    (hε : 0 < ε) (hδ : 0 < δ) (hσ₀ : 0 < σ₀) (hL_U : 0 < L_U) (hC_net : 0 < C_net)
    (hLip : LipschitzWith (Real.toNNReal L_U) (normalizedAlignedUtility K p lam dt U))
    (h_net : ∀ h ∈ M_ball, ∃ h' ∈ S, dist h h' ≤ ε / (3 * L_U))
    (h_card : (S.card : ℝ) ≤ (C_net / (ε / (3 * L_U))) ^ d)
    (hσ : ∀ k ∈ Finset.Icc 1 K, 0 ≤ σ k ∧ σ k ≤ σ₀ * Real.exp (lam * k * dt))
    (h_subG : ∀ h ∈ S, ∀ j < N, ∀ k ∈ Finset.Icc 1 K,
      HasSubgaussianMGF (fun ω ↦ u (X j k ω) (a k h) - U k h) ⟨σ k ^ 2, sq_nonneg _⟩ μ)
    (h_indep : ∀ h ∈ S,
      iIndepFun (fun (j : Fin N) ω ↦ normalizedSampleUtility K p lam dt u a X h j ω) μ)
    (h_samples :
      (72 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt) / ε ^ 2) *
        ((d : ℝ) * Real.log (3 * C_net * L_U / ε) + Real.log (2 / δ)) ≤ (N : ℝ)) :
    1 - δ ≤ μ.real {ω |
      sSup (normalizedAlignedUtility K p lam dt U '' M_ball) - ε ≤
        normalizedAlignedUtility K p lam dt U
          (horizonAlignedSelect S hS
            (fun h' ↦ empiricalNormalizedUtility K N p lam dt u a X h' ω))} := by
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hratio_eq : C_net / (ε / (3 * L_U)) = 3 * C_net * L_U / ε := by field_simp
  have hlog_card : Real.log (S.card : ℝ) ≤ (d : ℝ) * Real.log (3 * C_net * L_U / ε) := by
    rw [hratio_eq] at h_card
    exact (Real.log_le_log hScard_pos h_card).trans_eq (Real.log_pow _ d)
  have h_samples_eps3 :
      (8 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt) / (ε / 3) ^ 2) *
        (Real.log (S.card : ℝ) + Real.log (2 / δ)) ≤ (N : ℝ) := by
    have hcoeff_eq :
        8 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt) / (ε / 3) ^ 2 =
          72 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt) / ε ^ 2 := by ring
    rw [hcoeff_eq]
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add_left hlog_card _) (by positivity))
      h_samples
  have h_pac := horizonAlignedSelect_pac_sample_complexity hS hN hlam hp_nonneg hp_sum
    (ε := ε / 3) (by positivity) hδ hσ₀ hσ h_subG h_indep h_samples_eps3
  have h_subset :
      {ω | ∀ h' ∈ S,
        normalizedAlignedUtility K p lam dt U h' - ε / 3 ≤
          normalizedAlignedUtility K p lam dt U
            (horizonAlignedSelect S hS
              (fun h'' ↦ empiricalNormalizedUtility K N p lam dt u a X h'' ω))} ⊆
      {ω |
        sSup (normalizedAlignedUtility K p lam dt U '' M_ball) - ε ≤
          normalizedAlignedUtility K p lam dt U
            (horizonAlignedSelect S hS
              (fun h'' ↦ empiricalNormalizedUtility K N p lam dt u a X h'' ω))} := by
    intro ω hω
    let h_star := horizonAlignedSelect S hS
      (fun h'' ↦ empiricalNormalizedUtility K N p lam dt u a X h'' ω)
    have h_sup : sSup (normalizedAlignedUtility K p lam dt U '' M_ball) ≤
        normalizedAlignedUtility K p lam dt U h_star + 2 * ε / 3 := by
      refine csSup_le (hM.image _) ?_
      rintro y ⟨h, hm, rfl⟩
      obtain ⟨h', hh', hdist⟩ := h_net h hm
      have hlip_ineq :
          |normalizedAlignedUtility K p lam dt U h - normalizedAlignedUtility K p lam dt U h'| ≤
            L_U * dist h h' := by
        simpa [Real.dist_eq, Real.coe_toNNReal L_U hL_U.le] using hLip.dist_le_mul h h'
      have hcancel : L_U * (ε / (3 * L_U)) = ε / 3 := by field_simp
      have hdiff1 :
          normalizedAlignedUtility K p lam dt U h - normalizedAlignedUtility K p lam dt U h' ≤
            ε / 3 := by
        linarith [(le_abs_self _).trans hlip_ineq, mul_le_mul_of_nonneg_left hdist hL_U.le]
      linarith [hω h' hh']
    rw [Set.mem_ofPred_eq]; linarith
  exact h_pac.trans (measureReal_mono h_subset (measure_ne_top μ _))

/-! ### Non-Vacuity Witness on Concrete Finite Pool and Product Space -/

/-- Non-vacuous intended-domain witness verifying that all hypotheses of
`horizonAlignedSelect_pac_sample_complexity` hold jointly on a concrete two-model pool (`Fin 2`),
two correlated horizons (`K = 2`), Rademacher product validation samples (`Measure.pi`), and a
continuous asymmetric newsvendor utility. -/
theorem pac_sample_complexity_nonvacuous_witness :
    ∃ (N K : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (p : ℕ → ℝ) (lam dt σ₀ ε δ : ℝ) (σ : ℕ → ℝ)
      (u : ℝ → ℝ → ℝ) (a : ℕ → Fin 2 → ℝ) (X : ℕ → ℕ → Ω → ℝ) (U : ℕ → Fin 2 → ℝ)
      (S : Finset (Fin 2)) (hS : S.Nonempty),
      IsProbabilityMeasure μ ∧
      1 ≤ K ∧ 1 ≤ N ∧ 0 < lam ∧ 0 < dt ∧
      (∀ k ∈ Finset.Icc 1 K, 0 ≤ p k) ∧
      (∑ k ∈ Finset.Icc 1 K, p k = 1) ∧
      0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < σ₀ ∧
      (∀ k ∈ Finset.Icc 1 K, 0 ≤ σ k ∧ σ k ≤ σ₀ * Real.exp (lam * k * dt)) ∧
      (∀ h ∈ S, ∀ j < N, ∀ k ∈ Finset.Icc 1 K,
        HasSubgaussianMGF (fun ω ↦ u (X j k ω) (a k h) - U k h) ⟨σ k ^ 2, sq_nonneg _⟩ μ) ∧
      (∀ h ∈ S,
        iIndepFun (fun (j : Fin N) ω ↦ normalizedSampleUtility K p lam dt u a X h j ω) μ) ∧
      (8 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt) / ε ^ 2) *
        (Real.log (S.card : ℝ) + Real.log (2 / δ)) ≤ (N : ℝ) ∧
      normalizedAlignedUtility K p lam dt U 0 ≠ normalizedAlignedUtility K p lam dt U 1 ∧
      1 - δ ≤ μ.real {ω | ∀ h ∈ S,
        normalizedAlignedUtility K p lam dt U h - ε ≤
          normalizedAlignedUtility K p lam dt U
            (horizonAlignedSelect S hS
              (fun h' ↦ empiricalNormalizedUtility K N p lam dt u a X h' ω))} := by
  let N : ℕ := 200000
  let K : ℕ := 2
  let ν : Measure Bool := (2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)
  have hν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  let μ : Measure (Fin N → Bool) := Measure.pi (fun _ : Fin N ↦ ν)
  let rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  let p : ℕ → ℝ := fun _ ↦ 1 / 2
  let lam : ℝ := 1; let dt : ℝ := 1; let σ₀ : ℝ := 3; let ε : ℝ := 1; let δ : ℝ := 1 / 2
  let σ : ℕ → ℝ := fun k ↦ 3 * (k : ℝ)
  let u : ℝ → ℝ → ℝ := fun x act ↦ -max (3 * (x - act)) (act - x)
  let a : ℕ → Fin 2 → ℝ := fun k h ↦ if h = 0 then 0 else (k : ℝ)
  let X : ℕ → ℕ → (Fin N → Bool) → ℝ := fun j k ω ↦
    if hj : j < N then (k : ℝ) * rad (ω ⟨j, hj⟩) else 0
  let U : ℕ → Fin 2 → ℝ := fun k h ↦ if h = 0 then -2 * (k : ℝ) else -(k : ℝ)
  let S : Finset (Fin 2) := Finset.univ
  have hS : S.Nonempty := ⟨0, Finset.mem_univ _⟩
  have hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k := fun _ _ ↦ by norm_num [p]
  have hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1 := by
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    simp only [K, hIcc]; norm_num [p]
  have hσ : ∀ k ∈ Finset.Icc 1 K, 0 ≤ σ k ∧ σ k ≤ σ₀ * Real.exp (lam * k * dt) := by
    intro k hk
    have hk_cases : k = 1 ∨ k = 2 := by rw [Finset.mem_Icc] at hk; omega
    refine ⟨by positivity, ?_⟩
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rcases hk_cases with rfl | rfl
    · simp only [σ, σ₀, lam, dt, Nat.cast_one, mul_one]; linarith
    · have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      simp only [σ, σ₀, lam, dt, Nat.cast_ofNat, mul_one, one_mul]; nlinarith
  have h_subG : ∀ h ∈ S, ∀ j < N, ∀ k ∈ Finset.Icc 1 K,
      HasSubgaussianMGF (fun ω ↦ u (X j k ω) (a k h) - U k h) ⟨σ k ^ 2, sq_nonneg _⟩ μ := by
    intro h _ j hj k hk
    have hk_cases : k = 1 ∨ k = 2 := by rw [Finset.mem_Icc] at hk; omega
    let jfin : Fin N := ⟨j, hj⟩
    have hmeas_eval : Measurable (fun ω : Fin N → Bool ↦ ω jfin) := measurable_pi_apply jfin
    have hm : AEMeasurable (fun ω ↦ u (X j k ω) (a k h)) μ := by
      have hX_eq : (fun ω ↦ u (X j k ω) (a k h)) =
          (fun b : Bool ↦ u ((k : ℝ) * rad b) (a k h)) ∘ (fun ω ↦ ω jfin) := by
        ext ω; simp [X, hj, jfin]
      exact hX_eq ▸ (Measurable.of_discrete.comp hmeas_eval).aemeasurable
    have hb : ∀ᵐ ω ∂μ, u (X j k ω) (a k h) ∈ Set.Icc (-σ k) (σ k) := by
      refine ae_of_all _ fun ω ↦ ?_
      simp only [X, hj, ↓reduceDIte, Set.mem_Icc]
      fin_cases h <;> rcases hk_cases with rfl | rfl <;> cases ω jfin <;>
        simp [rad, a, u, σ] <;> norm_num
    have hU_eq : U k h = ∫ ω, u (X j k ω) (a k h) ∂μ := by
      let g : Bool → ℝ := fun b ↦ u ((k : ℝ) * rad b) (a k h)
      have hcomp : (fun ω : Fin N → Bool ↦ u (X j k ω) (a k h)) = fun ω ↦ g (ω jfin) := by
        ext ω; simp [g, X, hj, jfin]
      have hmp := measurePreserving_eval (fun _ : Fin N ↦ ν) jfin
      have hint_eq : ∫ ω, g (ω jfin) ∂μ = ∫ b, g b ∂ν := by
        rw [← hmp.map_eq,
          integral_map hmeas_eval.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
      have hdirac_int : ∫ b, g b ∂ν = (g true + g false) / 2 := by
        have hfi : ∀ x : Bool, Integrable g (Measure.dirac x) := fun _ ↦
          integrable_dirac eNorm_lt_top
        simp only [ν, integral_smul_measure, integral_add_measure (hfi true) (hfi false),
          integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; ring
      rw [hcomp, hint_eq, hdirac_int]
      fin_cases h <;> rcases hk_cases with rfl | rfl <;> simp [g, rad, a, u, U] <;> norm_num
    have h_hoeff := hasSubgaussianMGF_of_mem_Icc hm hb
    have h1 : (fun ω ↦ u (X j k ω) (a k h) - U k h) =
        (fun ω ↦ u (X j k ω) (a k h) - ∫ x, u (X j k x) (a k h) ∂μ) := by
      ext ω; rw [hU_eq]
    have h2 : (⟨σ k ^ 2, sq_nonneg _⟩ : ℝ≥0) = (‖σ k - -σ k‖₊ / (2 : ℝ≥0)) ^ 2 := by
      apply NNReal.coe_injective; change σ k ^ 2 = (‖σ k - -σ k‖ / 2) ^ 2
      rw [Real.norm_of_nonneg (by linarith [(hσ k hk).1])]; ring
    rw [h1, h2]; exact h_hoeff
  have h_indep : ∀ h ∈ S,
      iIndepFun (fun (j : Fin N) ω ↦ normalizedSampleUtility K p lam dt u a X h j ω) μ := by
    intro h _
    have h_coord := iIndepFun_pi (μ := fun _ : Fin N ↦ ν) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
    let ψ : Fin N → Bool → ℝ := fun _ b ↦ (horizonDiscountSum K p lam dt)⁻¹ *
      ∑ k ∈ Finset.Icc 1 K, p k * Real.exp (-lam * k * dt) * u ((k : ℝ) * rad b) (a k h)
    have h_eq : (fun (j : Fin N) ω ↦ normalizedSampleUtility K p lam dt u a X h j ω) =
        fun j ↦ ψ j ∘ (fun ω ↦ ω j) := by ext j ω; simp [ψ, normalizedSampleUtility, X, j.isLt]
    exact h_eq ▸ h_coord.comp ψ fun _ ↦ Measurable.of_discrete
  have h_samples :
      (8 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt) / ε ^ 2) *
        (Real.log (S.card : ℝ) + Real.log (2 / δ)) ≤ (N : ℝ) := by
    have hKeff : effectiveHorizon K p lam dt ≤ 2 := by
      simpa [K, lam, dt] using effectiveHorizon_le_mul_dt (p := p) (K := K) (lam := lam) (dt := dt)
        (by norm_num) (by norm_num) hp_nonneg hp_sum
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have h1 : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
        linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
      have hmul : 1 = Real.exp (1 / 2) * Real.exp (-1 / 2) := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp1 : Real.exp (1 : ℝ) < 4 := by
      have hadd : Real.exp (1 : ℝ) = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp4 : Real.exp (4 : ℝ) < 256 := by
      have h2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h4 : Real.exp (4 : ℝ) = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      have h2_lt : Real.exp (2 : ℝ) < 16 := by nlinarith [Real.exp_pos (1 : ℝ)]
      nlinarith [Real.exp_pos (2 : ℝ)]
    have hexp_bound : Real.exp (2 * lam * effectiveHorizon K p lam dt) ≤ 256 :=
      (Real.exp_le_exp.mpr (by nlinarith)).trans hexp4.le
    have hlog_bound : Real.log (S.card : ℝ) + Real.log (2 / δ) < 3 := by
      have hScard : (S.card : ℝ) = 2 := by simp [S]
      have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have h8_lt_e3 : (8 : ℝ) < Real.exp 3 := by
        have h3 : Real.exp (3 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 : ℝ)]
      have hlog8 : Real.log 8 < 3 :=
        (Real.log_lt_log (by norm_num) h8_lt_e3).trans_eq (Real.log_exp 3)
      have hadd : Real.log 2 + Real.log (2 / δ) = Real.log 8 := by
        rw [← Real.log_mul (by norm_num) (by norm_num [δ])]; norm_num [δ]
      rw [hScard]; linarith
    have hlog_pos : 0 ≤ Real.log (S.card : ℝ) + Real.log (2 / δ) := by
      have hScard : (S.card : ℝ) = 2 := by simp [S]
      rw [hScard]
      exact add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num [δ]))
    have hA_le : 8 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt) / ε ^ 2 ≤
        72 * 256 := by
      have hsimp : 8 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt) / ε ^ 2 =
          72 * Real.exp (2 * lam * effectiveHorizon K p lam dt) := by simp [σ₀, ε]; ring
      rw [hsimp]; linarith [hexp_bound]
    have hprod_le := mul_le_mul_of_nonneg_right hA_le hlog_pos
    nlinarith
  have hU_distinct :
      normalizedAlignedUtility K p lam dt U 0 ≠ normalizedAlignedUtility K p lam dt U 1 := by
    have hZpos : 0 < horizonDiscountSum K p lam dt := horizonDiscountSum_pos hp_nonneg hp_sum
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    have h0 : horizonAlignedUtility K p lam dt U 0 =
        2 * horizonAlignedUtility K p lam dt U 1 := by
      simp only [horizonAlignedUtility, K, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), U,
        Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
    have h1_neg : horizonAlignedUtility K p lam dt U 1 < 0 := by
      simp only [horizonAlignedUtility, K, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), U,
        Fin.isValue, one_ne_zero, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat]
      have hp1 : 0 < p 1 * Real.exp (-lam * 1 * dt) := by positivity [p]
      have hp2 : 0 < p 2 * Real.exp (-lam * 2 * dt) := by positivity [p]
      linarith
    intro heq; rw [normalizedAlignedUtility, normalizedAlignedUtility, h0] at heq
    linarith [mul_left_cancel₀ (inv_pos.mpr hZpos).ne' heq]
  have h_pac := horizonAlignedSelect_pac_sample_complexity hS (by omega : 1 ≤ N)
    (by norm_num : lam ≠ 0) hp_nonneg hp_sum (by norm_num : 0 < ε) (by norm_num : 0 < δ)
    (by norm_num : 0 < σ₀) hσ h_subG h_indep h_samples
  exact ⟨N, K, Fin N → Bool, inferInstance, μ, p, lam, dt, σ₀, ε, δ, σ, u, a, X, U, S, hS,
    inferInstance, by decide, by decide, by norm_num, by norm_num, hp_nonneg, hp_sum,
    by norm_num, by norm_num, by norm_num, by norm_num, hσ, h_subG, h_indep, h_samples,
    hU_distinct, h_pac⟩

/-- Non-vacuous intended-domain witness verifying that all hypotheses of
`horizonAlignedSelect_covering_net_pac` hold jointly on the uncountable parameter ball `[0, 1] ⊆ ℝ`
with a 2-point `(ε / 3)`-covering net, `d = 1`, `L_U = 1`, `δ = 1 / 2`, and Rademacher product
validation rollouts. -/
theorem covering_net_pac_nonvacuous_witness :
    ∃ (N K d : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (p : ℕ → ℝ) (lam dt σ₀ ε δ L_U C_net : ℝ) (σ : ℕ → ℝ)
      (u : ℝ → ℝ → ℝ) (a : ℕ → ℝ → ℝ) (X : ℕ → ℕ → Ω → ℝ) (U : ℕ → ℝ → ℝ)
      (M_ball : Set ℝ) (S : Finset ℝ) (hS : S.Nonempty),
      IsProbabilityMeasure μ ∧
      M_ball.Nonempty ∧
      1 ≤ K ∧ 1 ≤ N ∧ 0 < lam ∧ 0 < dt ∧
      (∀ k ∈ Finset.Icc 1 K, 0 ≤ p k) ∧
      (∑ k ∈ Finset.Icc 1 K, p k = 1) ∧
      0 < ε ∧ 0 < δ ∧ δ < 1 ∧ 0 < σ₀ ∧ 0 < L_U ∧ 0 < C_net ∧
      LipschitzWith (Real.toNNReal L_U) (normalizedAlignedUtility K p lam dt U) ∧
      (∀ h ∈ M_ball, ∃ h' ∈ S, dist h h' ≤ ε / (3 * L_U)) ∧
      (S.card : ℝ) ≤ (C_net / (ε / (3 * L_U))) ^ d ∧
      (∀ k ∈ Finset.Icc 1 K, 0 ≤ σ k ∧ σ k ≤ σ₀ * Real.exp (lam * k * dt)) ∧
      (∀ h ∈ S, ∀ j < N, ∀ k ∈ Finset.Icc 1 K,
        HasSubgaussianMGF (fun ω ↦ u (X j k ω) (a k h) - U k h) ⟨σ k ^ 2, sq_nonneg _⟩ μ) ∧
      (∀ h ∈ S,
        iIndepFun (fun (j : Fin N) ω ↦ normalizedSampleUtility K p lam dt u a X h j ω) μ) ∧
      (72 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt) / ε ^ 2) *
        ((d : ℝ) * Real.log (3 * C_net * L_U / ε) + Real.log (2 / δ)) ≤ (N : ℝ) ∧
      1 - δ ≤ μ.real {ω |
        sSup (normalizedAlignedUtility K p lam dt U '' M_ball) - ε ≤
          normalizedAlignedUtility K p lam dt U
            (horizonAlignedSelect S hS
              (fun h' ↦ empiricalNormalizedUtility K N p lam dt u a X h' ω))} := by
  let N : ℕ := 1200000
  let K : ℕ := 2
  let d : ℕ := 1
  let ν : Measure Bool := (2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)
  have hν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  let μ : Measure (Fin N → Bool) := Measure.pi (fun _ : Fin N ↦ ν)
  let rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  let p : ℕ → ℝ := fun _ ↦ 1 / 2
  let lam : ℝ := 1; let dt : ℝ := 1; let σ₀ : ℝ := 3
  let ε : ℝ := 3 / 4; let δ : ℝ := 1 / 2; let L_U : ℝ := 1; let C_net : ℝ := 1
  let σ : ℕ → ℝ := fun k ↦ 3 * (k : ℝ)
  let u : ℝ → ℝ → ℝ := fun x act ↦ -max (3 * (x - act)) (act - x)
  let a : ℕ → ℝ → ℝ := fun _ h ↦ h
  let X : ℕ → ℕ → (Fin N → Bool) → ℝ := fun j k ω ↦
    if hj : j < N then (k : ℝ) * rad (ω ⟨j, hj⟩) else 0
  let U : ℕ → ℝ → ℝ := fun k h ↦ h - 2 * (k : ℝ)
  let M_ball : Set ℝ := Set.Icc (0 : ℝ) 1
  let S : Finset ℝ := {1 / 4, 3 / 4}
  have hM : M_ball.Nonempty := ⟨0, by simp [M_ball]⟩
  have hS : S.Nonempty := ⟨1 / 4, by simp [S]⟩
  have hp_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k := fun _ _ ↦ by norm_num [p]
  have hp_sum : ∑ k ∈ Finset.Icc 1 K, p k = 1 := by
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    simp only [K, hIcc]; norm_num [p]
  have hLip : LipschitzWith (Real.toNNReal L_U) (normalizedAlignedUtility K p lam dt U) := by
    have hL_eq : Real.toNNReal L_U = (1 : ℝ≥0) := by simp [L_U]
    rw [hL_eq]
    refine lipschitzWith_normalizedAlignedUtility_of_forall hp_nonneg hp_sum fun k _ ↦ ?_
    refine LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_
    simp only [U, Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show (h₁ - 2 * (k : ℝ)) - (h₂ - 2 * (k : ℝ)) = h₁ - h₂ by ring]
  have h_net : ∀ h ∈ M_ball, ∃ h' ∈ S, dist h h' ≤ ε / (3 * L_U) := by
    intro h hh
    rcases le_total h (1 / 2) with hle | hgt
    · refine ⟨1 / 4, by simp [S], ?_⟩
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hh.1, show ε / (3 * L_U) = 1 / 4 by norm_num [ε, L_U]]
    · refine ⟨3 / 4, by simp [S], ?_⟩
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hh.2, show ε / (3 * L_U) = 1 / 4 by norm_num [ε, L_U]]
  have h_card : (S.card : ℝ) ≤ (C_net / (ε / (3 * L_U))) ^ d := by
    have hSc : (S.card : ℝ) = 2 := by
      have hne : (1 / 4 : ℝ) ≠ 3 / 4 := by norm_num
      dsimp only [S]
      rw [Finset.card_pair hne]
      norm_num
    rw [hSc]
    norm_num [C_net, ε, L_U, d]
  have hσ : ∀ k ∈ Finset.Icc 1 K, 0 ≤ σ k ∧ σ k ≤ σ₀ * Real.exp (lam * k * dt) := by
    intro k hk
    have hk_cases : k = 1 ∨ k = 2 := by rw [Finset.mem_Icc] at hk; omega
    refine ⟨by positivity, ?_⟩
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rcases hk_cases with rfl | rfl
    · simp only [σ, σ₀, lam, dt, Nat.cast_one, mul_one]; linarith
    · have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      simp only [σ, σ₀, lam, dt, Nat.cast_ofNat, mul_one, one_mul]; nlinarith
  have h_subG : ∀ h ∈ S, ∀ j < N, ∀ k ∈ Finset.Icc 1 K,
      HasSubgaussianMGF (fun ω ↦ u (X j k ω) (a k h) - U k h) ⟨σ k ^ 2, sq_nonneg _⟩ μ := by
    intro h hh j hj k hk
    have hk_cases : k = 1 ∨ k = 2 := by rw [Finset.mem_Icc] at hk; omega
    have hh_cases : h = 1 / 4 ∨ h = 3 / 4 := by simpa [S] using hh
    let jfin : Fin N := ⟨j, hj⟩
    have hmeas_eval : Measurable (fun ω : Fin N → Bool ↦ ω jfin) := measurable_pi_apply jfin
    have hm : AEMeasurable (fun ω ↦ u (X j k ω) (a k h)) μ := by
      have hX_eq : (fun ω ↦ u (X j k ω) (a k h)) =
          (fun b : Bool ↦ u ((k : ℝ) * rad b) (a k h)) ∘ (fun ω ↦ ω jfin) := by
        ext ω; simp [X, hj, jfin]
      exact hX_eq ▸ (Measurable.of_discrete.comp hmeas_eval).aemeasurable
    have hb : ∀ᵐ ω ∂μ, u (X j k ω) (a k h) ∈ Set.Icc (-σ k) (σ k) := by
      refine ae_of_all _ fun ω ↦ ?_
      simp only [X, hj, ↓reduceDIte, Set.mem_Icc]
      rcases hh_cases with rfl | rfl <;> rcases hk_cases with rfl | rfl <;> cases ω jfin <;>
        simp [rad, a, u, σ] <;> norm_num
    have hU_eq : U k h = ∫ ω, u (X j k ω) (a k h) ∂μ := by
      let g : Bool → ℝ := fun b ↦ u ((k : ℝ) * rad b) (a k h)
      have hcomp : (fun ω : Fin N → Bool ↦ u (X j k ω) (a k h)) = fun ω ↦ g (ω jfin) := by
        ext ω; simp [g, X, hj, jfin]
      have hmp := measurePreserving_eval (fun _ : Fin N ↦ ν) jfin
      have hint_eq : ∫ ω, g (ω jfin) ∂μ = ∫ b, g b ∂ν := by
        rw [← hmp.map_eq,
          integral_map hmeas_eval.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
      have hdirac_int : ∫ b, g b ∂ν = (g true + g false) / 2 := by
        have hfi : ∀ x : Bool, Integrable g (Measure.dirac x) := fun _ ↦
          integrable_dirac eNorm_lt_top
        simp only [ν, integral_smul_measure, integral_add_measure (hfi true) (hfi false),
          integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; ring
      rw [hcomp, hint_eq, hdirac_int]
      rcases hh_cases with rfl | rfl <;> rcases hk_cases with rfl | rfl <;>
        simp [g, rad, a, u, U] <;> norm_num
    have h_hoeff := hasSubgaussianMGF_of_mem_Icc hm hb
    have h1 : (fun ω ↦ u (X j k ω) (a k h) - U k h) =
        (fun ω ↦ u (X j k ω) (a k h) - ∫ x, u (X j k x) (a k h) ∂μ) := by
      ext ω; rw [hU_eq]
    have h2 : (⟨σ k ^ 2, sq_nonneg _⟩ : ℝ≥0) = (‖σ k - -σ k‖₊ / (2 : ℝ≥0)) ^ 2 := by
      apply NNReal.coe_injective; change σ k ^ 2 = (‖σ k - -σ k‖ / 2) ^ 2
      rw [Real.norm_of_nonneg (by linarith [(hσ k hk).1])]; ring
    rw [h1, h2]; exact h_hoeff
  have h_indep : ∀ h ∈ S,
      iIndepFun (fun (j : Fin N) ω ↦ normalizedSampleUtility K p lam dt u a X h j ω) μ := by
    intro h _
    have h_coord := iIndepFun_pi (μ := fun _ : Fin N ↦ ν) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
    let ψ : Fin N → Bool → ℝ := fun _ b ↦ (horizonDiscountSum K p lam dt)⁻¹ *
      ∑ k ∈ Finset.Icc 1 K, p k * Real.exp (-lam * k * dt) * u ((k : ℝ) * rad b) (a k h)
    have h_eq : (fun (j : Fin N) ω ↦ normalizedSampleUtility K p lam dt u a X h j ω) =
        fun j ↦ ψ j ∘ (fun ω ↦ ω j) := by ext j ω; simp [ψ, normalizedSampleUtility, X, j.isLt]
    exact h_eq ▸ h_coord.comp ψ fun _ ↦ Measurable.of_discrete
  have h_samples :
      (72 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt) / ε ^ 2) *
        ((d : ℝ) * Real.log (3 * C_net * L_U / ε) + Real.log (2 / δ)) ≤ (N : ℝ) := by
    have hKeff : effectiveHorizon K p lam dt ≤ 2 := by
      simpa [K, lam, dt] using effectiveHorizon_le_mul_dt (p := p) (K := K) (lam := lam) (dt := dt)
        (by norm_num) (by norm_num) hp_nonneg hp_sum
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have h1 : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
        linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
      have hmul : 1 = Real.exp (1 / 2) * Real.exp (-1 / 2) := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp1 : Real.exp (1 : ℝ) < 4 := by
      have hadd : Real.exp (1 : ℝ) = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp4 : Real.exp (4 : ℝ) < 256 := by
      have h2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h4 : Real.exp (4 : ℝ) = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      have h2_lt : Real.exp (2 : ℝ) < 16 := by nlinarith [Real.exp_pos (1 : ℝ)]
      nlinarith [Real.exp_pos (2 : ℝ)]
    have hexp_bound : Real.exp (2 * lam * effectiveHorizon K p lam dt) ≤ 256 :=
      (Real.exp_le_exp.mpr (by nlinarith)).trans hexp4.le
    have hlog_bound :
        (d : ℝ) * Real.log (3 * C_net * L_U / ε) + Real.log (2 / δ) < 4 := by
      have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have h16_lt_e4 : (16 : ℝ) < Real.exp 4 := by
        have h2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have h4 : Real.exp (4 : ℝ) = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
        have h4_lt : (4 : ℝ) < Real.exp 2 := by nlinarith [Real.exp_pos (1 : ℝ)]
        nlinarith [Real.exp_pos (2 : ℝ)]
      have hlog16 : Real.log 16 < 4 :=
        (Real.log_lt_log (by norm_num) h16_lt_e4).trans_eq (Real.log_exp 4)
      have harg : 3 * C_net * L_U / ε = 4 := by norm_num [C_net, L_U, ε]
      have hadd : (d : ℝ) * Real.log 4 + Real.log (2 / δ) = Real.log 16 := by
        simp only [d, Nat.cast_one, one_mul]
        rw [← Real.log_mul (by norm_num) (by norm_num [δ])]
        norm_num [δ]
      rw [harg, hadd]
      exact hlog16
    have hlog_pos : 0 ≤ (d : ℝ) * Real.log (3 * C_net * L_U / ε) + Real.log (2 / δ) := by
      have harg : 3 * C_net * L_U / ε = 4 := by norm_num [C_net, L_U, ε]
      rw [harg]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num)))
        (Real.log_nonneg (by norm_num [δ]))
    have hA_le :
        72 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt) / ε ^ 2 ≤
          1152 * 256 := by
      have hsimp :
          72 * σ₀ ^ 2 * Real.exp (2 * lam * effectiveHorizon K p lam dt) / ε ^ 2 =
            1152 * Real.exp (2 * lam * effectiveHorizon K p lam dt) := by
        simp [σ₀, ε]; ring
      rw [hsimp]
      linarith [hexp_bound]
    have hprod_le := mul_le_mul_of_nonneg_right hA_le hlog_pos
    nlinarith
  have h_pac := horizonAlignedSelect_covering_net_pac hM hS (by omega : 1 ≤ N)
    (by norm_num : lam ≠ 0) hp_nonneg hp_sum (by norm_num : 0 < ε) (by norm_num : 0 < δ)
    (by norm_num : 0 < σ₀) (by norm_num : 0 < L_U) (by norm_num : 0 < C_net)
    hLip h_net h_card hσ h_subG h_indep h_samples
  exact ⟨N, K, d, Fin N → Bool, inferInstance, μ, p, lam, dt, σ₀, ε, δ, L_U, C_net, σ,
    u, a, X, U, M_ball, S, hS, inferInstance, hM, by decide, by decide, by norm_num, by norm_num,
    hp_nonneg, hp_sum, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hLip, h_net, h_card, hσ, h_subG, h_indep, h_samples, h_pac⟩

end Papers.arxiv_2605_05218
