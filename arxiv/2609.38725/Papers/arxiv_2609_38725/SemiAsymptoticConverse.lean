module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Joint Source-Channel Coding
   of Gaussian Sources over Block Erasure Channels: Nonasymptotic Bounds and Channel-Uniform
   Normal Approximations", arXiv:2609.38725 (v2), https://arxiv.org/abs/2609.38725v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38725.Codes
public import Papers.arxiv_2609_38725.LocalQuadraticCLT
public import Papers.arxiv_2609_38725.SphericalCap
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2609_38725.GaussianSmoothing
import Papers.arxiv_2609_38725.NonasymptoticConverse
import Papers.arxiv_2609_38725.SphericalCapCLT
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Channel-Uniform Semi-Asymptotic Converse for GMS–BLEC Coding

Maximal spherical-cap normal approximation, exponential random-threshold representation,
Poisson–binomial and Gaussian-smoothed normal converse bounds, and channel-uniform semi-asymptotic
converse for `arXiv:2609.38725v2` under standard Lean axioms:

1. **Maximal-cap local quadratic expansion and Kolmogorov normal approximation**: beta-integral
   factorization of `maximalSourceCap`, uniform bounds on `capCorrection k (δ / υ)`, uniform
   logarithmic remainder expansion, local quadratic expansion around `υ = 1`, and
   threshold-uniform $O(k^{-1/2})$ normal approximation with constants depending only on
   $\delta = d / \sigma^2$.
2. **Exponential random-threshold representation**: exact identity
   $\max\{0, 1 - e^{-x}\} = \mathbb{P}[E < x]$ under $E \sim \mathrm{Exp}(1)$, Fubini
   representation of `sphericalCapConverseBound`
   ($\mathcal{B}_{n, k} = \mathbb{P}[A_k(\Upsilon) - J_n - E > 0]$), and domination by
   `nonasymptoticConverseBound` and admissible code excess-distortion probability.
3. **Poisson–binomial normal approximation for the converse**: $O(k^{-1/2})$ approximation of
   `sphericalCapConverseBound` by the Poisson–binomial Gaussian-tail mixture with constants
   $(k_1, K')$ depending only on $\delta = d / \sigma^2$.
4. **Source-induced Gaussian smoothing**: $O(k^{-1/2})$ single-normal-tail approximation of
   `sphericalCapConverseBound` with constants $(k_2, D)$ depending only on $(\delta, m)$, and the
   resulting probability lower bound on admissible codes.
5. **Channel-uniform semi-asymptotic converse**: two-regime uniform quantile inversion yielding
   the third-order converse information inequality for general randomized and deterministic
   $(d, \epsilon, n, k)$ source–channel codes with constants $(k_0, C)$ depending only on
   $(\delta = d / \sigma^2, \epsilon, m)$.

## Main declarations

- `Papers.arxiv_2609_38725.maximalSourceCap_eq_capPrefactor_mul`,
  `Papers.arxiv_2609_38725.capCorrection_div_mem_Icc`,
  `Papers.arxiv_2609_38725.exists_maximalSourceCap_log_expansion`,
  `Papers.arxiv_2609_38725.exists_maximalSourceCap_local_quadratic_expansion`,
  `Papers.arxiv_2609_38725.maximalSourceCap_normal_approximation`
- `Papers.arxiv_2609_38725.expMeasure_one_real_Iio`,
  `Papers.arxiv_2609_38725.expMeasure_one_real_Iic`,
  `Papers.arxiv_2609_38725.sphericalCapConverseBound`,
  `Papers.arxiv_2609_38725.sphericalCapConverseBound_eq_exp_fubini`,
  `Papers.arxiv_2609_38725.sphericalCapConverseBound_le_nonasymptoticConverseBound`,
  `Papers.arxiv_2609_38725.sphericalCapConverseBound_le_of_existsJSCCCode`
- `Papers.arxiv_2609_38725.abs_sphericalCapConverseBound_sub_poisson_binomial_le`,
  `Papers.arxiv_2609_38725.converse_poisson_binomial_bound_of_delta`,
  `Papers.arxiv_2609_38725.converse_poisson_binomial_bound`
- `Papers.arxiv_2609_38725.abs_sphericalCapConverseBound_sub_normal_le`,
  `Papers.arxiv_2609_38725.converse_normal_bound_of_delta`,
  `Papers.arxiv_2609_38725.converse_normal_bound`,
  `Papers.arxiv_2609_38725.converse_normal_bound_deterministic`
- `Papers.arxiv_2609_38725.channel_uniform_converse_of_delta`,
  `Papers.arxiv_2609_38725.semi_asymptotic_converse`,
  `Papers.arxiv_2609_38725.semi_asymptotic_converse_deterministic`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.38725v2`):
- Section IV, Theorem 4 (`\label{thm_semiasympconverse}`, L1347–1369), and
- Appendix F (`\label{thm_semiasympconverse_proof}`, L3227–3432).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38725

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Maximal-cap local quadratic expansion and Kolmogorov normal approximation -/

private lemma maximalSourceCap_eq_of_delta (k : ℕ) {σ d δ : ℝ} (hdδ : d / σ ^ 2 = δ) (υ : ℝ) :
    maximalSourceCap k σ d υ = maximalSourceCap k 1 δ υ := by
  rw [maximalSourceCap_def, maximalSourceCap_def, hdδ, one_pow, div_one]

private lemma gaussianRateDistortion_eq_neg_half_log {σ d δ : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) (hdδ : d / σ ^ 2 = δ) :
    gaussianRateDistortion σ d = -(1 / 2 : ℝ) * Real.log δ := by
  rw [gaussianRateDistortion_of_lt hd.1 hd.2, show σ ^ 2 / d = δ⁻¹ by rw [← hdδ, inv_div],
    Real.log_inv]
  ring

/-- Beta-integral factorization of `maximalSourceCap`: for `k ≥ 2`, `δ > 0`, `d / σ^2 = δ`, and
`υ > δ`, `maximalSourceCap k σ d υ` equals
`capPrefactor k * (δ / υ)^((k - 1)/2) * capCorrection k (δ / υ)`. -/
theorem maximalSourceCap_eq_capPrefactor_mul {k : ℕ} (hk : 2 ≤ k) {σ d δ υ : ℝ}
    (hδ : 0 < δ) (hdδ : d / σ ^ 2 = δ) (hυ : δ < υ) :
    maximalSourceCap k σ d υ =
      capPrefactor k * (δ / υ) ^ (((k : ℝ) - 1) / 2) * capCorrection k (δ / υ) := by
  have hυ_pos : 0 < υ := hδ.trans hυ
  have hs_pos : 0 < δ / υ := div_pos hδ hυ_pos
  have hs_lt1 : δ / υ < 1 := (div_lt_one hυ_pos).mpr hυ
  have h1ms_pos : 0 < 1 - δ / υ := sub_pos.mpr hs_lt1
  have ht_pos : 0 < √(1 - δ / υ) := Real.sqrt_pos.mpr h1ms_pos
  have ht_lt1 : √(1 - δ / υ) < 1 := by
    nth_rw 2 [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt h1ms_pos.le (by linarith)
  have h1mt2 : 1 - (√(1 - δ / υ)) ^ 2 = δ / υ := by
    rw [Real.sq_sqrt h1ms_pos.le]
    ring
  rw [maximalSourceCap_def, hdδ, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hυ),
    sphericalCapArea_eq_capPrefactor_mul hk ⟨ht_pos, ht_lt1⟩, h1mt2]

/-- Uniform two-sided bounds on `capCorrection k (δ / υ)` over `υ ∈ [1 - η, 1 + η]` whenever
`δ ∈ (0, 1)`, `η ∈ (0, (1 - δ) / 2)`, and `k ≥ 2`. -/
theorem capCorrection_div_mem_Icc {δ η : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hη : η ∈ Ioo (0 : ℝ) ((1 - δ) / 2)) {k : ℕ} (hk : 2 ≤ k)
    {υ : ℝ} (hυ : υ ∈ Icc (1 - η) (1 + η)) :
    capCorrection k (δ / υ) ∈ Icc (1 : ℝ) ((1 - δ / (1 - η)) ^ (-(1 / 2 : ℝ))) := by
  have h1mη_gt_δ : δ < 1 - η := by linarith [hη.1, hη.2]
  have h1mη_pos : 0 < 1 - η := hδ.1.trans h1mη_gt_δ
  have hυ_pos : 0 < υ := h1mη_pos.trans_le hυ.1
  have hs_pos : 0 < δ / υ := div_pos hδ.1 hυ_pos
  have hs_le : δ / υ ≤ δ / (1 - η) := div_le_div_of_nonneg_left hδ.1.le h1mη_pos hυ.1
  have hsmax_lt1 : δ / (1 - η) < 1 := (div_lt_one h1mη_pos).mpr h1mη_gt_δ
  have hs_Ioo : δ / υ ∈ Ioo (0 : ℝ) 1 := ⟨hs_pos, hs_le.trans_lt hsmax_lt1⟩
  refine ⟨one_le_capCorrection hk hs_Ioo, (capCorrection_le_inv_sqrt hk hs_Ioo).trans ?_⟩
  exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hsmax_lt1) (by linarith) (by norm_num)

/-- Uniform logarithmic expansion of `maximalSourceCap` on `[1 - η, 1 + η]`: for `δ ∈ (0, 1)` and
`η ∈ (0, (1 - δ) / 2)`, there exists `C > 0` depending only on `(δ, η)` such that for all `σ > 0`,
`d ∈ (0, σ^2)` with `d / σ^2 = δ`, `k ≥ 2`, and `υ ∈ [1 - η, 1 + η]`,
`maximalSourceCap k σ d υ > 0` and `-log(maximalSourceCap k σ d υ)` differs from
`k R(d) + (1/2) log k + (k/2) log υ` by at most `C`. -/
theorem exists_maximalSourceCap_log_expansion {δ η : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hη : η ∈ Ioo (0 : ℝ) ((1 - δ) / 2)) :
    ∃ C > 0,
      ∀ {σ d : ℝ}, 0 < σ → d ∈ Ioo (0 : ℝ) (σ ^ 2) → d / σ ^ 2 = δ →
        ∀ {k : ℕ}, 2 ≤ k → ∀ {υ : ℝ}, υ ∈ Icc (1 - η) (1 + η) →
          0 < maximalSourceCap k σ d υ ∧
            |-Real.log (maximalSourceCap k σ d υ) -
                ((k : ℝ) * gaussianRateDistortion σ d + (1 / 2 : ℝ) * Real.log (k : ℝ) +
                  ((k : ℝ) / 2) * Real.log υ)| ≤ C := by
  have h1mη_gt_δ : δ < 1 - η := by linarith [hη.1, hη.2]
  have h1mη_pos : 0 < 1 - η := hδ.1.trans h1mη_gt_δ
  have h1pη_pos : 0 < 1 + η := by linarith [hη.1]
  have hsmin_pos : 0 < δ / (1 + η) := div_pos hδ.1 h1pη_pos
  have hsmin_lt1 : δ / (1 + η) < 1 := (div_lt_one h1pη_pos).mpr (by linarith [hδ.2, hη.1])
  have hlog2pi : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  let C : ℝ :=
    (1 + (1 / 2 : ℝ) * Real.log (2 * Real.pi)) +
      (1 / 2 : ℝ) * (-Real.log (δ / (1 + η))) +
      |Real.log ((1 - δ / (1 - η)) ^ (-(1 / 2 : ℝ)))|
  have hC_pos : 0 < C := by
    have hlogsmin : 0 < -Real.log (δ / (1 + η)) :=
      neg_pos.mpr (Real.log_neg hsmin_pos hsmin_lt1)
    dsimp [C]
    positivity
  refine ⟨C, hC_pos, fun {σ d} _ hd hdδ {k} hk {υ} hυ ↦ ?_⟩
  have hυ_gt_δ : δ < υ := h1mη_gt_δ.trans_le hυ.1
  have hυ_pos : 0 < υ := hδ.1.trans hυ_gt_δ
  set s : ℝ := δ / υ with hs_def
  have hs_pos : 0 < s := div_pos hδ.1 hυ_pos
  have hs_lt1 : s < 1 := (div_lt_one hυ_pos).mpr hυ_gt_δ
  have hs_ge_min : δ / (1 + η) ≤ s := div_le_div_of_nonneg_left hδ.1.le hυ_pos hυ.2
  have hfact := maximalSourceCap_eq_capPrefactor_mul hk hδ.1 hdδ hυ_gt_δ
  have hcorr_mem := capCorrection_div_mem_Icc hδ hη hk hυ
  have hpref_pos : 0 < capPrefactor k := capPrefactor_pos hk
  have hrpow_pos : 0 < s ^ (((k : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hs_pos _
  have hcorr_pos : 0 < capCorrection k s := zero_lt_one.trans_le hcorr_mem.1
  have hcap_pos : 0 < maximalSourceCap k σ d υ := by
    rw [hfact]
    exact mul_pos (mul_pos hpref_pos hrpow_pos) hcorr_pos
  refine ⟨hcap_pos, ?_⟩
  have h1 : |-Real.log (capPrefactor k) - (1 / 2 : ℝ) * Real.log (k : ℝ)| ≤
      1 + (1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
    have habs := abs_neg_log_capPrefactor_sub_le_inv hk
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hinv : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    rcases abs_le.mp habs with ⟨hl, hu⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |(1 / 2 : ℝ) * Real.log s| ≤ (1 / 2 : ℝ) * (-Real.log (δ / (1 + η))) := by
    have hlogs_neg : Real.log s < 0 := Real.log_neg hs_pos hs_lt1
    have hlogs_low : Real.log (δ / (1 + η)) ≤ Real.log s := Real.log_le_log hsmin_pos hs_ge_min
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_neg hlogs_neg]
    linarith
  have h3 : |Real.log (capCorrection k s)| ≤
      |Real.log ((1 - δ / (1 - η)) ^ (-(1 / 2 : ℝ)))| := by
    have hlog_nonneg : 0 ≤ Real.log (capCorrection k s) := Real.log_nonneg hcorr_mem.1
    have hlog_le : Real.log (capCorrection k s) ≤
        Real.log ((1 - δ / (1 - η)) ^ (-(1 / 2 : ℝ))) :=
      Real.log_le_log hcorr_pos hcorr_mem.2
    rw [abs_of_nonneg hlog_nonneg]
    exact hlog_le.trans (le_abs_self _)
  have hrew :
      -Real.log (maximalSourceCap k σ d υ) -
          ((k : ℝ) * gaussianRateDistortion σ d + (1 / 2 : ℝ) * Real.log (k : ℝ) +
            ((k : ℝ) / 2) * Real.log υ) =
        (-Real.log (capPrefactor k) - (1 / 2 : ℝ) * Real.log (k : ℝ)) +
          (1 / 2 : ℝ) * Real.log s - Real.log (capCorrection k s) := by
    rw [hfact, ← hs_def, Real.log_mul (mul_pos hpref_pos hrpow_pos).ne' hcorr_pos.ne',
      Real.log_mul hpref_pos.ne' hrpow_pos.ne', Real.log_rpow hs_pos,
      gaussianRateDistortion_eq_neg_half_log hd hdδ]
    have hlogs : Real.log s = Real.log δ - Real.log υ := by
      rw [hs_def, Real.log_div hδ.1.ne' hυ_pos.ne']
    nlinarith [hlogs]
  rw [hrew]
  calc |(-Real.log (capPrefactor k) - (1 / 2 : ℝ) * Real.log (k : ℝ)) +
          (1 / 2 : ℝ) * Real.log s - Real.log (capCorrection k s)|
      ≤ |-Real.log (capPrefactor k) - (1 / 2 : ℝ) * Real.log (k : ℝ)| +
          |(1 / 2 : ℝ) * Real.log s| + |Real.log (capCorrection k s)| := by
        refine (abs_sub _ _).trans ?_
        linarith [abs_add_le (-Real.log (capPrefactor k) - (1 / 2 : ℝ) * Real.log (k : ℝ))
          ((1 / 2 : ℝ) * Real.log s)]
    _ ≤ C := by dsimp [C]; linarith

/-- Local quadratic expansion of `erealNegLog (maximalSourceCap k σ d υ)` around `υ = 1`: for
`δ ∈ (0, 1)` and `η ∈ (0, (1 - δ) / 2)`, there exists `C₁ ≥ 0` depending only on `(δ, η)` such
that `HasLocalQuadraticExpansion` holds uniformly across all `(σ, d)` with `d / σ^2 = δ`. -/
theorem exists_maximalSourceCap_local_quadratic_expansion {δ η : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hη : η ∈ Ioo (0 : ℝ) ((1 - δ) / 2)) :
    ∃ C₁ ≥ 0,
      ∀ {σ d : ℝ}, 0 < σ → d ∈ Ioo (0 : ℝ) (σ ^ 2) → d / σ ^ 2 = δ →
        HasLocalQuadraticExpansion
          (fun k υ ↦ erealNegLog (maximalSourceCap k σ d υ))
          (fun k ↦ (k : ℝ) * gaussianRateDistortion σ d + (1 / 2 : ℝ) * Real.log (k : ℝ))
          η 2 C₁ := by
  obtain ⟨M, hM, hexp⟩ := exists_maximalSourceCap_log_expansion hδ hη
  have h1mη_pos : 0 < 1 - η := by linarith [hδ.1, hη.1, hη.2]
  let S : Set ℝ := Icc (1 - η) (1 + η)
  have hlog_smooth : ContDiffOn ℝ 2 Real.log S :=
    contDiffOn_id.log fun υ hυ ↦ (h1mη_pos.trans_le hυ.1).ne'
  have hderiv_log1 : deriv Real.log 1 = 1 := by simp [Real.deriv_log]
  let f₀ : ℕ → ℝ → EReal := fun k υ ↦ erealNegLog (maximalSourceCap k 1 δ υ)
  let b₀ : ℕ → ℝ :=
    fun k ↦ (k : ℝ) * gaussianRateDistortion 1 δ + (1 / 2 : ℝ) * Real.log (k : ℝ)
  let r₀ : ℕ → ℝ → ℝ := fun k υ ↦
    -Real.log (maximalSourceCap k 1 δ υ) - (b₀ k + ((k : ℝ) / 2) * Real.log υ)
  have hd1 : δ ∈ Ioo (0 : ℝ) (1 ^ 2) := by simpa using hδ
  have hdδ1 : δ / 1 ^ 2 = δ := by ring
  have hr₀_bdd : ∀ k ≥ 2, ∀ υ ∈ S, |r₀ k υ| ≤ M := fun k hk υ hυ ↦
    (hexp zero_lt_one hd1 hdδ1 hk hυ).2
  have hf₀_eq : ∀ k ≥ 2, ∀ υ ∈ S,
      f₀ k υ = ((b₀ k + ((k : ℝ) / 2) * Real.log υ + r₀ k υ : ℝ) : EReal) := by
    intro k hk υ hυ
    have hpos := (hexp zero_lt_one hd1 hdδ1 hk hυ).1
    change erealNegLog (maximalSourceCap k 1 δ υ) =
      ((b₀ k + ((k : ℝ) / 2) * Real.log υ + r₀ k υ : ℝ) : EReal)
    rw [erealNegLog_of_pos hpos, ← EReal.coe_neg]
    congr 1
    dsimp [r₀]
    ring
  obtain ⟨C₁, hC₁, hloc₀⟩ := hasLocalQuadraticExpansion_of_contDiffOn hη.1 hM.le
    hlog_smooth Real.log_one hderiv_log1 hr₀_bdd hf₀_eq
  refine ⟨C₁, hC₁, fun {σ d} _ hd hdδ ↦ ?_⟩
  have hf_eq : (fun k υ ↦ erealNegLog (maximalSourceCap k σ d υ)) = f₀ := by
    ext k υ
    dsimp [f₀]
    rw [maximalSourceCap_eq_of_delta k hdδ υ]
  have hb_eq :
      (fun k : ℕ ↦ (k : ℝ) * gaussianRateDistortion σ d +
          (1 / 2 : ℝ) * Real.log (k : ℝ)) = b₀ := by
    ext k
    dsimp [b₀]
    rw [gaussianRateDistortion_eq_neg_half_log hd hdδ,
      gaussianRateDistortion_eq_neg_half_log hd1 hdδ1]
  rw [hf_eq, hb_eq]
  exact hloc₀

/-- Threshold-uniform Kolmogorov normal approximation of `erealNegLog (maximalSourceCap k σ d Υ)`
under `Υ ~ normalizedChiSquaredMeasure k`: for every `δ ∈ (0, 1)`, there exist `K > 0` and
`k₁ ≥ 2` depending only on `δ` such that for all `σ > 0`, `d ∈ (0, σ^2)` with `d / σ^2 = δ`, and
all `k ≥ k₁`, the Kolmogorov distance to `cdf (gaussianReal 0 1)` is at most `K / √k`. -/
theorem maximalSourceCap_normal_approximation {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ K > 0, ∃ k₁ ≥ 2,
      ∀ {σ d : ℝ}, 0 < σ → d ∈ Ioo (0 : ℝ) (σ ^ 2) → d / σ ^ 2 = δ →
        ∀ {k : ℕ}, k₁ ≤ k →
          (∀ w : ℝ,
            |(normalizedChiSquaredMeasure k).real
                {υ | erealCenterScale
                  (erealNegLog (maximalSourceCap k σ d υ))
                  ((k : ℝ) * gaussianRateDistortion σ d + (1 / 2 : ℝ) * Real.log (k : ℝ))
                  (√((k : ℝ) / 2)) ≤ (w : EReal)} -
              cdf (gaussianReal 0 1) w| ≤ K / √(k : ℝ)) ∧
          (⨆ w : ℝ,
            |(normalizedChiSquaredMeasure k).real
                {υ | erealCenterScale
                  (erealNegLog (maximalSourceCap k σ d υ))
                  ((k : ℝ) * gaussianRateDistortion σ d + (1 / 2 : ℝ) * Real.log (k : ℝ))
                  (√((k : ℝ) / 2)) ≤ (w : EReal)} -
              cdf (gaussianReal 0 1) w|) ≤ K / √(k : ℝ) := by
  let η : ℝ := (1 - δ) / 4
  have hη_sub : η ∈ Ioo (0 : ℝ) ((1 - δ) / 2) :=
    ⟨by dsimp [η]; linarith [hδ.2], by dsimp [η]; linarith [hδ.2]⟩
  have hη_Ioo : η ∈ Ioo (0 : ℝ) 1 :=
    ⟨hη_sub.1, by dsimp [η]; linarith [hδ.1]⟩
  obtain ⟨C₁, hC₁, hloc⟩ := exists_maximalSourceCap_local_quadratic_expansion hδ hη_sub
  obtain ⟨K, hK, k₁, hk₁_ge2, hclt⟩ :=
    abs_sub_stdNormalCDF_le_of_local_quadratic_expansion hη_Ioo (by norm_num : 1 ≤ 2) hC₁
  refine ⟨K, hK, k₁, hk₁_ge2, fun {σ d} hσ hd hdδ {k} hk ↦ ?_⟩
  let f : ℕ → ℝ → EReal := fun j υ ↦ erealNegLog (maximalSourceCap j σ d υ)
  let b : ℕ → ℝ :=
    fun j ↦ (j : ℝ) * gaussianRateDistortion σ d + (1 / 2 : ℝ) * Real.log (j : ℝ)
  have hf_ae : ∀ j ≥ 2, AEMeasurable (f j) (normalizedChiSquaredMeasure j) := fun j hj ↦
    (measurable_erealNegLog.comp (measurable_maximalSourceCap (by omega) σ d)).aemeasurable
  have hpt : ∀ w : ℝ,
      |(normalizedChiSquaredMeasure k).real
          {υ | erealCenterScale (f k υ) (b k) (√((k : ℝ) / 2)) ≤ (w : EReal)} -
        cdf (gaussianReal 0 1) w| ≤ K / √(k : ℝ) :=
    hclt f b hf_ae (hloc hσ hd hdδ) k hk
  exact ⟨hpt, ciSup_le hpt⟩

/-! ### 2. Exponential random-threshold representation -/

/-- Exact strict lower-tail identity `ℙ[E < x] = max 0 (1 - exp (-x))` for `E ~ Exp(1)`. -/
theorem expMeasure_one_real_Iio (x : ℝ) :
    (expMeasure 1).real (Iio x) = max 0 (1 - Real.exp (-x)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hIci_eq : (expMeasure 1) (Ici x) = (expMeasure 1) (Ioi x) := by
    have hunion : Ici x = Ioi x ∪ {x} := by ext y; simp [le_iff_lt_or_eq, or_comm]
    rw [hunion, measure_union (by simp) (measurableSet_singleton x), measure_singleton, add_zero]
  have hIci_real : (expMeasure 1).real (Ici x) = (expMeasure 1).real (Ioi x) := by
    simp [measureReal_def, hIci_eq]
  have hcompl : (Ici x)ᶜ = Iio x := compl_Ici
  rw [← hcompl, probReal_compl_eq_one_sub measurableSet_Ici, hIci_real,
    TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one x, one_mul]
  split_ifs with hx
  · symm
    exact max_eq_right (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  · rw [sub_self]
    symm
    exact max_eq_left (sub_nonpos.mpr (Real.one_le_exp (by linarith)))

/-- Exact closed lower-tail identity `ℙ[E ≤ x] = max 0 (1 - exp (-x))` for `E ~ Exp(1)`. -/
theorem expMeasure_one_real_Iic (x : ℝ) :
    (expMeasure 1).real (Iic x) = max 0 (1 - Real.exp (-x)) := by
  have hunion : Iic x = Iio x ∪ {x} := Iio_union_right.symm
  have hmeas : (expMeasure 1) (Iic x) = (expMeasure 1) (Iio x) := by
    rw [hunion, measure_union (by simp) (measurableSet_singleton x), measure_singleton, add_zero]
  rw [measureReal_def, hmeas, ← measureReal_def, expMeasure_one_real_Iio]

/-- Exponential random-threshold representation of `max 0 (1 - 2^(m * j) * α)` for every `α ≥ 0`:
`max 0 (1 - 2^(m * j) * α) = ℙ[j * log(2^m) + E < -log α]` under `E ~ Exp(1)`. -/
theorem max_one_sub_pow_mul_eq_expMeasure_tail (m j : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    max 0 (1 - (2 : ℝ) ^ (m * j) * α) =
      (expMeasure 1).real
        {e : ℝ | (((j : ℝ) * Real.log ((2 : ℝ) ^ m) + e : ℝ) : EReal) < erealNegLog α} := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  set J : ℝ := (j : ℝ) * Real.log ((2 : ℝ) ^ m) with hJ_def
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp only [mul_zero, sub_zero, max_eq_right zero_le_one, erealNegLog_of_nonpos le_rfl]
    have huniv : {e : ℝ | ((J + e : ℝ) : EReal) < ⊤} = univ := by
      ext e; exact iff_of_true (EReal.coe_lt_top _) trivial
    rw [huniv, probReal_univ]
  · have hset :
        {e : ℝ | ((J + e : ℝ) : EReal) < erealNegLog α} = Iio (-Real.log α - J) := by
      ext e
      rw [erealNegLog_of_pos hα_pos, ← EReal.coe_neg, mem_ofPred_eq, mem_Iio,
        EReal.coe_lt_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hexpJ : Real.exp J = (2 : ℝ) ^ (m * j) := by
      rw [hJ_def, Real.log_pow,
        show (j : ℝ) * ((m : ℝ) * Real.log 2) = ((m * j : ℕ) : ℝ) * Real.log 2 by
          push_cast; ring,
        ← Real.log_pow, Real.exp_log (by positivity)]
    have hexp_term : Real.exp (-(-Real.log α - J)) = (2 : ℝ) ^ (m * j) * α := by
      rw [show -(-Real.log α - J) = J + Real.log α by ring, Real.exp_add, hexpJ,
        Real.exp_log hα_pos]
    rw [hset, expMeasure_one_real_Iio, hexp_term]

/-- Spherical-cap component
$\mathcal{B}_{n, k} = \sum_{j=0}^n \pi_j \int_0^\infty p_\Upsilon(\upsilon)
\max\{0, 1 - 2^{m j} \alpha_{k, d}(\upsilon)\}\, d\upsilon$ of the non-asymptotic converse
bound. -/
def sphericalCapConverseBound (m n k : ℕ) (p : Fin n → ℝ) (σ d : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    erasureCountPMF p j *
      ∫ υ in Ioi (0 : ℝ),
        sourceEnergyPDF k υ * max 0 (1 - (2 : ℝ) ^ (m * j) * maximalSourceCap k σ d υ)

/-- Definitional expansion of `sphericalCapConverseBound`. -/
theorem sphericalCapConverseBound_def (m n k : ℕ) (p : Fin n → ℝ) (σ d : ℝ) :
    sphericalCapConverseBound m n k p σ d =
      ∑ j ∈ Finset.range (n + 1),
        erasureCountPMF p j *
          ∫ υ in Ioi (0 : ℝ),
            sourceEnergyPDF k υ * max 0 (1 - (2 : ℝ) ^ (m * j) * maximalSourceCap k σ d υ) := by
  rfl

private lemma integral_fubini_exp_threshold
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : ℝ → EReal} (hA : Measurable A) (J : ℝ) :
    (∫ υ, ν.real {e : ℝ | ((J + e : ℝ) : EReal) < A υ} ∂μ) =
      ∫ e, μ.real {υ : ℝ | ((J + e : ℝ) : EReal) < A υ} ∂ν := by
  let E : Set (ℝ × ℝ) := {q | ((J + q.2 : ℝ) : EReal) < A q.1}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt (measurable_coe_real_ereal.comp (measurable_const.add measurable_snd))
      (hA.comp measurable_fst)
  let indE : ℝ × ℝ → ℝ := E.indicator 1
  have hindE_int : Integrable indE (μ.prod ν) := by
    refine Integrable.of_bound (measurable_const.indicator hE_meas).aestronglyMeasurable 1
      (ae_of_all _ fun q ↦ ?_)
    dsimp [indE]
    rw [Set.indicator_apply]
    split_ifs <;> norm_num
  have h1 :
      (∫ q, indE q ∂(μ.prod ν)) =
        ∫ υ, ν.real {e : ℝ | ((J + e : ℝ) : EReal) < A υ} ∂μ := by
    rw [integral_prod indE hindE_int]
    refine integral_congr_ae (ae_of_all _ fun υ ↦ ?_)
    have hslice : (fun e : ℝ ↦ indE (υ, e)) =
        {e : ℝ | ((J + e : ℝ) : EReal) < A υ}.indicator 1 := by
      ext e
      dsimp [indE, E]
      simp only [Set.indicator_apply, Pi.one_apply, mem_ofPred_eq]
    have hm_slice : MeasurableSet {e : ℝ | ((J + e : ℝ) : EReal) < A υ} :=
      hE_meas.preimage (measurable_const.prodMk measurable_id)
    change (∫ e, indE (υ, e) ∂ν) = _
    rw [hslice, integral_indicator_one hm_slice]
  have h2 :
      (∫ q, indE q ∂(μ.prod ν)) =
        ∫ e, μ.real {υ : ℝ | ((J + e : ℝ) : EReal) < A υ} ∂ν := by
    rw [integral_prod_symm indE hindE_int]
    refine integral_congr_ae (ae_of_all _ fun e ↦ ?_)
    have hslice : (fun υ : ℝ ↦ indE (υ, e)) =
        {υ : ℝ | ((J + e : ℝ) : EReal) < A υ}.indicator 1 := by
      ext υ
      dsimp [indE, E]
      simp only [Set.indicator_apply, Pi.one_apply, mem_ofPred_eq]
    have hm_slice : MeasurableSet {υ : ℝ | ((J + e : ℝ) : EReal) < A υ} :=
      hE_meas.preimage (measurable_id.prodMk measurable_const)
    change (∫ υ, indE (υ, e) ∂μ) = _
    rw [hslice, integral_indicator_one hm_slice]
  exact h1.symm.trans h2

private lemma integral_converseTerm_eq_exp_fubini
    {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) (d : ℝ) (m j : ℕ) :
    (∫ υ in Ioi (0 : ℝ),
        sourceEnergyPDF k υ * max 0 (1 - (2 : ℝ) ^ (m * j) * maximalSourceCap k σ d υ)) =
      ∫ e,
        (normalizedChiSquaredMeasure k).real
          {υ | (((j : ℝ) * Real.log ((2 : ℝ) ^ m) + e : ℝ) : EReal) <
            erealNegLog (maximalSourceCap k σ d υ)}
        ∂expMeasure 1 := by
  let _ : IsProbabilityMeasure (normalizedChiSquaredMeasure k) :=
    isProbabilityMeasure_normalizedChiSquaredMeasure hk
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let g : ℝ → ℝ := fun υ ↦ max 0 (1 - (2 : ℝ) ^ (m * j) * maximalSourceCap k σ d υ)
  have hg_meas : Measurable g :=
    measurable_const.max (measurable_const.sub
      (measurable_const.mul (measurable_maximalSourceCap hk σ d)))
  have hg_bdd : ∃ M, ∀ υ > 0, |g υ| ≤ M := by
    refine ⟨1, fun υ _ ↦ ?_⟩
    have hnn : 0 ≤ (2 : ℝ) ^ (m * j) * maximalSourceCap k σ d υ :=
      mul_nonneg (by positivity) (maximalSourceCap_nonneg k σ d υ)
    have h0 : 0 ≤ g υ := le_max_left 0 _
    have h1 : g υ ≤ 1 := max_le zero_le_one (by linarith)
    exact abs_le.mpr ⟨by linarith, h1⟩
  rw [← integral_comp_normalizedSourceEnergy hk hσ hg_meas hg_bdd]
  have hmap := (hasLaw_normalizedSourceEnergy (k := k) hk hσ.ne').map_eq
  have hint_map :
      (∫ s, g (normalizedSourceEnergy σ s) ∂gaussianSourceMeasure k σ) =
        ∫ υ, g υ ∂normalizedChiSquaredMeasure k := by
    rw [← hmap, integral_map (measurable_normalizedSourceEnergy k σ).aemeasurable
      hg_meas.aestronglyMeasurable]
  have hexp_eq :
      (∫ υ, g υ ∂normalizedChiSquaredMeasure k) =
        ∫ υ, (expMeasure 1).real
            {e : ℝ | (((j : ℝ) * Real.log ((2 : ℝ) ^ m) + e : ℝ) : EReal) <
              erealNegLog (maximalSourceCap k σ d υ)}
          ∂normalizedChiSquaredMeasure k := by
    refine integral_congr_ae (ae_of_all _ fun υ ↦ ?_)
    exact max_one_sub_pow_mul_eq_expMeasure_tail m j (maximalSourceCap_nonneg k σ d υ)
  rw [hint_map, hexp_eq]
  exact integral_fubini_exp_threshold
    (measurable_erealNegLog.comp (measurable_maximalSourceCap hk σ d))
    ((j : ℝ) * Real.log ((2 : ℝ) ^ m))

/-- Exact Fubini representation $\mathcal{B}_{n, k} = \mathbb{P}[A_k(\Upsilon) - J_n - E > 0]$ of
`sphericalCapConverseBound` under independent `Υ ~ normalizedChiSquaredMeasure k` and
`E ~ Exp(1)`. -/
theorem sphericalCapConverseBound_eq_exp_fubini {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ)
    (d : ℝ) (m n : ℕ) (p : Fin n → ℝ) :
    sphericalCapConverseBound m n k p σ d =
      ∑ j ∈ Finset.range (n + 1),
        erasureCountPMF p j *
          ∫ e,
            (normalizedChiSquaredMeasure k).real
              {υ | (((j : ℝ) * Real.log ((2 : ℝ) ^ m) + e : ℝ) : EReal) <
                erealNegLog (maximalSourceCap k σ d υ)}
            ∂expMeasure 1 := by
  rw [sphericalCapConverseBound_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_converseTerm_eq_exp_fubini hk hσ d m j]

/-- Domination of `sphericalCapConverseBound` by `nonasymptoticConverseBound` for every erasure
profile `p : Fin n → [0, 1]`. -/
theorem sphericalCapConverseBound_le_nonasymptoticConverseBound (m n k : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (σ d : ℝ) :
    sphericalCapConverseBound m n k p σ d ≤ nonasymptoticConverseBound m n k p σ d := by
  rw [sphericalCapConverseBound_def, nonasymptoticConverseBound_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [conditionalConverseTerm_def]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (erasureCountPMF_nonneg hp j)

/-- Every admissible $(d, \epsilon, n, k)$ source–channel code satisfies
`sphericalCapConverseBound m n k p σ d ≤ ε`. -/
theorem sphericalCapConverseBound_le_of_existsJSCCCode.{u} {m n k : ℕ} (hk : 1 ≤ k)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d ε : ℝ} (hσ : 0 < σ) (hd : 0 ≤ d)
    (hex : ExistsJSCCCode.{u} m n k p σ d ε) :
    sphericalCapConverseBound m n k p σ d ≤ ε :=
  (sphericalCapConverseBound_le_nonasymptoticConverseBound m n k hp σ d).trans
    (nonasymptotic_converse.{u} hk hp hσ hd hex)

/-! ### 3. Poisson–binomial normal approximation for the converse -/

private lemma abs_gaussianQ_sub_le (x y : ℝ) :
    |gaussianQ x - gaussianQ y| ≤ |x - y| := by
  have hdiff : ∀ t ∈ uIcc y x, DifferentiableAt ℝ gaussianQ t := fun t _ ↦
    (ProbabilityTheory.hasDerivAt_gaussianQ t).differentiableAt
  have hderiv_le : ∀ t ∈ uIcc y x, ‖deriv gaussianQ t‖ ≤ 1 := by
    intro t _
    rw [(ProbabilityTheory.hasDerivAt_gaussianQ t).deriv, norm_neg,
      ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, Real.norm_eq_abs]
    have h2pi : 1 ≤ √(2 * Real.pi) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    have hexp_le : Real.exp (-(t ^ 2) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    rw [abs_of_nonneg (by positivity)]
    calc (√(2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)
        ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ h2pi) hexp_le (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hderiv_le
    (convex_uIcc y x) left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs, one_mul] using hmvt

private lemma integrable_and_integral_abs_expMeasure_one :
    Integrable (fun e : ℝ ↦ |e|) (expMeasure 1) ∧
      (∫ e : ℝ, |e| ∂expMeasure 1) = 1 := by
  have hid_int : Integrable (fun e : ℝ ↦ e) (expMeasure 1) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1
  have hae_eq : (fun e : ℝ ↦ |e|) =ᵐ[expMeasure 1] fun e : ℝ ↦ e := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e he
    exact abs_of_pos he
  refine ⟨hid_int.congr hae_eq.symm, ?_⟩
  rw [integral_congr_ae hae_eq, TauCeti.Probability.integral_id_expMeasure zero_lt_one, inv_one]

private lemma abs_exp_smoothed_tail_sub_le
    {k : ℕ} (hk : 1 ≤ k) {A : ℝ → EReal} (hA : Measurable A)
    {bk K : ℝ}
    (hclt : ∀ w : ℝ,
      |(normalizedChiSquaredMeasure k).real
          {υ | erealCenterScale (A υ) bk (√((k : ℝ) / 2)) ≤ (w : EReal)} -
        cdf (gaussianReal 0 1) w| ≤ K / √(k : ℝ))
    (J : ℝ) :
    |(∫ e, (normalizedChiSquaredMeasure k).real {υ | ((J + e : ℝ) : EReal) < A υ}
        ∂expMeasure 1) -
      gaussianQ ((J - bk) / √((k : ℝ) / 2))| ≤
      (K + √2) / √(k : ℝ) := by
  let _ : IsProbabilityMeasure (normalizedChiSquaredMeasure k) :=
    isProbabilityMeasure_normalizedChiSquaredMeasure hk
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  obtain ⟨habs_int, habs_val⟩ := integrable_and_integral_abs_expMeasure_one
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set sk : ℝ := √((k : ℝ) / 2) with hsk_def
  have hsk_pos : 0 < sk := Real.sqrt_pos.mpr (by positivity)
  set xj : ℝ := (J - bk) / sk
  have hpt_e : ∀ e : ℝ,
      |(normalizedChiSquaredMeasure k).real {υ | ((J + e : ℝ) : EReal) < A υ} -
          gaussianQ xj| ≤
        K / √(k : ℝ) + (√2 / √(k : ℝ)) * |e| := by
    intro e
    let we : ℝ := (J + e - bk) / sk
    have hset_compl :
        {υ : ℝ | ((J + e : ℝ) : EReal) < A υ} =
          ({υ : ℝ | erealCenterScale (A υ) bk sk ≤ (we : EReal)})ᶜ := by
      ext υ
      simp only [mem_compl_iff, mem_ofPred_eq]
      rw [erealCenterScale_le_coe_iff hsk_pos,
        show bk + sk * we = J + e by dsimp [we]; rw [mul_div_cancel₀ _ hsk_pos.ne']; ring,
        not_le]
    have hm_le : MeasurableSet {υ : ℝ | erealCenterScale (A υ) bk sk ≤ (we : EReal)} :=
      ((measurable_erealCenterScale bk sk).comp hA) measurableSet_Iic
    have hprob_compl :
        (normalizedChiSquaredMeasure k).real {υ | ((J + e : ℝ) : EReal) < A υ} =
          1 - (normalizedChiSquaredMeasure k).real
            {υ | erealCenterScale (A υ) bk sk ≤ (we : EReal)} := by
      rw [hset_compl, probReal_compl_eq_one_sub hm_le]
    have herr1 :
        |(normalizedChiSquaredMeasure k).real {υ | ((J + e : ℝ) : EReal) < A υ} -
            gaussianQ we| ≤ K / √(k : ℝ) := by
      rw [hprob_compl, ProbabilityTheory.gaussianQ_eq_one_sub_cdf,
        show (1 - (normalizedChiSquaredMeasure k).real
              {υ | erealCenterScale (A υ) bk sk ≤ (we : EReal)}) -
            (1 - cdf (gaussianReal 0 1) we) =
          -((normalizedChiSquaredMeasure k).real
              {υ | erealCenterScale (A υ) bk sk ≤ (we : EReal)} -
            cdf (gaussianReal 0 1) we) by ring,
        abs_neg]
      exact hclt we
    have herr2 : |gaussianQ we - gaussianQ xj| ≤ (√2 / √(k : ℝ)) * |e| := by
      refine (abs_gaussianQ_sub_le we xj).trans_eq ?_
      have hdiff_w : we - xj = e / sk := by dsimp [we, xj]; ring
      have hsk_eq : sk = √(k : ℝ) / √2 := by rw [hsk_def, Real.sqrt_div hk_pos.le]
      rw [hdiff_w, abs_div, abs_of_pos hsk_pos, hsk_eq]
      field_simp [(Real.sqrt_pos.mpr hk_pos).ne']
    calc |(normalizedChiSquaredMeasure k).real {υ | ((J + e : ℝ) : EReal) < A υ} -
            gaussianQ xj|
        ≤ |(normalizedChiSquaredMeasure k).real {υ | ((J + e : ℝ) : EReal) < A υ} -
              gaussianQ we| +
            |gaussianQ we - gaussianQ xj| := abs_sub_le _ _ _
      _ ≤ K / √(k : ℝ) + (√2 / √(k : ℝ)) * |e| := add_le_add herr1 herr2
  let Eset : Set (ℝ × ℝ) := {q | ((J + q.2 : ℝ) : EReal) < A q.1}
  have hE_meas : MeasurableSet Eset :=
    measurableSet_lt (measurable_coe_real_ereal.comp (measurable_const.add measurable_snd))
      (hA.comp measurable_fst)
  let indE : ℝ × ℝ → ℝ := Eset.indicator 1
  have hindE_int : Integrable indE ((normalizedChiSquaredMeasure k).prod (expMeasure 1)) := by
    refine Integrable.of_bound (measurable_const.indicator hE_meas).aestronglyMeasurable 1
      (ae_of_all _ fun q ↦ ?_)
    dsimp [indE]
    rw [Set.indicator_apply]
    split_ifs <;> norm_num
  have hslice_int : Integrable
      (fun e : ℝ ↦ (normalizedChiSquaredMeasure k).real {υ | ((J + e : ℝ) : EReal) < A υ})
      (expMeasure 1) := by
    refine hindE_int.integral_prod_right.congr (ae_of_all _ fun e ↦ ?_)
    have hslice : (fun υ : ℝ ↦ indE (υ, e)) =
        {υ : ℝ | ((J + e : ℝ) : EReal) < A υ}.indicator 1 := by
      ext υ
      dsimp [indE, Eset]
      simp only [Set.indicator_apply, Pi.one_apply, mem_ofPred_eq]
    have hm_slice : MeasurableSet {υ : ℝ | ((J + e : ℝ) : EReal) < A υ} :=
      hE_meas.preimage (measurable_id.prodMk measurable_const)
    change (∫ υ, indE (υ, e) ∂normalizedChiSquaredMeasure k) = _
    rw [hslice, integral_indicator_one hm_slice]
  have hconst_eq : gaussianQ xj = ∫ _ : ℝ, gaussianQ xj ∂expMeasure 1 := by
    rw [integral_const, probReal_univ, one_smul]
  have hrhs_int : Integrable (fun e : ℝ ↦ K / √(k : ℝ) + (√2 / √(k : ℝ)) * |e|) (expMeasure 1) :=
    (integrable_const _).add (habs_int.const_mul _)
  calc |(∫ e, (normalizedChiSquaredMeasure k).real {υ | ((J + e : ℝ) : EReal) < A υ}
          ∂expMeasure 1) - gaussianQ xj|
      = |∫ e, ((normalizedChiSquaredMeasure k).real {υ | ((J + e : ℝ) : EReal) < A υ} -
            gaussianQ xj) ∂expMeasure 1| := by
        rw [integral_sub hslice_int (integrable_const _), ← hconst_eq]
    _ ≤ ∫ e, |(normalizedChiSquaredMeasure k).real {υ | ((J + e : ℝ) : EReal) < A υ} -
          gaussianQ xj| ∂expMeasure 1 := abs_integral_le_integral_abs
    _ ≤ ∫ e, (K / √(k : ℝ) + (√2 / √(k : ℝ)) * |e|) ∂expMeasure 1 :=
        integral_mono (hslice_int.sub (integrable_const _)).norm hrhs_int hpt_e
    _ = K / √(k : ℝ) + (√2 / √(k : ℝ)) * 1 := by
        rw [integral_add (integrable_const _) (habs_int.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul, habs_val]
    _ = (K + √2) / √(k : ℝ) := by ring

/-- Two-sided $O(k^{-1/2})$ channel-uniform Poisson–binomial normal approximation of
`sphericalCapConverseBound`: for every `δ ∈ (0, 1)`, there exist `k₁ ≥ 2` and `K' > 0` depending
only on `δ` such that for all `σ > 0`, `d ∈ (0, σ^2)` with `d / σ^2 = δ`, all `m, n : ℕ`,
`p : Fin n → [0, 1]`, and `k ≥ k₁`, `sphericalCapConverseBound` is within `K' / √k` of the
Poisson–binomial Gaussian-tail mixture. -/
theorem abs_sphericalCapConverseBound_sub_poisson_binomial_le {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ k₁ ≥ 2, ∃ K' > 0,
      ∀ {σ d : ℝ}, 0 < σ → d ∈ Ioo (0 : ℝ) (σ ^ 2) → d / σ ^ 2 = δ →
        ∀ (m n : ℕ) {p : Fin n → ℝ}, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
          ∀ {k : ℕ}, k₁ ≤ k →
            |sphericalCapConverseBound m n k p σ d -
                ∑ j ∈ Finset.range (n + 1),
                  erasureCountPMF p j *
                    gaussianQ
                      (((j : ℝ) * Real.log ((2 : ℝ) ^ m) -
                          (k : ℝ) * gaussianRateDistortion σ d -
                          (1 / 2 : ℝ) * Real.log (k : ℝ)) /
                        √((k : ℝ) / 2))| ≤ K' / √(k : ℝ) := by
  obtain ⟨K, hK, k₁, hk₁_ge2, hnorm⟩ := maximalSourceCap_normal_approximation hδ
  let K' : ℝ := K + √2
  have hK'_pos : 0 < K' := by dsimp [K']; positivity
  refine ⟨k₁, hk₁_ge2, K', hK'_pos, fun {σ d} hσ hd hdδ m n {p} hp {k} hk ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hclt := (hnorm hσ hd hdδ hk).1
  let bk : ℝ := (k : ℝ) * gaussianRateDistortion σ d + (1 / 2 : ℝ) * Real.log (k : ℝ)
  have hterm_err : ∀ j : ℕ,
      |(∫ υ in Ioi (0 : ℝ),
          sourceEnergyPDF k υ * max 0 (1 - (2 : ℝ) ^ (m * j) * maximalSourceCap k σ d υ)) -
        gaussianQ
          (((j : ℝ) * Real.log ((2 : ℝ) ^ m) - (k : ℝ) * gaussianRateDistortion σ d -
              (1 / 2 : ℝ) * Real.log (k : ℝ)) / √((k : ℝ) / 2))| ≤ K' / √(k : ℝ) := by
    intro j
    rw [integral_converseTerm_eq_exp_fubini hk1 hσ d m j,
      show (j : ℝ) * Real.log ((2 : ℝ) ^ m) - (k : ℝ) * gaussianRateDistortion σ d -
          (1 / 2 : ℝ) * Real.log (k : ℝ) =
        (j : ℝ) * Real.log ((2 : ℝ) ^ m) - bk by dsimp [bk]; ring]
    exact abs_exp_smoothed_tail_sub_le hk1
      (measurable_erealNegLog.comp (measurable_maximalSourceCap hk1 σ d)) hclt
      ((j : ℝ) * Real.log ((2 : ℝ) ^ m))
  rw [sphericalCapConverseBound_def, ← Finset.sum_sub_distrib]
  calc |∑ j ∈ Finset.range (n + 1),
          (erasureCountPMF p j *
              (∫ υ in Ioi (0 : ℝ),
                sourceEnergyPDF k υ * max 0 (1 - (2 : ℝ) ^ (m * j) * maximalSourceCap k σ d υ)) -
            erasureCountPMF p j *
              gaussianQ
                (((j : ℝ) * Real.log ((2 : ℝ) ^ m) - (k : ℝ) * gaussianRateDistortion σ d -
                    (1 / 2 : ℝ) * Real.log (k : ℝ)) / √((k : ℝ) / 2)))|
      ≤ ∑ j ∈ Finset.range (n + 1),
          |erasureCountPMF p j *
              ((∫ υ in Ioi (0 : ℝ),
                  sourceEnergyPDF k υ *
                    max 0 (1 - (2 : ℝ) ^ (m * j) * maximalSourceCap k σ d υ)) -
                gaussianQ
                  (((j : ℝ) * Real.log ((2 : ℝ) ^ m) - (k : ℝ) * gaussianRateDistortion σ d -
                      (1 / 2 : ℝ) * Real.log (k : ℝ)) / √((k : ℝ) / 2)))| := by
        simp_rw [← mul_sub]
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1), erasureCountPMF p j * (K' / √(k : ℝ)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (erasureCountPMF_nonneg hp j)]
        exact mul_le_mul_of_nonneg_left (hterm_err j) (erasureCountPMF_nonneg hp j)
    _ = (∑ j ∈ Finset.range (n + 1), erasureCountPMF p j) * (K' / √(k : ℝ)) :=
        (Finset.sum_mul _ _ _).symm
    _ = K' / √(k : ℝ) := by rw [sum_erasureCountPMF, one_mul]

/-- Operational `δ`-parametrized Poisson–binomial converse bound: `(k₁, K')` depend only on
`δ = d / σ^2`, and every admissible $(d, \epsilon, n, k)$ code satisfies `ε ≥ (Poisson–binomial
normal mixture) - K' / √k`. -/
theorem converse_poisson_binomial_bound_of_delta.{u} {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ k₁ ≥ 2, ∃ K' > 0,
      ∀ {σ d : ℝ}, 0 < σ → d ∈ Ioo (0 : ℝ) (σ ^ 2) → d / σ ^ 2 = δ →
        ∀ (m n : ℕ) {p : Fin n → ℝ}, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
          ∀ {k : ℕ}, k₁ ≤ k → ∀ {ε : ℝ},
            ExistsJSCCCode.{u} m n k p σ d ε →
            (∑ j ∈ Finset.range (n + 1),
                erasureCountPMF p j *
                  gaussianQ
                    (((j : ℝ) * Real.log ((2 : ℝ) ^ m) -
                        (k : ℝ) * gaussianRateDistortion σ d -
                        (1 / 2 : ℝ) * Real.log (k : ℝ)) /
                      √((k : ℝ) / 2))) - K' / √(k : ℝ) ≤ ε := by
  obtain ⟨k₁, hk₁, K', hK', habs⟩ := abs_sphericalCapConverseBound_sub_poisson_binomial_le hδ
  refine ⟨k₁, hk₁, K', hK', fun {σ d} hσ hd hdδ m n {p} hp {k} hk {ε} hex ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hle := sphericalCapConverseBound_le_of_existsJSCCCode.{u} hk1 hp hσ hd.1.le hex
  linarith [(abs_le.mp (habs hσ hd hdδ m n hp hk)).1]

/-- Operational Poisson–binomial semi-asymptotic converse bound for fixed `σ > 0` and
`d ∈ (0, σ^2)`. -/
theorem converse_poisson_binomial_bound.{u} {σ d : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) :
    ∃ k₁ ≥ 2, ∃ K' > 0,
      ∀ (m n : ℕ) {p : Fin n → ℝ}, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
        ∀ {k : ℕ}, k₁ ≤ k → ∀ {ε : ℝ},
          ExistsJSCCCode.{u} m n k p σ d ε →
          (∑ j ∈ Finset.range (n + 1),
              erasureCountPMF p j *
                gaussianQ
                  (((j : ℝ) * Real.log ((2 : ℝ) ^ m) -
                      (k : ℝ) * gaussianRateDistortion σ d -
                      (1 / 2 : ℝ) * Real.log (k : ℝ)) /
                    √((k : ℝ) / 2))) - K' / √(k : ℝ) ≤ ε := by
  have hδ : d / σ ^ 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hd.1 (sq_pos_of_pos hσ), (div_lt_one (sq_pos_of_pos hσ)).mpr hd.2⟩
  obtain ⟨k₁, hk₁, K', hK', hbound⟩ := converse_poisson_binomial_bound_of_delta.{u} hδ
  exact ⟨k₁, hk₁, K', hK', fun m n {p} hp {k} hk {ε} hex ↦ hbound hσ hd rfl m n hp hk hex⟩

/-! ### 4. Source-induced Gaussian smoothing and single-normal-tail converse -/

/-- Two-sided $O(k^{-1/2})$ channel-uniform single-normal-tail approximation of
`sphericalCapConverseBound`: for every `δ ∈ (0, 1)` and `m : ℕ`, there exist `k₂ ≥ 2` and `D > 0`
depending only on `(δ, m)` such that for all `σ > 0`, `d ∈ (0, σ^2)` with `d / σ^2 = δ`, all
`n : ℕ`, `p : Fin n → [0, 1]`, and `k ≥ k₂`, `sphericalCapConverseBound` is within `D / √k` of
`gaussianQ ((blecMean m n p - k * R(d) - (1/2) * log k) / combinedStdDev m n k p)`. -/
theorem abs_sphericalCapConverseBound_sub_normal_le {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    ∃ k₂ ≥ 2, ∃ D > 0,
      ∀ {σ d : ℝ}, 0 < σ → d ∈ Ioo (0 : ℝ) (σ ^ 2) → d / σ ^ 2 = δ →
        ∀ (n : ℕ) {p : Fin n → ℝ}, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
          ∀ {k : ℕ}, k₂ ≤ k →
            |sphericalCapConverseBound m n k p σ d -
                gaussianQ
                  ((blecMean m n p - (k : ℝ) * gaussianRateDistortion σ d -
                      (1 / 2 : ℝ) * Real.log (k : ℝ)) /
                    combinedStdDev m n k p)| ≤ D / √(k : ℝ) := by
  obtain ⟨k₂, hk₂, K', hK', habs_pb⟩ := abs_sphericalCapConverseBound_sub_poisson_binomial_le hδ
  obtain ⟨C_SM, hC_SM, hsm⟩ := exists_gaussian_smoothed_uniform_error
  let D : ℝ := K' + C_SM * Real.log ((2 : ℝ) ^ m)
  have hlog2m : 0 ≤ Real.log ((2 : ℝ) ^ m) :=
    Real.log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hD_pos : 0 < D := add_pos_of_pos_of_nonneg hK' (mul_nonneg hC_SM.le hlog2m)
  refine ⟨k₂, hk₂, D, hD_pos, fun {σ d} hσ hd hdδ n {p} hp {k} hk ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  let bk : ℝ := (k : ℝ) * gaussianRateDistortion σ d + (1 / 2 : ℝ) * Real.log (k : ℝ)
  have h1 := habs_pb hσ hd hdδ m n hp hk
  have h2 := hsm m n k hk1 p hp bk
  have hrew : ∀ x : ℝ, x - (k : ℝ) * gaussianRateDistortion σ d - (1 / 2 : ℝ) * Real.log (k : ℝ) =
      x - bk := fun x ↦ by dsimp [bk]; ring
  simp_rw [hrew] at h1 ⊢
  calc |sphericalCapConverseBound m n k p σ d -
          gaussianQ ((blecMean m n p - bk) / combinedStdDev m n k p)|
      ≤ |sphericalCapConverseBound m n k p σ d -
            ∑ j ∈ Finset.range (n + 1),
              erasureCountPMF p j *
                gaussianQ (((j : ℝ) * Real.log ((2 : ℝ) ^ m) - bk) / √((k : ℝ) / 2))| +
          |(∑ j ∈ Finset.range (n + 1),
              erasureCountPMF p j *
                gaussianQ (((j : ℝ) * Real.log ((2 : ℝ) ^ m) - bk) / √((k : ℝ) / 2))) -
            gaussianQ ((blecMean m n p - bk) / combinedStdDev m n k p)| := abs_sub_le _ _ _
    _ ≤ K' / √(k : ℝ) + C_SM * Real.log ((2 : ℝ) ^ m) / √(k : ℝ) := add_le_add h1 h2
    _ = D / √(k : ℝ) := by dsimp [D]; ring

/-- Operational `(δ, m)`-parametrized single-normal-tail converse probability lower bound:
`(k₂, D)` depend only on `(δ = d / σ^2, m)`, and every admissible $(d, \epsilon, n, k)$ code
satisfies `ε ≥ Q((μ_n - k R(d) - (1/2) log k) / S_{n, k}) - D / √k`. -/
theorem converse_normal_bound_of_delta.{u} {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    ∃ k₂ ≥ 2, ∃ D > 0,
      ∀ {σ d : ℝ}, 0 < σ → d ∈ Ioo (0 : ℝ) (σ ^ 2) → d / σ ^ 2 = δ →
        ∀ (n : ℕ) {p : Fin n → ℝ}, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
          ∀ {k : ℕ}, k₂ ≤ k → ∀ {ε : ℝ},
            ExistsJSCCCode.{u} m n k p σ d ε →
            gaussianQ
                ((blecMean m n p - (k : ℝ) * gaussianRateDistortion σ d -
                    (1 / 2 : ℝ) * Real.log (k : ℝ)) /
                  combinedStdDev m n k p) -
              D / √(k : ℝ) ≤ ε := by
  obtain ⟨k₂, hk₂, D, hD, habs⟩ := abs_sphericalCapConverseBound_sub_normal_le hδ m
  refine ⟨k₂, hk₂, D, hD, fun {σ d} hσ hd hdδ n {p} hp {k} hk {ε} hex ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hle := sphericalCapConverseBound_le_of_existsJSCCCode.{u} hk1 hp hσ hd.1.le hex
  linarith [(abs_le.mp (habs hσ hd hdδ n hp hk)).1]

/-- Operational single-normal-tail semi-asymptotic converse probability lower bound for fixed
`σ > 0`, `d ∈ (0, σ^2)`, and `m : ℕ`. -/
theorem converse_normal_bound.{u} {σ d : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) (m : ℕ) :
    ∃ k₂ ≥ 2, ∃ D > 0,
      ∀ (n : ℕ) {p : Fin n → ℝ}, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
        ∀ {k : ℕ}, k₂ ≤ k → ∀ {ε : ℝ},
          ExistsJSCCCode.{u} m n k p σ d ε →
          gaussianQ
              ((blecMean m n p - (k : ℝ) * gaussianRateDistortion σ d -
                  (1 / 2 : ℝ) * Real.log (k : ℝ)) /
                combinedStdDev m n k p) -
            D / √(k : ℝ) ≤ ε := by
  have hδ : d / σ ^ 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hd.1 (sq_pos_of_pos hσ), (div_lt_one (sq_pos_of_pos hσ)).mpr hd.2⟩
  obtain ⟨k₂, hk₂, D, hD, hbound⟩ := converse_normal_bound_of_delta.{u} hδ m
  exact ⟨k₂, hk₂, D, hD, fun n {p} hp {k} hk {ε} hex ↦ hbound hσ hd rfl n hp hk hex⟩

/-- Deterministic specialization of `converse_normal_bound` for `ExistsDeterministicJSCCCode`. -/
theorem converse_normal_bound_deterministic {σ d : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) (m : ℕ) :
    ∃ k₂ ≥ 2, ∃ D > 0,
      ∀ (n : ℕ) {p : Fin n → ℝ}, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
        ∀ {k : ℕ}, k₂ ≤ k → ∀ {ε : ℝ},
          ExistsDeterministicJSCCCode m n k p σ d ε →
          gaussianQ
              ((blecMean m n p - (k : ℝ) * gaussianRateDistortion σ d -
                  (1 / 2 : ℝ) * Real.log (k : ℝ)) /
                combinedStdDev m n k p) -
            D / √(k : ℝ) ≤ ε := by
  obtain ⟨k₂, hk₂, D, hD, hbound⟩ := converse_normal_bound.{0} hσ hd m
  exact ⟨k₂, hk₂, D, hD, fun n {p} hp {k} hk {ε} hex ↦ hbound n hp hk hex.existsJSCCCode.{0}⟩

/-! ### 5. Uniform inversion and channel-uniform semi-asymptotic converse -/

private lemma gaussianQ_sub_ge_of_Icc_left {q x : ℝ} (hx1 : q - 1 ≤ x) (hxq : x ≤ q) :
    let φMin : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-max ((q - 1) ^ 2) (q ^ 2) / 2)
    φMin * (q - x) ≤ gaussianQ x - gaussianQ q := by
  intro φMin
  let g : ℝ → ℝ := fun t ↦ cdf (gaussianReal 0 1) t - φMin * t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (gaussianPDFReal 0 1 t - φMin) t := fun t ↦ by
    have hcdf : HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 t) t :=
      TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t
    have hlin : HasDerivAt (fun s : ℝ ↦ φMin * s) φMin t := by
      simpa using (hasDerivAt_id t).const_mul φMin
    convert hcdf.sub hlin using 1
  have hg_cont : ContinuousOn g (Icc x q) :=
    fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Icc x q)) :=
    fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt
  have hg_nonneg : ∀ t ∈ interior (Icc x q), 0 ≤ deriv g t := by
    intro t ht
    have ht_Icc : t ∈ Icc x q := interior_subset ht
    rw [(hg_deriv t).deriv, sub_nonneg, ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have htsq : t ^ 2 ≤ max ((q - 1) ^ 2) (q ^ 2) := by
      have ht_ge : q - 1 ≤ t := hx1.trans ht_Icc.1
      rcases le_or_gt 0 t with ht0 | ht0
      · exact (pow_le_pow_left₀ ht0 ht_Icc.2 2).trans (le_max_right _ _)
      · have habs : |t| ≤ |q - 1| := by
          rw [abs_of_neg ht0, abs_of_neg (lt_of_le_of_lt ht_ge ht0)]
          linarith
        exact (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) habs 2 :
          t ^ 2 ≤ (q - 1) ^ 2).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc x q) hg_cont hg_diff hg_nonneg
  have hle := hmono (left_mem_Icc.mpr hxq) (right_mem_Icc.mpr hxq) hxq
  dsimp only [g] at hle
  rw [ProbabilityTheory.gaussianQ_eq_one_sub_cdf, ProbabilityTheory.gaussianQ_eq_one_sub_cdf]
  linarith

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  have hnn : 0 ≤ √a + √b := by positivity
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  have hsq : (√a + √b) ^ 2 = a + b + 2 * (√a * √b) := by
    calc (√a + √b) ^ 2
        = (√a) ^ 2 + (√b) ^ 2 + 2 * (√a * √b) := by ring
      _ = a + b + 2 * (√a * √b) := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hprod : 0 ≤ √a * √b := by positivity
  linarith

/-- Channel-uniform `(δ, ε, m)`-parametrized semi-asymptotic converse: for every `δ ∈ (0, 1)`,
`ε ∈ (0, 1)`, and `m : ℕ`, there exist `k₀ ≥ 1` and `C > 0` depending only on `(δ, ε, m)` such
that for all `σ > 0`, `d ∈ (0, σ^2)` with `d / σ^2 = δ`, all `n : ℕ`, `p : Fin n → [0, 1]`, and
`k ≥ k₀`, the existence of any (possibly randomized) $(d, \epsilon, n, k)$ source–channel code
implies the third-order converse information inequality. -/
theorem channel_uniform_converse_of_delta.{u}
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    ∃ k₀ ≥ 1, ∃ C > 0,
      ∀ {σ d : ℝ}, 0 < σ → d ∈ Ioo (0 : ℝ) (σ ^ 2) → d / σ ^ 2 = δ →
        ∀ (n : ℕ) {p : Fin n → ℝ}, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
          ∀ {k : ℕ}, k₀ ≤ k →
            ExistsJSCCCode.{u} m n k p σ d ε →
            √((k : ℝ) / 2 + (Real.log ((2 : ℝ) ^ m)) ^ 2 * ∑ i : Fin n, p i * (1 - p i)) *
                stdNormalUpperQuantile ε + (1 / 2 : ℝ) * Real.log (k : ℝ) - C ≤
              Real.log ((2 : ℝ) ^ m) * ∑ i : Fin n, (1 - p i) -
                (k : ℝ) * gaussianRateDistortion σ d := by
  obtain ⟨k₂, hk₂, D, hD, hnorm⟩ := converse_normal_bound_of_delta.{u} hδ m
  let q : ℝ := stdNormalUpperQuantile ε
  have hQq : gaussianQ q = ε := ProbabilityTheory.gaussianQ_stdNormalUpperQuantile hε
  let ΔQ : ℝ := gaussianQ (q - 1) - ε
  have hΔQ_pos : 0 < ΔQ := by
    dsimp [ΔQ]
    rw [← hQq]
    exact sub_pos.mpr (ProbabilityTheory.strictAnti_gaussianQ (by linarith))
  let h : ℝ := Real.log ((2 : ℝ) ^ m)
  have hh_nonneg : 0 ≤ h := Real.log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  let Rδ : ℝ := (1 / 2 : ℝ) * (-Real.log δ)
  have hRδ_pos : 0 < Rδ := by
    dsimp [Rδ]
    exact mul_pos (by norm_num) (neg_pos.mpr (Real.log_neg hδ.1 hδ.2))
  let D₀ : ℝ := √(1 / 2 + 2 * h * (Rδ + 1))
  have hD₀_pos : 0 < D₀ := Real.sqrt_pos.mpr (by positivity)
  let φMin : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-max ((q - 1) ^ 2) (q ^ 2) / 2)
  have hφMin_pos : 0 < φMin := by dsimp [φMin]; positivity
  let C : ℝ := D * D₀ / φMin
  have hC_pos : 0 < C := by dsimp [C]; positivity
  let k_reg1 : ℕ := Nat.ceil (2 * (1 + h) * q ^ 2)
  let k_gap : ℕ := Nat.ceil ((2 * D / ΔQ) ^ 2)
  let k₀ : ℕ := max k₂ (max k_reg1 k_gap)
  have hk₀_ge1 : 1 ≤ k₀ := by
    have : 2 ≤ k₀ := hk₂.trans (le_max_left _ _)
    omega
  refine ⟨k₀, hk₀_ge1, C, hC_pos, ?_⟩
  intro σ d hσ hd hdδ n p hp k hk hex
  have hk_ge_k₂ : k₂ ≤ k := (le_max_left k₂ _).trans hk
  have hk_ge_reg1 : k_reg1 ≤ k := (le_max_left k_reg1 k_gap).trans ((le_max_right k₂ _).trans hk)
  have hk_ge_gap : k_gap ≤ k := (le_max_right k_reg1 k_gap).trans ((le_max_right k₂ _).trans hk)
  have hk1 : 1 ≤ k := hk₀_ge1.trans hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hsqk_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hSnk_pos : 0 < combinedStdDev m n k p := combinedStdDev_pos m n hk1 hp
  have hRδ_eq : gaussianRateDistortion σ d = Rδ := by
    rw [gaussianRateDistortion_eq_neg_half_log hd hdδ]; dsimp [Rδ]; ring
  suffices hgoal :
      combinedStdDev m n k p * q + (1 / 2 : ℝ) * Real.log (k : ℝ) - C ≤
        blecMean m n p - (k : ℝ) * gaussianRateDistortion σ d by
    simpa only [blecMean_def, combinedStdDev_def, blecVariance_def] using hgoal
  have hμ_nonneg : 0 ≤ blecMean m n p := by
    rw [blecMean_def]
    exact mul_nonneg hh_nonneg (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hp i).2)
  have hvar_mean : blecVariance m n p ≤ h * blecMean m n p :=
    blecVariance_le_log_mul_blecMean m n hp
  have hSnk_sq : (combinedStdDev m n k p) ^ 2 = (k : ℝ) / 2 + blecVariance m n p := by
    rw [combinedStdDev_def,
      Real.sq_sqrt (add_nonneg (by positivity) (blecVariance_nonneg m n hp))]
  rcases le_or_gt (2 * (k : ℝ) * gaussianRateDistortion σ d + 2 * (k : ℝ)) (blecMean m n p) with
    hlarge | hsmall
  · have hSnk_le_sum : combinedStdDev m n k p ≤ √((k : ℝ) / 2) + √(h * blecMean m n p) := by
      calc combinedStdDev m n k p
          = √((k : ℝ) / 2 + blecVariance m n p) := combinedStdDev_def m n k p
        _ ≤ √((k : ℝ) / 2 + h * blecMean m n p) := Real.sqrt_le_sqrt (by linarith)
        _ ≤ √((k : ℝ) / 2) + √(h * blecMean m n p) :=
            sqrt_add_le_add_sqrt (by positivity) (mul_nonneg hh_nonneg hμ_nonneg)
    have hq_Snk : combinedStdDev m n k p * q ≤
        |q| * √((k : ℝ) / 2) + |q| * √(h * blecMean m n p) := by
      calc combinedStdDev m n k p * q
          ≤ combinedStdDev m n k p * |q| :=
            mul_le_mul_of_nonneg_left (le_abs_self q) hSnk_pos.le
        _ = |q| * combinedStdDev m n k p := mul_comm _ _
        _ ≤ |q| * (√((k : ℝ) / 2) + √(h * blecMean m n p)) :=
            mul_le_mul_of_nonneg_left hSnk_le_sum (abs_nonneg q)
        _ = |q| * √((k : ℝ) / 2) + |q| * √(h * blecMean m n p) := mul_add _ _ _
    have hamgm_μ : |q| * √(h * blecMean m n p) ≤ blecMean m n p / 2 + h * q ^ 2 / 2 := by
      have hmul_sq : √(h * blecMean m n p) = √h * √(blecMean m n p) :=
        Real.sqrt_mul hh_nonneg _
      have hu2 : (√(blecMean m n p)) ^ 2 = blecMean m n p := Real.sq_sqrt hμ_nonneg
      have hv2 : (|q| * √h) ^ 2 = h * q ^ 2 := by
        calc (|q| * √h) ^ 2 = |q| ^ 2 * (√h) ^ 2 := by ring
          _ = q ^ 2 * h := by rw [sq_abs, Real.sq_sqrt hh_nonneg]
          _ = h * q ^ 2 := mul_comm _ _
      have hsq_nn : 0 ≤ (√(blecMean m n p) - |q| * √h) ^ 2 := sq_nonneg _
      rw [hmul_sq]
      nlinarith
    have hamgm_k : |q| * √((k : ℝ) / 2) ≤ (k : ℝ) / 4 + q ^ 2 / 2 := by
      have hsqk2 : (√((k : ℝ) / 2)) ^ 2 = (k : ℝ) / 2 := Real.sq_sqrt (by positivity)
      have hsq_nn : 0 ≤ (√((k : ℝ) / 2) - |q|) ^ 2 := sq_nonneg _
      have hq2 : |q| ^ 2 = q ^ 2 := sq_abs q
      nlinarith
    have hlogk_le : Real.log (k : ℝ) ≤ (k : ℝ) :=
      (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
    have hk_reg1_real : 2 * (1 + h) * q ^ 2 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hk_ge_reg1)
    linarith [hC_pos]
  · have hSnk_le : combinedStdDev m n k p ≤ D₀ * √(k : ℝ) := by
      have hSnk_sq_le : (combinedStdDev m n k p) ^ 2 ≤ D₀ ^ 2 * (k : ℝ) := by
        have hD₀_sq : D₀ ^ 2 = 1 / 2 + 2 * h * (Rδ + 1) := Real.sq_sqrt (by positivity)
        have hμ_le : blecMean m n p ≤ 2 * (Rδ + 1) * (k : ℝ) := by
          rw [hRδ_eq] at hsmall; linarith
        have hv_le : blecVariance m n p ≤ 2 * h * (Rδ + 1) * (k : ℝ) :=
          hvar_mean.trans (by nlinarith [hh_nonneg])
        rw [hSnk_sq, hD₀_sq]
        linarith
      rw [← Real.sqrt_sq hSnk_pos.le, ← Real.sqrt_sq (mul_pos hD₀_pos hsqk_pos).le]
      refine Real.sqrt_le_sqrt ?_
      calc (combinedStdDev m n k p) ^ 2
          ≤ D₀ ^ 2 * (k : ℝ) := hSnk_sq_le
        _ = D₀ ^ 2 * (√(k : ℝ)) ^ 2 := by rw [Real.sq_sqrt hk_pos.le]
        _ = (D₀ * √(k : ℝ)) ^ 2 := by ring
    let x : ℝ :=
      (blecMean m n p - (k : ℝ) * gaussianRateDistortion σ d - (1 / 2 : ℝ) * Real.log (k : ℝ)) /
        combinedStdDev m n k p
    have hQx_le : gaussianQ x - D / √(k : ℝ) ≤ ε :=
      hnorm hσ hd hdδ n hp hk_ge_k₂ hex
    have hD_lt_ΔQ : D / √(k : ℝ) < ΔQ := by
      have hk_gap_real : ((2 * D / ΔQ) ^ 2 : ℝ) ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hk_ge_gap)
      have hsqrt_le : 2 * D / ΔQ ≤ √(k : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * D / ΔQ)]
        exact Real.sqrt_le_sqrt hk_gap_real
      have hhalf : D / √(k : ℝ) ≤ ΔQ / 2 := by
        rw [div_le_iff₀ hsqk_pos]
        calc D = (ΔQ / 2) * (2 * D / ΔQ) := by field_simp [hΔQ_pos.ne']
          _ ≤ (ΔQ / 2) * √(k : ℝ) := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      linarith
    have hQx_lt : gaussianQ x < gaussianQ (q - 1) := by
      dsimp [ΔQ] at hD_lt_ΔQ
      linarith
    have hx_gt : q - 1 < x := by
      by_contra hle
      exact (not_le_of_gt hQx_lt)
        (ProbabilityTheory.strictAnti_gaussianQ.antitone (not_lt.mp hle))
    rcases le_or_gt q x with hqx | hxq
    · have hmul : combinedStdDev m n k p * q ≤
          blecMean m n p - (k : ℝ) * gaussianRateDistortion σ d -
            (1 / 2 : ℝ) * Real.log (k : ℝ) := by
        have := (le_div_iff₀ hSnk_pos).mp hqx
        linarith
      linarith [hC_pos]
    · have hmvt := gaussianQ_sub_ge_of_Icc_left hx_gt.le hxq.le
      have hφ_le : φMin * (q - x) ≤ D / √(k : ℝ) := by linarith [hQq]
      have hq_sub_x : q - x ≤ D / (φMin * √(k : ℝ)) := by
        rw [le_div_iff₀ (mul_pos hφMin_pos hsqk_pos)]
        calc (q - x) * (φMin * √(k : ℝ))
            = (φMin * (q - x)) * √(k : ℝ) := by ring
          _ ≤ (D / √(k : ℝ)) * √(k : ℝ) := mul_le_mul_of_nonneg_right hφ_le hsqk_pos.le
          _ = D := div_mul_cancel₀ D hsqk_pos.ne'
      have hSnk_gap : combinedStdDev m n k p * (q - x) ≤ C := by
        calc combinedStdDev m n k p * (q - x)
            ≤ (D₀ * √(k : ℝ)) * (D / (φMin * √(k : ℝ))) :=
              mul_le_mul hSnk_le hq_sub_x (by linarith) (by positivity)
          _ = C := by
              dsimp [C]
              field_simp [hφMin_pos.ne', hsqk_pos.ne']
      have hSnk_x : combinedStdDev m n k p * x =
          blecMean m n p - (k : ℝ) * gaussianRateDistortion σ d -
            (1 / 2 : ℝ) * Real.log (k : ℝ) :=
        mul_div_cancel₀ _ hSnk_pos.ne'
      have hexpand : combinedStdDev m n k p * (q - x) =
          combinedStdDev m n k p * q - combinedStdDev m n k p * x := mul_sub _ _ _
      linarith

/-- Channel-uniform semi-asymptotic converse: for fixed `σ > 0`, `d ∈ (0, σ^2)`, `ε ∈ (0, 1)`,
and `m : ℕ`, there exist `k₀ ≥ 1` and `C > 0` (depending only on `d / σ^2`, `ε`, and `m`) such
that for every `n : ℕ`, erasure profile `p : Fin n → [0, 1]`, and `k ≥ k₀`, if a (possibly
randomized) $(d, \epsilon, n, k)$ source–channel code exists, then the third-order converse
information inequality holds. -/
theorem semi_asymptotic_converse.{u} {σ d ε : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2))
    (hε : ε ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    ∃ k₀ ≥ 1, ∃ C > 0,
      ∀ (n : ℕ) {p : Fin n → ℝ}, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
        ∀ {k : ℕ}, k₀ ≤ k →
          ExistsJSCCCode.{u} m n k p σ d ε →
          √((k : ℝ) / 2 + (Real.log ((2 : ℝ) ^ m)) ^ 2 * ∑ i : Fin n, p i * (1 - p i)) *
              stdNormalUpperQuantile ε + (1 / 2 : ℝ) * Real.log (k : ℝ) - C ≤
            Real.log ((2 : ℝ) ^ m) * ∑ i : Fin n, (1 - p i) -
              (k : ℝ) * gaussianRateDistortion σ d := by
  have hδ : d / σ ^ 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hd.1 (sq_pos_of_pos hσ), (div_lt_one (sq_pos_of_pos hσ)).mpr hd.2⟩
  obtain ⟨k₀, hk₀, C, hC, hthm⟩ := channel_uniform_converse_of_delta.{u} hδ hε m
  exact ⟨k₀, hk₀, C, hC, fun n {p} hp {k} hk hex ↦ hthm hσ hd rfl n hp hk hex⟩

/-- Deterministic specialization of `semi_asymptotic_converse` for deterministic
$(d, \epsilon, n, k)$ source–channel codes (`ExistsDeterministicJSCCCode`). -/
theorem semi_asymptotic_converse_deterministic {σ d ε : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) (hε : ε ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    ∃ k₀ ≥ 1, ∃ C > 0,
      ∀ (n : ℕ) {p : Fin n → ℝ}, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
        ∀ {k : ℕ}, k₀ ≤ k →
          ExistsDeterministicJSCCCode m n k p σ d ε →
          √((k : ℝ) / 2 + (Real.log ((2 : ℝ) ^ m)) ^ 2 * ∑ i : Fin n, p i * (1 - p i)) *
              stdNormalUpperQuantile ε + (1 / 2 : ℝ) * Real.log (k : ℝ) - C ≤
            Real.log ((2 : ℝ) ^ m) * ∑ i : Fin n, (1 - p i) -
              (k : ℝ) * gaussianRateDistortion σ d := by
  obtain ⟨k₀, hk₀, C, hC, hthm⟩ := semi_asymptotic_converse.{0} hσ hd hε m
  exact ⟨k₀, hk₀, C, hC, fun n {p} hp {k} hk hex ↦ hthm n hp hk hex.existsJSCCCode.{0}⟩

end Papers.arxiv_2609_38725
