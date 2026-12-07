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

public import Papers.arxiv_2609_38725.LocalQuadraticCLT

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2609_38725.SphericalCap

/-!
# Spherical-Cap Normal Approximation Specialization

Local exponential decay of `sphericalCapProb` near normalized energy $\upsilon = 1$, extended-real
measurability of `erealNegLog` (via `MeasureTheory.erealLog`), and the threshold-uniform
$O(k^{-1/2})$ normal approximation specialization for
$-\log \rho_{k, d}(\Upsilon) + \xi_k(\Upsilon)$ (`arXiv:2609.38725v2`, standard Lean axioms):

1. **Extended-real logarithm measurability and sum well-definedness**: `measurable_erealNegLog`,
   `erealNegLog_ne_bot`, and `measurable_ereal_add_of_avoid`.
2. **Local exponential decay of `sphericalCapProb`**: `sphericalCapProb_local_exp_decay` proving
   `0 < sphericalCapProb k σ d υ ≤ C * exp(-γ * k)` on a neighborhood `[1 - η, 1 + η]` depending
   only on `δ = d / σ^2`.
3. **Spherical-cap normal approximation**: `spherical_cap_normal_approximation_chiSquared`,
   `spherical_cap_normal_approximation_pointwise`, `bddAbove_spherical_cap_kolmogorov`, and
   `spherical_cap_normal_approximation` with constants `(C, k₀)` depending only on
   `(δ = d / σ^2, η₁, k₁, C₁)`.

## Main declarations

- `Papers.arxiv_2609_38725.measurable_erealNegLog`,
  `Papers.arxiv_2609_38725.measurable_ereal_add_of_avoid`
- `Papers.arxiv_2609_38725.sphericalCapProb_local_exp_decay`
- `Papers.arxiv_2609_38725.spherical_cap_normal_approximation_chiSquared`,
  `Papers.arxiv_2609_38725.spherical_cap_normal_approximation_pointwise`,
  `Papers.arxiv_2609_38725.bddAbove_spherical_cap_kolmogorov`,
  `Papers.arxiv_2609_38725.spherical_cap_normal_approximation`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.38725v2`):
- Section II, Corollary 2 (`\label{coro_specialize}`, L757–778), and
- Appendix B, spherical-cap specialization (`\label{eq:spherical-cap-local-decay}`, L2061–2202).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_38725

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Extended-real logarithm measurability and sum well-definedness -/

/-- Borel measurability of `erealNegLog : ℝ → EReal`. -/
theorem measurable_erealNegLog : Measurable erealNegLog := by
  rw [funext erealNegLog_def]
  exact MeasureTheory.measurable_erealLog.neg

/-- `erealNegLog x` never takes the value `⊥` ($-\infty$). -/
theorem erealNegLog_ne_bot (x : ℝ) : erealNegLog x ≠ ⊥ := by
  by_cases hx : x ≤ 0
  · simp [erealNegLog_of_nonpos hx]
  · simp [erealNegLog_of_pos (lt_of_not_ge hx)]

/-- Pointwise sum of two measurable `EReal`-valued functions avoiding the indeterminate pairs
`(⊤, ⊥)` and `(⊥, ⊤)` is measurable. -/
theorem measurable_ereal_add_of_avoid {α : Type*} [MeasurableSpace α]
    {f g : α → EReal} (hf : Measurable f) (hg : Measurable g)
    (h₁ : ∀ a, f a ≠ ⊤ ∨ g a ≠ ⊥) (h₂ : ∀ a, f a ≠ ⊥ ∨ g a ≠ ⊤) :
    Measurable fun a ↦ f a + g a := by
  let D : Set (EReal × EReal) := {p | (p.1 ≠ ⊤ ∨ p.2 ≠ ⊥) ∧ (p.1 ≠ ⊥ ∨ p.2 ≠ ⊤)}
  have hcont : ContinuousOn (fun p : EReal × EReal ↦ p.1 + p.2) D :=
    fun p hp ↦ (EReal.continuousAt_add hp.1 hp.2).continuousWithinAt
  have hmeas_D : Measurable (D.domRestrict fun p : EReal × EReal ↦ p.1 + p.2) :=
    (continuousOn_iff_continuous_domRestrict.mp hcont).measurable
  let φ : α → D := fun a ↦ ⟨(f a, g a), ⟨h₁ a, h₂ a⟩⟩
  have hφ : Measurable φ := (hf.prodMk hg).subtype_mk
  exact hmeas_D.comp hφ

/-! ### 2. Spherical-cap local exponential decay -/

private def capHeightOfDelta (δ υ : ℝ) : ℝ :=
  (υ + 1 - 2 * δ) / (2 * √υ * √(1 - δ))

private def capRadiusNeighborhood (δ : ℝ) : ℝ :=
  min ((1 - δ) / 2) (δ * (1 - δ))

private lemma capRadiusNeighborhood_mem_Ioo {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    capRadiusNeighborhood δ ∈ Ioo (0 : ℝ) (1 / 2) := by
  have h1 : 0 < (1 - δ) / 2 := by linarith [hδ.2]
  have h2 : 0 < δ * (1 - δ) := mul_pos hδ.1 (sub_pos.mpr hδ.2)
  have h3 : (1 - δ) / 2 < 1 / 2 := by linarith [hδ.1]
  exact ⟨lt_min h1 h2, (min_le_left _ _).trans_lt h3⟩

private lemma sphericalCapProb_eq_area_of_delta {k : ℕ} {σ d δ : ℝ} (hdδ : d / σ ^ 2 = δ)
    (υ : ℝ) :
    sphericalCapProb k σ d υ = sphericalCapArea k (capHeightOfDelta δ υ) := by
  rw [sphericalCapProb_def, hdδ, capHeightOfDelta]

private lemma gaussianRateDistortion_eq_of_delta {σ d δ : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) (hdδ : d / σ ^ 2 = δ) :
    gaussianRateDistortion σ d = -(1 / 2 : ℝ) * Real.log δ := by
  rw [gaussianRateDistortion_of_lt hd.1 hd.2]
  have hratio : σ ^ 2 / d = δ⁻¹ := by
    rw [← hdδ, inv_div]
  rw [hratio, Real.log_inv]
  ring

private lemma capHeightOfDelta_local_bounds {δ υ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hυ : |υ - 1| ≤ capRadiusNeighborhood δ) :
    1 / 2 < υ ∧ υ < 3 / 2 ∧
      (3 / 8 : ℝ) * √(1 - δ) ≤ capHeightOfDelta δ υ ∧
      capHeightOfDelta δ υ ∈ Ioo (0 : ℝ) 1 ∧
      1 - (capHeightOfDelta δ υ) ^ 2 ∈ Icc (δ / 2) (1 - (9 / 64 : ℝ) * (1 - δ)) ∧
      (3 / 4 : ℝ) ≤ 1 - (υ - 1) ^ 2 / (4 * δ * (1 - δ)) := by
  have hη_mem := capRadiusNeighborhood_mem_Ioo hδ
  have hη1 : capRadiusNeighborhood δ ≤ (1 - δ) / 2 := min_le_left _ _
  have hη2 : capRadiusNeighborhood δ ≤ δ * (1 - δ) := min_le_right _ _
  rcases abs_le.mp hυ with ⟨hυ_low, hυ_high⟩
  have hυ_gt : 1 / 2 < υ := by linarith [hη_mem.2]
  have hυ_lt : υ < 3 / 2 := by linarith [hη_mem.2]
  have hυ_pos : 0 < υ := by linarith
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hsqrt1δ_pos : 0 < √(1 - δ) := Real.sqrt_pos.mpr h1δ_pos
  have hsqrtυ_pos : 0 < √υ := Real.sqrt_pos.mpr hυ_pos
  have hsqrtυ_lt : √υ < 2 := by
    have h4 : √υ < √(4 : ℝ) := Real.sqrt_lt_sqrt hυ_pos.le (by linarith)
    have hsq4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [hsq4] at h4
  have hnum_low : (3 / 2 : ℝ) * (1 - δ) ≤ υ + 1 - 2 * δ := by linarith
  have hden_pos : 0 < 2 * √υ * √(1 - δ) := by positivity
  have hden_up : 2 * √υ * √(1 - δ) ≤ 4 * √(1 - δ) := by nlinarith
  have ht_low : (3 / 8 : ℝ) * √(1 - δ) ≤ capHeightOfDelta δ υ := by
    rw [capHeightOfDelta, le_div_iff₀ hden_pos]
    calc (3 / 8 : ℝ) * √(1 - δ) * (2 * √υ * √(1 - δ))
        ≤ (3 / 8 : ℝ) * √(1 - δ) * (4 * √(1 - δ)) :=
          mul_le_mul_of_nonneg_left hden_up (by positivity)
      _ = (3 / 2 : ℝ) * (√(1 - δ)) ^ 2 := by ring
      _ = (3 / 2 : ℝ) * (1 - δ) := by rw [Real.sq_sqrt h1δ_pos.le]
      _ ≤ υ + 1 - 2 * δ := hnum_low
  have ht_pos : 0 < capHeightOfDelta δ υ := lt_of_lt_of_le (by positivity) ht_low
  have hsq_le : (υ - 1) ^ 2 ≤ δ * (1 - δ) := by
    have habs_le : |υ - 1| ≤ δ * (1 - δ) := hυ.trans hη2
    calc (υ - 1) ^ 2 = |υ - 1| ^ 2 := (sq_abs _).symm
      _ ≤ (δ * (1 - δ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      _ ≤ δ * (1 - δ) := by
          rw [sq]
          exact mul_le_of_le_one_left (mul_nonneg hδ.1.le h1δ_pos.le) (by nlinarith [hδ.1, hδ.2])
  have h4δ_pos : 0 < 4 * δ * (1 - δ) := mul_pos (mul_pos (by norm_num) hδ.1) h1δ_pos
  have hquad_low : (3 / 4 : ℝ) ≤ 1 - (υ - 1) ^ 2 / (4 * δ * (1 - δ)) := by
    have hdiv : (υ - 1) ^ 2 / (4 * δ * (1 - δ)) ≤ 1 / 4 := by
      rw [div_le_iff₀ h4δ_pos]
      linarith
    linarith
  have hs_eq : 1 - (capHeightOfDelta δ υ) ^ 2 =
      (δ / υ) * (1 - (υ - 1) ^ 2 / (4 * δ * (1 - δ))) :=
    one_sub_sq_capThreshold_eq hδ hυ_pos
  have hs_low : δ / 2 ≤ 1 - (capHeightOfDelta δ υ) ^ 2 := by
    rw [hs_eq]
    have hδυ : (2 / 3 : ℝ) * δ ≤ δ / υ := by
      rw [le_div_iff₀ hυ_pos]
      nlinarith [hδ.1]
    calc δ / 2 = ((2 / 3 : ℝ) * δ) * (3 / 4 : ℝ) := by ring
      _ ≤ (δ / υ) * (1 - (υ - 1) ^ 2 / (4 * δ * (1 - δ))) :=
        mul_le_mul hδυ hquad_low (by positivity) (div_nonneg hδ.1.le hυ_pos.le)
  have hs_high : 1 - (capHeightOfDelta δ υ) ^ 2 ≤ 1 - (9 / 64 : ℝ) * (1 - δ) := by
    have ht_sq : ((3 / 8 : ℝ) * √(1 - δ)) ^ 2 ≤ (capHeightOfDelta δ υ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) ht_low 2
    have hlhs : ((3 / 8 : ℝ) * √(1 - δ)) ^ 2 = (9 / 64 : ℝ) * (1 - δ) := by
      rw [mul_pow, Real.sq_sqrt h1δ_pos.le]; ring
    linarith
  have ht_lt1 : capHeightOfDelta δ υ < 1 := by
    have htsq_lt1 : (capHeightOfDelta δ υ) ^ 2 < 1 ^ 2 := by linarith [hδ.1]
    exact (sq_lt_sq₀ ht_pos.le zero_le_one).mp htsq_lt1
  exact ⟨hυ_gt, hυ_lt, ht_low, ⟨ht_pos, ht_lt1⟩, ⟨hs_low, hs_high⟩, hquad_low⟩

/-- Local exponential decay of `sphericalCapProb` near normalized energy `υ = 1`: for every
`δ ∈ (0, 1)`, there exist `η ∈ (0, 1 / 2)`, `C > 0`, and `γ > 0` depending only on `δ` such that
for all `σ > 0`, `d ∈ (0, σ^2)` with `d / σ^2 = δ`, `k ≥ 2`, and `υ ∈ [1 - η, 1 + η]`,
`0 < sphericalCapProb k σ d υ ≤ C * exp(-γ * k)`. -/
theorem sphericalCapProb_local_exp_decay {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 2), ∃ C > 0, ∃ γ > 0,
      ∀ {σ d : ℝ}, 0 < σ → d ∈ Ioo (0 : ℝ) (σ ^ 2) → d / σ ^ 2 = δ →
        ∀ {k : ℕ}, 2 ≤ k → ∀ {υ : ℝ}, υ ∈ Icc (1 - η) (1 + η) →
          0 < sphericalCapProb k σ d υ ∧
            sphericalCapProb k σ d υ ≤ C * Real.exp (-γ * (k : ℝ)) := by
  let η : ℝ := capRadiusNeighborhood δ
  have hη : η ∈ Ioo (0 : ℝ) (1 / 2) := capRadiusNeighborhood_mem_Ioo hδ
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ.2
  let smax : ℝ := 1 - (9 / 64 : ℝ) * (1 - δ)
  have hsmax_pos : 0 < smax := by dsimp [smax]; nlinarith [hδ.1, hδ.2]
  have hsmax_lt1 : smax < 1 := by dsimp [smax]; linarith
  let γ : ℝ := -Real.log smax / 2
  have hγ_pos : 0 < γ := by
    dsimp [γ]
    exact div_pos (neg_pos.mpr (Real.log_neg hsmax_pos hsmax_lt1)) two_pos
  let C : ℝ :=
    Real.exp 1 * smax ^ (-(1 / 2 : ℝ)) * ((9 / 64 : ℝ) * (1 - δ)) ^ (-(1 / 2 : ℝ))
  have hC_pos : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos hsmax_pos _))
      (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨η, hη, C, hC_pos, γ, hγ_pos, ?_⟩
  intro σ d _ _ hdδ k hk2 υ hυ_mem
  have hυ_abs : |υ - 1| ≤ η := abs_le.mpr ⟨by linarith [hυ_mem.1], by linarith [hυ_mem.2]⟩
  obtain ⟨_, _, _, ht_mem, hs_mem, _⟩ := capHeightOfDelta_local_bounds hδ hυ_abs
  set t : ℝ := capHeightOfDelta δ υ
  set s : ℝ := 1 - t ^ 2
  have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.1, hs_mem.1], by linarith [hs_mem.2]⟩
  rw [sphericalCapProb_eq_area_of_delta hdδ, sphericalCapArea_eq_capPrefactor_mul hk2 ht_mem]
  have hpref_pos : 0 < capPrefactor k := capPrefactor_pos hk2
  have hcorr_ge1 : 1 ≤ capCorrection k s := one_le_capCorrection hk2 hs_Ioo
  have hpos : 0 < capPrefactor k * s ^ (((k : ℝ) - 1) / 2) * capCorrection k s :=
    mul_pos (mul_pos hpref_pos (Real.rpow_pos_of_pos hs_Ioo.1 _))
      (lt_of_lt_of_le zero_lt_one hcorr_ge1)
  refine ⟨hpos, ?_⟩
  have hpref_le : capPrefactor k ≤ Real.exp 1 := by
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hlogk_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
    have hlog2pi_nonneg : 0 ≤ Real.log (2 * Real.pi) :=
      Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hinv_le1 : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have habs := (abs_le.mp (abs_neg_log_capPrefactor_sub_le_inv hk2)).1
    have hlog_le1 : Real.log (capPrefactor k) ≤ 1 := by linarith
    exact (Real.log_le_iff_le_exp hpref_pos).mp hlog_le1
  have hexp_nonneg : 0 ≤ ((k : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hrpow_le :
      s ^ (((k : ℝ) - 1) / 2) ≤ smax ^ (-(1 / 2 : ℝ)) * Real.exp (-γ * (k : ℝ)) := by
    calc s ^ (((k : ℝ) - 1) / 2)
        ≤ smax ^ (((k : ℝ) - 1) / 2) :=
          Real.rpow_le_rpow hs_Ioo.1.le hs_mem.2 hexp_nonneg
      _ = smax ^ (-(1 / 2 : ℝ) + (k : ℝ) / 2) := by congr 1; ring
      _ = smax ^ (-(1 / 2 : ℝ)) * smax ^ ((k : ℝ) / 2) := Real.rpow_add hsmax_pos _ _
      _ = smax ^ (-(1 / 2 : ℝ)) * Real.exp (-γ * (k : ℝ)) := by
          congr 1
          rw [Real.rpow_def_of_pos hsmax_pos]
          congr 1; dsimp [γ]; ring
  have hcorr_le : capCorrection k s ≤ ((9 / 64 : ℝ) * (1 - δ)) ^ (-(1 / 2 : ℝ)) := by
    have h1s_low : (9 / 64 : ℝ) * (1 - δ) ≤ 1 - s := by linarith [hs_mem.2]
    exact (capCorrection_le_inv_sqrt hk2 hs_Ioo).trans
      (Real.rpow_le_rpow_of_nonpos (by positivity) h1s_low (by norm_num))
  calc capPrefactor k * s ^ (((k : ℝ) - 1) / 2) * capCorrection k s
      ≤ (Real.exp 1 * (smax ^ (-(1 / 2 : ℝ)) * Real.exp (-γ * (k : ℝ)))) *
          ((9 / 64 : ℝ) * (1 - δ)) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul (mul_le_mul hpref_le hrpow_le (Real.rpow_nonneg hs_Ioo.1.le _)
          (Real.exp_pos 1).le) hcorr_le (by linarith) (by positivity)
    _ = C * Real.exp (-γ * (k : ℝ)) := by dsimp [C]; ring

/-! ### 3. Spherical-cap normal approximation specialization (Corollary 2) -/

private def capLocalRate (δ υ : ℝ) : ℝ :=
  Real.log υ - Real.log (1 - (υ - 1) ^ 2 / (4 * δ * (1 - δ)))

private lemma capLocalRate_one_and_deriv {δ : ℝ} :
    capLocalRate δ 1 = 0 ∧ deriv (capLocalRate δ) 1 = 1 := by
  have h1 : capLocalRate δ 1 = 0 := by simp [capLocalRate]
  have hd_quad :
      HasDerivAt (fun υ : ℝ ↦ 1 - (υ - 1) ^ 2 / (4 * δ * (1 - δ))) 0 1 := by
    have hp := ((hasDerivAt_id (1 : ℝ)).sub_const 1).pow 2
    have hdiv := hp.div_const (4 * δ * (1 - δ))
    have hsub := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub hdiv
    convert hsub using 1
    · ext υ; rfl
    · norm_num
  have hd_log_quad :
      HasDerivAt (fun υ : ℝ ↦ Real.log (1 - (υ - 1) ^ 2 / (4 * δ * (1 - δ)))) 0 1 := by
    have hval : (1 : ℝ) - (1 - 1) ^ 2 / (4 * δ * (1 - δ)) ≠ 0 := by norm_num
    convert hd_quad.log hval using 1
    norm_num
  have hd_log : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
  have hd_diff : HasDerivAt (capLocalRate δ) 1 1 := by
    convert hd_log.sub hd_log_quad using 1
    · ext υ; rfl
    · ring
  exact ⟨h1, hd_diff.deriv⟩

private lemma exists_pure_cap_local_quadratic_expansion
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ capRadiusNeighborhood δ) (k₂ : ℕ) (hk₂ : 2 ≤ k₂) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      HasLocalQuadraticExpansion
        (fun k υ ↦ erealNegLog (sphericalCapArea k (capHeightOfDelta δ υ)))
        (fun k ↦ (k : ℝ) * (-(1 / 2 : ℝ) * Real.log δ) + (1 / 2 : ℝ) * Real.log (k : ℝ))
        η k₂ C₀ := by
  let S : Set ℝ := Icc (1 - η) (1 + η)
  have hS_bounds : ∀ υ ∈ S, |υ - 1| ≤ capRadiusNeighborhood δ := fun υ hυ ↦
    (abs_le.mpr ⟨by linarith [hυ.1], by linarith [hυ.2]⟩).trans hη_le
  have hh_smooth : ContDiffOn ℝ 2 (capLocalRate δ) S := by
    have hlog1 : ContDiffOn ℝ 2 Real.log S :=
      contDiffOn_id.log fun υ hυ ↦ by
        have hgt := (capHeightOfDelta_local_bounds hδ (hS_bounds υ hυ)).1
        exact (by linarith : (0 : ℝ) < υ).ne'
    have hpoly : ContDiffOn ℝ 2 (fun υ : ℝ ↦ 1 - (υ - 1) ^ 2 / (4 * δ * (1 - δ))) S :=
      contDiffOn_const.sub (((contDiffOn_id.sub contDiffOn_const).pow 2).div_const _)
    have hlog2 : ContDiffOn ℝ 2
        (fun υ : ℝ ↦ Real.log (1 - (υ - 1) ^ 2 / (4 * δ * (1 - δ)))) S :=
      hpoly.log fun υ hυ ↦ by
        have hgt := (capHeightOfDelta_local_bounds hδ (hS_bounds υ hυ)).2.2.2.2.2
        exact (by linarith : (0 : ℝ) < 1 - (υ - 1) ^ 2 / (4 * δ * (1 - δ))).ne'
    exact hlog1.sub hlog2
  obtain ⟨hh1, hdh1⟩ := capLocalRate_one_and_deriv (δ := δ)
  let b : ℕ → ℝ :=
    fun k ↦ (k : ℝ) * (-(1 / 2 : ℝ) * Real.log δ) + (1 / 2 : ℝ) * Real.log (k : ℝ)
  let r : ℕ → ℝ → ℝ := fun k υ ↦
    let s := 1 - (capHeightOfDelta δ υ) ^ 2
    (-Real.log (capPrefactor k) - (1 / 2 : ℝ) * Real.log (k : ℝ)) +
      (1 / 2 : ℝ) * Real.log s - Real.log (capCorrection k s)
  let M : ℝ :=
    (1 + (1 / 2 : ℝ) * Real.log (2 * Real.pi)) +
      (1 / 2 : ℝ) * (-Real.log (δ / 2)) +
      |Real.log (((9 / 64 : ℝ) * (1 - δ)) ^ (-(1 / 2 : ℝ)))|
  have hδ2_pos : 0 < δ / 2 := by linarith [hδ.1]
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hlog_δ2_neg : Real.log (δ / 2) < 0 := Real.log_neg hδ2_pos (by linarith [hδ.2])
  have hlog2pi_pos : 0 < Real.log (2 * Real.pi) :=
    Real.log_pos (by linarith [Real.pi_gt_three])
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    have : 0 < -Real.log (δ / 2) := neg_pos.mpr hlog_δ2_neg
    positivity
  have hr_bdd : ∀ k ≥ k₂, ∀ υ ∈ S, |r k υ| ≤ M := by
    intro k hk υ hυ
    have hk2 : 2 ≤ k := hk₂.trans hk
    obtain ⟨_, _, _, _, hs_mem, _⟩ := capHeightOfDelta_local_bounds hδ (hS_bounds υ hυ)
    set s : ℝ := 1 - (capHeightOfDelta δ υ) ^ 2
    have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le hδ2_pos hs_mem.1, lt_of_le_of_lt hs_mem.2 (by linarith [h1δ_pos])⟩
    have h1 : |-Real.log (capPrefactor k) - (1 / 2 : ℝ) * Real.log (k : ℝ)| ≤
        1 + (1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
      have habs := abs_neg_log_capPrefactor_sub_le_inv hk2
      have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hinv : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      rcases abs_le.mp habs with ⟨hl, hu⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |(1 / 2 : ℝ) * Real.log s| ≤ (1 / 2 : ℝ) * (-Real.log (δ / 2)) := by
      have hlogs_neg : Real.log s < 0 := Real.log_neg hs_Ioo.1 hs_Ioo.2
      have hlogs_low : Real.log (δ / 2) ≤ Real.log s := Real.log_le_log hδ2_pos hs_mem.1
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_neg hlogs_neg]
      linarith
    have h3 : |Real.log (capCorrection k s)| ≤
        |Real.log (((9 / 64 : ℝ) * (1 - δ)) ^ (-(1 / 2 : ℝ)))| := by
      have hcorr_ge1 : 1 ≤ capCorrection k s := one_le_capCorrection hk2 hs_Ioo
      have h1s_low : (9 / 64 : ℝ) * (1 - δ) ≤ 1 - s := by linarith [hs_mem.2]
      have hcorr_up : capCorrection k s ≤ ((9 / 64 : ℝ) * (1 - δ)) ^ (-(1 / 2 : ℝ)) :=
        (capCorrection_le_inv_sqrt hk2 hs_Ioo).trans
          (Real.rpow_le_rpow_of_nonpos (by positivity) h1s_low (by norm_num))
      have hlog_nonneg : 0 ≤ Real.log (capCorrection k s) := Real.log_nonneg hcorr_ge1
      have hlog_le : Real.log (capCorrection k s) ≤
          Real.log (((9 / 64 : ℝ) * (1 - δ)) ^ (-(1 / 2 : ℝ))) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one hcorr_ge1) hcorr_up
      rw [abs_of_nonneg hlog_nonneg]
      exact hlog_le.trans (le_abs_self _)
    dsimp only [r]
    calc |(-Real.log (capPrefactor k) - (1 / 2 : ℝ) * Real.log (k : ℝ)) +
            (1 / 2 : ℝ) * Real.log s - Real.log (capCorrection k s)|
        ≤ |-Real.log (capPrefactor k) - (1 / 2 : ℝ) * Real.log (k : ℝ)| +
            |(1 / 2 : ℝ) * Real.log s| + |Real.log (capCorrection k s)| := by
          refine (abs_sub _ _).trans ?_
          linarith [abs_add_le (-Real.log (capPrefactor k) - (1 / 2 : ℝ) * Real.log (k : ℝ))
            ((1 / 2 : ℝ) * Real.log s)]
      _ ≤ M := by dsimp [M]; linarith
  have hf_eq : ∀ k ≥ k₂, ∀ υ ∈ S,
      erealNegLog (sphericalCapArea k (capHeightOfDelta δ υ)) =
        ((b k + ((k : ℝ) / 2) * capLocalRate δ υ + r k υ : ℝ) : EReal) := by
    intro k hk υ hυ
    have hk2 : 2 ≤ k := hk₂.trans hk
    obtain ⟨hυ_gt, _, _, ht_mem, hs_mem, hquad_low⟩ :=
      capHeightOfDelta_local_bounds hδ (hS_bounds υ hυ)
    have hυ_pos : 0 < υ := by linarith
    set t : ℝ := capHeightOfDelta δ υ with ht_def
    set s : ℝ := 1 - t ^ 2 with hs_def
    have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le hδ2_pos hs_mem.1, lt_of_le_of_lt hs_mem.2 (by linarith [h1δ_pos])⟩
    have hpref_pos : 0 < capPrefactor k := capPrefactor_pos hk2
    have hrpow_pos : 0 < s ^ (((k : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hs_Ioo.1 _
    have hcorr_pos : 0 < capCorrection k s :=
      lt_of_lt_of_le zero_lt_one (one_le_capCorrection hk2 hs_Ioo)
    have harea_eq := sphericalCapArea_eq_capPrefactor_mul hk2 ht_mem
    have harea_pos : 0 < sphericalCapArea k t := by
      rw [harea_eq]; exact mul_pos (mul_pos hpref_pos hrpow_pos) hcorr_pos
    rw [erealNegLog_of_pos harea_pos]
    dsimp only [b, r, capLocalRate]
    simp only [← ht_def, ← hs_def]
    erw [← EReal.coe_neg]
    congr 1
    rw [harea_eq, Real.log_mul (mul_pos hpref_pos hrpow_pos).ne' hcorr_pos.ne',
      Real.log_mul hpref_pos.ne' hrpow_pos.ne', Real.log_rpow hs_Ioo.1]
    have hs_fact : s = (δ / υ) * (1 - (υ - 1) ^ 2 / (4 * δ * (1 - δ))) :=
      one_sub_sq_capThreshold_eq hδ hυ_pos
    have hquad_pos : 0 < 1 - (υ - 1) ^ 2 / (4 * δ * (1 - δ)) := by linarith
    have hlogs : Real.log s =
        Real.log δ - Real.log υ + Real.log (1 - (υ - 1) ^ 2 / (4 * δ * (1 - δ))) := by
      rw [hs_fact, Real.log_mul (div_pos hδ.1 hυ_pos).ne' hquad_pos.ne',
        Real.log_div hδ.1.ne' hυ_pos.ne']
    rw [hlogs]
    ring
  exact hasLocalQuadraticExpansion_of_contDiffOn hη_pos hM_nonneg hh_smooth hh1 hdh1 hr_bdd hf_eq

private lemma aemeasurable_negLog_sphericalCapProb_add
    {k : ℕ} (hk : 1 ≤ k) (σ d : ℝ) {ξ : ℝ → EReal}
    (hξ : Measurable ((Ioi (0 : ℝ)).domRestrict ξ))
    (hwd : ∀ υ > 0, sphericalCapProb k σ d υ = 0 → ξ υ ≠ ⊥) :
    AEMeasurable (fun υ ↦ erealNegLog (sphericalCapProb k σ d υ) + ξ υ)
      (normalizedChiSquaredMeasure k) := by
  refine aemeasurable_normalizedChiSquaredMeasure_of_measurable_domRestrict hk ?_
  have hm1 : Measurable ((Ioi (0 : ℝ)).domRestrict
      (fun υ ↦ erealNegLog (sphericalCapProb k σ d υ))) :=
    (measurable_erealNegLog.comp (measurable_sphericalCapProb hk σ d)).comp
      measurable_subtype_coe
  refine measurable_ereal_add_of_avoid hm1 hξ (fun u ↦ ?_)
    (fun _ ↦ Or.inl (erealNegLog_ne_bot _))
  by_cases hρ0 : sphericalCapProb k σ d u.1 = 0
  · exact Or.inr (hwd u.1 u.2 hρ0)
  · have hρ_pos : 0 < sphericalCapProb k σ d u.1 :=
      lt_of_le_of_ne (sphericalCapProb_nonneg k σ d u.1) (Ne.symm hρ0)
    left
    simp [erealNegLog_of_pos hρ_pos]

/-- Normalized chi-squared form of the spherical-cap normal approximation: for every `δ ∈ (0, 1)`,
`η₁ ∈ (0, 1)`, `k₁ ≥ 1`, and `C₁ ≥ 0`, there exist `C > 0` and `k₀ ≥ k₁` depending only on
`(δ, η₁, k₁, C₁)` such that for all `(σ, d)` with `d / σ^2 = δ` and all `(0, ∞)`-measurable
perturbations `ξ` avoiding `(+\infty) + (-\infty)` on `(0, ∞)` and bounded by `C₁` on
`|υ - 1| ≤ η₁`, the standardized sum `(W_k - b_k) / √(k / 2)` satisfies the `C / √k` normal
approximation uniformly over `w : ℝ`. -/
theorem spherical_cap_normal_approximation_chiSquared
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {η₁ : ℝ} (hη₁ : η₁ ∈ Ioo (0 : ℝ) 1)
    {k₁ : ℕ} (hk₁ : 1 ≤ k₁) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ C > 0, ∃ k₀ ≥ k₁,
      ∀ {σ d : ℝ}, 0 < σ → d ∈ Ioo (0 : ℝ) (σ ^ 2) → d / σ ^ 2 = δ →
        ∀ ξ : ℕ → ℝ → EReal,
          (∀ k ≥ k₁, Measurable ((Ioi (0 : ℝ)).domRestrict (ξ k))) →
          (∀ k ≥ 1, ∀ υ > 0, sphericalCapProb k σ d υ = 0 → ξ k υ ≠ ⊥) →
          (∀ k ≥ k₁, ∀ υ : ℝ, |υ - 1| ≤ η₁ → ∃ y : ℝ, ξ k υ = (y : EReal) ∧ |y| ≤ C₁) →
          ∀ k ≥ k₀, ∀ w : ℝ,
            |(normalizedChiSquaredMeasure k).real
                {υ | erealCenterScale
                  (erealNegLog (sphericalCapProb k σ d υ) + ξ k υ)
                  ((k : ℝ) * gaussianRateDistortion σ d + (1 / 2 : ℝ) * Real.log (k : ℝ))
                  (√((k : ℝ) / 2)) ≤ (w : EReal)} -
              cdf (gaussianReal 0 1) w| ≤ C / √(k : ℝ) := by
  let η : ℝ := min η₁ (capRadiusNeighborhood δ)
  have hη_mem_δ := capRadiusNeighborhood_mem_Ioo hδ
  have hη_pos : 0 < η := lt_min hη₁.1 hη_mem_δ.1
  have hη_Ioo : η ∈ Ioo (0 : ℝ) 1 := ⟨hη_pos, (min_le_left _ _).trans_lt hη₁.2⟩
  let k₂ : ℕ := max k₁ 2
  have hk₂_ge2 : 2 ≤ k₂ := le_max_right k₁ 2
  have hk₂_ge1 : 1 ≤ k₂ := hk₁.trans (le_max_left k₁ 2)
  obtain ⟨C₀, hC₀, hloc₀⟩ :=
    exists_pure_cap_local_quadratic_expansion hδ hη_pos (min_le_right _ _) k₂ hk₂_ge2
  obtain ⟨C, hC, k₀, hk₀_ge_k₂, hclt⟩ :=
    abs_sub_stdNormalCDF_le_of_local_quadratic_expansion hη_Ioo hk₂_ge1
      (add_nonneg hC₀ hC₁)
  refine ⟨C, hC, k₀, (le_max_left k₁ 2).trans hk₀_ge_k₂, ?_⟩
  intro σ d _ hd hdδ ξ hξ_meas hwd hξ_loc k hk w
  let f : ℕ → ℝ → EReal := fun j υ ↦ erealNegLog (sphericalCapProb j σ d υ) + ξ j υ
  let b : ℕ → ℝ :=
    fun j ↦ (j : ℝ) * gaussianRateDistortion σ d + (1 / 2 : ℝ) * Real.log (j : ℝ)
  have hae : ∀ j ≥ k₂, AEMeasurable (f j) (normalizedChiSquaredMeasure j) := fun j hj ↦
    aemeasurable_negLog_sphericalCapProb_add (hk₂_ge1.trans hj) σ d
      (hξ_meas j ((le_max_left k₁ 2).trans hj)) (hwd j (hk₂_ge1.trans hj))
  have hloc : HasLocalQuadraticExpansion f b η k₂ (C₀ + C₁) := by
    intro j hj υ hυ
    obtain ⟨y₀, hy₀_eq, hy₀_bdd⟩ := hloc₀ j hj υ hυ
    dsimp only at hy₀_eq hy₀_bdd
    obtain ⟨y₁, hy₁_eq, hy₁_bdd⟩ :=
      hξ_loc j ((le_max_left k₁ 2).trans hj) υ (hυ.trans (min_le_left _ _))
    refine ⟨y₀ + y₁, ?_, ?_⟩
    · dsimp [f]
      rw [sphericalCapProb_eq_area_of_delta hdδ, hy₀_eq, hy₁_eq]
    · have hb_eq :
          b j = (j : ℝ) * (-(1 / 2 : ℝ) * Real.log δ) + (1 / 2 : ℝ) * Real.log (j : ℝ) := by
        dsimp [b]; rw [gaussianRateDistortion_eq_of_delta hd hdδ]
      rw [hb_eq,
        show y₀ + y₁ -
            ((j : ℝ) * (-(1 / 2 : ℝ) * Real.log δ) + (1 / 2 : ℝ) * Real.log (j : ℝ)) -
            ((j : ℝ) / 2) * (υ - 1) =
          (y₀ - ((j : ℝ) * (-(1 / 2 : ℝ) * Real.log δ) + (1 / 2 : ℝ) * Real.log (j : ℝ)) -
            ((j : ℝ) / 2) * (υ - 1)) + y₁ by ring]
      have h1_le : 1 ≤ 1 + (j : ℝ) * (υ - 1) ^ 2 := le_add_of_nonneg_right (by positivity)
      calc |(y₀ - ((j : ℝ) * (-(1 / 2 : ℝ) * Real.log δ) + (1 / 2 : ℝ) * Real.log (j : ℝ)) -
              ((j : ℝ) / 2) * (υ - 1)) + y₁|
          ≤ |y₀ - ((j : ℝ) * (-(1 / 2 : ℝ) * Real.log δ) + (1 / 2 : ℝ) * Real.log (j : ℝ)) -
              ((j : ℝ) / 2) * (υ - 1)| + |y₁| := abs_add_le _ _
        _ ≤ C₀ * (1 + (j : ℝ) * (υ - 1) ^ 2) + C₁ * (1 + (j : ℝ) * (υ - 1) ^ 2) :=
            add_le_add hy₀_bdd (hy₁_bdd.trans (by nlinarith))
        _ = (C₀ + C₁) * (1 + (j : ℝ) * (υ - 1) ^ 2) := by ring
  exact hclt f b hae hloc k hk w

/-- Pointwise threshold form of the spherical-cap normal approximation on `gaussianSourceMeasure`:
constants `(C, k₀)` depend only on `(δ = d / σ^2, η₁, k₁, C₁)` and `ξ k` need only be measurable
on `(0, ∞)`. -/
theorem spherical_cap_normal_approximation_pointwise
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {η₁ : ℝ} (hη₁ : η₁ ∈ Ioo (0 : ℝ) 1)
    {k₁ : ℕ} (hk₁ : 1 ≤ k₁) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ C > 0, ∃ k₀ ≥ k₁,
      ∀ {σ d : ℝ}, 0 < σ → d ∈ Ioo (0 : ℝ) (σ ^ 2) → d / σ ^ 2 = δ →
        ∀ ξ : ℕ → ℝ → EReal,
          (∀ k ≥ k₁, Measurable ((Ioi (0 : ℝ)).domRestrict (ξ k))) →
          (∀ k ≥ 1, ∀ υ > 0, sphericalCapProb k σ d υ = 0 → ξ k υ ≠ ⊥) →
          (∀ k ≥ k₁, ∀ υ : ℝ, |υ - 1| ≤ η₁ → ∃ y : ℝ, ξ k υ = (y : EReal) ∧ |y| ≤ C₁) →
          ∀ k ≥ k₀, ∀ w : ℝ,
            |(gaussianSourceMeasure k σ).real
                {s | erealCenterScale
                  (erealNegLog (sphericalCapProb k σ d (normalizedSourceEnergy σ s)) +
                    ξ k (normalizedSourceEnergy σ s))
                  ((k : ℝ) * gaussianRateDistortion σ d + (1 / 2 : ℝ) * Real.log (k : ℝ))
                  (√((k : ℝ) / 2)) ≤ (w : EReal)} -
              cdf (gaussianReal 0 1) w| ≤ C / √(k : ℝ) := by
  obtain ⟨C, hC, k₀, hk₀, hchi⟩ :=
    spherical_cap_normal_approximation_chiSquared hδ hη₁ hk₁ hC₁
  refine ⟨C, hC, k₀, hk₀, fun {σ d} hσ hd hdδ ξ hξ hwd hloc k hk w ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₁.trans (hk₀.trans hk)
  have hlaw : HasLaw (normalizedSourceEnergy (k := k) σ) (normalizedChiSquaredMeasure k)
      (gaussianSourceMeasure k σ) :=
    hasLaw_normalizedSourceEnergy hk1 hσ.ne'
  let fk : ℝ → EReal := fun υ ↦ erealNegLog (sphericalCapProb k σ d υ) + ξ k υ
  let bk : ℝ := (k : ℝ) * gaussianRateDistortion σ d + (1 / 2 : ℝ) * Real.log (k : ℝ)
  let sk : ℝ := √((k : ℝ) / 2)
  have hae : AEMeasurable fk (normalizedChiSquaredMeasure k) :=
    aemeasurable_negLog_sphericalCapProb_add hk1 σ d (hξ k (hk₀.trans hk)) (hwd k hk1)
  let S_w : Set ℝ := {υ | erealCenterScale (fk υ) bk sk ≤ (w : EReal)}
  have hSw_null : NullMeasurableSet S_w
      ((gaussianSourceMeasure k σ).map (normalizedSourceEnergy σ)) := by
    rw [hlaw.map_eq]
    exact (aemeasurable_erealCenterScale_comp hae bk sk).nullMeasurableSet_preimage
      measurableSet_Iic
  have hmap_prob :
      (gaussianSourceMeasure k σ).real ((normalizedSourceEnergy σ) ⁻¹' S_w) =
        (normalizedChiSquaredMeasure k).real S_w := by
    rw [measureReal_def, measureReal_def, ← hlaw.map_eq,
      Measure.map_apply₀ hlaw.aemeasurable hSw_null]
  rw [show {s : EuclideanSpace ℝ (Fin k) |
        erealCenterScale
          (erealNegLog (sphericalCapProb k σ d (normalizedSourceEnergy σ s)) +
            ξ k (normalizedSourceEnergy σ s)) bk sk ≤ (w : EReal)} =
      (normalizedSourceEnergy σ) ⁻¹' S_w from rfl, hmap_prob]
  exact hchi hσ hd hdδ ξ hξ hwd hloc k hk w

/-- Every Kolmogorov-distance integrand between a `gaussianSourceMeasure` tail and
`cdf (gaussianReal 0 1)` is bounded above by `1` on `ℝ` (guarding `⨆ w : ℝ` against junk
defaults). -/
theorem bddAbove_spherical_cap_kolmogorov (k : ℕ) (σ : ℝ)
    (W : EuclideanSpace ℝ (Fin k) → EReal) (b s : ℝ) :
    BddAbove (range fun w : ℝ ↦
      |(gaussianSourceMeasure k σ).real {x | erealCenterScale (W x) b s ≤ (w : EReal)} -
        cdf (gaussianReal 0 1) w|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨w, rfl⟩
  have hp0 : 0 ≤ (gaussianSourceMeasure k σ).real
      {x | erealCenterScale (W x) b s ≤ (w : EReal)} := measureReal_nonneg
  have hp1 : (gaussianSourceMeasure k σ).real
      {x | erealCenterScale (W x) b s ≤ (w : EReal)} ≤ 1 := measureReal_le_one
  have hq0 : 0 ≤ cdf (gaussianReal 0 1) w :=
    (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero w).le
  have hq1 : cdf (gaussianReal 0 1) w ≤ 1 :=
    (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero w).le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Spherical-cap specialization of the local-quadratic normal approximation: for every
`δ ∈ (0, 1)`, `η₁ ∈ (0, 1)`, `k₁ ≥ 1`, and `C₁ ≥ 0`, there exist `C > 0` and `k₀ ≥ k₁` depending
only on `(δ = d / σ^2, η₁, k₁, C₁)` such that for all `σ > 0`, `d ∈ (0, σ^2)` with `d / σ^2 = δ`,
and all `(0, ∞)`-measurable extended-real perturbations `ξ` with well-defined sum
`-log ρ_{k, d}(υ) + ξ_k(υ)` on `(0, ∞)` and `|ξ_k(υ)| ≤ C₁` on `|υ - 1| ≤ η₁`, the Kolmogorov
supremum over `w : ℝ` is at most `C / √k` for all `k ≥ k₀`. -/
theorem spherical_cap_normal_approximation
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {η₁ : ℝ} (hη₁ : η₁ ∈ Ioo (0 : ℝ) 1)
    {k₁ : ℕ} (hk₁ : 1 ≤ k₁) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ C > 0, ∃ k₀ ≥ k₁,
      ∀ {σ d : ℝ}, 0 < σ → d ∈ Ioo (0 : ℝ) (σ ^ 2) → d / σ ^ 2 = δ →
        ∀ ξ : ℕ → ℝ → EReal,
          (∀ k ≥ k₁, Measurable ((Ioi (0 : ℝ)).domRestrict (ξ k))) →
          (∀ k ≥ 1, ∀ υ > 0, sphericalCapProb k σ d υ = 0 → ξ k υ ≠ ⊥) →
          (∀ k ≥ k₁, ∀ υ : ℝ, |υ - 1| ≤ η₁ → ∃ y : ℝ, ξ k υ = (y : EReal) ∧ |y| ≤ C₁) →
          ∀ k ≥ k₀,
            (⨆ w : ℝ,
              |(gaussianSourceMeasure k σ).real
                  {s | erealCenterScale
                    (erealNegLog (sphericalCapProb k σ d (normalizedSourceEnergy σ s)) +
                      ξ k (normalizedSourceEnergy σ s))
                    ((k : ℝ) * gaussianRateDistortion σ d + (1 / 2 : ℝ) * Real.log (k : ℝ))
                    (√((k : ℝ) / 2)) ≤ (w : EReal)} -
                cdf (gaussianReal 0 1) w|) ≤ C / √(k : ℝ) := by
  obtain ⟨C, hC, k₀, hk₀, hpt⟩ :=
    spherical_cap_normal_approximation_pointwise hδ hη₁ hk₁ hC₁
  exact ⟨C, hC, k₀, hk₀, fun hσ hd hdδ ξ hξ hwd hloc k hk ↦
    ciSup_le (hpt hσ hd hdδ ξ hξ hwd hloc k hk)⟩

end Papers.arxiv_2609_38725
