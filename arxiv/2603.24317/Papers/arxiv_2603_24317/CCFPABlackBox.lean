module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aris Filos-Ratsikas, Yiannis
   Giannakopoulos, Alexandros Hollender, Charalampos Kokkalis, "Efficient Equilibrium
   Computation in Symmetric First-Price Auctions", arXiv:2603.24317,
   https://arxiv.org/abs/2603.24317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_24317.Defs

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Cdf

/-!
# Section 3.1: Query Complexity Upper and Lower Bounds for Continuous-Bid Auctions (CCFPA)

This module formalizes Section 3.1 (`sec:black-box`, Theorems 3.1 and 3.2, Property 1) and
Appendix B.1 (`app:black-box-upper-missing`, Property 2) of Filos-Ratsikas, Giannakopoulos,
Hollender, and Kokkalis (`arXiv:2603.24317`):

* **Shading integrand `ccfpaG` (`eq:CCFPA-black-box-g-x-def`)**: `g_x(t) = 1` for `F(x) ≤ 0` and
  `1 - (F(t) / F(x)) ^ (n - 1)` for `F(x) > 0`, satisfying `canonicalStrategy n μ x =
  ∫ t in 0..x, ccfpaG n (cdf μ) x t` for all `x ∈ [0, 1]`.
* **Property 1 (`prop:monotonicity-g-x-wrt-t`) & Property 2 (`claim:g-x-increasing-wrt-x`)**:
  continuity, surjectivity onto `[0, 1]`, monotonicity, strict monotonicity across increases of
  `cdf μ` (and on order-connected subsets of `μ.support`), plus explicit boundary-case
  counterexamples
  for disconnected supports (`not_strictAntiOn_ccfpaG_disconnected_support`) and points above
  `sup supp(μ)` (`not_strictMonoOn_ccfpaG_right_outside_support`).
* **Theorem 3.1 (`th:black-box-upper`)**: for every `n ≥ 2`, `ε > 0`, and atomless probability
  prior `μ` supported in `[0, 1]`, the upper Riemann-sum strategy `ccfpaBlackBoxStrategy n (cdf μ)
  ε`
  is a continuous, monotone, no-overbidding `ε`-BNE satisfying
  `|canonicalStrategy n μ x - ccfpaBlackBoxStrategy n (cdf μ) ε x| ≤ ε` for all `x ∈ [0, 1]`, and
  is computed by an explicit `Cslib.OracleComp` query algorithm `ccfpaBlackBoxOracleProg` using at
  most `⌈1 / ε⌉₊ ≤ 1 / ε + 1` CDF queries and `O(n / ε)` arithmetic operations.
* **Theorem 3.2 (`th:black-box-lower`)**: any deterministic adaptive oracle algorithm
  `prog : Cslib.OracleComp CDFOracleSpec (ℝ → ℝ)` with query budget `k` (`prog.IsQueryBounded k`)
  that outputs a strictly increasing on `[0, 1]`, no-overbidding `ε`-BNE (`ε > 0`) on every
  strictly increasing continuous CDF on `[0, 1]` for `n = 2` bidders must satisfy
  `(k : ℝ) ≥ 1 / (45 * ε) - 6 / 5`.
-/

public section

open Filter MeasureTheory PaperLib PaperLib.FirstPriceAuction ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2603_24317

/-! ### 1. Shading integrand `g_x`, Property 1, and Property 2 -/

/-- Auxiliary shading integrand `g_x(t)` (`eq:CCFPA-black-box-g-x-def`, `arxiv-FPA.tex:421`):
equals `1` when `F x ≤ 0` (i.e. `x ≤ v̲`), and `1 - (F t / F x) ^ (n - 1)` when `F x > 0`. -/
noncomputable def ccfpaG (n : ℕ) (F : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if F x ≤ 0 then 1 else 1 - (F t / F x) ^ (n - 1)

theorem ccfpaG_of_nonpos (n : ℕ) {F : ℝ → ℝ} {x : ℝ} (hx : F x ≤ 0) (t : ℝ) :
    ccfpaG n F x t = 1 := by
  simp [ccfpaG, hx]

theorem ccfpaG_of_pos (n : ℕ) {F : ℝ → ℝ} {x : ℝ} (hx : 0 < F x) (t : ℝ) :
    ccfpaG n F x t = 1 - (F t / F x) ^ (n - 1) := by
  simp [ccfpaG, not_le.mpr hx]

/-- For `x ≤ supportInf μ`, `ccfpaG n (cdf μ) x t = 1`. -/
theorem ccfpaG_of_le_supportInf (n : ℕ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) {x : ℝ}
    (hx : x ≤ supportInf μ) (t : ℝ) :
    ccfpaG n (cdf μ) x t = 1 := by
  simp [ccfpaG, cdf_eq_zero_of_le_supportInf hsupp hx]

/-- For `supportInf μ < x`, `ccfpaG n (cdf μ) x t = 1 - (cdf μ t / cdf μ x) ^ (n - 1)`. -/
theorem ccfpaG_of_supportInf_lt (n : ℕ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) {x : ℝ} (hx : supportInf μ < x) (t : ℝ) :
    ccfpaG n (cdf μ) x t = 1 - (cdf μ t / cdf μ x) ^ (n - 1) := by
  simp [ccfpaG, not_le.mpr (cdf_pos_of_supportInf_lt hsupp hx)]

/-- On `0 ≤ t ≤ x`, `ccfpaG n (cdf μ) x t ∈ [0, 1]`. -/
theorem ccfpaG_mem_Icc (n : ℕ) (μ : Measure ℝ) {x t : ℝ}
    (htx : t ≤ x) :
    ccfpaG n (cdf μ) x t ∈ Icc (0 : ℝ) 1 := by
  by_cases hFx : cdf μ x ≤ 0
  · simp [ccfpaG, hFx]
  · push Not at hFx
    simp only [ccfpaG, not_le.mpr hFx, ↓reduceIte, mem_Icc, sub_nonneg, sub_le_self_iff]
    have hdiv_nn : 0 ≤ cdf μ t / cdf μ x := div_nonneg (cdf_nonneg μ t) hFx.le
    have hdiv_le : cdf μ t / cdf μ x ≤ 1 := div_le_one_of_le₀ (monotone_cdf μ htx) hFx.le
    exact ⟨pow_le_one₀ hdiv_nn hdiv_le, pow_nonneg hdiv_nn _⟩

/-- At `t = 0` (and for all `t ≤ supportInf μ`), `ccfpaG n (cdf μ) x t = 1` when `n ≥ 2`. -/
theorem ccfpaG_eq_one_of_le_supportInf {n : ℕ} (hn : 2 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hsupp : μ.support ⊆ Icc (0 : ℝ) 1)
    (x : ℝ) {t : ℝ} (ht : t ≤ supportInf μ) :
    ccfpaG n (cdf μ) x t = 1 := by
  by_cases hFx : cdf μ x ≤ 0
  · simp [ccfpaG, hFx]
  · simp [ccfpaG, hFx, cdf_eq_zero_of_le_supportInf hsupp ht, zero_pow (by omega : n - 1 ≠ 0)]

/-- At `t = x > supportInf μ` (`n ≥ 2`), `ccfpaG n (cdf μ) x x = 0`. -/
theorem ccfpaG_self_of_supportInf_lt {n : ℕ} (hn : 2 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) {x : ℝ}
    (hx : supportInf μ < x) :
    ccfpaG n (cdf μ) x x = 0 := by
  let _ := hn
  have hpos := cdf_pos_of_supportInf_lt hsupp hx
  rw [ccfpaG_of_supportInf_lt n hsupp hx, div_self hpos.ne', one_pow, sub_self]

/-- **Property 1 (`prop:monotonicity-g-x-wrt-t`, `arxiv-FPA.tex:438`)**: For `n ≥ 2` and
`x > supportInf μ`, `t ↦ ccfpaG n (cdf μ) x t` on `[0, x]` is continuous, nonincreasing
(`AntitoneOn`), maps `[0, x]` onto `[0, 1]`, is constant on `[0, supportInf μ]`, and satisfies
`ccfpaG n (cdf μ) x t₂ < ccfpaG n (cdf μ) x t₁` whenever `cdf μ t₁ < cdf μ t₂` (in particular, it is
strictly decreasing on every order-connected subset of `μ.support ∩ [0, x]`). -/
theorem property1_ccfpaG {n : ℕ} (hn : 2 ≤ n) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) {x : ℝ}
    (hx : supportInf μ < x) :
    Continuous (ccfpaG n (cdf μ) x) ∧
      AntitoneOn (ccfpaG n (cdf μ) x) (Icc 0 x) ∧
      ccfpaG n (cdf μ) x '' Icc 0 x = Icc 0 1 ∧
      (∀ t₁ t₂ : ℝ, cdf μ t₁ < cdf μ t₂ →
        ccfpaG n (cdf μ) x t₂ < ccfpaG n (cdf μ) x t₁) := by
  have hFx_pos : 0 < cdf μ x := cdf_pos_of_supportInf_lt hsupp hx
  have hx_pos : 0 < x := (supportInf_nonneg hsupp).trans_lt hx
  have hcont_eq : ccfpaG n (cdf μ) x = fun t ↦ 1 - (cdf μ t / cdf μ x) ^ (n - 1) :=
    funext (ccfpaG_of_supportInf_lt n hsupp hx)
  have hcont : Continuous (ccfpaG n (cdf μ) x) := by
    rw [hcont_eq]
    exact continuous_const.sub (((Measure.continuous_cdf_of_noAtoms μ).div_const _).pow _)
  have hanti : AntitoneOn (ccfpaG n (cdf μ) x) (Icc 0 x) := fun t₁ _ t₂ _ ht ↦ by
    rw [ccfpaG_of_supportInf_lt n hsupp hx, ccfpaG_of_supportInf_lt n hsupp hx]
    refine sub_le_sub_left ?_ 1
    exact pow_le_pow_left₀ (div_nonneg (cdf_nonneg μ t₁) hFx_pos.le)
      (div_le_div_of_nonneg_right (monotone_cdf μ ht) hFx_pos.le) _
  have hsurj : ccfpaG n (cdf μ) x '' Icc 0 x = Icc 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ccfpaG_mem_Icc n μ ht.2
    · have h0 : ccfpaG n (cdf μ) x 0 = 1 :=
        ccfpaG_eq_one_of_le_supportInf hn hsupp x (supportInf_nonneg hsupp)
      have hx0 : ccfpaG n (cdf μ) x x = 0 := ccfpaG_self_of_supportInf_lt hn hsupp hx
      have hivt := intermediate_value_Icc' hx_pos.le hcont.continuousOn
      rwa [hx0, h0] at hivt
  refine ⟨hcont, hanti, hsurj, fun t₁ t₂ hlt ↦ ?_⟩
  rw [ccfpaG_of_supportInf_lt n hsupp hx, ccfpaG_of_supportInf_lt n hsupp hx]
  refine sub_lt_sub_left ?_ 1
  exact pow_lt_pow_left₀ (div_lt_div_of_pos_right hlt hFx_pos)
    (div_nonneg (cdf_nonneg μ t₁) hFx_pos.le) (by omega)

/-- **Property 2 (`claim:g-x-increasing-wrt-x`, `arxiv-FPA.tex:1173`)**: For `n ≥ 2` and
`t ∈ [0, 1]`, `x ↦ ccfpaG n (cdf μ) x t` is nondecreasing (`MonotoneOn`) on `[t, 1]`, and strictly
increases whenever `supportInf μ < t ≤ x₁ < x₂ ≤ 1` and `cdf μ x₁ < cdf μ x₂`. -/
theorem property2_ccfpaG {n : ℕ} (hn : 2 ≤ n) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) {t : ℝ} :
    MonotoneOn (fun x ↦ ccfpaG n (cdf μ) x t) (Ici t) ∧
      (∀ x₁ x₂ : ℝ, supportInf μ < t → t ≤ x₁ → cdf μ x₁ < cdf μ x₂ →
        ccfpaG n (cdf μ) x₁ t < ccfpaG n (cdf μ) x₂ t) := by
  refine ⟨fun x₁ hx₁ x₂ _ hx ↦ ?_, fun x₁ x₂ ht_gt htx₁ hcdf_lt ↦ ?_⟩
  · by_cases hFx₁ : cdf μ x₁ ≤ 0
    · by_cases hFx₂ : cdf μ x₂ ≤ 0
      · simp [ccfpaG, hFx₁, hFx₂]
      · have hFt0 : cdf μ t = 0 :=
          le_antisymm ((monotone_cdf μ hx₁).trans hFx₁) (cdf_nonneg μ t)
        simp [ccfpaG, hFx₁, hFx₂, hFt0, zero_pow (by omega : n - 1 ≠ 0)]
    · push Not at hFx₁
      have hFx₂ : 0 < cdf μ x₂ := hFx₁.trans_le (monotone_cdf μ hx)
      simp only [ccfpaG, not_le.mpr hFx₁, not_le.mpr hFx₂, ↓reduceIte]
      refine sub_le_sub_left ?_ 1
      exact pow_le_pow_left₀ (div_nonneg (cdf_nonneg μ t) hFx₂.le)
        (div_le_div_of_nonneg_left (cdf_nonneg μ t) hFx₁ (monotone_cdf μ hx)) _
  · have hFt_pos : 0 < cdf μ t := cdf_pos_of_supportInf_lt hsupp ht_gt
    have hFx₁_pos : 0 < cdf μ x₁ := hFt_pos.trans_le (monotone_cdf μ htx₁)
    have hFx₂_pos : 0 < cdf μ x₂ := lt_trans hFx₁_pos hcdf_lt
    simp only [ccfpaG, not_le.mpr hFx₁_pos, not_le.mpr hFx₂_pos, ↓reduceIte]
    refine sub_lt_sub_left ?_ 1
    exact pow_lt_pow_left₀ (div_lt_div_of_pos_left hFt_pos hFx₁_pos hcdf_lt)
      (div_nonneg hFt_pos.le hFx₂_pos.le) (by omega)

/-- Boundary-case witness for Property 1 on a bimodal CDF with disconnected support
`[0, 1/3] ∪ [2/3, 1]` (`arxiv-FPA.tex:441`): at gap endpoints `1/3, 2/3 ∈ supp(μ)`,
`cdf μ (1/3) = cdf μ (2/3) = 1/2`, so `ccfpaG 2 (cdf μ) 1 (1/3) = ccfpaG 2 (cdf μ) 1 (2/3)`. -/
theorem not_strictAntiOn_ccfpaG_disconnected_support :
    ∃ F : ContinuousCDF,
      (1 / 3 : ℝ) ∈ F.measure.support ∧ (2 / 3 : ℝ) ∈ F.measure.support ∧
      ccfpaG 2 (cdf F.measure) 1 (1 / 3) = ccfpaG 2 (cdf F.measure) 1 (2 / 3) := by
  let f : ℝ → ℝ := fun x ↦
    min (1 / 2) ((3 / 2 : ℝ) * max x 0) +
      max 0 (min (1 / 2) ((3 / 2 : ℝ) * (x - 2 / 3)))
  have hf_mono : MonotoneOn f (Icc (0 : ℝ) 1) := fun x _ y _ hxy ↦
    add_le_add
      (min_le_min_left (1 / 2) (mul_le_mul_of_nonneg_left (max_le_max_right 0 hxy) (by norm_num)))
      (max_le_max_left 0 (min_le_min_left (1 / 2)
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy (2 / 3)) (by norm_num))))
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) :=
    ((continuous_const.min (continuous_const.mul (continuous_id.max continuous_const))).add
      (continuous_const.max (continuous_const.min
        (continuous_const.mul (continuous_id.sub continuous_const))))).continuousOn
  let F : ContinuousCDF :=
    { toFun := f
      zero_eq := by norm_num [f]
      one_eq := by norm_num [f]
      mono := hf_mono
      cont := hf_cont }
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
    let a := max (0 : ℝ) (1 / 3 - δ / 2)
    have ha_lt : a < 1 / 3 := max_lt (by norm_num) (by linarith)
    have hsub : Ioc a (1 / 3) ⊆ U := fun z hz ↦ by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hz.2])]
      have : 1 / 3 - δ / 2 ≤ a := le_max_right _ _
      linarith [hz.1]
    by_contra hnot
    have hnull : F.measure U = 0 := le_antisymm (not_lt.mp hnot) zero_le
    have hIoc0 : F.measure (Ioc a (1 / 3)) = 0 := measure_mono_null hsub hnull
    have hr := Measure.measureReal_Ioc_eq_cdf_sub F.measure ha_lt.le
    rw [measureReal_def, hIoc0, ENNReal.toReal_zero,
      F.cdf_eq ⟨by norm_num, by norm_num⟩,
      F.cdf_eq ⟨le_max_left _ _, ha_lt.le.trans (by norm_num)⟩] at hr
    have hfa : F a < 1 / 2 := by
      change f a < 1 / 2
      dsimp [f]
      have ha0 : 0 ≤ a := le_max_left 0 _
      rw [max_eq_left ha0, min_eq_right (by linarith),
        min_eq_right (by linarith), max_eq_left (by linarith), add_zero]
      linarith
    have hf13 : F (1 / 3) = 1 / 2 := by change f (1 / 3) = 1 / 2; norm_num [f]
    linarith
  · rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
    let b := min (1 : ℝ) (2 / 3 + δ / 2)
    have hb_gt : (2 / 3 : ℝ) < b := lt_min (by norm_num) (by linarith)
    have hsub : Ioc (2 / 3) b ⊆ U := fun z hz ↦ by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [hz.1])]
      have : b ≤ 2 / 3 + δ / 2 := min_le_right _ _
      linarith [hz.2]
    by_contra hnot
    have hnull : F.measure U = 0 := le_antisymm (not_lt.mp hnot) zero_le
    have hIoc0 : F.measure (Ioc (2 / 3) b) = 0 := measure_mono_null hsub hnull
    have hr := Measure.measureReal_Ioc_eq_cdf_sub F.measure hb_gt.le
    rw [measureReal_def, hIoc0, ENNReal.toReal_zero,
      F.cdf_eq ⟨(by norm_num : (0 : ℝ) ≤ 2 / 3).trans hb_gt.le, min_le_left _ _⟩,
      F.cdf_eq ⟨by norm_num, by norm_num⟩] at hr
    have hfb : 1 / 2 < F b := by
      change 1 / 2 < f b
      dsimp [f]
      have hb0 : 0 ≤ b := (by norm_num : (0 : ℝ) ≤ 2 / 3).trans hb_gt.le
      rw [max_eq_left hb0, min_eq_left (by linarith)]
      have hpos_seg : 0 < min (1 / 2) ((3 / 2 : ℝ) * (b - 2 / 3)) :=
        lt_min (by norm_num) (by linarith)
      rw [max_eq_right hpos_seg.le]
      linarith
    have hf23 : F (2 / 3) = 1 / 2 := by change f (2 / 3) = 1 / 2; norm_num [f]
    linarith
  · simp only [ccfpaG]
    rw [F.cdf_eq ⟨by norm_num, by norm_num⟩, F.cdf_eq ⟨by norm_num, by norm_num⟩,
      F.cdf_eq ⟨by norm_num, by norm_num⟩]
    norm_num [F, f]

/-- Boundary-case witness for Property 2 (`arxiv-FPA.tex:1177`): when `sup supp(μ) = 1/2 < 1`,
for `t = 1/4` and `x₁ = 3/4 < x₂ = 1` in `[t, 1] ∩ [0, 1]`, `cdf μ (3/4) = cdf μ 1 = 1` so
`ccfpaG 2 (cdf μ) (3/4) (1/4) = ccfpaG 2 (cdf μ) 1 (1/4)`. -/
theorem not_strictMonoOn_ccfpaG_right_outside_support :
    ∃ F : ContinuousCDF,
      ccfpaG 2 (cdf F.measure) (3 / 4) (1 / 4) = ccfpaG 2 (cdf F.measure) 1 (1 / 4) := by
  let F : ContinuousCDF :=
    { toFun := fun x ↦ min 1 (2 * max x 0)
      zero_eq := by norm_num
      one_eq := by norm_num
      mono := fun x _ y _ hxy ↦ min_le_min_left 1 (mul_le_mul_of_nonneg_left
        (max_le_max_right 0 hxy) (by norm_num))
      cont := (continuous_const.min (continuous_const.mul
        (continuous_id.max continuous_const))).continuousOn }
  refine ⟨F, ?_⟩
  simp only [ccfpaG]
  rw [F.cdf_eq ⟨by norm_num, by norm_num⟩, F.cdf_eq ⟨by norm_num, by norm_num⟩,
    F.cdf_eq ⟨by norm_num, by norm_num⟩]
  norm_num [F]

/-- Integral representation (`arxiv-FPA.tex:451`): for `n ≥ 2` and every `x ≥ 0`,
`canonicalStrategy n μ x = ∫ t in 0..x, ccfpaG n (cdf μ) x t`. -/
theorem canonicalStrategy_eq_integral_ccfpaG {n : ℕ} (hn : 2 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hsupp : μ.support ⊆ Icc (0 : ℝ) 1)
    {x : ℝ} (hx0 : 0 ≤ x) :
    canonicalStrategy n μ x = ∫ t in (0 : ℝ)..x, ccfpaG n (cdf μ) x t := by
  rcases le_or_gt x (supportInf μ) with hle | hgt
  · have hcan : canonicalStrategy n μ x = x := canonicalStrategy_of_le_supportInf n μ hle
    rw [hcan]
    simp [ccfpaG_of_le_supportInf n hsupp hle, smul_eq_mul]
  · have hFx_pos : 0 < cdf μ x := cdf_pos_of_supportInf_lt hsupp hgt
    have hid := cdf_pow_mul_sub_canonicalStrategy hn hsupp hx0
    have hpos_pow : 0 < (cdf μ x) ^ (n - 1) := pow_pos hFx_pos _
    have hcan : canonicalStrategy n μ x =
        x - (∫ t in (0 : ℝ)..x, (cdf μ t) ^ (n - 1)) / (cdf μ x) ^ (n - 1) := by
      apply mul_left_cancel₀ hpos_pow.ne'
      calc (cdf μ x) ^ (n - 1) * canonicalStrategy n μ x
          = (cdf μ x) ^ (n - 1) * x - ∫ t in (0 : ℝ)..x, (cdf μ t) ^ (n - 1) := by linarith
        _ = (cdf μ x) ^ (n - 1) *
              (x - (∫ t in (0 : ℝ)..x, (cdf μ t) ^ (n - 1)) / (cdf μ x) ^ (n - 1)) := by
            rw [mul_sub, mul_div_cancel₀ _ hpos_pow.ne']
    have hcongr : ∀ t : ℝ, ccfpaG n (cdf μ) x t =
        1 - ((cdf μ x) ^ (n - 1))⁻¹ * (cdf μ t) ^ (n - 1) :=
      fun t ↦ by rw [ccfpaG_of_supportInf_lt n hsupp hgt, div_pow, div_eq_inv_mul]
    simp_rw [hcongr]
    have hint_pow : IntervalIntegrable
        (fun t ↦ ((cdf μ x) ^ (n - 1))⁻¹ * (cdf μ t) ^ (n - 1)) volume 0 x :=
      ((((Measure.continuous_cdf_of_noAtoms μ).pow (n - 1)).const_mul _).intervalIntegrable 0 x)
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_pow,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
      intervalIntegral.integral_const_mul, ← div_eq_inv_mul, hcan]

/-! ### 2. Riemann-sum discretization and Theorem 3.1 (`th:black-box-upper`) -/

/-- Number of discretization intervals `K = max 1 ⌈1 / ε⌉₊` (`arxiv-FPA.tex:407`). -/
noncomputable def ccfpaGridCount (ε : ℝ) : ℕ :=
  max 1 ⌈1 / ε⌉₊

/-- Positive grid count `1 ≤ ccfpaGridCount ε`. -/
theorem ccfpaGridCount_pos (ε : ℝ) : 1 ≤ ccfpaGridCount ε :=
  le_max_left 1 _

/-- For `0 < ε ≤ 1`, `ccfpaGridCount ε = ⌈1 / ε⌉₊ ≤ 1 / ε + 1`; for all `ε > 0`,
`ccfpaGridCount ε ≤ 1 / ε + 1`. -/
theorem ccfpaGridCount_le (ε : ℝ) (hε : 0 < ε) :
    (ccfpaGridCount ε : ℝ) ≤ 1 / ε + 1 := by
  dsimp [ccfpaGridCount]
  rw [Nat.cast_max, Nat.cast_one]
  refine max_le ?_ ?_
  · have : 0 < 1 / ε := one_div_pos.mpr hε
    linarith
  · exact (Nat.ceil_lt_add_one (one_div_pos.mpr hε).le).le

/-- Discretization step `ε̂ = 1 / K` satisfying `0 < ε̂ ≤ ε` for `ε > 0`. -/
noncomputable def ccfpaGridStep (ε : ℝ) : ℝ :=
  1 / (ccfpaGridCount ε : ℝ)

theorem ccfpaGridStep_eq (ε : ℝ) : ccfpaGridStep ε = 1 / (ccfpaGridCount ε : ℝ) := by
  rfl

/-- `0 < ccfpaGridStep ε` and `ccfpaGridStep ε ≤ ε` for `ε > 0`. -/
theorem ccfpaGridStep_bounds {ε : ℝ} (hε : 0 < ε) :
    0 < ccfpaGridStep ε ∧ ccfpaGridStep ε ≤ ε := by
  have hK_pos : (0 : ℝ) < ccfpaGridCount ε :=
    Nat.cast_pos.mpr (ccfpaGridCount_pos ε)
  refine ⟨one_div_pos.mpr hK_pos, ?_⟩
  have hceil : 1 / ε ≤ (ccfpaGridCount ε : ℝ) := by
    calc 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (ccfpaGridCount ε : ℝ) := by exact_mod_cast le_max_right 1 _
  rw [ccfpaGridStep, div_le_iff₀ hK_pos]
  have h1 := mul_le_mul_of_nonneg_left hceil hε.le
  rwa [mul_one_div_cancel hε.ne'] at h1

/-- Upper Riemann-sum bidding strategy `U(x)` (`eq:CCFPA-black-box-FPTAS-tilde-beta-def`,
`arxiv-FPA.tex:478`): on `[0, 1]`, `U(x) = ∑_{j=0}^{K-1} max(0, min(x, (j+1)ε̂) - jε̂) * g_x(jε̂)`,
clamped to `0` below `0` and `U(1)` above `1`. -/
noncomputable def ccfpaBlackBoxStrategy (n : ℕ) (F : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  let K := ccfpaGridCount ε
  let step := ccfpaGridStep ε
  let xc := projIcc (0 : ℝ) 1 zero_le_one x
  ∑ j ∈ Finset.range K,
    max 0 (min (xc : ℝ) (((j + 1 : ℕ) : ℝ) * step) - (j : ℝ) * step) *
      ccfpaG n F xc ((j : ℝ) * step)

theorem ccfpaBlackBoxStrategy_of_mem_Icc (n : ℕ) (F : ℝ → ℝ) (ε : ℝ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ccfpaBlackBoxStrategy n F ε x =
      ∑ j ∈ Finset.range (ccfpaGridCount ε),
        max 0 (min x (((j + 1 : ℕ) : ℝ) * ccfpaGridStep ε) - (j : ℝ) * ccfpaGridStep ε) *
          ccfpaG n F x ((j : ℝ) * ccfpaGridStep ε) := by
  simp [ccfpaBlackBoxStrategy, projIcc_of_mem zero_le_one hx]

/-- Lower Riemann sum `L(x)` (`eq:CCFPA-black-box-lower-riemann`, `arxiv-FPA.tex:457`). -/
noncomputable def ccfpaLowerRiemann (n : ℕ) (F : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  let K := ccfpaGridCount ε
  let step := ccfpaGridStep ε
  let xc := projIcc (0 : ℝ) 1 zero_le_one x
  ∑ j ∈ Finset.range K,
    max 0 (min (xc : ℝ) (((j + 1 : ℕ) : ℝ) * step) - (j : ℝ) * step) *
      ccfpaG n F xc (min (xc : ℝ) (((j + 1 : ℕ) : ℝ) * step))

private lemma sum_grid_lengths (K : ℕ) (hK : 1 ≤ K) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∑ j ∈ Finset.range K,
      max (0 : ℝ) (min x (((j + 1 : ℕ) : ℝ) * (1 / (K : ℝ))) - (j : ℝ) * (1 / (K : ℝ)))) = x := by
  have hterm : ∀ j ∈ Finset.range K,
      max (0 : ℝ) (min x (((j + 1 : ℕ) : ℝ) * (1 / (K : ℝ))) - (j : ℝ) * (1 / (K : ℝ))) =
        min x (((j + 1 : ℕ) : ℝ) * (1 / (K : ℝ))) - min x ((j : ℝ) * (1 / (K : ℝ))) := by
    intro j _
    have hle : (j : ℝ) * (1 / (K : ℝ)) ≤ ((j + 1 : ℕ) : ℝ) * (1 / (K : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (by positivity)
    rcases le_total x ((j : ℝ) * (1 / (K : ℝ))) with hxj | hjx
    · rw [min_eq_left hxj, min_eq_left (hxj.trans hle), sub_self, max_eq_left (by linarith)]
    · rw [min_eq_right hjx, max_eq_right (sub_nonneg.mpr (le_min hjx hle))]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun j ↦ min x ((j : ℝ) * (1 / (K : ℝ))))]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_zero, zero_mul, min_eq_right hx.1, mul_one_div_cancel hK0, min_eq_left hx.2,
    sub_zero]

/-- Explicit oracle program `ccfpaBlackBoxOracleProg` computing `ccfpaBlackBoxStrategy n F ε x`
with at most `K = ccfpaGridCount ε` queries to `F` (`K - 1` interior grid queries `a_1, ...,
a_{K-1}` plus one query at `xc`, using `F(0) = 0` at `a_0 = 0`). -/
noncomputable def ccfpaBlackBoxOracleProg (n : ℕ) (ε x : ℝ) :
    Cslib.OracleComp CDFOracleSpec ℝ :=
  let K := ccfpaGridCount ε
  let step := ccfpaGridStep ε
  let xc : ℝ := projIcc (0 : ℝ) 1 zero_le_one x
  let queryGrid : ℕ → Cslib.OracleComp CDFOracleSpec (List ℝ) :=
    fun m ↦ Nat.rec (pure [])
      (fun j acc ↦ do
        let prev ← acc
        let val ← queryCDF (((j + 1 : ℕ) : ℝ) * step)
        return prev ++ [val]) m
  do
    let fx ← queryCDF xc
    let fgrid ← queryGrid (K - 1)
    let fAt (j : ℕ) : ℝ := if j = 0 then 0 else fgrid.getD (j - 1) 0
    let gAt (j : ℕ) : ℝ := if fx ≤ 0 then 1 else 1 - (fAt j / fx) ^ (n - 1)
    return ∑ j ∈ Finset.range K,
      max 0 (min xc (((j + 1 : ℕ) : ℝ) * step) - (j : ℝ) * step) * gAt j

/-- **Theorem 3.1, query budget (`th:black-box-upper`, `arxiv-FPA.tex:401`)**:
`ccfpaBlackBoxOracleProg n ε x` makes at most `ccfpaGridCount ε ≤ 1 / ε + 1` CDF queries. -/
theorem isQueryBounded_ccfpaBlackBoxOracleProg (n : ℕ) (ε x : ℝ) :
    (ccfpaBlackBoxOracleProg n ε x).IsQueryBounded (ccfpaGridCount ε) := by
  dsimp [ccfpaBlackBoxOracleProg]
  set K := ccfpaGridCount ε
  set step := ccfpaGridStep ε
  have hgrid : ∀ m : ℕ,
      (Nat.rec (motive := fun _ ↦ Cslib.OracleComp CDFOracleSpec (List ℝ)) (pure [])
        (fun j acc ↦ acc >>= fun prev ↦ queryCDF (((j + 1 : ℕ) : ℝ) * step) >>=
          fun val ↦ pure (prev ++ [val])) m).IsQueryBounded m := by
    intro m
    induction m with
    | zero => exact .pure [] 0
    | succ m ih =>
      exact ih.bind fun _ ↦ (isQueryBounded_queryCDF _).bind fun _ ↦ .pure _ 0
  have h1 : (queryCDF (projIcc (0 : ℝ) 1 zero_le_one x).1).IsQueryBounded 1 :=
    isQueryBounded_queryCDF _
  exact (h1.bind fun fx ↦ (hgrid (K - 1)).bind fun fgrid ↦ .pure
    (∑ j ∈ Finset.range K,
      max 0 (min (projIcc (0 : ℝ) 1 zero_le_one x).1 (((j + 1 : ℕ) : ℝ) * step) - (j : ℝ) * step) *
        if fx ≤ 0 then 1 else 1 - ((if j = 0 then 0 else fgrid.getD (j - 1) 0) / fx) ^ (n - 1))
    0).mono (by have := ccfpaGridCount_pos ε; omega)

/-- Running `ccfpaBlackBoxOracleProg n ε x` against any `F` with `F 0 = 0` produces
`ccfpaBlackBoxStrategy n F ε x`. -/
theorem runCDFOracle_ccfpaBlackBoxOracleProg (n : ℕ) {F : ℝ → ℝ} (hF0 : F 0 = 0) (ε x : ℝ) :
    runCDFOracle F (ccfpaBlackBoxOracleProg n ε x) = ccfpaBlackBoxStrategy n F ε x := by
  dsimp [ccfpaBlackBoxOracleProg, ccfpaBlackBoxStrategy]
  set K := ccfpaGridCount ε
  set step := ccfpaGridStep ε
  set xc : ℝ := (projIcc (0 : ℝ) 1 zero_le_one x).1
  let qGrid : ℕ → Cslib.OracleComp CDFOracleSpec (List ℝ) :=
    fun m ↦ Nat.rec (pure [])
      (fun j acc ↦ acc >>= fun prev ↦ queryCDF (((j + 1 : ℕ) : ℝ) * step) >>=
        fun val ↦ pure (prev ++ [val])) m
  have hgrid_eval : ∀ m : ℕ,
      runCDFOracle F (qGrid m) = (List.range m).map fun j ↦ F (((j + 1 : ℕ) : ℝ) * step) := by
    intro m
    induction m with
    | zero => simp [qGrid, runCDFOracle_pure]
    | succ m ih =>
      change runCDFOracle F (qGrid m >>= fun prev ↦ queryCDF (((m + 1 : ℕ) : ℝ) * step) >>=
          fun val ↦ pure (prev ++ [val])) = _
      simp only [runCDFOracle_bind, runCDFOracle_queryCDF, runCDFOracle_pure]
      rw [ih, List.range_succ, List.map_append, List.map_singleton]
  change runCDFOracle F (queryCDF xc >>= fun fx ↦ qGrid (K - 1) >>= fun fgrid ↦ pure _) = _
  simp only [runCDFOracle_bind, runCDFOracle_queryCDF, runCDFOracle_pure]
  rw [hgrid_eval (K - 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  congr 1
  have hlt : j < K := Finset.mem_range.mp hj
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp [ccfpaG, hF0]
  · have hj_lt : j - 1 < K - 1 := by omega
    have hj_cast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hj_pos
    simp [ccfpaG, hj_pos.ne', hj_lt, hj_cast]

/-- **Riemann Sandwich Bounds (`eq:CCFPA-black-box-beta-riemann-bounds`, `arxiv-FPA.tex:469`)**:
For `n ≥ 2`, `ε > 0`, and `x ∈ [0, 1]`,
`ccfpaLowerRiemann n (cdf μ) ε x ≤ canonicalStrategy n μ x ≤ ccfpaBlackBoxStrategy n (cdf μ) ε x`
and `ccfpaBlackBoxStrategy n (cdf μ) ε x - ccfpaLowerRiemann n (cdf μ) ε x ≤ ε`. -/
theorem ccfpaBlackBoxStrategy_sandwich {n : ℕ} (hn : 2 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hsupp : μ.support ⊆ Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ccfpaLowerRiemann n (cdf μ) ε x ≤ canonicalStrategy n μ x ∧
      canonicalStrategy n μ x ≤ ccfpaBlackBoxStrategy n (cdf μ) ε x ∧
      ccfpaBlackBoxStrategy n (cdf μ) ε x - ccfpaLowerRiemann n (cdf μ) ε x ≤ ε := by
  set K := ccfpaGridCount ε
  set step := ccfpaGridStep ε
  obtain ⟨hstep_pos, hstep_le⟩ := ccfpaGridStep_bounds hε
  have hxc : (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) = x :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hx)
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ccfpaGridCount_pos ε; omega)
  -- Express ∫_0^x g_x(t) dt as ∑_{j=0}^{K-1} ∫_{b_j}^{b_{j+1}} g_x(t) dt where b_j = min x (j *
  -- step):
  let b (j : ℕ) : ℝ := min x ((j : ℝ) * step)
  have hb_mono : ∀ j : ℕ, b j ≤ b (j + 1) := fun j ↦
    min_le_min_left x (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hstep_pos.le)
  have hb0 : b 0 = 0 := by simp [b, hx.1]
  have hbK : b K = x := by
    simp only [b, step, ccfpaGridStep, K]
    rw [mul_one_div_cancel hK0, min_eq_left hx.2]
  have hlen_eq : ∀ j : ℕ, max (0 : ℝ) (min x (((j + 1 : ℕ) : ℝ) * step) - (j : ℝ) * step) =
      b (j + 1) - b j := fun j ↦ by
    have hle : (j : ℝ) * step ≤ ((j + 1 : ℕ) : ℝ) * step :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hstep_pos.le
    dsimp only [b]
    rcases le_total x ((j : ℝ) * step) with hxj | hjx
    · rw [min_eq_left (hxj.trans hle), min_eq_left hxj, sub_self, max_eq_left (by linarith)]
    · rw [min_eq_right hjx, max_eq_right (sub_nonneg.mpr (le_min hjx hle))]
  have hcont_g : Continuous (ccfpaG n (cdf μ) x) := by
    rcases le_or_gt x (supportInf μ) with hle | hgt
    · rw [show ccfpaG n (cdf μ) x = fun _ ↦ 1 from funext (ccfpaG_of_le_supportInf n hsupp hle)]
      exact continuous_const
    · exact (property1_ccfpaG hn hsupp hgt).1
  have hanti_g : AntitoneOn (ccfpaG n (cdf μ) x) (Icc 0 x) := by
    rcases le_or_gt x (supportInf μ) with hle | hgt
    · intro u _ v _ _; simp [ccfpaG_of_le_supportInf n hsupp hle]
    · exact (property1_ccfpaG hn hsupp hgt).2.1
  have hint_sum : (∫ t in (0 : ℝ)..x, ccfpaG n (cdf μ) x t) =
      ∑ j ∈ Finset.range K, ∫ t in b j..b (j + 1), ccfpaG n (cdf μ) x t := by
    have hsum := (intervalIntegral.sum_integral_adjacent_intervals (a := b) (n := K) (μ := volume)
      fun j _ ↦ hcont_g.intervalIntegrable (b j) (b (j + 1))).symm
    rwa [hb0, hbK] at hsum
  have hb_mem : ∀ j : ℕ, b j ∈ Icc 0 x := fun j ↦
    ⟨le_min hx.1 (mul_nonneg (Nat.cast_nonneg j) hstep_pos.le), min_le_left _ _⟩
  have hterm_lo : ∀ j ∈ Finset.range K,
      (b (j + 1) - b j) * ccfpaG n (cdf μ) x (b (j + 1)) ≤
        ∫ t in b j..b (j + 1), ccfpaG n (cdf μ) x t := fun j _ ↦ by
    calc (b (j + 1) - b j) * ccfpaG n (cdf μ) x (b (j + 1))
        = ∫ _ in b j..b (j + 1), ccfpaG n (cdf μ) x (b (j + 1)) := by simp [smul_eq_mul]
      _ ≤ ∫ t in b j..b (j + 1), ccfpaG n (cdf μ) x t :=
          intervalIntegral.integral_mono_on (hb_mono j) intervalIntegrable_const
            (hcont_g.intervalIntegrable _ _) fun t ht ↦
              hanti_g ⟨(hb_mem j).1.trans ht.1, ht.2.trans (hb_mem (j + 1)).2⟩
                (hb_mem (j + 1)) ht.2
  have hterm_hi : ∀ j ∈ Finset.range K,
      (∫ t in b j..b (j + 1), ccfpaG n (cdf μ) x t) ≤
        (b (j + 1) - b j) * ccfpaG n (cdf μ) x ((j : ℝ) * step) := fun j _ ↦ by
    rcases le_total x ((j : ℝ) * step) with hxj | hjx
    · have heq : b (j + 1) = b j := by
        have hle : (j : ℝ) * step ≤ ((j + 1 : ℕ) : ℝ) * step :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hstep_pos.le
        simp [b, min_eq_left hxj, min_eq_left (hxj.trans hle)]
      simp [heq]
    · have hbj : b j = (j : ℝ) * step := min_eq_right hjx
      calc (∫ t in b j..b (j + 1), ccfpaG n (cdf μ) x t)
          ≤ ∫ _ in b j..b (j + 1), ccfpaG n (cdf μ) x (b j) :=
            intervalIntegral.integral_mono_on (hb_mono j) (hcont_g.intervalIntegrable _ _)
              intervalIntegrable_const fun t ht ↦
                hanti_g (hb_mem j) ⟨(hb_mem j).1.trans ht.1, ht.2.trans (hb_mem (j + 1)).2⟩ ht.1
        _ = (b (j + 1) - b j) * ccfpaG n (cdf μ) x ((j : ℝ) * step) := by
            simp [smul_eq_mul, hbj]
  have hU_eq : ccfpaBlackBoxStrategy n (cdf μ) ε x =
      ∑ j ∈ Finset.range K, (b (j + 1) - b j) * ccfpaG n (cdf μ) x (b j) := by
    simp only [ccfpaBlackBoxStrategy, hxc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hlen_eq j]
    rcases eq_or_lt_of_le (hb_mono j) with heq | _
    · rw [heq, sub_self, zero_mul, zero_mul]
    · have hjx : (j : ℝ) * step ≤ x := by
        by_contra hlt
        push Not at hlt
        have hle : (j : ℝ) * step ≤ ((j + 1 : ℕ) : ℝ) * step :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hstep_pos.le
        have : b (j + 1) = b j := by simp [b, min_eq_left hlt.le, min_eq_left (hlt.le.trans hle)]
        linarith
      rw [show b j = (j : ℝ) * step from min_eq_right hjx]
  have hL_eq : ccfpaLowerRiemann n (cdf μ) ε x =
      ∑ j ∈ Finset.range K, (b (j + 1) - b j) * ccfpaG n (cdf μ) x (b (j + 1)) := by
    simp only [ccfpaLowerRiemann, hxc]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hlen_eq j]
  refine ⟨?_, ?_, ?_⟩
  · rw [canonicalStrategy_eq_integral_ccfpaG hn hsupp hx.1, hint_sum, hL_eq]
    exact Finset.sum_le_sum hterm_lo
  · rw [canonicalStrategy_eq_integral_ccfpaG hn hsupp hx.1, hint_sum]
    simp only [ccfpaBlackBoxStrategy, hxc]
    refine (Finset.sum_le_sum hterm_hi).trans_eq ?_
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hlen_eq j]
  · rw [hU_eq, hL_eq, ← Finset.sum_sub_distrib]
    have hbj_len : ∀ j : ℕ, b (j + 1) - b j ≤ step := fun j ↦ by
      rw [← hlen_eq j]
      refine max_le hstep_pos.le ?_
      have : min x (((j + 1 : ℕ) : ℝ) * step) ≤ ((j + 1 : ℕ) : ℝ) * step := min_le_right _ _
      push_cast at this ⊢
      linarith
    have hdiff_le : (∑ j ∈ Finset.range K,
        ((b (j + 1) - b j) * ccfpaG n (cdf μ) x (b j) -
          (b (j + 1) - b j) * ccfpaG n (cdf μ) x (b (j + 1)))) ≤
        step * (ccfpaG n (cdf μ) x (b 0) - ccfpaG n (cdf μ) x (b K)) := by
      calc (∑ j ∈ Finset.range K,
              ((b (j + 1) - b j) * ccfpaG n (cdf μ) x (b j) -
                (b (j + 1) - b j) * ccfpaG n (cdf μ) x (b (j + 1))))
          = ∑ j ∈ Finset.range K,
              (b (j + 1) - b j) * (ccfpaG n (cdf μ) x (b j) - ccfpaG n (cdf μ) x (b (j + 1))) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ j ∈ Finset.range K,
              step * (ccfpaG n (cdf μ) x (b j) - ccfpaG n (cdf μ) x (b (j + 1))) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hbj_len j)
              (sub_nonneg.mpr (hanti_g (hb_mem j) (hb_mem (j + 1)) (hb_mono j)))
        _ = step * ∑ j ∈ Finset.range K,
              (ccfpaG n (cdf μ) x (b j) - ccfpaG n (cdf μ) x (b (j + 1))) :=
            (Finset.mul_sum _ _ _).symm
        _ = step * (ccfpaG n (cdf μ) x (b 0) - ccfpaG n (cdf μ) x (b K)) := by
            congr 1
            have := Finset.sum_range_sub' (fun j ↦ ccfpaG n (cdf μ) x (b j)) K
            exact this
    have hg0_le : ccfpaG n (cdf μ) x (b 0) ≤ 1 := (ccfpaG_mem_Icc n μ (hb_mem 0).2).2
    have hgK_nn : 0 ≤ ccfpaG n (cdf μ) x (b K) := (ccfpaG_mem_Icc n μ (hb_mem K).2).1
    calc _ ≤ step * (ccfpaG n (cdf μ) x (b 0) - ccfpaG n (cdf μ) x (b K)) := hdiff_le
      _ ≤ step * 1 := mul_le_mul_of_nonneg_left (by linarith) hstep_pos.le
      _ = step := mul_one step
      _ ≤ ε := hstep_le

/-- **Theorem 3.1 (`th:black-box-upper`, `arxiv-FPA.tex:396`)**: For `n ≥ 2` bidders, any `ε > 0`,
and any atomless probability prior `μ` supported in `[0, 1]`, the strategy
`β = ccfpaBlackBoxStrategy n (cdf μ) ε` is continuous on `[0, 1]`, monotone on `[0, 1]`,
no-overbidding, an `ε`-approximate symmetric BNE of the CCFPA, satisfies
`|canonicalStrategy n μ x - β x| ≤ ε` for all `x ∈ [0, 1]`, and at every `x ∈ [0, 1]` is computed
by `ccfpaBlackBoxOracleProg n ε x` using at most `ccfpaGridCount ε ≤ 1 / ε + 1` CDF queries. -/
theorem ccfpa_blackBox_upper {n : ℕ} (hn : 2 ≤ n) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    let β := ccfpaBlackBoxStrategy n (cdf μ) ε
    ContinuousOn β (Icc (0 : ℝ) 1) ∧
      IsMonotoneNoOverbiddingApproxBNE n μ ContinuousBidSpace ε β ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |canonicalStrategy n μ x - β x| ≤ ε) ∧
      (ccfpaGridCount ε : ℝ) ≤ 1 / ε + 1 ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        (ccfpaBlackBoxOracleProg n ε x).IsQueryBounded (ccfpaGridCount ε) ∧
          runCDFOracle (cdf μ) (ccfpaBlackBoxOracleProg n ε x) = β x := by
  intro β
  set K := ccfpaGridCount ε
  set step := ccfpaGridStep ε
  obtain ⟨hstep_pos, _⟩ := ccfpaGridStep_bounds hε
  -- 1. Continuity of each summand on [0, 1]:
  have hcont_term : ∀ j ∈ Finset.range K,
      ContinuousOn (fun x : ℝ ↦
        max 0 (min x (((j + 1 : ℕ) : ℝ) * step) - (j : ℝ) * step) *
          ccfpaG n (cdf μ) x ((j : ℝ) * step)) (Icc 0 1) := by
    intro j _ x _
    let len (y : ℝ) : ℝ := max 0 (min y (((j + 1 : ℕ) : ℝ) * step) - (j : ℝ) * step)
    have hlen_cont : Continuous len :=
      continuous_const.max ((continuous_id.min continuous_const).sub continuous_const)
    set aj := (j : ℝ) * step
    rcases lt_or_ge aj x with hgt | hle
    · rcases le_or_gt aj (supportInf μ) with haj_le | haj_gt
      · have hg1 : ∀ y : ℝ, ccfpaG n (cdf μ) y aj = 1 :=
          fun y ↦ ccfpaG_eq_one_of_le_supportInf hn hsupp y haj_le
        simp_rw [hg1, mul_one]
        exact hlen_cont.continuousWithinAt
      · have hx_gt : supportInf μ < x := haj_gt.trans hgt
        have hcont_at : ContinuousAt (fun y : ℝ ↦ 1 - (cdf μ aj / cdf μ y) ^ (n - 1)) x :=
          continuousAt_const.sub (((continuousAt_const.div
            (Measure.continuous_cdf_of_noAtoms μ).continuousAt
            (cdf_pos_of_supportInf_lt hsupp hx_gt).ne')).pow _)
        have heq_nhds : (fun y ↦ len y * ccfpaG n (cdf μ) y aj) =ᶠ[𝓝 x]
            fun y ↦ len y * (1 - (cdf μ aj / cdf μ y) ^ (n - 1)) := by
          filter_upwards [Ioi_mem_nhds hx_gt] with y hy
          rw [ccfpaG_of_supportInf_lt n hsupp hy]
        exact ((hlen_cont.continuousAt.mul hcont_at).congr heq_nhds.symm).continuousWithinAt
    · -- At x ≤ aj, `len x = 0` and `|len y * g_y(aj)| ≤ |len y|` since `g_y(aj) ∈ [0, 1]`:
      rw [Metric.continuousWithinAt_iff]
      intro δ hδ
      have hlen0 : len x = 0 := by
        dsimp [len]
        have h1 : min x (((j + 1 : ℕ) : ℝ) * step) ≤ aj :=
          (min_le_left _ _).trans hle
        exact max_eq_left (by linarith)
      obtain ⟨η, hη, hη_bd⟩ := Metric.continuousAt_iff.mp hlen_cont.continuousAt δ hδ
      refine ⟨η, hη, fun y _ hdist ↦ ?_⟩
      change dist (len y * ccfpaG n (cdf μ) y aj) (len x * ccfpaG n (cdf μ) x aj) < δ
      rw [hlen0, zero_mul, Real.dist_eq, sub_zero]
      rcases le_or_gt y aj with hyle | hygt
      · have hy0 : len y = 0 := by
          dsimp [len]
          exact max_eq_left (by linarith [min_le_left y (((j + 1 : ℕ) : ℝ) * step)])
        simp [hy0, hδ]
      · have hg_bd : |ccfpaG n (cdf μ) y aj| ≤ 1 := by
          obtain ⟨h0, h1⟩ := ccfpaG_mem_Icc n μ hygt.le
          rw [abs_of_nonneg h0]; exact h1
        have hlen_lt := hη_bd hdist
        rw [Real.dist_eq, hlen0, sub_zero] at hlen_lt
        calc |len y * ccfpaG n (cdf μ) y aj|
            = |len y| * |ccfpaG n (cdf μ) y aj| := abs_mul _ _
          _ ≤ |len y| * 1 := mul_le_mul_of_nonneg_left hg_bd (abs_nonneg _)
          _ < δ := by linarith
  have hβ_eq : ∀ z ∈ Icc (0 : ℝ) 1, β z =
      ∑ j ∈ Finset.range K,
        max 0 (min z (((j + 1 : ℕ) : ℝ) * step) - (j : ℝ) * step) *
          ccfpaG n (cdf μ) z ((j : ℝ) * step) :=
    fun z hz ↦ ccfpaBlackBoxStrategy_of_mem_Icc n (cdf μ) ε hz
  have hcont : ContinuousOn β (Icc (0 : ℝ) 1) :=
    (continuousOn_finsetSum _ hcont_term).congr fun x hx ↦ hβ_eq x hx
  -- 2. Monotonicity on [0, 1]:
  have hmono : MonotoneOn β (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    rw [hβ_eq x hx, hβ_eq y hy]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    set aj := (j : ℝ) * step
    set aj1 := ((j + 1 : ℕ) : ℝ) * step
    rcases le_or_gt x aj with hx_le | hx_gt
    · have hlx0 : max 0 (min x aj1 - aj) = 0 :=
        max_eq_left (by linarith [min_le_left x aj1])
      rw [hlx0, zero_mul]
      rcases le_or_gt y aj with hy_le | hy_gt
      · have hly0 : max 0 (min y aj1 - aj) = 0 :=
          max_eq_left (by linarith [min_le_left y aj1])
        rw [hly0, zero_mul]
      · exact mul_nonneg (le_max_left _ _) (ccfpaG_mem_Icc n μ hy_gt.le).1
    · have hlen_le : max 0 (min x aj1 - aj) ≤ max 0 (min y aj1 - aj) :=
        max_le_max_left 0 (sub_le_sub_right (min_le_min_right aj1 hxy) aj)
      have hg_le : ccfpaG n (cdf μ) x aj ≤ ccfpaG n (cdf μ) y aj :=
        (property2_ccfpaG hn hsupp (t := aj)).1 hx_gt.le (hx_gt.le.trans hxy) hxy
      exact mul_le_mul hlen_le hg_le (ccfpaG_mem_Icc n μ hx_gt.le).1 (le_max_left _ _)
  -- 3. No-overbidding (`β x ≤ x` on `[0, 1]`) and `IsBiddingStrategy`:
  have hno_over : IsNoOverbidding β := by
    intro x hx
    rw [hβ_eq x hx]
    calc (∑ j ∈ Finset.range K,
            max 0 (min x (((j + 1 : ℕ) : ℝ) * step) - (j : ℝ) * step) *
              ccfpaG n (cdf μ) x ((j : ℝ) * step))
        ≤ ∑ j ∈ Finset.range K,
            max 0 (min x (((j + 1 : ℕ) : ℝ) * step) - (j : ℝ) * step) * 1 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rcases le_or_gt x ((j : ℝ) * step) with hle | hgt
          · have h0 : max 0 (min x (((j + 1 : ℕ) : ℝ) * step) - (j : ℝ) * step) = 0 :=
              max_eq_left (by linarith [min_le_left x (((j + 1 : ℕ) : ℝ) * step)])
            rw [h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (ccfpaG_mem_Icc n μ hgt.le).2 (le_max_left _ _)
      _ = x := by
          simp only [mul_one]
          exact sum_grid_lengths K (ccfpaGridCount_pos ε) hx
  have hstrat : IsBiddingStrategy ContinuousBidSpace β := by
    intro x hx
    refine ⟨?_, (hno_over x hx).trans hx.2⟩
    have h0 : β 0 = 0 := by
      rw [hβ_eq 0 ⟨le_rfl, zero_le_one⟩]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj0 : 0 ≤ (j : ℝ) * step := mul_nonneg (Nat.cast_nonneg j) hstep_pos.le
      have hj1 : 0 ≤ ((j + 1 : ℕ) : ℝ) * step := mul_nonneg (Nat.cast_nonneg _) hstep_pos.le
      rw [min_eq_left hj1, zero_sub, max_eq_left (neg_nonpos.mpr hj0), zero_mul]
    exact h0 ▸ hmono ⟨le_rfl, zero_le_one⟩ hx hx.1
  -- 4. Exact identity on `x ≤ supportInf μ` (`β x = x`), giving `β (supportInf μ) = supportInf μ`:
  have hle_vinf : ∀ x ∈ Icc (0 : ℝ) 1, x ≤ supportInf μ → β x = x := by
    intro x hx hle
    rw [hβ_eq x hx]
    simp only [ccfpaG_of_le_supportInf n hsupp hle, mul_one]
    exact sum_grid_lengths K (ccfpaGridCount_pos ε) hx
  -- 5. Strict increase whenever `cdf μ x < cdf μ y` (`x, y ∈ [0, 1]`):
  have hstrict : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, cdf μ x < cdf μ y → β x < β y := by
    intro x hx y hy hcdf_lt
    have hxy : x < y := by
      by_contra hge
      exact hcdf_lt.not_ge (monotone_cdf μ (not_lt.mp hge))
    rcases le_or_gt x (supportInf μ) with hx_vinf | hx_gt_vinf
    · rw [hle_vinf x hx hx_vinf]
      have hvinf_lt_can : supportInf μ < canonicalStrategy n μ y := by
        have h := canonicalStrategy_lt_of_cdf_lt hn hsupp
          (x := supportInf μ) (y := y)
          (by
            rw [cdf_eq_zero_of_le_supportInf hsupp le_rfl]
            exact (cdf_nonneg μ x).trans_lt hcdf_lt)
        rwa [canonicalStrategy_of_le_supportInf n μ le_rfl] at h
      exact hx_vinf.trans_lt (hvinf_lt_can.trans_le
        (ccfpaBlackBoxStrategy_sandwich hn hsupp hε hy).2.1)
    · -- Both `supportInf μ < x < y ≤ 1` and `0 < x`:
      have hx_pos : 0 < x := (supportInf_nonneg hsupp).trans_lt hx_gt_vinf
      -- Let `r < K` be a grid index where either `x` lies strictly inside `(a_r, a_{r+1})` or `x =
      -- a_{r+1} < 1`:
      rw [hβ_eq x hx, hβ_eq y hy]
      have hterm_le : ∀ j ∈ Finset.range K,
          max 0 (min x (((j + 1 : ℕ) : ℝ) * step) - (j : ℝ) * step) *
            ccfpaG n (cdf μ) x ((j : ℝ) * step) ≤
          max 0 (min y (((j + 1 : ℕ) : ℝ) * step) - (j : ℝ) * step) *
            ccfpaG n (cdf μ) y ((j : ℝ) * step) := by
        intro j _
        rcases le_or_gt x ((j : ℝ) * step) with hle | hgt
        · have h0 : max 0 (min x (((j + 1 : ℕ) : ℝ) * step) - (j : ℝ) * step) = 0 :=
            max_eq_left (by linarith [min_le_left x (((j + 1 : ℕ) : ℝ) * step)])
          rw [h0, zero_mul]
          rcases le_or_gt y ((j : ℝ) * step) with hyle | hygt
          · have hy0 : max 0 (min y (((j + 1 : ℕ) : ℝ) * step) - (j : ℝ) * step) = 0 :=
              max_eq_left (by linarith [min_le_left y (((j + 1 : ℕ) : ℝ) * step)])
            rw [hy0, zero_mul]
          · exact mul_nonneg (le_max_left _ _) (ccfpaG_mem_Icc n μ hygt.le).1
        · exact mul_le_mul
            (max_le_max_left 0 (sub_le_sub_right (min_le_min_right _ hxy.le) _))
            ((property2_ccfpaG hn hsupp).1 hgt.le (hgt.le.trans hxy.le) hxy.le)
            (ccfpaG_mem_Icc n μ hgt.le).1 (le_max_left _ _)
      -- Find witness index `j₀ ∈ Finset.range K` with strict inequality:
      let k₀ : ℕ := ⌊x / step⌋₊
      have hk₀_le : (k₀ : ℝ) * step ≤ x := by
        rw [← le_div_iff₀ hstep_pos]
        exact Nat.floor_le (div_nonneg hx_pos.le hstep_pos.le)
      have hx_lt_succ : x < ((k₀ + 1 : ℕ) : ℝ) * step := by
        rw [← div_lt_iff₀ hstep_pos]
        simpa using Nat.lt_floor_add_one (x / step)
      have hk₀_lt_K : k₀ < K := by
        have hx_lt1 : x < 1 := hxy.trans_le hy.2
        have : (k₀ : ℝ) < K := by
          have h1 : (k₀ : ℝ) * step < 1 := hk₀_le.trans_lt hx_lt1
          dsimp [step, ccfpaGridStep] at h1
          have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (ccfpaGridCount_pos ε)
          rwa [mul_one_div, div_lt_one hK_pos] at h1
        exact_mod_cast this
      refine Finset.sum_lt_sum hterm_le ⟨k₀, Finset.mem_range.mpr hk₀_lt_K, ?_⟩
      rcases eq_or_lt_of_le hk₀_le with h_eq | h_lt
      · -- `x = k₀ * step`: left term is `0`, right term has positive length and `g_y(x) > 0`!
        rw [← h_eq] at hxy hcdf_lt hx_gt_vinf hx_lt_succ ⊢
        have hl0 : max 0 (min ((k₀ : ℝ) * step) (((k₀ + 1 : ℕ) : ℝ) * step) - (k₀ : ℝ) * step) =
          0 := by
          have hle_s : (k₀ : ℝ) * step ≤ ((k₀ + 1 : ℕ) : ℝ) * step :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k₀) hstep_pos.le
          rw [min_eq_left hle_s, sub_self, max_self]
        rw [hl0, zero_mul]
        have hr_len : 0 < max 0 (min y (((k₀ + 1 : ℕ) : ℝ) * step) - (k₀ : ℝ) * step) :=
          lt_max_of_lt_right (sub_pos.mpr (lt_min hxy hx_lt_succ))
        have hr_g : 0 < ccfpaG n (cdf μ) y ((k₀ : ℝ) * step) := by
          have hy_gt_vinf : supportInf μ < y := hx_gt_vinf.trans hxy
          have hFy_pos : 0 < cdf μ y := cdf_pos_of_supportInf_lt hsupp hy_gt_vinf
          rw [ccfpaG_of_supportInf_lt n hsupp hy_gt_vinf, sub_pos]
          exact pow_lt_one₀ (div_nonneg (cdf_nonneg μ _) hFy_pos.le)
            ((div_lt_one hFy_pos).mpr hcdf_lt) (by omega)
        exact mul_pos hr_len hr_g
      · -- `(k₀ : ℝ) * step < x < ((k₀ + 1) : ℝ) * step`:
        rcases le_or_gt ((k₀ : ℝ) * step) (supportInf μ) with h_le_vinf | h_gt_vinf
        · have hg_x : ccfpaG n (cdf μ) x ((k₀ : ℝ) * step) = 1 :=
            ccfpaG_eq_one_of_le_supportInf hn hsupp x h_le_vinf
          have hg_y : ccfpaG n (cdf μ) y ((k₀ : ℝ) * step) = 1 :=
            ccfpaG_eq_one_of_le_supportInf hn hsupp y h_le_vinf
          rw [hg_x, hg_y, mul_one, mul_one,
            min_eq_left hx_lt_succ.le, max_eq_right (sub_nonneg.mpr h_lt.le),
            max_eq_right (sub_nonneg.mpr (le_min (h_lt.trans hxy).le
              (h_lt.trans hx_lt_succ).le))]
          exact sub_lt_sub_right (lt_min hxy hx_lt_succ) _
        · have hlen_pos : 0 < max 0 (min x (((k₀ + 1 : ℕ) : ℝ) * step) - (k₀ : ℝ) * step) :=
            lt_max_of_lt_right (sub_pos.mpr (lt_min h_lt (h_lt.trans hx_lt_succ)))
          have hlen_le : max 0 (min x (((k₀ + 1 : ℕ) : ℝ) * step) - (k₀ : ℝ) * step) ≤
              max 0 (min y (((k₀ + 1 : ℕ) : ℝ) * step) - (k₀ : ℝ) * step) :=
            max_le_max_left 0 (sub_le_sub_right (min_le_min_right _ hxy.le) _)
          have hg_strict : ccfpaG n (cdf μ) x ((k₀ : ℝ) * step) <
              ccfpaG n (cdf μ) y ((k₀ : ℝ) * step) :=
            (property2_ccfpaG hn hsupp).2 x y h_gt_vinf h_lt.le hcdf_lt
          calc max 0 (min x (((k₀ + 1 : ℕ) : ℝ) * step) - (k₀ : ℝ) * step) *
                ccfpaG n (cdf μ) x ((k₀ : ℝ) * step)
              < max 0 (min x (((k₀ + 1 : ℕ) : ℝ) * step) - (k₀ : ℝ) * step) *
                ccfpaG n (cdf μ) y ((k₀ : ℝ) * step) :=
                mul_lt_mul_of_pos_left hg_strict hlen_pos
            _ ≤ max 0 (min y (((k₀ + 1 : ℕ) : ℝ) * step) - (k₀ : ℝ) * step) *
                ccfpaG n (cdf μ) y ((k₀ : ℝ) * step) :=
                mul_le_mul_of_nonneg_right hlen_le (ccfpaG_mem_Icc n μ (h_lt.trans hxy).le).1
  -- 6. Sandwich bounds and approximate BNE conclusion:
  have hlow : ∀ x ∈ Icc (0 : ℝ) 1, canonicalStrategy n μ x ≤ β x :=
    fun x hx ↦ (ccfpaBlackBoxStrategy_sandwich hn hsupp hε hx).2.1
  have hhigh : ∀ x ∈ Icc (0 : ℝ) 1, β x ≤ canonicalStrategy n μ x + ε := by
    intro x hx
    obtain ⟨hL_le, _, hUL⟩ := ccfpaBlackBoxStrategy_sandwich hn hsupp hε hx
    dsimp [β]
    linarith
  have hbne : IsSymmetricApproxBNE n μ ContinuousBidSpace ε β :=
    isSymmetricApproxBNE_of_sandwich hn hsupp hε.le hstrat hcont hmono hstrict
      (hle_vinf (supportInf μ) ⟨supportInf_nonneg hsupp, supportInf_le_one hsupp⟩ le_rfl)
      hlow hhigh
  refine ⟨hcont, ⟨hbne, hno_over, hmono⟩, fun x hx ↦ ?_, ccfpaGridCount_le ε hε, fun x _ ↦ ?_⟩
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hlow x hx))]
    linarith [hhigh x hx]
  · exact ⟨isQueryBounded_ccfpaBlackBoxOracleProg n ε x,
      runCDFOracle_ccfpaBlackBoxOracleProg n (cdf_zero_of_support_subset hsupp) ε x⟩

/-! ### 3. Theorem 3.2 (`th:black-box-lower`): Adaptive Black-Box Query Lower Bound -/

private noncomputable def perturbedRaw (v₁ δ ξ x : ℝ) : ℝ :=
  let s₁ := ξ / (δ - ξ)
  let s₂ := (δ - ξ) / ξ
  x + (s₁ - 1) * max 0 (x - v₁) + (s₂ - s₁) * max 0 (x - (v₁ + δ - ξ)) +
    (1 - s₂) * max 0 (x - (v₁ + δ))

private lemma perturbedRaw_of_le_v1 {v₁ δ ξ x : ℝ} (hξ0 : 0 < ξ) (hξδ : ξ < δ)
    (hx : x ≤ v₁) : perturbedRaw v₁ δ ξ x = x := by
  dsimp [perturbedRaw]
  rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

private lemma perturbedRaw_of_seg1 {v₁ δ ξ x : ℝ} (hξ0 : 0 < ξ)
    (hx1 : v₁ ≤ x) (hx2 : x ≤ v₁ + δ - ξ) :
    perturbedRaw v₁ δ ξ x = v₁ + (ξ / (δ - ξ)) * (x - v₁) := by
  dsimp [perturbedRaw]
  rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

private lemma perturbedRaw_of_seg2 {v₁ δ ξ x : ℝ} (hξ0 : 0 < ξ) (hξδ : ξ < δ)
    (hx1 : v₁ + δ - ξ ≤ x) (hx2 : x ≤ v₁ + δ) :
    perturbedRaw v₁ δ ξ x = v₁ + ξ + ((δ - ξ) / ξ) * (x - (v₁ + δ - ξ)) := by
  have hδξ : δ - ξ ≠ 0 := (sub_pos.mpr hξδ).ne'
  have hξ_ne : ξ ≠ 0 := hξ0.ne'
  dsimp [perturbedRaw]
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
  have hsub : x - v₁ = (δ - ξ) + (x - (v₁ + δ - ξ)) := by ring
  rw [hsub]
  field_simp [hδξ, hξ_ne]
  ring

private lemma perturbedRaw_of_ge_v2 {v₁ δ ξ x : ℝ} (hξ0 : 0 < ξ) (hξδ : ξ < δ)
    (hx : v₁ + δ ≤ x) : perturbedRaw v₁ δ ξ x = x := by
  have hδξ : δ - ξ ≠ 0 := (sub_pos.mpr hξδ).ne'
  have hξ_ne : ξ ≠ 0 := hξ0.ne'
  dsimp [perturbedRaw]
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  field_simp [hδξ, hξ_ne]
  ring

private lemma strictMono_perturbedRaw {v₁ δ ξ : ℝ} (hξ0 : 0 < ξ) (hξδ : ξ < δ) :
    StrictMono (perturbedRaw v₁ δ ξ) := by
  have hδξ : 0 < δ - ξ := sub_pos.mpr hξδ
  have hs1 : 0 < ξ / (δ - ξ) := div_pos hξ0 hδξ
  have hs2 : 0 < (δ - ξ) / ξ := div_pos hδξ hξ0
  set w := v₁ + δ - ξ
  set v₂ := v₁ + δ
  have hvw : v₁ < w := by dsimp [w]; linarith
  have hwv₂ : w < v₂ := by dsimp [w, v₂]; linarith
  have h_iic_v1 : StrictMonoOn (perturbedRaw v₁ δ ξ) (Iic v₁) := fun x hx y hy hxy ↦ by
    rw [perturbedRaw_of_le_v1 hξ0 hξδ hx, perturbedRaw_of_le_v1 hξ0 hξδ hy]
    exact hxy
  have h_seg1 : StrictMonoOn (perturbedRaw v₁ δ ξ) (Icc v₁ w) := fun x hx y hy hxy ↦ by
    rw [perturbedRaw_of_seg1 hξ0 hx.1 hx.2, perturbedRaw_of_seg1 hξ0 hy.1 hy.2]
    linarith [mul_pos hs1 (sub_pos.mpr hxy)]
  have h_seg2 : StrictMonoOn (perturbedRaw v₁ δ ξ) (Icc w v₂) := fun x hx y hy hxy ↦ by
    rw [perturbedRaw_of_seg2 hξ0 hξδ hx.1 hx.2, perturbedRaw_of_seg2 hξ0 hξδ hy.1 hy.2]
    linarith [mul_pos hs2 (sub_pos.mpr hxy)]
  have h_ici_v2 : StrictMonoOn (perturbedRaw v₁ δ ξ) (Ici v₂) := fun x hx y hy hxy ↦ by
    rw [perturbedRaw_of_ge_v2 hξ0 hξδ hx, perturbedRaw_of_ge_v2 hξ0 hξδ hy]
    exact hxy
  have h_iic_w : StrictMonoOn (perturbedRaw v₁ δ ξ) (Iic w) := fun x hx y hy hxy ↦ by
    rcases le_or_gt y v₁ with hyv₁ | hv₁y
    · exact h_iic_v1 (hxy.le.trans hyv₁) hyv₁ hxy
    · rcases le_or_gt v₁ x with hv₁x | hxv₁
      · exact h_seg1 ⟨hv₁x, hx⟩ ⟨hv₁y.le, hy⟩ hxy
      · exact (h_iic_v1 hxv₁.le le_rfl hxv₁).trans (h_seg1 ⟨le_rfl, hvw.le⟩ ⟨hv₁y.le, hy⟩ hv₁y)
  have h_iic_v2 : StrictMonoOn (perturbedRaw v₁ δ ξ) (Iic v₂) := fun x hx y hy hxy ↦ by
    rcases le_or_gt y w with hyw | hwy
    · exact h_iic_w (hxy.le.trans hyw) hyw hxy
    · rcases le_or_gt w x with hwx | hxw
      · exact h_seg2 ⟨hwx, hx⟩ ⟨hwy.le, hy⟩ hxy
      · exact (h_iic_w hxw.le le_rfl hxw).trans (h_seg2 ⟨le_rfl, hwv₂.le⟩ ⟨hwy.le, hy⟩ hwy)
  intro x y hxy
  rcases le_or_gt y v₂ with hyv₂ | hv₂y
  · exact h_iic_v2 (hxy.le.trans hyv₂) hyv₂ hxy
  · rcases le_or_gt v₂ x with hv₂x | hxv₂
    · exact h_ici_v2 hv₂x hv₂y.le hxy
    · exact (h_iic_v2 hxv₂.le le_rfl hxv₂).trans (h_ici_v2 le_rfl hv₂y.le hv₂y)

/-- Adversarial perturbed CDF `F₂(v₁, δ, ξ)` (`arxiv-FPA.tex:511`): agrees with `x` outside
`(v₁, v₁ + δ)` and consists of two strictly increasing linear segments inside `[v₁, v₁ + δ]` with
kink at `(v₁ + δ - ξ, v₁ + ξ)`. -/
noncomputable def perturbedCDF (v₁ δ ξ : ℝ) (h0 : 0 ≤ v₁) (hv₂1 : v₁ + δ ≤ 1)
    (hξ0 : 0 < ξ) (hξδ : ξ < δ) : ContinuousCDF where
  toFun := perturbedRaw v₁ δ ξ
  zero_eq := perturbedRaw_of_le_v1 hξ0 hξδ h0
  one_eq := perturbedRaw_of_ge_v2 hξ0 hξδ hv₂1
  mono := (strictMono_perturbedRaw hξ0 hξδ).monotone.monotoneOn (Icc 0 1)
  cont := by
    unfold perturbedRaw
    exact ((((continuous_id.add
      (continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const)))).add
      (continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const)))).add
      (continuous_const.mul (continuous_const.max
        (continuous_id.sub continuous_const))))).continuousOn

private lemma strictMonoOn_perturbedCDF {v₁ δ ξ : ℝ} (h0 : 0 ≤ v₁) (hv₂1 : v₁ + δ ≤ 1)
    (hξ0 : 0 < ξ) (hξδ : ξ < δ) :
    StrictMonoOn (perturbedCDF v₁ δ ξ h0 hv₂1 hξ0 hξδ) (Icc (0 : ℝ) 1) :=
  (strictMono_perturbedRaw hξ0 hξδ).strictMonoOn (Icc 0 1)

private lemma perturbedCDF_of_not_mem_Ioo {v₁ δ ξ : ℝ} (h0 : 0 ≤ v₁) (hv₂1 : v₁ + δ ≤ 1)
    (hξ0 : 0 < ξ) (hξδ : ξ < δ) {x : ℝ} (hx : x ∉ Ioo v₁ (v₁ + δ)) :
    perturbedCDF v₁ δ ξ h0 hv₂1 hξ0 hξδ x = x := by
  rcases le_or_gt x v₁ with hle | hgt
  · exact perturbedRaw_of_le_v1 hξ0 hξδ hle
  · exact perturbedRaw_of_ge_v2 hξ0 hξδ (not_lt.mp fun hlt ↦ hx ⟨hgt, hlt⟩)

private lemma perturbedCDF_at_kink {v₁ δ ξ : ℝ} (h0 : 0 ≤ v₁) (hv₂1 : v₁ + δ ≤ 1)
    (hξ0 : 0 < ξ) (hξδ : ξ < δ) :
    perturbedCDF v₁ δ ξ h0 hv₂1 hξ0 hξδ (v₁ + δ - ξ) = v₁ + ξ := by
  change perturbedRaw v₁ δ ξ (v₁ + δ - ξ) = v₁ + ξ
  rw [perturbedRaw_of_seg2 hξ0 hξδ le_rfl (by linarith)]
  ring

private lemma support_eq_Icc_of_strictMonoOn (F : ContinuousCDF)
    (hstrict : StrictMonoOn F (Icc (0 : ℝ) 1)) :
    F.measure.support = Icc (0 : ℝ) 1 := by
  refine Subset.antisymm F.support_subset fun x hx ↦ ?_
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let a := max (0 : ℝ) (x - r / 2)
  let b := min (1 : ℝ) (x + r / 2)
  have hab : a < b := by
    dsimp [a, b]
    rcases le_or_gt (x - r / 2) 0 with hle | hgt
    · rw [max_eq_left hle]
      exact lt_min zero_lt_one (by linarith [hx.1])
    · rw [max_eq_right hgt.le]
      exact lt_min (by linarith [hx.2]) (by linarith)
  have hsub : Ioc a b ⊆ U := fun z hz ↦ by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right (0 : ℝ) (x - r / 2), hz.1],
      by linarith [min_le_right (1 : ℝ) (x + r / 2), hz.2]⟩
  by_contra hnot
  have hnull : F.measure U = 0 := le_antisymm (not_lt.mp hnot) zero_le
  have h0 : F.measure (Ioc a b) = 0 := measure_mono_null hsub hnull
  have hr_eq := Measure.measureReal_Ioc_eq_cdf_sub F.measure hab.le
  have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, (max_le hx.1 (by linarith)).trans hx.2⟩
  have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans (le_min hx.2 (by linarith)), min_le_left _ _⟩
  rw [measureReal_def, h0, ENNReal.toReal_zero, F.cdf_eq hb_mem, F.cdf_eq ha_mem] at hr_eq
  linarith [hstrict ha_mem hb_mem hab]

private lemma pigeonhole_unhit_interval (queries : List ℝ) {k : ℕ} (hlen : queries.length ≤ k) :
    ∃ v₁ : ℝ, 2 / 3 ≤ v₁ ∧ v₁ + 1 / (3 * ((k + 1 : ℕ) : ℝ)) ≤ 1 ∧
      ∀ q ∈ queries, q ∉ Ioo v₁ (v₁ + 1 / (3 * ((k + 1 : ℕ) : ℝ))) := by
  classical
  set δ : ℝ := 1 / (3 * ((k + 1 : ℕ) : ℝ))
  have hδ_pos : 0 < δ := by positivity
  let cell (j : Fin (k + 1)) : Set ℝ := Ioo (2 / 3 + (j : ℝ) * δ) (2 / 3 + ((j : ℕ) + 1 : ℝ) * δ)
  have hdisj : ∀ j₁ j₂ : Fin (k + 1), j₁ ≠ j₂ → Disjoint (cell j₁) (cell j₂) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro q hq1 hq2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hj_le : ((j₁ : ℕ) + 1 : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : 2 / 3 + ((j₁ : ℕ) + 1 : ℝ) * δ ≤ 2 / 3 + (j₂ : ℝ) * δ := by
        linarith [mul_le_mul_of_nonneg_right hj_le hδ_pos.le]
      linarith [hq1.2, hq2.1]
    · have hj_le : ((j₂ : ℕ) + 1 : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have : 2 / 3 + ((j₂ : ℕ) + 1 : ℝ) * δ ≤ 2 / 3 + (j₁ : ℝ) * δ := by
        linarith [mul_le_mul_of_nonneg_right hj_le hδ_pos.le]
      linarith [hq2.2, hq1.1]
  let hit : Finset (Fin (k + 1)) := Finset.univ.filter fun j ↦ ∃ q ∈ queries, q ∈ cell j
  if hall : hit = Finset.univ then
    exfalso
    have hex : ∀ j : Fin (k + 1), ∃ q ∈ queries.toFinset, q ∈ cell j := fun j ↦ by
      have hj : j ∈ hit := hall ▸ Finset.mem_univ j
      obtain ⟨q, hq_mem, hq_cell⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨q, List.mem_toFinset.mpr hq_mem, hq_cell⟩
    let pick (j : Fin (k + 1)) : ℝ := Classical.choose (hex j)
    have hpick_mem : ∀ j, pick j ∈ queries.toFinset := fun j ↦ (Classical.choose_spec (hex j)).1
    have hpick_cell : ∀ j, pick j ∈ cell j := fun j ↦ (Classical.choose_spec (hex j)).2
    have hinj : Function.Injective pick := fun j₁ j₂ heq ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj j₁ j₂ hne) (hpick_cell j₁) (heq ▸ hpick_cell j₂)
    have hcard_le : (Finset.univ : Finset (Fin (k + 1))).card ≤ queries.toFinset.card :=
      Finset.card_le_card_of_injOn pick (fun j _ ↦ hpick_mem j) (fun _ _ _ _ h ↦ hinj h)
    have htoFin : queries.toFinset.card ≤ queries.length := List.toFinset_card_le queries
    rw [Finset.card_fin] at hcard_le
    omega
  else
    have hex_miss : ∃ j₀ : Fin (k + 1), j₀ ∉ hit := by
      by_contra hno
      push Not at hno
      exact hall (Finset.eq_univ_of_forall hno)
    obtain ⟨j₀, hj₀⟩ := hex_miss
    simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hj₀
    refine ⟨2 / 3 + (j₀ : ℝ) * δ, by linarith [mul_nonneg (Nat.cast_nonneg j₀) hδ_pos.le], ?_, ?_⟩
    · have hj_le : ((j₀ : ℕ) + 1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast j₀.is_lt
      have hmul : ((j₀ : ℕ) + 1 : ℝ) * δ ≤ 1 / 3 := by
        calc ((j₀ : ℕ) + 1 : ℝ) * δ
            ≤ ((k + 1 : ℕ) : ℝ) * (1 / (3 * ((k + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hj_le hδ_pos.le
          _ = 1 / 3 := by
              have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
              field_simp
      linarith
    · intro q hq
      have hcell_eq :
          Ioo (2 / 3 + (j₀ : ℝ) * δ) (2 / 3 + (j₀ : ℝ) * δ + 1 / (3 * ((k + 1 : ℕ) : ℝ))) =
            cell j₀ := by
        dsimp [cell, δ]
        congr 1
        ring
      rw [hcell_eq]
      exact hj₀ q hq

/-- **Theorem 3.2 (`th:black-box-lower`, `arxiv-FPA.tex:490`)**: Any deterministic adaptive oracle
algorithm `prog : Cslib.OracleComp CDFOracleSpec (ℝ → ℝ)` with query budget `k`
(`prog.IsQueryBounded k`) that outputs a continuous, strictly increasing on `[0, 1]`,
no-overbidding `ε`-approximate symmetric BNE (`ε > 0`) for `n = 2` bidders on every continuous,
strictly increasing CDF on `[0, 1]` must make at least `1 / (45 * ε) - 6 / 5` queries:
`1 / (45 * ε) - 6 / 5 ≤ (k : ℝ)`. -/
theorem ccfpa_blackBox_lower {ε : ℝ} (hε : 0 < ε)
    {prog : Cslib.OracleComp CDFOracleSpec (ℝ → ℝ)} {k : ℕ}
    (hk : prog.IsQueryBounded k)
    (hcorrect : ∀ F : ContinuousCDF, StrictMonoOn F (Icc (0 : ℝ) 1) →
      let β := runCDFOracle (fun x ↦ F (projIcc (0 : ℝ) 1 zero_le_one x)) prog
      ContinuousOn β (Icc (0 : ℝ) 1) ∧
        StrictMonoOn β (Icc (0 : ℝ) 1) ∧
        IsNoOverbidding β ∧
        IsSymmetricApproxBNE 2 F.measure ContinuousBidSpace ε β) :
    1 / (45 * ε) - 6 / 5 ≤ (k : ℝ) := by
  let F₁ : ContinuousCDF :=
    { toFun := id
      zero_eq := rfl
      one_eq := rfl
      mono := fun _ _ _ _ h ↦ h
      cont := continuousOn_id }
  have hF₁_strict : StrictMonoOn F₁ (Icc (0 : ℝ) 1) := fun _ _ _ _ h ↦ h
  let oracleOf (F : ContinuousCDF) : ℝ → ℝ := fun x ↦ F (projIcc (0 : ℝ) 1 zero_le_one x)
  let β := runCDFOracle (oracleOf F₁) prog
  obtain ⟨_, hβ_strict, hβ_noover, hβ_bne₁⟩ := hcorrect F₁ hF₁_strict
  change StrictMonoOn β (Icc (0 : ℝ) 1) at hβ_strict
  change IsNoOverbidding β at hβ_noover
  change IsSymmetricApproxBNE 2 F₁.measure ContinuousBidSpace ε β at hβ_bne₁
  have hsupp₁ : F₁.measure.support = Icc (0 : ℝ) 1 := support_eq_Icc_of_strictMonoOn F₁ hF₁_strict
  -- Helper computing `interimUtility 2 F.measure β (β z) v = (v - β z) * F z` for `z ∈ [0, 1]`:
  have hutil_at_bid : ∀ (F : ContinuousCDF) (z : ℝ), z ∈ Icc (0 : ℝ) 1 → ∀ v : ℝ,
      PaperLib.FirstPriceAuction.interimUtility 2 F.measure β (β z) v = (v - β z) * F z := by
    intro F z hz v
    have hβ_meas : AEMeasurable β F.measure :=
      aemeasurable_of_monotoneOn F.support_subset hβ_strict.monotoneOn
    have htie0 : F.measure {y : ℝ | β y = β z} = 0 := by
      have hsub : {y : ℝ | β y = β z} ⊆ (Icc (0 : ℝ) 1)ᶜ ∪ {z} := by
        intro y hy
        by_cases hy01 : y ∈ Icc (0 : ℝ) 1
        · refine Or.inr (mem_singleton_iff.mpr ?_)
          rcases lt_trichotomy y z with hlt | rfl | hgt
          · exact False.elim ((hβ_strict hy01 hz hlt).ne hy)
          · rfl
          · exact False.elim ((hβ_strict hz hy01 hgt).ne' hy)
        · exact Or.inl hy01
      exact measure_mono_null hsub (measure_union_null
        (measure_mono_null (compl_subset_compl.mpr F.support_subset)
          F.measure.measure_compl_support)
        (measure_singleton z))
    rw [PaperLib.FirstPriceAuction.interimUtility_eq_sub_mul_interimWinProb,
      interimWinProb_eq_pow_of_tie_ae_zero 2 F.measure hβ_meas htie0]
    simp only [Nat.reduceSub, pow_one]
    congr 1
    rw [← F.cdf_eq hz, cdf_eq_real]
    have hae01 : ∀ᵐ y ∂F.measure, y ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      exact measure_mono_null (compl_subset_compl.mpr F.support_subset)
        F.measure.measure_compl_support
    refine measureReal_congr ?_
    filter_upwards [hae01] with y hy
    simpa using ⟨fun hle ↦ by
      by_contra hgt
      exact (hβ_strict hz hy (not_le.mp hgt)).not_ge hle,
      fun hle ↦ hβ_strict.monotoneOn hy hz hle⟩
  -- Apply pigeonhole principle to the queries made by `prog` on `oracleOf F₁`:
  let rawQueries := cdfQueries (oracleOf F₁) prog
  let clampedQueries := rawQueries.map fun q ↦ (projIcc (0 : ℝ) 1 zero_le_one q : ℝ)
  have hlen_clamped : clampedQueries.length ≤ k := by
    rw [List.length_map]
    exact length_cdfQueries_le hk (oracleOf F₁)
  obtain ⟨v₁, hv₁_ge, hv₂_le, hunhit⟩ := pigeonhole_unhit_interval clampedQueries hlen_clamped
  set δ : ℝ := 1 / (3 * ((k + 1 : ℕ) : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hv₁_pos : 0 < v₁ := by linarith
  have hv₁_mem : v₁ ∈ Icc (0 : ℝ) 1 := ⟨hv₁_pos.le, by linarith⟩
  -- No-overbidding upper bound at `v₁`
  -- (`eq:CCFPA-blackbox-lower-bound-equilibrium-conditions-bound-beta_b`, L682):
  have hβ_upper : β v₁ ≤ (3 / 4 : ℝ) * v₁ + ε / v₁ := by
    have hb_half : v₁ / 2 ∈ ContinuousBidSpace := ⟨by linarith, by linarith [hv₁_mem.2]⟩
    have heq3 := hβ_bne₁.2 v₁ (hsupp₁ ▸ hv₁_mem) (v₁ / 2) hb_half
    rw [hutil_at_bid F₁ v₁ hv₁_mem v₁] at heq3
    have hF₁_v₁ : F₁ v₁ = v₁ := rfl
    rw [hF₁_v₁] at heq3
    -- Lower-bound `interimUtility 2 F₁.measure β (v₁ / 2) v₁ ≥ (v₁ / 2) * (v₁ / 2)`:
    have hβ_meas₁ : AEMeasurable β F₁.measure :=
      aemeasurable_of_monotoneOn F₁.support_subset hβ_strict.monotoneOn
    have htie_half : F₁.measure {y : ℝ | β y = v₁ / 2} = 0 := by
      have hsub_compl : {y : ℝ | β y = v₁ / 2} ⊆
          (Icc (0 : ℝ) 1)ᶜ ∪ {y ∈ Icc (0 : ℝ) 1 | β y = v₁ / 2} := fun y hy ↦ by
        by_cases hy01 : y ∈ Icc (0 : ℝ) 1
        · exact Or.inr ⟨hy01, hy⟩
        · exact Or.inl hy01
      refine measure_mono_null hsub_compl (measure_union_null
        (measure_mono_null (compl_subset_compl.mpr F₁.support_subset)
          F₁.measure.measure_compl_support) ?_)
      have hsub_sing : ({y ∈ Icc (0 : ℝ) 1 | β y = v₁ / 2} : Set ℝ).Subsingleton := by
        rintro y₁ ⟨hy₁, h1⟩ y₂ ⟨hy₂, h2⟩
        rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
        · exact False.elim ((hβ_strict hy₁ hy₂ hlt).ne (h1.trans h2.symm))
        · rfl
        · exact False.elim ((hβ_strict hy₂ hy₁ hgt).ne (h2.trans h1.symm))
      exact hsub_sing.measure_zero F₁.measure
    have hwin_half :
        v₁ / 2 ≤ PaperLib.FirstPriceAuction.interimWinProb 2 F₁.measure β (v₁ / 2) := by
      rw [interimWinProb_eq_pow_of_tie_ae_zero 2 F₁.measure hβ_meas₁ htie_half]
      simp only [Nat.reduceSub, pow_one]
      have hlhs_cdf : v₁ / 2 = F₁.measure.real (Iic (v₁ / 2)) := by
        rw [← cdf_eq_real, F₁.cdf_eq hb_half]; rfl
      nth_rw 1 [hlhs_cdf]
      have hae01 : ∀ᵐ y ∂F₁.measure, y ∈ Icc (0 : ℝ) 1 := by
        rw [ae_iff]
        exact measure_mono_null (compl_subset_compl.mpr F₁.support_subset)
          F₁.measure.measure_compl_support
      rw [measureReal_def, measureReal_def]
      refine ENNReal.toReal_mono (measure_ne_top F₁.measure _) (measure_mono_ae ?_)
      filter_upwards [hae01] with y hy hy_le
      exact (hβ_noover y hy).trans (mem_Iic.mp hy_le)
    have hutil_half :
        (v₁ / 2) * (v₁ / 2) ≤
          PaperLib.FirstPriceAuction.interimUtility 2 F₁.measure β (v₁ / 2) v₁ := by
      rw [PaperLib.FirstPriceAuction.interimUtility_eq_sub_mul_interimWinProb]
      have : v₁ - v₁ / 2 = v₁ / 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hwin_half (by linarith)
    have hcomb : (v₁ / 2) * (v₁ / 2) - ε ≤ (v₁ - β v₁) * v₁ := by linarith
    rw [← mul_le_mul_iff_of_pos_right hv₁_pos]
    have hrhs : ((3 / 4 : ℝ) * v₁ + ε / v₁) * v₁ = (3 / 4 : ℝ) * v₁ ^ 2 + ε := by
      field_simp [hv₁_pos.ne']
    nlinarith [hcomb]
  -- Now compare `F₁` and `F₂(ξ)` for every `ξ ∈ (0, δ)`:
  have hfor_xi : ∀ ξ ∈ Ioo (0 : ℝ) δ,
      (1 / 4 : ℝ) * (v₁ ^ 2 / (ξ + ε * (v₁ + 1))) - 1 / (v₁ + 1) ≤ 1 / (δ - ξ) := by
    intro ξ ⟨hξ0, hξδ⟩
    let F₂ := perturbedCDF v₁ δ ξ hv₁_pos.le hv₂_le hξ0 hξδ
    have hF₂_strict : StrictMonoOn F₂ (Icc (0 : ℝ) 1) :=
      strictMonoOn_perturbedCDF hv₁_pos.le hv₂_le hξ0 hξδ
    have hsupp₂ : F₂.measure.support = Icc (0 : ℝ) 1 :=
      support_eq_Icc_of_strictMonoOn F₂ hF₂_strict
    have horacle_eq : ∀ q ∈ rawQueries, oracleOf F₁ q = oracleOf F₂ q := fun q hq ↦
      (perturbedCDF_of_not_mem_Ioo hv₁_pos.le hv₂_le hξ0 hξδ
        (hunhit _ (List.mem_map_of_mem hq))).symm
    have hβ_eq : runCDFOracle (oracleOf F₂) prog = β :=
      (runCDFOracle_eq_of_eq_on_cdfQueries prog horacle_eq).symm
    obtain ⟨_, _, _, hβ_bne₂⟩ := hcorrect F₂ hF₂_strict
    change IsSymmetricApproxBNE 2 F₂.measure ContinuousBidSpace ε
      (runCDFOracle (oracleOf F₂) prog) at hβ_bne₂
    rw [hβ_eq] at hβ_bne₂
    set w := v₁ + δ - ξ
    have hw_gt : v₁ < w := by dsimp [w]; linarith
    have hw_mem : w ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by dsimp [w]; linarith⟩
    have hβ_w_mem : β w ∈ ContinuousBidSpace := hβ_bne₁.1 w hw_mem
    have hβ_v₁_mem : β v₁ ∈ ContinuousBidSpace := hβ_bne₁.1 v₁ hv₁_mem
    -- Equilibrium inequality under F₁ at true value `v₁` deviating to `β w` (L650):
    have hineq1 := hβ_bne₁.2 v₁ (hsupp₁ ▸ hv₁_mem) (β w) hβ_w_mem
    rw [hutil_at_bid F₁ w hw_mem v₁, hutil_at_bid F₁ v₁ hv₁_mem v₁] at hineq1
    have hF₁_w : F₁ w = w := rfl
    have hF₁_v₁ : F₁ v₁ = v₁ := rfl
    rw [hF₁_w, hF₁_v₁] at hineq1
    -- Equilibrium inequality under F₂ at true value `w` deviating to `β v₁` (L652):
    have hineq2 := hβ_bne₂.2 w (hsupp₂ ▸ hw_mem) (β v₁) hβ_v₁_mem
    rw [hutil_at_bid F₂ v₁ hv₁_mem w, hutil_at_bid F₂ w hw_mem w] at hineq2
    have hF₂_v₁ : F₂ v₁ = v₁ :=
      perturbedCDF_of_not_mem_Ioo hv₁_pos.le hv₂_le hξ0 hξδ (fun h ↦ h.1.false)
    have hF₂_w : F₂ w = v₁ + ξ :=
      perturbedCDF_at_kink hv₁_pos.le hv₂_le hξ0 hξδ
    rw [hF₂_v₁, hF₂_w] at hineq2
    have hw_pos : 0 < w := hv₁_pos.trans hw_gt
    have hβw_upper : β w ≤ β v₁ + w * (ξ / v₁) + ε / v₁ := by
      have h2 : (v₁ + ξ) * β w ≤ v₁ * β v₁ + w * ξ + ε := by linarith
      have hlt_den : v₁ * β w ≤ (v₁ + ξ) * β w :=
        mul_le_mul_of_nonneg_right (by linarith) hβ_w_mem.1
      have hdiv : β w ≤ (v₁ * β v₁ + w * ξ + ε) / v₁ :=
        (le_div_iff₀ hv₁_pos).mpr (by linarith [hlt_den, h2])
      have hrhs : (v₁ * β v₁ + w * ξ + ε) / v₁ = β v₁ + w * (ξ / v₁) + ε / v₁ := by
        field_simp [hv₁_pos.ne']
      linarith
    have hβw_lower : (v₁ / w) * β v₁ + v₁ * ((δ - ξ) / w) - ε / w ≤ β w := by
      have h1 : v₁ * β v₁ + v₁ * (δ - ξ) - ε ≤ w * β w := by
        have hwv : w - v₁ = δ - ξ := by dsimp [w]; ring
        linarith [hwv]
      have hdiv : (v₁ * β v₁ + v₁ * (δ - ξ) - ε) / w ≤ β w :=
        (div_le_iff₀ hw_pos).mpr (by linarith [h1])
      have hlhs : (v₁ * β v₁ + v₁ * (δ - ξ) - ε) / w =
          (v₁ / w) * β v₁ + v₁ * ((δ - ξ) / w) - ε / w := by
        field_simp [hw_pos.ne']
      linarith
    have helim2 : (v₁ / w) * β v₁ + v₁ * ((δ - ξ) / w) - ε / w ≤
        β v₁ + w * (ξ / v₁) + ε / v₁ := hβw_lower.trans hβw_upper
    -- Multiply `helim2` by `w * v₁ > 0` (`w - v₁ = δ - ξ > 0`):
    have hmul_wv : v₁ ^ 2 * (δ - ξ) - (w ^ 2 * ξ + (v₁ + w) * ε) ≤
        (δ - ξ) * v₁ * β v₁ := by
      have hm := mul_le_mul_of_nonneg_left helim2 (mul_pos hw_pos hv₁_pos).le
      have hlhs_eq : w * v₁ * ((v₁ / w) * β v₁ + v₁ * ((δ - ξ) / w) - ε / w) =
          v₁ ^ 2 * β v₁ + v₁ ^ 2 * (δ - ξ) - v₁ * ε := by
        field_simp [hw_pos.ne']
      have hrhs_eq : w * v₁ * (β v₁ + w * (ξ / v₁) + ε / v₁) =
          w * v₁ * β v₁ + w ^ 2 * ξ + w * ε := by
        field_simp [hv₁_pos.ne']
      have hwv : w - v₁ = δ - ξ := by dsimp [w]; ring
      linarith [hwv]
    have hw_le1 : w ≤ 1 := hw_mem.2
    have hw2_le1 : w ^ 2 ≤ 1 := by nlinarith [hw_pos, hw_le1]
    have hmul_wv2 : v₁ ^ 2 * (δ - ξ) - (ξ + (1 + v₁) * ε) ≤ (δ - ξ) * v₁ * β v₁ := by
      nlinarith [hw_le1]
    -- Combine with `v₁ * β v₁ ≤ (3 / 4) * v₁ ^ 2 + ε` (from `hβ_upper`):
    have hvβ_upper : v₁ * β v₁ ≤ (3 / 4 : ℝ) * v₁ ^ 2 + ε := by
      have hm := mul_le_mul_of_nonneg_left hβ_upper hv₁_pos.le
      have hrhs : v₁ * ((3 / 4 : ℝ) * v₁ + ε / v₁) = (3 / 4 : ℝ) * v₁ ^ 2 + ε := by
        field_simp [hv₁_pos.ne']
      linarith
    have hδξ_pos : 0 < δ - ξ := sub_pos.mpr hξδ
    have hcomb_final : (1 / 4 : ℝ) * v₁ ^ 2 * (δ - ξ) ≤
        ξ + (1 + v₁) * ε + (δ - ξ) * ε := by
      nlinarith [mul_le_mul_of_nonneg_left hvβ_upper hδξ_pos.le]
    -- Divide by `(ξ + ε * (v₁ + 1)) * (δ - ξ) > 0`:
    have hden1_pos : 0 < ξ + ε * (v₁ + 1) := by positivity
    have hstep_div :
        (1 / 4 : ℝ) * (v₁ ^ 2 / (ξ + ε * (v₁ + 1))) - ε / (ξ + ε * (v₁ + 1)) ≤
          1 / (δ - ξ) := by
      have hdiv1 : ((1 / 4 : ℝ) * v₁ ^ 2 - ε) * (δ - ξ) / (ξ + ε * (v₁ + 1)) ≤ 1 := by
        rw [div_le_iff₀ hden1_pos]
        linarith
      have hdiv2 : ((1 / 4 : ℝ) * v₁ ^ 2 - ε) / (ξ + ε * (v₁ + 1)) ≤ 1 / (δ - ξ) := by
        rw [le_div_iff₀ hδξ_pos]
        linarith [show ((1 / 4 : ℝ) * v₁ ^ 2 - ε) / (ξ + ε * (v₁ + 1)) * (δ - ξ) =
          ((1 / 4 : ℝ) * v₁ ^ 2 - ε) * (δ - ξ) / (ξ + ε * (v₁ + 1)) by ring]
      linarith [show (1 / 4 : ℝ) * (v₁ ^ 2 / (ξ + ε * (v₁ + 1))) - ε / (ξ + ε * (v₁ + 1)) =
        ((1 / 4 : ℝ) * v₁ ^ 2 - ε) / (ξ + ε * (v₁ + 1)) by ring]
    have hfrac_le : ε / (ξ + ε * (v₁ + 1)) ≤ 1 / (v₁ + 1) := by
      rw [div_le_div_iff₀ hden1_pos (by linarith)]
      linarith
    linarith
  -- Pass to the limit `ξ → 0⁺` via `le_of_tendsto_of_tendsto`:
  have hlim_lhs : Tendsto
      (fun ξ : ℝ ↦ (1 / 4 : ℝ) * (v₁ ^ 2 / (ξ + ε * (v₁ + 1))) - 1 / (v₁ + 1))
      (𝓝[>] 0)
      (𝓝 ((1 / 4 : ℝ) * (v₁ ^ 2 / (0 + ε * (v₁ + 1))) - 1 / (v₁ + 1))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact ((continuousAt_const.mul (continuousAt_const.div
      (continuousAt_id.add continuousAt_const)
      (by dsimp; have : 0 < ε * (v₁ + 1) := mul_pos hε (by linarith); linarith))).sub
      continuousAt_const).tendsto
  have hlim_rhs : Tendsto (fun ξ : ℝ ↦ 1 / (δ - ξ)) (𝓝[>] 0) (𝓝 (1 / (δ - 0))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (by dsimp; rw [sub_zero]; exact hδ_pos.ne')).tendsto
  have hev : ∀ᶠ ξ in 𝓝[>] (0 : ℝ),
      (1 / 4 : ℝ) * (v₁ ^ 2 / (ξ + ε * (v₁ + 1))) - 1 / (v₁ + 1) ≤ 1 / (δ - ξ) := by
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ξ hξ
    exact hfor_xi ξ hξ
  have hlim_ineq := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev
  rw [zero_add, sub_zero] at hlim_ineq
  -- Lower-bound `(1 / 4) * (v₁ ^ 2 / (ε * (v₁ + 1))) - 1 / (v₁ + 1)` using `v₁ ≥ 2 / 3` (L697):
  have hmono_v1 : 1 / (15 * ε) - 3 / 5 ≤
      (1 / 4 : ℝ) * (v₁ ^ 2 / (ε * (v₁ + 1))) - 1 / (v₁ + 1) := by
    have hv1_sq : (4 / 15 : ℝ) ≤ v₁ ^ 2 / (v₁ + 1) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [hv₁_ge]
    have hv1_inv : 1 / (v₁ + 1) ≤ (3 / 5 : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      linarith [hv₁_ge]
    have h1 : 1 / (15 * ε) ≤ (1 / 4 : ℝ) * (v₁ ^ 2 / (ε * (v₁ + 1))) := by
      have heq_rhs : (1 / 4 : ℝ) * (v₁ ^ 2 / (ε * (v₁ + 1))) =
          (1 / (4 * ε)) * (v₁ ^ 2 / (v₁ + 1)) := by
        field_simp [hε.ne', (by linarith : v₁ + 1 ≠ 0)]
      have heq_lhs : (1 / (15 * ε) : ℝ) = (1 / (4 * ε)) * (4 / 15) := by field_simp [hε.ne']
      rw [heq_lhs, heq_rhs]
      exact mul_le_mul_of_nonneg_left hv1_sq (by positivity)
    linarith
  have hdelta_bound : 1 / (15 * ε) - 3 / 5 ≤ 3 * ((k + 1 : ℕ) : ℝ) := by
    have hinv_δ : 1 / δ = 3 * ((k + 1 : ℕ) : ℝ) := by
      dsimp [δ]
      rw [one_div_one_div]
    linarith
  push_cast at hdelta_bound
  have hdiv3 : (1 / (15 * ε) - 3 / 5) / 3 = 1 / (45 * ε) - 1 / 5 := by
    field_simp [hε.ne']
    ring
  linarith

-- Intended-domain joint non-vacuity check for Theorem 3.1 on a 3-bidder quadratic prior (`ε =
-- 1/4`).
theorem ccfpa_blackBox_upper_nonvacuous :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : NullSingletonClass μ),
      μ.support ⊆ Icc (0 : ℝ) 1 ∧
      IsMonotoneNoOverbiddingApproxBNE 3 μ ContinuousBidSpace (1 / 4)
        (ccfpaBlackBoxStrategy 3 (cdf μ) (1 / 4)) := by
  let F : ContinuousCDF :=
    { toFun := fun x ↦ x ^ 2
      zero_eq := by norm_num
      one_eq := by norm_num
      mono := fun x hx _ _ hxy ↦ pow_le_pow_left₀ hx.1 hxy 2
      cont := (continuous_pow 2).continuousOn }
  refine ⟨F.measure, inferInstance, inferInstance, F.support_subset, ?_⟩
  exact (ccfpa_blackBox_upper (n := 3) (by omega) F.support_subset (by norm_num)).2.1

end Papers.arxiv_2603_24317
