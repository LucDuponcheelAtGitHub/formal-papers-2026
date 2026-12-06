module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Liu, Alexander Schied, Zhenyu Shen,
   "Dynamic Lagrange Multipliers in a Non-concave Utility Framework", arXiv:2604.14924,
   https://arxiv.org/abs/2604.14924. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2604_14924.DualExpectationCalculus

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Section 6 Benchmark Utility: Legendre–Fenchel Transforms and Dual Expectations

Formalization of the Section 6 benchmark non-concave discontinuous utility
function, its explicit Legendre–Fenchel transforms (Eq. (6.1)), and its
closed-form Black–Scholes dual expectations and derivatives (Eq. (6.2), Eq. (6.3),
Eq. (6.4), Eq. (6.7)).

Note on upper semicontinuity at the jump point `x = 1`: in `main.tex`
(Section 6), the display defines `U(x) = 0` on `[0, 1]` and `log x + 1` on `(1, ∞)`. At `x = 1`,
`lim_{z ↓ 1} (log z + 1) = 1 > 0`, so the literal `[0, 1]`/`(1, ∞)` definition fails upper
semicontinuity (Assumption 1(iv)) and produces the non-open concavification gap
`(0, 1]`. Its upper semicontinuous hull `benchmarkUtility`, equal to `0` on `[0, 1)` and
`log x + 1` on `[1, ∞)`, remains non-concave and discontinuous at `1`, satisfies all three
assumptions of the paper (`IsAdmissibleUtility`, `HasEnvelopeInada`, `HasPolynomialDualGrowth`),
has open concavification gap `(0, 1)`, and yields identical `V`, `U^{**}`, `I`, `Λ`, and dual
expectations. Both `benchmarkUtility` and the literal formula `benchmarkUtilityLiteral` (with its
non-upper-semicontinuity counterexample and identical dual transforms) are formalized below.

## Main declarations

* `benchmarkUtility`: upper semicontinuous non-concave discontinuous utility on `[0, ∞)` (`0` on
  `[0, 1)`, `log x + 1` on `[1, ∞)`), with `effDom_benchmarkUtility`,
  `not_concaveOn_benchmarkUtility`, `not_continuousAt_benchmarkUtility_one`,
  `isAdmissibleUtility_benchmarkUtility`, `hasEnvelopeInada_benchmarkUtility`, and
  `hasPolynomialDualGrowth_benchmarkUtility`.
* `utilityConjReal_benchmarkUtility`, `concaveEnvReal_benchmarkUtility`,
  `conjPoint_benchmarkUtility`, `conjDualPoint_benchmarkUtility`,
  `concavificationGap_benchmarkUtility`: explicit Section 6 Legendre–Fenchel formulas.
* `benchmarkUtilityLiteral`, `not_upperSemicontinuous_benchmarkUtilityLiteral`,
  `not_isAdmissibleUtility_benchmarkUtilityLiteral`, `concavificationGap_benchmarkUtilityLiteral`,
  `utilityConj_benchmarkUtilityLiteral_eq`, `concaveEnv_benchmarkUtilityLiteral_eq`:
  exact comparison with the literal `[0, 1]`/`(1, ∞)` formula at `x = 1`.
* `benchmarkD`, `hasDerivAt_benchmarkD`, `dualExpectation_benchmarkUtility`,
  `hasDerivAt_dualExpectation_benchmarkUtility`, `expectedUtilityConj_benchmarkUtility`,
  `expectedConcaveEnv_benchmarkUtility`, `expectedRealVal_benchmarkUtility`,
  `hasDerivAt_expectedUtilityConj_benchmarkUtility`,
  `hasDerivAt_expectedConcaveEnv_benchmarkUtility`: closed-form Black–Scholes dual expectations
  and derivatives for every non-degenerate `BlackScholesMarket d`.

## Source correspondence

* Section 6: `benchmarkUtility`, `benchmarkUtilityLiteral`,
  `isAdmissibleUtility_benchmarkUtility`, `hasEnvelopeInada_benchmarkUtility`,
  `hasPolynomialDualGrowth_benchmarkUtility`.
* Eq. (6.1): `utilityConjReal_benchmarkUtility`,
  `concaveEnvReal_benchmarkUtility`, `conjPoint_benchmarkUtility`,
  `conjDualPoint_benchmarkUtility`.
* Eq. (6.2), Eq. (6.3), Eq. (6.4), Eq. (6.7):
  `benchmarkD`, `dualExpectation_benchmarkUtility`, `hasDerivAt_dualExpectation_benchmarkUtility`,
  `expectedUtilityConj_benchmarkUtility`, `expectedConcaveEnv_benchmarkUtility`,
  `hasDerivAt_expectedUtilityConj_benchmarkUtility`,
  `hasDerivAt_expectedConcaveEnv_benchmarkUtility`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_14924

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped NNReal

/-! ### 1. Benchmark Non-Concave Discontinuous Utility and Admissibility -/

section BenchmarkUtilityDef

/-- Upper semicontinuous Section 6 benchmark utility on `[0, ∞)`: `⊥` on `(-∞, 0)`, `0` on
`[0, 1)`, and `log x + 1` on `[1, ∞)`. -/
def benchmarkUtility (x : ℝ) : EReal :=
  if x < 0 then ⊥
  else if x < 1 then (0 : EReal)
  else ((Real.log x + 1 : ℝ) : EReal)

theorem benchmarkUtility_def (x : ℝ) :
    benchmarkUtility x =
      if x < 0 then ⊥
      else if x < 1 then (0 : EReal)
      else ((Real.log x + 1 : ℝ) : EReal) := by rfl

theorem benchmarkUtility_of_neg {x : ℝ} (hx : x < 0) :
    benchmarkUtility x = ⊥ := by
  simp [benchmarkUtility_def, hx]

theorem benchmarkUtility_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    benchmarkUtility x = (0 : EReal) := by
  simp [benchmarkUtility_def, not_lt.mpr hx.1, hx.2]

theorem benchmarkUtility_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    benchmarkUtility x = ((Real.log x + 1 : ℝ) : EReal) := by
  have h0 : ¬ x < 0 := not_lt.mpr (by linarith)
  have h1 : ¬ x < 1 := not_lt.mpr hx
  simp [benchmarkUtility_def, h0, h1]

theorem benchmarkUtility_of_one_lt {x : ℝ} (hx : 1 < x) :
    benchmarkUtility x = ((Real.log x + 1 : ℝ) : EReal) :=
  benchmarkUtility_of_one_le hx.le

theorem realVal_benchmarkUtility_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    realVal benchmarkUtility x = 0 := by
  rw [realVal_def, benchmarkUtility_of_mem_Ico hx]
  exact EReal.toReal_zero

theorem realVal_benchmarkUtility_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    realVal benchmarkUtility x = Real.log x + 1 := by
  rw [realVal_def, benchmarkUtility_of_one_le hx]
  exact EReal.toReal_coe _

theorem effDom_benchmarkUtility : effDom benchmarkUtility = Set.Ici 0 := by
  ext x
  simp only [mem_effDom_iff, Set.mem_Ici, benchmarkUtility_def]
  split_ifs with h0 h1
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun hx ↦ absurd h0 (not_lt.mpr hx)⟩
  · exact ⟨fun _ ↦ not_lt.mp h0, fun _ ↦ EReal.bot_lt_coe 0⟩
  · exact ⟨fun _ ↦ not_lt.mp h0, fun _ ↦ EReal.bot_lt_coe _⟩

/-- `benchmarkUtility` is genuinely non-concave on `[0, ∞)`. -/
theorem not_concaveOn_benchmarkUtility :
    ¬ ConcaveOn ℝ (Set.Ici (0 : ℝ)) (realVal benchmarkUtility) := by
  intro hconc
  have hmid := hconc.2 (show (0 : ℝ) ∈ Set.Ici 0 by simp) (show (1 : ℝ) ∈ Set.Ici 0 by simp)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h0 : realVal benchmarkUtility 0 = 0 :=
    realVal_benchmarkUtility_of_mem_Ico ⟨le_rfl, zero_lt_one⟩
  have h1 : realVal benchmarkUtility 1 = 1 := by
    rw [realVal_benchmarkUtility_of_one_le le_rfl, Real.log_one, zero_add]
  have hhalf : realVal benchmarkUtility (1 / 2) = 0 :=
    realVal_benchmarkUtility_of_mem_Ico ⟨by norm_num, by norm_num⟩
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 1 = 1 / 2 by norm_num, h0, h1, hhalf] at hmid
  norm_num at hmid

/-- `benchmarkUtility` is genuinely discontinuous at `x = 1`. -/
theorem not_continuousAt_benchmarkUtility_one :
    ¬ ContinuousAt (realVal benchmarkUtility) 1 := by
  intro hcont
  have h1 : realVal benchmarkUtility 1 = 1 := by
    rw [realVal_benchmarkUtility_of_one_le le_rfl, Real.log_one, zero_add]
  have hmem : realVal benchmarkUtility ⁻¹' Set.Ioi (1 / 2 : ℝ) ∈ 𝓝 (1 : ℝ) :=
    hcont.preimage_mem_nhds (Ioi_mem_nhds (by rw [h1]; norm_num))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let z : ℝ := 1 - min (ε / 2) (1 / 2)
  have hz_mem : z ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · dsimp only [z]; linarith [min_le_right (ε / 2) (1 / 2)]
    · dsimp only [z]; linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 2)]
  have hz_ball : z ∈ Metric.ball (1 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hpos : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
    have hsub : z - 1 = -min (ε / 2) (1 / 2) := by dsimp only [z]; ring
    rw [hsub, abs_neg, abs_of_pos hpos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hgt : (1 / 2 : ℝ) < realVal benchmarkUtility z := hball hz_ball
  rw [realVal_benchmarkUtility_of_mem_Ico hz_mem] at hgt
  norm_num at hgt

private lemma hasDerivAt_realVal_benchmarkUtility_of_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (realVal benchmarkUtility) 0 x := by
  refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
  exact realVal_benchmarkUtility_of_mem_Ico ⟨hz.1.le, hz.2⟩

private lemma hasDerivAt_realVal_benchmarkUtility_of_one_lt {x : ℝ} (hx : 1 < x) :
    HasDerivAt (realVal benchmarkUtility) x⁻¹ x := by
  have hx0 : x ≠ 0 := by linarith
  have hlog : HasDerivAt (fun z : ℝ ↦ Real.log z + 1) x⁻¹ x := by
    simpa using (Real.hasDerivAt_log hx0).add_const (1 : ℝ)
  refine hlog.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with z (hz : 1 < z)
  exact realVal_benchmarkUtility_of_one_le hz.le

/-- `benchmarkUtility` satisfies Assumption 1 with left endpoint `L = 0`. -/
theorem isAdmissibleUtility_benchmarkUtility : IsAdmissibleUtility benchmarkUtility 0 := by
  have hne_top : ∀ x : ℝ, benchmarkUtility x ≠ ⊤ := fun x ↦ by
    rw [benchmarkUtility_def]
    split_ifs
    · exact bot_ne_top
    · exact EReal.coe_ne_top 0
    · exact EReal.coe_ne_top _
  refine ⟨Or.inl effDom_benchmarkUtility, hne_top, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨({0, 1} : Set ℝ), (Set.toFinite ({0, 1} : Set ℝ)).countable, ?_, ?_⟩
    · intro x ⟨hxdom, hxE⟩
      rw [effDom_benchmarkUtility, Set.mem_Ici] at hxdom
      have hx0 : x ≠ 0 := fun h ↦ hxE (by simp [h])
      have hx1 : x ≠ 1 := fun h ↦ hxE (by simp [h])
      rcases lt_or_gt_of_ne hx1 with hlt | hgt
      · exact (hasDerivAt_realVal_benchmarkUtility_of_Ioo
          ⟨lt_of_le_of_ne hxdom hx0.symm, hlt⟩).differentiableAt
      · exact (hasDerivAt_realVal_benchmarkUtility_of_one_lt hgt).differentiableAt
    · refine (tendsto_inv_atTop_zero.mono_left inf_le_left).congr' ?_
      filter_upwards [(eventually_gt_atTop (1 : ℝ)).filter_mono inf_le_left] with x hx
      exact (hasDerivAt_realVal_benchmarkUtility_of_one_lt hx).deriv.symm
  · intro x hx y hy hxy
    rw [effDom_benchmarkUtility, Set.mem_Ici] at hx hy
    rcases lt_or_ge x 1 with hx1 | hx1 <;> rcases lt_or_ge y 1 with hy1 | hy1
    · rw [realVal_benchmarkUtility_of_mem_Ico ⟨hx, hx1⟩,
        realVal_benchmarkUtility_of_mem_Ico ⟨hy, hy1⟩]
    · rw [realVal_benchmarkUtility_of_mem_Ico ⟨hx, hx1⟩,
        realVal_benchmarkUtility_of_one_le hy1]
      linarith [Real.log_nonneg hy1]
    · linarith
    · rw [realVal_benchmarkUtility_of_one_le hx1, realVal_benchmarkUtility_of_one_le hy1]
      exact add_le_add_left (Real.log_le_log (by linarith) hxy) 1
  · refine (Real.tendsto_log_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact (realVal_benchmarkUtility_of_one_le hx).symm
  · intro x c hxc
    rcases lt_or_ge x 0 with hx0 | hx0
    · filter_upwards [Iio_mem_nhds hx0] with z hz
      rwa [benchmarkUtility_of_neg hz, ← benchmarkUtility_of_neg hx0]
    · rcases lt_or_ge x 1 with hx1 | hx1
      · rw [benchmarkUtility_of_mem_Ico ⟨hx0, hx1⟩] at hxc
        filter_upwards [Iio_mem_nhds hx1] with z hz
        rcases lt_or_ge z 0 with hz0 | hz0
        · rw [benchmarkUtility_of_neg hz0]; exact bot_le.trans_lt hxc
        · rwa [benchmarkUtility_of_mem_Ico ⟨hz0, hz⟩]
      · have hcont : ContinuousAt (fun z : ℝ ↦ ((Real.log z + 1 : ℝ) : EReal)) x :=
          continuous_coe_real_ereal.continuousAt.comp
            ((Real.continuousAt_log (by linarith)).add continuousAt_const)
        rw [benchmarkUtility_of_one_le hx1] at hxc
        filter_upwards [hcont.preimage_mem_nhds (Iio_mem_nhds hxc)] with z hz
        rcases lt_or_ge z 0 with hz0 | hz0
        · rw [benchmarkUtility_of_neg hz0]; exact bot_le.trans_lt hxc
        · rcases lt_or_ge z 1 with hz1 | hz1
          · rw [benchmarkUtility_of_mem_Ico ⟨hz0, hz1⟩]
            have h01 : ((0 : ℝ) : EReal) < ((Real.log x + 1 : ℝ) : EReal) :=
              EReal.coe_lt_coe_iff.mpr (by linarith [Real.log_nonneg hx1])
            exact h01.trans hxc
          · rwa [benchmarkUtility_of_one_le hz1]
  · refine ⟨1, 1, fun x hx ↦ ?_⟩
    rw [effDom_benchmarkUtility, Set.mem_Ici] at hx
    rcases lt_or_ge x 1 with hx1 | hx1
    · rw [realVal_benchmarkUtility_of_mem_Ico ⟨hx, hx1⟩]; linarith
    · rw [realVal_benchmarkUtility_of_one_le hx1]
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < x)]

end BenchmarkUtilityDef

/-! ### 2. Explicit Legendre–Fenchel Transforms (Eq. (6.1)) -/

section BenchmarkLegendreFenchel

private lemma log_add_one_sub_mul_le_neg_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x + 1 - x * y ≤ -Real.log y := by
  have h := Real.log_le_sub_one_of_pos (mul_pos hx hy)
  rw [Real.log_mul hx.ne' hy.ne'] at h
  linarith

theorem utilityConj_benchmarkUtility {y : ℝ} (hy : 0 < y) :
    utilityConj benchmarkUtility y =
      ((if y < 1 then -Real.log y else 0 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [utilityConj_le_iff]
    intro x hx
    rw [effDom_benchmarkUtility, Set.mem_Ici] at hx
    rcases lt_or_ge x 1 with hx1 | hx1
    · rw [benchmarkUtility_of_mem_Ico ⟨hx, hx1⟩, ← EReal.coe_zero, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      split_ifs with hy1
      · have hlog : 0 < -Real.log y := neg_pos.mpr (Real.log_neg hy hy1)
        nlinarith
      · nlinarith
    · rw [benchmarkUtility_of_one_le hx1, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      split_ifs with hy1
      · exact log_add_one_sub_mul_le_neg_log (by linarith) hy
      · have hyge : 1 ≤ y := not_lt.mp hy1
        have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
        nlinarith
  · split_ifs with hy1
    · have hinv_gt : 1 < y⁻¹ := one_lt_inv₀ hy |>.mpr hy1
      have hdom : y⁻¹ ∈ effDom benchmarkUtility := by
        rw [effDom_benchmarkUtility, Set.mem_Ici]; linarith
      have hle := sub_le_utilityConj hdom y
      rw [benchmarkUtility_of_one_le hinv_gt.le, ← EReal.coe_sub, Real.log_inv,
        inv_mul_cancel₀ hy.ne', add_sub_cancel_right] at hle
      exact hle
    · have hdom : (0 : ℝ) ∈ effDom benchmarkUtility := by
        rw [effDom_benchmarkUtility, Set.mem_Ici]
      have hle := sub_le_utilityConj hdom y
      rw [benchmarkUtility_of_mem_Ico ⟨le_rfl, zero_lt_one⟩, zero_mul, ← EReal.coe_zero,
        ← EReal.coe_sub, sub_zero] at hle
      exact hle

/-- Explicit Legendre–Fenchel conjugate `V(y)` of `benchmarkUtility`
(Eq. (6.1)). -/
theorem utilityConjReal_benchmarkUtility {y : ℝ} (hy : 0 < y) :
    utilityConjReal benchmarkUtility y = if y < 1 then -Real.log y else 0 := by
  rw [utilityConjReal_def, utilityConj_benchmarkUtility hy, EReal.toReal_coe]

theorem concaveEnv_benchmarkUtility {x : ℝ} (hx : 0 ≤ x) :
    concaveEnv benchmarkUtility x =
      ((if x ≤ 1 then x else Real.log x + 1 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · split_ifs with hx1
    · have hle := biInf_le
        (fun y ↦ utilityConj benchmarkUtility y + ((x * y : ℝ) : EReal))
        (Set.mem_Ioi.mpr zero_lt_one)
      rw [← concaveEnv_def, utilityConj_benchmarkUtility zero_lt_one] at hle
      simpa using hle
    · have hxgt : 1 < x := not_le.mp hx1
      have hinv_pos : 0 < x⁻¹ := inv_pos.mpr (by linarith)
      have hinv_lt : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hxgt
      have hle := biInf_le
        (fun y ↦ utilityConj benchmarkUtility y + ((x * y : ℝ) : EReal))
        (Set.mem_Ioi.mpr hinv_pos)
      rw [← concaveEnv_def, utilityConj_benchmarkUtility hinv_pos] at hle
      simp only [hinv_lt, ↓reduceIte] at hle
      rw [← EReal.coe_add, Real.log_inv, neg_neg, mul_inv_cancel₀ (by linarith)] at hle
      exact hle
  · rw [concaveEnv_def]
    refine le_iInf fun y ↦ le_iInf fun hy ↦ ?_
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    rw [utilityConj_benchmarkUtility hy0, ← EReal.coe_add, EReal.coe_le_coe_iff]
    split_ifs with hx1 hy1 hy1
    · have hlog : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy0
      nlinarith
    · have hyge : 1 ≤ y := not_lt.mp hy1
      nlinarith
    · have hxgt : 1 < x := not_le.mp hx1
      linarith [log_add_one_sub_mul_le_neg_log (by linarith : (0 : ℝ) < x) hy0]
    · have hxgt : 1 < x := not_le.mp hx1
      have hyge : 1 ≤ y := not_lt.mp hy1
      have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
      nlinarith

/-- Explicit concave envelope `U^{**}(x)` of `benchmarkUtility`
(Eq. (6.1)). -/
theorem concaveEnvReal_benchmarkUtility {x : ℝ} (hx : 0 ≤ x) :
    concaveEnvReal benchmarkUtility x = if x ≤ 1 then x else Real.log x + 1 := by
  rw [concaveEnvReal_def, concaveEnv_benchmarkUtility hx, EReal.toReal_coe]

/-- Explicit right-hand derivative `(U^{**})'_+(x)` of `benchmarkUtility` on `(0, ∞)`. -/
theorem concaveEnvRightDeriv_benchmarkUtility {x : ℝ} (hx : 0 < x) :
    concaveEnvRightDeriv benchmarkUtility x = if x ≤ 1 then 1 else x⁻¹ := by
  rw [concaveEnvRightDeriv_def]
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · simp only [hx1.le, ↓reduceIte]
    have hev : concaveEnvReal benchmarkUtility =ᶠ[𝓝[>] x] fun z ↦ z := by
      filter_upwards [Ioo_mem_nhdsGT hx1] with z hz
      rw [concaveEnvReal_benchmarkUtility (hx.trans hz.1).le]
      simp only [hz.2.le, ↓reduceIte]
    have hid : HasDerivWithinAt (fun z : ℝ ↦ z) 1 (Set.Ioi x) x :=
      (hasDerivAt_id x).hasDerivWithinAt
    exact (hid.congr_of_eventuallyEq hev
      (by rw [concaveEnvReal_benchmarkUtility hx.le]; simp only [hx1.le, ↓reduceIte])).derivWithin
      (uniqueDiffWithinAt_Ioi x)
  · simp only [le_refl, ↓reduceIte]
    have hev : concaveEnvReal benchmarkUtility =ᶠ[𝓝[>] (1 : ℝ)] fun z ↦ Real.log z + 1 := by
      filter_upwards [self_mem_nhdsWithin] with z (hz : 1 < z)
      rw [concaveEnvReal_benchmarkUtility (by linarith)]
      simp only [not_le.mpr hz, ↓reduceIte]
    have hlog : HasDerivWithinAt (fun z : ℝ ↦ Real.log z + 1) 1 (Set.Ioi 1) 1 := by
      simpa using ((Real.hasDerivAt_log one_ne_zero).add_const (1 : ℝ)).hasDerivWithinAt
    have h1 : concaveEnvReal benchmarkUtility 1 = Real.log 1 + 1 := by
      rw [concaveEnvReal_benchmarkUtility zero_le_one]
      simp only [le_refl, ↓reduceIte, Real.log_one, zero_add]
    exact (hlog.congr_of_eventuallyEq hev h1).derivWithin (uniqueDiffWithinAt_Ioi 1)
  · simp only [not_le.mpr hx1, ↓reduceIte]
    have hev : concaveEnvReal benchmarkUtility =ᶠ[𝓝[>] x] fun z ↦ Real.log z + 1 := by
      filter_upwards [self_mem_nhdsWithin] with z (hz : x < z)
      rw [concaveEnvReal_benchmarkUtility (by linarith)]
      simp only [not_le.mpr (hx1.trans hz), ↓reduceIte]
    have hlog : HasDerivWithinAt (fun z : ℝ ↦ Real.log z + 1) x⁻¹ (Set.Ioi x) x := by
      simpa using ((Real.hasDerivAt_log hx.ne').add_const (1 : ℝ)).hasDerivWithinAt
    have hxval : concaveEnvReal benchmarkUtility x = Real.log x + 1 := by
      rw [concaveEnvReal_benchmarkUtility hx.le]
      simp only [not_le.mpr hx1, ↓reduceIte]
    exact (hlog.congr_of_eventuallyEq hev hxval).derivWithin (uniqueDiffWithinAt_Ioi x)

/-- Explicit extended-real right-hand slope of `benchmarkUtility` on `[0, ∞)`. -/
theorem concaveEnvRightSlope_benchmarkUtility {x : ℝ} (hx : 0 ≤ x) :
    concaveEnvRightSlope benchmarkUtility x = ((if x ≤ 1 then 1 else x⁻¹ : ℝ) : EReal) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp only [zero_le_one, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · rw [concaveEnvRightSlope_def]
      refine iSup_le fun z ↦ iSup_le fun hz ↦ EReal.coe_le_coe_iff.mpr ?_
      have hz0 : 0 < z := Set.mem_Ioi.mp hz
      rw [concaveEnvReal_benchmarkUtility hz0.le, concaveEnvReal_benchmarkUtility le_rfl]
      simp only [zero_le_one, ↓reduceIte, sub_zero]
      split_ifs with hz1
      · rw [div_self hz0.ne']
      · rw [div_le_one hz0]
        linarith [Real.log_le_sub_one_of_pos hz0]
    · have hle := le_biSup
        (fun z ↦ (((concaveEnvReal benchmarkUtility z -
          concaveEnvReal benchmarkUtility 0) / (z - 0) : ℝ) : EReal))
        (Set.mem_Ioi.mpr zero_lt_one)
      rw [← concaveEnvRightSlope_def, concaveEnvReal_benchmarkUtility zero_le_one,
        concaveEnvReal_benchmarkUtility le_rfl] at hle
      simpa using hle
  · rw [concaveEnvRightSlope_eq_coe_rightDeriv isAdmissibleUtility_benchmarkUtility hxpos,
      concaveEnvRightDeriv_benchmarkUtility hxpos]

/-- `benchmarkUtility` satisfies the envelope Inada condition (Assumption 2). -/
theorem hasEnvelopeInada_benchmarkUtility : HasEnvelopeInada benchmarkUtility 0 := by
  refine HasEnvelopeInada.of_tendsto_atTop isAdmissibleUtility_benchmarkUtility ?_
  refine tendsto_inv_atTop_zero.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [concaveEnvRightDeriv_benchmarkUtility (by linarith)]
  simp only [not_le.mpr hx, ↓reduceIte]

/-- Explicit conjugate point `I(y)` of `benchmarkUtility` (Eq. (6.1)). -/
theorem conjPoint_benchmarkUtility {y : ℝ} (hy : 0 < y) :
    conjPoint benchmarkUtility y = if y < 1 then y⁻¹ else 0 := by
  have hU := isAdmissibleUtility_benchmarkUtility
  have hInada := hasEnvelopeInada_benchmarkUtility
  split_ifs with hy1
  · have hinv_pos : 0 < y⁻¹ := inv_pos.mpr hy
    have hinv_gt : 1 < y⁻¹ := (one_lt_inv₀ hy).mpr hy1
    refine le_antisymm ?_ ?_
    · rw [conjPoint_le_iff hU hInada hy (by rw [effDom_benchmarkUtility]; exact hinv_pos.le),
        concaveEnvRightSlope_benchmarkUtility hinv_pos.le]
      simp only [not_le.mpr hinv_gt, ↓reduceIte, inv_inv, le_refl]
    · rw [conjPoint_def]
      refine le_csInf ?_ fun x ⟨hxdom, hxslope⟩ ↦ ?_
      · refine ⟨y⁻¹, by rw [effDom_benchmarkUtility]; exact hinv_pos.le, ?_⟩
        rw [concaveEnvRightSlope_benchmarkUtility hinv_pos.le]
        simp only [not_le.mpr hinv_gt, ↓reduceIte, inv_inv, le_refl]
      · rw [effDom_benchmarkUtility, Set.mem_Ici] at hxdom
        rw [concaveEnvRightSlope_benchmarkUtility hxdom, EReal.coe_le_coe_iff] at hxslope
        split_ifs at hxslope with hx1
        · linarith
        · have hxpos : 0 < x := by linarith [not_le.mp hx1]
          exact (inv_le_comm₀ hxpos hy).mp hxslope
  · refine le_antisymm ?_ (L_le_conjPoint hU hInada hy)
    rw [conjPoint_le_iff hU hInada hy (by rw [effDom_benchmarkUtility]; exact le_rfl),
      concaveEnvRightSlope_benchmarkUtility le_rfl]
    simp only [zero_le_one, ↓reduceIte, EReal.coe_le_coe_iff]
    exact not_lt.mp hy1

/-- Explicit conjugate dual point `Λ(x)` of `benchmarkUtility`
(Eq. (6.1)). -/
theorem conjDualPoint_benchmarkUtility {x : ℝ} (hx : 0 ≤ x) :
    conjDualPoint benchmarkUtility x = if x ≤ 1 then 1 else x⁻¹ := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp only [zero_le_one, ↓reduceIte]
    rw [conjDualPoint_def]
    have hset : {y ∈ Set.Ioi (0 : ℝ) | utilityConj benchmarkUtility y +
        ((0 * y : ℝ) : EReal) ≤ concaveEnv benchmarkUtility 0} = Set.Ici 1 := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Ici, zero_mul, EReal.coe_zero, add_zero,
        concaveEnv_benchmarkUtility le_rfl, zero_le_one, ↓reduceIte]
      constructor
      · rintro ⟨hy0, hle⟩
        rw [utilityConj_benchmarkUtility hy0, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
        by_contra hy1
        have hlt : y < 1 := not_le.mp hy1
        simp only [hlt, ↓reduceIte] at hle
        linarith [Real.log_neg hy0 hlt]
      · intro hy1
        have hy0 : 0 < y := by linarith
        refine ⟨hy0, ?_⟩
        rw [utilityConj_benchmarkUtility hy0]
        simp only [not_lt.mpr hy1, ↓reduceIte, EReal.coe_zero, le_refl]
    rw [hset, csInf_Ici]
  · rw [conjDualPoint_eq_rightDeriv isAdmissibleUtility_benchmarkUtility
      hasEnvelopeInada_benchmarkUtility hxpos, concaveEnvRightDeriv_benchmarkUtility hxpos]

/-- `benchmarkUtility` satisfies polynomial dual growth (Assumption 3) with
`δ = 1`, `C₀ = 1`, `M = 1`. -/
theorem hasPolynomialDualGrowth_benchmarkUtility :
    HasPolynomialDualGrowth benchmarkUtility 0 := by
  rw [hasPolynomialDualGrowth_def]
  refine ⟨1, 1, 1, zero_lt_one, zero_lt_one, Nat.one_pos, ?_, ?_⟩
  · intro y hy
    rw [conjPoint_benchmarkUtility hy.1]
    simp [hy.2]
  · intro x hx
    rw [zero_add] at hx
    rw [concaveEnvReal_benchmarkUtility hx.1.le, sub_zero, one_mul]
    simp only [hx.2.le, ↓reduceIte, abs_of_pos hx.1, Nat.cast_one, zpow_neg_one]
    exact hx.2.le.trans ((one_le_inv₀ hx.1).mpr hx.2.le)

/-- The concavification gap of `benchmarkUtility` is the open interval `(0, 1)`. -/
theorem concavificationGap_benchmarkUtility :
    concavificationGap benchmarkUtility = Set.Ioo 0 1 := by
  ext x
  simp only [mem_concavificationGap_iff, Set.mem_Ioo]
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [benchmarkUtility_of_neg hx0,
      concaveEnv_eq_bot_of_lt isAdmissibleUtility_benchmarkUtility hx0]
    simp [hx0.not_gt]
  · rcases lt_or_ge x 1 with hx1 | hx1
    · rw [benchmarkUtility_of_mem_Ico ⟨hx0, hx1⟩, concaveEnv_benchmarkUtility hx0]
      simp only [hx1.le, ↓reduceIte, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      exact ⟨fun h ↦ ⟨h, hx1⟩, fun h ↦ h.1⟩
    · rw [benchmarkUtility_of_one_le hx1, concaveEnv_benchmarkUtility hx0]
      split_ifs with hle
      · have hx_eq : x = 1 := le_antisymm hle hx1
        subst hx_eq
        simp [Real.log_one]
      · simp [not_lt.mpr hx1]

end BenchmarkLegendreFenchel

/-! ### 3. Comparison with the Literal Section 6 Display at `x = 1` -/

section BenchmarkUtilityLiteral

/-- The literal Section 6 display assigning `0` on `[0, 1]` and `log x + 1` on `(1, ∞)`. -/
def benchmarkUtilityLiteral (x : ℝ) : EReal :=
  if x < 0 then ⊥
  else if x ≤ 1 then (0 : EReal)
  else ((Real.log x + 1 : ℝ) : EReal)

theorem benchmarkUtilityLiteral_def (x : ℝ) :
    benchmarkUtilityLiteral x =
      if x < 0 then ⊥
      else if x ≤ 1 then (0 : EReal)
      else ((Real.log x + 1 : ℝ) : EReal) := by rfl

theorem effDom_benchmarkUtilityLiteral : effDom benchmarkUtilityLiteral = Set.Ici 0 := by
  ext x
  simp only [mem_effDom_iff, Set.mem_Ici, benchmarkUtilityLiteral_def]
  split_ifs with h0 h1
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun hx ↦ absurd h0 (not_lt.mpr hx)⟩
  · exact ⟨fun _ ↦ not_lt.mp h0, fun _ ↦ EReal.bot_lt_coe 0⟩
  · exact ⟨fun _ ↦ not_lt.mp h0, fun _ ↦ EReal.bot_lt_coe _⟩

/-- The literal `[0, 1]`/`(1, ∞)` definition fails upper semicontinuity at `x = 1`. -/
theorem not_upperSemicontinuous_benchmarkUtilityLiteral :
    ¬ UpperSemicontinuous benchmarkUtilityLiteral := by
  intro husc
  have hlt : benchmarkUtilityLiteral 1 < ((1 / 2 : ℝ) : EReal) := by
    have h1 : benchmarkUtilityLiteral 1 = (0 : EReal) := by
      simp [benchmarkUtilityLiteral_def]
    rw [h1, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    norm_num
  have hmem := (husc.isOpen_preimage ((1 / 2 : ℝ) : EReal)).mem_nhds hlt
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let z : ℝ := 1 + ε / 2
  have hz_ball : z ∈ Metric.ball (1 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, show z - 1 = ε / 2 by dsimp only [z]; ring,
      abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hz_lt : benchmarkUtilityLiteral z < ((1 / 2 : ℝ) : EReal) := hball hz_ball
  have hz_gt : 1 < z := by dsimp only [z]; linarith
  have hz_val : benchmarkUtilityLiteral z = ((Real.log z + 1 : ℝ) : EReal) := by
    simp [benchmarkUtilityLiteral_def, not_lt.mpr (by linarith : (0 : ℝ) ≤ z), not_le.mpr hz_gt]
  rw [hz_val, EReal.coe_lt_coe_iff] at hz_lt
  linarith [Real.log_pos hz_gt]

/-- Consequently, the literal `[0, 1]`/`(1, ∞)` definition violates Assumption 1
(specifically upper semicontinuity at `x = 1`). -/
theorem not_isAdmissibleUtility_benchmarkUtilityLiteral :
    ¬ IsAdmissibleUtility benchmarkUtilityLiteral 0 :=
  fun h ↦ not_upperSemicontinuous_benchmarkUtilityLiteral h.upperSemicontinuous

/-- `benchmarkUtilityLiteral` and `benchmarkUtility` have the exact same Legendre–Fenchel
conjugate `V(y)` for every `y : ℝ`. -/
theorem utilityConj_benchmarkUtilityLiteral_eq (y : ℝ) :
    utilityConj benchmarkUtilityLiteral y = utilityConj benchmarkUtility y := by
  have hle : utilityConj benchmarkUtilityLiteral y ≤ utilityConj benchmarkUtility y := by
    rw [utilityConj_le_iff]
    intro x hx
    rw [effDom_benchmarkUtilityLiteral] at hx
    have hx' : x ∈ effDom benchmarkUtility := by rwa [effDom_benchmarkUtility]
    refine (EReal.sub_le_sub ?_ le_rfl).trans (sub_le_utilityConj hx' y)
    rw [benchmarkUtilityLiteral_def, benchmarkUtility_def]
    rcases lt_or_ge x 0 with hx0 | hx0
    · simp only [hx0, ↓reduceIte, le_refl]
    · rcases lt_or_ge x 1 with hx1 | hx1
      · simp only [not_lt.mpr hx0, hx1.le, hx1, ↓reduceIte, le_refl]
      · rcases eq_or_lt_of_le hx1 with rfl | hxgt
        · simp only [show ¬ ((1 : ℝ) < 0) by norm_num, le_refl, lt_irrefl, ↓reduceIte,
            Real.log_one, zero_add]
          exact EReal.coe_le_coe_iff.mpr zero_le_one
        · simp only [not_lt.mpr hx0, not_le.mpr hxgt, not_lt.mpr hx1, ↓reduceIte, le_refl]
  refine le_antisymm hle ?_
  rcases le_or_gt y 0 with hy0 | hy0
  · refine le_of_le_of_eq le_top ?_
    symm
    rw [EReal.eq_top_iff_forall_lt]
    intro M
    let x : ℝ := Real.exp (max M 1)
    have hx_gt : 1 < x := Real.one_lt_exp_iff.mpr (by linarith [le_max_right M 1])
    have hxdom : x ∈ effDom benchmarkUtilityLiteral := by
      rw [effDom_benchmarkUtilityLiteral, Set.mem_Ici]; linarith
    have hsub := sub_le_utilityConj hxdom y
    have hval : benchmarkUtilityLiteral x = ((Real.log x + 1 : ℝ) : EReal) := by
      simp [benchmarkUtilityLiteral_def, not_lt.mpr (by linarith : (0 : ℝ) ≤ x), not_le.mpr hx_gt]
    rw [hval, ← EReal.coe_sub] at hsub
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) hsub
    have hlog : Real.log x = max M 1 := Real.log_exp _
    have hxy : x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hy0
    linarith [le_max_left M 1]
  · rw [utilityConj_benchmarkUtility hy0]
    split_ifs with hy1
    · have hinv_gt : 1 < y⁻¹ := (one_lt_inv₀ hy0).mpr hy1
      have hdom : y⁻¹ ∈ effDom benchmarkUtilityLiteral := by
        rw [effDom_benchmarkUtilityLiteral, Set.mem_Ici]; linarith
      have hsub := sub_le_utilityConj hdom y
      have hval : benchmarkUtilityLiteral y⁻¹ = ((Real.log y⁻¹ + 1 : ℝ) : EReal) := by
        simp [benchmarkUtilityLiteral_def, not_lt.mpr (by linarith : (0 : ℝ) ≤ y⁻¹),
          not_le.mpr hinv_gt]
      rw [hval, ← EReal.coe_sub, Real.log_inv, inv_mul_cancel₀ hy0.ne',
        add_sub_cancel_right] at hsub
      exact hsub
    · have hdom : (0 : ℝ) ∈ effDom benchmarkUtilityLiteral := by
        rw [effDom_benchmarkUtilityLiteral, Set.mem_Ici]
      have hsub := sub_le_utilityConj hdom y
      have hval : benchmarkUtilityLiteral 0 = (0 : EReal) := by
        simp [benchmarkUtilityLiteral_def]
      rw [hval, zero_mul, ← EReal.coe_zero, ← EReal.coe_sub, sub_zero] at hsub
      exact hsub

theorem concaveEnv_benchmarkUtilityLiteral_eq (x : ℝ) :
    concaveEnv benchmarkUtilityLiteral x = concaveEnv benchmarkUtility x := by
  simp only [concaveEnv_def, utilityConj_benchmarkUtilityLiteral_eq]

theorem conjPoint_benchmarkUtilityLiteral_eq (y : ℝ) :
    conjPoint benchmarkUtilityLiteral y = conjPoint benchmarkUtility y := by
  simp only [conjPoint_def, effDom_benchmarkUtilityLiteral, effDom_benchmarkUtility,
    concaveEnvRightSlope_def, concaveEnvReal_def, concaveEnv_benchmarkUtilityLiteral_eq]

theorem conjDualPoint_benchmarkUtilityLiteral_eq (x : ℝ) :
    conjDualPoint benchmarkUtilityLiteral x = conjDualPoint benchmarkUtility x := by
  simp only [conjDualPoint_def, utilityConj_benchmarkUtilityLiteral_eq,
    concaveEnv_benchmarkUtilityLiteral_eq]

/-- The concavification gap of `benchmarkUtilityLiteral` is `(0, 1]`, which is not open
(contrasting with Lemma 3.1(c)). -/
theorem concavificationGap_benchmarkUtilityLiteral :
    concavificationGap benchmarkUtilityLiteral = Set.Ioc 0 1 := by
  ext x
  simp only [mem_concavificationGap_iff, Set.mem_Ioc, concaveEnv_benchmarkUtilityLiteral_eq]
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hbot : benchmarkUtilityLiteral x = ⊥ := by simp [benchmarkUtilityLiteral_def, hx0]
    rw [hbot, concaveEnv_eq_bot_of_lt isAdmissibleUtility_benchmarkUtility hx0]
    simp [hx0.not_gt]
  · rcases le_or_gt x 1 with hx1 | hx1
    · have h0 : benchmarkUtilityLiteral x = (0 : EReal) := by
        simp [benchmarkUtilityLiteral_def, not_lt.mpr hx0, hx1]
      rw [h0, concaveEnv_benchmarkUtility hx0]
      simp only [hx1, ↓reduceIte, ← EReal.coe_zero, EReal.coe_lt_coe_iff, and_true]
    · have hval : benchmarkUtilityLiteral x = ((Real.log x + 1 : ℝ) : EReal) := by
        simp [benchmarkUtilityLiteral_def, not_lt.mpr hx0, not_le.mpr hx1]
      rw [hval, concaveEnv_benchmarkUtility hx0]
      simp [not_le.mpr hx1]

theorem not_isOpen_concavificationGap_benchmarkUtilityLiteral :
    ¬ IsOpen (concavificationGap benchmarkUtilityLiteral) := by
  rw [concavificationGap_benchmarkUtilityLiteral]
  intro hopen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 1 ⟨zero_lt_one, le_rfl⟩
  have hmem : 1 + ε / 2 ∈ Set.Ioc (0 : ℝ) 1 := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  linarith [hmem.2]

end BenchmarkUtilityLiteral

/-! ### 4. Explicit Black–Scholes Dual Expectations and Derivatives (`Section 6`) -/

section BenchmarkBlackScholes

variable {d : ℕ}

/-- Section 6 standardization argument `d(t, y) := d̂(t, y⁻¹)`. -/
def benchmarkD (M : BlackScholesMarket d) (t y : ℝ) : ℝ :=
  dHat M t y⁻¹

theorem benchmarkD_def (M : BlackScholesMarket d) (t y : ℝ) :
    benchmarkD M t y = dHat M t y⁻¹ := by rfl

theorem benchmarkD_eq (M : BlackScholesMarket d) (t y : ℝ) :
    benchmarkD M t y =
      -(1 / (‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t))) *
        (Real.log y⁻¹ + (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)) := by
  rw [benchmarkD_def M, dHat_def M]

/-- Derivative of `y ↦ d(t, y)` for `t < M.horizon` and `y > 0`. -/
theorem hasDerivAt_benchmarkD (M : BlackScholesMarket d) (hθ : M.marketPriceOfRisk ≠ 0)
    {t y : ℝ} (ht : t < M.horizon) (hy : 0 < y) :
    HasDerivAt (benchmarkD M t)
      (1 / (y * ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t))) y := by
  set σ : ℝ := ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t)
  have hσ : 0 < σ := mul_pos (norm_pos_iff.mpr hθ) (Real.sqrt_pos.mpr (sub_pos.mpr ht))
  have hlog : HasDerivAt (fun w : ℝ ↦ -(1 / σ) *
      (-Real.log w + (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)))
      (-(1 / σ) * (-y⁻¹)) y :=
    (((Real.hasDerivAt_log hy.ne').neg).add_const _).const_mul (-(1 / σ))
  have hcongr : benchmarkD M t = fun w : ℝ ↦ -(1 / σ) *
      (-Real.log w + (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)) := by
    ext w; simp [benchmarkD_eq, Real.log_inv, σ]
  refine (hlog.congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ congrFun hcongr w)).congr_deriv ?_
  simp only [σ]
  field_simp [hy.ne', (norm_pos_iff.mpr hθ).ne', (Real.sqrt_pos.mpr (sub_pos.mpr ht)).ne']

private def logPricingSigma (M : BlackScholesMarket d) (t : ℝ) : ℝ :=
  ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t)

private def logPricingMean (M : BlackScholesMarket d) (t : ℝ) : ℝ :=
  -(M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)

private def logPricingVar (M : BlackScholesMarket d) (t : ℝ) : ℝ≥0 :=
  Real.toNNReal ((logPricingSigma M t) ^ 2)

private lemma logPricingSigma_pos (M : BlackScholesMarket d) (hθ : M.marketPriceOfRisk ≠ 0)
    {t : ℝ} (ht : t < M.horizon) : 0 < logPricingSigma M t :=
  mul_pos (norm_pos_iff.mpr hθ) (Real.sqrt_pos.mpr (sub_pos.mpr ht))

private lemma logPricingVar_coe (M : BlackScholesMarket d) (t : ℝ) :
    (logPricingVar M t : ℝ) = (logPricingSigma M t) ^ 2 :=
  Real.coe_toNNReal _ (sq_nonneg _)

private lemma logPricingVar_ne_zero (M : BlackScholesMarket d) (hθ : M.marketPriceOfRisk ≠ 0)
    {t : ℝ} (ht : t < M.horizon) : logPricingVar M t ≠ 0 := fun hv0 ↦
  (logPricingSigma_pos M hθ ht).ne'
    (sq_eq_zero_iff.mp (logPricingVar_coe M t ▸ congrArg NNReal.toReal hv0))

private lemma sqrt_logPricingVar (M : BlackScholesMarket d) (hθ : M.marketPriceOfRisk ≠ 0)
    {t : ℝ} (ht : t < M.horizon) :
    Real.sqrt (logPricingVar M t : ℝ) = logPricingSigma M t := by
  rw [logPricingVar_coe, Real.sqrt_sq (logPricingSigma_pos M hθ ht).le]

private lemma log_inv_sub_mean_div_sigma (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ} (ht : t < M.horizon) (y : ℝ) :
    (Real.log y⁻¹ - logPricingMean M t) / logPricingSigma M t = -benchmarkD M t y := by
  have hσ := (logPricingSigma_pos M hθ ht).ne'
  rw [benchmarkD_eq, logPricingMean, logPricingSigma]
  field_simp [hσ]
  ring

private lemma pricingRatioPDF_mul_exp_eq_gaussian (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ} (ht : t < M.horizon) (s : ℝ) :
    pricingRatioPDF M t (Real.exp s) * Real.exp s =
      gaussianPDFReal (logPricingMean M t) (logPricingVar M t) s := by
  have hσ := logPricingSigma_pos M hθ ht
  have hv_coe := logPricingVar_coe M t
  have hrt2 : Real.sqrt (2 * Real.pi * (logPricingSigma M t) ^ 2) =
      Real.sqrt (2 * Real.pi) * logPricingSigma M t := by
    rw [Real.sqrt_mul (mul_nonneg zero_le_two Real.pi_pos.le), Real.sqrt_sq hσ.le]
  have hdhat : dHat M t (Real.exp s) = -(s - logPricingMean M t) / logPricingSigma M t := by
    rw [dHat_def, Real.log_exp, logPricingMean, logPricingSigma]
    field_simp [hσ.ne']; ring
  rw [pricingRatioPDF_def, stdNormalPDF_def]
  simp only [Real.exp_pos, ↓reduceIte, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, hv_coe]
  have hmul_eq : Real.exp s * ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t) =
      Real.exp s * logPricingSigma M t := by rw [logPricingSigma]; ring
  rw [hmul_eq, hrt2, hdhat,
    show -((-(s - logPricingMean M t) / logPricingSigma M t) ^ 2) / 2 =
      -(s - logPricingMean M t) ^ 2 / (2 * (logPricingSigma M t) ^ 2) by field_simp [hσ.ne']]
  field_simp [hσ.ne', (Real.exp_pos s).ne']

private lemma integral_Iio_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    ∫ s in Set.Iio a, gaussianPDFReal m v s =
      stdNormalCDF ((a - m) / Real.sqrt (v : ℝ)) := by
  rw [setIntegral_congr_set Iio_ae_eq_Iic,
    TauCeti.Probability.integral_Iic_gaussianPDFReal m hv a,
    ← TauCeti.Probability.cdf_gaussianReal_eq m hv a,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m hv a, stdNormalCDF_def]

private lemma integrable_sub_mul_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun s : ℝ ↦ (s - m) * gaussianPDFReal m v s) volume := by
  have hid : Integrable (fun s : ℝ ↦ s - m) (gaussianReal m v) :=
    ((memLp_id_gaussianReal' (μ := m) (v := v) 1 (by simp)).integrable le_rfl).sub
      (integrable_const m)
  have hsmul :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mp hid
  exact hsmul.congr (Eventually.of_forall fun s ↦ by simp [smul_eq_mul, mul_comm])

private lemma tendsto_gaussianPDFReal_atBot (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (gaussianPDFReal m v) atBot (𝓝 0) := by
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsub : Tendsto (fun s : ℝ ↦ -(s - m)) atBot atTop := by
    have h1 : Tendsto (fun s : ℝ ↦ s - m) atBot atBot := by
      simpa [sub_eq_add_neg] using
        tendsto_atBot_add_const_right (f := fun s : ℝ ↦ s) (l := atBot) (-m) tendsto_id
    exact tendsto_neg_atBot_atTop.comp h1
  have hsq : Tendsto (fun s : ℝ ↦ (s - m) ^ 2) atBot atTop := by
    have h := (tendsto_pow_atTop (two_ne_zero)).comp hsub
    exact h.congr fun s ↦ by dsimp only [Function.comp_def]; ring
  have hdiv : Tendsto (fun s : ℝ ↦ -((s - m) ^ 2) / (2 * (v : ℝ))) atBot atBot := by
    have h := (tendsto_neg_atTop_atBot.comp hsq).atBot_div_const (by positivity : (0 : ℝ) < 2 * v)
    exact h.congr fun s ↦ rfl
  have hexp : Tendsto (fun s : ℝ ↦ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
      Real.exp (-(s - m) ^ 2 / (2 * (v : ℝ)))) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hdiv).const_mul (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  exact hexp.congr fun s ↦ by rw [gaussianPDFReal_def]

private lemma integral_Iio_sub_mul_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    ∫ s in Set.Iio a, (s - m) * gaussianPDFReal m v s =
      -Real.sqrt (v : ℝ) * stdNormalPDF ((a - m) / Real.sqrt (v : ℝ)) := by
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hderiv : ∀ s ∈ Set.Iic a, HasDerivAt (fun x : ℝ ↦ -(v : ℝ) * gaussianPDFReal m v x)
      ((s - m) * gaussianPDFReal m v s) s := fun s _ ↦ by
    have hd := (TauCeti.Probability.hasDerivAt_gaussianPDFReal m v s).const_mul (-(v : ℝ))
    refine hd.congr_deriv ?_
    field_simp [hvpos.ne']
  have htend : Tendsto (fun x : ℝ ↦ -(v : ℝ) * gaussianPDFReal m v x) atBot (𝓝 0) := by
    simpa using (tendsto_gaussianPDFReal_atBot m hv).const_mul (-(v : ℝ))
  rw [setIntegral_congr_set Iio_ae_eq_Iic,
    MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hderiv
      (integrable_sub_mul_gaussianPDFReal m hv).integrableOn htend,
    sub_zero, TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one m v a,
    ← stdNormalPDF_def]
  have hrt_ne : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hvpos).ne'
  field_simp [hrt_ne]
  rw [Real.sq_sqrt hvpos.le]

/-- Closed-form Black–Scholes dual expectation `g(t, y)` (Eq. (6.3)). -/
theorem dualExpectation_benchmarkUtility (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ} (ht : t < M.horizon) (hy : 0 < y) :
    dualExpectation M benchmarkUtility t y = y⁻¹ * (1 - stdNormalCDF (benchmarkD M t y)) := by
  rw [dualExpectation_def, ← integral_comp_exp]
  have heq : (fun s : ℝ ↦ Real.exp s •
      (conjPoint benchmarkUtility (y * Real.exp s) * weightedPricingRatioPDF M t (Real.exp s))) =
      fun s : ℝ ↦ y⁻¹ * (Set.Iio (Real.log y⁻¹)).indicator
        (gaussianPDFReal (logPricingMean M t) (logPricingVar M t)) s := by
    ext s
    rw [smul_eq_mul, conjPoint_benchmarkUtility (mul_pos hy (Real.exp_pos s)),
      weightedPricingRatioPDF_def]
    have hiff : y * Real.exp s < 1 ↔ s < Real.log y⁻¹ := by
      rw [← lt_div_iff₀' hy, one_div, ← Real.lt_log_iff_exp_lt (inv_pos.mpr hy)]
    by_cases hs : y * Real.exp s < 1
    · have hs' : s ∈ Set.Iio (Real.log y⁻¹) := hiff.mp hs
      simp only [hs, ↓reduceIte, Set.indicator_of_mem hs']
      rw [show Real.exp s * ((y * Real.exp s)⁻¹ * (Real.exp s * pricingRatioPDF M t (Real.exp s))) =
            y⁻¹ * (pricingRatioPDF M t (Real.exp s) * Real.exp s) by
            field_simp [hy.ne', (Real.exp_pos s).ne'],
        pricingRatioPDF_mul_exp_eq_gaussian M hθ ht s]
    · have hs' : s ∉ Set.Iio (Real.log y⁻¹) := fun h ↦ hs (hiff.mpr h)
      simp only [hs, ↓reduceIte, Set.indicator_of_notMem hs', zero_mul, mul_zero]
  rw [heq, integral_const_mul, integral_indicator measurableSet_Iio,
    integral_Iio_gaussianPDFReal (logPricingMean M t) (logPricingVar_ne_zero M hθ ht)
      (Real.log y⁻¹),
    sqrt_logPricingVar M hθ ht, log_inv_sub_mean_div_sigma M hθ ht y,
    stdNormalCDF_def, TauCeti.Probability.cdf_gaussianReal_zero_one_neg, ← stdNormalCDF_def]

/-- Positivity of `g(t, y)` for `benchmarkUtility`. -/
theorem dualExpectation_benchmarkUtility_pos (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ} (ht : t < M.horizon) (hy : 0 < y) :
    0 < dualExpectation M benchmarkUtility t y := by
  rw [dualExpectation_benchmarkUtility M hθ ht hy, stdNormalCDF_def]
  exact mul_pos (inv_pos.mpr hy)
    (sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (benchmarkD M t y)))

/-- Explicit `y`-derivative of `dualExpectation M benchmarkUtility t` (Eq. (6.4)). -/
theorem hasDerivAt_dualExpectation_benchmarkUtility (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ} (ht : t < M.horizon) (hy : 0 < y) :
    HasDerivAt (dualExpectation M benchmarkUtility t)
      (-(y ^ 2)⁻¹ * (1 - stdNormalCDF (benchmarkD M t y) +
        stdNormalPDF (benchmarkD M t y) /
          (‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t)))) y := by
  have hd := hasDerivAt_benchmarkD M hθ ht hy
  have hcdf : HasDerivAt (fun w : ℝ ↦ 1 - stdNormalCDF (benchmarkD M t w))
      (-(stdNormalPDF (benchmarkD M t y) *
        (1 / (y * ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t))))) y :=
    ((hasDerivAt_stdNormalCDF (benchmarkD M t y)).comp y hd).const_sub 1
  have hprod := (hasDerivAt_inv hy.ne').mul hcdf
  have hev : (fun w : ℝ ↦ w⁻¹ * (1 - stdNormalCDF (benchmarkD M t w))) =ᶠ[𝓝 y]
      dualExpectation M benchmarkUtility t := by
    filter_upwards [Ioi_mem_nhds hy] with w (hw : 0 < w)
    exact (dualExpectation_benchmarkUtility M hθ ht hw).symm
  refine (hprod.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hnorm : ‖M.marketPriceOfRisk‖ ≠ 0 := (norm_pos_iff.mpr hθ).ne'
  have hrt : Real.sqrt (M.horizon - t) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr ht)).ne'
  field_simp [hy.ne', hnorm, hrt]
  ring

/-- Strict negativity of `∂_y g(t, y)` for `benchmarkUtility`. -/
theorem deriv_dualExpectation_benchmarkUtility_neg (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ} (ht : t < M.horizon) (hy : 0 < y) :
    deriv (dualExpectation M benchmarkUtility t) y < 0 := by
  rw [(hasDerivAt_dualExpectation_benchmarkUtility M hθ ht hy).deriv]
  have h1 : 0 < 1 - stdNormalCDF (benchmarkD M t y) := by
    rw [stdNormalCDF_def]
    exact sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (benchmarkD M t y))
  have h2 : 0 < stdNormalPDF (benchmarkD M t y) /
      (‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t)) :=
    div_pos (stdNormalPDF_pos _) (logPricingSigma_pos M hθ ht)
  have h3 : 0 < (y ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hy)
  nlinarith

/-- Closed-form Black–Scholes expected conjugate `v(t, y) = 𝔼[V(y Z_{t,T})]` (Section 6). -/
theorem expectedUtilityConj_benchmarkUtility (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ} (ht : t < M.horizon) (hy : 0 < y) :
    expectedUtilityConj M benchmarkUtility t y =
      (1 - stdNormalCDF (benchmarkD M t y)) *
        (Real.log y⁻¹ + (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)) +
        ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t) * stdNormalPDF (benchmarkD M t y) := by
  set c : ℝ := Real.log y⁻¹ - logPricingMean M t
  have hv_ne := logPricingVar_ne_zero M hθ ht
  rw [expectedUtilityConj_def, ← integral_comp_exp]
  have heq : (fun s : ℝ ↦ Real.exp s •
      (utilityConjReal benchmarkUtility (y * Real.exp s) * pricingRatioPDF M t (Real.exp s))) =
      (Set.Iio (Real.log y⁻¹)).indicator
        (fun s : ℝ ↦ c * gaussianPDFReal (logPricingMean M t) (logPricingVar M t) s -
          (s - logPricingMean M t) *
            gaussianPDFReal (logPricingMean M t) (logPricingVar M t) s) := by
    ext s
    rw [smul_eq_mul, utilityConjReal_benchmarkUtility (mul_pos hy (Real.exp_pos s))]
    have hiff : y * Real.exp s < 1 ↔ s < Real.log y⁻¹ := by
      rw [← lt_div_iff₀' hy, one_div, ← Real.lt_log_iff_exp_lt (inv_pos.mpr hy)]
    by_cases hs : y * Real.exp s < 1
    · have hs' : s ∈ Set.Iio (Real.log y⁻¹) := hiff.mp hs
      simp only [hs, ↓reduceIte, Set.indicator_of_mem hs']
      rw [Real.log_mul hy.ne' (Real.exp_pos s).ne', Real.log_exp]
      have hmul : Real.exp s * (-(Real.log y + s) * pricingRatioPDF M t (Real.exp s)) =
          (-(Real.log y + s)) * (pricingRatioPDF M t (Real.exp s) * Real.exp s) := by ring
      rw [hmul, pricingRatioPDF_mul_exp_eq_gaussian M hθ ht s]
      simp only [c, Real.log_inv]
      ring
    · have hs' : s ∉ Set.Iio (Real.log y⁻¹) := fun h ↦ hs (hiff.mpr h)
      simp only [hs, ↓reduceIte, Set.indicator_of_notMem hs', zero_mul, mul_zero]
  have hint1 : IntegrableOn
      (fun s : ℝ ↦ c * gaussianPDFReal (logPricingMean M t) (logPricingVar M t) s)
      (Set.Iio (Real.log y⁻¹)) :=
    ((integrable_gaussianPDFReal (logPricingMean M t) (logPricingVar M t)).const_mul c).integrableOn
  have hint2 : IntegrableOn
      (fun s : ℝ ↦ (s - logPricingMean M t) *
        gaussianPDFReal (logPricingMean M t) (logPricingVar M t) s)
      (Set.Iio (Real.log y⁻¹)) :=
    (integrable_sub_mul_gaussianPDFReal (logPricingMean M t) hv_ne).integrableOn
  rw [heq, integral_indicator measurableSet_Iio, integral_sub hint1 hint2,
    integral_const_mul, integral_Iio_gaussianPDFReal (logPricingMean M t) hv_ne (Real.log y⁻¹),
    integral_Iio_sub_mul_gaussianPDFReal (logPricingMean M t) hv_ne (Real.log y⁻¹),
    sqrt_logPricingVar M hθ ht, log_inv_sub_mean_div_sigma M hθ ht y]
  have hcdf_neg : stdNormalCDF (-benchmarkD M t y) = 1 - stdNormalCDF (benchmarkD M t y) := by
    rw [stdNormalCDF_def, TauCeti.Probability.cdf_gaussianReal_zero_one_neg, ← stdNormalCDF_def]
  have hpdf_neg : stdNormalPDF (-benchmarkD M t y) = stdNormalPDF (benchmarkD M t y) := by
    rw [stdNormalPDF_def, TauCeti.Probability.gaussianPDFReal_zero_neg, ← stdNormalPDF_def]
  rw [hcdf_neg, hpdf_neg]
  simp only [c, logPricingMean, logPricingSigma]
  ring

/-- Closed-form Black–Scholes expected concave-envelope payoff `𝔼[U^{**}(I(y Z_{t,T}))]`
(Eq. (6.2) as a function of `y`). -/
theorem expectedConcaveEnv_benchmarkUtility (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ} (ht : t < M.horizon) (hy : 0 < y) :
    expectedConcaveEnv M benchmarkUtility t y =
      (1 - stdNormalCDF (benchmarkD M t y)) *
        (1 - Real.log y + (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)) +
        ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t) * stdNormalPDF (benchmarkD M t y) := by
  rw [expectedConcaveEnv_eq_expectedUtilityConj_add M isAdmissibleUtility_benchmarkUtility
      hasEnvelopeInada_benchmarkUtility hasPolynomialDualGrowth_benchmarkUtility hθ ht hy,
    expectedUtilityConj_benchmarkUtility M hθ ht hy,
    dualExpectation_benchmarkUtility M hθ ht hy, Real.log_inv]
  have hcancel : y * (y⁻¹ * (1 - stdNormalCDF (benchmarkD M t y))) =
      1 - stdNormalCDF (benchmarkD M t y) := by
    rw [← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul]
  rw [hcancel]
  ring

/-- Closed-form Black–Scholes expected primal payoff `𝔼[U(I(y Z_{t,T}))]` (Eq. (6.2)). -/
theorem expectedRealVal_benchmarkUtility (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ} (ht : t < M.horizon) (hy : 0 < y) :
    expectedRealVal M benchmarkUtility t y =
      (1 - stdNormalCDF (benchmarkD M t y)) *
        (1 - Real.log y + (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)) +
        ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t) * stdNormalPDF (benchmarkD M t y) := by
  rw [expectedRealVal_eq_expectedConcaveEnv M isAdmissibleUtility_benchmarkUtility
      hasEnvelopeInada_benchmarkUtility t hy,
    expectedConcaveEnv_benchmarkUtility M hθ ht hy]

/-- Explicit `y`-derivative of `v(t, y)` (Eq. (6.7)). -/
theorem hasDerivAt_expectedUtilityConj_benchmarkUtility (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ} (ht : t < M.horizon) (hy : 0 < y) :
    HasDerivAt (expectedUtilityConj M benchmarkUtility t)
      (-y⁻¹ * (1 - stdNormalCDF (benchmarkD M t y))) y := by
  set σ : ℝ := ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t)
  have hσ : 0 < σ := mul_pos (norm_pos_iff.mpr hθ) (Real.sqrt_pos.mpr (sub_pos.mpr ht))
  set μ0 : ℝ := (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)
  have hd := hasDerivAt_benchmarkD M hθ ht hy
  have h1 : HasDerivAt (fun w : ℝ ↦ 1 - stdNormalCDF (benchmarkD M t w))
      (-(stdNormalPDF (benchmarkD M t y) *
        (1 / (y * ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t))))) y :=
    ((hasDerivAt_stdNormalCDF (benchmarkD M t y)).comp y hd).const_sub 1
  have h2 : HasDerivAt (fun w : ℝ ↦ -Real.log w + μ0) (-y⁻¹) y :=
    ((Real.hasDerivAt_log hy.ne').neg).add_const μ0
  have hpdf_d : HasDerivAt stdNormalPDF (-(benchmarkD M t y) * stdNormalPDF (benchmarkD M t y))
      (benchmarkD M t y) := by
    have h := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (benchmarkD M t y)
    simpa [show stdNormalPDF = gaussianPDFReal 0 1 from funext stdNormalPDF_def] using h
  have h3 : HasDerivAt (fun w : ℝ ↦ σ * stdNormalPDF (benchmarkD M t w))
      (σ * ((-(benchmarkD M t y) * stdNormalPDF (benchmarkD M t y)) *
        (1 / (y * ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t))))) y :=
    (hpdf_d.comp y hd).const_mul σ
  have hsum := (h1.mul h2).add h3
  have hev : (fun w : ℝ ↦ (1 - stdNormalCDF (benchmarkD M t w)) * (-Real.log w + μ0) +
      σ * stdNormalPDF (benchmarkD M t w)) =ᶠ[𝓝 y]
      expectedUtilityConj M benchmarkUtility t := by
    filter_upwards [Ioi_mem_nhds hy] with w (hw : 0 < w)
    rw [expectedUtilityConj_benchmarkUtility M hθ ht hw, Real.log_inv]
  refine (hsum.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hmul_d : -Real.log y + μ0 = -σ * benchmarkD M t y := by
    rw [benchmarkD_eq, Real.log_inv]
    simp only [σ, μ0]
    field_simp [hσ.ne']
  rw [hmul_d]
  have hnorm : ‖M.marketPriceOfRisk‖ ≠ 0 := (norm_pos_iff.mpr hθ).ne'
  have hrt : Real.sqrt (M.horizon - t) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr ht)).ne'
  simp only [σ]
  field_simp [hy.ne', hnorm, hrt]
  ring

/-- Explicit `y`-derivative of `𝔼[U^{**}(I(y Z_{t,T}))]` matching Eq. (6.5). -/
theorem hasDerivAt_expectedConcaveEnv_benchmarkUtility (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ} (ht : t < M.horizon) (hy : 0 < y) :
    HasDerivAt (expectedConcaveEnv M benchmarkUtility t)
      (-y⁻¹ * (1 - stdNormalCDF (benchmarkD M t y) +
        stdNormalPDF (benchmarkD M t y) /
          (‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t)))) y := by
  have hd_u := hasDerivAt_expectedConcaveEnv_eq_mul_deriv_dualExpectation M
    isAdmissibleUtility_benchmarkUtility hasEnvelopeInada_benchmarkUtility
    hasPolynomialDualGrowth_benchmarkUtility hθ ht hy
  have hd_g := hasDerivAt_dualExpectation_benchmarkUtility M hθ ht hy
  refine hd_u.congr_deriv ?_
  rw [hd_g.deriv]
  field_simp [hy.ne']

theorem dualExpectation_benchmarkUtilityLiteral_eq (M : BlackScholesMarket d) (t y : ℝ) :
    dualExpectation M benchmarkUtilityLiteral t y = dualExpectation M benchmarkUtility t y := by
  simp only [dualExpectation_def M, conjPoint_benchmarkUtilityLiteral_eq]

theorem expectedConcaveEnv_benchmarkUtilityLiteral_eq (M : BlackScholesMarket d) (t y : ℝ) :
    expectedConcaveEnv M benchmarkUtilityLiteral t y =
      expectedConcaveEnv M benchmarkUtility t y := by
  simp only [expectedConcaveEnv_def M, concaveEnvReal_def, concaveEnv_benchmarkUtilityLiteral_eq,
    conjPoint_benchmarkUtilityLiteral_eq]

theorem expectedUtilityConj_benchmarkUtilityLiteral_eq (M : BlackScholesMarket d) (t y : ℝ) :
    expectedUtilityConj M benchmarkUtilityLiteral t y =
      expectedUtilityConj M benchmarkUtility t y := by
  simp only [expectedUtilityConj_def M, utilityConjReal_def,
    utilityConj_benchmarkUtilityLiteral_eq]

end BenchmarkBlackScholes

attribute [nolint defsWithUnderscore] benchmarkUtility benchmarkUtilityLiteral benchmarkD

end Papers.arxiv_2604_14924
