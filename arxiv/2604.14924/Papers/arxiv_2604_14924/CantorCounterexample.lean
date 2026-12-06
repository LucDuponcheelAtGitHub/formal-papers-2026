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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2604_14924.HeatKernelRegularity

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Cantor-Singular Utility Counterexample to Display Eq. (5.6)

This module constructs a `C¹` strictly concave utility function `cantorUtility` satisfying all
standing assumptions of `main.tex` (`arXiv:2604.14924v1`;
`IsAdmissibleUtility`, `HasEnvelopeInada`, `HasPolynomialDualGrowth`, with left endpoint `L = 0`)
whose inverse marginal
utility `conjPoint cantorUtility` is continuous everywhere on `(0, ∞)` (zero jumps) yet carries a
non-trivial singular-continuous (devil's staircase) component on `[1, 2]`.

Consequently, while Lemma 5.1
(`hasDerivAt_expectedConcaveEnv_eq_mul_deriv_dualExpectation`) holds unconditionally, the explicit
absolutely-continuous-plus-jump formula Eq. (5.6) fails strictly for
every non-degenerate `BlackScholesMarket d`, `t < M.horizon`, and `y > 0`: the jump sum vanishes
because `conjPoint cantorUtility` is continuous, the pointwise derivative equals `-(u ^ 2)⁻¹` a.e.,
and yet `\partial_y g(t, y) < -(y ^ 2)⁻¹ = \mathbb{E}[Z_{t,T}^2 I'(y Z_{t,T})]`.

## Main declarations

* `cantorApprox`, `cantorStaircase`: devil's staircase constructed as the uniform limit of
  piecewise-linear Cantor approximations, with `continuous_cantorStaircase`,
  `monotone_cantorStaircase`, `cantorStaircase_of_nonpos`, `cantorStaircase_of_one_le`,
  `cantorStaircase_div_three`, `cantorStaircase_eq_half`, `cantorStaircase_add_two_div_three`,
  `ae_hasDerivAt_cantorStaircase_zero`, and `ae_deriv_cantorStaircase_eq_zero`.
* `cantorInv`, `cantorSlope`, `cantorUtility`: `C¹` strictly concave utility with inverse marginal
  utility `cantorInv y = y⁻¹ + (1 - cantorStaircase (y - 1))`, satisfying
  `isAdmissibleUtility_cantorUtility`, `hasEnvelopeInada_cantorUtility`,
  `hasPolynomialDualGrowth_cantorUtility`, `concavificationGap_cantorUtility`,
  `image_concaveEnvRightDeriv_cantorUtility`, `conjPoint_cantorUtility`,
  `continuousOn_conjPoint_cantorUtility`, `ae_deriv_conjPoint_cantorUtility`, and
  `ae_derivWithin_Ioi_conjPoint_cantorUtility`.
* `integral_sq_mul_deriv_conjPoint_cantorUtility`,
  `deriv_dualExpectation_cantorUtility_lt_ac_integral`,
  `deriv_dualExpectation_cantorUtility_lt_rightDeriv_integral`: strict failure of the AC-plus-jump
  display Eq. (5.6) for every non-degenerate `BlackScholesMarket d`,
  `t < M.horizon`, and `y > 0`.

## Source correspondence

* Eq. (5.5), Eq. (5.6):
  counterexample to the omission of the singular-continuous component in the Lebesgue decomposition
  of `I'`. See `Papers/arxiv_2604_14924/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_14924

open Filter MeasureTheory Set Topology

/-! ### 1. Devil's Staircase (`cantorStaircase`) -/

section CantorStaircase

/-- The `n`-th piecewise-linear approximation to the Cantor–Lebesgue devil's staircase on `ℝ`,
extended by `0` on `(-∞, 0]` and `1` on `[1, ∞)`. -/
@[nolint defsWithUnderscore]
def cantorApprox : ℕ → ℝ → ℝ
  | 0, x => max 0 (min x 1)
  | n + 1, x =>
    if x ≤ 1 / 3 then cantorApprox n (3 * x) / 2
    else if x ≤ 2 / 3 then 1 / 2
    else (1 + cantorApprox n (3 * x - 2)) / 2

private lemma cantorApprox_of_nonpos : ∀ (n : ℕ) {x : ℝ}, x ≤ 0 → cantorApprox n x = 0
  | 0, x, hx => by
    simp only [cantorApprox]
    rw [min_eq_left (by linarith), max_eq_left hx]
  | n + 1, x, hx => by
    simp only [cantorApprox, show x ≤ 1 / 3 by linarith, ↓reduceIte]
    rw [cantorApprox_of_nonpos n (by linarith), zero_div]

private lemma cantorApprox_of_one_le : ∀ (n : ℕ) {x : ℝ}, 1 ≤ x → cantorApprox n x = 1
  | 0, x, hx => by
    simp only [cantorApprox]
    rw [min_eq_right hx, max_eq_right zero_le_one]
  | n + 1, x, hx => by
    have h1 : ¬ x ≤ 1 / 3 := by linarith
    have h2 : ¬ x ≤ 2 / 3 := by linarith
    simp only [cantorApprox, h1, h2, ↓reduceIte]
    rw [cantorApprox_of_one_le n (by linarith)]
    norm_num

private lemma cantorApprox_bounds : ∀ (n : ℕ) (x : ℝ), 0 ≤ cantorApprox n x ∧ cantorApprox n x ≤ 1
  | 0, x => by
    simp only [cantorApprox]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  | n + 1, x => by
    simp only [cantorApprox]
    split_ifs
    · have h := cantorApprox_bounds n (3 * x)
      exact ⟨by linarith, by linarith⟩
    · constructor <;> norm_num
    · have h := cantorApprox_bounds n (3 * x - 2)
      exact ⟨by linarith, by linarith⟩

private lemma monotone_cantorApprox : ∀ n : ℕ, Monotone (cantorApprox n)
  | 0 => fun _ _ hxy ↦ max_le_max_left 0 (min_le_min_right 1 hxy)
  | n + 1 => fun x y hxy ↦ by
    have ih := monotone_cantorApprox n
    have bx := cantorApprox_bounds n
    simp only [cantorApprox]
    split_ifs with hx1 hy1 hy2 hx2 hy1' hy2' hx2' hy1''
    · exact div_le_div_of_nonneg_right (ih (by linarith)) zero_le_two
    · linarith [(bx (3 * x)).2]
    · linarith [(bx (3 * x)).2, (bx (3 * y - 2)).1]
    · linarith
    · exact le_rfl
    · linarith [(bx (3 * y - 2)).1]
    · linarith
    · linarith
    · have := ih (show 3 * x - 2 ≤ 3 * y - 2 by linarith)
      linarith

private lemma continuous_cantorApprox : ∀ n : ℕ, Continuous (cantorApprox n)
  | 0 => continuous_const.max (continuous_id.min continuous_const)
  | n + 1 => by
    have ih := continuous_cantorApprox n
    have hright : Continuous (fun x : ℝ ↦
        if x ≤ 2 / 3 then (1 / 2 : ℝ) else (1 + cantorApprox n (3 * x - 2)) / 2) :=
      Continuous.if_le continuous_const
        ((continuous_const.add
          (ih.comp ((continuous_const.mul continuous_id).sub continuous_const))).div_const 2)
        continuous_id continuous_const fun a ha ↦ by
          have ha0 : 3 * a - 2 = 0 := by linarith
          rw [ha0, cantorApprox_of_nonpos n le_rfl]
          norm_num
    exact Continuous.if_le
      ((ih.comp (continuous_const.mul continuous_id)).div_const 2) hright
      continuous_id continuous_const fun a ha ↦ by
        have ha1 : 3 * a = 1 := by linarith
        have ha2 : a ≤ 2 / 3 := by linarith
        simp only [ha2, ↓reduceIte, ha1, cantorApprox_of_one_le n le_rfl]

private lemma cantorApprox_succ (n : ℕ) (x : ℝ) :
    cantorApprox (n + 1) x =
      if x ≤ 1 / 3 then cantorApprox n (3 * x) / 2
      else if x ≤ 2 / 3 then 1 / 2
      else (1 + cantorApprox n (3 * x - 2)) / 2 := by rfl

private lemma dist_cantorApprox_succ_le :
    ∀ (n : ℕ) (x : ℝ), dist (cantorApprox n x) (cantorApprox (n + 1) x) ≤ 2 / 2 / 2 ^ n
  | 0, x => by
    have b0 := cantorApprox_bounds 0 x
    have b1 := cantorApprox_bounds 1 x
    rw [Real.dist_eq, pow_zero, div_one, div_self two_ne_zero, abs_le]
    exact ⟨by linarith, by linarith⟩
  | n + 1, x => by
    have hpow : (2 : ℝ) / 2 / 2 ^ (n + 1) = (2 / 2 / 2 ^ n) / 2 := by
      rw [pow_succ]; ring
    rw [hpow, cantorApprox_succ n x, cantorApprox_succ (n + 1) x]
    split_ifs with h1 h2
    · have ih := dist_cantorApprox_succ_le n (3 * x)
      rw [Real.dist_eq] at ih ⊢
      have hsub : cantorApprox n (3 * x) / 2 - cantorApprox (n + 1) (3 * x) / 2 =
          (cantorApprox n (3 * x) - cantorApprox (n + 1) (3 * x)) / 2 := by ring
      rw [hsub, abs_div, abs_two]
      exact div_le_div_of_nonneg_right ih zero_le_two
    · rw [dist_self]; positivity
    · have ih := dist_cantorApprox_succ_le n (3 * x - 2)
      rw [Real.dist_eq] at ih ⊢
      have hsub : (1 + cantorApprox n (3 * x - 2)) / 2 -
          (1 + cantorApprox (n + 1) (3 * x - 2)) / 2 =
          (cantorApprox n (3 * x - 2) - cantorApprox (n + 1) (3 * x - 2)) / 2 := by ring
      rw [hsub, abs_div, abs_two]
      exact div_le_div_of_nonneg_right ih zero_le_two

/-- The Cantor–Lebesgue devil's staircase on `ℝ`, extended by `0` on `(-∞, 0]` and `1` on
`[1, ∞)`. -/
@[nolint defsWithUnderscore]
def cantorStaircase (x : ℝ) : ℝ :=
  limUnder atTop (fun n ↦ cantorApprox n x)

theorem cantorStaircase_def (x : ℝ) :
    cantorStaircase x = limUnder atTop (fun n ↦ cantorApprox n x) := by rfl

private lemma tendsto_cantorApprox (x : ℝ) :
    Tendsto (fun n ↦ cantorApprox n x) atTop (𝓝 (cantorStaircase x)) := by
  have hcauchy : CauchySeq (fun n ↦ cantorApprox n x) :=
    cauchySeq_of_le_geometric_two (fun n ↦ dist_cantorApprox_succ_le n x)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  rwa [cantorStaircase_def, hy.limUnder_eq]

private lemma tendstoUniformly_cantorApprox :
    TendstoUniformly cantorApprox cantorStaircase atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 : ℝ)
  filter_upwards [hlim (Iio_mem_nhds hε)] with n hn x
  have hd := dist_le_of_le_geometric_two_of_tendsto (fun k ↦ dist_cantorApprox_succ_le k x)
    (tendsto_cantorApprox x) n
  rw [dist_comm]
  have hpow : (2 : ℝ) / 2 ^ n = 2 * (1 / 2 : ℝ) ^ n := by rw [one_div_pow]; ring
  exact lt_of_le_of_lt (hd.trans_eq hpow) hn

theorem continuous_cantorStaircase : Continuous cantorStaircase :=
  tendstoUniformly_cantorApprox.continuous
    (Eventually.of_forall continuous_cantorApprox).frequently

theorem monotone_cantorStaircase : Monotone cantorStaircase := fun x y hxy ↦
  le_of_tendsto_of_tendsto (tendsto_cantorApprox x) (tendsto_cantorApprox y)
    (Eventually.of_forall fun n ↦ monotone_cantorApprox n hxy)

theorem cantorStaircase_of_nonpos {x : ℝ} (hx : x ≤ 0) : cantorStaircase x = 0 := by
  have h1 := tendsto_cantorApprox x
  have h2 : Tendsto (fun n ↦ cantorApprox n x) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦ (cantorApprox_of_nonpos n hx).symm
  exact tendsto_nhds_unique h1 h2

theorem cantorStaircase_of_one_le {x : ℝ} (hx : 1 ≤ x) : cantorStaircase x = 1 := by
  have h1 := tendsto_cantorApprox x
  have h2 : Tendsto (fun n ↦ cantorApprox n x) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n ↦ (cantorApprox_of_one_le n hx).symm
  exact tendsto_nhds_unique h1 h2

@[simp]
theorem cantorStaircase_zero : cantorStaircase 0 = 0 :=
  cantorStaircase_of_nonpos le_rfl

@[simp]
theorem cantorStaircase_one : cantorStaircase 1 = 1 :=
  cantorStaircase_of_one_le le_rfl

theorem cantorStaircase_nonneg (x : ℝ) : 0 ≤ cantorStaircase x :=
  ge_of_tendsto (tendsto_cantorApprox x)
    (Eventually.of_forall fun n ↦ (cantorApprox_bounds n x).1)

theorem cantorStaircase_le_one (x : ℝ) : cantorStaircase x ≤ 1 :=
  le_of_tendsto (tendsto_cantorApprox x)
    (Eventually.of_forall fun n ↦ (cantorApprox_bounds n x).2)

theorem cantorStaircase_of_le_third {x : ℝ} (hx : x ≤ 1 / 3) :
    cantorStaircase x = cantorStaircase (3 * x) / 2 := by
  have h1 : Tendsto (fun n ↦ cantorApprox (n + 1) x) atTop (𝓝 (cantorStaircase x)) :=
    (tendsto_cantorApprox x).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n ↦ cantorApprox n (3 * x) / 2) atTop (𝓝 (cantorStaircase (3 * x) / 2)) :=
    (tendsto_cantorApprox (3 * x)).div_const 2
  have heq : (fun n ↦ cantorApprox (n + 1) x) = fun n ↦ cantorApprox n (3 * x) / 2 := by
    ext n; simp only [cantorApprox_succ, hx, ↓reduceIte]
  exact tendsto_nhds_unique h1 (heq ▸ h2)

theorem cantorStaircase_div_three {x : ℝ} (hx : x ≤ 1) :
    cantorStaircase (x / 3) = cantorStaircase x / 2 := by
  rw [cantorStaircase_of_le_third (by linarith), show 3 * (x / 3) = x by ring]

theorem cantorStaircase_eq_half {x : ℝ} (hx1 : 1 / 3 ≤ x) (hx2 : x ≤ 2 / 3) :
    cantorStaircase x = 1 / 2 := by
  rcases eq_or_lt_of_le hx1 with rfl | hgt
  · rw [cantorStaircase_of_le_third le_rfl, show 3 * (1 / 3 : ℝ) = 1 by norm_num,
      cantorStaircase_one]
  · have h1 : Tendsto (fun n ↦ cantorApprox (n + 1) x) atTop (𝓝 (cantorStaircase x)) :=
      (tendsto_cantorApprox x).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n ↦ cantorApprox (n + 1) x) atTop (𝓝 (1 / 2 : ℝ)) :=
      tendsto_const_nhds.congr fun n ↦ by
        simp only [cantorApprox_succ, not_le.2 hgt, hx2, ↓reduceIte]
    exact tendsto_nhds_unique h1 h2

theorem cantorStaircase_of_two_thirds_le {x : ℝ} (hx : 2 / 3 ≤ x) :
    cantorStaircase x = (1 + cantorStaircase (3 * x - 2)) / 2 := by
  rcases eq_or_lt_of_le hx with rfl | hgt
  · rw [cantorStaircase_eq_half (by norm_num) le_rfl,
      show 3 * (2 / 3 : ℝ) - 2 = 0 by norm_num, cantorStaircase_zero]
    norm_num
  · have h1 : Tendsto (fun n ↦ cantorApprox (n + 1) x) atTop (𝓝 (cantorStaircase x)) :=
      (tendsto_cantorApprox x).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n ↦ (1 + cantorApprox n (3 * x - 2)) / 2) atTop
        (𝓝 ((1 + cantorStaircase (3 * x - 2)) / 2)) :=
      ((tendsto_cantorApprox (3 * x - 2)).const_add 1).div_const 2
    have heq : (fun n ↦ cantorApprox (n + 1) x) =
        fun n ↦ (1 + cantorApprox n (3 * x - 2)) / 2 := by
      ext n
      have h1' : ¬ x ≤ 1 / 3 := by linarith
      have h2' : ¬ x ≤ 2 / 3 := not_le.2 hgt
      simp only [cantorApprox_succ, h1', h2', ↓reduceIte]
    exact tendsto_nhds_unique h1 (heq ▸ h2)

theorem cantorStaircase_add_two_div_three {x : ℝ} (hx : 0 ≤ x) :
    cantorStaircase ((x + 2) / 3) = (1 + cantorStaircase x) / 2 := by
  rw [cantorStaircase_of_two_thirds_le (by linarith), show 3 * ((x + 2) / 3) - 2 = x by ring]

private def cantorStage : ℕ → Set ℝ
  | 0 => Set.Icc 0 1
  | n + 1 => ((3 : ℝ) * ·) ⁻¹' cantorStage n ∪ (fun x ↦ 3 * x - 2) ⁻¹' cantorStage n

private def cantorSet : Set ℝ := ⋂ n : ℕ, cantorStage n

private lemma zero_mem_cantorStage : ∀ n : ℕ, (0 : ℝ) ∈ cantorStage n
  | 0 => ⟨le_rfl, zero_le_one⟩
  | n + 1 => Or.inl (by simpa using zero_mem_cantorStage n)

private lemma one_mem_cantorStage : ∀ n : ℕ, (1 : ℝ) ∈ cantorStage n
  | 0 => ⟨zero_le_one, le_rfl⟩
  | n + 1 => Or.inr (by
      change (3 : ℝ) * 1 - 2 ∈ cantorStage n
      rw [show (3 : ℝ) * 1 - 2 = 1 by norm_num]
      exact one_mem_cantorStage n)

private lemma volume_cantorStage_le : ∀ n : ℕ, volume (cantorStage n) ≤ ((2 : ENNReal) / 3) ^ n
  | 0 => by
    simp only [cantorStage, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, pow_zero, le_rfl]
  | n + 1 => by
    have hpre1 : volume (((3 : ℝ) * ·) ⁻¹' cantorStage n) =
        ((1 : ENNReal) / 3) * volume (cantorStage n) := by
      rw [Real.volume_preimage_mul_left (by norm_num : (3 : ℝ) ≠ 0),
        abs_of_pos (by norm_num : (0 : ℝ) < 3⁻¹), inv_eq_one_div,
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat]
    have hpre2 : volume ((fun x : ℝ ↦ 3 * x - 2) ⁻¹' cantorStage n) =
        ((1 : ENNReal) / 3) * volume (cantorStage n) := by
      have heq : (fun x : ℝ ↦ 3 * x - 2) ⁻¹' cantorStage n =
          ((3 : ℝ) * ·) ⁻¹' ((fun u : ℝ ↦ u + (-2 : ℝ)) ⁻¹' cantorStage n) := by
        ext x; simp [sub_eq_add_neg]
      rw [heq, Real.volume_preimage_mul_left (by norm_num : (3 : ℝ) ≠ 0),
        measure_preimage_add_right, abs_of_pos (by norm_num : (0 : ℝ) < 3⁻¹), inv_eq_one_div,
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat]
    have hsum : ((1 : ENNReal) / 3) * volume (cantorStage n) +
        ((1 : ENNReal) / 3) * volume (cantorStage n) =
        ((2 : ENNReal) / 3) * volume (cantorStage n) := by
      rw [← add_mul, ← ENNReal.add_div, one_add_one_eq_two]
    calc volume (cantorStage (n + 1))
        ≤ volume (((3 : ℝ) * ·) ⁻¹' cantorStage n) +
            volume ((fun x : ℝ ↦ 3 * x - 2) ⁻¹' cantorStage n) := measure_union_le _ _
      _ = ((2 : ENNReal) / 3) * volume (cantorStage n) := by rw [hpre1, hpre2, hsum]
      _ ≤ ((2 : ENNReal) / 3) * ((2 : ENNReal) / 3) ^ n := by gcongr; exact volume_cantorStage_le n
      _ = ((2 : ENNReal) / 3) ^ (n + 1) := by rw [pow_succ']

private lemma volume_cantorSet : volume cantorSet = 0 := by
  have hlt1 : ((2 : ENNReal) / 3) < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
    norm_num
  have htend : Tendsto (fun n : ℕ ↦ ((2 : ENNReal) / 3) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1
  have hle : volume cantorSet ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall fun n ↦
      (measure_mono (Set.iInter_subset cantorStage n)).trans (volume_cantorStage_le n))
  exact le_antisymm hle zero_le

private lemma eventuallyEq_const_cantorStaircase_of_notMem :
    ∀ (n : ℕ) {x : ℝ}, x ∉ cantorStage n → ∃ c : ℝ, cantorStaircase =ᶠ[𝓝 x] fun _ ↦ c
  | 0, x, hx => by
    simp only [cantorStage, Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hlt | hgt
    · refine ⟨0, ?_⟩
      filter_upwards [Iio_mem_nhds hlt] with z hz
      exact cantorStaircase_of_nonpos hz.le
    · refine ⟨1, ?_⟩
      filter_upwards [Ioi_mem_nhds hgt] with z hz
      exact cantorStaircase_of_one_le hz.le
  | n + 1, x, hx => by
    have hnot1 : 3 * x ∉ cantorStage n := fun h ↦ hx (Or.inl h)
    have hnot2 : 3 * x - 2 ∉ cantorStage n := fun h ↦ hx (Or.inr h)
    have hne1 : x ≠ 1 / 3 := fun h ↦ hnot1 (by
      rw [h, show (3 : ℝ) * (1 / 3) = 1 by norm_num]; exact one_mem_cantorStage n)
    have hne2 : x ≠ 2 / 3 := fun h ↦ hnot2 (by
      rw [h, show (3 : ℝ) * (2 / 3) - 2 = 0 by norm_num]; exact zero_mem_cantorStage n)
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · obtain ⟨c, hc⟩ := eventuallyEq_const_cantorStaircase_of_notMem n hnot1
      refine ⟨c / 2, ?_⟩
      have hpull : ∀ᶠ z in 𝓝 x, cantorStaircase (3 * z) = c :=
        ((continuous_const.mul continuous_id).continuousAt.tendsto).eventually hc
      filter_upwards [Iio_mem_nhds hlt1, hpull] with z hz hcz
      rw [cantorStaircase_of_le_third hz.le, hcz]
    · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
      · refine ⟨1 / 2, ?_⟩
        filter_upwards [Ioo_mem_nhds hgt1 hlt2] with z hz
        exact cantorStaircase_eq_half hz.1.le hz.2.le
      · obtain ⟨c, hc⟩ := eventuallyEq_const_cantorStaircase_of_notMem n hnot2
        refine ⟨(1 + c) / 2, ?_⟩
        have hcont_aff : Continuous (fun z : ℝ ↦ 3 * z - 2) :=
          (continuous_const.mul continuous_id).sub continuous_const
        have hpull : ∀ᶠ z in 𝓝 x, cantorStaircase (3 * z - 2) = c :=
          (hcont_aff.continuousAt.tendsto).eventually hc
        filter_upwards [Ioi_mem_nhds hgt2, hpull] with z hz hcz
        rw [cantorStaircase_of_two_thirds_le hz.le, hcz]

private lemma hasDerivAt_cantorStaircase_of_notMem_cantorSet {x : ℝ} (hx : x ∉ cantorSet) :
    HasDerivAt cantorStaircase 0 x := by
  simp only [cantorSet, Set.mem_iInter, not_forall] at hx
  obtain ⟨n, hn⟩ := hx
  obtain ⟨c, hc⟩ := eventuallyEq_const_cantorStaircase_of_notMem n hn
  exact (hasDerivAt_const x c).congr_of_eventuallyEq hc

theorem ae_hasDerivAt_cantorStaircase_zero :
    ∀ᵐ x ∂volume, HasDerivAt cantorStaircase 0 x := by
  have hmem : ∀ᵐ x ∂volume, x ∉ cantorSet := by
    rw [ae_iff]
    have hset : {a : ℝ | ¬ a ∉ cantorSet} = cantorSet := by ext a; exact not_not
    rw [hset]
    exact volume_cantorSet
  exact hmem.mono fun _ hx ↦ hasDerivAt_cantorStaircase_of_notMem_cantorSet hx

theorem ae_deriv_cantorStaircase_eq_zero :
    ∀ᵐ x ∂volume, deriv cantorStaircase x = 0 :=
  ae_hasDerivAt_cantorStaircase_zero.mono fun _ h ↦ h.deriv

end CantorStaircase

/-! ### 2. Cantor-Singular `C¹` Strictly Concave Utility -/

section CantorUtility

/-- Continuous strictly decreasing candidate inverse marginal utility on `(0, ∞)` carrying a
singular-continuous devil's staircase component on `[1, 2]`. -/
@[nolint defsWithUnderscore]
def cantorInv (y : ℝ) : ℝ :=
  y⁻¹ + (1 - cantorStaircase (y - 1))

theorem cantorInv_def (y : ℝ) : cantorInv y = y⁻¹ + (1 - cantorStaircase (y - 1)) := by rfl

theorem continuousOn_cantorInv : ContinuousOn cantorInv (Set.Ioi 0) :=
  (continuousOn_id.inv₀ fun _ (hy : 0 < _) ↦ hy.ne').add
    (continuous_const.sub (continuous_cantorStaircase.comp
      (continuous_id.sub continuous_const))).continuousOn

theorem strictAntiOn_cantorInv : StrictAntiOn cantorInv (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have h1 : y₂⁻¹ < y₁⁻¹ := inv_strictAnti₀ hy₁ hlt
  have h2 : cantorStaircase (y₁ - 1) ≤ cantorStaircase (y₂ - 1) :=
    monotone_cantorStaircase (by linarith)
  simp only [cantorInv_def]; linarith

theorem inv_le_cantorInv {y : ℝ} : y⁻¹ ≤ cantorInv y := by
  simp only [cantorInv_def]; linarith [cantorStaircase_le_one (y - 1)]

theorem cantorInv_le_inv_add_one {y : ℝ} : cantorInv y ≤ y⁻¹ + 1 := by
  simp only [cantorInv_def]; linarith [cantorStaircase_nonneg (y - 1)]

theorem cantorInv_pos {y : ℝ} (hy : 0 < y) : 0 < cantorInv y :=
  lt_of_lt_of_le (inv_pos.2 hy) inv_le_cantorInv

theorem cantorInv_of_le_one {y : ℝ} (hy : y ≤ 1) : cantorInv y = y⁻¹ + 1 := by
  simp only [cantorInv_def, cantorStaircase_of_nonpos (show y - 1 ≤ 0 by linarith), sub_zero]

theorem cantorInv_of_two_le {y : ℝ} (hy : 2 ≤ y) : cantorInv y = y⁻¹ := by
  simp only [cantorInv_def, cantorStaircase_of_one_le (show 1 ≤ y - 1 by linarith), sub_self,
    add_zero]

/-- Marginal utility `cantorSlope = cantorInv⁻¹` on `(0, ∞)`. -/
@[nolint defsWithUnderscore]
def cantorSlope (x : ℝ) : ℝ :=
  sInf {y : ℝ | 0 < y ∧ cantorInv y ≤ x}

theorem cantorSlope_def (x : ℝ) : cantorSlope x = sInf {y : ℝ | 0 < y ∧ cantorInv y ≤ x} := by rfl

private lemma exists_cantorInv_eq {x : ℝ} (hx : 0 < x) :
    ∃ y ∈ Set.Icc x⁻¹ (3 * x⁻¹), cantorInv y = x := by
  have hle : x⁻¹ ≤ 3 * x⁻¹ := by
    have : 0 < x⁻¹ := inv_pos.2 hx; linarith
  have hcont : ContinuousOn cantorInv (Set.Icc x⁻¹ (3 * x⁻¹)) :=
    continuousOn_cantorInv.mono fun w hw ↦ lt_of_lt_of_le (inv_pos.2 hx) hw.1
  have hhi : x ≤ cantorInv x⁻¹ := by
    simpa only [inv_inv] using (inv_le_cantorInv (y := x⁻¹))
  have hlo : cantorInv (3 * x⁻¹) ≤ x := by
    rcases le_or_gt x (3 / 2) with hx1 | hx1
    · have h2 : 2 ≤ 3 * x⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hx]; linarith
      rw [cantorInv_of_two_le h2, mul_inv, inv_inv]
      linarith
    · have hbd := cantorInv_le_inv_add_one (y := 3 * x⁻¹)
      rw [mul_inv, inv_inv] at hbd
      linarith
  exact intermediate_value_Icc' hle hcont ⟨hlo, hhi⟩

private lemma cantorSlope_set_eq_Ici {x y₀ : ℝ} (hy₀ : 0 < y₀) (heq : cantorInv y₀ = x) :
    {y : ℝ | 0 < y ∧ cantorInv y ≤ x} = Set.Ici y₀ := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · rintro ⟨hy, hle⟩
    by_contra! hlt
    have := strictAntiOn_cantorInv hy hy₀ hlt
    linarith
  · intro hle
    exact ⟨lt_of_lt_of_le hy₀ hle,
      (strictAntiOn_cantorInv.antitoneOn hy₀ (lt_of_lt_of_le hy₀ hle) hle).trans_eq heq⟩

theorem cantorInv_cantorSlope {x : ℝ} (hx : 0 < x) : cantorInv (cantorSlope x) = x := by
  obtain ⟨y₀, hy₀mem, hy₀eq⟩ := exists_cantorInv_eq hx
  have hy₀ : 0 < y₀ := lt_of_lt_of_le (inv_pos.2 hx) hy₀mem.1
  rw [cantorSlope_def, cantorSlope_set_eq_Ici hy₀ hy₀eq, csInf_Ici, hy₀eq]

theorem inv_le_cantorSlope {x : ℝ} (hx : 0 < x) : x⁻¹ ≤ cantorSlope x := by
  obtain ⟨y₀, hy₀mem, hy₀eq⟩ := exists_cantorInv_eq hx
  have hy₀ : 0 < y₀ := lt_of_lt_of_le (inv_pos.2 hx) hy₀mem.1
  rw [cantorSlope_def, cantorSlope_set_eq_Ici hy₀ hy₀eq, csInf_Ici]
  exact hy₀mem.1

theorem cantorSlope_le_three_mul_inv {x : ℝ} (hx : 0 < x) : cantorSlope x ≤ 3 * x⁻¹ := by
  obtain ⟨y₀, hy₀mem, hy₀eq⟩ := exists_cantorInv_eq hx
  have hy₀ : 0 < y₀ := lt_of_lt_of_le (inv_pos.2 hx) hy₀mem.1
  rw [cantorSlope_def, cantorSlope_set_eq_Ici hy₀ hy₀eq, csInf_Ici]
  exact hy₀mem.2

theorem cantorSlope_pos {x : ℝ} (hx : 0 < x) : 0 < cantorSlope x :=
  lt_of_lt_of_le (inv_pos.2 hx) (inv_le_cantorSlope hx)

theorem cantorSlope_cantorInv {y : ℝ} (hy : 0 < y) : cantorSlope (cantorInv y) = y := by
  have hx : 0 < cantorInv y := cantorInv_pos hy
  exact strictAntiOn_cantorInv.injOn (cantorSlope_pos hx) hy (cantorInv_cantorSlope hx)

theorem strictAntiOn_cantorSlope : StrictAntiOn cantorSlope (Set.Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  by_contra! hle
  have h1 := strictAntiOn_cantorInv.antitoneOn (cantorSlope_pos hx₁) (cantorSlope_pos hx₂) hle
  rw [cantorInv_cantorSlope hx₁, cantorInv_cantorSlope hx₂] at h1
  linarith

theorem continuousOn_cantorSlope : ContinuousOn cantorSlope (Set.Ioi 0) := by
  intro x (hx : 0 < x)
  refine (Metric.continuousAt_iff.2 fun ε hε ↦ ?_).continuousWithinAt
  set y : ℝ := cantorSlope x
  have hy : 0 < y := cantorSlope_pos hx
  set y₁ : ℝ := max (y / 2) (y - ε)
  set y₂ : ℝ := y + ε
  have hy₁_pos : 0 < y₁ := lt_of_lt_of_le (half_pos hy) (le_max_left _ _)
  have hy₁_lt : y₁ < y := max_lt (half_lt_self hy) (by linarith)
  have hy₂_gt : y < y₂ := by dsimp only [y₂]; linarith
  have hx₁_lt : cantorInv y₂ < x := by
    rw [← cantorInv_cantorSlope hx]
    exact strictAntiOn_cantorInv hy (hy.trans hy₂_gt) hy₂_gt
  have hx₂_gt : x < cantorInv y₁ := by
    rw [← cantorInv_cantorSlope hx]
    exact strictAntiOn_cantorInv hy₁_pos hy hy₁_lt
  set δ : ℝ := min (x - cantorInv y₂) (cantorInv y₁ - x)
  refine ⟨δ, lt_min (sub_pos.2 hx₁_lt) (sub_pos.2 hx₂_gt), fun z hz ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hz ⊢
  have hz1 : cantorInv y₂ < z := by linarith [min_le_left (x - cantorInv y₂) (cantorInv y₁ - x)]
  have hz2 : z < cantorInv y₁ := by linarith [min_le_right (x - cantorInv y₂) (cantorInv y₁ - x)]
  have hz_pos : 0 < z := lt_trans (cantorInv_pos (hy.trans hy₂_gt)) hz1
  have hlo : y₁ < cantorSlope z := by
    rw [← cantorSlope_cantorInv hy₁_pos]
    exact strictAntiOn_cantorSlope hz_pos (cantorInv_pos hy₁_pos) hz2
  have hhi : cantorSlope z < y₂ := by
    rw [← cantorSlope_cantorInv (hy.trans hy₂_gt)]
    exact strictAntiOn_cantorSlope (cantorInv_pos (hy.trans hy₂_gt)) hz_pos hz1
  exact ⟨by linarith [le_max_right (y / 2) (y - ε)], by linarith⟩

theorem tendsto_cantorSlope_atTop : Tendsto cantorSlope atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (3 : ℝ)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (cantorSlope_pos hx).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact cantorSlope_le_three_mul_inv hx

theorem tendsto_cantorSlope_nhdsGT : Tendsto cantorSlope (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact inv_le_cantorSlope hx

/-- A `C¹` strictly concave utility function on `(0, ∞)` with marginal utility `cantorSlope`,
whose conjugate point `I = cantorInv` contains a Cantor singular-continuous component on `[1, 2]`.
-/
@[nolint defsWithUnderscore]
def cantorUtility (x : ℝ) : EReal :=
  if 0 < x then ((∫ u in (1 : ℝ)..x, cantorSlope u : ℝ) : EReal) else ⊥

theorem cantorUtility_def (x : ℝ) :
    cantorUtility x = if 0 < x then ((∫ u in (1 : ℝ)..x, cantorSlope u : ℝ) : EReal) else ⊥ :=
  by rfl

theorem effDom_cantorUtility : effDom cantorUtility = Set.Ioi 0 := by
  ext x
  simp only [mem_effDom_iff, Set.mem_Ioi, cantorUtility_def]
  split_ifs with hx
  · exact ⟨fun _ ↦ hx, fun _ ↦ EReal.bot_lt_coe _⟩
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h hx⟩

theorem realVal_cantorUtility_of_pos {x : ℝ} (hx : 0 < x) :
    realVal cantorUtility x = ∫ u in (1 : ℝ)..x, cantorSlope u := by
  simp [realVal_def, cantorUtility_def, hx]

private lemma intervalIntegrable_cantorSlope {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable cantorSlope volume a b := by
  refine (continuousOn_cantorSlope.mono ?_).intervalIntegrable
  intro u hu
  exact lt_of_lt_of_le (lt_min ha hb) hu.1

theorem hasDerivAt_realVal_cantorUtility {x : ℝ} (hx : 0 < x) :
    HasDerivAt (realVal cantorUtility) (cantorSlope x) x := by
  have hcont : ContinuousAt cantorSlope x :=
    continuousOn_cantorSlope.continuousAt (isOpen_Ioi.mem_nhds hx)
  have hmeas : StronglyMeasurableAtFilter cantorSlope (𝓝 x) volume :=
    continuousOn_cantorSlope.stronglyMeasurableAtFilter isOpen_Ioi x hx
  have hftc : HasDerivAt (fun z : ℝ ↦ ∫ u in (1 : ℝ)..z, cantorSlope u) (cantorSlope x) x :=
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_cantorSlope zero_lt_one hx)
      hmeas hcont
  refine hftc.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with z (hz : 0 < z)
  exact realVal_cantorUtility_of_pos hz

theorem strictConcaveOn_realVal_cantorUtility :
    StrictConcaveOn ℝ (Set.Ioi 0) (realVal cantorUtility) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_realVal_cantorUtility hx).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  intro x₁ hx₁ x₂ hx₂ hlt
  rw [(hasDerivAt_realVal_cantorUtility hx₁).deriv, (hasDerivAt_realVal_cantorUtility hx₂).deriv]
  exact strictAntiOn_cantorSlope hx₁ hx₂ hlt

private lemma intervalIntegrable_inv_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume a b := by
  refine (continuousOn_inv₀.mono fun u hu ↦ Set.mem_compl_singleton_iff.2 ?_).intervalIntegrable
  exact (lt_of_lt_of_le (lt_min ha hb) hu.1).ne'

private lemma log_le_realVal_cantorUtility_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ realVal cantorUtility x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [realVal_cantorUtility_of_pos hxpos]
  have hlog : Real.log x = ∫ u in (1 : ℝ)..x, u⁻¹ := by
    rw [integral_inv_of_pos zero_lt_one hxpos, div_one]
  rw [hlog]
  exact intervalIntegral.integral_mono_on hx (intervalIntegrable_inv_of_pos zero_lt_one hxpos)
    (intervalIntegrable_cantorSlope zero_lt_one hxpos) fun u hu ↦
      inv_le_cantorSlope (lt_of_lt_of_le zero_lt_one hu.1)

private lemma realVal_cantorUtility_le_three_mul_log_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    realVal cantorUtility x ≤ 3 * Real.log x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [realVal_cantorUtility_of_pos hxpos]
  have hlog : 3 * Real.log x = ∫ u in (1 : ℝ)..x, 3 * u⁻¹ := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one hxpos, div_one]
  rw [hlog]
  exact intervalIntegral.integral_mono_on hx (intervalIntegrable_cantorSlope zero_lt_one hxpos)
    ((intervalIntegrable_inv_of_pos zero_lt_one hxpos).const_mul 3) fun u hu ↦
      cantorSlope_le_three_mul_inv (lt_of_lt_of_le zero_lt_one hu.1)

private lemma three_mul_log_le_realVal_cantorUtility_of_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    3 * Real.log x ≤ realVal cantorUtility x := by
  rw [realVal_cantorUtility_of_pos hx0, intervalIntegral.integral_symm]
  have hlog : -3 * Real.log x = ∫ u in x..(1 : ℝ), 3 * u⁻¹ := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hx0 zero_lt_one,
      Real.log_div one_ne_zero hx0.ne', Real.log_one, zero_sub]
    ring
  have hle : ∫ u in x..(1 : ℝ), cantorSlope u ≤ ∫ u in x..(1 : ℝ), 3 * u⁻¹ :=
    intervalIntegral.integral_mono_on hx1 (intervalIntegrable_cantorSlope hx0 zero_lt_one)
      ((intervalIntegrable_inv_of_pos hx0 zero_lt_one).const_mul 3) fun u hu ↦
        cantorSlope_le_three_mul_inv (lt_of_lt_of_le hx0 hu.1)
  linarith

private lemma realVal_cantorUtility_le_log_of_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    realVal cantorUtility x ≤ Real.log x := by
  rw [realVal_cantorUtility_of_pos hx0, intervalIntegral.integral_symm]
  have hlog : -Real.log x = ∫ u in x..(1 : ℝ), u⁻¹ := by
    rw [integral_inv_of_pos hx0 zero_lt_one, Real.log_div one_ne_zero hx0.ne', Real.log_one,
      zero_sub]
  have hle : ∫ u in x..(1 : ℝ), u⁻¹ ≤ ∫ u in x..(1 : ℝ), cantorSlope u :=
    intervalIntegral.integral_mono_on hx1 (intervalIntegrable_inv_of_pos hx0 zero_lt_one)
      (intervalIntegrable_cantorSlope hx0 zero_lt_one) fun u hu ↦
        inv_le_cantorSlope (lt_of_lt_of_le hx0 hu.1)
  linarith

/-- `cantorUtility` satisfies Assumption 1 with open domain `(0, ∞)`. -/
theorem isAdmissibleUtility_cantorUtility : IsAdmissibleUtility cantorUtility 0 := by
  have hne_top : ∀ x : ℝ, cantorUtility x ≠ ⊤ := fun x ↦ by
    rw [cantorUtility_def]; split_ifs
    · exact EReal.coe_ne_top _
    · exact bot_ne_top
  refine ⟨Or.inr effDom_cantorUtility, hne_top, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨∅, Set.countable_empty, ?_, ?_⟩
    · intro x hx
      rw [effDom_cantorUtility, Set.sdiff_empty] at hx
      exact (hasDerivAt_realVal_cantorUtility hx).differentiableAt
    · refine (tendsto_cantorSlope_atTop.mono_left inf_le_left).congr' ?_
      filter_upwards [(eventually_gt_atTop (0 : ℝ)).filter_mono inf_le_left] with x hx
      exact (hasDerivAt_realVal_cantorUtility hx).deriv.symm
  · rw [effDom_cantorUtility]
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx ↦ (hasDerivAt_realVal_cantorUtility hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Ioi] at hx
        exact (hasDerivAt_realVal_cantorUtility hx).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_realVal_cantorUtility hx).deriv]
    exact (cantorSlope_pos hx).le
  · refine tendsto_atTop_mono' atTop ?_ Real.tendsto_log_atTop
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact log_le_realVal_cantorUtility_of_one_le hx
  · intro x c hxc
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · filter_upwards [Iio_mem_nhds hx] with z (hz : z < 0)
      simp only [cantorUtility_def, not_lt.2 hz.le, ↓reduceIte]
      simpa only [cantorUtility_def, not_lt.2 hx.le, ↓reduceIte] using hxc
    · simp only [cantorUtility_def, lt_irrefl, ↓reduceIte] at hxc
      cases c with
      | bot => exact absurd hxc (lt_irrefl _)
      | top => exact Eventually.of_forall fun z ↦ lt_top_iff_ne_top.2 (hne_top z)
      | coe r =>
        set δ : ℝ := min 1 (Real.exp (r - 1))
        have hδ : 0 < δ := lt_min zero_lt_one (Real.exp_pos _)
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ] with z hz
        rw [cantorUtility_def]
        split_ifs with hzpos
        · rw [EReal.coe_lt_coe_iff, ← realVal_cantorUtility_of_pos hzpos]
          have hz1 : z ≤ 1 := hz.2.le.trans (min_le_left _ _)
          have hzexp : z < Real.exp (r - 1) := lt_of_lt_of_le hz.2 (min_le_right _ _)
          have hlog : Real.log z < r - 1 := by
            rwa [Real.log_lt_iff_lt_exp hzpos]
          linarith [realVal_cantorUtility_le_log_of_le_one hzpos hz1]
        · exact EReal.bot_lt_coe r
    · have hcont : ContinuousAt (fun z : ℝ ↦ ((realVal cantorUtility z : ℝ) : EReal)) x :=
        continuous_coe_real_ereal.continuousAt.comp
          (hasDerivAt_realVal_cantorUtility hx).continuousAt
      have hxc' : ((realVal cantorUtility x : ℝ) : EReal) < c := by
        simpa [realVal_cantorUtility_of_pos hx, cantorUtility_def, hx] using hxc
      filter_upwards [Ioi_mem_nhds hx, hcont.preimage_mem_nhds (Iio_mem_nhds hxc')] with z hz hzc
      have hz0 : 0 < z := hz
      simpa [realVal_cantorUtility_of_pos hz0, cantorUtility_def, hz0] using hzc
  · refine ⟨3, 1, fun x hx ↦ ?_⟩
    have hx0 : 0 < x := by rwa [effDom_cantorUtility] at hx
    rcases le_total 1 x with hx1 | hx1
    · linarith [realVal_cantorUtility_le_three_mul_log_of_one_le hx1,
        Real.log_le_sub_one_of_pos hx0]
    · linarith [realVal_cantorUtility_le_log_of_le_one hx0 hx1,
        Real.log_nonpos hx0.le hx1]

theorem concaveEnvReal_cantorUtility {x : ℝ} (hx : 0 < x) :
    concaveEnvReal cantorUtility x = realVal cantorUtility x := by
  have hxdom : x ∈ effDom cantorUtility := effDom_cantorUtility ▸ hx
  refine le_antisymm ?_ (le_concaveEnvReal_of_mem isAdmissibleUtility_cantorUtility hxdom)
  refine concaveEnvReal_le_of_concaveOn isAdmissibleUtility_cantorUtility ?_
    (fun _ _ ↦ le_rfl) x hxdom
  rw [effDom_cantorUtility]
  exact strictConcaveOn_realVal_cantorUtility.concaveOn

theorem concaveEnvRightDeriv_cantorUtility {x : ℝ} (hx : 0 < x) :
    concaveEnvRightDeriv cantorUtility x = cantorSlope x := by
  rw [concaveEnvRightDeriv_def]
  have hd : HasDerivWithinAt (concaveEnvReal cantorUtility) (cantorSlope x) (Set.Ioi x) x :=
    (hasDerivAt_realVal_cantorUtility hx).hasDerivWithinAt.congr
      (fun z hz ↦ concaveEnvReal_cantorUtility (hx.trans hz))
      (concaveEnvReal_cantorUtility hx)
  exact hd.derivWithin (uniqueDiffWithinAt_Ioi x)

/-- `cantorUtility` satisfies Assumption 2 (Envelope Inada condition). -/
theorem hasEnvelopeInada_cantorUtility : HasEnvelopeInada cantorUtility 0 := by
  refine ⟨?_, fun hIoi ↦
    tendsto_concaveEnvRightDeriv_nhdsGT_of_Ioi isAdmissibleUtility_cantorUtility hIoi⟩
  refine tendsto_cantorSlope_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (concaveEnvRightDeriv_cantorUtility hx).symm

/-- Exact identification `conjPoint cantorUtility y = cantorInv y` for every `y > 0`. -/
theorem conjPoint_cantorUtility {y : ℝ} (hy : 0 < y) :
    conjPoint cantorUtility y = cantorInv y := by
  have hU := isAdmissibleUtility_cantorUtility
  have hInada := hasEnvelopeInada_cantorUtility
  have hpos : 0 < cantorInv y := cantorInv_pos hy
  have hdom : cantorInv y ∈ effDom cantorUtility := effDom_cantorUtility ▸ hpos
  have hle : conjPoint cantorUtility y ≤ cantorInv y := by
    rw [conjPoint_le_iff hU hInada hy hdom,
      concaveEnvRightSlope_eq_coe_rightDeriv hU hpos, EReal.coe_le_coe_iff,
      concaveEnvRightDeriv_cantorUtility hpos, cantorSlope_cantorInv hy]
  have hge : cantorInv y ≤ conjPoint cantorUtility y := by
    have hIdom := conjPoint_mem_effDom hU hInada hy
    have hIpos : 0 < conjPoint cantorUtility y := by rwa [effDom_cantorUtility] at hIdom
    have hslope : cantorSlope (conjPoint cantorUtility y) ≤ y := by
      have h1 := (conjPoint_le_iff hU hInada hy hIdom).1 le_rfl
      rwa [concaveEnvRightSlope_eq_coe_rightDeriv hU hIpos, EReal.coe_le_coe_iff,
        concaveEnvRightDeriv_cantorUtility hIpos] at h1
    by_contra! hlt
    have := strictAntiOn_cantorSlope hIpos hpos hlt
    rw [cantorSlope_cantorInv hy] at this
    linarith
  exact le_antisymm hle hge

/-- `cantorUtility` satisfies Assumption 3 (polynomial dual growth) with `L = 0`. -/
theorem hasPolynomialDualGrowth_cantorUtility : HasPolynomialDualGrowth cantorUtility 0 := by
  rw [hasPolynomialDualGrowth_def]
  refine ⟨1, 3, 1, zero_lt_one, by norm_num, Nat.one_pos, ?_, ?_⟩
  · intro y hy
    rw [conjPoint_cantorUtility hy.1, cantorInv_of_le_one hy.2.le, Nat.cast_one, zpow_neg_one]
    have h1 : (1 : ℝ) < y⁻¹ := (one_lt_inv₀ hy.1).2 hy.2
    linarith
  · intro x hx
    rw [zero_add] at hx
    rw [concaveEnvReal_cantorUtility hx.1, sub_zero, abs_of_pos hx.1, Nat.cast_one, zpow_neg_one]
    have hneg : realVal cantorUtility x ≤ 0 :=
      (realVal_cantorUtility_le_log_of_le_one hx.1 hx.2.le).trans (Real.log_nonpos hx.1.le hx.2.le)
    rw [abs_of_nonpos hneg]
    have hlow := three_mul_log_le_realVal_cantorUtility_of_le_one hx.1 hx.2.le
    have hlog_inv : -Real.log x ≤ x⁻¹ - 1 := by
      rw [← Real.log_inv]
      exact Real.log_le_sub_one_of_pos (inv_pos.2 hx.1)
    linarith

theorem continuousOn_conjPoint_cantorUtility :
    ContinuousOn (conjPoint cantorUtility) (Set.Ioi 0) :=
  continuousOn_cantorInv.congr fun _ hy ↦ conjPoint_cantorUtility hy

private lemma hasDerivAt_conjPoint_cantorUtility_of_notMem {u : ℝ} (hu0 : 0 < u)
    (hu : u - 1 ∉ cantorSet) : HasDerivAt (conjPoint cantorUtility) (-(u ^ 2)⁻¹) u := by
  have hd_inv : HasDerivAt (fun w : ℝ ↦ w⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu0.ne'
  have hd_sub : HasDerivAt (fun w : ℝ ↦ w - 1) 1 u := (hasDerivAt_id u).sub_const 1
  have hd_cs : HasDerivAt (fun w : ℝ ↦ cantorStaircase (w - 1)) 0 u := by
    have h := (hasDerivAt_cantorStaircase_of_notMem_cantorSet hu).comp u hd_sub
    simpa only [Function.comp_def, zero_mul] using h
  have hd_ci : HasDerivAt cantorInv (-(u ^ 2)⁻¹) u := by
    have h := hd_inv.add ((hasDerivAt_const u (1 : ℝ)).sub hd_cs)
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  refine hd_ci.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hu0] with w (hw : 0 < w)
  exact conjPoint_cantorUtility hw

theorem ae_hasDerivAt_conjPoint_cantorUtility :
    ∀ᵐ u ∂(volume.restrict (Set.Ioi 0)),
      HasDerivAt (conjPoint cantorUtility) (-(u ^ 2)⁻¹) u := by
  have hnull : volume ((fun u : ℝ ↦ u + (-1 : ℝ)) ⁻¹' cantorSet) = 0 := by
    rw [measure_preimage_add_right, volume_cantorSet]
  have hae : ∀ᵐ u ∂volume, u - 1 ∉ cantorSet := by
    rw [ae_iff]
    have hset : {u : ℝ | ¬ u - 1 ∉ cantorSet} = (fun u : ℝ ↦ u + (-1 : ℝ)) ⁻¹' cantorSet := by
      ext u; simp [sub_eq_add_neg]
    rw [hset]
    exact hnull
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioi] with u hu (hu0 : 0 < u)
  exact hasDerivAt_conjPoint_cantorUtility_of_notMem hu0 hu

theorem concavificationGap_cantorUtility : concavificationGap cantorUtility = ∅ := by
  ext x
  simp only [mem_concavificationGap_iff, Set.mem_empty_iff_false, iff_false, not_lt]
  by_cases hx : 0 < x
  · have hxdom : x ∈ effDom cantorUtility := effDom_cantorUtility ▸ hx
    rw [← coe_concaveEnvReal_eq isAdmissibleUtility_cantorUtility hxdom,
      ← isAdmissibleUtility_cantorUtility.coe_realVal_eq hxdom,
      concaveEnvReal_cantorUtility hx]
  · have hnot : x ∉ effDom cantorUtility := by rwa [effDom_cantorUtility]
    have hnot' : x ∉ effDom (concaveEnv cantorUtility) := by
      rwa [effDom_concaveEnv_eq isAdmissibleUtility_cantorUtility]
    rw [eq_bot_of_notMem_effDom hnot, eq_bot_of_notMem_effDom hnot']

theorem image_concaveEnvRightDeriv_cantorUtility :
    concaveEnvRightDeriv cantorUtility '' Set.Ioi 0 = Set.Ioi 0 := by
  ext y
  simp only [Set.mem_image, Set.mem_Ioi]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [concaveEnvRightDeriv_cantorUtility hx]
    exact cantorSlope_pos hx
  · intro hy
    refine ⟨cantorInv y, cantorInv_pos hy, ?_⟩
    rw [concaveEnvRightDeriv_cantorUtility (cantorInv_pos hy), cantorSlope_cantorInv hy]

theorem ae_deriv_conjPoint_cantorUtility :
    ∀ᵐ u ∂(volume.restrict (Set.Ioi 0)),
      deriv (conjPoint cantorUtility) u = -(u ^ 2)⁻¹ :=
  ae_hasDerivAt_conjPoint_cantorUtility.mono fun _ h ↦ h.deriv

theorem ae_derivWithin_Ioi_conjPoint_cantorUtility :
    ∀ᵐ u ∂(volume.restrict (Set.Ioi 0)),
      derivWithin (conjPoint cantorUtility) (Set.Ioi u) u = -(u ^ 2)⁻¹ :=
  ae_hasDerivAt_conjPoint_cantorUtility.mono fun u h ↦
    h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u)

end CantorUtility

/-! ### 3. Strict Disproof of Eq. (5.6) -/

section Disproof

variable {d : ℕ}

private lemma heatTransform_exp_neg (a : ℝ) {v : ℝ} (hv : 0 < v) :
    heatTransform (fun s : ℝ ↦ Real.exp (-s)) a v = Real.exp (-a + v / 2) := by
  rw [heatTransform_def]
  have hpoint : ∀ s : ℝ, Real.exp (-s) * (1 / Real.sqrt (2 * Real.pi * v)) *
      Real.exp (-(s - a) ^ 2 / (2 * v)) =
      (Real.exp (-a + v / 2) * (1 / Real.sqrt (2 * Real.pi * v))) *
        Real.exp (-(2 * v)⁻¹ * (s - (a - v)) ^ 2) := fun s ↦ by
    have hexp : Real.exp (-s) * Real.exp (-(s - a) ^ 2 / (2 * v)) =
        Real.exp (-a + v / 2) * Real.exp (-(2 * v)⁻¹ * (s - (a - v)) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; field_simp [hv.ne']; ring
    linear_combination (1 / Real.sqrt (2 * Real.pi * v)) * hexp
  simp_rw [hpoint]
  rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(2 * v)⁻¹ * u ^ 2)),
    integral_gaussian, div_inv_eq_mul, mul_comm Real.pi (2 * v), mul_assoc (2 : ℝ) v Real.pi,
    mul_comm v Real.pi, ← mul_assoc (2 : ℝ) Real.pi v]
  have hrt : Real.sqrt (2 * Real.pi * v) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos (mul_pos two_pos Real.pi_pos) hv)).ne'
  field_simp [hrt]

private lemma dualExpectation_cantorUtility_eq (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ} (ht : t < M.horizon) (hy : 0 < y) :
    dualExpectation M cantorUtility t y =
      y⁻¹ + Real.exp (-M.rate * (M.horizon - t)) *
        heatTransform (fun s : ℝ ↦ 1 - cantorStaircase (Real.exp s - 1))
          (Real.log y + (-M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t))
          (‖M.marketPriceOfRisk‖ ^ 2 * (M.horizon - t)) := by
  set a : ℝ := Real.log y + (-M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)
  set v : ℝ := ‖M.marketPriceOfRisk‖ ^ 2 * (M.horizon - t)
  have hv : 0 < v := mul_pos (sq_pos_of_pos (norm_pos_iff.2 hθ)) (sub_pos.2 ht)
  let h : ℝ → ℝ := fun s ↦ 1 - cantorStaircase (Real.exp s - 1)
  have hm1 : Measurable (fun s : ℝ ↦ Real.exp (-s)) := Real.measurable_exp.comp measurable_neg
  have hg1 : ∃ C M' : ℝ, 0 ≤ C ∧ 0 ≤ M' ∧ ∀ s : ℝ, |Real.exp (-s)| ≤ C * Real.exp (M' * |s|) :=
    ⟨1, 1, zero_le_one, zero_le_one, fun s ↦ by
      rw [abs_of_pos (Real.exp_pos _), one_mul, one_mul]
      exact Real.exp_le_exp.2 (neg_le_abs s)⟩
  have hm2 : Measurable h :=
    measurable_const.sub
      (continuous_cantorStaircase.measurable.comp (Real.measurable_exp.sub measurable_const))
  have hg2 : ∃ C M' : ℝ, 0 ≤ C ∧ 0 ≤ M' ∧ ∀ s : ℝ, |h s| ≤ C * Real.exp (M' * |s|) :=
    ⟨1, 0, zero_le_one, le_rfl, fun s ↦ by
      rw [zero_mul, Real.exp_zero, mul_one, abs_le]
      exact ⟨by linarith [cantorStaircase_le_one (Real.exp s - 1)],
        by linarith [cantorStaircase_nonneg (Real.exp s - 1)]⟩⟩
  have hint1 := integrable_pow_sub_mul_heatKernel hm1 hg1 0 a hv
  have hint2 := integrable_pow_sub_mul_heatKernel hm2 hg2 0 a hv
  simp only [pow_zero, one_mul] at hint1 hint2
  have hsplit : heatTransform (fun s ↦ conjPoint cantorUtility (Real.exp s)) a v =
      heatTransform (fun s ↦ Real.exp (-s)) a v + heatTransform h a v := by
    rw [heatTransform_def, heatTransform_def, heatTransform_def, ← integral_add hint1 hint2]
    congr 1; ext s
    rw [conjPoint_cantorUtility (Real.exp_pos s), cantorInv_def, ← Real.exp_neg]
    dsimp only [h]; ring
  rw [dualExpectation_eq_heatTransform M hθ ht hy, hsplit, heatTransform_exp_neg a hv, mul_add]
  congr 1
  rw [← Real.exp_add]
  have hexp_eq : -M.rate * (M.horizon - t) + (-a + v / 2) = -Real.log y := by
    simp only [a, v]; ring
  rw [hexp_eq, Real.exp_neg, Real.exp_log hy]

/-- The absolutely-continuous integral on the right-hand side of Eq. (5.6)
equals `-(y ^ 2)⁻¹` for `cantorUtility`. -/
theorem integral_sq_mul_deriv_conjPoint_cantorUtility (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ} (ht : t < M.horizon) (hy : 0 < y) :
    ∫ z in Set.Ioi 0, z ^ 2 * deriv (conjPoint cantorUtility) (y * z) * pricingRatioPDF M t z =
      -(y ^ 2)⁻¹ := by
  have hnull : volume ((y * ·) ⁻¹' ((fun u : ℝ ↦ u + (-1 : ℝ)) ⁻¹' cantorSet)) = 0 := by
    rw [Real.volume_preimage_mul_left hy.ne', measure_preimage_add_right, volume_cantorSet,
      mul_zero]
  have hae : ∀ᵐ z ∂(volume.restrict (Set.Ioi 0)),
      z ^ 2 * deriv (conjPoint cantorUtility) (y * z) * pricingRatioPDF M t z =
        -(y ^ 2)⁻¹ * pricingRatioPDF M t z := by
    have hnot : ∀ᵐ z ∂volume, y * z - 1 ∉ cantorSet := by
      rw [ae_iff]
      have hset : {z : ℝ | ¬ y * z - 1 ∉ cantorSet} =
          (y * ·) ⁻¹' ((fun u : ℝ ↦ u + (-1 : ℝ)) ⁻¹' cantorSet) := by
        ext z; simp [sub_eq_add_neg]
      rw [hset]
      exact hnull
    filter_upwards [ae_restrict_of_ae hnot, ae_restrict_mem measurableSet_Ioi] with
      z hz (hz0 : 0 < z)
    rw [(hasDerivAt_conjPoint_cantorUtility_of_notMem (mul_pos hy hz0) hz).deriv]
    field_simp [hy.ne', hz0.ne']
  rw [integral_congr_ae hae, integral_const_mul, integral_pricingRatioPDF_eq_one M hθ ht, mul_one]

/-- Strict disproof of display Eq. (5.6): for `cantorUtility`
(which is `C¹`, strictly concave, satisfies `IsAdmissibleUtility`, `HasEnvelopeInada`, and
`HasPolynomialDualGrowth`, and has everywhere-continuous `conjPoint cantorUtility` with zero jump
points), `\partial_y g(t, y)` is strictly smaller than the absolutely-continuous integral
`\int_0^\infty z^2 I'(y z) f_{Z_{t,T}}(z)\,dz` because of the omitted Cantor singular-continuous
component of `I'`. -/
theorem deriv_dualExpectation_cantorUtility_lt_ac_integral (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ} (ht : t < M.horizon) (hy : 0 < y) :
    deriv (dualExpectation M cantorUtility t) y <
      ∫ z in Set.Ioi 0,
        z ^ 2 * deriv (conjPoint cantorUtility) (y * z) * pricingRatioPDF M t z := by
  rw [integral_sq_mul_deriv_conjPoint_cantorUtility M hθ ht hy]
  let h : ℝ → ℝ := fun s ↦ 1 - cantorStaircase (Real.exp s - 1)
  have hanti : Antitone h := fun s₁ s₂ hle ↦
    sub_le_sub_left (monotone_cantorStaircase (sub_le_sub_right (Real.exp_le_exp.2 hle) 1)) 1
  have hgrow : ∃ C M' : ℝ, 0 ≤ C ∧ 0 ≤ M' ∧ ∀ s : ℝ, |h s| ≤ C * Real.exp (M' * |s|) :=
    ⟨1, 0, zero_le_one, le_rfl, fun s ↦ by
      rw [zero_mul, Real.exp_zero, mul_one, abs_le]
      exact ⟨by linarith [cantorStaircase_le_one (Real.exp s - 1)],
        by linarith [cantorStaircase_nonneg (Real.exp s - 1)]⟩⟩
  have hnc : ∃ s₁ s₂ : ℝ, s₁ < s₂ ∧ h s₂ < h s₁ := by
    refine ⟨0, 1, zero_lt_one, ?_⟩
    have h0 : h 0 = 1 := by simp [h]
    have hexp1 : 1 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : h 1 = 0 := by simp [h, cantorStaircase_of_one_le hexp1]
    linarith
  set b : ℝ := (-M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)
  set v : ℝ := ‖M.marketPriceOfRisk‖ ^ 2 * (M.horizon - t)
  have hv : 0 < v := mul_pos (sq_pos_of_pos (norm_pos_iff.2 hθ)) (sub_pos.2 ht)
  have hdH := hasDerivAt_heatTransform_a hanti.measurable hgrow (Real.log y + b) hv
  have hdH_comp : HasDerivAt
      (fun w : ℝ ↦ Real.exp (-M.rate * (M.horizon - t)) * heatTransform h (Real.log w + b) v)
      (Real.exp (-M.rate * (M.horizon - t)) *
        (deriv (fun u ↦ heatTransform h u v) (Real.log y + b) * y⁻¹)) y :=
    ((hdH.congr_deriv hdH.deriv.symm).comp y
      ((Real.hasDerivAt_log hy.ne').add_const b)).const_mul (Real.exp (-M.rate * (M.horizon - t)))
  have hd_total : HasDerivAt (dualExpectation M cantorUtility t)
      (-(y ^ 2)⁻¹ + Real.exp (-M.rate * (M.horizon - t)) *
        (deriv (fun u ↦ heatTransform h u v) (Real.log y + b) * y⁻¹)) y := by
    refine ((hasDerivAt_inv hy.ne').add hdH_comp).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy] with w (hw : 0 < w)
    exact dualExpectation_cantorUtility_eq M hθ ht hw
  rw [hd_total.deriv]
  have hneg : Real.exp (-M.rate * (M.horizon - t)) *
      (deriv (fun u ↦ heatTransform h u v) (Real.log y + b) * y⁻¹) < 0 :=
    mul_neg_of_pos_of_neg (Real.exp_pos _) (mul_neg_of_neg_of_pos
      (deriv_heatTransform_a_neg hanti hgrow hnc (Real.log y + b) hv) (inv_pos.2 hy))
  linarith

/-- Same strict disproof stated directly with the right-hand derivative
`derivWithin (conjPoint cantorUtility) (Set.Ioi (y * z)) (y * z)` appearing in display
Eq. (5.6). -/
theorem deriv_dualExpectation_cantorUtility_lt_rightDeriv_integral (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ} (ht : t < M.horizon) (hy : 0 < y) :
    deriv (dualExpectation M cantorUtility t) y <
      ∫ z in Set.Ioi 0,
        z ^ 2 * derivWithin (conjPoint cantorUtility) (Set.Ioi (y * z)) (y * z) *
          pricingRatioPDF M t z := by
  have hnull : volume ((y * ·) ⁻¹' ((fun u : ℝ ↦ u + (-1 : ℝ)) ⁻¹' cantorSet)) = 0 := by
    rw [Real.volume_preimage_mul_left hy.ne', measure_preimage_add_right, volume_cantorSet,
      mul_zero]
  have hnot : ∀ᵐ z ∂volume, y * z - 1 ∉ cantorSet := by
    rw [ae_iff]
    have hset : {z : ℝ | ¬ y * z - 1 ∉ cantorSet} =
        (y * ·) ⁻¹' ((fun u : ℝ ↦ u + (-1 : ℝ)) ⁻¹' cantorSet) := by
      ext z; simp [sub_eq_add_neg]
    rw [hset]
    exact hnull
  have hae : ∀ᵐ z ∂(volume.restrict (Set.Ioi 0)),
      z ^ 2 * derivWithin (conjPoint cantorUtility) (Set.Ioi (y * z)) (y * z) *
          pricingRatioPDF M t z =
        z ^ 2 * deriv (conjPoint cantorUtility) (y * z) * pricingRatioPDF M t z := by
    filter_upwards [ae_restrict_of_ae hnot, ae_restrict_mem measurableSet_Ioi] with
      z hz (hz0 : 0 < z)
    have hd := hasDerivAt_conjPoint_cantorUtility_of_notMem (mul_pos hy hz0) hz
    rw [hd.deriv, hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (y * z))]
  rw [integral_congr_ae hae]
  exact deriv_dualExpectation_cantorUtility_lt_ac_integral M hθ ht hy

end Disproof

end Papers.arxiv_2604_14924

end
