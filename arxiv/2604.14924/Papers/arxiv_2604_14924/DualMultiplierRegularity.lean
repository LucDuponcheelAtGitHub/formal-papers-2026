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

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2604_14924.HeatKernelRegularity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Dual Multiplier Inversion, Dual PDEs, Classical HJB, and Distributional Derivative

Building on the Gaussian heat-kernel calculus and regularity of `dualExpectation` (`g(t, y)`) and
`expectedUtilityConj` (`v(t, y)`) in `Papers.arxiv_2604_14924.HeatKernelRegularity`, this module:

1. Establishes exact inverse identities, positivity, strict antitonicity, range characterizations,
   joint `C²` regularity, and dual parabolic PDEs for `dualMultiplier` (`Y(t, x)`),
   `expectedUtilityConj`, and `dualExpectation`.
2. Defines `dualValueFun` (`u(t, x)`), proves joint `C²` regularity, first and second wealth
   derivatives, strict monotonicity, strict concavity, time-envelope derivative, and the classical
   HJB equation attained at `dualOptimalPortfolio`.
3. Proves the piecewise absolutely continuous distributional derivative formula for
   `\partial_y g(t, y)`.

## Main declarations

* `dualMultiplier_dualExpectation`, `dualMultiplier_pos`, `dualExpectation_dualMultiplier`,
  `strictAntiOn_dualMultiplier`, `dualMultiplierRange_eq_Ioi_of_le`,
  `dualMultiplierRange_eq_Ioi_of_zero`, `contDiffOn_joint_expectedUtilityConj`,
  `contDiffOn_joint_dualExpectation`, `dual_pde_expectedUtilityConj`, `dual_pde_dualExpectation`,
  `dual_pde_mul_dualExpectation`, `contDiffOn_joint_dualMultiplier`, `contDiffOn_dualMultiplier`,
  `hasDerivAt_dualMultiplier`, `deriv_dualMultiplier_neg`.
* `dualValueFun`, `dualValueFun_def`, `dualValueFun_eq_expectedUtilityConj_add`,
  `contDiffOn_joint_dualValueFun`, `hasDerivAt_dualValueFun_x`, `hasDerivAt_deriv_dualValueFun_x`,
  `deriv_deriv_dualValueFun_x_neg`, `strictMonoOn_dualValueFun`, `strictConcaveOn_dualValueFun`,
  `hasDerivAt_dualValueFun_t`, `hjbOperator`, `hjbOperator_def`, `dualOptimalPortfolio`,
  `dualOptimalPortfolio_def`, `classical_hjb_dualValueFun`.
* `deriv_dualExpectation_eq_piecewise_ac`.

## Source correspondence

* Eq. (3.5), Eq. (5.12), Eq. (5.11): exact
  inversion, range characterization, and derivative of `dualMultiplier`.
* Lemma 5.2,
  Eq. (5.7), Eq. (5.8): strict concavity, `C²` regularity,
  and classical HJB equation for `dualValueFun`.
* Eq. (5.6): piecewise absolutely continuous integration-by-parts
  formula for `\partial_y g(t, y)`.

## Formalization notes

See `Papers/arxiv_2604_14924/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_14924

open Filter MeasureTheory Set Topology
open scoped SchwartzMap

/-! ### 1. Dual Multiplier Inversion & Joint PDEs -/

section DualMultiplierAndJointPDE

variable {d : ℕ}

private lemma dualMultiplier_eq_of_eq (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t x y : ℝ}
    (ht : t < M.horizon) (hy : 0 < y) (hxy : dualExpectation M U t y = x) :
    dualMultiplier M U t x = y := by
  have hanti := strictAntiOn_dualExpectation M hU hInada hPoly hθ ht
  have hset : {w : ℝ | 0 < w ∧ dualExpectation M U t w ≤ x} = Set.Ici y := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    refine ⟨fun ⟨hw, hle⟩ ↦ ?_, fun hle ↦ ⟨lt_of_lt_of_le hy hle,
      (hanti.antitoneOn hy (lt_of_lt_of_le hy hle) hle).trans_eq hxy⟩⟩
    by_contra! hlt; linarith [hanti hw hy hlt]
  rw [dualMultiplier_def, hset, csInf_Ici]

/-- Left inverse identity `Y(t, g(t, y)) = y` (Eq. (5.12)). -/
theorem dualMultiplier_dualExpectation (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ}
    (ht : t < M.horizon) (hy : 0 < y) :
    dualMultiplier M U t (dualExpectation M U t y) = y :=
  dualMultiplier_eq_of_eq M hU hInada hPoly hθ ht hy rfl

/-- Positivity `0 < Y(t, x)` for `x ∈ discountedDom L M t`. -/
theorem dualMultiplier_pos (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ}
    (ht : t < M.horizon) (hx : x ∈ discountedDom L M t) :
    0 < dualMultiplier M U t x := by
  rw [← image_dualExpectation_Ioi M hU hInada hPoly hθ ht] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rwa [dualMultiplier_dualExpectation M hU hInada hPoly hθ ht hy]

/-- Right inverse identity `g(t, Y(t, x)) = x` for `x ∈ discountedDom L M t`. -/
theorem dualExpectation_dualMultiplier (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ}
    (ht : t < M.horizon) (hx : x ∈ discountedDom L M t) :
    dualExpectation M U t (dualMultiplier M U t x) = x := by
  rw [← image_dualExpectation_Ioi M hU hInada hPoly hθ ht] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [dualMultiplier_dualExpectation M hU hInada hPoly hθ ht hy]

/-- Strict antitonicity of `x ↦ Y(t, x)` on `discountedDom L M t`. -/
theorem strictAntiOn_dualMultiplier (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ}
    (ht : t < M.horizon) :
    StrictAntiOn (dualMultiplier M U t) (discountedDom L M t) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  by_contra! hle
  have hge := (strictAntiOn_dualExpectation M hU hInada hPoly hθ ht).antitoneOn
    (dualMultiplier_pos M hU hInada hPoly hθ ht hx₁)
    (dualMultiplier_pos M hU hInada hPoly hθ ht hx₂) hle
  rw [dualExpectation_dualMultiplier M hU hInada hPoly hθ ht hx₁,
    dualExpectation_dualMultiplier M hU hInada hPoly hθ ht hx₂] at hge
  linarith

/-- When `L ≤ L e^{-r T}`, `dualMultiplierRange M U L = (0, ∞)`. -/
theorem dualMultiplierRange_eq_Ioi_of_le (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0)
    (hL : L ≤ L * Real.exp (-M.rate * M.horizon)) :
    dualMultiplierRange M U L = Set.Ioi 0 := by
  have hdom : dualDom L M = discountedDom L M 0 := by
    rw [dualDom_def, discountedDom_def, sub_zero, max_eq_left hL]
  rw [dualMultiplierRange_def, hdom]
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ dualMultiplier_pos M hU hInada hPoly hθ M.horizon_pos hx,
    fun hy ↦ ⟨dualExpectation M U 0 y, ?_,
      dualMultiplier_dualExpectation M hU hInada hPoly hθ M.horizon_pos hy⟩⟩
  rw [← image_dualExpectation_Ioi M hU hInada hPoly hθ M.horizon_pos]
  exact ⟨y, hy, rfl⟩

/-- When `L = 0`, `dualMultiplierRange M U 0 = (0, ∞)`. -/
theorem dualMultiplierRange_eq_Ioi_of_zero (M : BlackScholesMarket d) {U : ℝ → EReal}
    (hU : IsAdmissibleUtility U 0) (hInada : HasEnvelopeInada U 0)
    (hPoly : HasPolynomialDualGrowth U 0) (hθ : M.marketPriceOfRisk ≠ 0) :
    dualMultiplierRange M U 0 = Set.Ioi 0 :=
  dualMultiplierRange_eq_Ioi_of_le M hU hInada hPoly hθ (by simp)

/-- Joint `C²` regularity of `(t, y) ↦ expectedUtilityConj M U t y` on `(-∞, T) × (0, ∞)`. -/
theorem contDiffOn_joint_expectedUtilityConj (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) :
    ContDiffOn ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ expectedUtilityConj M U p.1 p.2)
      (Set.Iio M.horizon ×ˢ Set.Ioi 0) := by
  have hcdH := contDiffOn_heatTransform (measurable_utilityConjReal_exp hU hInada)
    (exp_growth_utilityConjReal hU hInada hPoly)
  have hφ : ContDiffOn ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦
      (Real.log p.2 - (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - p.1),
        ‖M.marketPriceOfRisk‖ ^ 2 * (M.horizon - p.1)))
      (Set.Iio M.horizon ×ˢ Set.Ioi 0) :=
    ((contDiffOn_snd.log fun p (hp : p ∈ Set.Iio M.horizon ×ˢ Set.Ioi 0) ↦ hp.2.ne').sub
      (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_fst))).prodMk
      (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_fst))
  exact (hcdH.comp hφ fun p hp ↦ ⟨trivial,
    mul_pos (sq_pos_of_pos (norm_pos_iff.2 hθ)) (sub_pos.2 hp.1)⟩).congr fun p hp ↦
      expectedUtilityConj_eq_heatTransform M hθ hp.1 hp.2

/-- Joint `C²` regularity of `(t, y) ↦ dualExpectation M U t y` on `(-∞, T) × (0, ∞)`. -/
theorem contDiffOn_joint_dualExpectation (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) :
    ContDiffOn ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ dualExpectation M U p.1 p.2)
      (Set.Iio M.horizon ×ˢ Set.Ioi 0) := by
  have hcdH := contDiffOn_heatTransform (antitone_conjPoint_exp hU hInada).measurable
    (exp_growth_conjPoint hU hInada hPoly)
  have hφ : ContDiffOn ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦
      (Real.log p.2 + (-M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - p.1),
        ‖M.marketPriceOfRisk‖ ^ 2 * (M.horizon - p.1)))
      (Set.Iio M.horizon ×ˢ Set.Ioi 0) :=
    ((contDiffOn_snd.log fun p (hp : p ∈ Set.Iio M.horizon ×ˢ Set.Ioi 0) ↦ hp.2.ne').add
      (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_fst))).prodMk
      (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_fst))
  have hexp : ContDiffOn ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ Real.exp (-M.rate * (M.horizon - p.1)))
      (Set.Iio M.horizon ×ˢ Set.Ioi 0) :=
    (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_fst)).exp
  exact (hexp.mul (hcdH.comp hφ fun p hp ↦ ⟨trivial,
    mul_pos (sq_pos_of_pos (norm_pos_iff.2 hθ)) (sub_pos.2 hp.1)⟩)).congr fun p hp ↦
      dualExpectation_eq_heatTransform M hθ hp.1 hp.2

private lemma heatTransform_log_pde {h : ℝ → ℝ} (hm : Measurable h)
    (hgrow : ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ s, |h s| ≤ C * Real.exp (M * |s|))
    {F : ℝ → ℝ → ℝ} {T r_exp c θ2 t y : ℝ} (hθ2 : 0 < θ2) (ht : t < T) (hy : 0 < y)
    (hF : ∀ s w, s < T → 0 < w →
      F s w = Real.exp (r_exp * (T - s)) *
        heatTransform h (Real.log w + c * (T - s)) (θ2 * (T - s))) :
    deriv (fun s ↦ F s y) t + r_exp * F t y + (c + θ2 / 2) * y * deriv (F t) y +
      (1 / 2) * θ2 * y ^ 2 * deriv (deriv (F t)) y = 0 := by
  set a0 : ℝ := Real.log y + c * (T - t)
  set v0 : ℝ := θ2 * (T - t)
  set e0 : ℝ := Real.exp (r_exp * (T - t))
  have hv0 : 0 < v0 := mul_pos hθ2 (sub_pos.2 ht)
  have hcdH : ContDiffAt ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ heatTransform h p.1 p.2) (a0, v0) :=
    (contDiffOn_heatTransform hm hgrow).contDiffAt
      ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hv0⟩)
  have hfdH := (hcdH.differentiableAt (by simp)).hasFDerivAt
  have hH10 : fderiv ℝ (fun p : ℝ × ℝ ↦ heatTransform h p.1 p.2) (a0, v0) (1, 0) =
      deriv (fun u ↦ heatTransform h u v0) a0 :=
    (hfdH.comp_hasDerivAt a0 ((hasDerivAt_id a0).prodMk (hasDerivAt_const a0 v0))).deriv.symm
  have hH01 : fderiv ℝ (fun p : ℝ × ℝ ↦ heatTransform h p.1 p.2) (a0, v0) (0, 1) =
      deriv (fun w ↦ heatTransform h a0 w) v0 :=
    (hfdH.comp_hasDerivAt v0 ((hasDerivAt_const v0 a0).prodMk (hasDerivAt_id v0))).deriv.symm
  have hdt : HasDerivAt (fun s ↦ F s y)
      ((-r_exp * e0) * heatTransform h a0 v0 +
        e0 * ((-c) * deriv (fun u ↦ heatTransform h u v0) a0 +
          (-θ2) * deriv (fun w ↦ heatTransform h a0 w) v0)) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t :=
      (hasDerivAt_id t).const_sub T
    have he : HasDerivAt (fun s ↦ Real.exp (r_exp * (T - s))) (-r_exp * e0) t :=
      ((hsub.const_mul r_exp).exp).congr_deriv (by dsimp only [e0]; ring)
    have hα : HasDerivAt (fun s ↦ Real.log y + c * (T - s)) (-c) t :=
      ((hsub.const_mul c).const_add (Real.log y)).congr_deriv (by ring)
    have hβ : HasDerivAt (fun s ↦ θ2 * (T - s)) (-θ2) t :=
      (hsub.const_mul θ2).congr_deriv (by ring)
    have hcomp := (hfdH.comp_hasDerivAt t (HasDerivAt.prodMk hα hβ)).congr_deriv (by
      have hvec : (-c, -θ2) = (-c) • ((1 : ℝ), (0 : ℝ)) + (-θ2) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, map_smul, hH10, hH01, smul_eq_mul, smul_eq_mul])
    refine (he.mul hcomp).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs; exact hF s y hs hy
  have hdy : ∀ w : ℝ, 0 < w → HasDerivAt (F t)
      (e0 * (deriv (fun u ↦ heatTransform h u v0) (Real.log w + c * (T - t)) * w⁻¹)) w := by
    intro w hw
    have hdH := hasDerivAt_heatTransform_a hm hgrow (Real.log w + c * (T - t)) hv0
    refine (((hdH.congr_deriv hdH.deriv.symm).comp w ((Real.hasDerivAt_log hw.ne').add_const
      (c * (T - t)))).const_mul e0).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hw] with z hz; exact hF t z ht hz
  have hdyy : HasDerivAt (deriv (F t))
      (e0 * (deriv (fun u ↦ deriv (fun u' ↦ heatTransform h u' v0) u) a0 * y⁻¹ * y⁻¹ +
        deriv (fun u ↦ heatTransform h u v0) a0 * -(y ^ 2)⁻¹)) y := by
    have hd2 := hasDerivAt_deriv_heatTransform_a hm hgrow a0 hv0
    refine ((((hd2.congr_deriv hd2.deriv.symm).comp y ((Real.hasDerivAt_log hy.ne').add_const
      (c * (T - t)))).mul (hasDerivAt_inv hy.ne')).const_mul e0).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy] with w hw; exact (hdy w hw).deriv
  rw [hdt.deriv, (hdy y hy).deriv, hdyy.deriv, hF t y ht hy,
    heatEquation_heatTransform hm hgrow hv0]
  dsimp only [a0, v0, e0]; field_simp [hy.ne']; ring

/-- Dual parabolic PDE for `expectedUtilityConj M U t y`:
`\partial_t v - r y \partial_y v + \frac{1}{2} ‖θ‖² y² \partial_{yy} v = 0`. -/
theorem dual_pde_expectedUtilityConj (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ}
    (ht : t < M.horizon) (hy : 0 < y) :
    deriv (fun s ↦ expectedUtilityConj M U s y) t -
      M.rate * y * deriv (expectedUtilityConj M U t) y +
      (1 / 2) * ‖M.marketPriceOfRisk‖ ^ 2 * y ^ 2 *
        deriv (deriv (expectedUtilityConj M U t)) y = 0 := by
  have hpde := heatTransform_log_pde (measurable_utilityConjReal_exp hU hInada)
    (exp_growth_utilityConjReal hU hInada hPoly) (F := expectedUtilityConj M U)
    (T := M.horizon) (r_exp := 0) (c := -(M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2))
    (θ2 := ‖M.marketPriceOfRisk‖ ^ 2) (sq_pos_of_pos (norm_pos_iff.2 hθ)) ht hy
    (fun s w hs hw ↦ by
      rw [expectedUtilityConj_eq_heatTransform M hθ hs hw, zero_mul, Real.exp_zero, one_mul]
      congr 1; ring)
  linarith

/-- Dual parabolic PDE for `dualExpectation M U t y`:
`\partial_t g - r g + (‖θ‖² - r) y \partial_y g + \frac{1}{2} ‖θ‖² y² \partial_{yy} g = 0`. -/
theorem dual_pde_dualExpectation (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ}
    (ht : t < M.horizon) (hy : 0 < y) :
    deriv (fun s ↦ dualExpectation M U s y) t - M.rate * dualExpectation M U t y +
      (‖M.marketPriceOfRisk‖ ^ 2 - M.rate) * y * deriv (dualExpectation M U t) y +
      (1 / 2) * ‖M.marketPriceOfRisk‖ ^ 2 * y ^ 2 *
        deriv (deriv (dualExpectation M U t)) y = 0 := by
  have hpde := heatTransform_log_pde (antitone_conjPoint_exp hU hInada).measurable
    (exp_growth_conjPoint hU hInada hPoly) (F := dualExpectation M U)
    (T := M.horizon) (r_exp := -M.rate) (c := -M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2)
    (θ2 := ‖M.marketPriceOfRisk‖ ^ 2) (sq_pos_of_pos (norm_pos_iff.2 hθ)) ht hy
    (fun s w hs hw ↦ dualExpectation_eq_heatTransform M hθ hs hw)
  linarith

/-- Scaled dual parabolic PDE for `F(t, z) = z * g(t, y₀ * z)`:
`\partial_t F - r z \partial_z F + \frac{1}{2} ‖θ‖² z² \partial_{zz} F = 0`. -/
theorem dual_pde_mul_dualExpectation (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {y₀ t z : ℝ}
    (hy₀ : 0 < y₀) (ht : t < M.horizon) (hz : 0 < z) :
    deriv (fun s ↦ z * dualExpectation M U s (y₀ * z)) t -
      M.rate * z * deriv (fun w ↦ w * dualExpectation M U t (y₀ * w)) z +
      (1 / 2) * ‖M.marketPriceOfRisk‖ ^ 2 * z ^ 2 *
        deriv (deriv (fun w ↦ w * dualExpectation M U t (y₀ * w))) z = 0 := by
  have hyz : 0 < y₀ * z := mul_pos hy₀ hz
  have hg_cd := contDiffOn_dualExpectation M hU hInada hPoly hθ ht
  have hg_t_diff : DifferentiableAt ℝ ((fun p : ℝ × ℝ ↦ dualExpectation M U p.1 p.2) ∘
      fun s ↦ (s, y₀ * z)) t := by
    have hmem : (t, y₀ * z) ∈ Set.Iio M.horizon ×ˢ Set.Ioi (0 : ℝ) := ⟨ht, hyz⟩
    exact ((contDiffOn_joint_dualExpectation M hU hInada hPoly hθ).contDiffAt
      ((isOpen_Iio.prod isOpen_Ioi).mem_nhds hmem)).differentiableAt
      (by simp) |>.comp t (differentiableAt_id.prodMk (differentiableAt_const _))
  have hdt : deriv (fun s ↦ z * dualExpectation M U s (y₀ * z)) t =
      z * deriv (fun s ↦ dualExpectation M U s (y₀ * z)) t :=
    (hg_t_diff.hasDerivAt.const_mul z).deriv
  have hdz_all : ∀ w : ℝ, 0 < w →
      HasDerivAt (fun u ↦ u * dualExpectation M U t (y₀ * u))
        (dualExpectation M U t (y₀ * w) + w * (deriv (dualExpectation M U t) (y₀ * w) * y₀)) w := by
    intro w hw
    have hd1 : HasDerivAt (dualExpectation M U t) (deriv (dualExpectation M U t) (y₀ * w))
        (y₀ * w) := ((hg_cd.contDiffAt (isOpen_Ioi.mem_nhds (mul_pos hy₀ hw))).differentiableAt
          (by simp)).hasDerivAt
    have hcomp : HasDerivAt (fun u ↦ dualExpectation M U t (y₀ * u))
        (deriv (dualExpectation M U t) (y₀ * w) * y₀) w :=
      (hd1.comp w ((hasDerivAt_id w).const_mul y₀)).congr_deriv (by ring)
    exact ((hasDerivAt_id w).mul hcomp).congr_deriv (by simp)
  have hdzz : HasDerivAt (deriv (fun u ↦ u * dualExpectation M U t (y₀ * u)))
      (2 * y₀ * deriv (dualExpectation M U t) (y₀ * z) +
        z * y₀ ^ 2 * deriv (deriv (dualExpectation M U t)) (y₀ * z)) z := by
    have hd1 : HasDerivAt (dualExpectation M U t) (deriv (dualExpectation M U t) (y₀ * z))
        (y₀ * z) := ((hg_cd.contDiffAt (isOpen_Ioi.mem_nhds hyz)).differentiableAt
          (by simp)).hasDerivAt
    have hcd1 : ContDiffOn ℝ (1 : ℕ) (deriv (dualExpectation M U t)) (Set.Ioi 0) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).1
        (hg_cd.of_le (WithTop.coe_le_coe.2 le_top :
          ((1 + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))).2.2
    have hd2 : HasDerivAt (deriv (dualExpectation M U t))
        (deriv (deriv (dualExpectation M U t)) (y₀ * z)) (y₀ * z) :=
      ((hcd1.contDiffAt (isOpen_Ioi.mem_nhds hyz)).differentiableAt (by simp)).hasDerivAt
    have hc1 := hd1.comp z ((hasDerivAt_id z).const_mul y₀)
    have hc2 := (hd2.comp z ((hasDerivAt_id z).const_mul y₀)).mul_const y₀
    refine ((hc1.add ((hasDerivAt_id z).mul hc2)).congr_of_eventuallyEq ?_).congr_deriv
      (by simp; ring)
    filter_upwards [Ioi_mem_nhds hz] with w hw; exact (hdz_all w hw).deriv
  rw [hdt, (hdz_all z hz).deriv, hdzz.deriv]
  linear_combination z * dual_pde_dualExpectation M hU hInada hPoly hθ ht hyz

/-- Joint `C²` regularity of `(t, x) ↦ dualMultiplier M U t x` on `jointDiscountedDom L M`. -/
theorem contDiffOn_joint_dualMultiplier (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) :
    ContDiffOn ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ dualMultiplier M U p.1 p.2)
      (jointDiscountedDom L M) := by
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, dualExpectation M U p.1 p.2)
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, dualMultiplier M U q.1 q.2)
  have hΦ_cd : ContDiffOn ℝ (2 : ℕ) Φ (Set.Iio M.horizon ×ˢ Set.Ioi 0) :=
    contDiffOn_fst.prodMk (contDiffOn_joint_dualExpectation M hU hInada hPoly hθ)
  intro ⟨t, x⟩ hq
  rw [jointDiscountedDom_def] at hq
  have ht : t < M.horizon := hq.1
  have hx : x ∈ discountedDom L M t := hq.2
  set y : ℝ := dualMultiplier M U t x
  have hy : 0 < y := dualMultiplier_pos M hU hInada hPoly hθ ht hx
  have hgy : dualExpectation M U t y = x :=
    dualExpectation_dualMultiplier M hU hInada hPoly hθ ht hx
  have hΦp : Φ (t, y) = (t, x) := Prod.ext rfl hgy
  have hmem_ty : (t, y) ∈ Set.Iio M.horizon ×ˢ Set.Ioi (0 : ℝ) := ⟨ht, hy⟩
  have hnhds_ty : Set.Iio M.horizon ×ˢ Set.Ioi (0 : ℝ) ∈ 𝓝 (t, y) :=
    (isOpen_Iio.prod isOpen_Ioi).mem_nhds hmem_ty
  have hcd_p : ContDiffAt ℝ (2 : ℕ) Φ (t, y) := hΦ_cd.contDiffAt hnhds_ty
  have hg_fd := (((contDiffOn_joint_dualExpectation M hU hInada hPoly hθ).contDiffAt
    hnhds_ty).differentiableAt (by simp)).hasFDerivAt
  set a : ℝ := deriv (fun s ↦ dualExpectation M U s y) t
  set b : ℝ := deriv (dualExpectation M U t) y
  have hb_ne : b ≠ 0 := (deriv_dualExpectation_neg M hU hInada hPoly hθ ht hy).ne
  have hg10 : fderiv ℝ (fun p : ℝ × ℝ ↦ dualExpectation M U p.1 p.2) (t, y) (1, 0) = a :=
    (hg_fd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv.symm
  have hg01 : fderiv ℝ (fun p : ℝ × ℝ ↦ dualExpectation M U p.1 p.2) (t, y) (0, 1) = b :=
    (hg_fd.comp_hasDerivAt y ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))).deriv.symm
  let L0 : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun v ↦ (v.1, a * v.1 + b * v.2)
      map_add' := fun u v ↦ by ext <;> simp; ring
      map_smul' := fun r v ↦ by ext <;> simp; ring
      invFun := fun v ↦ (v.1, b⁻¹ * (v.2 - a * v.1))
      left_inv := fun v ↦ by ext <;> simp; field_simp [hb_ne]
      right_inv := fun v ↦ by ext <;> simp; field_simp [hb_ne]; ring
      continuous_toFun := continuous_fst.prodMk
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
      continuous_invFun := continuous_fst.prodMk
        (continuous_const.mul (continuous_snd.sub (continuous_const.mul continuous_fst))) }
  have hΦ_fd : HasFDerivAt Φ (L0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (t, y) := by
    refine ((hasFDerivAt_fst (𝕜 := ℝ)).prodMk hg_fd).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext rfl ?_)
    have hvec : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    change fderiv ℝ (fun p : ℝ × ℝ ↦ dualExpectation M U p.1 p.2) (t, y) (u, v) = a * u + b * v
    rw [hvec, map_add, map_smul, map_smul, hg10, hg01, smul_eq_mul, smul_eq_mul]; ring
  have h2_ne : ((2 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
  have hinv_cd := hcd_p.to_localInverse hΦ_fd h2_ne
  have huniq : ∀ᶠ q' in 𝓝 (Φ (t, y)), Ψ q' = hcd_p.localInverse hΦ_fd h2_ne q' :=
    (hcd_p.hasStrictFDerivAt hΦ_fd h2_ne).localInverse_unique (by
      filter_upwards [hnhds_ty] with p hp
      simp only [Ψ, Φ, dualMultiplier_dualExpectation M hU hInada hPoly hθ hp.1 hp.2])
  rw [hΦp] at hinv_cd huniq
  exact (contDiffAt_snd.comp (t, x) (hinv_cd.congr_of_eventuallyEq huniq)).contDiffWithinAt

/-- Spatial `C²` regularity of `x ↦ Y(t, x)` on `discountedDom L M t`. -/
theorem contDiffOn_dualMultiplier (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ}
    (ht : t < M.horizon) :
    ContDiffOn ℝ (2 : ℕ) (dualMultiplier M U t) (discountedDom L M t) := by
  have hline : ContDiffOn ℝ (2 : ℕ) (fun x : ℝ ↦ (t, x)) (discountedDom L M t) :=
    contDiffOn_const.prodMk contDiffOn_id
  exact ((contDiffOn_joint_dualMultiplier M hU hInada hPoly hθ).comp hline
    fun _ hx ↦ by rw [jointDiscountedDom_def]; exact ⟨ht, hx⟩).congr fun _ _ ↦ rfl

/-- Derivative formula `\partial_x Y(t, x) = (\partial_y g(t, Y(t, x)))⁻¹`
(Eq. (5.11)). -/
theorem hasDerivAt_dualMultiplier (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ}
    (ht : t < M.horizon) (hx : x ∈ discountedDom L M t) :
    HasDerivAt (dualMultiplier M U t)
      ((deriv (dualExpectation M U t) (dualMultiplier M U t x))⁻¹) x := by
  have hy : 0 < dualMultiplier M U t x := dualMultiplier_pos M hU hInada hPoly hθ ht hx
  have hY_d : HasDerivAt (dualMultiplier M U t) (deriv (dualMultiplier M U t) x) x :=
    (((contDiffOn_dualMultiplier M hU hInada hPoly hθ ht).contDiffAt
      ((isOpen_discountedDom L M t).mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hg_d : HasDerivAt (dualExpectation M U t)
      (deriv (dualExpectation M U t) (dualMultiplier M U t x)) (dualMultiplier M U t x) :=
    (((contDiffOn_dualExpectation M hU hInada hPoly hθ ht).contDiffAt
      (isOpen_Ioi.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt
  have hcomp := (hg_d.comp x hY_d).congr_of_eventuallyEq (by
    filter_upwards [(isOpen_discountedDom L M t).mem_nhds hx] with w hw
    exact (dualExpectation_dualMultiplier M hU hInada hPoly hθ ht hw).symm)
  have h1 : deriv (dualExpectation M U t) (dualMultiplier M U t x) *
      deriv (dualMultiplier M U t) x = 1 :=
    (hasDerivAt_id x).unique hcomp |>.symm
  have hne : deriv (dualExpectation M U t) (dualMultiplier M U t x) ≠ 0 :=
    (deriv_dualExpectation_neg M hU hInada hPoly hθ ht hy).ne
  have heq : deriv (dualMultiplier M U t) x =
      (deriv (dualExpectation M U t) (dualMultiplier M U t x))⁻¹ := by
    field_simp [hne]; linarith
  exact hY_d.congr_deriv heq

/-- Strict negativity `\partial_x Y(t, x) < 0` on `discountedDom L M t`. -/
theorem deriv_dualMultiplier_neg (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ}
    (ht : t < M.horizon) (hx : x ∈ discountedDom L M t) :
    deriv (dualMultiplier M U t) x < 0 := by
  rw [(hasDerivAt_dualMultiplier M hU hInada hPoly hθ ht hx).deriv]
  exact inv_lt_zero.2 (deriv_dualExpectation_neg M hU hInada hPoly hθ ht
    (dualMultiplier_pos M hU hInada hPoly hθ ht hx))

end DualMultiplierAndJointPDE

/-! ### 2. `dualValueFun`, Strict Concavity, and Classical HJB Equation -/

section DualValueFunAndHJB

variable {d : ℕ}

/-- The dual-constructed value function `u(t, x) = E[U^{**}(I(Y(t, x) Z_{t,T}))]`. -/
def dualValueFun (M : BlackScholesMarket d) (U : ℝ → EReal) (t x : ℝ) : ℝ :=
  expectedConcaveEnv M U t (dualMultiplier M U t x)

theorem dualValueFun_def (M : BlackScholesMarket d) (U : ℝ → EReal) (t x : ℝ) :
    dualValueFun M U t x = expectedConcaveEnv M U t (dualMultiplier M U t x) := by rfl

/-- Duality relation `dualValueFun M U t x = v(t, Y(t, x)) + x * Y(t, x)`. -/
theorem dualValueFun_eq_expectedUtilityConj_add (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ}
    (ht : t < M.horizon) (hx : x ∈ discountedDom L M t) :
    dualValueFun M U t x =
      expectedUtilityConj M U t (dualMultiplier M U t x) + x * dualMultiplier M U t x := by
  rw [dualValueFun_def,
    expectedConcaveEnv_eq_expectedUtilityConj_add M hU hInada hPoly hθ ht
      (dualMultiplier_pos M hU hInada hPoly hθ ht hx),
    dualExpectation_dualMultiplier M hU hInada hPoly hθ ht hx, mul_comm]

/-- Joint `C²` regularity of `(t, x) ↦ dualValueFun M U t x` on `jointDiscountedDom L M`. -/
theorem contDiffOn_joint_dualValueFun (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) :
    ContDiffOn ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ dualValueFun M U p.1 p.2)
      (jointDiscountedDom L M) := by
  have hY := contDiffOn_joint_dualMultiplier M hU hInada hPoly hθ
  refine (((contDiffOn_joint_expectedUtilityConj M hU hInada hPoly hθ).comp
    (contDiffOn_fst.prodMk hY) fun p hp ↦ by
      rw [jointDiscountedDom_def] at hp
      exact ⟨hp.1, dualMultiplier_pos M hU hInada hPoly hθ hp.1 hp.2⟩).add
    (contDiffOn_snd.mul hY)).congr fun p hp ↦ by
      rw [jointDiscountedDom_def] at hp
      exact dualValueFun_eq_expectedUtilityConj_add M hU hInada hPoly hθ hp.1 hp.2

/-- Marginal value identity `\partial_x u(t, x) = Y(t, x)`. -/
theorem hasDerivAt_dualValueFun_x (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ}
    (ht : t < M.horizon) (hx : x ∈ discountedDom L M t) :
    HasDerivAt (dualValueFun M U t) (dualMultiplier M U t x) x := by
  have hY := hasDerivAt_dualMultiplier M hU hInada hPoly hθ ht hx
  have hV := hasDerivAt_expectedUtilityConj M hU hInada hPoly hθ ht
    (dualMultiplier_pos M hU hInada hPoly hθ ht hx)
  refine (((hV.comp x hY).add ((hasDerivAt_id x).mul hY)).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [(isOpen_discountedDom L M t).mem_nhds hx] with w hw
    exact dualValueFun_eq_expectedUtilityConj_add M hU hInada hPoly hθ ht hw
  · rw [dualExpectation_dualMultiplier M hU hInada hPoly hθ ht hx]; simp

/-- Second wealth derivative `\partial_{xx} u(t, x) = (\partial_y g(t, Y(t, x)))⁻¹`. -/
theorem hasDerivAt_deriv_dualValueFun_x (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ}
    (ht : t < M.horizon) (hx : x ∈ discountedDom L M t) :
    HasDerivAt (deriv (dualValueFun M U t))
      ((deriv (dualExpectation M U t) (dualMultiplier M U t x))⁻¹) x := by
  refine (hasDerivAt_dualMultiplier M hU hInada hPoly hθ ht hx).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_discountedDom L M t).mem_nhds hx] with w hw
  exact (hasDerivAt_dualValueFun_x M hU hInada hPoly hθ ht hw).deriv

/-- Strictly negative second wealth derivative `\partial_{xx} u(t, x) < 0`. -/
theorem deriv_deriv_dualValueFun_x_neg (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ}
    (ht : t < M.horizon) (hx : x ∈ discountedDom L M t) :
    deriv (deriv (dualValueFun M U t)) x < 0 := by
  rw [(hasDerivAt_deriv_dualValueFun_x M hU hInada hPoly hθ ht hx).deriv]
  exact inv_lt_zero.2 (deriv_dualExpectation_neg M hU hInada hPoly hθ ht
    (dualMultiplier_pos M hU hInada hPoly hθ ht hx))

/-- Strict monotonicity of `x ↦ dualValueFun M U t x` on `discountedDom L M t`. -/
theorem strictMonoOn_dualValueFun (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ}
    (ht : t < M.horizon) :
    StrictMonoOn (dualValueFun M U t) (discountedDom L M t) := by
  have hconv : Convex ℝ (discountedDom L M t) := by
    rw [discountedDom_def]; exact convex_Ioi _
  refine strictMonoOn_of_deriv_pos hconv
    (fun x hx ↦
      (hasDerivAt_dualValueFun_x M hU hInada hPoly hθ ht hx).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  have hx' : x ∈ discountedDom L M t := interior_subset hx
  rw [(hasDerivAt_dualValueFun_x M hU hInada hPoly hθ ht hx').deriv]
  exact dualMultiplier_pos M hU hInada hPoly hθ ht hx'

/-- Strict concavity of `x ↦ dualValueFun M U t x` on `discountedDom L M t`. -/
theorem strictConcaveOn_dualValueFun (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ}
    (ht : t < M.horizon) :
    StrictConcaveOn ℝ (discountedDom L M t) (dualValueFun M U t) := by
  have hconv : Convex ℝ (discountedDom L M t) := by
    rw [discountedDom_def]; exact convex_Ioi _
  refine strictConcaveOn_of_deriv2_neg' hconv
    (fun x hx ↦
      (hasDerivAt_dualValueFun_x M hU hInada hPoly hθ ht hx).continuousAt.continuousWithinAt)
    fun x hx ↦ deriv_deriv_dualValueFun_x_neg M hU hInada hPoly hθ ht hx

/-- Time-envelope derivative `\partial_t u(t, x) = (\partial_t v)(t, Y(t, x))`. -/
theorem hasDerivAt_dualValueFun_t (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ}
    (ht : t < M.horizon) (hx : x ∈ discountedDom L M t) :
    HasDerivAt (fun s ↦ dualValueFun M U s x)
      (deriv (fun s ↦ expectedUtilityConj M U s (dualMultiplier M U t x)) t) t := by
  set y : ℝ := dualMultiplier M U t x
  have hy : 0 < y := dualMultiplier_pos M hU hInada hPoly hθ ht hx
  have htx : (t, x) ∈ jointDiscountedDom L M := by
    rw [jointDiscountedDom_def]; exact ⟨ht, hx⟩
  have hY_t : DifferentiableAt ℝ ((fun p : ℝ × ℝ ↦ dualMultiplier M U p.1 p.2) ∘
      fun s ↦ (s, x)) t :=
    ((contDiffOn_joint_dualMultiplier M hU hInada hPoly hθ).contDiffAt
      ((isOpen_jointDiscountedDom L M).mem_nhds htx)).differentiableAt
      (by simp) |>.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hmem_ty : (t, y) ∈ Set.Iio M.horizon ×ˢ Set.Ioi (0 : ℝ) := ⟨ht, hy⟩
  have hV_fd := (((contDiffOn_joint_expectedUtilityConj M hU hInada hPoly hθ).contDiffAt
    ((isOpen_Iio.prod isOpen_Ioi).mem_nhds hmem_ty)).differentiableAt (by simp)).hasFDerivAt
  have hV10 : fderiv ℝ (fun p : ℝ × ℝ ↦ expectedUtilityConj M U p.1 p.2) (t, y) (1, 0) =
      deriv (fun s ↦ expectedUtilityConj M U s y) t :=
    (hV_fd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv.symm
  have hV01 : fderiv ℝ (fun p : ℝ × ℝ ↦ expectedUtilityConj M U p.1 p.2) (t, y) (0, 1) = -x := by
    have h1 : deriv (expectedUtilityConj M U t) y =
        fderiv ℝ (fun p : ℝ × ℝ ↦ expectedUtilityConj M U p.1 p.2) (t, y) (0, 1) :=
      (hV_fd.comp_hasDerivAt y ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))).deriv
    rw [(hasDerivAt_expectedUtilityConj M hU hInada hPoly hθ ht hy).deriv,
      dualExpectation_dualMultiplier M hU hInada hPoly hθ ht hx] at h1
    exact h1.symm
  have hnhds : {s : ℝ | (s, x) ∈ jointDiscountedDom L M} ∈ 𝓝 t :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      ((isOpen_jointDiscountedDom L M).mem_nhds htx)
  have hsum := (hV_fd.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_id t)
    hY_t.hasDerivAt)).add (hY_t.hasDerivAt.const_mul x)
  refine (hsum.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hnhds] with s hs
    rw [jointDiscountedDom_def] at hs
    exact dualValueFun_eq_expectedUtilityConj_add M hU hInada hPoly hθ hs.1 hs.2
  · set Y' : ℝ := deriv (fun s ↦ dualMultiplier M U s x) t
    have hvec : ((1 : ℝ), Y') = (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + Y' • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    change fderiv ℝ (fun p : ℝ × ℝ ↦ expectedUtilityConj M U p.1 p.2) (t, y) (1, Y') + x * Y' = _
    rw [hvec, map_add, map_smul, map_smul, hV10, hV01, smul_eq_mul, smul_eq_mul]; ring

/-- The second-order HJB differential operator `\mathcal{L}(t, x, \varphi; \pi)`. -/
def hjbOperator (M : BlackScholesMarket d) (t x : ℝ) (φ : ℝ → ℝ → ℝ)
    (π : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (M.rate * (x - ∑ i, π i) + ∑ i, M.drift i * π i) * deriv (φ t) x +
    (1 / 2) * (∑ j : Fin d, (M.vol.transpose.mulVec π.ofLp j) ^ 2) * deriv (deriv (φ t)) x

theorem hjbOperator_def (M : BlackScholesMarket d) (t x : ℝ) (φ : ℝ → ℝ → ℝ)
    (π : EuclideanSpace ℝ (Fin d)) :
    hjbOperator M t x φ π =
      (M.rate * (x - ∑ i, π i) + ∑ i, M.drift i * π i) * deriv (φ t) x +
        (1 / 2) * (∑ j : Fin d, (M.vol.transpose.mulVec π.ofLp j) ^ 2) * deriv (deriv (φ t)) x :=
  by rfl

/-- Explicit maximizing portfolio
`\pi^*(t, x) = -(\sigma^\top)^{-1} \theta Y(t, x) \partial_y g(t, Y(t, x))` for the HJB
Hamiltonian of `dualValueFun`. -/
def dualOptimalPortfolio (M : BlackScholesMarket d) (U : ℝ → EReal) (t x : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (M.vol.transpose⁻¹.mulVec
    (-(dualMultiplier M U t x * deriv (dualExpectation M U t) (dualMultiplier M U t x)) •
      M.marketPriceOfRisk.ofLp))

theorem dualOptimalPortfolio_def (M : BlackScholesMarket d) (U : ℝ → EReal) (t x : ℝ) :
    dualOptimalPortfolio M U t x =
      WithLp.toLp 2 (M.vol.transpose⁻¹.mulVec
        (-(dualMultiplier M U t x * deriv (dualExpectation M U t) (dualMultiplier M U t x)) •
          M.marketPriceOfRisk.ofLp)) :=
  by rfl

private lemma hjbOperator_dualValueFun_eq_quad (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ}
    (ht : t < M.horizon) (hx : x ∈ discountedDom L M t) (π : EuclideanSpace ℝ (Fin d)) :
    hjbOperator M t x (dualValueFun M U) π =
      M.rate * x * dualMultiplier M U t x -
        (1 / 2) * ‖M.marketPriceOfRisk‖ ^ 2 * (dualMultiplier M U t x) ^ 2 *
          deriv (dualExpectation M U t) (dualMultiplier M U t x) +
        (1 / 2) * (deriv (dualExpectation M U t) (dualMultiplier M U t x))⁻¹ *
          ∑ j : Fin d, (M.vol.transpose.mulVec π.ofLp j +
            M.marketPriceOfRisk j * dualMultiplier M U t x *
              deriv (dualExpectation M U t) (dualMultiplier M U t x)) ^ 2 := by
  set y : ℝ := dualMultiplier M U t x
  set g' : ℝ := deriv (dualExpectation M U t) y
  have hg'_ne : g' ≠ 0 :=
    (deriv_dualExpectation_neg M hU hInada hPoly hθ ht
      (dualMultiplier_pos M hU hInada hPoly hθ ht hx)).ne
  have hdrift : M.rate * (x - ∑ i, π i) + ∑ i, M.drift i * π i =
      M.rate * x + ∑ j : Fin d, M.marketPriceOfRisk j * M.vol.transpose.mulVec π.ofLp j := by
    have hvol : ∀ i : Fin d, M.drift i - M.rate = ∑ j : Fin d, M.vol i j * M.marketPriceOfRisk j :=
      fun i ↦ by
        have hi := congrFun M.vol_mulVec_marketPriceOfRisk i
        simpa [Matrix.mulVec, dotProduct, onesVec_apply] using hi.symm
    have h1 : M.rate * (x - ∑ i, π i) + ∑ i, M.drift i * π i =
        M.rate * x + ∑ i : Fin d, (M.drift i - M.rate) * π i := by
      rw [mul_sub, Finset.mul_sum, sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1]; congr 1
    calc ∑ i : Fin d, (M.drift i - M.rate) * π i
        = ∑ i : Fin d, ∑ j : Fin d, M.vol i j * M.marketPriceOfRisk j * π i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hvol i, Finset.sum_mul]
      _ = ∑ j : Fin d, M.marketPriceOfRisk j * M.vol.transpose.mulVec π.ofLp j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnormθ : ‖M.marketPriceOfRisk‖ ^ 2 = ∑ j : Fin d, (M.marketPriceOfRisk j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [hjbOperator_def, (hasDerivAt_dualValueFun_x M hU hInada hPoly hθ ht hx).deriv,
    (hasDerivAt_deriv_dualValueFun_x M hU hInada hPoly hθ ht hx).deriv, hdrift, hnormθ]
  change (M.rate * x + ∑ j : Fin d, M.marketPriceOfRisk j * M.vol.transpose.mulVec π.ofLp j) * y +
      (1 / 2) * (∑ j : Fin d, (M.vol.transpose.mulVec π.ofLp j) ^ 2) * g'⁻¹ =
    M.rate * x * y - (1 / 2) * (∑ j : Fin d, (M.marketPriceOfRisk j) ^ 2) * y ^ 2 * g' +
      (1 / 2) * g'⁻¹ * ∑ j : Fin d,
        (M.vol.transpose.mulVec π.ofLp j + M.marketPriceOfRisk j * y * g') ^ 2
  rw [add_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib,
    sub_eq_add_neg, add_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [hg'_ne]; ring

/-- Classical HJB equation for `dualValueFun` on `jointDiscountedDom L M`
(Eq. (5.7) / Eq. (5.8)), achieved at `dualOptimalPortfolio`. -/
theorem classical_hjb_dualValueFun (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ}
    (ht : t < M.horizon) (hx : x ∈ discountedDom L M t) :
    -((deriv (fun s ↦ dualValueFun M U s x) t : ℝ) : EReal) -
      ⨆ π : EuclideanSpace ℝ (Fin d), (hjbOperator M t x (dualValueFun M U) π : EReal) = 0 := by
  set y : ℝ := dualMultiplier M U t x
  set g' : ℝ := deriv (dualExpectation M U t) y
  have hy : 0 < y := dualMultiplier_pos M hU hInada hPoly hθ ht hx
  have hg'_neg : g' < 0 := deriv_dualExpectation_neg M hU hInada hPoly hθ ht hy
  set val : ℝ := M.rate * x * y - (1 / 2) * ‖M.marketPriceOfRisk‖ ^ 2 * y ^ 2 * g'
  have hle : ∀ π : EuclideanSpace ℝ (Fin d), hjbOperator M t x (dualValueFun M U) π ≤ val := by
    intro π
    rw [hjbOperator_dualValueFun_eq_quad M hU hInada hPoly hθ ht hx π]
    have hterm : (1 / 2) * g'⁻¹ *
        ∑ j : Fin d, (M.vol.transpose.mulVec π.ofLp j + M.marketPriceOfRisk j * y * g') ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (show (1 / 2) * g'⁻¹ ≤ 0 by linarith [inv_lt_zero.2 hg'_neg])
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    dsimp only [val, y, g'] at hterm ⊢
    linarith
  have heq_opt : hjbOperator M t x (dualValueFun M U) (dualOptimalPortfolio M U t x) = val := by
    rw [hjbOperator_dualValueFun_eq_quad M hU hInada hPoly hθ ht hx (dualOptimalPortfolio M U t x)]
    have hmul : M.vol.transpose.mulVec (dualOptimalPortfolio M U t x).ofLp =
        -(y * g') • M.marketPriceOfRisk.ofLp := by
      change M.vol.transpose.mulVec
        (M.vol.transpose⁻¹.mulVec (-(y * g') • M.marketPriceOfRisk.ofLp)) = _
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (by rw [Matrix.det_transpose]; exact M.isUnit_det_vol),
        Matrix.one_mulVec]
    have hzero : (∑ j : Fin d, (M.vol.transpose.mulVec (dualOptimalPortfolio M U t x).ofLp j +
        M.marketPriceOfRisk j * y * g') ^ 2) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [hmul]; simp only [Pi.smul_apply, smul_eq_mul]
        rw [show -(y * g') * M.marketPriceOfRisk j + M.marketPriceOfRisk j * y * g' = 0 by ring,
          sq, mul_zero]
    rw [hzero, mul_zero, add_zero]
  have hsup : (⨆ π : EuclideanSpace ℝ (Fin d),
      (hjbOperator M t x (dualValueFun M U) π : EReal)) = (val : EReal) :=
    le_antisymm (iSup_le fun π ↦ EReal.coe_le_coe_iff.2 (hle π))
      (heq_opt ▸ le_iSup (fun π ↦ (hjbOperator M t x (dualValueFun M U) π : EReal))
        (dualOptimalPortfolio M U t x))
  have hut : deriv (fun s ↦ dualValueFun M U s x) t = -val := by
    rw [(hasDerivAt_dualValueFun_t M hU hInada hPoly hθ ht hx).deriv]
    have hpde := dual_pde_expectedUtilityConj M hU hInada hPoly hθ ht hy
    have hVy : deriv (expectedUtilityConj M U t) y = -x := by
      rw [(hasDerivAt_expectedUtilityConj M hU hInada hPoly hθ ht hy).deriv,
        dualExpectation_dualMultiplier M hU hInada hPoly hθ ht hx]
    have hVyy : deriv (deriv (expectedUtilityConj M U t)) y = -g' := by
      have hdg := (((contDiffOn_dualExpectation M hU hInada hPoly hθ ht).contDiffAt
        (isOpen_Ioi.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt
      exact (hdg.neg.congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hy] with w hw
        exact (hasDerivAt_expectedUtilityConj M hU hInada hPoly hθ ht hw).deriv)).deriv
    rw [hVy, hVyy] at hpde; dsimp only [val]; linarith
  rw [hsup, hut, ← EReal.coe_neg, neg_neg, ← EReal.coe_sub, sub_self, EReal.coe_zero]

end DualValueFunAndHJB

/-! ### 3. Piecewise-AC Distributional Derivative Formula -/

section PiecewiseACDistributionalDerivative

variable {d : ℕ}

private lemma deriv_nonpos_of_antitoneOn_Ioi {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Ioi 0))
    {u : ℝ} (hu : 0 < u) : deriv f u ≤ 0 := by
  by_cases hd : DifferentiableAt ℝ f u
  · refine le_of_tendsto
      ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd.hasDerivAt.hasDerivWithinAt) ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : u < w)
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hf hu (lt_trans hu hw) hw.le))
      (sub_nonneg.2 hw.le)
  · rw [deriv_zero_of_not_differentiableAt hd]

private lemma tendsto_conjPoint_nhdsLT {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) {q : ℝ} (hq : 0 < q) :
    Tendsto (conjPoint U) (𝓝[<] q) (𝓝 (limUnder (𝓝[<] q) (conjPoint U))) := by
  have hlim := AntitoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 hq)
    ((antitoneOn_conjPoint hU hInada).mono fun _ (hz : _ ∈ Set.Ioo 0 q) ↦ hz.1)
    ⟨L, fun _ ⟨_, hz, hzeq⟩ ↦ hzeq ▸ L_le_conjPoint hU hInada hz.1⟩
  rw [hlim.limUnder_eq]; exact hlim

private lemma ibp_Ioc_piece {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_nn : ∀ u, 0 ≤ φ u) (hIφ'_int : IntegrableOn (fun u ↦ conjPoint U u * deriv φ u) (Set.Ioi 0))
    {p q Lp Lq : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (hAC : ∀ c e : ℝ, p < c → c < e → e < q → AbsolutelyContinuousOnInterval (conjPoint U) c e)
    (hLp : Tendsto (fun u ↦ conjPoint U u * φ u) (𝓝[>] p) (𝓝 Lp))
    (hLq : Tendsto (fun u ↦ conjPoint U u * φ u) (𝓝[<] q) (𝓝 Lq)) :
    IntegrableOn (fun u ↦ deriv (conjPoint U) u * φ u) (Set.Ioc p q) ∧
      -(∫ u in Set.Ioc p q, conjPoint U u * deriv φ u) =
        (∫ u in Set.Ioc p q, deriv (conjPoint U) u * φ u) + Lp - Lq := by
  let c : ℕ → ℝ := fun n ↦ p + (q - p) / (3 * ((n : ℝ) + 1))
  let e : ℕ → ℝ := fun n ↦ q - (q - p) / (3 * ((n : ℝ) + 1))
  have hstep_pos : ∀ n : ℕ, 0 < (q - p) / (3 * ((n : ℝ) + 1)) := fun _ ↦
    div_pos (sub_pos.2 hpq) (by positivity)
  have hstep_tend : Tendsto (fun n : ℕ ↦ (q - p) / (3 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
  have hc_gt : ∀ n, p < c n := fun n ↦ by dsimp only [c]; linarith [hstep_pos n]
  have he_lt : ∀ n, e n < q := fun n ↦ by dsimp only [e]; linarith [hstep_pos n]
  have hce : ∀ n, c n < e n := fun n ↦ by
    have hstep_le : (q - p) / (3 * ((n : ℝ) + 1)) ≤ (q - p) / 3 :=
      div_le_div_of_nonneg_left (sub_pos.2 hpq).le (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp only [c, e]; linarith [sub_pos.2 hpq]
  have hc_tend : Tendsto c atTop (𝓝[>] p) := tendsto_nhdsWithin_iff.2
    ⟨by simpa only [add_zero] using tendsto_const_nhds.add hstep_tend, Eventually.of_forall hc_gt⟩
  have he_tend : Tendsto e atTop (𝓝[<] q) := tendsto_nhdsWithin_iff.2
    ⟨by simpa only [sub_zero] using tendsto_const_nhds.sub hstep_tend, Eventually.of_forall he_lt⟩
  have hφ_c1 : ContDiff ℝ 1 φ := hφ_cd.of_le (WithTop.coe_le_coe.2 le_top)
  have hibp : ∀ n : ℕ, (∫ u in Set.Ioc (c n) (e n), deriv (conjPoint U) u * φ u) =
      conjPoint U (e n) * φ (e n) - conjPoint U (c n) * φ (c n) -
        ∫ u in Set.Ioc (c n) (e n), conjPoint U u * deriv φ u := fun n ↦ by
    have h1 := (hAC (c n) (e n) (hc_gt n) (hce n) (he_lt n)).integral_mul_deriv_eq_deriv_mul
      hφ_c1.contDiffOn.absolutelyContinuousOnInterval
    rw [intervalIntegral.integral_of_le (hce n).le,
      intervalIntegral.integral_of_le (hce n).le] at h1
    linarith
  have hfi : ∀ n : ℕ, IntegrableOn (fun u ↦ deriv (conjPoint U) u * φ u) (Set.Ioc (c n) (e n)) :=
    fun n ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le (hce n).le).1
      ((hAC (c n) (e n) (hc_gt n) (hce n) (he_lt n)).intervalIntegrable_deriv.mul_continuousOn
        hφ_cd.continuous.continuousOn)
  have hcover : AECover (volume.restrict (Set.Ioc p q)) atTop (fun n ↦ Set.Ioc (c n) (e n)) :=
    aecover_Ioc_of_Ioc (hc_tend.mono_right nhdsWithin_le_nhds)
      (he_tend.mono_right nhdsWithin_le_nhds)
  have htend_Ioc : ∀ {f : ℝ → ℝ}, IntegrableOn f (Set.Ioc p q) →
      Tendsto (fun n ↦ ∫ u in Set.Ioc (c n) (e n), f u) atTop (𝓝 (∫ u in Set.Ioc p q, f u)) := by
    intro f hf
    refine (hcover.integral_tendsto_of_countably_generated hf).congr fun n ↦ ?_
    rw [Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.2 (Set.Ioc_subset_Ioc (hc_gt n).le (he_lt n).le)]
  have hlim_rhs : Tendsto (fun n : ℕ ↦ conjPoint U (e n) * φ (e n) - conjPoint U (c n) * φ (c n) -
        ∫ u in Set.Ioc (c n) (e n), conjPoint U u * deriv φ u)
      atTop (𝓝 (Lq - Lp - ∫ u in Set.Ioc p q, conjPoint U u * deriv φ u)) :=
    ((hLq.comp he_tend).sub (hLp.comp hc_tend)).sub
      (htend_Ioc (hIφ'_int.mono_set fun _ hu ↦ lt_of_le_of_lt hp hu.1))
  have hnorm_eq : ∀ n : ℕ, (∫ u in Set.Ioc (c n) (e n), ‖deriv (conjPoint U) u * φ u‖) =
      -(conjPoint U (e n) * φ (e n) - conjPoint U (c n) * φ (c n) -
        ∫ u in Set.Ioc (c n) (e n), conjPoint U u * deriv φ u) := fun n ↦ by
    rw [← hibp n, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (deriv_nonpos_of_antitoneOn_Ioi (antitoneOn_conjPoint hU hInada)
        (lt_of_le_of_lt hp (lt_trans (hc_gt n) hu.1))) (hφ_nn u))]
  obtain ⟨B, hB⟩ := hlim_rhs.neg.isBoundedUnder_le
  have hint : IntegrableOn (fun u ↦ deriv (conjPoint U) u * φ u) (Set.Ioc p q) :=
    integrableOn_Ioc_of_intervalIntegral_norm_bounded (I := B) hfi
      (hc_tend.mono_right nhdsWithin_le_nhds) (he_tend.mono_right nhdsWithin_le_nhds)
      ((Filter.eventually_map.1 hB).mono fun n hn ↦ by rw [hnorm_eq n]; exact hn)
  have heq := tendsto_nhds_unique (htend_Ioc hint) (hlim_rhs.congr fun n ↦ (hibp n).symm)
  exact ⟨hint, by linarith⟩

private lemma ibp_Ioi_tail {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_nn : ∀ u, 0 ≤ φ u) (hIφ'_int : IntegrableOn (fun u ↦ conjPoint U u * deriv φ u) (Set.Ioi 0))
    {p : ℝ} (hp : 0 < p)
    (hAC : ∀ c e : ℝ, p ≤ c → c < e → AbsolutelyContinuousOnInterval (conjPoint U) c e)
    (hLinf : Tendsto (fun u ↦ conjPoint U u * φ u) atTop (𝓝 0)) :
    IntegrableOn (fun u ↦ deriv (conjPoint U) u * φ u) (Set.Ioi p) ∧
      -(∫ u in Set.Ioi p, conjPoint U u * deriv φ u) =
        (∫ u in Set.Ioi p, deriv (conjPoint U) u * φ u) + conjPoint U p * φ p := by
  let b : ℕ → ℝ := fun n ↦ p + ((n : ℝ) + 1)
  have hb_gt : ∀ n : ℕ, p < b n := fun n ↦ by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb_tend : Tendsto b atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hφ_c1 : ContDiff ℝ 1 φ := hφ_cd.of_le (WithTop.coe_le_coe.2 le_top)
  have hibp : ∀ n : ℕ, (∫ u in p..b n, deriv (conjPoint U) u * φ u) =
      conjPoint U (b n) * φ (b n) - conjPoint U p * φ p -
        ∫ u in p..b n, conjPoint U u * deriv φ u := fun n ↦ by
    have h1 := (hAC p (b n) le_rfl (hb_gt n)).integral_mul_deriv_eq_deriv_mul
      hφ_c1.contDiffOn.absolutelyContinuousOnInterval
    linarith
  have hfi : ∀ n : ℕ, IntegrableOn (fun u ↦ deriv (conjPoint U) u * φ u) (Set.Ioc p (b n)) :=
    fun n ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le (hb_gt n).le).1
      ((hAC p (b n) le_rfl (hb_gt n)).intervalIntegrable_deriv.mul_continuousOn
        hφ_cd.continuous.continuousOn)
  have hlim_rhs : Tendsto (fun n : ℕ ↦ conjPoint U (b n) * φ (b n) - conjPoint U p * φ p -
        ∫ u in p..b n, conjPoint U u * deriv φ u)
      atTop (𝓝 (0 - conjPoint U p * φ p - ∫ u in Set.Ioi p, conjPoint U u * deriv φ u)) :=
    ((hLinf.comp hb_tend).sub tendsto_const_nhds).sub
      (intervalIntegral_tendsto_integral_Ioi p
        (hIφ'_int.mono_set fun _ hu ↦ lt_trans hp hu) hb_tend)
  have hnorm_eq : ∀ n : ℕ, (∫ u in p..b n, ‖deriv (conjPoint U) u * φ u‖) =
      -(conjPoint U (b n) * φ (b n) - conjPoint U p * φ p -
        ∫ u in p..b n, conjPoint U u * deriv φ u) := fun n ↦ by
    rw [← hibp n, intervalIntegral.integral_of_le (hb_gt n).le,
      intervalIntegral.integral_of_le (hb_gt n).le, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (deriv_nonpos_of_antitoneOn_Ioi (antitoneOn_conjPoint hU hInada) (lt_trans hp hu.1))
      (hφ_nn u))]
  obtain ⟨B, hB⟩ := hlim_rhs.neg.isBoundedUnder_le
  have hint : IntegrableOn (fun u ↦ deriv (conjPoint U) u * φ u) (Set.Ioi p) :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded B p hfi hb_tend
      ((Filter.eventually_map.1 hB).mono fun n hn ↦ by rw [hnorm_eq n]; exact hn)
  have heq := tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi p hint hb_tend)
    (hlim_rhs.congr fun n ↦ (hibp n).symm)
  exact ⟨hint, by linarith⟩

private lemma ibp_Ioi_piecewise {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_nn : ∀ u, 0 ≤ φ u) (hIφ'_int : IntegrableOn (fun u ↦ conjPoint U u * deriv φ u) (Set.Ioi 0))
    (hLinf : Tendsto (fun u ↦ conjPoint U u * φ u) atTop (𝓝 0)) :
    ∀ (m : ℕ) (a : Fin m → ℝ) (p Lp : ℝ), 0 ≤ p → StrictMono a → (∀ j, p < a j) →
      (∀ c e : ℝ, p < c → c < e → (∀ j : Fin m, a j ∉ Set.Icc c e) →
        AbsolutelyContinuousOnInterval (conjPoint U) c e) →
      Tendsto (fun u ↦ conjPoint U u * φ u) (𝓝[>] p) (𝓝 Lp) →
      IntegrableOn (fun u ↦ deriv (conjPoint U) u * φ u) (Set.Ioi p) ∧
        -(∫ u in Set.Ioi p, conjPoint U u * deriv φ u) =
          (∫ u in Set.Ioi p, deriv (conjPoint U) u * φ u) + Lp +
            ∑ j : Fin m, (conjPoint U (a j) - limUnder (𝓝[<] a j) (conjPoint U)) * φ (a j) := by
  intro m
  induction m with
  | zero =>
    intro a p Lp hp _ _ hAC hLp
    have hcont1 : ContinuousAt (conjPoint U) (p + 1) := by
      have h1 := (hAC (p + 1 / 2) (p + 3 / 2) (by linarith) (by linarith)
        (fun j ↦ Fin.elim0 j)).continuousOn
      rw [uIcc_of_le (by linarith)] at h1
      exact h1.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    obtain ⟨hint1, heq1⟩ := ibp_Ioc_piece hU hInada hφ_cd hφ_nn hIφ'_int hp (lt_add_one p)
      (fun c e hc hce _ ↦ hAC c e hc hce (fun j ↦ Fin.elim0 j)) hLp
      ((hcont1.tendsto.mul hφ_cd.continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
    obtain ⟨hint2, heq2⟩ := ibp_Ioi_tail hU hInada hφ_cd hφ_nn hIφ'_int (by linarith : 0 < p + 1)
      (fun c e hc hce ↦ hAC c e (by linarith) hce (fun j ↦ Fin.elim0 j)) hLinf
    have hunion := Set.Ioc_union_Ioi_eq_Ioi (by linarith : p ≤ p + 1)
    refine ⟨hunion ▸ hint1.union hint2, ?_⟩
    rw [← hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hIφ'_int.mono_set fun _ hu ↦ lt_of_le_of_lt hp hu.1)
      (hIφ'_int.mono_set fun _ (hu : p + 1 < _) ↦ lt_trans (by linarith) hu),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]; linarith
  | succ m ih =>
    intro a p Lp hp hmono hpa hAC hLp
    have ha0_pos : 0 < a 0 := lt_of_le_of_lt hp (hpa 0)
    obtain ⟨hint1, heq1⟩ := ibp_Ioc_piece hU hInada hφ_cd hφ_nn hIφ'_int hp (hpa 0)
      (fun c e hc hce he ↦ hAC c e hc hce fun j hmem ↦ by
        linarith [hmono.monotone (Fin.zero_le j), hmem.2])
      hLp ((tendsto_conjPoint_nhdsLT hU hInada ha0_pos).mul
        (hφ_cd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    obtain ⟨hint2, heq2⟩ := ih (fun j : Fin m ↦ a j.succ) (a 0) (conjPoint U (a 0) * φ (a 0))
      ha0_pos.le (fun _ _ hij ↦ hmono (Fin.succ_lt_succ_iff.2 hij))
      (fun j ↦ hmono (Fin.succ_pos j))
      (fun c e hc hce hnot ↦ hAC c e (lt_trans (hpa 0) hc) hce fun j hmem ↦
        Fin.cases (fun h0 ↦ by linarith [h0.1]) (fun k hk ↦ hnot k hk) j hmem)
      (((continuousWithinAt_Ici_conjPoint hU hInada ha0_pos).tendsto.mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)).mul
        (hφ_cd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    have hunion := Set.Ioc_union_Ioi_eq_Ioi (hpa 0).le
    refine ⟨hunion ▸ hint1.union hint2, ?_⟩
    rw [← hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hIφ'_int.mono_set fun _ hu ↦ lt_of_le_of_lt hp hu.1)
      (hIφ'_int.mono_set fun _ hu ↦ lt_trans ha0_pos hu),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2,
      Fin.sum_univ_succ]
    linarith

/-- Piecewise absolutely continuous distributional derivative formula
(Eq. (5.6)): if `conjPoint U` is locally absolutely continuous off
a finite strictly increasing positive jump set `a : Fin m → ℝ`, then
`\partial_y g(t, y)` decomposes into the Lebesgue integral of `z² I'(y z) f_{Z_{t,T}}(z)` plus
the discrete jump sum at `a j`. -/
theorem deriv_dualExpectation_eq_piecewise_ac (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ}
    (ht : t < M.horizon) (hy : 0 < y) {m : ℕ} {a : Fin m → ℝ} (hmono : StrictMono a)
    (hpos : ∀ j : Fin m, 0 < a j)
    (hAC : ∀ c e : ℝ, 0 < c → c < e → (∀ j : Fin m, a j ∉ Set.Icc c e) →
      AbsolutelyContinuousOnInterval (conjPoint U) c e) :
    deriv (dualExpectation M U t) y =
      (∫ z in Set.Ioi 0, z ^ 2 * deriv (conjPoint U) (y * z) * pricingRatioPDF M t z) +
        ∑ j : Fin m, (conjPoint U (a j) - limUnder (𝓝[<] a j) (conjPoint U)) *
          ((a j) ^ 2 / y ^ 3) * pricingRatioPDF M t (a j / y) := by
  let ψS : 𝓢(ℝ, ℝ) := (weightedPricingRatioSchwartz M hθ ht : schwartzHalfLine)
  have hψS_eq : ∀ z : ℝ, ψS z = weightedPricingRatioPDF M t z :=
    weightedPricingRatioSchwartz_apply M hθ ht
  have hψS_mem : ψS ∈ schwartzHalfLine := (weightedPricingRatioSchwartz M hθ ht).2
  let φ : ℝ → ℝ := fun u ↦ u * ψS (u / y)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    contDiff_id.mul ((ψS.smooth ⊤).comp (contDiff_id.div_const y))
  have hφ_nn : ∀ u : ℝ, 0 ≤ φ u := fun u ↦ by
    dsimp only [φ]; rw [hψS_eq, weightedPricingRatioPDF_def]
    by_cases hu : 0 < u
    · exact mul_nonneg hu.le (mul_nonneg (div_pos hu hy).le (pricingRatioPDF_nonneg M t (u / y)))
    · rw [pricingRatioPDF_nonpos M t (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hu) hy.le)]; simp
  have hderiv_φ : ∀ u : ℝ,
      deriv φ u = weightedPricingRatioPDF M t (u / y) +
        (u / y) * deriv (weightedPricingRatioPDF M t) (u / y) := fun u ↦ by
    have h1 : HasDerivAt ψS (deriv ψS (u / y)) (u / y) :=
      ((ψS.smooth ⊤).differentiable (by simp) _).hasDerivAt
    have h2 : HasDerivAt φ (1 * ψS (u / y) + u * (deriv ψS (u / y) * (1 / y))) u :=
      (hasDerivAt_id u).mul (h1.comp u ((hasDerivAt_id u).div_const y))
    rw [h2.deriv, show ψS = weightedPricingRatioPDF M t from funext hψS_eq]; ring
  have hIφ'_int : IntegrableOn (fun u ↦ conjPoint U u * deriv φ u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      (((hasHalfLineTemperedGrowth_conjPoint hU hInada hPoly).integrableOn_mul
        (scaleHalfLine y hy (weightedPricingRatioSchwartz M hθ ht))).sub
        (((hasHalfLineTemperedGrowth_conjPoint hU hInada hPoly).integrableOn_mul
          (scaleHalfLineDeriv y hy (weightedPricingRatioSchwartz M hθ ht))).const_mul y))
      (fun u _ ↦ by
        simp only [Pi.sub_apply, scaleHalfLine_apply_coe, scaleHalfLineDeriv_apply_coe, hderiv_φ u,
          show ((weightedPricingRatioSchwartz M hθ ht : schwartzHalfLine) : 𝓢(ℝ, ℝ)) =
            weightedPricingRatioPDF M t from funext hψS_eq]
        field_simp [hy.ne']; ring) measurableSet_Ioi
  have hL0 : Tendsto (fun u ↦ conjPoint U u * φ u) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨_, α₀, _, ht0, _⟩ :=
      (hasHalfLineTemperedGrowth_def _).1 (hasHalfLineTemperedGrowth_conjPoint hU hInada hPoly)
    set C : ℝ := SchwartzMap.seminorm ℝ 0 α₀ ψS
    have hcu : Tendsto (fun u : ℝ ↦ C / y ^ α₀ * u) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun u : ℝ ↦ C / y ^ α₀ * u) := continuous_const.mul continuous_id
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ (by simpa using ht0.mul hcu)
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    have hbd_ψ := abs_iteratedDeriv_le_seminorm_mul_pow hψS_mem 0 α₀ (u / y)
    simp only [iteratedDeriv_zero, zero_add, abs_of_pos (div_pos hu hy)] at hbd_ψ
    dsimp only [φ, C]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hu, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hbd_ψ (mul_nonneg (abs_nonneg _) hu.le)).trans_eq
      (by rw [div_pow]; field_simp [hy.ne'])
  have hLinf : Tendsto (fun u ↦ conjPoint U u * φ u) atTop (𝓝 0) := by
    have hφ_lim : Tendsto φ atTop (𝓝 0) := by
      set C : ℝ := SchwartzMap.seminorm ℝ 2 0 ψS
      refine squeeze_zero_norm' ?_ (by simpa using tendsto_inv_atTop_zero.const_mul (C * y ^ 2))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u (hu : 0 < u)
      have hbd := SchwartzMap.le_seminorm ℝ 2 0 ψS (u / y)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (div_pos hu hy)] at hbd
      dsimp only [φ, C]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu]
      exact (mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity)).2 hbd) hu.le).trans_eq
        (by field_simp [hu.ne', hy.ne'])
    simpa using (tendsto_conjPoint_atTop hU hInada).mul hφ_lim
  obtain ⟨_, hibp⟩ := ibp_Ioi_piecewise hU hInada hφ_cd hφ_nn hIφ'_int hLinf m a 0 0 le_rfl
    hmono hpos hAC hL0
  rw [(hasDerivAt_dualExpectation M hU hInada hPoly hθ ht hy).deriv]
  have hLHS : -(1 / y ^ 2) * ∫ u in Set.Ioi 0, conjPoint U u *
        (weightedPricingRatioPDF M t (u / y) +
          (u / y) * deriv (weightedPricingRatioPDF M t) (u / y)) =
      (1 / y ^ 2) * (-(∫ u in Set.Ioi 0, conjPoint U u * deriv φ u)) := by
    have hcongr : (∫ u in Set.Ioi 0, conjPoint U u *
          (weightedPricingRatioPDF M t (u / y) +
            (u / y) * deriv (weightedPricingRatioPDF M t) (u / y))) =
        ∫ u in Set.Ioi 0, conjPoint U u * deriv φ u :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [hderiv_φ u]
    rw [hcongr]; ring
  rw [hLHS, hibp, add_zero, mul_add]
  congr 1
  · have hcov := integral_comp_mul_left_Ioi (fun u ↦ deriv (conjPoint U) u * φ u) 0 hy
    simp only [mul_zero, smul_eq_mul] at hcov
    rw [show (1 / y ^ 2) * ∫ u in Set.Ioi 0, deriv (conjPoint U) u * φ u =
        (1 / y) * (y⁻¹ * ∫ u in Set.Ioi 0, deriv (conjPoint U) u * φ u) by
      field_simp [hy.ne'], ← hcov, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
      simp only [φ, hψS_eq, weightedPricingRatioPDF_def, mul_div_cancel_left₀ z hy.ne']
      field_simp [hy.ne']
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [φ, hψS_eq, weightedPricingRatioPDF_def]; field_simp [hy.ne']

end PiecewiseACDistributionalDerivative

attribute [nolint defsWithUnderscore] dualValueFun hjbOperator dualOptimalPortfolio

end Papers.arxiv_2604_14924

end
