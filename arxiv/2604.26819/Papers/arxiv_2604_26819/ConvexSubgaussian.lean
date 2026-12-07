module

/- Source paper attribution (adapted work):
   Adapted from: Yihan Zhang, "Sharp One-Dimensional Sub-Gaussian Comparison in Convex Order",
   arXiv:2604.26819 (v2), https://arxiv.org/abs/2604.26819. Copyright (c) 2026 Yihan Zhang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import PaperLib.Probability.ConvexOrder.CallOption
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import TauCeti.Probability.Distributions.Gaussian.LowDimension
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Relations
import TauCeti.Probability.Distributions.TruncatedNormal.Moments

/-!
# Sub-Gaussian Comparison Constants, Stop-Loss Reductions, and Gaussian Maxima

This module develops random-variable convex order, stop-loss reductions, two-point threshold laws,
Gaussian stop-loss formulas, and Gaussian maximum asymptotics for sub-Gaussian convex comparison:

1. Random-variable convex domination (`ProbabilityTheory.IsRVConvexOrderLe`), pushforward law
   equivalence with `ProbabilityTheory.IsConvexOrderLe`, and automatic left integrability
   (`ProbabilityTheory.IsConvexOrderLe.integrable_left_of_convexOn`) on finite-dimensional Borel
   spaces.
2. One-dimensional stop-loss transforms (`ProbabilityTheory.stopLoss`), equal-mean stop-loss
   characterizations of convex order, centering of $1$-sub-Gaussian variables, and preservation of
   $1$-sub-Gaussianity under standard Gaussian convex domination.
3. Sub-Gaussian comparison sets and constants (`ProbabilityTheory.subgaussianComparisonSet1D`,
   `ProbabilityTheory.cmgf`, `ProbabilityTheory.subgaussianComparisonSet`,
   `ProbabilityTheory.cmgfDim`), unit-sphere projection equivalence, Euclidean measurability and
   integrability, universe-polymorphic RV equivalences, and `cmgfDim 1 = cmgf`.
4. Conditional tail means (`ProbabilityTheory.upperTailCondMean`,
   `ProbabilityTheory.lowerTailCondMean`) and two-point threshold laws
   (`ProbabilityTheory.thresholdTwoPointLaw`) preserving $1$-sub-Gaussianity and stop-loss values.
5. Explicit Gaussian stop-loss formula, derivative, tangent lower bounds, and
   $\mathbb{E}[|G|] = \sqrt{2 / \pi}$.
6. Expected Gaussian maximum `ProbabilityTheory.gaussianMaxMean` ($m_d$), closed forms for
   $d \in \{0, 1, 2, 3\}$, positivity for $d \ge 2$, upper bound $\sqrt{2 \log d}$, and
   $m_d / \sqrt{2 \log d} \to 1$.

## Main declarations

* `ProbabilityTheory.IsRVConvexOrderLe`,
  `ProbabilityTheory.isRVConvexOrderLe_iff_isConvexOrderLe_map`,
  `ProbabilityTheory.IsConvexOrderLe.integrable_left_of_convexOn`.
* `ProbabilityTheory.stopLoss`,
  `ProbabilityTheory.isConvexOrderLe_iff_integral_eq_and_callPriceMeasure_le`,
  `ProbabilityTheory.isRVConvexOrderLe_iff_integral_eq_and_stopLoss_le`,
  `ProbabilityTheory.integral_eq_zero_of_hasSubgaussianMGF_one`,
  `ProbabilityTheory.hasSubgaussianMGF_one_of_isConvexOrderLe_gaussianReal`,
  `ProbabilityTheory.hasSubgaussianMGF_one_of_isRVConvexOrderLe_gaussianReal`.
* `ProbabilityTheory.subgaussianComparisonSet1D`, `ProbabilityTheory.cmgf`,
  `ProbabilityTheory.subgaussianComparisonSet`, `ProbabilityTheory.cmgfDim`,
  `ProbabilityTheory.isSubgaussianVec_one_iff_forall_mem_sphere`,
  `ProbabilityTheory.IsSubgaussianVec.aemeasurable_euclideanSpace`,
  `ProbabilityTheory.IsSubgaussianVec.integrable_euclideanSpace`,
  `ProbabilityTheory.mem_subgaussianComparisonSet1D_iff_forall_rv`,
  `ProbabilityTheory.mem_subgaussianComparisonSet_iff_forall_rv`,
  `ProbabilityTheory.subgaussianComparisonSet_one_eq`, `ProbabilityTheory.cmgfDim_one`.
* `ProbabilityTheory.upperTailCondMean`, `ProbabilityTheory.lowerTailCondMean`,
  `ProbabilityTheory.thresholdTwoPointLaw`,
  `ProbabilityTheory.isProbabilityMeasure_thresholdTwoPointLaw`,
  `ProbabilityTheory.hasSubgaussianMGF_thresholdTwoPointLaw`,
  `ProbabilityTheory.stopLoss_thresholdTwoPointLaw`, `ProbabilityTheory.lt_upperTailCondMean`,
  `ProbabilityTheory.lowerTailCondMean_le`, `ProbabilityTheory.weighted_sum_tailCondMean_eq_zero`,
  `ProbabilityTheory.upperTailCondMean_pos`.
* `ProbabilityTheory.stopLoss_mul_gaussianReal`,
  `ProbabilityTheory.hasDerivAt_stopLoss_mul_gaussianReal`,
  `ProbabilityTheory.mul_gaussianPDFReal_sub_mul_le_stopLoss_mul_gaussianReal`,
  `ProbabilityTheory.mul_gaussianPDFReal_quantile_sub_mul_le_stopLoss_mul_gaussianReal`,
  `ProbabilityTheory.integral_abs_stdGaussianReal`.
* `ProbabilityTheory.gaussianMaxMean`, `ProbabilityTheory.gaussianMaxMean_eq_of_iIndepFun`,
  `ProbabilityTheory.gaussianMaxMean_two`, `ProbabilityTheory.gaussianMaxMean_three`,
  `ProbabilityTheory.gaussianMaxMean_pos`, `ProbabilityTheory.gaussianMaxMean_le_sqrt_two_mul_log`,
  `ProbabilityTheory.tendsto_gaussianMaxMean_div_sqrt_two_mul_log`.

## Source correspondence

Corresponds to `cx_mgf.tex` (`arXiv:2604.26819v2`):
* `\label{eqn:notion2}` (lines 86, 153): `isSubgaussianVec_one_iff_forall_mem_sphere`.
* `\label{eqn:subG}`, `\label{eqn:defc}` (lines 116–124, 154–161): `IsRVConvexOrderLe`,
  `subgaussianComparisonSet1D`, `cmgf`, `subgaussianComparisonSet`, `cmgfDim`,
  `mem_subgaussianComparisonSet1D_iff_forall_rv`, `mem_subgaussianComparisonSet_iff_forall_rv`,
  `subgaussianComparisonSet_one_eq`, `cmgfDim_one`.
* Unlabelled remark after `\label{rk:compare}` (lines 148–151):
  `IsConvexOrderLe.integrable_left_of_convexOn`,
  `hasSubgaussianMGF_one_of_isConvexOrderLe_gaussianReal`,
  `hasSubgaussianMGF_one_of_isRVConvexOrderLe_gaussianReal`.
* `\label{eqn:sigmad}`, `\label{rk:highd}` (lines 180, 196, 212–216): `gaussianMaxMean`,
  `gaussianMaxMean_eq_of_iIndepFun`, `gaussianMaxMean_three`, `gaussianMaxMean_pos`,
  `gaussianMaxMean_le_sqrt_two_mul_log`, `tendsto_gaussianMaxMean_div_sqrt_two_mul_log`.
* `\label{prop:hinge}` (lines 265–271): `stopLoss`,
  `isConvexOrderLe_iff_integral_eq_and_callPriceMeasure_le`,
  `isRVConvexOrderLe_iff_integral_eq_and_stopLoss_le`.
* `\label{lem:center}` (lines 275–296): `integral_eq_zero_of_hasSubgaussianMGF_one`.
* `\label{eqn:Y}`, `\label{lem:Y}` (lines 318–367): `upperTailCondMean`, `lowerTailCondMean`,
  `thresholdTwoPointLaw`, `isProbabilityMeasure_thresholdTwoPointLaw`,
  `hasSubgaussianMGF_thresholdTwoPointLaw`, `stopLoss_thresholdTwoPointLaw`,
  `lt_upperTailCondMean`, `lowerTailCondMean_le`, `weighted_sum_tailCondMean_eq_zero`,
  `upperTailCondMean_pos`.
* `\label{eqn:explicit}`, `\label{eqn:trivial}`, `\label{eqn:lb}`, `\label{eqn:emerge}`
  (lines 432–466, 505): `stopLoss_mul_gaussianReal`, `hasDerivAt_stopLoss_mul_gaussianReal`,
  `neg_le_stopLoss_mul_gaussianReal`, `mul_gaussianPDFReal_sub_mul_le_stopLoss_mul_gaussianReal`,
  `mul_gaussianPDFReal_quantile_sub_mul_le_stopLoss_mul_gaussianReal`,
  `integral_abs_stdGaussianReal`.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_26819

/-! ### 1. Random-variable convex order and finite-dimensional left integrability -/

section RandomVariableConvexOrder

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Random variable `X : Ω → E` under `P` is dominated in **convex order** by `Y : Ω' → E` under
`Q` if both are Bochner integrable and `∫ ω, f (X ω) ∂P ≤ ∫ ω', f (Y ω') ∂Q` holds for all convex
`f : E → ℝ` on `Set.univ` with integrable compositions. -/
def IsRVConvexOrderLe (X : Ω → E) (P : Measure Ω) (Y : Ω' → E) (Q : Measure Ω') : Prop :=
  Integrable X P ∧ Integrable Y Q ∧
    ∀ ⦃f : E → ℝ⦄, ConvexOn ℝ Set.univ f →
      Integrable (fun ω ↦ f (X ω)) P → Integrable (fun ω' ↦ f (Y ω')) Q →
      ∫ ω, f (X ω) ∂P ≤ ∫ ω', f (Y ω') ∂Q

lemma isRVConvexOrderLe_def (X : Ω → E) (P : Measure Ω) (Y : Ω' → E) (Q : Measure Ω') :
    IsRVConvexOrderLe X P Y Q =
      (Integrable X P ∧ Integrable Y Q ∧
        ∀ ⦃f : E → ℝ⦄, ConvexOn ℝ Set.univ f →
          Integrable (fun ω ↦ f (X ω)) P → Integrable (fun ω' ↦ f (Y ω')) Q →
          ∫ ω, f (X ω) ∂P ≤ ∫ ω', f (Y ω') ∂Q) := by rfl

@[simp, grind =]
lemma isRVConvexOrderLe_iff {X : Ω → E} {P : Measure Ω} {Y : Ω' → E} {Q : Measure Ω'} :
    IsRVConvexOrderLe X P Y Q ↔
      Integrable X P ∧ Integrable Y Q ∧
        ∀ ⦃f : E → ℝ⦄, ConvexOn ℝ Set.univ f →
          Integrable (fun ω ↦ f (X ω)) P → Integrable (fun ω' ↦ f (Y ω')) Q →
          ∫ ω, f (X ω) ∂P ≤ ∫ ω', f (Y ω') ∂Q := by rfl

lemma IsRVConvexOrderLe.integrable_left {X : Ω → E} {P : Measure Ω} {Y : Ω' → E} {Q : Measure Ω'}
    (h : IsRVConvexOrderLe X P Y Q) : Integrable X P := h.1

lemma IsRVConvexOrderLe.integrable_right {X : Ω → E} {P : Measure Ω} {Y : Ω' → E} {Q : Measure Ω'}
    (h : IsRVConvexOrderLe X P Y Q) : Integrable Y Q := h.2.1

lemma IsRVConvexOrderLe.integral_le {X : Ω → E} {P : Measure Ω} {Y : Ω' → E} {Q : Measure Ω'}
    (h : IsRVConvexOrderLe X P Y Q) {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hfX : Integrable (fun ω ↦ f (X ω)) P) (hfY : Integrable (fun ω' ↦ f (Y ω')) Q) :
    ∫ ω, f (X ω) ∂P ≤ ∫ ω', f (Y ω') ∂Q := h.2.2 hf hfX hfY

/-- On a finite-dimensional Borel real normed space `E`, random-variable convex domination for a.e.
measurable `X` and `Y` is equivalent to `IsConvexOrderLe (P.map X) (Q.map Y)`. -/
theorem isRVConvexOrderLe_iff_isConvexOrderLe_map [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {X : Ω → E} {P : Measure Ω} {Y : Ω' → E} {Q : Measure Ω'}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y Q) :
    IsRVConvexOrderLe X P Y Q ↔ IsConvexOrderLe (P.map X) (Q.map Y) := by
  rw [isRVConvexOrderLe_iff, isConvexOrderLe_iff]
  refine and_congr (integrable_map_measure continuous_id.aestronglyMeasurable hX).symm
    (and_congr (integrable_map_measure continuous_id.aestronglyMeasurable hY).symm
      ⟨fun h f hf hfX hfY ↦ ?_, fun h f hf hfX hfY ↦ ?_⟩)
  · have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
    rw [integral_map hX hfc.aestronglyMeasurable, integral_map hY hfc.aestronglyMeasurable]
    exact h hf ((integrable_map_measure hfc.aestronglyMeasurable hX).mp hfX)
      ((integrable_map_measure hfc.aestronglyMeasurable hY).mp hfY)
  · have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
    simpa only [integral_map hX hfc.aestronglyMeasurable,
      integral_map hY hfc.aestronglyMeasurable] using
      h hf ((integrable_map_measure hfc.aestronglyMeasurable hX).mpr hfX)
        ((integrable_map_measure hfc.aestronglyMeasurable hY).mpr hfY)

/-- On a finite-dimensional Borel real normed space `E`, if finite measures `μ` and `ν` satisfy
`IsConvexOrderLe μ ν`, then every `ν`-integrable convex function `f : E → ℝ` is `μ`-integrable. -/
theorem IsConvexOrderLe.integrable_left_of_convexOn [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : IsConvexOrderLe μ ν) {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hfν : Integrable f ν) :
    Integrable f μ := by
  have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  obtain ⟨L, U, hle, hsup⟩ := hf.real_univ_sSup_of_nat_affine_eq hfc.lowerSemicontinuous
  let g : ℕ → E → ℝ := fun N x ↦
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ U i + L i x)
  have hg_conv : ∀ N, ConvexOn ℝ Set.univ (g N) := fun _ ↦ convexOn_finset_sup'_affine _ _ U L
  have hg_lip : ∀ N, LipschitzWith
      ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun i ↦ ‖L i‖₊) (g N) :=
    fun _ ↦ lipschitzWith_finset_sup'_affine _ _ U L
  have hg_int_μ : ∀ N, Integrable (g N) μ := fun _ ↦
    integrable_finset_sup'_affine h.integrable_left _ _ U L
  have hg_int_ν : ∀ N, Integrable (g N) ν := fun _ ↦
    integrable_finset_sup'_affine h.integrable_right _ _ U L
  have hg_mono : Monotone g := fun M N hMN x ↦
    Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right hMN 1))
      Finset.nonempty_range_add_one
  have hg_le : ∀ N x, g N x ≤ f x := fun N x ↦
    (Finset.sup'_le_iff Finset.nonempty_range_add_one (fun i ↦ U i + L i x)).mpr fun i _ ↦ by
      have hix : L i x + U i ≤ f x := hle i x; linarith
  have h0_le_f : ∀ x, 0 ≤ f x - g 0 x := fun x ↦ sub_nonneg.mpr (hg_le 0 x)
  have h0_le_g : ∀ N x, 0 ≤ g N x - g 0 x := fun N x ↦ sub_nonneg.mpr (hg_mono (Nat.zero_le N) x)
  have hg_tendsto : ∀ x, Tendsto (fun N ↦ g N x - g 0 x) atTop (𝓝 (f x - g 0 x)) := fun x ↦ by
    refine (tendsto_atTop_isLUB (fun M N hMN ↦ hg_mono hMN x) ⟨?_, fun c hc ↦ ?_⟩).sub_const _
    · rintro _ ⟨N, rfl⟩; exact hg_le N x
    · have hx : (⨆ i, U i + L i x) = f x := by
        simpa only [iSup_apply, Pi.add_apply, Function.const_apply, add_comm (U _)] using
          congrFun hsup x
      rw [← hx]
      exact ciSup_le fun i ↦
        (Finset.le_sup' (fun j ↦ U j + L j x) (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans
          (hc (Set.mem_range_self i))
  have hiSup_eq : ∀ x, (⨆ N, ENNReal.ofReal (g N x - g 0 x)) = ENNReal.ofReal (f x - g 0 x) :=
    fun x ↦ tendsto_nhds_unique (tendsto_atTop_iSup fun M N hMN ↦
      ENNReal.ofReal_le_ofReal (sub_le_sub_right (hg_mono hMN x) _))
      ((ENNReal.continuous_ofReal.tendsto _).comp (hg_tendsto x))
  have hmeas_N : ∀ N, Measurable (fun x ↦ ENNReal.ofReal (g N x - g 0 x)) := fun N ↦
    ((hg_lip N).continuous.sub (hg_lip 0).continuous).measurable.ennreal_ofReal
  let B : ℝ := (∫ y, f y ∂ν) - ∫ x, g 0 x ∂μ
  have hbound_N : ∀ N, ∫⁻ x, ENNReal.ofReal (g N x - g 0 x) ∂μ ≤ ENNReal.ofReal B := fun N ↦ by
    have hdiff_int : Integrable (fun x ↦ g N x - g 0 x) μ := (hg_int_μ N).sub (hg_int_μ 0)
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int (ae_of_all μ (h0_le_g N)),
      integral_sub (hg_int_μ N) (hg_int_μ 0)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right
      ((h.integral_le (hg_conv N) (hg_int_μ N) (hg_int_ν N)).trans
        (integral_mono (hg_int_ν N) hfν (hg_le N))) _)
  have hsub_int : Integrable (fun x ↦ f x - g 0 x) μ := by
    refine ⟨(hfc.sub (hg_lip 0).continuous).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all μ h0_le_f)]
    simp_rw [← hiSup_eq]
    rw [lintegral_iSup hmeas_N
      (fun M N hMN x ↦ ENNReal.ofReal_le_ofReal (sub_le_sub_right (hg_mono hMN x) _))]
    exact (iSup_le hbound_N).trans_lt ENNReal.ofReal_lt_top
  exact (hsub_int.add (hg_int_μ 0)).congr (ae_of_all μ fun x ↦ sub_add_cancel (f x) (g 0 x))

/-- Random-variable counterpart of `IsConvexOrderLe.integrable_left_of_convexOn` on
finite-dimensional Borel real normed spaces. -/
theorem IsRVConvexOrderLe.integrable_left_of_convexOn [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {X : Ω → E} {P : Measure Ω} {Y : Ω' → E} {Q : Measure Ω'}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : IsRVConvexOrderLe X P Y Q) {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hfY : Integrable (fun ω' ↦ f (Y ω')) Q) : Integrable (fun ω ↦ f (X ω)) P := by
  have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hX : AEMeasurable X P := h.integrable_left.aemeasurable
  have hY : AEMeasurable Y Q := h.integrable_right.aemeasurable
  exact (integrable_map_measure hfc.aestronglyMeasurable hX).mp
    (IsConvexOrderLe.integrable_left_of_convexOn
      ((isRVConvexOrderLe_iff_isConvexOrderLe_map hX hY).mp h) hf
      ((integrable_map_measure hfc.aestronglyMeasurable hY).mpr hfY))

end RandomVariableConvexOrder

/-! ### 2. Stop-loss transform, hinge characterization, centering, and Gaussian MGF transfer -/

section StopLossAndCentering

/-- Stop-loss transform `S_X(t) = ∫ ω, max (X ω - t) 0 ∂P` of `X : Ω → ℝ` under `P` at `t : ℝ`. -/
noncomputable def stopLoss {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (t : ℝ) : ℝ := ∫ ω, max (X ω - t) 0 ∂P

lemma stopLoss_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) :
    stopLoss X P = fun t ↦ ∫ ω, max (X ω - t) 0 ∂P := by rfl

@[simp, grind =]
lemma stopLoss_apply {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) (t : ℝ) :
    stopLoss X P t = ∫ ω, max (X ω - t) 0 ∂P := by rfl

lemma stopLoss_nonneg {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) (t : ℝ) :
    0 ≤ stopLoss X P t := integral_nonneg fun _ ↦ le_max_right _ 0

/-- For `P`-a.e. measurable `X`, `stopLoss X P t = callPriceMeasure (P.map X) t`. -/
theorem stopLoss_eq_callPriceMeasure_map {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} (hX : AEMeasurable X P) (t : ℝ) :
    stopLoss X P t = callPriceMeasure (P.map X) t := by
  rw [stopLoss_apply, callPriceMeasure_apply]
  simpa only [callPayoff_apply] using
    (integral_map hX (lipschitzWith_one_callPayoff_right t).continuous.aestronglyMeasurable).symm

/-- For probability measures `μ` and `ν` on `ℝ` with integrable identities, `IsConvexOrderLe μ ν`
holds iff `∫ x, x ∂μ = ∫ y, y ∂ν` and `callPriceMeasure μ t ≤ callPriceMeasure ν t` for all `t`. -/
theorem isConvexOrderLe_iff_integral_eq_and_callPriceMeasure_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    IsConvexOrderLe μ ν ↔
      (∫ x, x ∂μ = ∫ y, y ∂ν) ∧ ∀ t : ℝ, callPriceMeasure μ t ≤ callPriceMeasure ν t := by
  rw [isConvexOrderLe_iff_isCallConvexOrder, isCallConvexOrder_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hμ, hν, h⟩⟩

/-- Hinge characterization of convex order for integrable real random variables on probability
spaces: `IsRVConvexOrderLe X P Y Q` iff equal expectations and pointwise `stopLoss` dominance. -/
theorem isRVConvexOrderLe_iff_integral_eq_and_stopLoss_le {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → ℝ} {Y : Ω' → ℝ} (hX : Integrable X P) (hY : Integrable Y Q) :
    IsRVConvexOrderLe X P Y Q ↔
      (∫ ω, X ω ∂P = ∫ ω', Y ω' ∂Q) ∧ ∀ t : ℝ, stopLoss X P t ≤ stopLoss Y Q t := by
  have hXm : AEMeasurable X P := hX.aemeasurable
  have hYm : AEMeasurable Y Q := hY.aemeasurable
  have hPmap : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hXm).mpr inferInstance
  have hQmap : IsProbabilityMeasure (Q.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hYm).mpr inferInstance
  have hidX : Integrable id (P.map X) :=
    (integrable_map_measure continuous_id.aestronglyMeasurable hXm).mpr hX
  have hidY : Integrable id (Q.map Y) :=
    (integrable_map_measure continuous_id.aestronglyMeasurable hYm).mpr hY
  rw [isRVConvexOrderLe_iff_isConvexOrderLe_map hXm hYm,
    isConvexOrderLe_iff_integral_eq_and_callPriceMeasure_le hidX hidY,
    integral_map hXm continuous_id'.aestronglyMeasurable,
    integral_map hYm continuous_id'.aestronglyMeasurable]
  simp_rw [← stopLoss_eq_callPriceMeasure_map hXm, ← stopLoss_eq_callPriceMeasure_map hYm]

/-- Every $1$-sub-Gaussian real random variable on a probability space has expectation zero. -/
theorem integral_eq_zero_of_hasSubgaussianMGF_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasSubgaussianMGF X 1 P) :
    ∫ ω, X ω ∂P = 0 := hX.integral_eq_zero

private lemma convexOn_exp_const_mul (t : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (t * x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [show t * (a • x + b • y) = a • (t * x) + b • (t * y) by simp [smul_eq_mul]; ring]
  exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab

private lemma hasSubgaussianMGF_id_stdGaussianReal :
    HasSubgaussianMGF id 1 (gaussianReal 0 1) :=
  ⟨integrable_exp_mul_gaussianReal, fun t ↦ by
    simpa [mgf] using (TauCeti.Probability.gaussian_exp_integral t).le⟩

/-- Any Borel probability measure `μ` on `ℝ` dominated in convex order by `gaussianReal 0 1`
satisfies `HasSubgaussianMGF id 1 μ`. -/
theorem hasSubgaussianMGF_one_of_isConvexOrderLe_gaussianReal {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h : IsConvexOrderLe μ (gaussianReal 0 1)) :
    HasSubgaussianMGF id 1 μ where
  integrable_exp_mul t :=
    IsConvexOrderLe.integrable_left_of_convexOn h (convexOn_exp_const_mul t)
      (integrable_exp_mul_gaussianReal t)
  mgf_le t := by
    have hfμ := IsConvexOrderLe.integrable_left_of_convexOn h (convexOn_exp_const_mul t)
      (integrable_exp_mul_gaussianReal t)
    exact (h.integral_le (convexOn_exp_const_mul t) hfμ
      (integrable_exp_mul_gaussianReal t)).trans_eq
      (by simpa using TauCeti.Probability.gaussian_exp_integral t)

/-- Random-variable form of Gaussian MGF transfer: if `X` on `(Ω, P)` is dominated in convex order
by `G` on `(Ω', Q)` with `HasLaw G (gaussianReal 0 1) Q`, then `HasSubgaussianMGF X 1 P`. -/
theorem hasSubgaussianMGF_one_of_isRVConvexOrderLe_gaussianReal {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {G : Ω' → ℝ}
    (hG : HasLaw G (gaussianReal 0 1) Q) (h : IsRVConvexOrderLe X P G Q) :
    HasSubgaussianMGF X 1 P := by
  have hXm : AEMeasurable X P := h.integrable_left.aemeasurable
  have hPmap : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hXm).mpr inferInstance
  have hcx : IsConvexOrderLe (P.map X) (gaussianReal 0 1) := by
    rw [← hG.map_eq]; exact (isRVConvexOrderLe_iff_isConvexOrderLe_map hXm hG.aemeasurable).mp h
  exact (HasSubgaussianMGF.id_map_iff hXm).mp
    (hasSubgaussianMGF_one_of_isConvexOrderLe_gaussianReal hcx)

end StopLossAndCentering

/-! ### 3. Comparison constants `cmgf` and `cmgfDim`, sphere & universe-polymorphic bridges -/

section ComparisonConstants

/-- Set of `c > 0` such that every $1$-sub-Gaussian Borel probability measure `μ` on `ℝ` satisfies
`IsConvexOrderLe μ ((gaussianReal 0 1).map (fun x ↦ c * x))`. -/
def subgaussianComparisonSet1D : Set ℝ :=
  {c : ℝ | 0 < c ∧ ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → HasSubgaussianMGF id 1 μ →
    IsConvexOrderLe μ ((gaussianReal 0 1).map (fun x ↦ c * x))}

lemma subgaussianComparisonSet1D_def :
    subgaussianComparisonSet1D =
      {c : ℝ | 0 < c ∧ ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → HasSubgaussianMGF id 1 μ →
        IsConvexOrderLe μ ((gaussianReal 0 1).map (fun x ↦ c * x))} := by rfl

@[simp, grind =]
lemma mem_subgaussianComparisonSet1D_iff {c : ℝ} :
    c ∈ subgaussianComparisonSet1D ↔
      0 < c ∧ ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → HasSubgaussianMGF id 1 μ →
        IsConvexOrderLe μ ((gaussianReal 0 1).map (fun x ↦ c * x)) := by rfl

/-- Sharp one-dimensional sub-Gaussian convex-order comparison constant
`cmgf = sInf subgaussianComparisonSet1D`. -/
noncomputable def cmgf : ℝ := sInf subgaussianComparisonSet1D

lemma cmgf_def : cmgf = sInf subgaussianComparisonSet1D := by rfl

/-- Set of `c > 0` such that every $1$-sub-Gaussian Borel probability measure `μ` on
`EuclideanSpace ℝ (Fin d)` satisfies `IsConvexOrderLe μ ((multivariateGaussian 0 1).map (c • ·))`.
-/
def subgaussianComparisonSet (d : ℕ) : Set ℝ :=
  {c : ℝ | 0 < c ∧ ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure μ →
    IsSubgaussianVec id 1 μ →
    IsConvexOrderLe μ ((multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map (fun x ↦ c • x))}

lemma subgaussianComparisonSet_def (d : ℕ) :
    subgaussianComparisonSet d =
      {c : ℝ | 0 < c ∧ ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure μ →
        IsSubgaussianVec id 1 μ → IsConvexOrderLe μ
          ((multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map (fun x ↦ c • x))} := by rfl

@[simp, grind =]
lemma mem_subgaussianComparisonSet_iff {d : ℕ} {c : ℝ} :
    c ∈ subgaussianComparisonSet d ↔
      0 < c ∧ ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure μ →
        IsSubgaussianVec id 1 μ → IsConvexOrderLe μ
          ((multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map (fun x ↦ c • x)) := by rfl

/-- Sharp $d$-dimensional sub-Gaussian convex-order comparison constant
`cmgfDim d = sInf (subgaussianComparisonSet d)`. -/
noncomputable def cmgfDim (d : ℕ) : ℝ := sInf (subgaussianComparisonSet d)

lemma cmgfDim_def (d : ℕ) : cmgfDim d = sInf (subgaussianComparisonSet d) := by rfl

/-- `subgaussianComparisonSet1D` is bounded below by `0`. -/
theorem bddBelow_subgaussianComparisonSet1D : BddBelow subgaussianComparisonSet1D :=
  ⟨0, fun _ hc ↦ hc.1.le⟩

/-- `subgaussianComparisonSet d` is bounded below by `0`. -/
theorem bddBelow_subgaussianComparisonSet (d : ℕ) : BddBelow (subgaussianComparisonSet d) :=
  ⟨0, fun _ hc ↦ hc.1.le⟩

/-- Nonnegativity of `cmgf`. -/
theorem cmgf_nonneg : 0 ≤ cmgf := Real.sInf_nonneg fun _ hc ↦ hc.1.le

/-- Nonnegativity of `cmgfDim d`. -/
theorem cmgfDim_nonneg (d : ℕ) : 0 ≤ cmgfDim d := Real.sInf_nonneg fun _ hc ↦ hc.1.le

/-- Unit-sphere characterization of $1$-sub-Gaussian random vectors on any real inner product space
under a zero or probability measure. -/
theorem isSubgaussianVec_one_iff_forall_mem_sphere {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω}
    [IsZeroOrProbabilityMeasure P] {X : Ω → E} :
    IsSubgaussianVec X 1 P ↔
      ∀ v ∈ Metric.sphere (0 : E) 1, HasSubgaussianMGF (fun ω ↦ inner ℝ v (X ω)) 1 P := by
  refine ⟨fun hX v hv ↦ hX.hasSubgaussianMGF_inner_of_norm_le_one (by simp_all), fun h u ↦ ?_⟩
  by_cases hu : u = 0
  · subst hu
    simpa only [inner_zero_left, nnNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul] using (HasSubgaussianMGF.fun_zero (Ω := Ω) (μ := P))
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hv_mem : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le,
        inv_mul_cancel₀ hpos.ne']
    have hu2 : (⟨‖u‖ ^ 2, sq_nonneg ‖u‖⟩ : ℝ≥0) = ‖u‖₊ ^ 2 := Subtype.ext rfl
    have hv_sub : HasSubgaussianMGF (fun ω ↦ ‖u‖ * inner ℝ (‖u‖⁻¹ • u) (X ω))
        (‖u‖₊ ^ 2 * 1) P := hu2 ▸ (h _ hv_mem).const_mul ‖u‖
    exact hv_sub.congr (ae_of_all _ fun ω ↦ by
      dsimp only; rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul])

/-- Every $c$-sub-Gaussian random vector in `EuclideanSpace ℝ J` (`[Fintype J]`) is a.e. measurable.
-/
theorem IsSubgaussianVec.aemeasurable_euclideanSpace {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ J} {c : ℝ≥0}
    (hX : IsSubgaussianVec X c P) : AEMeasurable X P := by
  have hpi : AEMeasurable (fun ω (j : J) ↦ X ω j) P :=
    aemeasurable_pi_iff.mpr fun j ↦ (hX.hasSubgaussianMGF_coord_euclideanSpace j).aemeasurable
  rw [show X = (EuclideanSpace.equiv J ℝ).symm ∘ (fun ω (j : J) ↦ X ω j) by ext ω j; rfl]
  exact (EuclideanSpace.equiv J ℝ).symm.continuous.measurable.comp_aemeasurable hpi

/-- Every $c$-sub-Gaussian random vector in `EuclideanSpace ℝ J` (`[Fintype J]`) is Bochner
integrable. -/
theorem IsSubgaussianVec.integrable_euclideanSpace {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ J} {c : ℝ≥0}
    (hX : IsSubgaussianVec X c P) : Integrable X P :=
  (integrable_norm_iff
    (IsSubgaussianVec.aemeasurable_euclideanSpace hX).aestronglyMeasurable).mp
    hX.integrable_norm_euclideanSpace

private lemma isSubgaussianVec_id_map_iff {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} {X : Ω → E} {c : ℝ≥0} (hX : AEMeasurable X P) :
    IsSubgaussianVec id c (P.map X) ↔ IsSubgaussianVec X c P := by
  rw [isSubgaussianVec_iff, isSubgaussianVec_iff]
  refine forall_congr' fun u ↦ ?_
  have hu_meas : AEMeasurable (fun z : E ↦ inner ℝ u z) (P.map X) :=
    (continuous_const.inner continuous_id).measurable.aemeasurable
  have hmap_u : (P.map X).map (fun z : E ↦ inner ℝ u z) =
      P.map ((fun z : E ↦ inner ℝ u z) ∘ X) :=
    AEMeasurable.map_map_of_aemeasurable hu_meas hX
  exact (HasSubgaussianMGF.id_map_iff hu_meas).symm.trans
    (by rw [hmap_u]; exact HasSubgaussianMGF.id_map_iff (hu_meas.comp_aemeasurable hX))

private lemma map_ulift_down_map_symm.{w} {α : Type} [MeasurableSpace α] (μ : Measure α) :
    (μ.map (MeasurableEquiv.ulift : ULift.{w} α ≃ᵐ α).symm).map
      (MeasurableEquiv.ulift : ULift.{w} α ≃ᵐ α) = μ := by
  let e : ULift.{w} α ≃ᵐ α := MeasurableEquiv.ulift
  rw [Measure.map_map e.measurable e.symm.measurable]; simp [Function.comp_def]

/-- Universe-polymorphic random-variable characterization of `subgaussianComparisonSet1D`. -/
theorem mem_subgaussianComparisonSet1D_iff_forall_rv.{u, v} {c : ℝ} :
    c ∈ subgaussianComparisonSet1D ↔
      0 < c ∧ ∀ {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
        (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω')
        (X : Ω → ℝ) (G : Ω' → ℝ),
        HasSubgaussianMGF X 1 P → HasLaw G (gaussianReal 0 1) Q →
        IsRVConvexOrderLe X P (fun ω' ↦ c * G ω') Q := by
  rw [mem_subgaussianComparisonSet1D_iff]
  refine and_congr_right fun _ ↦ ⟨fun hc Ω Ω' _ _ P _ Q X G hX hG ↦ ?_, fun hrv μ hμ_prob hμ ↦ ?_⟩
  · have hXm : AEMeasurable X P := hX.aemeasurable
    have hPmap := (Measure.isProbabilityMeasure_map_iff hXm).mpr ‹_›
    have hcG_meas : AEMeasurable (fun ω' ↦ c * G ω') Q :=
      (measurable_const_mul c).comp_aemeasurable hG.aemeasurable
    have hcG_map : Q.map (fun ω' ↦ c * G ω') = (gaussianReal 0 1).map (fun x ↦ c * x) := by
      rw [← hG.map_eq, AEMeasurable.map_map_of_aemeasurable
        (measurable_const_mul c).aemeasurable hG.aemeasurable]; rfl
    rw [isRVConvexOrderLe_iff_isConvexOrderLe_map hXm hcG_meas, hcG_map]
    exact hc (P.map X) hPmap ((HasSubgaussianMGF.id_map_iff hXm).mpr hX)
  · let e₁ : ULift.{u} ℝ ≃ᵐ ℝ := MeasurableEquiv.ulift
    let e₂ : ULift.{v} ℝ ≃ᵐ ℝ := MeasurableEquiv.ulift
    let P : Measure (ULift.{u} ℝ) := μ.map e₁.symm
    let Q : Measure (ULift.{v} ℝ) := (gaussianReal 0 1).map e₂.symm
    have hP_prob : IsProbabilityMeasure P :=
      (Measure.isProbabilityMeasure_map_iff e₁.symm.measurable.aemeasurable).mpr hμ_prob
    have hP_map : P.map e₁ = μ := map_ulift_down_map_symm.{u} μ
    have hQ_map : Q.map e₂ = gaussianReal 0 1 := map_ulift_down_map_symm.{v} (gaussianReal 0 1)
    have hX_sub : HasSubgaussianMGF e₁ 1 P :=
      (HasSubgaussianMGF.id_map_iff e₁.measurable.aemeasurable).mp (hP_map.symm ▸ hμ)
    have hrv_inst := hrv P Q e₁ e₂ hX_sub ⟨e₂.measurable.aemeasurable, hQ_map⟩
    have hcG_meas : AEMeasurable (fun ω' : ULift.{v} ℝ ↦ c * e₂ ω') Q :=
      (measurable_const_mul c).comp_aemeasurable e₂.measurable.aemeasurable
    have hcG_map : Q.map (fun ω' : ULift.{v} ℝ ↦ c * e₂ ω') =
        (gaussianReal 0 1).map (fun x ↦ c * x) := by
      rw [← hQ_map, Measure.map_map (measurable_const_mul c) e₂.measurable]; rfl
    simpa only [hP_map, hcG_map] using
      (isRVConvexOrderLe_iff_isConvexOrderLe_map e₁.measurable.aemeasurable hcG_meas).mp hrv_inst

/-- Universe-polymorphic random-variable characterization of `subgaussianComparisonSet d`. -/
theorem mem_subgaussianComparisonSet_iff_forall_rv.{u, v} {d : ℕ} {c : ℝ} :
    c ∈ subgaussianComparisonSet d ↔
      0 < c ∧ ∀ {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
        (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω')
        (X : Ω → EuclideanSpace ℝ (Fin d)) (G : Ω' → EuclideanSpace ℝ (Fin d)),
        IsSubgaussianVec X 1 P →
        HasLaw G (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) Q →
        IsRVConvexOrderLe X P (fun ω' ↦ c • G ω') Q := by
  rw [mem_subgaussianComparisonSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun hc Ω Ω' _ _ P _ Q X G hX hG ↦ ?_, fun hrv μ hμ_prob hμ ↦ ?_⟩
  · have hXm : AEMeasurable X P := IsSubgaussianVec.aemeasurable_euclideanSpace hX
    have hPmap := (Measure.isProbabilityMeasure_map_iff hXm).mpr ‹_›
    have hc_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ c • x) :=
      (continuous_const_smul c).measurable
    have hcG_meas : AEMeasurable (fun ω' ↦ c • G ω') Q :=
      hc_meas.comp_aemeasurable hG.aemeasurable
    have hcG_map : Q.map (fun ω' ↦ c • G ω') =
        (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map (fun x ↦ c • x) := by
      rw [← hG.map_eq, AEMeasurable.map_map_of_aemeasurable hc_meas.aemeasurable hG.aemeasurable]
      rfl
    rw [isRVConvexOrderLe_iff_isConvexOrderLe_map hXm hcG_meas, hcG_map]
    exact hc (P.map X) hPmap ((isSubgaussianVec_id_map_iff hXm).mpr hX)
  · let E := EuclideanSpace ℝ (Fin d)
    let e₁ : ULift.{u} E ≃ᵐ E := MeasurableEquiv.ulift
    let e₂ : ULift.{v} E ≃ᵐ E := MeasurableEquiv.ulift
    let P : Measure (ULift.{u} E) := μ.map e₁.symm
    let γ := multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)
    let Q : Measure (ULift.{v} E) := γ.map e₂.symm
    have hP_prob : IsProbabilityMeasure P :=
      (Measure.isProbabilityMeasure_map_iff e₁.symm.measurable.aemeasurable).mpr hμ_prob
    have hP_map : P.map e₁ = μ := map_ulift_down_map_symm.{u} μ
    have hQ_map : Q.map e₂ = γ := map_ulift_down_map_symm.{v} γ
    have hX_sub : IsSubgaussianVec e₁ 1 P :=
      (isSubgaussianVec_id_map_iff e₁.measurable.aemeasurable).mp (hP_map.symm ▸ hμ)
    have hrv_inst := hrv P Q e₁ e₂ hX_sub ⟨e₂.measurable.aemeasurable, hQ_map⟩
    have hc_meas : Measurable (fun x : E ↦ c • x) := (continuous_const_smul c).measurable
    have hcG_meas : AEMeasurable (fun ω' : ULift.{v} E ↦ c • e₂ ω') Q :=
      hc_meas.comp_aemeasurable e₂.measurable.aemeasurable
    have hcG_map : Q.map (fun ω' : ULift.{v} E ↦ c • e₂ ω') = γ.map (fun x ↦ c • x) := by
      rw [← hQ_map, Measure.map_map hc_meas e₂.measurable]; rfl
    simpa only [hP_map, hcG_map] using
      (isRVConvexOrderLe_iff_isConvexOrderLe_map e₁.measurable.aemeasurable hcG_meas).mp hrv_inst

private noncomputable def realEquivEuclideanFinOne : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun r := EuclideanSpace.single (0 : Fin 1) r
  invFun x := x 0
  map_add' r s := by ext i; rw [Fin.eq_zero i]; simp
  map_smul' a r := by ext i; rw [Fin.eq_zero i]; simp
  left_inv r := by simp
  right_inv x := by ext i; rw [Fin.eq_zero i]; simp
  norm_map' r := by rw [EuclideanSpace.norm_eq]; simpa [Real.norm_eq_abs, sq_abs] using
    Real.sqrt_sq_eq_abs r

private lemma isConvexOrderLe_map_linearIsometryEquiv_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (U : E ≃ₗᵢ[ℝ] F) {μ ν : Measure E} :
    IsConvexOrderLe (μ.map U) (ν.map U) ↔ IsConvexOrderLe μ ν := by
  have hUm : Measurable U := U.continuous.measurable
  have hUs : Measurable U.symm := U.symm.continuous.measurable
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hμ : (μ.map U).map U.symm = μ := by
      rw [Measure.map_map hUs hUm]; simp [Function.comp_def]
    have hν : (ν.map U).map U.symm = ν := by
      rw [Measure.map_map hUs hUm]; simp [Function.comp_def]
    rw [← hμ, ← hν, ← isRVConvexOrderLe_iff_isConvexOrderLe_map hUs.aemeasurable hUs.aemeasurable]
    exact ⟨U.symm.toContinuousLinearMap.integrable_comp h.integrable_left,
      U.symm.toContinuousLinearMap.integrable_comp h.integrable_right,
      fun f hf hfμ hfν ↦ h.integral_le (hf.comp_linearMap U.symm.toLinearMap) hfμ hfν⟩
  · rw [← isRVConvexOrderLe_iff_isConvexOrderLe_map hUm.aemeasurable hUm.aemeasurable]
    exact ⟨U.toContinuousLinearMap.integrable_comp h.integrable_left,
      U.toContinuousLinearMap.integrable_comp h.integrable_right,
      fun f hf hfμ hfν ↦ h.integral_le (hf.comp_linearMap U.toLinearMap) hfμ hfν⟩

/-- In dimension `1`, `subgaussianComparisonSet 1 = subgaussianComparisonSet1D`. -/
theorem subgaussianComparisonSet_one_eq :
    subgaussianComparisonSet 1 = subgaussianComparisonSet1D := by
  ext c
  rw [mem_subgaussianComparisonSet_iff, mem_subgaussianComparisonSet1D_iff]
  let φ := realEquivEuclideanFinOne
  have hφm : Measurable φ := φ.continuous.measurable
  have hφsm : Measurable φ.symm := φ.symm.continuous.measurable
  have hgauss : (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).map (fun x ↦ c • x) =
      ((gaussianReal 0 1).map (fun r ↦ c * r)).map φ := by
    have hm1 := congrArg (Measure.map (fun x : EuclideanSpace ℝ (Fin 1) ↦ c • x))
      (EuclideanSpace.multivariateGaussian_eq_map_single
        (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ))
    have hdef : (default : Fin 1) = 0 := rfl
    have hsingle : (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) = φ := rfl
    rw [hdef] at hm1
    simp only [PiLp.zero_apply, Matrix.one_apply_eq, Real.toNNReal_one, hsingle] at hm1
    refine hm1.trans ?_
    rw [Measure.map_map (continuous_const_smul c).measurable hφm,
      Measure.map_map hφm (measurable_const_mul c)]
    congr 1; funext r; exact (φ.map_smul c r).symm
  refine and_congr_right fun _ ↦ ⟨fun h1 μ hμ_prob hμ_sub ↦ ?_, fun h1 ν hν_prob hν_sub ↦ ?_⟩
  · have hmap_prob := (Measure.isProbabilityMeasure_map_iff hφm.aemeasurable).mpr hμ_prob
    have hsub_vec : IsSubgaussianVec id 1 (μ.map φ) := by
      rw [isSubgaussianVec_id_map_iff hφm.aemeasurable, isSubgaussianVec_iff]
      intro u
      have hu_norm : NNReal.mk ((u 0) ^ 2) (sq_nonneg (u 0)) * 1 = ‖u‖₊ ^ 2 * 1 := by
        rw [mul_one, mul_one]; ext
        simp only [NNReal.coe_mk, NNReal.coe_pow, coe_nnNorm, EuclideanSpace.norm_eq,
          Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sq_nonneg (u 0))]
      have hinner : (fun r : ℝ ↦ inner ℝ u (φ r)) = fun r ↦ u 0 * r := by
        ext r; simp [φ, realEquivEuclideanFinOne, EuclideanSpace.inner_single_right, mul_comm]
      rw [hinner, ← hu_norm]; exact hμ_sub.const_mul (u 0)
    have hcx := h1 (μ.map φ) hmap_prob hsub_vec
    rwa [hgauss, isConvexOrderLe_map_linearIsometryEquiv_iff φ] at hcx
  · let μ : Measure ℝ := ν.map φ.symm
    have hν_eq : μ.map φ = ν := by
      dsimp only [μ]; rw [Measure.map_map hφm hφsm]; simp [Function.comp_def]
    have hμ_prob := (Measure.isProbabilityMeasure_map_iff hφsm.aemeasurable).mpr hν_prob
    have hμ_sub : HasSubgaussianMGF id 1 μ :=
      (HasSubgaussianMGF.id_map_iff hφsm.aemeasurable).mpr
        (hν_sub.hasSubgaussianMGF_coord_euclideanSpace 0)
    rw [← hν_eq, hgauss, isConvexOrderLe_map_linearIsometryEquiv_iff φ]
    exact h1 μ hμ_prob hμ_sub

/-- In dimension `1`, `cmgfDim 1 = cmgf`. -/
@[simp, grind =]
theorem cmgfDim_one : cmgfDim 1 = cmgf := by
  rw [cmgfDim_def, cmgf_def, subgaussianComparisonSet_one_eq]

end ComparisonConstants

/-! ### 4. Two-point threshold reduction -/

section ThresholdTwoPointReduction

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional expectation `μ_+ = (P.real {ω | t < X ω})⁻¹ * ∫ ω in {ω | t < X ω}, X ω ∂P` of `X`
on `{ω | t < X ω}`. -/
noncomputable def upperTailCondMean (X : Ω → ℝ) (P : Measure Ω) (t : ℝ) : ℝ :=
  (P.real {ω | t < X ω})⁻¹ * ∫ ω in {ω | t < X ω}, X ω ∂P

lemma upperTailCondMean_def (X : Ω → ℝ) (P : Measure Ω) :
    upperTailCondMean X P =
      fun t ↦ (P.real {ω | t < X ω})⁻¹ * ∫ ω in {ω | t < X ω}, X ω ∂P := by rfl

@[simp, grind =]
lemma upperTailCondMean_apply (X : Ω → ℝ) (P : Measure Ω) (t : ℝ) :
    upperTailCondMean X P t =
      (P.real {ω | t < X ω})⁻¹ * ∫ ω in {ω | t < X ω}, X ω ∂P := by rfl

/-- Conditional expectation `μ_- = (P.real {ω | X ω ≤ t})⁻¹ * ∫ ω in {ω | X ω ≤ t}, X ω ∂P` of `X`
on `{ω | X ω ≤ t}`. -/
noncomputable def lowerTailCondMean (X : Ω → ℝ) (P : Measure Ω) (t : ℝ) : ℝ :=
  (P.real {ω | X ω ≤ t})⁻¹ * ∫ ω in {ω | X ω ≤ t}, X ω ∂P

lemma lowerTailCondMean_def (X : Ω → ℝ) (P : Measure Ω) :
    lowerTailCondMean X P =
      fun t ↦ (P.real {ω | X ω ≤ t})⁻¹ * ∫ ω in {ω | X ω ≤ t}, X ω ∂P := by rfl

@[simp, grind =]
lemma lowerTailCondMean_apply (X : Ω → ℝ) (P : Measure Ω) (t : ℝ) :
    lowerTailCondMean X P t =
      (P.real {ω | X ω ≤ t})⁻¹ * ∫ ω in {ω | X ω ≤ t}, X ω ∂P := by rfl

/-- Two-point threshold reduction measure
`P {ω | t < X ω} • δ_{μ_+} + P {ω | X ω ≤ t} • δ_{μ_-}` associated with `X` at threshold `t`. -/
noncomputable def thresholdTwoPointLaw (X : Ω → ℝ) (P : Measure Ω) (t : ℝ) : Measure ℝ :=
  P {ω | t < X ω} • Measure.dirac (upperTailCondMean X P t) +
    P {ω | X ω ≤ t} • Measure.dirac (lowerTailCondMean X P t)

lemma thresholdTwoPointLaw_def (X : Ω → ℝ) (P : Measure Ω) (t : ℝ) :
    thresholdTwoPointLaw X P t =
      P {ω | t < X ω} • Measure.dirac (upperTailCondMean X P t) +
        P {ω | X ω ≤ t} • Measure.dirac (lowerTailCondMean X P t) := by rfl

@[simp, grind =]
lemma thresholdTwoPointLaw_apply (X : Ω → ℝ) (P : Measure Ω) (t : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    thresholdTwoPointLaw X P t s =
      P {ω | t < X ω} * s.indicator 1 (upperTailCondMean X P t) +
        P {ω | X ω ≤ t} * s.indicator 1 (lowerTailCondMean X P t) := by
  simp [thresholdTwoPointLaw, Measure.dirac_apply' _ hs]

lemma integrable_thresholdTwoPointLaw {F : Type*} [NormedAddCommGroup F]
    (X : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (t : ℝ) (f : ℝ → F) :
    Integrable f (thresholdTwoPointLaw X P t) := by
  rw [thresholdTwoPointLaw_def]
  exact ((integrable_dirac (by simp)).smul_measure (measure_ne_top P _)).add_measure
    ((integrable_dirac (by simp)).smul_measure (measure_ne_top P _))

private lemma nullMeasurableSet_upperTail {P : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X P)
    (t : ℝ) : NullMeasurableSet {ω | t < X ω} P := hX.nullMeasurable measurableSet_Ioi

omit [MeasurableSpace Ω] in
private lemma compl_upperTail_eq (X : Ω → ℝ) (t : ℝ) : {ω | t < X ω}ᶜ = {ω | X ω ≤ t} := by
  ext ω; simp [not_lt]

/-- On a probability space, for `P`-a.e. measurable `X`, integrating `f : ℝ → ℝ` against
`thresholdTwoPointLaw X P t` yields `p * f μ_+ + (1 - p) * f μ_-`. -/
theorem integral_thresholdTwoPointLaw {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) (t : ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂thresholdTwoPointLaw X P t =
      P.real {ω | t < X ω} * f (upperTailCondMean X P t) +
        (1 - P.real {ω | t < X ω}) * f (lowerTailCondMean X P t) := by
  have ha : Integrable f (P {ω | t < X ω} • Measure.dirac (upperTailCondMean X P t)) :=
    (integrable_dirac (by simp)).smul_measure (measure_ne_top P _)
  have hb : Integrable f (P {ω | X ω ≤ t} • Measure.dirac (lowerTailCondMean X P t)) :=
    (integrable_dirac (by simp)).smul_measure (measure_ne_top P _)
  rw [thresholdTwoPointLaw_def, integral_add_measure ha hb, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ← measureReal_def, ← measureReal_def, ← compl_upperTail_eq X t,
    probReal_compl_eq_one_sub₀ (nullMeasurableSet_upperTail hX t)]

/-- For any $1$-sub-Gaussian `X` on a probability space `(Ω, P)` and any `t : ℝ`,
`thresholdTwoPointLaw X P t` is a probability measure. -/
theorem isProbabilityMeasure_thresholdTwoPointLaw {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : HasSubgaussianMGF X 1 P) (t : ℝ) :
    IsProbabilityMeasure (thresholdTwoPointLaw X P t) := by
  refine ⟨?_⟩
  rw [thresholdTwoPointLaw_apply X P t MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one, ← compl_upperTail_eq X t]
  rw [measure_add_measure_compl₀ (nullMeasurableSet_upperTail hX.aemeasurable t), measure_univ]

private lemma mul_map_condMean_le_setIntegral {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hfX : Integrable (fun ω ↦ f (X ω)) P) (A : Set Ω) :
    P.real A * f ((P.real A)⁻¹ * ∫ ω in A, X ω ∂P) ≤ ∫ ω in A, f (X ω) ∂P := by
  by_cases hA0 : P A = 0
  · simp [Measure.real, hA0, Measure.restrict_eq_zero.mpr hA0]
  · have hA_top : P A ≠ ⊤ := measure_ne_top P A
    have hAr_pos : 0 < P.real A := ENNReal.toReal_pos hA0 hA_top
    have hj := hf.map_set_average_le (hf.continuousOn isOpen_univ) isClosed_univ hA0 hA_top
      (ae_of_all _ fun _ ↦ mem_univ _) hX.integrableOn hfX.integrableOn
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hAr_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hAr_pos.ne', one_mul] at hmul

/-- For any integrable `X` on a probability space `(Ω, P)` and `t : ℝ`,
`thresholdTwoPointLaw X P t` is dominated in convex order by `P.map X`. -/
theorem isConvexOrderLe_thresholdTwoPointLaw {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (t : ℝ) :
    IsConvexOrderLe (thresholdTwoPointLaw X P t) (P.map X) := by
  have hXm : AEMeasurable X P := hX.aemeasurable
  refine isConvexOrderLe_iff.mpr ⟨integrable_thresholdTwoPointLaw X P t id,
    (integrable_map_measure continuous_id.aestronglyMeasurable hXm).mpr hX,
    fun f hf _ hf_map ↦ ?_⟩
  have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hfX : Integrable (fun ω ↦ f (X ω)) P :=
    (integrable_map_measure hfc.aestronglyMeasurable hXm).mp hf_map
  have hnull := nullMeasurableSet_upperTail hXm t
  rw [integral_thresholdTwoPointLaw hXm t f, integral_map hXm hfc.aestronglyMeasurable,
    ← probReal_compl_eq_one_sub₀ hnull, compl_upperTail_eq X t,
    upperTailCondMean_apply, lowerTailCondMean_apply]
  have h1 := mul_map_condMean_le_setIntegral hX hf hfX {ω | t < X ω}
  have h2 := mul_map_condMean_le_setIntegral hX hf hfX {ω | X ω ≤ t}
  have hsum_eq : (∫ ω in {ω | t < X ω}, f (X ω) ∂P) + ∫ ω in {ω | X ω ≤ t}, f (X ω) ∂P =
      ∫ ω, f (X ω) ∂P := by
    rw [← compl_upperTail_eq X t]; exact integral_add_compl₀ hnull hfX
  exact (add_le_add h1 h2).trans_eq hsum_eq

/-- For any $1$-sub-Gaussian `X` on a probability space `(Ω, P)` and any `t : ℝ`,
`HasSubgaussianMGF id 1 (thresholdTwoPointLaw X P t)` holds. -/
theorem hasSubgaussianMGF_thresholdTwoPointLaw {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : HasSubgaussianMGF X 1 P) (t : ℝ) :
    HasSubgaussianMGF id 1 (thresholdTwoPointLaw X P t) where
  integrable_exp_mul r := integrable_thresholdTwoPointLaw X P t (fun y ↦ Real.exp (r * y))
  mgf_le r := by
    have hcx := isConvexOrderLe_thresholdTwoPointLaw hX.integrable t
    have hr_map : Integrable (fun y : ℝ ↦ Real.exp (r * y)) (P.map X) :=
      (integrable_map_measure (by fun_prop) hX.aemeasurable).mpr (hX.integrable_exp_mul r)
    exact (hcx.integral_le (convexOn_exp_const_mul r) (integrable_thresholdTwoPointLaw X P t _)
      hr_map).trans ((integral_map hX.aemeasurable (by fun_prop)).trans_le (hX.mgf_le r))

private lemma integrable_max_sub_zero {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (t : ℝ) : Integrable (fun ω ↦ max (X ω - t) 0) P :=
  (hX.sub (integrable_const t)).sup (integrable_const 0)

/-- When `0 < P.real {ω | t < X ω}`, `t < upperTailCondMean X P t`. -/
theorem lt_upperTailCondMean {P : Measure Ω} {X : Ω → ℝ} (hX : HasSubgaussianMGF X 1 P) {t : ℝ}
    (hp : 0 < P.real {ω | t < X ω}) : t < upperTailCondMean X P t := by
  have hfin : IsFiniteMeasure P := hX.isFiniteMeasure
  let E : Set Ω := {ω | t < X ω}
  have hPE_pos : 0 < P E := by
    by_contra h0
    have hp' : 0 < (P E).toReal := hp
    rw [nonpos_iff_eq_zero.mp (le_of_not_gt h0), ENNReal.toReal_zero] at hp'
    exact lt_irrefl 0 hp'
  have hnull := nullMeasurableSet_upperTail hX.aemeasurable t
  let g : Ω → ℝ := fun ω ↦ max (X ω - t) 0
  have hg_int : Integrable g (P.restrict E) := (integrable_max_sub_zero hX.integrable t).restrict
  have hsupp : Function.support g = E := by
    ext ω; simp only [Function.mem_support, g, E, Set.mem_ofPred_eq]
    exact ⟨fun hne ↦ by contrapose! hne; exact max_eq_right (sub_nonpos.mpr hne),
      fun hlt ↦ (lt_max_of_lt_left (sub_pos.mpr hlt)).ne'⟩
  have hg_pos : 0 < ∫ ω in E, g ω ∂P := by
    rwa [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ 0) hg_int,
      hsupp, Measure.restrict_apply_self]
  have hcongr : ∫ ω in E, g ω ∂P = ∫ ω in E, (X ω - t) ∂P :=
    setIntegral_congr_ae₀ hnull (ae_of_all P fun ω (hω : t < X ω) ↦
      max_eq_left (sub_nonneg.mpr hω.le))
  rw [hcongr, integral_sub hX.integrable.integrableOn (integrable_const t).integrableOn,
    setIntegral_const, smul_eq_mul, sub_pos] at hg_pos
  rw [upperTailCondMean_apply]; exact (lt_inv_mul_iff₀ hp).mpr (by linarith)

/-- When `P.real {ω | t < X ω} < 1` on a probability space, `lowerTailCondMean X P t ≤ t`. -/
theorem lowerTailCondMean_le {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasSubgaussianMGF X 1 P) {t : ℝ} (hp1 : P.real {ω | t < X ω} < 1) :
    lowerTailCondMean X P t ≤ t := by
  have hnull := nullMeasurableSet_upperTail hX.aemeasurable t
  have hnull_low : NullMeasurableSet {ω | X ω ≤ t} P := by
    rw [← compl_upperTail_eq X t]; exact hnull.compl
  have hq_pos : 0 < P.real {ω | X ω ≤ t} := by
    rw [← compl_upperTail_eq X t, probReal_compl_eq_one_sub₀ hnull]; linarith
  have hle_int : ∫ ω in {ω | X ω ≤ t}, X ω ∂P ≤ P.real {ω | X ω ≤ t} * t := by
    simpa only [setIntegral_const, smul_eq_mul] using
      setIntegral_mono_ae_restrict hX.integrable.integrableOn (integrable_const t).integrableOn
        ((ae_restrict_mem₀ hnull_low).mono fun _ hω ↦ hω)
  rw [lowerTailCondMean_apply]; exact (inv_mul_le_iff₀ hq_pos).mpr (by linarith)

/-- Total expectation identity `p * μ_+ + (1 - p) * μ_- = 0` for the threshold conditional means
of a $1$-sub-Gaussian random variable on a probability space. -/
theorem weighted_sum_tailCondMean_eq_zero {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasSubgaussianMGF X 1 P) (t : ℝ) :
    P.real {ω | t < X ω} * upperTailCondMean X P t +
      (1 - P.real {ω | t < X ω}) * lowerTailCondMean X P t = 0 := by
  have hnull := nullMeasurableSet_upperTail hX.aemeasurable t
  have hpart : ∀ A : Set Ω,
      P.real A * ((P.real A)⁻¹ * ∫ ω in A, X ω ∂P) = ∫ ω in A, X ω ∂P := fun A ↦ by
    by_cases hA0 : P A = 0
    · simp [Measure.real, hA0, Measure.restrict_eq_zero.mpr hA0]
    · have hAr : P.real A ≠ 0 := by
        rw [measureReal_def]; exact (ENNReal.toReal_pos hA0 (measure_ne_top P A)).ne'
      rw [← mul_assoc, mul_inv_cancel₀ hAr, one_mul]
  rw [← probReal_compl_eq_one_sub₀ hnull, compl_upperTail_eq X t,
    upperTailCondMean_apply, lowerTailCondMean_apply, hpart, hpart, ← compl_upperTail_eq X t,
    integral_add_compl₀ hnull hX.integrable]
  exact hX.integral_eq_zero

/-- For `0 < P.real {ω | t < X ω} < 1`, `0 < upperTailCondMean X P t`. -/
theorem upperTailCondMean_pos {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasSubgaussianMGF X 1 P) {t : ℝ}
    (hp0 : 0 < P.real {ω | t < X ω}) (hp1 : P.real {ω | t < X ω} < 1) :
    0 < upperTailCondMean X P t := by
  have hlt := (lowerTailCondMean_le hX hp1).trans_lt (lt_upperTailCondMean hX hp0)
  nlinarith [weighted_sum_tailCondMean_eq_zero hX t]

/-- For any $1$-sub-Gaussian `X` on a probability space `(Ω, P)` and any `t : ℝ`,
`stopLoss id (thresholdTwoPointLaw X P t) t = stopLoss X P t`. -/
theorem stopLoss_thresholdTwoPointLaw {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasSubgaussianMGF X 1 P) (t : ℝ) :
    stopLoss id (thresholdTwoPointLaw X P t) t = stopLoss X P t := by
  have hnull := nullMeasurableSet_upperTail hX.aemeasurable t
  have hnull_low : NullMeasurableSet {ω | X ω ≤ t} P := by
    rw [← compl_upperTail_eq X t]; exact hnull.compl
  rw [stopLoss_apply, stopLoss_apply, integral_thresholdTwoPointLaw hX.aemeasurable t]
  simp only [id_eq]
  have hsplit : ∫ ω, max (X ω - t) 0 ∂P =
      (∫ ω in {ω | t < X ω}, max (X ω - t) 0 ∂P) + ∫ ω in {ω | X ω ≤ t}, max (X ω - t) 0 ∂P := by
    rw [← compl_upperTail_eq X t]
    exact (integral_add_compl₀ hnull (integrable_max_sub_zero hX.integrable t)).symm
  have hlow_zero : ∫ ω in {ω | X ω ≤ t}, max (X ω - t) 0 ∂P = 0 := by
    rw [setIntegral_congr_ae₀ hnull_low
      (ae_of_all P fun ω (hω : X ω ≤ t) ↦ max_eq_right (sub_nonpos.mpr hω)),
      setIntegral_const, smul_zero]
  have hp_le_one : P.real {ω | t < X ω} ≤ 1 := by
    simpa only [probReal_univ] using
      measureReal_mono (Set.subset_univ {ω | t < X ω}) (measure_ne_top P Set.univ)
  have hlow_term : (1 - P.real {ω | t < X ω}) * max (lowerTailCondMean X P t - t) 0 = 0 := by
    rcases eq_or_lt_of_le hp_le_one with hp1 | hp1
    · rw [hp1, sub_self, zero_mul]
    · rw [max_eq_right (sub_nonpos.mpr (lowerTailCondMean_le hX hp1)), mul_zero]
  rw [hsplit, hlow_zero, hlow_term, add_zero, add_zero]
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := P) (s := {ω | t < X ω})) with hp0 | hp0
  · simp [← hp0, Measure.restrict_eq_zero.mpr
      ((measureReal_eq_zero_iff (μ := P) (s := {ω | t < X ω})).mp hp0.symm)]
  · rw [max_eq_left (sub_nonneg.mpr (lt_upperTailCondMean hX hp0).le),
      upperTailCondMean_apply, mul_sub, ← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul,
      setIntegral_congr_ae₀ hnull (ae_of_all P fun ω (hω : t < X ω) ↦
        max_eq_left (sub_nonneg.mpr hω.le)),
      integral_sub hX.integrable.integrableOn (integrable_const t).integrableOn,
      setIntegral_const, smul_eq_mul]

end ThresholdTwoPointReduction

/-! ### 5. Explicit Gaussian stop-loss formula, derivative, tangent lower bounds, and `𝔼|G|` -/

section GaussianStopLoss

private lemma setIntegral_Ioi_id_stdGaussianReal (s : ℝ) :
    ∫ x in Ioi s, x ∂gaussianReal 0 1 = gaussianPDFReal 0 1 s := by
  have hsub1 : Real.toEReal ⁻¹' Ioo (s : EReal) ⊤ ⊆ Ioi s := fun _ hx ↦
    EReal.coe_lt_coe_iff.mp hx.1
  have hsub2 : Ioi s ⊆ Real.toEReal ⁻¹' Icc (s : EReal) ⊤ := fun _ (hx : s < _) ↦
    ⟨EReal.coe_le_coe_iff.mpr hx.le, le_top⟩
  have hpos := TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
    (EReal.coe_lt_top s) hsub1
  have htrunc := TauCeti.Probability.integral_id_truncatedNormalMeasure (m := 0) (v := 1)
    (s := Ioi s) one_ne_zero (EReal.coe_lt_top s) hsub1 hsub2
  rw [TauCeti.Probability.truncatedNormalMeasure_def, ProbabilityTheory.cond,
    integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul] at htrunc
  simp only [TauCeti.Probability.gaussianPDFRealEReal_coe,
    TauCeti.Probability.gaussianPDFRealEReal_top, sub_zero, NNReal.coe_one, one_mul,
    zero_add] at htrunc
  exact (inv_mul_eq_iff_eq_mul₀ hpos.ne').mp htrunc |>.trans (mul_div_cancel₀ _ hpos.ne')

/-- Explicit stop-loss formula for `b * G` (`0 < b`) under `gaussianReal 0 1`. -/
theorem stopLoss_mul_gaussianReal {b : ℝ} (hb : 0 < b) (t : ℝ) :
    stopLoss (fun x ↦ b * x) (gaussianReal 0 1) t =
      b / √(2 * Real.pi) * Real.exp (-t ^ 2 / (2 * b ^ 2)) -
        t / 2 * TauCeti.Real.erfc (t / (√2 * b)) := by
  let s : ℝ := t / b
  have hpayoff : ∀ x : ℝ, max (b * x - t) 0 = b * max (x - s) 0 := fun x ↦ by
    rw [show b * x - t = b * (x - s) by dsimp [s]; field_simp [hb.ne'],
      ← mul_zero b, ← mul_max_of_nonneg (x - s) 0 hb.le, mul_zero]
  have hid_int : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    hasSubgaussianMGF_id_stdGaussianReal.integrable
  have hsplit := (integral_add_compl (s := Ioi s) measurableSet_Ioi
    (integrable_max_sub_zero hid_int s)).symm
  rw [stopLoss_apply]
  simp_rw [hpayoff]
  rw [integral_const_mul, hsplit]
  have hcompl : ∫ x in (Ioi s)ᶜ, max (x - s) 0 ∂gaussianReal 0 1 = 0 := by
    rw [compl_Ioi, setIntegral_congr_fun measurableSet_Iic fun x (hx : x ≤ s) ↦
      max_eq_right (sub_nonpos.mpr hx), setIntegral_const, smul_zero]
  have hIoi : ∫ x in Ioi s, max (x - s) 0 ∂gaussianReal 0 1 =
      gaussianPDFReal 0 1 s - s * (gaussianReal 0 1).real (Ioi s) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun x (hx : s < x) ↦
      max_eq_left (sub_nonneg.mpr hx.le),
      integral_sub hid_int.integrableOn (integrable_const s).integrableOn,
      setIntegral_Ioi_id_stdGaussianReal s, setIntegral_const, smul_eq_mul, mul_comm]
  rw [hcompl, add_zero, hIoi, TauCeti.Probability.gaussianPDFReal_zero_one s,
    TauCeti.Probability.measureReal_Ioi_gaussianReal 0 one_ne_zero s,
    show (s - 0) / √(2 * ((1 : ℝ≥0) : ℝ)) = t / (√2 * b) by dsimp [s]; simp [div_div, mul_comm],
    show -(s ^ 2 / 2) = -t ^ 2 / (2 * b ^ 2) by dsimp [s]; ring]
  dsimp [s]; field_simp [hb.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']

/-- Derivative of `stopLoss (fun x ↦ b * x) (gaussianReal 0 1)` (`0 < b`). -/
theorem hasDerivAt_stopLoss_mul_gaussianReal {b : ℝ} (hb : 0 < b) (t : ℝ) :
    HasDerivAt (stopLoss (fun x ↦ b * x) (gaussianReal 0 1))
      (-(1 / 2) * TauCeti.Real.erfc (t / (√2 * b))) t := by
  rw [funext (stopLoss_mul_gaussianReal hb)]
  have hsq : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / (2 * b ^ 2)) (-t / b ^ 2) t := by
    convert (((hasDerivAt_id' t).fun_pow 2).fun_neg.div_const (2 * b ^ 2)) using 1
    field_simp [hb.ne']; ring
  have hexp := hsq.exp.const_mul (b / √(2 * Real.pi))
  have herfc := (TauCeti.Real.hasDerivAt_erfc (t / (√2 * b))).comp t
    (by simpa using (hasDerivAt_id t).div_const (√2 * b))
  have hprod :=
    (by simpa using (hasDerivAt_id t).div_const 2 : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) t).mul
      herfc
  convert hexp.sub hprod using 1
  · rfl
  · dsimp only [Function.comp_apply]
    rw [show -(t / (√2 * b)) ^ 2 = -t ^ 2 / (2 * b ^ 2) by
      rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring, Real.sqrt_mul zero_le_two]
    field_simp [hb.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
    ring

/-- Affine Jensen lower bound `-t ≤ stopLoss (fun x ↦ b * x) (gaussianReal 0 1) t`. -/
theorem neg_le_stopLoss_mul_gaussianReal (b t : ℝ) :
    -t ≤ stopLoss (fun x ↦ b * x) (gaussianReal 0 1) t := by
  have hm : Measurable (fun x : ℝ ↦ b * x) := measurable_const_mul b
  have hint : Integrable id ((gaussianReal 0 1).map (fun x ↦ b * x)) :=
    (integrable_map_measure continuous_id.aestronglyMeasurable hm.aemeasurable).mpr
      (hasSubgaussianMGF_id_stdGaussianReal.integrable.const_mul b)
  have hmean : ∫ y, y ∂(gaussianReal 0 1).map (fun x ↦ b * x) = 0 := by
    rw [integral_map hm.aemeasurable continuous_id'.aestronglyMeasurable, integral_const_mul,
      integral_id_gaussianReal, mul_zero]
  have hj := callPayoff_integral_le_callPriceMeasure hint t
  rw [hmean, callPayoff_apply, zero_sub, ← stopLoss_eq_callPriceMeasure_map hm.aemeasurable] at hj
  exact (le_max_left (-t) 0).trans hj

/-- Tangent-line lower bound for the scaled Gaussian stop-loss function (`0 < b`). -/
theorem mul_gaussianPDFReal_sub_mul_le_stopLoss_mul_gaussianReal {b : ℝ} (hb : 0 < b)
    (x t : ℝ) :
    b * gaussianPDFReal 0 1 x - (1 - cdf (gaussianReal 0 1) x) * t ≤
      stopLoss (fun y ↦ b * y) (gaussianReal 0 1) t := by
  let S : ℝ → ℝ := stopLoss (fun y ↦ b * y) (gaussianReal 0 1)
  have hm : Measurable (fun y : ℝ ↦ b * y) := measurable_const_mul b
  have hconv : ConvexOn ℝ Set.univ S := by
    rw [show S = callPriceMeasure ((gaussianReal 0 1).map (fun y ↦ b * y)) from
      funext (stopLoss_eq_callPriceMeasure_map hm.aemeasurable)]
    exact convexOn_callPriceMeasure
      ((integrable_map_measure continuous_id.aestronglyMeasurable hm.aemeasurable).mpr
        (hasSubgaussianMGF_id_stdGaussianReal.integrable.const_mul b))
  have herfc_x : TauCeti.Real.erfc ((b * x) / (√2 * b)) = 2 * (1 - cdf (gaussianReal 0 1) x) := by
    rw [show (b * x) / (√2 * b) = x / √2 by field_simp [hb.ne'],
      TauCeti.Probability.cdf_gaussianReal_zero_one x, TauCeti.Real.erfc_def]; ring
  have hS_bx : S (b * x) = b * gaussianPDFReal 0 1 x - b * x * (1 - cdf (gaussianReal 0 1) x) := by
    dsimp [S]
    rw [stopLoss_mul_gaussianReal hb (b * x), herfc_x,
      TauCeti.Probability.gaussianPDFReal_zero_one x,
      show -(b * x) ^ 2 / (2 * b ^ 2) = -(x ^ 2 / 2) by field_simp [hb.ne']]; ring
  have hd_bx : HasDerivAt S (-(1 - cdf (gaussianReal 0 1) x)) (b * x) := by
    convert hasDerivAt_stopLoss_mul_gaussianReal hb (b * x) using 1; rw [herfc_x]; ring
  have htangent : S (b * x) + (-(1 - cdf (gaussianReal 0 1) x)) * (t - b * x) ≤ S t := by
    rcases lt_trichotomy t (b * x) with hlt | rfl | hgt
    · have hslope := hconv.slope_le_of_hasDerivAt (mem_univ t) (mem_univ (b * x)) hlt hd_bx
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hslope; linarith
    · simp
    · have hslope := hconv.le_slope_of_hasDerivAt (mem_univ (b * x)) (mem_univ t) hgt hd_bx
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hslope; linarith
  linarith [hS_bx, htangent]

/-- Isoperimetric tangent-line lower bound for `stopLoss (fun y ↦ b * y) (gaussianReal 0 1) t`
(`0 < b`, `p ∈ Set.Ioo 0 1`). -/
theorem mul_gaussianPDFReal_quantile_sub_mul_le_stopLoss_mul_gaussianReal {b p : ℝ} (hb : 0 < b)
    (hp : p ∈ Set.Ioo 0 1) (t : ℝ) :
    b * gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) - p * t ≤
      stopLoss (fun y ↦ b * y) (gaussianReal 0 1) t := by
  have hp1 : 1 - p ∈ Set.Ioo 0 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  let x : ℝ := (gaussianReal 0 1).quantile (1 - p)
  have hq_neg : x = -(gaussianReal 0 1).quantile p := by
    dsimp [x]
    rw [TauCeti.Probability.quantile_gaussianReal_zero_one hp1,
      TauCeti.Probability.quantile_gaussianReal_zero_one hp,
      show 2 * (1 - p) - 1 = -(2 * p - 1) by ring, Real.erfInv_neg]; ring
  have hcdf_x : cdf (gaussianReal 0 1) x = 1 - p := by
    dsimp [x]
    rw [TauCeti.Probability.quantile_gaussianReal_zero_one hp1,
      TauCeti.Probability.cdf_gaussianReal_zero_one,
      mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne',
      Real.erf_erfInv ⟨by linarith [hp.2], by linarith [hp.1]⟩]; ring
  have hlb := mul_gaussianPDFReal_sub_mul_le_stopLoss_mul_gaussianReal hb x t
  rwa [hcdf_x, hq_neg, TauCeti.Probability.gaussianPDFReal_zero_neg, sub_sub_cancel] at hlb

/-- Expected absolute value of a standard Gaussian: `∫ x, |x| ∂gaussianReal 0 1 = √(2 / π)`. -/
theorem integral_abs_stdGaussianReal : ∫ x, |x| ∂gaussianReal 0 1 = √(2 / Real.pi) := by
  simpa using TauCeti.Probability.integral_abs_gaussianReal 1

end GaussianStopLoss

/-! ### 6. Gaussian sample maximum mean `m_d` and sharp `√(2 log d)` asymptotics -/

section GaussianSampleMaximum

/-- Expected maximum `m_d = 𝔼[max_{i ∈ Fin d} Z_i]` of `d` independent standard Gaussians (`0` at
`d = 0`). -/
noncomputable def gaussianMaxMean (d : ℕ) : ℝ :=
  if hd : 0 < d then
    ∫ z : Fin d → ℝ, Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦ z i)
      ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)
  else 0

lemma gaussianMaxMean_def (d : ℕ) :
    gaussianMaxMean d =
      if hd : 0 < d then
        ∫ z : Fin d → ℝ, Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦ z i)
          ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)
      else 0 := by rfl

/-- Integral formula for `gaussianMaxMean d` when `0 < d`. -/
lemma gaussianMaxMean_of_pos {d : ℕ} (hd : 0 < d) :
    gaussianMaxMean d =
      ∫ z : Fin d → ℝ, Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦ z i)
        ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) := by
  rw [gaussianMaxMean_def, dite_eq_left_of_eq_true (eq_true hd)]

@[simp, grind =]
theorem gaussianMaxMean_zero : gaussianMaxMean 0 = 0 := by simp [gaussianMaxMean]

private lemma continuous_finset_sup'_eval {d : ℕ} (hd : 0 < d) :
    Continuous (fun z : Fin d → ℝ ↦
      Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦ z i)) := by
  suffices ∀ (s : Finset (Fin d)) (hs : s.Nonempty),
      Continuous (fun z : Fin d → ℝ ↦ s.sup' hs (fun i ↦ z i)) from
    this Finset.univ ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  intro s hs
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using continuous_apply a
  | cons a t hat hne' ih =>
    rw [show (fun z : Fin d → ℝ ↦
        (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun i ↦ z i)) =
        fun z ↦ z a ⊔ t.sup' hne' (fun i ↦ z i) from funext fun _ ↦ Finset.sup'_cons hne' _]
    exact (continuous_apply a).sup ih

/-- For any mutually independent family `Z : Fin d → Ω → ℝ` (`0 < d`) of standard Gaussians on
`(Ω, P)`, `gaussianMaxMean d = ∫ ω, max_i Z_i(ω) ∂P`. -/
theorem gaussianMaxMean_eq_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 0 < d) {Z : Fin d → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) :
    gaussianMaxMean d =
      ∫ ω, Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦ Z i ω) ∂P := by
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hP_prob : IsProbabilityMeasure P := (hlaw ⟨0, hd⟩).isProbabilityMeasure
  have hpi := hindep.hasLaw_pi hlaw
  rw [gaussianMaxMean_of_pos hd, ← hpi.map_eq,
    integral_map hpi.aemeasurable (continuous_finset_sup'_eval hd).aestronglyMeasurable]

@[simp, grind =]
theorem gaussianMaxMean_one : gaussianMaxMean 1 = 0 := by
  rw [gaussianMaxMean_of_pos Nat.one_pos]
  have heq : (fun z : Fin 1 → ℝ ↦
      Finset.univ.sup' ⟨⟨0, Nat.one_pos⟩, Finset.mem_univ _⟩ (fun i ↦ z i)) = fun z ↦ z 0 := by
    ext z
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by rw [Fin.eq_zero i])
      (Finset.le_sup' (fun i ↦ z i) (Finset.mem_univ 0))
  rw [heq]
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) (0 : Fin 1)
  have hint := integral_map (μ := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)
    (f := fun x : ℝ ↦ x) (measurable_pi_apply (0 : Fin 1)).aemeasurable
    continuous_id'.aestronglyMeasurable
  rw [hmp.map_eq, integral_id_gaussianReal] at hint
  exact hint.symm

private lemma hasSubgaussianMGF_stdGaussian_coord {d : ℕ} (i : Fin d) :
    HasSubgaussianMGF (fun z : Fin d → ℝ ↦ z i) 1
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i
  exact (HasSubgaussianMGF.id_map_iff (measurable_pi_apply i).aemeasurable).mp
    (hmp.map_eq.symm ▸ hasSubgaussianMGF_id_stdGaussianReal)

private lemma integral_abs_sub_pi_gaussianReal {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ∫ z : Fin d → ℝ, |z i - z j| ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) =
      2 / √Real.pi := by
  let γ := Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)
  have hindep : IndepFun (fun z : Fin d → ℝ ↦ z i) (fun z : Fin d → ℝ ↦ z j) γ :=
    (iIndepFun_pi (μ := fun _ : Fin d ↦ gaussianReal 0 1) fun _ ↦ aemeasurable_id).indepFun hij
  have hpair : γ.map (fun z : Fin d → ℝ ↦ (z i, z j)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [hindep.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable,
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i).map_eq,
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) j).map_eq]
  let φ : ℝ × ℝ → ℝ := fun p ↦ 1 / √2 * p.1 + -(1 / √2) * p.2
  have hφm : Measurable φ := by fun_prop
  have hpair_m : Measurable (fun z : Fin d → ℝ ↦ (z i, z j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hlin : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map φ = gaussianReal 0 1 :=
    TauCeti.Probability.gaussianReal_map_linear_combination (1 / √2) (-(1 / √2))
      (by rw [neg_sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num)
  have hdiff_eq : ∀ z : Fin d → ℝ, |z i - z j| = √2 * |φ (z i, z j)| := fun z ↦ by
    have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
    rw [show z i - z j = √2 * φ (z i, z j) by dsimp [φ]; field_simp [h2.ne']; ring,
      abs_mul, abs_of_pos h2]
  simp_rw [hdiff_eq]; rw [integral_const_mul]
  have hint_eq : (∫ z : Fin d → ℝ, |φ (z i, z j)| ∂γ) = ∫ x : ℝ, |x| ∂gaussianReal 0 1 := by
    calc ∫ z : Fin d → ℝ, |φ (z i, z j)| ∂γ
        = ∫ x : ℝ, |x| ∂γ.map (φ ∘ fun z : Fin d → ℝ ↦ (z i, z j)) :=
          (integral_map (hφm.comp hpair_m).aemeasurable continuous_abs.aestronglyMeasurable).symm
      _ = ∫ x : ℝ, |x| ∂((gaussianReal 0 1).prod (gaussianReal 0 1)).map φ := by
          rw [← Measure.map_map hφm hpair_m, hpair]
      _ = ∫ x : ℝ, |x| ∂gaussianReal 0 1 := by rw [hlin]
  rw [hint_eq, integral_abs_stdGaussianReal, ← Real.sqrt_mul zero_le_two,
    show (2 : ℝ) * (2 / Real.pi) = 2 ^ 2 / Real.pi by ring,
    Real.sqrt_div (by positivity), Real.sqrt_sq zero_le_two]

private lemma integral_max_pair_pi_gaussianReal {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ∫ z : Fin d → ℝ, max (z i) (z j) ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) =
      1 / √Real.pi := by
  let γ := Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)
  have hmax : ∀ z : Fin d → ℝ, max (z i) (z j) = (z i + z j + |z i - z j|) / 2 := fun z ↦ by
    rcases le_total (z i) (z j) with hle | hle
    · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    · rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
  simp_rw [hmax]
  have hi : Integrable (fun z : Fin d → ℝ ↦ z i) γ :=
    (hasSubgaussianMGF_stdGaussian_coord i).integrable
  have hj : Integrable (fun z : Fin d → ℝ ↦ z j) γ :=
    (hasSubgaussianMGF_stdGaussian_coord j).integrable
  have habs : Integrable (fun z : Fin d → ℝ ↦ |z i - z j|) γ := (hi.sub hj).abs
  have hij_sum : Integrable (fun z : Fin d → ℝ ↦ z i + z j) γ := hi.add hj
  rw [integral_div, integral_add hij_sum habs, integral_add hi hj,
    (hasSubgaussianMGF_stdGaussian_coord i).integral_eq_zero,
    (hasSubgaussianMGF_stdGaussian_coord j).integral_eq_zero,
    integral_abs_sub_pi_gaussianReal hij]
  ring

/-- Closed form `gaussianMaxMean 2 = 1 / √π`. -/
theorem gaussianMaxMean_two : gaussianMaxMean 2 = 1 / √Real.pi := by
  rw [gaussianMaxMean_of_pos (by omega)]
  rw [show (fun z : Fin 2 → ℝ ↦
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i ↦ z i)) =
      fun z ↦ max (z 0) (z 1) from funext fun z ↦
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp)
      (max_le (Finset.le_sup' (fun i ↦ z i) (Finset.mem_univ 0))
        (Finset.le_sup' (fun i ↦ z i) (Finset.mem_univ 1)))]
  exact integral_max_pair_pi_gaussianReal (by decide : (0 : Fin 2) ≠ 1)

private lemma max_three_add_max_neg_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) = (|a - b| + |b - c| + |c - a|) / 2 := by
  rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb
  · have hac : a ≤ c := hab.trans hbc
    rw [max_eq_right hbc, max_eq_right hac, max_eq_left (neg_le_neg hbc),
      max_eq_left (neg_le_neg hab), abs_of_nonpos (sub_nonpos.mpr hab),
      abs_of_nonpos (sub_nonpos.mpr hbc), abs_of_nonneg (sub_nonneg.mpr hac)]; ring
  · rcases le_total a c with hac | hca
    · rw [max_eq_left hcb, max_eq_right hab, max_eq_right (neg_le_neg hcb),
        max_eq_left (neg_le_neg hac), abs_of_nonpos (sub_nonpos.mpr hab),
        abs_of_nonneg (sub_nonneg.mpr hcb), abs_of_nonneg (sub_nonneg.mpr hac)]; ring
    · rw [max_eq_left hcb, max_eq_right hab, max_eq_right (neg_le_neg hcb),
        max_eq_right (neg_le_neg hca), abs_of_nonpos (sub_nonpos.mpr hab),
        abs_of_nonneg (sub_nonneg.mpr hcb), abs_of_nonpos (sub_nonpos.mpr hca)]; ring
  · rcases le_total a c with hac | hca
    · rw [max_eq_right hbc, max_eq_right hac, max_eq_left (neg_le_neg hbc),
        max_eq_right (neg_le_neg hba), abs_of_nonneg (sub_nonneg.mpr hba),
        abs_of_nonpos (sub_nonpos.mpr hbc), abs_of_nonneg (sub_nonneg.mpr hac)]; ring
    · rw [max_eq_right hbc, max_eq_left hca, max_eq_left (neg_le_neg hbc),
        max_eq_right (neg_le_neg hba), abs_of_nonneg (sub_nonneg.mpr hba),
        abs_of_nonpos (sub_nonpos.mpr hbc), abs_of_nonpos (sub_nonpos.mpr hca)]; ring
  · have hca : c ≤ a := hcb.trans hba
    rw [max_eq_left hcb, max_eq_left hba, max_eq_right (neg_le_neg hcb),
      max_eq_right (neg_le_neg hca), abs_of_nonneg (sub_nonneg.mpr hba),
      abs_of_nonneg (sub_nonneg.mpr hcb), abs_of_nonpos (sub_nonpos.mpr hca)]; ring

/-- Closed form `gaussianMaxMean 3 = 3 / (2 * √π)`. -/
theorem gaussianMaxMean_three : gaussianMaxMean 3 = 3 / (2 * √Real.pi) := by
  let γ := Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 1)
  have hneg_pres : γ.map (fun z : Fin 3 → ℝ ↦ -z) = γ := by
    rw [show (fun z : Fin 3 → ℝ ↦ -z) = fun z i ↦ -(z i) from rfl]
    simpa [γ, gaussianReal_map_neg] using
      (Measure.pi_map_pi (μ := fun _ : Fin 3 ↦ gaussianReal 0 1)
        (f := fun _ (x : ℝ) ↦ -x) fun _ ↦ measurable_neg.aemeasurable)
  let M : (Fin 3 → ℝ) → ℝ := fun z ↦
    Finset.univ.sup' ⟨⟨0, Nat.succ_pos 2⟩, Finset.mem_univ _⟩ (fun i ↦ z i)
  have hM_eq_max : ∀ z : Fin 3 → ℝ, M z = max (z 0) (max (z 1) (z 2)) := fun z ↦
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp)
      (max_le (Finset.le_sup' (fun i ↦ z i) (Finset.mem_univ 0))
        (max_le (Finset.le_sup' (fun i ↦ z i) (Finset.mem_univ 1))
          (Finset.le_sup' (fun i ↦ z i) (Finset.mem_univ 2))))
  have hM_int : Integrable M γ :=
    integrable_sup'_of_hasSubgaussianMGF _ fun i _ ↦ hasSubgaussianMGF_stdGaussian_coord i
  have hMneg_int : Integrable (fun z ↦ M (-z)) γ :=
    (integrable_map_measure (continuous_finset_sup'_eval (Nat.succ_pos 2)).aestronglyMeasurable
      measurable_neg.aemeasurable).mp (hneg_pres.symm ▸ hM_int)
  have hM_neg_eq : ∫ z, M (-z) ∂γ = gaussianMaxMean 3 := by
    rw [gaussianMaxMean_of_pos (Nat.succ_pos 2)]
    calc ∫ z, M (-z) ∂γ
        = ∫ z, M z ∂γ.map (fun z : Fin 3 → ℝ ↦ -z) :=
          (integral_map (f := M) measurable_neg.aemeasurable
            (continuous_finset_sup'_eval (Nat.succ_pos 2)).aestronglyMeasurable).symm
      _ = ∫ z, M z ∂γ := by rw [hneg_pres]
  have hpt : ∀ z : Fin 3 → ℝ,
      M z + M (-z) = (|z 0 - z 1| + |z 1 - z 2| + |z 2 - z 0|) / 2 := fun z ↦ by
    rw [hM_eq_max z, hM_eq_max (-z)]; exact max_three_add_max_neg_three (z 0) (z 1) (z 2)
  have h01 : Integrable (fun z : Fin 3 → ℝ ↦ |z 0 - z 1|) γ :=
    ((hasSubgaussianMGF_stdGaussian_coord 0).integrable.sub
      (hasSubgaussianMGF_stdGaussian_coord 1).integrable).abs
  have h12 : Integrable (fun z : Fin 3 → ℝ ↦ |z 1 - z 2|) γ :=
    ((hasSubgaussianMGF_stdGaussian_coord 1).integrable.sub
      (hasSubgaussianMGF_stdGaussian_coord 2).integrable).abs
  have h20 : Integrable (fun z : Fin 3 → ℝ ↦ |z 2 - z 0|) γ :=
    ((hasSubgaussianMGF_stdGaussian_coord 2).integrable.sub
      (hasSubgaussianMGF_stdGaussian_coord 0).integrable).abs
  have h012 : Integrable (fun z : Fin 3 → ℝ ↦ |z 0 - z 1| + |z 1 - z 2|) γ := h01.add h12
  have hsum : gaussianMaxMean 3 + gaussianMaxMean 3 =
      ((2 / √Real.pi) + (2 / √Real.pi) + (2 / √Real.pi)) / 2 := by
    calc gaussianMaxMean 3 + gaussianMaxMean 3
        = (∫ z, M z ∂γ) + ∫ z, M (-z) ∂γ := by
          rw [hM_neg_eq, gaussianMaxMean_of_pos (Nat.succ_pos 2)]
      _ = ∫ z, (M z + M (-z)) ∂γ := (integral_add hM_int hMneg_int).symm
      _ = (∫ z, (|z 0 - z 1| + |z 1 - z 2| + |z 2 - z 0|) ∂γ) / 2 := by
          simp_rw [hpt]; exact integral_div 2 _
      _ = ((2 / √Real.pi) + (2 / √Real.pi) + (2 / √Real.pi)) / 2 := by
          rw [integral_add h012 h20, integral_add h01 h12,
            integral_abs_sub_pi_gaussianReal (by decide : (0 : Fin 3) ≠ 1),
            integral_abs_sub_pi_gaussianReal (by decide : (1 : Fin 3) ≠ 2),
            integral_abs_sub_pi_gaussianReal (by decide : (2 : Fin 3) ≠ 0)]
  linarith [show ((2 / √Real.pi) + (2 / √Real.pi) + (2 / √Real.pi)) / 2 =
    2 * (3 / (2 * √Real.pi)) by ring]

/-- Strict positivity `0 < gaussianMaxMean d` for every `d ≥ 2`. -/
theorem gaussianMaxMean_pos {d : ℕ} (hd : 2 ≤ d) : 0 < gaussianMaxMean d := by
  have hd0 : 0 < d := by omega
  let γ := Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hij : i₀ ≠ i₁ := fun h ↦ zero_ne_one (congrArg Fin.val h)
  have hmax_int := (hasSubgaussianMGF_stdGaussian_coord i₀).integrable.sup
    (hasSubgaussianMGF_stdGaussian_coord i₁).integrable
  have hM_int : Integrable (fun z : Fin d → ℝ ↦
      Finset.univ.sup' ⟨⟨0, hd0⟩, Finset.mem_univ _⟩ (fun i ↦ z i)) γ :=
    integrable_sup'_of_hasSubgaussianMGF _ fun i _ ↦ hasSubgaussianMGF_stdGaussian_coord i
  have hle := integral_mono hmax_int hM_int fun z ↦
    max_le (Finset.le_sup' (fun i ↦ z i) (Finset.mem_univ i₀))
      (Finset.le_sup' (fun i ↦ z i) (Finset.mem_univ i₁))
  simp only [Pi.sup_apply] at hle
  rw [integral_max_pair_pi_gaussianReal hij, ← gaussianMaxMean_of_pos hd0] at hle
  exact (by positivity : (0 : ℝ) < 1 / √Real.pi).trans_le hle

/-- Non-asymptotic upper bound `gaussianMaxMean d ≤ √(2 * log d)` for `d ≥ 1`. -/
theorem gaussianMaxMean_le_sqrt_two_mul_log {d : ℕ} (hd : 1 ≤ d) :
    gaussianMaxMean d ≤ √(2 * Real.log (d : ℝ)) := by
  have hd0 : 0 < d := by omega
  rw [gaussianMaxMean_of_pos hd0]
  simpa using integral_sup'_le_sqrt_of_hasSubgaussianMGF
    (s := (Finset.univ : Finset (Fin d))) ⟨⟨0, hd0⟩, Finset.mem_univ _⟩
    (fun i _ ↦ hasSubgaussianMGF_stdGaussian_coord i)

private lemma tendsto_cdf_gaussian_pow_zero {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Tendsto (fun d : ℕ ↦ cdf (gaussianReal 0 1) (c * √(2 * Real.log (d : ℝ))) ^ d)
      atTop (𝓝 0) := by
  let η : ℝ := (1 - c ^ 2) / 2
  have hη : 0 < η := by dsimp [η]; nlinarith
  let C₀ : ℝ := c ^ 2 / (2 * η) + 1 / 2
  have hsq_bound : ∀ d : ℕ, 1 ≤ d →
      ((c * √(2 * Real.log (d : ℝ)) + 1) ^ 2) / 2 ≤ (1 - η) * Real.log (d : ℝ) + C₀ := by
    intro d hd
    let x : ℝ := √(Real.log (d : ℝ))
    have hx2 : x ^ 2 = Real.log (d : ℝ) := Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast hd))
    rw [Real.sqrt_mul zero_le_two, show √(Real.log (d : ℝ)) = x from rfl, ← hx2]
    have h2sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hexp1 : (c * (√2 * x) + 1) ^ 2 = 2 * c ^ 2 * x ^ 2 + 2 * c * √2 * x + 1 := by
      calc (c * (√2 * x) + 1) ^ 2 = c ^ 2 * (√2) ^ 2 * x ^ 2 + 2 * c * √2 * x + 1 := by ring
        _ = 2 * c ^ 2 * x ^ 2 + 2 * c * √2 * x + 1 := by rw [h2sq]; ring
    have hexp2 : (2 * η * x - c * √2) ^ 2 =
        4 * η ^ 2 * x ^ 2 - 4 * η * c * √2 * x + 2 * c ^ 2 := by
      calc (2 * η * x - c * √2) ^ 2
          = 4 * η ^ 2 * x ^ 2 - 4 * η * c * √2 * x + c ^ 2 * (√2) ^ 2 := by ring
        _ = 4 * η ^ 2 * x ^ 2 - 4 * η * c * √2 * x + 2 * c ^ 2 := by rw [h2sq]; ring
    have hdiff : ((1 - η) * x ^ 2 + C₀) - ((c * (√2 * x) + 1) ^ 2) / 2 =
        (2 * η * x - c * √2) ^ 2 / (4 * η) := by
      rw [hexp1, hexp2]
      have hη_def : 1 - c ^ 2 = 2 * η := by dsimp [η]; ring
      dsimp [C₀]; field_simp [hη.ne']
      linear_combination (4 * η * x ^ 2) * hη_def
    linarith [div_nonneg (sq_nonneg (2 * η * x - c * √2)) (by positivity : (0 : ℝ) ≤ 4 * η)]
  have hmp_tendsto : Tendsto (fun d : ℕ ↦
      (d : ℝ) * gaussianPDFReal 0 1 (c * √(2 * Real.log (d : ℝ)) + 1)) atTop atTop := by
    have hbase : Tendsto (fun d : ℕ ↦
        (√(2 * Real.pi))⁻¹ * Real.exp (-C₀) * Real.exp (η * Real.log (d : ℝ))) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (Real.tendsto_exp_atTop.comp
          (Tendsto.const_mul_atTop hη (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
    refine tendsto_atTop_mono' atTop ?_ hbase
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.succ_le_iff.mp hd)
    calc (√(2 * Real.pi))⁻¹ * Real.exp (-C₀) * Real.exp (η * Real.log (d : ℝ))
        = (√(2 * Real.pi))⁻¹ *
            Real.exp (Real.log (d : ℝ) - ((1 - η) * Real.log (d : ℝ) + C₀)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (√(2 * Real.pi))⁻¹ *
            Real.exp (Real.log (d : ℝ) - (c * √(2 * Real.log (d : ℝ)) + 1) ^ 2 / 2) := by
          gcongr; exact hsq_bound d hd
      _ = (d : ℝ) * gaussianPDFReal 0 1 (c * √(2 * Real.log (d : ℝ)) + 1) := by
          rw [TauCeti.Probability.gaussianPDFReal_zero_one, sub_eq_add_neg, Real.exp_add,
            Real.exp_log hd_pos]; ring
  refine squeeze_zero_norm' ?_
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmp_tendsto))
  filter_upwards [eventually_ge_atTop 1] with d _
  let td : ℝ := c * √(2 * Real.log (d : ℝ))
  have hcdf_nn : 0 ≤ cdf (gaussianReal 0 1) td := cdf_nonneg _ _
  rw [Real.norm_of_nonneg (pow_nonneg hcdf_nn d)]
  have htail := TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
    (m := 0) (s := td) (t := 1) 1 (by positivity)
  rw [one_mul, Measure.measureReal_Ioi_eq_one_sub_cdf] at htail
  have hcdf_le : cdf (gaussianReal 0 1) td ≤ Real.exp (-gaussianPDFReal 0 1 (td + 1)) :=
    (show cdf (gaussianReal 0 1) td ≤ 1 - gaussianPDFReal 0 1 (td + 1) by linarith).trans
      (Real.one_sub_le_exp_neg _)
  simpa only [Function.comp_apply, td, ← Real.exp_nat_mul, mul_neg] using
    pow_le_pow_left₀ hcdf_nn hcdf_le d

/-- Sharp asymptotic law `gaussianMaxMean d / √(2 * log d) → 1` as `d → ∞`. -/
theorem tendsto_gaussianMaxMean_div_sqrt_two_mul_log :
    Tendsto (fun d : ℕ ↦ gaussianMaxMean d / √(2 * Real.log (d : ℝ))) atTop (𝓝 1) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let c : ℝ := max (1 / 2) ((1 + a) / 2)
    have hc0 : 0 < c := lt_max_of_lt_left (by norm_num)
    have hc1 : c < 1 := max_lt (by norm_num) (by linarith)
    have hac : a < c := lt_max_of_lt_right (by linarith)
    let q : ℕ → ℝ := fun d ↦ cdf (gaussianReal 0 1) (c * √(2 * Real.log (d : ℝ))) ^ d
    have hq_lim : Tendsto q atTop (𝓝 0) := tendsto_cdf_gaussian_pow_zero hc0 hc1
    have hL_inv_lim : Tendsto (fun d : ℕ ↦ (√(2 * Real.log (d : ℝ)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (Tendsto.const_mul_atTop zero_lt_two
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
    have hrhs_lim : Tendsto (fun d : ℕ ↦ c * (1 - q d) - √(q d) * (√(2 * Real.log (d : ℝ)))⁻¹)
        atTop (𝓝 c) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hq_lim).const_mul c).sub
        (((Real.continuous_sqrt.tendsto 0).comp hq_lim).mul hL_inv_lim)
    filter_upwards [eventually_ge_atTop 2, hrhs_lim.eventually (lt_mem_nhds hac)] with d hd hgt
    have hd0 : 0 < d := by omega
    have hfin_ne : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd)
    let L : ℝ := √(2 * Real.log (d : ℝ))
    have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
    let td : ℝ := c * L
    let γ := Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)
    let M : (Fin d → ℝ) → ℝ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ z i)
    let A : Set (Fin d → ℝ) := {z | M z ≤ td}
    have hA_meas : MeasurableSet A :=
      measurableSet_Iic.preimage (continuous_finset_sup'_eval hd0).measurable
    have hq_eq : γ.real A = q d := by
      have hindep : iIndepFun (fun (i : Fin d) (z : Fin d → ℝ) ↦ z i) γ :=
        iIndepFun_pi (μ := fun _ : Fin d ↦ gaussianReal 0 1) fun _ ↦ aemeasurable_id
      have hlaw : ∀ i : Fin d, HasLaw (fun z : Fin d → ℝ ↦ z i) (gaussianReal 0 1) γ :=
        fun i ↦ (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i).hasLaw
      simpa [A, M, q, td, L] using
        TauCeti.Probability.measureReal_setOf_max_le_iid hindep hlaw td
    have hqd_pos : 0 < q d :=
      pow_pos (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero td) d
    let α : ℝ := √(q d)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr hqd_pos
    let i₀ : Fin d := ⟨0, hd0⟩
    have hpt : ∀ z : Fin d → ℝ,
        td * Aᶜ.indicator 1 z - α / 2 * (z i₀) ^ 2 - (1 / (2 * α)) * A.indicator 1 z ≤ M z := by
      intro z
      by_cases hz : z ∈ A
      · have hnot : z ∉ Aᶜ := fun hc ↦ hc hz
        simp only [Set.indicator_of_notMem hnot, Set.indicator_of_mem hz,
          Pi.one_apply, mul_zero, mul_one, zero_sub]
        have hz0_le : z i₀ ≤ M z := Finset.le_sup' (fun i ↦ z i) (Finset.mem_univ i₀)
        have hdiff : α / 2 * (z i₀) ^ 2 + 1 / (2 * α) - |z i₀| =
            (α * |z i₀| - 1) ^ 2 / (2 * α) := by
          field_simp [hα_pos.ne']; rw [← sq_abs (z i₀)]; ring
        linarith [div_nonneg (sq_nonneg (α * |z i₀| - 1)) (by positivity : (0 : ℝ) ≤ 2 * α),
          neg_abs_le (z i₀)]
      · have hlt_M : td < M z := not_le.mp (show ¬ M z ≤ td from hz)
        simp only [Set.indicator_of_mem (show z ∈ Aᶜ from hz), Set.indicator_of_notMem hz,
          Pi.one_apply, mul_one, mul_zero, sub_zero]
        nlinarith [sq_nonneg (z i₀), hα_pos.le]
    have hsq_int : Integrable (fun z : Fin d → ℝ ↦ (z i₀) ^ 2) γ := by
      simpa using (hasSubgaussianMGF_stdGaussian_coord i₀).memLp 2 |>.integrable_sq
    have hsq_val : ∫ z : Fin d → ℝ, (z i₀) ^ 2 ∂γ = 1 := by
      have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i₀
      have hint := integral_map (μ := γ) (f := fun x : ℝ ↦ x ^ 2)
        (measurable_pi_apply i₀).aemeasurable (continuous_pow 2).aestronglyMeasurable
      rw [hmp.map_eq, TauCeti.Probability.integral_sq_gaussianReal 0 1] at hint
      simpa using hint.symm
    have hAc_int : Integrable (fun z ↦ td * Aᶜ.indicator 1 z) γ :=
      ((integrable_const (1 : ℝ)).indicator hA_meas.compl).const_mul td
    have hB_int : Integrable (fun z ↦ α / 2 * (z i₀) ^ 2) γ := hsq_int.const_mul (α / 2)
    have hAB_int : Integrable (fun z ↦ td * Aᶜ.indicator 1 z - α / 2 * (z i₀) ^ 2) γ :=
      hAc_int.sub hB_int
    have hA_int : Integrable (fun z ↦ (1 / (2 * α)) * A.indicator 1 z) γ :=
      ((integrable_const (1 : ℝ)).indicator hA_meas).const_mul (1 / (2 * α))
    have hM_int : Integrable M γ :=
      integrable_sup'_of_hasSubgaussianMGF _ fun i _ ↦ hasSubgaussianMGF_stdGaussian_coord i
    have hint_le := integral_mono (hAB_int.sub hA_int) hM_int hpt
    simp only [Pi.sub_apply] at hint_le
    rw [integral_sub hAB_int hA_int, integral_sub hAc_int hB_int, integral_const_mul,
      integral_const_mul, integral_const_mul, hsq_val, integral_indicator_one hA_meas.compl,
      integral_indicator_one hA_meas, measureReal_compl hA_meas, probReal_univ, hq_eq] at hint_le
    have hsimp_lb : td * (1 - q d) - α / 2 * 1 - 1 / (2 * α) * q d = c * L * (1 - q d) - α := by
      rw [(Real.sq_sqrt hqd_pos.le).symm]; dsimp [td]; field_simp [hα_pos.ne']; ring
    rw [hsimp_lb, show ∫ z, M z ∂γ = gaussianMaxMean d from (gaussianMaxMean_of_pos hd0).symm]
      at hint_le
    have hdiv_le : c * (1 - q d) - α * L⁻¹ ≤ gaussianMaxMean d / L := by
      rw [le_div_iff₀ hL_pos]
      have hαL : α * L⁻¹ * L = α := inv_mul_cancel_right₀ hL_pos.ne' α
      linarith [show (c * (1 - q d) - α * L⁻¹) * L = c * L * (1 - q d) - α * L⁻¹ * L by ring]
    exact hgt.trans_le hdiv_le
  · filter_upwards [eventually_ge_atTop 2] with d hd
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd)
    have hL_pos : 0 < √(2 * Real.log (d : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    exact ((div_le_one hL_pos).mpr (gaussianMaxMean_le_sqrt_two_mul_log (by omega))).trans_lt hb

end GaussianSampleMaximum

end Papers.arxiv_2604_26819
