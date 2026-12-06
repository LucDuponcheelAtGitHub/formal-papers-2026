module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "A Probabilistic Sign Rule
   for Quotients of Positive Series and Integral Transforms", arXiv:2607.02511,
   https://arxiv.org/abs/2607.02511. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02511.OrdersAndRegularity
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import Papers.arxiv_2607_02511.VarianceRule

/-!
# Truncated Series, Truncated Integrals, and Discrete Tail Sign Rule

This module formalizes lower and upper truncated weight integrals and laws, the truncation sign
rule and log-supermodularity, the lower incomplete gamma application, and the discrete sign rule
and single-law covariance identity for tail sums in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2607_02511.lowerTruncIntegral`, `Papers.arxiv_2607_02511.upperTruncIntegral`,
  `Papers.arxiv_2607_02511.lowerTruncLaw`, `Papers.arxiv_2607_02511.upperTruncLaw`,
  `Papers.arxiv_2607_02511.stochasticLe_lowerTruncLaw`,
  `Papers.arxiv_2607_02511.stochasticLe_upperTruncLaw`,
  `Papers.arxiv_2607_02511.monotoneOn_div_lowerTruncIntegral`,
  `Papers.arxiv_2607_02511.antitoneOn_div_lowerTruncIntegral`,
  `Papers.arxiv_2607_02511.monotoneOn_div_upperTruncIntegral`,
  `Papers.arxiv_2607_02511.antitoneOn_div_upperTruncIntegral`,
  `Papers.arxiv_2607_02511.lowerTruncIntegral_determinant_sign`,
  `Papers.arxiv_2607_02511.upperTruncIntegral_determinant_sign`,
  `Papers.arxiv_2607_02511.monotoneOn_div_lowerIncompleteGamma`,
  `Papers.arxiv_2607_02511.lowerIncompleteGamma_logSupermodular`.
* `Papers.arxiv_2607_02511.discreteTailSum`, `Papers.arxiv_2607_02511.discreteTailLaw`,
  `Papers.arxiv_2607_02511.discreteForwardKernel`,
  `Papers.arxiv_2607_02511.integral_discreteForwardKernel_eq_div`,
  `Papers.arxiv_2607_02511.discrete_tail_sign_rule`,
  `Papers.arxiv_2607_02511.discreteTailSum_mul_le_sq_of_logConcave`,
  `Papers.arxiv_2607_02511.discreteTailSum_turan_eq_neg_mul_covariance`.

## Source correspondence

* Subsection 2.5: Eq. (7), Lemma 2.25, Corollary 2.26 (Eq. (9)), Example 2.27, Eq. (10),
  Lemma 2.28, Remark 2.30.

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2607_02511

/-! ### 3. Truncated Series and Integrals -/

private theorem withDensity_indicator_eq_oneParamLaw {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (J A : Set α) (w : ℝ → α → ℝ) (l : ℝ) (hA : MeasurableSet A) :
    (μ.restrict J).withDensity
        (fun t ↦ ENNReal.ofReal (A.indicator (w l) t / oneParamIntegral μ (J ∩ A) w l)) =
      oneParamLaw μ (J ∩ A) w l := by
  ext S hS
  rw [oneParamLaw_def, inducedLaw_def, ← oneParamIntegral_eq_weightIntegral,
    withDensity_apply _ hS, withDensity_apply _ hS]
  simp_rw [show ∀ t, ENNReal.ofReal (A.indicator (w l) t / oneParamIntegral μ (J ∩ A) w l) =
    A.indicator (fun s ↦ ENNReal.ofReal (w l s / oneParamIntegral μ (J ∩ A) w l)) t from
      fun t ↦ by by_cases ht : t ∈ A <;> simp [ht]]
  rw [lintegral_indicator hA, Measure.restrict_restrict hS, Measure.restrict_restrict hA,
    Measure.restrict_restrict hS,
    show A ∩ (S ∩ J) = S ∩ (J ∩ A) by ext; simp only [mem_inter_iff]; tauto]

private theorem integrableOn_indicator_of_inter {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {J A : Set α} {f : α → ℝ} (hA : MeasurableSet A) (hint : IntegrableOn f (J ∩ A) μ) :
    IntegrableOn (A.indicator f) J μ := by
  rw [IntegrableOn, integrable_indicator_iff hA, IntegrableOn, Measure.restrict_restrict hA,
    inter_comm]; exact hint

/-- Restricting the support set from $J$ to a subset $S \subseteq J$ preserves
`HasParamRegularity`. -/
theorem HasParamRegularity.mono_set {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S J : Set α} (hSJ : S ⊆ J) {Λ : Set ℝ} {w : ℝ → α → ℝ}
    (hw : HasParamRegularity μ J Λ w) : HasParamRegularity μ S Λ w where
  pos r hr t ht := hw.pos r hr t (hSJ ht)
  contDiffOn_log t ht := hw.contDiffOn_log t (hSJ ht)
  integrableOn r hr := (hw.integrableOn r hr).mono_set hSJ
  exists_majorant a b hab hsub :=
    let ⟨m, hm_int, hm_bound⟩ := hw.exists_majorant a b hab hsub
    ⟨m, hm_int.mono_set hSJ, ae_restrict_of_ae_restrict_of_subset hSJ hm_bound⟩

section TruncationDefs

variable {α : Type*} [Preorder α] [MeasurableSpace α]

/-- Lower truncated weight integral $\Phi^-(\lambda, x) = \int_{J \cap (-\infty, x]}
w_\lambda(t)\,\mathrm{d}\mu(t)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lowerTruncIntegral (μ : Measure α) (J : Set α) (w : ℝ → α → ℝ) (l : ℝ)
    (x : α) : ℝ := ∫ t in J ∩ Set.Iic x, w l t ∂μ

/-- Unfolding identity for `lowerTruncIntegral`. -/
theorem lowerTruncIntegral_def (μ : Measure α) (J : Set α) (w : ℝ → α → ℝ) (l : ℝ) (x : α) :
    lowerTruncIntegral μ J w l x = ∫ t in J ∩ Set.Iic x, w l t ∂μ := rfl

/-- Upper truncated weight integral $\Phi^+(\lambda, x) = \int_{J \cap [x, \infty)}
w_\lambda(t)\,\mathrm{d}\mu(t)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def upperTruncIntegral (μ : Measure α) (J : Set α) (w : ℝ → α → ℝ) (l : ℝ)
    (x : α) : ℝ := ∫ t in J ∩ Set.Ici x, w l t ∂μ

/-- Unfolding identity for `upperTruncIntegral`. -/
theorem upperTruncIntegral_def (μ : Measure α) (J : Set α) (w : ℝ → α → ℝ) (l : ℝ) (x : α) :
    upperTruncIntegral μ J w l x = ∫ t in J ∩ Set.Ici x, w l t ∂μ := rfl

/-- Lower truncated probability law $P_x^-$ on $J \cap (-\infty, x]$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lowerTruncLaw (μ : Measure α) (J : Set α) (w : ℝ → α → ℝ) (l : ℝ)
    (x : α) : Measure α :=
  (μ.restrict J).withDensity
    (fun t ↦ ENNReal.ofReal ((Set.Iic x).indicator (w l) t / lowerTruncIntegral μ J w l x))

/-- Unfolding identity for `lowerTruncLaw`. -/
theorem lowerTruncLaw_def (μ : Measure α) (J : Set α) (w : ℝ → α → ℝ) (l : ℝ) (x : α) :
    lowerTruncLaw μ J w l x = (μ.restrict J).withDensity
      (fun t ↦ ENNReal.ofReal ((Set.Iic x).indicator (w l) t / lowerTruncIntegral μ J w l x)) := rfl

/-- Upper truncated probability law $P_x^+$ on $J \cap [x, \infty)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def upperTruncLaw (μ : Measure α) (J : Set α) (w : ℝ → α → ℝ) (l : ℝ)
    (x : α) : Measure α :=
  (μ.restrict J).withDensity
    (fun t ↦ ENNReal.ofReal ((Set.Ici x).indicator (w l) t / upperTruncIntegral μ J w l x))

/-- Unfolding identity for `upperTruncLaw`. -/
theorem upperTruncLaw_def (μ : Measure α) (J : Set α) (w : ℝ → α → ℝ) (l : ℝ) (x : α) :
    upperTruncLaw μ J w l x = (μ.restrict J).withDensity
      (fun t ↦ ENNReal.ofReal ((Set.Ici x).indicator (w l) t / upperTruncIntegral μ J w l x)) := rfl

/-- When $(-\infty, x]$ is measurable, `lowerTruncLaw` coincides with `oneParamLaw` on
$J \cap (-\infty, x]$. -/
theorem lowerTruncLaw_eq_oneParamLaw {μ : Measure α} {J : Set α} {w : ℝ → α → ℝ} {l : ℝ} {x : α}
    (hx : MeasurableSet (Set.Iic x)) :
    lowerTruncLaw μ J w l x = oneParamLaw μ (J ∩ Set.Iic x) w l :=
  withDensity_indicator_eq_oneParamLaw μ J (Set.Iic x) w l hx

/-- When $[x, \infty)$ is measurable, `upperTruncLaw` coincides with `oneParamLaw` on
$J \cap [x, \infty)$. -/
theorem upperTruncLaw_eq_oneParamLaw {μ : Measure α} {J : Set α} {w : ℝ → α → ℝ} {l : ℝ} {x : α}
    (hx : MeasurableSet (Set.Ici x)) :
    upperTruncLaw μ J w l x = oneParamLaw μ (J ∩ Set.Ici x) w l :=
  withDensity_indicator_eq_oneParamLaw μ J (Set.Ici x) w l hx

/-- `lowerTruncLaw` assigns mass $0$ to $J^c$. -/
theorem lowerTruncLaw_compl_eq_zero {μ : Measure α} {J : Set α} (hJ : MeasurableSet J)
    (w : ℝ → α → ℝ) (l : ℝ) (x : α) : lowerTruncLaw μ J w l x Jᶜ = 0 := by
  rw [lowerTruncLaw_def, withDensity_apply _ hJ.compl, Measure.restrict_restrict hJ.compl,
    compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

/-- `upperTruncLaw` assigns mass $0$ to $J^c$. -/
theorem upperTruncLaw_compl_eq_zero {μ : Measure α} {J : Set α} (hJ : MeasurableSet J)
    (w : ℝ → α → ℝ) (l : ℝ) (x : α) : upperTruncLaw μ J w l x Jᶜ = 0 := by
  rw [upperTruncLaw_def, withDensity_apply _ hJ.compl, Measure.restrict_restrict hJ.compl,
    compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

end TruncationDefs

section TruncationLower

variable {α : Type*} [TopologicalSpace α] [Preorder α] [ClosedIicTopology α]
  [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} {J : Set α} {w : ℝ → α → ℝ}
  {l : ℝ} {x : α}

/-- `lowerTruncLaw` is a probability measure when $w_\lambda \ge 0$ is integrable on
$J \cap (-\infty, x]$ and $\Phi^-(\lambda, x) > 0$. -/
theorem isProbabilityMeasure_lowerTruncLaw (hJ : MeasurableSet J)
    (hint : IntegrableOn (w l) (J ∩ Set.Iic x) μ) (hΦ : 0 < lowerTruncIntegral μ J w l x)
    (hw : ∀ t ∈ J ∩ Set.Iic x, 0 ≤ w l t) : IsProbabilityMeasure (lowerTruncLaw μ J w l x) := by
  rw [lowerTruncLaw_eq_oneParamLaw measurableSet_Iic]
  exact isProbabilityMeasure_oneParamLaw (hJ.inter measurableSet_Iic) hint hΦ hw

/-- Expectation under `lowerTruncLaw` written as a truncated set integral over
$J \cap (-\infty, x]$. -/
theorem integral_lowerTruncLaw (hJ : MeasurableSet J)
    (hwm : AEStronglyMeasurable (w l) (μ.restrict (J ∩ Set.Iic x)))
    (hw : ∀ t ∈ J ∩ Set.Iic x, 0 ≤ w l t) (hΦ : 0 ≤ lowerTruncIntegral μ J w l x) (h : α → ℝ) :
    ∫ t, h t ∂(lowerTruncLaw μ J w l x) =
      (lowerTruncIntegral μ J w l x)⁻¹ * ∫ t in J ∩ Set.Iic x, h t * w l t ∂μ := by
  rw [lowerTruncLaw_eq_oneParamLaw measurableSet_Iic]
  exact integral_oneParamLaw (hJ.inter measurableSet_Iic) hwm hw hΦ h

end TruncationLower

section TruncationUpper

variable {α : Type*} [TopologicalSpace α] [Preorder α] [ClosedIciTopology α]
  [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} {J : Set α} {w : ℝ → α → ℝ}
  {l : ℝ} {x : α}

/-- `upperTruncLaw` is a probability measure when $w_\lambda \ge 0$ is integrable on
$J \cap [x, \infty)$ and $\Phi^+(\lambda, x) > 0$. -/
theorem isProbabilityMeasure_upperTruncLaw (hJ : MeasurableSet J)
    (hint : IntegrableOn (w l) (J ∩ Set.Ici x) μ) (hΦ : 0 < upperTruncIntegral μ J w l x)
    (hw : ∀ t ∈ J ∩ Set.Ici x, 0 ≤ w l t) : IsProbabilityMeasure (upperTruncLaw μ J w l x) := by
  rw [upperTruncLaw_eq_oneParamLaw measurableSet_Ici]
  exact isProbabilityMeasure_oneParamLaw (hJ.inter measurableSet_Ici) hint hΦ hw

/-- Expectation under `upperTruncLaw` written as a truncated set integral over
$J \cap [x, \infty)$. -/
theorem integral_upperTruncLaw (hJ : MeasurableSet J)
    (hwm : AEStronglyMeasurable (w l) (μ.restrict (J ∩ Set.Ici x)))
    (hw : ∀ t ∈ J ∩ Set.Ici x, 0 ≤ w l t) (hΦ : 0 ≤ upperTruncIntegral μ J w l x) (h : α → ℝ) :
    ∫ t, h t ∂(upperTruncLaw μ J w l x) =
      (upperTruncIntegral μ J w l x)⁻¹ * ∫ t in J ∩ Set.Ici x, h t * w l t ∂μ := by
  rw [upperTruncLaw_eq_oneParamLaw measurableSet_Ici]
  exact integral_oneParamLaw (hJ.inter measurableSet_Ici) hwm hw hΦ h

end TruncationUpper

/-- Likelihood-ratio ordering of lower truncated densities: for $x_1 \le x_2$,
$P_{x_1}^- \le_{\mathrm{lr}} P_{x_2}^-$. -/
theorem densityLikelihoodRatioLe_lowerTruncLaw {α : Type*} [LinearOrder α] [MeasurableSpace α]
    (μ : Measure α) {J : Set α} {w : ℝ → α → ℝ} {l : ℝ} {x₁ x₂ : α}
    (hw : ∀ t ∈ J, 0 ≤ w l t) (hΦ₁ : 0 < lowerTruncIntegral μ J w l x₁)
    (hΦ₂ : 0 < lowerTruncIntegral μ J w l x₂) (hx : x₁ ≤ x₂) :
    DensityLikelihoodRatioLe J
      (fun t ↦ (Set.Iic x₁).indicator (w l) t / lowerTruncIntegral μ J w l x₁)
      (fun t ↦ (Set.Iic x₂).indicator (w l) t / lowerTruncIntegral μ J w l x₂) := by
  rw [densityLikelihoodRatioLe_iff_mul_le]
  · intro s hs t ht hst
    by_cases ht₁ : t ≤ x₁
    · have hs₁ : s ≤ x₁ := hst.trans ht₁
      simp only [Set.indicator_of_mem, Set.mem_Iic, hs₁, hs₁.trans hx, ht₁, ht₁.trans hx]
      exact le_of_eq (by ring)
    · rw [Set.indicator_of_notMem (s := Set.Iic x₁) ht₁, zero_div, mul_zero]
      exact mul_nonneg (div_nonneg (Set.indicator_apply_nonneg fun _ ↦ hw t ht) hΦ₂.le)
        (div_nonneg (Set.indicator_apply_nonneg fun _ ↦ hw s hs) hΦ₁.le)
  · exact fun t ht ↦ ⟨div_nonneg (Set.indicator_apply_nonneg fun _ ↦ hw t ht) hΦ₁.le,
      div_nonneg (Set.indicator_apply_nonneg fun _ ↦ hw t ht) hΦ₂.le⟩

/-- Likelihood-ratio ordering of upper truncated densities: for $x_1 \le x_2$,
$P_{x_1}^+ \le_{\mathrm{lr}} P_{x_2}^+$. -/
theorem densityLikelihoodRatioLe_upperTruncLaw {α : Type*} [LinearOrder α] [MeasurableSpace α]
    (μ : Measure α) {J : Set α} {w : ℝ → α → ℝ} {l : ℝ} {x₁ x₂ : α}
    (hw : ∀ t ∈ J, 0 ≤ w l t) (hΦ₁ : 0 < upperTruncIntegral μ J w l x₁)
    (hΦ₂ : 0 < upperTruncIntegral μ J w l x₂) (hx : x₁ ≤ x₂) :
    DensityLikelihoodRatioLe J
      (fun t ↦ (Set.Ici x₁).indicator (w l) t / upperTruncIntegral μ J w l x₁)
      (fun t ↦ (Set.Ici x₂).indicator (w l) t / upperTruncIntegral μ J w l x₂) := by
  rw [densityLikelihoodRatioLe_iff_mul_le]
  · intro s hs t ht hst
    by_cases hs₂ : x₂ ≤ s
    · have ht₂ : x₂ ≤ t := hs₂.trans hst
      simp only [Set.indicator_of_mem, Set.mem_Ici, hx.trans hs₂, hs₂, hx.trans ht₂, ht₂]
      exact le_of_eq (by ring)
    · rw [Set.indicator_of_notMem (s := Set.Ici x₂) hs₂, zero_div, zero_mul]
      exact mul_nonneg (div_nonneg (Set.indicator_apply_nonneg fun _ ↦ hw t ht) hΦ₂.le)
        (div_nonneg (Set.indicator_apply_nonneg fun _ ↦ hw s hs) hΦ₁.le)
  · exact fun t ht ↦ ⟨div_nonneg (Set.indicator_apply_nonneg fun _ ↦ hw t ht) hΦ₁.le,
      div_nonneg (Set.indicator_apply_nonneg fun _ ↦ hw t ht) hΦ₂.le⟩

/-- Usual stochastic ordering of lower truncated laws: for $x_1 \le x_2$,
$P_{x_1}^- \le_{\mathrm{st}} P_{x_2}^-$ on $J$. -/
theorem stochasticLe_lowerTruncLaw {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [ClosedIciTopology α] [ClosedIicTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) {w : ℝ → α → ℝ} {l : ℝ} {x₁ x₂ : α}
    (hw : ∀ t ∈ J, 0 ≤ w l t) (hint₁ : IntegrableOn (w l) (J ∩ Set.Iic x₁) μ)
    (hint₂ : IntegrableOn (w l) (J ∩ Set.Iic x₂) μ)
    (hΦ₁ : 0 < lowerTruncIntegral μ J w l x₁) (hΦ₂ : 0 < lowerTruncIntegral μ J w l x₂)
    (hx : x₁ ≤ x₂) : StochasticLe J (lowerTruncLaw μ J w l x₁) (lowerTruncLaw μ J w l x₂) := by
  have hP₁ := isProbabilityMeasure_lowerTruncLaw hJ hint₁ hΦ₁ fun t ht ↦ hw t ht.1
  have hP₂ := isProbabilityMeasure_lowerTruncLaw hJ hint₂ hΦ₂ fun t ht ↦ hw t ht.1
  rw [lowerTruncLaw_def] at hP₁ hP₂ ⊢
  exact stochasticLe_of_densityLikelihoodRatioLe hJ
    (fun t ht ↦ div_nonneg (Set.indicator_apply_nonneg fun _ ↦ hw t ht) hΦ₁.le)
    (fun t ht ↦ div_nonneg (Set.indicator_apply_nonneg fun _ ↦ hw t ht) hΦ₂.le)
    ((integrableOn_indicator_of_inter measurableSet_Iic hint₁).div_const _)
    ((integrableOn_indicator_of_inter measurableSet_Iic hint₂).div_const _)
    (densityLikelihoodRatioLe_lowerTruncLaw μ hw hΦ₁ hΦ₂ hx)

/-- Usual stochastic ordering of upper truncated laws: for $x_1 \le x_2$,
$P_{x_1}^+ \le_{\mathrm{st}} P_{x_2}^+$ on $J$. -/
theorem stochasticLe_upperTruncLaw {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [ClosedIciTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) {w : ℝ → α → ℝ} {l : ℝ} {x₁ x₂ : α}
    (hw : ∀ t ∈ J, 0 ≤ w l t) (hint₁ : IntegrableOn (w l) (J ∩ Set.Ici x₁) μ)
    (hint₂ : IntegrableOn (w l) (J ∩ Set.Ici x₂) μ)
    (hΦ₁ : 0 < upperTruncIntegral μ J w l x₁) (hΦ₂ : 0 < upperTruncIntegral μ J w l x₂)
    (hx : x₁ ≤ x₂) : StochasticLe J (upperTruncLaw μ J w l x₁) (upperTruncLaw μ J w l x₂) := by
  have hP₁ := isProbabilityMeasure_upperTruncLaw hJ hint₁ hΦ₁ fun t ht ↦ hw t ht.1
  have hP₂ := isProbabilityMeasure_upperTruncLaw hJ hint₂ hΦ₂ fun t ht ↦ hw t ht.1
  rw [upperTruncLaw_def] at hP₁ hP₂ ⊢
  exact stochasticLe_of_densityLikelihoodRatioLe hJ
    (fun t ht ↦ div_nonneg (Set.indicator_apply_nonneg fun _ ↦ hw t ht) hΦ₁.le)
    (fun t ht ↦ div_nonneg (Set.indicator_apply_nonneg fun _ ↦ hw t ht) hΦ₂.le)
    ((integrableOn_indicator_of_inter measurableSet_Ici hint₁).div_const _)
    ((integrableOn_indicator_of_inter measurableSet_Ici hint₂).div_const _)
    (densityLikelihoodRatioLe_upperTruncLaw μ hw hΦ₁ hΦ₂ hx)

private theorem familyMonotonicitySignOn_mul_nonneg {α : Type*} [Preorder α] {Λ : Set ℝ}
    {J : Set α} {K : ℝ → α → ℝ} {D : ℝ}
    (hK : (∀ l ∈ Λ, MonotoneOn (K l) J) ∨ (∀ l ∈ Λ, AntitoneOn (K l) J))
    (hm_nn : (∀ l ∈ Λ, MonotoneOn (K l) J) → 0 ≤ D)
    (ha_np : (∀ l ∈ Λ, AntitoneOn (K l) J) → D ≤ 0) :
    0 ≤ familyMonotonicitySignOn Λ J K * D := by
  classical
  rw [familyMonotonicitySignOn_def]
  rcases hK with hm | ha
  · by_cases ha' : ∀ l ∈ Λ, AntitoneOn (K l) J
    · rw [ite_eq_right (fun h ↦ h.2 ha'), ite_eq_right (fun h ↦ h.2 hm), zero_mul]
    · rw [ite_eq_left ⟨hm, ha'⟩, one_mul]; exact hm_nn hm
  · by_cases hm' : ∀ l ∈ Λ, MonotoneOn (K l) J
    · rw [ite_eq_right (fun h ↦ h.2 ha), ite_eq_right (fun h ↦ h.2 hm'), zero_mul]
    · rw [ite_eq_right (fun h ↦ hm' h.1), ite_eq_left ⟨ha, hm'⟩]; linarith [ha_np ha]

section TruncationSignRule

variable {α : Type*} [TopologicalSpace α] [LinearOrder α] [OrderTopology α]
  [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
  {μ : Measure α} {J : Set α} {Λ : Set ℝ} {w : ℝ → α → ℝ}

private theorem div_oneParamIntegral_monotone_antitone_of_stochasticLe {S₁ S₂ : Set α}
    (hJ : MeasurableSet J) (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hS₁J : S₁ ⊆ J) (hS₂J : S₂ ⊆ J) (hΛ : IsOpen Λ) (hΛconv : Convex ℝ Λ)
    (hw : HasParamRegularity μ J Λ w)
    (hΦ₁ : ∀ l ∈ Λ, 0 < oneParamIntegral μ S₁ w l) (hΦ₂ : ∀ l ∈ Λ, 0 < oneParamIntegral μ S₂ w l)
    (hst : ∀ l ∈ Λ, StochasticLe J (oneParamLaw μ S₁ w l) (oneParamLaw μ S₂ w l)) :
    ((∀ l ∈ Λ, MonotoneOn (oneParamKernel w l) J) →
      MonotoneOn (fun l ↦ oneParamIntegral μ S₂ w l / oneParamIntegral μ S₁ w l) Λ) ∧
    ((∀ l ∈ Λ, AntitoneOn (oneParamKernel w l) J) →
      AntitoneOn (fun l ↦ oneParamIntegral μ S₂ w l / oneParamIntegral μ S₁ w l) Λ) := by
  have hw₁ := hw.mono_set hS₁J; have hw₂ := hw.mono_set hS₂J
  have hd : ∀ l ∈ Λ, Integrable (oneParamKernel w l) (oneParamLaw μ S₁ w l) ∧
      Integrable (oneParamKernel w l) (oneParamLaw μ S₂ w l) ∧
      HasDerivAt (fun r ↦ oneParamIntegral μ S₂ w r / oneParamIntegral μ S₁ w r)
        ((oneParamIntegral μ S₂ w l / oneParamIntegral μ S₁ w l) *
          (∫ t, oneParamKernel w l t ∂(oneParamLaw μ S₂ w l) -
            ∫ t, oneParamKernel w l t ∂(oneParamLaw μ S₁ w l))) l := fun l hl ↦ by
    obtain ⟨hd₁_int, hd₁⟩ := hw₁.hasDerivAt_weightIntegral hS₁ hΛ hl
    obtain ⟨hd₂_int, hd₂⟩ := hw₂.hasDerivAt_weightIntegral hS₂ hΛ hl
    have hcongr : ∀ {S : Set α}, S ⊆ J → ∀ t ∈ S,
        deriv (fun s ↦ w s t) l = oneParamKernel w l t * w l t := fun hSJ t ht ↦
      deriv_oneParamWeight_eq_oneParamKernel_mul (hw.pos l hl t (hSJ ht))
        (((hw.hasDerivDomination.contDiffOn t (hSJ ht)).differentiableOn one_ne_zero l
          hl).differentiableAt (hΛ.mem_nhds hl))
    refine ⟨(integrable_oneParamLaw_iff hS₁ (hΦ₁ l hl) (fun t ht ↦ (hw₁.pos l hl t ht).le)
        (hw₁.integrableOn l hl).aestronglyMeasurable).mpr (hd₁_int.congr_fun (hcongr hS₁J) hS₁),
      (integrable_oneParamLaw_iff hS₂ (hΦ₂ l hl) (fun t ht ↦ (hw₂.pos l hl t ht).le)
        (hw₂.integrableOn l hl).aestronglyMeasurable).mpr (hd₂_int.congr_fun (hcongr hS₂J) hS₂), ?_⟩
    convert hd₂.fun_div hd₁ (hΦ₁ l hl).ne' using 1
    rw [integral_oneParamLaw hS₂ (hw₂.integrableOn l hl).aestronglyMeasurable
      (fun t ht ↦ (hw₂.pos l hl t ht).le) (hΦ₂ l hl).le,
      integral_oneParamLaw hS₁ (hw₁.integrableOn l hl).aestronglyMeasurable
        (fun t ht ↦ (hw₁.pos l hl t ht).le) (hΦ₁ l hl).le,
      ← setIntegral_congr_fun hS₁ (hcongr hS₁J), ← setIntegral_congr_fun hS₂ (hcongr hS₂J)]
    field_simp [(hΦ₁ l hl).ne', (hΦ₂ l hl).ne']
  have hc₁ : ∀ l, oneParamLaw μ S₁ w l Jᶜ = 0 := fun l ↦
    measure_mono_null (compl_subset_compl.mpr hS₁J) (oneParamLaw_compl_eq_zero hS₁ w l)
  have hc₂ : ∀ l, oneParamLaw μ S₂ w l Jᶜ = 0 := fun l ↦
    measure_mono_null (compl_subset_compl.mpr hS₂J) (oneParamLaw_compl_eq_zero hS₂ w l)
  refine ⟨fun hK ↦ monotoneOn_of_deriv_nonneg hΛconv
      (fun l hl ↦ (hd l hl).2.2.continuousAt.continuousWithinAt)
      (fun l hl ↦ (hd l (interior_subset hl)).2.2.differentiableAt.differentiableWithinAt)
      fun l hl_int ↦ ?_,
    fun hK ↦ antitoneOn_of_deriv_nonpos hΛconv
      (fun l hl ↦ (hd l hl).2.2.continuousAt.continuousWithinAt)
      (fun l hl ↦ (hd l (interior_subset hl)).2.2.differentiableAt.differentiableWithinAt)
      fun l hl_int ↦ ?_⟩
  · have hl : l ∈ Λ := interior_subset hl_int
    obtain ⟨hint₁, hint₂, hd_l⟩ := hd l hl
    have := isProbabilityMeasure_oneParamLaw hS₁ (hw₁.integrableOn l hl) (hΦ₁ l hl)
      fun t ht ↦ (hw₁.pos l hl t ht).le
    have := isProbabilityMeasure_oneParamLaw hS₂ (hw₂.integrableOn l hl) (hΦ₂ l hl)
      fun t ht ↦ (hw₂.pos l hl t ht).le
    rw [hd_l.deriv]
    exact mul_nonneg (div_pos (hΦ₂ l hl) (hΦ₁ l hl)).le (sub_nonneg.mpr
      (integral_le_of_stochasticLe_of_monotoneOn hJ (hc₁ l) (hc₂ l) (hst l hl) (hK l hl)
        hint₁ hint₂))
  · have hl : l ∈ Λ := interior_subset hl_int
    obtain ⟨hint₁, hint₂, hd_l⟩ := hd l hl
    have := isProbabilityMeasure_oneParamLaw hS₁ (hw₁.integrableOn l hl) (hΦ₁ l hl)
      fun t ht ↦ (hw₁.pos l hl t ht).le
    have := isProbabilityMeasure_oneParamLaw hS₂ (hw₂.integrableOn l hl) (hΦ₂ l hl)
      fun t ht ↦ (hw₂.pos l hl t ht).le
    rw [hd_l.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (div_pos (hΦ₂ l hl) (hΦ₁ l hl)).le (sub_nonpos.mpr
      (integral_ge_of_stochasticLe_of_antitoneOn hJ (hc₁ l) (hc₂ l) (hst l hl) (hK l hl)
        hint₁ hint₂))

private theorem lowerTrunc_div_pair (hJ : MeasurableSet J) (hΛ : IsOpen Λ) (hΛconv : Convex ℝ Λ)
    (hw : HasParamRegularity μ J Λ w) {x₁ x₂ : α} (hx : x₁ ≤ x₂)
    (hΦ₁ : ∀ l ∈ Λ, 0 < lowerTruncIntegral μ J w l x₁) :
    ((∀ l ∈ Λ, MonotoneOn (oneParamKernel w l) J) →
      MonotoneOn (fun l ↦ lowerTruncIntegral μ J w l x₂ / lowerTruncIntegral μ J w l x₁) Λ) ∧
    ((∀ l ∈ Λ, AntitoneOn (oneParamKernel w l) J) →
      AntitoneOn (fun l ↦ lowerTruncIntegral μ J w l x₂ / lowerTruncIntegral μ J w l x₁) Λ) := by
  have hΦ₂ : ∀ l ∈ Λ, 0 < lowerTruncIntegral μ J w l x₂ := fun l hl ↦
    (hΦ₁ l hl).trans_le (setIntegral_mono_set ((hw.integrableOn l hl).mono_set inter_subset_left)
      ((ae_restrict_mem (hJ.inter measurableSet_Iic)).mono fun t ht ↦ (hw.pos l hl t ht.1).le)
      (ae_of_all _ fun _ ht ↦ ⟨ht.1, ht.2.trans hx⟩))
  refine div_oneParamIntegral_monotone_antitone_of_stochasticLe hJ
    (hJ.inter measurableSet_Iic) (hJ.inter measurableSet_Iic) inter_subset_left inter_subset_left
    hΛ hΛconv hw hΦ₁ hΦ₂ fun l hl ↦ ?_
  rw [← lowerTruncLaw_eq_oneParamLaw measurableSet_Iic,
    ← lowerTruncLaw_eq_oneParamLaw measurableSet_Iic]
  exact stochasticLe_lowerTruncLaw hJ (fun t ht ↦ (hw.pos l hl t ht).le)
    ((hw.integrableOn l hl).mono_set inter_subset_left)
    ((hw.integrableOn l hl).mono_set inter_subset_left) (hΦ₁ l hl) (hΦ₂ l hl) hx

private theorem upperTrunc_div_pair (hJ : MeasurableSet J) (hΛ : IsOpen Λ) (hΛconv : Convex ℝ Λ)
    (hw : HasParamRegularity μ J Λ w) {x₁ x₂ : α} (hx : x₁ ≤ x₂)
    (hΦ₂ : ∀ l ∈ Λ, 0 < upperTruncIntegral μ J w l x₂) :
    (∀ l ∈ Λ, 0 < upperTruncIntegral μ J w l x₁) ∧
    ((∀ l ∈ Λ, MonotoneOn (oneParamKernel w l) J) →
      MonotoneOn (fun l ↦ upperTruncIntegral μ J w l x₂ / upperTruncIntegral μ J w l x₁) Λ) ∧
    ((∀ l ∈ Λ, AntitoneOn (oneParamKernel w l) J) →
      AntitoneOn (fun l ↦ upperTruncIntegral μ J w l x₂ / upperTruncIntegral μ J w l x₁) Λ) := by
  have hΦ₁ : ∀ l ∈ Λ, 0 < upperTruncIntegral μ J w l x₁ := fun l hl ↦
    (hΦ₂ l hl).trans_le (setIntegral_mono_set ((hw.integrableOn l hl).mono_set inter_subset_left)
      ((ae_restrict_mem (hJ.inter measurableSet_Ici)).mono fun t ht ↦ (hw.pos l hl t ht.1).le)
      (ae_of_all _ fun _ ht ↦ ⟨ht.1, hx.trans ht.2⟩))
  refine ⟨hΦ₁, div_oneParamIntegral_monotone_antitone_of_stochasticLe hJ
    (hJ.inter measurableSet_Ici) (hJ.inter measurableSet_Ici) inter_subset_left inter_subset_left
    hΛ hΛconv hw hΦ₁ hΦ₂ fun l hl ↦ ?_⟩
  rw [← upperTruncLaw_eq_oneParamLaw measurableSet_Ici,
    ← upperTruncLaw_eq_oneParamLaw measurableSet_Ici]
  exact stochasticLe_upperTruncLaw hJ (fun t ht ↦ (hw.pos l hl t ht).le)
    ((hw.integrableOn l hl).mono_set inter_subset_left)
    ((hw.integrableOn l hl).mono_set inter_subset_left) (hΦ₁ l hl) (hΦ₂ l hl) hx

/-- Truncation sign rule for lower truncations (nondecreasing kernel): for $x_1 \le x_2$,
$\lambda \mapsto \Phi^-(\lambda, x_2) / \Phi^-(\lambda, x_1)$ is nondecreasing on $\Lambda$. -/
theorem monotoneOn_div_lowerTruncIntegral (hJ : MeasurableSet J) (hΛ : IsOpen Λ)
    (hΛconv : Convex ℝ Λ) (hw : HasParamRegularity μ J Λ w) {x₁ x₂ : α} (hx : x₁ ≤ x₂)
    (hΦ₁ : ∀ l ∈ Λ, 0 < lowerTruncIntegral μ J w l x₁)
    (hK : ∀ l ∈ Λ, MonotoneOn (oneParamKernel w l) J) :
    MonotoneOn (fun l ↦ lowerTruncIntegral μ J w l x₂ / lowerTruncIntegral μ J w l x₁) Λ :=
  (lowerTrunc_div_pair hJ hΛ hΛconv hw hx hΦ₁).1 hK

/-- Truncation sign rule for lower truncations (nonincreasing kernel): for $x_1 \le x_2$,
$\lambda \mapsto \Phi^-(\lambda, x_2) / \Phi^-(\lambda, x_1)$ is nonincreasing on $\Lambda$. -/
theorem antitoneOn_div_lowerTruncIntegral (hJ : MeasurableSet J) (hΛ : IsOpen Λ)
    (hΛconv : Convex ℝ Λ) (hw : HasParamRegularity μ J Λ w) {x₁ x₂ : α} (hx : x₁ ≤ x₂)
    (hΦ₁ : ∀ l ∈ Λ, 0 < lowerTruncIntegral μ J w l x₁)
    (hK : ∀ l ∈ Λ, AntitoneOn (oneParamKernel w l) J) :
    AntitoneOn (fun l ↦ lowerTruncIntegral μ J w l x₂ / lowerTruncIntegral μ J w l x₁) Λ :=
  (lowerTrunc_div_pair hJ hΛ hΛconv hw hx hΦ₁).2 hK

/-- Truncation sign rule for upper truncations (nondecreasing kernel): for $x_1 \le x_2$,
$\lambda \mapsto \Phi^+(\lambda, x_2) / \Phi^+(\lambda, x_1)$ is nondecreasing on $\Lambda$. -/
theorem monotoneOn_div_upperTruncIntegral (hJ : MeasurableSet J) (hΛ : IsOpen Λ)
    (hΛconv : Convex ℝ Λ) (hw : HasParamRegularity μ J Λ w) {x₁ x₂ : α} (hx : x₁ ≤ x₂)
    (hΦ₂ : ∀ l ∈ Λ, 0 < upperTruncIntegral μ J w l x₂)
    (hK : ∀ l ∈ Λ, MonotoneOn (oneParamKernel w l) J) :
    MonotoneOn (fun l ↦ upperTruncIntegral μ J w l x₂ / upperTruncIntegral μ J w l x₁) Λ :=
  (upperTrunc_div_pair hJ hΛ hΛconv hw hx hΦ₂).2.1 hK

/-- Truncation sign rule for upper truncations (nonincreasing kernel): for $x_1 \le x_2$,
$\lambda \mapsto \Phi^+(\lambda, x_2) / \Phi^+(\lambda, x_1)$ is nonincreasing on $\Lambda$. -/
theorem antitoneOn_div_upperTruncIntegral (hJ : MeasurableSet J) (hΛ : IsOpen Λ)
    (hΛconv : Convex ℝ Λ) (hw : HasParamRegularity μ J Λ w) {x₁ x₂ : α} (hx : x₁ ≤ x₂)
    (hΦ₂ : ∀ l ∈ Λ, 0 < upperTruncIntegral μ J w l x₂)
    (hK : ∀ l ∈ Λ, AntitoneOn (oneParamKernel w l) J) :
    AntitoneOn (fun l ↦ upperTruncIntegral μ J w l x₂ / upperTruncIntegral μ J w l x₁) Λ :=
  (upperTrunc_div_pair hJ hΛ hΛconv hw hx hΦ₂).2.2 hK

/-- Signed $2 \times 2$ determinant inequality for lower truncations $\Phi^-$. -/
theorem lowerTruncIntegral_determinant_sign (hJ : MeasurableSet J) (hΛ : IsOpen Λ)
    (hΛconv : Convex ℝ Λ) (hw : HasParamRegularity μ J Λ w) {x₁ x₂ : α} (hx : x₁ ≤ x₂)
    (hΦ₁ : ∀ l ∈ Λ, 0 < lowerTruncIntegral μ J w l x₁)
    (hK : (∀ l ∈ Λ, MonotoneOn (oneParamKernel w l) J) ∨
      (∀ l ∈ Λ, AntitoneOn (oneParamKernel w l) J))
    {ξ₁ ξ₂ : ℝ} (hξ₁ : ξ₁ ∈ Λ) (hξ₂ : ξ₂ ∈ Λ) (hξ : ξ₁ ≤ ξ₂) :
    0 ≤ familyMonotonicitySignOn Λ J (oneParamKernel w) *
      (lowerTruncIntegral μ J w ξ₂ x₂ * lowerTruncIntegral μ J w ξ₁ x₁ -
        lowerTruncIntegral μ J w ξ₁ x₂ * lowerTruncIntegral μ J w ξ₂ x₁) :=
  familyMonotonicitySignOn_mul_nonneg hK
    (fun hm ↦ mul_sub_mul_nonneg_of_monotoneOn_div hΦ₁
      (monotoneOn_div_lowerTruncIntegral hJ hΛ hΛconv hw hx hΦ₁ hm) hξ₁ hξ₂ hξ)
    (fun ha ↦ mul_sub_mul_nonpos_of_antitoneOn_div hΦ₁
      (antitoneOn_div_lowerTruncIntegral hJ hΛ hΛconv hw hx hΦ₁ ha) hξ₁ hξ₂ hξ)

/-- Log-supermodularity of $\Phi^-$ when $K_\lambda$ is nondecreasing on $J$. -/
theorem lowerTruncIntegral_logSupermodular (hJ : MeasurableSet J) (hΛ : IsOpen Λ)
    (hΛconv : Convex ℝ Λ) (hw : HasParamRegularity μ J Λ w) {x₁ x₂ : α} (hx : x₁ ≤ x₂)
    (hΦ₁ : ∀ l ∈ Λ, 0 < lowerTruncIntegral μ J w l x₁)
    (hK : ∀ l ∈ Λ, MonotoneOn (oneParamKernel w l) J)
    {ξ₁ ξ₂ : ℝ} (hξ₁ : ξ₁ ∈ Λ) (hξ₂ : ξ₂ ∈ Λ) (hξ : ξ₁ ≤ ξ₂) :
    0 ≤ lowerTruncIntegral μ J w ξ₂ x₂ * lowerTruncIntegral μ J w ξ₁ x₁ -
      lowerTruncIntegral μ J w ξ₁ x₂ * lowerTruncIntegral μ J w ξ₂ x₁ :=
  mul_sub_mul_nonneg_of_monotoneOn_div hΦ₁
    (monotoneOn_div_lowerTruncIntegral hJ hΛ hΛconv hw hx hΦ₁ hK) hξ₁ hξ₂ hξ

/-- Log-submodularity of $\Phi^-$ when $K_\lambda$ is nonincreasing on $J$. -/
theorem lowerTruncIntegral_logSubmodular (hJ : MeasurableSet J) (hΛ : IsOpen Λ)
    (hΛconv : Convex ℝ Λ) (hw : HasParamRegularity μ J Λ w) {x₁ x₂ : α} (hx : x₁ ≤ x₂)
    (hΦ₁ : ∀ l ∈ Λ, 0 < lowerTruncIntegral μ J w l x₁)
    (hK : ∀ l ∈ Λ, AntitoneOn (oneParamKernel w l) J)
    {ξ₁ ξ₂ : ℝ} (hξ₁ : ξ₁ ∈ Λ) (hξ₂ : ξ₂ ∈ Λ) (hξ : ξ₁ ≤ ξ₂) :
    lowerTruncIntegral μ J w ξ₂ x₂ * lowerTruncIntegral μ J w ξ₁ x₁ -
      lowerTruncIntegral μ J w ξ₁ x₂ * lowerTruncIntegral μ J w ξ₂ x₁ ≤ 0 :=
  mul_sub_mul_nonpos_of_antitoneOn_div hΦ₁
    (antitoneOn_div_lowerTruncIntegral hJ hΛ hΛconv hw hx hΦ₁ hK) hξ₁ hξ₂ hξ

/-- Signed $2 \times 2$ determinant inequality for upper truncations $\Phi^+$. -/
theorem upperTruncIntegral_determinant_sign (hJ : MeasurableSet J) (hΛ : IsOpen Λ)
    (hΛconv : Convex ℝ Λ) (hw : HasParamRegularity μ J Λ w) {x₁ x₂ : α} (hx : x₁ ≤ x₂)
    (hΦ₂ : ∀ l ∈ Λ, 0 < upperTruncIntegral μ J w l x₂)
    (hK : (∀ l ∈ Λ, MonotoneOn (oneParamKernel w l) J) ∨
      (∀ l ∈ Λ, AntitoneOn (oneParamKernel w l) J))
    {ξ₁ ξ₂ : ℝ} (hξ₁ : ξ₁ ∈ Λ) (hξ₂ : ξ₂ ∈ Λ) (hξ : ξ₁ ≤ ξ₂) :
    0 ≤ familyMonotonicitySignOn Λ J (oneParamKernel w) *
      (upperTruncIntegral μ J w ξ₂ x₂ * upperTruncIntegral μ J w ξ₁ x₁ -
        upperTruncIntegral μ J w ξ₁ x₂ * upperTruncIntegral μ J w ξ₂ x₁) := by
  obtain ⟨hΦ₁, hm_fn, ha_fn⟩ := upperTrunc_div_pair hJ hΛ hΛconv hw hx hΦ₂
  exact familyMonotonicitySignOn_mul_nonneg hK
    (fun hm ↦ mul_sub_mul_nonneg_of_monotoneOn_div hΦ₁ (hm_fn hm) hξ₁ hξ₂ hξ)
    (fun ha ↦ mul_sub_mul_nonpos_of_antitoneOn_div hΦ₁ (ha_fn ha) hξ₁ hξ₂ hξ)

/-- Log-supermodularity of $\Phi^+$ when $K_\lambda$ is nondecreasing on $J$. -/
theorem upperTruncIntegral_logSupermodular (hJ : MeasurableSet J) (hΛ : IsOpen Λ)
    (hΛconv : Convex ℝ Λ) (hw : HasParamRegularity μ J Λ w) {x₁ x₂ : α} (hx : x₁ ≤ x₂)
    (hΦ₂ : ∀ l ∈ Λ, 0 < upperTruncIntegral μ J w l x₂)
    (hK : ∀ l ∈ Λ, MonotoneOn (oneParamKernel w l) J)
    {ξ₁ ξ₂ : ℝ} (hξ₁ : ξ₁ ∈ Λ) (hξ₂ : ξ₂ ∈ Λ) (hξ : ξ₁ ≤ ξ₂) :
    0 ≤ upperTruncIntegral μ J w ξ₂ x₂ * upperTruncIntegral μ J w ξ₁ x₁ -
      upperTruncIntegral μ J w ξ₁ x₂ * upperTruncIntegral μ J w ξ₂ x₁ :=
  let ⟨hΦ₁, hm_fn, _⟩ := upperTrunc_div_pair hJ hΛ hΛconv hw hx hΦ₂
  mul_sub_mul_nonneg_of_monotoneOn_div hΦ₁ (hm_fn hK) hξ₁ hξ₂ hξ

/-- Log-submodularity of $\Phi^+$ when $K_\lambda$ is nonincreasing on $J$. -/
theorem upperTruncIntegral_logSubmodular (hJ : MeasurableSet J) (hΛ : IsOpen Λ)
    (hΛconv : Convex ℝ Λ) (hw : HasParamRegularity μ J Λ w) {x₁ x₂ : α} (hx : x₁ ≤ x₂)
    (hΦ₂ : ∀ l ∈ Λ, 0 < upperTruncIntegral μ J w l x₂)
    (hK : ∀ l ∈ Λ, AntitoneOn (oneParamKernel w l) J)
    {ξ₁ ξ₂ : ℝ} (hξ₁ : ξ₁ ∈ Λ) (hξ₂ : ξ₂ ∈ Λ) (hξ : ξ₁ ≤ ξ₂) :
    upperTruncIntegral μ J w ξ₂ x₂ * upperTruncIntegral μ J w ξ₁ x₁ -
      upperTruncIntegral μ J w ξ₁ x₂ * upperTruncIntegral μ J w ξ₂ x₁ ≤ 0 :=
  let ⟨hΦ₁, _, ha_fn⟩ := upperTrunc_div_pair hJ hΛ hΛconv hw hx hΦ₂
  mul_sub_mul_nonpos_of_antitoneOn_div hΦ₁ (ha_fn hK) hξ₁ hξ₂ hξ

end TruncationSignRule

/-! ### 4. Lower Incomplete Gamma Function Application -/

/-- Bridge identifying the lower truncation of the Euler gamma weight at $x \ge 0$ with
`TauCeti.lowerIncompleteGamma`. -/
theorem lowerTruncIntegral_gammaWeight_eq_lowerIncompleteGamma (l : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    lowerTruncIntegral volume (Set.Ioi 0) (fun r t ↦ t ^ (r - 1) * Real.exp (-t)) l x =
      TauCeti.lowerIncompleteGamma l x := by
  rw [lowerTruncIntegral_def, Set.Ioi_inter_Iic, TauCeti.lowerIncompleteGamma_eq_integral hx,
    intervalIntegral.integral_of_le hx]

private theorem lowerIncompleteGamma_pos_of_pos {l x : ℝ} (hl : 0 < l) (hx : 0 < x) :
    0 < TauCeti.lowerIncompleteGamma l x := by
  have h0 := TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right l le_rfl
  simpa [h0] using TauCeti.strictMonoOn_lowerIncompleteGamma hl (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hx.le) hx

/-- For $0 < x_1 \le x_2$, the lower incomplete gamma quotient
$\lambda \mapsto \gamma(\lambda, x_2) / \gamma(\lambda, x_1)$ is nondecreasing on $(0, \infty)$. -/
theorem monotoneOn_div_lowerIncompleteGamma {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) :
    MonotoneOn (fun l ↦ TauCeti.lowerIncompleteGamma l x₂ / TauCeti.lowerIncompleteGamma l x₁)
      (Set.Ioi 0) := by
  have hx₂ : 0 ≤ x₂ := hx₁.le.trans hx
  have hΦ₁ : ∀ l ∈ Set.Ioi (0 : ℝ),
      0 < lowerTruncIntegral volume (Set.Ioi 0) (fun r t ↦ t ^ (r - 1) * Real.exp (-t)) l x₁ :=
    fun l hl ↦ (lowerTruncIntegral_gammaWeight_eq_lowerIncompleteGamma l hx₁.le).symm ▸
      lowerIncompleteGamma_pos_of_pos hl hx₁
  have hK : ∀ l ∈ Set.Ioi (0 : ℝ),
      MonotoneOn (oneParamKernel (fun r t ↦ t ^ (r - 1) * Real.exp (-t)) l) (Set.Ioi 0) :=
    fun l _ _ ha _ hb hab ↦ by
      rw [oneParamKernel_gammaWeight_eq_log l ha, oneParamKernel_gammaWeight_eq_log l hb]
      exact Real.log_le_log ha hab
  refine (monotoneOn_div_lowerTruncIntegral measurableSet_Ioi isOpen_Ioi (convex_Ioi 0)
    hasParamRegularity_and_domination_gammaWeight.1 hx hΦ₁ hK).congr fun l _ ↦ ?_
  dsimp only
  rw [lowerTruncIntegral_gammaWeight_eq_lowerIncompleteGamma l hx₁.le,
    lowerTruncIntegral_gammaWeight_eq_lowerIncompleteGamma l hx₂]

/-- Log-supermodularity of the lower incomplete gamma function $\gamma(\lambda, x)$ on
$(0, \infty) \times (0, \infty)$: for $0 < \lambda_1 \le \lambda_2$ and $0 < x_1 \le x_2$,
$\gamma(\lambda_2, x_2) \gamma(\lambda_1, x_1) -
\gamma(\lambda_1, x_2) \gamma(\lambda_2, x_1) \ge 0$. -/
theorem lowerIncompleteGamma_logSupermodular {l₁ l₂ x₁ x₂ : ℝ} (hl₁ : 0 < l₁) (hl : l₁ ≤ l₂)
    (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) :
    0 ≤ TauCeti.lowerIncompleteGamma l₂ x₂ * TauCeti.lowerIncompleteGamma l₁ x₁ -
      TauCeti.lowerIncompleteGamma l₁ x₂ * TauCeti.lowerIncompleteGamma l₂ x₁ :=
  mul_sub_mul_nonneg_of_monotoneOn_div (fun _ hr ↦ lowerIncompleteGamma_pos_of_pos hr hx₁)
    (monotoneOn_div_lowerIncompleteGamma hx₁ hx) hl₁ (hl₁.trans_le hl) hl

/-! ### 5. Discrete Sign Rule for Tail Sums and Single-Law Covariance -/

/-- Upper tail sum $T_m = \sum_{n \ge m} u_n$ of a sequence $u : \mathbb{N} \to \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def discreteTailSum (u : ℕ → ℝ) (m : ℕ) : ℝ := ∑' n : ℕ, if m ≤ n then u n else 0

/-- Unfolding identity for `discreteTailSum`. -/
theorem discreteTailSum_def (u : ℕ → ℝ) (m : ℕ) :
    discreteTailSum u m = ∑' n : ℕ, if m ≤ n then u n else 0 := rfl

/-- Shift-reindexed series representation `discreteTailSum u m = ∑' k : ℕ, u (m + k)`. -/
theorem discreteTailSum_eq_tsum_add (u : ℕ → ℝ) (m : ℕ) :
    discreteTailSum u m = ∑' k : ℕ, u (m + k) := by
  rw [discreteTailSum_def]
  have hbij := (add_right_injective m).tsum_eq (f := fun n : ℕ ↦ if m ≤ n then u n else 0)
    fun n hn ↦ by
      rw [Function.mem_support] at hn
      exact ⟨n - m, Nat.add_sub_of_le (by by_contra h; simp [h] at hn)⟩
  rw [← hbij]; exact tsum_congr fun _ ↦ by simp

/-- For counting measure on `ℕ` over `Set.univ`, `upperTruncIntegral` coincides with
`discreteTailSum`. -/
@[simp]
theorem upperTruncIntegral_count_univ (u : ℕ → ℝ) (l : ℝ) (m : ℕ) :
    upperTruncIntegral Measure.count Set.univ (fun _ ↦ u) l m = discreteTailSum u m := by
  rw [upperTruncIntegral_def, Set.univ_inter, ← integral_indicator measurableSet_Ici,
    discreteTailSum_def, show (Set.Ici m).indicator u = fun n : ℕ ↦ if m ≤ n then u n else 0 from
      funext fun n ↦ by by_cases h : m ≤ n <;> simp [h],
    ← Measure.restrict_univ (μ := Measure.count),
    ← weightIntegral_def Measure.count Set.univ (fun _ _ n ↦ if m ≤ n then u n else 0) 0 0,
    weightIntegral_count_univ]

/-- Symmetric bridge rewriting `discreteTailSum` as `upperTruncIntegral` at parameter $0$. -/
theorem discreteTailSum_eq_upperTruncIntegral (u : ℕ → ℝ) (m : ℕ) :
    discreteTailSum u m = upperTruncIntegral Measure.count Set.univ (fun _ ↦ u) 0 m :=
  (upperTruncIntegral_count_univ u 0 m).symm

/-- One-step recurrence $T_m = u_m + T_{m + 1}$ for summable sequences. -/
theorem discreteTailSum_eq_add {u : ℕ → ℝ} (hu_sum : Summable u) (m : ℕ) :
    discreteTailSum u m = u m + discreteTailSum u (m + 1) := by
  rw [discreteTailSum_eq_tsum_add u m, discreteTailSum_eq_tsum_add u (m + 1)]
  rw [Summable.tsum_eq_zero_add (f := fun k ↦ u (m + k))
    (hu_sum.comp_injective (add_right_injective m)), add_zero]
  exact congrArg (u m + ·) (tsum_congr fun _ ↦ congrArg u (by omega))

/-- Strict positivity of `discreteTailSum` for positive summable sequences. -/
theorem discreteTailSum_pos {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n) (hu_sum : Summable u) (m : ℕ) :
    0 < discreteTailSum u m := by
  rw [discreteTailSum_eq_add hu_sum m, discreteTailSum_eq_tsum_add]
  exact add_pos_of_pos_of_nonneg (hu_pos m) (tsum_nonneg fun _ ↦ (hu_pos _).le)

/-- Discrete upper-truncation probability law $P_m^+$ on $\mathbb{N}$ induced by a positive
summable sequence $u$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def discreteTailLaw (u : ℕ → ℝ) (m : ℕ) : Measure ℕ :=
  upperTruncLaw Measure.count Set.univ (fun _ ↦ u) 0 m

/-- Unfolding identity for `discreteTailLaw`. -/
theorem discreteTailLaw_def (u : ℕ → ℝ) (m : ℕ) :
    discreteTailLaw u m = upperTruncLaw Measure.count Set.univ (fun _ ↦ u) 0 m := rfl

private theorem integrableOn_count_of_summable {v : ℕ → ℝ} (hv : Summable v) (S : Set ℕ) :
    IntegrableOn v S Measure.count :=
  (integrable_count_iff.mpr (summable_norm_iff.mpr hv)).integrableOn

/-- `discreteTailLaw u m` is a probability measure when $u > 0$ is summable. -/
theorem isProbabilityMeasure_discreteTailLaw {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n)
    (hu_sum : Summable u) (m : ℕ) : IsProbabilityMeasure (discreteTailLaw u m) :=
  isProbabilityMeasure_upperTruncLaw MeasurableSet.univ (integrableOn_count_of_summable hu_sum _)
    (by rw [upperTruncIntegral_count_univ]; exact discreteTailSum_pos hu_pos hu_sum m)
    fun n _ ↦ (hu_pos n).le

/-- Discrete forward-ratio kernel $\mathcal{K}(n) = u_{n + 1} / u_n$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def discreteForwardKernel (u : ℕ → ℝ) (n : ℕ) : ℝ := u (n + 1) / u n

/-- Unfolding identity for `discreteForwardKernel`. -/
theorem discreteForwardKernel_def (u : ℕ → ℝ) (n : ℕ) :
    discreteForwardKernel u n = u (n + 1) / u n := rfl

/-- Evaluation simp lemma for `discreteForwardKernel`. -/
@[simp, grind =]
theorem discreteForwardKernel_apply (u : ℕ → ℝ) (n : ℕ) :
    discreteForwardKernel u n = u (n + 1) / u n := rfl

/-- `discreteForwardKernel u` is integrable under `discreteTailLaw u m` for positive summable
$u$. -/
theorem integrable_discreteForwardKernel {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n)
    (hu_sum : Summable u) (m : ℕ) : Integrable (discreteForwardKernel u) (discreteTailLaw u m) := by
  rw [discreteTailLaw_def, upperTruncLaw_eq_oneParamLaw measurableSet_Ici]
  have hΦ : 0 < oneParamIntegral Measure.count (Set.univ ∩ Set.Ici m) (fun _ ↦ u) 0 := by
    change 0 < upperTruncIntegral Measure.count Set.univ (fun _ ↦ u) 0 m
    rw [upperTruncIntegral_count_univ]; exact discreteTailSum_pos hu_pos hu_sum m
  rw [integrable_oneParamLaw_iff (MeasurableSet.univ.inter measurableSet_Ici) hΦ
    (fun n _ ↦ (hu_pos n).le) (integrableOn_count_of_summable hu_sum _).aestronglyMeasurable,
    show (fun n : ℕ ↦ discreteForwardKernel u n * u n) = fun n ↦ u (n + 1) from
      funext fun n ↦ div_mul_cancel₀ _ (hu_pos n).ne']
  exact integrableOn_count_of_summable (hu_sum.comp_injective Nat.succ_injective) _

/-- Multiplicative mean identity for the discrete forward-ratio kernel under `discreteTailLaw`:
$\int \mathcal{K}(n)\,\mathrm{d}P_m^+(n) = T_{m + 1} / T_m$. -/
theorem integral_discreteForwardKernel_eq_div {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n)
    (hu_sum : Summable u) (m : ℕ) :
    ∫ n, discreteForwardKernel u n ∂(discreteTailLaw u m) =
      discreteTailSum u (m + 1) / discreteTailSum u m := by
  rw [discreteTailLaw_def, integral_upperTruncLaw MeasurableSet.univ
    (integrableOn_count_of_summable hu_sum _).aestronglyMeasurable (fun n _ ↦ (hu_pos n).le)
    (by rw [upperTruncIntegral_count_univ]; exact (discreteTailSum_pos hu_pos hu_sum m).le),
    upperTruncIntegral_count_univ]
  simp_rw [show ∀ n, discreteForwardKernel u n * u n = u (n + 1) from
    fun n ↦ div_mul_cancel₀ _ (hu_pos n).ne']
  have hshift : ∫ n in Set.univ ∩ Set.Ici m, u (n + 1) ∂Measure.count =
      discreteTailSum u (m + 1) := by
    change upperTruncIntegral Measure.count Set.univ (fun _ n ↦ u (n + 1)) 0 m = _
    rw [upperTruncIntegral_count_univ, discreteTailSum_eq_tsum_add, discreteTailSum_eq_tsum_add]
    exact tsum_congr fun _ ↦ congrArg u (by omega)
  rw [hshift, div_eq_inv_mul]

/-- Random-variable (`HasLaw`) form of the multiplicative mean identity
$\mathbb{E}[\mathcal{K}(X)] = T_{m + 1} / T_m$ for $X \sim P_m^+$. -/
theorem hasLaw_integral_discreteForwardKernel_eq_div {Ω : Type*} [MeasurableSpace Ω]
    {P_amb : Measure Ω} {X : Ω → ℕ} {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n) (hu_sum : Summable u)
    {m : ℕ} (hX : HasLaw X (discreteTailLaw u m) P_amb) :
    ∫ z, discreteForwardKernel u (X z) ∂P_amb =
      discreteTailSum u (m + 1) / discreteTailSum u m := by
  have hint := integrable_discreteForwardKernel hu_pos hu_sum m
  rw [← integral_map hX.aemeasurable (hX.map_eq.symm ▸ hint.aestronglyMeasurable), hX.map_eq]
  exact integral_discreteForwardKernel_eq_div hu_pos hu_sum m

private theorem discreteTailSum_turan_pair {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n)
    (hu_sum : Summable u) (m : ℕ) :
    (MonotoneOn (discreteForwardKernel u) (Set.Ici m) →
      discreteTailSum u (m + 1) ^ 2 ≤ discreteTailSum u m * discreteTailSum u (m + 2)) ∧
    (AntitoneOn (discreteForwardKernel u) (Set.Ici m) →
      discreteTailSum u m * discreteTailSum u (m + 2) ≤ discreteTailSum u (m + 1) ^ 2) := by
  have hTm := discreteTailSum_pos hu_pos hu_sum m
  have hTm1 := discreteTailSum_pos hu_pos hu_sum (m + 1)
  have := isProbabilityMeasure_discreteTailLaw hu_pos hu_sum m
  have := isProbabilityMeasure_discreteTailLaw hu_pos hu_sum (m + 1)
  have hc1 : discreteTailLaw u m (Set.Ici m)ᶜ = 0 := by
    rw [discreteTailLaw_def, upperTruncLaw_eq_oneParamLaw measurableSet_Ici, Set.univ_inter]
    exact oneParamLaw_compl_eq_zero measurableSet_Ici (fun _ ↦ u) 0
  have hc2 : discreteTailLaw u (m + 1) (Set.Ici m)ᶜ = 0 := by
    refine measure_mono_null (compl_subset_compl (t := Set.Ici (m + 1)).mpr
      fun _ hn ↦ Nat.le_of_succ_le hn) ?_
    rw [discreteTailLaw_def, upperTruncLaw_eq_oneParamLaw measurableSet_Ici, Set.univ_inter]
    exact oneParamLaw_compl_eq_zero measurableSet_Ici (fun _ ↦ u) 0
  have hst_univ := stochasticLe_upperTruncLaw (w := fun _ ↦ u) (l := 0) MeasurableSet.univ
    (fun n _ ↦ (hu_pos n).le) (integrableOn_count_of_summable hu_sum _)
    (integrableOn_count_of_summable hu_sum _)
    (by rw [upperTruncIntegral_count_univ]; exact hTm)
    (by rw [upperTruncIntegral_count_univ]; exact hTm1) (Nat.le_succ m)
  have hst : StochasticLe (Set.Ici m) (discreteTailLaw u m) (discreteTailLaw u (m + 1)) :=
    fun k hk ↦ by
      rw [show Set.Ici k ∩ Set.Ici m = Set.Ici k ∩ Set.univ by
        ext n; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_univ, and_true,
          and_iff_left_iff_imp]; exact hk.trans]
      exact hst_univ k (Set.mem_univ k)
  refine ⟨fun hm ↦ ?_, fun ha ↦ ?_⟩
  · have hle := integral_le_of_stochasticLe_of_monotoneOn measurableSet_Ici hc1 hc2 hst hm
      (integrable_discreteForwardKernel hu_pos hu_sum m)
      (integrable_discreteForwardKernel hu_pos hu_sum (m + 1))
    rw [integral_discreteForwardKernel_eq_div hu_pos hu_sum m,
      integral_discreteForwardKernel_eq_div hu_pos hu_sum (m + 1), div_le_div_iff₀ hTm hTm1] at hle
    nlinarith
  · have hge := integral_ge_of_stochasticLe_of_antitoneOn measurableSet_Ici hc1 hc2 hst ha
      (integrable_discreteForwardKernel hu_pos hu_sum m)
      (integrable_discreteForwardKernel hu_pos hu_sum (m + 1))
    rw [integral_discreteForwardKernel_eq_div hu_pos hu_sum m,
      integral_discreteForwardKernel_eq_div hu_pos hu_sum (m + 1), div_le_div_iff₀ hTm1 hTm] at hge
    nlinarith

/-- Local $[m, \infty)$ form of the discrete sign rule for tail sums: if $\mathcal{K}$ is monotone
or antitone on $[m, \infty)$, then
$-\varepsilon_{\mathcal{K}|_{[m, \infty)}} (T_{m + 1}^2 - T_m T_{m + 2}) \ge 0$. -/
theorem discrete_tail_sign_rule_on_Ici {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n) (hu_sum : Summable u)
    (m : ℕ) (hK : MonotoneOn (discreteForwardKernel u) (Set.Ici m) ∨
      AntitoneOn (discreteForwardKernel u) (Set.Ici m)) :
    0 ≤ -monotonicitySignOn (Set.Ici m) (discreteForwardKernel u) *
      (discreteTailSum u (m + 1) ^ 2 - discreteTailSum u m * discreteTailSum u (m + 2)) := by
  rcases hK with hm | ha
  · rcases monotonicitySignOn_eq_one_or_zero_of_monotoneOn hm with h1 | ⟨h0, _⟩
    · rw [h1]; linarith [(discreteTailSum_turan_pair hu_pos hu_sum m).1 hm]
    · simp [h0]
  · rcases monotonicitySignOn_eq_neg_one_or_zero_of_antitoneOn ha with h1 | ⟨h0, _⟩
    · rw [h1]; linarith [(discreteTailSum_turan_pair hu_pos hu_sum m).2 ha]
    · simp [h0]

/-- Discrete sign rule for tail sums: if the discrete forward-ratio kernel
$\mathcal{K}(n) = u_{n + 1} / u_n$ is monotone (with global sign $\varepsilon_{\mathcal{K}}$), then
for all $m \in \mathbb{N}$, $-\varepsilon_{\mathcal{K}} (T_{m + 1}^2 - T_m T_{m + 2}) \ge 0$. -/
theorem discrete_tail_sign_rule {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n) (hu_sum : Summable u)
    (hK : Monotone (discreteForwardKernel u) ∨ Antitone (discreteForwardKernel u)) (m : ℕ) :
    0 ≤ -monotonicitySign (discreteForwardKernel u) *
      (discreteTailSum u (m + 1) ^ 2 - discreteTailSum u m * discreteTailSum u (m + 2)) := by
  rcases hK with hm | ha
  · by_cases ha' : Antitone (discreteForwardKernel u)
    · rw [monotonicitySign_eq_zero_iff.mpr ⟨fun _ ↦ ha', fun _ ↦ hm⟩]; simp
    · rw [monotonicitySign_eq_one_iff.mpr ⟨hm, ha'⟩]
      linarith [(discreteTailSum_turan_pair hu_pos hu_sum m).1 (hm.monotoneOn _)]
  · by_cases hm' : Monotone (discreteForwardKernel u)
    · rw [monotonicitySign_eq_zero_iff.mpr ⟨fun _ ↦ ha, fun _ ↦ hm'⟩]; simp
    · rw [monotonicitySign_eq_neg_one_iff.mpr ⟨ha, hm'⟩]
      linarith [(discreteTailSum_turan_pair hu_pos hu_sum m).2 (ha.antitoneOn _)]

/-- Upper-tail log-concavity ($PF_2$) closure: if $u_k u_{k + 2} \le u_{k + 1}^2$ for all
$k \in \mathbb{N}$, then $T_m T_{m + 2} \le T_{m + 1}^2$ for all $m \in \mathbb{N}$. -/
theorem discreteTailSum_mul_le_sq_of_logConcave {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n)
    (hu_sum : Summable u) (hlc : ∀ k : ℕ, u k * u (k + 2) ≤ u (k + 1) ^ 2) (m : ℕ) :
    discreteTailSum u m * discreteTailSum u (m + 2) ≤ discreteTailSum u (m + 1) ^ 2 :=
  (discreteTailSum_turan_pair hu_pos hu_sum m).2
    ((antitone_nat_of_succ_le fun k ↦ by
      rw [discreteForwardKernel_apply, discreteForwardKernel_apply,
        div_le_div_iff₀ (hu_pos (k + 1)) (hu_pos k)]; linarith [hlc k]).antitoneOn _)

/-- Dual upper-tail log-convexity closure: if $u_{k + 1}^2 \le u_k u_{k + 2}$ for all
$k \in \mathbb{N}$, then $T_{m + 1}^2 \le T_m T_{m + 2}$ for all $m \in \mathbb{N}$. -/
theorem sq_le_discreteTailSum_mul_of_logConvex {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n)
    (hu_sum : Summable u) (hlx : ∀ k : ℕ, u (k + 1) ^ 2 ≤ u k * u (k + 2)) (m : ℕ) :
    discreteTailSum u (m + 1) ^ 2 ≤ discreteTailSum u m * discreteTailSum u (m + 2) :=
  (discreteTailSum_turan_pair hu_pos hu_sum m).1
    ((monotone_nat_of_le_succ fun k ↦ by
      rw [discreteForwardKernel_apply, discreteForwardKernel_apply,
        div_le_div_iff₀ (hu_pos k) (hu_pos (k + 1))]; linarith [hlx k]).monotoneOn _)

/-- Single-law Chebyshev covariance representation of the discrete tail-sum Turánian:
$$T_{m + 1}^2 - T_m T_{m + 2} = -\frac{T_m T_{m + 1}}{P_m^+(X > m)}\,
  \mathrm{Cov}_{P_m^+}\!\bigl(\mathcal{K}, \mathbf{1}_{(m, \infty)}\bigr).$$ -/
theorem discreteTailSum_turan_eq_neg_mul_covariance {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n)
    (hu_sum : Summable u) (m : ℕ) :
    discreteTailSum u (m + 1) ^ 2 - discreteTailSum u m * discreteTailSum u (m + 2) =
      -(discreteTailSum u m * discreteTailSum u (m + 1) /
          (discreteTailLaw u m).real {n : ℕ | m < n}) *
        cov[discreteForwardKernel u, (Set.Ioi m).indicator (fun _ ↦ (1 : ℝ));
          discreteTailLaw u m] := by
  let Pm := discreteTailLaw u m
  let ind : ℕ → ℝ := (Set.Ioi m).indicator (fun _ ↦ (1 : ℝ))
  have hTm := discreteTailSum_pos hu_pos hu_sum m
  have hTm1 := discreteTailSum_pos hu_pos hu_sum (m + 1)
  have : IsProbabilityMeasure Pm := isProbabilityMeasure_discreteTailLaw hu_pos hu_sum m
  have hK_int := integrable_discreteForwardKernel hu_pos hu_sum m
  have hind_int : Integrable ind Pm := (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hKind_int : Integrable (fun n ↦ discreteForwardKernel u n * ind n) Pm := by
    refine Integrable.mono' hK_int.norm
      (hK_int.aestronglyMeasurable.mul hind_int.aestronglyMeasurable) (ae_of_all _ fun n ↦ ?_)
    by_cases hn : m < n
    · simp [ind, Set.mem_Ioi, hn]
    · simp only [ind, Set.indicator_apply, Set.mem_Ioi, hn, ↓reduceIte, mul_zero, norm_zero,
        norm_nonneg]
  have hexp_Pm : ∀ (g v : ℕ → ℝ), Summable v → (∀ n, g n * u n = (Set.Ioi m).indicator v n) →
      ∫ n, g n ∂Pm = discreteTailSum v (m + 1) / discreteTailSum u m := fun g v hv hgv ↦ by
    rw [show Pm = upperTruncLaw Measure.count Set.univ (fun _ ↦ u) 0 m from rfl,
      integral_upperTruncLaw MeasurableSet.univ
        (integrableOn_count_of_summable hu_sum _).aestronglyMeasurable (fun n _ ↦ (hu_pos n).le)
        (by rw [upperTruncIntegral_count_univ]; exact hTm.le),
      upperTruncIntegral_count_univ, Set.univ_inter, ← integral_indicator measurableSet_Ici]
    simp_rw [hgv, show (Set.Ici m).indicator ((Set.Ioi m).indicator v) =
        fun n : ℕ ↦ if m + 1 ≤ n then v n else 0 from funext fun n ↦ by
      by_cases h1 : m + 1 ≤ n
      · simp [h1, show m < n by omega, show m ≤ n by omega]
      · by_cases hm_le : m ≤ n
        · have hnm : n = m := by omega
          simp [hnm]
        · simp [h1, hm_le]]
    have hs : Summable (fun n : ℕ ↦ if m + 1 ≤ n then v n else 0) :=
      hv.norm.of_norm_bounded fun _ ↦ by split_ifs <;> simp
    rw [integral_countable (integrable_count_iff.mpr (summable_norm_iff.mpr hs)), div_eq_inv_mul]
    congr 1; rw [discreteTailSum_def]; exact tsum_congr fun _ ↦ by simp
  have hexp_ind_val : ∫ n, ind n ∂Pm = discreteTailSum u (m + 1) / discreteTailSum u m :=
    hexp_Pm ind u hu_sum fun n ↦ by by_cases h : m < n <;> simp [ind, Set.mem_Ioi, h]
  have hprob_val : Pm.real {n : ℕ | m < n} = discreteTailSum u (m + 1) / discreteTailSum u m := by
    rw [← hexp_ind_val, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
      mul_one]; rfl
  have hexp_Kind : ∫ n, discreteForwardKernel u n * ind n ∂Pm =
      discreteTailSum u (m + 2) / discreteTailSum u m := by
    rw [hexp_Pm _ (fun n ↦ u (n + 1)) (hu_sum.comp_injective Nat.succ_injective) (fun n ↦ by
        by_cases h : m < n <;> simp [ind, Set.mem_Ioi, h, discreteForwardKernel_apply,
          div_mul_cancel₀ _ (hu_pos n).ne']),
      discreteTailSum_eq_tsum_add (fun n ↦ u (n + 1)) (m + 1),
      discreteTailSum_eq_tsum_add u (m + 2)]
    exact congrArg (· / discreteTailSum u m) (tsum_congr fun _ ↦ congrArg u (by omega))
  have hcov_eq : cov[discreteForwardKernel u, ind; Pm] =
      ∫ n, discreteForwardKernel u n * ind n ∂Pm -
        (∫ n, discreteForwardKernel u n ∂Pm) * (∫ n, ind n ∂Pm) := by
    rw [covariance]
    simp_rw [show (fun n ↦ (discreteForwardKernel u n - ∫ k, discreteForwardKernel u k ∂Pm) *
        (ind n - ∫ k, ind k ∂Pm)) =
        fun n ↦ discreteForwardKernel u n * ind n -
          (∫ k, ind k ∂Pm) * discreteForwardKernel u n -
          (∫ k, discreteForwardKernel u k ∂Pm) * ind n +
          (∫ k, discreteForwardKernel u k ∂Pm) * (∫ k, ind k ∂Pm) by ext; ring]
    rw [integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    · ring
    · exact hKind_int
    · exact hK_int.const_mul _
    · exact hKind_int.sub (hK_int.const_mul _)
    · exact hind_int.const_mul _
    · exact (hKind_int.sub (hK_int.const_mul _)).sub (hind_int.const_mul _)
    · exact integrable_const _
  change discreteTailSum u (m + 1) ^ 2 - discreteTailSum u m * discreteTailSum u (m + 2) =
    -(discreteTailSum u m * discreteTailSum u (m + 1) / Pm.real {n : ℕ | m < n}) *
      cov[discreteForwardKernel u, ind; Pm]
  rw [hcov_eq, hexp_Kind, integral_discreteForwardKernel_eq_div hu_pos hu_sum m, hexp_ind_val,
    hprob_val]
  field_simp [hTm.ne', hTm1.ne']; ring

end Papers.arxiv_2607_02511
