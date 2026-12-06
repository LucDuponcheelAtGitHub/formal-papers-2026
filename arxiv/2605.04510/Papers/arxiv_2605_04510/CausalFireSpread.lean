module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonard Boussioux, Alexandre Jacquillat,
   Ryne Reger, Jacob Wachspress, "Predictive and Prescriptive AI toward Optimizing Wildfire
   Suppression", arXiv:2605.04510 (v1), https://arxiv.org/abs/2605.04510v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Conditional

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration

/-!
# Causal Fire Spread Modeling, Double Machine Learning, and Linear Fire Spread

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
causal wildfire-growth estimation and fire-spread components of Boussioux, Jacquillat, Reger, and
Wachspress (`arXiv:2605.04510v1`) on canonical `Mathlib` carriers (`MeasureTheory.condExp`,
`ProbabilityTheory.CondIndepFun`, `Finset`, and `ℝ`):

1. **IHC-Equivalent Personnel Scaling** (`Appendix C.2`):
   `ihcScaleEstimate`, `ihcReportedCrews`, `ihcEquivalentCrews`, `personnelFromIhc`, and their
   exact inverse and fixed-effects decomposition theorems.
2. **Double Machine Learning Counterfactual Orthogonalization** (`Section 6.2`):
   `outcomeNuisance`, `treatmentNuisance`,
   `outcomeResidual`, `treatmentResidual`, `dmlCounterfactualCurve`, `dmlRobinsonScore`,
   conditional independence factorization, causal identification, residual centering,
   counterfactual decomposition, Robinson score Neyman orthogonality, quadratic perturbation
   expansion, zero Gateaux derivative (`HasDerivAt ... 0 0`), and a 3-point probability-space
   benchmark.
3. **Second-Stage Skip-Zero Ensemble** (`Appendix C.3`):
   `activeCurveIndices`, `skipZeroEnsemble`, antitonicity preservation (`AntitoneOn` and
   `Antitone`), pointwise `inf'`/`sup'` envelope bounds, treatment-range preservation, and a
   four-model benchmark.
4. **Piecewise Uniform Area Grid and Simple Linear Fire Spread** (`Appendix C.4–C.5`, Table EC.3,
   Problem `(EC.6)`):
   `areaGridBinCount` (`51,031`), `areaGridPoint`, `gridCeil` Galois connection, `10`-acre
   quantization error bound, `LinearFireSpread`, `IsLinearSpreadFeasible`, tight trajectory
   optimality (`linearSpreadMinPerim_le`, `linearSpreadMinArea_le`), `shiftCrewEarlier` crew-day
   conservation, deferral monotonicity (`linearSpread_deferral_monotone`), quantitative perimeter
   reduction (`linearSpread_deferral_strict_pos`), and a 2-period benchmark.

## Main declarations

- `Papers.arxiv_2605_04510.ihcScaleEstimate`, `Papers.arxiv_2605_04510.ihcReportedCrews`,
  `Papers.arxiv_2605_04510.ihcEquivalentCrews`, `Papers.arxiv_2605_04510.personnelFromIhc`
- `Papers.arxiv_2605_04510.outcomeNuisance`, `Papers.arxiv_2605_04510.treatmentNuisance`,
  `Papers.arxiv_2605_04510.outcomeResidual`, `Papers.arxiv_2605_04510.treatmentResidual`,
  `Papers.arxiv_2605_04510.dmlCounterfactualCurve`, `Papers.arxiv_2605_04510.dmlRobinsonScore`,
  `Papers.arxiv_2605_04510.causalIdentification_condExp_eq`,
  `Papers.arxiv_2605_04510.dml_neyman_orthogonal_score`,
  `Papers.arxiv_2605_04510.dml_hasDerivAt_gateaux_zero`
- `Papers.arxiv_2605_04510.activeCurveIndices`, `Papers.arxiv_2605_04510.skipZeroEnsemble`,
  `Papers.arxiv_2605_04510.skipZeroEnsemble_antitoneOn`,
  `Papers.arxiv_2605_04510.skipZeroEnsemble_range_gt_of_nonempty`
- `Papers.arxiv_2605_04510.areaGridBinCount`, `Papers.arxiv_2605_04510.areaGridPoint`,
  `Papers.arxiv_2605_04510.gridCeil`, `Papers.arxiv_2605_04510.LinearFireSpread`,
  `Papers.arxiv_2605_04510.IsLinearSpreadFeasible`,
  `Papers.arxiv_2605_04510.linearSpreadMinArea_le`,
  `Papers.arxiv_2605_04510.linearSpread_deferral_monotone`

## Source correspondence

Corresponds to Section 6.2 and Appendix C.2–C.5 (personnel scaling, Table EC.3, Problem `(EC.6)`)
of `main.tex` (`arXiv:2605.04510v1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_04510

open MeasureTheory ProbabilityTheory Filter
open scoped MeasureTheory ProbabilityTheory ENNReal

/-! ### 1. IHC-Equivalent Personnel Scaling -/

section PersonnelScaling

/-- Empirical fixed-effects staffing scale $\widehat{\kappa} = 63$ personnel per IHC crew. -/
def ihcScaleEstimate : ℝ := 63

theorem ihcScaleEstimate_def : ihcScaleEstimate = 63 := by rfl
@[simp] theorem ihcScaleEstimate_pos : (0 : ℝ) < ihcScaleEstimate := by norm_num [ihcScaleEstimate]
@[simp] theorem ihcScaleEstimate_ne_zero : ihcScaleEstimate ≠ 0 := ihcScaleEstimate_pos.ne'

/-- Reported type-1 IHC crews $C^{\mathrm{IHC}} = P^{\mathrm{T1}} / 20$. -/
noncomputable def ihcReportedCrews (pT1 : ℝ) : ℝ := pT1 / 20

theorem ihcReportedCrews_def (pT1 : ℝ) : ihcReportedCrews pT1 = pT1 / 20 := by rfl
@[simp] theorem ihcReportedCrews_zero : ihcReportedCrews 0 = 0 := by simp [ihcReportedCrews_def]
@[simp] theorem ihcReportedCrews_twenty : ihcReportedCrews 20 = 1 := by norm_num [ihcReportedCrews]
theorem ihcReportedCrews_add (p₁ p₂ : ℝ) :
    ihcReportedCrews (p₁ + p₂) = ihcReportedCrews p₁ + ihcReportedCrews p₂ := by
  exact add_div p₁ p₂ 20
theorem ihcReportedCrews_mono {p₁ p₂ : ℝ} (h : p₁ ≤ p₂) :
    ihcReportedCrews p₁ ≤ ihcReportedCrews p₂ := by
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- IHC-equivalent treatment variable $T = P / \kappa$. -/
noncomputable def ihcEquivalentCrews (pTotal kappa : ℝ) : ℝ := pTotal / kappa

theorem ihcEquivalentCrews_def (pTotal kappa : ℝ) :
    ihcEquivalentCrews pTotal kappa = pTotal / kappa := by rfl
@[simp] theorem ihcEquivalentCrews_zero (kappa : ℝ) :
    ihcEquivalentCrews 0 kappa = 0 := by simp [ihcEquivalentCrews_def]
theorem ihcEquivalentCrews_add (p₁ p₂ kappa : ℝ) : ihcEquivalentCrews (p₁ + p₂) kappa =
    ihcEquivalentCrews p₁ kappa + ihcEquivalentCrews p₂ kappa := by
  exact add_div p₁ p₂ kappa
theorem ihcEquivalentCrews_mono {p₁ p₂ kappa : ℝ} (hkappa : 0 < kappa) (h : p₁ ≤ p₂) :
    ihcEquivalentCrews p₁ kappa ≤ ihcEquivalentCrews p₂ kappa := by
  exact div_le_div_of_nonneg_right h hkappa.le

/-- Total incident personnel $\kappa \cdot x$ implied by $x$ IHC-equivalent crews. -/
def personnelFromIhc (x kappa : ℝ) : ℝ := kappa * x

theorem personnelFromIhc_def (x kappa : ℝ) : personnelFromIhc x kappa = kappa * x := by rfl
@[simp] theorem personnelFromIhc_zero (kappa : ℝ) :
    personnelFromIhc 0 kappa = 0 := by
  exact mul_zero kappa
@[simp] theorem personnelFromIhc_one (kappa : ℝ) :
    personnelFromIhc 1 kappa = kappa := by
  exact mul_one kappa
theorem personnelFromIhc_add (x₁ x₂ kappa : ℝ) : personnelFromIhc (x₁ + x₂) kappa =
    personnelFromIhc x₁ kappa + personnelFromIhc x₂ kappa := by
  exact mul_add kappa x₁ x₂
theorem personnelFromIhc_mono {x₁ x₂ kappa : ℝ} (hkappa : 0 ≤ kappa) (h : x₁ ≤ x₂) :
    personnelFromIhc x₁ kappa ≤ personnelFromIhc x₂ kappa := by
  exact mul_le_mul_of_nonneg_left h hkappa

@[simp] theorem ihcEquivalentCrews_personnelFromIhc (x : ℝ) {kappa : ℝ} (hkappa : kappa ≠ 0) :
    ihcEquivalentCrews (personnelFromIhc x kappa) kappa = x := by
  exact mul_div_cancel_left₀ x hkappa
@[simp] theorem personnelFromIhc_ihcEquivalentCrews (pTotal : ℝ) {kappa : ℝ}
    (hkappa : kappa ≠ 0) : personnelFromIhc (ihcEquivalentCrews pTotal kappa) kappa = pTotal := by
  exact mul_div_cancel₀ pTotal hkappa
theorem ihcEquivalentCrews_eq_iff {pTotal x kappa : ℝ} (hkappa : kappa ≠ 0) :
    ihcEquivalentCrews pTotal kappa = x ↔ pTotal = personnelFromIhc x kappa := by
  rw [ihcEquivalentCrews_def, personnelFromIhc_def, div_eq_iff hkappa, mul_comm]

/-- Fixed-effects decomposition:
$P / \kappa = C^{\mathrm{IHC}} + (\alpha + \varepsilon) / \kappa$. -/
theorem ihcEquivalentCrews_fixedEffects {pTotal alpha kappa cIHC eps : ℝ}
    (hreg : pTotal = alpha + kappa * cIHC + eps) (hkappa : kappa ≠ 0) :
    ihcEquivalentCrews pTotal kappa = cIHC + (alpha + eps) / kappa := by
  rw [ihcEquivalentCrews_def, hreg]; field_simp; ring

end PersonnelScaling

/-! ### 2. Double Machine Learning Counterfactual Orthogonalization -/

section DoubleMachineLearning

/-- First-stage outcome nuisance function $g_0(X) := \mathbb{E}_\mu[Y \mid m_X]$. -/
noncomputable def outcomeNuisance {Ω : Type*} (mX : MeasurableSpace Ω) {_m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) (Y : Ω → ℝ) : Ω → ℝ := μ[Y | mX]

theorem outcomeNuisance_def {Ω : Type*} (mX : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) (Y : Ω → ℝ) : outcomeNuisance mX μ Y = μ[Y | mX] := by rfl
@[simp] theorem outcomeNuisance_zero {Ω : Type*} (mX : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} (μ : Measure Ω) :
    outcomeNuisance mX μ (0 : Ω → ℝ) = 0 := by
  exact condExp_zero
theorem outcomeNuisance_stronglyMeasurable {Ω : Type*} (mX : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} (μ : Measure Ω) (Y : Ω → ℝ) :
    StronglyMeasurable[mX] (outcomeNuisance mX μ Y) := by
  exact stronglyMeasurable_condExp
theorem outcomeNuisance_integrable {Ω : Type*} (mX : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} (μ : Measure Ω) (Y : Ω → ℝ) :
    Integrable (outcomeNuisance mX μ Y) μ := by
  exact integrable_condExp

/-- First-stage treatment nuisance function $m_0(X) := \mathbb{E}_\mu[T \mid m_X]$. -/
noncomputable def treatmentNuisance {Ω : Type*} (mX : MeasurableSpace Ω) {_m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) (T : Ω → ℝ) : Ω → ℝ := μ[T | mX]

theorem treatmentNuisance_def {Ω : Type*} (mX : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) (T : Ω → ℝ) : treatmentNuisance mX μ T = μ[T | mX] := by rfl
@[simp] theorem treatmentNuisance_zero {Ω : Type*} (mX : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) : treatmentNuisance mX μ (0 : Ω → ℝ) = 0 := by
  exact condExp_zero
theorem treatmentNuisance_stronglyMeasurable {Ω : Type*} (mX : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} (μ : Measure Ω) (T : Ω → ℝ) :
    StronglyMeasurable[mX] (treatmentNuisance mX μ T) := by
  exact stronglyMeasurable_condExp
theorem treatmentNuisance_integrable {Ω : Type*} (mX : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} (μ : Measure Ω) (T : Ω → ℝ) :
    Integrable (treatmentNuisance mX μ T) μ := by
  exact integrable_condExp

/-- Orthogonalized outcome residual $\Delta_Y := Y - \mathbb{E}_\mu[Y \mid m_X]$. -/
noncomputable def outcomeResidual {Ω : Type*} (mX : MeasurableSpace Ω) {_m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) (Y : Ω → ℝ) : Ω → ℝ := Y - outcomeNuisance mX μ Y

theorem outcomeResidual_def {Ω : Type*} (mX : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) (Y : Ω → ℝ) :
    outcomeResidual mX μ Y = Y - outcomeNuisance mX μ Y := by rfl
theorem outcomeResidual_apply {Ω : Type*} (mX : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} (μ : Measure Ω) (Y : Ω → ℝ) (ω : Ω) :
    outcomeResidual mX μ Y ω = Y ω - outcomeNuisance mX μ Y ω := by rfl
@[simp] theorem outcomeResidual_zero {Ω : Type*} (mX : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) : outcomeResidual mX μ (0 : Ω → ℝ) = 0 := by simp [outcomeResidual_def]

theorem outcomeResidual_condExp_eq_zero {Ω : Type*} (mX : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hmX : mX ≤ m₀)
    {Y : Ω → ℝ} (hY : Integrable Y μ) : μ[outcomeResidual mX μ Y | mX] =ᵐ[μ] 0 := by
  rw [outcomeResidual_def, outcomeNuisance_def]
  exact (condExp_sub hY integrable_condExp mX).trans (by
    rw [condExp_of_stronglyMeasurable hmX stronglyMeasurable_condExp integrable_condExp,
      sub_self])

/-- Orthogonalized treatment residual $\Delta_T := T - \mathbb{E}_\mu[T \mid m_X]$. -/
noncomputable def treatmentResidual {Ω : Type*} (mX : MeasurableSpace Ω) {_m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) (T : Ω → ℝ) : Ω → ℝ := T - treatmentNuisance mX μ T

theorem treatmentResidual_def {Ω : Type*} (mX : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) (T : Ω → ℝ) :
    treatmentResidual mX μ T = T - treatmentNuisance mX μ T := by rfl
theorem treatmentResidual_apply {Ω : Type*} (mX : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} (μ : Measure Ω) (T : Ω → ℝ) (ω : Ω) :
    treatmentResidual mX μ T ω = T ω - treatmentNuisance mX μ T ω := by rfl
@[simp] theorem treatmentResidual_zero {Ω : Type*} (mX : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) : treatmentResidual mX μ (0 : Ω → ℝ) = 0 := by simp [treatmentResidual_def]

theorem treatmentResidual_condExp_eq_zero {Ω : Type*} (mX : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hmX : mX ≤ m₀)
    {T : Ω → ℝ} (hT : Integrable T μ) : μ[treatmentResidual mX μ T | mX] =ᵐ[μ] 0 := by
  rw [treatmentResidual_def, treatmentNuisance_def]
  exact (condExp_sub hT integrable_condExp mX).trans (by
    rw [condExp_of_stronglyMeasurable hmX stronglyMeasurable_condExp integrable_condExp,
      sub_self])

/-- DML counterfactual treatment-response curve $g_0(\omega) + f_0(x - m_0(\omega), \omega)$. -/
def dmlCounterfactualCurve {Ω : Type*} (g₀ m₀_hat : Ω → ℝ) (f₀ : ℝ → Ω → ℝ)
    (x : ℝ) (ω : Ω) : ℝ := g₀ ω + f₀ (x - m₀_hat ω) ω

theorem dmlCounterfactualCurve_def {Ω : Type*} (g₀ m₀_hat : Ω → ℝ) (f₀ : ℝ → Ω → ℝ)
    (x : ℝ) :
    dmlCounterfactualCurve g₀ m₀_hat f₀ x = fun ω ↦ g₀ ω + f₀ (x - m₀_hat ω) ω := by rfl
@[grind =] theorem dmlCounterfactualCurve_apply {Ω : Type*}
    (g₀ m₀_hat : Ω → ℝ) (f₀ : ℝ → Ω → ℝ) (x : ℝ) (ω : Ω) :
    dmlCounterfactualCurve g₀ m₀_hat f₀ x ω = g₀ ω + f₀ (x - m₀_hat ω) ω := by rfl

/-- Robinson / Chernozhukov Neyman-orthogonal score $(Y - g - \theta_0 (T - m))(T - m)$. -/
def dmlRobinsonScore {Ω : Type*} (Y θ₀ T g m : Ω → ℝ) (ω : Ω) : ℝ :=
  (Y ω - g ω - θ₀ ω * (T ω - m ω)) * (T ω - m ω)

theorem dmlRobinsonScore_def {Ω : Type*} (Y θ₀ T g m : Ω → ℝ) :
    dmlRobinsonScore Y θ₀ T g m =
      fun ω ↦ (Y ω - g ω - θ₀ ω * (T ω - m ω)) * (T ω - m ω) := by rfl
@[grind =] theorem dmlRobinsonScore_apply {Ω : Type*} (Y θ₀ T g m : Ω → ℝ) (ω : Ω) :
    dmlRobinsonScore Y θ₀ T g m ω = (Y ω - g ω - θ₀ ω * (T ω - m ω)) * (T ω - m ω) := by rfl

/-- Conditional independence of two real random variables given `mX` factors their conditional
expectation product:
$\mathbb{E}[f \cdot g \mid m_X] = \mathbb{E}[f \mid m_X]\,\mathbb{E}[g \mid m_X]$ a.s. -/
theorem condIndepFun_condExp_mul_eq {Ω : Type*} (mX : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmX : mX ≤ m₀) {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ) (hfg_int : Integrable (f * g) μ)
    (h_ind : CondIndepFun mX hmX f g μ) :
    μ[f * g | mX] =ᵐ[μ] μ[f | mX] * μ[g | mX] := by
  have h_map := ae_of_ae_trim hmX ((condIndepFun_iff_map_prod_eq_prod_map_map hf hg).mp h_ind)
  filter_upwards [h_map, condExp_ae_eq_integral_condExpKernel hmX hfg_int,
    condExp_ae_eq_integral_condExpKernel hmX hf_int,
    condExp_ae_eq_integral_condExpKernel hmX hg_int] with ω hω hfgω hfω hgω
  have hindω : IndepFun f g (condExpKernel μ mX ω) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
    have hL := (Kernel.map_apply (condExpKernel μ mX) (hf.prodMk hg) ω).symm
    have hR : ((condExpKernel μ mX ω).map f).prod ((condExpKernel μ mX ω).map g) =
        ((condExpKernel μ mX).map f ×ₖ (condExpKernel μ mX).map g) ω := by
      rw [Kernel.prod_apply, Kernel.map_apply _ hf, Kernel.map_apply _ hg]
    exact hL.trans (hω.trans hR.symm)
  rw [hfgω, Pi.mul_apply, hfω, hgω]
  exact hindω.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable

/-- Causal identification under consistency ($Y = Y_{\mathrm{pot}}(T)$ a.s.) and conditional
ignorability ($Y_{\mathrm{pot}}(x) \perp\!\!\!\perp T \mid m_X$). -/
theorem causalIdentification_condExp_eq {Ω : Type*} (mX : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmX : mX ≤ m₀) {Y T : Ω → ℝ} {Y_pot : ℝ → Ω → ℝ} (x : ℝ)
    (h_cons : Y =ᵐ[μ] fun ω ↦ Y_pot (T ω) ω) (h_ign : CondIndepFun mX hmX (Y_pot x) T μ)
    (hYx_meas : Measurable (Y_pot x)) (hT_meas : Measurable T) (hYx_int : Integrable (Y_pot x) μ) :
    (μ[Y_pot x | mX] * μ[(T ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) | mX] =ᵐ[μ]
      μ[Y * (T ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) | mX]) ∧
    ((∀ᵐ ω ∂μ, μ[(T ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) | mX] ω ≠ 0) →
      μ[Y_pot x | mX] =ᵐ[μ]
        μ[Y * (T ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) | mX] /
          μ[(T ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) | mX]) := by
  classical
  let ind : Ω → ℝ := (T ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ))
  have hind_meas : Measurable ind :=
    (measurable_const.indicator (measurableSet_singleton x)).comp hT_meas
  have hind_int : Integrable ind μ :=
    (integrable_const (1 : ℝ)).indicator (hT_meas (measurableSet_singleton x))
  have hYx_ind_int : Integrable (Y_pot x * ind) μ := by
    refine (hYx_int.bdd_mul (c := (1 : ℝ)) hind_meas.aestronglyMeasurable
      (ae_of_all μ fun ω ↦ ?_)).congr (ae_of_all μ fun ω ↦ mul_comm _ _)
    by_cases hω : ω ∈ T ⁻¹' {x} <;> simp [ind, hω]
  have h_prod := condIndepFun_condExp_mul_eq mX hmX hYx_meas hind_meas hYx_int hind_int hYx_ind_int
    (h_ign.comp measurable_id (measurable_const.indicator (measurableSet_singleton x)))
  have h_cons_ind : Y_pot x * ind =ᵐ[μ] Y * ind := by
    filter_upwards [h_cons] with ω hω
    by_cases hTx : ω ∈ T ⁻¹' {x}
    · simp only [Pi.mul_apply, ind, Set.indicator_of_mem hTx, mul_one]
      rw [hω, Set.mem_singleton_iff.mp (Set.mem_preimage.mp hTx)]
    · simp only [Pi.mul_apply, ind, Set.indicator_of_notMem hTx, mul_zero]
  have h_main := h_prod.symm.trans (condExp_congr_ae h_cons_ind); refine ⟨h_main, fun h_ov ↦ ?_⟩
  filter_upwards [h_main, h_ov] with ω hω hne
  simp only [Pi.mul_apply, Pi.div_apply] at hω ⊢; exact (eq_div_iff hne).mpr hω

/-- Tower-property centering of the second-stage DML conditional expectation. -/
theorem dml_residual_centering {Ω : Type*} (mX mXT : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmX : mX ≤ mXT) (hmXT : mXT ≤ m₀) {Y : Ω → ℝ} (hY : Integrable Y μ) :
    μ[μ[outcomeResidual mX μ Y | mXT] | mX] =ᵐ[μ] 0 := by
  exact (condExp_condExp_of_le hmX hmXT).trans
    (outcomeResidual_condExp_eq_zero mX (hmX.trans hmXT) hY)

private lemma condExp_eq_zero_of_sup {Ω : Type*} (mX mXT : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmX : mX ≤ mXT) (hmXT : mXT ≤ m₀) {U : Ω → ℝ} (hU : μ[U | mXT] =ᵐ[μ] 0) :
    μ[U | mX] =ᵐ[μ] 0 :=
  (condExp_condExp_of_le hmX hmXT).symm.trans ((condExp_congr_ae hU).trans (by rw [condExp_zero]))

/-- Counterfactual residual decomposition in $Y = g_0 + f_0(T - m_0, \cdot) + U$. -/
theorem dml_counterfactual_decomposition {Ω : Type*} (mX mXT : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmX : mX ≤ mXT) (hmXT : mXT ≤ m₀)
    {Y T g₀ m₀_hat U : Ω → ℝ} {f₀ : ℝ → Ω → ℝ} (hg₀ : StronglyMeasurable[mX] g₀)
    (hY_struct : Y =ᵐ[μ] fun ω ↦ g₀ ω + f₀ (T ω - m₀_hat ω) ω + U ω)
    (hU_cond : μ[U | mXT] =ᵐ[μ] 0)
    (hf₀_cond : μ[fun ω ↦ f₀ (T ω - m₀_hat ω) ω | mX] =ᵐ[μ] 0)
    (hg₀_int : Integrable g₀ μ) (hf₀_int : Integrable (fun ω ↦ f₀ (T ω - m₀_hat ω) ω) μ)
    (hU_int : Integrable U μ) :
    (outcomeNuisance mX μ Y =ᵐ[μ] g₀) ∧
    (outcomeResidual mX μ Y =ᵐ[μ] fun ω ↦ f₀ (T ω - m₀_hat ω) ω + U ω) ∧
    (∀ (x : ℝ) (Y_pot_x U_x : Ω → ℝ),
      (Y_pot_x =ᵐ[μ] fun ω ↦ g₀ ω + f₀ (x - m₀_hat ω) ω + U_x ω) →
      StronglyMeasurable[mX] (fun ω ↦ f₀ (x - m₀_hat ω) ω) → μ[U_x | mX] =ᵐ[μ] 0 →
      Integrable (fun ω ↦ f₀ (x - m₀_hat ω) ω) μ → Integrable U_x μ →
      μ[Y_pot_x | mX] =ᵐ[μ] dmlCounterfactualCurve (outcomeNuisance mX μ Y) m₀_hat f₀ x) := by
  have hmX_le : mX ≤ m₀ := hmX.trans hmXT
  have hU_mX := condExp_eq_zero_of_sup mX mXT hmX hmXT hU_cond
  have hg₀_nuis : outcomeNuisance mX μ Y =ᵐ[μ] g₀ := by
    rw [outcomeNuisance_def]
    refine (condExp_congr_ae hY_struct).trans
      ((condExp_add (hg₀_int.add hf₀_int) hU_int mX).trans ?_)
    have h1 := condExp_add hg₀_int hf₀_int mX
    rw [condExp_of_stronglyMeasurable hmX_le hg₀ hg₀_int] at h1
    filter_upwards [h1, hf₀_cond, hU_mX] with ω h1ω hfω hUω
    simp only [Pi.add_apply, Pi.zero_apply] at h1ω hfω hUω ⊢; rw [h1ω, hfω, hUω, add_zero, add_zero]
  have hres : outcomeResidual mX μ Y =ᵐ[μ] fun ω ↦ f₀ (T ω - m₀_hat ω) ω + U ω := by
    filter_upwards [hY_struct, hg₀_nuis] with ω hYω hgω; rw [outcomeResidual_apply, hgω, hYω]; ring
  refine ⟨hg₀_nuis, hres, fun x Y_pot_x U_x hYpot hf₀x_meas hUx_cond hf₀x_int hUx_int ↦ ?_⟩
  have h_cond_pot : μ[Y_pot_x | mX] =ᵐ[μ] fun ω ↦ g₀ ω + f₀ (x - m₀_hat ω) ω := by
    refine (condExp_congr_ae hYpot).trans
      ((condExp_add (hg₀_int.add hf₀x_int) hUx_int mX).trans ?_)
    rw [condExp_of_stronglyMeasurable hmX_le (hg₀.add hf₀x_meas) (hg₀_int.add hf₀x_int)]
    filter_upwards [hUx_cond] with ω hω
    simp only [Pi.add_apply, Pi.zero_apply] at hω ⊢; rw [hω, add_zero]
  filter_upwards [h_cond_pot, hg₀_nuis] with ω hpotω hgω
  rw [dmlCounterfactualCurve_apply, hgω, hpotω]

/-- Conditional zero-mean given $(X, T)$ implies $\mathbb{E}[U \mid m_X] = 0$ and
$\mathbb{E}[U \cdot T \mid m_X] = 0$ a.s. -/
theorem condExp_mul_eq_zero_of_condExp_sup_comap_eq_zero {Ω : Type*} (mX : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmX : mX ≤ m₀) {T U : Ω → ℝ} (hT : Measurable T)
    (hU_cond : μ[U | mX ⊔ MeasurableSpace.comap T inferInstance] =ᵐ[μ] 0)
    (hU_int : Integrable U μ) (hUT_int : Integrable (U * T) μ) :
    μ[U | mX] =ᵐ[μ] 0 ∧ μ[U * T | mX] =ᵐ[μ] 0 := by
  have hmXT : mX ⊔ MeasurableSpace.comap T inferInstance ≤ m₀ := sup_le hmX hT.comap_le
  have hT_meas : StronglyMeasurable[mX ⊔ MeasurableSpace.comap T inferInstance] T :=
    ((@measurable_iff_comap_le Ω ℝ (mX ⊔ MeasurableSpace.comap T inferInstance)
      inferInstance T).mpr le_sup_right).stronglyMeasurable
  have hUT_mXT : μ[U * T | mX ⊔ MeasurableSpace.comap T inferInstance] =ᵐ[μ] 0 :=
    (condExp_mul_of_stronglyMeasurable_right hT_meas hUT_int hU_int).trans
      (by filter_upwards [hU_cond] with ω hω; simp [hω])
  exact ⟨condExp_eq_zero_of_sup mX _ le_sup_left hmXT hU_cond,
    condExp_eq_zero_of_sup mX _ le_sup_left hmXT hUT_mXT⟩

/-- First-stage outcome nuisance identity in the partially linear model. -/
theorem dml_partiallyLinear_nuisance_eq {Ω : Type*} (mX : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmX : mX ≤ m₀) {Y T θ₀ h₀ U : Ω → ℝ}
    (hθ : StronglyMeasurable[mX] θ₀) (hh : StronglyMeasurable[mX] h₀)
    (hY_eq : Y =ᵐ[μ] fun ω ↦ θ₀ ω * T ω + h₀ ω + U ω) (hU_mean : μ[U | mX] =ᵐ[μ] 0)
    (hT_int : Integrable T μ) (hθT_int : Integrable (θ₀ * T) μ)
    (hh_int : Integrable h₀ μ) (hU_int : Integrable U μ) :
    outcomeNuisance mX μ Y =ᵐ[μ] fun ω ↦ θ₀ ω * treatmentNuisance mX μ T ω + h₀ ω := by
  rw [outcomeNuisance_def, treatmentNuisance_def]
  refine (condExp_congr_ae hY_eq).trans ((condExp_add (hθT_int.add hh_int) hU_int mX).trans ?_)
  have h1 := condExp_add hθT_int hh_int mX
  have h2 := condExp_mul_of_stronglyMeasurable_left hθ hθT_int hT_int
  rw [condExp_of_stronglyMeasurable hmX hh hh_int] at h1
  filter_upwards [h1, h2, hU_mean] with ω h1ω h2ω hUω
  simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at h1ω h2ω hUω ⊢
  rw [h1ω, h2ω, hUω, add_zero]

/-- Orthogonalized outcome residual identity $\Delta_Y = \theta_0(X) \Delta_T + U$ a.s. -/
theorem dml_partiallyLinear_residual_eq {Ω : Type*} (mX : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmX : mX ≤ m₀) {Y T θ₀ h₀ U : Ω → ℝ}
    (hθ : StronglyMeasurable[mX] θ₀) (hh : StronglyMeasurable[mX] h₀)
    (hY_eq : Y =ᵐ[μ] fun ω ↦ θ₀ ω * T ω + h₀ ω + U ω) (hU_mean : μ[U | mX] =ᵐ[μ] 0)
    (hT_int : Integrable T μ) (hθT_int : Integrable (θ₀ * T) μ)
    (hh_int : Integrable h₀ μ) (hU_int : Integrable U μ) :
    outcomeResidual mX μ Y =ᵐ[μ] fun ω ↦ θ₀ ω * treatmentResidual mX μ T ω + U ω := by
  filter_upwards [hY_eq, dml_partiallyLinear_nuisance_eq mX hmX hθ hh hY_eq hU_mean
    hT_int hθT_int hh_int hU_int] with ω hYω hgω
  rw [outcomeResidual_apply, treatmentResidual_apply, hYω, hgω]; ring

/-- Conditional and unconditional Neyman-orthogonal moment conditions for Robinson's score. -/
theorem dml_neyman_orthogonal_score {Ω : Type*} (mX : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmX : mX ≤ m₀) {Y T θ₀ h₀ U : Ω → ℝ}
    (hθ : StronglyMeasurable[mX] θ₀) (hh : StronglyMeasurable[mX] h₀)
    (hY_eq : Y =ᵐ[μ] fun ω ↦ θ₀ ω * T ω + h₀ ω + U ω)
    (hU_mean : μ[U | mX] =ᵐ[μ] 0) (hUT_mean : μ[U * T | mX] =ᵐ[μ] 0)
    (hT_int : Integrable T μ) (hθT_int : Integrable (θ₀ * T) μ)
    (hh_int : Integrable h₀ μ) (hU_int : Integrable U μ) (hUT_int : Integrable (U * T) μ)
    (hUm₀_int : Integrable (U * treatmentNuisance mX μ T) μ) :
    (μ[(outcomeResidual mX μ Y - θ₀ * treatmentResidual mX μ T) *
      treatmentResidual mX μ T | mX] =ᵐ[μ] 0) ∧
    (μ[dmlRobinsonScore Y θ₀ T (outcomeNuisance mX μ Y)
      (treatmentNuisance mX μ T) | mX] =ᵐ[μ] 0) ∧
    (∫ ω, dmlRobinsonScore Y θ₀ T (outcomeNuisance mX μ Y)
      (treatmentNuisance mX μ T) ω ∂μ = 0) := by
  have hUm₀_mean : μ[U * treatmentNuisance mX μ T | mX] =ᵐ[μ] 0 :=
    (condExp_mul_of_stronglyMeasurable_right (treatmentNuisance_stronglyMeasurable mX μ T)
      hUm₀_int hU_int).trans (by filter_upwards [hU_mean] with ω hω; simp [hω])
  have hUΔT_mean : μ[U * treatmentResidual mX μ T | mX] =ᵐ[μ] 0 := by
    rw [show U * treatmentResidual mX μ T = U * T - U * treatmentNuisance mX μ T by
      ext ω; simp only [Pi.mul_apply, Pi.sub_apply, treatmentResidual_apply]; ring]
    refine (condExp_sub hUT_int hUm₀_int mX).trans ?_
    filter_upwards [hUT_mean, hUm₀_mean] with ω h1 h2; simp [h1, h2]
  have h_prod_eq : (outcomeResidual mX μ Y - θ₀ * treatmentResidual mX μ T) *
      treatmentResidual mX μ T =ᵐ[μ] U * treatmentResidual mX μ T := by
    filter_upwards [dml_partiallyLinear_residual_eq mX hmX hθ hh hY_eq hU_mean
      hT_int hθT_int hh_int hU_int] with ω hω
    simp only [Pi.mul_apply, Pi.sub_apply] at hω ⊢; rw [hω]; ring
  have h_cond1 : μ[(outcomeResidual mX μ Y - θ₀ * treatmentResidual mX μ T) *
      treatmentResidual mX μ T | mX] =ᵐ[μ] 0 := (condExp_congr_ae h_prod_eq).trans hUΔT_mean
  refine ⟨h_cond1, h_cond1, ?_⟩
  rw [← integral_condExp hmX]; exact (integral_congr_ae h_cond1).trans (by simp)

/-- Exact quadratic expansion of the expected Robinson score under nuisance perturbations
$g_0 + \eta \delta_g$ and $m_0 + \eta \delta_m$. -/
theorem dml_robinsonScore_quadratic_expansion {Ω : Type*} (mX : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmX : mX ≤ m₀) {Y T θ₀ h₀ U δg δm : Ω → ℝ}
    (hθ : StronglyMeasurable[mX] θ₀) (hh : StronglyMeasurable[mX] h₀)
    (hY_eq : Y =ᵐ[μ] fun ω ↦ θ₀ ω * T ω + h₀ ω + U ω) (hU_mean : μ[U | mX] =ᵐ[μ] 0)
    (hT_int : Integrable T μ) (hθT_int : Integrable (θ₀ * T) μ)
    (hh_int : Integrable h₀ μ) (hU_int : Integrable U μ) (hUT_int : Integrable (U * T) μ)
    (hUm₀_int : Integrable (U * treatmentNuisance mX μ T) μ)
    (hδgΔT_int : Integrable (δg * treatmentResidual mX μ T) μ)
    (hθδmΔT_int : Integrable ((θ₀ * δm) * treatmentResidual mX μ T) μ)
    (hUδm_int : Integrable (U * δm) μ) (hδgδm_int : Integrable (δg * δm) μ)
    (hθδmδm_int : Integrable ((θ₀ * δm) * δm) μ) (η : ℝ) :
    ∫ ω, dmlRobinsonScore Y θ₀ T
      (outcomeNuisance mX μ Y + η • δg) (treatmentNuisance mX μ T + η • δm) ω ∂μ =
      (∫ ω, U ω * treatmentResidual mX μ T ω ∂μ) +
      η * (∫ ω, ((θ₀ ω * δm ω - δg ω) * treatmentResidual mX μ T ω - U ω * δm ω) ∂μ) +
      η ^ 2 * (- ∫ ω, (θ₀ ω * δm ω - δg ω) * δm ω ∂μ) := by
  let g₀ := outcomeNuisance mX μ Y; let m₀_hat := treatmentNuisance mX μ T
  let ΔT := treatmentResidual mX μ T; let c₀ : Ω → ℝ := fun ω ↦ U ω * ΔT ω
  let c₁ : Ω → ℝ := fun ω ↦ (θ₀ ω * δm ω - δg ω) * ΔT ω - U ω * δm ω
  let c₂ : Ω → ℝ := fun ω ↦ -((θ₀ ω * δm ω - δg ω) * δm ω)
  have hc₀_int : Integrable c₀ μ :=
    (show c₀ = U * T - U * m₀_hat by
      ext ω
      simp only [c₀, ΔT, m₀_hat, treatmentResidual_apply, Pi.sub_apply, Pi.mul_apply]
      ring) ▸ hUT_int.sub hUm₀_int
  have hc₁_int : Integrable c₁ μ := (show c₁ = (θ₀ * δm) * ΔT - δg * ΔT - U * δm by
    ext ω
    simp only [c₁, ΔT, treatmentResidual_apply, Pi.sub_apply, Pi.mul_apply]
    ring) ▸ (hθδmΔT_int.sub hδgΔT_int).sub hUδm_int
  have hc₂_int : Integrable c₂ μ := (show c₂ = -((θ₀ * δm) * δm - δg * δm) by
    ext ω
    simp only [c₂, Pi.neg_apply, Pi.sub_apply, Pi.mul_apply]
    ring) ▸ (hθδmδm_int.sub hδgδm_int).neg
  have h_ae : (fun ω ↦ dmlRobinsonScore Y θ₀ T (g₀ + η • δg) (m₀_hat + η • δm) ω) =ᵐ[μ]
      c₀ + η • c₁ + η ^ 2 • c₂ := by
    filter_upwards [hY_eq, dml_partiallyLinear_nuisance_eq mX hmX hθ hh hY_eq hU_mean
      hT_int hθT_int hh_int hU_int] with ω hYω hgω
    have hgω' : g₀ ω = θ₀ ω * m₀_hat ω + h₀ ω := hgω
    simp only [dmlRobinsonScore_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      c₀, c₁, c₂, ΔT, treatmentResidual_apply]; rw [hYω, hgω']; ring
  have h1 := integral_add (hc₀_int.add (hc₁_int.smul η)) (hc₂_int.smul (η ^ 2))
  have h2 := integral_add hc₀_int (hc₁_int.smul η); rw [integral_congr_ae h_ae]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  rw [h1, h2, integral_const_mul, integral_const_mul]
  simp only [c₀, c₁, c₂, ΔT, treatmentResidual_apply, integral_neg]

/-- **Neyman Orthogonality (Zero First-Order Gateaux Derivative)**: the first-order Gateaux
derivative coefficient $A_1$ vanishes identically for arbitrary `mX`-measurable perturbations. -/
theorem dml_gateaux_derivative_zero {Ω : Type*} (mX : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmX : mX ≤ m₀) {Y T θ₀ h₀ U δg δm : Ω → ℝ}
    (hθ : StronglyMeasurable[mX] θ₀) (hh : StronglyMeasurable[mX] h₀)
    (hδg : StronglyMeasurable[mX] δg) (hδm : StronglyMeasurable[mX] δm)
    (hY_eq : Y =ᵐ[μ] fun ω ↦ θ₀ ω * T ω + h₀ ω + U ω) (hU_mean : μ[U | mX] =ᵐ[μ] 0)
    (hT_int : Integrable T μ) (hθT_int : Integrable (θ₀ * T) μ)
    (hh_int : Integrable h₀ μ) (hU_int : Integrable U μ) (hUT_int : Integrable (U * T) μ)
    (hUm₀_int : Integrable (U * treatmentNuisance mX μ T) μ)
    (hδgΔT_int : Integrable (δg * treatmentResidual mX μ T) μ)
    (hθδmΔT_int : Integrable ((θ₀ * δm) * treatmentResidual mX μ T) μ)
    (hUδm_int : Integrable (U * δm) μ) (hδgδm_int : Integrable (δg * δm) μ)
    (hθδmδm_int : Integrable ((θ₀ * δm) * δm) μ) :
    (∫ ω, ((θ₀ ω * δm ω - δg ω) * treatmentResidual mX μ T ω - U ω * δm ω) ∂μ = 0) ∧
    (∀ η : ℝ,
      ∫ ω, dmlRobinsonScore Y θ₀ T
        (outcomeNuisance mX μ Y + η • δg) (treatmentNuisance mX μ T + η • δm) ω ∂μ =
        (∫ ω, U ω * treatmentResidual mX μ T ω ∂μ) +
        η ^ 2 * (- ∫ ω, (θ₀ ω * δm ω - δg ω) * δm ω ∂μ)) := by
  let ΔT := treatmentResidual mX μ T; let W : Ω → ℝ := fun ω ↦ θ₀ ω * δm ω - δg ω
  have hWΔT_int : Integrable (W * ΔT) μ := (show W * ΔT = (θ₀ * δm) * ΔT - δg * ΔT by
    ext ω
    simp only [W, ΔT, treatmentResidual_apply, Pi.sub_apply, Pi.mul_apply]
    ring) ▸ hθδmΔT_int.sub hδgΔT_int
  have hWΔT_cond : μ[W * ΔT | mX] =ᵐ[μ] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left ((hθ.mul hδm).sub hδg) hWΔT_int
      (hT_int.sub (treatmentNuisance_integrable mX μ T))).trans ?_
    filter_upwards [treatmentResidual_condExp_eq_zero mX hmX hT_int] with ω hω
    simp only [Pi.mul_apply, Pi.zero_apply] at hω ⊢; rw [hω, mul_zero]
  have hUδm_cond : μ[U * δm | mX] =ᵐ[μ] 0 :=
    (condExp_mul_of_stronglyMeasurable_right hδm hUδm_int hU_int).trans
      (by filter_upwards [hU_mean] with ω hω; simp [hω])
  have h_int1 : ∫ ω, (W * ΔT) ω ∂μ = 0 := by
    rw [← integral_condExp hmX]; exact (integral_congr_ae hWΔT_cond).trans (by simp)
  have h_int2 : ∫ ω, (U * δm) ω ∂μ = 0 := by
    rw [← integral_condExp hmX]; exact (integral_congr_ae hUδm_cond).trans (by simp)
  have hA₁ : ∫ ω, ((θ₀ ω * δm ω - δg ω) * ΔT ω - U ω * δm ω) ∂μ = 0 := by
    have h_sub := integral_sub hWΔT_int hUδm_int
    simp only [Pi.mul_apply, W, ΔT] at h_sub h_int1 h_int2 ⊢; rw [h_sub, h_int1, h_int2, sub_zero]
  refine ⟨hA₁, fun η ↦ ?_⟩; rw [dml_robinsonScore_quadratic_expansion mX hmX hθ hh hY_eq hU_mean
    hT_int hθT_int hh_int hU_int hUT_int hUm₀_int hδgΔT_int hθδmΔT_int hUδm_int hδgδm_int
    hθδmδm_int η, hA₁, mul_zero, add_zero]

/-- Derivative formulation of Neyman orthogonality: `HasDerivAt ... 0 0` at `η = 0`. -/
theorem dml_hasDerivAt_gateaux_zero {Ω : Type*} (mX : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmX : mX ≤ m₀) {Y T θ₀ h₀ U δg δm : Ω → ℝ}
    (hθ : StronglyMeasurable[mX] θ₀) (hh : StronglyMeasurable[mX] h₀)
    (hδg : StronglyMeasurable[mX] δg) (hδm : StronglyMeasurable[mX] δm)
    (hY_eq : Y =ᵐ[μ] fun ω ↦ θ₀ ω * T ω + h₀ ω + U ω) (hU_mean : μ[U | mX] =ᵐ[μ] 0)
    (hT_int : Integrable T μ) (hθT_int : Integrable (θ₀ * T) μ)
    (hh_int : Integrable h₀ μ) (hU_int : Integrable U μ) (hUT_int : Integrable (U * T) μ)
    (hUm₀_int : Integrable (U * treatmentNuisance mX μ T) μ)
    (hδgΔT_int : Integrable (δg * treatmentResidual mX μ T) μ)
    (hθδmΔT_int : Integrable ((θ₀ * δm) * treatmentResidual mX μ T) μ)
    (hUδm_int : Integrable (U * δm) μ) (hδgδm_int : Integrable (δg * δm) μ)
    (hθδmδm_int : Integrable ((θ₀ * δm) * δm) μ) :
    HasDerivAt
      (fun η : ℝ ↦ ∫ ω, dmlRobinsonScore Y θ₀ T
        (outcomeNuisance mX μ Y + η • δg) (treatmentNuisance mX μ T + η • δm) ω ∂μ) 0 0 := by
  rw [show (fun η : ℝ ↦ ∫ ω, dmlRobinsonScore Y θ₀ T
      (outcomeNuisance mX μ Y + η • δg) (treatmentNuisance mX μ T + η • δm) ω ∂μ) =
      fun η : ℝ ↦ (∫ ω, U ω * treatmentResidual mX μ T ω ∂μ) +
        η ^ 2 * (- ∫ ω, (θ₀ ω * δm ω - δg ω) * δm ω ∂μ) from
    funext (dml_gateaux_derivative_zero mX hmX hθ hh hδg hδm hY_eq hU_mean hT_int hθT_int hh_int
      hU_int hUT_int hUm₀_int hδgΔT_int hθδmΔT_int hUδm_int hδgδm_int hθδmδm_int).2]
  convert ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (- ∫ ω, (θ₀ ω * δm ω - δg ω) * δm ω ∂μ)).const_add
    (∫ ω, U ω * treatmentResidual mX μ T ω ∂μ) using 1; norm_num

/-- Non-degenerate benchmark instantiation of the partially linear DML model on
`(Fin 3, ⊤, uniform)` with `T = ![1, 2, 3]`, `θ₀ = 4`, `h₀ = 10`, and `U = ![1, -2, 1]`. -/
theorem dml_partiallyLinear_benchmark :
    let μ : Measure (Fin 3) :=
      ((1 : ℝ≥0∞) / 3) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)
    let T : Fin 3 → ℝ := ![1, 2, 3]; let θ₀ : Fin 3 → ℝ := fun _ ↦ 4
    let h₀ : Fin 3 → ℝ := fun _ ↦ 10; let U : Fin 3 → ℝ := ![1, -2, 1]
    let Y : Fin 3 → ℝ := fun ω ↦ θ₀ ω * T ω + h₀ ω + U ω
    IsProbabilityMeasure μ ∧
    (∫ ω, dmlRobinsonScore Y θ₀ T (outcomeNuisance (⊥ : MeasurableSpace (Fin 3)) μ Y)
      (treatmentNuisance (⊥ : MeasurableSpace (Fin 3)) μ T) ω ∂μ = 0) := by
  intro μ T θ₀ h₀ U Y
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, FunLike.coe_add, Pi.add_apply, measure_univ, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)⟩
  have hint_eq : ∀ f : Fin 3 → ℝ, ∫ ω, f ω ∂μ = (f 0 + f 1 + f 2) / 3 := fun f ↦ by
    simp only [μ, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul]
    rw [integral_add_measure (Integrable.of_finite :
        Integrable f (Measure.dirac 0 + Measure.dirac 1)) Integrable.of_finite,
      integral_add_measure Integrable.of_finite Integrable.of_finite, integral_dirac,
      integral_dirac, integral_dirac]; ring
  have hcond_zero : ∀ f : Fin 3 → ℝ, (∫ ω, f ω ∂μ = 0) →
      μ[f | (⊥ : MeasurableSpace (Fin 3))] =ᵐ[μ] 0 := fun f hf ↦
    (ae_eq_condExp_of_forall_setIntegral_eq bot_le Integrable.of_finite
      (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ by
        rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl <;> simp [hf])
      aestronglyMeasurable_zero).symm
  exact ⟨hprob, (dml_neyman_orthogonal_score (⊥ : MeasurableSpace (Fin 3)) bot_le
    stronglyMeasurable_const stronglyMeasurable_const EventuallyEq.rfl
    (hcond_zero U (by rw [hint_eq]; norm_num [U])) (hcond_zero (U * T)
      (by rw [hint_eq]; norm_num [U, T])) Integrable.of_finite Integrable.of_finite
    Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite).2.2⟩

end DoubleMachineLearning

/-! ### 3. Second-Stage Skip-Zero Ensemble -/

section SkipZeroEnsemble

/-- Active model index set
$\mathcal{S} := \{k \in \mathrm{Fin}\, K : Y_k(0) - Y_k(J) > \varepsilon\}$. -/
noncomputable def activeCurveIndices {K : ℕ} (curves : Fin K → ℝ → ℝ) (J ε : ℝ) :
    Finset (Fin K) :=
  @Finset.filter (Fin K) (fun k ↦ ε < curves k 0 - curves k J) (Classical.decPred _) Finset.univ

theorem activeCurveIndices_def {K : ℕ} (curves : Fin K → ℝ → ℝ) (J ε : ℝ) :
    activeCurveIndices curves J ε = @Finset.filter (Fin K)
      (fun k ↦ ε < curves k 0 - curves k J) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] theorem mem_activeCurveIndices_iff {K : ℕ}
    (curves : Fin K → ℝ → ℝ) (J ε : ℝ) (k : Fin K) :
    k ∈ activeCurveIndices curves J ε ↔ ε < curves k 0 - curves k J := by
  classical
  rw [activeCurveIndices_def]
  convert Finset.mem_filter.trans (and_iff_right (Finset.mem_univ k))

/-- Skip-zero ensemble treatment-response curve with fallback to the full average. -/
noncomputable def skipZeroEnsemble {K : ℕ} (curves : Fin K → ℝ → ℝ) (J ε x : ℝ) : ℝ :=
  if (activeCurveIndices curves J ε).Nonempty then
    (∑ k ∈ activeCurveIndices curves J ε, curves k x) /
      ((activeCurveIndices curves J ε).card : ℝ)
  else (∑ k : Fin K, curves k x) / (K : ℝ)

theorem skipZeroEnsemble_def {K : ℕ} (curves : Fin K → ℝ → ℝ) (J ε x : ℝ) :
    skipZeroEnsemble curves J ε x = if (activeCurveIndices curves J ε).Nonempty then
      (∑ k ∈ activeCurveIndices curves J ε, curves k x) /
        ((activeCurveIndices curves J ε).card : ℝ)
    else (∑ k : Fin K, curves k x) / (K : ℝ) := by rfl

theorem skipZeroEnsemble_of_nonempty {K : ℕ} (curves : Fin K → ℝ → ℝ) (J ε x : ℝ)
    (hS : (activeCurveIndices curves J ε).Nonempty) :
    skipZeroEnsemble curves J ε x = (∑ k ∈ activeCurveIndices curves J ε, curves k x) /
      ((activeCurveIndices curves J ε).card : ℝ) := by
  rw [skipZeroEnsemble_def]; exact ite_eq_left hS

theorem skipZeroEnsemble_of_empty {K : ℕ} (curves : Fin K → ℝ → ℝ) (J ε x : ℝ)
    (hS : activeCurveIndices curves J ε = ∅) :
    skipZeroEnsemble curves J ε x = (∑ k : Fin K, curves k x) / (K : ℝ) := by
  rw [skipZeroEnsemble_def]; exact ite_eq_right (Finset.not_nonempty_iff_eq_empty.mpr hS)

private lemma skipZeroEnsemble_antitoneOn_set {K : ℕ} (curves : Fin K → ℝ → ℝ) (J ε : ℝ)
    (D : Set ℝ) (h_anti : ∀ k, AntitoneOn (curves k) D) :
    AntitoneOn (skipZeroEnsemble curves J ε) D := by
  intro x hx y hy hxy
  by_cases hS : (activeCurveIndices curves J ε).Nonempty
  · rw [skipZeroEnsemble_of_nonempty curves J ε x hS, skipZeroEnsemble_of_nonempty curves J ε y hS]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun k _ ↦ h_anti k hx hy hxy) (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    rw [skipZeroEnsemble_of_empty curves J ε x hS, skipZeroEnsemble_of_empty curves J ε y hS]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun k _ ↦ h_anti k hx hy hxy) (by positivity)

/-- Skip-zero ensembling preserves antitonicity on `Set.Icc 0 J`. -/
theorem skipZeroEnsemble_antitoneOn {K : ℕ} (curves : Fin K → ℝ → ℝ) (J ε : ℝ)
    (h_anti : ∀ k, AntitoneOn (curves k) (Set.Icc 0 J)) :
    AntitoneOn (skipZeroEnsemble curves J ε) (Set.Icc 0 J) :=
  skipZeroEnsemble_antitoneOn_set curves J ε (Set.Icc 0 J) h_anti

/-- Skip-zero ensembling preserves global antitonicity on `ℝ`. -/
theorem skipZeroEnsemble_antitone {K : ℕ} (curves : Fin K → ℝ → ℝ) (J ε : ℝ)
    (h_anti : ∀ k, Antitone (curves k)) : Antitone (skipZeroEnsemble curves J ε) :=
  antitoneOn_univ.mp
    (skipZeroEnsemble_antitoneOn_set curves J ε Set.univ fun k _ _ _ _ h ↦ h_anti k h)

private lemma finset_avg_bounds {ι : Type*} (T : Finset ι) (hT : T.Nonempty)
    (f : ι → ℝ) (lo hi : ℝ) (hlo : ∀ k ∈ T, lo ≤ f k) (hhi : ∀ k ∈ T, f k ≤ hi) :
    lo ≤ (∑ k ∈ T, f k) / (T.card : ℝ) ∧ (∑ k ∈ T, f k) / (T.card : ℝ) ≤ hi := by
  have hcard : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  refine ⟨(le_div_iff₀ hcard).mpr ?_, (div_le_iff₀ hcard).mpr ?_⟩
  · rw [mul_comm]; simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hlo
  · rw [mul_comm]; simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hhi

/-- Pointwise envelope bounds: for `0 < K`, `skipZeroEnsemble curves J ε x` lies between
`inf'` and `sup'` of `curves k x`. -/
theorem skipZeroEnsemble_bounds {K : ℕ} (curves : Fin K → ℝ → ℝ) (J ε : ℝ) (hK : 0 < K) (x : ℝ) :
    (Finset.univ : Finset (Fin K)).inf'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)) (fun k ↦ curves k x) ≤
      skipZeroEnsemble curves J ε x ∧
    skipZeroEnsemble curves J ε x ≤
    (Finset.univ : Finset (Fin K)).sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)) (fun k ↦ curves k x) := by
  let huniv : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)
  let lo := (Finset.univ : Finset (Fin K)).inf' huniv (fun k ↦ curves k x)
  let hi := (Finset.univ : Finset (Fin K)).sup' huniv (fun k ↦ curves k x)
  have hlo : ∀ k : Fin K, lo ≤ curves k x :=
    fun k ↦ Finset.inf'_le (fun k ↦ curves k x) (Finset.mem_univ k)
  have hhi : ∀ k : Fin K, curves k x ≤ hi :=
    fun k ↦ Finset.le_sup' (fun k ↦ curves k x) (Finset.mem_univ k)
  by_cases hS : (activeCurveIndices curves J ε).Nonempty
  · rw [skipZeroEnsemble_of_nonempty curves J ε x hS]
    exact finset_avg_bounds _ hS (fun k ↦ curves k x) lo hi (fun k _ ↦ hlo k) (fun k _ ↦ hhi k)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS; rw [skipZeroEnsemble_of_empty curves J ε x hS]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      finset_avg_bounds Finset.univ huniv (fun k ↦ curves k x) lo hi (fun k _ ↦ hlo k)
        (fun k _ ↦ hhi k)

/-- Strict treatment-range preservation whenever `activeCurveIndices curves J ε` is nonempty. -/
theorem skipZeroEnsemble_range_gt_of_nonempty {K : ℕ} (curves : Fin K → ℝ → ℝ) (J ε : ℝ)
    (hS : (activeCurveIndices curves J ε).Nonempty) :
    ε < skipZeroEnsemble curves J ε 0 - skipZeroEnsemble curves J ε J := by
  rw [skipZeroEnsemble_of_nonempty curves J ε 0 hS, skipZeroEnsemble_of_nonempty curves J ε J hS,
    ← sub_div, lt_div_iff₀ (Nat.cast_pos.mpr hS.card_pos)]
  have h_sum := Finset.sum_lt_sum_of_nonempty hS
    (fun k hk ↦ (mem_activeCurveIndices_iff curves J ε k).mp hk)
  rw [Finset.sum_sub_distrib] at h_sum
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using h_sum

/-- Nonnegative treatment range when every base curve satisfies `curves k J ≤ curves k 0`. -/
theorem skipZeroEnsemble_range_nonneg {K : ℕ} (curves : Fin K → ℝ → ℝ) (J ε : ℝ)
    (h_dec : ∀ k, curves k J ≤ curves k 0) :
    0 ≤ skipZeroEnsemble curves J ε 0 - skipZeroEnsemble curves J ε J := by
  by_cases hS : (activeCurveIndices curves J ε).Nonempty
  · rw [skipZeroEnsemble_of_nonempty curves J ε 0 hS,
      skipZeroEnsemble_of_nonempty curves J ε J hS, ← sub_div]
    exact div_nonneg (sub_nonneg.mpr (Finset.sum_le_sum fun k _ ↦ h_dec k)) (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    rw [skipZeroEnsemble_of_empty curves J ε 0 hS, skipZeroEnsemble_of_empty curves J ε J hS,
      ← sub_div]
    exact div_nonneg (sub_nonneg.mpr (Finset.sum_le_sum fun k _ ↦ h_dec k)) (by positivity)

/-- Four-model skip-zero benchmark: three flat trees (`100`) and one responsive tree
(`100 - x / 5`) over `J = 10` crews and `ε = 1`. -/
theorem skipZeroEnsemble_fourModel_benchmark :
    let curves : Fin 4 → ℝ → ℝ := fun k x ↦ if k.val < 3 then 100 else 100 - x / 5
    (∀ k, Antitone (curves k)) ∧ activeCurveIndices curves 10 1 = {3} ∧
    ((∑ k : Fin 4, curves k 0) / 4 - (∑ k : Fin 4, curves k 10) / 4 = (1 : ℝ) / 2) ∧
    (skipZeroEnsemble curves 10 1 0 - skipZeroEnsemble curves 10 1 10 = 2) := by
  intro curves
  have h_act : activeCurveIndices curves 10 1 = {3} := by
    ext k; rw [mem_activeCurveIndices_iff, Finset.mem_singleton]
    fin_cases k <;> simp only [Fin.isValue, Nat.reduceLT, ↓reduceIte, curves] <;> norm_num
  refine ⟨fun k x y hxy ↦ by dsimp only [curves]; split_ifs <;> linarith, h_act,
    by simp only [Fin.sum_univ_four]; norm_num [curves], ?_⟩
  have hS : (activeCurveIndices curves 10 1).Nonempty := ⟨3, by rw [h_act]; simp⟩
  rw [skipZeroEnsemble_of_nonempty curves 10 1 0 hS,
    skipZeroEnsemble_of_nonempty curves 10 1 10 hS, h_act]; norm_num [curves]

end SkipZeroEnsemble

/-! ### 4. Piecewise Uniform Area Grid and Simple Linear Fire Spread -/

section AreaGridAndLinearSpread

/-- Total number of unique grid points (`50 + 1981 + 49000 = 51031`). -/
@[expose] def areaGridBinCount : ℕ := 50 + 1981 + 49000

theorem areaGridBinCount_def : areaGridBinCount = 50 + 1981 + 49000 := by rfl
@[simp] theorem areaGridBinCount_eq : areaGridBinCount = 51031 := by rfl

/-- Integer-valued piecewise-uniform fire-area grid coordinates (in acres). -/
def areaGridPointNat (i : ℕ) : ℕ :=
  if i < 50 then 1 + 2 * i else if i < 2031 then 100 + 5 * (i - 50) else 10000 + 10 * (i - 2030)

theorem areaGridPointNat_def (i : ℕ) : areaGridPointNat i = if i < 50 then 1 + 2 * i
    else if i < 2031 then 100 + 5 * (i - 50) else 10000 + 10 * (i - 2030) := by rfl
@[simp] theorem areaGridPointNat_zero : areaGridPointNat 0 = 1 := by rfl
@[simp] theorem areaGridPointNat_max : areaGridPointNat 51030 = 500000 := by rfl

theorem areaGridPointNat_strictMono : StrictMono areaGridPointNat := by
  intro i j hij; rw [areaGridPointNat_def, areaGridPointNat_def]; split_ifs <;> omega

private lemma areaGridPointNat_succ_sub_le (i : ℕ) :
    areaGridPointNat (i + 1) - areaGridPointNat i ≤ 10 := by
  rw [areaGridPointNat_def, areaGridPointNat_def]; split_ifs <;> omega

/-- Real-valued piecewise-uniform fire-area grid `Fin 51031 → ℝ`. -/
def areaGridPoint (i : Fin areaGridBinCount) : ℝ := (areaGridPointNat i.val : ℝ)

theorem areaGridPoint_def (i : Fin areaGridBinCount) :
    areaGridPoint i = (areaGridPointNat i.val : ℝ) := by rfl
theorem areaGridPoint_strictMono : StrictMono areaGridPoint := by
  intro _ _ hij
  rw [areaGridPoint_def, areaGridPoint_def]
  exact Nat.cast_lt.mpr (areaGridPointNat_strictMono hij)
theorem areaGridPoint_injective : Function.Injective areaGridPoint :=
  areaGridPoint_strictMono.injective
theorem areaGridPoint_zero : areaGridPoint ⟨0, by decide⟩ = 1 := by
  rw [areaGridPoint_def, areaGridPointNat_zero, Nat.cast_one]
theorem areaGridPoint_max : areaGridPoint ⟨51030, by decide⟩ = 500000 := by
  rw [areaGridPoint_def, areaGridPointNat_max]
  norm_num

theorem areaGridPoint_mem_Icc (i : Fin areaGridBinCount) :
    areaGridPoint i ∈ Set.Icc (1 : ℝ) 500000 := by
  have hi_le : i ≤ (⟨51030, by decide⟩ : Fin areaGridBinCount) :=
    Fin.mk_le_mk.mpr (by have h := areaGridBinCount_eq; have hi := i.isLt; omega)
  exact ⟨by rw [← areaGridPoint_zero]; exact areaGridPoint_strictMono.monotone (Nat.zero_le _),
    by rw [← areaGridPoint_max]; exact areaGridPoint_strictMono.monotone hi_le⟩

private lemma areaGridPoint_step_aux {i d : ℕ} (hi : i + 1 < areaGridBinCount)
    (hnat : areaGridPointNat (i + 1) = areaGridPointNat i + d) :
    areaGridPoint ⟨i + 1, hi⟩ - areaGridPoint ⟨i, Nat.lt_of_succ_lt hi⟩ = (d : ℝ) := by
  rw [areaGridPoint_def, areaGridPoint_def]
  change (areaGridPointNat (i + 1) : ℝ) - (areaGridPointNat i : ℝ) = (d : ℝ)
  rw [hnat, Nat.cast_add]; ring

theorem areaGridPoint_step_band1 {i : ℕ} (hi : i + 1 < 50) :
    areaGridPoint ⟨i + 1, by have h := areaGridBinCount_eq; omega⟩ -
      areaGridPoint ⟨i, by have h := areaGridBinCount_eq; omega⟩ = 2 := by
  exact areaGridPoint_step_aux _
    (by rw [areaGridPointNat_def, areaGridPointNat_def]; split_ifs <;> omega)

theorem areaGridPoint_step_band2 {i : ℕ} (hi1 : 50 ≤ i) (hi2 : i + 1 < 2031) :
    areaGridPoint ⟨i + 1, by have h := areaGridBinCount_eq; omega⟩ -
      areaGridPoint ⟨i, by have h := areaGridBinCount_eq; omega⟩ = 5 := by
  exact areaGridPoint_step_aux _
    (by rw [areaGridPointNat_def, areaGridPointNat_def]; split_ifs <;> omega)

theorem areaGridPoint_step_band3 {i : ℕ} (hi1 : 2031 ≤ i) (hi2 : i + 1 < areaGridBinCount) :
    areaGridPoint ⟨i + 1, hi2⟩ - areaGridPoint ⟨i, Nat.lt_of_succ_lt hi2⟩ = 10 := by
  exact areaGridPoint_step_aux hi2
    (by rw [areaGridPointNat_def, areaGridPointNat_def]; split_ifs <;> omega)

/-- Ceiling projection onto a finite real grid `g : Fin N → ℝ` (`0 < N`). -/
noncomputable def gridCeil {N : ℕ} (g : Fin N → ℝ) (hN : 0 < N) (x : ℝ) : Fin N :=
  if hS : (@Finset.filter (Fin N) (fun i ↦ x ≤ g i) (Classical.decPred _) Finset.univ).Nonempty
  then (@Finset.filter (Fin N) (fun i ↦ x ≤ g i) (Classical.decPred _) Finset.univ).min' hS
  else ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩

theorem gridCeil_def {N : ℕ} (g : Fin N → ℝ) (hN : 0 < N) (x : ℝ) : gridCeil g hN x =
    if hS : (@Finset.filter (Fin N) (fun i ↦ x ≤ g i) (Classical.decPred _) Finset.univ).Nonempty
    then (@Finset.filter (Fin N) (fun i ↦ x ≤ g i) (Classical.decPred _) Finset.univ).min' hS
    else ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by rfl

theorem le_gridCeil {N : ℕ} {g : Fin N → ℝ} {hN : 0 < N} {x : ℝ}
    (hx : x ≤ g ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) : x ≤ g (gridCeil g hN x) := by
  classical
  let S := @Finset.filter (Fin N) (fun i ↦ x ≤ g i) (Classical.decPred _) Finset.univ
  have hS : S.Nonempty := ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  rw [show gridCeil g hN x = S.min' hS by rw [gridCeil_def]; exact dite_eq_left hS]
  exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2

theorem gridCeil_minimal {N : ℕ} {g : Fin N → ℝ} {hN : 0 < N} {x : ℝ} {j : Fin N}
    (hj : x ≤ g j) : gridCeil g hN x ≤ j := by
  classical
  let S := @Finset.filter (Fin N) (fun i ↦ x ≤ g i) (Classical.decPred _) Finset.univ
  have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  rw [show gridCeil g hN x = S.min' hS by rw [gridCeil_def]; exact dite_eq_left hS]
  exact Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

theorem gridCeil_le_iff {N : ℕ} {g : Fin N → ℝ} (hg : Monotone g) {hN : 0 < N}
    {x : ℝ} (hx : x ≤ g ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) (j : Fin N) :
    gridCeil g hN x ≤ j ↔ x ≤ g j :=
  ⟨fun h ↦ (le_gridCeil hx).trans (hg h), fun h ↦ gridCeil_minimal h⟩

theorem gridCeil_mono {N : ℕ} {g : Fin N → ℝ} {hN : 0 < N} {x y : ℝ} (hxy : x ≤ y) :
    gridCeil g hN x ≤ gridCeil g hN y := by
  classical
  let Sy := @Finset.filter (Fin N) (fun i ↦ y ≤ g i) (Classical.decPred _) Finset.univ
  by_cases hSy : Sy.Nonempty
  · have hy_ceil : y ≤ g (gridCeil g hN y) := by
      rw [show gridCeil g hN y = Sy.min' hSy by rw [gridCeil_def]; exact dite_eq_left hSy]
      exact (Finset.mem_filter.mp (Finset.min'_mem Sy hSy)).2
    exact gridCeil_minimal (hxy.trans hy_ceil)
  · rw [show gridCeil g hN y = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ by
      rw [gridCeil_def]; exact dite_eq_right hSy]
    exact Nat.le_sub_one_of_lt (gridCeil g hN x).isLt

@[simp] theorem gridCeil_gridPoint {N : ℕ} {g : Fin N → ℝ} (hg : StrictMono g)
    {hN : 0 < N} (j : Fin N) : gridCeil g hN (g j) = j :=
  le_antisymm (gridCeil_minimal le_rfl)
    (hg.le_iff_le.mp (le_gridCeil (hg.monotone (Nat.le_sub_one_of_lt j.isLt))))

private lemma areaGridCeil_sub_le_aux {x : ℝ} (hx1 : 1 ≤ x) (idx : Fin areaGridBinCount)
    (hmin : ∀ j : Fin areaGridBinCount, j < idx → areaGridPoint j < x) :
    areaGridPoint idx - x ≤ 10 := by
  rcases Nat.eq_zero_or_pos idx.val with h0 | hpos
  · rw [show idx = ⟨0, by decide⟩ from Fin.ext h0, areaGridPoint_zero]
    linarith only [hx1]
  · have hidx_lt : idx.val < 51031 := areaGridBinCount_eq ▸ idx.isLt
    let prev : Fin areaGridBinCount := ⟨idx.val - 1, by omega⟩
    have hprev_lt_x : areaGridPoint prev < x := hmin prev (Nat.sub_lt hpos Nat.one_pos)
    have hnat : areaGridPointNat idx.val ≤ areaGridPointNat (idx.val - 1) + 10 := by
      have hs := areaGridPointNat_succ_sub_le (idx.val - 1)
      have heq : areaGridPointNat idx.val = areaGridPointNat ((idx.val - 1) + 1) :=
        congrArg areaGridPointNat (Nat.sub_add_cancel hpos).symm
      omega
    have hstep : areaGridPoint idx ≤ areaGridPoint prev + 10 := by
      rw [areaGridPoint_def, areaGridPoint_def]
      change (areaGridPointNat idx.val : ℝ) ≤ (areaGridPointNat (idx.val - 1) : ℝ) + 10
      exact_mod_cast hnat
    linarith only [hstep, hprev_lt_x]

/-- Quantization error bound for `areaGridPoint`: for `x ∈ [1, 500000]`, the ceiling grid
value satisfies `0 ≤ areaGridPoint (gridCeil areaGridPoint _ x) - x ≤ 10`. -/
theorem areaGridCeil_sub_le {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 500000) :
    0 ≤ areaGridPoint (gridCeil areaGridPoint (by decide) x) - x ∧
      areaGridPoint (gridCeil areaGridPoint (by decide) x) - x ≤ 10 := by
  have hmax : x ≤ areaGridPoint ⟨areaGridBinCount - 1, Nat.sub_lt (by decide) Nat.one_pos⟩ := by
    rw [show (⟨areaGridBinCount - 1, Nat.sub_lt (by decide) Nat.one_pos⟩ :
        Fin areaGridBinCount) = ⟨51030, by decide⟩ from
      Fin.ext (by simp only [areaGridBinCount_eq]), areaGridPoint_max]
    exact hx2
  refine ⟨sub_nonneg.mpr (le_gridCeil hmax), ?_⟩
  refine areaGridCeil_sub_le_aux hx1 (gridCeil areaGridPoint (by decide) x) fun j hj ↦ ?_
  by_contra hle
  push Not at hle
  exact hj.not_ge (gridCeil_minimal hle)

/-- Parameters of the discrete-time linear fire spread optimization model. -/
structure LinearFireSpread where
  /-- Planning horizon `T` (number of time steps). -/
  horizon : ℕ
  /-- Initial active fire perimeter `P = p_1`. -/
  initPerim : ℝ
  /-- Unsuppressed perimeter growth ratio `R_t` at period `t`. -/
  growthRatio : Fin horizon → ℝ
  /-- Per-crew perimeter suppression effectiveness `E_t` at period `t`. -/
  effectiveness : Fin horizon → ℝ

/-- Feasibility predicate for a trajectory `(s, ℓ, p, a)` in `LinearFireSpread`. -/
def IsLinearSpreadFeasible (spread : LinearFireSpread)
    (s : Fin spread.horizon → ℕ) (ℓ : Fin spread.horizon → ℝ)
    (p a : Fin (spread.horizon + 1) → ℝ) : Prop :=
  (∀ t : Fin spread.horizon, ℓ t ≤ spread.effectiveness t * (s t : ℝ)) ∧
  (∀ t : Fin spread.horizon,
    spread.growthRatio t * (p t.castSucc - ℓ t / 2) - ℓ t / 2 ≤ p t.succ) ∧
  (∀ t : Fin (spread.horizon + 1), 0 ≤ p t) ∧ p 0 = spread.initPerim ∧
  (∀ t : Fin spread.horizon, a t.castSucc + (p t.castSucc + p t.succ) / 2 ≤ a t.succ) ∧ 0 ≤ a 0

theorem isLinearSpreadFeasible_def (spread : LinearFireSpread) (s : Fin spread.horizon → ℕ)
    (ℓ : Fin spread.horizon → ℝ) (p a : Fin (spread.horizon + 1) → ℝ) :
    IsLinearSpreadFeasible spread s ℓ p a = ((∀ t : Fin spread.horizon,
      ℓ t ≤ spread.effectiveness t * (s t : ℝ)) ∧ (∀ t : Fin spread.horizon,
        spread.growthRatio t * (p t.castSucc - ℓ t / 2) - ℓ t / 2 ≤ p t.succ) ∧
      (∀ t : Fin (spread.horizon + 1), 0 ≤ p t) ∧ p 0 = spread.initPerim ∧
      (∀ t : Fin spread.horizon, a t.castSucc + (p t.castSucc + p t.succ) / 2 ≤ a t.succ) ∧
      0 ≤ a 0) := by rfl

@[grind =] theorem isLinearSpreadFeasible_iff (spread : LinearFireSpread)
    (s : Fin spread.horizon → ℕ) (ℓ : Fin spread.horizon → ℝ) (p a : Fin (spread.horizon + 1) → ℝ) :
    IsLinearSpreadFeasible spread s ℓ p a ↔ ((∀ t : Fin spread.horizon,
      ℓ t ≤ spread.effectiveness t * (s t : ℝ)) ∧ (∀ t : Fin spread.horizon,
        spread.growthRatio t * (p t.castSucc - ℓ t / 2) - ℓ t / 2 ≤ p t.succ) ∧
      (∀ t : Fin (spread.horizon + 1), 0 ≤ p t) ∧ p 0 = spread.initPerim ∧
      (∀ t : Fin spread.horizon, a t.castSucc + (p t.castSucc + p t.succ) / 2 ≤ a t.succ) ∧
      0 ≤ a 0) := by exact Iff.rfl

/-- Tight perimeter suppression `E t * s t`. -/
def linearSpreadMaxSuppression (spread : LinearFireSpread)
    (s : Fin spread.horizon → ℕ) (t : Fin spread.horizon) : ℝ :=
  spread.effectiveness t * (s t : ℝ)

theorem linearSpreadMaxSuppression_def (spread : LinearFireSpread)
    (s : Fin spread.horizon → ℕ) (t : Fin spread.horizon) :
    linearSpreadMaxSuppression spread s t = spread.effectiveness t * (s t : ℝ) := by rfl
@[grind =] theorem linearSpreadMaxSuppression_apply (spread : LinearFireSpread)
    (s : Fin spread.horizon → ℕ) (t : Fin spread.horizon) :
    linearSpreadMaxSuppression spread s t = spread.effectiveness t * (s t : ℝ) := by rfl

/-- Tight minimum perimeter trajectory `p_{t+1} = max 0 (R_t p_t - ((R_t + 1) / 2) E_t s_t)`. -/
noncomputable def linearSpreadMinPerim (spread : LinearFireSpread)
    (s : Fin spread.horizon → ℕ) (t : Fin (spread.horizon + 1)) : ℝ :=
  Nat.rec spread.initPerim (fun k pk ↦ if hk : k < spread.horizon then
    max 0 (spread.growthRatio ⟨k, hk⟩ * pk - ((spread.growthRatio ⟨k, hk⟩ + 1) / 2) *
      spread.effectiveness ⟨k, hk⟩ * (s ⟨k, hk⟩ : ℝ)) else 0) t.val

theorem linearSpreadMinPerim_def (spread : LinearFireSpread)
    (s : Fin spread.horizon → ℕ) (t : Fin (spread.horizon + 1)) :
    linearSpreadMinPerim spread s t = Nat.rec spread.initPerim (fun k pk ↦
      if hk : k < spread.horizon then max 0 (spread.growthRatio ⟨k, hk⟩ * pk -
        ((spread.growthRatio ⟨k, hk⟩ + 1) / 2) * spread.effectiveness ⟨k, hk⟩ *
          (s ⟨k, hk⟩ : ℝ)) else 0) t.val := by rfl

@[simp] theorem linearSpreadMinPerim_zero (spread : LinearFireSpread)
    (s : Fin spread.horizon → ℕ) : linearSpreadMinPerim spread s 0 = spread.initPerim := by rfl

@[simp] theorem linearSpreadMinPerim_succ (spread : LinearFireSpread)
    (s : Fin spread.horizon → ℕ) (t : Fin spread.horizon) :
    linearSpreadMinPerim spread s t.succ =
      max 0 (spread.growthRatio t * linearSpreadMinPerim spread s t.castSucc -
        ((spread.growthRatio t + 1) / 2) * spread.effectiveness t * (s t : ℝ)) :=
  show linearSpreadMinPerim spread s t.succ = _ from by
    dsimp only [linearSpreadMinPerim, Fin.val_succ, Fin.val_castSucc]; rw [dite_eq_left t.isLt]

/-- Tight minimum cumulative burned area trajectory `a_{t+1} = a_t + (p_t + p_{t+1}) / 2`. -/
noncomputable def linearSpreadMinArea (spread : LinearFireSpread)
    (s : Fin spread.horizon → ℕ) (t : Fin (spread.horizon + 1)) : ℝ :=
  Nat.rec (0 : ℝ) (fun k ak ↦ if hk : k < spread.horizon then
    ak + (linearSpreadMinPerim spread s ⟨k, Nat.lt_succ_of_lt hk⟩ +
      linearSpreadMinPerim spread s ⟨k + 1, Nat.succ_lt_succ hk⟩) / 2 else 0) t.val

theorem linearSpreadMinArea_def (spread : LinearFireSpread)
    (s : Fin spread.horizon → ℕ) (t : Fin (spread.horizon + 1)) :
    linearSpreadMinArea spread s t = Nat.rec (0 : ℝ) (fun k ak ↦
      if hk : k < spread.horizon then
        ak + (linearSpreadMinPerim spread s ⟨k, Nat.lt_succ_of_lt hk⟩ +
          linearSpreadMinPerim spread s ⟨k + 1, Nat.succ_lt_succ hk⟩) / 2 else 0) t.val :=
  by rfl

@[simp] theorem linearSpreadMinArea_zero (spread : LinearFireSpread)
    (s : Fin spread.horizon → ℕ) : linearSpreadMinArea spread s 0 = 0 := by rfl

@[simp] theorem linearSpreadMinArea_succ (spread : LinearFireSpread)
    (s : Fin spread.horizon → ℕ) (t : Fin spread.horizon) :
    linearSpreadMinArea spread s t.succ = linearSpreadMinArea spread s t.castSucc +
      (linearSpreadMinPerim spread s t.castSucc + linearSpreadMinPerim spread s t.succ) / 2 :=
  show linearSpreadMinArea spread s t.succ = _ from by
    dsimp only [linearSpreadMinArea, Fin.val_succ, Fin.val_castSucc]; rw [dite_eq_left t.isLt]; rfl

theorem linearSpreadMin_feasible (spread : LinearFireSpread)
    (hP : 0 ≤ spread.initPerim) (s : Fin spread.horizon → ℕ) :
    IsLinearSpreadFeasible spread s (linearSpreadMaxSuppression spread s)
      (linearSpreadMinPerim spread s) (linearSpreadMinArea spread s) := by
  refine ⟨fun t ↦ le_rfl, fun t ↦ ?_, fun t ↦ ?_, rfl, fun t ↦ ?_, ?_⟩
  · rw [linearSpreadMinPerim_succ, linearSpreadMaxSuppression_apply, show spread.growthRatio t *
        (linearSpreadMinPerim spread s t.castSucc - spread.effectiveness t * (s t : ℝ) / 2) -
        spread.effectiveness t * (s t : ℝ) / 2 = spread.growthRatio t *
        linearSpreadMinPerim spread s t.castSucc -
        ((spread.growthRatio t + 1) / 2) * spread.effectiveness t * (s t : ℝ) by ring]
    exact le_max_right 0 _
  · induction t using Fin.induction with
    | zero => rw [linearSpreadMinPerim_zero]; exact hP
    | succ t _ => rw [linearSpreadMinPerim_succ]; exact le_max_left 0 _
  · rw [linearSpreadMinArea_succ]
  · rw [linearSpreadMinArea_zero]

theorem linearSpreadMinPerim_le (spread : LinearFireSpread)
    (hR : ∀ t, 0 ≤ spread.growthRatio t)
    {s : Fin spread.horizon → ℕ} {ℓ : Fin spread.horizon → ℝ}
    {p a : Fin (spread.horizon + 1) → ℝ}
    (hfeas : IsLinearSpreadFeasible spread s ℓ p a) (t : Fin (spread.horizon + 1)) :
    linearSpreadMinPerim spread s t ≤ p t := by
  obtain ⟨hsupp, hgrow, hnonneg, hp0, -, -⟩ := hfeas
  induction t using Fin.induction with
  | zero => rw [linearSpreadMinPerim_zero, hp0]
  | succ t ih =>
    rw [linearSpreadMinPerim_succ]; refine max_le (hnonneg t.succ) ?_
    have h1 := mul_le_mul_of_nonneg_left ih (hR t)
    have h2 := mul_le_mul_of_nonneg_left (hsupp t)
      (by linarith [hR t] : 0 ≤ (spread.growthRatio t + 1) / 2)
    have h3 := hgrow t; linarith

theorem linearSpreadMinArea_le (spread : LinearFireSpread)
    (hR : ∀ t, 0 ≤ spread.growthRatio t)
    {s : Fin spread.horizon → ℕ} {ℓ : Fin spread.horizon → ℝ}
    {p a : Fin (spread.horizon + 1) → ℝ}
    (hfeas : IsLinearSpreadFeasible spread s ℓ p a) (t : Fin (spread.horizon + 1)) :
    linearSpreadMinArea spread s t ≤ a t := by
  have hp_le := linearSpreadMinPerim_le spread hR hfeas; obtain ⟨-, -, -, -, harea, ha0⟩ := hfeas
  induction t using Fin.induction with
  | zero => rw [linearSpreadMinArea_zero]; exact ha0
  | succ t ih =>
    rw [linearSpreadMinArea_succ]
    have h_step := harea t; have hp1 := hp_le t.castSucc; have hp2 := hp_le t.succ; linarith

theorem linearSpreadMinArea_terminal_le (spread : LinearFireSpread)
    (hR : ∀ t, 0 ≤ spread.growthRatio t)
    {s : Fin spread.horizon → ℕ} {ℓ : Fin spread.horizon → ℝ}
    {p a : Fin (spread.horizon + 1) → ℝ}
    (hfeas : IsLinearSpreadFeasible spread s ℓ p a) :
    linearSpreadMinArea spread s ⟨spread.horizon, Nat.lt_succ_self _⟩ ≤
      a ⟨spread.horizon, Nat.lt_succ_self _⟩ :=
  linearSpreadMinArea_le spread hR hfeas ⟨spread.horizon, Nat.lt_succ_self _⟩

/-- Crew schedule obtained by shifting one crew from period `t₂` to an earlier period `t₁`. -/
def shiftCrewEarlier {T : ℕ} (s : Fin T → ℕ) (t₁ t₂ : Fin T) (t : Fin T) : ℕ :=
  if t = t₁ then s t + 1 else if t = t₂ then s t - 1 else s t

theorem shiftCrewEarlier_def {T : ℕ} (s : Fin T → ℕ) (t₁ t₂ t : Fin T) :
    shiftCrewEarlier s t₁ t₂ t =
      if t = t₁ then s t + 1 else if t = t₂ then s t - 1 else s t := by rfl
@[grind =] theorem shiftCrewEarlier_apply {T : ℕ} (s : Fin T → ℕ) (t₁ t₂ t : Fin T) :
    shiftCrewEarlier s t₁ t₂ t =
      if t = t₁ then s t + 1 else if t = t₂ then s t - 1 else s t := by rfl

/-- Shifting one crew from `t₂` to `t₁ < t₂` (with `1 ≤ s t₂`) conserves total crew-days. -/
theorem shiftCrewEarlier_sum {T : ℕ} {s : Fin T → ℕ} {t₁ t₂ : Fin T}
    (ht : t₁ < t₂) (hs : 1 ≤ s t₂) :
    ∑ t : Fin T, shiftCrewEarlier s t₁ t₂ t = ∑ t : Fin T, s t := by
  have h_eq : ∀ t : Fin T, shiftCrewEarlier s t₁ t₂ t + (if t = t₂ then 1 else 0) =
      s t + (if t = t₁ then 1 else 0) := fun t ↦ by
    rw [shiftCrewEarlier_apply]; by_cases h1 : t = t₁
    · subst h1; simp only [↓reduceIte, ht.ne]
    · by_cases h2 : t = t₂
      · subst h2; simp only [h1, ↓reduceIte]; omega
      · simp only [h1, h2, ↓reduceIte]
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin T)) = Finset.univ)
    (fun t _ ↦ h_eq t)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum; omega

private lemma max_zero_sub_mono {R p' p b' b : ℝ} (hR : 0 ≤ R) (hp : p' ≤ p) (hb : b ≤ b') :
    max 0 (R * p' - b') ≤ max 0 (R * p - b) := by
  refine max_le (le_max_left 0 _) ?_
  have hmul : R * p' ≤ R * p := mul_le_mul_of_nonneg_left hp hR
  linarith [le_max_right (0 : ℝ) (R * p - b)]

private lemma linearSpread_deferral_perim_invariant
    (spread : LinearFireSpread) {R E : ℝ}
    (hR_eq : ∀ t, spread.growthRatio t = R) (hE_eq : ∀ t, spread.effectiveness t = E)
    (hR : 1 ≤ R) (hE : 0 ≤ E) (s : Fin spread.horizon → ℕ) {t₁ t₂ : Fin spread.horizon}
    (ht : t₁ < t₂) (hs : 1 ≤ s t₂) :
    ∀ k : ℕ, (hk : k ≤ spread.horizon) →
      let s' := shiftCrewEarlier s t₁ t₂
      let p := linearSpreadMinPerim spread s
      let p' := linearSpreadMinPerim spread s'
      let c := ((R + 1) / 2) * E
      (k ≤ t₁.val → p' ⟨k, Nat.lt_succ_of_le hk⟩ = p ⟨k, Nat.lt_succ_of_le hk⟩) ∧
      (t₁.val < k → k ≤ t₂.val →
        p' ⟨k, Nat.lt_succ_of_le hk⟩ ≤ p ⟨k, Nat.lt_succ_of_le hk⟩ ∧
        (p' ⟨k, Nat.lt_succ_of_le hk⟩ = 0 ∨
          p' ⟨k, Nat.lt_succ_of_le hk⟩ ≤
            p ⟨k, Nat.lt_succ_of_le hk⟩ - R ^ (k - t₁.val - 1) * c)) ∧
      (t₂.val < k → p' ⟨k, Nat.lt_succ_of_le hk⟩ ≤ p ⟨k, Nat.lt_succ_of_le hk⟩) := by
  intro k hk; dsimp only
  set s' := shiftCrewEarlier s t₁ t₂; set p := linearSpreadMinPerim spread s
  set p' := linearSpreadMinPerim spread s'; set c := ((R + 1) / 2) * E
  have hc_nonneg : 0 ≤ c := mul_nonneg (by linarith) hE; have hR_nonneg : 0 ≤ R := by linarith
  induction k with
  | zero =>
    refine ⟨fun _ ↦ rfl, fun hlt _ ↦ (Nat.not_lt_zero _ hlt).elim,
      fun hlt ↦ (Nat.not_lt_zero _ hlt).elim⟩
  | succ k ih =>
    have hk_le : k ≤ spread.horizon := Nat.le_of_succ_le hk
    have hk_lt : k < spread.horizon + 1 := Nat.lt_succ_of_le hk_le
    have hk1_lt : k + 1 < spread.horizon + 1 := Nat.lt_succ_of_le hk
    obtain ⟨ih_le, ih_mid, ih_gt⟩ := ih hk_le; let tk : Fin spread.horizon := ⟨k, hk⟩
    have hp_step : ∀ q : Fin spread.horizon → ℕ, linearSpreadMinPerim spread q ⟨k + 1, hk1_lt⟩ =
        max 0 (R * linearSpreadMinPerim spread q ⟨k, hk_lt⟩ - c * (q tk : ℝ)) := fun q ↦ by
      rw [show ⟨k + 1, hk1_lt⟩ = tk.succ from rfl, show ⟨k, hk_lt⟩ = tk.castSucc from rfl,
        linearSpreadMinPerim_succ, hR_eq tk, hE_eq tk]
    have hp'_succ : p' ⟨k + 1, hk1_lt⟩ = max 0 (R * p' ⟨k, hk_lt⟩ - c * (s' tk : ℝ)) := hp_step s'
    have hp_succ : p ⟨k + 1, hk1_lt⟩ = max 0 (R * p ⟨k, hk_lt⟩ - c * (s tk : ℝ)) := hp_step s
    have h_off : k ≠ t₁.val → k ≠ t₂.val → s' tk = s tk := fun h1 h2 ↦ by
      have hne1 : tk ≠ t₁ := Fin.ext_iff.not.mpr h1; have hne2 : tk ≠ t₂ := Fin.ext_iff.not.mpr h2
      simp only [s', shiftCrewEarlier_apply, hne1, hne2, ↓reduceIte]
    have _ht12 : t₁.val < t₂.val := ht; refine ⟨fun hk1 ↦ ?_, fun hk1 hk2 ↦ ?_, fun hk2 ↦ ?_⟩
    · rw [hp'_succ, hp_succ, ih_le (by omega), h_off (by omega) (by omega)]
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk1) with hk_eq | hk_lt'
      · have hs'_eq : (s' tk : ℝ) = (s tk : ℝ) + 1 := by simp only [s', shiftCrewEarlier_apply,
          show tk = t₁ from Fin.ext hk_eq.symm, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        rw [hp'_succ, hp_succ, ih_le (by omega), hs'_eq, show k + 1 - t₁.val - 1 = 0 by omega,
          pow_zero, one_mul]; refine ⟨max_zero_sub_mono hR_nonneg le_rfl (by nlinarith), ?_⟩
        by_cases hpos : 0 ≤ R * p ⟨k, hk_lt⟩ - c * ((s tk : ℝ) + 1)
        · right; rw [max_eq_right hpos]
          linarith [le_max_right (0 : ℝ) (R * p ⟨k, hk_lt⟩ - c * (s tk : ℝ))]
        · left; exact max_eq_left (le_of_not_ge hpos)
      · obtain ⟨ih_le', ih_disj⟩ := ih_mid hk_lt' (by omega)
        rw [hp'_succ, hp_succ, h_off (by omega) (by omega)]
        refine ⟨max_zero_sub_mono hR_nonneg ih_le' le_rfl, ?_⟩
        rcases ih_disj with hp'_zero | hp'_bound
        · left; rw [hp'_zero, mul_zero, zero_sub, max_eq_left]
          exact neg_nonpos.mpr (mul_nonneg hc_nonneg (Nat.cast_nonneg _))
        · by_cases hpos : 0 ≤ R * p' ⟨k, hk_lt⟩ - c * (s tk : ℝ)
          · right; rw [max_eq_right hpos]
            have hmul := mul_le_mul_of_nonneg_left hp'_bound hR_nonneg
            rw [show k + 1 - t₁.val - 1 = (k - t₁.val - 1) + 1 by omega, pow_succ']
            linarith [le_max_right (0 : ℝ) (R * p ⟨k, hk_lt⟩ - c * (s tk : ℝ))]
          · left; exact max_eq_left (le_of_not_ge hpos)
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk2) with hk_eq | hk_lt'
      · obtain ⟨-, ih_disj⟩ := ih_mid (by omega) (by omega)
        rw [hp'_succ, hp_succ, show tk = t₂ from Fin.ext hk_eq.symm]
        have hs'_eq : (s' t₂ : ℝ) = (s t₂ : ℝ) - 1 := by simp only [s', shiftCrewEarlier_apply,
          ht.ne', ↓reduceIte, Nat.cast_sub hs, Nat.cast_one]
        rw [hs'_eq]; refine max_le (le_max_left 0 _) ?_
        rcases ih_disj with hp'_zero | hp'_bound
        · rw [hp'_zero, mul_zero, zero_sub]; have hs1 : (0 : ℝ) ≤ (s t₂ : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (s t₂ : ℝ) := by exact_mod_cast hs
            linarith
          exact (neg_nonpos.mpr (mul_nonneg hc_nonneg hs1)).trans (le_max_left 0 _)
        · have hmul := mul_le_mul_of_nonneg_left hp'_bound hR_nonneg
          have h_pow_eq : R * (R ^ (k - t₁.val - 1) * c) = R ^ (k - t₁.val) * c := by
            rw [← mul_assoc, mul_comm R (R ^ _), ← pow_succ,
              show (k - t₁.val - 1) + 1 = k - t₁.val by omega]
          have h_diff_nonneg : 0 ≤ (R ^ (k - t₁.val) - 1) * c :=
            mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hR)) hc_nonneg
          linarith [le_max_right (0 : ℝ) (R * p ⟨k, hk_lt⟩ - c * (s t₂ : ℝ))]
      · rw [hp'_succ, hp_succ, h_off (by omega) (by omega)]
        exact max_zero_sub_mono hR_nonneg (ih_gt hk_lt') le_rfl

/-- **Deferral Monotonicity**: when `spread` has constant growth ratio `R ≥ 1` and constant
effectiveness `E ≥ 0`, shifting one crew from `t₂` to `t₁ < t₂` (`1 ≤ s t₂`) decreases (or keeps
equal) `linearSpreadMinPerim` and `linearSpreadMinArea` at every step. -/
theorem linearSpread_deferral_monotone (spread : LinearFireSpread) {R E : ℝ}
    (hR_eq : ∀ t, spread.growthRatio t = R) (hE_eq : ∀ t, spread.effectiveness t = E)
    (hR : 1 ≤ R) (hE : 0 ≤ E) (s : Fin spread.horizon → ℕ) {t₁ t₂ : Fin spread.horizon}
    (ht : t₁ < t₂) (hs : 1 ≤ s t₂) :
    (∀ t : Fin (spread.horizon + 1),
      linearSpreadMinPerim spread (shiftCrewEarlier s t₁ t₂) t ≤
        linearSpreadMinPerim spread s t) ∧
    (∀ t : Fin (spread.horizon + 1),
      linearSpreadMinArea spread (shiftCrewEarlier s t₁ t₂) t ≤
        linearSpreadMinArea spread s t) := by
  have hinv := linearSpread_deferral_perim_invariant spread hR_eq hE_eq hR hE s ht hs
  have hp_le : ∀ t : Fin (spread.horizon + 1), linearSpreadMinPerim spread
      (shiftCrewEarlier s t₁ t₂) t ≤ linearSpreadMinPerim spread s t := fun t ↦ by
    obtain ⟨h1, h2, h3⟩ := hinv t.val (Nat.lt_succ_iff.mp t.isLt)
    rcases le_or_gt t.val t₁.val with ht1 | ht1
    · exact (h1 ht1).le
    · rcases le_or_gt t.val t₂.val with ht2 | ht2
      · exact (h2 ht1 ht2).1
      exact h3 ht2
  refine ⟨hp_le, fun t ↦ ?_⟩
  induction t using Fin.induction with
  | zero => rw [linearSpreadMinArea_zero, linearSpreadMinArea_zero]
  | succ t ih =>
    rw [linearSpreadMinArea_succ, linearSpreadMinArea_succ]
    have hp1 := hp_le t.castSucc; have hp2 := hp_le t.succ; linarith

/-- Quantitative perimeter reduction under early crew shifting when perimeters remain strictly
positive on `(t₁, t₂]`. -/
theorem linearSpread_deferral_strict_pos (spread : LinearFireSpread) {R E : ℝ}
    (hR_eq : ∀ t, spread.growthRatio t = R) (hE_eq : ∀ t, spread.effectiveness t = E)
    (hR : 1 ≤ R) (hE : 0 ≤ E) (s : Fin spread.horizon → ℕ) {t₁ t₂ : Fin spread.horizon}
    (ht : t₁ < t₂) (hs : 1 ≤ s t₂)
    (t : Fin (spread.horizon + 1)) (ht1 : t₁.val < t.val) (ht2 : t.val ≤ t₂.val)
    (hpos : 0 < linearSpreadMinPerim spread (shiftCrewEarlier s t₁ t₂) t) :
    linearSpreadMinPerim spread (shiftCrewEarlier s t₁ t₂) t ≤
      linearSpreadMinPerim spread s t - R ^ (t.val - t₁.val - 1) * (((R + 1) / 2) * E) := by
  obtain ⟨-, hmid, -⟩ := linearSpread_deferral_perim_invariant spread hR_eq hE_eq hR hE s ht hs
    t.val (Nat.lt_succ_iff.mp t.isLt)
  rcases (hmid ht1 ht2).2 with hzero | hbound
  · exact absurd hzero hpos.ne'
  exact hbound

/-- Concrete benchmark instantiation of `LinearFireSpread`: 2-period horizon with `initPerim = 10`,
`growthRatio = 2`, `effectiveness = 2`, showing that shifting one crew earlier strictly reduces
terminal burned area from `43.5` to `39`. -/
theorem linearSpread_benchmark_example :
    let spread : LinearFireSpread := ⟨2, 10, fun _ ↦ 2, fun _ ↦ 2⟩
    let s : Fin 2 → ℕ := ![0, 1]; let s' := shiftCrewEarlier s 0 1
    IsLinearSpreadFeasible spread s (linearSpreadMaxSuppression spread s)
      (linearSpreadMinPerim spread s) (linearSpreadMinArea spread s) ∧
    IsLinearSpreadFeasible spread s' (linearSpreadMaxSuppression spread s')
      (linearSpreadMinPerim spread s') (linearSpreadMinArea spread s') ∧
    (∑ t : Fin 2, s' t = ∑ t : Fin 2, s t) ∧
    linearSpreadMinArea spread s' ⟨2, Nat.lt_succ_self 2⟩ <
      linearSpreadMinArea spread s ⟨2, Nat.lt_succ_self 2⟩ := by
  intro spread s s'
  have hp1 : linearSpreadMinPerim spread s (0 : Fin 2).succ = 20 := by
    rw [linearSpreadMinPerim_succ, Fin.castSucc_zero, linearSpreadMinPerim_zero]
    simp only [spread, show s 0 = 0 from rfl, CharP.cast_eq_zero, mul_zero, sub_zero]; norm_num
  have hp2 : linearSpreadMinPerim spread s (1 : Fin 2).succ = 37 := by
    rw [linearSpreadMinPerim_succ, show linearSpreadMinPerim spread s (1 : Fin 2).castSucc = 20
      from hp1]; simp only [spread, show s 1 = 1 from rfl, Nat.cast_one, mul_one]; norm_num
  have hp'1 : linearSpreadMinPerim spread s' (0 : Fin 2).succ = 17 := by
    rw [linearSpreadMinPerim_succ, Fin.castSucc_zero, linearSpreadMinPerim_zero]
    simp only [spread, show s' 0 = 1 from rfl, Nat.cast_one, mul_one]; norm_num
  have hp'2 : linearSpreadMinPerim spread s' (1 : Fin 2).succ = 34 := by
    rw [linearSpreadMinPerim_succ, show linearSpreadMinPerim spread s' (1 : Fin 2).castSucc = 17
      from hp'1]; simp only [spread, show s' 1 = 0 from rfl, CharP.cast_eq_zero, mul_zero, sub_zero]
    norm_num
  refine ⟨linearSpreadMin_feasible spread (by norm_num) s, linearSpreadMin_feasible spread
    (by norm_num) s', shiftCrewEarlier_sum (by decide : (0 : Fin 2) < 1)
    (by decide : 1 ≤ s 1), ?_⟩; change linearSpreadMinArea spread s' (1 : Fin 2).succ <
    linearSpreadMinArea spread s (1 : Fin 2).succ
  rw [linearSpreadMinArea_succ, linearSpreadMinArea_succ, show linearSpreadMinArea spread s'
      (1 : Fin 2).castSucc = linearSpreadMinArea spread s' (0 : Fin 2).succ from rfl,
    show linearSpreadMinArea spread s (1 : Fin 2).castSucc = linearSpreadMinArea spread s
      (0 : Fin 2).succ from rfl, linearSpreadMinArea_succ, linearSpreadMinArea_succ,
    show linearSpreadMinPerim spread s' (1 : Fin 2).castSucc = 17 from hp'1,
    show linearSpreadMinPerim spread s (1 : Fin 2).castSucc = 20 from hp1, hp'1, hp1, hp'2, hp2]
  change (0 : ℝ) + (10 + 17) / 2 + (17 + 34) / 2 < 0 + (10 + 20) / 2 + (20 + 37) / 2; norm_num

end AreaGridAndLinearSpread

end Papers.arxiv_2605_04510
