module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Tobias J. Oechtering,
   Mikael Skoglund, "Generalizing the Fano inequality further", arXiv:2601.12027 (v1),
   https://arxiv.org/abs/2601.12027. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_12027.Defs

import Papers.arxiv_2601_12027.BoundedTransformFano

/-!
# Bayesian Conditional Value-at-Risk Lower Bounds via Generalized Interactive Fano

This module formalizes the hinge excess-loss lower bound and the resulting Bayesian Conditional
Value-at-Risk (`CVaR` / `ProbabilityTheory.rvExpectedShortfall`) lower bounds for bounded losses
under the Polyanskiy–Wu Csiszár $f$-divergence `csiszarFDiv`: the hinge sublevel lower bound
(`hingeExcessExpectation_lower`, `hingeExcessExpectation_lower_kernel`), the general $f$-divergence
variational `CVaR` lower bounds (`cvarSublevelObj_le_rockafellarUryasevObj`, `cvar_lower_bt_sInf`,
`cvar_lower_bt_isMinOn`, and kernel-integral counterparts), and the explicit Kullback–Leibler +
mixture mutual-information `CVaR` lower bounds (`cvar_lower_kl_mixture_Icc`,
`cvar_lower_kl_mixture`, `cvar_lower_kl_mixture_sInf`, `cvar_lower_kl_mixture_kernel`).

## Main declarations

* `Papers.arxiv_2601_12027.hingeExcessExpectation_eq_mul_transformExpectation`,
  `Papers.arxiv_2601_12027.hingeExcessExpectation_lower`,
  `Papers.arxiv_2601_12027.hingeExcessExpectation_lower_kernel`: lower bounds on
  `𝔼_{μ ⊗ₘ κ}[(L - t)_+]` for `t ≥ 0` and losses `L` taking values in `[0, Lmax]`.
* `Papers.arxiv_2601_12027.cvarSublevelObj_le_rockafellarUryasevObj`,
  `Papers.arxiv_2601_12027.cvarSublevelObj_le_rockafellarUryasevObj_kernel`,
  `Papers.arxiv_2601_12027.cvar_lower_bt_sInf`,
  `Papers.arxiv_2601_12027.cvar_lower_bt_sInf_kernel`,
  `Papers.arxiv_2601_12027.cvar_lower_bt_sInf_Ici`,
  `Papers.arxiv_2601_12027.cvar_lower_bt_sInf_Ici_kernel`,
  `Papers.arxiv_2601_12027.cvar_lower_bt_isMinOn`,
  `Papers.arxiv_2601_12027.cvar_lower_bt_isMinOn_kernel`: general $f$-divergence variational
  `CVaR` lower bounds (both infimum and unconditionally attained minimum formulations over
  `[0, Lmax]` / `[0, ∞)`).
* `Papers.arxiv_2601_12027.cvar_lower_kl_mixture_Icc`,
  `Papers.arxiv_2601_12027.cvar_lower_kl_mixture`,
  `Papers.arxiv_2601_12027.cvar_lower_kl_mixture_sInf`,
  `Papers.arxiv_2601_12027.cvar_lower_kl_mixture_kernel`: explicit Kullback–Leibler + mixture
  benchmark `CVaR` lower bounds in terms of `channelMutualInfo μ κ` and its fiberwise kernel
  integral `∫⁻ m, klDiv (κ m) (κ ∘ₘ μ) ∂μ`.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2601.12027v1`, Section 6,
  Corollary 2, Corollary 3, and Corollary 4).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2601_12027/Errata.lean` regarding the
`t ≥ 0` domain condition in Corollary 2 / Corollary 3 (`bare_jrnl.tex`, lines 1363–1398). Under
the Polyanskiy–Wu recession convention (`InformationTheory.csiszarFDiv`, matching the citation at
`bare_jrnl.tex` line 848), `q ↦ csiszarBinaryFDivSublevelInf f B q` is lower semicontinuous on
all of `[0, 1]`, so the minimum in Corollary 3 is attained unconditionally on `[0, Lmax]` and
`[0, ∞)`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2601_12027

section HingeLowerBound

/-- Excess-loss expectation `𝔼_{μ ⊗ₘ κ}[max (L p - t) 0]` equals
`Lmax * transformExpectation μ κ L (hingeTransform Lmax t)` whenever `Lmax ≠ 0`. -/
theorem hingeExcessExpectation_eq_mul_transformExpectation {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    (μ : Measure ℳ) (κ : Kernel ℳ 𝒳) (L : ℳ × 𝒳 → ℝ) {Lmax : ℝ} (hLmax : Lmax ≠ 0)
    (t : ℝ) :
    hingeExcessExpectation (μ ⊗ₘ κ) L t =
      Lmax * transformExpectation μ κ L (hingeTransform Lmax t) := by
  rw [transformExpectation_hingeTransform, mul_div_cancel₀ _ hLmax]

/-- **Hinge excess-loss lower bound**: for `0 < Lmax`, measurable loss `L` taking values in
`[0, Lmax]`, and `0 ≤ t`,
`Lmax * csiszarBinaryFDivSublevelInf f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q))
  (hingeBenchmarkProb ...) ≤ hingeExcessExpectation (μ ⊗ₘ κ) L t`. -/
theorem hingeExcessExpectation_lower {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {t : ℝ} (ht : 0 ≤ t) :
    Lmax * csiszarBinaryFDivSublevelInf f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q))
        (hingeBenchmarkProb μ Q L hL hLmax hL_mem ht) ≤
      hingeExcessExpectation (μ ⊗ₘ κ) L t := by
  let φ : ℝ → ℝ := fun r ↦ hingeTransform Lmax t (max 0 (min r Lmax))
  have hφm : Measurable φ :=
    (measurable_hingeTransform Lmax t).comp
      (measurable_const.max (measurable_id.min measurable_const))
  have hφb : ∀ r, φ r ∈ Set.Icc (0 : ℝ) 1 := fun r ↦
    hingeTransform_mem_Icc hLmax ht ⟨le_max_left 0 _, max_le hLmax.le (min_le_right r Lmax)⟩
  have hφ_eq : ∀ p, φ (L p) = hingeTransform Lmax t (L p) := fun p ↦ by
    dsimp [φ]
    rw [min_eq_left (hL_mem p).2, max_eq_right (hL_mem p).1]
  have ht_eq : (transformProb μ κ L hL φ hφm hφb : ℝ) =
      hingeExcessExpectation (μ ⊗ₘ κ) L t / Lmax := by
    rw [coe_transformProb, transformExpectation_def]
    simp_rw [hφ_eq]
    rw [← transformExpectation_def, transformExpectation_hingeTransform]
  have hb_eq : benchmarkTransformProb μ Q L hL φ hφm hφb =
      hingeBenchmarkProb μ Q L hL hLmax hL_mem ht := by
    ext
    rw [coe_benchmarkTransformProb, benchmarkTransformExpectation_def]
    simp_rw [hφ_eq]
    rw [← benchmarkTransformExpectation_def, benchmarkTransformExpectation_hingeTransform,
      coe_hingeBenchmarkProb]
  have hgen := (generalized_interactive_fano hf hf1 μ κ Q L hL φ hφm hφb).1
  rw [ht_eq, hb_eq] at hgen
  have hmul := mul_le_mul_of_nonneg_left hgen hLmax.le
  rwa [mul_div_cancel₀ _ hLmax.ne'] at hmul

/-- **Hinge excess-loss lower bound (kernel-integral form)**: on arbitrary measurable spaces,
for `0 < Lmax`, `L` taking values in `[0, Lmax]`, and `0 ≤ t`,
`Lmax * csiszarBinaryFDivSublevelInf f (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) (hingeBenchmarkProb ...) ≤
hingeExcessExpectation (μ ⊗ₘ κ) L t`. -/
theorem hingeExcessExpectation_lower_kernel {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {t : ℝ} (ht : 0 ≤ t) :
    Lmax * csiszarBinaryFDivSublevelInf f (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ)
        (hingeBenchmarkProb μ Q L hL hLmax hL_mem ht) ≤
      hingeExcessExpectation (μ ⊗ₘ κ) L t := by
  have hle : Lmax * csiszarBinaryFDivSublevelInf f (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ)
      (hingeBenchmarkProb μ Q L hL hLmax hL_mem ht) ≤
      Lmax * csiszarBinaryFDivSublevelInf f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q))
      (hingeBenchmarkProb μ Q L hL hLmax hL_mem ht) :=
    mul_le_mul_of_nonneg_left
      (csiszarBinaryFDivSublevelInf_anti hf1 (csiszarFDiv_compProd_prod_le hf hf1 μ κ Q) _)
      hLmax.le
  exact hle.trans (hingeExcessExpectation_lower hf hf1 μ κ Q L hL hLmax hL_mem ht)

end HingeLowerBound

section GeneralCVaRLowerBounds

private lemma integrable_bounded_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : Ω → ℝ} (hL : Measurable L)
    {Lmax : ℝ} (hL_mem : ∀ ω, L ω ∈ Set.Icc (0 : ℝ) Lmax) :
    Integrable L P := by
  refine Integrable.of_bound hL.aestronglyMeasurable Lmax (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (hL_mem ω).1]
  exact (hL_mem ω).2

private lemma integrable_hingeExcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : Ω → ℝ} (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 ≤ Lmax) (hL_mem : ∀ ω, L ω ∈ Set.Icc (0 : ℝ) Lmax) (t : ℝ) :
    Integrable (fun ω ↦ max (L ω - t) 0) P := by
  refine Integrable.of_bound
    ((hL.sub measurable_const).max measurable_const).aestronglyMeasurable
    (Lmax + |t|) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (add_nonneg hLmax (abs_nonneg t))
  have h1 : L ω ≤ Lmax := (hL_mem ω).2
  have h2 : -t ≤ |t| := neg_le_abs t
  linarith

private lemma continuous_hingeExcessExpectation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : Ω → ℝ} (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 ≤ Lmax) (hL_mem : ∀ ω, L ω ∈ Set.Icc (0 : ℝ) Lmax) :
    Continuous (fun t ↦ ∫ ω, max (L ω - t) 0 ∂P) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε, hε, fun t' ht' ↦ ?_⟩
  rw [Real.dist_eq] at ht' ⊢
  have h1 := integrable_hingeExcess P hL hLmax hL_mem t'
  have h2 := integrable_hingeExcess P hL hLmax hL_mem t
  have hpt : ∀ ω, |max (L ω - t') 0 - max (L ω - t) 0| ≤ |t' - t| := fun ω ↦ by
    refine (abs_max_sub_max_le_abs (L ω - t') (L ω - t) 0).trans_eq ?_
    rw [show (L ω - t') - (L ω - t) = -(t' - t) by ring, abs_neg]
  calc |(∫ ω, max (L ω - t') 0 ∂P) - ∫ ω, max (L ω - t) 0 ∂P|
      = |∫ ω, (max (L ω - t') 0 - max (L ω - t) 0) ∂P| := by
        rw [← integral_sub h1 h2]
    _ ≤ ∫ ω, |max (L ω - t') 0 - max (L ω - t) 0| ∂P :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : Ω, |t' - t| ∂P :=
        integral_mono (h1.sub h2).abs (integrable_const _) hpt
    _ = |t' - t| := by simp
    _ < ε := ht'

private lemma hingeExcessExpectation_eq_zero_of_le {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳] (P : Measure (ℳ × 𝒳))
    {L : ℳ × 𝒳 → ℝ} {Lmax : ℝ} (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {t : ℝ} (ht : Lmax ≤ t) :
    hingeExcessExpectation P L t = 0 := by
  rw [hingeExcessExpectation_def]
  have hzero : (fun p ↦ max (L p - t) 0) = fun _ ↦ (0 : ℝ) := by
    ext p
    exact max_eq_right (sub_nonpos.mpr ((hL_mem p).2.trans ht))
  rw [hzero, integral_zero]

private lemma csiszarBinaryFDivSublevelInf_zero {f : ℝ → ℝ} (hf1 : f 1 = 0) (B : ℝ≥0∞) :
    csiszarBinaryFDivSublevelInf f B 0 = 0 :=
  le_antisymm (csiszarBinaryFDivSublevelInf_le_self hf1 B 0)
    (csiszarBinaryFDivSublevelInf_mem_Icc f B 0).1

private lemma cvarSublevelObj_anti_B {f : ℝ → ℝ} (hf1 : f 1 = 0) {B₁ B₂ : ℝ≥0∞}
    (hB : B₁ ≤ B₂) {Lmax α : ℝ} (hLmax : 0 < Lmax) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (b : ℝ → unitInterval) (t : ℝ) :
    cvarSublevelObj f B₂ Lmax α b t ≤ cvarSublevelObj f B₁ Lmax α b t := by
  rw [cvarSublevelObj_apply, cvarSublevelObj_apply]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (csiszarBinaryFDivSublevelInf_anti hf1 hB (b t))
      (div_nonneg hLmax.le (sub_pos.mpr hα.2).le)) t

/-- **Pointwise `CVaR` variational inequality**: for `0 < Lmax`, measurable loss `L` taking
values in `[0, Lmax]`, `α ∈ (0, 1)`, and any `t ≥ 0`,
`cvarSublevelObj f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α
  (hingeBenchmarkProbFun μ Q L hLmax hL_mem) t`
is at most `t + (1 - α)⁻¹ * hingeExcessExpectation (μ ⊗ₘ κ) L t`. -/
theorem cvarSublevelObj_le_rockafellarUryasevObj {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    cvarSublevelObj f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α
        (hingeBenchmarkProbFun μ Q L hL hLmax hL_mem) t ≤
      t + (1 - α)⁻¹ * hingeExcessExpectation (μ ⊗ₘ κ) L t := by
  have hlow := hingeExcessExpectation_lower hf hf1 μ κ Q L hL hLmax hL_mem ht
  have h1α : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hα.2).le
  have hmul := mul_le_mul_of_nonneg_left hlow h1α
  have hassoc : (1 - α)⁻¹ * (Lmax *
      csiszarBinaryFDivSublevelInf f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q))
        (hingeBenchmarkProb μ Q L hL hLmax hL_mem ht)) =
      (Lmax / (1 - α)) *
        csiszarBinaryFDivSublevelInf f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q))
          (hingeBenchmarkProb μ Q L hL hLmax hL_mem ht) := by
    ring
  rw [hassoc] at hmul
  rw [cvarSublevelObj_apply, hingeBenchmarkProbFun_of_nonneg μ Q L hL hLmax hL_mem ht]
  linarith

/-- **Pointwise `CVaR` variational inequality (kernel-integral form)**: on arbitrary measurable
spaces, for `0 < Lmax`, `L` taking values in `[0, Lmax]`, `α ∈ (0, 1)`, and `t ≥ 0`,
`cvarSublevelObj f (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) Lmax α
  (hingeBenchmarkProbFun μ Q L hL hLmax hL_mem) t ≤
t + (1 - α)⁻¹ * hingeExcessExpectation (μ ⊗ₘ κ) L t`. -/
theorem cvarSublevelObj_le_rockafellarUryasevObj_kernel {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    cvarSublevelObj f (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) Lmax α
        (hingeBenchmarkProbFun μ Q L hL hLmax hL_mem) t ≤
      t + (1 - α)⁻¹ * hingeExcessExpectation (μ ⊗ₘ κ) L t :=
  (cvarSublevelObj_anti_B hf1 (csiszarFDiv_compProd_prod_le hf hf1 μ κ Q)
    hLmax hα _ t).trans
    (cvarSublevelObj_le_rockafellarUryasevObj hf hf1 μ κ Q L hL hLmax hL_mem hα ht)

private lemma cvarSublevelObj_nonneg {f : ℝ → ℝ} {B : ℝ≥0∞} {Lmax α : ℝ}
    (hLmax : 0 < Lmax) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (b : ℝ → unitInterval)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ cvarSublevelObj f B Lmax α b t := by
  rw [cvarSublevelObj_apply]
  exact add_nonneg ht (mul_nonneg (div_nonneg hLmax.le (sub_pos.mpr hα.2).le)
    (csiszarBinaryFDivSublevelInf_mem_Icc f B (b t)).1)

/-- **Bayesian `CVaR` lower bound via generalized interactive Fano (compact interval infimum)**:
for `0 < Lmax`, measurable loss `L` taking values in `[0, Lmax]`, and `α ∈ (0, 1)`,
`sInf (cvarSublevelObj f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α
  (hingeBenchmarkProbFun ...) '' Set.Icc 0 Lmax) ≤ rvExpectedShortfall (μ ⊗ₘ κ) α L`. -/
theorem cvar_lower_bt_sInf {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    sInf (cvarSublevelObj f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α
        (hingeBenchmarkProbFun μ Q L hL hLmax hL_mem) '' Set.Icc 0 Lmax) ≤
      rvExpectedShortfall (μ ⊗ₘ κ) α L := by
  let b := hingeBenchmarkProbFun μ Q L hL hLmax hL_mem
  rw [rvExpectedShortfall_eq_sInf_Icc hL hL_mem hα]
  refine le_csInf ⟨_, 0, ⟨le_rfl, hLmax.le⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have hbdd : BddBelow
      (cvarSublevelObj f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α b '' Set.Icc 0 Lmax) :=
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact cvarSublevelObj_nonneg hLmax hα b hs.1⟩
  dsimp only
  rw [← hingeExcessExpectation_apply (μ ⊗ₘ κ) L t]
  exact (csInf_le hbdd ⟨t, ht, rfl⟩).trans
    (cvarSublevelObj_le_rockafellarUryasevObj hf hf1 μ κ Q L hL hLmax hL_mem hα ht.1)

private lemma cvar_lower_bt_sInf_of_le {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (B : ℝ≥0∞) (hB : csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) ≤ B) :
    sInf (cvarSublevelObj f B Lmax α
        (hingeBenchmarkProbFun μ Q L hL hLmax hL_mem) '' Set.Icc 0 Lmax) ≤
      rvExpectedShortfall (μ ⊗ₘ κ) α L := by
  let b := hingeBenchmarkProbFun μ Q L hL hLmax hL_mem
  have hle : sInf (cvarSublevelObj f B Lmax α b '' Set.Icc 0 Lmax) ≤
      sInf (cvarSublevelObj f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α b ''
        Set.Icc 0 Lmax) := by
    refine le_csInf ⟨_, 0, ⟨le_rfl, hLmax.le⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have hbdd : BddBelow (cvarSublevelObj f B Lmax α b '' Set.Icc 0 Lmax) :=
      ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact cvarSublevelObj_nonneg hLmax hα b hs.1⟩
    exact (csInf_le hbdd ⟨t, ht, rfl⟩).trans (cvarSublevelObj_anti_B hf1 hB hLmax hα b t)
  exact hle.trans (cvar_lower_bt_sInf hf hf1 μ κ Q L hL hLmax hL_mem hα)

/-- **Bayesian `CVaR` lower bound via generalized interactive Fano (compact interval infimum,
kernel-integral form)**: on arbitrary measurable spaces,
`sInf (cvarSublevelObj f (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) Lmax α (hingeBenchmarkProbFun ...) ''
Set.Icc 0 Lmax) ≤ rvExpectedShortfall (μ ⊗ₘ κ) α L`. -/
theorem cvar_lower_bt_sInf_kernel {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    sInf (cvarSublevelObj f (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) Lmax α
        (hingeBenchmarkProbFun μ Q L hL hLmax hL_mem) '' Set.Icc 0 Lmax) ≤
      rvExpectedShortfall (μ ⊗ₘ κ) α L :=
  cvar_lower_bt_sInf_of_le hf hf1 μ κ Q L hL hLmax hL_mem hα _
    (csiszarFDiv_compProd_prod_le hf hf1 μ κ Q)

/-- **Bayesian `CVaR` lower bound via generalized interactive Fano (`[0, ∞)` infimum)**:
for `0 < Lmax`, measurable loss `L` taking values in `[0, Lmax]`, and `α ∈ (0, 1)`,
`sInf (cvarSublevelObj f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α
  (hingeBenchmarkProbFun ...) '' Set.Ici 0) ≤ rvExpectedShortfall (μ ⊗ₘ κ) α L`. -/
theorem cvar_lower_bt_sInf_Ici {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    sInf (cvarSublevelObj f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α
        (hingeBenchmarkProbFun μ Q L hL hLmax hL_mem) '' Set.Ici 0) ≤
      rvExpectedShortfall (μ ⊗ₘ κ) α L := by
  let b := hingeBenchmarkProbFun μ Q L hL hLmax hL_mem
  have hle : sInf (cvarSublevelObj f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α b '' Set.Ici 0) ≤
      sInf (cvarSublevelObj f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α b ''
        Set.Icc 0 Lmax) :=
    csInf_le_csInf
      ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact cvarSublevelObj_nonneg hLmax hα b ht⟩
      ⟨_, ⟨0, ⟨le_rfl, hLmax.le⟩, rfl⟩⟩
      (Set.image_mono Set.Icc_subset_Ici_self)
  exact hle.trans (cvar_lower_bt_sInf hf hf1 μ κ Q L hL hLmax hL_mem hα)

/-- **Bayesian `CVaR` lower bound via generalized interactive Fano (`[0, ∞)` infimum,
kernel-integral form)**: on arbitrary measurable spaces,
`sInf (cvarSublevelObj f (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) Lmax α (hingeBenchmarkProbFun ...) ''
Set.Ici 0) ≤ rvExpectedShortfall (μ ⊗ₘ κ) α L`. -/
theorem cvar_lower_bt_sInf_Ici_kernel {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    sInf (cvarSublevelObj f (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) Lmax α
        (hingeBenchmarkProbFun μ Q L hL hLmax hL_mem) '' Set.Ici 0) ≤
      rvExpectedShortfall (μ ⊗ₘ κ) α L := by
  let b := hingeBenchmarkProbFun μ Q L hL hLmax hL_mem
  have hle : sInf (cvarSublevelObj f (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) Lmax α b '' Set.Ici 0) ≤
      sInf (cvarSublevelObj f (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) Lmax α b '' Set.Icc 0 Lmax) :=
    csInf_le_csInf
      ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact cvarSublevelObj_nonneg hLmax hα b ht⟩
      ⟨_, ⟨0, ⟨le_rfl, hLmax.le⟩, rfl⟩⟩
      (Set.image_mono Set.Icc_subset_Ici_self)
  exact hle.trans (cvar_lower_bt_sInf_kernel hf hf1 μ κ Q L hL hLmax hL_mem hα)

private lemma cvar_lower_bt_isMinOn_of_le {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (B : ℝ≥0∞) (hB : csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) ≤ B) :
    ∃ tMin ∈ Set.Icc 0 Lmax,
      IsMinOn (cvarSublevelObj f B Lmax α
        (hingeBenchmarkProbFun μ Q L hL hLmax hL_mem)) (Set.Icc 0 Lmax) tMin ∧
      IsMinOn (cvarSublevelObj f B Lmax α
        (hingeBenchmarkProbFun μ Q L hL hLmax hL_mem)) (Set.Ici 0) tMin ∧
      cvarSublevelObj f B Lmax α
        (hingeBenchmarkProbFun μ Q L hL hLmax hL_mem) tMin ≤
        rvExpectedShortfall (μ ⊗ₘ κ) α L := by
  let b : ℝ → unitInterval := hingeBenchmarkProbFun μ Q L hL hLmax hL_mem
  set g : ℝ → ℝ := cvarSublevelObj f B Lmax α b
  have hb_cont_Ici : ContinuousOn (fun t ↦ (b t : ℝ)) (Set.Ici 0) :=
    ((continuous_hingeExcessExpectation (μ.prod Q) hL hLmax.le hL_mem).div_const
      Lmax).continuousOn.congr fun t ht ↦ by
      dsimp [b]
      rw [coe_hingeBenchmarkProbFun_of_nonneg μ Q L hL hLmax hL_mem ht,
        hingeExcessExpectation_apply]
  have hb_sub_cont : ContinuousOn b (Set.Icc 0 Lmax) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuousOn_iff_continuous_domRestrict.mp
        (hb_cont_Ici.mono Set.Icc_subset_Ici_self)).subtype_mk _)
  have hlsc_g : LowerSemicontinuousOn g (Set.Icc 0 Lmax) := by
    have hcomp : LowerSemicontinuousOn
        (fun t ↦ csiszarBinaryFDivSublevelInf f B (b t)) (Set.Icc 0 Lmax) :=
      LowerSemicontinuousOn.comp
        ((lowerSemicontinuous_csiszarBinaryFDivSublevelInf hf hf1 B).lowerSemicontinuousOn
          Set.univ)
        hb_sub_cont fun _ _ ↦ Set.mem_univ _
    have hmul := (continuous_const_mul (Lmax / (1 - α))).comp_lowerSemicontinuousOn
      hcomp (monotone_mul_left_of_nonneg (div_nonneg hLmax.le (sub_pos.mpr hα.2).le))
    have hg_eq : g = fun t ↦ t + (Lmax / (1 - α)) * csiszarBinaryFDivSublevelInf f B (b t) :=
      funext fun t ↦ cvarSublevelObj_apply f B Lmax α b t
    rw [hg_eq]
    exact continuousOn_id.lowerSemicontinuousOn.add hmul
  obtain ⟨tMin, htMin_mem, htMin_min⟩ :=
    hlsc_g.exists_isMinOn ⟨0, left_mem_Icc.mpr hLmax.le⟩ isCompact_Icc
  have hg_tail : ∀ t, Lmax ≤ t → g t = t := fun t ht ↦ by
    have hb_zero : b t = 0 := by
      ext
      dsimp [b]
      rw [coe_hingeBenchmarkProbFun_of_nonneg μ Q L hL hLmax hL_mem (hLmax.le.trans ht),
        hingeExcessExpectation_eq_zero_of_le (μ.prod Q) hL_mem ht, zero_div]
    dsimp [g]
    rw [cvarSublevelObj_apply, hb_zero, csiszarBinaryFDivSublevelInf_zero hf1 B, mul_zero,
      add_zero]
  have htMin_min_Ici : IsMinOn g (Set.Ici 0) tMin := by
    intro t ht
    rcases le_total t Lmax with ht_le | hLmax_le
    · exact htMin_min ⟨ht, ht_le⟩
    · exact (htMin_min (right_mem_Icc.mpr hLmax.le)).trans
        ((hg_tail Lmax le_rfl).trans_le (hLmax_le.trans_eq (hg_tail t hLmax_le).symm))
  have hle_cvar : g tMin ≤ rvExpectedShortfall (μ ⊗ₘ κ) α L := by
    have hle_inf : g tMin ≤ sInf (g '' Set.Icc 0 Lmax) :=
      le_csInf ⟨g 0, 0, left_mem_Icc.mpr hLmax.le, rfl⟩ fun y ⟨t, ht, hy⟩ ↦
        hy ▸ htMin_min ht
    exact hle_inf.trans (cvar_lower_bt_sInf_of_le hf hf1 μ κ Q L hL hLmax hL_mem hα B hB)
  exact ⟨tMin, htMin_mem, htMin_min, htMin_min_Ici, hle_cvar⟩

/-- **Bayesian `CVaR` lower bound via generalized interactive Fano (attained minimum)**:
for any convex `f` on `(0, ∞)` with `f 1 = 0`, `cvarSublevelObj f
(csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α (hingeBenchmarkProbFun ...)` attains its minimum
over `[0, Lmax]` and `[0, ∞)` at some `tMin ∈ [0, Lmax]`, and that minimum value is at most
`rvExpectedShortfall (μ ⊗ₘ κ) α L`. -/
theorem cvar_lower_bt_isMinOn {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ tMin ∈ Set.Icc 0 Lmax,
      IsMinOn (cvarSublevelObj f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α
        (hingeBenchmarkProbFun μ Q L hL hLmax hL_mem)) (Set.Icc 0 Lmax) tMin ∧
      IsMinOn (cvarSublevelObj f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α
        (hingeBenchmarkProbFun μ Q L hL hLmax hL_mem)) (Set.Ici 0) tMin ∧
      cvarSublevelObj f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α
        (hingeBenchmarkProbFun μ Q L hL hLmax hL_mem) tMin ≤
        rvExpectedShortfall (μ ⊗ₘ κ) α L :=
  cvar_lower_bt_isMinOn_of_le hf hf1 μ κ Q L hL hLmax hL_mem hα _ le_rfl

/-- **Bayesian `CVaR` lower bound via generalized interactive Fano (attained minimum,
kernel-integral form)**: on arbitrary measurable spaces, for any convex `f` on `(0, ∞)` with
`f 1 = 0`, `cvarSublevelObj f (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) Lmax α
(hingeBenchmarkProbFun ...)` attains its minimum over `[0, Lmax]` and `[0, ∞)` at some
`tMin ∈ [0, Lmax]`, bounded above by `rvExpectedShortfall (μ ⊗ₘ κ) α L`. -/
theorem cvar_lower_bt_isMinOn_kernel {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ tMin ∈ Set.Icc 0 Lmax,
      IsMinOn (cvarSublevelObj f (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) Lmax α
        (hingeBenchmarkProbFun μ Q L hL hLmax hL_mem)) (Set.Icc 0 Lmax) tMin ∧
      IsMinOn (cvarSublevelObj f (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) Lmax α
        (hingeBenchmarkProbFun μ Q L hL hLmax hL_mem)) (Set.Ici 0) tMin ∧
      cvarSublevelObj f (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) Lmax α
        (hingeBenchmarkProbFun μ Q L hL hLmax hL_mem) tMin ≤
        rvExpectedShortfall (μ ⊗ₘ κ) α L :=
  cvar_lower_bt_isMinOn_of_le hf hf1 μ κ Q L hL hLmax hL_mem hα _
    (csiszarFDiv_compProd_prod_le hf hf1 μ κ Q)

end GeneralCVaRLowerBounds

section KLMixtureCVaRLowerBounds

private lemma cvar_lower_kl_mixture_Icc_of_ge {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (Ival : ℝ) (hI_le : channelMutualInfo μ κ ≤ ENNReal.ofReal Ival) :
    sInf (cvarKlMixtureObj Lmax α Ival
        (fun t ↦ benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t)) ''
        Set.Icc 0 Lmax) ≤
      rvExpectedShortfall (μ ⊗ₘ κ) α L := by
  let f : ℝ → ℝ := fun u ↦ u * Real.log u
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f :=
    convexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  have hf1 : f 1 = 0 := by simp [f]
  let Qstar : Measure 𝒳 := κ ∘ₘ μ
  let b : ℝ → ℝ := fun t ↦ benchmarkTransformExpectation μ Qstar L (hingeTransform Lmax t)
  let bUnit : ℝ → unitInterval := hingeBenchmarkProbFun μ Qstar L hL hLmax hL_mem
  have hB_le : csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Qstar) ≤ ENNReal.ofReal Ival := by
    rw [csiszarFDiv_mul_log, ← channelMutualInfo_eq_klDiv_compProd_prod]
    exact hI_le
  have hpt : ∀ t ∈ Set.Icc 0 Lmax,
      cvarKlMixtureObj Lmax α Ival b t ≤
        cvarSublevelObj f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Qstar)) Lmax α bUnit t := by
    intro t ht
    have hb_match : (bUnit t : ℝ) = b t := by
      dsimp [bUnit, b]
      rw [coe_hingeBenchmarkProbFun_of_nonneg μ Qstar L hL hLmax hL_mem ht.1,
        benchmarkTransformExpectation_hingeTransform]
    have hpinsker := (sub_sqrt_le_csiszarBinaryFDivSublevelInf_mul_log Ival (bUnit t)).trans
      (csiszarBinaryFDivSublevelInf_anti hf1 hB_le (bUnit t))
    rw [hb_match] at hpinsker
    rw [cvarKlMixtureObj_apply, cvarSublevelObj_apply]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left hpinsker (div_nonneg hLmax.le (sub_pos.mpr hα.2).le)) t
  have hle_sInf : sInf (cvarKlMixtureObj Lmax α Ival b '' Set.Icc 0 Lmax) ≤
      sInf (cvarSublevelObj f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Qstar)) Lmax α bUnit ''
        Set.Icc 0 Lmax) := by
    refine le_csInf ⟨_, 0, ⟨le_rfl, hLmax.le⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have hbdd : BddBelow (cvarKlMixtureObj Lmax α Ival b '' Set.Icc 0 Lmax) :=
      ⟨0, by
        rintro _ ⟨s, hs, rfl⟩
        rw [cvarKlMixtureObj_apply]
        exact add_nonneg hs.1
          (mul_nonneg (div_nonneg hLmax.le (sub_pos.mpr hα.2).le) (le_max_left 0 _))⟩
    exact (csInf_le hbdd ⟨t, ht, rfl⟩).trans (hpt t ht)
  exact hle_sInf.trans (cvar_lower_bt_sInf hcvx hf1 μ κ Qstar L hL hLmax hL_mem hα)

private lemma cvar_lower_kl_mixture_of_ge {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (Ival : ℝ) (hI_le : channelMutualInfo μ κ ≤ ENNReal.ofReal Ival) :
    ∃ tMin : ℝ,
      IsMinOn (cvarKlMixtureObj Lmax α Ival
        (fun t ↦ benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t)))
        Set.univ tMin ∧
      cvarKlMixtureObj Lmax α Ival
        (fun t ↦ benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t)) tMin ≤
        rvExpectedShortfall (μ ⊗ₘ κ) α L := by
  let Qstar : Measure 𝒳 := κ ∘ₘ μ
  let b : ℝ → ℝ := fun t ↦ benchmarkTransformExpectation μ Qstar L (hingeTransform Lmax t)
  let g : ℝ → ℝ := cvarKlMixtureObj Lmax α Ival b
  have hb_eq : ∀ t : ℝ, b t = hingeExcessExpectation (μ.prod Qstar) L t / Lmax := fun t ↦
    benchmarkTransformExpectation_hingeTransform μ Qstar L Lmax t
  have hb_cont : Continuous b := by
    have hfun : b = fun t ↦ (∫ p, max (L p - t) 0 ∂(μ.prod Qstar)) / Lmax :=
      funext fun t ↦ (hb_eq t).trans (by rw [hingeExcessExpectation_apply])
    rw [hfun]
    exact (continuous_hingeExcessExpectation (μ.prod Qstar) hL hLmax.le hL_mem).div_const Lmax
  have hg_cont : Continuous g := by
    have hg_eq : g = fun t ↦ t + (Lmax / (1 - α)) * max 0 (b t - √(Ival / 2)) :=
      funext fun t ↦ cvarKlMixtureObj_apply Lmax α Ival b t
    rw [hg_eq]
    exact continuous_id.add
      (continuous_const.mul (continuous_const.max (hb_cont.sub continuous_const)))
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hb_nonpos : ∀ t ≤ 0, b t = b 0 - t / Lmax := fun t ht ↦ by
    rw [hb_eq t, hb_eq 0, hingeExcessExpectation_def, hingeExcessExpectation_def]
    have hpt : (fun p ↦ max (L p - t) 0) = fun p ↦ L p - t := by
      ext p
      exact max_eq_left (sub_nonneg.mpr (ht.trans (hL_mem p).1))
    have hpt0 : (fun p ↦ max (L p - 0) 0) = L := by
      ext p
      rw [sub_zero]
      exact max_eq_left (hL_mem p).1
    have hL_int : Integrable L (μ.prod Qstar) :=
      integrable_bounded_of_mem_Icc (μ.prod Qstar) hL hL_mem
    rw [hpt, hpt0, integral_sub hL_int (integrable_const t), integral_const, probReal_univ,
      one_smul, sub_div]
  let t₀ : ℝ := min 0 (Lmax * (b 0 - √(Ival / 2)))
  have ht₀_nonpos : t₀ ≤ 0 := min_le_left _ _
  have ht₀_bound : t₀ ≤ Lmax * (b 0 - √(Ival / 2)) := min_le_right _ _
  have ht₀_lt_Lmax : t₀ < Lmax := ht₀_nonpos.trans_lt hLmax
  have hg_left : ∀ t ≤ t₀, g t₀ ≤ g t := fun t htt₀ ↦ by
    have ht_nonpos : t ≤ 0 := htt₀.trans ht₀_nonpos
    have hbt : b t = b 0 - t / Lmax := hb_nonpos t ht_nonpos
    have hbt₀ : b t₀ = b 0 - t₀ / Lmax := hb_nonpos t₀ ht₀_nonpos
    have hpos_t : 0 ≤ b t - √(Ival / 2) := by
      rw [hbt]
      have hdiv : t / Lmax ≤ b 0 - √(Ival / 2) :=
        (div_le_iff₀ hLmax).mpr (by linarith [htt₀.trans ht₀_bound])
      linarith
    have hpos_t₀ : 0 ≤ b t₀ - √(Ival / 2) := by
      rw [hbt₀]
      have hdiv : t₀ / Lmax ≤ b 0 - √(Ival / 2) :=
        (div_le_iff₀ hLmax).mpr (by linarith [ht₀_bound])
      linarith
    have hdiff : g t - g t₀ = -(α / (1 - α)) * (t - t₀) := by
      dsimp [g]
      rw [cvarKlMixtureObj_apply, cvarKlMixtureObj_apply, max_eq_right hpos_t,
        max_eq_right hpos_t₀, hbt, hbt₀]
      field_simp [hLmax.ne', h1α_pos.ne']
      ring
    have hnonneg : 0 ≤ -(α / (1 - α)) * (t - t₀) :=
      mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr (div_nonneg hα.1.le h1α_pos.le))
        (sub_nonpos.mpr htt₀)
    linarith
  have hg_right : ∀ t, Lmax ≤ t → g t = t := fun t ht ↦ by
    have hbt : b t = 0 := by
      rw [hb_eq t, hingeExcessExpectation_eq_zero_of_le (μ.prod Qstar) hL_mem ht, zero_div]
    dsimp [g]
    rw [cvarKlMixtureObj_apply, hbt, max_eq_left (sub_nonpos.mpr (Real.sqrt_nonneg _)),
      mul_zero, add_zero]
  obtain ⟨tMin, _, htMin_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨t₀, left_mem_Icc.mpr ht₀_lt_Lmax.le⟩ hg_cont.continuousOn
  have htMin_univ : IsMinOn g Set.univ tMin := by
    intro t _
    rcases le_total t t₀ with htt₀ | ht₀t
    · exact (htMin_min (left_mem_Icc.mpr ht₀_lt_Lmax.le)).trans (hg_left t htt₀)
    · rcases le_total t Lmax with htLmax | hLmaxt
      · exact htMin_min ⟨ht₀t, htLmax⟩
      · exact (htMin_min (right_mem_Icc.mpr ht₀_lt_Lmax.le)).trans
          ((hg_right Lmax le_rfl).trans_le (hLmaxt.trans_eq (hg_right t hLmaxt).symm))
  have hle_cvar : g tMin ≤ rvExpectedShortfall (μ ⊗ₘ κ) α L := by
    have hle_inf : g tMin ≤ sInf (g '' Set.Icc 0 Lmax) :=
      le_csInf ⟨g 0, 0, left_mem_Icc.mpr hLmax.le, rfl⟩ fun y ⟨t, _, hy⟩ ↦
        hy ▸ htMin_univ (Set.mem_univ t)
    exact hle_inf.trans (cvar_lower_kl_mixture_Icc_of_ge μ κ L hL hLmax hL_mem hα Ival hI_le)
  exact ⟨tMin, htMin_univ, hle_cvar⟩

/-- **KL + mixture explicit `CVaR` lower bound (compact interval infimum)**: for `0 < Lmax`,
measurable loss `L` taking values in `[0, Lmax]`, `α ∈ (0, 1)`, and finite channel mutual
information `channelMutualInfo μ κ ≠ ⊤`,
`sInf (cvarKlMixtureObj Lmax α (channelMutualInfo μ κ).toReal (fun t ↦
benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t)) '' Set.Icc 0 Lmax) ≤
rvExpectedShortfall (μ ⊗ₘ κ) α L`. -/
theorem cvar_lower_kl_mixture_Icc {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hfin : channelMutualInfo μ κ ≠ ⊤) :
    sInf (cvarKlMixtureObj Lmax α (channelMutualInfo μ κ).toReal
        (fun t ↦ benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t)) ''
        Set.Icc 0 Lmax) ≤
      rvExpectedShortfall (μ ⊗ₘ κ) α L :=
  cvar_lower_kl_mixture_Icc_of_ge μ κ L hL hLmax hL_mem hα _ (ENNReal.ofReal_toReal hfin).ge

/-- **KL + mixture explicit `CVaR` lower bound (attained global minimum on `ℝ`)**: for `0 < Lmax`,
measurable loss `L` taking values in `[0, Lmax]`, `α ∈ (0, 1)`, and finite channel mutual
information `channelMutualInfo μ κ ≠ ⊤`,
`cvarKlMixtureObj Lmax α (channelMutualInfo μ κ).toReal (fun t ↦
benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t))` attains a global minimum on
`ℝ` at some `tMin : ℝ`, and that minimum value is at most `rvExpectedShortfall (μ ⊗ₘ κ) α L`. -/
theorem cvar_lower_kl_mixture {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hfin : channelMutualInfo μ κ ≠ ⊤) :
    ∃ tMin : ℝ,
      IsMinOn (cvarKlMixtureObj Lmax α (channelMutualInfo μ κ).toReal
        (fun t ↦ benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t)))
        Set.univ tMin ∧
      cvarKlMixtureObj Lmax α (channelMutualInfo μ κ).toReal
        (fun t ↦ benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t)) tMin ≤
        rvExpectedShortfall (μ ⊗ₘ κ) α L :=
  cvar_lower_kl_mixture_of_ge μ κ L hL hLmax hL_mem hα _ (ENNReal.ofReal_toReal hfin).ge

/-- **KL + mixture explicit `CVaR` lower bound (global infimum over `ℝ`)**: for `0 < Lmax`,
measurable loss `L` taking values in `[0, Lmax]`, `α ∈ (0, 1)`, and finite channel mutual
information `channelMutualInfo μ κ ≠ ⊤`,
`sInf (Set.range (cvarKlMixtureObj Lmax α (channelMutualInfo μ κ).toReal (fun t ↦
benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t)))) ≤
rvExpectedShortfall (μ ⊗ₘ κ) α L`. -/
theorem cvar_lower_kl_mixture_sInf {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hfin : channelMutualInfo μ κ ≠ ⊤) :
    sInf (Set.range (cvarKlMixtureObj Lmax α (channelMutualInfo μ κ).toReal
        (fun t ↦ benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t)))) ≤
      rvExpectedShortfall (μ ⊗ₘ κ) α L := by
  obtain ⟨tMin, htMin_univ, hle⟩ :=
    cvar_lower_kl_mixture μ κ L hL hLmax hL_mem hα hfin
  let obj := cvarKlMixtureObj Lmax α (channelMutualInfo μ κ).toReal
    (fun t ↦ benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t))
  have hbdd : BddBelow (Set.range obj) :=
    ⟨obj tMin, by rintro _ ⟨t, rfl⟩; exact htMin_univ (Set.mem_univ t)⟩
  exact (csInf_le hbdd ⟨tMin, rfl⟩).trans hle

/-- **KL + mixture explicit `CVaR` lower bound (kernel-expectation form)**: on arbitrary
measurable spaces, when `(∫⁻ m, klDiv (κ m) (κ ∘ₘ μ) ∂μ) ≠ ⊤`, the variational objective with
`(∫⁻ m, klDiv (κ m) (κ ∘ₘ μ) ∂μ).toReal` attains a global minimum on `ℝ` bounded above by
`rvExpectedShortfall (μ ⊗ₘ κ) α L`. -/
theorem cvar_lower_kl_mixture_kernel {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hfin : (∫⁻ m, klDiv (κ m) (κ ∘ₘ μ) ∂μ) ≠ ⊤) :
    ∃ tMin : ℝ,
      IsMinOn (cvarKlMixtureObj Lmax α (∫⁻ m, klDiv (κ m) (κ ∘ₘ μ) ∂μ).toReal
        (fun t ↦ benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t)))
        Set.univ tMin ∧
      cvarKlMixtureObj Lmax α (∫⁻ m, klDiv (κ m) (κ ∘ₘ μ) ∂μ).toReal
        (fun t ↦ benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t)) tMin ≤
        rvExpectedShortfall (μ ⊗ₘ κ) α L :=
  cvar_lower_kl_mixture_of_ge μ κ L hL hLmax hL_mem hα _
    ((channelMutualInfo_le_lintegral_klDiv_general μ κ).trans_eq (ENNReal.ofReal_toReal hfin).symm)

end KLMixtureCVaRLowerBounds

end Papers.arxiv_2601_12027
