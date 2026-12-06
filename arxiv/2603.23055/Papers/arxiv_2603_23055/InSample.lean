module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmohammad Farzaneh, Osvaldo Simeone,
   "Post-Selection Distributional Model Evaluation", arXiv:2603.23055 (v4),
   https://arxiv.org/abs/2603.23055. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.DvoretzkyKieferWolfowitz
public import PaperLib.Statistics.Sequential.EProcess
public import Papers.arxiv_2603_23055.Defs
public import Papers.arxiv_2603_23055.SampleSplitting

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Distributions.Bernoulli

/-!
# In-Sample Post-Selection Distributional Model Evaluation (PS-DME)

Formalizes Section 3.2, Section 5.1.2 (`eq:best_guaranteed_k`), and Appendix D of Farzaneh and
Simeone, *Post-Selection Distributional Model Evaluation* (`arXiv:2603.23055v4`):

* Lemma 3 (`lem:pval_valid_insample`): super-uniformity and canonical p-variable validity of the
  DKW p-value `dkwPValue` (`dkwPValue_le_iff_ks_ge`, `dkwPValue_superuniform`,
  `dkwPValue_superuniform_of_nonneg`, `dkwPValue_isPVariable`).
* E-calibrator validity (`eq:e_val_general_new`): measurability and expectation/e-variable
  validity for calibrated p-values deduced via `PaperLib.ProbabilityTheory.IsPVariable`
  (`IsECalibrator.measurable_comp`, `IsECalibrator.lintegral_comp_le_one`,
  `IsECalibrator.isEVariable_comp`, `IsECalibrator.isEVariable_dkwPValue`).
* Test inversion and band inclusion (`eq:eby_threshold_general_new`): equivalence between the
  calibrated e-value threshold and DKW band width (`psBand_test_inversion_iff`,
  `psBand_lt_width_iff`, `mem_psBand_of_eValue_lt`, `miscoverage_implies_eValue_ge`), together
  with a boundary counterexample `exists_mem_psBand_not_eValue_lt` separating the open test
  inversion set from the closed confidence band `[L_k, U_k]`.
* Theorem 1 (`theorem:validity_full`, `eq:fcr2`): general e-variable FCR inequality
  `ps_dme_fcr_le_of_valid_pval` and full-data PS-DME FCR control `ps_dme_fcr_le` under arbitrary
  cross-model dependence and data-dependent model pre-selection.
* Post-selection guaranteed KPI (`psBandLower_guaranteedKpi_valid`, Section 5.1.2
  `eq:best_guaranteed_k`) and correlated 2-model non-vacuity witness
  `exists_nontrivial_ps_dme_fcr`.

All declarations in this module are proved under standard Lean axioms (with the
Dvoretzky--Kiefer--Wolfowitz inequality proved in
`PaperLib.Probability.Concentration.DvoretzkyKieferWolfowitz`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal Topology

namespace Papers.arxiv_2603_23055

/-! ### 1. Lemma 3: Super-Uniformity of the In-Sample DKW p-Value -/

section DkwPValueValidity

/-- Equivalence between the DKW p-value upper tail event `dkwPValue x Q ≤ α` and the
Kolmogorov–Smirnov deviation event for `0 < α < 1` (Appendix D, proof of Lemma 3). -/
theorem dkwPValue_le_iff_ks_ge {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (Q : Measure ℝ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    dkwPValue x Q ≤ α ↔
      Real.sqrt (1 / (2 * (Fintype.card κ : ℝ)) * Real.log (2 / α)) ≤
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q := by
  set n : ℝ := (Fintype.card κ : ℝ)
  set T : ℝ := kolmogorovSmirnovDist
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hT_nn : 0 ≤ T := kolmogorovSmirnovDist_nonneg _ Q
  rw [dkwPValue_def, min_le_iff]
  have hmin : (1 ≤ α ∨ 2 * Real.exp (-2 * n * T ^ 2) ≤ α) ↔
      2 * Real.exp (-2 * n * T ^ 2) ≤ α := by
    simp only [not_le.mpr hα₁, false_or]
  rw [hmin]
  have hexp : 2 * Real.exp (-2 * n * T ^ 2) ≤ α ↔
      -2 * n * T ^ 2 ≤ Real.log (α / 2) := by
    have hdiv : 2 * Real.exp (-2 * n * T ^ 2) ≤ α ↔
        Real.exp (-2 * n * T ^ 2) ≤ α / 2 := by
      constructor <;> intro h <;> linarith
    rw [hdiv, ← Real.exp_log (div_pos hα₀ zero_lt_two), Real.exp_le_exp]
    rw [Real.exp_log (div_pos hα₀ zero_lt_two)]
  have hlog : Real.log (α / 2) = -Real.log (2 / α) := by
    rw [← inv_div (2 : ℝ) α, Real.log_inv]
  rw [hexp, hlog]
  have halg : -2 * n * T ^ 2 ≤ -Real.log (2 / α) ↔
      1 / (2 * n) * Real.log (2 / α) ≤ T ^ 2 := by
    constructor <;> intro h
    · have hmul : Real.log (2 / α) ≤ (2 * n) * T ^ 2 := by linarith
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      linarith
    · rw [one_div, inv_mul_le_iff₀ (by positivity)] at h
      linarith
  rw [halg, Real.sqrt_le_iff]
  exact ⟨fun h ↦ ⟨hT_nn, h⟩, fun h ↦ h.2⟩

/-- Strict dual of `dkwPValue_le_iff_ks_ge` for `0 < α < 1`. -/
theorem lt_dkwPValue_iff_ks_lt {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (Q : Measure ℝ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    α < dkwPValue x Q ↔
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q <
        Real.sqrt (1 / (2 * (Fintype.card κ : ℝ)) * Real.log (2 / α)) := by
  rw [← not_le, ← not_le, dkwPValue_le_iff_ks_ge x Q hα₀ hα₁]

/-- **Lemma 3** (`lem:pval_valid_insample`): under i.i.d. sampling from `Q`, `dkwPValue` is
super-uniform on `(0, 1)`. -/
theorem dkwPValue_superuniform {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : iIndepFun X μ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    μ.real {ω | dkwPValue (fun i ↦ X i ω) Q ≤ α} ≤ α := by
  rcases hα with ⟨hα₀, hα₁⟩
  set η : ℝ := Real.sqrt (1 / (2 * (Fintype.card κ : ℝ)) * Real.log (2 / α))
  have hset : {ω | dkwPValue (fun i ↦ X i ω) Q ≤ α} =
      {ω | η ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} := by
    ext ω
    exact dkwPValue_le_iff_ks_ge (fun i ↦ X i ω) Q hα₀ hα₁
  rw [hset]
  refine (measureReal_kolmogorovSmirnovDist_ge_le hX hmap hindep (Real.sqrt_nonneg _)).trans ?_
  have hlog_pos : 0 ≤ Real.log (2 / α) :=
    Real.log_nonneg (by rw [le_div_iff₀ hα₀]; linarith)
  have hn_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hη_sq : η ^ 2 = 1 / (2 * (Fintype.card κ : ℝ)) * Real.log (2 / α) :=
    Real.sq_sqrt (mul_nonneg (by positivity) hlog_pos)
  have hexp_arg : -2 * (Fintype.card κ : ℝ) * η ^ 2 = Real.log (α / 2) := by
    rw [hη_sq]
    have hlog_eq : -Real.log (2 / α) = Real.log (α / 2) := by
      rw [← inv_div (2 : ℝ) α, Real.log_inv]
    calc
      -2 * (Fintype.card κ : ℝ) * (1 / (2 * (Fintype.card κ : ℝ)) * Real.log (2 / α))
          = -Real.log (2 / α) := by field_simp
      _ = Real.log (α / 2) := hlog_eq
  rw [hexp_arg, Real.exp_log (div_pos hα₀ zero_lt_two)]
  linarith

/-- Extended super-uniformity of `dkwPValue` for all `α ≥ 0`. -/
theorem dkwPValue_superuniform_of_nonneg {Ω κ : Type*}
    [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : iIndepFun X μ) {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | dkwPValue (fun i ↦ X i ω) Q ≤ α} ≤ α := by
  rcases hα.eq_or_lt with rfl | hα₀
  · have hempty : {ω | dkwPValue (fun i ↦ X i ω) Q ≤ 0} = ∅ := by
      ext ω
      simp only [Set.mem_empty_iff_false, iff_false]
      exact not_le.mpr (dkwPValue_pos (fun i ↦ X i ω) Q)
    rw [hempty, measureReal_empty]
  · by_cases hα₁ : α < 1
    · exact dkwPValue_superuniform hX hmap hindep ⟨hα₀, hα₁⟩
    · exact measureReal_le_one.trans (not_lt.mp hα₁)

/-- Under i.i.d. sampling from `Q`, `dkwPValue` is a canonical p-variable
(`PaperLib.ProbabilityTheory.IsPVariable`) under `μ`. -/
theorem dkwPValue_isPVariable {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : iIndepFun X μ) :
    PaperLib.ProbabilityTheory.IsPVariable (fun ω ↦ dkwPValue (fun i ↦ X i ω) Q) μ := by
  refine ⟨((measurable_dkwPValue Q).comp (measurable_pi_iff.mpr hX)).aemeasurable,
    Eventually.of_forall fun ω ↦ (dkwPValue_pos (fun i ↦ X i ω) Q).le,
    Eventually.of_forall fun ω ↦ dkwPValue_le_one (fun i ↦ X i ω) Q,
    fun _ hα ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (dkwPValue_superuniform_of_nonneg hX hmap hindep hα.1)⟩

end DkwPValueValidity

/-! ### 2. E-Calibrator Measurability and P-to-E Validity -/

section ECalibratorValidity

/-- Restricting an e-calibrator to `[0, 1]` yields a measurable function into `ℝ≥0∞`. -/
theorem IsECalibrator.measurable_restrict_Icc {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f) :
    Measurable (fun u : Set.Icc (0 : ℝ) 1 ↦ f u) := by
  refine measurable_of_Ici fun t ↦ ?_
  have hpre : (fun u : Set.Icc (0 : ℝ) 1 ↦ f u) ⁻¹' Set.Ici t =
      Subtype.val ⁻¹' {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ t ≤ f u} := by
    ext ⟨u, hu⟩
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨hu, h⟩, fun h ↦ h.2⟩
  rw [hpre]
  exact (hf.isClosed_superlevel t).measurableSet.preimage measurable_subtype_coe

/-- Composition of an e-calibrator with a measurable `[0, 1]`-valued random variable is
measurable. -/
theorem IsECalibrator.measurable_comp {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f) {p : Ω → ℝ} (hp : Measurable p)
    (hpIcc : ∀ ω, p ω ∈ Set.Icc (0 : ℝ) 1) :
    Measurable (fun ω ↦ f (p ω)) := by
  refine measurable_of_Ici fun t ↦ ?_
  have hpre : (fun ω ↦ f (p ω)) ⁻¹' Set.Ici t =
      p ⁻¹' {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ t ≤ f u} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨hpIcc ω, h⟩, fun h ↦ h.2⟩
  rw [hpre]
  exact (hf.isClosed_superlevel t).measurableSet.preimage hp

/-- Composition of an e-calibrator with a measurable random variable taking values in `[0, 1]`
almost everywhere is `AEMeasurable`. -/
theorem IsECalibrator.aemeasurable_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f) {p : Ω → ℝ} (hp : Measurable p)
    (hp_ae : ∀ᵐ ω ∂μ, p ω ∈ Set.Icc (0 : ℝ) 1) :
    AEMeasurable (fun ω ↦ f (p ω)) μ := by
  let p' : Ω → ℝ := fun ω ↦ max 0 (min 1 (p ω))
  have hp'm : Measurable p' := measurable_const.max (measurable_const.min hp)
  have hp'Icc : ∀ ω, p' ω ∈ Set.Icc (0 : ℝ) 1 := fun ω ↦ by
    refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hm : Measurable (fun ω ↦ f (p' ω)) := hf.measurable_comp hp'm hp'Icc
  refine hm.aemeasurable.congr ?_
  filter_upwards [hp_ae] with ω hω
  dsimp only [p']
  rw [min_eq_right hω.2, max_eq_right hω.1]

private lemma isPVariable_of_ae_Ioc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Ω → ℝ}
    (hp : Measurable p) (hp_ae : ∀ᵐ ω ∂μ, 0 < p ω ∧ p ω ≤ 1)
    (hsuper : ∀ α ∈ Set.Ioo (0 : ℝ) 1, μ.real {ω | p ω ≤ α} ≤ α) :
    PaperLib.ProbabilityTheory.IsPVariable p μ := by
  refine ⟨hp.aemeasurable, hp_ae.mono fun _ h ↦ h.1.le, hp_ae.mono fun _ h ↦ h.2, fun α hα ↦ ?_⟩
  rcases hα.1.eq_or_lt with rfl | hα₀
  · have hnull : μ {ω | p ω ≤ 0} = 0 :=
      measure_mono_null (fun _ h ↦ not_lt.mpr h) (ae_iff.mp (hp_ae.mono fun _ h ↦ h.1))
    simp [hnull]
  · rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hα₁ : α < 1
    · exact hsuper α ⟨hα₀, hα₁⟩
    · exact measureReal_le_one.trans (not_lt.mp hα₁)

/-- **E-calibrator validity (`eq:e_val_general_new`, extended-real integral)**: any e-calibrator
applied to a super-uniform random variable in `(0, 1]` a.e. has Lebesgue integral at most `1`. -/
theorem IsECalibrator.lintegral_comp_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f)
    {p : Ω → ℝ} (hp : Measurable p) (hp_ae : ∀ᵐ ω ∂μ, 0 < p ω ∧ p ω ≤ 1)
    (hsuper : ∀ α ∈ Set.Ioo (0 : ℝ) 1, μ.real {ω | p ω ≤ α} ≤ α) :
    ∫⁻ ω, f (p ω) ∂μ ≤ 1 :=
  (isPVariable_of_ae_Ioc hp hp_ae hsuper).lintegral_comp_le_one hf.isPToECalibrator

/-- **E-calibrator validity (`eq:e_val_general_new`, e-variable form)**: `(f (p ·)).toReal` is a
valid e-variable under `μ`. -/
theorem IsECalibrator.isEVariable_comp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f)
    {p : Ω → ℝ} (hp : Measurable p) (hp_ae : ∀ᵐ ω ∂μ, 0 < p ω ∧ p ω ≤ 1)
    (hsuper : ∀ α ∈ Set.Ioo (0 : ℝ) 1, μ.real {ω | p ω ≤ α} ≤ α) :
    IsEVariable (fun ω ↦ (f (p ω)).toReal) μ :=
  (isPVariable_of_ae_Ioc hp hp_ae hsuper).isEVariable_toReal_comp hf.isPToECalibrator

/-- Specialization of `IsECalibrator.isEVariable_comp` to the in-sample DKW p-value
`dkwPValue`. -/
theorem IsECalibrator.isEVariable_dkwPValue {Ω κ : Type*}
    [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : iIndepFun X μ) {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f) :
    IsEVariable (fun ω ↦ (f (dkwPValue (fun i ↦ X i ω) Q)).toReal) μ :=
  (dkwPValue_isPVariable hX hmap hindep).isEVariable_toReal_comp hf.isPToECalibrator

end ECalibratorValidity

/-! ### 3. Test Inversion, Confidence Band Inclusion, and Boundary Counterexample -/

section TestInversion

/-- Test inversion equivalence (`eq:eby_threshold_general_new`):
`f(p_k(F)) < K / (δ |K|) ↔ f⁻¹(K / (δ |K|)) < p_k(F)`. -/
theorem psBand_test_inversion_iff {κ : Type*} [Fintype κ] [Nonempty κ]
    {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f) (xFull : κ → ℝ) (Q : Measure ℝ)
    (K kCard : ℕ) (δ : ℝ) :
    f (dkwPValue xFull Q) < ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ))) ↔
      calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) <
        dkwPValue xFull Q :=
  hf.apply_lt_iff_calibratorInv_lt_of_pos _ (dkwPValue_pos xFull Q) (dkwPValue_le_one xFull Q)

private lemma calibratorInv_threshold_lt_one {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f)
    {K kCard : ℕ} (hkCard : 1 ≤ kCard) (hkK : kCard ≤ K)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) < 1 := by
  have hkCard_pos : (0 : ℝ) < (kCard : ℝ) := Nat.cast_pos.mpr hkCard
  have hkK_le : (kCard : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hkK
  have hy_gt_one : 1 < (K : ℝ) / (δ * (kCard : ℝ)) := by
    rw [one_lt_div (mul_pos hδ₀ hkCard_pos)]
    nlinarith
  have hy_pos : 0 < (K : ℝ) / (δ * (kCard : ℝ)) := zero_lt_one.trans hy_gt_one
  refine (hf.calibratorInv_le_inv hy_pos).trans_lt ?_
  rw [one_div_lt hy_pos zero_lt_one, div_one]
  exact hy_gt_one

/-- When `0 < f⁻¹(K / (δ |K|))`, strict test acceptance `f(p_k(F)) < K / (δ |K|)` is equivalent
to `T_k(F) < ε_k`. -/
theorem psBand_lt_width_iff_of_pos {κ : Type*} [Fintype κ] [Nonempty κ]
    {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f) (xFull : κ → ℝ) (Q : Measure ℝ)
    {K kCard : ℕ} (hkCard : 1 ≤ kCard) (hkK : kCard ≤ K)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hpos : 0 < calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ))))) :
    f (dkwPValue xFull Q) < ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ))) ↔
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype xFull : Measure ℝ) Q <
        psWidthReal f (Fintype.card κ) K kCard δ := by
  have hlt1 : calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) < 1 :=
    calibratorInv_threshold_lt_one hf hkCard hkK hδ₀ hδ₁
  rw [psBand_test_inversion_iff hf xFull Q K kCard δ,
    lt_dkwPValue_iff_ks_lt xFull Q hpos hlt1, psWidthReal_def]

/-- Exact band-width characterization of strict e-value test acceptance:
`f(p_k(F)) < K / (δ |K|) ↔ f⁻¹(K / (δ |K|)) = 0 ∨ T_k(F) < ε_k`. -/
theorem psBand_lt_width_iff {κ : Type*} [Fintype κ] [Nonempty κ]
    {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f) (xFull : κ → ℝ) (Q : Measure ℝ)
    {K kCard : ℕ} (hkCard : 1 ≤ kCard) (hkK : kCard ≤ K)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    f (dkwPValue xFull Q) < ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ))) ↔
      calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) = 0 ∨
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype xFull : Measure ℝ) Q <
          psWidthReal f (Fintype.card κ) K kCard δ := by
  rcases (calibratorInv_nonneg f
      (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ))))).eq_or_lt with hzero | hpos
  · simp only [← hzero, true_or, iff_true]
    rw [psBand_test_inversion_iff hf xFull Q K kCard δ, ← hzero]
    exact dkwPValue_pos xFull Q
  · simp only [hpos.ne', false_or]
    exact psBand_lt_width_iff_of_pos hf xFull Q hkCard hkK hδ₀ hδ₁ hpos

/-- Contrapositive characterization of e-value rejection:
`K / (δ |K|) ≤ f(p_k(F)) ↔ 0 < f⁻¹(K / (δ |K|)) ∧ ε_k ≤ T_k(F)`. -/
theorem psBand_ge_width_iff {κ : Type*} [Fintype κ] [Nonempty κ]
    {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f) (xFull : κ → ℝ) (Q : Measure ℝ)
    {K kCard : ℕ} (hkCard : 1 ≤ kCard) (hkK : kCard ≤ K)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ))) ≤ f (dkwPValue xFull Q) ↔
      0 < calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) ∧
        psWidthReal f (Fintype.card κ) K kCard δ ≤
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype xFull : Measure ℝ) Q := by
  have hlt := psBand_lt_width_iff hf xFull Q hkCard hkK hδ₀ hδ₁
  rw [← not_lt, hlt, not_or, not_lt]
  have hnn : 0 ≤ calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) :=
    calibratorInv_nonneg _ _
  exact and_congr ⟨fun h ↦ lt_of_le_of_ne hnn (Ne.symm h), fun h ↦ h.ne'⟩ Iff.rfl

/-- Uniform coverage of the PS-DME band `[psBandLower, psBandUpper]` over all `t : ℝ` is
equivalent to either `calibratorInv f (K / (δ |K|)) = 0` or the Kolmogorov–Smirnov distance being
at most `psWidthReal`. -/
theorem mem_psBand_iff_ks_le {κ : Type*} [Fintype κ] [Nonempty κ]
    (f : ℝ → ℝ≥0∞) (xFull : κ → ℝ) (Q : Measure ℝ) (K kCard : ℕ) (δ : ℝ) :
    (∀ t : ℝ, psBandLower f xFull K kCard δ t ≤ cdf Q t ∧
        cdf Q t ≤ psBandUpper f xFull K kCard δ t) ↔
      calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) = 0 ∨
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype xFull : Measure ℝ) Q ≤
          psWidthReal f (Fintype.card κ) K kCard δ := by
  have hnot := not_congr (exists_not_mem_psBand_iff f xFull Q K kCard δ)
  rw [not_exists_not, not_and_or, not_lt, not_lt] at hnot
  have hnn := calibratorInv_nonneg f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ))))
  exact hnot.trans (or_congr ⟨fun h ↦ le_antisymm h hnn, fun h ↦ h.le⟩ Iff.rfl)

/-- Strict e-value test acceptance implies inclusion in the closed PS-DME band `[L_k, U_k]`. -/
theorem mem_psBand_of_eValue_lt {κ : Type*} [Fintype κ] [Nonempty κ]
    {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f) (xFull : κ → ℝ) (Q : Measure ℝ)
    {K kCard : ℕ} (hkCard : 1 ≤ kCard) (hkK : kCard ≤ K)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hlt : f (dkwPValue xFull Q) < ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) :
    ∀ t : ℝ, psBandLower f xFull K kCard δ t ≤ cdf Q t ∧
      cdf Q t ≤ psBandUpper f xFull K kCard δ t := by
  by_contra hnot
  have hmis : ∃ t : ℝ, ¬ (psBandLower f xFull K kCard δ t ≤ cdf Q t ∧
      cdf Q t ≤ psBandUpper f xFull K kCard δ t) := not_forall.mp hnot
  have hks := (exists_not_mem_psBand_iff f xFull Q K kCard δ).mp hmis
  rcases (psBand_lt_width_iff hf xFull Q hkCard hkK hδ₀ hδ₁).mp hlt with hzero | hlt_ks
  · linarith [hks.1]
  · linarith [hks.2]

/-- Miscoverage of the closed PS-DME band implies e-value rejection
`ENNReal.ofReal (K / (δ |K|)) ≤ f(p_k(F))`. -/
theorem miscoverage_implies_eValue_ge {κ : Type*} [Fintype κ] [Nonempty κ]
    {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f) (xFull : κ → ℝ) (Q : Measure ℝ)
    {K kCard : ℕ} (hkCard : 1 ≤ kCard) (hkK : kCard ≤ K)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hmis : ∃ t : ℝ, ¬ (psBandLower f xFull K kCard δ t ≤ cdf Q t ∧
      cdf Q t ≤ psBandUpper f xFull K kCard δ t)) :
    ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ))) ≤ f (dkwPValue xFull Q) := by
  by_contra hnot
  have hcov := mem_psBand_of_eValue_lt hf xFull Q hkCard hkK hδ₀ hδ₁ (not_le.mp hnot)
  rcases hmis with ⟨t, ht⟩
  exact ht (hcov t)

/-- Real-valued version of `miscoverage_implies_eValue_ge`. -/
theorem miscoverage_implies_toReal_eValue_ge {κ : Type*} [Fintype κ] [Nonempty κ]
    {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f) (xFull : κ → ℝ) (Q : Measure ℝ)
    {K kCard : ℕ} (hkCard : 1 ≤ kCard) (hkK : kCard ≤ K)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hmis : ∃ t : ℝ, ¬ (psBandLower f xFull K kCard δ t ≤ cdf Q t ∧
      cdf Q t ≤ psBandUpper f xFull K kCard δ t)) :
    (K : ℝ) / (δ * (kCard : ℝ)) ≤ (f (dkwPValue xFull Q)).toReal := by
  have hle := miscoverage_implies_eValue_ge hf xFull Q hkCard hkK hδ₀ hδ₁ hmis
  have hlt_top : f (dkwPValue xFull Q) < ⊤ :=
    hf.apply_lt_top (dkwPValue_pos xFull Q) (dkwPValue_le_one xFull Q)
  have hnn : 0 ≤ (K : ℝ) / (δ * (kCard : ℝ)) := by positivity
  rw [← ENNReal.toReal_ofReal hnn]
  exact ENNReal.toReal_mono hlt_top.ne hle

/-- `powerCalibrator (1 / 2)` is a valid e-calibrator. -/
lemma isECalibrator_powerCalibrator_half :
    IsECalibrator (powerCalibrator (1 / 2 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hfun : powerCalibrator (1 / 2 : ℝ) =
        PaperLib.ProbabilityTheory.powerPToECalibrator (1 - (1 / 2 : ℝ)) :=
      funext (powerCalibrator_def (1 / 2 : ℝ))
    rw [hfun]
    exact PaperLib.ProbabilityTheory.antitoneOn_powerPToECalibrator ⟨by norm_num, by norm_num⟩
  · intro x hx t ht
    rcases hx.1.eq_or_lt with rfl | hx_pos
    · rw [powerCalibrator_zero] at ht
      exact absurd ht (not_lt_of_ge le_top)
    · have hcont : ContinuousWithinAt
          (fun u : ℝ ↦ ENNReal.ofReal ((1 - (1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ))))
          (Set.Icc (0 : ℝ) 1) x := by
        refine (ENNReal.continuous_ofReal.continuousAt.comp ?_).continuousWithinAt
        refine continuousAt_const.mul ?_
        exact Real.continuousAt_rpow_const x (-(1 / 2 : ℝ)) (Or.inl hx_pos.ne')
      have hnhds : Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Icc (0 : ℝ) 1] x :=
        nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx_pos)
      have hev : (fun u : ℝ ↦ ENNReal.ofReal ((1 - (1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ))))
          =ᶠ[𝓝[Set.Icc (0 : ℝ) 1] x] powerCalibrator (1 / 2 : ℝ) := by
        filter_upwards [hnhds, self_mem_nhdsWithin] with u hu₀ huIcc
        exact (powerCalibrator_of_mem_Ioc _ ⟨hu₀, huIcc.2⟩).symm
      have hcont' : ContinuousWithinAt (powerCalibrator (1 / 2 : ℝ)) (Set.Icc (0 : ℝ) 1) x :=
        hcont.congr_of_eventuallyEq hev.symm
          (powerCalibrator_of_mem_Ioc (1 / 2 : ℝ) ⟨hx_pos, hx.2⟩)
      exact hcont'.upperSemicontinuousWithinAt t ht
  · rw [← setLIntegral_congr Ioo_ae_eq_Icc]
    have hfun : powerCalibrator (1 / 2 : ℝ) =
        PaperLib.ProbabilityTheory.powerPToECalibrator (1 - (1 / 2 : ℝ)) :=
      funext (powerCalibrator_def (1 / 2 : ℝ))
    rw [hfun]
    exact (PaperLib.ProbabilityTheory.setLIntegral_powerPToECalibrator_Ioo
      (κ := 1 - (1 / 2 : ℝ)) (by norm_num)).le

/-- Boundary counterexample separating the open e-value test inversion set
`{F : E_k(F) < K / (δ |K|)}` from the closed PS-DME confidence band `[L_k, U_k]` (`=` vs `⊇` in
Eq. `eq:eby_threshold_general_new`): at exact equality `T_k(F) = ε_k` (with `κ = Fin 8`,
fair Bernoulli `{0, 1}`, `powerCalibrator (1 / 2)`, `K = |K| = 1`, `δ = 2 √2 exp(-2)`),
the true distribution `Q` lies in `[L_k, U_k]` everywhere yet fails `E_k(Q) < K / (δ |K|)`. -/
theorem exists_mem_psBand_not_eValue_lt :
    ∃ (κ : Type) (_ : Fintype κ) (_ : Nonempty κ)
      (xFull : κ → ℝ) (Q : Measure ℝ) (_ : IsProbabilityMeasure Q)
      (f : ℝ → ℝ≥0∞) (_ : IsECalibrator f) (K kCard : ℕ) (δ : ℝ),
      1 ≤ kCard ∧ kCard ≤ K ∧ 0 < δ ∧ δ < 1 ∧
      (∀ t : ℝ, psBandLower f xFull K kCard δ t ≤ cdf Q t ∧
        cdf Q t ≤ psBandUpper f xFull K kCard δ t) ∧
      ¬ (f (dkwPValue xFull Q) < ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  let Q : Measure ℝ := bernoulliMeasure (0 : ℝ) 1 pHalf
  let xFull : Fin 8 → ℝ := fun _ ↦ 1
  let f : ℝ → ℝ≥0∞ := powerCalibrator (1 / 2 : ℝ)
  let δ : ℝ := 2 * Real.sqrt 2 * Real.exp (-2)
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  have hf_cal : IsECalibrator f := isECalibrator_powerCalibrator_half
  have hδ₀ : 0 < δ := by positivity
  have hδ₁ : δ < 1 := by
    have hsqrt2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
      calc
        (4 : ℝ) = 2 * 2 := by norm_num
        _ < Real.exp 1 * Real.exp 1 := mul_lt_mul' h1.le h1 zero_le_two (Real.exp_pos 1)
        _ = Real.exp (1 + 1) := (Real.exp_add 1 1).symm
        _ = Real.exp 2 := by norm_num
    have hexp_neg2 : Real.exp (-2) < 1 / 4 := by
      have hmul_eq : Real.exp (-2) * Real.exp 2 = 1 := by
        rw [← Real.exp_add]; norm_num
      have hmul_lt : 4 * Real.exp (-2) < 1 := by
        nlinarith [Real.exp_pos (-2)]
      linarith
    dsimp only [δ]
    nlinarith [Real.sqrt_nonneg 2]
  have hcdfQ : ∀ t : ℝ, cdf Q t = if t < 0 then 0 else if t < 1 then (1 / 2 : ℝ) else 1 := by
    intro t
    rw [cdf_eq_real]
    by_cases ht0 : t < 0
    · simp only [ht0, ↓reduceIte]
      exact bernoulliMeasure_real_apply_of_notMem_of_notMem pHalf measurableSet_Iic
        (by simp [ht0] : (0 : ℝ) ∉ Set.Iic t)
        (by simp; linarith : (1 : ℝ) ∉ Set.Iic t)
    · simp only [ht0, ↓reduceIte]
      have ht0_le : 0 ≤ t := not_lt.mp ht0
      by_cases ht1 : t < 1
      · simp only [ht1, ↓reduceIte]
        have h := bernoulliMeasure_real_apply_of_mem_of_notMem pHalf measurableSet_Iic
          (by simp [ht0_le] : (0 : ℝ) ∈ Set.Iic t)
          (by simp [ht1] : (1 : ℝ) ∉ Set.Iic t)
        simpa [Q, pHalf] using h
      · simp only [ht1, ↓reduceIte]
        exact bernoulliMeasure_real_apply_of_mem_of_mem pHalf measurableSet_Iic
          (by simp [ht0_le] : (0 : ℝ) ∈ Set.Iic t)
          (by simp [not_lt.mp ht1] : (1 : ℝ) ∈ Set.Iic t)
  have hcdf_emp : ∀ t : ℝ,
      empiricalCdfOfFintype xFull t = if t < 1 then (0 : ℝ) else 1 := by
    intro t
    rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
    by_cases ht1 : t < 1
    · simp only [ht1, ↓reduceIte]
      have h0 : ∀ i : Fin 8, (Set.Iic t).indicator (1 : ℝ → ℝ) (xFull i) = 0 := fun i ↦
        Set.indicator_of_notMem (by simp [xFull, ht1]) _
      simp [h0]
    · simp only [ht1, ↓reduceIte]
      have h1 : ∀ i : Fin 8, (Set.Iic t).indicator (1 : ℝ → ℝ) (xFull i) = 1 := fun i ↦ by
        rw [Set.indicator_of_mem (by simp [xFull, not_lt.mp ht1])]; simp
      simp [h1]
  have hks_eq : kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype xFull : Measure ℝ) Q = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [kolmogorovSmirnovDist_le_iff]
      intro t
      rw [← empiricalCdfOfFintype_def, hcdf_emp t, hcdfQ t]
      by_cases ht0 : t < 0
      · have ht1 : t < 1 := ht0.trans (by norm_num)
        simp only [ht0, ht1, ↓reduceIte]
        norm_num
      · by_cases ht1 : t < 1 <;> simp only [ht0, ht1, ↓reduceIte] <;> norm_num
    · have hle := abs_cdf_sub_le_kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype xFull : Measure ℝ) Q 0
      rw [← empiricalCdfOfFintype_def, hcdf_emp 0, hcdfQ 0] at hle
      have h0 : (0 : ℝ) < 1 := by norm_num
      have hn0 : ¬ (0 : ℝ) < 0 := lt_irrefl 0
      simp only [h0, hn0, ↓reduceIte] at hle
      have habs : |(0 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
      rwa [habs] at hle
  have hp_eq : dkwPValue xFull Q = 2 * Real.exp (-4) := by
    rw [dkwPValue_def, Fintype.card_fin, hks_eq]
    have harg : -2 * ((8 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2 = -4 := by norm_num
    rw [harg]
    have hlt1 : 2 * Real.exp (-4) < 1 := by
      have hexp4 : (2 : ℝ) < Real.exp 4 := by
        have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
        have h2 : (4 : ℝ) < Real.exp 2 := by
          calc
            (4 : ℝ) = 2 * 2 := by norm_num
            _ < Real.exp 1 * Real.exp 1 := mul_lt_mul' h1.le h1 zero_le_two (Real.exp_pos 1)
            _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
        calc
          (2 : ℝ) < 4 := by norm_num
          _ < Real.exp 2 := h2
          _ ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 4)]
      exact hexp4
    exact min_eq_right hlt1.le
  have hp_pos : 0 < dkwPValue xFull Q := dkwPValue_pos xFull Q
  have hf_val : f (dkwPValue xFull Q) = ENNReal.ofReal (((1 : ℕ) : ℝ) / (δ * ((1 : ℕ) : ℝ))) := by
    dsimp only [f]
    rw [powerCalibrator_of_mem_Ioc _ ⟨hp_pos, dkwPValue_le_one xFull Q⟩, hp_eq]
    congr 1
    have hsqrt_p : Real.sqrt (2 * Real.exp (-4)) = Real.sqrt 2 * Real.exp (-2) := by
      rw [Real.sqrt_mul zero_le_two,
        show (-4 : ℝ) = (-2) + (-2) by norm_num, Real.exp_add, ← sq,
        Real.sqrt_sq (Real.exp_pos (-2)).le]
    have hrpow : (2 * Real.exp (-4)) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (2 * Real.exp (-4)))⁻¹ := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    rw [hrpow, hsqrt_p]
    dsimp only [δ]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have he2 : Real.exp (-2) ≠ 0 := (Real.exp_pos (-2)).ne'
    field_simp
    norm_num
  have hcov : ∀ t : ℝ, psBandLower f xFull 1 1 δ t ≤ cdf Q t ∧
      cdf Q t ≤ psBandUpper f xFull 1 1 δ t := by
    by_contra hnot
    have hmis : ∃ t : ℝ, ¬ (psBandLower f xFull 1 1 δ t ≤ cdf Q t ∧
        cdf Q t ≤ psBandUpper f xFull 1 1 δ t) := not_forall.mp hnot
    have hks := (exists_not_mem_psBand_iff f xFull Q 1 1 δ).mp hmis
    have hinv_eq : calibratorInv f (ENNReal.ofReal (((1 : ℕ) : ℝ) / (δ * ((1 : ℕ) : ℝ)))) =
        dkwPValue xFull Q := by
      have h1 : dkwPValue xFull Q ≤
          calibratorInv f (ENNReal.ofReal (((1 : ℕ) : ℝ) / (δ * ((1 : ℕ) : ℝ)))) := by
        refine le_calibratorInv_of_le f _ (dkwPValue_mem_Icc xFull Q) ?_
        rw [hf_val]
      have h2 : calibratorInv f (ENNReal.ofReal (((1 : ℕ) : ℝ) / (δ * ((1 : ℕ) : ℝ)))) ≤
          dkwPValue xFull Q := by
        rw [calibratorInv_def]
        refine csSup_le ⟨dkwPValue xFull Q, dkwPValue_mem_Icc xFull Q, ?_⟩ fun u hu ↦ ?_
        · rw [hf_val]
        · rcases hu.1.1.eq_or_lt with rfl | hu_pos
          · exact hp_pos.le
          · have hle_real : ((1 : ℕ) : ℝ) / (δ * ((1 : ℕ) : ℝ)) ≤
                (1 - (1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) := by
              have hle_enn := hu.2
              dsimp only [f] at hle_enn
              rw [powerCalibrator_of_mem_Ioc _ ⟨hu_pos, hu.1.2⟩] at hle_enn
              exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
            have hsqrt_le : Real.sqrt u ≤ Real.sqrt 2 * Real.exp (-2) := by
              rw [Real.rpow_neg hu_pos.le, ← Real.sqrt_eq_rpow] at hle_real
              have hmul : (((1 : ℕ) : ℝ) / (δ * ((1 : ℕ) : ℝ))) * (δ * (2 * Real.sqrt u)) ≤
                  ((1 - (1 / 2 : ℝ)) * (Real.sqrt u)⁻¹) * (δ * (2 * Real.sqrt u)) :=
                mul_le_mul_of_nonneg_right hle_real (by positivity)
              have hsqrt_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
              have hδ_ne : δ ≠ 0 := hδ₀.ne'
              field_simp at hmul
              dsimp only [δ] at hmul
              linarith
            have hsq := mul_self_le_mul_self (Real.sqrt_nonneg u) hsqrt_le
            rw [Real.mul_self_sqrt hu_pos.le] at hsq
            rw [hp_eq]
            calc
              u ≤ (Real.sqrt 2 * Real.exp (-2)) * (Real.sqrt 2 * Real.exp (-2)) := hsq
              _ = (Real.sqrt 2) ^ 2 * (Real.exp (-2)) ^ 2 := by ring
              _ = 2 * Real.exp (-4) := by
                rw [Real.sq_sqrt zero_le_two, sq, ← Real.exp_add]; norm_num
      exact le_antisymm h2 h1
    have hw_eq : psWidthReal f (Fintype.card (Fin 8)) 1 1 δ = 1 / 2 := by
      rw [psWidthReal_def, Fintype.card_fin, hinv_eq, hp_eq]
      have hdiv : 2 / (2 * Real.exp (-4)) = Real.exp 4 := by
        rw [Real.exp_neg, div_mul_eq_div_div, div_self two_ne_zero, one_div, inv_inv]
      rw [hdiv, Real.log_exp,
        show (1 / (2 * ((8 : ℕ) : ℝ)) * 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    linarith [hks.2, hks_eq, hw_eq]
  refine ⟨Fin 8, inferInstance, inferInstance, xFull, Q, hQ_prob, f, hf_cal, 1, 1, δ,
    le_rfl, le_rfl, hδ₀, hδ₁, hcov, ?_⟩
  rw [hf_val]
  exact lt_irrefl _

/-- Negation of the universal strict test-inversion equivalence
`(∀ t, psBandLower f xFull K kCard δ t ≤ cdf Q t ∧ cdf Q t ≤ psBandUpper f xFull K kCard δ t) ↔`
`f (dkwPValue xFull Q) < ENNReal.ofReal (K / (δ * kCard))`,
deduced directly from `exists_mem_psBand_not_eValue_lt`. -/
theorem not_forall_mem_psBand_iff_eValue_lt :
    ¬ ∀ (κ : Type) [Fintype κ] [Nonempty κ] (xFull : κ → ℝ) (Q : Measure ℝ)
      [IsProbabilityMeasure Q] (f : ℝ → ℝ≥0∞), IsECalibrator f →
      ∀ (K kCard : ℕ), 1 ≤ kCard → kCard ≤ K → ∀ (δ : ℝ), 0 < δ → δ < 1 →
        ((∀ t : ℝ, psBandLower f xFull K kCard δ t ≤ cdf Q t ∧
            cdf Q t ≤ psBandUpper f xFull K kCard δ t) ↔
          f (dkwPValue xFull Q) < ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) := by
  intro hall
  obtain ⟨κ, _, _, xFull, Q, _, f, hf, K, kCard, δ, hkCard, hkK, hδ₀, hδ₁, hcov, hnot⟩ :=
    exists_mem_psBand_not_eValue_lt
  exact hnot ((hall κ xFull Q f hf K kCard hkCard hkK δ hδ₀ hδ₁).mp hcov)

end TestInversion

/-! ### 4. Theorem 1: General E-Variable FCR Inequality and Full-Data PS-DME FCR Control -/

section TheoremOneFcr

/-- **General e-variable FCR inequality** (used in Theorem 1 and the Berk–Jones generalization):
if `E k` is an e-variable under `μ` for each model `k : ι` (with no cross-model independence
assumption) and `K / (δ |K|) ≤ E k ω` whenever `k ∈ Ksel ω` and `ω ∈ O k`, then
`fcr μ Ksel O ≤ δ`. -/
theorem ps_dme_fcr_le_of_valid_pval {ι Ω : Type*}
    [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Ksel : Ω → Finset ι) (hK : ∀ A : Finset ι, MeasurableSet {ω | Ksel ω = A})
    (O : ι → Set Ω) (hO : ∀ k : ι, MeasurableSet (O k))
    (E : ι → Ω → ℝ) (hE : ∀ k : ι, IsEVariable (E k) μ)
    {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ ω : Ω, ∀ k ∈ Ksel ω, ω ∈ O k →
      (Fintype.card ι : ℝ) / (δ * (#(Ksel ω) : ℝ)) ≤ E k ω) :
    fcr μ Ksel O ≤ δ := by
  classical
  set K : ℝ := (Fintype.card ι : ℝ)
  have hK_pos : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have hae_nn : ∀ᵐ ω ∂μ, ∀ k : ι, 0 ≤ E k ω := ae_all_iff.mpr fun k ↦ (hE k).ae_nonneg
  have hpoint_ae : ∀ᵐ ω ∂μ, fcp Ksel O ω ≤ δ / K * ∑ k : ι, E k ω := by
    filter_upwards [hae_nn] with ω hE_nn
    by_cases hempty : Ksel ω = ∅
    · rw [fcp_of_empty Ksel O hempty]
      exact mul_nonneg (div_nonneg hδ.le hK_pos.le)
        (Finset.sum_nonneg fun k _ ↦ hE_nn k)
    · have hne : (Ksel ω).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      have hcard_pos_nat : 1 ≤ #(Ksel ω) := Finset.card_pos.mpr hne
      have hcard_pos : (0 : ℝ) < (#(Ksel ω) : ℝ) := Nat.cast_pos.mpr hcard_pos_nat
      have hmax : max (#(Ksel ω)) 1 = #(Ksel ω) := Nat.max_eq_left hcard_pos_nat
      have hterm : ∀ k ∈ Ksel ω,
          (O k).indicator (fun _ ↦ (1 : ℝ)) ω ≤ (δ * (#(Ksel ω) : ℝ) / K) * E k ω := by
        intro k hk
        by_cases hω : ω ∈ O k
        · rw [Set.indicator_of_mem hω]
          have hb := hbound ω k hk hω
          have hpos_coeff : 0 < δ * (#(Ksel ω) : ℝ) / K := by positivity
          calc
            (1 : ℝ) = (δ * (#(Ksel ω) : ℝ) / K) * (K / (δ * (#(Ksel ω) : ℝ))) := by
              field_simp
            _ ≤ (δ * (#(Ksel ω) : ℝ) / K) * E k ω :=
              mul_le_mul_of_nonneg_left hb hpos_coeff.le
        · rw [Set.indicator_of_notMem hω]
          exact mul_nonneg (by positivity) (hE_nn k)
      have hsum_sel : ∑ k ∈ Ksel ω, (O k).indicator (fun _ ↦ (1 : ℝ)) ω ≤
          (δ * (#(Ksel ω) : ℝ) / K) * ∑ k ∈ Ksel ω, E k ω := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm
      have hsum_univ : ∑ k ∈ Ksel ω, E k ω ≤ ∑ k : ι, E k ω :=
        Finset.sum_le_univ_sum_of_nonneg hE_nn
      rw [fcp_def, hmax]
      calc
        ((#(Ksel ω) : ℝ))⁻¹ * ∑ k ∈ Ksel ω, (O k).indicator (fun _ ↦ (1 : ℝ)) ω
            ≤ ((#(Ksel ω) : ℝ))⁻¹ * ((δ * (#(Ksel ω) : ℝ) / K) * ∑ k ∈ Ksel ω, E k ω) :=
              mul_le_mul_of_nonneg_left hsum_sel (by positivity)
        _ = (δ / K) * ∑ k ∈ Ksel ω, E k ω := by field_simp
        _ ≤ (δ / K) * ∑ k : ι, E k ω :=
              mul_le_mul_of_nonneg_left hsum_univ (div_nonneg hδ.le hK_pos.le)
  have hint_fcp : Integrable (fcp Ksel O) μ := integrable_fcp hK hO
  have hint_sum : Integrable (fun ω ↦ δ / K * ∑ k : ι, E k ω) μ :=
    (integrable_finsetSum Finset.univ fun k _ ↦ (hE k).integrable).const_mul _
  rw [fcr_def]
  calc
    ∫ ω, fcp Ksel O ω ∂μ ≤ ∫ ω, δ / K * ∑ k : ι, E k ω ∂μ :=
      integral_mono_ae hint_fcp hint_sum hpoint_ae
    _ = δ / K * ∑ k : ι, ∫ ω, E k ω ∂μ := by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ (hE k).integrable]
    _ ≤ δ / K * ∑ _k : ι, (1 : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hδ.le hK_pos.le)
      exact Finset.sum_le_sum fun k _ ↦ (hE k).integral_le_one
    _ = δ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      change δ / K * K = δ
      field_simp

/-- **Theorem 1** (`theorem:validity_full`, `eq:fcr2`): for any data-dependent pre-selection
rule `Ksel`, any e-calibrator `f`, and any `δ ∈ (0, 1)`, PS-DME achieves `FCR ≤ δ` under
arbitrary cross-model dependence across `(X k)_{k : ι}`. -/
theorem ps_dme_fcr_le {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {κ : ι → Type*} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : ι → Measure ℝ) [∀ k, IsProbabilityMeasure (P k)]
    (X : ∀ k : ι, κ k → Ω → ℝ) (hX : ∀ k i, Measurable (X k i))
    (hmap : ∀ k i, μ.map (X k i) = P k) (hindep : ∀ k, iIndepFun (X k) μ)
    (Ksel : Ω → Finset ι) (hK : ∀ A : Finset ι, MeasurableSet {ω | Ksel ω = A})
    {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    fcr μ Ksel (miscoverageEvent P
      (fun k ω x ↦ psBandLower f (fun i ↦ X k i ω) (Fintype.card ι) (#(Ksel ω)) δ x)
      (fun k ω x ↦ psBandUpper f (fun i ↦ X k i ω) (Fintype.card ι) (#(Ksel ω)) δ x)) ≤ δ := by
  classical
  let L : ι → Ω → ℝ → ℝ := fun k ω x ↦
    psBandLower f (fun i ↦ X k i ω) (Fintype.card ι) (#(Ksel ω)) δ x
  let U : ι → Ω → ℝ → ℝ := fun k ω x ↦
    psBandUpper f (fun i ↦ X k i ω) (Fintype.card ι) (#(Ksel ω)) δ x
  let O : ι → Set Ω := miscoverageEvent P L U
  let E : ι → Ω → ℝ := fun k ω ↦ (f (dkwPValue (fun i ↦ X k i ω) (P k))).toReal
  have hE : ∀ k : ι, IsEVariable (E k) μ := fun k ↦
    hf.isEVariable_dkwPValue (hX k) (hmap k) (hindep k)
  have hO : ∀ k : ι, MeasurableSet (O k) := by
    intro k
    have hks_m : Measurable (fun ω ↦ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X k i ω) : Measure ℝ)
        (P k)) :=
      (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype (P k)).comp
        (measurable_pi_iff.mpr (hX k))
    have hO_eq : O k = ⋃ A : Finset ι, ({ω | Ksel ω = A} ∩
        ({ω | 0 < calibratorInv f (ENNReal.ofReal ((Fintype.card ι : ℝ) / (δ * (#A : ℝ))))} ∩
          {ω | psWidthReal f (Fintype.card (κ k)) (Fintype.card ι) (#A) δ <
            kolmogorovSmirnovDist
              (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X k i ω) : Measure ℝ)
              (P k)})) := by
      ext ω
      simp only [O, mem_miscoverageEvent_iff, L, U, exists_not_mem_psBand_iff,
        Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨Ksel ω, rfl, h⟩
      · rintro ⟨A, hA, h⟩
        rwa [hA]
    rw [hO_eq]
    refine MeasurableSet.iUnion fun A ↦ (hK A).inter ?_
    exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const hks_m)
  have hbound : ∀ ω : Ω, ∀ k ∈ Ksel ω, ω ∈ O k →
      (Fintype.card ι : ℝ) / (δ * (#(Ksel ω) : ℝ)) ≤ E k ω := by
    intro ω k hk hω
    rw [mem_miscoverageEvent_iff] at hω
    have hkCard : 1 ≤ #(Ksel ω) := Finset.card_pos.mpr ⟨k, hk⟩
    have hkK : #(Ksel ω) ≤ Fintype.card ι := Finset.card_le_univ (Ksel ω)
    exact miscoverage_implies_toReal_eValue_ge hf (fun i ↦ X k i ω) (P k) hkCard hkK hδ₀ hδ₁ hω
  exact ps_dme_fcr_le_of_valid_pval μ Ksel hK O hO E hE hδ₀ hbound

/-- **Full-dataset selection rule specialization of Theorem 1** (`theorem:validity_full`):
for any measurable selection map `S : (∀ k : ι, κ k → ℝ) → Finset ι` applied directly to the
full dataset `ω ↦ fun k i ↦ X k i ω`, the resulting selection rule
`Ksel := fun ω ↦ S (fun k i ↦ X k i ω)` achieves `FCR ≤ δ`. -/
theorem ps_dme_fcr_le_of_selection_rule {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {κ : ι → Type*} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : ι → Measure ℝ) [∀ k, IsProbabilityMeasure (P k)]
    (X : ∀ k : ι, κ k → Ω → ℝ) (hX : ∀ k i, Measurable (X k i))
    (hmap : ∀ k i, μ.map (X k i) = P k) (hindep : ∀ k, iIndepFun (X k) μ)
    (S : (∀ k : ι, κ k → ℝ) → Finset ι) (hS : Measurable S)
    {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    let Ksel : Ω → Finset ι := fun ω ↦ S (fun k i ↦ X k i ω)
    fcr μ Ksel (miscoverageEvent P
      (fun k ω x ↦ psBandLower f (fun i ↦ X k i ω) (Fintype.card ι) (#(Ksel ω)) δ x)
      (fun k ω x ↦ psBandUpper f (fun i ↦ X k i ω) (Fintype.card ι) (#(Ksel ω)) δ x)) ≤ δ := by
  intro Ksel
  have hK : ∀ A : Finset ι, MeasurableSet {ω | Ksel ω = A} := fun A ↦
    (hS.comp (measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr (hX k)))
      (measurableSet_singleton A)
  exact ps_dme_fcr_le μ P X hX hmap hindep Ksel hK hf hδ₀ hδ₁

end TheoremOneFcr

/-! ### 5. Post-Selection Guaranteed KPI for PS-DME (Section 5.1.2) -/

section PsGuaranteedKpi

/-- Complete guaranteed-KPI validity for the PS-DME lower bound `psBandLower`
(Section 5.1.2, Eq. `eq:best_guaranteed_k`): when
`0 < calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ))))`,
`kolmogorovSmirnovDist P̂_{xFull} Q ≤ psWidthReal f |κ| K kCard δ`,
`psWidthReal f |κ| K kCard δ < γ`, and `γ < 1`, the guaranteed KPI
`Xstar := guaranteedKpi (psBandLower f xFull K kCard δ) γ` satisfies
`1 - γ ≤ psBandLower f xFull K kCard δ Xstar`, `Q.quantile (1 - γ) ≤ Xstar`,
`1 - γ ≤ cdf Q Xstar`, and outage probability `Q.real (Ioi Xstar) ≤ γ`. -/
theorem psBandLower_guaranteedKpi_valid {κ : Type*} [Fintype κ] [Nonempty κ]
    (f : ℝ → ℝ≥0∞) (xFull : κ → ℝ) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (K kCard : ℕ) {δ γ : ℝ}
    (hpos : 0 < calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))))
    (hks : kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype xFull : Measure ℝ) Q ≤
      psWidthReal f (Fintype.card κ) K kCard δ)
    (hεγ : psWidthReal f (Fintype.card κ) K kCard δ < γ) (hγ : γ < 1) :
    let Xstar := guaranteedKpi (psBandLower f xFull K kCard δ) γ
    1 - γ ≤ psBandLower f xFull K kCard δ Xstar ∧
      Q.quantile (1 - γ) ≤ Xstar ∧
      1 - γ ≤ cdf Q Xstar ∧
      Q.real (Ioi Xstar) ≤ γ := by
  have hL : psBandLower f xFull K kCard δ =
      clippedBandLower (empiricalCdfOfFintype xFull)
        (psWidthReal f (Fintype.card κ) K kCard δ) := by
    ext x
    rw [psBandLower_of_pos xFull hpos, clippedBandLower_def]
  have hcov : ∀ x, psBandLower f xFull K kCard δ x ≤ cdf Q x := by
    by_contra hnot
    have hmis : ∃ t : ℝ, ¬ (psBandLower f xFull K kCard δ t ≤ cdf Q t ∧
        cdf Q t ≤ psBandUpper f xFull K kCard δ t) := by
      obtain ⟨t, ht⟩ := not_forall.mp hnot
      exact ⟨t, fun h ↦ ht h.1⟩
    have hlt := ((exists_not_mem_psBand_iff f xFull Q K kCard δ).mp hmis).2
    exact not_le.mpr hlt hks
  have hγ' : 0 < 1 - γ := sub_pos.mpr hγ
  have hne : {x : ℝ | 1 - γ ≤ psBandLower f xFull K kCard δ x}.Nonempty := by
    rw [hL]
    exact nonempty_setOf_le_clippedBandLower xFull hεγ
  have hbdd : BddBelow {x : ℝ | 1 - γ ≤ psBandLower f xFull K kCard δ x} :=
    bddBelow_setOf_le_of_le_cdf hcov hγ'
  have hcont : ContinuousWithinAt (psBandLower f xFull K kCard δ)
      (Ici (guaranteedKpi (psBandLower f xFull K kCard δ) γ))
      (guaranteedKpi (psBandLower f xFull K kCard δ) γ) := by
    rw [hL]
    exact continuousWithinAt_clippedBandLower_Ici
      (continuousWithinAt_empiricalCdfOfFintype_Ici xFull) _ _
  exact ⟨le_apply_guaranteedKpi hcont hne hbdd,
    quantile_le_guaranteedKpi hcov hγ' hne,
    cdf_guaranteedKpi_ge hcov hne,
    measureReal_Ioi_guaranteedKpi_le hcov hne⟩

end PsGuaranteedKpi

/-! ### 6. Non-Vacuity Witness with Correlated Models and Full-Data Selection -/

section NonVacuityWitness

/-- Non-vacuity witness for Theorem 1 (`ps_dme_fcr_le`): on a shared 2-coin probability space
`Ω = Fin 2 → ℝ`, two negatively correlated models `X 0 i ω = ω i` and `X 1 i ω = 2 - ω i`
(`¬ IndepFun (X 0 0) (X 1 0) μ`) and a data-dependent pre-selection rule `Ksel` that selects
`{0}` or `{1}` with positive probability using the same data jointly satisfy all hypotheses of
`ps_dme_fcr_le`, yielding `fcr ≤ 1 / 2`. -/
theorem exists_nontrivial_ps_dme_fcr :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (P : Fin 2 → Measure ℝ) (_ : ∀ k, IsProbabilityMeasure (P k))
      (X : Fin 2 → Fin 2 → Ω → ℝ) (Ksel : Ω → Finset (Fin 2)) (f : ℝ → ℝ≥0∞),
      (∀ k i, Measurable (X k i)) ∧
      (∀ k i, μ.map (X k i) = P k) ∧
      (∀ k, iIndepFun (X k) μ) ∧
      (¬ IndepFun (X 0 0) (X 1 0) μ) ∧
      (∀ A : Finset (Fin 2), MeasurableSet {ω | Ksel ω = A}) ∧
      0 < μ.real {ω | Ksel ω = {0}} ∧
      0 < μ.real {ω | Ksel ω = {1}} ∧
      IsECalibrator f ∧
      fcr μ Ksel (miscoverageEvent P
        (fun k ω x ↦ psBandLower f (fun i ↦ X k i ω) 2 (#(Ksel ω)) (1 / 2) x)
        (fun k ω x ↦ psBandUpper f (fun i ↦ X k i ω) 2 (#(Ksel ω)) (1 / 2) x)) ≤ 1 / 2 := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  let Q₀ : Measure ℝ := bernoulliMeasure (0 : ℝ) 1 pHalf
  let Q₁ : Measure ℝ := Q₀.map (fun t : ℝ ↦ 2 - t)
  let P : Fin 2 → Measure ℝ := ![Q₀, Q₁]
  let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ Q₀)
  let X : Fin 2 → Fin 2 → (Fin 2 → ℝ) → ℝ := fun k i ω ↦
    if k = 0 then ω i else 2 - ω i
  let Ksel : (Fin 2 → ℝ) → Finset (Fin 2) := fun ω ↦
    if ω 0 + ω 1 ≤ 0 then {0} else {1}
  let f : ℝ → ℝ≥0∞ := powerCalibrator (1 / 2 : ℝ)
  have hsub_m : Measurable (fun t : ℝ ↦ 2 - t) := measurable_const.sub measurable_id
  have hQ₁_prob : IsProbabilityMeasure Q₁ :=
    (Measure.isProbabilityMeasure_map_iff hsub_m.aemeasurable).mpr inferInstance
  have hP_prob : ∀ k : Fin 2, IsProbabilityMeasure (P k) := fun k ↦ by
    fin_cases k
    · exact (inferInstance : IsProbabilityMeasure Q₀)
    · exact hQ₁_prob
  have hX_m : ∀ k i, Measurable (X k i) := fun k i ↦ by
    fin_cases k
    · simpa [X] using measurable_pi_apply i
    · change Measurable (fun ω : Fin 2 → ℝ ↦ 2 - ω i)
      exact measurable_const.sub (measurable_pi_apply i)
  have hmap : ∀ k i, μ.map (X k i) = P k := fun k i ↦ by
    have heval : μ.map (Function.eval i) = Q₀ :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ Q₀) i).map_eq
    fin_cases k
    · exact heval
    · have hsub_eq : X 1 i = (fun t : ℝ ↦ 2 - t) ∘ Function.eval i := by
        ext ω; simp [X]
      change μ.map (X 1 i) = Q₁
      rw [hsub_eq, ← Measure.map_map hsub_m (measurable_pi_apply i), heval]
  have hindep : ∀ k : Fin 2, iIndepFun (X k) μ := fun k ↦ by
    fin_cases k
    · simpa [X] using iIndepFun_pi (μ := fun _ : Fin 2 ↦ Q₀)
        (X := fun _ : Fin 2 ↦ id) (fun _ ↦ aemeasurable_id)
    · simpa [X] using iIndepFun_pi (μ := fun _ : Fin 2 ↦ Q₀)
        (X := fun _ : Fin 2 ↦ fun t : ℝ ↦ 2 - t) (fun _ ↦ hsub_m.aemeasurable)
  have hdep : ¬ IndepFun (X 0 0) (X 1 0) μ := by
    intro hind
    have hmeas_eq := congrArg ENNReal.toReal (hind.measure_inter_preimage_eq_mul
      {(0 : ℝ)} {(2 : ℝ)} (MeasurableSet.singleton 0) (MeasurableSet.singleton 2))
    rw [ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
      ← Measure.real_def] at hmeas_eq
    have hs0 : (X 0 0) ⁻¹' {(0 : ℝ)} = {ω : Fin 2 → ℝ | ω 0 = 0} := by
      ext ω; simp [X]
    have hs1 : (X 1 0) ⁻¹' {(2 : ℝ)} = {ω : Fin 2 → ℝ | ω 0 = 0} := by
      ext ω; simp [X, sub_eq_self]
    have hset_eq : (X 0 0) ⁻¹' {(0 : ℝ)} ∩ (X 1 0) ⁻¹' {(2 : ℝ)} =
        {ω : Fin 2 → ℝ | ω 0 = 0} := by
      rw [hs0, hs1, Set.inter_self]
    have hprob0 : μ.real {ω : Fin 2 → ℝ | ω 0 = 0} = 1 / 2 := by
      have hpre : {ω : Fin 2 → ℝ | ω 0 = 0} =
          ((Function.eval 0 : (Fin 2 → ℝ) → ℝ) ⁻¹' {(0 : ℝ)}) := rfl
      rw [hpre, (measurePreserving_eval (fun _ : Fin 2 ↦ Q₀) 0).measureReal_preimage
        (MeasurableSet.singleton (0 : ℝ)).nullMeasurableSet]
      have h := bernoulliMeasure_real_apply_of_mem_of_notMem pHalf
        (MeasurableSet.singleton (0 : ℝ)) (by simp : (0 : ℝ) ∈ {(0 : ℝ)})
        (by simp : (1 : ℝ) ∉ {(0 : ℝ)})
      rw [← show Q₀ = bernoulliMeasure (0 : ℝ) 1 pHalf from rfl] at h
      rw [h]
    rw [hset_eq, hs0, hs1, hprob0] at hmeas_eq
    norm_num at hmeas_eq
  have hK_m : ∀ A : Finset (Fin 2), MeasurableSet {ω | Ksel ω = A} := by
    intro A
    have hle_m : MeasurableSet {ω : Fin 2 → ℝ | ω 0 + ω 1 ≤ 0} :=
      measurableSet_le ((measurable_pi_apply 0).add (measurable_pi_apply 1)) measurable_const
    by_cases hA0 : A = {0}
    · subst hA0
      have hset : {ω : Fin 2 → ℝ | Ksel ω = {0}} = {ω : Fin 2 → ℝ | ω 0 + ω 1 ≤ 0} := by
        ext ω
        by_cases h : ω 0 + ω 1 ≤ 0 <;> simp [Ksel, h]
      rwa [hset]
    · by_cases hA1 : A = {1}
      · subst hA1
        have hset : {ω : Fin 2 → ℝ | Ksel ω = {1}} =
            ({ω : Fin 2 → ℝ | ω 0 + ω 1 ≤ 0})ᶜ := by
          ext ω
          by_cases h : ω 0 + ω 1 ≤ 0 <;> simp_all [Ksel]
        rw [hset]
        exact hle_m.compl
      · have hempty : {ω : Fin 2 → ℝ | Ksel ω = A} = ∅ := by
          ext ω
          by_cases h : ω 0 + ω 1 ≤ 0 <;> simp [Ksel, h, Ne.symm hA0, Ne.symm hA1]
        rw [hempty]
        exact MeasurableSet.empty
  have hpos0 : 0 < μ.real {ω | Ksel ω = {0}} := by
    have hsub : Set.univ.pi (fun _ : Fin 2 ↦ ({(0 : ℝ)} : Set ℝ)) ⊆ {ω | Ksel ω = {0}} := by
      intro ω hω
      have h0 : ω 0 = 0 := hω 0 (Set.mem_univ 0)
      have h1 : ω 1 = 0 := hω 1 (Set.mem_univ 1)
      simp [Ksel, h0, h1]
    have hpi : μ.real (Set.univ.pi fun _ : Fin 2 ↦ ({(0 : ℝ)} : Set ℝ)) = 1 / 4 := by
      rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
      have hQ0_zero : Q₀.real {(0 : ℝ)} = 1 / 2 := by
        simp [Q₀, pHalf]
      simp_rw [← Measure.real_def, hQ0_zero]
      norm_num
    have hle : (1 / 4 : ℝ) ≤ μ.real {ω | Ksel ω = {0}} :=
      hpi ▸ measureReal_mono hsub
    linarith
  have hpos1 : 0 < μ.real {ω | Ksel ω = {1}} := by
    have hsub : Set.univ.pi (fun _ : Fin 2 ↦ ({(1 : ℝ)} : Set ℝ)) ⊆ {ω | Ksel ω = {1}} := by
      intro ω hω
      have h0 : ω 0 = 1 := hω 0 (Set.mem_univ 0)
      have h1 : ω 1 = 1 := hω 1 (Set.mem_univ 1)
      simp [Ksel, h0, h1]
    have hpi : μ.real (Set.univ.pi fun _ : Fin 2 ↦ ({(1 : ℝ)} : Set ℝ)) = 1 / 4 := by
      rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
      have hQ0_one : Q₀.real {(1 : ℝ)} = 1 / 2 := by
        have h := bernoulliMeasure_real_apply_of_notMem_of_mem pHalf
          (MeasurableSet.singleton (1 : ℝ)) (by simp : (0 : ℝ) ∉ {(1 : ℝ)})
          (by simp : (1 : ℝ) ∈ {(1 : ℝ)})
        rw [← show Q₀ = bernoulliMeasure (0 : ℝ) 1 pHalf from rfl] at h
        rw [h]
        norm_num [pHalf]
      simp_rw [← Measure.real_def, hQ0_one]
      norm_num
    have hle : (1 / 4 : ℝ) ≤ μ.real {ω | Ksel ω = {1}} :=
      hpi ▸ measureReal_mono hsub
    linarith
  have hf_cal : IsECalibrator f := isECalibrator_powerCalibrator_half
  have hfcr : fcr μ Ksel (miscoverageEvent P
      (fun k ω x ↦ psBandLower f (fun i ↦ X k i ω) (Fintype.card (Fin 2)) (#(Ksel ω)) (1 / 2) x)
      (fun k ω x ↦ psBandUpper f (fun i ↦ X k i ω) (Fintype.card (Fin 2)) (#(Ksel ω)) (1 / 2) x))
      ≤ 1 / 2 :=
    ps_dme_fcr_le μ P X hX_m hmap hindep Ksel hK_m hf_cal (by norm_num) (by norm_num)
  rw [Fintype.card_fin] at hfcr
  exact ⟨Fin 2 → ℝ, inferInstance, μ, inferInstance, P, hP_prob, X, Ksel, f,
    hX_m, hmap, hindep, hdep, hK_m, hpos0, hpos1, hf_cal, hfcr⟩

end NonVacuityWitness

end Papers.arxiv_2603_23055
