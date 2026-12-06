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

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import PaperLib.Statistics.Sequential.Calibrator
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Definitions for Post-Selection Distributional Model Evaluation

Core definitions and basic API for Sections 2--3 and Section 5.1.2 of Farzaneh and Simeone,
*Post-Selection Distributional Model Evaluation* (`arXiv:2603.23055v4`):

* Uniform CDF miscoverage events (`miscoverageEvent`), false coverage proportion (`fcp`),
  and false coverage rate (`fcr`) (Section 2, Eqs. (5)--(8)).
* Sample-splitting DME (SS-DME) confidence band width and clipped bounds (`ssWidth`,
  `ssBandLower`, `ssBandUpper`) (Section 3.1, Eqs. (10)--(11)).
* Definition 1 (`IsECalibrator`), bridge to `PaperLib.ProbabilityTheory.IsPToECalibrator`,
  generalized inverse (`calibratorInv`), and its threshold Galois equivalence and Markov upper
  bound (Section 3.2).
* Power e-calibrators (`powerCalibrator`, instantiated via
  `PaperLib.ProbabilityTheory.powerPToECalibrator`) and the Vovk--Sellke upper bound
  (`vovkSellkeBound`) (Section 3.2 Eq. (12) and Appendix E Eq. (33)).
* In-sample PS-DME band widths (`psWidthReal`, `psWidth`), clipped bounds (`psBandLower`,
  `psBandUpper`), and DKW p-value (`dkwPValue`) (Section 3.2 Eqs. (13)--(14) and Appendix D
  Eq. (24)).
* Post-selection guaranteed KPI (`guaranteedKpi`) (Section 5.1.2 Eq. (18)).

All declarations in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal Topology

namespace Papers.arxiv_2603_23055

/-! ### Section 2: Miscoverage Event, False Coverage Proportion, and False Coverage Rate -/

section FcpFcr

variable {ι Ω : Type*}

/-- Miscoverage event `𝒪_k` (Eq. `eq:not_covered`): there exists a threshold `x : ℝ` at which
the true CDF `cdf (P k) x` falls outside the reported confidence band `[L k ω x, U k ω x]`. -/
def miscoverageEvent (P : ι → Measure ℝ) (L U : ι → Ω → ℝ → ℝ) (k : ι) : Set Ω :=
  {ω | ∃ x : ℝ, ¬ (L k ω x ≤ cdf (P k) x ∧ cdf (P k) x ≤ U k ω x)}

lemma miscoverageEvent_def (P : ι → Measure ℝ) (L U : ι → Ω → ℝ → ℝ) (k : ι) :
    miscoverageEvent P L U k =
      {ω | ∃ x : ℝ, ¬ (L k ω x ≤ cdf (P k) x ∧ cdf (P k) x ≤ U k ω x)} := by
  rfl

@[simp]
lemma mem_miscoverageEvent_iff (P : ι → Measure ℝ) (L U : ι → Ω → ℝ → ℝ) (k : ι) (ω : Ω) :
    ω ∈ miscoverageEvent P L U k ↔
      ∃ x : ℝ, ¬ (L k ω x ≤ cdf (P k) x ∧ cdf (P k) x ≤ U k ω x) := by
  rfl

/-- False coverage proportion (Eq. `eq:def:fcp`): fraction of pre-selected models `k ∈ Ksel ω`
experiencing the miscoverage event `O k`, with denominator `max (#(Ksel ω)) 1`. -/
def fcp (Ksel : Ω → Finset ι) (O : ι → Set Ω) (ω : Ω) : ℝ := by
  classical
  exact ((max (#(Ksel ω)) 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Ksel ω, (O k).indicator (fun _ ↦ (1 : ℝ)) ω

lemma fcp_def (Ksel : Ω → Finset ι) (O : ι → Set Ω) (ω : Ω) :
    fcp Ksel O ω =
      ((max (#(Ksel ω)) 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Ksel ω, (O k).indicator (fun _ ↦ (1 : ℝ)) ω := by
  classical rfl

@[simp]
lemma fcp_of_empty (Ksel : Ω → Finset ι) (O : ι → Set Ω) {ω : Ω} (h : Ksel ω = ∅) :
    fcp Ksel O ω = 0 := by
  simp [fcp_def, h]

lemma fcp_nonneg (Ksel : Ω → Finset ι) (O : ι → Set Ω) (ω : Ω) :
    0 ≤ fcp Ksel O ω := by
  rw [fcp_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
  by_cases hω : ω ∈ O k <;> simp [hω]

lemma fcp_le_one (Ksel : Ω → Finset ι) (O : ι → Set Ω) (ω : Ω) :
    fcp Ksel O ω ≤ 1 := by
  rw [fcp_def]
  have hsum : ∑ k ∈ Ksel ω, (O k).indicator (fun _ ↦ (1 : ℝ)) ω ≤ (#(Ksel ω) : ℝ) := by
    calc
      ∑ k ∈ Ksel ω, (O k).indicator (fun _ ↦ (1 : ℝ)) ω
        ≤ ∑ _k ∈ Ksel ω, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
          by_cases hω : ω ∈ O k <;> simp [hω]
      _ = (#(Ksel ω) : ℝ) := by simp
  have hden_pos : (0 : ℝ) < (max (#(Ksel ω)) 1 : ℕ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _))
  have hle : (#(Ksel ω) : ℝ) ≤ (max (#(Ksel ω)) 1 : ℕ) := by
    exact_mod_cast Nat.le_max_left (#(Ksel ω)) 1
  rw [inv_mul_le_iff₀ hden_pos, mul_one]
  exact hsum.trans hle

/-- False coverage rate (Eq. `eq:def:fcr`): expectation of `fcp` under `μ`. -/
def fcr [MeasurableSpace Ω] (μ : Measure Ω) (Ksel : Ω → Finset ι) (O : ι → Set Ω) : ℝ :=
  ∫ ω, fcp Ksel O ω ∂μ

lemma fcr_def [MeasurableSpace Ω] (μ : Measure Ω) (Ksel : Ω → Finset ι) (O : ι → Set Ω) :
    fcr μ Ksel O = ∫ ω, fcp Ksel O ω ∂μ := by
  rfl

/-- Partition expansion of `fcp` over all possible finite selection subsets `A : Finset ι`. -/
lemma fcp_eq_sum_finset [Fintype ι]
    (Ksel : Ω → Finset ι) (O : ι → Set Ω) (ω : Ω) :
    fcp Ksel O ω =
      ∑ A : Finset ι,
        {ω' | Ksel ω' = A}.indicator
          (fun ω' ↦ ((max (#A) 1 : ℕ) : ℝ)⁻¹ *
            ∑ k ∈ A, (O k).indicator (fun _ ↦ (1 : ℝ)) ω') ω := by
  classical
  rw [Finset.sum_eq_single (Ksel ω)]
  · simp [fcp_def]
  · intro A _ hA
    have hne : ω ∉ {ω' | Ksel ω' = A} := by simp [Ne.symm hA]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- If every level set `{ω | Ksel ω = A}` and every miscoverage event `O k` is measurable,
then `fcp Ksel O` is measurable. -/
lemma measurable_fcp [Finite ι] [MeasurableSpace Ω]
    {Ksel : Ω → Finset ι} {O : ι → Set Ω}
    (hK : ∀ A : Finset ι, MeasurableSet {ω | Ksel ω = A})
    (hO : ∀ k : ι, MeasurableSet (O k)) :
    Measurable (fcp Ksel O) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hfun : fcp Ksel O = fun ω ↦
      ∑ A : Finset ι,
        {ω' | Ksel ω' = A}.indicator
          (fun ω' ↦ ((max (#A) 1 : ℕ) : ℝ)⁻¹ *
            ∑ k ∈ A, (O k).indicator (fun _ ↦ (1 : ℝ)) ω') ω :=
    funext (fcp_eq_sum_finset Ksel O)
  rw [hfun]
  refine Finset.measurable_sum Finset.univ fun A _ ↦ ?_
  refine Measurable.indicator ?_ (hK A)
  refine measurable_const.mul (Finset.measurable_sum A fun k _ ↦ ?_)
  exact measurable_const.indicator (hO k)

/-- On a finite measure space, a measurable `fcp` is integrable since `0 ≤ fcp ≤ 1`. -/
lemma integrable_fcp [Finite ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Ksel : Ω → Finset ι} {O : ι → Set Ω}
    (hK : ∀ A : Finset ι, MeasurableSet {ω | Ksel ω = A})
    (hO : ∀ k : ι, MeasurableSet (O k)) :
    Integrable (fcp Ksel O) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_fcp hK hO).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (fcp_nonneg Ksel O ω)]
  exact fcp_le_one Ksel O ω

end FcpFcr

/-! ### Section 3.1: Sample-Splitting DME (SS-DME) Width and Bands -/

section SampleSplittingDefs

/-- Uniform DKW band radius `ε_k = √((1 / (2 n_k^eval)) * log (2 / δ))` for SS-DME
(Eq. `eq:width_split_new`). -/
def ssWidth (nEval : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (1 / (2 * (nEval : ℝ)) * Real.log (2 / δ))

lemma ssWidth_def (nEval : ℕ) (δ : ℝ) :
    ssWidth nEval δ = Real.sqrt (1 / (2 * (nEval : ℝ)) * Real.log (2 / δ)) := by
  rfl

lemma ssWidth_nonneg (nEval : ℕ) (δ : ℝ) :
    0 ≤ ssWidth nEval δ :=
  Real.sqrt_nonneg _

/-- Lower confidence band `L_k(x) = max 0 (F̂_k(x) - ε)` for symmetric clipped bands
(Eqs. `eq:split_lower`, `eq:e_lower`). -/
def clippedBandLower (Fhat : ℝ → ℝ) (ε : ℝ) (x : ℝ) : ℝ :=
  max 0 (Fhat x - ε)

lemma clippedBandLower_def (Fhat : ℝ → ℝ) (ε x : ℝ) :
    clippedBandLower Fhat ε x = max 0 (Fhat x - ε) := by
  rfl

/-- Upper confidence band `U_k(x) = min 1 (F̂_k(x) + ε)` for symmetric clipped bands
(Eqs. `eq:split_higher`, `eq:e-upper`). -/
def clippedBandUpper (Fhat : ℝ → ℝ) (ε : ℝ) (x : ℝ) : ℝ :=
  min 1 (Fhat x + ε)

lemma clippedBandUpper_def (Fhat : ℝ → ℝ) (ε x : ℝ) :
    clippedBandUpper Fhat ε x = min 1 (Fhat x + ε) := by
  rfl

/-- SS-DME lower CDF bound `L_k(x)` (Eq. `eq:split_lower`). -/
def ssBandLower {κ : Type*} [Fintype κ] [Nonempty κ]
    (xEval : κ → ℝ) (δ : ℝ) (x : ℝ) : ℝ :=
  clippedBandLower (empiricalCdfOfFintype xEval) (ssWidth (Fintype.card κ) δ) x

lemma ssBandLower_def {κ : Type*} [Fintype κ] [Nonempty κ]
    (xEval : κ → ℝ) (δ x : ℝ) :
    ssBandLower xEval δ x =
      max 0 (empiricalCdfOfFintype xEval x - ssWidth (Fintype.card κ) δ) := by
  rfl

/-- SS-DME upper CDF bound `U_k(x)` (Eq. `eq:split_higher`). -/
def ssBandUpper {κ : Type*} [Fintype κ] [Nonempty κ]
    (xEval : κ → ℝ) (δ : ℝ) (x : ℝ) : ℝ :=
  clippedBandUpper (empiricalCdfOfFintype xEval) (ssWidth (Fintype.card κ) δ) x

lemma ssBandUpper_def {κ : Type*} [Fintype κ] [Nonempty κ]
    (xEval : κ → ℝ) (δ x : ℝ) :
    ssBandUpper xEval δ x =
      min 1 (empiricalCdfOfFintype xEval x + ssWidth (Fintype.card κ) δ) := by
  rfl

/-- Pointwise equivalence between membership in a clipped symmetric band `[max 0 (F̂ - ε),
min 1 (F̂ + ε)]` and `|F̂(x) - F(x)| ≤ ε` for any CDF value `F(x) ∈ [0, 1]`. -/
lemma mem_clippedBand_iff_abs_le {Fhat F ε : ℝ} (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    (max 0 (Fhat - ε) ≤ F ∧ F ≤ min 1 (Fhat + ε)) ↔ |Fhat - F| ≤ ε := by
  constructor
  · rintro ⟨hL, hU⟩
    rw [abs_le]
    constructor <;> linarith [le_max_right (0 : ℝ) (Fhat - ε), min_le_right (1 : ℝ) (Fhat + ε)]
  · intro habs
    rw [abs_le] at habs
    exact ⟨max_le hF0 (by linarith), le_min hF1 (by linarith)⟩

/-- Miscoverage of a clipped symmetric band around `empiricalCdfOfFintype x` with radius `ε`
is equivalent to `ε < kolmogorovSmirnovDist P̂_x Q`. -/
lemma exists_not_mem_clippedBand_iff_ks_gt {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (Q : Measure ℝ) (ε : ℝ) :
    (∃ t : ℝ, ¬ (clippedBandLower (empiricalCdfOfFintype x) ε t ≤ cdf Q t ∧
        cdf Q t ≤ clippedBandUpper (empiricalCdfOfFintype x) ε t)) ↔
      ε < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q := by
  have hiff : (∀ t : ℝ,
      clippedBandLower (empiricalCdfOfFintype x) ε t ≤ cdf Q t ∧
        cdf Q t ≤ clippedBandUpper (empiricalCdfOfFintype x) ε t) ↔
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q ≤ ε := by
    rw [kolmogorovSmirnovDist_le_iff]
    refine forall_congr' fun t ↦ ?_
    rw [clippedBandLower_def, clippedBandUpper_def,
      mem_clippedBand_iff_abs_le (cdf_nonneg Q t) (cdf_le_one Q t), empiricalCdfOfFintype_def]
  rw [← not_le, ← hiff, not_forall]

end SampleSplittingDefs

/-! ### Section 3.2: E-Calibrators, Generalized Inverse, and PS-DME Definitions -/

section ECalibratorDefs

/-- Definition 1 (Section 3.2): A function `f : ℝ → ℝ≥0∞` is an **e-calibrator** if on `[0, 1]`
it is nonincreasing (`AntitoneOn`), upper semicontinuous (`UpperSemicontinuousOn`), and satisfies
`∫⁻ u in Icc 0 1, f u ∂volume ≤ 1`. -/
structure IsECalibrator (f : ℝ → ℝ≥0∞) : Prop where
  /-- `f` is nonincreasing on `[0, 1]`. -/
  antitoneOn : AntitoneOn f (Set.Icc (0 : ℝ) 1)
  /-- `f` is upper semicontinuous on `[0, 1]`. -/
  upperSemicontinuousOn : UpperSemicontinuousOn f (Set.Icc (0 : ℝ) 1)
  /-- `∫_0^1 f(u) du ≤ 1`. -/
  lintegral_le_one : ∫⁻ u in Set.Icc (0 : ℝ) 1, f u ∂volume ≤ 1

lemma isECalibrator_iff {f : ℝ → ℝ≥0∞} :
    IsECalibrator f ↔
      AntitoneOn f (Set.Icc (0 : ℝ) 1) ∧
        UpperSemicontinuousOn f (Set.Icc (0 : ℝ) 1) ∧
        ∫⁻ u in Set.Icc (0 : ℝ) 1, f u ∂volume ≤ 1 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every upper semicontinuous e-calibrator in the sense of Definition 1 is a canonical
`PaperLib.ProbabilityTheory.IsPToECalibrator` from `PaperLib.Statistics.Sequential.PVariable`. -/
lemma IsECalibrator.isPToECalibrator {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f) :
    PaperLib.ProbabilityTheory.IsPToECalibrator f := by
  rw [PaperLib.ProbabilityTheory.isPToECalibrator_iff]
  exact ⟨hf.antitoneOn, (lintegral_mono_set Set.Ioo_subset_Icc_self).trans hf.lintegral_le_one⟩

/-- Generalized inverse `f⁻¹(t) = sup {u ∈ [0, 1] : f(u) ≥ t}` (Section 3.2). -/
def calibratorInv (f : ℝ → ℝ≥0∞) (t : ℝ≥0∞) : ℝ :=
  sSup {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ t ≤ f u}

lemma calibratorInv_def (f : ℝ → ℝ≥0∞) (t : ℝ≥0∞) :
    calibratorInv f t = sSup {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ t ≤ f u} := by
  rfl

lemma calibratorInv_nonneg (f : ℝ → ℝ≥0∞) (t : ℝ≥0∞) :
    0 ≤ calibratorInv f t := by
  rw [calibratorInv_def]
  by_cases hne : {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ t ≤ f u}.Nonempty
  · rcases hne with ⟨u, hu⟩
    exact hu.1.1.trans (le_csSup ⟨1, fun _ hx ↦ hx.1.2⟩ hu)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

lemma calibratorInv_le_one (f : ℝ → ℝ≥0∞) (t : ℝ≥0∞) :
    calibratorInv f t ≤ 1 := by
  rw [calibratorInv_def]
  by_cases hne : {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ t ≤ f u}.Nonempty
  · exact csSup_le hne fun _ hx ↦ hx.1.2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact zero_le_one

lemma calibratorInv_mem_Icc (f : ℝ → ℝ≥0∞) (t : ℝ≥0∞) :
    calibratorInv f t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨calibratorInv_nonneg f t, calibratorInv_le_one f t⟩

lemma le_calibratorInv_of_le (f : ℝ → ℝ≥0∞) (t : ℝ≥0∞) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (ht : t ≤ f u) :
    u ≤ calibratorInv f t := by
  rw [calibratorInv_def]
  exact le_csSup ⟨1, fun _ hx ↦ hx.1.2⟩ ⟨hu, ht⟩

lemma calibratorInv_antitone (f : ℝ → ℝ≥0∞) :
    Antitone (calibratorInv f) := by
  intro t₁ t₂ ht
  rw [calibratorInv_def, calibratorInv_def]
  by_cases hne : {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ t₂ ≤ f u}.Nonempty
  · exact csSup_le_csSup ⟨1, fun _ hx ↦ hx.1.2⟩ hne fun u hu ↦ ⟨hu.1, ht.trans hu.2⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact calibratorInv_nonneg f t₁

lemma calibratorInv_mono_fun {f g : ℝ → ℝ≥0∞}
    (hfg : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u ≤ g u) (t : ℝ≥0∞) :
    calibratorInv f t ≤ calibratorInv g t := by
  rw [calibratorInv_def, calibratorInv_def]
  by_cases hne : {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ t ≤ f u}.Nonempty
  · exact csSup_le_csSup ⟨1, fun _ hx ↦ hx.1.2⟩ hne fun u hu ↦ ⟨hu.1, hu.2.trans (hfg u hu.1)⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact calibratorInv_nonneg g t

/-- Upper semicontinuity on `[0, 1]` makes every superlevel set `{u ∈ [0, 1] : t ≤ f u}` closed. -/
lemma IsECalibrator.isClosed_superlevel {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f) (t : ℝ≥0∞) :
    IsClosed {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ t ≤ f u} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  by_cases hxI : x ∈ Set.Icc (0 : ℝ) 1
  · have hlt : f x < t := by
      by_contra hge
      exact hx ⟨hxI, not_lt.mp hge⟩
    have hnhds : {y : ℝ | f y < t} ∈ 𝓝[Set.Icc (0 : ℝ) 1] x :=
      hf.upperSemicontinuousOn x hxI t hlt
    rcases Metric.mem_nhdsWithin_iff.mp hnhds with ⟨ε, hε, hball⟩
    refine ⟨ε, hε, fun y hy hmem ↦ ?_⟩
    exact absurd (hball ⟨hy, hmem.1⟩) (not_lt.mpr hmem.2)
  · have hopenI : IsOpen (Set.Icc (0 : ℝ) 1)ᶜ := isClosed_Icc.isOpen_compl
    rcases Metric.isOpen_iff.mp hopenI x hxI with ⟨ε, hε, hball⟩
    exact ⟨ε, hε, fun y hy hmem ↦ hball hy hmem.1⟩

/-- If `{u ∈ [0, 1] : t ≤ f u}` is nonempty, its supremum `calibratorInv f t` attains `≥ t`. -/
lemma IsECalibrator.le_apply_calibratorInv {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f) {t : ℝ≥0∞}
    (hne : {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ t ≤ f u}.Nonempty) :
    t ≤ f (calibratorInv f t) := by
  have hmem : calibratorInv f t ∈ {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ t ≤ f u} :=
    (hf.isClosed_superlevel t).csSup_mem hne ⟨1, fun _ hx ↦ hx.1.2⟩
  exact hmem.2

/-- Galois equivalence for an e-calibrator when `0 < calibratorInv f t`: for `u ∈ [0, 1]`,
`t ≤ f u ↔ u ≤ calibratorInv f t`. -/
lemma IsECalibrator.le_apply_iff_le_calibratorInv {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f)
    {t : ℝ≥0∞} (hpos : 0 < calibratorInv f t) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    t ≤ f u ↔ u ≤ calibratorInv f t := by
  have hne : {v : ℝ | v ∈ Set.Icc (0 : ℝ) 1 ∧ t ≤ f v}.Nonempty := by
    by_contra hem
    rw [calibratorInv_def, Set.not_nonempty_iff_eq_empty.mp hem, Real.sSup_empty] at hpos
    exact lt_irrefl 0 hpos
  constructor
  · intro hle
    exact le_csSup ⟨1, fun _ hx ↦ hx.1.2⟩ ⟨hu, hle⟩
  · intro hle
    exact (hf.le_apply_calibratorInv hne).trans
      (hf.antitoneOn hu (calibratorInv_mem_Icc f t) hle)

/-- Galois equivalence for an e-calibrator on `(0, 1]` without assuming positivity of
`calibratorInv f t`: for `u ∈ (0, 1]`, `t ≤ f u ↔ u ≤ calibratorInv f t`. -/
lemma IsECalibrator.le_apply_iff_le_calibratorInv_of_pos {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f)
    (t : ℝ≥0∞) {u : ℝ} (hu₀ : 0 < u) (hu₁ : u ≤ 1) :
    t ≤ f u ↔ u ≤ calibratorInv f t := by
  rcases eq_or_lt_of_le (calibratorInv_nonneg f t) with hzero | hpos
  · constructor
    · intro hle
      exact absurd (le_calibratorInv_of_le f t ⟨hu₀.le, hu₁⟩ hle) (by linarith)
    · intro hle
      exact absurd (hu₀.trans_le hle) (by linarith)
  · exact hf.le_apply_iff_le_calibratorInv hpos ⟨hu₀.le, hu₁⟩

/-- Dual strict Galois equivalence when `0 < calibratorInv f t`: for `u ∈ [0, 1]`,
`f u < t ↔ calibratorInv f t < u`. -/
lemma IsECalibrator.apply_lt_iff_calibratorInv_lt {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f)
    {t : ℝ≥0∞} (hpos : 0 < calibratorInv f t) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    f u < t ↔ calibratorInv f t < u := by
  rw [← not_le, ← not_le, hf.le_apply_iff_le_calibratorInv hpos hu]

/-- Dual strict Galois equivalence on `(0, 1]` without assuming positivity of `calibratorInv f t`:
for `u ∈ (0, 1]`, `f u < t ↔ calibratorInv f t < u`. -/
lemma IsECalibrator.apply_lt_iff_calibratorInv_lt_of_pos {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f)
    (t : ℝ≥0∞) {u : ℝ} (hu₀ : 0 < u) (hu₁ : u ≤ 1) :
    f u < t ↔ calibratorInv f t < u := by
  rw [← not_le, ← not_le, hf.le_apply_iff_le_calibratorInv_of_pos t hu₀ hu₁]

/-- Lebesgue measure of a superlevel set of an e-calibrator on `[0, 1]`. -/
lemma IsECalibrator.volume_superlevel {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f) (t : ℝ≥0∞) :
    volume {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ t ≤ f u} = ENNReal.ofReal (calibratorInv f t) := by
  rcases eq_or_lt_of_le (calibratorInv_nonneg f t) with hzero | hpos
  · rw [← hzero, ENNReal.ofReal_zero]
    refine le_antisymm ?_ zero_le
    calc
      volume {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ t ≤ f u}
        ≤ volume ({(0 : ℝ)} : Set ℝ) := by
          refine measure_mono fun u hu ↦ ?_
          rw [Set.mem_singleton_iff]
          have hle : u ≤ calibratorInv f t := le_calibratorInv_of_le f t hu.1 hu.2
          linarith [hu.1.1]
      _ = 0 := measure_singleton 0
  · have hset : {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ t ≤ f u} = Set.Icc 0 (calibratorInv f t) := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · intro hu
        exact ⟨hu.1.1, le_calibratorInv_of_le f t hu.1 hu.2⟩
      · intro hu
        have hu₁ : u ≤ 1 := hu.2.trans (calibratorInv_le_one f t)
        exact ⟨⟨hu.1, hu₁⟩, (hf.le_apply_iff_le_calibratorInv hpos ⟨hu.1, hu₁⟩).mpr hu.2⟩
    rw [hset, Real.volume_Icc, sub_zero]

/-- Markov bound on `[0, 1]`: for any e-calibrator `f` and `u ∈ [0, 1]`,
`f u * ENNReal.ofReal u ≤ 1`. -/
lemma IsECalibrator.apply_mul_le_one {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    f u * ENNReal.ofReal u ≤ 1 := by
  have hle_int : f u * ENNReal.ofReal u ≤ ∫⁻ v in Set.Icc (0 : ℝ) u, f v ∂volume := by
    have hmeas : volume (Set.Icc (0 : ℝ) u) = ENNReal.ofReal u := by
      rw [Real.volume_Icc, sub_zero]
    calc
      f u * ENNReal.ofReal u = ∫⁻ _v in Set.Icc (0 : ℝ) u, f u ∂volume := by
        rw [setLIntegral_const, hmeas]
      _ ≤ ∫⁻ v in Set.Icc (0 : ℝ) u, f v ∂volume := by
        refine setLIntegral_mono' measurableSet_Icc fun v hv ↦ ?_
        exact hf.antitoneOn ⟨hv.1, hv.2.trans hu.2⟩ hu hv.2
  have hsub : Set.Icc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right hu.2
  exact hle_int.trans ((lintegral_mono_set hsub).trans hf.lintegral_le_one)

lemma IsECalibrator.apply_lt_top {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f)
    {u : ℝ} (hu₀ : 0 < u) (hu₁ : u ≤ 1) :
    f u < ⊤ := by
  have hmul := hf.apply_mul_le_one ⟨hu₀.le, hu₁⟩
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hu₀).ne'] at hmul
  exact ENNReal.top_ne_one (le_antisymm hmul le_top)

/-- Upper bound on the generalized inverse of an e-calibrator: for `y > 0`,
`calibratorInv f (ENNReal.ofReal y) ≤ 1 / y`. -/
lemma IsECalibrator.calibratorInv_le_inv {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f)
    {y : ℝ} (hy : 0 < y) :
    calibratorInv f (ENNReal.ofReal y) ≤ 1 / y := by
  rw [calibratorInv_def]
  by_cases hne : {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ ENNReal.ofReal y ≤ f u}.Nonempty
  · refine csSup_le hne fun u hu ↦ ?_
    have hmul : ENNReal.ofReal y * ENNReal.ofReal u ≤ 1 :=
      (mul_le_mul_left hu.2 (ENNReal.ofReal u)).trans (hf.apply_mul_le_one hu.1)
    rw [← ENNReal.ofReal_mul hy.le, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff zero_le_one] at hmul
    rw [le_div_iff₀' hy]
    exact hmul
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    positivity

/-- Power e-calibrator family `f_τ(p) = (1 - τ) * p ^ (-τ)` on `(0, 1]` with `f_τ(0) = ⊤`
(Eq. `eq:power_e-calibrator`), instantiated via
`PaperLib.ProbabilityTheory.powerPToECalibrator (1 - τ)`. -/
def powerCalibrator (τ : ℝ) (p : ℝ) : ℝ≥0∞ :=
  PaperLib.ProbabilityTheory.powerPToECalibrator (1 - τ) p

lemma powerCalibrator_def (τ p : ℝ) :
    powerCalibrator τ p = PaperLib.ProbabilityTheory.powerPToECalibrator (1 - τ) p := by
  rfl

@[simp]
lemma powerCalibrator_zero (τ : ℝ) : powerCalibrator τ 0 = ⊤ :=
  PaperLib.ProbabilityTheory.powerPToECalibrator_zero (1 - τ)

lemma powerCalibrator_of_mem_Ioc (τ : ℝ) {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    powerCalibrator τ p = ENNReal.ofReal ((1 - τ) * p ^ (-τ)) := by
  rw [powerCalibrator_def, PaperLib.ProbabilityTheory.powerPToECalibrator_of_mem_Ioc (1 - τ) hp]
  congr 3
  ring

lemma powerCalibrator_half_eq_shafer :
    powerCalibrator (1 / 2) = PaperLib.ProbabilityTheory.shaferPToECalibrator := by
  ext p
  rw [powerCalibrator_def, PaperLib.ProbabilityTheory.shaferPToECalibrator_def]
  norm_num

/-- Vovk--Sellke upper bound `f_VS(p)` (Appendix E Eq. `eq:fvs`). -/
def vovkSellkeBound (p : ℝ) : ℝ≥0∞ :=
  if p ≤ 0 then ⊤
  else if p ≤ Real.exp (-1) then ENNReal.ofReal (-Real.exp (-1) / (p * Real.log p))
  else 1

lemma vovkSellkeBound_def (p : ℝ) :
    vovkSellkeBound p =
      if p ≤ 0 then ⊤
      else if p ≤ Real.exp (-1) then ENNReal.ofReal (-Real.exp (-1) / (p * Real.log p))
      else 1 := by
  rfl

@[simp]
lemma vovkSellkeBound_zero : vovkSellkeBound 0 = ⊤ := by
  simp [vovkSellkeBound_def]

lemma vovkSellkeBound_of_Ioc {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ Real.exp (-1)) :
    vovkSellkeBound p = ENNReal.ofReal (-Real.exp (-1) / (p * Real.log p)) := by
  simp [vovkSellkeBound_def, not_le.mpr hp₀, hp₁]

lemma vovkSellkeBound_of_gt {p : ℝ} (hp : Real.exp (-1) < p) :
    vovkSellkeBound p = 1 := by
  have hp₀ : 0 < p := (Real.exp_pos (-1)).trans hp
  simp [vovkSellkeBound_def, not_le.mpr hp₀, not_le.mpr hp]

/-- DKW p-value `p_k(F) = min 1 (2 * exp (-2 * n_k * T_k(F)^2))`
(Appendix D Eq. `eq:pval_insample`). -/
def dkwPValue {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (Q : Measure ℝ) : ℝ :=
  min 1 (2 * Real.exp (-2 * (Fintype.card κ : ℝ) *
    (kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q) ^ 2))

lemma dkwPValue_def {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (Q : Measure ℝ) :
    dkwPValue x Q =
      min 1 (2 * Real.exp (-2 * (Fintype.card κ : ℝ) *
        (kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q) ^ 2)) := by
  rfl

lemma dkwPValue_pos {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (Q : Measure ℝ) :
    0 < dkwPValue x Q := by
  rw [dkwPValue_def]
  exact lt_min zero_lt_one (by positivity)

lemma dkwPValue_le_one {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (Q : Measure ℝ) :
    dkwPValue x Q ≤ 1 :=
  min_le_left _ _

lemma dkwPValue_mem_Icc {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (Q : Measure ℝ) :
    dkwPValue x Q ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(dkwPValue_pos x Q).le, dkwPValue_le_one x Q⟩

lemma measurable_dkwPValue {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) :
    Measurable (fun x : κ → ℝ ↦ dkwPValue x Q) := by
  have hfun : (fun x : κ → ℝ ↦ dkwPValue x Q) = fun x ↦
      min 1 (2 * Real.exp (-2 * (Fintype.card κ : ℝ) *
        (kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q) ^ 2)) :=
    funext fun x ↦ dkwPValue_def x Q
  rw [hfun]
  have hks := measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype (κ := κ) Q
  exact measurable_const.min (measurable_const.mul
    (Real.measurable_exp.comp (measurable_const.mul (hks.pow_const 2))))

/-- Real-valued PS-DME uniform band width `ε_k` (Eq. `eq:width_general_new`), valid whenever
`0 < calibratorInv f (ENNReal.ofReal (K / (δ * kCard)))`. -/
def psWidthReal (f : ℝ → ℝ≥0∞) (n K kCard : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (1 / (2 * (n : ℝ)) *
    Real.log (2 / calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ))))))

lemma psWidthReal_def (f : ℝ → ℝ≥0∞) (n K kCard : ℕ) (δ : ℝ) :
    psWidthReal f n K kCard δ =
      Real.sqrt (1 / (2 * (n : ℝ)) *
        Real.log (2 / calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))))) := by
  rfl

lemma psWidthReal_nonneg (f : ℝ → ℝ≥0∞) (n K kCard : ℕ) (δ : ℝ) :
    0 ≤ psWidthReal f n K kCard δ :=
  Real.sqrt_nonneg _

/-- Extended-real PS-DME uniform band width `ε_k ∈ [0, ∞]` (Eq. `eq:width_general_new`), mapping
the degenerate case `f⁻¹(K / (δ |K|)) = 0` to `⊤` (so the resulting band is `[0, 1]`). -/
def psWidth (f : ℝ → ℝ≥0∞) (n K kCard : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  if calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) = 0 then ⊤
  else ENNReal.ofReal (psWidthReal f n K kCard δ)

lemma psWidth_def (f : ℝ → ℝ≥0∞) (n K kCard : ℕ) (δ : ℝ) :
    psWidth f n K kCard δ =
      if calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) = 0 then ⊤
      else ENNReal.ofReal (psWidthReal f n K kCard δ) := by
  rfl

lemma psWidth_of_pos {f : ℝ → ℝ≥0∞} {n K kCard : ℕ} {δ : ℝ}
    (hpos : 0 < calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ))))) :
    psWidth f n K kCard δ = ENNReal.ofReal (psWidthReal f n K kCard δ) := by
  simp [psWidth_def, hpos.ne']

/-- PS-DME lower CDF bound `L_k(x)` (Eq. `eq:e_lower`), returning `0` when
`f⁻¹(K / (δ |K|)) = 0` (infinite band width). -/
def psBandLower {κ : Type*} [Fintype κ] [Nonempty κ]
    (f : ℝ → ℝ≥0∞) (xFull : κ → ℝ) (K kCard : ℕ) (δ : ℝ) (x : ℝ) : ℝ :=
  if calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) = 0 then 0
  else clippedBandLower (empiricalCdfOfFintype xFull)
    (psWidthReal f (Fintype.card κ) K kCard δ) x

lemma psBandLower_def {κ : Type*} [Fintype κ] [Nonempty κ]
    (f : ℝ → ℝ≥0∞) (xFull : κ → ℝ) (K kCard : ℕ) (δ x : ℝ) :
    psBandLower f xFull K kCard δ x =
      if calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) = 0 then 0
      else max 0 (empiricalCdfOfFintype xFull x - psWidthReal f (Fintype.card κ) K kCard δ) := by
  rfl

/-- PS-DME upper CDF bound `U_k(x)` (Eq. `eq:e-upper`), returning `1` when
`f⁻¹(K / (δ |K|)) = 0` (infinite band width). -/
def psBandUpper {κ : Type*} [Fintype κ] [Nonempty κ]
    (f : ℝ → ℝ≥0∞) (xFull : κ → ℝ) (K kCard : ℕ) (δ : ℝ) (x : ℝ) : ℝ :=
  if calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) = 0 then 1
  else clippedBandUpper (empiricalCdfOfFintype xFull)
    (psWidthReal f (Fintype.card κ) K kCard δ) x

lemma psBandUpper_def {κ : Type*} [Fintype κ] [Nonempty κ]
    (f : ℝ → ℝ≥0∞) (xFull : κ → ℝ) (K kCard : ℕ) (δ x : ℝ) :
    psBandUpper f xFull K kCard δ x =
      if calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) = 0 then 1
      else min 1 (empiricalCdfOfFintype xFull x + psWidthReal f (Fintype.card κ) K kCard δ) := by
  rfl

lemma psBandLower_of_pos {κ : Type*} [Fintype κ] [Nonempty κ]
    {f : ℝ → ℝ≥0∞} (xFull : κ → ℝ) {K kCard : ℕ} {δ : ℝ}
    (hpos : 0 < calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ))))) (x : ℝ) :
    psBandLower f xFull K kCard δ x =
      max 0 (empiricalCdfOfFintype xFull x - psWidthReal f (Fintype.card κ) K kCard δ) := by
  simp [psBandLower_def, hpos.ne']

lemma psBandUpper_of_pos {κ : Type*} [Fintype κ] [Nonempty κ]
    {f : ℝ → ℝ≥0∞} (xFull : κ → ℝ) {K kCard : ℕ} {δ : ℝ}
    (hpos : 0 < calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ))))) (x : ℝ) :
    psBandUpper f xFull K kCard δ x =
      min 1 (empiricalCdfOfFintype xFull x + psWidthReal f (Fintype.card κ) K kCard δ) := by
  simp [psBandUpper_def, hpos.ne']

lemma psBandLower_of_eq_zero {κ : Type*} [Fintype κ] [Nonempty κ]
    {f : ℝ → ℝ≥0∞} (xFull : κ → ℝ) {K kCard : ℕ} {δ : ℝ}
    (hzero : calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) = 0) (x : ℝ) :
    psBandLower f xFull K kCard δ x = 0 := by
  simp [psBandLower_def, hzero]

lemma psBandUpper_of_eq_zero {κ : Type*} [Fintype κ] [Nonempty κ]
    {f : ℝ → ℝ≥0∞} (xFull : κ → ℝ) {K kCard : ℕ} {δ : ℝ}
    (hzero : calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) = 0) (x : ℝ) :
    psBandUpper f xFull K kCard δ x = 1 := by
  simp [psBandUpper_def, hzero]

lemma exists_not_mem_psBand_iff {κ : Type*} [Fintype κ] [Nonempty κ]
    (f : ℝ → ℝ≥0∞) (xFull : κ → ℝ) (Q : Measure ℝ) (K kCard : ℕ) (δ : ℝ) :
    (∃ t : ℝ, ¬ (psBandLower f xFull K kCard δ t ≤ cdf Q t ∧
        cdf Q t ≤ psBandUpper f xFull K kCard δ t)) ↔
      0 < calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) ∧
        psWidthReal f (Fintype.card κ) K kCard δ <
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype xFull : Measure ℝ) Q := by
  rcases eq_or_lt_of_le
      (calibratorInv_nonneg f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ))))) with
      hzero | hpos
  · simp only [psBandLower_of_eq_zero xFull hzero.symm, psBandUpper_of_eq_zero xFull hzero.symm,
      cdf_nonneg Q, cdf_le_one Q, and_self, not_true_eq_false, exists_false, ← hzero,
      lt_self_iff_false, false_and]
  · simp only [hpos, true_and]
    simp_rw [psBandLower_of_pos xFull hpos, psBandUpper_of_pos xFull hpos]
    exact exists_not_mem_clippedBand_iff_ks_gt xFull Q
      (psWidthReal f (Fintype.card κ) K kCard δ)

/-- Post-selection guaranteed KPI `X_k^* = inf {x : L_k(x) ≥ 1 - γ}` (Section 5.1.2,
Eq. `eq:best_guaranteed_k`). -/
def guaranteedKpi (L : ℝ → ℝ) (γ : ℝ) : ℝ :=
  sInf {x : ℝ | 1 - γ ≤ L x}

lemma guaranteedKpi_def (L : ℝ → ℝ) (γ : ℝ) :
    guaranteedKpi L γ = sInf {x : ℝ | 1 - γ ≤ L x} := by
  rfl

end ECalibratorDefs

end Papers.arxiv_2603_23055
