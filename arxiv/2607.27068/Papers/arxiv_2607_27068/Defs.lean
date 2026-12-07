module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Bačák, "The Kaplan-Meier estimator
   as a limit function of Efron's self-consistency iterations", arXiv:2607.27068v2,
   https://arxiv.org/abs/2607.27068v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.KaplanMeier.Uncensored

/-!
# Cumulative Distribution Functions, Survival Functions, and Efron's Self-Consistency Operator

Foundational definitions and Step 1 invariance results for Efron's self-consistency iterative
scheme for right-censored survival data:

- Cumulative distribution functions (`IsCDF`), Stieltjes-measure correspondence
  (`IsCDF.toStieltjesFunction`, `isCDF_iff_exists_probMeasure`), survival functions
  (`IsSurvivalFunction`), conditional survival ratio
  (`measureReal_Ioi_inter_div_eq_survivalFun_div`), and the strictly positive logistic benchmark
  survival function (`logisticSurvival`).
- Pointwise right-censored multiplicity (`censoredCountAt`), observed-time extrema
  (`minObservedTime`, `maxObservedTime`), Kaplan–Meier bridges (`kaplanMeier_eq_prod_image`,
  `kaplanMeier_eq_prod_univ_of_injective`, `tendsto_kaplanMeier_atBot`), and the finite-sample
  empirical survival function (`empiricalSurvival`).
- Efron's self-consistency operator (`efronMap`), self-consistent estimators
  (`IsSelfConsistentEstimator`), Efron iterations (`efronIter`), boundary positivity and unit-left
  bounds (`efronMap_eq_one_of_lt_minObservedTime`, `efronMap_pos_of_lt_maxObservedTime`,
  `efronIter_succ_pos_of_lt_maxObservedTime`), and preservation of `IsSurvivalFunction`
  (`isSurvivalFunction_efronMap`, `isSurvivalFunction_efronIter`).

## Main declarations

- `Papers.arxiv_2607_27068.IsCDF`, `Papers.arxiv_2607_27068.IsSurvivalFunction`,
  `Papers.arxiv_2607_27068.isCDF_iff_exists_probMeasure`,
  `Papers.arxiv_2607_27068.isSurvivalFunction_iff_exists_probMeasure`,
  `Papers.arxiv_2607_27068.measureReal_Ioi_inter_div_eq_survivalFun_div`,
  `Papers.arxiv_2607_27068.logisticSurvival`,
  `Papers.arxiv_2607_27068.isSurvivalFunction_logisticSurvival`.
- `Papers.arxiv_2607_27068.censoredCountAt`, `Papers.arxiv_2607_27068.minObservedTime`,
  `Papers.arxiv_2607_27068.maxObservedTime`, `Papers.arxiv_2607_27068.kaplanMeier_eq_prod_image`,
  `Papers.arxiv_2607_27068.kaplanMeier_eq_prod_univ_of_injective`,
  `Papers.arxiv_2607_27068.tendsto_kaplanMeier_atBot`,
  `Papers.arxiv_2607_27068.empiricalSurvival`,
  `Papers.arxiv_2607_27068.isSurvivalFunction_empiricalSurvival`.
- `Papers.arxiv_2607_27068.efronMap`, `Papers.arxiv_2607_27068.IsSelfConsistentEstimator`,
  `Papers.arxiv_2607_27068.efronIter`, `Papers.arxiv_2607_27068.efronMap_eq_sum_image`,
  `Papers.arxiv_2607_27068.efronMap_eq_one_of_lt_minObservedTime`,
  `Papers.arxiv_2607_27068.efronIter_succ_eq_one_of_lt_minObservedTime`,
  `Papers.arxiv_2607_27068.empiricalSurvival_le_efronMap`,
  `Papers.arxiv_2607_27068.efronMap_pos_of_lt_maxObservedTime`,
  `Papers.arxiv_2607_27068.efronIter_succ_pos_of_lt_maxObservedTime`,
  `Papers.arxiv_2607_27068.isSurvivalFunction_efronMap`,
  `Papers.arxiv_2607_27068.isSurvivalFunction_efronIter`.

## Source correspondence

Cited from `selfconsistency.tex`:
- Introduction (`\label{eq:self}`, `\label{eq:iter}`):
  `measureReal_Ioi_inter_div_eq_survivalFun_div`, `empiricalSurvival`, `efronMap`,
  `IsSelfConsistentEstimator`, `efronIter`.
- `\label{sec:definitions}`: `IsCDF`, `IsSurvivalFunction`, `isCDF_iff_exists_probMeasure`,
  `isSurvivalFunction_iff_exists_probMeasure`, `censoredCountAt`, `kaplanMeier_eq_prod_image`,
  `kaplanMeier_eq_prod_univ_of_injective`.
- `\label{thm:main}` (Step 1): `efronMap_eq_one_of_lt_minObservedTime`,
  `efronIter_succ_eq_one_of_lt_minObservedTime`, `empiricalSurvival_le_efronMap`,
  `efronMap_pos_of_lt_maxObservedTime`, `efronIter_succ_pos_of_lt_maxObservedTime`,
  `isSurvivalFunction_efronMap`, `isSurvivalFunction_efronIter`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2607_27068

/-! ### Cumulative distribution functions and survival functions -/

section DistributionsAndSurvival

/-- A real cumulative distribution function: monotone, right-continuous everywhere on `ℝ`,
tending to `0` at `-∞` and to `1` at `+∞`. -/
def IsCDF (F : ℝ → ℝ) : Prop :=
  Monotone F ∧ (∀ t, ContinuousWithinAt F (Set.Ici t) t) ∧
    Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1)

/-- Definitional expansion of `IsCDF`. -/
theorem isCDF_def (F : ℝ → ℝ) :
    IsCDF F = (Monotone F ∧ (∀ t, ContinuousWithinAt F (Set.Ici t) t) ∧
      Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1)) := by rfl

/-- Characterization of `IsCDF F` by monotonicity, right-continuity, and limits `0`, `1`. -/
@[simp, grind =]
theorem isCDF_iff {F : ℝ → ℝ} :
    IsCDF F ↔ Monotone F ∧ (∀ t, ContinuousWithinAt F (Set.Ici t) t) ∧
      Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) :=
  Iff.rfl

/-- A cumulative distribution function is monotone nondecreasing on `ℝ`. -/
theorem IsCDF.monotone {F : ℝ → ℝ} (hF : IsCDF F) : Monotone F := hF.1

/-- A cumulative distribution function is right-continuous at every `t : ℝ`. -/
theorem IsCDF.rightContinuous {F : ℝ → ℝ} (hF : IsCDF F) (t : ℝ) :
    ContinuousWithinAt F (Set.Ici t) t := hF.2.1 t

/-- A cumulative distribution function tends to `0` at `-∞`. -/
theorem IsCDF.tendsto_atBot {F : ℝ → ℝ} (hF : IsCDF F) : Tendsto F atBot (𝓝 0) := hF.2.2.1

/-- A cumulative distribution function tends to `1` at `+∞`. -/
theorem IsCDF.tendsto_atTop {F : ℝ → ℝ} (hF : IsCDF F) : Tendsto F atTop (𝓝 1) := hF.2.2.2

/-- A cumulative distribution function is everywhere nonnegative. -/
theorem IsCDF.nonneg {F : ℝ → ℝ} (hF : IsCDF F) (t : ℝ) : 0 ≤ F t :=
  hF.monotone.le_of_tendsto hF.tendsto_atBot t

/-- A cumulative distribution function is everywhere bounded above by `1`. -/
theorem IsCDF.le_one {F : ℝ → ℝ} (hF : IsCDF F) (t : ℝ) : F t ≤ 1 :=
  hF.monotone.ge_of_tendsto hF.tendsto_atTop t

/-- Bundles a function satisfying `IsCDF F` as a `StieltjesFunction ℝ`. -/
def IsCDF.toStieltjesFunction {F : ℝ → ℝ} (hF : IsCDF F) : StieltjesFunction ℝ where
  toFun := F
  mono' := hF.monotone
  right_continuous' := hF.rightContinuous

/-- Evaluation of `hF.toStieltjesFunction` at `t` equals `F t`. -/
@[simp]
theorem IsCDF.toStieltjesFunction_apply {F : ℝ → ℝ} (hF : IsCDF F) (t : ℝ) :
    hF.toStieltjesFunction t = F t := by rfl

/-- The cumulative distribution function `cdf μ` of any real measure `μ` satisfies `IsCDF`. -/
theorem isCDF_cdf (μ : Measure ℝ) : IsCDF (cdf μ) :=
  ⟨monotone_cdf μ, fun t ↦ (cdf μ).right_continuous t, tendsto_cdf_atBot μ, tendsto_cdf_atTop μ⟩

/-- A function `F : ℝ → ℝ` satisfies `IsCDF` if and only if it equals `cdf μ` for some real
probability measure `μ`. -/
theorem isCDF_iff_exists_probMeasure {F : ℝ → ℝ} :
    IsCDF F ↔ ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ), F = cdf μ := by
  constructor
  · intro hF
    let f := hF.toStieltjesFunction
    have hf0 : Tendsto f atBot (𝓝 0) := hF.tendsto_atBot
    have hf1 : Tendsto f atTop (𝓝 1) := hF.tendsto_atTop
    have hprob : IsProbabilityMeasure f.measure := f.isProbabilityMeasure hf0 hf1
    refine ⟨f.measure, hprob, ?_⟩
    have hcdf := cdf_measure_stieltjesFunction f hf0 hf1
    ext t
    have ht := congrArg (fun g : StieltjesFunction ℝ ↦ g t) hcdf
    simpa [f] using ht.symm
  · rintro ⟨μ, _, rfl⟩
    exact isCDF_cdf μ

/-- A real survival function: antitone, right-continuous everywhere on `ℝ`, tending to `1` at
`-∞` and to `0` at `+∞`. -/
def IsSurvivalFunction (S : ℝ → ℝ) : Prop :=
  Antitone S ∧ (∀ t, ContinuousWithinAt S (Set.Ici t) t) ∧
    Tendsto S atBot (𝓝 1) ∧ Tendsto S atTop (𝓝 0)

/-- Definitional expansion of `IsSurvivalFunction`. -/
theorem isSurvivalFunction_def (S : ℝ → ℝ) :
    IsSurvivalFunction S = (Antitone S ∧ (∀ t, ContinuousWithinAt S (Set.Ici t) t) ∧
      Tendsto S atBot (𝓝 1) ∧ Tendsto S atTop (𝓝 0)) := by rfl

/-- Characterization of `IsSurvivalFunction S` by antitonicity, right-continuity, and limits
`1`, `0`. -/
@[simp, grind =]
theorem isSurvivalFunction_iff {S : ℝ → ℝ} :
    IsSurvivalFunction S ↔ Antitone S ∧ (∀ t, ContinuousWithinAt S (Set.Ici t) t) ∧
      Tendsto S atBot (𝓝 1) ∧ Tendsto S atTop (𝓝 0) :=
  Iff.rfl

/-- A survival function is antitone on `ℝ`. -/
theorem IsSurvivalFunction.antitone {S : ℝ → ℝ} (hS : IsSurvivalFunction S) : Antitone S := hS.1

/-- A survival function is right-continuous at every `t : ℝ`. -/
theorem IsSurvivalFunction.rightContinuous {S : ℝ → ℝ} (hS : IsSurvivalFunction S) (t : ℝ) :
    ContinuousWithinAt S (Set.Ici t) t := hS.2.1 t

/-- A survival function tends to `1` at `-∞`. -/
theorem IsSurvivalFunction.tendsto_atBot {S : ℝ → ℝ} (hS : IsSurvivalFunction S) :
    Tendsto S atBot (𝓝 1) := hS.2.2.1

/-- A survival function tends to `0` at `+∞`. -/
theorem IsSurvivalFunction.tendsto_atTop {S : ℝ → ℝ} (hS : IsSurvivalFunction S) :
    Tendsto S atTop (𝓝 0) := hS.2.2.2

/-- A survival function is everywhere nonnegative. -/
theorem IsSurvivalFunction.nonneg {S : ℝ → ℝ} (hS : IsSurvivalFunction S) (t : ℝ) : 0 ≤ S t :=
  hS.antitone.le_of_tendsto hS.tendsto_atTop t

/-- A survival function is everywhere bounded above by `1`. -/
theorem IsSurvivalFunction.le_one {S : ℝ → ℝ} (hS : IsSurvivalFunction S) (t : ℝ) : S t ≤ 1 :=
  hS.antitone.ge_of_tendsto hS.tendsto_atBot t

/-- `S` is a survival function if and only if `t ↦ 1 - S t` is a cumulative distribution
function. -/
theorem isSurvivalFunction_iff_isCDF_one_sub {S : ℝ → ℝ} :
    IsSurvivalFunction S ↔ IsCDF (fun t ↦ 1 - S t) := by
  constructor
  · intro hS
    refine ⟨fun x y hxy ↦ sub_le_sub_left (hS.antitone hxy) 1,
      fun t ↦ continuousWithinAt_const.sub (hS.rightContinuous t), ?_, ?_⟩
    · simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hS.tendsto_atBot
    · simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hS.tendsto_atTop
  · intro hF
    have hS_eq : S = fun t ↦ 1 - (1 - S t) := by ext t; ring
    refine ⟨fun x y hxy ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
    · have hmono := hF.monotone hxy
      linarith
    · rw [hS_eq]
      exact continuousWithinAt_const.sub (hF.rightContinuous t)
    · rw [hS_eq]
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hF.tendsto_atBot
    · rw [hS_eq]
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hF.tendsto_atTop

/-- `S` is a survival function if and only if `S = fun t ↦ 1 - F t` for some `F` satisfying
`IsCDF F`. -/
theorem isSurvivalFunction_iff_exists_isCDF {S : ℝ → ℝ} :
    IsSurvivalFunction S ↔ ∃ F, IsCDF F ∧ S = fun t ↦ 1 - F t := by
  constructor
  · intro hS
    refine ⟨fun t ↦ 1 - S t, isSurvivalFunction_iff_isCDF_one_sub.mp hS, ?_⟩
    ext t
    ring
  · rintro ⟨F, hF, rfl⟩
    rw [isSurvivalFunction_iff_isCDF_one_sub]
    simpa only [sub_sub_cancel] using hF

/-- The survival function `survivalFun μ` of any real measure `μ` satisfies `IsSurvivalFunction`.
-/
theorem isSurvivalFunction_survivalFun (μ : Measure ℝ) : IsSurvivalFunction (survivalFun μ) :=
  ⟨antitone_survivalFun μ, rightContinuous_survivalFun μ,
    tendsto_survivalFun_atBot μ, tendsto_survivalFun_atTop μ⟩

/-- A function `S : ℝ → ℝ` satisfies `IsSurvivalFunction` if and only if it equals
`survivalFun μ` for some real probability measure `μ`. -/
theorem isSurvivalFunction_iff_exists_probMeasure {S : ℝ → ℝ} :
    IsSurvivalFunction S ↔ ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ), S = survivalFun μ := by
  rw [isSurvivalFunction_iff_isCDF_one_sub, isCDF_iff_exists_probMeasure]
  constructor
  · rintro ⟨μ, hprob, hF⟩
    refine ⟨μ, hprob, ?_⟩
    ext t
    have ht := congrFun hF t
    rw [survivalFun_def]
    linarith
  · rintro ⟨μ, hprob, rfl⟩
    refine ⟨μ, hprob, ?_⟩
    ext t
    rw [survivalFun_def, sub_sub_cancel]

/-- Conditional survival ratio identity for a real probability measure `μ`: for `u ≤ t`,
`μ.real (Ioi t ∩ Ioi u) / μ.real (Ioi u) = survivalFun μ t / survivalFun μ u`. -/
theorem measureReal_Ioi_inter_div_eq_survivalFun_div (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u t : ℝ} (hut : u ≤ t) :
    μ.real (Set.Ioi t ∩ Set.Ioi u) / μ.real (Set.Ioi u) =
      survivalFun μ t / survivalFun μ u := by
  rw [Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hut),
    survivalFun_eq_measureReal_Ioi μ t, survivalFun_eq_measureReal_Ioi μ u]

/-- The logistic survival function $S(x) = (1 + e^x)^{-1}$, a smooth strictly positive and
strictly decreasing survival function on `ℝ`. -/
noncomputable def logisticSurvival (x : ℝ) : ℝ := (1 + Real.exp x)⁻¹

/-- Definitional expansion of `logisticSurvival`. -/
theorem logisticSurvival_def (x : ℝ) : logisticSurvival x = (1 + Real.exp x)⁻¹ := by rfl

/-- The logistic survival function is strictly positive everywhere on `ℝ`. -/
theorem logisticSurvival_pos (x : ℝ) : 0 < logisticSurvival x := by
  rw [logisticSurvival_def]
  positivity

/-- The logistic survival function is strictly less than `1` everywhere on `ℝ`. -/
theorem logisticSurvival_lt_one (x : ℝ) : logisticSurvival x < 1 := by
  rw [logisticSurvival_def]
  exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos x])

/-- The logistic survival function is continuous on `ℝ`. -/
theorem continuous_logisticSurvival : Continuous logisticSurvival := by
  rw [show logisticSurvival = fun x ↦ (1 + Real.exp x)⁻¹ by ext x; rfl]
  refine (continuous_const.add Real.continuous_exp).inv₀ fun x ↦ ?_
  exact (add_pos one_pos (Real.exp_pos x)).ne'

/-- The logistic survival function is strictly antitone on `ℝ`. -/
theorem strictAnti_logisticSurvival : StrictAnti logisticSurvival := by
  intro x y hxy
  rw [logisticSurvival_def, logisticSurvival_def]
  refine inv_strictAnti₀ (by positivity) ?_
  linarith [Real.exp_strictMono hxy]

/-- The logistic survival function satisfies `IsSurvivalFunction`. -/
theorem isSurvivalFunction_logisticSurvival : IsSurvivalFunction logisticSurvival := by
  refine ⟨strictAnti_logisticSurvival.antitone,
    fun t ↦ continuous_logisticSurvival.continuousAt.continuousWithinAt, ?_, ?_⟩
  · have hsum : Tendsto (fun x ↦ 1 + Real.exp x) atBot (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add Real.tendsto_exp_atBot
    rw [add_zero] at hsum
    have hinv := hsum.inv₀ one_ne_zero
    rw [inv_one] at hinv
    exact hinv.congr fun x ↦ (logisticSurvival_def x).symm
  · have hsum : Tendsto (fun x ↦ 1 + Real.exp x) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 Real.tendsto_exp_atTop
    exact (tendsto_inv_atTop_zero.comp hsum).congr fun x ↦ (logisticSurvival_def x).symm

end DistributionsAndSurvival

/-! ### Right-censored counts, observed extrema, empirical survival, and Kaplan–Meier bridges -/

section SampleCountsAndExtrema

/-- Pointwise right-censored multiplicity
$\zeta(u) = |\{i \in \iota : t_i = u \wedge \delta_i = \mathrm{false}\}|$. -/
noncomputable def censoredCountAt {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ t i = u ∧ δ i = false).card

/-- Definitional expansion of `censoredCountAt`. -/
theorem censoredCountAt_def {ι : Type*} [Fintype ι] (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    censoredCountAt t δ u = (Finset.univ.filter fun i ↦ t i = u ∧ δ i = false).card := by rfl

/-- On an empty index type, `censoredCountAt` vanishes. -/
@[simp, grind =]
theorem censoredCountAt_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    censoredCountAt t δ u = 0 := by
  simp [censoredCountAt_def]

/-- Under complete observation (`δ = fun _ ↦ true`), `censoredCountAt` vanishes. -/
@[simp, grind =]
theorem censoredCountAt_true {ι : Type*} [Fintype ι] (t : ι → ℝ) (u : ℝ) :
    censoredCountAt t (fun _ ↦ true) u = 0 := by
  simp [censoredCountAt_def]

/-- Under all-censored observations (`δ = fun _ ↦ false`), `censoredCountAt` counts observations
equal to `u`. -/
theorem censoredCountAt_false {ι : Type*} [Fintype ι] (t : ι → ℝ) (u : ℝ) :
    censoredCountAt t (fun _ ↦ false) u = (Finset.univ.filter fun i ↦ t i = u).card := by
  simp [censoredCountAt_def]

/-- Reindexing invariance of `censoredCountAt` under an equivalence `e : ι' ≃ ι`. -/
@[simp]
theorem censoredCountAt_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    censoredCountAt (t ∘ e) (δ ∘ e) u = censoredCountAt t δ u := by
  rw [censoredCountAt_def, censoredCountAt_def]
  exact Finset.card_bij (fun i _ ↦ e i)
    (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩)

/-- At every time `u`, the censored count is bounded by the at-risk count. -/
theorem censoredCountAt_le_atRiskCount {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    censoredCountAt t δ u ≤ atRiskCount t u := by
  rw [censoredCountAt_def, atRiskCount_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1.ge

/-- Exact three-way partition of the at-risk set at threshold `u`: uncensored events at `u`,
censored observations at `u`, and observations strictly exceeding `u`. -/
theorem atRiskCount_eq_eventCountAt_add_censoredCountAt_add_card_gt {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    atRiskCount t u =
      eventCountAt t δ u + censoredCountAt t δ u + (Finset.univ.filter fun i ↦ u < t i).card := by
  classical
  rw [atRiskCount_def, eventCountAt_def, censoredCountAt_def]
  let A₁ := Finset.univ.filter fun i ↦ t i = u ∧ δ i = true
  let A₂ := Finset.univ.filter fun i ↦ t i = u ∧ δ i = false
  let A₃ := Finset.univ.filter fun i ↦ u < t i
  have h12 : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have htrue : δ i = true := (Finset.mem_filter.mp hi₁).2.2
    have hfalse : δ i = false := (Finset.mem_filter.mp hi₂).2.2
    simp [htrue] at hfalse
  have h123 : Disjoint (A₁ ∪ A₂) A₃ := by
    rw [Finset.disjoint_left]
    intro i hi₁₂ hi₃
    have hlt : u < t i := (Finset.mem_filter.mp hi₃).2
    rcases Finset.mem_union.mp hi₁₂ with hi₁ | hi₂
    · exact hlt.ne' (Finset.mem_filter.mp hi₁).2.1
    · exact hlt.ne' (Finset.mem_filter.mp hi₂).2.1
  have hunion : (Finset.univ.filter fun i ↦ u ≤ t i) = A₁ ∪ A₂ ∪ A₃ := by
    ext i
    simp only [A₁, A₂, A₃, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hle
      rcases hle.eq_or_lt with rfl | hlt
      · cases hδ : δ i
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr hlt
    · rintro ((⟨rfl, _⟩ | ⟨rfl, _⟩) | hlt)
      · exact le_rfl
      · exact le_rfl
      · exact hlt.le
  rw [hunion, Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12]

/-- Minimum observed time $\min_{i \in \iota} t_i$ of a nonempty finite sample. -/
noncomputable def minObservedTime {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty t

/-- Definitional expansion of `minObservedTime`. -/
theorem minObservedTime_def {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → ℝ) :
    minObservedTime t = Finset.univ.inf' Finset.univ_nonempty t := by rfl

/-- Maximum observed time $\max_{i \in \iota} t_i$ of a nonempty finite sample. -/
noncomputable def maxObservedTime {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty t

/-- Definitional expansion of `maxObservedTime`. -/
theorem maxObservedTime_def {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → ℝ) :
    maxObservedTime t = Finset.univ.sup' Finset.univ_nonempty t := by rfl

/-- Every sample time is at least `minObservedTime t`. -/
theorem minObservedTime_le {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → ℝ) (i : ι) :
    minObservedTime t ≤ t i :=
  Finset.inf'_le t (Finset.mem_univ i)

/-- Every sample time is at most `maxObservedTime t`. -/
theorem le_maxObservedTime {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → ℝ) (i : ι) :
    t i ≤ maxObservedTime t :=
  Finset.le_sup' t (Finset.mem_univ i)

/-- `minObservedTime t ≤ maxObservedTime t` for every nonempty finite sample. -/
theorem minObservedTime_le_maxObservedTime {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → ℝ) :
    minObservedTime t ≤ maxObservedTime t := by
  inhabit ι
  exact (minObservedTime_le t default).trans (le_maxObservedTime t default)

/-- `minObservedTime t` is attained at some index `i : ι`. -/
theorem exists_eq_minObservedTime {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → ℝ) :
    ∃ i : ι, t i = minObservedTime t := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty t
  exact ⟨i, hi.symm⟩

/-- `maxObservedTime t` is attained at some index `i : ι`. -/
theorem exists_eq_maxObservedTime {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → ℝ) :
    ∃ i : ι, t i = maxObservedTime t := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty t
  exact ⟨i, hi.symm⟩

/-- `x < minObservedTime t` if and only if `x < t i` for all `i : ι`. -/
theorem lt_minObservedTime_iff {ι : Type*} [Fintype ι] [Nonempty ι] {t : ι → ℝ} {x : ℝ} :
    x < minObservedTime t ↔ ∀ i : ι, x < t i := by
  rw [minObservedTime_def, Finset.lt_inf'_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- `maxObservedTime t < x` if and only if `t i < x` for all `i : ι`. -/
theorem maxObservedTime_lt_iff {ι : Type*} [Fintype ι] [Nonempty ι] {t : ι → ℝ} {x : ℝ} :
    maxObservedTime t < x ↔ ∀ i : ι, t i < x := by
  rw [maxObservedTime_def, Finset.sup'_lt_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- For a monotone sample `t : Fin m → ℝ` with `[NeZero m]`, `minObservedTime t` is `t 0`. -/
theorem minObservedTime_eq_first_of_monotone {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : Monotone t) :
    minObservedTime t = t ⟨0, NeZero.pos m⟩ :=
  le_antisymm (minObservedTime_le t ⟨0, NeZero.pos m⟩)
    (Finset.le_inf' Finset.univ_nonempty t fun i _ ↦ ht (Fin.zero_le i))

/-- For a monotone sample `t : Fin m → ℝ` with `[NeZero m]`, `maxObservedTime t` is `t (m - 1)`. -/
theorem maxObservedTime_eq_last_of_monotone {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : Monotone t) :
    maxObservedTime t = t ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩ :=
  le_antisymm
    (Finset.sup'_le Finset.univ_nonempty t fun i _ ↦
      ht (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)))
    (le_maxObservedTime t ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩)

/-- Expresses `kaplanMeier t δ x` as a product over all distinct observed times `u ≤ x` in
`Finset.univ.image t`. -/
theorem kaplanMeier_eq_prod_image {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    kaplanMeier t δ x =
      ∏ u ∈ (Finset.univ.image t).filter (· ≤ x),
        (1 - (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ)) := by
  rw [kaplanMeier_def]
  refine Finset.prod_subset (fun u hu ↦ ?_) (fun u hu hunot ↦ ?_)
  · obtain ⟨huD, hux⟩ := Finset.mem_filter.mp hu
    obtain ⟨i, _, rfl⟩ := mem_eventTimeFinset_iff.mp huD
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem t (Finset.mem_univ i), hux⟩
  · have hux : u ≤ x := (Finset.mem_filter.mp hu).2
    have huD : u ∉ eventTimeFinset t δ := fun hD ↦ hunot (Finset.mem_filter.mpr ⟨hD, hux⟩)
    simp [eventCountAt_eq_zero_of_notMem_eventTimeFinset huD]

/-- When all observed times `t i` are distinct (`Function.Injective t`), `kaplanMeier t δ x` equals
the index-level product over `{i : ι | t i ≤ x}`. -/
theorem kaplanMeier_eq_prod_univ_of_injective {ι : Type*} [Fintype ι]
    {t : ι → ℝ} (ht : Function.Injective t) (δ : ι → Bool) (x : ℝ) :
    kaplanMeier t δ x =
      ∏ i ∈ Finset.univ.filter (fun i ↦ t i ≤ x),
        (1 - (eventCountAt t δ (t i) : ℝ) / (atRiskCount t (t i) : ℝ)) := by
  rw [kaplanMeier_eq_prod_image]
  have himg : (Finset.univ.image t).filter (· ≤ x) =
      (Finset.univ.filter fun i ↦ t i ≤ x).image t := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨i, hti⟩, hux⟩ ↦ ⟨i, hti.symm ▸ hux, hti⟩,
      fun ⟨i, hix, hti⟩ ↦ ⟨⟨i, hti⟩, hti ▸ hix⟩⟩
  rw [himg, Finset.prod_image fun i _ j _ hij ↦ ht hij]

/-- As `x → -∞`, the Kaplan–Meier estimator tends to `1`. -/
theorem tendsto_kaplanMeier_atBot {ι : Type*} [Fintype ι] (t : ι → ℝ) (δ : ι → Bool) :
    Tendsto (kaplanMeier t δ) atBot (𝓝 1) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun x ↦ ?_)
    exact (kaplanMeier_of_isEmpty t δ x).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Iio_mem_atBot (minObservedTime t)] with x (hx : x < minObservedTime t)
    symm
    exact kaplanMeier_eq_one_of_forall_gt fun i _ ↦ lt_minObservedTime_iff.mp hx i

/-- Finite-sample empirical survival function $e(x) = |\{i \in \iota : x < t_i\}| / |\iota|$. -/
noncomputable def empiricalSurvival {ι : Type*} [Fintype ι] (t : ι → ℝ) (x : ℝ) : ℝ :=
  ((Finset.univ.filter fun i ↦ x < t i).card : ℝ) / (Fintype.card ι : ℝ)

/-- Definitional expansion of `empiricalSurvival`. -/
theorem empiricalSurvival_def {ι : Type*} [Fintype ι] (t : ι → ℝ) (x : ℝ) :
    empiricalSurvival t x =
      ((Finset.univ.filter fun i ↦ x < t i).card : ℝ) / (Fintype.card ι : ℝ) := by rfl

/-- On an empty index type, `empiricalSurvival` vanishes. -/
@[simp, grind =]
theorem empiricalSurvival_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (t : ι → ℝ) (x : ℝ) :
    empiricalSurvival t x = 0 := by
  simp [empiricalSurvival_def]

/-- Reindexing invariance of `empiricalSurvival` under an equivalence `e : ι' ≃ ι`. -/
@[simp]
theorem empiricalSurvival_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (t : ι → ℝ) (x : ℝ) :
    empiricalSurvival (t ∘ e) x = empiricalSurvival t x := by
  rw [empiricalSurvival_def, empiricalSurvival_def, Fintype.card_congr e]
  congr 2
  exact Finset.card_bij (fun i _ ↦ e i)
    (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩)

/-- For a nonempty sample `t`, `empiricalSurvival t x` coincides with `survivalFun` of
`TauCeti.Probability.empiricalMeasureOfFintype t`. -/
theorem empiricalSurvival_eq_survivalFun_empiricalMeasureOfFintype {ι : Type*}
    [Fintype ι] [Nonempty ι] (t : ι → ℝ) (x : ℝ) :
    empiricalSurvival t x =
      survivalFun (TauCeti.Probability.empiricalMeasureOfFintype t : Measure ℝ) x := by
  rw [empiricalSurvival_def, survivalFun_empiricalMeasureOfFintype]

/-- For a nonempty sample `t`, `empiricalSurvival t x` coincides with the uncensored
Kaplan–Meier estimator `kaplanMeier t (fun _ ↦ true) x`. -/
theorem empiricalSurvival_eq_kaplanMeier_true {ι : Type*} [Fintype ι] [Nonempty ι]
    (t : ι → ℝ) (x : ℝ) :
    empiricalSurvival t x = kaplanMeier t (fun _ ↦ true) x := by
  rw [empiricalSurvival_def, kaplanMeier_true_eq_card_div]

/-- For a nonempty sample `t`, `empiricalSurvival t` satisfies `IsSurvivalFunction`. -/
theorem isSurvivalFunction_empiricalSurvival {ι : Type*} [Fintype ι] [Nonempty ι]
    (t : ι → ℝ) : IsSurvivalFunction (empiricalSurvival t) := by
  have heq : empiricalSurvival t =
      survivalFun (TauCeti.Probability.empiricalMeasureOfFintype t : Measure ℝ) := by
    ext x
    exact empiricalSurvival_eq_survivalFun_empiricalMeasureOfFintype t x
  rw [heq]
  exact isSurvivalFunction_survivalFun _

/-- The empirical survival function is everywhere nonnegative. -/
theorem empiricalSurvival_nonneg {ι : Type*} [Fintype ι] (t : ι → ℝ) (x : ℝ) :
    0 ≤ empiricalSurvival t x := by
  rw [empiricalSurvival_def]
  positivity

/-- The empirical survival function is everywhere bounded above by `1`. -/
theorem empiricalSurvival_le_one {ι : Type*} [Fintype ι] (t : ι → ℝ) (x : ℝ) :
    empiricalSurvival t x ≤ 1 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · rw [empiricalSurvival_def, div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- The empirical survival function `x ↦ empiricalSurvival t x` is antitone on `ℝ`. -/
theorem antitone_empiricalSurvival {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    Antitone (empiricalSurvival t) := by
  intro x₁ x₂ hx
  rw [empiricalSurvival_def, empiricalSurvival_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hx.trans_lt hi)

/-- Right-continuity of `empiricalSurvival t` at every point `x : ℝ`. -/
theorem rightContinuous_empiricalSurvival {ι : Type*} [Fintype ι] (t : ι → ℝ) (x : ℝ) :
    ContinuousWithinAt (empiricalSurvival t) (Set.Ici x) x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact continuousWithinAt_const.congr
      (fun y _ ↦ empiricalSurvival_of_isEmpty t y) (empiricalSurvival_of_isEmpty t x)
  · exact (isSurvivalFunction_empiricalSurvival t).rightContinuous x

/-- Below `minObservedTime t`, `empiricalSurvival t x` equals `1`. -/
theorem empiricalSurvival_eq_one_of_lt_minObservedTime {ι : Type*} [Fintype ι] [Nonempty ι]
    {t : ι → ℝ} {x : ℝ} (hx : x < minObservedTime t) :
    empiricalSurvival t x = 1 := by
  rw [empiricalSurvival_def]
  have hall : (Finset.univ.filter fun i ↦ x < t i) = Finset.univ := by
    ext i
    simp [lt_minObservedTime_iff.mp hx i]
  rw [hall, Finset.card_univ, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- At or above `maxObservedTime t`, `empiricalSurvival t x` equals `0`. -/
theorem empiricalSurvival_eq_zero_of_maxObservedTime_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {t : ι → ℝ} {x : ℝ} (hx : maxObservedTime t ≤ x) :
    empiricalSurvival t x = 0 := by
  rw [empiricalSurvival_def]
  have hemp : (Finset.univ.filter fun i ↦ x < t i) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ hlt
    exact (le_maxObservedTime t i).not_gt (hx.trans_lt hlt)
  rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Strictly below `maxObservedTime t`, `empiricalSurvival t x` is at least `1 / card ι`. -/
theorem one_div_card_le_empiricalSurvival_of_lt_maxObservedTime {ι : Type*}
    [Fintype ι] [Nonempty ι] {t : ι → ℝ} {x : ℝ} (hx : x < maxObservedTime t) :
    1 / (Fintype.card ι : ℝ) ≤ empiricalSurvival t x := by
  obtain ⟨i, hi⟩ := exists_eq_maxObservedTime t
  have hmem : i ∈ Finset.univ.filter fun j ↦ x < t j := by
    simp [hi, hx]
  have hcard : 1 ≤ (Finset.univ.filter fun j ↦ x < t j).card := Finset.card_pos.mpr ⟨i, hmem⟩
  rw [empiricalSurvival_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast hcard

/-- Strictly below `maxObservedTime t`, `empiricalSurvival t x` is strictly positive. -/
theorem empiricalSurvival_pos_of_lt_maxObservedTime {ι : Type*} [Fintype ι] [Nonempty ι]
    {t : ι → ℝ} {x : ℝ} (hx : x < maxObservedTime t) :
    0 < empiricalSurvival t x :=
  lt_of_lt_of_le (div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos))
    (one_div_card_le_empiricalSurvival_of_lt_maxObservedTime hx)

end SampleCountsAndExtrema

/-! ### Efron's self-consistency operator, self-consistent estimators, and Step 1 -/

section EfronSelfConsistency

/-- Efron's self-consistency operator
$Q(S)(x) = e(x) + \frac{1}{|\iota|} \sum_{t_i \le x,\; \delta_i = \mathrm{false}}
\frac{S(x)}{S(t_i)}$. -/
noncomputable def efronMap {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (S : ℝ → ℝ) (x : ℝ) : ℝ :=
  empiricalSurvival t x +
    (∑ i ∈ Finset.univ.filter (fun i ↦ t i ≤ x ∧ δ i = false), S x / S (t i)) /
      (Fintype.card ι : ℝ)

/-- Definitional expansion of `efronMap`. -/
theorem efronMap_def {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (S : ℝ → ℝ) (x : ℝ) :
    efronMap t δ S x =
      empiricalSurvival t x +
        (∑ i ∈ Finset.univ.filter (fun i ↦ t i ≤ x ∧ δ i = false), S x / S (t i)) /
          (Fintype.card ι : ℝ) := by rfl

/-- On an empty index type, `efronMap` vanishes. -/
@[simp, grind =]
theorem efronMap_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (t : ι → ℝ) (δ : ι → Bool) (S : ℝ → ℝ) (x : ℝ) :
    efronMap t δ S x = 0 := by
  simp [efronMap_def]

/-- Reindexing invariance of `efronMap` under an equivalence `e : ι' ≃ ι`. -/
@[simp]
theorem efronMap_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (t : ι → ℝ) (δ : ι → Bool) (S : ℝ → ℝ) (x : ℝ) :
    efronMap (t ∘ e) (δ ∘ e) S x = efronMap t δ S x := by
  rw [efronMap_def, efronMap_def, empiricalSurvival_comp_equiv, Fintype.card_congr e]
  congr 2
  exact Finset.sum_bij (fun i _ ↦ e i)
    (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, by simpa using hj, by simp⟩)
    (fun i _ ↦ rfl)

/-- Under complete observation (`δ = fun _ ↦ true`), `efronMap` reduces to `empiricalSurvival`. -/
@[simp, grind =]
theorem efronMap_true {ι : Type*} [Fintype ι] (t : ι → ℝ) (S : ℝ → ℝ) (x : ℝ) :
    efronMap t (fun _ ↦ true) S x = empiricalSurvival t x := by
  simp [efronMap_def]

/-- Fiber decomposition of `efronMap` over distinct observed times `u ≤ x`, weighting each
ratio `S x / S u` by the censored multiplicity `censoredCountAt t δ u`. -/
theorem efronMap_eq_sum_image {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (S : ℝ → ℝ) (x : ℝ) :
    efronMap t δ S x =
      empiricalSurvival t x +
        (∑ u ∈ (Finset.univ.image t).filter (· ≤ x),
          (censoredCountAt t δ u : ℝ) * (S x / S u)) / (Fintype.card ι : ℝ) := by
  rw [efronMap_def]
  congr 2
  let A : Finset ι := Finset.univ.filter (fun i ↦ t i ≤ x ∧ δ i = false)
  have hmaps : ∀ i ∈ A, t i ∈ (Finset.univ.image t).filter (· ≤ x) := fun i hi ↦ by
    have hmem := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem t (Finset.mem_univ i), hmem.2.1⟩
  have hfib := Finset.sum_fiberwise_of_maps_to' (s := A)
    (t := (Finset.univ.image t).filter (· ≤ x)) hmaps (fun u ↦ S x / S u)
  rw [← hfib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hux : u ≤ x := (Finset.mem_filter.mp hu).2
  have hfilter : (A.filter fun i ↦ t i = u) = Finset.univ.filter fun i ↦ t i = u ∧ δ i = false := by
    ext i
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨_, hδ⟩, htu⟩ ↦ ⟨htu, hδ⟩, fun ⟨htu, hδ⟩ ↦ ⟨⟨htu.symm ▸ hux, hδ⟩, htu⟩⟩
  rw [hfilter, Finset.sum_const, nsmul_eq_mul, censoredCountAt_def]

/-- A self-consistent estimator for `(t, δ)`: antitone, right-continuous everywhere, tending to `1`
at `-∞`, everywhere nonnegative, and a fixed point of `efronMap t δ`. -/
def IsSelfConsistentEstimator {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (S : ℝ → ℝ) : Prop :=
  Antitone S ∧ (∀ x, ContinuousWithinAt S (Set.Ici x) x) ∧
    Tendsto S atBot (𝓝 1) ∧ (∀ x, 0 ≤ S x) ∧ (∀ x, efronMap t δ S x = S x)

/-- Definitional expansion of `IsSelfConsistentEstimator`. -/
theorem isSelfConsistentEstimator_def {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (S : ℝ → ℝ) :
    IsSelfConsistentEstimator t δ S =
      (Antitone S ∧ (∀ x, ContinuousWithinAt S (Set.Ici x) x) ∧
        Tendsto S atBot (𝓝 1) ∧ (∀ x, 0 ≤ S x) ∧ (∀ x, efronMap t δ S x = S x)) := by rfl

/-- Characterization of `IsSelfConsistentEstimator t δ S`. -/
@[simp, grind =]
theorem isSelfConsistentEstimator_iff {ι : Type*} [Fintype ι]
    {t : ι → ℝ} {δ : ι → Bool} {S : ℝ → ℝ} :
    IsSelfConsistentEstimator t δ S ↔
      Antitone S ∧ (∀ x, ContinuousWithinAt S (Set.Ici x) x) ∧
        Tendsto S atBot (𝓝 1) ∧ (∀ x, 0 ≤ S x) ∧ (∀ x, efronMap t δ S x = S x) :=
  Iff.rfl

/-- A self-consistent estimator is antitone on `ℝ`. -/
theorem IsSelfConsistentEstimator.antitone {ι : Type*} [Fintype ι]
    {t : ι → ℝ} {δ : ι → Bool} {S : ℝ → ℝ} (hS : IsSelfConsistentEstimator t δ S) :
    Antitone S := hS.1

/-- A self-consistent estimator is right-continuous at every `x : ℝ`. -/
theorem IsSelfConsistentEstimator.rightContinuous {ι : Type*} [Fintype ι]
    {t : ι → ℝ} {δ : ι → Bool} {S : ℝ → ℝ} (hS : IsSelfConsistentEstimator t δ S) (x : ℝ) :
    ContinuousWithinAt S (Set.Ici x) x := hS.2.1 x

/-- A self-consistent estimator tends to `1` at `-∞`. -/
theorem IsSelfConsistentEstimator.tendsto_atBot {ι : Type*} [Fintype ι]
    {t : ι → ℝ} {δ : ι → Bool} {S : ℝ → ℝ} (hS : IsSelfConsistentEstimator t δ S) :
    Tendsto S atBot (𝓝 1) := hS.2.2.1

/-- A self-consistent estimator is everywhere nonnegative. -/
theorem IsSelfConsistentEstimator.nonneg {ι : Type*} [Fintype ι]
    {t : ι → ℝ} {δ : ι → Bool} {S : ℝ → ℝ} (hS : IsSelfConsistentEstimator t δ S) (x : ℝ) :
    0 ≤ S x := hS.2.2.2.1 x

/-- A self-consistent estimator is everywhere bounded above by `1`. -/
theorem IsSelfConsistentEstimator.le_one {ι : Type*} [Fintype ι]
    {t : ι → ℝ} {δ : ι → Bool} {S : ℝ → ℝ} (hS : IsSelfConsistentEstimator t δ S) (x : ℝ) :
    S x ≤ 1 :=
  hS.antitone.ge_of_tendsto hS.tendsto_atBot x

/-- A self-consistent estimator satisfies the fixed-point equation `efronMap t δ S x = S x` at
every `x : ℝ`. -/
theorem IsSelfConsistentEstimator.efronMap_eq {ι : Type*} [Fintype ι]
    {t : ι → ℝ} {δ : ι → Bool} {S : ℝ → ℝ} (hS : IsSelfConsistentEstimator t δ S) (x : ℝ) :
    efronMap t δ S x = S x := hS.2.2.2.2 x

/-- Any survival function `S` is a self-consistent estimator for `(t, δ)` if and only if it is
a fixed point of `efronMap t δ`. -/
theorem IsSurvivalFunction.isSelfConsistentEstimator_iff {ι : Type*} [Fintype ι]
    {t : ι → ℝ} {δ : ι → Bool} {S : ℝ → ℝ} (hS : IsSurvivalFunction S) :
    IsSelfConsistentEstimator t δ S ↔ ∀ x, efronMap t δ S x = S x :=
  ⟨fun h ↦ h.efronMap_eq,
    fun h ↦ ⟨hS.antitone, hS.rightContinuous, hS.tendsto_atBot, hS.nonneg, h⟩⟩

/-- Efron's iterative sequence `efronIter t δ S₁ k` starting at `S₁` for `k = 0` and applying
`efronMap t δ` inductively at each step `k + 1`. -/
noncomputable def efronIter {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (S₁ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => S₁
  | k + 1 => efronMap t δ (efronIter t δ S₁ k)

/-- Definitional expansion of `efronIter`. -/
theorem efronIter_def {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (S₁ : ℝ → ℝ) (k : ℕ) :
    efronIter t δ S₁ k =
      match k with
      | 0 => S₁
      | m + 1 => efronMap t δ (efronIter t δ S₁ m) := by
  cases k <;> rfl

/-- Zero-step evaluation of `efronIter`. -/
@[simp, grind =]
theorem efronIter_zero {ι : Type*} [Fintype ι] (t : ι → ℝ) (δ : ι → Bool) (S₁ : ℝ → ℝ) :
    efronIter t δ S₁ 0 = S₁ := by rfl

/-- Successor step of `efronIter`. -/
@[simp, grind =]
theorem efronIter_succ {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (S₁ : ℝ → ℝ) (k : ℕ) :
    efronIter t δ S₁ (k + 1) = efronMap t δ (efronIter t δ S₁ k) := by rfl

/-- Reindexing invariance of `efronIter` under an equivalence `e : ι' ≃ ι`. -/
@[simp]
theorem efronIter_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (t : ι → ℝ) (δ : ι → Bool) (S₁ : ℝ → ℝ) (k : ℕ) :
    efronIter (t ∘ e) (δ ∘ e) S₁ k = efronIter t δ S₁ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [efronIter_succ, efronIter_succ, ih]
    ext x
    exact efronMap_comp_equiv e t δ _ x

/-- Shift identity: `efronIter t δ S₁ (k + 1)` equals `efronIter t δ (efronMap t δ S₁) k`. -/
theorem efronIter_add_one_eq {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (S₁ : ℝ → ℝ) :
    ∀ k, efronIter t δ S₁ (k + 1) = efronIter t δ (efronMap t δ S₁) k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [efronIter_succ, ih, efronIter_succ]

/-- For `x < minObservedTime t`, `efronMap t δ S x = 1` regardless of `S`. -/
theorem efronMap_eq_one_of_lt_minObservedTime {ι : Type*} [Fintype ι] [Nonempty ι]
    {t : ι → ℝ} {δ : ι → Bool} {S : ℝ → ℝ} {x : ℝ} (hx : x < minObservedTime t) :
    efronMap t δ S x = 1 := by
  rw [efronMap_def, empiricalSurvival_eq_one_of_lt_minObservedTime hx]
  have hemp : Finset.univ.filter (fun i ↦ t i ≤ x ∧ δ i = false) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ hle
    exact (lt_minObservedTime_iff.mp hx i).not_ge hle.1
  rw [hemp, Finset.sum_empty, zero_div, add_zero]

/-- For `x < minObservedTime t`, every positive iterate `efronIter t δ S₁ (k + 1) x` equals `1`.
-/
theorem efronIter_succ_eq_one_of_lt_minObservedTime {ι : Type*} [Fintype ι] [Nonempty ι]
    {t : ι → ℝ} {δ : ι → Bool} {S₁ : ℝ → ℝ} {k : ℕ} {x : ℝ} (hx : x < minObservedTime t) :
    efronIter t δ S₁ (k + 1) x = 1 := by
  rw [efronIter_succ]
  exact efronMap_eq_one_of_lt_minObservedTime hx

/-- Whenever `S` is everywhere nonnegative, `empiricalSurvival t x ≤ efronMap t δ S x`. -/
theorem empiricalSurvival_le_efronMap {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) {S : ℝ → ℝ} (hS : ∀ u, 0 ≤ S u) (x : ℝ) :
    empiricalSurvival t x ≤ efronMap t δ S x := by
  rw [efronMap_def, le_add_iff_nonneg_right]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Nat.cast_nonneg _)
  exact div_nonneg (hS x) (hS (t i))

/-- Whenever `S` is everywhere nonnegative and `x < maxObservedTime t`,
`0 < efronMap t δ S x`. -/
theorem efronMap_pos_of_lt_maxObservedTime {ι : Type*} [Fintype ι] [Nonempty ι]
    {t : ι → ℝ} {δ : ι → Bool} {S : ℝ → ℝ} (hS : ∀ u, 0 ≤ S u) {x : ℝ}
    (hx : x < maxObservedTime t) :
    0 < efronMap t δ S x :=
  (empiricalSurvival_pos_of_lt_maxObservedTime hx).trans_le
    (empiricalSurvival_le_efronMap t δ hS x)

private noncomputable def efronTerm {ι : Type*} (t : ι → ℝ) (δ : ι → Bool)
    (S : ℝ → ℝ) (i : ι) (x : ℝ) : ℝ :=
  if x < t i then 1 else if δ i = false then S x / S (t i) else 0

private lemma efronMap_eq_sum_efronTerm_div {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (S : ℝ → ℝ) (x : ℝ) :
    efronMap t δ S x = (∑ i : ι, efronTerm t δ S i x) / (Fintype.card ι : ℝ) := by
  classical
  let A : Finset ι := Finset.univ.filter fun i ↦ x < t i
  let B : Finset ι := Finset.univ.filter fun i ↦ t i ≤ x ∧ δ i = false
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    exact (Finset.mem_filter.mp hiA).2.not_ge (Finset.mem_filter.mp hiB).2.1
  have hsum_A : ∑ i ∈ A, efronTerm t δ S i x = (A.card : ℝ) := by
    calc
      ∑ i ∈ A, efronTerm t δ S i x = ∑ _ ∈ A, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [efronTerm, (Finset.mem_filter.mp hi).2]
      _ = (A.card : ℝ) := by simp
  have hsum_B : ∑ i ∈ B, efronTerm t δ S i x = ∑ i ∈ B, S x / S (t i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hmem := (Finset.mem_filter.mp hi).2
    simp [efronTerm, hmem.1.not_gt, hmem.2]
  have hsum_compl : ∑ i ∈ (A ∪ B)ᶜ, efronTerm t δ S i x = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [A, B, Finset.mem_compl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or, not_lt, not_and] at hi
    simp [efronTerm, hi.1.not_gt, hi.2 hi.1]
  have htotal : ∑ i : ι, efronTerm t δ S i x =
      (A.card : ℝ) + ∑ i ∈ B, S x / S (t i) := by
    rw [← Finset.sum_add_sum_compl (A ∪ B) (fun i ↦ efronTerm t δ S i x), hsum_compl, add_zero,
      Finset.sum_union hdisj, hsum_A, hsum_B]
  rw [efronMap_def, empiricalSurvival_def, htotal, add_div]

private lemma antitone_efronTerm {ι : Type*} (t : ι → ℝ) (δ : ι → Bool) {S : ℝ → ℝ}
    (hS : IsSurvivalFunction S) (i : ι) : Antitone (efronTerm t δ S i) := by
  intro x y hxy
  dsimp only [efronTerm]
  by_cases hy : y < t i
  · have hx : x < t i := hxy.trans_lt hy
    simp [hx, hy]
  · have hti_le_y : t i ≤ y := not_lt.mp hy
    by_cases hx : x < t i
    · simp only [hx, hy, ↓reduceIte]
      split_ifs with hδ
      · exact div_le_one_of_le₀ (hS.antitone hti_le_y) (hS.nonneg (t i))
      · exact zero_le_one
    · simp only [hx, hy, ↓reduceIte]
      split_ifs with hδ
      · exact div_le_div_of_nonneg_right (hS.antitone hxy) (hS.nonneg (t i))
      · exact le_rfl

private lemma rightContinuous_efronTerm {ι : Type*} (t : ι → ℝ) (δ : ι → Bool) {S : ℝ → ℝ}
    (hS : IsSurvivalFunction S) (i : ι) (x : ℝ) :
    ContinuousWithinAt (efronTerm t δ S i) (Set.Ici x) x := by
  by_cases hx : x < t i
  · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_
      (by simp [efronTerm, hx])
    filter_upwards [Ico_mem_nhdsGE hx] with y hy
    simp [efronTerm, hy.2]
  · have hle : t i ≤ x := not_lt.mp hx
    cases hδ : δ i
    · have heq : ∀ y ∈ Set.Ici x, efronTerm t δ S i y = S y / S (t i) := fun y hy ↦ by
        have hny : ¬ y < t i := (hle.trans hy).not_gt
        simp [efronTerm, hny, hδ]
      refine ((hS.rightContinuous x).div_const (S (t i))).congr heq ?_
      exact heq x le_rfl
    · have heq : ∀ y ∈ Set.Ici x, efronTerm t δ S i y = 0 := fun y hy ↦ by
        have hny : ¬ y < t i := (hle.trans hy).not_gt
        simp [efronTerm, hny, hδ]
      refine continuousWithinAt_const.congr heq ?_
      exact heq x le_rfl

/-- Efron's operator `efronMap t δ` maps any `IsSurvivalFunction` to a `IsSurvivalFunction`. -/
theorem isSurvivalFunction_efronMap {ι : Type*} [Fintype ι] [Nonempty ι]
    (t : ι → ℝ) (δ : ι → Bool) {S : ℝ → ℝ} (hS : IsSurvivalFunction S) :
    IsSurvivalFunction (efronMap t δ S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    rw [efronMap_eq_sum_efronTerm_div, efronMap_eq_sum_efronTerm_div]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ ↦ antitone_efronTerm t δ hS i hxy) (Nat.cast_nonneg _)
  · intro x
    have hfun : efronMap t δ S = fun y ↦ (∑ i : ι, efronTerm t δ S i y) / (Fintype.card ι : ℝ) := by
      ext y
      exact efronMap_eq_sum_efronTerm_div t δ S y
    rw [hfun]
    exact (tendsto_finsetSum Finset.univ fun i _ ↦
      rightContinuous_efronTerm t δ hS i x).div_const _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Iio_mem_atBot (minObservedTime t)] with x (hx : x < minObservedTime t)
    symm
    exact efronMap_eq_one_of_lt_minObservedTime hx
  · let C : Finset ι := Finset.univ.filter fun i ↦ δ i = false
    have hlim : Tendsto (fun x ↦ (∑ i ∈ C, S x / S (t i)) / (Fintype.card ι : ℝ))
        atTop (𝓝 0) := by
      have hsum : Tendsto (fun x ↦ ∑ i ∈ C, S x / S (t i)) atTop (𝓝 (∑ _i ∈ C, (0 : ℝ))) :=
        tendsto_finsetSum C fun i _ ↦ by
          simpa only [zero_div] using hS.tendsto_atTop.div_const (S (t i))
      simp only [Finset.sum_const_zero] at hsum
      simpa only [zero_div] using hsum.div_const (Fintype.card ι : ℝ)
    refine hlim.congr' ?_
    filter_upwards [Ici_mem_atTop (maxObservedTime t)] with x (hx : maxObservedTime t ≤ x)
    have hfilt : Finset.univ.filter (fun i ↦ t i ≤ x ∧ δ i = false) = C := by
      ext i
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(le_maxObservedTime t i).trans hx, h⟩⟩
    rw [efronMap_def, empiricalSurvival_eq_zero_of_maxObservedTime_le hx, zero_add, hfilt]

/-- Every iterate `efronIter t δ S₁ k` starting from a survival function `S₁` is a survival
function. -/
theorem isSurvivalFunction_efronIter {ι : Type*} [Fintype ι] [Nonempty ι]
    (t : ι → ℝ) (δ : ι → Bool) {S₁ : ℝ → ℝ} (hS₁ : IsSurvivalFunction S₁) (k : ℕ) :
    IsSurvivalFunction (efronIter t δ S₁ k) := by
  induction k with
  | zero => exact hS₁
  | succ k ih =>
    rw [efronIter_succ]
    exact isSurvivalFunction_efronMap t δ ih

/-- Starting from any survival function `S₁`, every positive iterate `efronIter t δ S₁ (k + 1)`
is strictly positive on `(-∞, maxObservedTime t)`. -/
theorem efronIter_succ_pos_of_lt_maxObservedTime {ι : Type*} [Fintype ι] [Nonempty ι]
    {t : ι → ℝ} {δ : ι → Bool} {S₁ : ℝ → ℝ} (hS₁ : IsSurvivalFunction S₁) (k : ℕ) {x : ℝ}
    (hx : x < maxObservedTime t) :
    0 < efronIter t δ S₁ (k + 1) x := by
  rw [efronIter_succ]
  exact efronMap_pos_of_lt_maxObservedTime (isSurvivalFunction_efronIter t δ hS₁ k).nonneg hx

end EfronSelfConsistency

end Papers.arxiv_2607_27068
