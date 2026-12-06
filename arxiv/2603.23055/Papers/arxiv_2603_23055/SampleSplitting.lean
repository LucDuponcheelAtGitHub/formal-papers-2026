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
public import Papers.arxiv_2603_23055.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Sample-Splitting Distributional Model Evaluation (SS-DME)

Formalizes Section 3.1, Lemma 1 (`\label{theorem:validity_split}` / Appendix C
`\label{app:proof_lemma_1}`), and Section 5.1.2 guaranteed KPI properties
(`\label{eq:best_guaranteed_k}`) of Farzaneh and Simeone, *Post-Selection Distributional Model
Evaluation* (`arXiv:2603.23055v4`):

* Evaluation-split Dvoretzky--Kiefer--Wolfowitz--Massart bound (`ss_dkw_bound`) and exact SS-DME
  width exponential identity (`two_mul_exp_neg_two_mul_sq_ssWidth`).
* Band ordering, monotonicity, right-continuity, and Kolmogorov--Smirnov coverage characterization
  (`ssBandLower_le_ssBandUpper`, `mem_ssBand_iff_ks_le`, `continuousWithinAt_ssBandLower_Ici`).
* Lemma 1 (`ss_dme_fcr_le`, `ss_dme_fcr_le_of_split`, and partitioned selection/evaluation
  specialization `ss_dme_fcr_le_of_sel_eval`): false coverage rate control `FCR ≤ δ` for any
  measurable pre-selection rule independent of the evaluation split.
* Section 5.1.2 post-selection guaranteed KPI (`guaranteedKpi_antitone_lower`,
  `cdf_guaranteedKpi_ge`, `one_sub_cdf_guaranteedKpi_le`, `quantile_le_guaranteedKpi`,
  `measureReal_Ioi_guaranteedKpi_le`, `ssBandLower_guaranteedKpi_valid`).
* Non-vacuity witness (`exists_nontrivial_split_dme_witness`) on a product space with two
  distinct non-Dirac Bernoulli KPI distributions and nontrivial variable-cardinality selection.

All declarations in this module are proved under standard Lean axioms (with the
Dvoretzky--Kiefer--Wolfowitz inequality proved in
`PaperLib.Probability.Concentration.DvoretzkyKieferWolfowitz`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal Topology

namespace Papers.arxiv_2603_23055

/-! ### Section 3.1: DKW Split Bound, SS-DME Width Identity, and Band Properties -/

section SampleSplittingBounds

/-- Dvoretzky--Kiefer--Wolfowitz--Massart uniform concentration bound on the evaluation split
(Eq. `eq:dkw_split`): for i.i.d. evaluation samples `xEval : κ → Ω → ℝ` with law `Q`, the
probability that the Kolmogorov--Smirnov distance exceeds `ε ≥ 0` is at most
`2 * exp (-2 * |κ| * ε ^ 2)`. -/
theorem ss_dkw_bound {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {xEval : κ → Ω → ℝ} (hxEval : ∀ i, Measurable (xEval i))
    (hmap : ∀ i, μ.map (xEval i) = Q) (hindep : iIndepFun xEval μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ xEval i ω) : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
  measureReal_kolmogorovSmirnovDist_gt_le hxEval hmap hindep hε

/-- Evaluation-split DKW bound expressed directly in terms of miscoverage of the symmetric clipped
confidence band `[clippedBandLower, clippedBandUpper]` around `empiricalCdfOfFintype`. -/
theorem ss_dkw_bound_clippedBand {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {xEval : κ → Ω → ℝ} (hxEval : ∀ i, Measurable (xEval i))
    (hmap : ∀ i, μ.map (xEval i) = Q) (hindep : iIndepFun xEval μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ t : ℝ, ¬ (clippedBandLower
        (empiricalCdfOfFintype (fun i ↦ xEval i ω)) ε t ≤ cdf Q t ∧
        cdf Q t ≤ clippedBandUpper (empiricalCdfOfFintype (fun i ↦ xEval i ω)) ε t)} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  have hset : {ω | ∃ t : ℝ, ¬ (clippedBandLower
        (empiricalCdfOfFintype (fun i ↦ xEval i ω)) ε t ≤ cdf Q t ∧
        cdf Q t ≤ clippedBandUpper (empiricalCdfOfFintype (fun i ↦ xEval i ω)) ε t)} =
      {ω | ε < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ xEval i ω) : Measure ℝ) Q} := by
    ext ω
    exact exists_not_mem_clippedBand_iff_ks_gt (fun i ↦ xEval i ω) Q ε
  rw [hset]
  exact ss_dkw_bound hxEval hmap hindep hε

private lemma two_div_delta_gt_two {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    2 < 2 / δ := by
  rw [lt_div_iff₀ hδ₀]
  linarith

/-- Squared SS-DME band radius `ssWidth` under `δ ∈ (0, 1)`. -/
lemma ssWidth_sq (nEval : ℕ) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    (ssWidth nEval δ) ^ 2 = 1 / (2 * (nEval : ℝ)) * Real.log (2 / δ) := by
  rw [ssWidth_def]
  have hgt : 1 < 2 / δ := lt_trans one_lt_two (two_div_delta_gt_two hδ₀ hδ₁)
  have hlog : 0 ≤ Real.log (2 / δ) := (Real.log_pos hgt).le
  exact Real.sq_sqrt (mul_nonneg (by positivity) hlog)

/-- Positivity of the SS-DME band radius `ssWidth` whenever `0 < nEval` and `0 < δ < 1`. -/
lemma ssWidth_pos {nEval : ℕ} {δ : ℝ} (hn : 0 < nEval) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    0 < ssWidth nEval δ := by
  rw [ssWidth_def]
  have hn_pos : (0 : ℝ) < nEval := by exact_mod_cast hn
  have hgt : 1 < 2 / δ := lt_trans one_lt_two (two_div_delta_gt_two hδ₀ hδ₁)
  exact Real.sqrt_pos.mpr (mul_pos (by positivity) (Real.log_pos hgt))

/-- Exact SS-DME DKW tail identity (Appendix C):
`2 * exp (-2 * nEval * (ssWidth nEval δ) ^ 2) = δ`. -/
theorem two_mul_exp_neg_two_mul_sq_ssWidth {nEval : ℕ} {δ : ℝ}
    (hn : 0 < nEval) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    2 * Real.exp (-2 * (nEval : ℝ) * (ssWidth nEval δ) ^ 2) = δ := by
  have hn_ne : (nEval : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hratio_pos : 0 < 2 / δ := by positivity
  rw [ssWidth_sq nEval hδ₀ hδ₁]
  have hexp :
      -2 * (nEval : ℝ) * (1 / (2 * (nEval : ℝ)) * Real.log (2 / δ)) = -Real.log (2 / δ) := by
    field_simp
  rw [hexp, Real.exp_neg, Real.exp_log hratio_pos]
  field_simp

lemma clippedBandLower_nonneg (Fhat : ℝ → ℝ) (ε x : ℝ) :
    0 ≤ clippedBandLower Fhat ε x := by
  rw [clippedBandLower_def]
  exact le_max_left _ _

lemma clippedBandLower_le_one {Fhat : ℝ → ℝ} {ε x : ℝ} (hF : Fhat x ≤ 1) (hε : 0 ≤ ε) :
    clippedBandLower Fhat ε x ≤ 1 := by
  rw [clippedBandLower_def]
  exact max_le zero_le_one (by linarith)

lemma clippedBandUpper_nonneg {Fhat : ℝ → ℝ} {ε x : ℝ} (hF : 0 ≤ Fhat x) (hε : 0 ≤ ε) :
    0 ≤ clippedBandUpper Fhat ε x := by
  rw [clippedBandUpper_def]
  exact le_min zero_le_one (by linarith)

lemma clippedBandUpper_le_one (Fhat : ℝ → ℝ) (ε x : ℝ) :
    clippedBandUpper Fhat ε x ≤ 1 := by
  rw [clippedBandUpper_def]
  exact min_le_left _ _

lemma clippedBandLower_le_clippedBandUpper {Fhat : ℝ → ℝ} {ε x : ℝ}
    (hF₀ : 0 ≤ Fhat x) (hF₁ : Fhat x ≤ 1) (hε : 0 ≤ ε) :
    clippedBandLower Fhat ε x ≤ clippedBandUpper Fhat ε x := by
  rw [clippedBandLower_def, clippedBandUpper_def]
  exact max_le (le_min zero_le_one (by linarith)) (le_min (by linarith) (by linarith))

lemma ssBandLower_eq_clippedBandLower {κ : Type*} [Fintype κ] [Nonempty κ]
    (xEval : κ → ℝ) (δ : ℝ) :
    ssBandLower xEval δ =
      clippedBandLower (empiricalCdfOfFintype xEval) (ssWidth (Fintype.card κ) δ) := by
  ext x
  rw [ssBandLower_def, clippedBandLower_def]

lemma ssBandUpper_eq_clippedBandUpper {κ : Type*} [Fintype κ] [Nonempty κ]
    (xEval : κ → ℝ) (δ : ℝ) :
    ssBandUpper xEval δ =
      clippedBandUpper (empiricalCdfOfFintype xEval) (ssWidth (Fintype.card κ) δ) := by
  ext x
  rw [ssBandUpper_def, clippedBandUpper_def]

lemma ssBandLower_nonneg {κ : Type*} [Fintype κ] [Nonempty κ]
    (xEval : κ → ℝ) (δ x : ℝ) :
    0 ≤ ssBandLower xEval δ x := by
  rw [ssBandLower_def]
  exact le_max_left _ _

lemma ssBandLower_le_one {κ : Type*} [Fintype κ] [Nonempty κ]
    (xEval : κ → ℝ) (δ x : ℝ) :
    ssBandLower xEval δ x ≤ 1 := by
  rw [ssBandLower_def]
  exact max_le zero_le_one
    (sub_le_self _ (ssWidth_nonneg (Fintype.card κ) δ) |>.trans
      (empiricalCdfOfFintype_le_one xEval x))

lemma ssBandUpper_nonneg {κ : Type*} [Fintype κ] [Nonempty κ]
    (xEval : κ → ℝ) (δ x : ℝ) :
    0 ≤ ssBandUpper xEval δ x := by
  rw [ssBandUpper_def]
  exact le_min zero_le_one
    (add_nonneg (empiricalCdfOfFintype_nonneg xEval x)
      (ssWidth_nonneg (Fintype.card κ) δ))

lemma ssBandUpper_le_one {κ : Type*} [Fintype κ] [Nonempty κ]
    (xEval : κ → ℝ) (δ x : ℝ) :
    ssBandUpper xEval δ x ≤ 1 := by
  rw [ssBandUpper_def]
  exact min_le_left _ _

/-- Pointwise ordering of the SS-DME confidence band bounds: `ssBandLower ≤ ssBandUpper`. -/
theorem ssBandLower_le_ssBandUpper {κ : Type*} [Fintype κ] [Nonempty κ]
    (xEval : κ → ℝ) (δ x : ℝ) :
    ssBandLower xEval δ x ≤ ssBandUpper xEval δ x := by
  rw [ssBandLower_eq_clippedBandLower, ssBandUpper_eq_clippedBandUpper]
  exact clippedBandLower_le_clippedBandUpper
    (empiricalCdfOfFintype_nonneg xEval x)
    (empiricalCdfOfFintype_le_one xEval x)
    (ssWidth_nonneg (Fintype.card κ) δ)

/-- Uniform coverage of the SS-DME band `[ssBandLower, ssBandUpper]` over all `t : ℝ` is
equivalent to the Kolmogorov--Smirnov distance being at most `ssWidth`. -/
theorem mem_ssBand_iff_ks_le {κ : Type*} [Fintype κ] [Nonempty κ]
    (xEval : κ → ℝ) (Q : Measure ℝ) (δ : ℝ) :
    (∀ t : ℝ, ssBandLower xEval δ t ≤ cdf Q t ∧
        cdf Q t ≤ ssBandUpper xEval δ t) ↔
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype xEval : Measure ℝ) Q ≤
        ssWidth (Fintype.card κ) δ := by
  rw [kolmogorovSmirnovDist_le_iff]
  refine forall_congr' fun t ↦ ?_
  rw [ssBandLower_def, ssBandUpper_def,
    mem_clippedBand_iff_abs_le (cdf_nonneg Q t) (cdf_le_one Q t), empiricalCdfOfFintype_def]

/-- Miscoverage of the SS-DME band is equivalent to the Kolmogorov--Smirnov distance strictly
exceeding `ssWidth`. -/
theorem not_mem_ssBand_iff_ks_gt {κ : Type*} [Fintype κ] [Nonempty κ]
    (xEval : κ → ℝ) (Q : Measure ℝ) (δ : ℝ) :
    (∃ t : ℝ, ¬ (ssBandLower xEval δ t ≤ cdf Q t ∧
        cdf Q t ≤ ssBandUpper xEval δ t)) ↔
      ssWidth (Fintype.card κ) δ <
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype xEval : Measure ℝ) Q := by
  rw [← not_le, ← mem_ssBand_iff_ks_le, not_forall]

lemma monotone_clippedBandLower {Fhat : ℝ → ℝ} (hF : Monotone Fhat) (ε : ℝ) :
    Monotone (clippedBandLower Fhat ε) := by
  intro x y hxy
  rw [clippedBandLower_def, clippedBandLower_def]
  exact max_le_max le_rfl (sub_le_sub_right (hF hxy) ε)

lemma continuousWithinAt_clippedBandLower_Ici {Fhat : ℝ → ℝ}
    (hF : ∀ t : ℝ, ContinuousWithinAt Fhat (Ici t) t) (ε t : ℝ) :
    ContinuousWithinAt (clippedBandLower Fhat ε) (Ici t) t := by
  have hfun : clippedBandLower Fhat ε = fun x ↦ max 0 (Fhat x - ε) :=
    funext (clippedBandLower_def Fhat ε)
  rw [hfun]
  exact continuousWithinAt_const.max ((hF t).sub continuousWithinAt_const)

lemma monotone_ssBandLower {κ : Type*} [Fintype κ] [Nonempty κ]
    (xEval : κ → ℝ) (δ : ℝ) :
    Monotone (ssBandLower xEval δ) := by
  rw [ssBandLower_eq_clippedBandLower]
  exact monotone_clippedBandLower (monotone_empiricalCdfOfFintype xEval) _

lemma continuousWithinAt_ssBandLower_Ici {κ : Type*} [Fintype κ] [Nonempty κ]
    (xEval : κ → ℝ) (δ t : ℝ) :
    ContinuousWithinAt (ssBandLower xEval δ) (Ici t) t := by
  rw [ssBandLower_eq_clippedBandLower]
  exact continuousWithinAt_clippedBandLower_Ici
    (continuousWithinAt_empiricalCdfOfFintype_Ici xEval) _ t

end SampleSplittingBounds

/-! ### Section 3.1 / Appendix C: Lemma 1 (SS-DME FCR Control) -/

section Lemma1

private lemma measurableSet_miscoverageEvent_ss {ι Ω : Type*} [MeasurableSpace Ω]
    {κ : ι → Type*} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)]
    {P : ι → Measure ℝ} {xEval : ∀ k : ι, κ k → Ω → ℝ}
    (hxEval : ∀ k i, Measurable (xEval k i)) (δ : ℝ) (k : ι) :
    MeasurableSet
      (miscoverageEvent P
        (fun j ω ↦ ssBandLower (fun i ↦ xEval j i ω) δ)
        (fun j ω ↦ ssBandUpper (fun i ↦ xEval j i ω) δ) k) := by
  have hset :
      miscoverageEvent P
        (fun j ω ↦ ssBandLower (fun i ↦ xEval j i ω) δ)
        (fun j ω ↦ ssBandUpper (fun i ↦ xEval j i ω) δ) k =
        {ω | ssWidth (Fintype.card (κ k)) δ <
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ xEval k i ω) : Measure ℝ)
            (P k)} := by
    ext ω
    rw [mem_miscoverageEvent_iff]
    exact not_mem_ssBand_iff_ks_gt (fun i ↦ xEval k i ω) (P k) δ
  rw [hset]
  have hR : Measurable (fun ω ↦ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ xEval k i ω) : Measure ℝ)
      (P k)) :=
    (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype (P k)).comp
      (measurable_pi_iff.mpr (hxEval k))
  exact measurableSet_lt measurable_const hR

private lemma sum_measureReal_eq_finset_eq_one {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Ksel : Ω → Finset ι} (hKsel : Measurable Ksel) :
    ∑ A : Finset ι, μ.real {ω | Ksel ω = A} = 1 := by
  have hfun : (fun _ : Ω ↦ (1 : ℝ)) = fun ω ↦
      ∑ A : Finset ι, {ω' | Ksel ω' = A}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    rw [Finset.sum_eq_single (Ksel ω)]
    · simp
    · intro A _ hA
      have hne : ω ∉ {ω' | Ksel ω' = A} := by simp [Ne.symm hA]
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hint : ∀ A ∈ (Finset.univ : Finset (Finset ι)),
      Integrable (fun ω ↦ {ω' | Ksel ω' = A}.indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
    intro A _
    exact (integrable_const (1 : ℝ)).indicator (hKsel (measurableSet_singleton A))
  calc
    ∑ A : Finset ι, μ.real {ω | Ksel ω = A}
      = ∑ A : Finset ι, ∫ ω, {ω' | Ksel ω' = A}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        have hmeas : MeasurableSet {ω | Ksel ω = A} := hKsel (measurableSet_singleton A)
        exact (integral_indicator_one hmeas).symm
    _ = ∫ ω, (∑ A : Finset ι, {ω' | Ksel ω' = A}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ :=
        (integral_finsetSum Finset.univ hint).symm
    _ = ∫ _ : Ω, (1 : ℝ) ∂μ := by rw [← hfun]
    _ = 1 := by simp

/-- **Lemma 1** (`\label{theorem:validity_split}`, Appendix C `\label{app:proof_lemma_1}`):
For any measurable selection rule `Ksel : Ω → Finset ι` that is independent of each model's
evaluation sample `(xEval k i)_{i ∈ κ k}`, the SS-DME confidence bands with width
`ssWidth (Fintype.card (κ k)) δ` control the false coverage rate at level `δ`:
`fcr μ Ksel (miscoverageEvent P L U) ≤ δ`. -/
theorem ss_dme_fcr_le {ι Ω : Type*} [Finite ι]
    [MeasurableSpace Ω] {κ : ι → Type*} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ι → Measure ℝ}
    [∀ k, IsProbabilityMeasure (P k)] (xEval : ∀ k : ι, κ k → Ω → ℝ)
    (hxEval : ∀ k i, Measurable (xEval k i))
    (hmap : ∀ k i, μ.map (xEval k i) = P k)
    (hindepEval : ∀ k, iIndepFun (xEval k) μ)
    (Ksel : Ω → Finset ι) (hKsel : Measurable Ksel)
    (hIndep : ∀ k, IndepFun Ksel (fun ω i ↦ xEval k i ω) μ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    fcr μ Ksel
      (miscoverageEvent P
        (fun k ω ↦ ssBandLower (fun i ↦ xEval k i ω) δ)
        (fun k ω ↦ ssBandUpper (fun i ↦ xEval k i ω) δ)) ≤ δ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let L : ι → Ω → ℝ → ℝ := fun k ω ↦ ssBandLower (fun i ↦ xEval k i ω) δ
  let U : ι → Ω → ℝ → ℝ := fun k ω ↦ ssBandUpper (fun i ↦ xEval k i ω) δ
  let O : ι → Set Ω := miscoverageEvent P L U
  have hK_meas : ∀ A : Finset ι, MeasurableSet {ω | Ksel ω = A} :=
    fun A ↦ hKsel (measurableSet_singleton A)
  have hO_meas : ∀ k : ι, MeasurableSet (O k) :=
    fun k ↦ measurableSet_miscoverageEvent_ss hxEval δ k
  have hint_A : ∀ A ∈ (Finset.univ : Finset (Finset ι)),
      Integrable (fun ω ↦ {ω' | Ksel ω' = A}.indicator
        (fun ω' ↦ ((max (#A) 1 : ℕ) : ℝ)⁻¹ *
          ∑ k ∈ A, (O k).indicator (fun _ ↦ (1 : ℝ)) ω') ω) μ := by
    intro A _
    refine Integrable.indicator ?_ (hK_meas A)
    exact (integrable_finsetSum A fun k _ ↦
      (integrable_const (1 : ℝ)).indicator (hO_meas k)).const_mul _
  have hterm : ∀ A : Finset ι,
      (∫ ω, {ω' | Ksel ω' = A}.indicator
        (fun ω' ↦ ((max (#A) 1 : ℕ) : ℝ)⁻¹ *
          ∑ k ∈ A, (O k).indicator (fun _ ↦ (1 : ℝ)) ω') ω ∂μ) ≤
        δ * μ.real {ω | Ksel ω = A} := by
    intro A
    have hrewrite :
        (fun ω ↦ {ω' | Ksel ω' = A}.indicator
          (fun ω' ↦ ((max (#A) 1 : ℕ) : ℝ)⁻¹ *
            ∑ k ∈ A, (O k).indicator (fun _ ↦ (1 : ℝ)) ω') ω) =
        fun ω ↦ ((max (#A) 1 : ℕ) : ℝ)⁻¹ *
          ∑ k ∈ A, ({ω' | Ksel ω' = A} ∩ O k).indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω
      by_cases hA : Ksel ω = A
      · have hmem : ω ∈ {ω' | Ksel ω' = A} := hA
        simp only [indicator_of_mem hmem]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : ω ∈ O k <;> simp [hmem, hk]
      · have hnot : ω ∉ {ω' | Ksel ω' = A} := hA
        simp [hnot]
    rw [hrewrite, integral_const_mul, integral_finsetSum A fun k _ ↦
      (integrable_const (1 : ℝ)).indicator ((hK_meas A).inter (hO_meas k))]
    have hind_eq : ∀ k ∈ A,
        (∫ ω, ({ω' | Ksel ω' = A} ∩ O k).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) =
          μ.real ({ω' | Ksel ω' = A} ∩ O k) := fun k _ ↦
      integral_indicator_one ((hK_meas A).inter (hO_meas k))
    rw [Finset.sum_congr rfl hind_eq]
    by_cases hAne : A.Nonempty
    · have hk_bound : ∀ k ∈ A,
          μ.real ({ω' | Ksel ω' = A} ∩ O k) ≤ μ.real {ω | Ksel ω = A} * δ := by
        intro k _
        let S : Set (κ k → ℝ) :=
          {x | ssWidth (Fintype.card (κ k)) δ <
            kolmogorovSmirnovDist
              (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) (P k)}
        have hS_meas : MeasurableSet S := measurableSet_lt measurable_const
          (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype (P k))
        have hinter_eq :
            {ω' | Ksel ω' = A} ∩ O k = Ksel ⁻¹' {A} ∩ (fun ω i ↦ xEval k i ω) ⁻¹' S := by
          ext ω
          constructor
          · rintro ⟨hKA, hOk⟩
            refine ⟨hKA, ?_⟩
            rw [mem_miscoverageEvent_iff] at hOk
            exact (not_mem_ssBand_iff_ks_gt (fun i ↦ xEval k i ω) (P k) δ).mp hOk
          · rintro ⟨hKA, hSω⟩
            refine ⟨hKA, ?_⟩
            rw [mem_miscoverageEvent_iff]
            exact (not_mem_ssBand_iff_ks_gt (fun i ↦ xEval k i ω) (P k) δ).mpr hSω
        have hindep_eq :
            μ.real ({ω' | Ksel ω' = A} ∩ O k) =
              μ.real {ω | Ksel ω = A} * μ.real ((fun ω i ↦ xEval k i ω) ⁻¹' S) := by
          rw [hinter_eq, Measure.real, Measure.real, Measure.real,
            (hIndep k).measure_inter_preimage_eq_mul {A} S
              (measurableSet_singleton A) hS_meas,
            ENNReal.toReal_mul]
          rfl
        rw [hindep_eq]
        refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        have hdkw := ss_dkw_bound (hxEval k) (hmap k) (hindepEval k)
          (ssWidth_nonneg (Fintype.card (κ k)) δ)
        have hwidth := two_mul_exp_neg_two_mul_sq_ssWidth (nEval := Fintype.card (κ k))
          (δ := δ) Fintype.card_pos hδ₀ hδ₁
        exact hdkw.trans_eq hwidth
      have hcard_pos : 1 ≤ #A := Finset.card_pos.mpr hAne
      have hmax : max (#A) 1 = #A := Nat.max_eq_left hcard_pos
      have hA_ne : (#A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc
        ((max (#A) 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ A, μ.real ({ω' | Ksel ω' = A} ∩ O k)
          ≤ ((max (#A) 1 : ℕ) : ℝ)⁻¹ * ∑ _k ∈ A, μ.real {ω | Ksel ω = A} * δ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum hk_bound) (by positivity)
        _ = (#A : ℝ)⁻¹ * ((#A : ℝ) * (μ.real {ω | Ksel ω = A} * δ)) := by
            rw [hmax, Finset.sum_const, nsmul_eq_mul]
        _ = δ * μ.real {ω | Ksel ω = A} := by
            rw [← mul_assoc, inv_mul_cancel₀ hA_ne, one_mul, mul_comm]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]
      simp only [Finset.sum_empty, mul_zero]
      exact mul_nonneg hδ₀.le measureReal_nonneg
  calc
    fcr μ Ksel O = ∫ ω, fcp Ksel O ω ∂μ := fcr_def μ Ksel O
    _ = ∫ ω, ∑ A : Finset ι, {ω' | Ksel ω' = A}.indicator
          (fun ω' ↦ ((max (#A) 1 : ℕ) : ℝ)⁻¹ *
            ∑ k ∈ A, (O k).indicator (fun _ ↦ (1 : ℝ)) ω') ω ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
          exact fcp_eq_sum_finset Ksel O ω
    _ = ∑ A : Finset ι, ∫ ω, {ω' | Ksel ω' = A}.indicator
          (fun ω' ↦ ((max (#A) 1 : ℕ) : ℝ)⁻¹ *
            ∑ k ∈ A, (O k).indicator (fun _ ↦ (1 : ℝ)) ω') ω ∂μ :=
          integral_finsetSum Finset.univ hint_A
    _ ≤ ∑ A : Finset ι, δ * μ.real {ω | Ksel ω = A} := Finset.sum_le_sum fun A _ ↦ hterm A
    _ = δ * ∑ A : Finset ι, μ.real {ω | Ksel ω = A} := (Finset.mul_sum _ _ _).symm
    _ = δ * 1 := by rw [sum_measureReal_eq_finset_eq_one hKsel]
    _ = δ := mul_one δ

/-- **Split-dataset specialization of Lemma 1** (`\label{theorem:validity_split}`): when
pre-selection `Ksel = S ∘ DSel` depends only on a selection statistic/dataset `DSel : Ω → α`
independent of each model's evaluation data `(xEval k i)_{i ∈ κ k}`, the SS-DME confidence bands
satisfy `FCR ≤ δ`. -/
theorem ss_dme_fcr_le_of_split {ι Ω α : Type*} [Finite ι]
    [MeasurableSpace Ω] [MeasurableSpace α] {κ : ι → Type*} [∀ k, Fintype (κ k)]
    [∀ k, Nonempty (κ k)] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ι → Measure ℝ}
    [∀ k, IsProbabilityMeasure (P k)] (xEval : ∀ k : ι, κ k → Ω → ℝ)
    (hxEval : ∀ k i, Measurable (xEval k i))
    (hmap : ∀ k i, μ.map (xEval k i) = P k)
    (hindepEval : ∀ k, iIndepFun (xEval k) μ)
    (DSel : Ω → α) (hDSel : Measurable DSel) (S : α → Finset ι) (hS : Measurable S)
    (hIndep : ∀ k, IndepFun DSel (fun ω i ↦ xEval k i ω) μ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    fcr μ (S ∘ DSel)
      (miscoverageEvent P
        (fun k ω ↦ ssBandLower (fun i ↦ xEval k i ω) δ)
        (fun k ω ↦ ssBandUpper (fun i ↦ xEval k i ω) δ)) ≤ δ :=
  ss_dme_fcr_le xEval hxEval hmap hindepEval (S ∘ DSel) (hS.comp hDSel)
    (fun k ↦ (hIndep k).comp hS measurable_id) hδ₀ hδ₁

/-- **Partitioned selection/evaluation specialization of Lemma 1**
(`\label{theorem:validity_split}`): when each model `k`'s dataset is partitioned into a selection
sample `xSel k : κSel k → Ω → ℝ` and an evaluation sample `xEval k : κEval k → Ω → ℝ` such that
the combined selection dataset `fun ω j i ↦ xSel j i ω` is independent of each model's evaluation
sample `fun ω i ↦ xEval k i ω`, any measurable selection rule `S` satisfies `FCR ≤ δ`. -/
theorem ss_dme_fcr_le_of_sel_eval {ι Ω : Type*} [Finite ι]
    [MeasurableSpace Ω] {κSel κEval : ι → Type*} [∀ k, Fintype (κEval k)]
    [∀ k, Nonempty (κEval k)] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ι → Measure ℝ}
    [∀ k, IsProbabilityMeasure (P k)]
    (xSel : ∀ k : ι, κSel k → Ω → ℝ) (hxSel : ∀ k i, Measurable (xSel k i))
    (xEval : ∀ k : ι, κEval k → Ω → ℝ) (hxEval : ∀ k i, Measurable (xEval k i))
    (hmap : ∀ k i, μ.map (xEval k i) = P k)
    (hindepEval : ∀ k, iIndepFun (xEval k) μ)
    (S : (∀ k : ι, κSel k → ℝ) → Finset ι) (hS : Measurable S)
    (hSelIndep : ∀ k, IndepFun (fun ω j i ↦ xSel j i ω) (fun ω i ↦ xEval k i ω) μ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    fcr μ (fun ω ↦ S (fun j i ↦ xSel j i ω))
      (miscoverageEvent P
        (fun k ω ↦ ssBandLower (fun i ↦ xEval k i ω) δ)
        (fun k ω ↦ ssBandUpper (fun i ↦ xEval k i ω) δ)) ≤ δ :=
  ss_dme_fcr_le_of_split xEval hxEval hmap hindepEval
    (fun ω j i ↦ xSel j i ω)
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr (hxSel j))
    S hS hSelIndep hδ₀ hδ₁

end Lemma1

/-! ### Section 5.1.2: Post-Selection Guaranteed KPI -/

section GuaranteedKpi

/-- Any lower confidence bound dominated by `cdf Q` has its `(1 - γ)`-superlevel set bounded below
whenever `0 < 1 - γ`. -/
lemma bddBelow_setOf_le_of_le_cdf {Q : Measure ℝ} {L : ℝ → ℝ} {γ : ℝ}
    (hcov : ∀ x, L x ≤ cdf Q x) (hγ : 0 < 1 - γ) :
    BddBelow {x : ℝ | 1 - γ ≤ L x} :=
  (Measure.bddBelow_setOf_le_cdf Q hγ).mono fun x hx ↦ hx.trans (hcov x)

/-- Monotonicity of `guaranteedKpi` in the lower CDF bound (Section 5.2): a tighter (pointwise
larger) lower confidence bound `L₂ ≥ L₁` yields a smaller (better) guaranteed KPI `X_k^*`. -/
theorem guaranteedKpi_antitone_lower {L₁ L₂ : ℝ → ℝ} {γ : ℝ}
    (hL : ∀ x, L₁ x ≤ L₂ x)
    (hne : {x : ℝ | 1 - γ ≤ L₁ x}.Nonempty)
    (hbdd : BddBelow {x : ℝ | 1 - γ ≤ L₂ x}) :
    guaranteedKpi L₂ γ ≤ guaranteedKpi L₁ γ := by
  rw [guaranteedKpi_def, guaranteedKpi_def]
  exact csInf_le_csInf hbdd hne fun x hx ↦ hx.trans (hL x)

/-- Whenever `L` uniformly lower-bounds `cdf Q`, the true `(1 - γ)`-quantile of `Q` is at most
`guaranteedKpi L γ`. -/
theorem quantile_le_guaranteedKpi {Q : Measure ℝ} {L : ℝ → ℝ} {γ : ℝ}
    (hcov : ∀ x, L x ≤ cdf Q x) (hγ : 0 < 1 - γ)
    (hne : {x : ℝ | 1 - γ ≤ L x}.Nonempty) :
    Q.quantile (1 - γ) ≤ guaranteedKpi L γ := by
  rw [Measure.quantile_def, guaranteedKpi_def]
  exact csInf_le_csInf (Measure.bddBelow_setOf_le_cdf Q hγ) hne fun x hx ↦ hx.trans (hcov x)

/-- If the lower band `L` covers `cdf Q` uniformly (`∀ x, L x ≤ cdf Q x`), then at the guaranteed
KPI `X_k^* = guaranteedKpi L γ` the true CDF reaches at least `1 - γ`
(Eq. `eq:best_guaranteed_k`). -/
theorem cdf_guaranteedKpi_ge {Q : Measure ℝ} {L : ℝ → ℝ} {γ : ℝ}
    (hcov : ∀ x, L x ≤ cdf Q x) (hne : {x : ℝ | 1 - γ ≤ L x}.Nonempty) :
    1 - γ ≤ cdf Q (guaranteedKpi L γ) := by
  have hkey : ∀ r : Ioi (guaranteedKpi L γ), 1 - γ ≤ cdf Q r := by
    rintro ⟨r, hr⟩
    rw [guaranteedKpi_def] at hr
    obtain ⟨y, hy, hyr⟩ := exists_lt_of_csInf_lt hne hr
    exact hy.trans ((hcov y).trans (monotone_cdf Q hyr.le))
  have hinf := le_ciInf hkey
  rwa [StieltjesFunction.iInf_Ioi_eq] at hinf

/-- Outage probability bound in terms of `1 - cdf Q`: under uniform lower coverage,
`1 - cdf Q (guaranteedKpi L γ) ≤ γ`. -/
theorem one_sub_cdf_guaranteedKpi_le {Q : Measure ℝ} {L : ℝ → ℝ} {γ : ℝ}
    (hcov : ∀ x, L x ≤ cdf Q x) (hne : {x : ℝ | 1 - γ ≤ L x}.Nonempty) :
    1 - cdf Q (guaranteedKpi L γ) ≤ γ := by
  linarith [cdf_guaranteedKpi_ge hcov hne]

/-- Probability-measure outage bound: under uniform lower coverage,
`Q.real (Ioi (guaranteedKpi L γ)) ≤ γ`. -/
theorem measureReal_Ioi_guaranteedKpi_le {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {L : ℝ → ℝ} {γ : ℝ} (hcov : ∀ x, L x ≤ cdf Q x)
    (hne : {x : ℝ | 1 - γ ≤ L x}.Nonempty) :
    Q.real (Ioi (guaranteedKpi L γ)) ≤ γ := by
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
  exact one_sub_cdf_guaranteedKpi_le hcov hne

/-- Attainment at the guaranteed KPI for right-continuous lower bounds: if `L` is right-continuous
at `guaranteedKpi L γ` and `{x | 1 - γ ≤ L x}` is nonempty and bounded below, then
`1 - γ ≤ L (guaranteedKpi L γ)`. -/
theorem le_apply_guaranteedKpi {L : ℝ → ℝ} {γ : ℝ}
    (hcont : ContinuousWithinAt L (Ici (guaranteedKpi L γ)) (guaranteedKpi L γ))
    (hne : {x : ℝ | 1 - γ ≤ L x}.Nonempty)
    (hbdd : BddBelow {x : ℝ | 1 - γ ≤ L x}) :
    1 - γ ≤ L (guaranteedKpi L γ) := by
  by_contra hlt
  rw [not_le] at hlt
  have hnhds : {y : ℝ | L y < 1 - γ} ∈ 𝓝[Ici (guaranteedKpi L γ)] (guaranteedKpi L γ) :=
    hcont.eventually (eventually_lt_nhds hlt)
  rcases Metric.mem_nhdsWithin_iff.mp hnhds with ⟨r, hr, hball⟩
  have hinf_lt : guaranteedKpi L γ < guaranteedKpi L γ + r := by linarith
  rw [guaranteedKpi_def] at hinf_lt
  obtain ⟨y, hy, hyr⟩ := exists_lt_of_csInf_lt hne hinf_lt
  rw [← guaranteedKpi_def] at hyr
  have hle_y : guaranteedKpi L γ ≤ y := by
    rw [guaranteedKpi_def]
    exact csInf_le hbdd hy
  have hy_ball : y ∈ Metric.ball (guaranteedKpi L γ) r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_y)]
    linarith
  have hy_ge : 1 - γ ≤ L y := hy
  have hy_lt : L y < 1 - γ := hball ⟨hy_ball, hle_y⟩
  linarith

/-- Nonemptiness of the `(1 - γ)`-superlevel set of `clippedBandLower (empiricalCdfOfFintype y) ε`
whenever `ε < γ`. -/
lemma nonempty_setOf_le_clippedBandLower {κ : Type*} [Fintype κ] [Nonempty κ]
    (y : κ → ℝ) {ε γ : ℝ} (hεγ : ε < γ) :
    {x : ℝ | 1 - γ ≤ clippedBandLower (empiricalCdfOfFintype y) ε x}.Nonempty := by
  have hlim := tendsto_empiricalCdfOfFintype_atTop y
  obtain ⟨x, hx⟩ := eventually_atTop.mp
    ((tendsto_order.1 hlim).1 (1 - (γ - ε)) (by linarith))
  refine ⟨x, ?_⟩
  change 1 - γ ≤ clippedBandLower (empiricalCdfOfFintype y) ε x
  rw [clippedBandLower_def]
  exact le_max_of_le_right (by linarith [hx x le_rfl])

/-- Nonemptiness of the `(1 - γ)`-superlevel set of `ssBandLower` whenever
`ssWidth (Fintype.card κ) δ < γ`. -/
lemma nonempty_setOf_le_ssBandLower {κ : Type*} [Fintype κ] [Nonempty κ]
    (xEval : κ → ℝ) {δ γ : ℝ} (hεγ : ssWidth (Fintype.card κ) δ < γ) :
    {x : ℝ | 1 - γ ≤ ssBandLower xEval δ x}.Nonempty := by
  rw [ssBandLower_eq_clippedBandLower]
  exact nonempty_setOf_le_clippedBandLower xEval hεγ

/-- Complete guaranteed-KPI validity for the SS-DME lower bound `ssBandLower`: whenever
`kolmogorovSmirnovDist P̂_{xEval} Q ≤ ssWidth |κ| δ`, `ssWidth ... < γ`, and `γ < 1`,
the guaranteed KPI `X^* = guaranteedKpi (ssBandLower xEval δ) γ` satisfies
`1 - γ ≤ L(X^*)`, `Q.quantile (1 - γ) ≤ X^*`, `1 - γ ≤ cdf Q X^*`, and outage probability
`Q.real (Ioi X^*) ≤ γ`. -/
theorem ssBandLower_guaranteedKpi_valid {κ : Type*} [Fintype κ] [Nonempty κ]
    (xEval : κ → ℝ) (Q : Measure ℝ) [IsProbabilityMeasure Q] {δ γ : ℝ}
    (hks : kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype xEval : Measure ℝ) Q ≤
      ssWidth (Fintype.card κ) δ)
    (hεγ : ssWidth (Fintype.card κ) δ < γ) (hγ : γ < 1) :
    let Xstar := guaranteedKpi (ssBandLower xEval δ) γ
    1 - γ ≤ ssBandLower xEval δ Xstar ∧
      Q.quantile (1 - γ) ≤ Xstar ∧
      1 - γ ≤ cdf Q Xstar ∧
      Q.real (Ioi Xstar) ≤ γ := by
  have hcov : ∀ x, ssBandLower xEval δ x ≤ cdf Q x :=
    fun x ↦ ((mem_ssBand_iff_ks_le xEval Q δ).mpr hks x).1
  have hγ' : 0 < 1 - γ := sub_pos.mpr hγ
  have hne := nonempty_setOf_le_ssBandLower xEval hεγ
  have hbdd := bddBelow_setOf_le_of_le_cdf hcov hγ'
  exact ⟨le_apply_guaranteedKpi (continuousWithinAt_ssBandLower_Ici xEval δ _) hne hbdd,
    quantile_le_guaranteedKpi hcov hγ' hne,
    cdf_guaranteedKpi_ge hcov hne,
    measureReal_Ioi_guaranteedKpi_le hcov hne⟩

/-- Post-selection best guaranteed KPI `X^* = min_{k ∈ A} X_k^*` (Section 5.1.2): whenever each
selected model `k ∈ A` has uniform lower coverage `L k ≤ cdf (P k)` and nonempty `(1 - γ)`
superlevel set, there exists an achieving model `k* ∈ A` whose true CDF at `X^*` is at least
`1 - γ` (outage probability `≤ γ`). -/
theorem exists_mem_inf'_guaranteedKpi_valid {ι : Type*}
    {P : ι → Measure ℝ} [∀ k, IsProbabilityMeasure (P k)]
    {L : ι → ℝ → ℝ} {A : Finset ι} (hA : A.Nonempty) {γ : ℝ}
    (hcov : ∀ k ∈ A, ∀ x, L k x ≤ cdf (P k) x)
    (hne : ∀ k ∈ A, {x : ℝ | 1 - γ ≤ L k x}.Nonempty) :
    ∃ k ∈ A,
      let Xstar := A.inf' hA fun j ↦ guaranteedKpi (L j) γ
      1 - γ ≤ cdf (P k) Xstar ∧ (P k).real (Ioi Xstar) ≤ γ := by
  obtain ⟨k, hk, hmin⟩ := Finset.exists_mem_eq_inf' hA fun j ↦ guaranteedKpi (L j) γ
  refine ⟨k, hk, ?_, ?_⟩
  · rw [hmin]
    exact cdf_guaranteedKpi_ge (hcov k hk) (hne k hk)
  · rw [hmin]
    exact measureReal_Ioi_guaranteedKpi_le (hcov k hk) (hne k hk)

end GuaranteedKpi

/-! ### Non-Vacuity Witness for Split-Dataset SS-DME -/

section NonVacuityWitness

/-- Joint non-vacuity witness for `ss_dme_fcr_le_of_split` on the split product space
`(Fin 2 → Bool) × (Fin 2 → Fin 2 → Bool)` with `K = 2`, two distinct non-Dirac Bernoulli KPI laws
(`Ber(1, 0, 1/2)` and `Ber(1, 0, 1/4)`), evaluation sample size `n_k^{eval} = 2`, and a
nontrivial data-dependent selection rule `S` that chooses `{0}`, `{1}`, and `{0, 1}` each with
strictly positive probability. -/
theorem exists_nontrivial_split_dme_witness :
    let boolToReal : Bool → ℝ := fun b ↦ if b then 1 else 0
    let S : (Fin 2 → Bool) → Finset (Fin 2) :=
      fun d ↦ if !d 0 then {0} else if !d 1 then {1} else {0, 1}
    let xEval : ∀ _k : Fin 2, Fin 2 → (Fin 2 → Bool) × (Fin 2 → Fin 2 → Bool) → ℝ :=
      fun k i ω ↦ boolToReal (ω.2 k i)
    ∃ (μ : Measure ((Fin 2 → Bool) × (Fin 2 → Fin 2 → Bool))) (P : Fin 2 → Measure ℝ),
      IsProbabilityMeasure μ ∧
      (∀ k, IsProbabilityMeasure (P k)) ∧
      (P 0).real {1} = 1 / 2 ∧
      (P 0).real {0} = 1 / 2 ∧
      (P 1).real {1} = 1 / 4 ∧
      (P 1).real {0} = 3 / 4 ∧
      P 0 ≠ P 1 ∧
      Measurable S ∧
      0 < μ.real {ω | S ω.1 = {0}} ∧
      0 < μ.real {ω | S ω.1 = {1}} ∧
      0 < μ.real {ω | S ω.1 = {0, 1}} ∧
      (∀ k i, Measurable (xEval k i)) ∧
      (∀ k i, μ.map (xEval k i) = P k) ∧
      (∀ k, iIndepFun (xEval k) μ) ∧
      (∀ k, IndepFun (Prod.fst : (Fin 2 → Bool) × (Fin 2 → Fin 2 → Bool) → Fin 2 → Bool)
        (fun ω i ↦ xEval k i ω) μ) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        fcr μ (S ∘ Prod.fst)
          (miscoverageEvent P
            (fun k ω ↦ ssBandLower (fun i ↦ xEval k i ω) δ)
            (fun k ω ↦ ssBandUpper (fun i ↦ xEval k i ω) δ)) ≤ δ := by
  intro boolToReal S xEval
  let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p₁ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let b₀ : Measure Bool := bernoulliMeasure true false p₀
  let b₁ : Measure Bool := bernoulliMeasure true false p₁
  let marg : Fin 2 → Measure Bool := fun k ↦ if k = 0 then b₀ else b₁
  have hmarg : ∀ k, IsProbabilityMeasure (marg k) := fun k ↦ by
    dsimp [marg]
    split_ifs <;> infer_instance
  let μSel : Measure (Fin 2 → Bool) := Measure.pi marg
  let μEvalk : Fin 2 → Measure (Fin 2 → Bool) := fun k ↦ Measure.pi (fun _ : Fin 2 ↦ marg k)
  let μEval : Measure (Fin 2 → Fin 2 → Bool) := Measure.pi μEvalk
  let μ : Measure ((Fin 2 → Bool) × (Fin 2 → Fin 2 → Bool)) := μSel.prod μEval
  let P : Fin 2 → Measure ℝ :=
    fun k ↦ if k = 0 then bernoulliMeasure (1 : ℝ) 0 p₀ else bernoulliMeasure (1 : ℝ) 0 p₁
  have hPprob : ∀ k, IsProbabilityMeasure (P k) := fun k ↦ by
    dsimp [P]
    split_ifs <;> infer_instance
  have hbool : Measurable boolToReal := fun _ _ ↦ (Set.to_countable _).measurableSet
  have hP0_1 : (P 0).real {1} = 1 / 2 := by
    change (bernoulliMeasure (1 : ℝ) 0 p₀).real {1} = 1 / 2
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem p₀
      (measurableSet_singleton 1) (Set.mem_singleton 1) (by simp)]
  have hP0_0 : (P 0).real {0} = 1 / 2 := by
    change (bernoulliMeasure (1 : ℝ) 0 p₀).real {0} = 1 / 2
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem p₀
      (measurableSet_singleton 0) (by simp) (Set.mem_singleton 0)]
    norm_num [p₀]
  have hP1_1 : (P 1).real {1} = 1 / 4 := by
    change (bernoulliMeasure (1 : ℝ) 0 p₁).real {1} = 1 / 4
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem p₁
      (measurableSet_singleton 1) (Set.mem_singleton 1) (by simp)]
  have hP1_0 : (P 1).real {0} = 3 / 4 := by
    change (bernoulliMeasure (1 : ℝ) 0 p₁).real {0} = 3 / 4
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem p₁
      (measurableSet_singleton 0) (by simp) (Set.mem_singleton 0)]
    norm_num [p₁]
  have hPne : P 0 ≠ P 1 := by
    intro h
    have hval := congrArg (fun m : Measure ℝ ↦ m.real {1}) h
    linarith [hP0_1, hP1_1]
  have hS : Measurable S := fun _ _ ↦ (Set.to_countable _).measurableSet
  have hfst : μ.map Prod.fst = μSel := by
    dsimp [μ]
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hb0_t : 0 < b₀.real {true} := by
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem p₀
      (measurableSet_singleton true) (Set.mem_singleton true) (by simp)]
    norm_num [p₀]
  have hb0_f : 0 < b₀.real {false} := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem p₀
      (measurableSet_singleton false) (by simp) (Set.mem_singleton false)]
    norm_num [p₀]
  have hb1_t : 0 < b₁.real {true} := by
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem p₁
      (measurableSet_singleton true) (Set.mem_singleton true) (by simp)]
    norm_num [p₁]
  have hb1_f : 0 < b₁.real {false} := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem p₁
      (measurableSet_singleton false) (by simp) (Set.mem_singleton false)]
    norm_num [p₁]
  have hsel_pt : ∀ (d : Fin 2 → Bool) (A : Finset (Fin 2)), S d = A →
      0 < marg 0 {d 0} → 0 < marg 1 {d 1} →
      0 < μ.real {ω | S ω.1 = A} := by
    intro d A hd hm0 hm1
    have hpre : {ω : (Fin 2 → Bool) × (Fin 2 → Fin 2 → Bool) | S ω.1 = A} =
        Prod.fst ⁻¹' {d' : Fin 2 → Bool | S d' = A} := rfl
    rw [hpre, ← map_measureReal_apply measurable_fst
      ((Set.to_countable _).measurableSet), hfst]
    have hsub : ({d} : Set (Fin 2 → Bool)) ⊆ {d' | S d' = A} :=
      Set.singleton_subset_iff.mpr hd
    have hpi : {d} = Set.univ.pi (fun j : Fin 2 ↦ ({d j} : Set Bool)) := by
      ext d'
      simp [Set.mem_pi, funext_iff]
    have hpos : 0 < μSel.real {d} := by
      rw [hpi, Measure.real, Measure.pi_pi]
      have hfin : ∏ j : Fin 2, marg j {d j} = marg 0 {d 0} * marg 1 {d 1} := by
        rw [Fin.prod_univ_two]
      rw [hfin, ENNReal.toReal_mul]
      have hne0 : marg 0 {d 0} ≠ ⊤ := measure_ne_top _ _
      have hne1 : marg 1 {d 1} ≠ ⊤ := measure_ne_top _ _
      exact mul_pos (ENNReal.toReal_pos hm0.ne' hne0) (ENNReal.toReal_pos hm1.ne' hne1)
    exact lt_of_lt_of_le hpos (measureReal_mono hsub)
  have hm0_t : 0 < marg 0 {true} := by
    rw [Measure.real] at hb0_t
    exact pos_iff_ne_zero.mpr (by
      intro h0
      change b₀ {true} = 0 at h0
      rw [h0, ENNReal.toReal_zero] at hb0_t
      exact lt_irrefl 0 hb0_t)
  have hm0_f : 0 < marg 0 {false} := by
    rw [Measure.real] at hb0_f
    exact pos_iff_ne_zero.mpr (by
      intro h0
      change b₀ {false} = 0 at h0
      rw [h0, ENNReal.toReal_zero] at hb0_f
      exact lt_irrefl 0 hb0_f)
  have hm1_t : 0 < marg 1 {true} := by
    rw [Measure.real] at hb1_t
    exact pos_iff_ne_zero.mpr (by
      intro h0
      change b₁ {true} = 0 at h0
      rw [h0, ENNReal.toReal_zero] at hb1_t
      exact lt_irrefl 0 hb1_t)
  have hm1_f : 0 < marg 1 {false} := by
    rw [Measure.real] at hb1_f
    exact pos_iff_ne_zero.mpr (by
      intro h0
      change b₁ {false} = 0 at h0
      rw [h0, ENNReal.toReal_zero] at hb1_f
      exact lt_irrefl 0 hb1_f)
  have hS0 : 0 < μ.real {ω | S ω.1 = {0}} :=
    hsel_pt (fun _ ↦ false) {0} (by decide) hm0_f hm1_f
  have hS1 : 0 < μ.real {ω | S ω.1 = {1}} :=
    hsel_pt (fun j ↦ if j = 0 then true else false) {1} (by decide) hm0_t hm1_f
  have hS01 : 0 < μ.real {ω | S ω.1 = {0, 1}} :=
    hsel_pt (fun _ ↦ true) {0, 1} (by decide) hm0_t hm1_t
  have hxEval : ∀ k i, Measurable (xEval k i) := fun k i ↦
    hbool.comp ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_snd))
  have hmap_k : ∀ k, μ.map (fun ω ↦ ω.2 k) = μEvalk k := fun k ↦ by
    have hsnd : μ.map Prod.snd = μEval := by
      dsimp [μ]
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    rw [show (fun ω : (Fin 2 → Bool) × (Fin 2 → Fin 2 → Bool) ↦ ω.2 k) =
        (fun v : Fin 2 → Fin 2 → Bool ↦ v k) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply k) measurable_snd, hsnd,
      (measurePreserving_eval μEvalk k).map_eq]
  have hmap_marg : ∀ k, (marg k).map boolToReal = P k := fun k ↦ by
    fin_cases k
    · change b₀.map boolToReal = bernoulliMeasure (1 : ℝ) 0 p₀
      exact map_bernoulliMeasure' true false hbool p₀
    · change b₁.map boolToReal = bernoulliMeasure (1 : ℝ) 0 p₁
      exact map_bernoulliMeasure' true false hbool p₁
  have hmap_evalk : ∀ k i, (μEvalk k).map (fun u : Fin 2 → Bool ↦ boolToReal (u i)) = P k := by
    intro k i
    rw [show (fun u : Fin 2 → Bool ↦ boolToReal (u i)) =
        boolToReal ∘ (fun u : Fin 2 → Bool ↦ u i) from rfl,
      ← Measure.map_map hbool (measurable_pi_apply i),
      (measurePreserving_eval (fun _ : Fin 2 ↦ marg k) i).map_eq, hmap_marg k]
  have hmap : ∀ k i, μ.map (xEval k i) = P k := fun k i ↦ by
    have hm1 : Measurable (fun u : Fin 2 → Bool ↦ boolToReal (u i)) :=
      hbool.comp (measurable_pi_apply i)
    have hm2 : Measurable (fun ω : (Fin 2 → Bool) × (Fin 2 → Fin 2 → Bool) ↦ ω.2 k) :=
      (measurable_pi_apply k).comp measurable_snd
    calc
      μ.map (xEval k i) = (μ.map (fun ω ↦ ω.2 k)).map (fun u : Fin 2 → Bool ↦ boolToReal (u i)) :=
        (Measure.map_map hm1 hm2).symm
      _ = P k := by rw [hmap_k k, hmap_evalk k i]
  have hindepEval : ∀ k, iIndepFun (xEval k) μ := fun k ↦ by
    have hind0 : iIndepFun (fun i (u : Fin 2 → Bool) ↦ boolToReal (u i)) (μEvalk k) :=
      iIndepFun_pi (μ := fun _ : Fin 2 ↦ marg k) (X := fun _ ↦ boolToReal)
        fun _ ↦ hbool.aemeasurable
    have hpi0 : (μEvalk k).map (fun (u : Fin 2 → Bool) i ↦ boolToReal (u i)) =
        Measure.pi fun i ↦ (μEvalk k).map (fun u : Fin 2 → Bool ↦ boolToReal (u i)) :=
      hind0.map_fun_eq_pi_map fun i ↦ (hbool.comp (measurable_pi_apply i)).aemeasurable
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hxEval k i).aemeasurable).2 ?_
    have hcomp_fun : (fun ω i ↦ xEval k i ω) =
        (fun (u : Fin 2 → Bool) i ↦ boolToReal (u i)) ∘ (fun ω ↦ ω.2 k) := rfl
    have hmeas_vec : Measurable (fun (u : Fin 2 → Bool) i ↦ boolToReal (u i)) :=
      measurable_pi_iff.mpr fun i ↦ hbool.comp (measurable_pi_apply i)
    rw [hcomp_fun, ← Measure.map_map hmeas_vec ((measurable_pi_apply k).comp measurable_snd),
      hmap_k k, hpi0]
    congr 1
    ext i : 1
    rw [hmap_evalk k i, hmap k i]
  have hindepSel : ∀ k, IndepFun Prod.fst (fun ω i ↦ xEval k i ω) μ := fun k ↦ by
    have hmY : Measurable (fun (v : Fin 2 → Fin 2 → Bool) i ↦ boolToReal (v k i)) :=
      measurable_pi_iff.mpr fun i ↦
        hbool.comp ((measurable_pi_apply i).comp (measurable_pi_apply k))
    exact indepFun_prod (μ := μSel) (ν := μEval) measurable_id hmY
  refine ⟨μ, P, inferInstance, hPprob, hP0_1, hP0_0, hP1_1, hP1_0, hPne, hS,
    hS0, hS1, hS01, hxEval, hmap, hindepEval, hindepSel, ?_⟩
  intro δ hδ₀ hδ₁
  exact ss_dme_fcr_le_of_split xEval hxEval hmap hindepEval
    Prod.fst measurable_fst S hS hindepSel hδ₀ hδ₁

end NonVacuityWitness

end Papers.arxiv_2603_23055
