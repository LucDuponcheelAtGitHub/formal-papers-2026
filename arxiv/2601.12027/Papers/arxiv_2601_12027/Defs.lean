module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Tobias J. Oechtering,
   Mikael Skoglund, "Generalizing the Fano inequality further", arXiv:2601.12027 (v1),
   https://arxiv.org/abs/2601.12027. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.FDivergence.Bernoulli
public import PaperLib.InformationTheory.FDivergence.KernelExt
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.Probability.Decision.RiskMeasure
public import Papers.arxiv_2601_12027.CsiszarBernoulli

/-!
# Interactive Statistical Decision-Making Setup and Functionals

This module defines the interactive statistical decision-making (ISDM) quantities used to state
and prove the generalized interactive Fano inequalities and Bayesian Conditional Value-at-Risk
(`CVaR`) lower bounds: prior-predictive laws `μ ⊗ₘ κ`, benchmark product laws `μ.prod Q`,
sub-threshold probabilities `quantileSuccessProb`, bounded loss-transform expectations and
`unitInterval` probabilities (`transformExpectation`, `benchmarkTransformExpectation`,
`transformProb`, `benchmarkTransformProb`), normalized bounded hinge transforms
`hingeTransform`, excess-loss expectations `hingeExcessExpectation`, normalized hinge benchmark
probabilities `hingeBenchmarkProb` and `hingeBenchmarkProbFun`, the variational objectives
`cvarSublevelObj` and `cvarKlMixtureObj`, and a concrete `Bool × Bool` non-vacuity witness.

## Main declarations

* `Papers.arxiv_2601_12027.integral_mem_Icc_of_mem_Icc`,
  `Papers.arxiv_2601_12027.quantileSuccessProb`: benchmark sub-threshold event probability
  `ℙ_{μ.prod Q}(L < Δ)` in `unitInterval`.
* `Papers.arxiv_2601_12027.transformExpectation`,
  `Papers.arxiv_2601_12027.benchmarkTransformExpectation`,
  `Papers.arxiv_2601_12027.transformExpectation_mem_Icc`,
  `Papers.arxiv_2601_12027.benchmarkTransformExpectation_mem_Icc`,
  `Papers.arxiv_2601_12027.benchmarkTransformExpectation_mem_Icc_of_mem`,
  `Papers.arxiv_2601_12027.affineRescale_mem_Icc`,
  `Papers.arxiv_2601_12027.transformProb`,
  `Papers.arxiv_2601_12027.benchmarkTransformProb`: prior-predictive and benchmark transformed
  loss expectations and their `unitInterval` values for `[0, 1]`-valued transforms.
* `Papers.arxiv_2601_12027.hingeTransform`,
  `Papers.arxiv_2601_12027.hingeExcessExpectation`,
  `Papers.arxiv_2601_12027.hingeExcessExpectation_div_mem_Icc`,
  `Papers.arxiv_2601_12027.hingeBenchmarkProb`,
  `Papers.arxiv_2601_12027.hingeBenchmarkProbFun`: bounded hinge transform `(l - t)_+ / Lmax`,
  excess-loss expectation `𝔼[(L - t)_+]`, and normalized benchmark probabilities.
* `Papers.arxiv_2601_12027.cvarSublevelObj`,
  `Papers.arxiv_2601_12027.cvarKlMixtureObj`: variational `CVaR` lower-bound objectives for
  general Csiszár $f$-divergences and for Kullback–Leibler divergence with the mixture benchmark.
* `Papers.arxiv_2601_12027.exists_interactiveFano_witness_bool`: concrete `Bool × Bool`
  non-vacuity witness with nontrivial interior probabilities and strictly positive finite
  divergence.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2601.12027v1`, Sections 3–6, Lemma 1, Lemma 2, Theorem 1, Theorem 2,
  and Corollaries 1–4).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2601_12027/Errata.lean`.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2601_12027

/-- Expectation of a measurable `[0, 1]`-valued function under a probability measure lies in
`[0, 1]`. -/
theorem integral_mem_Icc_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → ℝ}
    (hgm : AEStronglyMeasurable g P) (hg : ∀ ω, g ω ∈ Set.Icc (0 : ℝ) 1) :
    (∫ ω, g ω ∂P) ∈ Set.Icc (0 : ℝ) 1 := by
  have hgi : Integrable g P :=
    Integrable.of_bound hgm 1 (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (hg ω).1]
      exact (hg ω).2)
  refine ⟨integral_nonneg fun ω ↦ (hg ω).1, ?_⟩
  exact (integral_mono hgi (integrable_const (1 : ℝ)) fun ω ↦ (hg ω).2).trans_eq
    ((integral_const (1 : ℝ)).trans (by simp))

section PaperDefinitions

variable {ℳ 𝒳 : Type*} [MeasurableSpace ℳ] [MeasurableSpace 𝒳]

/-- Benchmark sub-threshold event probability `ℙ_{μ.prod Q}(L p < Δ)` in `unitInterval`. -/
noncomputable def quantileSuccessProb (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (L : ℳ × 𝒳 → ℝ) (Δ : ℝ) : unitInterval :=
  ⟨(μ.prod Q).real {p | L p < Δ}, ⟨measureReal_nonneg,
    (measureReal_mono (Set.subset_univ _) (measure_ne_top (μ.prod Q) Set.univ)).trans_eq
      probReal_univ⟩⟩

/-- Definitional unfolding of `quantileSuccessProb`. -/
theorem quantileSuccessProb_def (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (L : ℳ × 𝒳 → ℝ) (Δ : ℝ) :
    quantileSuccessProb μ Q L Δ = ⟨(μ.prod Q).real {p | L p < Δ}, ⟨measureReal_nonneg,
      (measureReal_mono (Set.subset_univ _) (measure_ne_top (μ.prod Q) Set.univ)).trans_eq
        probReal_univ⟩⟩ := by
  rfl

/-- Real value of `quantileSuccessProb μ Q L Δ`. -/
@[simp, grind =]
theorem coe_quantileSuccessProb (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (L : ℳ × 𝒳 → ℝ) (Δ : ℝ) :
    (quantileSuccessProb μ Q L Δ : ℝ) = (μ.prod Q).real {p | L p < Δ} := by
  rfl

/-- Prior-predictive transformed loss expectation `𝔼_{μ ⊗ₘ κ}[φ (L p)]`. -/
noncomputable def transformExpectation (μ : Measure ℳ) (κ : Kernel ℳ 𝒳)
    (L : ℳ × 𝒳 → ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∫ p, φ (L p) ∂(μ ⊗ₘ κ)

/-- Definitional unfolding of `transformExpectation`. -/
theorem transformExpectation_def (μ : Measure ℳ) (κ : Kernel ℳ 𝒳)
    (L : ℳ × 𝒳 → ℝ) (φ : ℝ → ℝ) :
    transformExpectation μ κ L φ = ∫ p, φ (L p) ∂(μ ⊗ₘ κ) := by
  rfl

/-- Benchmark product transformed loss expectation `𝔼_{μ.prod Q}[φ (L p)]`. -/
noncomputable def benchmarkTransformExpectation (μ : Measure ℳ) (Q : Measure 𝒳)
    (L : ℳ × 𝒳 → ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∫ p, φ (L p) ∂(μ.prod Q)

/-- Definitional unfolding of `benchmarkTransformExpectation`. -/
theorem benchmarkTransformExpectation_def (μ : Measure ℳ) (Q : Measure 𝒳)
    (L : ℳ × 𝒳 → ℝ) (φ : ℝ → ℝ) :
    benchmarkTransformExpectation μ Q L φ = ∫ p, φ (L p) ∂(μ.prod Q) := by
  rfl

/-- Benchmark product expectation coincides with `transformExpectation` under `Kernel.const ℳ Q`. -/
theorem benchmarkTransformExpectation_eq_transformExpectation_const (μ : Measure ℳ)
    [IsProbabilityMeasure μ] (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (φ : ℝ → ℝ) :
    benchmarkTransformExpectation μ Q L φ = transformExpectation μ (Kernel.const ℳ Q) L φ := by
  rw [benchmarkTransformExpectation_def, transformExpectation_def, Measure.compProd_const]

/-- For measurable `L` and a measurable `[0, 1]`-valued transform `φ`,
`transformExpectation μ κ L φ` lies in `[0, 1]`. -/
theorem transformExpectation_mem_Icc (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ] (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ : ∀ r, φ r ∈ Set.Icc (0 : ℝ) 1) :
    transformExpectation μ κ L φ ∈ Set.Icc (0 : ℝ) 1 :=
  integral_mem_Icc_of_mem_Icc (μ ⊗ₘ κ) (hφm.comp hL).aestronglyMeasurable fun p ↦ hφ (L p)

/-- Prior-predictive transformed loss expectation `𝔼_{μ ⊗ₘ κ}[φ (L p)]` as an element of
`unitInterval` when `L` and `φ` are measurable and `φ` takes values in `[0, 1]`. -/
noncomputable def transformProb (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ] (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφ : ∀ r, φ r ∈ Set.Icc (0 : ℝ) 1) : unitInterval :=
  ⟨transformExpectation μ κ L φ, transformExpectation_mem_Icc μ κ L hL hφm hφ⟩

/-- Definitional unfolding of `transformProb`. -/
theorem transformProb_def (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ] (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφ : ∀ r, φ r ∈ Set.Icc (0 : ℝ) 1) :
    transformProb μ κ L hL φ hφm hφ =
      ⟨transformExpectation μ κ L φ, transformExpectation_mem_Icc μ κ L hL hφm hφ⟩ := by
  rfl

/-- Real value of `transformProb μ κ L hL φ hφm hφ`. -/
@[simp, grind =]
theorem coe_transformProb (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ] (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφ : ∀ r, φ r ∈ Set.Icc (0 : ℝ) 1) :
    (transformProb μ κ L hL φ hφm hφ : ℝ) = transformExpectation μ κ L φ := by
  rfl

/-- For measurable `L` and a measurable `[0, 1]`-valued transform `φ`,
`benchmarkTransformExpectation μ Q L φ` lies in `[0, 1]`. -/
theorem benchmarkTransformExpectation_mem_Icc (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ : ∀ r, φ r ∈ Set.Icc (0 : ℝ) 1) :
    benchmarkTransformExpectation μ Q L φ ∈ Set.Icc (0 : ℝ) 1 :=
  integral_mem_Icc_of_mem_Icc (μ.prod Q) (hφm.comp hL).aestronglyMeasurable fun p ↦ hφ (L p)

/-- Benchmark product transformed loss expectation `𝔼_{μ.prod Q}[φ (L p)]` as an element of
`unitInterval` when `L` and `φ` are measurable and `φ` takes values in `[0, 1]`. -/
noncomputable def benchmarkTransformProb (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφ : ∀ r, φ r ∈ Set.Icc (0 : ℝ) 1) : unitInterval :=
  ⟨benchmarkTransformExpectation μ Q L φ,
    benchmarkTransformExpectation_mem_Icc μ Q L hL hφm hφ⟩

/-- Definitional unfolding of `benchmarkTransformProb`. -/
theorem benchmarkTransformProb_def (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφ : ∀ r, φ r ∈ Set.Icc (0 : ℝ) 1) :
    benchmarkTransformProb μ Q L hL φ hφm hφ =
      ⟨benchmarkTransformExpectation μ Q L φ,
        benchmarkTransformExpectation_mem_Icc μ Q L hL hφm hφ⟩ := by
  rfl

/-- Real value of `benchmarkTransformProb μ Q L hL φ hφm hφ`. -/
@[simp, grind =]
theorem coe_benchmarkTransformProb (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφ : ∀ r, φ r ∈ Set.Icc (0 : ℝ) 1) :
    (benchmarkTransformProb μ Q L hL φ hφm hφ : ℝ) = benchmarkTransformExpectation μ Q L φ := by
  rfl

/-- Whenever `L` and `φ` are measurable and `φ (L p)` lies in `[0, 1]` for every `p`,
`benchmarkTransformExpectation μ Q L φ` lies in `[0, 1]`. -/
theorem benchmarkTransformExpectation_mem_Icc_of_mem (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφL : ∀ p, φ (L p) ∈ Set.Icc (0 : ℝ) 1) :
    benchmarkTransformExpectation μ Q L φ ∈ Set.Icc (0 : ℝ) 1 :=
  integral_mem_Icc_of_mem_Icc (μ.prod Q) (hφm.comp hL).aestronglyMeasurable hφL

/-- Affine rescaling `(φ r - a) / (b - a)` maps `[a, b]` into `[0, 1]` when `a < b`. -/
theorem affineRescale_mem_Icc {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hφ : ∀ r, φ r ∈ Set.Icc a b) (r : ℝ) :
    (φ r - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr (hφ r).1) (sub_pos.mpr hab).le,
    (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right (hφ r).2 a)⟩

/-- Normalized bounded hinge transform `l ↦ max (l - t) 0 / Lmax`. -/
noncomputable def hingeTransform (Lmax t l : ℝ) : ℝ :=
  max (l - t) 0 / Lmax

/-- Definitional unfolding of `hingeTransform`. -/
theorem hingeTransform_def (Lmax t l : ℝ) :
    hingeTransform Lmax t l = max (l - t) 0 / Lmax := by
  rfl

/-- Pointwise evaluation of `hingeTransform`. -/
@[simp, grind =]
theorem hingeTransform_apply (Lmax t l : ℝ) :
    hingeTransform Lmax t l = max (l - t) 0 / Lmax := by
  rfl

/-- Measurability of `hingeTransform Lmax t`. -/
@[fun_prop]
theorem measurable_hingeTransform (Lmax t : ℝ) : Measurable (hingeTransform Lmax t) := by
  unfold hingeTransform
  fun_prop

/-- For `0 < Lmax`, `0 ≤ t`, and `l ∈ [0, Lmax]`, `hingeTransform Lmax t l` lies in `[0, 1]`. -/
theorem hingeTransform_mem_Icc {Lmax t l : ℝ} (hLmax : 0 < Lmax) (ht : 0 ≤ t)
    (hl : l ∈ Set.Icc (0 : ℝ) Lmax) :
    hingeTransform Lmax t l ∈ Set.Icc (0 : ℝ) 1 := by
  rw [hingeTransform_apply]
  exact ⟨div_nonneg (le_max_right _ _) hLmax.le,
    (div_le_one hLmax).mpr (max_le (by linarith [hl.2]) hLmax.le)⟩

/-- Excess-loss expectation `𝔼_P[max (L p - t) 0]`. -/
noncomputable def hingeExcessExpectation (P : Measure (ℳ × 𝒳)) (L : ℳ × 𝒳 → ℝ) (t : ℝ) : ℝ :=
  ∫ p, max (L p - t) 0 ∂P

/-- Definitional unfolding of `hingeExcessExpectation`. -/
theorem hingeExcessExpectation_def (P : Measure (ℳ × 𝒳)) (L : ℳ × 𝒳 → ℝ) (t : ℝ) :
    hingeExcessExpectation P L t = ∫ p, max (L p - t) 0 ∂P := by
  rfl

/-- Pointwise evaluation of `hingeExcessExpectation`. -/
@[simp, grind =]
theorem hingeExcessExpectation_apply (P : Measure (ℳ × 𝒳)) (L : ℳ × 𝒳 → ℝ) (t : ℝ) :
    hingeExcessExpectation P L t = ∫ p, max (L p - t) 0 ∂P := by
  rfl

/-- Relation between `transformExpectation` of `hingeTransform` and `hingeExcessExpectation`. -/
theorem transformExpectation_hingeTransform (μ : Measure ℳ) (κ : Kernel ℳ 𝒳)
    (L : ℳ × 𝒳 → ℝ) (Lmax t : ℝ) :
    transformExpectation μ κ L (hingeTransform Lmax t) =
      hingeExcessExpectation (μ ⊗ₘ κ) L t / Lmax := by
  rw [transformExpectation_def, hingeExcessExpectation_apply]
  simp_rw [hingeTransform_apply]
  exact integral_div Lmax (fun p ↦ max (L p - t) 0)

/-- Relation between `benchmarkTransformExpectation` of `hingeTransform` and
`hingeExcessExpectation`. -/
theorem benchmarkTransformExpectation_hingeTransform (μ : Measure ℳ) (Q : Measure 𝒳)
    (L : ℳ × 𝒳 → ℝ) (Lmax t : ℝ) :
    benchmarkTransformExpectation μ Q L (hingeTransform Lmax t) =
      hingeExcessExpectation (μ.prod Q) L t / Lmax := by
  rw [benchmarkTransformExpectation_def, hingeExcessExpectation_apply]
  simp_rw [hingeTransform_apply]
  exact integral_div Lmax (fun p ↦ max (L p - t) 0)

/-- For measurable `L` with `0 < Lmax`, `0 ≤ L ≤ Lmax`, and `0 ≤ t`, the normalized benchmark
excess-loss expectation `hingeExcessExpectation (μ.prod Q) L t / Lmax` lies in `[0, 1]`. -/
theorem hingeExcessExpectation_div_mem_Icc (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {t : ℝ} (ht : 0 ≤ t) :
    hingeExcessExpectation (μ.prod Q) L t / Lmax ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← benchmarkTransformExpectation_hingeTransform]
  exact integral_mem_Icc_of_mem_Icc (μ.prod Q)
    ((measurable_hingeTransform Lmax t).comp hL).aestronglyMeasurable fun p ↦
      hingeTransform_mem_Icc hLmax ht (hL_mem p)

/-- Normalized benchmark excess-loss expectation `𝔼_{μ.prod Q}[max (L p - t) 0] / Lmax` in
`unitInterval` when `L` is measurable, `0 < Lmax`, `0 ≤ L ≤ Lmax`, and `0 ≤ t`. -/
noncomputable def hingeBenchmarkProb (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {t : ℝ} (ht : 0 ≤ t) : unitInterval :=
  ⟨hingeExcessExpectation (μ.prod Q) L t / Lmax,
    hingeExcessExpectation_div_mem_Icc μ Q L hL hLmax hL_mem ht⟩

/-- Definitional unfolding of `hingeBenchmarkProb`. -/
theorem hingeBenchmarkProb_def (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {t : ℝ} (ht : 0 ≤ t) :
    hingeBenchmarkProb μ Q L hL hLmax hL_mem ht =
      ⟨hingeExcessExpectation (μ.prod Q) L t / Lmax,
        hingeExcessExpectation_div_mem_Icc μ Q L hL hLmax hL_mem ht⟩ := by
  rfl

/-- Real value of `hingeBenchmarkProb`. -/
@[simp, grind =]
theorem coe_hingeBenchmarkProb (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {t : ℝ} (ht : 0 ≤ t) :
    (hingeBenchmarkProb μ Q L hL hLmax hL_mem ht : ℝ) =
      hingeExcessExpectation (μ.prod Q) L t / Lmax := by
  rfl

/-- Normalized benchmark excess-loss expectation as a total function `ℝ → unitInterval`, equal
to `hingeBenchmarkProb μ Q L hL hLmax hL_mem ht` for `0 ≤ t` and `1` for `t < 0`. -/
noncomputable def hingeBenchmarkProbFun (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    (t : ℝ) : unitInterval :=
  if ht : 0 ≤ t then hingeBenchmarkProb μ Q L hL hLmax hL_mem ht else 1

/-- Definitional unfolding of `hingeBenchmarkProbFun`. -/
theorem hingeBenchmarkProbFun_def (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    (t : ℝ) :
    hingeBenchmarkProbFun μ Q L hL hLmax hL_mem t =
      if ht : 0 ≤ t then hingeBenchmarkProb μ Q L hL hLmax hL_mem ht else 1 := by
  rfl

/-- Evaluation of `hingeBenchmarkProbFun` for nonnegative thresholds `0 ≤ t`. -/
@[simp]
theorem hingeBenchmarkProbFun_of_nonneg (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {t : ℝ} (ht : 0 ≤ t) :
    hingeBenchmarkProbFun μ Q L hL hLmax hL_mem t =
      hingeBenchmarkProb μ Q L hL hLmax hL_mem ht := by
  simp only [hingeBenchmarkProbFun_def, ht, ↓reduceDIte]

/-- Real value of `hingeBenchmarkProbFun` for nonnegative thresholds `0 ≤ t`. -/
theorem coe_hingeBenchmarkProbFun_of_nonneg (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {t : ℝ} (ht : 0 ≤ t) :
    (hingeBenchmarkProbFun μ Q L hL hLmax hL_mem t : ℝ) =
      hingeExcessExpectation (μ.prod Q) L t / Lmax := by
  rw [hingeBenchmarkProbFun_of_nonneg μ Q L hL hLmax hL_mem ht, coe_hingeBenchmarkProb]

/-- Variational `CVaR` lower-bound objective `t + (Lmax / (1 - α)) * a_f^-(B; b t)`. -/
noncomputable def cvarSublevelObj (f : ℝ → ℝ) (B : ℝ≥0∞) (Lmax α : ℝ)
    (b : ℝ → unitInterval) (t : ℝ) : ℝ :=
  t + (Lmax / (1 - α)) * csiszarBinaryFDivSublevelInf f B (b t)

/-- Definitional unfolding of `cvarSublevelObj`. -/
theorem cvarSublevelObj_def (f : ℝ → ℝ) (B : ℝ≥0∞) (Lmax α : ℝ)
    (b : ℝ → unitInterval) (t : ℝ) :
    cvarSublevelObj f B Lmax α b t =
      t + (Lmax / (1 - α)) * csiszarBinaryFDivSublevelInf f B (b t) := by
  rfl

/-- Pointwise evaluation of `cvarSublevelObj`. -/
@[simp, grind =]
theorem cvarSublevelObj_apply (f : ℝ → ℝ) (B : ℝ≥0∞) (Lmax α : ℝ)
    (b : ℝ → unitInterval) (t : ℝ) :
    cvarSublevelObj f B Lmax α b t =
      t + (Lmax / (1 - α)) * csiszarBinaryFDivSublevelInf f B (b t) := by
  rfl

/-- Variational `CVaR` lower-bound objective for KL divergence with the mixture benchmark:
`t + (Lmax / (1 - α)) * max 0 (b t - √(Ival / 2))`. -/
noncomputable def cvarKlMixtureObj (Lmax α Ival : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  t + (Lmax / (1 - α)) * max 0 (b t - √(Ival / 2))

/-- Definitional unfolding of `cvarKlMixtureObj`. -/
theorem cvarKlMixtureObj_def (Lmax α Ival : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    cvarKlMixtureObj Lmax α Ival b t =
      t + (Lmax / (1 - α)) * max 0 (b t - √(Ival / 2)) := by
  rfl

/-- Pointwise evaluation of `cvarKlMixtureObj`. -/
@[simp, grind =]
theorem cvarKlMixtureObj_apply (Lmax α Ival : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    cvarKlMixtureObj Lmax α Ival b t =
      t + (Lmax / (1 - α)) * max 0 (b t - √(Ival / 2)) := by
  rfl

end PaperDefinitions

section NonVacuityWitness

/-- **Intended-domain non-vacuity witness on `Bool × Bool`**: there exist a prior
`μ : Measure Bool`, a nontrivial Markov kernel `κ : Kernel Bool Bool` (`κ false ≠ κ true`), a
reference `Q : Measure Bool`, and a bounded measurable loss `L : Bool × Bool → ℝ` taking values in
`[0, 1]` such that `quantileSuccessProb μ Q L 1 = 1 / 2 ∈ (0, 1)`,
`(hingeBenchmarkProb μ Q L one_pos hL_mem le_rfl : ℝ) = 1 / 2 < 1`, and the Pearson `χ²`
divergence `csiszarFDiv (fun u ↦ (u - 1) ^ 2) (μ ⊗ₘ κ) (μ.prod Q)` lies strictly in `(0, ⊤)`. -/
theorem exists_interactiveFano_witness_bool :
    ∃ (μ Q : Measure Bool) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure Q)
      (κ : Kernel Bool Bool) (_ : IsMarkovKernel κ) (L : Bool × Bool → ℝ)
      (hL_meas : Measurable L) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) 1),
      κ false ≠ κ true ∧
      (quantileSuccessProb μ Q L 1 : ℝ) = 1 / 2 ∧
      0 < (quantileSuccessProb μ Q L 1 : ℝ) ∧ (quantileSuccessProb μ Q L 1 : ℝ) < 1 ∧
      (hingeBenchmarkProb μ Q L hL_meas one_pos hL_mem le_rfl : ℝ) = 1 / 2 ∧
      0 < csiszarFDiv (fun u : ℝ ↦ (u - 1) ^ 2) (μ ⊗ₘ κ) (μ.prod Q) ∧
      csiszarFDiv (fun u : ℝ ↦ (u - 1) ^ 2) (μ ⊗ₘ κ) (μ.prod Q) < ⊤ := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p₀ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let Q : Measure Bool := bernoulliMeasure true false q
  let κ : Kernel Bool Bool := Kernel.boolKernel (bernoulliMeasure true false p₀) Q
  have hQ_prob : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  have hκ_markov : IsMarkovKernel κ := by dsimp [κ]; infer_instance
  let L : Bool × Bool → ℝ := fun p ↦ if p.1 = p.2 then 0 else 1
  have hne : κ false ≠ κ true := by
    intro heq
    rw [Kernel.boolKernel_false, Kernel.boolKernel_true] at heq
    have h1 := congrArg (fun ν : Measure Bool ↦ ν.real {true}) heq
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem p₀
        (measurableSet_singleton true) rfl (by simp),
      bernoulliMeasure_real_apply_of_mem_of_notMem q
        (measurableSet_singleton true) rfl (by simp)] at h1
    norm_num [p₀, q] at h1
  have hL_meas : Measurable L := Measurable.of_discrete
  have hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) 1 := fun p ↦ by
    dsimp [L]; split_ifs <;> norm_num
  have hQ_true : Q {true} = 1 / 2 := by
    rw [← ofReal_measureReal,
      bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)]
    norm_num [q, ENNReal.ofReal_div_of_pos]
  have hQ_false : Q {false} = 1 / 2 := by
    rw [← ofReal_measureReal,
      bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl]
    norm_num [q, ENNReal.ofReal_div_of_pos]
  have hset : {p : Bool × Bool | L p < 1} = {(false, false), (true, true)} := by
    ext ⟨a, b⟩
    cases a <;> cases b <;> simp [L]
  have hprob : (quantileSuccessProb Q Q L 1 : ℝ) = 1 / 2 := by
    rw [coe_quantileSuccessProb, Measure.real_def, hset]
    have hdisj : Disjoint ({(false, false)} : Set (Bool × Bool)) {(true, true)} := by simp
    have hunion : ({(false, false), (true, true)} : Set (Bool × Bool)) =
        {(false, false)} ∪ {(true, true)} := rfl
    rw [hunion, measure_union hdisj (measurableSet_singleton _),
      ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
      Measure.prod_prod, Measure.prod_prod, hQ_false, hQ_true]
    norm_num [← ENNReal.mul_inv]
    rw [ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  have hhinge : (hingeBenchmarkProb Q Q L hL_meas one_pos hL_mem le_rfl : ℝ) = 1 / 2 := by
    rw [coe_hingeBenchmarkProb, div_one, hingeExcessExpectation_def,
      integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Measure.real_def, smul_eq_mul, ← Set.singleton_prod_singleton,
      Measure.prod_prod, hQ_false, hQ_true, L]
    norm_num
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ (u - 1) ^ 2) := by
    refine ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
      (Set.mem_univ (x - 1)) (Set.mem_univ (y - 1)) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    rwa [show a * (x - 1) + b * (y - 1) = a * x + b * y - 1 by linarith] at h
  have hdiv_val : csiszarFDiv (fun u : ℝ ↦ (u - 1) ^ 2) (Q ⊗ₘ κ) (Q.prod Q) = 1 / 8 := by
    rw [csiszarFDiv_sub_one_sq, ← fDiv_sub_one_sq,
      fDiv_compProd_prod_const hcvx (by simp) Q κ Q, lintegral_fintype, Fintype.sum_bool,
      Kernel.boolKernel_false, Kernel.boolKernel_true,
      fDiv_sub_one_sq_bernoulli_quarter_half.2.2.1, fDiv_self (by simp) Q,
      hQ_false, hQ_true, zero_mul, zero_add]
    norm_num [← ENNReal.mul_inv]
  refine ⟨Q, Q, hQ_prob, hQ_prob, κ, hκ_markov, L, hL_meas, hL_mem, hne, hprob,
    by rw [hprob]; norm_num, by rw [hprob]; norm_num, hhinge, ?_, ?_⟩
  · rw [hdiv_val]; exact ENNReal.div_pos one_ne_zero (by norm_num)
  · rw [hdiv_val]; exact ENNReal.div_lt_top ENNReal.one_ne_top (by norm_num)

end NonVacuityWitness

end Papers.arxiv_2601_12027
