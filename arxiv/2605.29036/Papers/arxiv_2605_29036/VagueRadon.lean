module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Pitcho, "On the existence of
   Markovian measures on continuous paths", arXiv:2605.29036v2 (v4),
   https://arxiv.org/abs/2605.29036. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Metrizable.Urysohn

import PaperLib.MeasureTheory.Measure.VagueCompactness
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Vague Uniformity, Metrizability, and Compactness for Radon Measures

Uniform, topological, and Borel measurable foundations for Radon measures (`VagueRadon`) and Radon
probability measures (`VagueProb`) on locally compact second-countable Hausdorff Borel spaces.

## Main declarations

- **Radon & probability measures**: `VagueRadon`, `VagueProb`, `VagueRadon.mem_uniformity_iff`,
  `VagueRadon.tendsto_iff`, `VagueRadon.continuous_integral`, `VagueProb.tendsto_iff`,
  `VagueProb.continuous_integral`.
- **Countable test embeddings, separability, and metrizability**:
  `isUniformEmbedding_countableTest_of_bddOnCompacts`,
  `isCountablyGenerated_uniformity_of_bddOnCompacts`, `metrizableSpace_of_bddOnCompacts`,
  `secondCountableTopology_of_bddOnCompacts`, `isCountablyGenerated_uniformity_vagueRadon_massEq`,
  `metrizableSpace_vagueRadon_massEq`, `secondCountableTopology_vagueRadon_massEq`,
  `metrizableSpace_vagueProb`, `metrizableSpace_vagueRadon_exhaustion_eq`.
- **Measurability & Markov kernels**: `VagueProb.measurable_toMeasure`, `VagueProb.toKernel`,
  `VagueProb.measurable_of_isMarkovKernel`.
- **Vague compactness**: `isCompact_vagueRadon_massLe`, `isCompact_vagueRadon_massEq`,
  `instCompactSpaceVagueProb`, `isCompact_vagueProb_concentrated`.

## Source correspondence

Source: `markov_measure_v4.tex` (`arXiv:2605.29036v2`).

- Section `\label{sec_measure_theory_top_space}`: `VagueRadon`, `VagueProb`,
  `\label{lem_vague_unif_metrizable_compact_exhaus}`.
- Section `\label{subsec_radon_proba}`: `VagueProb` metrizability, separability, and Borel
  kernel correspondence.
- Section `\label{subsec_vague_compact}`: `\label{prop_comp_measure}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_29036

open MeasureTheory ProbabilityTheory Filter Function Set TopologicalSpace Topology
  CompactlySupportedContinuousMap
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported Uniformity

/-! ### 1. Vague Radon Measures and Vague Probability Measures -/

section VagueRadonDefs

/-- A Radon measure on a topological measurable space `X`: a Borel measure that is finite on compact
sets and inner/outer regular. -/
@[ext]
structure VagueRadon (X : Type*) [TopologicalSpace X] [MeasurableSpace X] where
  /-- The underlying measure on `X`. -/
  toMeasure : Measure X
  /-- Finiteness on compact subsets of `X`. -/
  isFiniteMeasureOnCompacts : IsFiniteMeasureOnCompacts toMeasure
  /-- Inner and outer regularity of the underlying measure. -/
  regular : toMeasure.Regular

namespace VagueRadon

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Every `VagueRadon` measure is finite on compact sets. -/
instance instIsFiniteMeasureOnCompacts (ν : VagueRadon X) :
    IsFiniteMeasureOnCompacts ν.toMeasure := ν.isFiniteMeasureOnCompacts
/-- Every `VagueRadon` measure is regular. -/
instance instRegular (ν : VagueRadon X) : ν.toMeasure.Regular := ν.regular

/-- Construct a `VagueRadon` measure from a regular measure. -/
def ofRegular (μ : Measure X) [μ.Regular] : VagueRadon X := ⟨μ, inferInstance, inferInstance⟩
theorem ofRegular_def (μ : Measure X) [μ.Regular] :
    ofRegular μ = ⟨μ, inferInstance, inferInstance⟩ := rfl
@[simp] theorem toMeasure_ofRegular (μ : Measure X) [μ.Regular] :
    (ofRegular μ).toMeasure = μ := rfl

/-- Construct a `VagueRadon` measure from a measure finite on compacts on a locally compact
second-countable Hausdorff Borel space. -/
def ofMeasure [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] : VagueRadon X :=
  ⟨μ, inferInstance, Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ⟩
theorem ofMeasure_def [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    ofMeasure μ = ⟨μ, inferInstance,
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ⟩ := rfl
@[simp] theorem toMeasure_ofMeasure [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    (ofMeasure μ).toMeasure = μ := rfl

/-- Two Radon measures on a locally compact Hausdorff Borel space are equal if their integrals agree
on all compactly supported continuous real functions. -/
theorem ext_of_integral_eq [T2Space X] [LocallyCompactSpace X] [BorelSpace X]
    {ν₁ ν₂ : VagueRadon X}
    (h : ∀ Φ : C_c(X, ℝ), ∫ x, Φ x ∂ν₁.toMeasure = ∫ x, Φ x ∂ν₂.toMeasure) : ν₁ = ν₂ :=
  VagueRadon.ext (Measure.ext_of_integral_eq_on_compactlySupported h)

/-- The vague uniformity on `VagueRadon X`, defined as the initial uniformity with respect to
integration against compactly supported continuous functions `Φ : C_c(X, ℝ)`. -/
instance instUniformSpace : UniformSpace (VagueRadon X) :=
  ⨅ Φ : C_c(X, ℝ), UniformSpace.comap (fun ν : VagueRadon X ↦ ∫ x, Φ x ∂ν.toMeasure) inferInstance
/-- The Borel measurable structure on `VagueRadon X` generated by the vague topology. -/
instance instMeasurableSpace : MeasurableSpace (VagueRadon X) := borel (VagueRadon X)
/-- `VagueRadon X` is a Borel measurable space with respect to the vague topology. -/
instance instBorelSpace : BorelSpace (VagueRadon X) := ⟨rfl⟩

/-- Explicit characterization of the vague uniformity filter as an infimum of comaps. -/
theorem uniformity_eq :
    𝓤 (VagueRadon X) =
      ⨅ Φ : C_c(X, ℝ), Filter.comap (Prod.map (fun ν : VagueRadon X ↦ ∫ x, Φ x ∂ν.toMeasure)
        (fun ν : VagueRadon X ↦ ∫ x, Φ x ∂ν.toMeasure)) (𝓤 ℝ) := by
  change 𝓤[⨅ Φ : C_c(X, ℝ),
    UniformSpace.comap (fun ν : VagueRadon X ↦ ∫ x, Φ x ∂ν.toMeasure) inferInstance] = _
  simp only [iInf_uniformity, uniformity_comap]

private theorem hasBasis_vague_uniformity :
    (𝓤 (VagueRadon X)).HasBasis (fun p : Finset C_c(X, ℝ) × ℝ ↦ 0 < p.2)
      (fun p ↦ {q : VagueRadon X × VagueRadon X |
        ∀ Φ ∈ p.1, |(∫ x, Φ x ∂q.1.toMeasure) - (∫ x, Φ x ∂q.2.toMeasure)| < p.2}) := by
  have hb_each (Φ : C_c(X, ℝ)) :
      (Filter.comap (Prod.map (fun ν : VagueRadon X ↦ ∫ x, Φ x ∂ν.toMeasure)
        (fun ν : VagueRadon X ↦ ∫ x, Φ x ∂ν.toMeasure)) (𝓤 ℝ)).HasBasis (fun ε : ℝ ↦ 0 < ε)
        (fun ε ↦ {q : VagueRadon X × VagueRadon X |
          |(∫ x, Φ x ∂q.1.toMeasure) - (∫ x, Φ x ∂q.2.toMeasure)| < ε}) :=
    (Metric.uniformity_basis_dist.comap _).to_hasBasis
      (fun ε hε ↦ ⟨ε, hε, fun _ hq ↦ by simpa [Real.dist_eq] using hq⟩)
      (fun ε hε ↦ ⟨ε, hε, fun _ hq ↦ by simpa [Real.dist_eq] using hq⟩)
  rw [uniformity_eq]
  refine (Filter.HasBasis.iInf' hb_each).to_hasBasis ?_ ?_
  · rintro ⟨J, ε⟩ ⟨hJ, hε⟩
    by_cases hne : hJ.toFinset.Nonempty
    · refine ⟨(hJ.toFinset, hJ.toFinset.inf' hne ε),
        (Finset.lt_inf'_iff hne).mpr fun Φ hΦ ↦ hε Φ (hJ.mem_toFinset.mp hΦ), fun q hq ↦
        mem_iInter₂.mpr fun Φ hΦ ↦ lt_of_lt_of_le (hq Φ (hJ.mem_toFinset.mpr hΦ))
          (Finset.inf'_le ε (hJ.mem_toFinset.mpr hΦ))⟩
    · exact ⟨(∅, 1), one_pos, fun _ _ ↦ mem_iInter₂.mpr fun Φ hΦ ↦
        absurd ⟨Φ, hJ.mem_toFinset.mpr hΦ⟩ hne⟩
  · rintro ⟨J, α⟩ hα
    exact ⟨(↑J, fun _ ↦ α), ⟨J.finite_toSet, fun _ _ ↦ hα⟩, fun _ hq Φ hΦ ↦
      mem_iInter₂.mp hq Φ hΦ⟩

/-- Fundamental entourages of the vague uniformity on `VagueRadon X` are indexed by finite test
sets `J : Finset C_c(X, ℝ)` and positive tolerances `α > 0`. -/
theorem mem_uniformity_iff {s : Set (VagueRadon X × VagueRadon X)} :
    s ∈ 𝓤 (VagueRadon X) ↔
      ∃ (J : Finset C_c(X, ℝ)) (α : ℝ), 0 < α ∧
        {p : VagueRadon X × VagueRadon X |
          ∀ Φ ∈ J, |(∫ x, Φ x ∂p.1.toMeasure) - (∫ x, Φ x ∂p.2.toMeasure)| < α} ⊆ s := by
  simpa using hasBasis_vague_uniformity.mem_iff

/-- Convergence in the vague topology on `VagueRadon X` is pointwise convergence of integrals
against every compactly supported continuous function `Φ : C_c(X, ℝ)`. -/
theorem tendsto_iff {ι : Type*} {u : ι → VagueRadon X} {l : Filter ι} {ν : VagueRadon X} :
    Tendsto u l (𝓝 ν) ↔
      ∀ Φ : C_c(X, ℝ),
        Tendsto (fun i ↦ ∫ x, Φ x ∂(u i).toMeasure) l (𝓝 (∫ x, Φ x ∂ν.toMeasure)) := by
  have htop : (inferInstance : TopologicalSpace (VagueRadon X)) =
      ⨅ Φ : C_c(X, ℝ),
        TopologicalSpace.induced (fun ν : VagueRadon X ↦ ∫ x, Φ x ∂ν.toMeasure) inferInstance := by
    change (⨅ Φ : C_c(X, ℝ),
      UniformSpace.comap (fun ν : VagueRadon X ↦ ∫ x, Φ x ∂ν.toMeasure)
        inferInstance).toTopologicalSpace = _
    simp only [UniformSpace.toTopologicalSpace_iInf, UniformSpace.toTopologicalSpace_comap]
  have hnhds : 𝓝 ν = @nhds (VagueRadon X) (⨅ Φ : C_c(X, ℝ),
      TopologicalSpace.induced (fun ν : VagueRadon X ↦ ∫ x, Φ x ∂ν.toMeasure) inferInstance) ν :=
    congrFun (congrArg (@nhds (VagueRadon X)) htop) ν
  rw [hnhds, nhds_iInf, tendsto_iInf]; simp only [nhds_induced, tendsto_comap_iff]; rfl

/-- Integration against a fixed `Φ : C_c(X, ℝ)` is continuous on `VagueRadon X`. -/
@[fun_prop] theorem continuous_integral (Φ : C_c(X, ℝ)) :
    Continuous (fun ν : VagueRadon X ↦ ∫ x, Φ x ∂ν.toMeasure) :=
  continuous_iff_continuousAt.mpr fun _ ↦ tendsto_iff.mp tendsto_id Φ

/-- The vague topology on `VagueRadon X` is Hausdorff when `X` is a locally compact Hausdorff
Borel space. -/
instance instT2Space [T2Space X] [LocallyCompactSpace X] [BorelSpace X] :
    T2Space (VagueRadon X) := by
  refine ⟨fun {ν₁ ν₂} hne ↦ ?_⟩
  have hex : ∃ Φ : C_c(X, ℝ), ∫ x, Φ x ∂ν₁.toMeasure ≠ ∫ x, Φ x ∂ν₂.toMeasure := by
    by_contra h; push Not at h; exact hne (ext_of_integral_eq h)
  obtain ⟨Φ, hΦ⟩ := hex; obtain ⟨U, V, hU, hV, h1, h2, hUV⟩ := t2_separation hΦ
  exact ⟨_, _, hU.preimage (continuous_integral Φ), hV.preimage (continuous_integral Φ),
    h1, h2, hUV.preimage _⟩

end VagueRadon

/-- The uniform subspace of Radon probability measures on `X`. -/
abbrev VagueProb (X : Type*) [TopologicalSpace X] [MeasurableSpace X] :=
  {ν : VagueRadon X // IsProbabilityMeasure ν.toMeasure}

namespace VagueProb

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The underlying probability measure of an element of `VagueProb X`. -/
def toMeasure (ν : VagueProb X) : Measure X := ν.1.toMeasure
theorem toMeasure_def (ν : VagueProb X) : ν.toMeasure = ν.1.toMeasure := rfl
@[simp] theorem toMeasure_coe (ν : VagueProb X) : ν.1.toMeasure = ν.toMeasure := rfl
@[simp] theorem toMeasure_mk (ν : VagueRadon X) (h : IsProbabilityMeasure ν.toMeasure) :
    toMeasure ⟨ν, h⟩ = ν.toMeasure := rfl

/-- Forgetful inclusion from `VagueProb X` into `VagueRadon X`. -/
def toVagueRadon (ν : VagueProb X) : VagueRadon X := ν.1
theorem toVagueRadon_def (ν : VagueProb X) : ν.toVagueRadon = ν.1 := rfl
@[simp] theorem toMeasure_toVagueRadon (ν : VagueProb X) :
    ν.toVagueRadon.toMeasure = ν.toMeasure := rfl

/-- Every `VagueProb` element is a probability measure. -/
instance instIsProbabilityMeasure (ν : VagueProb X) : IsProbabilityMeasure ν.toMeasure := ν.2
/-- Every `VagueProb` element is finite on compact sets. -/
instance instIsFiniteMeasureOnCompacts (ν : VagueProb X) :
    IsFiniteMeasureOnCompacts ν.toMeasure := ν.1.isFiniteMeasureOnCompacts
/-- Every `VagueProb` element is regular. -/
instance instRegular (ν : VagueProb X) : ν.toMeasure.Regular := ν.1.regular

@[ext] theorem ext {ν₁ ν₂ : VagueProb X} (h : ν₁.toMeasure = ν₂.toMeasure) : ν₁ = ν₂ :=
  Subtype.ext (VagueRadon.ext h)

/-- Two Radon probability measures on a locally compact Hausdorff Borel space are equal if their
integrals agree on all `Φ : C_c(X, ℝ)`. -/
theorem ext_of_integral_eq [T2Space X] [LocallyCompactSpace X] [BorelSpace X]
    {ν₁ ν₂ : VagueProb X}
    (h : ∀ Φ : C_c(X, ℝ), ∫ x, Φ x ∂ν₁.toMeasure = ∫ x, Φ x ∂ν₂.toMeasure) : ν₁ = ν₂ :=
  Subtype.ext (VagueRadon.ext_of_integral_eq h)

/-- Vague convergence in `VagueProb X` is pointwise convergence of integrals against all
`Φ : C_c(X, ℝ)`. -/
theorem tendsto_iff {ι : Type*} {u : ι → VagueProb X} {l : Filter ι} {ν : VagueProb X} :
    Tendsto u l (𝓝 ν) ↔
      ∀ Φ : C_c(X, ℝ),
        Tendsto (fun i ↦ ∫ x, Φ x ∂(u i).toMeasure) l (𝓝 (∫ x, Φ x ∂ν.toMeasure)) := by
  rw [tendsto_subtype_rng]; exact VagueRadon.tendsto_iff

/-- Integration against a fixed `Φ : C_c(X, ℝ)` is continuous on `VagueProb X`. -/
@[fun_prop] theorem continuous_integral (Φ : C_c(X, ℝ)) :
    Continuous (fun ν : VagueProb X ↦ ∫ x, Φ x ∂ν.toMeasure) :=
  (VagueRadon.continuous_integral Φ).comp continuous_subtype_val

/-- Construct an element of `VagueProb X` from a regular probability measure. -/
def ofRegular (μ : Measure X) [μ.Regular] [IsProbabilityMeasure μ] : VagueProb X :=
  ⟨⟨μ, inferInstance, inferInstance⟩, inferInstance⟩
theorem ofRegular_def (μ : Measure X) [μ.Regular] [IsProbabilityMeasure μ] :
    ofRegular μ = ⟨⟨μ, inferInstance, inferInstance⟩, inferInstance⟩ := rfl
@[simp] theorem toMeasure_ofRegular (μ : Measure X) [μ.Regular] [IsProbabilityMeasure μ] :
    (ofRegular μ).toMeasure = μ := rfl

/-- Construct an element of `VagueProb X` from a probability measure on a locally compact
second-countable Hausdorff Borel space. -/
def ofMeasure [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] : VagueProb X :=
  ⟨⟨μ, inferInstance, Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ⟩,
    inferInstance⟩
theorem ofMeasure_def [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    ofMeasure μ = ⟨⟨μ, inferInstance,
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ⟩, inferInstance⟩ := rfl
@[simp] theorem toMeasure_ofMeasure [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] : (ofMeasure μ).toMeasure = μ := rfl

/-- The subtype measurable structure on `VagueProb X` coincides with its Borel σ-algebra. -/
theorem measurableSpace_eq_borel :
    (inferInstance : MeasurableSpace (VagueProb X)) = borel (VagueProb X) :=
  BorelSpace.measurable_eq

end VagueProb

end VagueRadonDefs

/-! ### 2. Cutoff Estimates, Separability, and Metrizability -/

section CutoffHelpers

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- Lower bound for the integral of a nonnegative cutoff equal to `1` on a compact set `K`. -/
theorem measureReal_le_integral_of_cutoff {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {K : Set X} (hK : IsCompact K) {χ : C_c(X, ℝ)} (h1 : EqOn χ 1 K) (h0 : ∀ x, 0 ≤ χ x) :
    (μ K).toReal ≤ ∫ x, χ x ∂μ := by
  have h_ind : ∀ x, K.indicator (1 : X → ℝ) x ≤ χ x := fun x ↦ by
    by_cases hx : x ∈ K
    · simp only [indicator_of_mem hx, Pi.one_apply]; exact (h1 hx).ge
    · simp only [indicator_of_notMem hx]; exact h0 x
  have h_intK : Integrable (K.indicator (1 : X → ℝ)) μ :=
    (integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator
      hK.isClosed.measurableSet
  calc (μ K).toReal
      = ∫ x, K.indicator (1 : X → ℝ) x ∂μ := by
        rw [integral_indicator_one hK.isClosed.measurableSet, measureReal_def]
    _ ≤ ∫ x, χ x ∂μ := integral_mono h_intK χ.integrable h_ind

omit [T2Space X] in
/-- Upper bound for the integral of a cutoff supported in a finite-measure measurable set `U` and
bounded above by `1`. -/
theorem integral_le_measureReal_of_cutoff {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {U : Set X} (hUm : MeasurableSet U) (hUfin : μ U ≠ ⊤) {χ : C_c(X, ℝ)}
    (hsupp : tsupport (χ : X → ℝ) ⊆ U) (h1 : ∀ x, χ x ≤ 1) :
    ∫ x, χ x ∂μ ≤ (μ U).toReal := by
  have h_ind : ∀ x, χ x ≤ U.indicator (1 : X → ℝ) x := fun x ↦ by
    by_cases hx : x ∈ tsupport (χ : X → ℝ)
    · simp [hsupp hx, h1 x]
    · simp [image_eq_zero_of_notMem_tsupport hx, indicator_nonneg]
  have h_intU : Integrable (U.indicator (1 : X → ℝ)) μ :=
    (integrableOn_const (hs := hUfin)).integrable_indicator hUm
  calc ∫ x, χ x ∂μ
      ≤ ∫ x, U.indicator (1 : X → ℝ) x ∂μ := integral_mono χ.integrable h_intU h_ind
    _ = (μ U).toReal := by rw [integral_indicator_one hUm, measureReal_def]

/-- Uniform-norm difference bound for integrals of two test functions supported in a compact `K`. -/
theorem abs_integral_sub_le_of_tsupport_subset {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K) {f g : C_c(X, ℝ)}
    (hf : tsupport (f : X → ℝ) ⊆ K) (hg : tsupport (g : X → ℝ) ⊆ K)
    {δ : ℝ} (hfg : ∀ x, |f x - g x| ≤ δ) :
    |(∫ x, f x ∂μ) - (∫ x, g x ∂μ)| ≤ δ * (μ K).toReal := by
  have h_ind_int : Integrable (K.indicator (fun _ : X ↦ δ)) μ :=
    (integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator
      hK.isClosed.measurableSet
  have h_bound : ∀ x : X, ‖f x - g x‖ ≤ K.indicator (fun _ ↦ δ) x := fun x ↦ by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, Real.norm_eq_abs]; exact hfg x
    · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hf h)
      have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hg h)
      simp [hx, hfx, hgx]
  rw [← integral_sub f.integrable g.integrable, ← Real.norm_eq_abs]
  calc ‖∫ x, (f x - g x) ∂μ‖
      ≤ ∫ x, ‖f x - g x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, K.indicator (fun _ ↦ δ) x ∂μ :=
        integral_mono (f.integrable.sub g.integrable).norm h_ind_int h_bound
    _ = δ * (μ K).toReal := by
        rw [integral_indicator hK.isClosed.measurableSet]; simp [mul_comm, measureReal_def]

end CutoffHelpers

section VagueMetrizability

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

private lemma abs_sub_three_le (a b c d : ℝ) : |a - d| ≤ |a - b| + |b - c| + |d - c| := by
  have h1 := abs_sub_le a b d; have h2 := abs_sub_le b c d; rw [abs_sub_comm c d] at h2; linarith

omit [SecondCountableTopology X] in
/-- Any subset `S ⊆ VagueRadon X` uniformly bounded on compact sets uniformly embeds into `ℕ → ℝ`
via integration against a countable inductive-limit dense test family `D : ℕ → C_c(X, ℝ)`. -/
theorem isUniformEmbedding_countableTest_of_bddOnCompacts
    {D : ℕ → C_c(X, ℝ)}
    (hD : ∀ f : C_c(X, ℝ), ∃ K : Set X, IsCompact K ∧ tsupport (f : X → ℝ) ⊆ K ∧
      ∀ ε > 0, ∃ k : ℕ, tsupport (D k : X → ℝ) ⊆ K ∧ ∀ x : X, |f x - D k x| ≤ ε)
    {S : Set (VagueRadon X)}
    (hbdd : ∀ K : Set X, IsCompact K → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ν ∈ S, ν.toMeasure K ≤ C) :
    IsUniformEmbedding (fun (ν : S) (k : ℕ) ↦ ∫ x, D k x ∂ν.1.toMeasure) := by
  let ψ : S → (ℕ → ℝ) := fun ν k ↦ ∫ x, D k x ∂ν.1.toMeasure
  have huc : UniformContinuous ψ := uniformContinuous_pi.mpr fun k ↦
    (uniformContinuous_iff_le_comap.mpr <| iInf_le (fun Φ : C_c(X, ℝ) ↦
      UniformSpace.comap (fun ν : VagueRadon X ↦ ∫ x, Φ x ∂ν.toMeasure) inferInstance)
      (D k)).comp uniformContinuous_subtype_val
  have hinj : Function.Injective ψ := by
    intro ν₁ ν₂ h_eq; refine Subtype.ext (VagueRadon.ext_of_integral_eq fun Φ ↦ ?_)
    refine eq_of_dist_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg)
    rw [zero_add, Real.dist_eq]; obtain ⟨K, hK, hΦK, happrox⟩ := hD Φ
    let denom : ℝ := (ν₁.1.toMeasure K).toReal + (ν₂.1.toMeasure K).toReal + 1
    have hdenom_pos : 0 < denom := by positivity
    let δ : ℝ := ε / denom; have hδ_pos : 0 < δ := div_pos hε hdenom_pos
    obtain ⟨k, hkK, hk_bound⟩ := happrox δ hδ_pos
    have h1 := abs_integral_sub_le_of_tsupport_subset hK hΦK hkK hk_bound (μ := ν₁.1.toMeasure)
    have h2 := abs_integral_sub_le_of_tsupport_subset hK hΦK hkK hk_bound (μ := ν₂.1.toMeasure)
    have hk_eq : ∫ x, D k x ∂ν₁.1.toMeasure = ∫ x, D k x ∂ν₂.1.toMeasure := congr_fun h_eq k
    have htri := abs_sub_le (∫ x, Φ x ∂ν₁.1.toMeasure) (∫ x, D k x ∂ν₁.1.toMeasure)
      (∫ x, Φ x ∂ν₂.1.toMeasure)
    rw [abs_sub_comm (∫ x, D k x ∂ν₁.1.toMeasure) (∫ x, Φ x ∂ν₂.1.toMeasure)] at htri
    rw [← hk_eq] at h2
    calc |(∫ x, Φ x ∂ν₁.1.toMeasure) - (∫ x, Φ x ∂ν₂.1.toMeasure)|
        ≤ δ * ((ν₁.1.toMeasure K).toReal + (ν₂.1.toMeasure K).toReal) := by
          rw [mul_add]; linarith
      _ ≤ δ * denom := mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      _ = ε := div_mul_cancel₀ ε hdenom_pos.ne'
  refine ⟨isUniformInducing_iff'.mpr ⟨huc, ?_⟩, hinj⟩; rw [uniformity_subtype]
  intro u hu; obtain ⟨t, ht, htu⟩ := Filter.mem_comap.mp hu
  obtain ⟨J, α, hα, hJ⟩ := VagueRadon.mem_uniformity_iff.mp ht
  have h_each (Φ : C_c(X, ℝ)) : ∃ E ∈ 𝓤 (ℕ → ℝ), ∀ ν₁ ν₂ : S, (ψ ν₁, ψ ν₂) ∈ E →
      |(∫ x, Φ x ∂ν₁.1.toMeasure) - (∫ x, Φ x ∂ν₂.1.toMeasure)| < α := by
    obtain ⟨K, hK, hΦK, happrox⟩ := hD Φ; obtain ⟨C, hC_top, hC_bdd⟩ := hbdd K hK
    let δ : ℝ := α / (4 * (C.toReal + 1)); have hδ_pos : 0 < δ := div_pos hα (by positivity)
    obtain ⟨k, hkK, hk_bound⟩ := happrox δ hδ_pos
    have hE : {pq : (ℕ → ℝ) × (ℕ → ℝ) | |pq.1 k - pq.2 k| < α / 2} ∈ 𝓤 (ℕ → ℝ) := by
      rw [Pi.uniformity]
      exact Filter.mem_iInf_of_mem k (Filter.mem_comap.mpr ⟨{ab : ℝ × ℝ | dist ab.1 ab.2 < α / 2},
        Metric.dist_mem_uniformity (half_pos hα), fun _ hab ↦ by simpa [Real.dist_eq] using hab⟩)
    refine ⟨_, hE, fun ν₁ ν₂ h12 ↦ ?_⟩
    have hδC : δ * C.toReal ≤ α / 4 := by
      have hposC : C.toReal + 1 ≠ 0 := by positivity
      calc δ * C.toReal ≤ (α / (4 * (C.toReal + 1))) * (C.toReal + 1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ_pos.le
        _ = α / 4 := by field_simp [hposC]
    have hb (ν : S) : |(∫ x, Φ x ∂ν.1.toMeasure) - (∫ x, D k x ∂ν.1.toMeasure)| ≤ α / 4 :=
      (abs_integral_sub_le_of_tsupport_subset hK hΦK hkK hk_bound).trans <|
        (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hC_top (hC_bdd ν.1 ν.2))
          hδ_pos.le).trans hδC
    have h12' : |(∫ x, D k x ∂ν₁.1.toMeasure) - (∫ x, D k x ∂ν₂.1.toMeasure)| < α / 2 := h12
    have htri := abs_sub_three_le (∫ x, Φ x ∂ν₁.1.toMeasure) (∫ x, D k x ∂ν₁.1.toMeasure)
      (∫ x, D k x ∂ν₂.1.toMeasure) (∫ x, Φ x ∂ν₂.1.toMeasure)
    linarith [hb ν₁, hb ν₂]
  choose E hE_mem hE_bound using h_each
  refine Filter.mem_comap.mpr
    ⟨⋂ Φ ∈ J, E Φ, (Filter.biInter_mem J.finite_toSet).mpr fun Φ _ ↦ hE_mem Φ, ?_⟩
  rintro ⟨ν₁, ν₂⟩ hmem; simp only [mem_preimage, Prod.map_apply, mem_iInter] at hmem
  exact htu (hJ fun Φ hΦ ↦ hE_bound Φ ν₁ ν₂ (hmem Φ hΦ))

private lemma exists_uniform_embedding_of_bddOnCompacts {S : Set (VagueRadon X)}
    (hbdd : ∀ K : Set X, IsCompact K → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ν ∈ S, ν.toMeasure K ≤ C) :
    ∃ ψ : S → (ℕ → ℝ), IsUniformEmbedding ψ :=
  let ⟨_, hD⟩ := exists_countable_dense_compactlySupported (α := X)
  ⟨_, isUniformEmbedding_countableTest_of_bddOnCompacts hD hbdd⟩

/-- Any subset `S ⊆ VagueRadon X` uniformly bounded on compacts has a countably generated vague
uniformity. -/
theorem isCountablyGenerated_uniformity_of_bddOnCompacts {S : Set (VagueRadon X)}
    (hbdd : ∀ K : Set X, IsCompact K → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ν ∈ S, ν.toMeasure K ≤ C) :
    (𝓤 S).IsCountablyGenerated := by
  obtain ⟨ψ, hψ⟩ := exists_uniform_embedding_of_bddOnCompacts hbdd
  rw [← hψ.comap_uniformity]; infer_instance

/-- Any subset `S ⊆ VagueRadon X` uniformly bounded on compacts is metrizable in the vague
topology. -/
theorem metrizableSpace_of_bddOnCompacts {S : Set (VagueRadon X)}
    (hbdd : ∀ K : Set X, IsCompact K → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ν ∈ S, ν.toMeasure K ≤ C) :
    MetrizableSpace S :=
  have := isCountablyGenerated_uniformity_of_bddOnCompacts hbdd; UniformSpace.metrizableSpace

/-- Any subset `S ⊆ VagueRadon X` uniformly bounded on compacts is second-countable (hence
separable) in the vague topology. -/
theorem secondCountableTopology_of_bddOnCompacts {S : Set (VagueRadon X)}
    (hbdd : ∀ K : Set X, IsCompact K → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ν ∈ S, ν.toMeasure K ≤ C) :
    SecondCountableTopology S :=
  (exists_uniform_embedding_of_bddOnCompacts hbdd).choose_spec.isEmbedding.secondCountableTopology

/-- Countably generated vague uniformity on `{ν : VagueRadon X // ν(X) ≤ M}` for finite `M`. -/
theorem isCountablyGenerated_uniformity_vagueRadon_massLe {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    (𝓤 {ν : VagueRadon X // ν.toMeasure Set.univ ≤ M}).IsCountablyGenerated :=
  isCountablyGenerated_uniformity_of_bddOnCompacts (S := {ν | ν.toMeasure Set.univ ≤ M})
    fun K _ ↦ ⟨M, hM, fun ν hν ↦ (measure_mono (μ := ν.toMeasure) (subset_univ K)).trans hν⟩
/-- Vague metrizability of `{ν : VagueRadon X // ν(X) ≤ M}` for finite `M`. -/
theorem metrizableSpace_vagueRadon_massLe {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    MetrizableSpace {ν : VagueRadon X // ν.toMeasure Set.univ ≤ M} :=
  metrizableSpace_of_bddOnCompacts (S := {ν | ν.toMeasure Set.univ ≤ M})
    fun K _ ↦ ⟨M, hM, fun ν hν ↦ (measure_mono (μ := ν.toMeasure) (subset_univ K)).trans hν⟩
/-- Countably generated vague uniformity on `{ν : VagueRadon X // ν(X) = M}` for finite `M`. -/
theorem isCountablyGenerated_uniformity_vagueRadon_massEq {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    (𝓤 {ν : VagueRadon X // ν.toMeasure Set.univ = M}).IsCountablyGenerated :=
  isCountablyGenerated_uniformity_of_bddOnCompacts (S := {ν | ν.toMeasure Set.univ = M})
    fun K _ ↦ ⟨M, hM, fun ν hν ↦ (measure_mono (μ := ν.toMeasure) (subset_univ K)).trans hν.le⟩
/-- Vague metrizability of `{ν : VagueRadon X // ν(X) = M}` for finite `M`. -/
theorem metrizableSpace_vagueRadon_massEq {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    MetrizableSpace {ν : VagueRadon X // ν.toMeasure Set.univ = M} :=
  metrizableSpace_of_bddOnCompacts (S := {ν | ν.toMeasure Set.univ = M})
    fun K _ ↦ ⟨M, hM, fun ν hν ↦ (measure_mono (μ := ν.toMeasure) (subset_univ K)).trans hν.le⟩
/-- Second-countability of `{ν : VagueRadon X // ν(X) = M}` in the vague topology for finite `M`. -/
theorem secondCountableTopology_vagueRadon_massEq {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    SecondCountableTopology {ν : VagueRadon X // ν.toMeasure Set.univ = M} :=
  secondCountableTopology_of_bddOnCompacts (S := {ν | ν.toMeasure Set.univ = M})
    fun K _ ↦ ⟨M, hM, fun ν hν ↦ (measure_mono (μ := ν.toMeasure) (subset_univ K)).trans hν.le⟩

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
private lemma vagueProb_bddOnCompacts :
    ∀ K : Set X, IsCompact K → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ ν ∈ {ν : VagueRadon X | IsProbabilityMeasure ν.toMeasure}, ν.toMeasure K ≤ C := fun K _ ↦
  ⟨1, ENNReal.one_ne_top, fun ν (hν : IsProbabilityMeasure ν.toMeasure) ↦ by
    simpa using measure_mono (μ := ν.toMeasure) (subset_univ K)⟩

/-- `VagueProb X` has a countably generated vague uniformity. -/
instance instIsCountablyGeneratedUniformityVagueProb : (𝓤 (VagueProb X)).IsCountablyGenerated :=
  isCountablyGenerated_uniformity_of_bddOnCompacts vagueProb_bddOnCompacts
/-- `VagueProb X` is second-countable (hence separable) in the vague topology. -/
instance instSecondCountableTopologyVagueProb : SecondCountableTopology (VagueProb X) :=
  secondCountableTopology_of_bddOnCompacts vagueProb_bddOnCompacts
/-- `VagueProb X` is metrizable in the vague topology. -/
theorem metrizableSpace_vagueProb : MetrizableSpace (VagueProb X) :=
  have := instIsCountablyGeneratedUniformityVagueProb (X := X); UniformSpace.metrizableSpace

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
private lemma exhaustion_bddOnCompacts (A : CompactExhaustion X) {M : ℕ → ℝ≥0∞}
    (hM : ∀ k, M k ≠ ⊤) (S : Set (VagueRadon X)) (hS : ∀ k ν, ν ∈ S → ν.toMeasure (A k) ≤ M k) :
    ∀ K : Set X, IsCompact K → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ν ∈ S, ν.toMeasure K ≤ C := fun _ hK ↦
  let ⟨m, hm⟩ := A.exists_superset_of_isCompact hK
  ⟨M m, hM m, fun ν hν ↦ (measure_mono hm).trans (hS m ν hν)⟩

/-- Countably generated vague uniformity under compact-exhaustion upper bounds `ν(A_k) ≤ M_k`. -/
theorem isCountablyGenerated_uniformity_vagueRadon_exhaustion_le
    (A : CompactExhaustion X) {M : ℕ → ℝ≥0∞} (hM : ∀ k, M k ≠ ⊤) :
    (𝓤 {ν : VagueRadon X // ∀ k, ν.toMeasure (A k) ≤ M k}).IsCountablyGenerated :=
  isCountablyGenerated_uniformity_of_bddOnCompacts
    (exhaustion_bddOnCompacts A hM {ν | ∀ k, ν.toMeasure (A k) ≤ M k} fun k _ hν ↦ hν k)
/-- Vague metrizability under compact-exhaustion upper bounds `ν(A_k) ≤ M_k`. -/
theorem metrizableSpace_vagueRadon_exhaustion_le
    (A : CompactExhaustion X) {M : ℕ → ℝ≥0∞} (hM : ∀ k, M k ≠ ⊤) :
    MetrizableSpace {ν : VagueRadon X // ∀ k, ν.toMeasure (A k) ≤ M k} :=
  metrizableSpace_of_bddOnCompacts
    (exhaustion_bddOnCompacts A hM {ν | ∀ k, ν.toMeasure (A k) ≤ M k} fun k _ hν ↦ hν k)
/-- Countably generated vague uniformity under compact-exhaustion mass equalities `ν(A_k) = M_k`. -/
theorem isCountablyGenerated_uniformity_vagueRadon_exhaustion_eq
    (A : CompactExhaustion X) {M : ℕ → ℝ≥0∞} (hM : ∀ k, M k ≠ ⊤) :
    (𝓤 {ν : VagueRadon X // ∀ k, ν.toMeasure (A k) = M k}).IsCountablyGenerated :=
  isCountablyGenerated_uniformity_of_bddOnCompacts
    (exhaustion_bddOnCompacts A hM {ν | ∀ k, ν.toMeasure (A k) = M k} fun k _ hν ↦ (hν k).le)
/-- Vague metrizability of `{ν : VagueRadon X // ∀ k, ν(A_k) = M_k}` for a compact exhaustion `A`
and finite mass sequence `M`. -/
theorem metrizableSpace_vagueRadon_exhaustion_eq
    (A : CompactExhaustion X) {M : ℕ → ℝ≥0∞} (hM : ∀ k, M k ≠ ⊤) :
    MetrizableSpace {ν : VagueRadon X // ∀ k, ν.toMeasure (A k) = M k} :=
  metrizableSpace_of_bddOnCompacts
    (exhaustion_bddOnCompacts A hM {ν | ∀ k, ν.toMeasure (A k) = M k} fun k _ hν ↦ (hν k).le)
/-- Second-countability of `{ν : VagueRadon X // ∀ k, ν(A_k) = M_k}` in the vague topology. -/
theorem secondCountableTopology_vagueRadon_exhaustion_eq
    (A : CompactExhaustion X) {M : ℕ → ℝ≥0∞} (hM : ∀ k, M k ≠ ⊤) :
    SecondCountableTopology {ν : VagueRadon X // ∀ k, ν.toMeasure (A k) = M k} :=
  secondCountableTopology_of_bddOnCompacts
    (exhaustion_bddOnCompacts A hM {ν | ∀ k, ν.toMeasure (A k) = M k} fun k _ hν ↦ (hν k).le)
/-- Countably generated uniformity, metrizability, and second-countability under interior
compact-exhaustion bounds `ν(interior (A k)) ≤ M k`. -/
theorem metrizableSpace_vagueRadon_exhaustion_interior_le
    (A : CompactExhaustion X) {M : ℕ → ℝ≥0∞} (hM : ∀ k, M k ≠ ⊤) :
    (𝓤 {ν : VagueRadon X // ∀ k, ν.toMeasure (interior (A k)) ≤ M k}).IsCountablyGenerated ∧
      MetrizableSpace {ν : VagueRadon X // ∀ k, ν.toMeasure (interior (A k)) ≤ M k} ∧
      SecondCountableTopology {ν : VagueRadon X // ∀ k, ν.toMeasure (interior (A k)) ≤ M k} :=
  have hbdd := exhaustion_bddOnCompacts A (fun k ↦ hM (k + 1))
    {ν | ∀ k, ν.toMeasure (interior (A k)) ≤ M k} fun k _ hν ↦
      (measure_mono (A.subset_interior_succ k)).trans (hν (k + 1))
  ⟨isCountablyGenerated_uniformity_of_bddOnCompacts hbdd,
    metrizableSpace_of_bddOnCompacts hbdd, secondCountableTopology_of_bddOnCompacts hbdd⟩

end VagueMetrizability

/-! ### 3. Borel Measurability and Markov Kernel Correspondence on `VagueProb` -/

section VagueProbMeasurability

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- Every open set in a locally compact second-countable space is a monotone countable union of
compact subsets. -/
theorem exists_compact_iUnion_isOpen {U : Set X} (hU : IsOpen U) :
    ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ Monotone K ∧ ⋃ n, K n = U := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let E : CompactExhaustion U := CompactExhaustion.choice U
  refine ⟨fun n ↦ (↑) '' (E n), fun n ↦ (E.isCompact n).image continuous_subtype_val,
    fun _ _ hmn ↦ image_mono (E.subset hmn), ?_⟩
  ext x; simp only [mem_iUnion, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ let ⟨n, hn⟩ := E.exists_mem ⟨x, hx⟩; ⟨n, hx, hn⟩⟩

private lemma measurable_vagueProb_eval_isOpen {U : Set X} (hU : IsOpen U) :
    Measurable (fun ν : VagueProb X ↦ ν.toMeasure U) := by
  obtain ⟨K, hKc, hKmon, hKU⟩ := exists_compact_iUnion_isOpen hU
  have hχ (n : ℕ) : ∃ χ : C_c(X, ℝ),
      EqOn χ 1 (K n) ∧ tsupport (χ : X → ℝ) ⊆ U ∧ ∀ x : X, χ x ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (hKc n) hU (hKU ▸ subset_iUnion K n)
    exact ⟨⟨g, hasCompactSupport_def.mpr hg2⟩, hg1, hg3, hg4⟩
  choose χ hχ1 hχ2 hχ3 using hχ
  have heq : (fun ν : VagueProb X ↦ ν.toMeasure U) =
      fun ν ↦ ⨆ n : ℕ, ENNReal.ofReal (∫ x, χ n x ∂ν.toMeasure) := by
    ext ν; refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
    · have hlim : Tendsto (fun n ↦ ν.toMeasure (K n)) atTop (𝓝 (ν.toMeasure U)) := by
        rw [← hKU]; exact tendsto_measure_iUnion_atTop hKmon
      refine le_of_tendsto' hlim fun n ↦ (le_trans ?_
        (le_iSup (fun n ↦ ENNReal.ofReal (∫ x, χ n x ∂ν.toMeasure)) n))
      rw [← ENNReal.ofReal_toReal (hKc n).measure_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal
        (measureReal_le_integral_of_cutoff (hKc n) (hχ1 n) fun x ↦ (hχ3 n x).1)
    · rw [← ENNReal.ofReal_toReal (measure_ne_top ν.toMeasure U)]
      exact ENNReal.ofReal_le_ofReal (integral_le_measureReal_of_cutoff hU.measurableSet
        (measure_ne_top _ _) (hχ2 n) fun x ↦ (hχ3 n x).2)
  rw [heq]; exact .iSup fun n ↦ (VagueProb.continuous_integral (χ n)).measurable.ennreal_ofReal

/-- The projection `VagueProb.toMeasure : VagueProb X → Measure X` is Borel measurable into the
Giry measurable space on `Measure X`. -/
@[fun_prop] theorem VagueProb.measurable_toMeasure :
    Measurable (fun ν : VagueProb X ↦ ν.toMeasure) :=
  Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (BorelSpace.measurable_eq (α := X))
    isPiSystem_isOpen fun _ hU ↦ measurable_vagueProb_eval_isOpen hU

/-- A measurable map `f : Y → VagueProb X` defines a Markov kernel `Kernel Y X`. -/
def VagueProb.toKernel {Y : Type*} [MeasurableSpace Y]
    (f : Y → VagueProb X) (hf : Measurable f) : Kernel Y X where
  toFun y := (f y).toMeasure
  measurable' := VagueProb.measurable_toMeasure.comp hf
theorem VagueProb.toKernel_def {Y : Type*} [MeasurableSpace Y]
    (f : Y → VagueProb X) (hf : Measurable f) :
    VagueProb.toKernel f hf = ⟨fun y ↦ (f y).toMeasure, VagueProb.measurable_toMeasure.comp hf⟩ :=
  rfl
@[simp] theorem VagueProb.toKernel_apply {Y : Type*} [MeasurableSpace Y]
    (f : Y → VagueProb X) (hf : Measurable f) (y : Y) :
    VagueProb.toKernel f hf y = (f y).toMeasure := rfl
/-- `VagueProb.toKernel f hf` is a Markov kernel. -/
instance VagueProb.instIsMarkovKernelToKernel {Y : Type*} [MeasurableSpace Y]
    (f : Y → VagueProb X) (hf : Measurable f) : IsMarkovKernel (VagueProb.toKernel f hf) :=
  ⟨fun y ↦ by rw [VagueProb.toKernel_apply]; infer_instance⟩

/-- Conversely, every Markov kernel `κ : Kernel Y X` into a locally compact second-countable
Hausdorff Borel space defines a Borel measurable map `Y → VagueProb X`. -/
@[fun_prop] theorem VagueProb.measurable_of_isMarkovKernel {Y : Type*} [MeasurableSpace Y]
    (κ : Kernel Y X) [IsMarkovKernel κ] :
    Measurable (fun y : Y ↦ VagueProb.ofMeasure (κ y)) := by
  obtain ⟨D, hD⟩ := exists_countable_dense_compactlySupported (α := X)
  let ψ : VagueProb X → (ℕ → ℝ) := fun ν k ↦ ∫ x, D k x ∂ν.toMeasure
  have hψ_emb : IsUniformEmbedding ψ :=
    isUniformEmbedding_countableTest_of_bddOnCompacts hD vagueProb_bddOnCompacts
  have h_borel : (Subtype.instMeasurableSpace : MeasurableSpace (VagueProb X)) =
      MeasurableSpace.comap ψ (@borel (ℕ → ℝ) inferInstance) := by
    calc (Subtype.instMeasurableSpace : MeasurableSpace (VagueProb X))
        = @borel (VagueProb X) inferInstance := BorelSpace.measurable_eq
      _ = @borel (VagueProb X) (TopologicalSpace.induced ψ inferInstance) :=
          congrArg (@borel (VagueProb X)) hψ_emb.isInducing.eq_induced
      _ = MeasurableSpace.comap ψ (@borel (ℕ → ℝ) inferInstance) := borel_comap
  have hm : @Measurable Y (ℕ → ℝ) _ (@borel (ℕ → ℝ) inferInstance)
      (ψ ∘ fun y : Y ↦ VagueProb.ofMeasure (κ y)) := by
    rw [← BorelSpace.measurable_eq (α := ℕ → ℝ)]
    exact measurable_pi_iff.mpr fun k ↦
      ((D k).continuous.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  rw [measurable_iff_comap_le, h_borel, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp hm

end VagueProbMeasurability

/-! ### 4. Vague Compactness on Bounded-Mass and Compact-Space Families -/

section VagueCompactnessMassLe

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- Banach–Alaoglu compactness in the vague topology: `{ν : VagueRadon X | ν(X) ≤ M}` is compact
for every finite `M`. -/
theorem isCompact_vagueRadon_massLe {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    IsCompact {ν : VagueRadon X | ν.toMeasure Set.univ ≤ M} := by
  have : MetrizableSpace {ν : VagueRadon X // ν.toMeasure Set.univ ≤ M} :=
    metrizableSpace_vagueRadon_massLe hM
  rw [isCompact_iff_compactSpace]; refine CompactSpace.mk ?_; rw [isCompact_iff_isSeqCompact]
  intro u _
  obtain ⟨ν, φ, hreg, _, hmass, hφ_mono, hlim⟩ :=
    exists_subseq_vague_tendsto (fun n ↦ (u n).1.toMeasure) hM (fun n ↦ (u n).2)
  refine ⟨⟨⟨ν, inferInstance, hreg⟩, hmass⟩, trivial, φ, hφ_mono, ?_⟩
  rw [tendsto_subtype_rng, VagueRadon.tendsto_iff]; exact hlim

end VagueCompactnessMassLe

section VagueCompactnessCompactSpace

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- On a compact second-countable Hausdorff Borel space `X`, the constant-mass slice
`{ν : VagueRadon X | ν(X) = M}` is vaguely compact for every finite `M`. -/
theorem isCompact_vagueRadon_massEq {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    IsCompact {ν : VagueRadon X | ν.toMeasure Set.univ = M} := by
  let oneC : C_c(X, ℝ) := ⟨1, HasCompactSupport.of_compactSpace (1 : X → ℝ)⟩
  have heq : {ν : VagueRadon X | ν.toMeasure Set.univ = M} =
      (fun ν : VagueRadon X ↦ ∫ x, oneC x ∂ν.toMeasure) ⁻¹' {M.toReal} := by
    ext ν
    have hfin : ν.toMeasure Set.univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
    have hint : ∫ x, oneC x ∂ν.toMeasure = (ν.toMeasure Set.univ).toReal := by
      change ∫ x, (1 : ℝ) ∂ν.toMeasure = (ν.toMeasure Set.univ).toReal; simp [measureReal_def]
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, hint]
    exact ⟨fun h ↦ by rw [h], fun h ↦ by rwa [← ENNReal.toReal_eq_toReal_iff' hfin hM]⟩
  rw [heq]
  exact (isCompact_vagueRadon_massLe hM).of_isClosed_subset
    (isClosed_singleton.preimage (VagueRadon.continuous_integral oneC)) fun ν h ↦ by
      rw [← heq] at h; exact h.le

/-- On a compact second-countable Hausdorff Borel space `X`, `VagueProb X` is compact. -/
instance instCompactSpaceVagueProb : CompactSpace (VagueProb X) := by
  have heq : {ν : VagueRadon X | IsProbabilityMeasure ν.toMeasure} =
      {ν : VagueRadon X | ν.toMeasure Set.univ = 1} := by ext ν; exact isProbabilityMeasure_iff
  exact isCompact_iff_compactSpace.mp
    (heq ▸ isCompact_vagueRadon_massEq (X := X) ENNReal.one_ne_top)

end VagueCompactnessCompactSpace

section VagueCompactnessSection

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- Radon probability measures concentrated on a compact subset `K ⊆ X` form a vaguely compact
subset of `VagueProb X`. -/
theorem isCompact_vagueProb_concentrated {K : Set X} (hK : IsCompact K) :
    IsCompact {ν : VagueProb X | ν.toMeasure Kᶜ = 0} := by
  refine IsSeqCompact.isCompact fun u hu ↦ ?_
  obtain ⟨ν, φ, hreg, hfin, _, hφ_mono, hlim⟩ :=
    exists_subseq_vague_tendsto (fun n ↦ (u n).toMeasure) ENNReal.one_ne_top (fun _ ↦ by simp)
  have hν_compl : ν Kᶜ = 0 := by
    by_contra hpos
    obtain ⟨L, hLK, hL_comp, hL_pos⟩ :=
      hreg.innerRegular hK.isClosed.isOpen_compl 0 (pos_iff_ne_zero.mpr hpos)
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hL_comp hK.isClosed.isOpen_compl hLK
    let f : C_c(X, ℝ) := ⟨g, hasCompactSupport_def.mpr hg2⟩
    have hf_zero (n : ℕ) : ∫ x, f x ∂(u (φ n)).toMeasure = 0 := integral_eq_zero_of_ae <| by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hu (φ n))] with x hx
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hg3 h)
    have hf_lim : ∫ x, f x ∂ν = 0 := tendsto_nhds_unique (hlim f) (by simp [hf_zero])
    have hf_pos : 0 < ∫ x, f x ∂ν := lt_of_lt_of_le
      (ENNReal.toReal_pos hL_pos.ne' hL_comp.measure_lt_top.ne)
      (measureReal_le_integral_of_cutoff hL_comp hg1 fun x ↦ (hg4 x).1)
    linarith
  have hν_univ : ν Set.univ = 1 := by
    obtain ⟨g, hg1, hg2, _, _⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
    let χ : C_c(X, ℝ) := ⟨g, hasCompactSupport_def.mpr hg2⟩
    have hχ_eq (μ : Measure X) [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) :
        ∫ x, χ x ∂μ = (μ Set.univ).toReal := by
      rw [integral_congr_ae (by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμK] with x hx
        exact hg1 (not_not.mp hx))]; simp [measureReal_def]
    have hn_int (n : ℕ) : ∫ x, χ x ∂(u (φ n)).toMeasure = 1 := by rw [hχ_eq _ (hu (φ n))]; simp
    have hν_int : ∫ x, χ x ∂ν = 1 := tendsto_nhds_unique (hlim χ) (by simp [hn_int])
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν Set.univ), ← hχ_eq ν hν_compl, hν_int,
      ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  refine ⟨VagueProb.ofRegular ν, hν_compl, φ, hφ_mono, ?_⟩
  rw [VagueProb.tendsto_iff]; exact hlim

end VagueCompactnessSection

end Papers.arxiv_2605_29036
