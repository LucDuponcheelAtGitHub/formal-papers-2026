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

public import Papers.arxiv_2605_29036.DisintegrationMap
public import Papers.arxiv_2605_29036.FiberMarkovLimit
public import Papers.arxiv_2605_29036.MarkovMultiTime
public import Papers.arxiv_2605_29036.UniformSpaces

/-!
# Continuous-Disintegration Path Measures (`𝒴_μ`), the Map `δ'`, and Markov Hull Definitions

Formalization of the foundational definitions and properties of Section 6.5
(`\label{def_strong_markov}`, `\label{lem_d'}` injectivity and compact-valued uniform continuity
repair, and
`\label{lem_iota*}`) and Sections 1.3.6–1.3.8 of Jules Pitcho, *On the existence of Markovian
measures on continuous paths* (`arXiv:2605.29036v2`), proved under standard Lean axioms.

## Main declarations

- **Concentration & kernel lifting on `𝒳_μ`**:
  `evalAt_compl_null_of_canonicalInjection_eq_disintegrationAt`,
  `exists_isRadonDisintegration_of_canonicalInjection_eq_disintegrationAt`,
  `eq_of_disintegrationAt_eq`.
- **The space `𝒴_μ` and map `δ'`**:
  `HasContinuousDisintegration`, `ContinuousDisintegrationMeasure`,
  `continuousDisintegrationMap`, `compCanonicalInjection_continuousDisintegrationMap`,
  `canonicalInjection_continuousDisintegrationMap_apply`,
  `eq_continuousDisintegrationMap_of_compCanonicalInjection_eq`,
  `continuousDisintegrationMap_evalAt_compl_null`, `injective_continuousDisintegrationMap`,
  `uniformContinuousOn_continuousDisintegrationMap_of_compact_valued`.
- **Strong Markov property (`\label{def_strong_markov}` & Section 1.3.7)**:
  `IsStrongMarkovMeasure`, `IsStrongMarkovMeasure.hasContinuousDisintegration`,
  `IsStrongMarkovMeasure.fiberMarkovOp_eq`, `IsStrongMarkovMeasure.isMarkovMeasure`,
  `isStrongMarkovMeasure_iff_markov_and_continuous`.
- **Markov regularity, subset orderings, and Markov hulls**:
  `IsMarkovRegular`, `IsSubsetOrdering`, `IsSubsetOrdering.subset`, `IsSubsetOrdering.card_eq`,
  `IsSubsetOrdering.monotone`, `markovDHull`, `markovHull`.

## Source correspondence

Source: `markov_measure_v4.tex` (`arXiv:2605.29036v2`),
Sections 1.3.6–1.3.8 (lines 363–376) and Section 6.5 (lines 2061–2170).

- Space `𝒴_μ` and map `δ'` (lines 2062–2077): `HasContinuousDisintegration`,
  `ContinuousDisintegrationMeasure`, `continuousDisintegrationMap`.
- Definition `\label{def_strong_markov}` and Section 1.3.7 (lines 372–373, 2079–2084):
  `IsStrongMarkovMeasure`, `IsStrongMarkovMeasure.isMarkovMeasure`,
  `isStrongMarkovMeasure_iff_markov_and_continuous`.
- Lemma `\label{lem_d'}` (lines 2092–2103): `injective_continuousDisintegrationMap`,
  `uniformContinuousOn_continuousDisintegrationMap_of_compact_valued` (paired with the 2D
  shear-flow counterexample to unconditional continuity in `DisintegrationContinuity.lean`).
- Definition `\label{def_markov_regular}` and Section 1.3.8 (lines 374–375, 2104–2106):
  `IsMarkovRegular`.
- Subset orderings, `\label{def_markov_hull}` (lines 363–367,
  2126, 2146–2160): `IsSubsetOrdering`, `markovDHull`, `markovHull`.
- Lemma `\label{lem_iota*}` (lines 2163–2169):
  `compCanonicalInjection_continuousDisintegrationMap` (combining with
  `continuous_compCanonicalInjection` in `DisintegrationMap.lean`).

## Formalization Notes

- In `markov_measure_v4.tex` (`arXiv:2605.29036v2`, Lemma `\label{lem_d'}`, lines 2092–2103),
  `δ' : 𝒴_μ → C_c(ℝ; 𝒳_μ)` is stated to be uniformly continuous by writing `δ' = δ ∘ ι` for
  `ι : 𝒴_μ ↪ ℳ_μ(Γ)`. Because `δ : ℳ_μ(Γ) → C_c(ℝ; 𝒵_μ)` takes values in the coarse
  test-integral uniformity `𝒵_μ` (`ι* ∘ δ' = δ|_{𝒴_μ}`, Lemma `\label{lem_iota*}`), injectivity of
  `δ'` holds unconditionally (`injective_continuousDisintegrationMap`), whereas continuity fails on
  general `𝒴_μ` (`DisintegrationContinuity.lean`) and holds uniformly on families taking values in
  compact subsets of `𝒳_μ` on compact time intervals
  (`uniformContinuousOn_continuousDisintegrationMap_of_compact_valued`).
- In `markov_measure_v4.tex` (`arXiv:2605.29036v2`, Definition `\label{def_markov_regular}`,
  lines 2104–2106), the quantifier `t ∈ I` from Section 1.3.8 (line 375) is omitted in the
  displayed condition `(M_F(η))_t ∈ K`; `IsMarkovRegular` records the intended `∀ t ∈ I` condition
  used in Lemma `\label{lem_compact_valued}` and proved in Theorem `\label{them_main_transl_inv}`.
- In `markov_measure_v4.tex` (`arXiv:2605.29036v2`, line 2126 and Definition
  `\label{def_markov_D-hull}`, lines 2146–2152), a subset ordering `(D_N)` of `D` ("orderings of
  the set `D`") is defined via singleton increments `D_{N+1} \ D_N` without explicitly writing
  `⋃_N D_N = D`; `IsSubsetOrdering` includes exhaustion `⋃ n, (Dseq n : Set ℝ) = D`, which is used
  in Step 2 of Lemma `\label{lem_markov_all_times}` (counterexample without exhaustion in
  `TranslationMarkovHull.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_29036

open MeasureTheory ProbabilityTheory Filter Function Set TopologicalSpace Topology
  CompactlySupportedContinuousMap
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported Uniformity

/-! ### 1. Concentration Propagation and Kernel Lifting for Continuous Disintegrations -/

section ConcentrationAndKernelLift

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

omit [T2Space Y] [LocallyCompactSpace Y] in
private lemma closure_eq_univ_of_comap_support_compl_null {μ : VagueRadon Y}
    {A : Set μ.toMeasure.support} (hA : (μ.toMeasure.comap Subtype.val) Aᶜ = 0) :
    closure A = univ := by
  ext x; simp only [mem_univ, iff_true]
  by_contra hx
  have hW_open : IsOpen (closure A)ᶜ := isClosed_closure.isOpen_compl
  obtain ⟨U, hU_open, hWU⟩ := isOpen_induced_iff.mp hW_open
  have hxU : x.1 ∈ U := by
    have hxW : x ∈ (closure A)ᶜ := hx
    rwa [← hWU] at hxW
  have hU_pos : 0 < μ.toMeasure U :=
    (Measure.mem_support_iff_forall x.1).mp x.2 U (hU_open.mem_nhds hxU)
  have hemb := MeasurableEmbedding.subtype_coe μ.toMeasure.isClosed_support.measurableSet
  have hW_sub : (closure A)ᶜ ⊆ Aᶜ := compl_subset_compl.mpr subset_closure
  have hW_zero : (μ.toMeasure.comap Subtype.val) (closure A)ᶜ = 0 := measure_mono_null hW_sub hA
  rw [hemb.comap_apply, ← hWU, Subtype.image_preimage_coe] at hW_zero
  classical
  have hcov : U ⊆ μ.toMeasure.support ∩ U ∪ μ.toMeasure.supportᶜ := fun y hy ↦
    if hys : y ∈ μ.toMeasure.support then Or.inl ⟨hys, hy⟩ else Or.inr hys
  exact hU_pos.ne' (measure_mono_null hcov
    (measure_union_null hW_zero (Measure.measure_compl_support (μ := μ.toMeasure))))

/-- Any continuous disintegration `ν ∈ 𝒳_μ` representing `disintegrationAt Γ μ t η` concentrates on
the evaluation fiber `Γ.evalAt t ⁻¹' {x.1}` at *every* `x ∈ supp μ` (not merely `μ`-a.e.). -/
theorem evalAt_compl_null_of_canonicalInjection_eq_disintegrationAt {Γ : AdmissiblePathSpace Y}
    {μ : VagueRadon Y} {t : ℝ} {η : MuInvariantMeasure Γ μ} {ν : ContinuousDisintegration Γ μ}
    (hν : canonicalInjection Γ μ ν = disintegrationAt Γ μ t η) (x : μ.toMeasure.support) :
    (ν.1 x).toMeasure (Γ.evalAt t ⁻¹' {x.1})ᶜ = 0 := by
  have _ : Nonempty Γ := ⟨(η.nonempty_fiber_of_mem_support t x.2).1.some⟩
  let hex := exists_isRadonDisintegration_on_range (Γ.continuous_evalAt t) (η.map_evalAt t)
  let κ : Kernel Y Γ := Classical.choose hex
  have hspec := Classical.choose_spec hex
  have _ : IsMarkovKernel κ := hspec.1.isMarkovKernel
  let νRaw : RawDisintegration Γ μ :=
    ⟨fun y ↦ VagueProb.ofMeasure (κ y.1),
      (VagueProb.measurable_of_isMarkovKernel κ).comp measurable_subtype_coe,
      ⟨t, fun y ↦ hspec.2 y.1 (η.support_subset_range_evalAt t y.2)⟩⟩
  have h_eq : ⟦ν.toRawDisintegration⟧ = ⟦νRaw⟧ :=
    hν.trans (disintegrationAt_eq_of_isRadonDisintegration hspec.1
      (Filter.Eventually.of_forall fun _ ↦ rfl))
  have hae : (ν.1 : μ.toMeasure.support → VagueProb Γ) =ᵐ[μ.toMeasure.comap Subtype.val]
      (νRaw : μ.toMeasure.support → VagueProb Γ) := Quotient.exact h_eq
  let A : Set μ.toMeasure.support := {y | (ν.1 y).toMeasure (Γ.evalAt t ⁻¹' {y.1})ᶜ = 0}
  have hA_sub : Aᶜ ⊆ {y : μ.toMeasure.support | ¬ ν.1 y = νRaw y} := fun y hy heq ↦ by
    apply hy
    change (ν.1 y).toMeasure (Γ.evalAt t ⁻¹' {y.1})ᶜ = 0
    rw [heq]
    exact hspec.2 y.1 (η.support_subset_range_evalAt t y.2)
  have hA_compl : (μ.toMeasure.comap Subtype.val) Aᶜ = 0 :=
    measure_mono_null hA_sub (ae_iff.mp hae)
  have hx_cl : x ∈ closure A := by
    rw [closure_eq_univ_of_comap_support_compl_null hA_compl]; trivial
  have _ : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
  exact evalAt_compl_null_of_tendsto (l := 𝓝[A] x) (t := fun _ ↦ t) (x := Subtype.val) (ν := ν.1)
    tendsto_const_nhds (continuous_subtype_val.continuousAt.mono_left inf_le_left)
    (ν.1.continuous.continuousAt.mono_left inf_le_left) self_mem_nhdsWithin

/-- Lifting a continuous disintegration `ν ∈ 𝒳_μ` of `η` at time `t` to a Markov kernel on all of
`Y` satisfying `IsRadonDisintegration` and agreeing with `ν` everywhere on `supp μ`. -/
theorem exists_isRadonDisintegration_of_canonicalInjection_eq_disintegrationAt
    {Γ : AdmissiblePathSpace Y} [Nonempty Γ] {μ : VagueRadon Y} {t : ℝ}
    {η : MuInvariantMeasure Γ μ} {ν : ContinuousDisintegration Γ μ}
    (hν : canonicalInjection Γ μ ν = disintegrationAt Γ μ t η) :
    ∃ κ : Kernel Y Γ, IsRadonDisintegration (Γ.evalAt t) η.toMeasure μ.toMeasure κ ∧
      ∀ x : μ.toMeasure.support, κ x.1 = (ν.1 x).toMeasure := by
  classical
  let γ₀ : Γ := Classical.arbitrary Γ
  let p₀ : VagueProb Γ := VagueProb.ofMeasure (Measure.dirac γ₀)
  let g : Y → VagueProb Γ :=
    fun y ↦ if hy : y ∈ μ.toMeasure.support then ν.1 ⟨y, hy⟩ else p₀
  have hemb := MeasurableEmbedding.subtype_coe μ.toMeasure.isClosed_support.measurableSet
  have hg_meas : Measurable g := fun S hS ↦ by
    have hpre : g ⁻¹' S = Subtype.val '' (ν.1 ⁻¹' S) ∪
        (μ.toMeasure.supportᶜ ∩ (fun _ : Y ↦ p₀) ⁻¹' S) := by
      ext y; by_cases hy : y ∈ μ.toMeasure.support
      · simp [g, hy]
      · simp [g, hy]
    rw [hpre]
    exact (hemb.measurableSet_image.mpr (ν.1.continuous.measurable hS)).union
      (μ.toMeasure.isClosed_support.measurableSet.compl.inter (measurable_const hS))
  let κ : Kernel Y Γ := VagueProb.toKernel g hg_meas
  obtain ⟨κ₀, hκ₀, hκ₀_conc⟩ :=
    exists_isRadonDisintegration_on_range (Γ.continuous_evalAt t) (η.map_evalAt t)
  have _ : IsMarkovKernel κ₀ := hκ₀.isMarkovKernel
  let ν₀ : RawDisintegration Γ μ :=
    ⟨fun y ↦ VagueProb.ofMeasure (κ₀ y.1),
      (VagueProb.measurable_of_isMarkovKernel κ₀).comp measurable_subtype_coe,
      ⟨t, fun y ↦ hκ₀_conc y.1 (η.support_subset_range_evalAt t y.2)⟩⟩
  have h_eq : ⟦ν.toRawDisintegration⟧ = ⟦ν₀⟧ :=
    hν.trans (disintegrationAt_eq_of_isRadonDisintegration hκ₀
      (Filter.Eventually.of_forall fun _ ↦ rfl))
  have hae_sub : ν.toRawDisintegration.AeEq ν₀ := Quotient.exact h_eq
  obtain ⟨N₁, _, _, hN₁_zero, hN₁_eq⟩ := RawDisintegration.aeEq_iff_exists_null.mp hae_sub
  have hae_κ : ∀ᵐ y ∂μ.toMeasure, κ y = κ₀ y := by
    have hsupp_ae : ∀ᵐ y ∂μ.toMeasure, y ∉ μ.toMeasure.supportᶜ :=
      measure_eq_zero_iff_ae_notMem.mp Measure.measure_compl_support
    have hN₁_ae : ∀ᵐ y ∂μ.toMeasure, y ∉ N₁ := measure_eq_zero_iff_ae_notMem.mp hN₁_zero
    filter_upwards [hsupp_ae, hN₁_ae] with y hyc hyN
    have hy : y ∈ μ.toMeasure.support := not_not.mp hyc
    have hg_y : κ y = (ν.1 ⟨y, hy⟩).toMeasure := by simp [κ, g, hy]
    have hN_pt : ν.1 ⟨y, hy⟩ = ν₀ ⟨y, hy⟩ := hN₁_eq ⟨y, hy⟩ hyN
    rw [hg_y, hN_pt]; simp [ν₀]
  refine ⟨κ, isRadonDisintegration_iff.mpr ⟨inferInstance, ?_, fun B hB ↦ ?_⟩, fun x ↦ ?_⟩
  · filter_upwards [hae_κ, hκ₀.ae_fiber_compl_null] with y hy1 hy2
    rwa [hy1]
  · exact (lintegral_congr_ae (hae_κ.mono fun y hy ↦ by rw [hy])).trans
      (hκ₀.lintegral_apply_eq hB)
  · simp [κ, g, x.2]

/-- Two `μ`-invariant path measures having equal disintegration class at some time `t` are equal. -/
theorem eq_of_disintegrationAt_eq {Γ : AdmissiblePathSpace Y} {μ : VagueRadon Y} {t : ℝ}
    {η₁ η₂ : MuInvariantMeasure Γ μ}
    (h : disintegrationAt Γ μ t η₁ = disintegrationAt Γ μ t η₂) : η₁ = η₂ := by
  by_cases hne : Nonempty μ.toMeasure.support
  · let x₀ : μ.toMeasure.support := Classical.choice hne
    have _ : Nonempty Γ := ⟨(η₁.nonempty_fiber_of_mem_support t x₀.2).1.some⟩
    obtain ⟨κ₁, hκ₁, hκ₁_conc⟩ :=
      exists_isRadonDisintegration_on_range (Γ.continuous_evalAt t) (η₁.map_evalAt t)
    obtain ⟨κ₂, hκ₂, hκ₂_conc⟩ :=
      exists_isRadonDisintegration_on_range (Γ.continuous_evalAt t) (η₂.map_evalAt t)
    have _ : IsMarkovKernel κ₁ := hκ₁.isMarkovKernel
    have _ : IsMarkovKernel κ₂ := hκ₂.isMarkovKernel
    let ν₁ : RawDisintegration Γ μ :=
      ⟨fun y ↦ VagueProb.ofMeasure (κ₁ y.1),
        (VagueProb.measurable_of_isMarkovKernel κ₁).comp measurable_subtype_coe,
        ⟨t, fun y ↦ hκ₁_conc y.1 (η₁.support_subset_range_evalAt t y.2)⟩⟩
    let ν₂ : RawDisintegration Γ μ :=
      ⟨fun y ↦ VagueProb.ofMeasure (κ₂ y.1),
        (VagueProb.measurable_of_isMarkovKernel κ₂).comp measurable_subtype_coe,
        ⟨t, fun y ↦ hκ₂_conc y.1 (η₂.support_subset_range_evalAt t y.2)⟩⟩
    have hq₁ := disintegrationAt_eq_of_isRadonDisintegration hκ₁ (ν := ν₁)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hq₂ := disintegrationAt_eq_of_isRadonDisintegration hκ₂ (ν := ν₂)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hae_sub : ν₁.AeEq ν₂ := Quotient.exact (hq₁.symm.trans (h.trans hq₂))
    obtain ⟨N, _, _, hN_zero, hN_eq⟩ := RawDisintegration.aeEq_iff_exists_null.mp hae_sub
    have hae_Y : ∀ᵐ y ∂μ.toMeasure, κ₁ y = κ₂ y := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp Measure.measure_compl_support,
        measure_eq_zero_iff_ae_notMem.mp hN_zero] with y hyc hyN
      have hy : y ∈ μ.toMeasure.support := not_not.mp hyc
      have heq_prob := congrArg VagueProb.toMeasure (hN_eq ⟨y, hy⟩ hyN)
      simpa [ν₁, ν₂] using heq_prob
    refine MuInvariantMeasure.ext ?_; ext B hB
    rw [← hκ₁.lintegral_apply_eq hB, ← hκ₂.lintegral_apply_eq hB]
    exact lintegral_congr_ae (hae_Y.mono fun y hy ↦ congrArg (· B) hy)
  · have hμ_zero : μ.toMeasure = 0 := by
      by_contra hne0
      exact hne (Measure.nonempty_support hne0).to_subtype
    have hzero (η : MuInvariantMeasure Γ μ) : η.toMeasure = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      have hm := congrArg (fun m : Measure Y ↦ m univ) (η.map_evalAt t)
      rw [Measure.map_apply (Γ.measurable_evalAt t) MeasurableSet.univ, preimage_univ, hμ_zero]
        at hm
      simpa using hm
    exact MuInvariantMeasure.ext ((hzero η₁).trans (hzero η₂).symm)

end ConcentrationAndKernelLift

/-! ### 2. The Space `𝒴_μ`, the Map `δ'`, Lemma `\label{lem_iota*}`, and Lemma `\label{lem_d'}` -/

section ContinuousDisintegrationMapDefs

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Predicate expressing membership `η ∈ 𝒴_μ`: `η` admits at every time `t : ℝ` a disintegration in
`ContinuousDisintegration Γ μ` (`𝒳_μ`) varying continuously in `t`. -/
def HasContinuousDisintegration (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y)
    (η : MuInvariantMeasure Γ μ) : Prop :=
  ∃ f : C(ℝ, ContinuousDisintegration Γ μ),
    compCanonicalInjection Γ μ f = disintegrationMap Γ μ η

/-- Definitional unfolding of `HasContinuousDisintegration`. -/
theorem hasContinuousDisintegration_def (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y)
    (η : MuInvariantMeasure Γ μ) :
    HasContinuousDisintegration Γ μ η =
      (∃ f : C(ℝ, ContinuousDisintegration Γ μ),
        compCanonicalInjection Γ μ f = disintegrationMap Γ μ η) := by rfl

/-- Pointwise characterization of `HasContinuousDisintegration` matching Equation `(2065)`. -/
theorem hasContinuousDisintegration_iff {Γ : AdmissiblePathSpace Y} {μ : VagueRadon Y}
    {η : MuInvariantMeasure Γ μ} :
    HasContinuousDisintegration Γ μ η ↔
      ∃ ν : ℝ → ContinuousDisintegration Γ μ,
        (∀ t : ℝ, canonicalInjection Γ μ (ν t) = disintegrationAt Γ μ t η) ∧ Continuous ν :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f, fun t ↦ DFunLike.congr_fun hf t, f.continuous⟩,
    fun ⟨ν, hν, hcont⟩ ↦ ⟨⟨ν, hcont⟩, ContinuousMap.ext hν⟩⟩

/-- The uniform space `𝒴_μ` of `μ`-invariant Radon path measures admitting a continuous curve of
continuous disintegrations in `𝒳_μ`, endowed with the induced vague uniformity from `ℳ_μ(Γ)`. -/
abbrev ContinuousDisintegrationMeasure (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) :=
  {η : MuInvariantMeasure Γ μ // HasContinuousDisintegration Γ μ η}

/-- The continuous-disintegration map `δ' : 𝒴_μ → C(ℝ, 𝒳_μ)` sending `η ∈ 𝒴_μ` to its unique
continuous curve of continuous disintegrations `t ↦ η_t ∈ 𝒳_μ`. -/
def continuousDisintegrationMap (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y)
    (η : ContinuousDisintegrationMeasure Γ μ) : C(ℝ, ContinuousDisintegration Γ μ) :=
  Classical.choose η.2

/-- Composing `continuousDisintegrationMap Γ μ` with `compCanonicalInjection Γ μ` recovers the
coarse disintegration map `disintegrationMap Γ μ` on `ContinuousDisintegrationMeasure Γ μ`. -/
@[simp] theorem compCanonicalInjection_continuousDisintegrationMap (Γ : AdmissiblePathSpace Y)
    (μ : VagueRadon Y) (η : ContinuousDisintegrationMeasure Γ μ) :
    compCanonicalInjection Γ μ (continuousDisintegrationMap Γ μ η) =
      disintegrationMap Γ μ η.1 :=
  Classical.choose_spec η.2

/-- Pointwise identity `ι(δ'(η)(t)) = δ(η)(t)` for every `t : ℝ`. -/
@[simp] theorem canonicalInjection_continuousDisintegrationMap_apply (Γ : AdmissiblePathSpace Y)
    (μ : VagueRadon Y) (η : ContinuousDisintegrationMeasure Γ μ) (t : ℝ) :
    canonicalInjection Γ μ (continuousDisintegrationMap Γ μ η t) =
      disintegrationAt Γ μ t η.1 :=
  DFunLike.congr_fun (compCanonicalInjection_continuousDisintegrationMap Γ μ η) t

/-- Uniqueness characterization of `continuousDisintegrationMap Γ μ η`. -/
theorem eq_continuousDisintegrationMap_of_compCanonicalInjection_eq {Γ : AdmissiblePathSpace Y}
    {μ : VagueRadon Y} {η : ContinuousDisintegrationMeasure Γ μ}
    {f : C(ℝ, ContinuousDisintegration Γ μ)}
    (hf : compCanonicalInjection Γ μ f = disintegrationMap Γ μ η.1) :
    f = continuousDisintegrationMap Γ μ η :=
  injective_compCanonicalInjection Γ μ
    (hf.trans (compCanonicalInjection_continuousDisintegrationMap Γ μ η).symm)

/-- Pointwise uniqueness characterization of `continuousDisintegrationMap Γ μ η t`. -/
theorem eq_continuousDisintegrationMap_apply_of_canonicalInjection_eq {Γ : AdmissiblePathSpace Y}
    {μ : VagueRadon Y} {η : ContinuousDisintegrationMeasure Γ μ} {t : ℝ}
    {ν : ContinuousDisintegration Γ μ}
    (hν : canonicalInjection Γ μ ν = disintegrationAt Γ μ t η.1) :
    ν = continuousDisintegrationMap Γ μ η t :=
  injective_canonicalInjection Γ μ
    (hν.trans (canonicalInjection_continuousDisintegrationMap_apply Γ μ η t).symm)

/-- Every fiber `((δ' η t).1 x)` concentrates on `{γ ∈ Γ | γ(t) = x.1}` for all `(t, x)`. -/
theorem continuousDisintegrationMap_evalAt_compl_null {Γ : AdmissiblePathSpace Y}
    {μ : VagueRadon Y} (η : ContinuousDisintegrationMeasure Γ μ) (t : ℝ)
    (x : μ.toMeasure.support) :
    ((continuousDisintegrationMap Γ μ η t).1 x).toMeasure (Γ.evalAt t ⁻¹' {x.1})ᶜ = 0 :=
  evalAt_compl_null_of_canonicalInjection_eq_disintegrationAt
    (canonicalInjection_continuousDisintegrationMap_apply Γ μ η t) x

/-- The continuous-disintegration map `continuousDisintegrationMap Γ μ` from
`ContinuousDisintegrationMeasure Γ μ` to `C(ℝ, ContinuousDisintegration Γ μ)` is injective. -/
theorem injective_continuousDisintegrationMap (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) :
    Function.Injective (continuousDisintegrationMap Γ μ) := by
  intro η₁ η₂ h
  refine Subtype.ext (eq_of_disintegrationAt_eq (t := 0) ?_)
  rw [← canonicalInjection_continuousDisintegrationMap_apply Γ μ η₁ 0,
    ← canonicalInjection_continuousDisintegrationMap_apply Γ μ η₂ 0, h]

/-- `continuousDisintegrationMap Γ μ` is uniformly continuous on any subset `S` of
`ContinuousDisintegrationMeasure Γ μ` whose disintegrations over every compact interval `I ⊆ ℝ`
remain in a compact subset `K ⊆ ContinuousDisintegration Γ μ`. -/
theorem uniformContinuousOn_continuousDisintegrationMap_of_compact_valued
    {Γ : AdmissiblePathSpace Y} {μ : VagueRadon Y}
    {S : Set (ContinuousDisintegrationMeasure Γ μ)}
    (hS : ∀ I : Set ℝ, IsCompact I → ∃ K : Set (ContinuousDisintegration Γ μ), IsCompact K ∧
      ∀ η ∈ S, ∀ t ∈ I, continuousDisintegrationMap Γ μ η t ∈ K) :
    UniformContinuousOn (continuousDisintegrationMap Γ μ) S := by
  rw [uniformContinuousOn_iff_restrict]
  refine ((𝓤 S).basis_sets.uniformContinuous_iff
    ContinuousMap.hasBasis_compactConvergenceUniformity).mpr ?_
  rintro ⟨I, U⟩ ⟨hI, hU⟩
  obtain ⟨K, hK, hSK⟩ := hS I hI
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let fK : K → DisintegrationClass Γ μ := fun k ↦ canonicalInjection Γ μ k.1
  have huemb : IsUniformEmbedding fK :=
    isUniformEmbedding_of_continuous_injective_compact
      ((continuous_canonicalInjection Γ μ).comp continuous_subtype_val)
      ((injective_canonicalInjection Γ μ).comp Subtype.val_injective)
  have hU_K : (Prod.map (Subtype.val : K → _) Subtype.val) ⁻¹' U ∈ 𝓤 K :=
    uniformContinuous_subtype_val hU
  rw [← huemb.comap_uniformity] at hU_K
  obtain ⟨V, hV, hV_sub⟩ := Filter.mem_comap.mp hU_K
  have hδ_uc : UniformContinuous (fun η : S ↦ disintegrationMap Γ μ η.1.1) :=
    (uniformContinuous_disintegrationMap Γ μ).comp
      (uniformContinuous_subtype_val.comp uniformContinuous_subtype_val)
  have hW_ent : {fg : C(ℝ, DisintegrationClass Γ μ) × C(ℝ, DisintegrationClass Γ μ) |
      ∀ t ∈ I, (fg.1 t, fg.2 t) ∈ V} ∈ 𝓤 C(ℝ, DisintegrationClass Γ μ) :=
    ContinuousMap.hasBasis_compactConvergenceUniformity.mem_of_mem (i := (I, V)) ⟨hI, hV⟩
  refine ⟨_, hδ_uc hW_ent, fun η₁ η₂ h12 t htI ↦ ?_⟩
  let k₁ : K := ⟨continuousDisintegrationMap Γ μ η₁.1 t, hSK η₁.1 η₁.2 t htI⟩
  let k₂ : K := ⟨continuousDisintegrationMap Γ μ η₂.1 t, hSK η₂.1 η₂.2 t htI⟩
  have hpair : (fK k₁, fK k₂) ∈ V := by
    dsimp only [fK]
    rw [canonicalInjection_continuousDisintegrationMap_apply Γ μ η₁.1 t,
      canonicalInjection_continuousDisintegrationMap_apply Γ μ η₂.1 t]
    exact h12 t htI
  exact @hV_sub (k₁, k₂) hpair

end ContinuousDisintegrationMapDefs

/-! ### 3. Strong Markov Property, Markov Regularity, Subset Orderings, and Markov Hulls -/

section StrongMarkovAndHullDefs

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Strong Markov property for a `μ`-invariant Radon path measure `η`: `η` admits a continuous
disintegration family `t ↦ η_t` over `supp μ` whose fiber `η_{t, x}` at every
`(t, x) ∈ ℝ × supp μ` is fixed by `fiberMarkovOp Γ hΓ t x.1`. -/
def IsStrongMarkovMeasure (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (μ : VagueRadon Y)
    (η : MuInvariantMeasure Γ μ) : Prop :=
  ∃ hη : HasContinuousDisintegration Γ μ η,
    ∀ (t : ℝ) (x : μ.toMeasure.support),
      fiberMarkovOp Γ hΓ t x.1 ((continuousDisintegrationMap Γ μ ⟨η, hη⟩ t).1 x)
        (continuousDisintegrationMap_evalAt_compl_null ⟨η, hη⟩ t x) =
        (continuousDisintegrationMap Γ μ ⟨η, hη⟩ t).1 x

/-- Definitional unfolding of `IsStrongMarkovMeasure`. -/
theorem isStrongMarkovMeasure_def (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (μ : VagueRadon Y) (η : MuInvariantMeasure Γ μ) :
    IsStrongMarkovMeasure Γ hΓ μ η =
      (∃ hη : HasContinuousDisintegration Γ μ η,
        ∀ (t : ℝ) (x : μ.toMeasure.support),
          fiberMarkovOp Γ hΓ t x.1 ((continuousDisintegrationMap Γ μ ⟨η, hη⟩ t).1 x)
            (continuousDisintegrationMap_evalAt_compl_null ⟨η, hη⟩ t x) =
            (continuousDisintegrationMap Γ μ ⟨η, hη⟩ t).1 x) := by rfl

/-- Every strong Markov measure belongs to `𝒴_μ` (`HasContinuousDisintegration`). -/
theorem IsStrongMarkovMeasure.hasContinuousDisintegration {Γ : AdmissiblePathSpace Y}
    {hΓ : Γ.IsGluingClosed} {μ : VagueRadon Y} {η : MuInvariantMeasure Γ μ}
    (h : IsStrongMarkovMeasure Γ hΓ μ η) : HasContinuousDisintegration Γ μ η := by
  exact h.1

/-- Fiberwise fixed-point equation for `IsStrongMarkovMeasure`. -/
theorem IsStrongMarkovMeasure.fiberMarkovOp_eq {Γ : AdmissiblePathSpace Y}
    {hΓ : Γ.IsGluingClosed} {μ : VagueRadon Y} {η : MuInvariantMeasure Γ μ}
    (h : IsStrongMarkovMeasure Γ hΓ μ η) (t : ℝ) (x : μ.toMeasure.support) :
    fiberMarkovOp Γ hΓ t x.1
      ((continuousDisintegrationMap Γ μ ⟨η, h.hasContinuousDisintegration⟩ t).1 x)
      (continuousDisintegrationMap_evalAt_compl_null ⟨η, h.hasContinuousDisintegration⟩ t x) =
      (continuousDisintegrationMap Γ μ ⟨η, h.hasContinuousDisintegration⟩ t).1 x := by
  exact h.2 t x

/-- Every strong Markov measure satisfies the global Markov property `IsMarkovMeasure`
(`∀ t, markovOp Γ hΓ μ t η = η`). -/
theorem IsStrongMarkovMeasure.isMarkovMeasure {Γ : AdmissiblePathSpace Y}
    {hΓ : Γ.IsGluingClosed} {μ : VagueRadon Y} {η : MuInvariantMeasure Γ μ}
    (h : IsStrongMarkovMeasure Γ hΓ μ η) : IsMarkovMeasure Γ hΓ μ η := by
  intro t
  by_cases hne : Nonempty Γ
  · obtain ⟨κ, hκ, hκ_supp⟩ :=
      exists_isRadonDisintegration_of_canonicalInjection_eq_disintegrationAt
        (canonicalInjection_continuousDisintegrationMap_apply Γ μ
          ⟨η, h.hasContinuousDisintegration⟩ t)
    refine MuInvariantMeasure.ext ?_; ext B hB
    rw [markovOp_apply_eq_lintegral hΓ t η hκ hB, ← hκ.lintegral_apply_eq hB]
    refine lintegral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp Measure.measure_compl_support] with y hyc
    have hy : y ∈ μ.toMeasure.support := not_not.mp hyc
    have hfix := congrArg VagueProb.toMeasure (h.fiberMarkovOp_eq t ⟨y, hy⟩)
    rw [toMeasure_fiberMarkovOp] at hfix
    rw [hκ_supp ⟨y, hy⟩, hfix]
  · have _ : IsEmpty Γ := not_nonempty_iff.mp hne
    exact MuInvariantMeasure.ext
      ((Measure.eq_zero_of_isEmpty _).trans (Measure.eq_zero_of_isEmpty _).symm)

/-- `IsStrongMarkovMeasure Γ hΓ μ η` is equivalent to the conjunction of `IsMarkovMeasure Γ hΓ μ η`
with existence of a continuous disintegration family whose fibers are fixed by `fiberMarkovOp`. -/
theorem isStrongMarkovMeasure_iff_markov_and_continuous {Γ : AdmissiblePathSpace Y}
    {hΓ : Γ.IsGluingClosed} {μ : VagueRadon Y} {η : MuInvariantMeasure Γ μ} :
    IsStrongMarkovMeasure Γ hΓ μ η ↔
      IsMarkovMeasure Γ hΓ μ η ∧
        ∃ (ν : ℝ → ContinuousDisintegration Γ μ),
          Continuous ν ∧
          (∀ t : ℝ, canonicalInjection Γ μ (ν t) = disintegrationAt Γ μ t η) ∧
          ∀ (t : ℝ) (x : μ.toMeasure.support),
            ∃ hx : ((ν t).1 x).toMeasure (Γ.evalAt t ⁻¹' {x.1})ᶜ = 0,
              fiberMarkovOp Γ hΓ t x.1 ((ν t).1 x) hx = (ν t).1 x := by
  refine ⟨fun h ↦ ⟨h.isMarkovMeasure,
    continuousDisintegrationMap Γ μ ⟨η, h.hasContinuousDisintegration⟩,
    (continuousDisintegrationMap Γ μ ⟨η, h.hasContinuousDisintegration⟩).continuous,
    canonicalInjection_continuousDisintegrationMap_apply Γ μ ⟨η, h.hasContinuousDisintegration⟩,
    fun t x ↦ ⟨continuousDisintegrationMap_evalAt_compl_null ⟨η, h.hasContinuousDisintegration⟩ t x,
      h.fiberMarkovOp_eq t x⟩⟩, ?_⟩
  rintro ⟨-, ν, hcont, hcan, hfix⟩
  have hη : HasContinuousDisintegration Γ μ η :=
    hasContinuousDisintegration_iff.mpr ⟨ν, hcan, hcont⟩
  refine ⟨hη, fun t x ↦ ?_⟩
  have hν_eq : ν t = continuousDisintegrationMap Γ μ ⟨η, hη⟩ t :=
    eq_continuousDisintegrationMap_apply_of_canonicalInjection_eq (hcan t)
  obtain ⟨hx, hfx⟩ := hfix t x
  exact (fiberMarkovOp_congr hΓ rfl rfl (by rw [hν_eq]) _ hx).trans (by rw [hfx, hν_eq])

/-- Markov regularity of a `μ`-invariant Radon path measure `η`: for every compact `I ⊆ ℝ` there
exists a compact `K ⊆ ContinuousDisintegration Γ μ` such that for every finite set `F : Finset ℝ`
and every `t ∈ I`, the disintegration of `markovOpFinset Γ hΓ μ F η` at time `t` admits a
representative in `K`. -/
def IsMarkovRegular (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (μ : VagueRadon Y)
    (η : MuInvariantMeasure Γ μ) : Prop :=
  ∀ I : Set ℝ, IsCompact I → ∃ K : Set (ContinuousDisintegration Γ μ), IsCompact K ∧
    ∀ (F : Finset ℝ), ∀ t ∈ I,
      disintegrationAt Γ μ t (markovOpFinset Γ hΓ μ F η) ∈ canonicalInjection Γ μ '' K

/-- Definitional unfolding of `IsMarkovRegular`. -/
theorem isMarkovRegular_def (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (μ : VagueRadon Y) (η : MuInvariantMeasure Γ μ) :
    IsMarkovRegular Γ hΓ μ η =
      (∀ I : Set ℝ, IsCompact I → ∃ K : Set (ContinuousDisintegration Γ μ), IsCompact K ∧
        ∀ (F : Finset ℝ), ∀ t ∈ I,
          disintegrationAt Γ μ t (markovOpFinset Γ hΓ μ F η) ∈
            canonicalInjection Γ μ '' K) := by rfl

/-- A subset ordering `(D_n)_{n ∈ ℕ}` of a subset `D ⊆ ℝ`: `D_0` is a singleton, `D_n ⊆ D_{n + 1}`
with singleton increment `D_{n + 1} \ D_n` for every `n`, and `⋃ n, D_n = D`. -/
def IsSubsetOrdering (D : Set ℝ) (Dseq : ℕ → Finset ℝ) : Prop :=
  (Dseq 0).card = 1 ∧
    (∀ n : ℕ, Dseq n ⊆ Dseq (n + 1) ∧ (Dseq (n + 1) \ Dseq n).card = 1) ∧
    (⋃ n : ℕ, (Dseq n : Set ℝ)) = D

/-- Definitional unfolding of `IsSubsetOrdering`. -/
theorem isSubsetOrdering_def (D : Set ℝ) (Dseq : ℕ → Finset ℝ) :
    IsSubsetOrdering D Dseq =
      ((Dseq 0).card = 1 ∧
        (∀ n : ℕ, Dseq n ⊆ Dseq (n + 1) ∧ (Dseq (n + 1) \ Dseq n).card = 1) ∧
        (⋃ n : ℕ, (Dseq n : Set ℝ)) = D) := by rfl

/-- Monotonicity of a subset ordering `Dseq`. -/
theorem IsSubsetOrdering.monotone {D : Set ℝ} {Dseq : ℕ → Finset ℝ}
    (h : IsSubsetOrdering D Dseq) : Monotone Dseq :=
  monotone_nat_of_le_succ fun n ↦ (h.2.1 n).1

/-- Every term `Dseq n` of a subset ordering of `D` is contained in `D`. -/
theorem IsSubsetOrdering.subset {D : Set ℝ} {Dseq : ℕ → Finset ℝ}
    (h : IsSubsetOrdering D Dseq) (n : ℕ) : (Dseq n : Set ℝ) ⊆ D :=
  h.2.2 ▸ subset_iUnion (fun k ↦ (Dseq k : Set ℝ)) n

/-- Exact cardinality `(Dseq n).card = n + 1` of the `n`-th finite set in a subset ordering. -/
theorem IsSubsetOrdering.card_eq {D : Set ℝ} {Dseq : ℕ → Finset ℝ}
    (h : IsSubsetOrdering D Dseq) (n : ℕ) : (Dseq n).card = n + 1 := by
  classical
  induction n with
  | zero => exact h.1
  | succ k ih =>
    have hsub := (h.2.1 k).1
    have hsdiff := (h.2.1 k).2
    have hunion : Dseq k ∪ (Dseq (k + 1) \ Dseq k) = Dseq (k + 1) :=
      Finset.union_sdiff_of_subset hsub
    rw [← hunion, Finset.card_union_of_disjoint Finset.disjoint_sdiff, ih, hsdiff]

/-- The Markov `D`-hull `𝔐_D(η)` of a `μ`-invariant Radon path measure `η`, consisting of all
vague cluster points in `MuInvariantMeasure Γ μ` of sequences `n ↦ markovOpFinset Γ hΓ μ (Dseq n) η`
as `Dseq` ranges over subset orderings of `D`. -/
def markovDHull (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (μ : VagueRadon Y)
    (D : Set ℝ) (η : MuInvariantMeasure Γ μ) : Set (MuInvariantMeasure Γ μ) :=
  {ηBar | ∃ Dseq : ℕ → Finset ℝ, IsSubsetOrdering D Dseq ∧
    MapClusterPt ηBar atTop (fun n ↦ markovOpFinset Γ hΓ μ (Dseq n) η)}

/-- Definitional unfolding of `markovDHull`. -/
theorem markovDHull_def (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (μ : VagueRadon Y)
    (D : Set ℝ) (η : MuInvariantMeasure Γ μ) :
    markovDHull Γ hΓ μ D η =
      {ηBar | ∃ Dseq : ℕ → Finset ℝ, IsSubsetOrdering D Dseq ∧
        MapClusterPt ηBar atTop (fun n ↦ markovOpFinset Γ hΓ μ (Dseq n) η)} := by rfl

/-- Membership characterization for `markovDHull`. -/
@[simp] theorem mem_markovDHull_iff {Γ : AdmissiblePathSpace Y} {hΓ : Γ.IsGluingClosed}
    {μ : VagueRadon Y} {D : Set ℝ} {η ηBar : MuInvariantMeasure Γ μ} :
    ηBar ∈ markovDHull Γ hΓ μ D η ↔
      ∃ Dseq : ℕ → Finset ℝ, IsSubsetOrdering D Dseq ∧
        MapClusterPt ηBar atTop (fun n ↦ markovOpFinset Γ hΓ μ (Dseq n) η) := by rfl

/-- The Markov hull `𝔐(η)` of a `μ`-invariant Radon path measure `η`, defined as the union of
`markovDHull Γ hΓ μ D η` over all countable dense subsets `D ⊆ ℝ`. -/
def markovHull (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (μ : VagueRadon Y)
    (η : MuInvariantMeasure Γ μ) : Set (MuInvariantMeasure Γ μ) :=
  ⋃ (D : Set ℝ) (_ : D.Countable ∧ Dense D), markovDHull Γ hΓ μ D η

/-- Definitional unfolding of `markovHull`. -/
theorem markovHull_def (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (μ : VagueRadon Y)
    (η : MuInvariantMeasure Γ μ) :
    markovHull Γ hΓ μ η =
      ⋃ (D : Set ℝ) (_ : D.Countable ∧ Dense D), markovDHull Γ hΓ μ D η := by rfl

/-- Membership characterization for `markovHull`. -/
@[simp] theorem mem_markovHull_iff {Γ : AdmissiblePathSpace Y} {hΓ : Γ.IsGluingClosed}
    {μ : VagueRadon Y} {η ηBar : MuInvariantMeasure Γ μ} :
    ηBar ∈ markovHull Γ hΓ μ η ↔
      ∃ D : Set ℝ, (D.Countable ∧ Dense D) ∧ ηBar ∈ markovDHull Γ hΓ μ D η := by
  simp [markovHull]

end StrongMarkovAndHullDefs

end Papers.arxiv_2605_29036
