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

public import Mathlib.Topology.Algebra.Constructions
public import Papers.arxiv_2605_29036.ContinuousDisintegrationMap
public import Papers.arxiv_2605_29036.TranslationDisintegration

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Markov Regularity of Translation-Invariant Path Measures

Formalization of Section 7.3 and Theorem 1.4 of Jules Pitcho,
*On the existence of Markovian measures on continuous paths* (`arXiv:2605.29036v2`), proved under
standard Lean axioms: left- or right-translation-invariant `μ`-invariant Radon path measures on a
gluing-closed admissible path space `Γ` over a locally compact second-countable Hausdorff
topological group `Y` with left (or right) Haar measure `μ` satisfy `IsMarkovRegular Γ hΓ μ η`,
with target-space homeomorphism transport and additive specializations (`lipschitzPathSpace L`).

## Main declarations

- `isMarkovRegular_of_isLeftInvariantMeasure`, `isMarkovRegular_of_isRightInvariantMeasure`,
  `isMarkovRegular_of_left_or_right_invariant`.
- Target-space transport (`e : Y ≃ₜ Y'`): `AdmissiblePathSpace.mapHomeomorph`,
  `pathMapHomeomorph`, `VagueRadon.mapHomeomorph`, `VagueProb.mapUniformEquiv`,
  `VagueProb.mapHomeomorph`, `MuInvariantMeasure.mapHomeomorph`,
  `ContinuousDisintegration.mapHomeomorph`, `markovOp_mapHomeomorph`,
  `markovOpFinset_mapHomeomorph`, `isMarkovRegular_mapHomeomorph_iff`.
- Additive specializations: `isMarkovRegular_of_isAddLeftInvariantMeasure`,
  `isMarkovRegular_of_isAddRightInvariantMeasure`, `isMarkovRegular_lipschitzPathSpace`.

## Formalization Notes

- `markov_measure_v4.tex` lines 381–384 and 2306–2311 assume transitivity of `Y` on `Γ` while
  citing `L`-Lipschitz paths on `ℝ^d` (`L > 0`); only setwise invariance is needed.
- Definition `\label{def_markov_regular}` (lines 2104–2106) omits `∀ t ∈ I` from line 375; Step 2
  of `\label{them_main_transl_inv}` (lines 2442–2443) proves the full `∀ t ∈ I` condition.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_29036

open MeasureTheory ProbabilityTheory Filter Function Set TopologicalSpace Topology
  CompactlySupportedContinuousMap
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported Uniformity

/-! ### 1. Left-Invariant Case of Markov Regularity -/

section LeftInvariantRegularity
variable {Y : Type*} [TopologicalSpace Y] [Group Y] [IsTopologicalGroup Y] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
/-- Every left-translation-invariant `η ∈ ℳ_μ(Γ)` on a gluing-closed, left-invariant admissible
path space `Γ` with respect to a left Haar measure `μ` on `Y` is Markov regular. -/
theorem isMarkovRegular_of_isLeftInvariantMeasure (Γ : AdmissiblePathSpace Y)
    (hΓ : Γ.IsGluingClosed) (hΓ_inv : Γ.IsLeftInvariant) (μ : VagueRadon Y)
    [Measure.IsHaarMeasure μ.toMeasure] {η : MuInvariantMeasure Γ μ}
    (hη : IsLeftInvariantMeasure Γ hΓ_inv μ η) : IsMarkovRegular Γ hΓ μ η := by
  rw [isMarkovRegular_def]; intro I hI
  refine ⟨closure (leftInvariantDisintegrationSet Γ hΓ_inv μ I),
    isCompact_closure_leftInvariantDisintegrationSet Γ hΓ_inv μ hI, fun F t ht ↦ ?_⟩
  obtain ⟨ν, hν_mem, hν_eq⟩ := exists_mem_leftInvariantDisintegrationSet hΓ_inv ht
    (isLeftInvariantMeasure_markovOpFinset Γ hΓ hΓ_inv μ F hη)
  exact ⟨ν, subset_closure hν_mem, hν_eq⟩
end LeftInvariantRegularity

/-! ### 2. Target-Space Homeomorphism Transport (`e : Y ≃ₜ Y'`) -/

section PathSpaceHomeomorphTransport
variable {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']
/-- Pushforward of an admissible path space `Γ ⊆ C(ℝ, Y)` along a homeomorphism `e : Y ≃ₜ Y'`. -/
def AdmissiblePathSpace.mapHomeomorph (Γ : AdmissiblePathSpace Y) (e : Y ≃ₜ Y') :
    AdmissiblePathSpace Y' where
  carrier := ContinuousMap.comp ⟨e, e.continuous⟩ '' Γ.carrier
  isCompact_biUnion_preimage_eval := fun I hI K hK ↦ by
    convert (Γ.isCompact_biUnion_preimage_eval hI (e.isCompact_preimage.mpr hK)).image
      (ContinuousMap.continuous_postcomp ⟨e, e.continuous⟩) using 1
    ext γ'; simp only [mem_ofPred_eq, mem_image, mem_preimage]
    exact ⟨by rintro ⟨⟨γ, hγ, rfl⟩, t, ht, hK'⟩; exact ⟨γ, ⟨hγ, t, ht, hK'⟩, rfl⟩,
      by rintro ⟨γ, ⟨hγ, t, ht, hK'⟩, rfl⟩; exact ⟨⟨γ, hγ, rfl⟩, t, ht, hK'⟩⟩
  timeShift_image_eq := fun h ↦ by
    let Φ : C(ℝ, Y) → C(ℝ, Y') := ContinuousMap.comp ⟨e, e.continuous⟩
    rw [← image_comp, show timeShift h ∘ Φ = Φ ∘ timeShift h from by ext γ s; rfl, image_comp,
      Γ.timeShift_image_eq h]
/-- Membership characterization for `AdmissiblePathSpace.mapHomeomorph`. -/
@[simp] theorem AdmissiblePathSpace.mem_mapHomeomorph_iff {Γ : AdmissiblePathSpace Y}
    {e : Y ≃ₜ Y'} {γ' : C(ℝ, Y')} :
    γ' ∈ Γ.mapHomeomorph e ↔ ∃ γ ∈ Γ, ContinuousMap.comp ⟨e, e.continuous⟩ γ = γ' := by rfl
/-- Membership in `Γ.mapHomeomorph e` via post-composition with `e.symm`. -/
theorem AdmissiblePathSpace.mem_mapHomeomorph_iff_symm {Γ : AdmissiblePathSpace Y} {e : Y ≃ₜ Y'}
    {γ' : C(ℝ, Y')} :
    γ' ∈ Γ.mapHomeomorph e ↔ ContinuousMap.comp ⟨e.symm, e.symm.continuous⟩ γ' ∈ Γ := by
  rw [AdmissiblePathSpace.mem_mapHomeomorph_iff]
  refine ⟨?_, fun h ↦ ⟨_, h, by ext s; simp⟩⟩; rintro ⟨γ, hγ, rfl⟩
  rwa [show ContinuousMap.comp ⟨e.symm, e.symm.continuous⟩
    (ContinuousMap.comp ⟨e, e.continuous⟩ γ) = γ from by ext s; simp]
/-- Induced homeomorphism `Γ ≃ₜ Γ.mapHomeomorph e` on admissible path spaces. -/
def pathMapHomeomorph (Γ : AdmissiblePathSpace Y) (e : Y ≃ₜ Y') : Γ ≃ₜ Γ.mapHomeomorph e where
  toFun γ := ⟨ContinuousMap.comp ⟨e, e.continuous⟩ γ.1, ⟨γ.1, γ.2, rfl⟩⟩
  invFun γ' := ⟨ContinuousMap.comp ⟨e.symm, e.symm.continuous⟩ γ'.1,
    AdmissiblePathSpace.mem_mapHomeomorph_iff_symm.mp γ'.2⟩
  left_inv γ := by ext1; ext s; simp
  right_inv γ' := by ext1; ext s; simp
  continuous_toFun := ((ContinuousMap.continuous_postcomp ⟨e, e.continuous⟩).comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((ContinuousMap.continuous_postcomp ⟨e.symm, e.symm.continuous⟩).comp
    continuous_subtype_val).subtype_mk _
/-- Underlying continuous path of `pathMapHomeomorph Γ e γ`. -/
@[simp] theorem pathMapHomeomorph_coe (Γ : AdmissiblePathSpace Y) (e : Y ≃ₜ Y') (γ : Γ) :
    (pathMapHomeomorph Γ e γ : C(ℝ, Y')) = ContinuousMap.comp ⟨e, e.continuous⟩ γ.1 := by rfl
/-- Underlying continuous path of `(pathMapHomeomorph Γ e).symm γ'`. -/
@[simp] theorem pathMapHomeomorph_symm_coe (Γ : AdmissiblePathSpace Y) (e : Y ≃ₜ Y')
    (γ' : Γ.mapHomeomorph e) : ((pathMapHomeomorph Γ e).symm γ' : C(ℝ, Y)) =
      ContinuousMap.comp ⟨e.symm, e.symm.continuous⟩ γ'.1 := by rfl
/-- Evaluation of `pathMapHomeomorph Γ e γ` at time `t`. -/
theorem evalAt_pathMapHomeomorph (Γ : AdmissiblePathSpace Y) (e : Y ≃ₜ Y') (t : ℝ) (γ : Γ) :
    (Γ.mapHomeomorph e).evalAt t (pathMapHomeomorph Γ e γ) = e (Γ.evalAt t γ) := by rfl
/-- Evaluation of `(pathMapHomeomorph Γ e).symm γ'` at time `t`. -/
theorem evalAt_pathMapHomeomorph_symm (Γ : AdmissiblePathSpace Y) (e : Y ≃ₜ Y') (t : ℝ)
    (γ' : Γ.mapHomeomorph e) :
    Γ.evalAt t ((pathMapHomeomorph Γ e).symm γ') = e.symm ((Γ.mapHomeomorph e).evalAt t γ') := by
  rfl
/-- Gluing closure is preserved under `AdmissiblePathSpace.mapHomeomorph`. -/
theorem AdmissiblePathSpace.IsGluingClosed.mapHomeomorph {Γ : AdmissiblePathSpace Y}
    (hΓ : Γ.IsGluingClosed) (e : Y ≃ₜ Y') : (Γ.mapHomeomorph e).IsGluingClosed := by
  rw [AdmissiblePathSpace.isGluingClosed_iff]; intro γ₁' γ₂' t h'
  let γ₁ : Γ := (pathMapHomeomorph Γ e).symm γ₁'; let γ₂ : Γ := (pathMapHomeomorph Γ e).symm γ₂'
  have h : γ₁.1 t = γ₂.1 t := congrArg e.symm h'
  refine ⟨gluePath t γ₁.1 γ₂.1 h, AdmissiblePathSpace.isGluingClosed_iff.mp hΓ γ₁ γ₂ t h, ?_⟩
  ext s; simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, gluePath_apply]
  split_ifs <;> simp [γ₁, γ₂]
private def mapPathRestriction (Γ : AdmissiblePathSpace Y) (e : Y ≃ₜ Y') (I : Set ℝ)
    (g : PathRestriction Γ I) : PathRestriction (Γ.mapHomeomorph e) I :=
  ⟨(⟨e, e.continuous⟩ : C(Y, Y')).comp g.1, by
    obtain ⟨γ, hγ⟩ := g.2; refine ⟨pathMapHomeomorph Γ e γ, ?_⟩; ext s; simp [← hγ]⟩
private lemma continuous_mapPathRestriction (Γ : AdmissiblePathSpace Y) (e : Y ≃ₜ Y')
    (I : Set ℝ) : Continuous (mapPathRestriction Γ e I) :=
  ((ContinuousMap.continuous_postcomp ⟨e, e.continuous⟩).comp continuous_subtype_val).subtype_mk _
end PathSpaceHomeomorphTransport

section VagueMeasureOneWay
variable {X X' : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X'] [SecondCountableTopology X']
  [MeasurableSpace X'] [BorelSpace X']
omit [T2Space X'] [LocallyCompactSpace X'] [SecondCountableTopology X'] in
private lemma mem_support_map_homeomorph_iff (e : X ≃ₜ X') (μ : Measure X) {x' : X'} :
    x' ∈ (μ.map e).support ↔ e.symm x' ∈ μ.support := by
  simp only [Measure.support_eq_forall_isOpen, mem_ofPred_eq]
  refine ⟨fun h u hx hu ↦ ?_, fun h u' hx' hu' ↦ ?_⟩
  · have hpos := h (e.symm ⁻¹' u) hx (hu.preimage e.symm.continuous)
    rwa [Measure.map_apply e.measurable (hu.preimage e.symm.continuous).measurableSet,
      show e ⁻¹' (e.symm ⁻¹' u) = u from by ext z; simp] at hpos
  · rw [Measure.map_apply e.measurable hu'.measurableSet]
    exact h (e ⁻¹' u') (by simpa using hx') (hu'.preimage e.continuous)
/-- Pushforward of a Radon measure `μ : VagueRadon X` along a homeomorphism `e : X ≃ₜ X'`. -/
def VagueRadon.mapHomeomorph (e : X ≃ₜ X') (μ : VagueRadon X) : VagueRadon X' :=
  have _ : IsFiniteMeasureOnCompacts (μ.toMeasure.map e) := ⟨fun _ hK ↦ by
    rw [Measure.map_apply e.measurable hK.isClosed.measurableSet]
    exact (e.isCompact_preimage.mpr hK).measure_lt_top⟩
  VagueRadon.ofMeasure (μ.toMeasure.map e)
/-- Underlying `Measure` of `VagueRadon.mapHomeomorph e μ`. -/
@[simp] theorem VagueRadon.toMeasure_mapHomeomorph (e : X ≃ₜ X') (μ : VagueRadon X) :
    (VagueRadon.mapHomeomorph e μ).toMeasure = μ.toMeasure.map e := by rfl
private def supportMapHomeomorph (e : X ≃ₜ X') (μ : VagueRadon X) :
    μ.toMeasure.support ≃ₜ (μ.mapHomeomorph e).toMeasure.support where
  toFun x := ⟨e x.1, (mem_support_map_homeomorph_iff e μ.toMeasure).mpr (by simp [x.2])⟩
  invFun x' := ⟨e.symm x'.1, (mem_support_map_homeomorph_iff e μ.toMeasure).mp x'.2⟩
  left_inv x := by ext1; simp
  right_inv x' := by ext1; simp
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
private def vagueProbMap (e : X ≃ₜ X') (ν : VagueProb X) : VagueProb X' :=
  have _ : IsProbabilityMeasure (ν.toMeasure.map e) :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  VagueProb.ofMeasure (ν.toMeasure.map e)
private lemma uniformContinuous_vagueProbMap (e : X ≃ₜ X') :
    UniformContinuous (vagueProbMap e) := by
  intro U hU; obtain ⟨J', α, hα, hJ'⟩ := VagueProb.mem_uniformity_iff.mp hU; classical
  let pull (Φ' : C_c(X', ℝ)) : C_c(X, ℝ) :=
    ⟨Φ'.toContinuousMap.comp ⟨e, e.continuous⟩, Φ'.hasCompactSupport.comp_homeomorph e⟩
  refine Filter.mem_map.mpr (Filter.mem_of_superset
    (VagueProb.mem_uniformity_iff.mpr ⟨J'.image pull, α, hα, Subset.rfl⟩) fun ⟨ν₁, ν₂⟩ h12 ↦
    hJ' fun Φ' hΦ' ↦ ?_)
  have hsm := (ContinuousMapClass.map_continuous Φ').stronglyMeasurable
  dsimp only [Prod.map_apply, vagueProbMap]
  rw [VagueProb.toMeasure_ofMeasure, VagueProb.toMeasure_ofMeasure,
    integral_map e.measurable.aemeasurable hsm.aestronglyMeasurable,
    integral_map e.measurable.aemeasurable hsm.aestronglyMeasurable]
  exact h12 (pull Φ') (Finset.mem_image.mpr ⟨Φ', hΦ', rfl⟩)
end VagueMeasureOneWay

section VagueProbEquiv
variable {X X' : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace X']
  [T2Space X'] [LocallyCompactSpace X'] [SecondCountableTopology X'] [MeasurableSpace X']
  [BorelSpace X']
/-- Uniform equivalence `VagueProb X ≃ᵤ VagueProb X'` induced by a homeomorphism `e : X ≃ₜ X'`. -/
def VagueProb.mapUniformEquiv (e : X ≃ₜ X') : VagueProb X ≃ᵤ VagueProb X' where
  toFun := vagueProbMap e
  invFun := vagueProbMap e.symm
  left_inv ν := VagueProb.ext (by
    simp [vagueProbMap, Measure.map_map e.symm.measurable e.measurable,
      show (e.symm ∘ e : X → X) = id from funext e.left_inv])
  right_inv ν' := VagueProb.ext (by
    simp [vagueProbMap, Measure.map_map e.measurable e.symm.measurable,
      show (e ∘ e.symm : X' → X') = id from funext e.right_inv])
  uniformContinuous_toFun := uniformContinuous_vagueProbMap e
  uniformContinuous_invFun := uniformContinuous_vagueProbMap e.symm
/-- Homeomorphism `VagueProb X ≃ₜ VagueProb X'` induced by a homeomorphism `e : X ≃ₜ X'`. -/
def VagueProb.mapHomeomorph (e : X ≃ₜ X') : VagueProb X ≃ₜ VagueProb X' :=
  (VagueProb.mapUniformEquiv e).toHomeomorph
/-- Underlying `Measure` of `VagueProb.mapHomeomorph e ν`. -/
@[simp] theorem VagueProb.toMeasure_mapHomeomorph (e : X ≃ₜ X') (ν : VagueProb X) :
    (VagueProb.mapHomeomorph e ν).toMeasure = ν.toMeasure.map e := by rfl
/-- Underlying `Measure` of `(VagueProb.mapHomeomorph e).symm ν'`. -/
@[simp] theorem VagueProb.toMeasure_mapHomeomorph_symm (e : X ≃ₜ X') (ν' : VagueProb X') :
    ((VagueProb.mapHomeomorph e).symm ν').toMeasure = ν'.toMeasure.map e.symm := by rfl
end VagueProbEquiv

section DisintegrationOneWay
private lemma map_evalAt_compl_null {Y₁ Y₂ : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    [T2Space Y₂] {Γ₁ : AdmissiblePathSpace Y₁} {Γ₂ : AdmissiblePathSpace Y₂} [MeasurableSpace Γ₁]
    [MeasurableSpace Γ₂] [BorelSpace Γ₂] (e : Y₁ ≃ₜ Y₂) {pe : Γ₁ → Γ₂} (hpe : Measurable pe)
    {t : ℝ} (heval : ∀ γ, Γ₂.evalAt t (pe γ) = e (Γ₁.evalAt t γ)) {ν : Measure Γ₁} {y₂ : Y₂}
    (hν : ν (Γ₁.evalAt t ⁻¹' {e.symm y₂})ᶜ = 0) : (ν.map pe) (Γ₂.evalAt t ⁻¹' {y₂})ᶜ = 0 := by
  rwa [Measure.map_apply hpe ((isClosed_singleton (x := y₂)).preimage
      (Γ₂.continuous_evalAt t)).measurableSet.compl,
    show pe ⁻¹' (Γ₂.evalAt t ⁻¹' {y₂})ᶜ = (Γ₁.evalAt t ⁻¹' {e.symm y₂})ᶜ from by
      ext γ; simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, heval, e.eq_symm_apply]]
private lemma isRadonDisintegration_equiv {Y₁ Y₂ : Type*} [TopologicalSpace Y₁]
    [MeasurableSpace Y₁] [BorelSpace Y₁] [TopologicalSpace Y₂] [T2Space Y₂] [MeasurableSpace Y₂]
    [BorelSpace Y₂] {Γ₁ : AdmissiblePathSpace Y₁} {Γ₂ : AdmissiblePathSpace Y₂}
    [MeasurableSpace Γ₁] [BorelSpace Γ₁] [MeasurableSpace Γ₂] [BorelSpace Γ₂] (e : Y₁ ≃ₜ Y₂)
    (pe : Γ₁ ≃ₜ Γ₂) {t : ℝ} (heval : ∀ γ, Γ₂.evalAt t (pe γ) = e (Γ₁.evalAt t γ))
    {η₁ : Measure Γ₁} {μ₁ : Measure Y₁} {κ : Kernel Y₁ Γ₁}
    (hκ : IsRadonDisintegration (Γ₁.evalAt t) η₁ μ₁ κ) :
    IsRadonDisintegration (Γ₂.evalAt t) (η₁.map pe) (μ₁.map e)
      ((κ.comap e.symm e.symm.measurable).map pe) := by
  have _ := hκ.isMarkovKernel
  refine isRadonDisintegration_iff.mpr
    ⟨Kernel.IsMarkovKernel.map _ pe.measurable, ?_, fun B hB ↦ ?_⟩
  · have hmp : MeasurePreserving e.symm (μ₁.map e) μ₁ := ⟨e.symm.measurable, by
      rw [Measure.map_map e.symm.measurable e.measurable,
        show (e.symm ∘ e : Y₁ → Y₁) = id from funext e.left_inv, Measure.map_id]⟩
    filter_upwards [hmp.quasiMeasurePreserving.ae hκ.ae_fiber_compl_null] with y₂ hy₂
    rw [Kernel.map_apply _ pe.measurable, Kernel.comap_apply]
    exact map_evalAt_compl_null e pe.measurable heval hy₂
  · have hmB := pe.measurable hB
    simp_rw [Kernel.map_apply' _ pe.measurable _ hB, Kernel.comap_apply]
    rw [lintegral_map (f := fun y₂ : Y₂ ↦ κ (e.symm y₂) (pe ⁻¹' B))
      ((Kernel.measurable_coe κ hmB).comp e.symm.measurable) e.measurable]
    simp_rw [e.symm_apply_apply]
    rw [hκ.lintegral_apply_eq hmB, Measure.map_apply pe.measurable hB]
variable {Y Y' : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace Y'] [T2Space Y'] [LocallyCompactSpace Y'] [SecondCountableTopology Y']
  [MeasurableSpace Y'] [BorelSpace Y']
/-- Pushforward of `η : MuInvariantMeasure Γ μ` along a homeomorphism `e : Y ≃ₜ Y'`. -/
def MuInvariantMeasure.mapHomeomorph (Γ : AdmissiblePathSpace Y) (e : Y ≃ₜ Y') (μ : VagueRadon Y)
    (η : MuInvariantMeasure Γ μ) : MuInvariantMeasure (Γ.mapHomeomorph e) (μ.mapHomeomorph e) :=
  ⟨VagueRadon.mapHomeomorph (pathMapHomeomorph Γ e) η.1, fun t ↦ by
    rw [VagueRadon.toMeasure_mapHomeomorph, VagueRadon.toMeasure_mapHomeomorph,
      MuInvariantMeasure.toMeasure_coe, Measure.map_map ((Γ.mapHomeomorph e).measurable_evalAt t)
        (pathMapHomeomorph Γ e).measurable,
      show (Γ.mapHomeomorph e).evalAt t ∘ pathMapHomeomorph Γ e = e ∘ Γ.evalAt t from rfl,
      ← Measure.map_map e.measurable (Γ.measurable_evalAt t), η.map_evalAt t]⟩
/-- Underlying `Measure` of `MuInvariantMeasure.mapHomeomorph Γ e μ η`. -/
@[simp] theorem MuInvariantMeasure.toMeasure_mapHomeomorph (Γ : AdmissiblePathSpace Y)
    (e : Y ≃ₜ Y') (μ : VagueRadon Y) (η : MuInvariantMeasure Γ μ) :
    (MuInvariantMeasure.mapHomeomorph Γ e μ η).toMeasure =
      η.toMeasure.map (pathMapHomeomorph Γ e) := by rfl
private lemma map_intertwine_pathMapHomeomorph (Γ : AdmissiblePathSpace Y) (e : Y ≃ₜ Y')
    (μ : VagueRadon Y) (η : MuInvariantMeasure Γ μ) {f₁ : Γ → Γ}
    {f₂ : Γ.mapHomeomorph e → Γ.mapHomeomorph e} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hcomm : f₂ ∘ pathMapHomeomorph Γ e = pathMapHomeomorph Γ e ∘ f₁)
    (hη : η.toMeasure.map f₁ = η.toMeasure) :
    (MuInvariantMeasure.mapHomeomorph Γ e μ η).toMeasure.map f₂ =
      (MuInvariantMeasure.mapHomeomorph Γ e μ η).toMeasure := by
  rw [MuInvariantMeasure.toMeasure_mapHomeomorph,
    Measure.map_map hf₂ (pathMapHomeomorph Γ e).measurable, hcomm,
    ← Measure.map_map (pathMapHomeomorph Γ e).measurable hf₁, hη]
/-- Pushforward of `IsRadonDisintegration` along a target-space homeomorphism `e : Y ≃ₜ Y'`. -/
theorem isRadonDisintegration_mapHomeomorph {Γ : AdmissiblePathSpace Y} (e : Y ≃ₜ Y')
    {μ : VagueRadon Y} {t : ℝ} {η : MuInvariantMeasure Γ μ} {κ : Kernel Y Γ}
    (hκ : IsRadonDisintegration (Γ.evalAt t) η.toMeasure μ.toMeasure κ) :
    IsRadonDisintegration ((Γ.mapHomeomorph e).evalAt t)
      (MuInvariantMeasure.mapHomeomorph Γ e μ η).toMeasure (μ.mapHomeomorph e).toMeasure
      ((κ.comap e.symm e.symm.measurable).map (pathMapHomeomorph Γ e)) :=
  isRadonDisintegration_equiv e (pathMapHomeomorph Γ e) (evalAt_pathMapHomeomorph Γ e t) hκ
end DisintegrationOneWay

section DisintegrationAndMarkovOpTransport
variable {Y Y' : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace Y']
  [T2Space Y'] [LocallyCompactSpace Y'] [SecondCountableTopology Y'] [MeasurableSpace Y']
  [BorelSpace Y']
omit [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Y'] [BorelSpace Y'] in
private lemma markovTensorAt_mapHomeomorph {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed)
    (e : Y ≃ₜ Y') (t : ℝ) {x : Y} {ν : Measure Γ} [IsProbabilityMeasure ν]
    (hν : ν (Γ.evalAt t ⁻¹' {x})ᶜ = 0) :
    markovTensorAt (Γ.mapHomeomorph e) t
      ((ν.map (pathMapHomeomorph Γ e)).map (restrictTo (Γ.mapHomeomorph e) (Iic t)))
      ((ν.map (pathMapHomeomorph Γ e)).map (restrictTo (Γ.mapHomeomorph e) (Ici t))) =
      (markovTensorAt Γ t (ν.map (restrictTo Γ (Iic t)))
        (ν.map (restrictTo Γ (Ici t)))).map (pathMapHomeomorph Γ e) := by
  have hmap (I : Set ℝ) :
      (ν.map (pathMapHomeomorph Γ e)).map (restrictTo (Γ.mapHomeomorph e) I) =
        (ν.map (restrictTo Γ I)).map (mapPathRestriction Γ e I) := by
    rw [Measure.map_map (measurable_restrictTo _ I) (pathMapHomeomorph Γ e).measurable,
      show restrictTo (Γ.mapHomeomorph e) I ∘ pathMapHomeomorph Γ e =
        mapPathRestriction Γ e I ∘ restrictTo Γ I from by ext γ s; rfl,
      ← Measure.map_map (continuous_mapPathRestriction Γ e I).measurable
        (measurable_restrictTo Γ I)]
  rw [hmap (Iic t), hmap (Ici t), markovTensorAt_def, markovTensorAt_def]
  exact tensorThrough_map_map (injective_splitAt Γ t) (comap_splitAt_eq Γ t)
    (comap_splitAt_eq (Γ.mapHomeomorph e) t)
    (continuous_mapPathRestriction Γ e (Iic t)).measurable
    (continuous_mapPathRestriction Γ e (Ici t)).measurable
    (pathMapHomeomorph Γ e).measurable (by ext γ s <;> rfl) _ _
    (markovTensorAt_hsupp hΓ t (map_restrictTo_fiber_null le_rfl hν)
      (map_restrictTo_fiber_null le_rfl hν))
/-- Homeomorphism between continuous disintegration spaces `ContinuousDisintegration Γ μ` and
`ContinuousDisintegration (Γ.mapHomeomorph e) (μ.mapHomeomorph e)` induced by `e : Y ≃ₜ Y'`. -/
def ContinuousDisintegration.mapHomeomorph (Γ : AdmissiblePathSpace Y) (e : Y ≃ₜ Y')
    (μ : VagueRadon Y) : ContinuousDisintegration Γ μ ≃ₜ
      ContinuousDisintegration (Γ.mapHomeomorph e) (μ.mapHomeomorph e) :=
  let pe := pathMapHomeomorph Γ e
  let pMap := VagueProb.mapHomeomorph pe
  let sMap := supportMapHomeomorph e μ
  { toFun := fun ν ↦
      ⟨(⟨pMap, pMap.continuous⟩ : C(_, _)).comp (ν.1.comp ⟨sMap.symm, sMap.symm.continuous⟩),
        let ⟨t, hν⟩ := ν.2; ⟨t, fun x' ↦ by
          dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
          rw [VagueProb.toMeasure_mapHomeomorph]
          exact map_evalAt_compl_null e pe.measurable (evalAt_pathMapHomeomorph Γ e t)
            (hν (sMap.symm x'))⟩⟩
    invFun := fun ν' ↦
      ⟨(⟨pMap.symm, pMap.symm.continuous⟩ : C(_, _)).comp (ν'.1.comp ⟨sMap, sMap.continuous⟩),
        let ⟨t, hν'⟩ := ν'.2; ⟨t, fun x ↦ by
          dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
          rw [VagueProb.toMeasure_mapHomeomorph_symm]
          exact map_evalAt_compl_null e.symm pe.symm.measurable
            (evalAt_pathMapHomeomorph_symm Γ e t) (hν' (sMap x))⟩⟩
    left_inv := fun ν ↦ Subtype.ext (ContinuousMap.ext fun x ↦ by simp [pMap, sMap])
    right_inv := fun ν' ↦ Subtype.ext (ContinuousMap.ext fun x' ↦ by simp [pMap, sMap])
    continuous_toFun := (((ContinuousMap.continuous_postcomp ⟨pMap, pMap.continuous⟩).comp
      (ContinuousMap.continuous_precomp ⟨sMap.symm, sMap.symm.continuous⟩)).comp
      continuous_subtype_val).subtype_mk _
    continuous_invFun :=
      (((ContinuousMap.continuous_postcomp ⟨pMap.symm, pMap.symm.continuous⟩).comp
        (ContinuousMap.continuous_precomp ⟨sMap, sMap.continuous⟩)).comp
        continuous_subtype_val).subtype_mk _ }
/-- Equivariance of `disintegrationAt` with `ContinuousDisintegration.mapHomeomorph` and
`MuInvariantMeasure.mapHomeomorph`. -/
theorem canonicalInjection_mapHomeomorph_eq_disintegrationAt_iff (Γ : AdmissiblePathSpace Y)
    (e : Y ≃ₜ Y') (μ : VagueRadon Y) (t : ℝ) (η : MuInvariantMeasure Γ μ)
    (ν : ContinuousDisintegration Γ μ) :
    canonicalInjection (Γ.mapHomeomorph e) (μ.mapHomeomorph e)
      (ContinuousDisintegration.mapHomeomorph Γ e μ ν) =
      disintegrationAt (Γ.mapHomeomorph e) (μ.mapHomeomorph e) t
        (MuInvariantMeasure.mapHomeomorph Γ e μ η) ↔
      canonicalInjection Γ μ ν = disintegrationAt Γ μ t η := by
  by_cases hne : Nonempty μ.toMeasure.support
  · let x₀ : μ.toMeasure.support := Classical.choice hne
    have _ : Nonempty Γ := ⟨(η.nonempty_fiber_of_mem_support t x₀.2).1.some⟩
    have _ : Nonempty (Γ.mapHomeomorph e) := (pathMapHomeomorph Γ e).symm.nonempty
    let pe := pathMapHomeomorph Γ e
    refine ⟨fun h' ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨κ', hκ', hκ'_supp⟩ :=
        exists_isRadonDisintegration_of_canonicalInjection_eq_disintegrationAt h'
      have hκ : IsRadonDisintegration (Γ.evalAt t) η.toMeasure μ.toMeasure
          ((κ'.comap e.symm.symm e.symm.symm.measurable).map pe.symm) := by
        have hdis := isRadonDisintegration_equiv e.symm pe.symm
          (evalAt_pathMapHomeomorph_symm Γ e t) hκ'
        rwa [VagueRadon.toMeasure_mapHomeomorph, MuInvariantMeasure.toMeasure_mapHomeomorph,
          Measure.map_map e.symm.measurable e.measurable,
          show (e.symm ∘ e : Y → Y) = id from funext e.left_inv, Measure.map_id,
          Measure.map_map pe.symm.measurable pe.measurable,
          show (pe.symm ∘ pe : Γ → Γ) = id from funext pe.left_inv, Measure.map_id] at hdis
      refine (disintegrationAt_eq_of_isRadonDisintegration hκ
        (Eventually.of_forall fun x ↦ ?_)).symm
      rw [ContinuousDisintegration.toRawDisintegration_apply,
        Kernel.map_apply _ pe.symm.measurable, Kernel.comap_apply]
      have hx' := hκ'_supp (supportMapHomeomorph e μ x)
      have hval : ((ContinuousDisintegration.mapHomeomorph Γ e μ ν).1
            (supportMapHomeomorph e μ x)).toMeasure = (ν.1 x).toMeasure.map pe := by
        simp [ContinuousDisintegration.mapHomeomorph, supportMapHomeomorph, pe]
      change (ν.1 x).toMeasure = (κ' (e x.1)).map pe.symm
      rw [show κ' (e x.1) = _ from hx', hval, Measure.map_map pe.symm.measurable pe.measurable,
        show (pe.symm ∘ pe : Γ → Γ) = id from funext pe.left_inv, Measure.map_id]
    · obtain ⟨κ, hκ, hκ_supp⟩ :=
        exists_isRadonDisintegration_of_canonicalInjection_eq_disintegrationAt h
      refine (disintegrationAt_eq_of_isRadonDisintegration
        (isRadonDisintegration_mapHomeomorph e hκ) (Eventually.of_forall fun x' ↦ ?_)).symm
      rw [ContinuousDisintegration.toRawDisintegration_apply,
        Kernel.map_apply _ pe.measurable, Kernel.comap_apply,
        show κ (e.symm x'.1) = (ν.1 ((supportMapHomeomorph e μ).symm x')).toMeasure from
          hκ_supp ((supportMapHomeomorph e μ).symm x')]; rfl
  · have _ : IsEmpty μ.toMeasure.support := not_nonempty_iff.mp hne
    have _ : IsEmpty (μ.mapHomeomorph e).toMeasure.support :=
      (supportMapHomeomorph e μ).symm.isEmpty
    have _ : Subsingleton (DisintegrationClass Γ μ) :=
      ⟨Quotient.ind₂ fun _ _ ↦ congrArg Quotient.mk'' (RawDisintegration.ext isEmptyElim)⟩
    have _ : Subsingleton (DisintegrationClass (Γ.mapHomeomorph e) (μ.mapHomeomorph e)) :=
      ⟨Quotient.ind₂ fun _ _ ↦ congrArg Quotient.mk'' (RawDisintegration.ext isEmptyElim)⟩
    exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
/-- Equivariance of single-time Markovianisation `markovOp` under target-space homeomorphisms. -/
theorem markovOp_mapHomeomorph (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (e : Y ≃ₜ Y')
    (μ : VagueRadon Y) (t : ℝ) (η : MuInvariantMeasure Γ μ) :
    markovOp (Γ.mapHomeomorph e) (hΓ.mapHomeomorph e) (μ.mapHomeomorph e) t
      (MuInvariantMeasure.mapHomeomorph Γ e μ η) =
      MuInvariantMeasure.mapHomeomorph Γ e μ (markovOp Γ hΓ μ t η) := by
  let pe := pathMapHomeomorph Γ e
  by_cases hne : Nonempty Γ
  · obtain ⟨κ, hκ⟩ := exists_isRadonDisintegration (Γ.measurable_evalAt t) (η.map_evalAt t)
    have _ := hκ.isMarkovKernel; have hκ' := isRadonDisintegration_mapHomeomorph e hκ
    have _ := hκ'.isMarkovKernel; let κ' := (κ.comap e.symm e.symm.measurable).map pe
    refine MuInvariantMeasure.ext ?_; ext B' hB'
    rw [markovOp_toMeasure_eq (hΓ.mapHomeomorph e) t _ hκ',
      Measure.bind_apply hB' (markovTensorKernel (Γ.mapHomeomorph e) t κ').aemeasurable,
      VagueRadon.toMeasure_mapHomeomorph,
      lintegral_map (Kernel.measurable_coe _ hB') e.measurable,
      MuInvariantMeasure.toMeasure_mapHomeomorph, Measure.map_apply pe.measurable hB',
      markovOp_apply_eq_lintegral hΓ t η hκ (pe.measurable hB')]
    refine lintegral_congr_ae ?_; filter_upwards [hκ.ae_fiber_compl_null] with y hy
    have hκ'y : κ' (e y) = (κ y).map pe := by
      simp [κ', Kernel.map_apply _ pe.measurable, Kernel.comap_apply]
    have hy' : κ' (e y) ((Γ.mapHomeomorph e).evalAt t ⁻¹' {e y})ᶜ = 0 := hκ'y ▸
      map_evalAt_compl_null e pe.measurable (evalAt_pathMapHomeomorph Γ e t) (by simpa using hy)
    rw [markovTensorKernel_apply_eq (hΓ.mapHomeomorph e) t κ' hy', hκ'y,
      markovTensorAt_mapHomeomorph hΓ e t hy, Measure.map_apply pe.measurable hB']
  · have _ : IsEmpty Γ := not_nonempty_iff.mp hne
    have _ : IsEmpty (Γ.mapHomeomorph e) := pe.symm.isEmpty
    exact MuInvariantMeasure.ext
      ((Measure.eq_zero_of_isEmpty _).trans (Measure.eq_zero_of_isEmpty _).symm)
/-- Equivariance of multi-time Markovianisation `markovOpFinset` under target-space
homeomorphisms. -/
theorem markovOpFinset_mapHomeomorph (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (e : Y ≃ₜ Y') (μ : VagueRadon Y) (F : Finset ℝ) (η : MuInvariantMeasure Γ μ) :
    markovOpFinset (Γ.mapHomeomorph e) (hΓ.mapHomeomorph e) (μ.mapHomeomorph e) F
      (MuInvariantMeasure.mapHomeomorph Γ e μ η) =
      MuInvariantMeasure.mapHomeomorph Γ e μ (markovOpFinset Γ hΓ μ F η) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert t F _ ih =>
    rw [markovOpFinset_insert, markovOpFinset_insert, ih, markovOp_mapHomeomorph]
/-- Invariance of `IsMarkovRegular` under target-space transport along `e : Y ≃ₜ Y'`. -/
theorem isMarkovRegular_mapHomeomorph_iff (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (e : Y ≃ₜ Y') (μ : VagueRadon Y) (η : MuInvariantMeasure Γ μ) :
    IsMarkovRegular (Γ.mapHomeomorph e) (hΓ.mapHomeomorph e) (μ.mapHomeomorph e)
      (MuInvariantMeasure.mapHomeomorph Γ e μ η) ↔ IsMarkovRegular Γ hΓ μ η := by
  rw [isMarkovRegular_def, isMarkovRegular_def]
  let cHomeo := ContinuousDisintegration.mapHomeomorph Γ e μ
  refine ⟨fun hReg' I hI ↦ ?_, fun hReg I hI ↦ ?_⟩
  · obtain ⟨K', hK', hmem'⟩ := hReg' I hI
    refine ⟨cHomeo.symm '' K', hK'.image cHomeo.symm.continuous, fun F t ht ↦ ?_⟩
    obtain ⟨ν', hν'K', hν'_eq⟩ := hmem' F t ht
    refine ⟨cHomeo.symm ν', ⟨ν', hν'K', rfl⟩,
      (canonicalInjection_mapHomeomorph_eq_disintegrationAt_iff Γ e μ t _ _).mp ?_⟩
    change canonicalInjection (Γ.mapHomeomorph e) _ (cHomeo (cHomeo.symm ν')) = _
    rw [cHomeo.apply_symm_apply, ← markovOpFinset_mapHomeomorph Γ hΓ, hν'_eq]
  · obtain ⟨K, hK, hmem⟩ := hReg I hI
    refine ⟨cHomeo '' K, hK.image cHomeo.continuous, fun F t ht ↦ ?_⟩
    obtain ⟨ν, hνK, hν_eq⟩ := hmem F t ht
    refine ⟨cHomeo ν, ⟨ν, hνK, rfl⟩, ?_⟩; rw [markovOpFinset_mapHomeomorph Γ hΓ]
    exact (canonicalInjection_mapHomeomorph_eq_disintegrationAt_iff Γ e μ t _ ν).mpr hν_eq
/-- Pulling back `IsMarkovRegular` from `Γ.mapHomeomorph e` along `e : Y ≃ₜ Y'`. -/
theorem IsMarkovRegular.of_mapHomeomorph {Γ : AdmissiblePathSpace Y} {hΓ : Γ.IsGluingClosed}
    {e : Y ≃ₜ Y'} {μ : VagueRadon Y} {η : MuInvariantMeasure Γ μ}
    (h : IsMarkovRegular (Γ.mapHomeomorph e) (hΓ.mapHomeomorph e) (μ.mapHomeomorph e)
      (MuInvariantMeasure.mapHomeomorph Γ e μ η)) : IsMarkovRegular Γ hΓ μ η :=
  (isMarkovRegular_mapHomeomorph_iff Γ hΓ e μ η).mp h
end DisintegrationAndMarkovOpTransport

/-! ### 3. Right-Invariant Case and Unified Markov Regularity -/

section RightInvariantAndUnified
private lemma borelSpace_of_map_homeomorph {X X' : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] [mX : MeasurableSpace X] [BorelSpace X] {mX' : MeasurableSpace X'}
    (e : X ≃ₜ X') (hm : mX' = MeasurableSpace.map e mX) : BorelSpace X' := by
  refine ⟨MeasurableSpace.ext fun s ↦ ?_⟩; rw [hm]
  change MeasurableSet[mX] (e ⁻¹' s) ↔ MeasurableSet[borel X'] s
  let _ : MeasurableSpace X' := borel X'; have _ : BorelSpace X' := ⟨rfl⟩
  exact ⟨fun hs ↦ (show (e.symm : X' → X) ⁻¹' (e ⁻¹' s) = s from by ext; simp) ▸
    e.symm.measurable hs, fun hs ↦ e.measurable hs⟩
/-- Pushing a right Haar measure on `Y` forward along `MulOpposite.op` yields a left Haar measure
on `Yᵐᵒᵖ`. -/
theorem isHaarMeasure_map_mulOpposite {Y : Type*} [TopologicalSpace Y] [Group Y]
    [IsTopologicalGroup Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y)
    [IsFiniteMeasureOnCompacts μ] [Measure.IsMulRightInvariant μ] [Measure.IsOpenPosMeasure μ] :
    Measure.IsHaarMeasure (μ.map MulOpposite.op) := by
  have _ : BorelSpace Yᵐᵒᵖ := borelSpace_of_map_homeomorph MulOpposite.opHomeomorph rfl
  exact
    { lt_top_of_isCompact := fun K hK ↦ by
        rw [Measure.map_apply measurable_mul_op hK.isClosed.measurableSet]
        exact (MulOpposite.opHomeomorph.isCompact_preimage.mpr hK).measure_lt_top
      map_mul_left_eq_self := fun g' ↦ by
        let g : Y := MulOpposite.unop g'
        rw [show g' = MulOpposite.op g from rfl,
          Measure.map_map (continuous_const_mul (MulOpposite.op g)).measurable measurable_mul_op,
          show (MulOpposite.op g * ·) ∘ MulOpposite.op = MulOpposite.op ∘ (· * g) from
            funext fun y ↦ (MulOpposite.op_mul y g).symm,
          ← Measure.map_map measurable_mul_op (continuous_mul_const g).measurable,
          map_mul_right_eq_self μ g]
      open_pos :=
        (MulOpposite.continuous_op.isOpenPosMeasure_map MulOpposite.op_surjective).open_pos }
/-- Right-translation invariance of `Γ` on `Y` transports to left-translation invariance of
`Γ.mapHomeomorph MulOpposite.opHomeomorph` on `Yᵐᵒᵖ`. -/
theorem isLeftInvariant_mapHomeomorph_opHomeomorph {Y : Type*} [TopologicalSpace Y] [Mul Y]
    [ContinuousMul Y] {Γ : AdmissiblePathSpace Y} (hΓ_inv : Γ.IsRightInvariant) :
    (Γ.mapHomeomorph (MulOpposite.opHomeomorph (M := Y))).IsLeftInvariant := by
  rw [AdmissiblePathSpace.isLeftInvariant_iff]; rintro g' _ ⟨γ, hγ, rfl⟩
  exact ⟨rightTranslatePath (MulOpposite.unop g') γ,
    AdmissiblePathSpace.isRightInvariant_iff.mp hΓ_inv (MulOpposite.unop g') hγ,
    by ext s; exact (MulOpposite.op_mul (γ s) (MulOpposite.unop g')).symm⟩
private lemma continuous_rightTranslate {Y : Type*} [TopologicalSpace Y] [Mul Y] [ContinuousMul Y]
    {Γ : AdmissiblePathSpace Y} (hΓ_inv : Γ.IsRightInvariant) (y : Y) :
    Continuous (Γ.rightTranslate hΓ_inv y) :=
  (((ContinuousMap.continuous_postcomp ⟨fun z : Y ↦ z * y, continuous_mul_const y⟩).comp
    continuous_subtype_val)).subtype_mk _
variable {Y : Type*} [TopologicalSpace Y] [Group Y] [IsTopologicalGroup Y] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
/-- Every right-translation-invariant `η ∈ ℳ_μ(Γ)` on a gluing-closed, right-invariant admissible
path space `Γ` with respect to a right Haar measure `μ` on `Y` is Markov regular. -/
theorem isMarkovRegular_of_isRightInvariantMeasure (Γ : AdmissiblePathSpace Y)
    (hΓ : Γ.IsGluingClosed) (hΓ_inv : Γ.IsRightInvariant) (μ : VagueRadon Y)
    [Measure.IsMulRightInvariant μ.toMeasure] [Measure.IsOpenPosMeasure μ.toMeasure]
    {η : MuInvariantMeasure Γ μ} (hη : IsRightInvariantMeasure Γ hΓ_inv μ η) :
    IsMarkovRegular Γ hΓ μ η := by
  have _ : SecondCountableTopology Yᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  have _ : BorelSpace Yᵐᵒᵖ := borelSpace_of_map_homeomorph MulOpposite.opHomeomorph rfl
  let e : Y ≃ₜ Yᵐᵒᵖ := MulOpposite.opHomeomorph
  have hΓ' := isLeftInvariant_mapHomeomorph_opHomeomorph hΓ_inv
  have _ : Measure.IsHaarMeasure (μ.mapHomeomorph e).toMeasure := by
    rw [VagueRadon.toMeasure_mapHomeomorph]; exact isHaarMeasure_map_mulOpposite μ.toMeasure
  refine IsMarkovRegular.of_mapHomeomorph (isMarkovRegular_of_isLeftInvariantMeasure
    (Γ.mapHomeomorph e) (hΓ.mapHomeomorph e) hΓ' (μ.mapHomeomorph e) ?_)
  exact isLeftInvariantMeasure_iff.mpr fun g' ↦ map_intertwine_pathMapHomeomorph Γ e μ η
    (continuous_rightTranslate hΓ_inv (MulOpposite.unop g')).measurable
    (measurable_leftTranslate hΓ' g')
    (by ext γ s; exact (MulOpposite.op_mul (γ.1 s) (MulOpposite.unop g')).symm)
    (isRightInvariantMeasure_iff.mp hη (MulOpposite.unop g'))
/-- Unified translation-invariance criterion for Markov regularity: if `η ∈ ℳ_μ(Γ)` is either
left-invariant with respect to a left Haar measure `μ` or right-invariant with respect to a right
Haar measure `μ`, then `η` is Markov regular. -/
theorem isMarkovRegular_of_left_or_right_invariant (Γ : AdmissiblePathSpace Y)
    (hΓ : Γ.IsGluingClosed) (μ : VagueRadon Y) {η : MuInvariantMeasure Γ μ}
    (h : (∃ (_ : Measure.IsHaarMeasure μ.toMeasure) (hΓ_L : Γ.IsLeftInvariant),
          IsLeftInvariantMeasure Γ hΓ_L μ η) ∨
        (∃ (_ : Measure.IsMulRightInvariant μ.toMeasure)
          (_ : Measure.IsOpenPosMeasure μ.toMeasure) (hΓ_R : Γ.IsRightInvariant),
          IsRightInvariantMeasure Γ hΓ_R μ η)) :
    IsMarkovRegular Γ hΓ μ η := by
  rcases h with ⟨_, hΓ_L, hη_L⟩ | ⟨_, _, hΓ_R, hη_R⟩
  · exact isMarkovRegular_of_isLeftInvariantMeasure Γ hΓ hΓ_L μ hη_L
  · exact isMarkovRegular_of_isRightInvariantMeasure Γ hΓ hΓ_R μ hη_R
end RightInvariantAndUnified

/-! ### 4. Additive Group Specializations -/

section AdditiveRightTranslationDefs
variable {Y : Type*} [TopologicalSpace Y] [Add Y] [ContinuousAdd Y]
/-- Pointwise right addition `(γ + y)(s) = γ(s) + y` on `C(ℝ, Y)`. -/
def addRightTranslatePath (y : Y) (γ : C(ℝ, Y)) : C(ℝ, Y) :=
  ⟨fun s ↦ γ s + y, γ.continuous.add continuous_const⟩
/-- Pointwise evaluation of `addRightTranslatePath`. -/
@[simp] theorem addRightTranslatePath_apply (y : Y) (γ : C(ℝ, Y)) (s : ℝ) :
    addRightTranslatePath y γ s = γ s + y := by rfl
/-- Setwise invariance of an admissible path space `Γ` under `addRightTranslatePath`. -/
def AdmissiblePathSpace.IsAddRightInvariant (Γ : AdmissiblePathSpace Y) : Prop :=
  ∀ (y : Y) ⦃γ : C(ℝ, Y)⦄, γ ∈ Γ → addRightTranslatePath y γ ∈ Γ
/-- Unfolding of `AdmissiblePathSpace.IsAddRightInvariant`. -/
@[simp] theorem AdmissiblePathSpace.isAddRightInvariant_iff {Γ : AdmissiblePathSpace Y} :
    Γ.IsAddRightInvariant ↔ ∀ (y : Y) ⦃γ : C(ℝ, Y)⦄, γ ∈ Γ → addRightTranslatePath y γ ∈ Γ := by
  rfl
/-- Additive right translation `γ ↦ γ + y` on an additively right-invariant path space `Γ`. -/
def AdmissiblePathSpace.addRightTranslate {Γ : AdmissiblePathSpace Y}
    (hΓ_inv : Γ.IsAddRightInvariant) (y : Y) (γ : Γ) : Γ :=
  ⟨addRightTranslatePath y γ.1, hΓ_inv y γ.2⟩
/-- Underlying continuous path of `AdmissiblePathSpace.addRightTranslate`. -/
@[simp] theorem AdmissiblePathSpace.addRightTranslate_coe {Γ : AdmissiblePathSpace Y}
    (hΓ_inv : Γ.IsAddRightInvariant) (y : Y) (γ : Γ) :
    (Γ.addRightTranslate hΓ_inv y γ : C(ℝ, Y)) = addRightTranslatePath y γ.1 := by rfl
/-- Additive right-translation invariance `(· + y)_# η = η` for `η ∈ ℳ_μ(Γ)`. -/
def IsAddRightInvariantMeasure [MeasurableSpace Y] (Γ : AdmissiblePathSpace Y)
    (hΓ_inv : Γ.IsAddRightInvariant) (μ : VagueRadon Y) (η : MuInvariantMeasure Γ μ) : Prop :=
  ∀ y : Y, η.toMeasure.map (Γ.addRightTranslate hΓ_inv y) = η.toMeasure
/-- Unfolding of `IsAddRightInvariantMeasure`. -/
@[simp] theorem isAddRightInvariantMeasure_iff [MeasurableSpace Y] {Γ : AdmissiblePathSpace Y}
    {hΓ_inv : Γ.IsAddRightInvariant} {μ : VagueRadon Y} {η : MuInvariantMeasure Γ μ} :
    IsAddRightInvariantMeasure Γ hΓ_inv μ η ↔
      ∀ y : Y, η.toMeasure.map (Γ.addRightTranslate hΓ_inv y) = η.toMeasure := by rfl
end AdditiveRightTranslationDefs

section AdditiveGroupRegularity
/-- `Multiplicative.ofAdd` as a homeomorphism `Y ≃ₜ Multiplicative Y`. -/
def ofAddHomeomorph {Y : Type*} [TopologicalSpace Y] : Y ≃ₜ Multiplicative Y where
  toEquiv := Multiplicative.ofAdd
  continuous_toFun := continuous_ofAdd
  continuous_invFun := continuous_toAdd
/-- Evaluation of `ofAddHomeomorph`. -/
@[simp] theorem ofAddHomeomorph_apply {Y : Type*} [TopologicalSpace Y] (y : Y) :
    ofAddHomeomorph y = Multiplicative.ofAdd y := by rfl
/-- Evaluation of `ofAddHomeomorph.symm`. -/
@[simp] theorem ofAddHomeomorph_symm_apply {Y : Type*} [TopologicalSpace Y]
    (y : Multiplicative Y) : ofAddHomeomorph.symm y = Multiplicative.toAdd y := by rfl
private lemma continuous_addLeftTranslate {Y : Type*} [TopologicalSpace Y] [Add Y]
    [ContinuousAdd Y] {Γ : AdmissiblePathSpace Y} (hΓ_inv : Γ.IsAddLeftInvariant) (y : Y) :
    Continuous (Γ.addLeftTranslate hΓ_inv y) :=
  (((ContinuousMap.continuous_postcomp ⟨fun z : Y ↦ y + z, continuous_const_add y⟩).comp
    continuous_subtype_val)).subtype_mk _
private lemma continuous_addRightTranslate {Y : Type*} [TopologicalSpace Y] [Add Y]
    [ContinuousAdd Y] {Γ : AdmissiblePathSpace Y} (hΓ_inv : Γ.IsAddRightInvariant) (y : Y) :
    Continuous (Γ.addRightTranslate hΓ_inv y) :=
  (((ContinuousMap.continuous_postcomp ⟨fun z : Y ↦ z + y, continuous_add_const y⟩).comp
    continuous_subtype_val)).subtype_mk _
private lemma isMarkovRegular_of_multiplicative {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (μ : VagueRadon Y)
    [Measure.IsOpenPosMeasure μ.toMeasure] {η : MuInvariantMeasure Γ μ}
    (H : ∀ [m : MeasurableSpace (Multiplicative Y)] [@BorelSpace (Multiplicative Y) _ m]
      [T2Space (Multiplicative Y)] [SecondCountableTopology (Multiplicative Y)]
      [Measure.IsOpenPosMeasure (μ.mapHomeomorph ofAddHomeomorph).toMeasure],
      IsMarkovRegular (Γ.mapHomeomorph ofAddHomeomorph) (hΓ.mapHomeomorph ofAddHomeomorph)
        (μ.mapHomeomorph ofAddHomeomorph)
        (MuInvariantMeasure.mapHomeomorph Γ ofAddHomeomorph μ η)) :
    IsMarkovRegular Γ hΓ μ η := by
  let _ : MeasurableSpace (Multiplicative Y) := borel (Multiplicative Y)
  have _ : BorelSpace (Multiplicative Y) := ⟨rfl⟩
  have _ : T2Space (Multiplicative Y) := (ofAddHomeomorph (Y := Y)).t2Space
  have _ : SecondCountableTopology (Multiplicative Y) :=
    (ofAddHomeomorph (Y := Y)).symm.isEmbedding.secondCountableTopology
  have _ : Measure.IsOpenPosMeasure (μ.mapHomeomorph ofAddHomeomorph).toMeasure := by
    rw [VagueRadon.toMeasure_mapHomeomorph]
    exact continuous_ofAdd.isOpenPosMeasure_map Multiplicative.ofAdd.surjective
  exact IsMarkovRegular.of_mapHomeomorph H
variable {Y : Type*} [AddGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
/-- Every additively left-invariant `η ∈ ℳ_μ(Γ)` on a gluing-closed, additively left-invariant
admissible path space `Γ` with respect to an additive left Haar measure `μ` on `Y` is Markov
regular. -/
theorem isMarkovRegular_of_isAddLeftInvariantMeasure (Γ : AdmissiblePathSpace Y)
    (hΓ : Γ.IsGluingClosed) (hΓ_inv : Γ.IsAddLeftInvariant) (μ : VagueRadon Y)
    [Measure.IsAddHaarMeasure μ.toMeasure] {η : MuInvariantMeasure Γ μ}
    (hη : IsAddLeftInvariantMeasure Γ hΓ_inv μ η) : IsMarkovRegular Γ hΓ μ η := by
  refine isMarkovRegular_of_multiplicative Γ hΓ μ ?_; intro _ _ _ _ hop
  let e : Y ≃ₜ Multiplicative Y := ofAddHomeomorph
  have hΓ' : (Γ.mapHomeomorph e).IsLeftInvariant :=
    AdmissiblePathSpace.isLeftInvariant_iff.mpr fun g' _ ⟨γ, hγ, hγ_eq⟩ ↦
      hγ_eq ▸ ⟨addLeftTranslatePath (Multiplicative.toAdd g') γ,
        AdmissiblePathSpace.isAddLeftInvariant_iff.mp hΓ_inv (Multiplicative.toAdd g') hγ,
        by ext s; rfl⟩
  have _ : Measure.IsHaarMeasure (μ.mapHomeomorph e).toMeasure :=
    { lt_top_of_isCompact := (μ.mapHomeomorph e).isFiniteMeasureOnCompacts.lt_top_of_isCompact
      map_mul_left_eq_self := fun g' ↦ by
        let g : Y := Multiplicative.toAdd g'
        rw [VagueRadon.toMeasure_mapHomeomorph,
          Measure.map_map (continuous_const_mul g').measurable e.measurable,
          show (g' * ·) ∘ (e : Y → Multiplicative Y) = e ∘ (g + ·) from rfl,
          ← Measure.map_map e.measurable (continuous_const_add g).measurable,
          map_add_left_eq_self μ.toMeasure g]
      open_pos := hop.open_pos }
  exact isMarkovRegular_of_isLeftInvariantMeasure _ _ hΓ' _ (isLeftInvariantMeasure_iff.mpr
    fun g' ↦ map_intertwine_pathMapHomeomorph Γ e μ η
      (continuous_addLeftTranslate hΓ_inv (Multiplicative.toAdd g')).measurable
      (measurable_leftTranslate hΓ' g') (by ext γ s; rfl)
      (isAddLeftInvariantMeasure_iff.mp hη (Multiplicative.toAdd g')))
/-- Every additively right-invariant `η ∈ ℳ_μ(Γ)` on a gluing-closed, additively right-invariant
admissible path space `Γ` with respect to an additive right Haar measure `μ` on `Y` is Markov
regular. -/
theorem isMarkovRegular_of_isAddRightInvariantMeasure (Γ : AdmissiblePathSpace Y)
    (hΓ : Γ.IsGluingClosed) (hΓ_inv : Γ.IsAddRightInvariant) (μ : VagueRadon Y)
    [Measure.IsAddRightInvariant μ.toMeasure] [Measure.IsOpenPosMeasure μ.toMeasure]
    {η : MuInvariantMeasure Γ μ} (hη : IsAddRightInvariantMeasure Γ hΓ_inv μ η) :
    IsMarkovRegular Γ hΓ μ η := by
  refine isMarkovRegular_of_multiplicative Γ hΓ μ ?_; intro _ _ _ _ _
  let e : Y ≃ₜ Multiplicative Y := ofAddHomeomorph
  have hΓ' : (Γ.mapHomeomorph e).IsRightInvariant :=
    AdmissiblePathSpace.isRightInvariant_iff.mpr fun g' _ ⟨γ, hγ, hγ_eq⟩ ↦
      hγ_eq ▸ ⟨addRightTranslatePath (Multiplicative.toAdd g') γ,
        AdmissiblePathSpace.isAddRightInvariant_iff.mp hΓ_inv (Multiplicative.toAdd g') hγ,
        by ext s; rfl⟩
  have _ : Measure.IsMulRightInvariant (μ.mapHomeomorph e).toMeasure := ⟨fun g' ↦ by
    let g : Y := Multiplicative.toAdd g'
    rw [VagueRadon.toMeasure_mapHomeomorph,
      Measure.map_map (continuous_mul_const g').measurable e.measurable,
      show (· * g') ∘ (e : Y → Multiplicative Y) = e ∘ (· + g) from rfl,
      ← Measure.map_map e.measurable (continuous_add_const g).measurable,
      map_add_right_eq_self μ.toMeasure g]⟩
  exact isMarkovRegular_of_isRightInvariantMeasure _ _ hΓ' _ (isRightInvariantMeasure_iff.mpr
    fun g' ↦ map_intertwine_pathMapHomeomorph Γ e μ η
      (continuous_addRightTranslate hΓ_inv (Multiplicative.toAdd g')).measurable
      (continuous_rightTranslate hΓ' g').measurable (by ext γ s; rfl)
      (isAddRightInvariantMeasure_iff.mp hη (Multiplicative.toAdd g')))
end AdditiveGroupRegularity

/-- Every additively translation-invariant `volume`-invariant Radon path measure on
`lipschitzPathSpace L` over `ℝ` is Markov regular. -/
theorem isMarkovRegular_lipschitzPathSpace (L : ℝ≥0)
    {η : MuInvariantMeasure (lipschitzPathSpace L) (VagueRadon.ofRegular (volume : Measure ℝ))}
    (hη : IsAddLeftInvariantMeasure (lipschitzPathSpace L)
      (isAddLeftInvariant_lipschitzPathSpace L) (VagueRadon.ofRegular (volume : Measure ℝ)) η) :
    IsMarkovRegular (lipschitzPathSpace L) (isGluingClosed_lipschitzPathSpace L)
      (VagueRadon.ofRegular (volume : Measure ℝ)) η := by
  have _ : Measure.IsAddHaarMeasure (VagueRadon.ofRegular (volume : Measure ℝ)).toMeasure := by
    rw [VagueRadon.toMeasure_ofRegular]; infer_instance
  exact isMarkovRegular_of_isAddLeftInvariantMeasure (lipschitzPathSpace L)
    (isGluingClosed_lipschitzPathSpace L) (isAddLeftInvariant_lipschitzPathSpace L) _ hη

end Papers.arxiv_2605_29036
