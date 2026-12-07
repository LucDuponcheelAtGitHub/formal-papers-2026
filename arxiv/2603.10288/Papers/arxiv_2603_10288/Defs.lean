module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Oliveira Cavalcante, Alexandre
   Galvão Patriota, "Version-Robust Methods for Identifying Minimal Sufficient Statistics",
   arXiv:2603.10288, https://arxiv.org/abs/2603.10288. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.MeasurableSpace.DoobDynkin
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import PaperLib.MeasureTheory.MeasurableSpace.NullAugmentation
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Density

/-!
# Core Definitions and Foundational Infrastructure for Minimal Sufficiency

This module formalizes the foundational measurable-space, statistical-model, sufficiency, density,
total-variation, and order-statistic infrastructure for *Version-Robust Methods for Identifying
Minimal Sufficient Statistics* (`arXiv:2603.10288`).

## Main declarations

- **Statistical models and i.i.d. product laws**: `IsStatisticalModel`, `isStatisticalModel_def`,
  `isStatisticalModel_iff`, `iidSampleLaw`, `isProbabilityMeasure_iidSampleLaw`.
- **Sufficiency, minimal sufficiency, and null augmentation**: `IsSufficientSigma`,
  `IsSufficientStat`, `nullSets`, `nullAugment`, `nullAugment_eq_generateFrom_union`,
  `IsMinimalSufficientSigma`, `IsMinimalSufficientStat`,
  `isSufficientStat_iff_isSufficientSigma_comap`, symmetric-difference characterizations of
  `nullAugment`.
- **Measurable-space hierarchy**: `standardBorelSpace_iff_exists_complete_separable_metricSpace`,
  `countablyGenerated_iff_exists_countable_measurableSet`, `SeparableMeasurableSpace`,
  `AnalyticBorelSpace`, `analyticBorelSpace_iff_exists_standardBorelSpace`, real Borel embeddings
  `exists_injective_comap_borel_real`.
- **Domination, densities, proportionality loci, and parameter-space topologies**: `FamilyAC`,
  `FamilyEquiv`, `ModelAC`, `ModelEquivMeasure`, `IsDensity`, `propLocus`, `propLocusUniv`,
  `tvDistModel`, `tvPseudometric`, `tvTopology`, `initTop`.

## Source correspondence

Source file: `Cavalcante-Patriota.tex` (`arXiv:2603.10288v2`).

- Definition (`\label{def:statistical_model}`): `IsStatisticalModel`, `iidSampleLaw`,
  `isProbabilityMeasure_iidSampleLaw`.
- Definition (`\label{def:suff}`): `IsSufficientStat`, `IsMinimalSufficientStat`.
- Definition (`\label{def:stand_Borel}`):
  `standardBorelSpace_iff_exists_complete_separable_metricSpace`.
- Definition (`\label{def:countable_space}`):
  `countablyGenerated_iff_exists_countable_measurableSet`.
- Definition (`\label{def:separable}`): `SeparableMeasurableSpace`,
  `separableMeasurableSpace_iff`, `exists_injective_comap_borel_real`.
- Definition (`\label{def:analytic_Borel}`): `AnalyticBorelSpace`, `analyticBorelSpace_iff`,
  `analyticBorelSpace_iff_exists_standardBorelSpace`.
- Section 4 preliminaries (`\label{sec:proofs}`): `nullSets`, `nullAugment`,
  `measurableSet_nullAugment_iff_exists_symmDiff`, `le_nullAugment_iff_forall_exists_symmDiff`,
  `FamilyAC`, `FamilyEquiv`, `ModelAC`, `ModelEquivMeasure`, `IsDensity`, `tvDistModel`,
  `tvPseudometric`, `tvTopology`, `initTop`, `IsSufficientSigma`, `IsMinimalSufficientSigma`,
  `isSufficientStat_iff_isSufficientSigma_comap`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal symmDiff

namespace Papers.arxiv_2603_10288

universe u₁ u₂ u₃

/-! ### Statistical Models, Null Augmentation, and Sufficiency -/

section ModelsAndSufficiency

/-- A statistical model is a nonempty-indexed family of probability measures on a measurable
space `X`. -/
def IsStatisticalModel {X Θ : Type*} {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X) : Prop :=
  Nonempty Θ ∧ ∀ θ : Θ, IsProbabilityMeasure (P θ)

/-- Definitional unfolding of `IsStatisticalModel`. -/
theorem isStatisticalModel_def {X Θ : Type*} {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X) :
    IsStatisticalModel P ↔ Nonempty Θ ∧ ∀ θ : Θ, IsProbabilityMeasure (P θ) :=
  Iff.rfl

/-- Characterization of `IsStatisticalModel`. -/
@[simp, grind =]
theorem isStatisticalModel_iff {X Θ : Type*} {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X) :
    IsStatisticalModel P ↔ Nonempty Θ ∧ ∀ θ : Θ, IsProbabilityMeasure (P θ) :=
  Iff.rfl

/-- The i.i.d. product sample law `fun θ ↦ Measure.pi (fun _ : Fin n ↦ Q θ)` on `Fin n → Y`. -/
noncomputable def iidSampleLaw {Y Θ : Type*} {mY : MeasurableSpace Y} (n : ℕ)
    (Q : Θ → Measure[mY] Y) :
    Θ → Measure (Fin n → Y) :=
  fun θ ↦ Measure.pi (fun _ ↦ Q θ)

/-- Definitional unfolding of `iidSampleLaw`. -/
theorem iidSampleLaw_def {Y Θ : Type*} {mY : MeasurableSpace Y} (n : ℕ)
    (Q : Θ → Measure[mY] Y) :
    iidSampleLaw n Q = fun θ ↦ Measure.pi (fun _ ↦ Q θ) :=
  rfl

/-- Evaluation of `iidSampleLaw` at parameter `θ`. -/
@[simp, grind =]
theorem iidSampleLaw_apply {Y Θ : Type*} {mY : MeasurableSpace Y} (n : ℕ)
    (Q : Θ → Measure[mY] Y) (θ : Θ) :
    iidSampleLaw n Q θ = Measure.pi (fun _ : Fin n ↦ Q θ) :=
  rfl

/-- Each `iidSampleLaw n Q θ` is a probability measure whenever each `Q θ` is a probability
measure. -/
theorem isProbabilityMeasure_iidSampleLaw {Y Θ : Type*} {mY : MeasurableSpace Y} (n : ℕ)
    (Q : Θ → Measure[mY] Y) [∀ θ, IsProbabilityMeasure (Q θ)] (θ : Θ) :
    IsProbabilityMeasure (iidSampleLaw n Q θ) := by
  rw [iidSampleLaw_apply]
  infer_instance

/-- A sub-$\sigma$-algebra `m` on `X` is sufficient for `P` when `m ≤ m₀` and every ambient
measurable event `E` admits a common `m`-measurable version `κ` of the conditional probability
`P θ [1_E | m]` simultaneously for all `θ`. -/
def IsSufficientSigma {X Θ : Type*} {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X)
    (m : MeasurableSpace X) : Prop :=
  m ≤ m₀ ∧ ∀ E : Set X, MeasurableSet[m₀] E →
    ∃ κ : X → ℝ, Measurable[m] κ ∧
      ∀ θ : Θ, (P θ)[E.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[P θ] κ

/-- Definitional unfolding of `IsSufficientSigma`. -/
theorem isSufficientSigma_def {X Θ : Type*} {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X)
    (m : MeasurableSpace X) :
    IsSufficientSigma P m ↔ m ≤ m₀ ∧ ∀ E : Set X, MeasurableSet[m₀] E →
      ∃ κ : X → ℝ, Measurable[m] κ ∧
        ∀ θ : Θ, (P θ)[E.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[P θ] κ :=
  Iff.rfl

/-- Characterization of `IsSufficientSigma`. -/
@[simp, grind =]
theorem isSufficientSigma_iff {X Θ : Type*} {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X)
    (m : MeasurableSpace X) :
    IsSufficientSigma P m ↔ m ≤ m₀ ∧ ∀ E : Set X, MeasurableSet[m₀] E →
      ∃ κ : X → ℝ, Measurable[m] κ ∧
        ∀ θ : Θ, (P θ)[E.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[P θ] κ :=
  Iff.rfl

/-- The collection of ambient measurable sets that are null for every measure `P θ`. -/
def nullSets {X Θ : Type*} {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X) : Set (Set X) :=
  {N : Set X | MeasurableSet[m₀] N ∧ ∀ θ : Θ, P θ N = 0}

/-- Definitional unfolding of `nullSets`. -/
theorem nullSets_def {X Θ : Type*} {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X) :
    nullSets P = {N : Set X | MeasurableSet[m₀] N ∧ ∀ θ : Θ, P θ N = 0} :=
  rfl

/-- Membership characterization for `nullSets`. -/
@[simp, grind =]
theorem mem_nullSets_iff {X Θ : Type*} {m₀ : MeasurableSpace X} {P : Θ → Measure[m₀] X}
    {N : Set X} :
    N ∈ nullSets P ↔ MeasurableSet[m₀] N ∧ ∀ θ : Θ, P θ N = 0 :=
  Iff.rfl

/-- The augmentation of a $\sigma$-algebra `m` by all common ambient null sets `nullSets P`. -/
@[instance_reducible]
def nullAugment {X Θ : Type*} {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X)
    (m : MeasurableSpace X) : MeasurableSpace X :=
  m ⊔ MeasurableSpace.generateFrom (nullSets P)

/-- Definitional unfolding of `nullAugment`. -/
theorem nullAugment_def {X Θ : Type*} {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X)
    (m : MeasurableSpace X) :
    nullAugment P m = m ⊔ MeasurableSpace.generateFrom (nullSets P) :=
  rfl

/-- `nullAugment P m` equals the $\sigma$-algebra generated by the union of `m`-measurable sets
and `nullSets P`. -/
theorem nullAugment_eq_generateFrom_union {X Θ : Type*} {m₀ : MeasurableSpace X}
    (P : Θ → Measure[m₀] X) (m : MeasurableSpace X) :
    nullAugment P m =
      MeasurableSpace.generateFrom ({A : Set X | MeasurableSet[m] A} ∪ nullSets P) := by
  rw [nullAugment_def, ← MeasurableSpace.generateFrom_sup_generateFrom]
  congr 1
  exact (@MeasurableSpace.generateFrom_measurableSet X m).symm

/-- A sub-$\sigma$-algebra `m` is minimal sufficient for `P` when it is sufficient and contained in
the null augmentation `nullAugment P m'` of every sufficient sub-$\sigma$-algebra `m'`. -/
def IsMinimalSufficientSigma {X Θ : Type*} {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X)
    (m : MeasurableSpace X) : Prop :=
  IsSufficientSigma P m ∧ ∀ m' : MeasurableSpace X, IsSufficientSigma P m' → m ≤ nullAugment P m'

/-- Definitional unfolding of `IsMinimalSufficientSigma`. -/
theorem isMinimalSufficientSigma_def {X Θ : Type*} {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X)
    (m : MeasurableSpace X) :
    IsMinimalSufficientSigma P m ↔
      IsSufficientSigma P m ∧
        ∀ m' : MeasurableSpace X, IsSufficientSigma P m' → m ≤ nullAugment P m' :=
  Iff.rfl

/-- Characterization of `IsMinimalSufficientSigma`. -/
@[simp, grind =]
theorem isMinimalSufficientSigma_iff {X Θ : Type*} {m₀ : MeasurableSpace X} (P : Θ → Measure[m₀] X)
    (m : MeasurableSpace X) :
    IsMinimalSufficientSigma P m ↔
      IsSufficientSigma P m ∧
        ∀ m' : MeasurableSpace X, IsSufficientSigma P m' → m ≤ nullAugment P m' :=
  Iff.rfl

/-- A measurable statistic `T : X → Y` is sufficient for `P` when every ambient measurable event
`E` admits a measurable function `κ : Y → ℝ` such that `κ ∘ T` is a version of `P θ [1_E | T]`
for every `θ`. -/
def IsSufficientStat {X Y Θ : Type*} {m₀ : MeasurableSpace X} [mY : MeasurableSpace Y]
    (P : Θ → Measure[m₀] X) (T : X → Y) : Prop :=
  Measurable T ∧ ∀ E : Set X, MeasurableSet[m₀] E →
    ∃ κ : Y → ℝ, Measurable κ ∧
      ∀ θ : Θ, (P θ)[E.indicator (fun _ ↦ (1 : ℝ)) | mY.comap T] =ᵐ[P θ] (κ ∘ T)

/-- Definitional unfolding of `IsSufficientStat`. -/
theorem isSufficientStat_def {X Y Θ : Type*} {m₀ : MeasurableSpace X} [mY : MeasurableSpace Y]
    (P : Θ → Measure[m₀] X) (T : X → Y) :
    IsSufficientStat P T ↔
      Measurable T ∧ ∀ E : Set X, MeasurableSet[m₀] E →
        ∃ κ : Y → ℝ, Measurable κ ∧
          ∀ θ : Θ, (P θ)[E.indicator (fun _ ↦ (1 : ℝ)) | mY.comap T] =ᵐ[P θ] (κ ∘ T) :=
  Iff.rfl

/-- Characterization of `IsSufficientStat`. -/
@[simp, grind =]
theorem isSufficientStat_iff {X Y Θ : Type*} {m₀ : MeasurableSpace X} [mY : MeasurableSpace Y]
    (P : Θ → Measure[m₀] X) (T : X → Y) :
    IsSufficientStat P T ↔
      Measurable T ∧ ∀ E : Set X, MeasurableSet[m₀] E →
        ∃ κ : Y → ℝ, Measurable κ ∧
          ∀ θ : Θ, (P θ)[E.indicator (fun _ ↦ (1 : ℝ)) | mY.comap T] =ᵐ[P θ] (κ ∘ T) :=
  Iff.rfl

/-- A statistic `T : X → Y` is minimal sufficient for `P` when it is sufficient and for every
sufficient statistic `U : X → S` there exists a measurable `f : S → Y` with `T = f ∘ U`
`P θ`-almost everywhere for all `θ`. -/
def IsMinimalSufficientStat {X : Type u₁} {Y : Type u₂} {Θ : Type u₃}
    {m₀ : MeasurableSpace X} [MeasurableSpace Y] (P : Θ → Measure[m₀] X) (T : X → Y) : Prop :=
  IsSufficientStat P T ∧ ∀ {S : Type u₁} [MeasurableSpace S] (U : X → S),
    IsSufficientStat P U → ∃ f : S → Y, Measurable f ∧ ∀ θ : Θ, T =ᵐ[P θ] (f ∘ U)

/-- Definitional unfolding of `IsMinimalSufficientStat`. -/
theorem isMinimalSufficientStat_def {X : Type u₁} {Y : Type u₂} {Θ : Type u₃}
    {m₀ : MeasurableSpace X} [MeasurableSpace Y] (P : Θ → Measure[m₀] X) (T : X → Y) :
    IsMinimalSufficientStat P T ↔
      IsSufficientStat P T ∧ ∀ {S : Type u₁} [MeasurableSpace S] (U : X → S),
        IsSufficientStat P U → ∃ f : S → Y, Measurable f ∧ ∀ θ : Θ, T =ᵐ[P θ] (f ∘ U) :=
  Iff.rfl

/-- Characterization of `IsMinimalSufficientStat`. -/
@[simp, grind =]
theorem isMinimalSufficientStat_iff {X : Type u₁} {Y : Type u₂} {Θ : Type u₃}
    {m₀ : MeasurableSpace X} [MeasurableSpace Y] (P : Θ → Measure[m₀] X) (T : X → Y) :
    IsMinimalSufficientStat P T ↔
      IsSufficientStat P T ∧ ∀ {S : Type u₁} [MeasurableSpace S] (U : X → S),
        IsSufficientStat P U → ∃ f : S → Y, Measurable f ∧ ∀ θ : Θ, T =ᵐ[P θ] (f ∘ U) :=
  Iff.rfl

/-- A statistic `T : X → Y` is sufficient for `P` if and only if `T` is measurable and its
generated $\sigma$-algebra `mY.comap T` is sufficient for `P`. -/
theorem isSufficientStat_iff_isSufficientSigma_comap {X Y Θ : Type*}
    {m₀ : MeasurableSpace X} [mY : MeasurableSpace Y] (P : Θ → Measure[m₀] X) (T : X → Y) :
    IsSufficientStat P T ↔ Measurable T ∧ IsSufficientSigma P (mY.comap T) := by
  constructor
  · rintro ⟨hT, hE⟩
    refine ⟨hT, hT.comap_le, fun E hE₀ ↦ ?_⟩
    obtain ⟨κ, hκ, hcond⟩ := hE E hE₀
    exact ⟨κ ∘ T, hκ.comp (comap_measurable T), hcond⟩
  · rintro ⟨hT, _, hE⟩
    refine ⟨hT, fun E hE₀ ↦ ?_⟩
    obtain ⟨κ', hκ', hcond⟩ := hE E hE₀
    have hle : (inferInstance : MeasurableSpace ℝ).comap κ' ≤ mY.comap T :=
      measurable_iff_comap_le.mp hκ'
    obtain ⟨κ, hκ, hcomp⟩ := MeasurableSpace.comap_le_comap_iff_exists_measurable_comp.mp hle
    exact ⟨κ, hκ, fun θ ↦ by simpa [hcomp] using hcond θ⟩

end ModelsAndSufficiency

/-! ### Measurable-Space Hierarchy -/

section MeasurableHierarchy

/-- A measurable space is standard Borel if and only if its $\sigma$-algebra is the Borel
$\sigma$-algebra of a complete separable metric space. -/
theorem standardBorelSpace_iff_exists_complete_separable_metricSpace (X : Type*)
    [mX : MeasurableSpace X] :
    StandardBorelSpace X ↔
      ∃ m : MetricSpace X,
        @CompleteSpace X m.toUniformSpace ∧
        @TopologicalSpace.SeparableSpace X m.toUniformSpace.toTopologicalSpace ∧
        mX = @borel X m.toUniformSpace.toTopologicalSpace := by
  constructor
  · intro _
    let ht := upgradeStandardBorel X
    have _ : @BorelSpace X ht.toTopologicalSpace mX := by
      rw [eq_borel_upgradeStandardBorel X]
      exact @BorelSpace.mk X ht.toTopologicalSpace (borel X) rfl
    have _ : @PolishSpace X ht.toTopologicalSpace := ht.toPolishSpace
    let hm := @TopologicalSpace.upgradeIsCompletelyMetrizable X ht.toTopologicalSpace inferInstance
    refine ⟨hm.toMetricSpace, hm.toCompleteSpace, inferInstance, ?_⟩
    exact eq_borel_upgradeStandardBorel X
  · rintro ⟨m, hcomp, hsep, hm⟩
    let _ : TopologicalSpace X := m.toUniformSpace.toTopologicalSpace
    have _ : BorelSpace X := ⟨hm⟩
    have _ : TopologicalSpace.IsCompletelyMetrizableSpace X :=
      MetricSpace.toIsCompletelyMetrizableSpace
    have _ : PolishSpace X := inferInstance
    exact ⟨⟨m.toUniformSpace.toTopologicalSpace, inferInstance, inferInstance⟩⟩

/-- A measurable space is countably generated if and only if its $\sigma$-algebra is generated
by a countable collection of measurable sets. -/
theorem countablyGenerated_iff_exists_countable_measurableSet (X : Type*)
    [mX : MeasurableSpace X] :
    MeasurableSpace.CountablyGenerated X ↔
      ∃ b : Set (Set X), b.Countable ∧ (∀ s ∈ b, MeasurableSet s) ∧
        mX = MeasurableSpace.generateFrom b := by
  constructor
  · rintro ⟨⟨b, hbc, rfl⟩⟩
    exact ⟨b, hbc, fun s hs ↦ MeasurableSpace.measurableSet_generateFrom hs, rfl⟩
  · rintro ⟨b, hbc, -, hgen⟩
    exact ⟨⟨b, hbc, hgen⟩⟩

/-- A separable measurable space is a countably generated measurable space in which every
singleton is measurable. -/
class SeparableMeasurableSpace (X : Type*) [MeasurableSpace X] : Prop extends
    MeasurableSpace.CountablyGenerated X, MeasurableSingletonClass X

/-- Characterization of `SeparableMeasurableSpace`. -/
theorem separableMeasurableSpace_iff (X : Type*) [MeasurableSpace X] :
    SeparableMeasurableSpace X ↔
      MeasurableSpace.CountablyGenerated X ∧ MeasurableSingletonClass X :=
  ⟨fun h ↦ ⟨h.toCountablyGenerated, h.toMeasurableSingletonClass⟩,
    fun ⟨_, _⟩ ↦ ⟨⟩⟩

/-- Every standard Borel space is a separable measurable space. -/
instance (priority := 100) (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] :
    SeparableMeasurableSpace X where

/-- Every subset of a separable measurable space is a separable measurable space under the trace
$\sigma$-algebra. -/
instance (X : Type*) [MeasurableSpace X] [SeparableMeasurableSpace X] (s : Set X) :
    SeparableMeasurableSpace s where

/-- Every separable measurable space has measurable diagonal (`MeasurableEq`). -/
instance (priority := 100) (X : Type*) [MeasurableSpace X] [SeparableMeasurableSpace X] :
    MeasurableEq X where
  measurableSet_diagonal := by
    let f : X → ℕ → Bool := MeasurableSpace.mapNatBool X
    have hf : Measurable f := MeasurableSpace.measurable_mapNatBool X
    have hinj : Function.Injective f := MeasurableSpace.injective_mapNatBool X
    have hdiag : Set.diagonal X = Prod.map f f ⁻¹' Set.diagonal (ℕ → Bool) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_diagonal_iff, Prod.map_apply]
      exact hinj.eq_iff.symm
    rw [hdiag]
    exact (hf.prodMap hf) measurableSet_diagonal

/-- Every separable measurable space admits an injective map `α : X → ℝ` whose pullback of
`borel ℝ` equals the $\sigma$-algebra on `X`. -/
theorem exists_injective_comap_borel_real (X : Type*) [mX : MeasurableSpace X]
    [SeparableMeasurableSpace X] :
    ∃ α : X → ℝ, Function.Injective α ∧ mX = (borel ℝ).comap α := by
  let g : X → ℕ → Bool := MeasurableSpace.mapNatBool X
  have hg_meas : Measurable g := MeasurableSpace.measurable_mapNatBool X
  have hg_inj : Function.Injective g := MeasurableSpace.injective_mapNatBool X
  have hnb_emb : MeasurableEmbedding (MeasureTheory.embeddingReal (ℕ → Bool)) :=
    MeasureTheory.measurableEmbedding_embeddingReal (ℕ → Bool)
  let α : X → ℝ := MeasureTheory.embeddingReal (ℕ → Bool) ∘ g
  refine ⟨α, hnb_emb.injective.comp hg_inj, ?_⟩
  have hα_meas : Measurable α := hnb_emb.measurable.comp hg_meas
  refine le_antisymm ?_ ?_
  · have hmX_le_nb : mX ≤ (inferInstance : MeasurableSpace (ℕ → Bool)).comap g := by
      rw [← MeasurableSpace.generateFrom_natGeneratingSequence X]
      refine MeasurableSpace.generateFrom_le ?_
      rintro - ⟨n, rfl⟩
      refine ⟨{b : ℕ → Bool | b n = true}, ?_, ?_⟩
      · exact (measurable_pi_apply n : Measurable fun b : ℕ → Bool ↦ b n)
          (measurableSet_singleton true)
      · ext x
        simp [g, MeasurableSpace.mapNatBool]
    have hnb_le_real : (inferInstance : MeasurableSpace (ℕ → Bool)) ≤
        (borel ℝ).comap (MeasureTheory.embeddingReal (ℕ → Bool)) := by
      rw [← Real.borelSpace.measurable_eq, hnb_emb.comap_eq]
    have hcomap_mono : (inferInstance : MeasurableSpace (ℕ → Bool)).comap g ≤
        ((borel ℝ).comap (MeasureTheory.embeddingReal (ℕ → Bool))).comap g :=
      MeasurableSpace.comap_mono hnb_le_real
    rw [MeasurableSpace.comap_comp] at hcomap_mono
    exact hmX_le_nb.trans hcomap_mono
  · rw [← Real.borelSpace.measurable_eq]
    exact measurable_iff_comap_le.mp hα_meas

/-- An analytic Borel space is a separable measurable space that is the measurable surjective
image of some standard Borel space in the same universe. -/
class AnalyticBorelSpace (X : Type u₁) [MeasurableSpace X] : Prop extends
    SeparableMeasurableSpace X where
  exists_surjective_standardBorel :
    ∃ (Y : Type u₁) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (f : Y → X),
      Measurable f ∧ Function.Surjective f

/-- Characterization of `AnalyticBorelSpace`. -/
theorem analyticBorelSpace_iff (X : Type u₁) [MeasurableSpace X] :
    AnalyticBorelSpace X ↔
      SeparableMeasurableSpace X ∧
        ∃ (Y : Type u₁) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (f : Y → X),
          Measurable f ∧ Function.Surjective f :=
  ⟨fun h ↦ ⟨h.toSeparableMeasurableSpace, h.exists_surjective_standardBorel⟩,
    fun ⟨_, h⟩ ↦ ⟨h⟩⟩

/-- Every standard Borel space is an analytic Borel space. -/
instance (priority := 100) (X : Type u₁) [MeasurableSpace X] [StandardBorelSpace X] :
    AnalyticBorelSpace X where
  exists_surjective_standardBorel :=
    ⟨X, inferInstance, inferInstance, id, measurable_id, Function.surjective_id⟩

private lemma exists_surjective_standardBorel_of_surjective {X : Type*} {Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    {f : Y → X} (hf_meas : Measurable f) (hf_surj : Function.Surjective f) :
    ∃ (Z : Type u₂) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (g : Z → X),
      Measurable g ∧ Function.Surjective g := by
  rcases isEmpty_or_nonempty X with _ | _
  · let _ : TopologicalSpace PEmpty.{u₂ + 1} := ⊥
    have _ : DiscreteTopology PEmpty.{u₂ + 1} := ⟨rfl⟩
    let _ : MeasurableSpace PEmpty.{u₂ + 1} := ⊤
    have _ : BorelSpace PEmpty.{u₂ + 1} := ⟨borel_eq_top_of_discrete.symm⟩
    have _ : PolishSpace PEmpty.{u₂ + 1} := inferInstance
    refine ⟨PEmpty.{u₂ + 1}, inferInstance, inferInstance, PEmpty.elim, measurable_of_empty _, ?_⟩
    intro x
    exact (IsEmpty.false x).elim
  · have _ : Nonempty Y := ⟨(hf_surj (Classical.arbitrary X)).choose⟩
    let _ := upgradeStandardBorel Y
    have _ : BorelSpace Y := (upgradeStandardBorel Y).toBorelSpace
    have _ : PolishSpace Y := (upgradeStandardBorel Y).toPolishSpace
    obtain ⟨g, hg_cont, hg_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective Y
    let e : ULift.{u₂, 0} (ℕ → ℕ) ≃ (ℕ → ℕ) := Equiv.ulift
    let _ : TopologicalSpace (ULift.{u₂, 0} (ℕ → ℕ)) :=
      TopologicalSpace.induced e inferInstance
    have _ : PolishSpace (ULift.{u₂, 0} (ℕ → ℕ)) := e.polishSpace_induced
    let _ : MeasurableSpace (ULift.{u₂, 0} (ℕ → ℕ)) := borel _
    have _ : BorelSpace (ULift.{u₂, 0} (ℕ → ℕ)) := ⟨rfl⟩
    refine ⟨ULift.{u₂, 0} (ℕ → ℕ), inferInstance, inferInstance, f ∘ g ∘ e,
      hf_meas.comp (hg_cont.measurable.comp continuous_induced_dom.measurable), ?_⟩
    exact hf_surj.comp (hg_surj.comp e.surjective)

/-- Universe-polymorphic characterization of `AnalyticBorelSpace`: `X : Type u₁` is analytic Borel
if and only if it is separable and is the measurable surjective image of a standard Borel space
`Y : Type u₂` in any universe `u₂`. -/
theorem analyticBorelSpace_iff_exists_standardBorelSpace (X : Type u₁) [MeasurableSpace X] :
    AnalyticBorelSpace X ↔
      SeparableMeasurableSpace X ∧
        ∃ (Y : Type u₂) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (f : Y → X),
          Measurable f ∧ Function.Surjective f := by
  constructor
  · intro h
    obtain ⟨Y, mY, hY, f, hf_meas, hf_surj⟩ := h.exists_surjective_standardBorel
    exact ⟨h.toSeparableMeasurableSpace,
      exists_surjective_standardBorel_of_surjective hf_meas hf_surj⟩
  · rintro ⟨_, Y, mY, hY, f, hf_meas, hf_surj⟩
    exact ⟨exists_surjective_standardBorel_of_surjective hf_meas hf_surj⟩

end MeasurableHierarchy

/-! ### Doberkat Symmetric-Difference Characterization of `nullAugment` -/

section NullAugmentAPI

variable {X Θ : Type*} {m₀ : MeasurableSpace X} {P : Θ → Measure[m₀] X}

/-- The empty set belongs to `nullSets P`. -/
theorem empty_mem_nullSets (P : Θ → Measure[m₀] X) : ∅ ∈ nullSets P :=
  ⟨MeasurableSet.empty, fun _ ↦ measure_empty⟩

/-- `nullSets P` is closed under right intersection with any ambient measurable set. -/
theorem inter_mem_nullSets_left {A B : Set X} (hA : A ∈ nullSets P) (hB : MeasurableSet[m₀] B) :
    A ∩ B ∈ nullSets P :=
  ⟨hA.1.inter hB, fun θ ↦ measure_mono_null inter_subset_left (hA.2 θ)⟩

/-- `nullSets P` is closed under left intersection with any ambient measurable set. -/
theorem inter_mem_nullSets_right {A B : Set X} (hA : MeasurableSet[m₀] A) (hB : B ∈ nullSets P) :
    A ∩ B ∈ nullSets P :=
  ⟨hA.inter hB.1, fun θ ↦ measure_mono_null inter_subset_right (hB.2 θ)⟩

/-- `nullSets P` is closed under set difference by any ambient measurable set. -/
theorem diff_mem_nullSets {A B : Set X} (hA : A ∈ nullSets P) (hB : MeasurableSet[m₀] B) :
    A \ B ∈ nullSets P :=
  ⟨hA.1.diff hB, fun θ ↦ measure_mono_null sdiff_subset (hA.2 θ)⟩

/-- `nullSets P` is closed under binary union. -/
theorem union_mem_nullSets {A B : Set X} (hA : A ∈ nullSets P) (hB : B ∈ nullSets P) :
    A ∪ B ∈ nullSets P :=
  ⟨hA.1.union hB.1, fun θ ↦ measure_union_null (hA.2 θ) (hB.2 θ)⟩

/-- `nullSets P` is closed under countable union. -/
theorem iUnion_mem_nullSets {ι : Sort*} [Countable ι] {f : ι → Set X}
    (hf : ∀ i, f i ∈ nullSets P) :
    (⋃ i, f i) ∈ nullSets P :=
  ⟨MeasurableSet.iUnion fun i ↦ (hf i).1, fun θ ↦ measure_iUnion_null fun i ↦ (hf i).2 θ⟩

/-- `nullSets P` is closed under symmetric difference. -/
theorem symmDiff_mem_nullSets {A B : Set X} (hA : A ∈ nullSets P) (hB : B ∈ nullSets P) :
    symmDiff A B ∈ nullSets P :=
  union_mem_nullSets (diff_mem_nullSets hA hB.1) (diff_mem_nullSets hB hA.1)

/-- If `m ≤ m₀`, then `nullAugment P m ≤ m₀`. -/
theorem nullAugment_le {m : MeasurableSpace X} (hm : m ≤ m₀) :
    nullAugment P m ≤ m₀ := by
  rw [nullAugment_eq_generateFrom_union]
  exact MeasurableSpace.generateFrom_le (by rintro s (hs | hs); exacts [hm s hs, hs.1])

/-- **Doberkat's symmetric-difference characterization**: when `m ≤ m₀`, a set `S` is measurable in
`nullAugment P m` if and only if `S = symmDiff A N` for some `m`-measurable `A` and
`N ∈ nullSets P`. -/
theorem measurableSet_nullAugment_iff_exists_symmDiff {m : MeasurableSpace X} (hm : m ≤ m₀)
    {S : Set X} :
    MeasurableSet[nullAugment P m] S ↔
      ∃ A : Set X, MeasurableSet[m] A ∧ ∃ N ∈ nullSets P, S = symmDiff A N := by
  constructor
  · intro hS
    rw [nullAugment_eq_generateFrom_union] at hS
    induction S, hS using MeasurableSpace.generateFrom_induction with
    | hC u hu _ =>
      rcases hu with hu | hu
      · exact ⟨u, hu, ∅, empty_mem_nullSets P, (symmDiff_bot u).symm⟩
      · exact ⟨∅, @MeasurableSet.empty X m, u, hu, (bot_symmDiff u).symm⟩
    | empty => exact ⟨∅, @MeasurableSet.empty X m, ∅, empty_mem_nullSets P, (symmDiff_bot ∅).symm⟩
    | compl u _ ih =>
      obtain ⟨A, hA, N, hN, rfl⟩ := ih
      refine ⟨Aᶜ, MeasurableSet.compl (m := m) hA, N, hN, ?_⟩
      ext x
      simp only [Set.mem_compl_iff, Set.mem_symmDiff]
      tauto
    | iUnion f _ ih =>
      choose A hA N hN hf using ih
      refine ⟨⋃ n, A n, @MeasurableSet.iUnion X ℕ m _ A hA,
        symmDiff (⋃ n, A n) (⋃ n, f n), ?_, ?_⟩
      · refine ⟨(@MeasurableSet.iUnion X ℕ m₀ _ A (fun n ↦ hm _ (hA n))).symmDiff
            (@MeasurableSet.iUnion X ℕ m₀ _ f (fun n ↦ ?_)), fun θ ↦ ?_⟩
        · rw [hf n]
          exact (hm _ (hA n)).symmDiff (hN n).1
        · have hsub : symmDiff (⋃ n, A n) (⋃ n, f n) ⊆ ⋃ n, N n := by
            intro x hx
            rw [Set.mem_symmDiff, Set.mem_iUnion, Set.mem_iUnion] at hx
            rcases hx with ⟨⟨n, hn⟩, hnf⟩ | ⟨⟨n, hn⟩, hna⟩
            · refine Set.mem_iUnion.mpr ⟨n, ?_⟩
              have hnf' : x ∉ f n := fun h ↦ hnf ⟨n, h⟩
              rw [hf n, Set.mem_symmDiff] at hnf'
              tauto
            · refine Set.mem_iUnion.mpr ⟨n, ?_⟩
              have hnA : x ∉ A n := fun h ↦ hna ⟨n, h⟩
              rw [hf n, Set.mem_symmDiff] at hn
              tauto
          exact measure_mono_null hsub (iUnion_mem_nullSets hN |>.2 θ)
      · exact (symmDiff_symmDiff_cancel_left (⋃ n, A n) (⋃ n, f n)).symm
  · rintro ⟨A, hA, N, hN, rfl⟩
    rw [nullAugment_eq_generateFrom_union]
    exact @MeasurableSet.symmDiff X
      (MeasurableSpace.generateFrom ({A : Set X | MeasurableSet[m] A} ∪ nullSets P)) A N
      (MeasurableSpace.measurableSet_generateFrom (Or.inl hA))
      (MeasurableSpace.measurableSet_generateFrom (Or.inr hN))

/-- Given `m₁ ≤ m₀` and `m₂ ≤ m₀`, `m₁ ≤ nullAugment P m₂` holds if and only if every
`m₁`-measurable set agrees `P θ`-almost everywhere (for all `θ`) with an `m₂`-measurable set. -/
theorem le_nullAugment_iff_forall_exists_symmDiff (P : Θ → Measure[m₀] X)
    {m₁ m₂ : MeasurableSpace X} (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀) :
    m₁ ≤ nullAugment P m₂ ↔
      ∀ A : Set X, MeasurableSet[m₁] A →
        ∃ B : Set X, MeasurableSet[m₂] B ∧ ∀ θ : Θ, P θ (symmDiff A B) = 0 := by
  constructor
  · intro hle A hA
    obtain ⟨B, hB, N, hN, hAB⟩ :=
      (measurableSet_nullAugment_iff_exists_symmDiff hm₂).mp (hle A hA)
    refine ⟨B, hB, fun θ ↦ ?_⟩
    have hsym : symmDiff A B = N := by
      rw [hAB, symmDiff_comm B N, symmDiff_symmDiff_cancel_right]
    rw [hsym]
    exact hN.2 θ
  · intro h A hA
    obtain ⟨B, hB, hnull⟩ := h A hA
    refine (measurableSet_nullAugment_iff_exists_symmDiff hm₂).mpr ?_
    refine ⟨B, hB, symmDiff B A, ⟨(hm₂ B hB).symmDiff (hm₁ A hA), fun θ ↦ ?_⟩, ?_⟩
    · rw [symmDiff_comm B A]
      exact hnull θ
    · exact (symmDiff_symmDiff_cancel_left B A).symm

end NullAugmentAPI

/-! ### Domination, Equivalence of Families, and Densities -/

section FamiliesAndDensities

/-- `FamilyAC M₁ M₂` means that every measurable set null for all `M₂ j` is null for all `M₁ i`.
-/
def FamilyAC {X I₁ I₂ : Type*} [MeasurableSpace X]
    (M₁ : I₁ → Measure X) (M₂ : I₂ → Measure X) : Prop :=
  ∀ E : Set X, MeasurableSet E → (∀ j, M₂ j E = 0) → ∀ i, M₁ i E = 0

/-- Definitional unfolding of `FamilyAC`. -/
theorem familyAC_def {X I₁ I₂ : Type*} [MeasurableSpace X]
    (M₁ : I₁ → Measure X) (M₂ : I₂ → Measure X) :
    FamilyAC M₁ M₂ ↔ ∀ E : Set X, MeasurableSet E → (∀ j, M₂ j E = 0) → ∀ i, M₁ i E = 0 :=
  Iff.rfl

/-- Characterization of `FamilyAC`. -/
@[simp, grind =]
theorem familyAC_iff {X I₁ I₂ : Type*} [MeasurableSpace X]
    (M₁ : I₁ → Measure X) (M₂ : I₂ → Measure X) :
    FamilyAC M₁ M₂ ↔ ∀ E : Set X, MeasurableSet E → (∀ j, M₂ j E = 0) → ∀ i, M₁ i E = 0 :=
  Iff.rfl

/-- Reflexivity of `FamilyAC`. -/
theorem FamilyAC.rfl {X I : Type*} [MeasurableSpace X] (M : I → Measure X) :
    FamilyAC M M :=
  fun _ _ h i ↦ h i

/-- Transitivity of `FamilyAC`. -/
theorem FamilyAC.trans {X I₁ I₂ I₃ : Type*} [MeasurableSpace X]
    {M₁ : I₁ → Measure X} {M₂ : I₂ → Measure X} {M₃ : I₃ → Measure X}
    (h₁₂ : FamilyAC M₁ M₂) (h₂₃ : FamilyAC M₂ M₃) : FamilyAC M₁ M₃ :=
  fun E hE h3 i ↦ h₁₂ E hE (h₂₃ E hE h3) i

/-- Two families of measures `M₁` and `M₂` are equivalent (`FamilyEquiv`) when they dominate
each other. -/
def FamilyEquiv {X I₁ I₂ : Type*} [MeasurableSpace X]
    (M₁ : I₁ → Measure X) (M₂ : I₂ → Measure X) : Prop :=
  FamilyAC M₁ M₂ ∧ FamilyAC M₂ M₁

/-- Definitional unfolding of `FamilyEquiv`. -/
theorem familyEquiv_def {X I₁ I₂ : Type*} [MeasurableSpace X]
    (M₁ : I₁ → Measure X) (M₂ : I₂ → Measure X) :
    FamilyEquiv M₁ M₂ ↔ FamilyAC M₁ M₂ ∧ FamilyAC M₂ M₁ :=
  Iff.rfl

/-- Characterization of `FamilyEquiv`. -/
@[simp, grind =]
theorem familyEquiv_iff {X I₁ I₂ : Type*} [MeasurableSpace X]
    (M₁ : I₁ → Measure X) (M₂ : I₂ → Measure X) :
    FamilyEquiv M₁ M₂ ↔ FamilyAC M₁ M₂ ∧ FamilyAC M₂ M₁ :=
  Iff.rfl

/-- Symmetry of `FamilyEquiv`. -/
theorem FamilyEquiv.symm {X I₁ I₂ : Type*} [MeasurableSpace X]
    {M₁ : I₁ → Measure X} {M₂ : I₂ → Measure X} (h : FamilyEquiv M₁ M₂) :
    FamilyEquiv M₂ M₁ :=
  ⟨h.2, h.1⟩

/-- Transitivity of `FamilyEquiv`. -/
theorem FamilyEquiv.trans {X I₁ I₂ I₃ : Type*} [MeasurableSpace X]
    {M₁ : I₁ → Measure X} {M₂ : I₂ → Measure X} {M₃ : I₃ → Measure X}
    (h₁₂ : FamilyEquiv M₁ M₂) (h₂₃ : FamilyEquiv M₂ M₃) : FamilyEquiv M₁ M₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- `ModelAC P μ` states that every measurable `μ`-null set is `P θ`-null for all `θ`. -/
def ModelAC {X Θ : Type*} [MeasurableSpace X] (P : Θ → Measure X) (μ : Measure X) : Prop :=
  ∀ E : Set X, MeasurableSet E → μ E = 0 → ∀ θ : Θ, P θ E = 0

/-- Definitional unfolding of `ModelAC`. -/
theorem modelAC_def {X Θ : Type*} [MeasurableSpace X] (P : Θ → Measure X) (μ : Measure X) :
    ModelAC P μ ↔ ∀ E : Set X, MeasurableSet E → μ E = 0 → ∀ θ : Θ, P θ E = 0 :=
  Iff.rfl

/-- `ModelAC P μ` holds if and only if `P θ ≪ μ` for every `θ`. -/
@[simp, grind =]
theorem modelAC_iff_forall_absolutelyContinuous {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (μ : Measure X) :
    ModelAC P μ ↔ ∀ θ : Θ, P θ ≪ μ := by
  constructor
  · intro h θ
    refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ h s hs hμs θ
  · intro h E _ hμE θ
    exact h θ hμE

/-- `ModelEquivMeasure P μ` means that `μ` and the family `P` share the same measurable null
sets. -/
def ModelEquivMeasure {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (μ : Measure X) : Prop :=
  (∀ E : Set X, MeasurableSet E → μ E = 0 → ∀ θ : Θ, P θ E = 0) ∧
    (∀ E : Set X, MeasurableSet E → (∀ θ : Θ, P θ E = 0) → μ E = 0)

/-- Definitional unfolding of `ModelEquivMeasure`. -/
theorem modelEquivMeasure_def {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (μ : Measure X) :
    ModelEquivMeasure P μ ↔
      (∀ E : Set X, MeasurableSet E → μ E = 0 → ∀ θ : Θ, P θ E = 0) ∧
        (∀ E : Set X, MeasurableSet E → (∀ θ : Θ, P θ E = 0) → μ E = 0) :=
  Iff.rfl

/-- Characterization of `ModelEquivMeasure`. -/
@[simp, grind =]
theorem modelEquivMeasure_iff {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (μ : Measure X) :
    ModelEquivMeasure P μ ↔
      (∀ E : Set X, MeasurableSet E → μ E = 0 → ∀ θ : Θ, P θ E = 0) ∧
        (∀ E : Set X, MeasurableSet E → (∀ θ : Θ, P θ E = 0) → μ E = 0) :=
  Iff.rfl

/-- Equivalent families have identical `nullSets`. -/
theorem nullSets_eq_of_familyEquiv {X Θ₁ Θ₂ : Type*} {m₀ : MeasurableSpace X}
    {P : Θ₁ → Measure[m₀] X} {Q : Θ₂ → Measure[m₀] X} (h : FamilyEquiv P Q) :
    nullSets P = nullSets Q := by
  ext N
  exact ⟨fun ⟨hNm, hN⟩ ↦ ⟨hNm, h.2 N hNm hN⟩, fun ⟨hNm, hN⟩ ↦ ⟨hNm, h.1 N hNm hN⟩⟩

/-- Equivalent families induce identical `nullAugment` $\sigma$-algebras. -/
theorem nullAugment_eq_of_familyEquiv {X Θ₁ Θ₂ : Type*} {m₀ : MeasurableSpace X}
    {P : Θ₁ → Measure[m₀] X} {Q : Θ₂ → Measure[m₀] X} (h : FamilyEquiv P Q)
    (m : MeasurableSpace X) :
    nullAugment P m = nullAugment Q m := by
  rw [nullAugment_def, nullAugment_def, nullSets_eq_of_familyEquiv h]

/-- If `T` is already `P`-sufficient, `FamilyEquiv P Q`, every `Q θ₂` belongs to `P`, and `T` is
minimal sufficient for `Q`, then `T` is minimal sufficient for `P`. -/
theorem isMinimalSufficientStat_of_familyEquiv {X : Type u₁} {Y : Type u₂} {Θ₁ Θ₂ : Type*}
    {m₀ : MeasurableSpace X} [MeasurableSpace Y] {P : Θ₁ → Measure[m₀] X}
    {Q : Θ₂ → Measure[m₀] X} {T : X → Y} (hT : IsSufficientStat P T) (heq : FamilyEquiv P Q)
    (hQ : IsMinimalSufficientStat Q T) (hPQ : ∀ θ₂ : Θ₂, ∃ θ₁ : Θ₁, Q θ₂ = P θ₁)
    [MeasurableEq Y] :
    IsMinimalSufficientStat P T := by
  refine ⟨hT, fun {S} _ U hU ↦ ?_⟩
  have hUQ : IsSufficientStat Q U := by
    refine ⟨hU.1, fun E hE ↦ ?_⟩
    obtain ⟨κ, hκ, hcond⟩ := hU.2 E hE
    refine ⟨κ, hκ, fun θ₂ ↦ ?_⟩
    obtain ⟨θ₁, hθ⟩ := hPQ θ₂
    rw [hθ]
    exact hcond θ₁
  obtain ⟨f, hf, hae⟩ := hQ.2 U hUQ
  refine ⟨f, hf, fun θ₁ ↦ ?_⟩
  have hmeas_ne : MeasurableSet {x : X | T x ≠ f (U x)} :=
    ((hT.1.prodMk (hf.comp hU.1)) measurableSet_diagonal).compl
  rw [EventuallyEq, ae_iff]
  refine heq.1 _ hmeas_ne (fun θ₂ ↦ ?_) θ₁
  simpa [EventuallyEq, ae_iff] using hae θ₂

/-- A measurable nonnegative function `f : X → ℝ` is a density of `ν` with respect to `μ` when
`ν = μ.withDensity (fun x ↦ ENNReal.ofReal (f x))`. -/
def IsDensity {X : Type*} [MeasurableSpace X] (ν μ : Measure X) (f : X → ℝ) : Prop :=
  Measurable f ∧ (∀ x : X, 0 ≤ f x) ∧ ν = μ.withDensity (fun x ↦ ENNReal.ofReal (f x))

/-- Definitional unfolding of `IsDensity`. -/
theorem isDensity_def {X : Type*} [MeasurableSpace X] (ν μ : Measure X) (f : X → ℝ) :
    IsDensity ν μ f ↔
      Measurable f ∧ (∀ x : X, 0 ≤ f x) ∧ ν = μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) :=
  Iff.rfl

/-- Characterization of `IsDensity`. -/
@[simp, grind =]
theorem isDensity_iff {X : Type*} [MeasurableSpace X] (ν μ : Measure X) (f : X → ℝ) :
    IsDensity ν μ f ↔
      Measurable f ∧ (∀ x : X, 0 ≤ f x) ∧ ν = μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) :=
  Iff.rfl

theorem IsDensity.measurable {X : Type*} [MeasurableSpace X] {ν μ : Measure X} {f : X → ℝ}
    (hf : IsDensity ν μ f) : Measurable f :=
  hf.1

theorem IsDensity.nonneg {X : Type*} [MeasurableSpace X] {ν μ : Measure X} {f : X → ℝ}
    (hf : IsDensity ν μ f) : ∀ x : X, 0 ≤ f x :=
  hf.2.1

theorem IsDensity.withDensity_eq {X : Type*} [MeasurableSpace X] {ν μ : Measure X} {f : X → ℝ}
    (hf : IsDensity ν μ f) : ν = μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) :=
  hf.2.2

/-- A measure admitting a density with respect to `μ` is absolutely continuous with respect
to `μ`. -/
theorem IsDensity.absolutelyContinuous {X : Type*} [MeasurableSpace X] {ν μ : Measure X}
    {f : X → ℝ} (hf : IsDensity ν μ f) : ν ≪ μ := by
  rw [hf.withDensity_eq]
  exact withDensity_absolutelyContinuous _ _

/-- A density of a finite measure `ν` with respect to `μ` is `μ`-integrable. -/
theorem IsDensity.integrable {X : Type*} [MeasurableSpace X] {ν μ : Measure X} {f : X → ℝ}
    [IsFiniteMeasure ν] (hf : IsDensity ν μ f) : Integrable f μ :=
  TauCeti.Probability.integrable_of_eq_withDensity hf.withDensity_eq hf.measurable.aemeasurable
    (ae_of_all _ hf.nonneg)

/-- For a finite measure `ν` with density `f` w.r.t. `μ`, the real measure of any measurable set
`s` equals the set integral of `f` over `s`. -/
theorem IsDensity.measureReal_eq_setIntegral {X : Type*} [MeasurableSpace X] {ν μ : Measure X}
    {f : X → ℝ} [IsFiniteMeasure ν] (hf : IsDensity ν μ f) {s : Set X} (hs : MeasurableSet s) :
    ν.real s = ∫ x in s, f x ∂μ := by
  rw [measureReal_def, hf.withDensity_eq, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn (ae_of_all _ hf.nonneg),
    ENNReal.toReal_ofReal (integral_nonneg hf.nonneg)]

/-- For a probability measure `ν` with density `f` w.r.t. `μ`, the integral of `f` equals `1`. -/
theorem IsDensity.integral_eq_one {X : Type*} [MeasurableSpace X] {ν μ : Measure X} {f : X → ℝ}
    [IsProbabilityMeasure ν] (hf : IsDensity ν μ f) : ∫ x, f x ∂μ = 1 := by
  rw [← setIntegral_univ, ← hf.measureReal_eq_setIntegral MeasurableSet.univ, probReal_univ]

/-- Characterization of `IsDensity` for a finite measure `ν` via set integrals over measurable
sets. -/
theorem isDensity_iff_setIntegral {X : Type*} [MeasurableSpace X] {ν μ : Measure X} {f : X → ℝ}
    [IsFiniteMeasure ν] (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) :
    IsDensity ν μ f ↔
      Integrable f μ ∧ ∀ s : Set X, MeasurableSet s → ν.real s = ∫ x in s, f x ∂μ := by
  refine ⟨fun h ↦ ⟨h.integrable, fun s hs ↦ h.measureReal_eq_setIntegral hs⟩, ?_⟩
  rintro ⟨hint, hset⟩
  refine ⟨hf_meas, hf_nn, Measure.ext fun s hs ↦ ?_⟩
  rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
    (ae_of_all _ hf_nn), ← hset s hs, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν s)]

/-- Every `σ`-finite measure `ν` absolutely continuous with respect to a `σ`-finite measure `μ`
admits a real-valued measurable nonnegative density `f`. -/
theorem exists_isDensity_of_absolutelyContinuous {X : Type*} [MeasurableSpace X]
    {ν μ : Measure X} [SigmaFinite ν] [SigmaFinite μ] (h : ν ≪ μ) :
    ∃ f : X → ℝ, IsDensity ν μ f := by
  refine ⟨fun x ↦ (ν.rnDeriv μ x).toReal, (Measure.measurable_rnDeriv ν μ).ennreal_toReal,
    fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν μ h]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top ν μ] with x hx
  exact (ENNReal.ofReal_toReal hx.ne).symm

/-- Two densities of the same measure `ν` with respect to a `σ`-finite measure `μ` agree
`μ`-almost everywhere. -/
theorem IsDensity.ae_eq {X : Type*} [MeasurableSpace X] {ν μ : Measure X} [SigmaFinite μ]
    {f₁ f₂ : X → ℝ} (h₁ : IsDensity ν μ f₁) (h₂ : IsDensity ν μ f₂) : f₁ =ᵐ[μ] f₂ := by
  have heq : μ.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)) =
      μ.withDensity (fun x ↦ ENNReal.ofReal (f₂ x)) :=
    h₁.withDensity_eq.symm.trans h₂.withDensity_eq
  have h_enn : (fun x ↦ ENNReal.ofReal (f₁ x)) =ᵐ[μ] (fun x ↦ ENNReal.ofReal (f₂ x)) :=
    (withDensity_eq_iff_of_sigmaFinite h₁.measurable.ennreal_ofReal.aemeasurable
      h₂.measurable.ennreal_ofReal.aemeasurable).mp heq
  filter_upwards [h_enn] with x hx
  have hx' := congrArg ENNReal.toReal hx
  simpa [ENNReal.toReal_ofReal (h₁.nonneg x), ENNReal.toReal_ofReal (h₂.nonneg x)] using hx'

/-- Modifying a density on a `μ`-null set while preserving measurability and nonnegativity yields
another density of the same measure. -/
theorem IsDensity.congr_ae {X : Type*} [MeasurableSpace X] {ν μ : Measure X} {f₁ f₂ : X → ℝ}
    (h₁ : IsDensity ν μ f₁) (hf₂_meas : Measurable f₂) (hf₂_nn : ∀ x, 0 ≤ f₂ x)
    (hae : f₁ =ᵐ[μ] f₂) : IsDensity ν μ f₂ := by
  refine ⟨hf₂_meas, hf₂_nn, h₁.withDensity_eq.trans ?_⟩
  refine withDensity_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [hx]

end FamiliesAndDensities

/-! ### Proportionality Locus and Parameter-Space Topologies -/

section LocusAndTopologies

/-- The proportionality locus `propLocus f x Θ'` consisting of sample points `y` for which there
exists `h > 0` such that `f θ y = f θ x * h` for all `θ ∈ Θ'`. -/
def propLocus {X Θ : Type*} (f : Θ → X → ℝ) (x : X) (Θ' : Set Θ) : Set X :=
  {y : X | ∃ h : ℝ, 0 < h ∧ ∀ θ ∈ Θ', f θ y = f θ x * h}

/-- Definitional unfolding of `propLocus`. -/
theorem propLocus_def {X Θ : Type*} (f : Θ → X → ℝ) (x : X) (Θ' : Set Θ) :
    propLocus f x Θ' = {y : X | ∃ h : ℝ, 0 < h ∧ ∀ θ ∈ Θ', f θ y = f θ x * h} :=
  rfl

/-- Membership characterization for `propLocus`. -/
@[simp, grind =]
theorem mem_propLocus_iff {X Θ : Type*} {f : Θ → X → ℝ} {x y : X} {Θ' : Set Θ} :
    y ∈ propLocus f x Θ' ↔ ∃ h : ℝ, 0 < h ∧ ∀ θ ∈ Θ', f θ y = f θ x * h :=
  Iff.rfl

/-- The proportionality locus over the full parameter space `Set.univ`. -/
def propLocusUniv {X Θ : Type*} (f : Θ → X → ℝ) (x : X) : Set X :=
  propLocus f x Set.univ

/-- Definitional unfolding of `propLocusUniv`. -/
theorem propLocusUniv_def {X Θ : Type*} (f : Θ → X → ℝ) (x : X) :
    propLocusUniv f x = propLocus f x Set.univ :=
  rfl

/-- Membership characterization for `propLocusUniv`. -/
@[simp, grind =]
theorem mem_propLocusUniv_iff {X Θ : Type*} {f : Θ → X → ℝ} {x y : X} :
    y ∈ propLocusUniv f x ↔ ∃ h : ℝ, 0 < h ∧ ∀ θ : Θ, f θ y = f θ x * h := by
  simp [propLocusUniv]

/-- Every point belongs to its own proportionality locus (with constant `1`). -/
theorem self_mem_propLocus {X Θ : Type*} (f : Θ → X → ℝ) (x : X) (Θ' : Set Θ) :
    x ∈ propLocus f x Θ' :=
  ⟨1, one_pos, fun _ _ ↦ (mul_one _).symm⟩

/-- `propLocus f x` is antitone in the parameter subset `Θ'`. -/
theorem propLocus_anti {X Θ : Type*} (f : Θ → X → ℝ) (x : X) {Θ₁ Θ₂ : Set Θ} (h : Θ₁ ⊆ Θ₂) :
    propLocus f x Θ₂ ⊆ propLocus f x Θ₁ :=
  fun _ ⟨c, hc, hc_eq⟩ ↦ ⟨c, hc, fun θ hθ ↦ hc_eq θ (h hθ)⟩

/-- Total-variation distance on parameter space `Θ` induced by a family `P : Θ → Measure X`. -/
noncomputable def tvDistModel {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (θ₁ θ₂ : Θ) : ℝ :=
  sSup {r : ℝ | ∃ E : Set X, MeasurableSet E ∧ r = |(P θ₁).real E - (P θ₂).real E|}

/-- Definitional unfolding of `tvDistModel`. -/
theorem tvDistModel_def {X Θ : Type*} [MeasurableSpace X] (P : Θ → Measure X) (θ₁ θ₂ : Θ) :
    tvDistModel P θ₁ θ₂ =
      sSup {r : ℝ | ∃ E : Set X, MeasurableSet E ∧ r = |(P θ₁).real E - (P θ₂).real E|} :=
  rfl

private lemma bddAbove_tvDistModel_set {X Θ : Type*} [MeasurableSpace X] (P : Θ → Measure X)
    [∀ θ, IsFiniteMeasure (P θ)] (θ₁ θ₂ : Θ) :
    BddAbove {r : ℝ | ∃ E : Set X, MeasurableSet E ∧ r = |(P θ₁).real E - (P θ₂).real E|} := by
  refine ⟨(P θ₁).real Set.univ + (P θ₂).real Set.univ, ?_⟩
  rintro r ⟨E, _, rfl⟩
  calc
    |(P θ₁).real E - (P θ₂).real E|
      ≤ |(P θ₁).real E| + |(P θ₂).real E| := abs_sub _ _
    _ = (P θ₁).real E + (P θ₂).real E := by
        rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
    _ ≤ (P θ₁).real Set.univ + (P θ₂).real Set.univ :=
        add_le_add (measureReal_mono (subset_univ E)) (measureReal_mono (subset_univ E))

theorem tvDistModel_nonneg {X Θ : Type*} [MeasurableSpace X] (P : Θ → Measure X)
    [∀ θ, IsFiniteMeasure (P θ)] (θ₁ θ₂ : Θ) :
    0 ≤ tvDistModel P θ₁ θ₂ := by
  have hmem : (0 : ℝ) ∈
      {r : ℝ | ∃ E : Set X, MeasurableSet E ∧ r = |(P θ₁).real E - (P θ₂).real E|} :=
    ⟨∅, MeasurableSet.empty, by simp⟩
  exact le_csSup (bddAbove_tvDistModel_set P θ₁ θ₂) hmem

@[simp]
theorem tvDistModel_self {X Θ : Type*} [MeasurableSpace X] (P : Θ → Measure X) (θ : Θ) :
    tvDistModel P θ θ = 0 := by
  have hset : {r : ℝ | ∃ E : Set X, MeasurableSet E ∧ r = |(P θ).real E - (P θ).real E|} = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, sub_self, abs_zero]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨∅, MeasurableSet.empty, h⟩⟩
  rw [tvDistModel_def, hset, csSup_singleton]

theorem tvDistModel_comm {X Θ : Type*} [MeasurableSpace X] (P : Θ → Measure X) (θ₁ θ₂ : Θ) :
    tvDistModel P θ₁ θ₂ = tvDistModel P θ₂ θ₁ := by
  simp only [tvDistModel_def, abs_sub_comm]

theorem abs_measureReal_sub_le_tvDistModel {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) [∀ θ, IsFiniteMeasure (P θ)] {θ₁ θ₂ : Θ} {E : Set X}
    (hE : MeasurableSet E) :
    |(P θ₁).real E - (P θ₂).real E| ≤ tvDistModel P θ₁ θ₂ :=
  le_csSup (bddAbove_tvDistModel_set P θ₁ θ₂) ⟨E, hE, rfl⟩

theorem tvDistModel_le_iff {X Θ : Type*} [MeasurableSpace X] (P : Θ → Measure X)
    [∀ θ, IsFiniteMeasure (P θ)] {θ₁ θ₂ : Θ} {c : ℝ} :
    tvDistModel P θ₁ θ₂ ≤ c ↔
      0 ≤ c ∧ ∀ E : Set X, MeasurableSet E → |(P θ₁).real E - (P θ₂).real E| ≤ c := by
  refine ⟨fun h ↦ ⟨(tvDistModel_nonneg P θ₁ θ₂).trans h,
    fun E hE ↦ (abs_measureReal_sub_le_tvDistModel P hE).trans h⟩, fun ⟨_, h⟩ ↦ ?_⟩
  refine csSup_le ⟨0, ⟨∅, MeasurableSet.empty, by simp⟩⟩ ?_
  rintro r ⟨E, hE, rfl⟩
  exact h E hE

theorem tvDistModel_triangle {X Θ : Type*} [MeasurableSpace X] (P : Θ → Measure X)
    [∀ θ, IsFiniteMeasure (P θ)] (θ₁ θ₂ θ₃ : Θ) :
    tvDistModel P θ₁ θ₃ ≤ tvDistModel P θ₁ θ₂ + tvDistModel P θ₂ θ₃ := by
  rw [tvDistModel_le_iff P]
  refine ⟨add_nonneg (tvDistModel_nonneg P θ₁ θ₂) (tvDistModel_nonneg P θ₂ θ₃), fun E hE ↦ ?_⟩
  calc
    |(P θ₁).real E - (P θ₃).real E|
      ≤ |(P θ₁).real E - (P θ₂).real E| + |(P θ₂).real E - (P θ₃).real E| := abs_sub_le _ _ _
    _ ≤ tvDistModel P θ₁ θ₂ + tvDistModel P θ₂ θ₃ :=
        add_le_add (abs_measureReal_sub_le_tvDistModel P hE)
          (abs_measureReal_sub_le_tvDistModel P hE)

/-- The total-variation pseudometric space on `Θ` induced by a finite-measure model `P`. -/
@[instance_reducible]
noncomputable def tvPseudometric {X Θ : Type*} [MeasurableSpace X] (P : Θ → Measure X)
    [∀ θ, IsFiniteMeasure (P θ)] : PseudoMetricSpace Θ where
  dist := tvDistModel P
  dist_self := tvDistModel_self P
  dist_comm := tvDistModel_comm P
  dist_triangle := tvDistModel_triangle P

/-- The topology on `Θ` induced by the total-variation pseudometric `tvPseudometric P`. -/
@[instance_reducible]
noncomputable def tvTopology {X Θ : Type*} [MeasurableSpace X] (P : Θ → Measure X)
    [∀ θ, IsFiniteMeasure (P θ)] : TopologicalSpace Θ :=
  (tvPseudometric P).toUniformSpace.toTopologicalSpace

/-- Characterization of open sets in `tvTopology P` via open `tvDistModel P`-balls. -/
theorem isOpen_tvTopology_iff {X Θ : Type*} [MeasurableSpace X] (P : Θ → Measure X)
    [∀ θ, IsFiniteMeasure (P θ)] {U : Set Θ} :
    @IsOpen Θ (tvTopology P) U ↔
      ∀ θ ∈ U, ∃ ε : ℝ, 0 < ε ∧ ∀ θ' : Θ, tvDistModel P θ θ' < ε → θ' ∈ U := by
  let _ : PseudoMetricSpace Θ := tvPseudometric P
  have h := @Metric.isOpen_iff Θ _ U
  change @IsOpen Θ (tvTopology P) U ↔
    ∀ θ ∈ U, ∃ ε : ℝ, 0 < ε ∧ ∀ θ' : Θ, tvDistModel P θ θ' < ε → θ' ∈ U
  rw [h]
  simp only [Metric.mem_ball, Set.subset_def]
  change (∀ x ∈ U, ∃ ε > 0, ∀ y, tvDistModel P y x < ε → y ∈ U) ↔ _
  constructor
  · intro hU θ hθ
    obtain ⟨ε, hε, hball⟩ := hU θ hθ
    exact ⟨ε, hε, fun θ' hlt ↦ hball θ' (by rwa [tvDistModel_comm])⟩
  · intro hU θ hθ
    obtain ⟨ε, hε, hball⟩ := hU θ hθ
    exact ⟨ε, hε, fun θ' hlt ↦ hball θ' (by rwa [tvDistModel_comm])⟩

/-- The initial topology `τ⟨P⟩` on `Θ`, defined as the coarsest topology making
`θ ↦ (P θ).real E` continuous for every measurable `E : Set X`. -/
@[instance_reducible]
def initTop {X Θ : Type*} [MeasurableSpace X] (P : Θ → Measure X) : TopologicalSpace Θ :=
  ⨅ (E : Set X) (_ : MeasurableSet E), TopologicalSpace.induced (fun θ ↦ (P θ).real E) inferInstance

/-- Definitional unfolding of `initTop`. -/
theorem initTop_def {X Θ : Type*} [MeasurableSpace X] (P : Θ → Measure X) :
    initTop P =
      ⨅ (E : Set X) (_ : MeasurableSet E),
        TopologicalSpace.induced (fun θ ↦ (P θ).real E) inferInstance :=
  rfl

/-- For every measurable `E : Set X`, the evaluation map `θ ↦ (P θ).real E` is continuous with
respect to `initTop P`. -/
theorem continuous_measureReal_initTop {X Θ : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) {E : Set X} (hE : MeasurableSet E) :
    @Continuous Θ ℝ (initTop P) _ (fun θ ↦ (P θ).real E) := by
  have hle : initTop P ≤ TopologicalSpace.induced (fun θ ↦ (P θ).real E) inferInstance :=
    iInf₂_le E hE
  exact continuous_le_dom hle continuous_induced_dom

/-- Universal property of the initial topology `initTop P`: a topology `τ` is finer than
`initTop P` if and only if every evaluation map `θ ↦ (P θ).real E` is `τ`-continuous. -/
theorem le_initTop_iff {X Θ : Type*} [MeasurableSpace X] (P : Θ → Measure X)
    (τ : TopologicalSpace Θ) :
    τ ≤ initTop P ↔
      ∀ E : Set X, MeasurableSet E → @Continuous Θ ℝ τ _ (fun θ ↦ (P θ).real E) := by
  simp only [initTop_def, le_iInf_iff, continuous_iff_le_induced]

end LocusAndTopologies

end Papers.arxiv_2603_10288
