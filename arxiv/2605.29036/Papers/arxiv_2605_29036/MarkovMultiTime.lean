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

public import Papers.arxiv_2605_29036.RestrictedPaths

import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Bilinearity, Associativity, and Multi-Time Markovianisation (`M_F`)

Formalization of Sections 5.2, 5.3, and 5.4 (`\label{lem_bilinearity}`, and
`\label{subsec_markov_several_time}`) of Jules Pitcho,
*On the existence of Markovian measures on continuous paths* (`arXiv:2605.29036v2`):
left and right bilinearity of `tensorAt` with respect to kernel integration, associativity of
`tensorAt` along three consecutive intervals, commutativity of single-time Markovianisation
operators `M_{t₁}` and `M_{t₂}`, permutation invariance of `markovOpList`, and the multi-time
Markovianisation operator `markovOpFinset` (`M_F`) over finite sets of times `F : Finset ℝ`.

## Main declarations

- **Bilinearity (`\label{lem_bilinearity}` & Remark)**: `tensorAt_bind_left`,
  `tensorAt_bind_left_apply`, `tensorAt_bind_right`, `tensorAt_bind_right_apply`.
- **Associativity**: `tensorAt_assoc`.
- **Multi-time Markovianisation**: `markovOp_comm`,
  `markovOpList`, `markovOpList_perm`, `markovOpList_fin_perm`, `markovOpFinset`,
  `markovOpFinset_empty`, `markovOpFinset_singleton`, `markovOpFinset_insert_of_notMem`,
  `markovOp_markovOpFinset_of_mem`, `markovOpFinset_insert`, `markovOpFinset_union`,
  `markovOpFinset_comm`, `markovOpFinset_idem`, `markovOpList_eq_markovOpFinset_toFinset`,
  `isMarkovMeasure_iff_forall_finset`.

## Source correspondence

Source: `markov_measure_v4.tex` (`arXiv:2605.29036v2`),
Sections 5.2, 5.3, and `\label{subsec_markov_several_time}` (5.4).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_29036

open MeasureTheory ProbabilityTheory Filter Function Set TopologicalSpace Topology
open scoped ENNReal NNReal

private lemma sFinite_of_map_measurableEmbedding
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : MeasurableEmbedding f) {μ : Measure X} [SFinite (μ.map f)] :
    SFinite μ := by
  refine ⟨⟨fun n ↦ (sfiniteSeq (μ.map f) n).comap f, fun n ↦ ⟨?_⟩, ?_⟩⟩
  · rw [hf.comap_apply _ Set.univ]
    exact lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top _ _)
  · ext s hs; rw [Measure.sum_apply _ hs]
    calc μ s = (μ.map f).comap f s := by rw [hf.comap_map]
      _ = (μ.map f) (f '' s) := hf.comap_apply _ s
      _ = (Measure.sum (sfiniteSeq (μ.map f))) (f '' s) := by rw [sum_sfiniteSeq]
      _ = ∑' n, sfiniteSeq (μ.map f) n (f '' s) :=
          Measure.sum_apply _ (hf.measurableSet_image.mpr hs)
      _ = ∑' n, (sfiniteSeq (μ.map f) n).comap f s := by simp_rw [hf.comap_apply _ s]

private lemma measure_eq_of_map_measurableEmbedding
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : MeasurableEmbedding f) {μ₁ μ₂ : Measure X}
    (h : μ₁.map f = μ₂.map f) : μ₁ = μ₂ := by
  rw [← hf.comap_map μ₁, h, hf.comap_map μ₂]

private lemma isProbabilityMeasure_map_of_measurable {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → Y} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma kernel_map_comp_left {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (η : Kernel β γ) (κ : Kernel α β) {f : γ → δ}
    (hf : Measurable f) : (η ∘ₖ κ).map f = η.map f ∘ₖ κ := by
  ext a s hs
  rw [Kernel.map_apply' _ hf a hs, Kernel.comp_apply' _ _ a (hf hs), Kernel.comp_apply' _ _ a hs]
  simp_rw [Kernel.map_apply' _ hf _ hs]

/-! ### 1. Bilinearity and Associativity of the Tensor Product (Sections 5.2 and 5.3) -/

section BilinearityAndAssociativity

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [WeaklyLocallyCompactSpace Y]
  [SecondCountableTopology Y]

/-- Left bilinearity of `tensorAt` with respect to kernel composition `(α ∘ₘ μ)`. -/
theorem tensorAt_bind_left {Z : Type*} [MeasurableSpace Z]
    {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed)
    {I₁ I₂ I : Set ℝ} (hI : I₁ ∪ I₂ = I) [LocallyCompactSpace I₁] [LocallyCompactSpace I₂]
    {t : ℝ} (ht₁ : t ∈ I₁) (ht₂ : t ∈ I₂) (hle : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, t₁ ≤ t₂) {x : Y}
    (μ : Measure Z) (α : Kernel Z (PathRestriction Γ I₁)) [IsSFiniteKernel α]
    (η₂ : Measure (PathRestriction Γ I₂)) [SFinite η₂]
    (hα : ∀ᵐ z ∂μ, α z {γ | evalRestriction Γ t ht₁ γ ≠ x} = 0)
    (hη₂ : η₂ {γ | evalRestriction Γ t ht₂ γ ≠ x} = 0) :
    tensorAt Γ hI (α ∘ₘ μ) η₂ =
      Kernel.comapRight (α ×ₖ Kernel.const Z η₂)
        (measurableEmbedding_splitPair Γ hI ⟨t, ht₁⟩ ⟨t, ht₂⟩) ∘ₘ μ := by
  let hf := measurableEmbedding_splitPair Γ hI ⟨t, ht₁⟩ ⟨t, ht₂⟩
  refine (eq_tensorThrough_of_map_eq (comap_splitPair_eq Γ hI ⟨t, ht₁⟩ ⟨t, ht₂⟩) ?_).symm
  ext C hC
  rw [Measure.map_apply (measurable_splitPair Γ hI) hC,
    Measure.bind_apply (measurable_splitPair Γ hI hC) (Kernel.aemeasurable _),
    Measure.prod_apply hC,
    Measure.lintegral_bind α.aemeasurable (measurable_measure_prodMk_left hC).aemeasurable]
  refine lintegral_congr_ae ?_; filter_upwards [hα] with z hz
  rw [← Measure.map_apply (measurable_splitPair Γ hI) hC,
    comapRight_prod_apply_eq_tensorThrough hf α (Kernel.const Z η₂)
      (compl_eval_prod_subset_range_splitPair hΓ hI ht₁ ht₂ hle x) hz hη₂,
    Kernel.const_apply, ← tensorAt_def, map_tensorAt hΓ hI ht₁ ht₂ hle (α z) η₂ hz hη₂,
    Measure.prod_apply hC]

/-- Measurable-set evaluation formula for left bilinearity of `tensorAt`. -/
theorem tensorAt_bind_left_apply {Z : Type*} [MeasurableSpace Z]
    {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed)
    {I₁ I₂ I : Set ℝ} (hI : I₁ ∪ I₂ = I) [LocallyCompactSpace I₁] [LocallyCompactSpace I₂]
    {t : ℝ} (ht₁ : t ∈ I₁) (ht₂ : t ∈ I₂) (hle : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, t₁ ≤ t₂) {x : Y}
    (μ : Measure Z) (α : Kernel Z (PathRestriction Γ I₁)) [IsSFiniteKernel α]
    (η₂ : Measure (PathRestriction Γ I₂)) [SFinite η₂]
    (hα : ∀ᵐ z ∂μ, α z {γ | evalRestriction Γ t ht₁ γ ≠ x} = 0)
    (hη₂ : η₂ {γ | evalRestriction Γ t ht₂ γ ≠ x} = 0)
    {B : Set (PathRestriction Γ I)} (hB : MeasurableSet B) :
    tensorAt Γ hI (α ∘ₘ μ) η₂ B = ∫⁻ z, tensorAt Γ hI (α z) η₂ B ∂μ := by
  let hf := measurableEmbedding_splitPair Γ hI ⟨t, ht₁⟩ ⟨t, ht₂⟩
  rw [tensorAt_bind_left hΓ hI ht₁ ht₂ hle μ α η₂ hα hη₂,
    Measure.bind_apply hB (Kernel.aemeasurable _)]
  refine lintegral_congr_ae ?_; filter_upwards [hα] with z hz
  rw [comapRight_prod_apply_eq_tensorThrough hf α (Kernel.const Z η₂)
    (compl_eval_prod_subset_range_splitPair hΓ hI ht₁ ht₂ hle x) hz hη₂,
    Kernel.const_apply, ← tensorAt_def]

/-- Right bilinearity of `tensorAt` with respect to kernel composition `(β ∘ₘ μ)`. -/
theorem tensorAt_bind_right {Z : Type*} [MeasurableSpace Z]
    {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed)
    {I₁ I₂ I : Set ℝ} (hI : I₁ ∪ I₂ = I) [LocallyCompactSpace I₁] [LocallyCompactSpace I₂]
    {t : ℝ} (ht₁ : t ∈ I₁) (ht₂ : t ∈ I₂) (hle : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, t₁ ≤ t₂) {x : Y}
    (μ : Measure Z) [SFinite μ] (η₁ : Measure (PathRestriction Γ I₁)) [SFinite η₁]
    (β : Kernel Z (PathRestriction Γ I₂)) [IsSFiniteKernel β]
    (hη₁ : η₁ {γ | evalRestriction Γ t ht₁ γ ≠ x} = 0)
    (hβ : ∀ᵐ z ∂μ, β z {γ | evalRestriction Γ t ht₂ γ ≠ x} = 0) :
    tensorAt Γ hI η₁ (β ∘ₘ μ) =
      Kernel.comapRight (Kernel.const Z η₁ ×ₖ β)
        (measurableEmbedding_splitPair Γ hI ⟨t, ht₁⟩ ⟨t, ht₂⟩) ∘ₘ μ := by
  let hf := measurableEmbedding_splitPair Γ hI ⟨t, ht₁⟩ ⟨t, ht₂⟩
  refine (eq_tensorThrough_of_map_eq (comap_splitPair_eq Γ hI ⟨t, ht₁⟩ ⟨t, ht₂⟩) ?_).symm
  ext C hC
  rw [Measure.map_apply (measurable_splitPair Γ hI) hC,
    Measure.bind_apply (measurable_splitPair Γ hI hC) (Kernel.aemeasurable _),
    Measure.prod_apply_symm hC,
    Measure.lintegral_bind β.aemeasurable (measurable_measure_prodMk_right hC).aemeasurable]
  refine lintegral_congr_ae ?_; filter_upwards [hβ] with z hz
  rw [← Measure.map_apply (measurable_splitPair Γ hI) hC,
    comapRight_prod_apply_eq_tensorThrough hf (Kernel.const Z η₁) β
      (compl_eval_prod_subset_range_splitPair hΓ hI ht₁ ht₂ hle x) hη₁ hz,
    Kernel.const_apply, ← tensorAt_def, map_tensorAt hΓ hI ht₁ ht₂ hle η₁ (β z) hη₁ hz,
    Measure.prod_apply_symm hC]

/-- Measurable-set evaluation formula for right bilinearity of `tensorAt`. -/
theorem tensorAt_bind_right_apply {Z : Type*} [MeasurableSpace Z]
    {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed)
    {I₁ I₂ I : Set ℝ} (hI : I₁ ∪ I₂ = I) [LocallyCompactSpace I₁] [LocallyCompactSpace I₂]
    {t : ℝ} (ht₁ : t ∈ I₁) (ht₂ : t ∈ I₂) (hle : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, t₁ ≤ t₂) {x : Y}
    (μ : Measure Z) [SFinite μ] (η₁ : Measure (PathRestriction Γ I₁)) [SFinite η₁]
    (β : Kernel Z (PathRestriction Γ I₂)) [IsSFiniteKernel β]
    (hη₁ : η₁ {γ | evalRestriction Γ t ht₁ γ ≠ x} = 0)
    (hβ : ∀ᵐ z ∂μ, β z {γ | evalRestriction Γ t ht₂ γ ≠ x} = 0)
    {B : Set (PathRestriction Γ I)} (hB : MeasurableSet B) :
    tensorAt Γ hI η₁ (β ∘ₘ μ) B = ∫⁻ z, tensorAt Γ hI η₁ (β z) B ∂μ := by
  let hf := measurableEmbedding_splitPair Γ hI ⟨t, ht₁⟩ ⟨t, ht₂⟩
  rw [tensorAt_bind_right hΓ hI ht₁ ht₂ hle μ η₁ β hη₁ hβ,
    Measure.bind_apply hB (Kernel.aemeasurable _)]
  refine lintegral_congr_ae ?_; filter_upwards [hβ] with z hz
  rw [comapRight_prod_apply_eq_tensorThrough hf (Kernel.const Z η₁) β
    (compl_eval_prod_subset_range_splitPair hΓ hI ht₁ ht₂ hle x) hη₁ hz,
    Kernel.const_apply, ← tensorAt_def]

/-- Associativity of `tensorAt` along three consecutive intervals `I₁, I₂, I₃` meeting at `t₁`
and `t₂`. -/
theorem tensorAt_assoc {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed)
    {I₁ I₂ I₃ : Set ℝ} [LocallyCompactSpace I₁] [LocallyCompactSpace I₂] [LocallyCompactSpace I₃]
    [LocallyCompactSpace ↑(I₁ ∪ I₂)] [LocallyCompactSpace ↑(I₂ ∪ I₃)]
    {t₁ t₂ : ℝ} (ht₁₁ : t₁ ∈ I₁) (ht₁₂ : t₁ ∈ I₂) (ht₂₂ : t₂ ∈ I₂) (ht₂₃ : t₂ ∈ I₃)
    (hle₁₂ : ∀ a ∈ I₁, ∀ b ∈ I₂, a ≤ b) (hle₂₃ : ∀ b ∈ I₂, ∀ c ∈ I₃, b ≤ c) {x₁ x₂ : Y}
    (ν₁ : Measure (PathRestriction Γ I₁)) (ν₂ : Measure (PathRestriction Γ I₂))
    (ν₃ : Measure (PathRestriction Γ I₃)) [SFinite ν₁] [SFinite ν₂] [SFinite ν₃]
    (hν₁ : ν₁ {γ | evalRestriction Γ t₁ ht₁₁ γ ≠ x₁} = 0)
    (hν₂₁ : ν₂ {γ | evalRestriction Γ t₁ ht₁₂ γ ≠ x₁} = 0)
    (hν₂₂ : ν₂ {γ | evalRestriction Γ t₂ ht₂₂ γ ≠ x₂} = 0)
    (hν₃ : ν₃ {γ | evalRestriction Γ t₂ ht₂₃ γ ≠ x₂} = 0) :
    tensorAt Γ (union_assoc I₁ I₂ I₃).symm ν₁ (tensorAt Γ rfl ν₂ ν₃) =
      tensorAt Γ rfl (tensorAt Γ rfl ν₁ ν₂) ν₃ := by
  have hle₁_₂₃ : ∀ a ∈ I₁, ∀ b ∈ I₂ ∪ I₃, a ≤ b := fun a ha b hb ↦
    hb.elim (hle₁₂ a ha b) fun hb₃ ↦ (hle₁₂ a ha t₂ ht₂₂).trans (hle₂₃ t₂ ht₂₂ b hb₃)
  have hle₁₂_₃ : ∀ a ∈ I₁ ∪ I₂, ∀ c ∈ I₃, a ≤ c := fun a ha c hc ↦
    ha.elim (fun ha₁ ↦ (hle₁₂ a ha₁ t₂ ht₂₂).trans (hle₂₃ t₂ ht₂₂ c hc))
      (fun ha₂ ↦ hle₂₃ a ha₂ c hc)
  have hmap₂₃ : (tensorAt Γ rfl ν₂ ν₃).map (splitPair Γ rfl) = ν₂.prod ν₃ :=
    map_tensorAt hΓ rfl ht₂₂ ht₂₃ hle₂₃ ν₂ ν₃ hν₂₂ hν₃
  have _ : SFinite ((tensorAt Γ rfl ν₂ ν₃).map (splitPair Γ rfl)) := hmap₂₃ ▸ inferInstance
  have _ : SFinite (tensorAt Γ rfl ν₂ ν₃) :=
    sFinite_of_map_measurableEmbedding (measurableEmbedding_splitPair Γ rfl ⟨t₂, ht₂₂⟩ ⟨t₂, ht₂₃⟩)
  have hmap₁₂ : (tensorAt Γ rfl ν₁ ν₂).map (splitPair Γ rfl) = ν₁.prod ν₂ :=
    map_tensorAt hΓ rfl ht₁₁ ht₁₂ hle₁₂ ν₁ ν₂ hν₁ hν₂₁
  have _ : SFinite ((tensorAt Γ rfl ν₁ ν₂).map (splitPair Γ rfl)) := hmap₁₂ ▸ inferInstance
  have _ : SFinite (tensorAt Γ rfl ν₁ ν₂) :=
    sFinite_of_map_measurableEmbedding (measurableEmbedding_splitPair Γ rfl ⟨t₁, ht₁₁⟩ ⟨t₁, ht₁₂⟩)
  have hν₂₃_t₁ : tensorAt Γ rfl ν₂ ν₃ {γ | evalRestriction Γ t₁ (Or.inl ht₁₂) γ ≠ x₁} = 0 :=
    tensorThrough_null_fst (injective_splitPair Γ rfl)
      (comap_splitPair_eq Γ rfl ⟨t₂, ht₂₂⟩ ⟨t₂, ht₂₃⟩) ν₂ ν₃
      (tensorAt_hsupp hΓ rfl ht₂₂ ht₂₃ hle₂₃ hν₂₂ hν₃) hν₂₁
  have hν₁₂_t₂ : tensorAt Γ rfl ν₁ ν₂ {γ | evalRestriction Γ t₂ (Or.inr ht₂₂) γ ≠ x₂} = 0 :=
    tensorThrough_null_snd (injective_splitPair Γ rfl)
      (comap_splitPair_eq Γ rfl ⟨t₁, ht₁₁⟩ ⟨t₁, ht₁₂⟩) ν₁ ν₂
      (tensorAt_hsupp hΓ rfl ht₁₁ ht₁₂ hle₁₂ hν₁ hν₂₁) hν₂₂
  let fR : PathRestriction Γ (I₁ ∪ I₂ ∪ I₃) →
      PathRestriction Γ I₁ × (PathRestriction Γ I₂ × PathRestriction Γ I₃) :=
    Prod.map id (splitPair Γ rfl) ∘ splitPair Γ (union_assoc I₁ I₂ I₃).symm
  have hfR_emb : MeasurableEmbedding fR :=
    (MeasurableEmbedding.id.prodMap
      (measurableEmbedding_splitPair Γ rfl ⟨t₂, ht₂₂⟩ ⟨t₂, ht₂₃⟩)).comp
      (measurableEmbedding_splitPair Γ (union_assoc I₁ I₂ I₃).symm ⟨t₁, ht₁₁⟩ ⟨t₁, Or.inl ht₁₂⟩)
  refine measure_eq_of_map_measurableEmbedding hfR_emb ?_
  have hLHS : (tensorAt Γ (union_assoc I₁ I₂ I₃).symm ν₁ (tensorAt Γ rfl ν₂ ν₃)).map fR =
      ν₁.prod (ν₂.prod ν₃) := by
    rw [show fR = Prod.map id (splitPair Γ rfl) ∘ splitPair Γ (union_assoc I₁ I₂ I₃).symm from rfl,
      ← Measure.map_map (measurable_id.prodMap (measurable_splitPair Γ rfl))
        (measurable_splitPair Γ _),
      map_tensorAt hΓ (union_assoc I₁ I₂ I₃).symm ht₁₁ (Or.inl ht₁₂) hle₁_₂₃ ν₁ _ hν₁ hν₂₃_t₁,
      ← Measure.map_prod_map _ _ measurable_id (measurable_splitPair Γ rfl), Measure.map_id, hmap₂₃]
  have hfR_eq : fR = MeasurableEquiv.prodAssoc ∘
      (Prod.map (splitPair Γ rfl) id ∘ splitPair Γ rfl) := by ext γ ⟨s, hs⟩ <;> rfl
  have hRHS : (tensorAt Γ rfl (tensorAt Γ rfl ν₁ ν₂) ν₃).map fR = ν₁.prod (ν₂.prod ν₃) := by
    rw [hfR_eq,
      ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
        (((measurable_splitPair Γ rfl).prodMap measurable_id).comp (measurable_splitPair Γ rfl)),
      ← Measure.map_map ((measurable_splitPair Γ rfl).prodMap measurable_id)
        (measurable_splitPair Γ rfl),
      map_tensorAt hΓ rfl (Or.inr ht₂₂) ht₂₃ hle₁₂_₃ _ ν₃ hν₁₂_t₂ hν₃,
      ← Measure.map_prod_map _ _ (measurable_splitPair Γ rfl) measurable_id, Measure.map_id,
      hmap₁₂, Measure.prodAssoc_prod]
  exact hLHS.trans hRHS.symm

end BilinearityAndAssociativity

/-! ### 2. Multi-Time Markovianisation: Commutativity and Finite Sets (Section 5.4) -/

section MultiTimeMarkovOp

private lemma ae_ae_of_ae_bind {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {κ : Kernel α β} {s : Set β} (hs : MeasurableSet s)
    (h : (κ ∘ₘ μ) s = 0) : ∀ᵐ a ∂μ, κ a s = 0 := by
  rw [Measure.bind_apply hs κ.aemeasurable] at h
  exact (lintegral_eq_zero_iff (Kernel.measurable_coe κ hs)).mp h

private lemma isRadonDisintegration_comp {X Z W : Type*}
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace W]
    [MeasurableEq Z] [MeasurableSingletonClass W]
    {f : X → Z} {g : Z → W} (hf : Measurable f) (hg : Measurable g)
    {η : Measure X} {ν : Measure Z} {μ : Measure W} {κ : Kernel Z X} {ρ : Kernel W Z}
    (hκ : IsRadonDisintegration f η ν κ) (hρ : IsRadonDisintegration g ν μ ρ) :
    IsRadonDisintegration (g ∘ f) η μ (κ ∘ₖ ρ) := by
  have _ := hκ.isMarkovKernel; have _ := hρ.isMarkovKernel
  refine isRadonDisintegration_iff.mpr ⟨inferInstance, ?_, fun B hB ↦ ?_⟩
  · have hN_meas : MeasurableSet {z : Z | κ z (f ⁻¹' {z})ᶜ ≠ 0} := by
      have hneq : MeasurableSet {p : Z × X | p.1 ≠ f p.2} :=
        (measurableSet_eq_fun measurable_fst (hf.comp measurable_snd)).compl
      have hpre (z : Z) : Prod.mk z ⁻¹' {p : Z × X | p.1 ≠ f p.2} = (f ⁻¹' {z})ᶜ :=
        Set.ext fun _ ↦ by simp [eq_comm]
      have hm : Measurable (fun z : Z ↦ κ z (f ⁻¹' {z})ᶜ) := by
        simpa only [hpre] using Kernel.measurable_kernel_prodMk_left (κ := κ) hneq
      exact hm (measurableSet_singleton 0).compl
    have hae_κ : ∀ᵐ w ∂μ, ρ w {z : Z | κ z (f ⁻¹' {z})ᶜ ≠ 0} = 0 :=
      ae_ae_of_ae_bind hN_meas (hρ.bind_eq.symm ▸ ae_iff.mp hκ.ae_fiber_compl_null)
    filter_upwards [hρ.ae_fiber_compl_null, hae_κ] with w hwρ hwκ
    rw [Kernel.comp_apply' _ _ _ ((hg.comp hf) (measurableSet_singleton w)).compl]
    refine lintegral_eq_zero_iff (Kernel.measurable_coe κ
      ((hg.comp hf) (measurableSet_singleton w)).compl) |>.mpr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hwρ,
      measure_eq_zero_iff_ae_notMem.mp hwκ] with z hzg hzk
    have hgz : g z = w := by simpa using hzg
    have hsub : ((g ∘ f) ⁻¹' {w})ᶜ ⊆ (f ⁻¹' {z})ᶜ := fun x hx hfx ↦
      hx (by simp [Function.comp_apply, show f x = z from hfx, hgz])
    exact measure_mono_null hsub (not_not.mp hzk)
  · rw [← Measure.bind_apply hB (κ ∘ₖ ρ).aemeasurable, ← Measure.comp_assoc, hρ.bind_eq, hκ.bind_eq]

private lemma bind_prod_comp_right {Y Z X₁ X₂ : Type*}
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace X₁] [MeasurableSpace X₂]
    {π : Z → Y} (hπ : Measurable π) {ν : Measure Z} {μ : Measure Y}
    {ρ : Kernel Y Z} (hρ : IsRadonDisintegration π ν μ ρ)
    (A : Kernel Y X₁) (B : Kernel Z X₂) [IsMarkovKernel A] [IsMarkovKernel B] :
    (A ×ₖ (B ∘ₖ ρ)) ∘ₘ μ = (A.comap π hπ ×ₖ B) ∘ₘ ν := by
  have _ := hρ.isMarkovKernel; ext C hC
  rw [Measure.bind_apply hC (Kernel.aemeasurable _),
    Measure.bind_apply hC (Kernel.aemeasurable _), ← hρ.bind_eq,
    Measure.lintegral_bind ρ.aemeasurable (Kernel.measurable_coe _ hC).aemeasurable]
  refine lintegral_congr_ae ?_; filter_upwards [hρ.ae_fiber_compl_null] with y hy
  rw [Kernel.prod_apply' _ _ _ hC]
  have hB_meas : Measurable (fun p : X₁ × Z ↦ B p.2 (Prod.mk p.1 ⁻¹' C)) := by
    have hpre (p : X₁ × Z) :
        Prod.mk p ⁻¹' {q : (X₁ × Z) × X₂ | (q.1.1, q.2) ∈ C} = Prod.mk p.1 ⁻¹' C := rfl
    have hset : MeasurableSet {q : (X₁ × Z) × X₂ | (q.1.1, q.2) ∈ C} :=
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd) hC
    simpa only [hpre, Kernel.comap_apply] using
      Kernel.measurable_kernel_prodMk_left (κ := B.comap Prod.snd measurable_snd) hset
  have h1 : ∫⁻ x₁, (B ∘ₖ ρ) y (Prod.mk x₁ ⁻¹' C) ∂(A y) =
      ∫⁻ x₁, ∫⁻ z, B z (Prod.mk x₁ ⁻¹' C) ∂(ρ y) ∂(A y) :=
    lintegral_congr fun x₁ ↦ Kernel.comp_apply' B ρ y (measurable_prodMk_left hC)
  rw [h1, lintegral_lintegral_swap hB_meas.aemeasurable]
  refine lintegral_congr_ae ?_; filter_upwards [measure_eq_zero_iff_ae_notMem.mp hy] with z hz
  have hπz : π z = y := by simpa using hz
  rw [Kernel.prod_apply' _ _ _ hC, Kernel.comap_apply, hπz]

private lemma bind_prod_swap {W U₁ U₂ : Type*} [MeasurableSpace W] [MeasurableSpace U₁]
    [MeasurableSpace U₂] (m : Measure W) (K₁ : Kernel W U₁) (K₂ : Kernel W U₂)
    [IsMarkovKernel K₁] [IsMarkovKernel K₂] :
    (K₁ ×ₖ K₂) ∘ₘ m = ((K₂ ×ₖ K₁) ∘ₘ m).map Prod.swap := by
  ext C hC
  rw [Measure.map_apply measurable_swap hC, Measure.bind_apply hC (Kernel.aemeasurable _),
    Measure.bind_apply (measurable_swap hC) (Kernel.aemeasurable _)]
  refine lintegral_congr fun w ↦ ?_
  rw [Kernel.prod_apply, Kernel.prod_apply, ← Measure.map_apply measurable_swap hC,
    Measure.prod_swap]

private lemma bind_prod_comp_left {Y Z X₁ X₂ : Type*}
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace X₁] [MeasurableSpace X₂]
    {π : Z → Y} (hπ : Measurable π) {ν : Measure Z} {μ : Measure Y}
    {ρ : Kernel Y Z} (hρ : IsRadonDisintegration π ν μ ρ)
    (B : Kernel Z X₁) (A : Kernel Y X₂) [IsMarkovKernel B] [IsMarkovKernel A] :
    ((B ∘ₖ ρ) ×ₖ A) ∘ₘ μ = (B ×ₖ A.comap π hπ) ∘ₘ ν := by
  have _ := hρ.isMarkovKernel
  let A' : Kernel Z X₂ := A.comap π hπ
  calc ((B ∘ₖ ρ) ×ₖ A) ∘ₘ μ = ((A ×ₖ (B ∘ₖ ρ)) ∘ₘ μ).map Prod.swap := bind_prod_swap μ (B ∘ₖ ρ) A
    _ = ((A' ×ₖ B) ∘ₘ ν).map Prod.swap := by rw [bind_prod_comp_right hπ hρ A B]
    _ = (B ×ₖ A') ∘ₘ ν := (bind_prod_swap ν B A').symm

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

private def splitTriple (Γ : AdmissiblePathSpace Y) (t₁ t₂ : ℝ) (γ : Γ) :
    PathRestriction Γ (Set.Iic t₁) ×
      (PathRestriction Γ (Set.Icc t₁ t₂) × PathRestriction Γ (Set.Ici t₂)) :=
  (restrictTo Γ (Set.Iic t₁) γ, (restrictTo Γ (Set.Icc t₁ t₂) γ, restrictTo Γ (Set.Ici t₂) γ))

omit [MeasurableSpace Y] [BorelSpace Y] in
private lemma measurableEmbedding_splitTriple (Γ : AdmissiblePathSpace Y) {t₁ t₂ : ℝ}
    (hle : t₁ ≤ t₂) : MeasurableEmbedding (splitTriple Γ t₁ t₂) := by
  have _ : LocallyCompactSpace (Set.Icc t₁ t₂) := isClosed_Icc.locallyCompactSpace
  have _ : LocallyCompactSpace (Set.Ici t₂) := isClosed_Ici.locallyCompactSpace
  have heq : splitTriple Γ t₁ t₂ =
      Prod.map id (splitPair Γ (Set.Icc_union_Ici_eq_Ici hle)) ∘ splitAt Γ t₁ := by
    ext γ ⟨s, hs⟩ <;> rfl
  rw [heq]
  exact (MeasurableEmbedding.id.prodMap
    (measurableEmbedding_splitPair Γ (Set.Icc_union_Ici_eq_Ici hle)
      ⟨t₂, right_mem_Icc.mpr hle⟩ ⟨t₂, le_rfl⟩)).comp (measurableEmbedding_splitAt Γ t₁)

private lemma markovOp_comm_of_lt {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed)
    [Nonempty Γ] {μ : VagueRadon Y} {t₁ t₂ : ℝ} (hlt : t₁ < t₂)
    (η : MuInvariantMeasure Γ μ) :
    markovOp Γ hΓ μ t₂ (markovOp Γ hΓ μ t₁ η) =
      markovOp Γ hΓ μ t₁ (markovOp Γ hΓ μ t₂ η) := by
  have hle : t₁ ≤ t₂ := hlt.le
  have _ : LocallyCompactSpace (Set.Iic t₁) := isClosed_Iic.locallyCompactSpace
  have _ : LocallyCompactSpace (Set.Icc t₁ t₂) := isClosed_Icc.locallyCompactSpace
  have _ : LocallyCompactSpace (Set.Ici t₂) := isClosed_Ici.locallyCompactSpace
  have _ : LocallyCompactSpace (Set.Iic t₂) := isClosed_Iic.locallyCompactSpace
  have _ : LocallyCompactSpace (Set.Ici t₁) := isClosed_Ici.locallyCompactSpace
  have _ := locallyCompactSpace_pathRestriction Γ (I := Set.Iic t₁) ⟨t₁, le_rfl⟩
  have _ := locallyCompactSpace_pathRestriction Γ (I := Set.Ici t₂) ⟨t₂, le_rfl⟩
  have _ := secondCountableTopology_pathRestriction Γ (I := Set.Iic t₁)
  have _ := secondCountableTopology_pathRestriction Γ (I := Set.Ici t₂)
  let e₁₂ : Γ → Y × Y := fun γ ↦ (Γ.evalAt t₁ γ, Γ.evalAt t₂ γ)
  have he₁₂_meas : Measurable e₁₂ := (Γ.measurable_evalAt t₁).prodMk (Γ.measurable_evalAt t₂)
  let ν : Measure (Y × Y) := η.toMeasure.map e₁₂
  have hν_fst : ν.map Prod.fst = μ.toMeasure := by
    rw [Measure.map_map measurable_fst he₁₂_meas]; exact η.2 t₁
  have hν_snd : ν.map Prod.snd = μ.toMeasure := by
    rw [Measure.map_map measurable_snd he₁₂_meas]; exact η.2 t₂
  have _ : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ by
    have hK₁ : IsCompact (Prod.fst '' K) := hK.image continuous_fst
    calc ν K ≤ ν (Prod.fst ⁻¹' (Prod.fst '' K)) := measure_mono (subset_preimage_image _ _)
      _ = μ.toMeasure (Prod.fst '' K) := by
          rw [← hν_fst, Measure.map_apply measurable_fst hK₁.isClosed.measurableSet]
      _ < ⊤ := hK₁.measure_lt_top⟩
  have _ : Nonempty (Y × Y) := ⟨e₁₂ (Classical.arbitrary Γ)⟩
  obtain ⟨κ₁, hκ₁⟩ := exists_isRadonDisintegration (Γ.measurable_evalAt t₁) (η.2 t₁)
  obtain ⟨κ₂, hκ₂⟩ := exists_isRadonDisintegration (Γ.measurable_evalAt t₂) (η.2 t₂)
  obtain ⟨κ₁₂, hκ₁₂⟩ := exists_isRadonDisintegration he₁₂_meas (rfl : η.toMeasure.map e₁₂ = ν)
  obtain ⟨ν₁, hν₁⟩ := exists_isRadonDisintegration measurable_fst hν_fst
  obtain ⟨ν₂, hν₂⟩ := exists_isRadonDisintegration measurable_snd hν_snd
  have _ := hκ₁.isMarkovKernel; have _ := hκ₂.isMarkovKernel; have _ := hκ₁₂.isMarkovKernel
  have _ := hν₁.isMarkovKernel; have _ := hν₂.isMarkovKernel
  have hκ₁_eq : κ₁ =ᵐ[μ.toMeasure] κ₁₂ ∘ₖ ν₁ :=
    hκ₁.ae_eq (Γ.measurable_evalAt t₁)
      (isRadonDisintegration_comp he₁₂_meas measurable_fst hκ₁₂ hν₁)
  have hκ₂_eq : κ₂ =ᵐ[μ.toMeasure] κ₁₂ ∘ₖ ν₂ :=
    hκ₂.ae_eq (Γ.measurable_evalAt t₂)
      (isRadonDisintegration_comp he₁₂_meas measurable_snd hκ₁₂ hν₂)
  have hκ₁_fst_ae : ∀ᵐ p ∂ν, κ₁ p.1 (Γ.evalAt t₁ ⁻¹' {p.1})ᶜ = 0 := by
    have h := hκ₁.ae_fiber_compl_null; rw [← hν_fst] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hκ₂_snd_ae : ∀ᵐ p ∂ν, κ₂ p.2 (Γ.evalAt t₂ ⁻¹' {p.2})ᶜ = 0 := by
    have h := hκ₂.ae_fiber_compl_null; rw [← hν_snd] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have hsub₁ (p : Y × Y) : (Γ.evalAt t₁ ⁻¹' {p.1})ᶜ ⊆ (e₁₂ ⁻¹' {p})ᶜ :=
    compl_subset_compl.mpr fun _ (h : e₁₂ _ = p) ↦ congrArg Prod.fst h
  have hsub₂ (p : Y × Y) : (Γ.evalAt t₂ ⁻¹' {p.2})ᶜ ⊆ (e₁₂ ⁻¹' {p})ᶜ :=
    compl_subset_compl.mpr fun _ (h : e₁₂ _ = p) ↦ congrArg Prod.snd h
  let r₁ := restrictTo Γ (Set.Iic t₁)
  let r₂ := restrictTo Γ (Set.Icc t₁ t₂)
  let r₃ := restrictTo Γ (Set.Ici t₂)
  have _ := Kernel.IsMarkovKernel.map κ₁ (measurable_restrictTo Γ (Set.Iic t₁))
  have _ := Kernel.IsMarkovKernel.map κ₂ (measurable_restrictTo Γ (Set.Ici t₂))
  have _ := Kernel.IsMarkovKernel.map κ₁₂ (measurable_restrictTo Γ (Set.Ici t₁))
  have _ := Kernel.IsMarkovKernel.map κ₁₂ (measurable_restrictTo Γ (Set.Iic t₂))
  let κ₁_fst : Kernel (Y × Y) (PathRestriction Γ (Set.Iic t₁)) :=
    (κ₁.comap Prod.fst measurable_fst).map r₁
  let κ₂_snd : Kernel (Y × Y) (PathRestriction Γ (Set.Ici t₂)) :=
    (κ₂.comap Prod.snd measurable_snd).map r₃
  let target : Measure (PathRestriction Γ (Set.Iic t₁) ×
      (PathRestriction Γ (Set.Icc t₁ t₂) × PathRestriction Γ (Set.Ici t₂))) :=
    (κ₁_fst ×ₖ ((κ₁₂.map r₂) ×ₖ κ₂_snd)) ∘ₘ ν
  have hside1 : (markovOp Γ hΓ μ t₂ (markovOp Γ hΓ μ t₁ η)).toMeasure.map
      (splitTriple Γ t₁ t₂) = target := by
    let L₁ : Kernel (Y × Y) Γ := Kernel.comapRight
      (κ₁_fst ×ₖ (κ₁₂.map (restrictTo Γ (Set.Ici t₁))))
      (measurableEmbedding_splitAt Γ t₁)
    have hL₁_ae : ∀ᵐ p ∂ν, L₁ p =
        markovTensorAt Γ t₁ ((κ₁ p.1).map r₁) ((κ₁₂ p).map (restrictTo Γ (Set.Ici t₁))) := by
      filter_upwards [hκ₁_fst_ae, hκ₁₂.ae_fiber_compl_null] with p hp₁ hp₁₂
      have ha : (κ₁_fst p) {γ | evalRestriction Γ t₁ le_rfl γ ≠ p.1} = 0 := by
        dsimp only [κ₁_fst]
        rw [Kernel.map_apply _ (measurable_restrictTo Γ _), Kernel.comap_apply]
        exact map_restrictTo_fiber_null le_rfl hp₁
      have hb : ((κ₁₂.map (restrictTo Γ (Set.Ici t₁))) p)
          {γ | evalRestriction Γ t₁ le_rfl γ ≠ p.1} = 0 := by
        rw [Kernel.map_apply _ (measurable_restrictTo Γ _)]
        exact map_restrictTo_fiber_null le_rfl (measure_mono_null (hsub₁ p) hp₁₂)
      rw [comapRight_prod_apply_eq_tensorThrough (measurableEmbedding_splitAt Γ t₁) _ _
        (compl_eval_prod_subset_range_splitAt hΓ t₁ p.1) ha hb]
      dsimp only [κ₁_fst]
      rw [Kernel.map_apply _ (measurable_restrictTo Γ _), Kernel.comap_apply,
        Kernel.map_apply _ (measurable_restrictTo Γ _), markovTensorAt_def]
    have hM₁_eq : (markovOp Γ hΓ μ t₁ η).toMeasure = L₁ ∘ₘ ν := by
      refine measure_eq_of_map_measurableEmbedding (measurableEmbedding_splitAt Γ t₁) ?_
      rw [markovOp_map_splitAt hΓ t₁ η hκ₁]
      have hcongr : (κ₁.map r₁ ×ₖ κ₁.map (restrictTo Γ (Set.Ici t₁))) ∘ₘ μ.toMeasure =
          (κ₁.map r₁ ×ₖ ((κ₁₂.map (restrictTo Γ (Set.Ici t₁))) ∘ₖ ν₁)) ∘ₘ μ.toMeasure := by
        ext C hC
        rw [Measure.bind_apply hC (Kernel.aemeasurable _),
          Measure.bind_apply hC (Kernel.aemeasurable _)]
        refine lintegral_congr_ae ?_; filter_upwards [hκ₁_eq] with x hx
        rw [Kernel.prod_apply, Kernel.prod_apply,
          Kernel.map_apply κ₁ (measurable_restrictTo Γ (Set.Ici t₁)), hx,
          ← Kernel.map_apply (κ₁₂ ∘ₖ ν₁) (measurable_restrictTo Γ (Set.Ici t₁)),
          kernel_map_comp_left _ _ (measurable_restrictTo Γ (Set.Ici t₁))]
      rw [hcongr, bind_prod_comp_right measurable_fst hν₁ (κ₁.map r₁)
        (κ₁₂.map (restrictTo Γ (Set.Ici t₁)))]
      ext C hC
      rw [Measure.map_apply (measurable_splitAt Γ t₁) hC,
        Measure.bind_apply (measurable_splitAt Γ t₁ hC) L₁.aemeasurable,
        Measure.bind_apply hC (Kernel.aemeasurable _)]
      refine lintegral_congr_ae ?_
      filter_upwards [hL₁_ae, hκ₁_fst_ae, hκ₁₂.ae_fiber_compl_null] with p hpL hp₁ hp₁₂
      have _ := isProbabilityMeasure_map_of_measurable (μ := κ₁₂ p)
        (measurable_restrictTo Γ (Set.Ici t₁))
      rw [← Measure.map_apply (measurable_splitAt Γ t₁) hC, hpL,
        map_markovTensorAt hΓ t₁ _ _ (map_restrictTo_fiber_null le_rfl hp₁)
          (map_restrictTo_fiber_null le_rfl (measure_mono_null (hsub₁ p) hp₁₂)),
        Kernel.prod_apply, Kernel.map_apply _ (measurable_restrictTo Γ _),
        Kernel.comap_apply, Kernel.map_apply _ (measurable_restrictTo Γ _)]
    have hL₁_prob : ∀ᵐ p ∂ν, L₁ p Set.univ = 1 := by
      filter_upwards [hL₁_ae, hκ₁_fst_ae, hκ₁₂.ae_fiber_compl_null] with p hpL hp₁ hp₁₂
      have _ := isProbabilityMeasure_map_of_measurable (μ := κ₁ p.1)
        (measurable_restrictTo Γ (Set.Iic t₁))
      have _ := isProbabilityMeasure_map_of_measurable (μ := κ₁₂ p)
        (measurable_restrictTo Γ (Set.Ici t₁))
      have _ := isProbabilityMeasure_markovTensorAt hΓ t₁ _ _
        (map_restrictTo_fiber_null le_rfl hp₁)
        (map_restrictTo_fiber_null le_rfl (measure_mono_null (hsub₁ p) hp₁₂))
      rw [hpL]; exact measure_univ
    obtain ⟨K₁, hK₁mark, hK₁ae⟩ := exists_markovKernel_ae_eq ν L₁ hL₁_prob
    have _ := Kernel.IsMarkovKernel.map K₁ (measurable_restrictTo Γ (Set.Iic t₂))
    have hK₁_bind : (K₁ ∘ₖ ν₂) ∘ₘ μ.toMeasure = (markovOp Γ hΓ μ t₁ η).toMeasure := by
      rw [← Measure.comp_assoc, hν₂.bind_eq, hM₁_eq, Measure.comp_congr hK₁ae]
    have hK₁_dis_t₂ : IsRadonDisintegration (Γ.evalAt t₂) (markovOp Γ hΓ μ t₁ η).toMeasure
        μ.toMeasure (K₁ ∘ₖ ν₂) := by
      refine isRadonDisintegration_iff.mpr ⟨inferInstance, ?_, fun B hB ↦ by
        rw [← Measure.bind_apply hB (K₁ ∘ₖ ν₂).aemeasurable, hK₁_bind]⟩
      have hK₁_t₂ : ∀ᵐ p ∂ν, K₁ p (Γ.evalAt t₂ ⁻¹' {p.2})ᶜ = 0 := by
        filter_upwards [hK₁ae, hL₁_ae, hκ₁_fst_ae, hκ₁₂.ae_fiber_compl_null] with p hpK hpL hp₁ hp₁₂
        have _ := isProbabilityMeasure_map_of_measurable (μ := κ₁₂ p)
          (measurable_restrictTo Γ (Set.Ici t₁))
        rw [hpK, hpL]
        exact tensorThrough_null_snd (injective_splitAt Γ t₁) (comap_splitAt_eq Γ t₁) _ _
          (markovTensorAt_hsupp hΓ t₁ (map_restrictTo_fiber_null le_rfl hp₁)
            (map_restrictTo_fiber_null le_rfl (measure_mono_null (hsub₁ p) hp₁₂)))
          (map_restrictTo_fiber_null (I := Set.Ici t₁) hle (measure_mono_null (hsub₂ p) hp₁₂))
      have hN_meas : MeasurableSet {p : Y × Y | K₁ p (Γ.evalAt t₂ ⁻¹' {p.2})ᶜ ≠ 0} := by
        have hneq : MeasurableSet {q : (Y × Y) × Γ | q.1.2 ≠ Γ.evalAt t₂ q.2} :=
          (measurableSet_eq_fun (measurable_snd.comp measurable_fst)
            ((Γ.measurable_evalAt t₂).comp measurable_snd)).compl
        have hpre (p : Y × Y) : Prod.mk p ⁻¹' {q : (Y × Y) × Γ | q.1.2 ≠ Γ.evalAt t₂ q.2} =
            (Γ.evalAt t₂ ⁻¹' {p.2})ᶜ := Set.ext fun _ ↦ by simp [eq_comm]
        have hm : Measurable (fun p : Y × Y ↦ K₁ p (Γ.evalAt t₂ ⁻¹' {p.2})ᶜ) := by
          simpa only [hpre] using Kernel.measurable_kernel_prodMk_left (κ := K₁) hneq
        exact hm (measurableSet_singleton 0).compl
      have hae_K₁ : ∀ᵐ y ∂μ.toMeasure, ν₂ y {p : Y × Y | K₁ p (Γ.evalAt t₂ ⁻¹' {p.2})ᶜ ≠ 0} = 0 :=
        ae_ae_of_ae_bind hN_meas (hν₂.bind_eq.symm ▸ ae_iff.mp hK₁_t₂)
      filter_upwards [hν₂.ae_fiber_compl_null, hae_K₁] with y hyν hyK
      rw [Kernel.comp_apply' _ _ _ ((Γ.measurable_evalAt t₂) (measurableSet_singleton y)).compl]
      refine (lintegral_eq_zero_iff (Kernel.measurable_coe K₁
        ((Γ.measurable_evalAt t₂) (measurableSet_singleton y)).compl)).mpr ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hyν,
        measure_eq_zero_iff_ae_notMem.mp hyK] with p hp2 hpK
      have hp2' : p.2 = y := by simpa using hp2
      rw [← hp2']; exact not_not.mp hpK
    have hdis_r₃ : (K₁ ∘ₖ ν₂).map r₃ =ᵐ[μ.toMeasure] κ₂.map r₃ := by
      have h1 : IsRadonDisintegration (evalRestriction Γ t₂ le_rfl)
          ((markovOp Γ hΓ μ t₁ η).toMeasure.map r₃) μ.toMeasure ((K₁ ∘ₖ ν₂).map r₃) :=
        hK₁_dis_t₂.map (measurable_restrictTo Γ _) (measurable_evalRestriction Γ t₂ le_rfl)
          fun _ ↦ rfl
      have h2 : IsRadonDisintegration (evalRestriction Γ t₂ le_rfl)
          (η.toMeasure.map r₃) μ.toMeasure (κ₂.map r₃) :=
        hκ₂.map (measurable_restrictTo Γ _) (measurable_evalRestriction Γ t₂ le_rfl) fun _ ↦ rfl
      rw [markovOp_map_restrictTo_of_subset_Ici hΓ (Set.Ici_subset_Ici.mpr hle) η] at h1
      exact h1.ae_eq (measurable_evalRestriction Γ t₂ le_rfl) h2
    let g₁ : PathRestriction Γ (Set.Iic t₂) × PathRestriction Γ (Set.Ici t₂) →
        PathRestriction Γ (Set.Iic t₁) ×
          (PathRestriction Γ (Set.Icc t₁ t₂) × PathRestriction Γ (Set.Ici t₂)) :=
      MeasurableEquiv.prodAssoc ∘ Prod.map (splitPair Γ (Set.Iic_union_Icc_eq_Iic hle)) id
    have hg₁_meas : Measurable g₁ :=
      MeasurableEquiv.prodAssoc.measurable.comp
        ((measurable_splitPair Γ (Set.Iic_union_Icc_eq_Iic hle)).prodMap measurable_id)
    have hsplit_eq : splitTriple Γ t₁ t₂ = g₁ ∘ splitAt Γ t₂ := by ext γ ⟨s, hs⟩ <;> rfl
    rw [hsplit_eq, ← Measure.map_map hg₁_meas (measurable_splitAt Γ t₂),
      markovOp_map_splitAt hΓ t₂ (markovOp Γ hΓ μ t₁ η) hK₁_dis_t₂]
    have hcongr2 :
        ((K₁ ∘ₖ ν₂).map (restrictTo Γ (Set.Iic t₂)) ×ₖ (K₁ ∘ₖ ν₂).map r₃) ∘ₘ μ.toMeasure =
          (((K₁.map (restrictTo Γ (Set.Iic t₂))) ∘ₖ ν₂) ×ₖ κ₂.map r₃) ∘ₘ μ.toMeasure := by
      ext C hC
      rw [Measure.bind_apply hC (Kernel.aemeasurable _),
        Measure.bind_apply hC (Kernel.aemeasurable _)]
      refine lintegral_congr_ae ?_; filter_upwards [hdis_r₃] with y hy
      rw [Kernel.prod_apply, Kernel.prod_apply, hy,
        kernel_map_comp_left K₁ ν₂ (measurable_restrictTo Γ _)]
    rw [hcongr2, bind_prod_comp_left measurable_snd hν₂
      (K₁.map (restrictTo Γ (Set.Iic t₂))) (κ₂.map r₃)]
    ext C hC
    rw [Measure.map_apply hg₁_meas hC,
      Measure.bind_apply (hg₁_meas hC) (Kernel.aemeasurable _),
      Measure.bind_apply hC (Kernel.aemeasurable _)]
    refine lintegral_congr_ae ?_
    filter_upwards [hK₁ae, hL₁_ae, hκ₁_fst_ae, hκ₁₂.ae_fiber_compl_null] with p hpK hpL hp₁ hp₁₂
    have _ := isProbabilityMeasure_map_of_measurable (μ := κ₁ p.1)
      (measurable_restrictTo Γ (Set.Iic t₁))
    have _ := isProbabilityMeasure_map_of_measurable (μ := κ₁₂ p)
      (measurable_restrictTo Γ (Set.Ici t₁))
    have _ := isProbabilityMeasure_map_of_measurable (μ := κ₁₂ p)
      (measurable_restrictTo Γ (Set.Icc t₁ t₂))
    have _ := isProbabilityMeasure_map_of_measurable (μ := κ₂ p.2)
      (measurable_restrictTo Γ (Set.Ici t₂))
    have hK₁_map : (K₁ p).map (splitPair Γ (Set.Iic_union_Icc_eq_Iic hle) ∘
        restrictTo Γ (Set.Iic t₂)) = ((κ₁ p.1).map r₁).prod ((κ₁₂ p).map r₂) := by
      have hc : splitPair Γ (Set.Iic_union_Icc_eq_Iic hle) ∘ restrictTo Γ (Set.Iic t₂) =
          Prod.map id (restrictSub Γ Set.Icc_subset_Ici_self) ∘ splitAt Γ t₁ := by
        ext γ ⟨s, hs⟩ <;> rfl
      rw [hc, ← Measure.map_map (measurable_id.prodMap (measurable_restrictSub Γ _))
        (measurable_splitAt Γ t₁), hpK, hpL,
        map_markovTensorAt hΓ t₁ _ _ (map_restrictTo_fiber_null le_rfl hp₁)
          (map_restrictTo_fiber_null le_rfl (measure_mono_null (hsub₁ p) hp₁₂)),
        ← Measure.map_prod_map _ _ measurable_id (measurable_restrictSub Γ _),
        Measure.map_id, Measure.map_map (measurable_restrictSub Γ _) (measurable_restrictTo Γ _)]
      rfl
    rw [← Measure.map_apply hg₁_meas hC, Kernel.prod_apply, Kernel.prod_apply, Kernel.prod_apply,
      Kernel.map_apply _ (measurable_restrictTo Γ _),
      Kernel.comap_apply, Kernel.map_apply _ (measurable_restrictTo Γ _),
      Kernel.map_apply _ (measurable_restrictTo Γ _), Kernel.comap_apply,
      Kernel.map_apply _ (measurable_restrictTo Γ _),
      Kernel.map_apply _ (measurable_restrictTo Γ _), Kernel.comap_apply]
    change (((K₁ p).map (restrictTo Γ (Set.Iic t₂))).prod ((κ₂ p.2).map r₃)).map
      (MeasurableEquiv.prodAssoc ∘ Prod.map (splitPair Γ (Set.Iic_union_Icc_eq_Iic hle)) id) C = _
    rw [← Measure.map_map MeasurableEquiv.prodAssoc.measurable
        ((measurable_splitPair Γ _).prodMap measurable_id),
      ← Measure.map_prod_map _ _ (measurable_splitPair Γ _) measurable_id,
      Measure.map_id, Measure.map_map (measurable_splitPair Γ _) (measurable_restrictTo Γ _),
      hK₁_map, Measure.prodAssoc_prod]
  have hside2 : (markovOp Γ hΓ μ t₁ (markovOp Γ hΓ μ t₂ η)).toMeasure.map
      (splitTriple Γ t₁ t₂) = target := by
    let L₂ : Kernel (Y × Y) Γ := Kernel.comapRight
      ((κ₁₂.map (restrictTo Γ (Set.Iic t₂))) ×ₖ κ₂_snd)
      (measurableEmbedding_splitAt Γ t₂)
    have hL₂_ae : ∀ᵐ p ∂ν, L₂ p =
        markovTensorAt Γ t₂ ((κ₁₂ p).map (restrictTo Γ (Set.Iic t₂))) ((κ₂ p.2).map r₃) := by
      filter_upwards [hκ₂_snd_ae, hκ₁₂.ae_fiber_compl_null] with p hp₂ hp₁₂
      have ha : ((κ₁₂.map (restrictTo Γ (Set.Iic t₂))) p)
          {γ | evalRestriction Γ t₂ le_rfl γ ≠ p.2} = 0 := by
        rw [Kernel.map_apply _ (measurable_restrictTo Γ _)]
        exact map_restrictTo_fiber_null le_rfl (measure_mono_null (hsub₂ p) hp₁₂)
      have hb : (κ₂_snd p) {γ | evalRestriction Γ t₂ le_rfl γ ≠ p.2} = 0 := by
        dsimp only [κ₂_snd]
        rw [Kernel.map_apply _ (measurable_restrictTo Γ _), Kernel.comap_apply]
        exact map_restrictTo_fiber_null le_rfl hp₂
      rw [comapRight_prod_apply_eq_tensorThrough (measurableEmbedding_splitAt Γ t₂) _ _
        (compl_eval_prod_subset_range_splitAt hΓ t₂ p.2) ha hb]
      dsimp only [κ₂_snd]
      rw [Kernel.map_apply _ (measurable_restrictTo Γ _),
        Kernel.map_apply _ (measurable_restrictTo Γ _), Kernel.comap_apply, markovTensorAt_def]
    have hM₂_eq : (markovOp Γ hΓ μ t₂ η).toMeasure = L₂ ∘ₘ ν := by
      refine measure_eq_of_map_measurableEmbedding (measurableEmbedding_splitAt Γ t₂) ?_
      rw [markovOp_map_splitAt hΓ t₂ η hκ₂]
      have hcongr : (κ₂.map (restrictTo Γ (Set.Iic t₂)) ×ₖ κ₂.map r₃) ∘ₘ μ.toMeasure =
          (((κ₁₂.map (restrictTo Γ (Set.Iic t₂))) ∘ₖ ν₂) ×ₖ κ₂.map r₃) ∘ₘ μ.toMeasure := by
        ext C hC
        rw [Measure.bind_apply hC (Kernel.aemeasurable _),
          Measure.bind_apply hC (Kernel.aemeasurable _)]
        refine lintegral_congr_ae ?_; filter_upwards [hκ₂_eq] with y hy
        rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.map_apply _ (measurable_restrictTo Γ _),
          hy, ← Kernel.map_apply _ (measurable_restrictTo Γ _),
          kernel_map_comp_left _ _ (measurable_restrictTo Γ _)]
      rw [hcongr, bind_prod_comp_left measurable_snd hν₂
        (κ₁₂.map (restrictTo Γ (Set.Iic t₂))) (κ₂.map r₃)]
      ext C hC
      rw [Measure.map_apply (measurable_splitAt Γ t₂) hC,
        Measure.bind_apply (measurable_splitAt Γ t₂ hC) L₂.aemeasurable,
        Measure.bind_apply hC (Kernel.aemeasurable _)]
      refine lintegral_congr_ae ?_
      filter_upwards [hL₂_ae, hκ₂_snd_ae, hκ₁₂.ae_fiber_compl_null] with p hpL hp₂ hp₁₂
      have _ := isProbabilityMeasure_map_of_measurable (μ := κ₂ p.2)
        (measurable_restrictTo Γ (Set.Ici t₂))
      rw [← Measure.map_apply (measurable_splitAt Γ t₂) hC, hpL,
        map_markovTensorAt hΓ t₂ _ _
          (map_restrictTo_fiber_null le_rfl (measure_mono_null (hsub₂ p) hp₁₂))
          (map_restrictTo_fiber_null le_rfl hp₂),
        Kernel.prod_apply, Kernel.map_apply _ (measurable_restrictTo Γ _),
        Kernel.comap_apply, Kernel.map_apply _ (measurable_restrictTo Γ _)]
    have hL₂_prob : ∀ᵐ p ∂ν, L₂ p Set.univ = 1 := by
      filter_upwards [hL₂_ae, hκ₂_snd_ae, hκ₁₂.ae_fiber_compl_null] with p hpL hp₂ hp₁₂
      have _ := isProbabilityMeasure_map_of_measurable (μ := κ₁₂ p)
        (measurable_restrictTo Γ (Set.Iic t₂))
      have _ := isProbabilityMeasure_map_of_measurable (μ := κ₂ p.2)
        (measurable_restrictTo Γ (Set.Ici t₂))
      have _ := isProbabilityMeasure_markovTensorAt hΓ t₂ _ _
        (map_restrictTo_fiber_null le_rfl (measure_mono_null (hsub₂ p) hp₁₂))
        (map_restrictTo_fiber_null le_rfl hp₂)
      rw [hpL]; exact measure_univ
    obtain ⟨K₂, hK₂mark, hK₂ae⟩ := exists_markovKernel_ae_eq ν L₂ hL₂_prob
    have _ := Kernel.IsMarkovKernel.map K₂ (measurable_restrictTo Γ (Set.Ici t₁))
    have hK₂_bind : (K₂ ∘ₖ ν₁) ∘ₘ μ.toMeasure = (markovOp Γ hΓ μ t₂ η).toMeasure := by
      rw [← Measure.comp_assoc, hν₁.bind_eq, hM₂_eq, Measure.comp_congr hK₂ae]
    have hK₂_dis_t₁ : IsRadonDisintegration (Γ.evalAt t₁) (markovOp Γ hΓ μ t₂ η).toMeasure
        μ.toMeasure (K₂ ∘ₖ ν₁) := by
      refine isRadonDisintegration_iff.mpr ⟨inferInstance, ?_, fun B hB ↦ by
        rw [← Measure.bind_apply hB (K₂ ∘ₖ ν₁).aemeasurable, hK₂_bind]⟩
      have hK₂_t₁ : ∀ᵐ p ∂ν, K₂ p (Γ.evalAt t₁ ⁻¹' {p.1})ᶜ = 0 := by
        filter_upwards [hK₂ae, hL₂_ae, hκ₂_snd_ae, hκ₁₂.ae_fiber_compl_null] with p hpK hpL hp₂ hp₁₂
        have _ := isProbabilityMeasure_map_of_measurable (μ := κ₂ p.2)
          (measurable_restrictTo Γ (Set.Ici t₂))
        rw [hpK, hpL]
        exact tensorThrough_null_fst (injective_splitAt Γ t₂) (comap_splitAt_eq Γ t₂) _ _
          (markovTensorAt_hsupp hΓ t₂
            (map_restrictTo_fiber_null le_rfl (measure_mono_null (hsub₂ p) hp₁₂))
            (map_restrictTo_fiber_null le_rfl hp₂))
          (map_restrictTo_fiber_null (I := Set.Iic t₂) hle (measure_mono_null (hsub₁ p) hp₁₂))
      have hN_meas : MeasurableSet {p : Y × Y | K₂ p (Γ.evalAt t₁ ⁻¹' {p.1})ᶜ ≠ 0} := by
        have hneq : MeasurableSet {q : (Y × Y) × Γ | q.1.1 ≠ Γ.evalAt t₁ q.2} :=
          (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
            ((Γ.measurable_evalAt t₁).comp measurable_snd)).compl
        have hpre (p : Y × Y) : Prod.mk p ⁻¹' {q : (Y × Y) × Γ | q.1.1 ≠ Γ.evalAt t₁ q.2} =
            (Γ.evalAt t₁ ⁻¹' {p.1})ᶜ := Set.ext fun _ ↦ by simp [eq_comm]
        have hm : Measurable (fun p : Y × Y ↦ K₂ p (Γ.evalAt t₁ ⁻¹' {p.1})ᶜ) := by
          simpa only [hpre] using Kernel.measurable_kernel_prodMk_left (κ := K₂) hneq
        exact hm (measurableSet_singleton 0).compl
      have hae_K₂ : ∀ᵐ x ∂μ.toMeasure, ν₁ x {p : Y × Y | K₂ p (Γ.evalAt t₁ ⁻¹' {p.1})ᶜ ≠ 0} = 0 :=
        ae_ae_of_ae_bind hN_meas (hν₁.bind_eq.symm ▸ ae_iff.mp hK₂_t₁)
      filter_upwards [hν₁.ae_fiber_compl_null, hae_K₂] with x hxν hxK
      rw [Kernel.comp_apply' _ _ _ ((Γ.measurable_evalAt t₁) (measurableSet_singleton x)).compl]
      refine (lintegral_eq_zero_iff (Kernel.measurable_coe K₂
        ((Γ.measurable_evalAt t₁) (measurableSet_singleton x)).compl)).mpr ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hxν,
        measure_eq_zero_iff_ae_notMem.mp hxK] with p hp1 hpK
      have hp1' : p.1 = x := by simpa using hp1
      rw [← hp1']; exact not_not.mp hpK
    have hdis_r₁ : (K₂ ∘ₖ ν₁).map r₁ =ᵐ[μ.toMeasure] κ₁.map r₁ := by
      have h1 : IsRadonDisintegration (evalRestriction Γ t₁ le_rfl)
          ((markovOp Γ hΓ μ t₂ η).toMeasure.map r₁) μ.toMeasure ((K₂ ∘ₖ ν₁).map r₁) :=
        hK₂_dis_t₁.map (measurable_restrictTo Γ _) (measurable_evalRestriction Γ t₁ le_rfl)
          fun _ ↦ rfl
      have h2 : IsRadonDisintegration (evalRestriction Γ t₁ le_rfl)
          (η.toMeasure.map r₁) μ.toMeasure (κ₁.map r₁) :=
        hκ₁.map (measurable_restrictTo Γ _) (measurable_evalRestriction Γ t₁ le_rfl) fun _ ↦ rfl
      rw [markovOp_map_restrictTo_of_subset_Iic hΓ (Set.Iic_subset_Iic.mpr hle) η] at h1
      exact h1.ae_eq (measurable_evalRestriction Γ t₁ le_rfl) h2
    let g₂ : PathRestriction Γ (Set.Iic t₁) × PathRestriction Γ (Set.Ici t₁) →
        PathRestriction Γ (Set.Iic t₁) ×
          (PathRestriction Γ (Set.Icc t₁ t₂) × PathRestriction Γ (Set.Ici t₂)) :=
      Prod.map id (splitPair Γ (Set.Icc_union_Ici_eq_Ici hle))
    have hg₂_meas : Measurable g₂ :=
      measurable_id.prodMap (measurable_splitPair Γ (Set.Icc_union_Ici_eq_Ici hle))
    have hsplit_eq : splitTriple Γ t₁ t₂ = g₂ ∘ splitAt Γ t₁ := by ext γ ⟨s, hs⟩ <;> rfl
    rw [hsplit_eq, ← Measure.map_map hg₂_meas (measurable_splitAt Γ t₁),
      markovOp_map_splitAt hΓ t₁ (markovOp Γ hΓ μ t₂ η) hK₂_dis_t₁]
    have hcongr2 :
        ((K₂ ∘ₖ ν₁).map r₁ ×ₖ (K₂ ∘ₖ ν₁).map (restrictTo Γ (Set.Ici t₁))) ∘ₘ μ.toMeasure =
          (κ₁.map r₁ ×ₖ ((K₂.map (restrictTo Γ (Set.Ici t₁))) ∘ₖ ν₁)) ∘ₘ μ.toMeasure := by
      ext C hC
      rw [Measure.bind_apply hC (Kernel.aemeasurable _),
        Measure.bind_apply hC (Kernel.aemeasurable _)]
      refine lintegral_congr_ae ?_; filter_upwards [hdis_r₁] with x hx
      rw [Kernel.prod_apply, Kernel.prod_apply, hx,
        kernel_map_comp_left K₂ ν₁ (measurable_restrictTo Γ _)]
    rw [hcongr2, bind_prod_comp_right measurable_fst hν₁ (κ₁.map r₁)
      (K₂.map (restrictTo Γ (Set.Ici t₁)))]
    ext C hC
    rw [Measure.map_apply hg₂_meas hC,
      Measure.bind_apply (hg₂_meas hC) (Kernel.aemeasurable _),
      Measure.bind_apply hC (Kernel.aemeasurable _)]
    refine lintegral_congr_ae ?_
    filter_upwards [hK₂ae, hL₂_ae, hκ₂_snd_ae, hκ₁₂.ae_fiber_compl_null] with p hpK hpL hp₂ hp₁₂
    have _ := isProbabilityMeasure_map_of_measurable (μ := κ₁ p.1)
      (measurable_restrictTo Γ (Set.Iic t₁))
    have _ := isProbabilityMeasure_map_of_measurable (μ := κ₁₂ p)
      (measurable_restrictTo Γ (Set.Iic t₂))
    have _ := isProbabilityMeasure_map_of_measurable (μ := κ₁₂ p)
      (measurable_restrictTo Γ (Set.Icc t₁ t₂))
    have _ := isProbabilityMeasure_map_of_measurable (μ := κ₂ p.2)
      (measurable_restrictTo Γ (Set.Ici t₂))
    have hK₂_map : (K₂ p).map (splitPair Γ (Set.Icc_union_Ici_eq_Ici hle) ∘
        restrictTo Γ (Set.Ici t₁)) = ((κ₁₂ p).map r₂).prod ((κ₂ p.2).map r₃) := by
      have hc : splitPair Γ (Set.Icc_union_Ici_eq_Ici hle) ∘ restrictTo Γ (Set.Ici t₁) =
          Prod.map (restrictSub Γ Set.Icc_subset_Iic_self) id ∘ splitAt Γ t₂ := by
        ext γ ⟨s, hs⟩ <;> rfl
      rw [hc, ← Measure.map_map ((measurable_restrictSub Γ _).prodMap measurable_id)
        (measurable_splitAt Γ t₂), hpK, hpL,
        map_markovTensorAt hΓ t₂ _ _
          (map_restrictTo_fiber_null le_rfl (measure_mono_null (hsub₂ p) hp₁₂))
          (map_restrictTo_fiber_null le_rfl hp₂),
        ← Measure.map_prod_map _ _ (measurable_restrictSub Γ _) measurable_id,
        Measure.map_id, Measure.map_map (measurable_restrictSub Γ _) (measurable_restrictTo Γ _)]
      rfl
    rw [← Measure.map_apply hg₂_meas hC, Kernel.prod_apply, Kernel.prod_apply, Kernel.prod_apply,
      Kernel.comap_apply, Kernel.map_apply _ (measurable_restrictTo Γ _),
      Kernel.map_apply _ (measurable_restrictTo Γ _),
      Kernel.map_apply _ (measurable_restrictTo Γ _), Kernel.comap_apply,
      Kernel.map_apply _ (measurable_restrictTo Γ _),
      Kernel.map_apply _ (measurable_restrictTo Γ _), Kernel.comap_apply]
    change (((κ₁ p.1).map r₁).prod ((K₂ p).map (restrictTo Γ (Set.Ici t₁)))).map
      (Prod.map id (splitPair Γ (Set.Icc_union_Ici_eq_Ici hle))) C = _
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_splitPair Γ _),
      Measure.map_id, Measure.map_map (measurable_splitPair Γ _) (measurable_restrictTo Γ _),
      hK₂_map]
  exact MuInvariantMeasure.ext
    (measure_eq_of_map_measurableEmbedding (measurableEmbedding_splitTriple Γ hle)
      (hside1.trans hside2.symm))

/-- Commutativity of single-time Markovianisation operators:
`markovOp Γ hΓ μ t₁ (markovOp Γ hΓ μ t₂ η) = markovOp Γ hΓ μ t₂ (markovOp Γ hΓ μ t₁ η)`
for all `t₁, t₂ : ℝ`. -/
theorem markovOp_comm (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (μ : VagueRadon Y)
    (t₁ t₂ : ℝ) (η : MuInvariantMeasure Γ μ) :
    markovOp Γ hΓ μ t₁ (markovOp Γ hΓ μ t₂ η) =
      markovOp Γ hΓ μ t₂ (markovOp Γ hΓ μ t₁ η) := by
  by_cases hne : Nonempty Γ
  · rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact (markovOp_comm_of_lt hΓ hlt η).symm
    · rfl
    · exact markovOp_comm_of_lt hΓ hgt η
  · have _ : IsEmpty Γ := not_nonempty_iff.mp hne
    exact MuInvariantMeasure.ext
      ((Measure.eq_zero_of_isEmpty _).trans (Measure.eq_zero_of_isEmpty _).symm)

/-- Successive Markovianisation along a finite list of times `t₁, …, t_N`. -/
def markovOpList (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (μ : VagueRadon Y)
    (ts : List ℝ) (η : MuInvariantMeasure Γ μ) : MuInvariantMeasure Γ μ :=
  ts.foldr (markovOp Γ hΓ μ) η

theorem markovOpList_def (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (μ : VagueRadon Y)
    (ts : List ℝ) (η : MuInvariantMeasure Γ μ) :
    markovOpList Γ hΓ μ ts η = ts.foldr (markovOp Γ hΓ μ) η := rfl
@[simp] theorem markovOpList_nil (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (μ : VagueRadon Y) (η : MuInvariantMeasure Γ μ) :
    markovOpList Γ hΓ μ [] η = η := rfl
@[simp] theorem markovOpList_cons (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (μ : VagueRadon Y) (t : ℝ) (ts : List ℝ) (η : MuInvariantMeasure Γ μ) :
    markovOpList Γ hΓ μ (t :: ts) η = markovOp Γ hΓ μ t (markovOpList Γ hΓ μ ts η) := rfl

/-- Permutation invariance of successive Markovianisation over a finite list of times. -/
theorem markovOpList_perm (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (μ : VagueRadon Y)
    {l₁ l₂ : List ℝ} (h : l₁.Perm l₂) (η : MuInvariantMeasure Γ μ) :
    markovOpList Γ hΓ μ l₁ η = markovOpList Γ hΓ μ l₂ η := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => exact markovOp_comm Γ hΓ μ y x (markovOpList Γ hΓ μ l η)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Indexed permutation invariance: for any `N : ℕ`, permutation `σ : Equiv.Perm (Fin N)`, and
tuple `t : Fin N → ℝ`, applying `M_{t (σ i)}` in order gives the same measure as `M_{t i}`. -/
theorem markovOpList_fin_perm (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (μ : VagueRadon Y) {N : ℕ} (σ : Equiv.Perm (Fin N)) (t : Fin N → ℝ)
    (η : MuInvariantMeasure Γ μ) :
    markovOpList Γ hΓ μ (List.ofFn (t ∘ σ)) η = markovOpList Γ hΓ μ (List.ofFn t) η := by
  refine markovOpList_perm Γ hΓ μ ?_ η
  have h1 : List.ofFn (t ∘ σ) = (List.ofFn σ).map t := List.map_ofFn.symm
  have h2 : List.ofFn t = (List.finRange N).map t := by
    rw [← List.ofFn_id, List.map_ofFn]; rfl
  rw [h1, h2]
  refine List.Perm.map t ?_
  exact (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr σ.injective)
    (List.nodup_finRange N)).mpr fun i ↦ by
      simp [List.mem_finRange, show ∃ j : Fin N, σ j = i from ⟨σ.symm i, σ.apply_symm_apply i⟩]

/-- Multi-time Markovianisation operator `M_F : MuInvariantMeasure Γ μ → MuInvariantMeasure Γ μ`
over a finite set of times `F : Finset ℝ`, well-defined independently of the ordering of `F`. -/
def markovOpFinset (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (μ : VagueRadon Y)
    (F : Finset ℝ) (η : MuInvariantMeasure Γ μ) : MuInvariantMeasure Γ μ :=
  Quotient.liftOn F.1 (fun l ↦ markovOpList Γ hΓ μ l η)
    (fun _ _ h ↦ markovOpList_perm Γ hΓ μ h η)

@[simp] theorem markovOpFinset_empty (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (μ : VagueRadon Y) (η : MuInvariantMeasure Γ μ) :
    markovOpFinset Γ hΓ μ ∅ η = η := rfl

@[simp] theorem markovOpFinset_singleton (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (μ : VagueRadon Y) (t : ℝ) (η : MuInvariantMeasure Γ μ) :
    markovOpFinset Γ hΓ μ {t} η = markovOp Γ hΓ μ t η := rfl

/-- Disjoint insertion `F.cons t ht` prepends `markovOp Γ hΓ μ t` to `markovOpFinset Γ hΓ μ F`. -/
theorem markovOpFinset_cons (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (μ : VagueRadon Y) {t : ℝ} {F : Finset ℝ} (ht : t ∉ F) (η : MuInvariantMeasure Γ μ) :
    markovOpFinset Γ hΓ μ (F.cons t ht) η = markovOp Γ hΓ μ t (markovOpFinset Γ hΓ μ F η) := by
  rcases F with ⟨⟨l⟩, _⟩; rfl

/-- Inserting `t ∉ F` prepends `markovOp Γ hΓ μ t` to `markovOpFinset Γ hΓ μ F`. -/
theorem markovOpFinset_insert_of_notMem (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (μ : VagueRadon Y) [DecidableEq ℝ] {t : ℝ} {F : Finset ℝ} (ht : t ∉ F)
    (η : MuInvariantMeasure Γ μ) :
    markovOpFinset Γ hΓ μ (insert t F) η = markovOp Γ hΓ μ t (markovOpFinset Γ hΓ μ F η) := by
  rw [← Finset.cons_eq_insert t F ht, markovOpFinset_cons]

/-- Applying `M_t` to `M_F(η)` is a no-op whenever `t ∈ F`. -/
theorem markovOp_markovOpFinset_of_mem (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (μ : VagueRadon Y) {t : ℝ} {F : Finset ℝ} (ht : t ∈ F) (η : MuInvariantMeasure Γ μ) :
    markovOp Γ hΓ μ t (markovOpFinset Γ hΓ μ F η) = markovOpFinset Γ hΓ μ F η := by
  classical
  have heq : insert t (F.erase t) = F := Finset.insert_erase ht
  rw [← heq, markovOpFinset_insert_of_notMem Γ hΓ μ (Finset.notMem_erase t F), markovOp_idem]

/-- Inserting any `t : ℝ` into `F` composes `markovOpFinset Γ hΓ μ F` with `markovOp Γ hΓ μ t`. -/
@[simp] theorem markovOpFinset_insert (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (μ : VagueRadon Y) [DecidableEq ℝ] (t : ℝ) (F : Finset ℝ) (η : MuInvariantMeasure Γ μ) :
    markovOpFinset Γ hΓ μ (insert t F) η = markovOp Γ hΓ μ t (markovOpFinset Γ hΓ μ F η) := by
  by_cases ht : t ∈ F
  · rw [Finset.insert_eq_of_mem ht, markovOp_markovOpFinset_of_mem Γ hΓ μ ht]
  · exact markovOpFinset_insert_of_notMem Γ hΓ μ ht η

/-- Composition law `M_{F₁ ∪ F₂} = M_{F₁} ∘ M_{F₂}` for finite sets of times. -/
theorem markovOpFinset_union (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (μ : VagueRadon Y) [DecidableEq ℝ] (F₁ F₂ : Finset ℝ) (η : MuInvariantMeasure Γ μ) :
    markovOpFinset Γ hΓ μ (F₁ ∪ F₂) η =
      markovOpFinset Γ hΓ μ F₁ (markovOpFinset Γ hΓ μ F₂ η) := by
  induction F₁ using Finset.induction_on with
  | empty => simp
  | insert t F _ ih => rw [Finset.insert_union, markovOpFinset_insert, markovOpFinset_insert, ih]

/-- Commutativity `M_{F₁} ∘ M_{F₂} = M_{F₂} ∘ M_{F₁}` for finite sets of times. -/
theorem markovOpFinset_comm (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (μ : VagueRadon Y) (F₁ F₂ : Finset ℝ) (η : MuInvariantMeasure Γ μ) :
    markovOpFinset Γ hΓ μ F₁ (markovOpFinset Γ hΓ μ F₂ η) =
      markovOpFinset Γ hΓ μ F₂ (markovOpFinset Γ hΓ μ F₁ η) := by
  classical
  rw [← markovOpFinset_union, Finset.union_comm, markovOpFinset_union]

/-- Idempotence `M_F (M_F η) = M_F η` for any finite set of times `F`. -/
theorem markovOpFinset_idem (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (μ : VagueRadon Y) (F : Finset ℝ) (η : MuInvariantMeasure Γ μ) :
    markovOpFinset Γ hΓ μ F (markovOpFinset Γ hΓ μ F η) = markovOpFinset Γ hΓ μ F η := by
  classical
  rw [← markovOpFinset_union, Finset.union_idempotent]

/-- Agreement of `markovOpList` on a list `l : List ℝ` with `markovOpFinset` on `l.toFinset`. -/
theorem markovOpList_eq_markovOpFinset_toFinset (Γ : AdmissiblePathSpace Y)
    (hΓ : Γ.IsGluingClosed) (μ : VagueRadon Y) [DecidableEq ℝ] (l : List ℝ)
    (η : MuInvariantMeasure Γ μ) :
    markovOpList Γ hΓ μ l η = markovOpFinset Γ hΓ μ l.toFinset η := by
  induction l with
  | nil => simp
  | cons t ts ih => simp [ih]

/-- Characterization of `IsMarkovMeasure` by invariance under `markovOpFinset` for all `F`. -/
theorem isMarkovMeasure_iff_forall_finset {Γ : AdmissiblePathSpace Y} {hΓ : Γ.IsGluingClosed}
    {μ : VagueRadon Y} {η : MuInvariantMeasure Γ μ} :
    IsMarkovMeasure Γ hΓ μ η ↔ ∀ F : Finset ℝ, markovOpFinset Γ hΓ μ F η = η := by
  refine ⟨fun h F ↦ ?_, fun h t ↦ by simpa using h {t}⟩
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert t F _ ih => rw [markovOpFinset_insert, ih, h t]

end MultiTimeMarkovOp

end Papers.arxiv_2605_29036
