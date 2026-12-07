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

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tensor Product of Measures Through a Map

Formalization of Section 4 of Jules Pitcho, *On the existence
of Markovian measures on continuous paths* (`arXiv:2605.29036v2`).

We formalize pushforward and pullback measures along measurable-image-preserving injective maps,
followed by the tensor product `tensorThrough f ν₁ ν₂` of measures `ν₁ : Measure X₁` and
`ν₂ : Measure X₂` through an injective map `f : X → X₁ × X₂` where `X` carries the pullback
measurable space `MeasurableSpace.comap f inferInstance` and `S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f` for
measurable null sets `S₁` and `S₂`, together with its pushforward naturality under commuting maps.

## Main declarations

* `existsUnique_measure_map_apply`, `pullbackMeasure`, `pullbackMeasure_def`,
  `pullbackMeasure_apply`, `existsUnique_measure_comap_apply`, `comap_map_eq_self`,
  `pullbackMeasure_map_eq_self`, `map_comap_eq_restrict_range`,
  `map_comap_eq_self_of_compl_range_null`, `map_comap_eq_self`, `map_pullbackMeasure_eq_self`,
  `comap_eq_of_injective_measurable_image`: Pushforward and pullback measure characterizations and
  inverse identities.
* `tensorThrough`, `tensorThrough_def`, `existsUnique_map_eq_prod`,
  `existsUnique_map_eq_prod_of_compl_prod_subset`: Construction, existence, and uniqueness under
  `S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f` and `(S₁ ×ˢ S₂)ᶜ ⊆ Set.range f`.
* `map_tensorThrough_of_exists`, `map_tensorThrough`, `eq_tensorThrough_of_map_eq`,
  `tensorThrough_apply_preimage`, `tensorThrough_apply_inter`,
  `isProbabilityMeasure_tensorThrough`, `tensorThrough_fst_map`, `tensorThrough_snd_map`,
  `tensorThrough_eq_map_of_rightInvOn`, `lintegral_tensorThrough_comp`,
  `lintegral_tensorThrough_comp_prod`, `lintegral_tensorThrough_comp_symm`,
  `integral_tensorThrough_comp`, `integral_tensorThrough_comp_prod`,
  `integral_tensorThrough_comp_symm`, `tensorThrough_null_fst`, `tensorThrough_null_snd`,
  `tensorThrough_null_of_subset`: Marginals, right-inverse representation, Tonelli/Fubini
  integration, and null-set propagation for `tensorThrough`.
* `compl_image_prod_subset_range`, `existsUnique_map_eq_prod_map`, `tensorThrough_map_map`,
  `map_tensorThrough_map_map`, `tensorThrough_map_map_of_measurable_image`: Pushforward naturality
  under commuting maps.
* `gluingMap_tensorThrough_witness`: Concrete probability-gluing and projection witness on
  `ℝ × ℝ × ℝ`.

## Source correspondence

* `\label{sec_tensor_prod_measure}` (Section 4.1, pushforward and pullback measures):
  `existsUnique_measure_map_apply`, `pullbackMeasure`, `pullbackMeasure_def`,
  `pullbackMeasure_apply`, `existsUnique_measure_comap_apply`, `comap_map_eq_self`,
  `pullbackMeasure_map_eq_self`, `map_comap_eq_restrict_range`,
  `map_comap_eq_self_of_compl_range_null`, `map_comap_eq_self`, `map_pullbackMeasure_eq_self`.
* `\label{prop_tensor}`, `\label{eqn_iota}`:
  `existsUnique_map_eq_prod`, `existsUnique_map_eq_prod_of_compl_prod_subset`, `tensorThrough`,
  `tensorThrough_def`, `map_tensorThrough_of_exists`, `map_tensorThrough`,
  `eq_tensorThrough_of_map_eq`, `tensorThrough_apply_preimage`, `tensorThrough_apply_inter`,
  `isProbabilityMeasure_tensorThrough`, `tensorThrough_fst_map`, `tensorThrough_snd_map`,
  `tensorThrough_eq_map_of_rightInvOn`, `lintegral_tensorThrough_comp_prod`,
  `lintegral_tensorThrough_comp`, `lintegral_tensorThrough_comp_symm`,
  `integral_tensorThrough_comp_prod`, `integral_tensorThrough_comp`,
  `integral_tensorThrough_comp_symm`, `tensorThrough_null_fst`, `tensorThrough_null_snd`,
  `tensorThrough_null_of_subset`, `gluingMap_tensorThrough_witness`.
* `\label{lem_tensor_proj}`, `\label{eqn_satisfies}`:
  `comap_eq_of_injective_measurable_image`, `compl_image_prod_subset_range`,
  `existsUnique_map_eq_prod_map`, `tensorThrough_map_map`, `map_tensorThrough_map_map`,
  `tensorThrough_map_map_of_measurable_image`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_29036

open MeasureTheory Set Filter
open scoped ENNReal

section PushforwardAndPullback

/-- Given a measurable map `g : X → Y` and a measure `ν` on `X`, the pushforward `ν.map g` is the
unique measure on `Y` assigning `ν (g ⁻¹' A)` to every measurable set `A` in `Y`. -/
theorem existsUnique_measure_map_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {g : X → Y} (hg : Measurable g) (ν : Measure X) :
    ∃! μ : Measure Y, ∀ A, MeasurableSet A → μ A = ν (g ⁻¹' A) :=
  ⟨ν.map g, fun _ hA ↦ Measure.map_apply hg hA,
    fun _ hμ ↦ Measure.ext fun A hA ↦ (hμ A hA).trans (Measure.map_apply hg hA).symm⟩

/-- Pullback of a measure `ν'` on `Y` along a map `g : X → Y`, defined via `Measure.comap g ν'`.
When `g` is injective and maps measurable sets to measurable sets, `pullbackMeasure g ν' A` equals
`ν' (g '' A)` on every measurable set `A`. -/
@[expose] noncomputable def pullbackMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (g : X → Y) (ν' : Measure Y) : Measure X :=
  ν'.comap g

/-- Definitional unfolding of `pullbackMeasure` as `Measure.comap`. -/
theorem pullbackMeasure_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (g : X → Y) (ν' : Measure Y) :
    pullbackMeasure g ν' = ν'.comap g := rfl

/-- Evaluation of `pullbackMeasure g ν'` on a measurable set `A` when `g` is injective and maps
measurable sets to measurable sets. -/
theorem pullbackMeasure_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {g : X → Y} (hg_inj : Function.Injective g)
    (hg_img : ∀ A, MeasurableSet A → MeasurableSet (g '' A)) (ν' : Measure Y)
    {A : Set X} (hA : MeasurableSet A) :
    pullbackMeasure g ν' A = ν' (g '' A) :=
  Measure.comap_apply g hg_inj hg_img ν' hA

/-- When `g : X → Y` is injective and maps measurable sets to measurable sets, `ν'.comap g` is the
unique measure on `X` assigning `ν' (g '' A)` to every measurable set `A` in `X`. -/
theorem existsUnique_measure_comap_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {g : X → Y} (hg_inj : Function.Injective g)
    (hg_img : ∀ A, MeasurableSet A → MeasurableSet (g '' A)) (ν' : Measure Y) :
    ∃! μ : Measure X, ∀ A, MeasurableSet A → μ A = ν' (g '' A) :=
  ⟨ν'.comap g, fun _ hA ↦ Measure.comap_apply g hg_inj hg_img ν' hA,
    fun _ hμ ↦ Measure.ext fun A hA ↦
      (hμ A hA).trans (Measure.comap_apply g hg_inj hg_img ν' hA).symm⟩

/-- Pulling back the pushforward `ν.map g` along `g` recovers `ν` when `g` is injective,
measurable, and maps measurable sets to measurable sets. -/
theorem comap_map_eq_self {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {g : X → Y} (hg_inj : Function.Injective g) (hg_meas : Measurable g)
    (hg_img : ∀ A, MeasurableSet A → MeasurableSet (g '' A)) (ν : Measure X) :
    (ν.map g).comap g = ν := by
  ext A hA
  rw [Measure.comap_apply g hg_inj hg_img (ν.map g) hA,
    Measure.map_apply hg_meas (hg_img A hA), Set.preimage_image_eq A hg_inj]

/-- Pulling back `ν.map g` via `pullbackMeasure g` recovers `ν` when `g` is injective, measurable,
and maps measurable sets to measurable sets. -/
theorem pullbackMeasure_map_eq_self {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {g : X → Y} (hg_inj : Function.Injective g) (hg_meas : Measurable g)
    (hg_img : ∀ A, MeasurableSet A → MeasurableSet (g '' A)) (ν : Measure X) :
    pullbackMeasure g (ν.map g) = ν :=
  comap_map_eq_self hg_inj hg_meas hg_img ν

/-- Pushing the pullback `ν'.comap g` forward along an injective measurable map `g` that preserves
measurable images restricts `ν'` to `Set.range g`. -/
theorem map_comap_eq_restrict_range {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {g : X → Y} (hg_inj : Function.Injective g) (hg_meas : Measurable g)
    (hg_img : ∀ A, MeasurableSet A → MeasurableSet (g '' A)) (ν' : Measure Y) :
    (ν'.comap g).map g = ν'.restrict (Set.range g) := by
  ext B hB
  rw [Measure.map_apply hg_meas hB, Measure.comap_apply g hg_inj hg_img ν' (hg_meas hB),
    Set.image_preimage_eq_inter_range, Measure.restrict_apply hB, Set.inter_comm]

/-- Pushing `ν'.comap g` forward along an injective measurable map `g` that preserves measurable
images recovers `ν'` whenever `(Set.range g)ᶜ` is `ν'`-null. -/
theorem map_comap_eq_self_of_compl_range_null {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {g : X → Y} (hg_inj : Function.Injective g) (hg_meas : Measurable g)
    (hg_img : ∀ A, MeasurableSet A → MeasurableSet (g '' A)) {ν' : Measure Y}
    (hnull : ν' (Set.range g)ᶜ = 0) :
    (ν'.comap g).map g = ν' := by
  rw [map_comap_eq_restrict_range hg_inj hg_meas hg_img,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull)]

/-- Pushing the pullback `ν'.comap g` forward along a bijective measurable map `g` that preserves
measurable images recovers `ν'`. -/
theorem map_comap_eq_self {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {g : X → Y} (hg_inj : Function.Injective g) (hg_surj : Function.Surjective g)
    (hg_meas : Measurable g) (hg_img : ∀ A, MeasurableSet A → MeasurableSet (g '' A))
    (ν' : Measure Y) :
    (ν'.comap g).map g = ν' := by
  apply map_comap_eq_self_of_compl_range_null hg_inj hg_meas hg_img
  rw [hg_surj.range_eq, Set.compl_univ, measure_empty]

/-- Pushing `pullbackMeasure g ν'` forward along a bijective measurable map `g` that preserves
measurable images recovers `ν'`. -/
theorem map_pullbackMeasure_eq_self {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {g : X → Y} (hg_inj : Function.Injective g) (hg_surj : Function.Surjective g)
    (hg_meas : Measurable g) (hg_img : ∀ A, MeasurableSet A → MeasurableSet (g '' A))
    (ν' : Measure Y) :
    (pullbackMeasure g ν').map g = ν' :=
  map_comap_eq_self hg_inj hg_surj hg_meas hg_img ν'

/-- If `f : X → Y` is injective, measurable, and sends every measurable set to a measurable set,
then the measurable space on `X` equals the pullback `MeasurableSpace.comap f` of the measurable
space on `Y`. -/
theorem comap_eq_of_injective_measurable_image {X Y : Type*} [mX : MeasurableSpace X]
    [mY : MeasurableSpace Y] {f : X → Y} (hf_inj : Function.Injective f)
    (hf_meas : Measurable f) (hf_img : ∀ s, MeasurableSet s → MeasurableSet (f '' s)) :
    mX = MeasurableSpace.comap f mY :=
  (MeasurableEmbedding.comap_eq ⟨hf_inj, hf_meas, hf_img⟩).symm

private theorem prod_compl_prod_compl_eq_zero {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] (ν₁ : Measure X₁) (ν₂ : Measure X₂) [SFinite ν₂]
    {S₁ : Set X₁} {S₂ : Set X₂} (h₁ : ν₁ S₁ = 0) (h₂ : ν₂ S₂ = 0) :
    (ν₁.prod ν₂) (S₁ᶜ ×ˢ S₂ᶜ)ᶜ = 0 := by
  have hsub : (S₁ᶜ ×ˢ S₂ᶜ)ᶜ = S₁ ×ˢ Set.univ ∪ Set.univ ×ˢ S₂ := by
    ext ⟨x₁, x₂⟩
    simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_union, Set.mem_univ, and_true, true_and]
    tauto
  rw [hsub, ← nonpos_iff_eq_zero]
  calc (ν₁.prod ν₂) (S₁ ×ˢ Set.univ ∪ Set.univ ×ˢ S₂)
      ≤ (ν₁.prod ν₂) (S₁ ×ˢ Set.univ) + (ν₁.prod ν₂) (Set.univ ×ˢ S₂) := measure_union_le _ _
    _ = ν₁ S₁ * ν₂ Set.univ + ν₁ Set.univ * ν₂ S₂ := by rw [Measure.prod_prod, Measure.prod_prod]
    _ = 0 := by simp [h₁, h₂]

private theorem measure_eq_of_map_eq_of_eq_comap {X Y : Type*} [mX : MeasurableSpace X]
    [MeasurableSpace Y] {f : X → Y} (hmX : mX = MeasurableSpace.comap f inferInstance)
    {μ₁ μ₂ : Measure X} (hmap : μ₁.map f = μ₂.map f) : μ₁ = μ₂ := by
  have hf_meas : Measurable f := hmX ▸ comap_measurable f
  ext s hs
  have hs_comap : MeasurableSet[MeasurableSpace.comap f inferInstance] s := hmX ▸ hs
  rcases hs_comap with ⟨t, ht, rfl⟩
  rw [← Measure.map_apply hf_meas ht, hmap, Measure.map_apply hf_meas ht]

end PushforwardAndPullback

section TensorThrough

variable {X X₁ X₂ : Type*} [mX : MeasurableSpace X] [MeasurableSpace X₁] [MeasurableSpace X₂]

/-- The tensor product of measures `ν₁` and `ν₂` through a map `f : X → X₁ × X₂`, defined as the
unique measure on `X` whose pushforward along `f` equals `ν₁.prod ν₂` when such a measure exists,
and `0` otherwise. -/
@[expose] noncomputable def tensorThrough
    (f : X → X₁ × X₂) (ν₁ : Measure X₁) (ν₂ : Measure X₂) : Measure X :=
  have := Classical.propDecidable (∃ ν : Measure X, ν.map f = ν₁.prod ν₂)
  if h : ∃ ν : Measure X, ν.map f = ν₁.prod ν₂ then h.choose else 0

/-- Definitional unfolding of `tensorThrough`. -/
theorem tensorThrough_def (f : X → X₁ × X₂) (ν₁ : Measure X₁) (ν₂ : Measure X₂) :
    tensorThrough f ν₁ ν₂ =
      (have := Classical.propDecidable (∃ ν : Measure X, ν.map f = ν₁.prod ν₂)
      if h : ∃ ν : Measure X, ν.map f = ν₁.prod ν₂ then h.choose else 0) := rfl

/-- Pushing `tensorThrough f ν₁ ν₂` forward along `f` yields `ν₁.prod ν₂` whenever a preimage
measure exists. -/
theorem map_tensorThrough_of_exists {f : X → X₁ × X₂} {ν₁ : Measure X₁} {ν₂ : Measure X₂}
    (h : ∃ ν : Measure X, ν.map f = ν₁.prod ν₂) :
    (tensorThrough f ν₁ ν₂).map f = ν₁.prod ν₂ := by
  rw [tensorThrough_def, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- Given an injective map `f : X → X₁ × X₂` where `X` carries the pullback measurable space
`MeasurableSpace.comap f inferInstance`, and measures `ν₁ : Measure X₁`, `ν₂ : Measure X₂` with
`SFinite ν₂`, if there exist measurable null sets `S₁` and `S₂` such that
`S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f`, then there exists a unique measure `ν` on `X` satisfying
`ν.map f = ν₁.prod ν₂`. -/
theorem existsUnique_map_eq_prod {f : X → X₁ × X₂} (hf_inj : Function.Injective f)
    (hmX : mX = MeasurableSpace.comap f inferInstance) (ν₁ : Measure X₁) (ν₂ : Measure X₂)
    [SFinite ν₂] (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0) :
    ∃! ν : Measure X, ν.map f = ν₁.prod ν₂ := by
  classical
  rcases hsupp with ⟨S₁, S₂, hS₁, hS₂, hsub, hν₁, hν₂⟩
  let E : Set (X₁ × X₂) := S₁ᶜ ×ˢ S₂ᶜ
  have hE : MeasurableSet E := hS₁.compl.prod hS₂.compl
  have hf_meas : Measurable f := hmX ▸ comap_measurable f
  let toE : {x : X // f x ∈ E} → E := fun x ↦ ⟨f x.1, x.2⟩
  let fromE : E → {x : X // f x ∈ E} := fun y ↦
    ⟨Classical.choose (hsub y.2), (Classical.choose_spec (hsub y.2)).symm ▸ y.2⟩
  have hfromE_meas : Measurable fromE := by
    refine Measurable.subtype_mk ?_
    have hcomp : Measurable (f ∘ (Subtype.val ∘ fromE)) := by
      have hfun : f ∘ (Subtype.val ∘ fromE) = Subtype.val :=
        funext fun y ↦ Classical.choose_spec (hsub y.2)
      exact hfun ▸ measurable_subtype_coe
    rw [hmX] at *
    exact measurable_iff_comap_le.mpr
      (by rw [MeasurableSpace.comap_comp]; exact measurable_iff_comap_le.mp hcomp)
  let e : {x : X // f x ∈ E} ≃ᵐ E :=
    ⟨⟨toE, fromE, fun x ↦ Subtype.ext (hf_inj (Classical.choose_spec (hsub x.2))),
        fun y ↦ Subtype.ext (Classical.choose_spec (hsub y.2))⟩,
      (hf_meas.comp measurable_subtype_coe).subtype_mk, hfromE_meas⟩
  let ν : Measure X :=
    (((ν₁.prod ν₂).comap ((↑) : E → X₁ × X₂)).map e.symm).map ((↑) : {x : X // f x ∈ E} → X)
  have hν_map : ν.map f = ν₁.prod ν₂ := by
    have hrestrict : (ν₁.prod ν₂).restrict E = ν₁.prod ν₂ :=
      Measure.restrict_eq_self_of_ae_mem
        (ae_iff.mpr (prod_compl_prod_compl_eq_zero ν₁ ν₂ hν₁ hν₂))
    rw [show ν = (((ν₁.prod ν₂).comap ((↑) : E → X₁ × X₂)).map e.symm).map _ from rfl,
      Measure.map_map hf_meas measurable_subtype_coe,
      show f ∘ ((↑) : {x : X // f x ∈ E} → X) = ((↑) : E → X₁ × X₂) ∘ e from rfl,
      ← Measure.map_map measurable_subtype_coe e.measurable,
      Measure.map_map e.measurable e.symm.measurable,
      show (e ∘ e.symm) = id from funext e.apply_symm_apply,
      Measure.map_id, map_comap_subtype_coe hE, hrestrict]
  exact ⟨ν, hν_map, fun ν' hν' ↦ measure_eq_of_map_eq_of_eq_comap hmX (hν'.trans hν_map.symm)⟩

/-- Pushing `tensorThrough f ν₁ ν₂` forward along `f` yields `ν₁.prod ν₂`. -/
theorem map_tensorThrough {f : X → X₁ × X₂} (hf_inj : Function.Injective f)
    (hmX : mX = MeasurableSpace.comap f inferInstance) (ν₁ : Measure X₁) (ν₂ : Measure X₂)
    [SFinite ν₂] (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0) :
    (tensorThrough f ν₁ ν₂).map f = ν₁.prod ν₂ :=
  map_tensorThrough_of_exists (existsUnique_map_eq_prod hf_inj hmX ν₁ ν₂ hsupp).exists

/-- Uniqueness characterization of `tensorThrough`: any measure `ν` on `X` whose pushforward
along `f` equals `ν₁.prod ν₂` must equal `tensorThrough f ν₁ ν₂` when `X` carries the pullback
measurable space `MeasurableSpace.comap f inferInstance`. -/
theorem eq_tensorThrough_of_map_eq {f : X → X₁ × X₂}
    (hmX : mX = MeasurableSpace.comap f inferInstance)
    {ν : Measure X} {ν₁ : Measure X₁} {ν₂ : Measure X₂} (hν : ν.map f = ν₁.prod ν₂) :
    ν = tensorThrough f ν₁ ν₂ :=
  measure_eq_of_map_eq_of_eq_comap hmX (hν.trans (map_tensorThrough_of_exists ⟨ν, hν⟩).symm)

/-- Measure of a preimage `f ⁻¹' B` under `tensorThrough f ν₁ ν₂` for measurable `B`. -/
theorem tensorThrough_apply_preimage {f : X → X₁ × X₂} (hf_inj : Function.Injective f)
    (hmX : mX = MeasurableSpace.comap f inferInstance) (ν₁ : Measure X₁) (ν₂ : Measure X₂)
    [SFinite ν₂] (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0)
    {B : Set (X₁ × X₂)} (hB : MeasurableSet B) :
    tensorThrough f ν₁ ν₂ (f ⁻¹' B) = (ν₁.prod ν₂) B := by
  rw [← Measure.map_apply (hmX ▸ comap_measurable f) hB, map_tensorThrough hf_inj hmX ν₁ ν₂ hsupp]

/-- Cylinder-set product formula for `tensorThrough`: for measurable sets `A₁` and `A₂`,
`(tensorThrough f ν₁ ν₂) ((Prod.fst ∘ f) ⁻¹' A₁ ∩ (Prod.snd ∘ f) ⁻¹' A₂) = ν₁ A₁ * ν₂ A₂`. -/
theorem tensorThrough_apply_inter {f : X → X₁ × X₂} (hf_inj : Function.Injective f)
    (hmX : mX = MeasurableSpace.comap f inferInstance) (ν₁ : Measure X₁) (ν₂ : Measure X₂)
    [SFinite ν₂] (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0)
    {A₁ : Set X₁} {A₂ : Set X₂} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) :
    tensorThrough f ν₁ ν₂ ((Prod.fst ∘ f) ⁻¹' A₁ ∩ (Prod.snd ∘ f) ⁻¹' A₂) = ν₁ A₁ * ν₂ A₂ := by
  rw [show (Prod.fst ∘ f) ⁻¹' A₁ ∩ (Prod.snd ∘ f) ⁻¹' A₂ = f ⁻¹' (A₁ ×ˢ A₂) from by ext x; simp,
    tensorThrough_apply_preimage hf_inj hmX ν₁ ν₂ hsupp (hA₁.prod hA₂), Measure.prod_prod]

/-- When `ν₁` and `ν₂` are probability measures, `tensorThrough f ν₁ ν₂` is a probability
measure. -/
theorem isProbabilityMeasure_tensorThrough {f : X → X₁ × X₂} (hf_inj : Function.Injective f)
    (hmX : mX = MeasurableSpace.comap f inferInstance) (ν₁ : Measure X₁) (ν₂ : Measure X₂)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0) :
    IsProbabilityMeasure (tensorThrough f ν₁ ν₂) :=
  ⟨by rw [← Set.preimage_univ (f := f),
    tensorThrough_apply_preimage hf_inj hmX ν₁ ν₂ hsupp MeasurableSet.univ, measure_univ]⟩

/-- Specialization of `existsUnique_map_eq_prod` to the stronger coverage hypothesis
`(S₁ ×ˢ S₂)ᶜ ⊆ Set.range f` with probability-measure factors `ν₁`, `ν₂`. -/
theorem existsUnique_map_eq_prod_of_compl_prod_subset {f : X → X₁ × X₂}
    (hf_inj : Function.Injective f) (hmX : mX = MeasurableSpace.comap f inferInstance)
    (ν₁ : Measure X₁) (ν₂ : Measure X₂) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      (S₁ ×ˢ S₂)ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0) :
    ∃! ν : Measure X, IsProbabilityMeasure ν ∧ ν.map f = ν₁.prod ν₂ := by
  rcases hsupp with ⟨S₁, S₂, hS₁, hS₂, hsub, hν₁, hν₂⟩
  have hsupp' : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0 :=
    ⟨S₁, S₂, hS₁, hS₂, fun ⟨_, _⟩ ⟨hx₁, _⟩ ↦ hsub fun hmem ↦ hx₁ hmem.1, hν₁, hν₂⟩
  refine ⟨tensorThrough f ν₁ ν₂,
    ⟨isProbabilityMeasure_tensorThrough hf_inj hmX ν₁ ν₂ hsupp',
      map_tensorThrough hf_inj hmX ν₁ ν₂ hsupp'⟩,
    fun ν ⟨_, hν⟩ ↦ eq_tensorThrough_of_map_eq hmX hν⟩

/-- First marginal of `tensorThrough f ν₁ ν₂` when `ν₂` is a probability measure. -/
theorem tensorThrough_fst_map {f : X → X₁ × X₂} (hf_inj : Function.Injective f)
    (hmX : mX = MeasurableSpace.comap f inferInstance) (ν₁ : Measure X₁) (ν₂ : Measure X₂)
    [IsProbabilityMeasure ν₂] (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0) :
    (tensorThrough f ν₁ ν₂).map (Prod.fst ∘ f) = ν₁ := by
  rw [← Measure.map_map measurable_fst (hmX ▸ comap_measurable f),
    map_tensorThrough hf_inj hmX ν₁ ν₂ hsupp, Measure.map_fst_prod, measure_univ, one_smul]

/-- Second marginal of `tensorThrough f ν₁ ν₂` when `ν₁` is a probability measure and `ν₂` is
s-finite. -/
theorem tensorThrough_snd_map {f : X → X₁ × X₂} (hf_inj : Function.Injective f)
    (hmX : mX = MeasurableSpace.comap f inferInstance) (ν₁ : Measure X₁) (ν₂ : Measure X₂)
    [IsProbabilityMeasure ν₁] [SFinite ν₂] (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0) :
    (tensorThrough f ν₁ ν₂).map (Prod.snd ∘ f) = ν₂ := by
  rw [← Measure.map_map measurable_snd (hmX ▸ comap_measurable f),
    map_tensorThrough hf_inj hmX ν₁ ν₂ hsupp, Measure.map_snd_prod, measure_univ, one_smul]

/-- Explicit pushforward formula for `tensorThrough` when a measurable right inverse `g` of `f`
exists on a rectangle `S₁ᶜ ×ˢ S₂ᶜ` whose complement is null. -/
theorem tensorThrough_eq_map_of_rightInvOn {f : X → X₁ × X₂}
    (hmX : mX = MeasurableSpace.comap f inferInstance)
    (ν₁ : Measure X₁) (ν₂ : Measure X₂) [SFinite ν₂] {g : X₁ × X₂ → X} (hg : Measurable g)
    {S₁ : Set X₁} {S₂ : Set X₂} (h₁ : ν₁ S₁ = 0) (h₂ : ν₂ S₂ = 0)
    (hinv : ∀ p ∈ S₁ᶜ ×ˢ S₂ᶜ, f (g p) = p) :
    tensorThrough f ν₁ ν₂ = (ν₁.prod ν₂).map g := by
  refine (eq_tensorThrough_of_map_eq hmX ?_).symm
  rw [Measure.map_map (hmX ▸ comap_measurable f) hg]
  have hae : (f ∘ g) =ᵐ[ν₁.prod ν₂] id := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null ?_ (prod_compl_prod_compl_eq_zero ν₁ ν₂ h₁ h₂)
    exact fun p hp hp_mem ↦ hp (hinv p hp_mem)
  rw [Measure.map_congr hae, Measure.map_id]

/-- Tonelli integral formula for `tensorThrough` composed with `f`, in uncurried product form. -/
theorem lintegral_tensorThrough_comp_prod {f : X → X₁ × X₂} (hf_inj : Function.Injective f)
    (hmX : mX = MeasurableSpace.comap f inferInstance) (ν₁ : Measure X₁) (ν₂ : Measure X₂)
    [SFinite ν₂] (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0)
    {φ : X₁ × X₂ → ℝ≥0∞} (hφ : AEMeasurable φ (ν₁.prod ν₂)) :
    ∫⁻ x, φ (f x) ∂(tensorThrough f ν₁ ν₂) = ∫⁻ p, φ p ∂(ν₁.prod ν₂) := by
  have hmap := map_tensorThrough hf_inj hmX ν₁ ν₂ hsupp
  rw [← hmap, lintegral_map' (by rwa [hmap]) (hmX ▸ comap_measurable f).aemeasurable]

/-- Tonelli iterated Lebesgue integral formula for `tensorThrough` composed with `f`. -/
theorem lintegral_tensorThrough_comp {f : X → X₁ × X₂} (hf_inj : Function.Injective f)
    (hmX : mX = MeasurableSpace.comap f inferInstance) (ν₁ : Measure X₁) (ν₂ : Measure X₂)
    [SFinite ν₂] (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0)
    {φ : X₁ × X₂ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ (f x) ∂(tensorThrough f ν₁ ν₂) = ∫⁻ x₁, ∫⁻ x₂, φ (x₁, x₂) ∂ν₂ ∂ν₁ := by
  rw [lintegral_tensorThrough_comp_prod hf_inj hmX ν₁ ν₂ hsupp hφ.aemeasurable,
    lintegral_prod _ hφ.aemeasurable]

/-- Symmetric Tonelli iterated Lebesgue integral formula for `tensorThrough` composed with `f`. -/
theorem lintegral_tensorThrough_comp_symm {f : X → X₁ × X₂} (hf_inj : Function.Injective f)
    (hmX : mX = MeasurableSpace.comap f inferInstance) (ν₁ : Measure X₁) (ν₂ : Measure X₂)
    [SFinite ν₁] [SFinite ν₂] (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0)
    {φ : X₁ × X₂ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ (f x) ∂(tensorThrough f ν₁ ν₂) = ∫⁻ x₂, ∫⁻ x₁, φ (x₁, x₂) ∂ν₁ ∂ν₂ := by
  rw [lintegral_tensorThrough_comp_prod hf_inj hmX ν₁ ν₂ hsupp hφ.aemeasurable,
    lintegral_prod_symm' _ hφ]

/-- Fubini Bochner integral formula for `tensorThrough` composed with `f`, in uncurried form. -/
theorem integral_tensorThrough_comp_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → X₁ × X₂} (hf_inj : Function.Injective f)
    (hmX : mX = MeasurableSpace.comap f inferInstance) (ν₁ : Measure X₁) (ν₂ : Measure X₂)
    [SFinite ν₂] (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0)
    {φ : X₁ × X₂ → E} (hφ : Integrable φ (ν₁.prod ν₂)) :
    ∫ x, φ (f x) ∂(tensorThrough f ν₁ ν₂) = ∫ p, φ p ∂(ν₁.prod ν₂) := by
  have hmap := map_tensorThrough hf_inj hmX ν₁ ν₂ hsupp
  rw [← hmap, integral_map (hmX ▸ comap_measurable f).aemeasurable
    (hmap.symm ▸ hφ.aestronglyMeasurable)]

/-- Fubini iterated Bochner integral formula for `tensorThrough` composed with `f`. -/
theorem integral_tensorThrough_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → X₁ × X₂} (hf_inj : Function.Injective f)
    (hmX : mX = MeasurableSpace.comap f inferInstance) (ν₁ : Measure X₁) (ν₂ : Measure X₂)
    [SFinite ν₁] [SFinite ν₂] (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0)
    {φ : X₁ × X₂ → E} (hφ : Integrable φ (ν₁.prod ν₂)) :
    ∫ x, φ (f x) ∂(tensorThrough f ν₁ ν₂) = ∫ x₁, ∫ x₂, φ (x₁, x₂) ∂ν₂ ∂ν₁ := by
  rw [integral_tensorThrough_comp_prod hf_inj hmX ν₁ ν₂ hsupp hφ, integral_prod _ hφ]

/-- Symmetric Fubini iterated Bochner integral formula for `tensorThrough` composed with `f`. -/
theorem integral_tensorThrough_comp_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → X₁ × X₂} (hf_inj : Function.Injective f)
    (hmX : mX = MeasurableSpace.comap f inferInstance) (ν₁ : Measure X₁) (ν₂ : Measure X₂)
    [SFinite ν₁] [SFinite ν₂] (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0)
    {φ : X₁ × X₂ → E} (hφ : Integrable φ (ν₁.prod ν₂)) :
    ∫ x, φ (f x) ∂(tensorThrough f ν₁ ν₂) = ∫ x₂, ∫ x₁, φ (x₁, x₂) ∂ν₁ ∂ν₂ := by
  rw [integral_tensorThrough_comp_prod hf_inj hmX ν₁ ν₂ hsupp hφ, integral_prod_symm _ hφ]

/-- Any set whose first coordinate under `f` lies in a `ν₁`-null set is `tensorThrough`-null. -/
theorem tensorThrough_null_fst {f : X → X₁ × X₂} (hf_inj : Function.Injective f)
    (hmX : mX = MeasurableSpace.comap f inferInstance) (ν₁ : Measure X₁) (ν₂ : Measure X₂)
    [SFinite ν₂] (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0)
    {A₁ : Set X₁} (h₁ : ν₁ A₁ = 0) :
    tensorThrough f ν₁ ν₂ ((Prod.fst ∘ f) ⁻¹' A₁) = 0 := by
  have hT : MeasurableSet (toMeasurable ν₁ A₁) := measurableSet_toMeasurable ν₁ A₁
  have hpre : (Prod.fst ∘ f) ⁻¹' A₁ ⊆ f ⁻¹' (toMeasurable ν₁ A₁ ×ˢ Set.univ) := fun x hx ↦
    ⟨subset_toMeasurable ν₁ A₁ hx, Set.mem_univ _⟩
  refine measure_mono_null hpre ?_
  rw [tensorThrough_apply_preimage hf_inj hmX ν₁ ν₂ hsupp (hT.prod MeasurableSet.univ),
    Measure.prod_prod, measure_toMeasurable, h₁, zero_mul]

/-- Any set whose second coordinate under `f` lies in a `ν₂`-null set is `tensorThrough`-null. -/
theorem tensorThrough_null_snd {f : X → X₁ × X₂} (hf_inj : Function.Injective f)
    (hmX : mX = MeasurableSpace.comap f inferInstance) (ν₁ : Measure X₁) (ν₂ : Measure X₂)
    [SFinite ν₂] (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0)
    {A₂ : Set X₂} (h₂ : ν₂ A₂ = 0) :
    tensorThrough f ν₁ ν₂ ((Prod.snd ∘ f) ⁻¹' A₂) = 0 := by
  have hT : MeasurableSet (toMeasurable ν₂ A₂) := measurableSet_toMeasurable ν₂ A₂
  have hpre : (Prod.snd ∘ f) ⁻¹' A₂ ⊆ f ⁻¹' (Set.univ ×ˢ toMeasurable ν₂ A₂) := fun x hx ↦
    ⟨Set.mem_univ _, subset_toMeasurable ν₂ A₂ hx⟩
  refine measure_mono_null hpre ?_
  rw [tensorThrough_apply_preimage hf_inj hmX ν₁ ν₂ hsupp (MeasurableSet.univ.prod hT),
    Measure.prod_prod, measure_toMeasurable, h₂, mul_zero]

/-- Any subset of `(Prod.fst ∘ f) ⁻¹' A₁ ∪ (Prod.snd ∘ f) ⁻¹' A₂` where `ν₁ A₁ = 0` and
`ν₂ A₂ = 0` is `tensorThrough`-null. -/
theorem tensorThrough_null_of_subset {f : X → X₁ × X₂} (hf_inj : Function.Injective f)
    (hmX : mX = MeasurableSpace.comap f inferInstance) (ν₁ : Measure X₁) (ν₂ : Measure X₂)
    [SFinite ν₂] (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0)
    {A : Set X} {A₁ : Set X₁} {A₂ : Set X₂} (h₁ : ν₁ A₁ = 0) (h₂ : ν₂ A₂ = 0)
    (hA : A ⊆ (Prod.fst ∘ f) ⁻¹' A₁ ∪ (Prod.snd ∘ f) ⁻¹' A₂) :
    tensorThrough f ν₁ ν₂ A = 0 :=
  measure_mono_null hA
    (measure_union_null (tensorThrough_null_fst hf_inj hmX ν₁ ν₂ hsupp h₁)
      (tensorThrough_null_snd hf_inj hmX ν₁ ν₂ hsupp h₂))

end TensorThrough

section TensorProjection

/-- Under surjective maps `g₁`, `g₂` and the commutation law `f' ∘ g = Prod.map g₁ g₂ ∘ f`,
the coverage condition `S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f` transfers to
`(g₁ '' S₁)ᶜ ×ˢ (g₂ '' S₂)ᶜ ⊆ Set.range f'`. -/
theorem compl_image_prod_subset_range {X X₁ X₂ X' X₁' X₂' : Type*}
    {f : X → X₁ × X₂} {f' : X' → X₁' × X₂'} {g₁ : X₁ → X₁'} {g₂ : X₂ → X₂'} {g : X → X'}
    (hg₁ : Function.Surjective g₁) (hg₂ : Function.Surjective g₂)
    (hcomm : f' ∘ g = Prod.map g₁ g₂ ∘ f)
    {S₁ : Set X₁} {S₂ : Set X₂} (hsub : S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f) :
    (g₁ '' S₁)ᶜ ×ˢ (g₂ '' S₂)ᶜ ⊆ Set.range f' := by
  rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
  obtain ⟨x₁, rfl⟩ := hg₁ y₁
  obtain ⟨x₂, rfl⟩ := hg₂ y₂
  have hx₁ : x₁ ∈ S₁ᶜ := fun hx ↦ hy₁ ⟨x₁, hx, rfl⟩
  have hx₂ : x₂ ∈ S₂ᶜ := fun hx ↦ hy₂ ⟨x₂, hx, rfl⟩
  obtain ⟨x, hx⟩ := hsub (Set.mk_mem_prod hx₁ hx₂)
  exact ⟨g x, by simpa [Function.comp_apply, hx] using congrFun hcomm x⟩

variable {X X₁ X₂ X' X₁' X₂' : Type*}
  [mX : MeasurableSpace X] [MeasurableSpace X₁] [MeasurableSpace X₂]
  [mX' : MeasurableSpace X'] [MeasurableSpace X₁'] [MeasurableSpace X₂']
  {f : X → X₁ × X₂} {f' : X' → X₁' × X₂'} {g₁ : X₁ → X₁'} {g₂ : X₂ → X₂'} {g : X → X'}

private theorem map_comp_tensorThrough_eq_prod_map
    (hf_inj : Function.Injective f) (hmX : mX = MeasurableSpace.comap f inferInstance)
    (hmX' : mX' = MeasurableSpace.comap f' inferInstance)
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hg : Measurable g)
    (hcomm : f' ∘ g = Prod.map g₁ g₂ ∘ f) (ν₁ : Measure X₁) (ν₂ : Measure X₂) [SFinite ν₂]
    (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0) :
    ((tensorThrough f ν₁ ν₂).map g).map f' = (ν₁.map g₁).prod (ν₂.map g₂) := by
  rw [Measure.map_map (hmX' ▸ comap_measurable f') hg, hcomm,
    ← Measure.map_map (hg₁.prodMap hg₂) (hmX ▸ comap_measurable f),
    map_tensorThrough hf_inj hmX ν₁ ν₂ hsupp, Measure.map_prod_map ν₁ ν₂ hg₁ hg₂]

/-- Well-definedness and uniqueness of the tensor product of pushforward measures `(ν₁.map g₁)`
and `(ν₂.map g₂)` through a commuting map `f' : X' → X₁' × X₂'`, without requiring surjectivity of
`g₁, g₂, g` or measurability of `g₁ '' S₁, g₂ '' S₂`. -/
theorem existsUnique_map_eq_prod_map
    (hf_inj : Function.Injective f) (hmX : mX = MeasurableSpace.comap f inferInstance)
    (hmX' : mX' = MeasurableSpace.comap f' inferInstance)
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hg : Measurable g)
    (hcomm : f' ∘ g = Prod.map g₁ g₂ ∘ f) (ν₁ : Measure X₁) (ν₂ : Measure X₂) [SFinite ν₂]
    (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0) :
    ∃! ν' : Measure X', ν'.map f' = (ν₁.map g₁).prod (ν₂.map g₂) :=
  ⟨(tensorThrough f ν₁ ν₂).map g,
    map_comp_tensorThrough_eq_prod_map hf_inj hmX hmX' hg₁ hg₂ hg hcomm ν₁ ν₂ hsupp,
    fun _ hμ ↦ measure_eq_of_map_eq_of_eq_comap hmX'
      (hμ.trans (map_comp_tensorThrough_eq_prod_map hf_inj hmX hmX' hg₁ hg₂ hg hcomm ν₁ ν₂
        hsupp).symm)⟩

/-- Naturality of `tensorThrough` under pushforwards along commuting measurable maps:
`tensorThrough f' (ν₁.map g₁) (ν₂.map g₂) = (tensorThrough f ν₁ ν₂).map g`. -/
theorem tensorThrough_map_map
    (hf_inj : Function.Injective f) (hmX : mX = MeasurableSpace.comap f inferInstance)
    (hmX' : mX' = MeasurableSpace.comap f' inferInstance)
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hg : Measurable g)
    (hcomm : f' ∘ g = Prod.map g₁ g₂ ∘ f) (ν₁ : Measure X₁) (ν₂ : Measure X₂) [SFinite ν₂]
    (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0) :
    tensorThrough f' (ν₁.map g₁) (ν₂.map g₂) = (tensorThrough f ν₁ ν₂).map g :=
  (eq_tensorThrough_of_map_eq hmX'
    (map_comp_tensorThrough_eq_prod_map hf_inj hmX hmX' hg₁ hg₂ hg hcomm ν₁ ν₂ hsupp)).symm

/-- Characterizing pushforward property of `tensorThrough f' (ν₁.map g₁) (ν₂.map g₂)`. -/
theorem map_tensorThrough_map_map
    (hf_inj : Function.Injective f) (hmX : mX = MeasurableSpace.comap f inferInstance)
    (hmX' : mX' = MeasurableSpace.comap f' inferInstance)
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hg : Measurable g)
    (hcomm : f' ∘ g = Prod.map g₁ g₂ ∘ f) (ν₁ : Measure X₁) (ν₂ : Measure X₂) [SFinite ν₂]
    (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0) :
    (tensorThrough f' (ν₁.map g₁) (ν₂.map g₂)).map f' = (ν₁.map g₁).prod (ν₂.map g₂) := by
  rw [tensorThrough_map_map hf_inj hmX hmX' hg₁ hg₂ hg hcomm ν₁ ν₂ hsupp]
  exact map_comp_tensorThrough_eq_prod_map hf_inj hmX hmX' hg₁ hg₂ hg hcomm ν₁ ν₂ hsupp

/-- Version of `tensorThrough_map_map` matching direct hypotheses on `f'`: injectivity,
measurability, and preservation of measurable sets under image. -/
theorem tensorThrough_map_map_of_measurable_image
    (hf_inj : Function.Injective f) (hmX : mX = MeasurableSpace.comap f inferInstance)
    (hf'_inj : Function.Injective f') (hf'_meas : Measurable f')
    (hf'_img : ∀ s, MeasurableSet s → MeasurableSet (f' '' s))
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hg : Measurable g)
    (hcomm : f' ∘ g = Prod.map g₁ g₂ ∘ f) (ν₁ : Measure X₁) (ν₂ : Measure X₂) [SFinite ν₂]
    (hsupp : ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0) :
    tensorThrough f' (ν₁.map g₁) (ν₂.map g₂) = (tensorThrough f ν₁ ν₂).map g :=
  tensorThrough_map_map hf_inj hmX
    (comap_eq_of_injective_measurable_image hf'_inj hf'_meas hf'_img)
    hg₁ hg₂ hg hcomm ν₁ ν₂ hsupp

end TensorProjection

section ConcreteNonVacuity

private theorem gluingMap_injective :
    Function.Injective (fun x : ℝ × ℝ × ℝ ↦ ((x.1, x.2.1), (x.2.1, x.2.2))) := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  exact Prod.ext (congrArg (fun p ↦ p.1.1) h)
    (Prod.ext (congrArg (fun p ↦ p.1.2) h) (congrArg (fun p ↦ p.2.2) h))

private theorem borel_prod3_eq_comap_gluingMap :
    (inferInstance : MeasurableSpace (ℝ × ℝ × ℝ)) =
      MeasurableSpace.comap (fun x : ℝ × ℝ × ℝ ↦ ((x.1, x.2.1), (x.2.1, x.2.2)))
        inferInstance := by
  let f : ℝ × ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun x ↦ ((x.1, x.2.1), (x.2.1, x.2.2))
  let g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ × ℝ := fun pq ↦ (pq.1.1, pq.1.2, pq.2.2)
  have hf : Measurable f :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
  have hg : Measurable g :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  exact le_antisymm (fun s hs ↦ ⟨g ⁻¹' s, hg hs, by ext ⟨a, b, c⟩; rfl⟩) hf.comap_le

private theorem isProbabilityMeasure_volume_Icc_unit :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩

private theorem gluingMap_null_fst :
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (Measure.dirac (0 : ℝ)))
      {p : ℝ × ℝ | p.2 ≠ 0} = 0 := by
  rw [show {p : ℝ × ℝ | p.2 ≠ 0} = Set.univ ×ˢ ({(0 : ℝ)}ᶜ) from by ext ⟨a, b⟩; simp,
    Measure.prod_prod]
  simp

private theorem gluingMap_null_snd :
    ((Measure.dirac (0 : ℝ)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
      {q : ℝ × ℝ | q.1 ≠ 0} = 0 := by
  rw [show {q : ℝ × ℝ | q.1 ≠ 0} = ({(0 : ℝ)}ᶜ) ×ˢ Set.univ from by ext ⟨a, b⟩; simp,
    Measure.prod_prod]
  simp

private theorem gluingMap_hsupp :
    let f : ℝ × ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun x ↦ ((x.1, x.2.1), (x.2.1, x.2.2))
    let ν₁ : Measure (ℝ × ℝ) := (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (Measure.dirac 0)
    let ν₂ : Measure (ℝ × ℝ) := (Measure.dirac 0).prod (volume.restrict (Set.Icc (0 : ℝ) 1))
    ∃ S₁ S₂ : Set (ℝ × ℝ), MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ Set.range f ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0 := by
  refine ⟨{p | p.2 ≠ 0}, {q | q.1 ≠ 0},
    (measurableSet_eq_fun measurable_snd measurable_const).compl,
    (measurableSet_eq_fun measurable_fst measurable_const).compl, ?_,
    gluingMap_null_fst, gluingMap_null_snd⟩
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨hp, hq⟩
  exact ⟨(a, 0, d), by simp [show b = 0 from by simpa using hp, show c = 0 from by simpa using hq]⟩

/-- Concrete non-vacuous gluing and projection witness on `ℝ × ℝ × ℝ`: overlapping pairs
`((x₀, x₁), (x₁, x₂))` with continuous marginals on `[0, 1]` pinned at `x₁ = 0` uniquely glue to a
probability measure equal to the pushforward along `(p, q) ↦ (p.1, p.2, q.2)`, assign mass
`(1/2) * (1/3)` to `[0, 1/2] × {0} × [0, 1/3]`, and project along `(x₀, x₁, x₂) ↦ (x₀, x₂)` to
the product of the marginals on `[0, 1]`. -/
theorem gluingMap_tensorThrough_witness :
    let f : ℝ × ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun x ↦ ((x.1, x.2.1), (x.2.1, x.2.2))
    let g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ × ℝ := fun pq ↦ (pq.1.1, pq.1.2, pq.2.2)
    let proj : ℝ × ℝ × ℝ → ℝ × ℝ := fun x ↦ (x.1, x.2.2)
    let ν₁ : Measure (ℝ × ℝ) := (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (Measure.dirac 0)
    let ν₂ : Measure (ℝ × ℝ) := (Measure.dirac 0).prod (volume.restrict (Set.Icc (0 : ℝ) 1))
    IsProbabilityMeasure (tensorThrough f ν₁ ν₂) ∧
      tensorThrough f ν₁ ν₂ = (ν₁.prod ν₂).map g ∧
      tensorThrough f ν₁ ν₂
        (Set.Icc (0 : ℝ) (1 / 2) ×ˢ {0} ×ˢ Set.Icc (0 : ℝ) (1 / 3)) =
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 3) ∧
      (tensorThrough f ν₁ ν₂).map proj =
        (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  dsimp only
  have := isProbabilityMeasure_volume_Icc_unit
  let f : ℝ × ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun x ↦ ((x.1, x.2.1), (x.2.1, x.2.2))
  let g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ × ℝ := fun pq ↦ (pq.1.1, pq.1.2, pq.2.2)
  let proj : ℝ × ℝ × ℝ → ℝ × ℝ := fun x ↦ (x.1, x.2.2)
  let ν₁ : Measure (ℝ × ℝ) := (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (Measure.dirac 0)
  let ν₂ : Measure (ℝ × ℝ) := (Measure.dirac 0).prod (volume.restrict (Set.Icc (0 : ℝ) 1))
  have hg_meas : Measurable g := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hinv : ∀ p ∈ ({p : ℝ × ℝ | p.2 ≠ 0}ᶜ) ×ˢ ({q : ℝ × ℝ | q.1 ≠ 0}ᶜ), f (g p) = p := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨hp, hq⟩
    simp [f, g, show b = 0 from by simpa using hp, show c = 0 from by simpa using hq]
  refine ⟨isProbabilityMeasure_tensorThrough
      gluingMap_injective borel_prod3_eq_comap_gluingMap ν₁ ν₂ gluingMap_hsupp,
    tensorThrough_eq_map_of_rightInvOn borel_prod3_eq_comap_gluingMap
      ν₁ ν₂ hg_meas gluingMap_null_fst gluingMap_null_snd hinv, ?_, ?_⟩
  · let A₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ {(0 : ℝ)}
    let A₂ : Set (ℝ × ℝ) := {(0 : ℝ)} ×ˢ Set.Icc (0 : ℝ) (1 / 3)
    have hset : Set.Icc (0 : ℝ) (1 / 2) ×ˢ {(0 : ℝ)} ×ˢ Set.Icc (0 : ℝ) (1 / 3) =
        (Prod.fst ∘ f) ⁻¹' A₁ ∩ (Prod.snd ∘ f) ⁻¹' A₂ := by
      ext ⟨a, b, c⟩
      simp only [Set.mem_prod, Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply,
        f, A₁, A₂, Set.mem_singleton_iff]
      tauto
    rw [hset, tensorThrough_apply_inter gluingMap_injective borel_prod3_eq_comap_gluingMap
      ν₁ ν₂ gluingMap_hsupp (measurableSet_Icc.prod (measurableSet_singleton 0))
      ((measurableSet_singleton 0).prod measurableSet_Icc)]
    simp only [ν₁, ν₂, Measure.prod_prod, Measure.restrict_apply measurableSet_Icc]
    rw [Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by norm_num)),
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by norm_num)),
      Real.volume_Icc, Real.volume_Icc]
    simp
  · have hproj : Measurable proj := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have hnat : tensorThrough id (ν₁.map Prod.fst) (ν₂.map Prod.snd) =
        (tensorThrough f ν₁ ν₂).map proj :=
      tensorThrough_map_map gluingMap_injective borel_prod3_eq_comap_gluingMap
        (MeasurableSpace.comap_id (m := inferInstance)).symm
        measurable_fst measurable_snd hproj rfl ν₁ ν₂ gluingMap_hsupp
    rw [← hnat, show ν₁.map Prod.fst = volume.restrict (Set.Icc (0 : ℝ) 1) from by simp [ν₁],
      show ν₂.map Prod.snd = volume.restrict (Set.Icc (0 : ℝ) 1) from by simp [ν₂]]
    exact (eq_tensorThrough_of_map_eq
      (MeasurableSpace.comap_id (m := inferInstance)).symm Measure.map_id).symm

end ConcreteNonVacuity

end Papers.arxiv_2605_29036
