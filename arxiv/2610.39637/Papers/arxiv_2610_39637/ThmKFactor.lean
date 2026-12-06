module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39637.ThmKRelativeProduct

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Kronecker Factors and Relative Products under Factor Maps

This module formalizes Lemma `\label{K:lem:factor}`
(`sections/thmK.tex`, lines 628–675) of Shisheng Li and Yong Su,
*Solutions to several problems on infinite sumset configurations* (`arXiv:2610.39637v1`), proved
unconditionally under standard Lean axioms:

1. Continuous group homomorphisms `IsFactorHom` between `AbelianKroneckerGroup α` and
   `AbelianKroneckerGroup α'` intertwining the dense homomorphisms `abelianKroneckerHom`, proving
   additivity, uniqueness, and surjectivity.
2. Measure-preserving factor maps `IsFactorMap` (requiring only `μ`-almost-everywhere equivariance
   for each `γ : Γ`, matching the source statement) and `lem_factor_b`: existence and uniqueness
   of the continuous surjective homomorphism `χ : AbelianKroneckerGroup α →+
   AbelianKroneckerGroup α'` with `χ ∘ abelianKroneckerHom α = abelianKroneckerHom α'` and shift
   `c` satisfying `ι ∘ P =ᵐ[μ] χ ∘ κ + c`.
3. Compatibility of Kronecker conditional expectations (`lem_factor_a`) for all `L²(ν)` (and
   bounded Borel) observables: `tilde μ κ (f ∘ P) =ᵐ fun z ↦ tilde ν ι f (χ z + c)` and
   `tilde μ κ (f ∘ P) ∘ κ =ᵐ[μ] tilde ν ι f ∘ ι ∘ P`.
4. Pushforward compatibility of relative products (`lem_factor_c`):
   `(relativeProduct μ κ s).map (Prod.map P P) = relativeProduct ν ι (χ s)` for every `s`.

## Main declarations

* `Papers.arxiv_2610_39637.IsFactorHom`, `Papers.arxiv_2610_39637.IsFactorMap`,
  `Papers.arxiv_2610_39637.IsFactorMap.of_equivariant`.
* `Papers.arxiv_2610_39637.lem_factor_b`,
  `Papers.arxiv_2610_39637.IsFactorMap.exists_isFactorHom`,
  `Papers.arxiv_2610_39637.IsFactorMap.exists_affine`.
* `Papers.arxiv_2610_39637.lem_factor_a`,
  `Papers.arxiv_2610_39637.IsFactorMap.tilde_comp_ae_eq`,
  `Papers.arxiv_2610_39637.IsFactorMap.tilde_comp_ae_eq_of_memLp`.
* `Papers.arxiv_2610_39637.lem_factor_c`,
  `Papers.arxiv_2610_39637.IsFactorMap.map_relativeProduct`.

## Source correspondence

* `sections/thmK.tex`:
  * Lemma `\label{K:lem:factor}` (a) (line 634, 643–647): `IsFactorMap.tilde_comp_ae_eq`,
    `IsFactorMap.tilde_comp_ae_eq_of_memLp`, `lem_factor_a`.
  * Lemma `\label{K:lem:factor}` (b) (lines 635–637, 649–661): `IsFactorHom`,
    `IsFactorHom.surjective`, `IsFactorMap.exists_isFactorHom`, `IsFactorMap.exists_affine`,
    `lem_factor_b`.
  * Lemma `\label{K:lem:factor}` (c) (lines 638, 663–675): `IsFactorMap.map_relativeProduct`,
    `lem_factor_c`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Continuous homomorphisms between Kronecker groups -/

section FactorHom

variable {Γ : Type*} [AddCommGroup Γ] {α α' : Γ →+ CountableTorus}

/-- A continuous map `χ : AbelianKroneckerGroup α → AbelianKroneckerGroup α'` intertwining
`abelianKroneckerHom α` with `abelianKroneckerHom α'`. -/
structure IsFactorHom (α α' : Γ →+ CountableTorus)
    (χ : AbelianKroneckerGroup α → AbelianKroneckerGroup α') : Prop where
  /-- Continuity of `χ`. -/
  continuous : Continuous χ
  /-- Compatibility `χ (abelianKroneckerHom α γ) = abelianKroneckerHom α' γ` on `Γ`. -/
  comp_eq : ∀ γ : Γ, χ (abelianKroneckerHom α γ) = abelianKroneckerHom α' γ

theorem IsFactorHom.map_add {χ : AbelianKroneckerGroup α → AbelianKroneckerGroup α'}
    (h : IsFactorHom α α' χ) (a b : AbelianKroneckerGroup α) :
    χ (a + b) = χ a + χ b := by
  have hd : DenseRange (Prod.map (abelianKroneckerHom α) (abelianKroneckerHom α)) :=
    (denseRange_abelianKroneckerHom α).prodMap (denseRange_abelianKroneckerHom α)
  have key : (fun p : AbelianKroneckerGroup α × AbelianKroneckerGroup α ↦ χ (p.1 + p.2)) =
      fun p ↦ χ p.1 + χ p.2 :=
    hd.equalizer (h.continuous.comp continuous_add)
      ((h.continuous.comp continuous_fst).add (h.continuous.comp continuous_snd))
      (funext fun p ↦ by
        simp only [Function.comp_apply, Prod.map]
        rw [← (abelianKroneckerHom α).map_add, h.comp_eq, h.comp_eq, h.comp_eq,
          (abelianKroneckerHom α').map_add])
  exact congrFun key (a, b)

theorem IsFactorHom.map_zero {χ : AbelianKroneckerGroup α → AbelianKroneckerGroup α'}
    (h : IsFactorHom α α' χ) : χ 0 = 0 := by
  simpa using h.map_add 0 0

theorem IsFactorHom.map_sub {χ : AbelianKroneckerGroup α → AbelianKroneckerGroup α'}
    (h : IsFactorHom α α' χ) (a b : AbelianKroneckerGroup α) :
    χ (a - b) = χ a - χ b := by
  have h1 := h.map_add (a - b) b
  rw [sub_add_cancel] at h1
  rw [h1]; abel

/-- Bundled additive monoid homomorphism associated with `IsFactorHom`. -/
def IsFactorHom.toAddMonoidHom {χ : AbelianKroneckerGroup α → AbelianKroneckerGroup α'}
    (h : IsFactorHom α α' χ) : AbelianKroneckerGroup α →+ AbelianKroneckerGroup α' where
  toFun := χ
  map_zero' := h.map_zero
  map_add' := h.map_add

@[simp]
lemma IsFactorHom.coe_toAddMonoidHom {χ : AbelianKroneckerGroup α → AbelianKroneckerGroup α'}
    (h : IsFactorHom α α' χ) : (h.toAddMonoidHom : AbelianKroneckerGroup α →
      AbelianKroneckerGroup α') = χ := by rfl

/-- Uniqueness of `IsFactorHom` by density of `abelianKroneckerHom α`. -/
theorem IsFactorHom.unique {χ χ' : AbelianKroneckerGroup α → AbelianKroneckerGroup α'}
    (h : IsFactorHom α α' χ) (h' : IsFactorHom α α' χ') : χ = χ' :=
  (denseRange_abelianKroneckerHom α).equalizer h.continuous h'.continuous
    (funext fun γ ↦ by simp [h.comp_eq, h'.comp_eq])

/-- Surjectivity of any `IsFactorHom`: the compact image `range χ` is closed and contains the
dense subgroup `range (abelianKroneckerHom α')`. -/
theorem IsFactorHom.surjective {χ : AbelianKroneckerGroup α → AbelianKroneckerGroup α'}
    (h : IsFactorHom α α' χ) : Function.Surjective χ := by
  rw [← Set.range_eq_univ]
  have hcl : IsClosed (Set.range χ) := (isCompact_range h.continuous).isClosed
  have hsub : Set.range (abelianKroneckerHom α') ⊆ Set.range χ := by
    rintro _ ⟨γ, rfl⟩
    exact ⟨abelianKroneckerHom α γ, h.comp_eq γ⟩
  have hcl_sub := closure_minimal hsub hcl
  rwa [(denseRange_abelianKroneckerHom α').closure_eq, univ_subset_iff] at hcl_sub

theorem isFactorHom_id : IsFactorHom α α id :=
  ⟨continuous_id, fun _ ↦ rfl⟩

private lemma exists_isFactorHom_of_tendsto
    (hc : Tendsto (fun γ ↦ abelianKroneckerHom α' γ) (comap (abelianKroneckerHom α) (𝓝 0))
      (𝓝 0)) :
    ∃ χ, IsFactorHom α α' χ := by
  let _ : UniformSpace Γ := UniformSpace.comap (abelianKroneckerHom α) inferInstance
  have : IsUniformAddGroup Γ := IsUniformAddGroup.comap (abelianKroneckerHom α)
  have he : IsUniformInducing (abelianKroneckerHom α) := ⟨rfl⟩
  have hf : UniformContinuous (abelianKroneckerHom α') := by
    refine uniformContinuous_of_continuousAt_zero (abelianKroneckerHom α') ?_
    rw [ContinuousAt, map_zero, he.isInducing.nhds_eq_comap, map_zero]
    exact hc
  exact ⟨IsDenseInducing.extend (he.isDenseInducing (denseRange_abelianKroneckerHom α))
      (abelianKroneckerHom α'),
    (uniformContinuous_uniformly_extend he (denseRange_abelianKroneckerHom α) hf).continuous,
    uniformly_extend_of_ind he (denseRange_abelianKroneckerHom α) hf⟩

end FactorHom

/-! ### 2. Factor maps and Lemma `\label{K:lem:factor}` (b) -/

section FactorMap

variable {Γ Y Z : Type*} [AddCommGroup Γ] [MeasurableSpace Y] [MeasurableSpace Z]
  [AddAction Γ Y] [AddAction Γ Z]

/-- A measurable factor map `P : Y → Z` from `(Y, μ)` to `(Z, ν)`: Borel measurable, pushing `μ`
forward to `ν`, and commuting `μ`-almost everywhere with each translation `γ : Γ`. -/
structure IsFactorMap (μ : Measure Y) (ν : Measure Z) (P : Y → Z) : Prop where
  /-- Measurability of `P`. -/
  measurable : Measurable P
  /-- `μ`-almost-everywhere equivariance under each `γ : Γ`. -/
  ae_equivariant : ∀ γ : Γ, ∀ᵐ y ∂μ, P (γ +ᵥ y) = γ +ᵥ P y
  /-- Pushforward of `μ` along `P` equals `ν`. -/
  map_eq : μ.map P = ν

/-- Constructor for `IsFactorMap` when `P` is everywhere equivariant. -/
theorem IsFactorMap.of_equivariant {μ : Measure Y} {ν : Measure Z} {P : Y → Z}
    (hm : Measurable P) (he : ∀ (γ : Γ) (y : Y), P (γ +ᵥ y) = γ +ᵥ P y) (hmap : μ.map P = ν) :
    IsFactorMap (Γ := Γ) μ ν P :=
  ⟨hm, fun γ ↦ .of_forall (he γ), hmap⟩

theorem IsFactorMap.ae_comp {μ : Measure Y} {ν : Measure Z} {P : Y → Z}
    (hP : IsFactorMap (Γ := Γ) μ ν P) {p : Z → Prop} (h : ∀ᵐ z ∂ν, p z) :
    ∀ᵐ y ∂μ, p (P y) := by
  rw [← hP.map_eq] at h
  exact ae_of_ae_map hP.measurable.aemeasurable h

theorem IsFactorMap.ae_equivariant_comp {α' : Γ →+ CountableTorus} {μ : Measure Y}
    {ν : Measure Z} {P : Y → Z} {ι : Z → AbelianKroneckerGroup α'}
    (hP : IsFactorMap (Γ := Γ) μ ν P) (hι : IsRotationFactor ν α' ι) (γ : Γ) :
    ∀ᵐ y ∂μ, ι (P (γ +ᵥ y)) = ι (P y) + abelianKroneckerHom α' γ := by
  filter_upwards [hP.ae_comp (hι.ae_equivariant γ), hP.ae_equivariant γ] with y hy hPy
  rw [hPy, hy]

/-- Continuity at `0` of `abelianKroneckerHom α γ ↦ abelianKroneckerHom α' γ` deduced from
eigenfunction factorization (`lem_kron_b_unique`). -/
theorem IsFactorMap.tendsto_abelianKroneckerHom [MeasurableConstVAdd Γ Y]
    {α α' : Γ →+ CountableTorus} {μ : Measure Y} {ν : Measure Z} [IsProbabilityMeasure μ]
    [VAddInvariantMeasure Γ Y μ] {κ : Y → AbelianKroneckerGroup α}
    {ι : Z → AbelianKroneckerGroup α'} {P : Y → Z} (hP : IsFactorMap (Γ := Γ) μ ν P)
    (hκ : IsAbelianKroneckerMap μ α κ) (hι : IsRotationFactor ν α' ι) :
    Tendsto (fun γ ↦ abelianKroneckerHom α' γ) (comap (abelianKroneckerHom α) (𝓝 0)) (𝓝 0) := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  intro j
  set e : C(AbelianKroneckerGroup α', ℂ) := kroneckerChar α' (Finsupp.single j 1) with he_def
  have he : e ∈ kroneckerCharSet α' := mem_kroneckerCharSet_iff.mpr ⟨_, rfl⟩
  have he_apply : ∀ w : AbelianKroneckerGroup α',
      e w = (AddCircle.toCircle (w.1 j) : ℂ) := fun w ↦ by
    rw [he_def, kroneckerChar_apply, torusChar_def]
    simp [Finsupp.sum_single_index]
  set h : Y → ℂ := fun y ↦ e (ι (P y)) with hh_def
  have hhb : IsBoundedMeasurable h :=
    ⟨e.continuous.measurable.comp (hι.measurable.comp hP.measurable), 1,
      fun _ ↦ (kroneckerCharSet_norm_eq he _).le⟩
  have hne : ¬ (h =ᵐ[μ] 0) := fun h0 ↦ by
    have : (ae μ).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
    obtain ⟨y, hy⟩ := h0.exists
    have hnorm := kroneckerCharSet_norm_eq he (ι (P y))
    change e (ι (P y)) = 0 at hy
    rw [hy, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have heig : ∀ γ : Γ,
      (fun y ↦ h (γ +ᵥ y)) =ᵐ[μ] fun y ↦ e (abelianKroneckerHom α' γ) * h y := fun γ ↦
    (hP.ae_equivariant_comp hι γ).mono fun _ hy ↦ by
      simp only [hh_def, hy, kroneckerCharSet_map_add he, mul_comm]
  obtain ⟨_, φ, _, hφ_char, hφ_comp, _, _⟩ := lem_kron_b_unique hκ (hhb.memLp 2) hne heig
  have hlim : Tendsto (fun γ ↦ e (abelianKroneckerHom α' γ))
      (comap (abelianKroneckerHom α) (𝓝 0)) (𝓝 1) := by
    have hc0 : Tendsto (fun γ ↦ φ (abelianKroneckerHom α γ))
        (comap (abelianKroneckerHom α) (𝓝 0)) (𝓝 (φ 0)) :=
      (φ.continuous.tendsto 0).comp tendsto_comap
    rw [(isKroneckerCharacter_iff.mp hφ_char).1] at hc0
    exact hc0.congr hφ_comp
  have hlim' : Tendsto
      (fun γ ↦ AddCircle.homeomorphCircle (T := 1) one_ne_zero
        ((abelianKroneckerHom α' γ).1 j))
      (comap (abelianKroneckerHom α) (𝓝 0)) (𝓝 1) := by
    have hind : Topology.IsInducing ((↑) : Circle → ℂ) := Topology.IsInducing.subtypeVal
    refine hind.tendsto_nhds_iff.mpr ?_
    simp only [AddCircle.homeomorphCircle_apply]
    exact hlim.congr fun γ ↦ he_apply (abelianKroneckerHom α' γ)
  have h0 : (AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm 1 = 0 := by
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply]
    simp
  have hres :=
    ((AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm.continuous.tendsto 1).comp hlim'
  rw [h0] at hres
  simpa [Function.comp_def, Homeomorph.symm_apply_apply] using hres

/-- Existence of the continuous Kronecker homomorphism `IsFactorHom α α' χ` (`lem_factor_b`). -/
theorem IsFactorMap.exists_isFactorHom [MeasurableConstVAdd Γ Y]
    {α α' : Γ →+ CountableTorus} {μ : Measure Y} {ν : Measure Z} [IsProbabilityMeasure μ]
    [VAddInvariantMeasure Γ Y μ] {κ : Y → AbelianKroneckerGroup α}
    {ι : Z → AbelianKroneckerGroup α'} {P : Y → Z} (hP : IsFactorMap (Γ := Γ) μ ν P)
    (hκ : IsAbelianKroneckerMap μ α κ) (hι : IsRotationFactor ν α' ι) :
    ∃ χ, IsFactorHom α α' χ :=
  exists_isFactorHom_of_tendsto (hP.tendsto_abelianKroneckerHom hκ hι)

/-- Existence of the translation constant `c : AbelianKroneckerGroup α'` such that
`ι ∘ P =ᵐ[μ] χ ∘ κ + c` (`lem_factor_b`). -/
theorem IsFactorMap.exists_affine {α α' : Γ →+ CountableTorus}
    {μ : Measure Y} {ν : Measure Z} [ErgodicVAdd Γ Y μ] {κ : Y → AbelianKroneckerGroup α}
    {ι : Z → AbelianKroneckerGroup α'} {P : Y → Z} (hP : IsFactorMap (Γ := Γ) μ ν P)
    (hκ : IsRotationFactor μ α κ) (hι : IsRotationFactor ν α' ι)
    {χ : AbelianKroneckerGroup α → AbelianKroneckerGroup α'} (hχ : IsFactorHom α α' χ) :
    ∃ c : AbelianKroneckerGroup α', ∀ᵐ y ∂μ, ι (P y) = χ (κ y) + c := by
  have hg : Measurable fun y ↦ ι (P y) - χ (κ y) :=
    (hι.measurable.comp hP.measurable).sub (hχ.continuous.measurable.comp hκ.measurable)
  obtain ⟨c, hc⟩ := ergodicVAdd_ae_eq_const (Γ := Γ) hg fun γ ↦ by
    filter_upwards [hP.ae_equivariant_comp hι γ, hκ.ae_equivariant γ] with y h1 h2
    simp only [h1, h2, hχ.map_add, hχ.comp_eq]
    abel
  exact ⟨c, hc.mono fun y hy ↦ by
    have hy' : ι (P y) - χ (κ y) = c := hy
    rw [← hy']; abel⟩

/-- Full statement of Lemma `\label{K:lem:factor}` (b): there is a unique continuous additive
homomorphism `χ : AbelianKroneckerGroup α →+ AbelianKroneckerGroup α'` with
`χ ∘ abelianKroneckerHom α = abelianKroneckerHom α'`; moreover `χ` is surjective and satisfies
`ι ∘ P =ᵐ[μ] χ ∘ κ + c` for some `c : AbelianKroneckerGroup α'`. -/
theorem lem_factor_b [MeasurableConstVAdd Γ Y] {α α' : Γ →+ CountableTorus}
    {μ : Measure Y} {ν : Measure Z} [IsProbabilityMeasure μ] [ErgodicVAdd Γ Y μ]
    {κ : Y → AbelianKroneckerGroup α} {ι : Z → AbelianKroneckerGroup α'} {P : Y → Z}
    (hP : IsFactorMap (Γ := Γ) μ ν P) (hκ : IsAbelianKroneckerMap μ α κ)
    (hι : IsAbelianKroneckerMap ν α' ι) :
    ∃ χ : AbelianKroneckerGroup α →+ AbelianKroneckerGroup α',
      Continuous χ ∧
        (∀ γ : Γ, χ (abelianKroneckerHom α γ) = abelianKroneckerHom α' γ) ∧
        (∀ χ' : AbelianKroneckerGroup α →+ AbelianKroneckerGroup α',
          Continuous χ' →
            (∀ γ : Γ, χ' (abelianKroneckerHom α γ) = abelianKroneckerHom α' γ) → χ' = χ) ∧
        Function.Surjective χ ∧
        ∃ c : AbelianKroneckerGroup α', ∀ᵐ y ∂μ, ι (P y) = χ (κ y) + c := by
  have hrotκ := isRotationFactor_of_isAbelianKroneckerMap hκ
  have hrotι := isRotationFactor_of_isAbelianKroneckerMap hι
  obtain ⟨χ₀, hχ₀⟩ := hP.exists_isFactorHom hκ hrotι
  obtain ⟨c, hc⟩ := hP.exists_affine hrotκ hrotι hχ₀
  refine ⟨hχ₀.toAddMonoidHom, hχ₀.continuous, hχ₀.comp_eq, fun χ' hχ'c hχ'eq ↦ ?_,
    hχ₀.surjective, c, hc⟩
  have heq : (χ' : AbelianKroneckerGroup α → AbelianKroneckerGroup α') = χ₀ :=
    IsFactorHom.unique ⟨hχ'c, hχ'eq⟩ hχ₀
  exact AddMonoidHom.ext fun z ↦ congrFun heq z

end FactorMap

/-! ### 3. Conditional expectations and relative products under factor maps (`lem_factor_a`,
`lem_factor_c`) -/

section FactorTildeAndProduct

private lemma measure_prod_ext_factor {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ ν : Measure (Y × Z)} [IsFiniteMeasure μ]
    (h : ∀ A B, MeasurableSet A → MeasurableSet B → μ (A ×ˢ B) = ν (A ×ˢ B)) : μ = ν := by
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩; exact h A B hA hB
  · rw [← Set.univ_prod_univ]; exact h _ _ MeasurableSet.univ MeasurableSet.univ

private lemma measure_eq_of_real_eq_factor {X X' : Type*} [MeasurableSpace X]
    [MeasurableSpace X'] {μ : Measure X} {ν : Measure X'} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {s : Set X} {s' : Set X'} (h : μ.real s = ν.real s') : μ s = ν s' :=
  (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

private lemma measurePreserving_add_right_haar {Γ : Type*} [AddCommGroup Γ]
    (α : Γ →+ CountableTorus) (k : AbelianKroneckerGroup α) :
    MeasurePreserving (fun z ↦ z + k) (abelianKroneckerHaar α) (abelianKroneckerHaar α) :=
  ⟨measurable_add_const k, map_add_right_abelianKroneckerHaar α k⟩

/-- General almost-everywhere congruence of `tilde μ κ` without measurability assumptions on the
observables. -/
theorem IsRotationFactor.tilde_congr_ae_general {Γ Y : Type*} [AddCommGroup Γ]
    [MeasurableSpace Y] [StandardBorelSpace Y] [AddAction Γ Y] {α : Γ →+ CountableTorus}
    {μ : Measure Y} [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α}
    (h : IsRotationFactor μ α κ) {F G : Y → ℂ} (hFG : F =ᵐ[μ] G) :
    tilde μ κ F =ᵐ[abelianKroneckerHaar α] tilde μ κ G := by
  have hnull : μ {y | F y ≠ G y} = 0 := hFG
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null hnull
  have hbind : ∫⁻ z, dis μ κ z N ∂abelianKroneckerHaar α = 0 := by
    rw [← Measure.bind_apply hNm (dis μ κ).aemeasurable, h.bind_dis, hN0]
  have haeN : ∀ᵐ z ∂abelianKroneckerHaar α, dis μ κ z N = 0 :=
    (lintegral_eq_zero_iff ((dis μ κ).measurable_coe hNm)).mp hbind
  filter_upwards [haeN] with z hz
  have h0 : dis μ κ z {y | F y ≠ G y} = 0 := measure_mono_null hsub hz
  have hFGz : F =ᵐ[dis μ κ z] G := h0
  simp only [tilde_def]
  exact integral_congr_ae hFGz

private lemma ae_integrable_dis_of_integrable {Γ Y : Type*} [AddCommGroup Γ]
    [MeasurableSpace Y] [StandardBorelSpace Y] [AddAction Γ Y] {α : Γ →+ CountableTorus}
    {μ : Measure Y} [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α}
    (h : IsRotationFactor μ α κ) {F : Y → ℂ} (hFm : Measurable F) (hF : Integrable F μ) :
    ∀ᵐ z ∂abelianKroneckerHaar α, Integrable F (dis μ κ z) := by
  have hsnd : (abelianKroneckerHaar α ⊗ₘ dis μ κ).map Prod.snd = μ := by
    rw [← Measure.snd, Measure.snd_compProd, h.bind_dis]
  have hint_prod : Integrable (fun p : AbelianKroneckerGroup α × Y ↦ F p.2)
      (abelianKroneckerHaar α ⊗ₘ dis μ κ) := by
    rw [← hsnd] at hF
    exact (integrable_map_measure hFm.aestronglyMeasurable measurable_snd.aemeasurable).mp hF
  exact ((Measure.integrable_compProd_iff
    (hFm.comp measurable_snd).aestronglyMeasurable).mp hint_prod).1

/-- Pushforward of `abelianKroneckerHaar α` along `z ↦ χ z + c` equals `abelianKroneckerHaar α'`. -/
theorem IsFactorMap.map_affine_abelianKroneckerHaar {Γ Y Z : Type*} [AddCommGroup Γ]
    [MeasurableSpace Y] [MeasurableSpace Z] [AddAction Γ Y] [AddAction Γ Z]
    {α α' : Γ →+ CountableTorus} {μ : Measure Y} {ν : Measure Z}
    {κ : Y → AbelianKroneckerGroup α} {ι : Z → AbelianKroneckerGroup α'} {P : Y → Z}
    (hP : IsFactorMap (Γ := Γ) μ ν P) (hκ : IsRotationFactor μ α κ)
    (hι : IsRotationFactor ν α' ι)
    {χ : AbelianKroneckerGroup α → AbelianKroneckerGroup α'} (hχ : IsFactorHom α α' χ)
    {c : AbelianKroneckerGroup α'} (hc : ∀ᵐ y ∂μ, ι (P y) = χ (κ y) + c) :
    (abelianKroneckerHaar α).map (fun z ↦ χ z + c) = abelianKroneckerHaar α' := by
  have hm : Measurable fun z : AbelianKroneckerGroup α ↦ χ z + c :=
    hχ.continuous.measurable.add_const c
  rw [← hκ.map_eq, Measure.map_map hm hκ.measurable, ← hι.map_eq, ← hP.map_eq,
    Measure.map_map hι.measurable hP.measurable]
  exact Measure.map_congr (hc.mono fun _ hy ↦ hy.symm)

/-- Bounded-observable form of Lemma `\label{K:lem:factor}` (a):
`tilde μ κ (F ∘ P) =ᵐ[abelianKroneckerHaar α] fun z ↦ tilde ν ι F (χ z + c)`. -/
theorem IsFactorMap.tilde_comp_ae_eq {Γ Y Z : Type*} [AddCommGroup Γ] [Countable Γ]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z]
    [AddAction Γ Y] [MeasurableConstVAdd Γ Y] [AddAction Γ Z] [MeasurableConstVAdd Γ Z]
    {α α' : Γ →+ CountableTorus} {μ : Measure Y} {ν : Measure Z} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [VAddInvariantMeasure Γ Y μ] [VAddInvariantMeasure Γ Z ν]
    {κ : Y → AbelianKroneckerGroup α} {ι : Z → AbelianKroneckerGroup α'} {P : Y → Z}
    (hP : IsFactorMap (Γ := Γ) μ ν P) (hκ : IsRotationFactor μ α κ)
    (hι : IsAbelianKroneckerMap ν α' ι)
    {χ : AbelianKroneckerGroup α → AbelianKroneckerGroup α'} (hχ : IsFactorHom α α' χ)
    {c : AbelianKroneckerGroup α'} (hc : ∀ᵐ y ∂μ, ι (P y) = χ (κ y) + c)
    {F : Z → ℂ} (hF : IsBoundedMeasurable F) :
    tilde μ κ (fun y ↦ F (P y)) =ᵐ[abelianKroneckerHaar α]
      fun z ↦ tilde ν ι F (χ z + c) := by
  set v : Z → ℂ := fun z ↦ F z - tilde ν ι F (ι z) with hv_def
  have hv : IsBoundedMeasurable v := hF.sub (hF.tilde.comp hι.measurable)
  have hwm : IsWeaklyMixingFunction Γ ν v := isWeaklyMixingFunction_sub_tilde hι hF
  have hwm' : IsWeaklyMixingFunction Γ μ (fun y ↦ v (P y)) :=
    IsWeaklyMixingFunction.comp_ae hP.measurable hP.ae_equivariant hv.meas
      (by rw [hP.map_eq]; exact hwm)
  have h0 := hwm'.tilde_ae_eq_zero (v := fun y ↦ v (P y)) (hv.comp hP.measurable) hκ
  set H : AbelianKroneckerGroup α → ℂ := fun z ↦ tilde ν ι F (χ z + c) with hH_def
  have hHb : IsBoundedMeasurable H := hF.tilde.comp (hχ.continuous.measurable.add_const c)
  have hsplit : ∀ y, F (P y) = v (P y) + tilde ν ι F (ι (P y)) := fun _ ↦ by simp [hv_def]
  have hae : (fun y ↦ tilde ν ι F (ι (P y))) =ᵐ[μ] fun y ↦ H (κ y) :=
    hc.mono fun _ hy ↦ by simp only [hH_def, hy]
  have h2 := hκ.tilde_congr_ae (F := fun y ↦ tilde ν ι F (ι (P y))) (G := fun y ↦ H (κ y))
    ((hF.tilde.comp hι.measurable).comp hP.measurable).meas (hHb.comp hκ.measurable).meas hae
  filter_upwards [h0, h2, hκ.tilde_comp H] with z hz0 hz2 hz3
  dsimp only [Pi.zero_apply] at hz0
  have hadd : tilde μ κ (fun y ↦ F (P y)) z =
      tilde μ κ (fun y ↦ v (P y)) z + tilde μ κ (fun y ↦ tilde ν ι F (ι (P y))) z := by
    rw [← tilde_add (F := fun y ↦ v (P y)) (G := fun y ↦ tilde ν ι F (ι (P y)))
      (hv.comp hP.measurable) ((hF.tilde.comp hι.measurable).comp hP.measurable)]
    congr 1; funext y; exact hsplit y
  rw [hadd, hz0, zero_add, hz2, hz3]

/-- General `L²(ν)` form of Lemma `\label{K:lem:factor}` (a): for any `f ∈ L²(ν)`,
`tilde μ κ (f ∘ P) =ᵐ[abelianKroneckerHaar α] fun z ↦ tilde ν ι f (χ z + c)`. -/
theorem IsFactorMap.tilde_comp_ae_eq_of_memLp {Γ Y Z : Type*} [AddCommGroup Γ] [Countable Γ]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z]
    [AddAction Γ Y] [MeasurableConstVAdd Γ Y] [AddAction Γ Z] [MeasurableConstVAdd Γ Z]
    {α α' : Γ →+ CountableTorus} {μ : Measure Y} {ν : Measure Z} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [VAddInvariantMeasure Γ Y μ] [VAddInvariantMeasure Γ Z ν]
    {κ : Y → AbelianKroneckerGroup α} {ι : Z → AbelianKroneckerGroup α'} {P : Y → Z}
    (hP : IsFactorMap (Γ := Γ) μ ν P) (hκ : IsRotationFactor μ α κ)
    (hι : IsAbelianKroneckerMap ν α' ι)
    {χ : AbelianKroneckerGroup α → AbelianKroneckerGroup α'} (hχ : IsFactorHom α α' χ)
    {c : AbelianKroneckerGroup α'} (hc : ∀ᵐ y ∂μ, ι (P y) = χ (κ y) + c)
    {f : Z → ℂ} (hf : MemLp f 2 ν) :
    tilde μ κ (fun y ↦ f (P y)) =ᵐ[abelianKroneckerHaar α]
      fun z ↦ tilde ν ι f (χ z + c) := by
  have hrotι := isRotationFactor_of_isAbelianKroneckerMap hι
  have hmap_aff := hP.map_affine_abelianKroneckerHaar hκ hrotι hχ hc
  have haff_m : Measurable fun z : AbelianKroneckerGroup α ↦ χ z + c :=
    hχ.continuous.measurable.add_const c
  let g : Z → ℂ := hf.aestronglyMeasurable.mk f
  have hgm : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[ν] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g ν := (hf.integrable one_le_two).congr hfg
  have hgP_int : Integrable (fun y ↦ g (P y)) μ := by
    have hg' := hg_int
    rw [← hP.map_eq] at hg'
    exact (integrable_map_measure hgm.aestronglyMeasurable hP.measurable.aemeasurable).mp hg'
  let tr : ℕ → Z → ℂ := fun N x ↦ if ‖g x‖ ≤ (N : ℝ) then g x else 0
  have htr_b : ∀ N, IsBoundedMeasurable (tr N) := fun N ↦
    ⟨Measurable.ite (measurableSet_le hgm.norm measurable_const) hgm measurable_const, N,
      fun x ↦ by
        dsimp only [tr]
        split_ifs with hx
        · exact hx
        · simp⟩
  have htr_le : ∀ N x, ‖tr N x‖ ≤ ‖g x‖ := fun N x ↦ by
    dsimp only [tr]
    split_ifs
    · exact le_rfl
    · simp
  have htr_lim : ∀ x, Tendsto (fun N ↦ tr N x) atTop (𝓝 (g x)) := fun x ↦
    tendsto_atTop_of_eventually_const (i₀ := ⌈‖g x‖⌉₊) fun N hN ↦ by
      dsimp only [tr]
      split_ifs with hlt
      · rfl
      · exact absurd ((Nat.le_ceil _).trans (Nat.cast_le.mpr hN)) hlt
  have hae_ν : ∀ᵐ w ∂abelianKroneckerHaar α',
      Tendsto (fun N ↦ tilde ν ι (tr N) w) atTop (𝓝 (tilde ν ι g w)) := by
    filter_upwards [ae_integrable_dis_of_integrable hrotι hgm hg_int] with w hw
    simp only [tilde_def]
    exact tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
      (fun N ↦ (htr_b N).meas.aestronglyMeasurable) hw.norm
      (fun N ↦ .of_forall (htr_le N)) (.of_forall htr_lim)
  have hae_ν_pull : ∀ᵐ z ∂abelianKroneckerHaar α,
      Tendsto (fun N ↦ tilde ν ι (tr N) (χ z + c)) atTop (𝓝 (tilde ν ι g (χ z + c))) := by
    rw [← hmap_aff] at hae_ν
    exact ae_of_ae_map haff_m.aemeasurable hae_ν
  have hae_μ : ∀ᵐ z ∂abelianKroneckerHaar α,
      Tendsto (fun N ↦ tilde μ κ (fun y ↦ tr N (P y)) z) atTop
        (𝓝 (tilde μ κ (fun y ↦ g (P y)) z)) := by
    filter_upwards [ae_integrable_dis_of_integrable hκ (hgm.comp hP.measurable) hgP_int]
      with z hz
    simp only [tilde_def]
    exact tendsto_integral_of_dominated_convergence (fun y ↦ ‖g (P y)‖)
      (fun N ↦ ((htr_b N).comp hP.measurable).meas.aestronglyMeasurable) hz.norm
      (fun N ↦ .of_forall fun y ↦ htr_le N (P y)) (.of_forall fun y ↦ htr_lim (P y))
  have hae_eqN : ∀ᵐ z ∂abelianKroneckerHaar α, ∀ N,
      tilde μ κ (fun y ↦ tr N (P y)) z = tilde ν ι (tr N) (χ z + c) :=
    ae_all_iff.mpr fun N ↦ hP.tilde_comp_ae_eq hκ hι hχ hc (htr_b N)
  have hg_ae : tilde μ κ (fun y ↦ g (P y)) =ᵐ[abelianKroneckerHaar α]
      fun z ↦ tilde ν ι g (χ z + c) := by
    filter_upwards [hae_μ, hae_ν_pull, hae_eqN] with z hz1 hz2 hzN
    exact tendsto_nhds_unique hz1 (hz2.congr fun N ↦ (hzN N).symm)
  have hf_μ : tilde μ κ (fun y ↦ f (P y)) =ᵐ[abelianKroneckerHaar α]
      tilde μ κ (fun y ↦ g (P y)) :=
    hκ.tilde_congr_ae_general (hP.ae_comp hfg)
  have hf_ν : tilde ν ι g =ᵐ[abelianKroneckerHaar α'] tilde ν ι f :=
    hrotι.tilde_congr_ae_general hfg.symm
  have hf_ν_pull : (fun z ↦ tilde ν ι g (χ z + c)) =ᵐ[abelianKroneckerHaar α]
      fun z ↦ tilde ν ι f (χ z + c) := by
    rw [← hmap_aff] at hf_ν
    exact ae_of_ae_map haff_m.aemeasurable hf_ν
  exact (hf_μ.trans hg_ae).trans hf_ν_pull

/-- Pullback form of Lemma `\label{K:lem:factor}` (a) on `(Y, μ)`: for every `f ∈ L²(ν)`,
`𝔼_μ(f ∘ P | κ) =ᵐ[μ] 𝔼_ν(f | ι) ∘ P`. -/
theorem lem_factor_a {Γ Y Z : Type*} [AddCommGroup Γ] [Countable Γ]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z]
    [AddAction Γ Y] [MeasurableConstVAdd Γ Y] [AddAction Γ Z] [MeasurableConstVAdd Γ Z]
    {α α' : Γ →+ CountableTorus} {μ : Measure Y} {ν : Measure Z} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [ErgodicVAdd Γ Y μ] [VAddInvariantMeasure Γ Z ν]
    {κ : Y → AbelianKroneckerGroup α} {ι : Z → AbelianKroneckerGroup α'} {P : Y → Z}
    (hP : IsFactorMap (Γ := Γ) μ ν P) (hκ : IsAbelianKroneckerMap μ α κ)
    (hι : IsAbelianKroneckerMap ν α' ι) {f : Z → ℂ} (hf : MemLp f 2 ν) :
    (fun y ↦ tilde μ κ (fun y' ↦ f (P y')) (κ y)) =ᵐ[μ]
      fun y ↦ tilde ν ι f (ι (P y)) := by
  have hrotκ := isRotationFactor_of_isAbelianKroneckerMap hκ
  have hrotι := isRotationFactor_of_isAbelianKroneckerMap hι
  obtain ⟨χ, hχ⟩ := hP.exists_isFactorHom hκ hrotι
  obtain ⟨c, hc⟩ := hP.exists_affine hrotκ hrotι hχ
  have haeK : ∀ᵐ z ∂abelianKroneckerHaar α,
      tilde μ κ (fun y' ↦ f (P y')) z = tilde ν ι f (χ z + c) :=
    hP.tilde_comp_ae_eq_of_memLp hrotκ hι hχ hc hf
  rw [← hκ.map_eq] at haeK
  have haeY := ae_of_ae_map hκ.measurable.aemeasurable haeK
  filter_upwards [haeY, hc] with y hy hcy
  rw [hy, ← hcy]

/-- Lemma `\label{K:lem:factor}` (c): for every `s : AbelianKroneckerGroup α`,
`(relativeProduct μ κ s).map (Prod.map P P) = relativeProduct ν ι (χ s)`. -/
theorem IsFactorMap.map_relativeProduct {Γ Y Z : Type*} [AddCommGroup Γ] [Countable Γ]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z]
    [AddAction Γ Y] [MeasurableConstVAdd Γ Y] [AddAction Γ Z] [MeasurableConstVAdd Γ Z]
    {α α' : Γ →+ CountableTorus} {μ : Measure Y} {ν : Measure Z} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [VAddInvariantMeasure Γ Y μ] [VAddInvariantMeasure Γ Z ν]
    {κ : Y → AbelianKroneckerGroup α} {ι : Z → AbelianKroneckerGroup α'} {P : Y → Z}
    (hP : IsFactorMap (Γ := Γ) μ ν P) (hκ : IsRotationFactor μ α κ)
    (hι : IsAbelianKroneckerMap ν α' ι)
    {χ : AbelianKroneckerGroup α → AbelianKroneckerGroup α'} (hχ : IsFactorHom α α' χ)
    {c : AbelianKroneckerGroup α'} (hc : ∀ᵐ y ∂μ, ι (P y) = χ (κ y) + c)
    (s : AbelianKroneckerGroup α) :
    (relativeProduct μ κ s).map (Prod.map P P) = relativeProduct ν ι (χ s) := by
  have hPP : Measurable (Prod.map P P) := hP.measurable.prodMap hP.measurable
  refine measure_prod_ext_factor fun A B hA hB ↦ ?_
  rw [Measure.map_apply hPP (hA.prod hB), Set.preimage_prod_map_prod]
  apply measure_eq_of_real_eq_factor
  apply Complex.ofReal_injective
  rw [relativeProduct_real_prod_complex (hP.measurable hA) (hP.measurable hB),
    relativeProduct_real_prod_complex hA hB]
  have hiA : (P ⁻¹' A).indicator (fun _ ↦ (1 : ℂ)) = fun y ↦ A.indicator (fun _ ↦ 1) (P y) := by
    funext y; by_cases hy : P y ∈ A <;> simp [Set.indicator, hy]
  have hiB : (P ⁻¹' B).indicator (fun _ ↦ (1 : ℂ)) = fun y ↦ B.indicator (fun _ ↦ 1) (P y) := by
    funext y; by_cases hy : P y ∈ B <;> simp [Set.indicator, hy]
  rw [hiA, hiB]
  have eA := hP.tilde_comp_ae_eq hκ hι hχ hc (.indicator hA)
  have eB := (measurePreserving_add_right_haar α s).quasiMeasurePreserving.ae
    (p := fun z ↦ tilde μ κ (fun y ↦ B.indicator (fun _ ↦ (1 : ℂ)) (P y)) z =
      tilde ν ι (B.indicator fun _ ↦ 1) (χ z + c))
    (hP.tilde_comp_ae_eq hκ hι hχ hc (.indicator hB))
  have e3 : (fun z ↦ tilde μ κ (fun y ↦ A.indicator (fun _ ↦ (1 : ℂ)) (P y)) z *
      tilde μ κ (fun y ↦ B.indicator (fun _ ↦ (1 : ℂ)) (P y)) (z + s)) =ᵐ[abelianKroneckerHaar α]
      fun z ↦ tilde ν ι (A.indicator fun _ ↦ 1) (χ z + c) *
        tilde ν ι (B.indicator fun _ ↦ 1) (χ (z + s) + c) := by
    filter_upwards [eA, eB] with z h1 h2
    rw [h1, h2]
  rw [integral_congr_ae e3]
  have hG : Measurable fun u ↦ tilde ν ι (A.indicator fun _ ↦ (1 : ℂ)) u *
      tilde ν ι (B.indicator fun _ ↦ (1 : ℂ)) (u + χ s) :=
    (IsBoundedMeasurable.indicator hA).tilde.meas.mul
      ((IsBoundedMeasurable.indicator hB).tilde.meas.comp (measurable_add_const _))
  rw [← hP.map_affine_abelianKroneckerHaar hκ (isRotationFactor_of_isAbelianKroneckerMap hι)
      hχ hc,
    integral_map (hχ.continuous.measurable.add_const c).aemeasurable hG.aestronglyMeasurable]
  congr 1; funext z
  rw [hχ.map_add]; congr 2; abel

/-- Named alias `lem_factor_c` for relative-product pushforward along `(P × P)`. -/
theorem lem_factor_c {Γ Y Z : Type*} [AddCommGroup Γ] [Countable Γ]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z]
    [AddAction Γ Y] [MeasurableConstVAdd Γ Y] [AddAction Γ Z] [MeasurableConstVAdd Γ Z]
    {α α' : Γ →+ CountableTorus} {μ : Measure Y} {ν : Measure Z} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [VAddInvariantMeasure Γ Y μ] [VAddInvariantMeasure Γ Z ν]
    {κ : Y → AbelianKroneckerGroup α} {ι : Z → AbelianKroneckerGroup α'} {P : Y → Z}
    (hP : IsFactorMap (Γ := Γ) μ ν P) (hκ : IsAbelianKroneckerMap μ α κ)
    (hι : IsAbelianKroneckerMap ν α' ι)
    {χ : AbelianKroneckerGroup α → AbelianKroneckerGroup α'} (hχ : IsFactorHom α α' χ)
    {c : AbelianKroneckerGroup α'} (hc : ∀ᵐ y ∂μ, ι (P y) = χ (κ y) + c)
    (s : AbelianKroneckerGroup α) :
    (relativeProduct μ κ s).map (Prod.map P P) = relativeProduct ν ι (χ s) :=
  hP.map_relativeProduct (isRotationFactor_of_isAbelianKroneckerMap hκ) hι hχ hc s

end FactorTildeAndProduct

end Papers.arxiv_2610_39637
