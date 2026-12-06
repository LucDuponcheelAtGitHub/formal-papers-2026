module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dali Zangurashvili, "Idempotent radicals and factorization systems", arXiv:2610.34969,
https://arxiv.org/abs/2610.34969. Original paper copyright (c) 2026 Dali Zangurashvili,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.CategoryTheory.MorphismProperty.RegularFactorization
public import Mathlib.Algebra.Category.ModuleCat.Images
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import TauCeti.Algebra.Category.ModuleCat.Quotient

/-!
# Factorization Systems on `ModuleCat`

This module formalizes the theory of orthogonal factorization systems in arbitrary categories and
specifically on the category `ModuleCat.{v} Λ` of left unital modules over a ring `Λ`. It
establishes the equivalence between `CategoryTheory.MorphismProperty.IsOrthogonalFactorization`
and the three-axiom characterization using isomorphism invariance, factorization existence, and
unique diagonal lifting, packages orthogonal factorization systems into the partial order
`OrthFactorization`, and develops `𝕄`-submodules, properties
(a)–(g) (including pullback/comap stability and its converse, pushout/map stability for
`𝔼`-quotients and its converse, cancellation, arbitrary intersections, smallest `𝕄`-submodules,
and largest `𝔼`-quotient kernels), and non-vacuous instantiations on `ModuleCat`.

## Main declarations
- `CategoryTheory.MorphismProperty.IsOrthogonalFactorization.of_respectsIso`,
  `isOrthogonalFactorization_iff_respectsIso`:
  three-axiom characterization of orthogonal factorization systems on any category using
  `RespectsIso`, `HasFactorization`, and `HasUniqueLiftingProperty`.
- `OrthFactorization`,
  `OrthFactorization.instPartialOrder`,
  `OrthFactorization.le_def`,
  `OrthFactorization.left_le_left_iff`:
  bundled orthogonal factorization systems ordered by inclusion of the right class, reversing the
  order on the left class.
- `IsMSubmodule`, `isMSubmodule_range_iff`, `isMSubmodule_top`:
  `𝕄`-submodules of a left `Λ`-module and characterization of `𝕄`-morphisms via ranges.
- `range_eq_of_mapFactorizationData`, `ker_eq_of_mapFactorizationData`,
  `ullp_eq`, `urlp_eq`, `inf_eq_isomorphisms`,
  `isMultiplicative`:
  module-theoretic forms of properties (a)–(d) of orthogonal factorization systems.
- `isPullback_comap`, `isMSubmodule_comap`,
  `isStableUnderBaseChange_of_isMSubmodule_comap`,
  `isStableUnderBaseChange_iff_isMSubmodule_comap`,
  `isPushout_map`, `isEQuotient_map`,
  `isStableUnderCobaseChange_of_isEQuotient_map`,
  `isStableUnderCobaseChange_iff_isEQuotient_map`:
  property (e) on `ModuleCat` (stability under inverse image `Submodule.comap` and its converse
  when `𝕄 ≤ monomorphisms`, together with the dual pushout/`Submodule.map` stability for `𝔼`).
- `of_postcomp_right`, `of_precomp_left`,
  `mem_right_inclusion_of_isMSubmodule`,
  `mem_left_factor_of_isEQuotient`:
  cancellation property (f) for `𝕄` and dual cancellation for `𝔼`.
- `isMSubmodule_iInf`, `isMSubmodule_sInf`,
  `smallestMSubmodule`, `isMSubmodule_smallestMSubmodule`,
  `smallestMSubmodule_le`, `smallestMSubmodule_eq_range_of_mono`,
  `isEQuotient_iSup`, `isEQuotient_sSup`,
  `largestEQuotientKernel`, `isEQuotient_largestEQuotientKernel`,
  `le_largestEQuotientKernel`, `largestEQuotientKernel_eq_ker_of_epi`:
  property (g) on `ModuleCat` (arbitrary intersections of `𝕄`-submodules, smallest `𝕄`-submodule,
  and dual arbitrary suprema of `𝔼`-quotient kernels and largest `𝔼`-quotient kernel).
- `epiMonoOrthFactorization`,
  `smallestMSubmodule_monomorphisms`:
  canonical epimorphism–monomorphism orthogonal factorization system on `ModuleCat` and its
  trivial smallest `𝕄`-submodule witness.

## Source correspondence
All references are to `Idempotent_radicals3.tex`
(`arXiv:2610.34969`), Section 2 (Preliminaries), Item 3 ("Factorization systems",
lines 163–220):
- Lines 163–177 (definition of factorization system):
  `CategoryTheory.MorphismProperty.IsOrthogonalFactorization.of_respectsIso`,
  `isOrthogonalFactorization_iff_respectsIso`.
- Line 180 (`𝕄`-submodules): `IsMSubmodule`, `isMSubmodule_range_iff`,
  `isMSubmodule_top`.
- Lines 187–191 (property (a)):
  `factorizationUniqueIso`,
  `existsUnique_iso_of_mapFactorizationData`,
  `range_eq_of_mapFactorizationData`, `ker_eq_of_mapFactorizationData`.
- Lines 193–198 (properties (b)–(d)): `ullp_eq`, `urlp_eq`,
  `inf_eq_isomorphisms`, `isMultiplicative`.
- Lines 200–207 (property (e) and dual): `isPullback_comap`,
  `isMSubmodule_comap`, `isStableUnderBaseChange_of_isMSubmodule_comap`,
  `isPushout_map`, `isEQuotient_map`,
  `isStableUnderCobaseChange_of_isEQuotient_map`.
- Lines 209–210 (property (f) and dual): `of_postcomp_right`,
  `of_precomp_left`, `mem_right_inclusion_of_isMSubmodule`,
  `mem_left_factor_of_isEQuotient`.
- Lines 212–213 (property (g) and dual): `isMSubmodule_iInf`,
  `isMSubmodule_sInf`, `smallestMSubmodule`,
  `isMSubmodule_smallestMSubmodule`, `smallestMSubmodule_le`,
  `smallestMSubmodule_eq_range_of_mono`, `isEQuotient_iSup`,
  `isEQuotient_sSup`, `largestEQuotientKernel`,
  `isEQuotient_largestEQuotientKernel`, `le_largestEQuotientKernel`,
  `largestEQuotientKernel_eq_ker_of_epi`.
- Line 219 (partial order): `OrthFactorization`,
  `OrthFactorization.instPartialOrder`,
  `OrthFactorization.le_def`,
  `OrthFactorization.left_le_left_iff`.

## Formalization Notes
None.
-/

public section

universe v u

namespace Papers.arxiv_2610_34969

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

section RespectsIsoCharacterization

variable {C : Type u} [Category.{v} C]

/-- Constructs an `IsOrthogonalFactorization` from isomorphism invariance of `E` and `M`,
existence of `(E, M)`-factorizations, and unique diagonal lifting of `E` against `M`. -/
theorem IsOrthogonalFactorization.of_respectsIso (E M : MorphismProperty C)
    [E.RespectsIso] [M.RespectsIso] [HasFactorization E M]
    (h : ∀ {A B X Y : C} (e : A ⟶ B) (m : X ⟶ Y),
      E e → M m → HasUniqueLiftingProperty e m) :
    IsOrthogonalFactorization E M := by
  refine IsOrthogonalFactorization.mk_of_ullp_urlp E M ?_ ?_
  · apply le_antisymm
    · intro A B f hf
      let d := factorizationData E M f
      have hfp : HasUniqueLiftingProperty f d.p := hf d.p d.hp
      have hip : HasUniqueLiftingProperty d.i d.p := h d.i d.p d.hi d.hp
      have sq₁ : CommSq d.i f d.p (𝟙 B) := ⟨by rw [d.fac, Category.comp_id]⟩
      let δ : B ⟶ d.Z := sq₁.lift
      have hpδ : d.p ≫ δ = 𝟙 d.Z := by
        have sq₀ : CommSq d.i d.i d.p d.p := ⟨rfl⟩
        refine HasUniqueLiftingProperty.lift_eq_of_fac sq₀ (d.p ≫ δ) (𝟙 d.Z) ?_ ?_
          (Category.comp_id _) (Category.id_comp _)
        · rw [← Category.assoc, d.fac, sq₁.fac_left]
        · rw [Category.assoc, sq₁.fac_right, Category.comp_id]
      have hiso : IsIso d.p := ⟨δ, hpδ, sq₁.fac_right⟩
      exact d.fac ▸ RespectsIso.postcomp E d.p d.i d.hi
    · intro A B e he X Y m hm
      exact h e m he hm
  · apply le_antisymm
    · intro X Y f hf
      let d := factorizationData E M f
      have hif : HasUniqueLiftingProperty d.i f := hf d.i d.hi
      have hip : HasUniqueLiftingProperty d.i d.p := h d.i d.p d.hi d.hp
      have sq₂ : CommSq (𝟙 X) d.i f d.p := ⟨by rw [Category.id_comp, d.fac]⟩
      let δ : d.Z ⟶ X := sq₂.lift
      have hδi : δ ≫ d.i = 𝟙 d.Z := by
        have sq₀ : CommSq d.i d.i d.p d.p := ⟨rfl⟩
        refine HasUniqueLiftingProperty.lift_eq_of_fac sq₀ (δ ≫ d.i) (𝟙 d.Z) ?_ ?_
          (Category.comp_id _) (Category.id_comp _)
        · rw [← Category.assoc, sq₂.fac_left, Category.id_comp]
        · rw [Category.assoc, d.fac, sq₂.fac_right]
      have hiso : IsIso d.i := ⟨δ, sq₂.fac_left, hδi⟩
      exact d.fac ▸ RespectsIso.precomp M d.i d.p d.hp
    · intro X Y m hm A B e he
      exact h e m he hm

/-- Characterization of `IsOrthogonalFactorization E M` via isomorphism invariance of `E` and `M`,
factorization existence, and unique diagonal lifting of `E` against `M`. -/
theorem isOrthogonalFactorization_iff_respectsIso (E M : MorphismProperty C) :
    IsOrthogonalFactorization E M ↔
      E.RespectsIso ∧ M.RespectsIso ∧ HasFactorization E M ∧
        ∀ {A B X Y : C} (e : A ⟶ B) (m : X ⟶ Y),
          E e → M m → HasUniqueLiftingProperty e m :=
  ⟨fun h ↦
    ⟨@IsOrthogonalFactorization.respectsIso_left _ _ E M h,
     @IsOrthogonalFactorization.respectsIso_right _ _ E M h,
     h.toIsWeakFactorizationSystem.hasFactorization,
     fun e m he hm ↦ h.hasUniqueLiftingProperty e m he hm⟩,
   fun ⟨hE, hM, hfac, hlift⟩ ↦
    @IsOrthogonalFactorization.of_respectsIso _ _ E M hE hM hfac hlift⟩

/-- Any two `(W₁, W₂)`-factorizations of a morphism in an orthogonal factorization system admit a
unique commuting isomorphism between their intermediate objects. -/
theorem existsUnique_iso_of_mapFactorizationData {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂] {X Y : C} {f : X ⟶ Y}
    (d₁ d₂ : MapFactorizationData W₁ W₂ f) :
    ∃! δ : d₁.Z ≅ d₂.Z, d₁.i ≫ δ.hom = d₂.i ∧ δ.hom ≫ d₂.p = d₁.p :=
  ⟨factorizationUniqueIso d₁ d₂,
    ⟨comp_factorizationUniqueIso_hom d₁ d₂, factorizationUniqueIso_hom_comp d₁ d₂⟩,
    fun δ ⟨h₁, h₂⟩ ↦ Iso.ext (factorizationUniqueIso_hom_uniq d₁ d₂ δ.hom h₁ h₂)⟩

end RespectsIsoCharacterization

section OrthFactorizationType

/-- An orthogonal factorization system `(left, right)` on a category `C`. -/
@[ext]
structure OrthFactorization (C : Type u) [Category.{v} C] where
  /-- The left morphism class of the factorization system. -/
  left : MorphismProperty C
  /-- The right morphism class of the factorization system. -/
  right : MorphismProperty C
  /-- The orthogonal factorization system axiom for `(left, right)`. -/
  isOrthogonalFactorization : IsOrthogonalFactorization left right := by infer_instance

namespace OrthFactorization

variable {C : Type u} [Category.{v} C]

/-- Extracts the `IsOrthogonalFactorization` typeclass instance from a bundled
`OrthFactorization C`. -/
@[expose]
instance instIsOrthogonalFactorization (fs : OrthFactorization C) :
    IsOrthogonalFactorization fs.left fs.right :=
  fs.isOrthogonalFactorization

/-- Two orthogonal factorization systems on `C` are equal if their right classes coincide. -/
theorem ext_right {fs₁ fs₂ : OrthFactorization C} (h : fs₁.right = fs₂.right) : fs₁ = fs₂ :=
  OrthFactorization.ext ((IsOrthogonalFactorization.left_eq_iff_right_eq
    (W₁ := fs₁.left) (W₂ := fs₁.right) (W₁' := fs₂.left) (W₂' := fs₂.right)).mpr h) h

/-- Two orthogonal factorization systems on `C` are equal if their left classes coincide. -/
theorem ext_left {fs₁ fs₂ : OrthFactorization C} (h : fs₁.left = fs₂.left) : fs₁ = fs₂ :=
  OrthFactorization.ext h ((IsOrthogonalFactorization.left_eq_iff_right_eq
    (W₁ := fs₁.left) (W₂ := fs₁.right) (W₁' := fs₂.left) (W₂' := fs₂.right)).mp h)

/-- Partial order on orthogonal factorization systems given by inclusion of right classes:
`fs₁ ≤ fs₂` iff `fs₁.right ≤ fs₂.right`. -/
instance instPartialOrder : PartialOrder (OrthFactorization C) where
  le fs₁ fs₂ := fs₁.right ≤ fs₂.right
  le_refl _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ := h₁₂.trans h₂₃
  le_antisymm _ _ h₁₂ h₂₁ := ext_right (le_antisymm h₁₂ h₂₁)

/-- Definitional unfolding of the partial order on `OrthFactorization C`. -/
theorem le_def (fs₁ fs₂ : OrthFactorization C) : fs₁ ≤ fs₂ ↔ fs₁.right ≤ fs₂.right :=
  Iff.rfl

/-- Inclusion of left classes reverses the partial order on `OrthFactorization C`. -/
theorem left_le_left_iff (fs₁ fs₂ : OrthFactorization C) : fs₁.left ≤ fs₂.left ↔ fs₂ ≤ fs₁ :=
  IsOrthogonalFactorization.left_le_iff_right_le
    (W₁ := fs₁.left) (W₂ := fs₁.right) (W₁' := fs₂.left) (W₂' := fs₂.right)

/-- The bottom orthogonal factorization system `(⊤, isomorphisms C)` on `C`. -/
instance instBot : Bot (OrthFactorization C) where
  bot :=
    { left := ⊤
      right := isomorphisms C }

/-- The top orthogonal factorization system `(isomorphisms C, ⊤)` on `C`. -/
instance instTop : Top (OrthFactorization C) where
  top :=
    { left := isomorphisms C
      right := ⊤ }

/-- The left class of `⊥ : OrthFactorization C` is `⊤`. -/
@[simp]
theorem bot_left : (⊥ : OrthFactorization C).left = ⊤ := rfl

/-- The right class of `⊥ : OrthFactorization C` is `isomorphisms C`. -/
@[simp]
theorem bot_right : (⊥ : OrthFactorization C).right = isomorphisms C := rfl

/-- The left class of `⊤ : OrthFactorization C` is `isomorphisms C`. -/
@[simp]
theorem top_left : (⊤ : OrthFactorization C).left = isomorphisms C := rfl

/-- The right class of `⊤ : OrthFactorization C` is `⊤`. -/
@[simp]
theorem top_right : (⊤ : OrthFactorization C).right = ⊤ := rfl

/-- Bounded-order structure on `OrthFactorization C` with `⊥ = (⊤, isomorphisms C)` and
`⊤ = (isomorphisms C, ⊤)`. -/
instance instBoundedOrder : BoundedOrder (OrthFactorization C) where
  bot_le fs := IsOrthogonalFactorization.isomorphisms_le_right fs.left fs.right
  le_top fs := (le_top : fs.right ≤ ⊤)

end OrthFactorization

end OrthFactorizationType

section MSubmodules

variable {Λ : Type u} [Ring Λ]

/-- Given a morphism property `M_prop` on `ModuleCat Λ`, a submodule `N` of `X` is an
`M_prop`-submodule if its canonical inclusion `ModuleCat.ofHom N.subtype` belongs to `M_prop`. -/
@[expose]
def IsMSubmodule (M_prop : MorphismProperty (ModuleCat.{v} Λ)) (X : ModuleCat.{v} Λ)
    (N : Submodule Λ X) : Prop :=
  M_prop (ModuleCat.ofHom N.subtype)

/-- Definitional unfolding of `IsMSubmodule`. -/
lemma isMSubmodule_def (M_prop : MorphismProperty (ModuleCat.{v} Λ)) (X : ModuleCat.{v} Λ)
    (N : Submodule Λ X) :
    IsMSubmodule M_prop X N = M_prop (ModuleCat.ofHom N.subtype) := rfl

/-- Characterization of `IsMSubmodule`. -/
@[grind =]
theorem isMSubmodule_iff (M_prop : MorphismProperty (ModuleCat.{v} Λ)) (X : ModuleCat.{v} Λ)
    (N : Submodule Λ X) :
    IsMSubmodule M_prop X N ↔ M_prop (ModuleCat.ofHom N.subtype) := Iff.rfl

/-- Monotonicity of `IsMSubmodule` in the morphism property. -/
theorem IsMSubmodule.mono {M₁ M₂ : MorphismProperty (ModuleCat.{v} Λ)} (h : M₁ ≤ M₂)
    {X : ModuleCat.{v} Λ} {N : Submodule Λ X} (hN : IsMSubmodule M₁ X N) :
    IsMSubmodule M₂ X N :=
  h _ hN

/-- When `M_prop` respects isomorphisms, a monomorphism `m : Y ⟶ X` lies in `M_prop` if and only
if its range is an `M_prop`-submodule of `X`. -/
theorem isMSubmodule_range_iff {M_prop : MorphismProperty (ModuleCat.{v} Λ)} [M_prop.RespectsIso]
    {Y X : ModuleCat.{v} Λ} (m : Y ⟶ X) [Mono m] :
    M_prop m ↔ IsMSubmodule M_prop X (LinearMap.range m.hom) := by
  let e : Y ≅ ModuleCat.of Λ (LinearMap.range m.hom) :=
    (LinearEquiv.ofInjective m.hom ((ModuleCat.mono_iff_injective m).mp inferInstance)).toModuleIso
  have hfac : e.hom ≫ ModuleCat.ofHom (LinearMap.range m.hom).subtype = m := by
    ext y
    rfl
  nth_rw 1 [← hfac]
  rw [M_prop.cancel_left_of_respectsIso, isMSubmodule_iff]

/-- Compatibility of `IsMSubmodule` with Mathlib's `ModuleCat.subobjectModule` equivalence. -/
theorem isMSubmodule_iff_subobject {M_prop : MorphismProperty (ModuleCat.{v} Λ)}
    [M_prop.RespectsIso] (X : ModuleCat.{v} Λ) (N : Submodule Λ X) :
    IsMSubmodule M_prop X N ↔ M_prop ((ModuleCat.subobjectModule X).symm N).arrow := by
  have hmk : (ModuleCat.subobjectModule X).symm N = Subobject.mk (ModuleCat.ofHom N.subtype) := rfl
  rw [isMSubmodule_iff, hmk]
  nth_rw 1 [← Subobject.underlyingIso_arrow (ModuleCat.ofHom N.subtype)]
  exact M_prop.cancel_left_of_respectsIso _ _

/-- If `M_prop` contains all isomorphisms, then `⊤` is an `M_prop`-submodule of every module. -/
theorem isMSubmodule_top_of_isomorphisms_le {M_prop : MorphismProperty (ModuleCat.{v} Λ)}
    (hiso : isomorphisms (ModuleCat.{v} Λ) ≤ M_prop) (X : ModuleCat.{v} Λ) :
    IsMSubmodule M_prop X ⊤ := by
  let e : ModuleCat.of Λ (⊤ : Submodule Λ X) ≅ X :=
    (LinearEquiv.ofTop (⊤ : Submodule Λ X) rfl).toModuleIso
  have he : e.hom = ModuleCat.ofHom (⊤ : Submodule Λ X).subtype := by
    ext x
    rfl
  exact hiso _ (he ▸ inferInstanceAs (IsIso e.hom))

/-- The whole module `⊤` is an `M`-submodule in any orthogonal factorization system `(E, M)`. -/
theorem isMSubmodule_top (E M : MorphismProperty (ModuleCat.{v} Λ))
    [IsOrthogonalFactorization E M] (X : ModuleCat.{v} Λ) :
    IsMSubmodule M X ⊤ :=
  isMSubmodule_top_of_isomorphisms_le (IsOrthogonalFactorization.isomorphisms_le_right E M) X

end MSubmodules

section PropertiesAD

variable {Λ : Type u} [Ring Λ]

/-- Property (a) in `ModuleCat`: any two `(E, M)`-factorizations of the same morphism have
isomorphic intermediate objects and equal factor images in the codomain. -/
theorem range_eq_of_mapFactorizationData {E M : MorphismProperty (ModuleCat.{v} Λ)}
    [IsOrthogonalFactorization E M] {X Y : ModuleCat.{v} Λ} {f : X ⟶ Y}
    (d₁ d₂ : MapFactorizationData E M f) :
    LinearMap.range d₁.p.hom = LinearMap.range d₂.p.hom := by
  let δ := factorizationUniqueIso d₁ d₂
  apply le_antisymm
  · rw [← factorizationUniqueIso_hom_comp d₁ d₂, ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _
  · rw [← factorizationUniqueIso_inv_comp d₁ d₂, ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _

/-- Dual form of property (a) in `ModuleCat`: any two `(E, M)`-factorizations of the same
morphism have equal left-factor kernels in the domain. -/
theorem ker_eq_of_mapFactorizationData {E M : MorphismProperty (ModuleCat.{v} Λ)}
    [IsOrthogonalFactorization E M] {X Y : ModuleCat.{v} Λ} {f : X ⟶ Y}
    (d₁ d₂ : MapFactorizationData E M f) :
    LinearMap.ker d₁.i.hom = LinearMap.ker d₂.i.hom := by
  let δ := factorizationUniqueIso d₁ d₂
  apply le_antisymm
  · rw [← comp_factorizationUniqueIso_hom d₁ d₂, ModuleCat.hom_comp]
    exact LinearMap.ker_le_ker_comp _ _
  · rw [← comp_factorizationUniqueIso_inv d₁ d₂, ModuleCat.hom_comp]
    exact LinearMap.ker_le_ker_comp _ _

/-- Property (b), left class: `E` equals `M.ullp`. -/
theorem ullp_eq (E M : MorphismProperty (ModuleCat.{v} Λ)) [IsOrthogonalFactorization E M] :
    M.ullp = E :=
  ullp_eq_of_isOrthogonalFactorization E M

/-- Property (b), right class: `M` equals `E.urlp`. -/
theorem urlp_eq (E M : MorphismProperty (ModuleCat.{v} Λ)) [IsOrthogonalFactorization E M] :
    E.urlp = M :=
  urlp_eq_of_isOrthogonalFactorization E M

/-- Property (c): the intersection `E ⊓ M` equals `isomorphisms (ModuleCat.{v} Λ)`. -/
theorem inf_eq_isomorphisms (E M : MorphismProperty (ModuleCat.{v} Λ))
    [IsOrthogonalFactorization E M] :
    E ⊓ M = isomorphisms (ModuleCat.{v} Λ) :=
  inf_eq_isomorphisms_of_isOrthogonalFactorization E M

/-- Module-theoretic characterization of property (c): a homomorphism lies in both `E` and `M` if
and only if it is bijective. -/
theorem mem_left_and_right_iff_bijective {E M : MorphismProperty (ModuleCat.{v} Λ)}
    [IsOrthogonalFactorization E M] {X Y : ModuleCat.{v} Λ} (f : X ⟶ Y) :
    E f ∧ M f ↔ Function.Bijective f := by
  have hmem : E f ∧ M f ↔ (E ⊓ M) f := Iff.rfl
  rw [hmem, inf_eq_isomorphisms E M, isomorphisms.iff, ConcreteCategory.isIso_iff_bijective]

/-- Property (d): both classes `E` and `M` are multiplicative (contain identities and are closed
under composition). -/
theorem isMultiplicative (E M : MorphismProperty (ModuleCat.{v} Λ))
    [IsOrthogonalFactorization E M] :
    E.IsMultiplicative ∧ M.IsMultiplicative :=
  ⟨IsOrthogonalFactorization.isMultiplicative_left E M,
   IsOrthogonalFactorization.isMultiplicative_right E M⟩

/-- Module-theoretic consequence of property (d): if `N ≤ K ≤ X`, `K` is an `M`-submodule of `X`,
and the inclusion `N ↪ K` lies in `M`, then `N` is an `M`-submodule of `X`. -/
theorem isMSubmodule_of_le_of_mem_right (E : MorphismProperty (ModuleCat.{v} Λ))
    {M : MorphismProperty (ModuleCat.{v} Λ)} [IsOrthogonalFactorization E M]
    {X : ModuleCat.{v} Λ} {N K : Submodule Λ X} (hNK : N ≤ K)
    (hK : IsMSubmodule M X K) (hincl : M (ModuleCat.ofHom (Submodule.inclusion hNK))) :
    IsMSubmodule M X N := by
  have hmult := IsOrthogonalFactorization.isMultiplicative_right E M
  have hfac : ModuleCat.ofHom (Submodule.inclusion hNK) ≫ ModuleCat.ofHom K.subtype =
      ModuleCat.ofHom N.subtype := by
    ext x
    rfl
  rw [isMSubmodule_iff, ← hfac]
  exact M.comp_mem _ _ hincl hK

end PropertiesAD

section PropertyE

variable {Λ : Type u} [Ring Λ]

/-- Canonical pullback square in `ModuleCat Λ` for the inverse image `N.comap f.hom` of a
submodule `N ≤ X` along `f : L ⟶ X`. -/
theorem isPullback_comap {L X : ModuleCat.{v} Λ} (f : L ⟶ X) (N : Submodule Λ X) :
    IsPullback (ModuleCat.ofHom (N.comap f.hom).subtype)
      (ModuleCat.ofHom (f.hom.restrict (p := N.comap f.hom) (q := N) fun _ hx ↦ hx))
      f (ModuleCat.ofHom N.subtype) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · ext ⟨x, hx⟩
    rfl
  · intro T φ φ' h _
    exact (cancel_mono (ModuleCat.ofHom (N.comap f.hom).subtype)).mp h
  · intro T a b hab
    have hmem : ∀ t : T, f (a t) ∈ N := fun t ↦ by
      have ht : f (a t) = N.subtype (b t) := by
        simpa [CategoryTheory.comp_apply] using ConcreteCategory.congr_hom hab t
      rw [ht]
      exact (b t).2
    refine ⟨ModuleCat.ofHom (a.hom.codRestrict (N.comap f.hom) hmem), ?_, ?_⟩
    · ext t
      rfl
    · apply (cancel_mono (ModuleCat.ofHom N.subtype)).mp
      ext t
      simpa [CategoryTheory.comp_apply] using ConcreteCategory.congr_hom hab t

/-- If `M_prop` is stable under base change, then the inverse image `N.comap f.hom` of any
`M_prop`-submodule `N` under `f : L ⟶ X` is an `M_prop`-submodule of `L`. -/
theorem isMSubmodule_comap_of_isStableUnderBaseChange
    {M_prop : MorphismProperty (ModuleCat.{v} Λ)} [M_prop.IsStableUnderBaseChange]
    {L X : ModuleCat.{v} Λ} (f : L ⟶ X) {N : Submodule Λ X} (hN : IsMSubmodule M_prop X N) :
    IsMSubmodule M_prop L (N.comap f.hom) :=
  MorphismProperty.of_isPullback (isPullback_comap f N).flip hN

/-- Property (e) in `ModuleCat`: in any orthogonal factorization system `(E, M)`, the inverse
image `N.comap f.hom` of any `M`-submodule `N` under `f : L ⟶ X` is an `M`-submodule of `L`. -/
theorem isMSubmodule_comap (E : MorphismProperty (ModuleCat.{v} Λ))
    {M : MorphismProperty (ModuleCat.{v} Λ)} [IsOrthogonalFactorization E M]
    {L X : ModuleCat.{v} Λ} (f : L ⟶ X) {N : Submodule Λ X} (hN : IsMSubmodule M X N) :
    IsMSubmodule M L (N.comap f.hom) := by
  have := IsOrthogonalFactorization.isStableUnderBaseChange_right E M
  exact isMSubmodule_comap_of_isStableUnderBaseChange f hN

/-- Converse to inverse-image stability for property (e): if `M_prop ≤ monomorphisms`,
`M_prop.RespectsIso`, and `M_prop`-submodules are stable under `Submodule.comap`, then `M_prop` is
stable under base change. -/
theorem isStableUnderBaseChange_of_isMSubmodule_comap
    (M_prop : MorphismProperty (ModuleCat.{v} Λ)) [M_prop.RespectsIso]
    (hmono : M_prop ≤ monomorphisms (ModuleCat.{v} Λ))
    (hcomap : ∀ ⦃L X : ModuleCat.{v} Λ⦄ (f : L ⟶ X) (N : Submodule Λ X),
      IsMSubmodule M_prop X N → IsMSubmodule M_prop L (N.comap f.hom)) :
    M_prop.IsStableUnderBaseChange where
  of_isPullback {X Y Y' S f g f' g'} sq hg := by
    have hgm : Mono g := hmono g hg
    let N : Submodule Λ S := LinearMap.range g.hom
    let eY : Y ≅ ModuleCat.of Λ N :=
      (LinearEquiv.ofInjective g.hom ((ModuleCat.mono_iff_injective g).mp hgm)).toModuleIso
    have heY : eY.hom ≫ ModuleCat.ofHom N.subtype = g := by
      ext y
      rfl
    have hN : IsMSubmodule M_prop S N := by
      rw [isMSubmodule_iff, ← M_prop.cancel_left_of_respectsIso eY.hom, heY]
      exact hg
    have hN' : IsMSubmodule M_prop X (N.comap f.hom) := hcomap f N hN
    let f_res : ModuleCat.of Λ (N.comap f.hom) ⟶ ModuleCat.of Λ N :=
      ModuleCat.ofHom (f.hom.restrict (p := N.comap f.hom) (q := N) fun _ hx ↦ hx)
    have sq_comap : IsPullback f_res (ModuleCat.ofHom (N.comap f.hom).subtype)
        (ModuleCat.ofHom N.subtype) f := (isPullback_comap f N).flip
    have sq' : IsPullback (f' ≫ eY.hom) g' (ModuleCat.ofHom N.subtype) f :=
      sq.of_iso (Iso.refl Y') eY (Iso.refl X) (Iso.refl S)
        (by simp) (by simp) (by simpa using heY.symm) (by simp)
    let eY' : Y' ≅ ModuleCat.of Λ (N.comap f.hom) := sq'.isoIsPullback _ _ sq_comap
    have heY' : eY'.hom ≫ ModuleCat.ofHom (N.comap f.hom).subtype = g' :=
      sq'.isoIsPullback_hom_snd _ _ sq_comap
    rw [← heY', M_prop.cancel_left_of_respectsIso]
    exact hN'

/-- When `M_prop ≤ monomorphisms` and `M_prop.RespectsIso`, base-change stability is equivalent
to stability of `M_prop`-submodules under inverse images. -/
theorem isStableUnderBaseChange_iff_isMSubmodule_comap
    (M_prop : MorphismProperty (ModuleCat.{v} Λ)) [M_prop.RespectsIso]
    (hmono : M_prop ≤ monomorphisms (ModuleCat.{v} Λ)) :
    M_prop.IsStableUnderBaseChange ↔
      ∀ ⦃L X : ModuleCat.{v} Λ⦄ (f : L ⟶ X) (N : Submodule Λ X),
        IsMSubmodule M_prop X N → IsMSubmodule M_prop L (N.comap f.hom) :=
  ⟨fun _ _ _ f _ hN ↦ isMSubmodule_comap_of_isStableUnderBaseChange f hN,
   fun h ↦ isStableUnderBaseChange_of_isMSubmodule_comap M_prop hmono h⟩

/-- Canonical pushout square in `ModuleCat Λ` for the direct image `K.map f.hom` of a submodule
`K ≤ X` along `f : X ⟶ Y`. -/
theorem isPushout_map {X Y : ModuleCat.{v} Λ} (f : X ⟶ Y) (K : Submodule Λ X) :
    IsPushout f (ModuleCat.ofHom K.mkQ) (ModuleCat.ofHom (K.map f.hom).mkQ)
      (ModuleCat.ofHom (K.mapQ (K.map f.hom) f.hom (Submodule.le_comap_map f.hom K))) := by
  refine IsPushout.mk' ?_ ?_ ?_
  · exact (ModuleCat.comp_conj_mapQ (𝟙 (ModuleCat.of Λ (X ⧸ K))) (Iso.refl _) (by simp) (by simp)
      f.hom (Submodule.le_comap_map f.hom K)).symm
  · intro T φ φ' h _
    exact (cancel_epi (ModuleCat.ofHom (K.map f.hom).mkQ)).mp h
  · intro T a b hab
    have hker : K.map f.hom ≤ LinearMap.ker a.hom := by
      rintro y ⟨x, hx, rfl⟩
      rw [LinearMap.mem_ker]
      have hcomp := ConcreteCategory.congr_hom hab x
      have hx0 : (Submodule.Quotient.mk x : X ⧸ K) = 0 :=
        (Submodule.Quotient.mk_eq_zero K).mpr hx
      simpa [CategoryTheory.comp_apply, hx0] using hcomp
    refine ⟨ModuleCat.ofHom ((K.map f.hom).liftQ a.hom hker), ?_, ?_⟩
    · ext x
      rfl
    · apply (cancel_epi (ModuleCat.ofHom K.mkQ)).mp
      ext x
      simpa [CategoryTheory.comp_apply] using ConcreteCategory.congr_hom hab x

private lemma isEQuotient_map_of_isStableUnderCobaseChange
    {E_prop : MorphismProperty (ModuleCat.{v} Λ)} [E_prop.IsStableUnderCobaseChange]
    {X Y : ModuleCat.{v} Λ} (f : X ⟶ Y) {K : Submodule Λ X} (hK : E_prop (ModuleCat.ofHom K.mkQ)) :
    E_prop (ModuleCat.ofHom (K.map f.hom).mkQ) :=
  MorphismProperty.of_isPushout (isPushout_map f K) hK

/-- Dual of property (e) in `ModuleCat`: in any orthogonal factorization system `(E, M)`, if
`ModuleCat.ofHom K.mkQ` lies in `E`, then `ModuleCat.ofHom (K.map f.hom).mkQ` lies in `E` for
every homomorphism `f : X ⟶ Y`. -/
theorem isEQuotient_map (M : MorphismProperty (ModuleCat.{v} Λ))
    {E : MorphismProperty (ModuleCat.{v} Λ)} [IsOrthogonalFactorization E M]
    {X Y : ModuleCat.{v} Λ} (f : X ⟶ Y) {K : Submodule Λ X} (hK : E (ModuleCat.ofHom K.mkQ)) :
    E (ModuleCat.ofHom (K.map f.hom).mkQ) := by
  have := IsOrthogonalFactorization.isStableUnderCobaseChange_left E M
  exact isEQuotient_map_of_isStableUnderCobaseChange f hK

/-- Converse to quotient pushforward stability for the dual of property (e): if
`E_prop ≤ epimorphisms`, `E_prop.RespectsIso`, and `E_prop`-quotients are stable under
`Submodule.map`, then `E_prop` is stable under cobase change. -/
theorem isStableUnderCobaseChange_of_isEQuotient_map
    (E_prop : MorphismProperty (ModuleCat.{v} Λ)) [E_prop.RespectsIso]
    (hepi : E_prop ≤ epimorphisms (ModuleCat.{v} Λ))
    (hmap : ∀ ⦃X Y : ModuleCat.{v} Λ⦄ (f : X ⟶ Y) (K : Submodule Λ X),
      E_prop (ModuleCat.ofHom K.mkQ) → E_prop (ModuleCat.ofHom (K.map f.hom).mkQ)) :
    E_prop.IsStableUnderCobaseChange where
  of_isPushout {A A' B B' f g f' g'} sq hf := by
    have hfe : Epi f := hepi f hf
    have hsurj : Function.Surjective f.hom := (ModuleCat.epi_iff_surjective f).mp hfe
    let K : Submodule Λ A := LinearMap.ker f.hom
    let eA' : ModuleCat.of Λ (A ⧸ K) ≅ A' := (f.hom.quotKerEquivOfSurjective hsurj).toModuleIso
    have heA' : ModuleCat.ofHom K.mkQ ≫ eA'.hom = f := by
      ext x
      rfl
    have hK : E_prop (ModuleCat.ofHom K.mkQ) := by
      rw [← E_prop.cancel_right_of_respectsIso _ eA'.hom, heA']
      exact hf
    have hK' : E_prop (ModuleCat.ofHom (K.map g.hom).mkQ) := hmap g K hK
    let q : ModuleCat.of Λ (A ⧸ K) ⟶ ModuleCat.of Λ (B ⧸ K.map g.hom) :=
      ModuleCat.ofHom (K.mapQ (K.map g.hom) g.hom (Submodule.le_comap_map g.hom K))
    have sq_map : IsPushout g (ModuleCat.ofHom K.mkQ)
        (ModuleCat.ofHom (K.map g.hom).mkQ) q := isPushout_map g K
    have sq' : IsPushout g (ModuleCat.ofHom K.mkQ) f' (eA'.hom ≫ g') :=
      sq.of_iso (Iso.refl A) (Iso.refl B) eA'.symm (Iso.refl B')
        (by simp) (by simp [← heA']) (by simp) (by simp)
    let eB' : ModuleCat.of Λ (B ⧸ K.map g.hom) ≅ B' := sq_map.isoIsPushout _ _ sq'
    have heB' : ModuleCat.ofHom (K.map g.hom).mkQ ≫ eB'.hom = f' :=
      sq_map.inl_isoIsPushout_hom _ _ sq'
    rw [← heB', E_prop.cancel_right_of_respectsIso]
    exact hK'

/-- When `E_prop ≤ epimorphisms` and `E_prop.RespectsIso`, cobase-change stability is equivalent
to stability of `E_prop`-quotient kernels under direct images. -/
theorem isStableUnderCobaseChange_iff_isEQuotient_map
    (E_prop : MorphismProperty (ModuleCat.{v} Λ)) [E_prop.RespectsIso]
    (hepi : E_prop ≤ epimorphisms (ModuleCat.{v} Λ)) :
    E_prop.IsStableUnderCobaseChange ↔
      ∀ ⦃X Y : ModuleCat.{v} Λ⦄ (f : X ⟶ Y) (K : Submodule Λ X),
        E_prop (ModuleCat.ofHom K.mkQ) → E_prop (ModuleCat.ofHom (K.map f.hom).mkQ) :=
  ⟨fun _ _ _ f _ hK ↦ isEQuotient_map_of_isStableUnderCobaseChange f hK,
   fun h ↦ isStableUnderCobaseChange_of_isEQuotient_map E_prop hepi h⟩

end PropertyE

section PropertyF

variable {Λ : Type u} [Ring Λ]

/-- Property (f) in `ModuleCat`: left cancellation for `M` (`M g → M (f ≫ g) → M f`). -/
theorem of_postcomp_right (E : MorphismProperty (ModuleCat.{v} Λ))
    {M : MorphismProperty (ModuleCat.{v} Λ)} [IsOrthogonalFactorization E M]
    {X Y Z : ModuleCat.{v} Λ} {f : X ⟶ Y} {g : Y ⟶ Z} (hg : M g) (hfg : M (f ≫ g)) : M f :=
  IsOrthogonalFactorization.of_postcomp_right (W₁ := E) hg hfg

/-- Dual of property (f) in `ModuleCat`: right cancellation for `E` (`E f → E (f ≫ g) → E g`). -/
theorem of_precomp_left (M : MorphismProperty (ModuleCat.{v} Λ))
    {E : MorphismProperty (ModuleCat.{v} Λ)} [IsOrthogonalFactorization E M]
    {X Y Z : ModuleCat.{v} Λ} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : E f) (hfg : E (f ≫ g)) : E g :=
  IsOrthogonalFactorization.of_precomp_left (W₂ := M) hf hfg

/-- Module-theoretic consequence of property (f): if `N ≤ K` are both `M`-submodules of `X`, then
the inclusion `N ↪ K` belongs to `M`. -/
theorem mem_right_inclusion_of_isMSubmodule (E : MorphismProperty (ModuleCat.{v} Λ))
    {M : MorphismProperty (ModuleCat.{v} Λ)} [IsOrthogonalFactorization E M]
    {X : ModuleCat.{v} Λ} {N K : Submodule Λ X} (hNK : N ≤ K)
    (hN : IsMSubmodule M X N) (hK : IsMSubmodule M X K) :
    M (ModuleCat.ofHom (Submodule.inclusion hNK)) := by
  have hfac : ModuleCat.ofHom (Submodule.inclusion hNK) ≫ ModuleCat.ofHom K.subtype =
      ModuleCat.ofHom N.subtype := by
    ext x
    rfl
  exact of_postcomp_right E hK (hfac.symm ▸ hN)

/-- Dual module-theoretic consequence of property (f): if `K₁ ≤ K₂` are quotient kernels whose
canonical projections lie in `E`, then the induced quotient transition map `X ⧸ K₁ ⟶ X ⧸ K₂` lies
in `E`. -/
theorem mem_left_factor_of_isEQuotient (M : MorphismProperty (ModuleCat.{v} Λ))
    {E : MorphismProperty (ModuleCat.{v} Λ)} [IsOrthogonalFactorization E M]
    {X : ModuleCat.{v} Λ} {K₁ K₂ : Submodule Λ X} (hK : K₁ ≤ K₂)
    (h₁ : E (ModuleCat.ofHom K₁.mkQ)) (h₂ : E (ModuleCat.ofHom K₂.mkQ)) :
    E (ModuleCat.ofHom (Submodule.factor hK)) := by
  have hfac : ModuleCat.ofHom K₁.mkQ ≫ ModuleCat.ofHom (Submodule.factor hK) =
      ModuleCat.ofHom K₂.mkQ := by
    ext x
    rfl
  exact of_precomp_left M h₁ (hfac.symm ▸ h₂)

end PropertyF

section PropertyG

variable {Λ : Type u} [Ring Λ]

/-- Property (g) in `ModuleCat`: the intersection `⨅ i, N i` of any family of `M`-submodules of
`X` is an `M`-submodule of `X` (valid unconditionally, without assuming `M ≤ monomorphisms`). -/
theorem isMSubmodule_iInf (E : MorphismProperty (ModuleCat.{v} Λ))
    {M : MorphismProperty (ModuleCat.{v} Λ)} [IsOrthogonalFactorization E M]
    {X : ModuleCat.{v} Λ} {ι : Sort*} {N : ι → Submodule Λ X}
    (hN : ∀ i, IsMSubmodule M X (N i)) :
    IsMSubmodule M X (⨅ i, N i) := by
  rw [isMSubmodule_iff, IsOrthogonalFactorization.mem_right_iff_forall (W₁ := E) (W₂ := M)]
  intro A B e he
  rw [hasUniqueLiftingProperty_iff]
  intro u v huv
  let I : Submodule Λ X := ⨅ i, N i
  let m : ModuleCat.of Λ I ⟶ X := ModuleCat.ofHom I.subtype
  have hv_mem : ∀ b : B, v b ∈ I := fun b ↦ by
    rw [Submodule.mem_iInf]
    intro i
    let incl : ModuleCat.of Λ I ⟶ ModuleCat.of Λ (N i) :=
      ModuleCat.ofHom (Submodule.inclusion (iInf_le N i))
    have sq_i : CommSq (u ≫ incl) e (ModuleCat.ofHom (N i).subtype) v :=
      ⟨by
        rw [Category.assoc]
        have hcomp : incl ≫ ModuleCat.ofHom (N i).subtype = m := by
          ext x
          rfl
        rw [hcomp]
        exact huv⟩
    have hlift : HasLiftingProperty e (ModuleCat.ofHom (N i).subtype) :=
      (IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem
        e (ModuleCat.ofHom (N i).subtype) he (hN i)).toHasLiftingProperty
    have hvb : (sq_i.lift ≫ ModuleCat.ofHom (N i).subtype) b = v b :=
      congrArg (fun φ : B ⟶ X ↦ φ b) sq_i.fac_right
    rw [comp_apply] at hvb
    rw [← hvb]
    exact (sq_i.lift b).2
  let δ : B ⟶ ModuleCat.of Λ I := ModuleCat.ofHom (v.hom.codRestrict I hv_mem)
  have hδ_right : δ ≫ m = v := by
    ext b
    rfl
  have hδ_left : e ≫ δ = u := by
    apply (cancel_mono m).mp
    rw [Category.assoc, hδ_right, huv]
  refine ⟨δ, ⟨hδ_left, hδ_right⟩, fun δ' ⟨_, hδ'_right⟩ ↦ ?_⟩
  exact (cancel_mono m).mp (hδ'_right.trans hδ_right.symm)

/-- Property (g) in `ModuleCat` for sets: the intersection `sInf S` of any set of `M`-submodules
of `X` is an `M`-submodule of `X`. -/
theorem isMSubmodule_sInf (E : MorphismProperty (ModuleCat.{v} Λ))
    {M : MorphismProperty (ModuleCat.{v} Λ)} [IsOrthogonalFactorization E M]
    {X : ModuleCat.{v} Λ} {S : Set (Submodule Λ X)}
    (hS : ∀ N ∈ S, IsMSubmodule M X N) :
    IsMSubmodule M X (sInf S) := by
  rw [sInf_eq_iInf]
  exact isMSubmodule_iInf E fun N ↦ isMSubmodule_iInf E fun hN ↦ hS N hN

/-- The smallest `M_prop`-submodule of a module `X`, defined as the intersection of all
`M_prop`-submodules of `X`. -/
@[expose]
def smallestMSubmodule (M_prop : MorphismProperty (ModuleCat.{v} Λ)) (X : ModuleCat.{v} Λ) :
    Submodule Λ X :=
  sInf { N : Submodule Λ X | IsMSubmodule M_prop X N }

/-- Definitional unfolding of `smallestMSubmodule`. -/
lemma smallestMSubmodule_def (M_prop : MorphismProperty (ModuleCat.{v} Λ)) (X : ModuleCat.{v} Λ) :
    smallestMSubmodule M_prop X = sInf { N : Submodule Λ X | IsMSubmodule M_prop X N } := rfl

/-- In an orthogonal factorization system `(E, M)`, `smallestMSubmodule M X` is an
`M`-submodule of `X`. -/
theorem isMSubmodule_smallestMSubmodule (E M : MorphismProperty (ModuleCat.{v} Λ))
    [IsOrthogonalFactorization E M] (X : ModuleCat.{v} Λ) :
    IsMSubmodule M X (smallestMSubmodule M X) :=
  isMSubmodule_sInf E fun _ hN ↦ hN

/-- Every `M_prop`-submodule of `X` contains `smallestMSubmodule M_prop X`. -/
theorem smallestMSubmodule_le {M_prop : MorphismProperty (ModuleCat.{v} Λ)}
    {X : ModuleCat.{v} Λ} {N : Submodule Λ X} (hN : IsMSubmodule M_prop X N) :
    smallestMSubmodule M_prop X ≤ N :=
  sInf_le hN

/-- Universal property of `smallestMSubmodule M_prop X`: `K ≤ smallestMSubmodule M_prop X` if and
only if `K` is contained in every `M_prop`-submodule of `X`. -/
theorem le_smallestMSubmodule_iff {M_prop : MorphismProperty (ModuleCat.{v} Λ)}
    {X : ModuleCat.{v} Λ} {K : Submodule Λ X} :
    K ≤ smallestMSubmodule M_prop X ↔ ∀ N : Submodule Λ X, IsMSubmodule M_prop X N → K ≤ N :=
  le_sInf_iff

/-- When `M ≤ monomorphisms`, the smallest `M`-submodule of `X` equals `LinearMap.range d.p.hom`
for any `(E, M)`-factorization `d` of a morphism `f : Z₀ ⟶ X` out of a zero module `Z₀` (such as
`(⊥ : Submodule Λ X).subtype` or `0 : ModuleCat.of Λ PUnit ⟶ X`). -/
theorem smallestMSubmodule_eq_range_of_mono {E M : MorphismProperty (ModuleCat.{v} Λ)}
    [IsOrthogonalFactorization E M] (hM : M ≤ monomorphisms (ModuleCat.{v} Λ))
    {Z₀ X : ModuleCat.{v} Λ} (hZ₀ : IsZero Z₀) {f : Z₀ ⟶ X} (d : MapFactorizationData E M f) :
    smallestMSubmodule M X = LinearMap.range d.p.hom := by
  have := IsOrthogonalFactorization.respectsIso_right E M
  have hmono : Mono d.p := hM d.p d.hp
  have hrange : IsMSubmodule M X (LinearMap.range d.p.hom) :=
    (isMSubmodule_range_iff d.p).mp d.hp
  apply le_antisymm (smallestMSubmodule_le hrange)
  let S := smallestMSubmodule M X
  have hS : IsMSubmodule M X S := isMSubmodule_smallestMSubmodule E M X
  have hlift : HasLiftingProperty d.i (ModuleCat.ofHom S.subtype) :=
    (IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem
      d.i (ModuleCat.ofHom S.subtype) d.hi hS).toHasLiftingProperty
  have hf0 : f = 0 := hZ₀.eq_of_src f 0
  have sq : CommSq (0 : Z₀ ⟶ ModuleCat.of Λ S) d.i (ModuleCat.ofHom S.subtype) d.p :=
    ⟨by rw [zero_comp, d.fac, hf0]⟩
  have hfac : sq.lift ≫ ModuleCat.ofHom S.subtype = d.p := sq.fac_right
  rw [← hfac, ModuleCat.hom_comp]
  exact (LinearMap.range_comp_le_range _ _).trans (Submodule.range_subtype S).le

/-- Dual of property (g) in `ModuleCat`: the supremum `⨆ i, K i` of any family of `E`-quotient
kernels is an `E`-quotient kernel (valid unconditionally, without assuming `E ≤ epimorphisms`). -/
theorem isEQuotient_iSup (M : MorphismProperty (ModuleCat.{v} Λ))
    {E : MorphismProperty (ModuleCat.{v} Λ)} [IsOrthogonalFactorization E M]
    {X : ModuleCat.{v} Λ} {ι : Sort*} {K : ι → Submodule Λ X}
    (hK : ∀ i, E (ModuleCat.ofHom (K i).mkQ)) :
    E (ModuleCat.ofHom (⨆ i, K i).mkQ) := by
  rw [IsOrthogonalFactorization.mem_left_iff_forall (W₁ := E) (W₂ := M)]
  intro Y Z m hm
  rw [hasUniqueLiftingProperty_iff]
  intro u v huv
  let Ksup : Submodule Λ X := ⨆ i, K i
  let e : X ⟶ ModuleCat.of Λ (X ⧸ Ksup) := ModuleCat.ofHom Ksup.mkQ
  have hker : Ksup ≤ LinearMap.ker u.hom := by
    rw [iSup_le_iff]
    intro i x hx
    rw [LinearMap.mem_ker]
    let qi : ModuleCat.of Λ (X ⧸ K i) ⟶ ModuleCat.of Λ (X ⧸ Ksup) :=
      ModuleCat.ofHom (Submodule.factor (le_iSup K i))
    have sq_i : CommSq u (ModuleCat.ofHom (K i).mkQ) m (qi ≫ v) :=
      ⟨by
        have hcomp : ModuleCat.ofHom (K i).mkQ ≫ qi = e := by
          ext y
          rfl
        rw [← Category.assoc, hcomp]
        exact huv⟩
    have hlift : HasLiftingProperty (ModuleCat.ofHom (K i).mkQ) m :=
      (IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem
        (ModuleCat.ofHom (K i).mkQ) m (hK i) hm).toHasLiftingProperty
    have hux : (ModuleCat.ofHom (K i).mkQ ≫ sq_i.lift) x = u x :=
      congrArg (fun φ : X ⟶ Y ↦ φ x) sq_i.fac_left
    rw [comp_apply] at hux
    have hx0 : (K i).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero (K i)).mpr hx
    rw [← hux]
    change sq_i.lift ((K i).mkQ x) = 0
    rw [hx0, map_zero]
  let δ : ModuleCat.of Λ (X ⧸ Ksup) ⟶ Y := ModuleCat.ofHom (Ksup.liftQ u.hom hker)
  have hδ_left : e ≫ δ = u := by
    ext x
    rfl
  have hδ_right : δ ≫ m = v := by
    apply (cancel_epi e).mp
    rw [← Category.assoc, hδ_left, huv]
  refine ⟨δ, ⟨hδ_left, hδ_right⟩, fun δ' ⟨hδ'_left, _⟩ ↦ ?_⟩
  exact (cancel_epi e).mp (hδ'_left.trans hδ_left.symm)

/-- Dual of property (g) in `ModuleCat` for sets: `sSup S` is an `E`-quotient kernel whenever
every `K ∈ S` is an `E`-quotient kernel. -/
theorem isEQuotient_sSup (M : MorphismProperty (ModuleCat.{v} Λ))
    {E : MorphismProperty (ModuleCat.{v} Λ)} [IsOrthogonalFactorization E M]
    {X : ModuleCat.{v} Λ} {S : Set (Submodule Λ X)}
    (hS : ∀ K ∈ S, E (ModuleCat.ofHom K.mkQ)) :
    E (ModuleCat.ofHom (sSup S).mkQ) := by
  rw [sSup_eq_iSup]
  exact isEQuotient_iSup M fun K ↦ isEQuotient_iSup M fun hK ↦ hS K hK

/-- The largest `E_prop`-quotient kernel of a module `X`, defined as the supremum of all
submodules `K ≤ X` whose canonical projection `ModuleCat.ofHom K.mkQ` lies in `E_prop`. -/
@[expose]
def largestEQuotientKernel (E_prop : MorphismProperty (ModuleCat.{v} Λ))
    (X : ModuleCat.{v} Λ) : Submodule Λ X :=
  sSup { K : Submodule Λ X | E_prop (ModuleCat.ofHom K.mkQ) }

/-- Definitional unfolding of `largestEQuotientKernel`. -/
lemma largestEQuotientKernel_def (E_prop : MorphismProperty (ModuleCat.{v} Λ))
    (X : ModuleCat.{v} Λ) :
    largestEQuotientKernel E_prop X = sSup { K : Submodule Λ X | E_prop (ModuleCat.ofHom K.mkQ) } :=
  rfl

/-- In an orthogonal factorization system `(E, M)`, the canonical projection onto
`X ⧸ largestEQuotientKernel E X` lies in `E`. -/
theorem isEQuotient_largestEQuotientKernel (E M : MorphismProperty (ModuleCat.{v} Λ))
    [IsOrthogonalFactorization E M] (X : ModuleCat.{v} Λ) :
    E (ModuleCat.ofHom (largestEQuotientKernel E X).mkQ) :=
  isEQuotient_sSup M fun _ hK ↦ hK

/-- Every `E_prop`-quotient kernel of `X` is contained in `largestEQuotientKernel E_prop X`. -/
theorem le_largestEQuotientKernel {E_prop : MorphismProperty (ModuleCat.{v} Λ)}
    {X : ModuleCat.{v} Λ} {K : Submodule Λ X} (hK : E_prop (ModuleCat.ofHom K.mkQ)) :
    K ≤ largestEQuotientKernel E_prop X :=
  le_sSup hK

/-- When `E ≤ epimorphisms`, the largest `E`-quotient kernel of `X` equals `LinearMap.ker d.i.hom`
for any `(E, M)`-factorization `d` of a morphism `g : X ⟶ Z₀` into a zero module `Z₀` (such as
`ModuleCat.ofHom (⊤ : Submodule Λ X).mkQ` or `0 : X ⟶ ModuleCat.of Λ PUnit`). -/
theorem largestEQuotientKernel_eq_ker_of_epi {E M : MorphismProperty (ModuleCat.{v} Λ)}
    [IsOrthogonalFactorization E M] (hE : E ≤ epimorphisms (ModuleCat.{v} Λ))
    {X Z₀ : ModuleCat.{v} Λ} (hZ₀ : IsZero Z₀) {g : X ⟶ Z₀} (d : MapFactorizationData E M g) :
    largestEQuotientKernel E X = LinearMap.ker d.i.hom := by
  have := IsOrthogonalFactorization.respectsIso_left E M
  have hepi : Epi d.i := hE d.i d.hi
  have hsurj : Function.Surjective d.i.hom := (ModuleCat.epi_iff_surjective d.i).mp hepi
  let e : ModuleCat.of Λ (X ⧸ LinearMap.ker d.i.hom) ≅ d.Z :=
    (d.i.hom.quotKerEquivOfSurjective hsurj).toModuleIso
  have he : ModuleCat.ofHom (LinearMap.ker d.i.hom).mkQ ≫ e.hom = d.i := by
    ext x
    rfl
  have hker : E (ModuleCat.ofHom (LinearMap.ker d.i.hom).mkQ) := by
    rw [← E.cancel_right_of_respectsIso _ e.hom, he]
    exact d.hi
  apply le_antisymm _ (le_largestEQuotientKernel hker)
  let L := largestEQuotientKernel E X
  have hL : E (ModuleCat.ofHom L.mkQ) := isEQuotient_largestEQuotientKernel E M X
  have hlift : HasLiftingProperty (ModuleCat.ofHom L.mkQ) d.p :=
    (IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem
      (ModuleCat.ofHom L.mkQ) d.p hL d.hp).toHasLiftingProperty
  have hg0 : g = 0 := hZ₀.eq_of_tgt g 0
  have sq : CommSq d.i (ModuleCat.ofHom L.mkQ) d.p (0 : ModuleCat.of Λ (X ⧸ L) ⟶ Z₀) :=
    ⟨by rw [comp_zero, d.fac, hg0]⟩
  have hfac : ModuleCat.ofHom L.mkQ ≫ sq.lift = d.i := sq.fac_left
  intro x hx
  rw [LinearMap.mem_ker]
  have hdx : sq.lift (L.mkQ x) = d.i x :=
    (comp_apply (ModuleCat.ofHom L.mkQ) sq.lift x).symm.trans
      (congrArg (fun φ : X ⟶ d.Z ↦ φ x) hfac)
  have hx0 : L.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hx
  change d.i x = 0
  rw [← hdx, hx0, map_zero]

end PropertyG

section NonVacuity

variable {Λ : Type u} [Ring Λ]

/-- The canonical `(epimorphisms, monomorphisms)` orthogonal factorization system on
`ModuleCat.{v} Λ`. -/
@[expose]
def epiMonoOrthFactorization : OrthFactorization (ModuleCat.{v} Λ) where
  left := epimorphisms (ModuleCat.{v} Λ)
  right := monomorphisms (ModuleCat.{v} Λ)
  isOrthogonalFactorization :=
    isOrthogonalFactorization_epimorphisms_monomorphisms_of_abelian (ModuleCat.{v} Λ)

/-- The left class of `epiMonoOrthFactorization` is `epimorphisms (ModuleCat.{v} Λ)`. -/
@[simp]
theorem epiMonoOrthFactorization_left :
    (epiMonoOrthFactorization (Λ := Λ)).left = epimorphisms (ModuleCat.{v} Λ) := rfl

/-- The right class of `epiMonoOrthFactorization` is `monomorphisms (ModuleCat.{v} Λ)`. -/
@[simp]
theorem epiMonoOrthFactorization_right :
    (epiMonoOrthFactorization (Λ := Λ)).right = monomorphisms (ModuleCat.{v} Λ) := rfl

/-- For the epimorphism–monomorphism factorization system on `ModuleCat Λ`, every submodule is an
`M`-submodule, so the smallest `M`-submodule of any module is `⊥`. -/
@[simp]
theorem smallestMSubmodule_monomorphisms (X : ModuleCat.{v} Λ) :
    smallestMSubmodule (monomorphisms (ModuleCat.{v} Λ)) X = ⊥ :=
  le_bot_iff.mp (smallestMSubmodule_le (ModuleCat.mono_as_hom'_subtype ⊥))

/-- For the epimorphism–monomorphism factorization system on `ModuleCat Λ`, every quotient
projection is an `E`-quotient, so the largest `E`-quotient kernel of any module is `⊤`. -/
@[simp]
theorem largestEQuotientKernel_epimorphisms (X : ModuleCat.{v} Λ) :
    largestEQuotientKernel (epimorphisms (ModuleCat.{v} Λ)) X = ⊤ :=
  top_le_iff.mp (le_largestEQuotientKernel (ModuleCat.epi_as_hom''_mkQ ⊤))

/-- For the trivial `(⊤, isomorphisms)` factorization system on `ModuleCat Λ`, the only
`M`-submodule of `X` is `⊤`. -/
@[simp]
theorem smallestMSubmodule_isomorphisms (X : ModuleCat.{v} Λ) :
    smallestMSubmodule (isomorphisms (ModuleCat.{v} Λ)) X = ⊤ := by
  apply top_le_iff.mp
  apply le_sInf
  intro N hN
  have hiso : IsIso (ModuleCat.ofHom N.subtype) := hN
  rw [ConcreteCategory.isIso_iff_bijective] at hiso
  intro x _
  obtain ⟨⟨y, hy⟩, hyx⟩ := hiso.2 x
  exact hyx ▸ hy

/-- For the trivial `(isomorphisms, ⊤)` factorization system on `ModuleCat Λ`, the largest
`E`-quotient kernel of `X` is `⊥`. -/
@[simp]
theorem largestEQuotientKernel_isomorphisms (X : ModuleCat.{v} Λ) :
    largestEQuotientKernel (isomorphisms (ModuleCat.{v} Λ)) X = ⊥ := by
  apply le_bot_iff.mp
  apply sSup_le
  intro K hK
  have hiso : IsIso (ModuleCat.ofHom K.mkQ) := hK
  rw [ConcreteCategory.isIso_iff_bijective] at hiso
  intro x hx
  rw [Submodule.mem_bot]
  apply hiso.1
  change K.mkQ x = K.mkQ 0
  rw [map_zero, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hx]

/-- Over any nontrivial ring `Λ`, the canonical epimorphism–monomorphism factorization system on
`ModuleCat.{u} Λ` sits strictly between `⊥` and `⊤`, and separates `smallestMSubmodule` from
`isomorphisms`. -/
theorem epiMonoOrthFactorization_nontrivial [Nontrivial Λ] :
    (⊥ : OrthFactorization (ModuleCat.{u} Λ)) < epiMonoOrthFactorization ∧
      epiMonoOrthFactorization < (⊤ : OrthFactorization (ModuleCat.{u} Λ)) ∧
        smallestMSubmodule (monomorphisms (ModuleCat.{u} Λ)) (ModuleCat.of Λ Λ) ≠
          smallestMSubmodule (isomorphisms (ModuleCat.{u} Λ)) (ModuleCat.of Λ Λ) := by
  refine ⟨lt_of_le_of_ne bot_le ?_, lt_of_le_of_ne le_top ?_, ?_⟩
  · intro heq
    have hr : (⊥ : OrthFactorization (ModuleCat.{u} Λ)).right =
        (epiMonoOrthFactorization (Λ := Λ)).right := congrArg OrthFactorization.right heq
    rw [OrthFactorization.bot_right, epiMonoOrthFactorization_right] at hr
    have hm : (isomorphisms (ModuleCat.{u} Λ)) (0 : ModuleCat.of Λ PUnit ⟶ ModuleCat.of Λ Λ) := by
      have h0 : (monomorphisms (ModuleCat.{u} Λ)) (0 : ModuleCat.of Λ PUnit ⟶ ModuleCat.of Λ Λ) :=
        (ModuleCat.mono_iff_injective _).mpr fun x _ _ ↦ Subsingleton.elim x _
      exact hr ▸ h0
    rw [isomorphisms.iff, ConcreteCategory.isIso_iff_bijective] at hm
    obtain ⟨x, hx⟩ := hm.2 (1 : Λ)
    simp at hx
  · intro heq
    have hr : (epiMonoOrthFactorization (Λ := Λ)).right =
        (⊤ : OrthFactorization (ModuleCat.{u} Λ)).right := congrArg OrthFactorization.right heq
    rw [epiMonoOrthFactorization_right, OrthFactorization.top_right] at hr
    have hm : (monomorphisms (ModuleCat.{u} Λ)) (0 : ModuleCat.of Λ Λ ⟶ ModuleCat.of Λ PUnit) :=
      hr.symm ▸ trivial
    rw [monomorphisms.iff, ModuleCat.mono_iff_injective] at hm
    exact one_ne_zero (hm (rfl : (0 : ModuleCat.of Λ Λ ⟶ ModuleCat.of Λ PUnit) 1 = 0))
  · simp [bot_ne_top]

end NonVacuity

end Papers.arxiv_2610_34969
