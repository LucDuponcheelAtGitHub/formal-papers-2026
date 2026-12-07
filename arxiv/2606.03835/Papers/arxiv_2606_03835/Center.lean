module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mayeux, "Formalizing all indexed
   mathematics as a benchmark for general reasoning, with the example of implementing
   dilatations of categories", arXiv:2606.03835 (v2), https://arxiv.org/abs/2606.03835. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Localization.Construction
public import Mathlib.CategoryTheory.Sites.Sieves.Functoriality

/-!
# Centers in Categories and Associated Localizations

This module formalizes the foundational definitions for dilatations of categories from Subsections
5.2–5.4 of A. Mayeux, *Formalizing all indexed mathematics as a benchmark for general reasoning,
with the example of implementing dilatations of categories* (`arXiv:2606.03835v2`).

## Main declarations

- `Papers.arxiv_2606_03835.Center`: a center $\{[N_i, d_i]\}_{i \in I}$ in a category $\calC$,
  consisting of an indexed family of morphisms $d_i : \mathrm{dom}(i) \to \mathrm{cod}(i)$ together
  with a sieve $N_i$ over $\mathrm{cod}(i)$ for each $i \in I$.
- `Papers.arxiv_2606_03835.isCenterMor` and
  `Papers.arxiv_2606_03835.centerMorphismProperty`: the morphism property
  $\Sigma = \{d_i\}_{i \in I}$ of denominator morphisms in $\calC$.
- `Papers.arxiv_2606_03835.CenterLocalization`, `Papers.arxiv_2606_03835.localizationFunctor`,
  and `Papers.arxiv_2606_03835.CenterQuiver`: the localized category $\calC[\Sigma^{-1}]$, the
  localization functor $L : \calC \to \calC[\Sigma^{-1}]$, and the associated localization quiver.
- `Papers.arxiv_2606_03835.isSieveBoundedBy_iff`: characterization of the sieve inclusion
  $S^{\calD}_{F(N_i)} \subseteq S^{\calD}_{F(d_i)}$ in terms of right factorizations through
  $F(d_i)$.

## Source correspondence

- Subsection 5.2: `CategoryTheory.Sieve` and `CategoryTheory.Presieve`.
- Subsection 5.3 (Definitions 5.1–5.5 and Proposition 5.6):
  `CategoryTheory.Localization.Construction` (`LocQuiver`, `relations`,
  `MorphismProperty.Localization`, `MorphismProperty.Q`, `Localization.Construction.lift`,
  `Localization.Construction.uniq`).
- Subsection 5.4 (Definition 5.7): `Center`, `isCenterMor`, `centerMorphismProperty`,
  `CenterLocalization`, `localizationFunctor`, `CenterQuiver`.
-/

@[expose] public section

namespace Papers.arxiv_2606_03835

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor

universe w v u v' u'

section CenterDefs

variable {C : Type u} [Category.{v} C]

/-- A center in a category `C` is an indexed family `{[N_i, d_i]}_{i ∈ I}` consisting of a
morphism `d_i : dom i ⟶ cod i` in `C` and a sieve `N_i` over `cod i` for every index `i : I`. -/
structure Center (C : Type u) [Category.{v} C] where
  /-- The indexing type of the center. -/
  I : Type w
  /-- The domain object `dom(d_i)` of each denominator morphism. -/
  dom : I → C
  /-- The codomain object `cod(d_i)` of each denominator morphism. -/
  cod : I → C
  /-- The denominator morphism `d_i : dom(d_i) ⟶ cod(d_i)` for each `i : I`. -/
  mor : ∀ i : I, dom i ⟶ cod i
  /-- The numerator sieve `N_i` over `cod(d_i)` for each `i : I`. -/
  N : ∀ i : I, Sieve (C := C) (cod i)

/-- Predicate stating that a bundled arrow `⟨X, Y, f⟩` in `C` belongs to the family
`{d_i}_{i ∈ I}` of denominator morphisms of a center `Z`. -/
def isCenterMor (Z : Center.{w} C) (f : Σ X Y : C, X ⟶ Y) : Prop :=
  ∃ i : Z.I, f = ⟨Z.dom i, Z.cod i, Z.mor i⟩

/-- The `MorphismProperty C` consisting of all denominator morphisms `{d_i}_{i ∈ I}` of `Z`. -/
def centerMorphismProperty (Z : Center.{w} C) : MorphismProperty C :=
  fun X Y f => isCenterMor Z ⟨X, Y, f⟩

/-- The localized category `C[Σ⁻¹]` obtained by inverting all denominator morphisms of `Z`. -/
abbrev CenterLocalization (Z : Center.{w} C) :=
  (centerMorphismProperty Z).Localization

/-- The canonical localization functor `L : C ⥤ C[Σ⁻¹]` associated to a center `Z`. -/
abbrev localizationFunctor (Z : Center.{w} C) : C ⥤ CenterLocalization Z :=
  (centerMorphismProperty Z).Q

/-- The oriented graph (quiver) `LocQuiver Σ` associated to the denominator morphisms of `Z`. -/
abbrev CenterQuiver (Z : Center.{w} C) :=
  Localization.Construction.LocQuiver (centerMorphismProperty Z)

@[simp]
theorem centerMorphismProperty_iff (Z : Center.{w} C) {X Y : C} (f : X ⟶ Y) :
    centerMorphismProperty Z f ↔ ∃ i : Z.I, (⟨X, Y, f⟩ : Σ A B : C, A ⟶ B) =
      ⟨Z.dom i, Z.cod i, Z.mor i⟩ :=
  Iff.rfl

theorem centerMorphismProperty_mor (Z : Center.{w} C) (i : Z.I) :
    centerMorphismProperty Z (Z.mor i) :=
  ⟨i, rfl⟩

/-- Every denominator morphism `Z.mor i` is inverted by `localizationFunctor Z`. -/
theorem localizationFunctor_inverts_mor (Z : Center.{w} C) (i : Z.I) :
    IsIso ((localizationFunctor Z).map (Z.mor i)) :=
  MorphismProperty.Q_inverts (centerMorphismProperty Z) (Z.mor i) (centerMorphismProperty_mor Z i)

/-- Any functor `F : C ⥤ D` sends every denominator morphism `Z.mor i` into the strict image
`(centerMorphismProperty Z).strictMap F`. -/
@[simp]
theorem strictMap_centerMorphismProperty_map_mor (Z : Center.{w} C)
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) (i : Z.I) :
    ((centerMorphismProperty Z).strictMap F) (F.map (Z.mor i)) :=
  MorphismProperty.map_mem_strictMap (centerMorphismProperty Z) F (Z.mor i)
    (centerMorphismProperty_mor Z i)

/-- If a functor `F : C ⥤ D` inverts `centerMorphismProperty Z`, it lifts to a functor
`CenterLocalization Z ⥤ D`. -/
noncomputable def localizationLift (Z : Center.{w} C) {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) (hF : (centerMorphismProperty Z).IsInvertedBy F) :
    CenterLocalization Z ⥤ D :=
  Localization.Construction.lift F hF

@[simp]
theorem localizationLift_fac (Z : Center.{w} C) {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) (hF : (centerMorphismProperty Z).IsInvertedBy F) :
    localizationFunctor Z ⋙ localizationLift Z F hF = F :=
  Localization.Construction.fac F hF

theorem localizationLift_uniq (Z : Center.{w} C) {D : Type u'} [Category.{v'} D]
    (G₁ G₂ : CenterLocalization Z ⥤ D)
    (h : localizationFunctor Z ⋙ G₁ = localizationFunctor Z ⋙ G₂) :
    G₁ = G₂ :=
  Localization.Construction.uniq G₁ G₂ h

/-- The sieve inclusion `S^D_{F(N)} ≤ S^D_{F(d)}` holds if and only if every arrow `n` in `N`
admits a factorization `F(n) = u ≫ F(d)` in `D`. -/
theorem isSieveBoundedBy_iff {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    {X Y : C} (N : Sieve Y) (d : X ⟶ Y) :
    Sieve.functorPushforward F N ≤ Sieve.generate (Presieve.singleton (F.map d)) ↔
      ∀ {A : C} (n : A ⟶ Y), N n → ∃ u : F.obj A ⟶ F.obj X, u ≫ F.map d = F.map n := by
  constructor
  · intro hle A n hn
    have hmem : Sieve.functorPushforward F N (F.map n) :=
      ⟨A, n, 𝟙 (F.obj A), hn, by simp⟩
    rcases hle (F.map n) hmem with ⟨W, u, g, hg, hfac⟩
    cases hg
    exact ⟨u, hfac⟩
  · intro hfac W g hg
    rcases hg with ⟨A, n, h, hn, rfl⟩
    obtain ⟨u, hu⟩ := hfac n hn
    refine ⟨F.obj X, h ≫ u, F.map d, Presieve.singleton_self _, ?_⟩
    rw [assoc, hu]

end CenterDefs

end Papers.arxiv_2606_03835
