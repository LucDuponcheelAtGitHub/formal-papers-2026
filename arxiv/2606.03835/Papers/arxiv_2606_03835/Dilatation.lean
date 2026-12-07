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

public import Papers.arxiv_2606_03835.Fraction

/-!
# Dilatations of Categories and Their Universal Property

This module formalizes the dilatation category $\calC'$, the canonical functor
$\Theta : \calC \to \calC'$, the universal elementary fractions $d_i^{-1} \circ n$, and Theorem
5.9 (the universal property of dilatations of categories) from Subsections 5.1 and 5.5 of
A. Mayeux, *Formalizing all indexed mathematics as a benchmark for general reasoning, with the
example of implementing dilatations of categories* (`arXiv:2606.03835v2`).

## Main declarations

- `Papers.arxiv_2606_03835.Dilatation`: the dilatation category $\calC'$ of a category $\calC$
  with respect to a center $Z = \{[N_i, d_i]\}_{i \in I}$, having the same objects as $\calC$ and
  prescribed fractions as morphisms.
- `Papers.arxiv_2606_03835.dilatationFunctor`: the canonical functor $\Theta : \calC \to \calC'$.
- `Papers.arxiv_2606_03835.dilatationToLocalization`: the faithful inclusion functor
  $\calC' \to \calC[\Sigma^{-1}]$.
- `Papers.arxiv_2606_03835.dilatationFraction` and
  `Papers.arxiv_2606_03835.dilatation_existsUnique_fraction`: for every $i \in I$ and every
  $n \in N_i$, the unique morphism $b$ in $\calC'$ satisfying $b \gg \Theta(d_i) = \Theta(n)$.
- `Papers.arxiv_2606_03835.dilatationLift`, `Papers.arxiv_2606_03835.dilatationLift_fac`,
  `Papers.arxiv_2606_03835.dilatationLift_uniq`, and
  `Papers.arxiv_2606_03835.dilatation_universal_property`: Theorem 5.9, the universal
  property of $\Theta : \calC \to \calC'$ with respect to $\Sigma$-regular functors $F : \calC \to
  \calD$ satisfying $S^{\calD}_{F(N_i)} \subseteq S^{\calD}_{F(d_i)}$.

## Source correspondence

- Subsection 5.1: `dilatationFraction`,
  `dilatation_existsUnique_fraction`, `dilatation_universal_property`.
- Subsection 5.5 (Definition of $\calC'$ and Theorem 5.9): `Dilatation`,
  `dilatationFunctor`, `dilatationToLocalization`, `dilatationLift`, `dilatationLift_fac`,
  `dilatationLift_uniq`, `dilatation_universal_property`.
-/

@[expose] public section

namespace Papers.arxiv_2606_03835

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor
open CategoryTheory.Localization.Construction

universe w v u v' u'

section DilatationCat

variable {C : Type u} [Category.{v} C]

/-- The objects of the dilatation category `C'` of `C` with respect to a center `Z`: they coincide
with the objects of `C`. -/
@[ext]
structure Dilatation (Z : Center.{w} C) where
  /-- The underlying object of `C`. -/
  obj : C

noncomputable instance instCategoryDilatation (Z : Center.{w} C) :
    Category.{max u v} (Dilatation Z) where
  Hom X Y :=
    { f : (localizationFunctor Z).obj X.obj ⟶ (localizationFunctor Z).obj Y.obj //
      IsPrescribedFraction Z f }
  id X := ⟨𝟙 ((localizationFunctor Z).obj X.obj), isPrescribedFraction_id Z X.obj⟩
  comp f g := ⟨f.1 ≫ g.1, isPrescribedFraction_comp Z f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

@[ext]
theorem Dilatation.hom_ext {Z : Center.{w} C} {X Y : Dilatation Z}
    {f g : X ⟶ Y} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

@[simp]
theorem Dilatation.id_val (Z : Center.{w} C) (X : Dilatation Z) :
    (𝟙 X : X ⟶ X).1 = 𝟙 ((localizationFunctor Z).obj X.obj) :=
  rfl

@[simp]
theorem Dilatation.comp_val {Z : Center.{w} C} {X Y Z' : Dilatation Z}
    (f : X ⟶ Y) (g : Y ⟶ Z') :
    (f ≫ g).1 = f.1 ≫ g.1 :=
  rfl

/-- The canonical functor `Θ : C ⥤ Dilatation Z` sending each object `X` to `⟨X⟩` and each
morphism `a : X ⟶ Y` in `C` to the length-0 prescribed fraction `L(a)`. -/
abbrev dilatationFunctor (Z : Center.{w} C) : C ⥤ Dilatation Z where
  obj X := ⟨X⟩
  map a := ⟨(localizationFunctor Z).map a, isPrescribedFraction_of_hom Z a⟩
  map_id X := Dilatation.hom_ext ((localizationFunctor Z).map_id X)
  map_comp f g := Dilatation.hom_ext ((localizationFunctor Z).map_comp f g)

@[simp]
theorem dilatationFunctor_obj (Z : Center.{w} C) (X : C) :
    (dilatationFunctor Z).obj X = ⟨X⟩ :=
  rfl

@[simp]
theorem dilatationFunctor_map_val (Z : Center.{w} C) {X Y : C} (a : X ⟶ Y) :
    ((dilatationFunctor Z).map a).1 = (localizationFunctor Z).map a :=
  rfl

/-- The faithful inclusion functor `Dilatation Z ⥤ CenterLocalization Z` forgetting the
prescribed-fraction restriction on morphisms. -/
abbrev dilatationToLocalization (Z : Center.{w} C) : Dilatation Z ⥤ CenterLocalization Z where
  obj X := (localizationFunctor Z).obj X.obj
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

instance instFaithfulDilatationToLocalization (Z : Center.{w} C) :
    (dilatationToLocalization Z).Faithful where
  map_injective h := Dilatation.hom_ext h

@[simp]
theorem dilatationFunctor_comp_toLocalization (Z : Center.{w} C) :
    dilatationFunctor Z ⋙ dilatationToLocalization Z = localizationFunctor Z :=
  rfl

/-- The elementary fraction `d_i⁻¹ ∘ n` in `Dilatation Z` for an index `i : Z.I` and a numerator
morphism `n : X ⟶ Z.cod i` belonging to the sieve `Z.N i`. -/
noncomputable def dilatationFraction (Z : Center.{w} C) (i : Z.I) {X : C}
    (n : X ⟶ Z.cod i) (hn : Z.N i n) :
    (dilatationFunctor Z).obj X ⟶ (dilatationFunctor Z).obj (Z.dom i) :=
  ⟨(localizationFunctor Z).map n ≫
      wInv (Z.mor i) (centerMorphismProperty_mor Z i),
    isPrescribedFraction_elementary Z i n hn⟩

/-- In `Dilatation Z`, composing `dilatationFraction Z i n hn` with `Θ(d_i)` yields `Θ(n)`. -/
@[simp]
theorem dilatationFraction_comp_mor (Z : Center.{w} C) (i : Z.I) {X : C}
    (n : X ⟶ Z.cod i) (hn : Z.N i n) :
    dilatationFraction Z i n hn ≫ (dilatationFunctor Z).map (Z.mor i) =
      (dilatationFunctor Z).map n := by
  apply Dilatation.hom_ext
  have hinv : (wIso (Z.mor i) (centerMorphismProperty_mor Z i)).inv ≫
      (localizationFunctor Z).map (Z.mor i) = 𝟙 _ :=
    (wIso (Z.mor i) (centerMorphismProperty_mor Z i)).inv_hom_id
  change ((localizationFunctor Z).map n ≫
      (wIso (Z.mor i) (centerMorphismProperty_mor Z i)).inv) ≫
      (localizationFunctor Z).map (Z.mor i) =
    (localizationFunctor Z).map n
  rw [assoc, hinv, comp_id]

/-- Uniqueness of the fraction `b` satisfying `b ≫ Θ(d_i) = Θ(n)` in `Dilatation Z`. -/
theorem dilatationFraction_unique (Z : Center.{w} C) (i : Z.I) {X : C}
    (n : X ⟶ Z.cod i) (hn : Z.N i n)
    (b : (dilatationFunctor Z).obj X ⟶ (dilatationFunctor Z).obj (Z.dom i))
    (hb : b ≫ (dilatationFunctor Z).map (Z.mor i) = (dilatationFunctor Z).map n) :
    b = dilatationFraction Z i n hn := by
  apply Dilatation.hom_ext
  have hb' : b.1 ≫ (localizationFunctor Z).map (Z.mor i) = (localizationFunctor Z).map n :=
    congrArg Subtype.val hb
  have hhom : (localizationFunctor Z).map (Z.mor i) ≫
      (wIso (Z.mor i) (centerMorphismProperty_mor Z i)).inv = 𝟙 _ :=
    (wIso (Z.mor i) (centerMorphismProperty_mor Z i)).hom_inv_id
  have h1 : b.1 ≫ ((localizationFunctor Z).map (Z.mor i) ≫
      (wIso (Z.mor i) (centerMorphismProperty_mor Z i)).inv) = b.1 := by
    rw [hhom, comp_id]
  change b.1 = (localizationFunctor Z).map n ≫
    (wIso (Z.mor i) (centerMorphismProperty_mor Z i)).inv
  rw [← h1, ← assoc, hb']

/-- For every `i : Z.I` and every `n : X ⟶ Z.cod i` in the sieve `Z.N i`, there exists a unique
arrow `b : Θ(X) ⟶ Θ(dom(d_i))` in `Dilatation Z` such that `b ≫ Θ(d_i) = Θ(n)`. -/
theorem dilatation_existsUnique_fraction (Z : Center.{w} C) (i : Z.I) {X : C}
    (n : X ⟶ Z.cod i) (hn : Z.N i n) :
    ∃! b : (dilatationFunctor Z).obj X ⟶ (dilatationFunctor Z).obj (Z.dom i),
      b ≫ (dilatationFunctor Z).map (Z.mor i) = (dilatationFunctor Z).map n :=
  ⟨dilatationFraction Z i n hn, dilatationFraction_comp_mor Z i n hn,
    fun b hb => dilatationFraction_unique Z i n hn b hb⟩

/-- Induction principle for morphisms in `Dilatation Z`: every morphism is generated under
composition by `Θ(a)` (`a : X ⟶ Y` in `C`) and elementary fractions `dilatationFraction Z i n hn`
(`n ∈ Z.N i`). -/
theorem dilatation_hom_induction (Z : Center.{w} C)
    {P : ∀ {X Y : Dilatation Z}, (X ⟶ Y) → Prop}
    (hof_hom : ∀ {X Y : C} (a : X ⟶ Y), P ((dilatationFunctor Z).map a))
    (helem : ∀ (i : Z.I) {X : C} (n : X ⟶ Z.cod i) (hn : Z.N i n),
      P (dilatationFraction Z i n hn))
    (hcomp : ∀ {X Y Z' : Dilatation Z} {f : X ⟶ Y} {g : Y ⟶ Z'},
      P f → P g → P (f ≫ g))
    {X Y : Dilatation Z} (f : X ⟶ Y) : P f := by
  rcases X with ⟨X⟩
  rcases Y with ⟨Y⟩
  rcases f with ⟨f0, hf0⟩
  obtain ⟨_, hp⟩ := isPrescribedFraction_induction Z
    (P := fun {A B} g => ∃ hg : IsPrescribedFraction Z g,
      P (X := ⟨A⟩) (Y := ⟨B⟩) ⟨g, hg⟩)
    (fun {A B} a => ⟨isPrescribedFraction_of_hom Z a, hof_hom a⟩)
    (fun i {A} n hn => ⟨isPrescribedFraction_elementary Z i n hn, helem i n hn⟩)
    (fun ⟨h1, hp1⟩ ⟨h2, hp2⟩ => ⟨isPrescribedFraction_comp Z h1 h2, hcomp hp1 hp2⟩)
    hf0
  exact hp

section UniversalProperty

/-- The composite functor `F ⋙ D[F(Σ)⁻¹].Q` inverts `centerMorphismProperty Z`. -/
theorem dilatation_comp_Q_inverts (Z : Center.{w} C) {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    (centerMorphismProperty Z).IsInvertedBy
      (F ⋙ ((centerMorphismProperty Z).strictMap F).Q) := by
  intro X Y f hf
  exact MorphismProperty.Q_inverts ((centerMorphismProperty Z).strictMap F) (F.map f)
    (MorphismProperty.map_mem_strictMap (centerMorphismProperty Z) F f hf)

/-- Canonical functor `CenterLocalization Z ⥤ D[F(Σ)⁻¹]` induced by `F : C ⥤ D`. -/
noncomputable abbrev locComparisonFunctor (Z : Center.{w} C)
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    CenterLocalization Z ⥤ ((centerMorphismProperty Z).strictMap F).Localization :=
  localizationLift Z (F ⋙ ((centerMorphismProperty Z).strictMap F).Q)
    (dilatation_comp_Q_inverts Z F)

private lemma locComparisonFunctor_fac (Z : Center.{w} C)
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    localizationFunctor Z ⋙ locComparisonFunctor Z F =
      F ⋙ ((centerMorphismProperty Z).strictMap F).Q :=
  localizationLift_fac Z _ _

private lemma congr_hom_of_obj_eq {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] {G₁ G₂ : C ⥤ D} (h : G₁ = G₂)
    {X Y : C} (hx : G₁.obj X = G₂.obj X) (hy : G₁.obj Y = G₂.obj Y)
    (a : X ⟶ Y) :
    G₁.map a = eqToHom hx ≫ G₂.map a ≫ eqToHom hy.symm := by
  cases h
  simp

private lemma locComparisonFunctor_map_loc (Z : Center.{w} C)
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) {X Y : C} (a : X ⟶ Y) :
    (locComparisonFunctor Z F).map ((localizationFunctor Z).map a) =
      ((centerMorphismProperty Z).strictMap F).Q.map (F.map a) := by
  have hh : (locComparisonFunctor Z F).map ((localizationFunctor Z).map a) =
      𝟙 _ ≫ ((centerMorphismProperty Z).strictMap F).Q.map (F.map a) ≫ 𝟙 _ :=
    congr_hom_of_obj_eq (locComparisonFunctor_fac Z F) rfl rfl a
  simpa only [id_comp, comp_id] using hh

/-- Existence of a preimage morphism in `D` under `Q_D` matching the localization comparison image
of any prescribed fraction `f : X ⟶ Y` in `Dilatation Z`. -/
theorem dilatation_exists_lift_hom (Z : Center.{w} C) {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    (hsieve : ∀ i : Z.I, Sieve.functorPushforward F (Z.N i) ≤
      Sieve.generate (Presieve.singleton (F.map (Z.mor i))))
    {X Y : Dilatation Z} (f : X ⟶ Y) :
    ∃ h : F.obj X.obj ⟶ F.obj Y.obj,
      ((centerMorphismProperty Z).strictMap F).Q.map h =
        (locComparisonFunctor Z F).map f.val := by
  refine dilatation_hom_induction Z
    (P := fun {A B} g => ∃ h : F.obj A.obj ⟶ F.obj B.obj,
      ((centerMorphismProperty Z).strictMap F).Q.map h =
        (locComparisonFunctor Z F).map g.val)
    ?_ ?_ ?_ f
  · intro A B a
    exact ⟨F.map a, (locComparisonFunctor_map_loc Z F a).symm⟩
  · intro i A n hn
    obtain ⟨b, hb⟩ := (isSieveBoundedBy_iff F (Z.N i) (Z.mor i)).mp (hsieve i) n hn
    refine ⟨b, ?_⟩
    have hiso : IsIso (((centerMorphismProperty Z).strictMap F).Q.map (F.map (Z.mor i))) :=
      MorphismProperty.Q_inverts ((centerMorphismProperty Z).strictMap F) (F.map (Z.mor i))
        (strictMap_centerMorphismProperty_map_mor Z F i)
    have hfrac : (dilatationFraction Z i n hn).val ≫
        (localizationFunctor Z).map (Z.mor i) = (localizationFunctor Z).map n :=
      congrArg Subtype.val (dilatationFraction_comp_mor Z i n hn)
    have hloc : (locComparisonFunctor Z F).map (dilatationFraction Z i n hn).val ≫
        ((centerMorphismProperty Z).strictMap F).Q.map (F.map (Z.mor i)) =
        ((centerMorphismProperty Z).strictMap F).Q.map (F.map n) := by
      have hmap := congrArg (locComparisonFunctor Z F).map hfrac
      rw [CategoryTheory.Functor.map_comp, locComparisonFunctor_map_loc,
        locComparisonFunctor_map_loc] at hmap
      exact hmap
    have hq : ((centerMorphismProperty Z).strictMap F).Q.map b ≫
        ((centerMorphismProperty Z).strictMap F).Q.map (F.map (Z.mor i)) =
        ((centerMorphismProperty Z).strictMap F).Q.map (F.map n) := by
      rw [← CategoryTheory.Functor.map_comp, hb]
    have := hiso
    exact (cancel_mono (((centerMorphismProperty Z).strictMap F).Q.map (F.map (Z.mor i)))).mp
      (hq.trans hloc.symm)
  · intro A B E f₁ f₂ ih₁ ih₂
    rcases ih₁ with ⟨h₁, hh₁⟩
    rcases ih₂ with ⟨h₂, hh₂⟩
    refine ⟨h₁ ≫ h₂, ?_⟩
    rw [CategoryTheory.Functor.map_comp, hh₁, hh₂]
    exact ((locComparisonFunctor Z F).map_comp f₁.val f₂.val).symm

/-- Given a `Σ`-regular functor `F : C ⥤ D` (i.e., `D ⥤ D[F(Σ)⁻¹]` is faithful) such that
`S^D_{F(N_i)} ≤ S^D_{F(d_i)}` for every `i : Z.I`, `dilatationLift Z F hsieve` is the induced
functor `Dilatation Z ⥤ D`. -/
noncomputable def dilatationLift (Z : Center.{w} C) {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) [hreg : ((centerMorphismProperty Z).strictMap F).Q.Faithful]
    (hsieve : ∀ i : Z.I, Sieve.functorPushforward F (Z.N i) ≤
      Sieve.generate (Presieve.singleton (F.map (Z.mor i)))) :
    Dilatation Z ⥤ D where
  obj X := F.obj X.obj
  map f := Classical.choose (dilatation_exists_lift_hom Z F hsieve f)
  map_id X := by
    apply hreg.map_injective
    have hspec := Classical.choose_spec (dilatation_exists_lift_hom Z F hsieve (𝟙 X))
    have hid : (locComparisonFunctor Z F).map (𝟙 ((localizationFunctor Z).obj X.obj)) =
        ((centerMorphismProperty Z).strictMap F).Q.map (𝟙 (F.obj X.obj)) := by
      rw [(locComparisonFunctor Z F).map_id, ((centerMorphismProperty Z).strictMap F).Q.map_id]
      rfl
    exact hspec.trans hid
  map_comp f g := by
    apply hreg.map_injective
    have hfg := Classical.choose_spec (dilatation_exists_lift_hom Z F hsieve (f ≫ g))
    have hf := Classical.choose_spec (dilatation_exists_lift_hom Z F hsieve f)
    have hg := Classical.choose_spec (dilatation_exists_lift_hom Z F hsieve g)
    have h1 : ((centerMorphismProperty Z).strictMap F).Q.map
        (Classical.choose (dilatation_exists_lift_hom Z F hsieve (f ≫ g))) =
        (locComparisonFunctor Z F).map f.1 ≫ (locComparisonFunctor Z F).map g.1 :=
      hfg.trans ((locComparisonFunctor Z F).map_comp f.1 g.1)
    have h2 : ((centerMorphismProperty Z).strictMap F).Q.map
        (Classical.choose (dilatation_exists_lift_hom Z F hsieve f) ≫
          Classical.choose (dilatation_exists_lift_hom Z F hsieve g)) =
        (locComparisonFunctor Z F).map f.1 ≫ (locComparisonFunctor Z F).map g.1 := by
      rw [CategoryTheory.Functor.map_comp, hf, hg]
      rfl
    exact h1.trans h2.symm

/-- The triangle `dilatationFunctor Z ⋙ dilatationLift Z F hsieve = F` commutes. -/
@[simp]
theorem dilatationLift_fac (Z : Center.{w} C) {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) [hreg : ((centerMorphismProperty Z).strictMap F).Q.Faithful]
    (hsieve : ∀ i : Z.I, Sieve.functorPushforward F (Z.N i) ≤
      Sieve.generate (Presieve.singleton (F.map (Z.mor i)))) :
    dilatationFunctor Z ⋙ dilatationLift Z F hsieve = F := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun X Y a => ?_)
  suffices h : (dilatationLift Z F hsieve).map ((dilatationFunctor Z).map a) = F.map a by
    have h' : (dilatationLift Z F hsieve).map ((dilatationFunctor Z).map a) =
        𝟙 _ ≫ F.map a ≫ 𝟙 _ := by
      rw [id_comp, comp_id]
      exact h
    exact h'
  apply hreg.map_injective
  have hspec := Classical.choose_spec
    (dilatation_exists_lift_hom Z F hsieve ((dilatationFunctor Z).map a))
  exact hspec.trans (locComparisonFunctor_map_loc Z F a)

private lemma dilatationLift_fac_map (Z : Center.{w} C) {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) [((centerMorphismProperty Z).strictMap F).Q.Faithful]
    (hsieve : ∀ i : Z.I, Sieve.functorPushforward F (Z.N i) ≤
      Sieve.generate (Presieve.singleton (F.map (Z.mor i))))
    {X Y : C} (a : X ⟶ Y) :
    (dilatationLift Z F hsieve).map ((dilatationFunctor Z).map a) = F.map a := by
  have hh : (dilatationLift Z F hsieve).map ((dilatationFunctor Z).map a) =
      𝟙 _ ≫ F.map a ≫ 𝟙 _ :=
    congr_hom_of_obj_eq (dilatationLift_fac Z F hsieve) rfl rfl a
  simpa only [id_comp, comp_id] using hh

/-- Uniqueness of the lifted functor `Dilatation Z ⥤ D` extending `F` along `dilatationFunctor Z`.
-/
theorem dilatationLift_uniq (Z : Center.{w} C) {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) [hreg : ((centerMorphismProperty Z).strictMap F).Q.Faithful]
    (hsieve : ∀ i : Z.I, Sieve.functorPushforward F (Z.N i) ≤
      Sieve.generate (Presieve.singleton (F.map (Z.mor i))))
    (G : Dilatation Z ⥤ D) (hG : dilatationFunctor Z ⋙ G = F) :
    G = dilatationLift Z F hsieve := by
  have hobj : ∀ X : Dilatation Z, G.obj X = (dilatationLift Z F hsieve).obj X :=
    fun X => CategoryTheory.Functor.congr_obj hG X.obj
  refine CategoryTheory.Functor.ext hobj (fun X Y f => ?_)
  refine dilatation_hom_induction Z
    (P := fun {A B} g =>
      G.map g = eqToHom (hobj A) ≫ (dilatationLift Z F hsieve).map g ≫ eqToHom (hobj B).symm)
    ?_ ?_ ?_ f
  · intro A B a
    rw [dilatationLift_fac_map]
    exact CategoryTheory.Functor.congr_hom hG a
  · intro i A n hn
    have hGmor : G.map ((dilatationFunctor Z).map (Z.mor i)) =
        eqToHom (hobj ⟨Z.dom i⟩) ≫ F.map (Z.mor i) ≫ eqToHom (hobj ⟨Z.cod i⟩).symm :=
      CategoryTheory.Functor.congr_hom hG (Z.mor i)
    have hGn : G.map ((dilatationFunctor Z).map n) =
        eqToHom (hobj ⟨A⟩) ≫ F.map n ≫ eqToHom (hobj ⟨Z.cod i⟩).symm :=
      CategoryTheory.Functor.congr_hom hG n
    have hGcomp := congrArg G.map (dilatationFraction_comp_mor Z i n hn)
    have hFcomp := congrArg (dilatationLift Z F hsieve).map
      (dilatationFraction_comp_mor Z i n hn)
    rw [G.map_comp, hGmor, hGn] at hGcomp
    rw [(dilatationLift Z F hsieve).map_comp, dilatationLift_fac_map,
      dilatationLift_fac_map] at hFcomp
    set bG : F.obj A ⟶ F.obj (Z.dom i) :=
      eqToHom (hobj ⟨A⟩).symm ≫ G.map (dilatationFraction Z i n hn) ≫ eqToHom (hobj ⟨Z.dom i⟩)
    have hbG : bG ≫ F.map (Z.mor i) = F.map n := by
      have hmid := congrArg (eqToHom (hobj ⟨A⟩).symm ≫ ·) hGcomp
      simp only [eqToHom_trans_assoc, eqToHom_refl, id_comp] at hmid
      have hmid' : (bG ≫ F.map (Z.mor i)) ≫ eqToHom (hobj ⟨Z.cod i⟩).symm =
          F.map n ≫ eqToHom (hobj ⟨Z.cod i⟩).symm := by
        have hreassoc : (bG ≫ F.map (Z.mor i)) ≫ eqToHom (hobj ⟨Z.cod i⟩).symm =
            eqToHom (hobj ⟨A⟩).symm ≫ G.map (dilatationFraction Z i n hn) ≫
              eqToHom (hobj ⟨Z.dom i⟩) ≫ F.map (Z.mor i) ≫
              eqToHom (hobj ⟨Z.cod i⟩).symm := by
          dsimp only [bG]
          rw [assoc, assoc, assoc]
          rfl
        exact hreassoc.trans hmid
      exact (cancel_mono (eqToHom (hobj ⟨Z.cod i⟩).symm)).mp hmid'
    have hiso : IsIso (((centerMorphismProperty Z).strictMap F).Q.map (F.map (Z.mor i))) :=
      MorphismProperty.Q_inverts ((centerMorphismProperty Z).strictMap F) (F.map (Z.mor i))
        (strictMap_centerMorphismProperty_map_mor Z F i)
    have hb_eq : bG = (dilatationLift Z F hsieve).map (dilatationFraction Z i n hn) := by
      apply hreg.map_injective
      have := hiso
      apply (cancel_mono (((centerMorphismProperty Z).strictMap F).Q.map (F.map (Z.mor i)))).mp
      have h1 : ((centerMorphismProperty Z).strictMap F).Q.map bG ≫
          ((centerMorphismProperty Z).strictMap F).Q.map (F.map (Z.mor i)) =
          ((centerMorphismProperty Z).strictMap F).Q.map (F.map n) :=
        (((centerMorphismProperty Z).strictMap F).Q.map_comp bG (F.map (Z.mor i))).symm.trans
          (congrArg ((centerMorphismProperty Z).strictMap F).Q.map hbG)
      have h2 : ((centerMorphismProperty Z).strictMap F).Q.map
          ((dilatationLift Z F hsieve).map (dilatationFraction Z i n hn)) ≫
          ((centerMorphismProperty Z).strictMap F).Q.map (F.map (Z.mor i)) =
          ((centerMorphismProperty Z).strictMap F).Q.map (F.map n) :=
        (((centerMorphismProperty Z).strictMap F).Q.map_comp
          ((dilatationLift Z F hsieve).map (dilatationFraction Z i n hn))
          (F.map (Z.mor i))).symm.trans
          (congrArg ((centerMorphismProperty Z).strictMap F).Q.map hFcomp)
      exact h1.trans h2.symm
    have hd1 : eqToHom (hobj ⟨A⟩) ≫ eqToHom (hobj ⟨A⟩).symm = 𝟙 _ := by simp
    have hd2 : eqToHom (hobj ⟨Z.dom i⟩) ≫ eqToHom (hobj ⟨Z.dom i⟩).symm = 𝟙 _ := by simp
    have hback : eqToHom (hobj ⟨A⟩) ≫ bG ≫ eqToHom (hobj ⟨Z.dom i⟩).symm =
        G.map (dilatationFraction Z i n hn) := by
      have hstep1 : eqToHom (hobj ⟨A⟩) ≫
          (eqToHom (hobj ⟨A⟩).symm ≫ G.map (dilatationFraction Z i n hn) ≫
            eqToHom (hobj ⟨Z.dom i⟩)) ≫ eqToHom (hobj ⟨Z.dom i⟩).symm =
          (eqToHom (hobj ⟨A⟩) ≫ eqToHom (hobj ⟨A⟩).symm) ≫
            G.map (dilatationFraction Z i n hn) ≫
            (eqToHom (hobj ⟨Z.dom i⟩) ≫ eqToHom (hobj ⟨Z.dom i⟩).symm) := by
        simp only [assoc]
      have hstep2 : (eqToHom (hobj ⟨A⟩) ≫ eqToHom (hobj ⟨A⟩).symm) ≫
          G.map (dilatationFraction Z i n hn) ≫
          (eqToHom (hobj ⟨Z.dom i⟩) ≫ eqToHom (hobj ⟨Z.dom i⟩).symm) =
          G.map (dilatationFraction Z i n hn) := by
        rw [hd1, hd2, id_comp, comp_id]
      exact hstep1.trans hstep2
    exact hback.symm.trans (by rw [hb_eq]; rfl)
  · intro A B E f₁ f₂ ih₁ ih₂
    rw [G.map_comp, (dilatationLift Z F hsieve).map_comp, ih₁, ih₂]
    simp only [assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp]

/-- **Theorem 5.9 (Universal property of dilatations of categories)**:
Let `F : C ⥤ D` be a `Σ`-regular functor (meaning `D ⥤ D[F(Σ)⁻¹]` is faithful) such that for every
`i : Z.I`, `S^D_{F(N_i)} ≤ S^D_{F(d_i)}`. Then there exists a unique functor `F' : Dilatation Z ⥤ D`
such that `dilatationFunctor Z ⋙ F' = F`. -/
theorem dilatation_universal_property (Z : Center.{w} C) {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) [((centerMorphismProperty Z).strictMap F).Q.Faithful]
    (hsieve : ∀ i : Z.I, Sieve.functorPushforward F (Z.N i) ≤
      Sieve.generate (Presieve.singleton (F.map (Z.mor i)))) :
    ∃! F' : Dilatation Z ⥤ D, dilatationFunctor Z ⋙ F' = F :=
  ⟨dilatationLift Z F hsieve, dilatationLift_fac Z F hsieve,
    fun G hG => dilatationLift_uniq Z F hsieve G hG⟩

end UniversalProperty

end DilatationCat

end Papers.arxiv_2606_03835
