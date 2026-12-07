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

public import Papers.arxiv_2606_03835.Dilatation

/-!
# Specializations and Non-Degenerate Witness for Dilatations of Categories

This module establishes the boundary specializations of the dilatation category $\calC'$ from
Section 5 of A. Mayeux, *Formalizing all indexed mathematics as a benchmark for general reasoning,
with the example of implementing dilatations of categories* (`arXiv:2606.03835v2`), and constructs
a concrete non-degenerate 3-object witness jointly satisfying all hypotheses of Theorem 5.9
(`dilatation_universal_property`).

## Main declarations

- `Papers.arxiv_2606_03835.dilatationTopEquiv`: when $N_i = \top$ for every $i \in I$,
  `dilatationToLocalization Z` induces an equivalence of categories
  `Dilatation Z ≌ CenterLocalization Z`, recovering the localization $\calC[\Sigma^{-1}]$.
- `Papers.arxiv_2606_03835.dilatationBotEquiv`: when $N_i = \bot$ for every $i \in I$ and
  $L : \calC \to \calC[\Sigma^{-1}]$ is faithful, `dilatationFunctor Z` induces an equivalence of
  categories `C ≌ Dilatation Z`, recovering $\calC$.
- `Papers.arxiv_2606_03835.triangleCenter`: a concrete center on the 3-object poset category
  `Fin 3` (`0 → 1 → 2`) with denominator $d : 1 \to 2$ and nontrivial proper sieve
  $N = \{0 \to 2, 1 \to 2\}$ ($\mathrm{id}_2 \notin N$).
- `Papers.arxiv_2606_03835.triangleCenter_universal_witness` and
  `Papers.arxiv_2606_03835.triangleCenter_no_hom_two_one`: joint satisfaction of all hypotheses
  of Theorem 5.9 (`dilatation_universal_property`) on `triangleCenter` with the identity
  functor `𝟭 (Fin 3)`, showing that `Dilatation triangleCenter` contains the fraction
  $d^{-1} \circ (0 \to 2) : \Theta(0) \to \Theta(1)$ while having no inverse morphism
  $\Theta(2) \to \Theta(1)$ (unlike the full localization).
-/

@[expose] public section

namespace Papers.arxiv_2606_03835

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor
open CategoryTheory.Localization.Construction

universe w v u

section Specializations

variable {C : Type u} [Category.{v} C]

private lemma isPrescribedFraction_of_top_path (Z : Center.{w} C)
    (hN : ∀ i : Z.I, Z.N i = ⊤) (X : C)
    {B : LocQuiver (centerMorphismProperty Z)}
    (p : Quiver.Path (⟨X⟩ : LocQuiver (centerMorphismProperty Z)) B) :
    IsPrescribedFraction Z (X := X) (Y := B.obj)
      ((CategoryTheory.Quotient.functor (relations (centerMorphismProperty Z))).map p) := by
  induction p with
  | nil =>
    have hid : (CategoryTheory.Quotient.functor (relations (centerMorphismProperty Z))).map
        (𝟙 (ιPaths (centerMorphismProperty Z) X)) = 𝟙 ((localizationFunctor Z).obj X) :=
      (CategoryTheory.Quotient.functor (relations (centerMorphismProperty Z))).map_id _
    exact hid ▸ isPrescribedFraction_id Z X
  | @cons E₁ E₂ p' e ih =>
    have hcomp :
        (CategoryTheory.Quotient.functor (relations (centerMorphismProperty Z))).map
          (Quiver.Path.cons p' e :
            (Paths.of (LocQuiver (centerMorphismProperty Z))).obj ⟨X⟩ ⟶
              (Paths.of (LocQuiver (centerMorphismProperty Z))).obj E₂) =
        (CategoryTheory.Quotient.functor (relations (centerMorphismProperty Z))).map
            (p' : (Paths.of (LocQuiver (centerMorphismProperty Z))).obj ⟨X⟩ ⟶
              (Paths.of (LocQuiver (centerMorphismProperty Z))).obj E₁) ≫
          (CategoryTheory.Quotient.functor (relations (centerMorphismProperty Z))).map
            ((Paths.of (LocQuiver (centerMorphismProperty Z))).map e) :=
      (CategoryTheory.Quotient.functor (relations (centerMorphismProperty Z))).map_comp
        (p' : (Paths.of (LocQuiver (centerMorphismProperty Z))).obj ⟨X⟩ ⟶
          (Paths.of (LocQuiver (centerMorphismProperty Z))).obj E₁)
        ((Paths.of (LocQuiver (centerMorphismProperty Z))).map e)
    refine hcomp.symm ▸ isPrescribedFraction_comp Z (Y := E₁.obj) ih ?_
    rcases E₁ with ⟨E₁⟩
    rcases E₂ with ⟨E₂⟩
    rcases e with a | ⟨d, i, hi⟩
    · exact isPrescribedFraction_of_hom Z a
    · cases hi
      have hmem : Z.N i (𝟙 (Z.cod i)) := by
        rw [hN i]
        trivial
      have helem := isPrescribedFraction_elementary Z i (𝟙 (Z.cod i)) hmem
      have hrewrite : (localizationFunctor Z).map (𝟙 (Z.cod i)) ≫
          wInv (Z.mor i) (centerMorphismProperty_mor Z i) =
          (CategoryTheory.Quotient.functor (relations (centerMorphismProperty Z))).map
            ((Paths.of (LocQuiver (centerMorphismProperty Z))).map
              (Sum.inr ⟨Z.mor i, i, rfl⟩)) := by
        rw [(localizationFunctor Z).map_id, id_comp]
        rfl
      exact hrewrite ▸ helem

/-- When `Z.N i = ⊤` for every `i : Z.I`, every morphism in `CenterLocalization Z` is a
prescribed fraction. -/
theorem isPrescribedFraction_of_top (Z : Center.{w} C) (hN : ∀ i : Z.I, Z.N i = ⊤)
    {X Y : C} (g : (localizationFunctor Z).obj X ⟶ (localizationFunctor Z).obj Y) :
    IsPrescribedFraction Z g := by
  obtain ⟨p, hp⟩ := (CategoryTheory.Quotient.functor
    (relations (centerMorphismProperty Z))).map_surjective
      (X := ιPaths (centerMorphismProperty Z) X)
      (Y := ιPaths (centerMorphismProperty Z) Y) g
  exact hp ▸ isPrescribedFraction_of_top_path Z hN X p

/-- **Specialization to localization ($N_i = \top$)**: when every sieve `Z.N i` is maximal (`⊤`),
the faithful inclusion `dilatationToLocalization Z : Dilatation Z ⥤ CenterLocalization Z` induces
an equivalence of categories `Dilatation Z ≌ CenterLocalization Z`. -/
noncomputable def dilatationTopEquiv (Z : Center.{w} C) (hN : ∀ i : Z.I, Z.N i = ⊤) :
    Dilatation Z ≌ CenterLocalization Z :=
  have : (dilatationToLocalization Z).Full :=
    { map_surjective := fun {X Y} g =>
        ⟨⟨g, isPrescribedFraction_of_top Z hN g⟩, rfl⟩ }
  have : (dilatationToLocalization Z).EssSurj :=
    { mem_essImage := fun X => ⟨⟨X.as.obj⟩, ⟨Iso.refl _⟩⟩ }
  have : (dilatationToLocalization Z).IsEquivalence := {}
  (dilatationToLocalization Z).asEquivalence

/-- When `Z.N i = ⊥` for every `i : Z.I`, every prescribed fraction lies in the image of
`localizationFunctor Z`. -/
theorem exists_hom_of_isPrescribedFraction_bot (Z : Center.{w} C) (hN : ∀ i : Z.I, Z.N i = ⊥)
    {X Y : C} {g : (localizationFunctor Z).obj X ⟶ (localizationFunctor Z).obj Y}
    (hg : IsPrescribedFraction Z g) :
    ∃ a : X ⟶ Y, (localizationFunctor Z).map a = g := by
  refine isPrescribedFraction_induction Z
    (P := fun {A B} h => ∃ a : A ⟶ B, (localizationFunctor Z).map a = h)
    (fun a => ⟨a, rfl⟩)
    (fun i {A} _ hn => by
      rw [hN i] at hn
      exact False.elim hn)
    (fun ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ => ⟨a₁ ≫ a₂, by simp [ha₁, ha₂]⟩)
    hg

/-- **Specialization to $\calC$ ($N_i = \bot$)**: when every sieve `Z.N i` is empty (`⊥`) and
`localizationFunctor Z` is faithful, `dilatationFunctor Z : C ⥤ Dilatation Z` induces an
equivalence of categories `C ≌ Dilatation Z`. -/
noncomputable def dilatationBotEquiv (Z : Center.{w} C) (hN : ∀ i : Z.I, Z.N i = ⊥)
    [hfaith : (localizationFunctor Z).Faithful] :
    C ≌ Dilatation Z :=
  have : (dilatationFunctor Z).Faithful :=
    { map_injective := fun h => hfaith.map_injective (congrArg Subtype.val h) }
  have : (dilatationFunctor Z).Full :=
    { map_surjective := fun {X Y} f => by
        obtain ⟨a, ha⟩ := exists_hom_of_isPrescribedFraction_bot Z hN f.2
        exact ⟨a, Dilatation.hom_ext ha⟩ }
  have : (dilatationFunctor Z).EssSurj :=
    { mem_essImage := fun X => ⟨X.obj, ⟨Iso.refl _⟩⟩ }
  have : (dilatationFunctor Z).IsEquivalence := {}
  (dilatationFunctor Z).asEquivalence

end Specializations

section NonDegenerateWitness

/-- The nontrivial proper sieve on `2 : Fin 3` consisting of all morphisms `X ⟶ 2` with `X ≤ 1`
(i.e., `0 ⟶ 2` and `1 ⟶ 2`, excluding `𝟙 (2 : Fin 3)`). -/
def triangleSieve : Sieve (2 : Fin 3) where
  arrows {X} _ := X ≤ 1
  downward_closed hY g := le_trans (leOfHom g) hY

/-- A concrete center on `Fin 3` (`0 → 1 → 2`) with single denominator `d : 1 ⟶ 2` and
numerator sieve `triangleSieve`. -/
def triangleCenter : Center.{0} (Fin 3) where
  I := Unit
  dom _ := 1
  cod _ := 2
  mor _ := homOfLE (by decide : (1 : Fin 3) ≤ 2)
  N _ := triangleSieve

/-- The morphism `0 ⟶ 2` belongs to `triangleCenter.N ()`, whereas `𝟙 (2 : Fin 3)` does not. -/
theorem triangleCenter_mem_zero_two :
    triangleCenter.N () (homOfLE (by decide : (0 : Fin 3) ≤ 2)) := by
  dsimp only [triangleCenter, triangleSieve]
  decide

theorem triangleCenter_not_mem_id_two :
    ¬ triangleCenter.N () (𝟙 (2 : Fin 3)) := by
  dsimp only [triangleCenter, triangleSieve]
  decide

/-- For any morphism property `W` on `Fin 3`, the localization functor `Fin 3 ⥤ W.Localization`
is faithful because `Fin 3` is a thin poset category. -/
local instance instFaithfulLocalizationFinThree (W : MorphismProperty (Fin 3)) :
    W.Q.Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- **Joint non-vacuity witness for Theorem 5.9 (`dilatation_universal_property`)**:
for `triangleCenter` on `C = Fin 3` and `F = 𝟭 (Fin 3)`, both hypotheses of Theorem 5.9
(`Σ`-regularity and `S^D_{F(N_i)} ≤ S^D_{F(d_i)}`) hold, yielding the unique lifted functor
`F' : Dilatation triangleCenter ⥤ Fin 3`. -/
theorem triangleCenter_universal_witness :
    ∃! F' : Dilatation triangleCenter ⥤ Fin 3,
      dilatationFunctor triangleCenter ⋙ F' = 𝟭 (Fin 3) := by
  refine dilatation_universal_property triangleCenter (𝟭 (Fin 3)) (fun () => ?_)
  rw [isSieveBoundedBy_iff]
  intro X n hn
  have hx : X ≤ 1 := hn
  exact ⟨homOfLE hx, Subsingleton.elim _ _⟩

/-- Unlike `CenterLocalization triangleCenter` (which inverts `d : 1 ⟶ 2`),
`Dilatation triangleCenter` has no morphism `⟨2⟩ ⟶ ⟨1⟩`, proving that the dilatation is
strictly intermediate between `Fin 3` and its localization. -/
theorem triangleCenter_no_hom_two_one :
    IsEmpty ((⟨2⟩ : Dilatation triangleCenter) ⟶ ⟨1⟩) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨F, hX, hY, _⟩ := f.2
  by_cases hk0 : F.k = 0
  · have hle : (2 : Fin 3) ≤ 1 :=
      leOfHom (eqToHom hX.symm ≫ eqToHom (congrArg F.Xs hk0.symm) ≫ F.a ≫ eqToHom hY)
    revert hle
    decide
  · have hpos : 0 < F.k := Nat.pos_of_ne_zero hk0
    have hmem : triangleCenter.N (F.i ⟨0, hpos⟩) (F.n ⟨0, hpos⟩) := F.nInN ⟨0, hpos⟩
    dsimp only [triangleCenter, triangleSieve] at hmem
    have h0 : F.Xs 0 = 2 := hX
    have hn_dom : (2 : Fin 3) ≤ 1 := by
      rwa [h0] at hmem
    revert hn_dom
    decide

end NonDegenerateWitness

end Papers.arxiv_2606_03835
