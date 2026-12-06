module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili, "The factorization
   system of a radical on a homological category", arXiv:2607.23105,
   https://arxiv.org/abs/2607.23105. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.RegularCategory.NormalSubobject
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Core Definitions for Radicals and Factorizations on Homological Categories

This module defines the fundamental categorical structures used throughout the formalization of
Dali Zangurashvili's paper *The factorization system of a radical on a homological category*
(`arXiv:2607.23105`):

1. Canonical inclusions `leftIncl` and `rightIncl` into a binary product in a category with zero
   morphisms and binary products.
2. The induced slice right adjoint `sliceRightAdjoint` and slice adjunction `sliceAdjunction`
   associated to an adjunction `I ⊣ H` on a category with pullbacks, together with
   semi-left-exactness (`IsSemiLeftExact`) and trivial coverings (`IsTrivialCovering`).
3. Radicals (`HomologicalRadical`) and idempotent radicals (`HomologicalRadical.IsIdempotent`) on
   a homological category `C`, together with the reflective full subcategory
   `HomologicalRadical.TorsionFree` of `R`-torsion-free objects and its reflector adjunction
   `HomologicalRadical.adj`.

## Main declarations
- `Papers.arxiv_2607_23105.leftIncl`, `Papers.arxiv_2607_23105.rightIncl`
- `Papers.arxiv_2607_23105.sliceRightAdjoint`, `Papers.arxiv_2607_23105.sliceAdjunction`
- `Papers.arxiv_2607_23105.IsSemiLeftExact`, `Papers.arxiv_2607_23105.IsTrivialCovering`
- `Papers.arxiv_2607_23105.HomologicalRadical`,
  `Papers.arxiv_2607_23105.HomologicalRadical.IsIdempotent`,
  `Papers.arxiv_2607_23105.HomologicalRadical.TorsionFree`,
  `Papers.arxiv_2607_23105.HomologicalRadical.reflector`,
  `Papers.arxiv_2607_23105.HomologicalRadical.adj`,
  `Papers.arxiv_2607_23105.HomologicalRadical.reflective`

## Source correspondence
- `Factorization_system.tex` Section 2 (lines 150, 170--190, 217)
- `Factorization_system.tex` Section 4 (lines 370--373, 441)

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2607_23105

open CategoryTheory CategoryTheory.Limits

section ProductInclusions

universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryProducts C]

/-- The canonical left inclusion `l_A = ⟨𝟙 A, 0⟩ : A ⟶ A ⨯ B` into a binary product in a
category with zero morphisms. -/
@[nolint defsWithUnderscore]
noncomputable def leftIncl (A B : C) : A ⟶ A ⨯ B :=
  prod.lift (𝟙 A) 0

/-- The canonical right inclusion `r_B = ⟨0, 𝟙 B⟩ : B ⟶ A ⨯ B` into a binary product in a
category with zero morphisms. -/
@[nolint defsWithUnderscore]
noncomputable def rightIncl (A B : C) : B ⟶ A ⨯ B :=
  prod.lift 0 (𝟙 B)

lemma leftIncl_def (A B : C) : leftIncl A B = prod.lift (𝟙 A) 0 := by rfl

lemma rightIncl_def (A B : C) : rightIncl A B = prod.lift 0 (𝟙 B) := by rfl

@[simp]
lemma leftIncl_fst (A B : C) : leftIncl A B ≫ prod.fst = 𝟙 A := by
  simp [leftIncl]

@[simp]
lemma leftIncl_snd (A B : C) : leftIncl A B ≫ prod.snd = 0 := by
  simp [leftIncl]

@[simp]
lemma rightIncl_fst (A B : C) : rightIncl A B ≫ prod.fst = 0 := by
  simp [rightIncl]

@[simp]
lemma rightIncl_snd (A B : C) : rightIncl A B ≫ prod.snd = 𝟙 B := by
  simp [rightIncl]

/-- The canonical left inclusion `leftIncl A B` is a split monomorphism, hence a monomorphism. -/
lemma mono_leftIncl (A B : C) : Mono (leftIncl A B) := by
  have h : SplitMono (leftIncl A B) := ⟨prod.fst, leftIncl_fst A B⟩
  exact h.mono

/-- The canonical right inclusion `rightIncl A B` is a split monomorphism, hence a monomorphism. -/
lemma mono_rightIncl (A B : C) : Mono (rightIncl A B) := by
  have h : SplitMono (rightIncl A B) := ⟨prod.snd, rightIncl_snd A B⟩
  exact h.mono

end ProductInclusions

section AdjunctionSlices

universe v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {I : C ⥤ D} {H : D ⥤ C}

/-- For an adjunction `adj : I ⊣ H` on a category `C` with pullbacks and an object `X : C`,
the induced right adjoint `H^X : Over (I.obj X) ⥤ Over X` sending `g : Y ⟶ I.obj X` to the
pullback of `H.map g` along `adj.unit.app X`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev sliceRightAdjoint [HasPullbacks C] (adj : I ⊣ H) (X : C) :
    Over (I.obj X) ⥤ Over X :=
  Over.post H ⋙ Over.pullback (adj.unit.app X)

/-- The induced adjunction `I^X ⊣ H^X` between slice categories `Over X` and `Over (I.obj X)`. -/
@[nolint defsWithUnderscore]
noncomputable def sliceAdjunction [HasPullbacks C] (adj : I ⊣ H) (X : C) :
    Over.post (X := X) I ⊣ sliceRightAdjoint adj X :=
  Over.postAdjunctionLeft adj

lemma sliceAdjunction_def [HasPullbacks C] (adj : I ⊣ H) (X : C) :
    sliceAdjunction adj X = Over.postAdjunctionLeft adj := by rfl

/-- An adjunction `adj : I ⊣ H` (typically a reflection) is *semi-left-exact* in the sense of
Cassidy, Hébert, and Kelly if for every `C₀ : C`, every morphism `f : X ⟶ I.obj C₀` in `D`, and
every pullback square of `H.map f` along `adj.unit.app C₀` with top projection `g : A ⟶ H.obj X`,
the morphism `I.map g` is an isomorphism. -/
@[nolint defsWithUnderscore]
def IsSemiLeftExact (adj : I ⊣ H) : Prop :=
  ∀ ⦃C₀ : C⦄ ⦃X : D⦄ ⦃A : C⦄ ⦃f : X ⟶ I.obj C₀⦄ ⦃f' : A ⟶ C₀⦄ ⦃g : A ⟶ H.obj X⦄,
    IsPullback f' g (adj.unit.app C₀) (H.map f) → IsIso (I.map g)

@[simp]
lemma isSemiLeftExact_iff (adj : I ⊣ H) :
    IsSemiLeftExact adj ↔
      ∀ ⦃C₀ : C⦄ ⦃X : D⦄ ⦃A : C⦄ ⦃f : X ⟶ I.obj C₀⦄ ⦃f' : A ⟶ C₀⦄ ⦃g : A ⟶ H.obj X⦄,
        IsPullback f' g (adj.unit.app C₀) (H.map f) → IsIso (I.map g) := by
  rfl

/-- A morphism `f : A ⟶ B` in `C` is a *trivial covering* with respect to an adjunction
`adj : I ⊣ H` (in the sense of Janelidze's Galois theory) if the naturality square of the unit
`adj.unit` at `f` is a pullback square. -/
@[nolint defsWithUnderscore]
def IsTrivialCovering (adj : I ⊣ H) {A B : C} (f : A ⟶ B) : Prop :=
  IsPullback f (adj.unit.app A) (adj.unit.app B) (H.map (I.map f))

@[simp]
lemma isTrivialCovering_iff (adj : I ⊣ H) {A B : C} (f : A ⟶ B) :
    IsTrivialCovering adj f ↔
      IsPullback f (adj.unit.app A) (adj.unit.app B) (H.map (I.map f)) := by
  rfl

end AdjunctionSlices

section HomologicalRadicals

universe v u

/-- A *radical* on a homological category `C` is an endofunctor `R : C ⥤ C` together with a
natural transformation `μ : R ⟶ 𝟭 C` such that every component `μ.app X` is a normal monomorphism
and `R` vanishes on every cokernel of `μ.app X`. -/
@[ext]
structure HomologicalRadical (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    (hC : IsHomological C) where
  /-- The underlying radical endofunctor. -/
  R : C ⥤ C
  /-- The natural inclusion `μ : R ⟶ 𝟭 C`. -/
  μ : R ⟶ 𝟭 C
  /-- Every component `μ.app X` is a normal monomorphism. -/
  isNormalMono_μ : ∀ X : C, IsNormalMono (μ.app X)
  /-- `R` vanishes on every cokernel of `μ.app X`. -/
  isZero_R_of_isCokernel :
    ∀ {X Q : C} {q : X ⟶ Q} {w : μ.app X ≫ q = 0},
      IsColimit (CokernelCofork.ofπ q w) → IsZero (R.obj Q)

namespace HomologicalRadical

attribute [nolint defsWithUnderscore] R μ

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {hC : IsHomological C} (rad : HomologicalRadical C hC)

/-- Every component `rad.μ.app X` is a monomorphism. -/
lemma mono_μ (X : C) : Mono (rad.μ.app X) :=
  (rad.isNormalMono_μ X).mono

/-- Every component `rad.μ.app X` admits a cokernel in the homological category `C`. -/
lemma hasCokernel_μ (X : C) : HasCokernel (rad.μ.app X) := by
  have := hC.regular
  exact ((rad.isNormalMono_μ X).hasCokernel_and_isShortExact hC.isProtomodular).choose

/-- The chosen quotient object `X / R(X)` given by the cokernel of `rad.μ.app X`. -/
@[expose, nolint defsWithUnderscore] noncomputable def quotObj (X : C) : C :=
  let _ := rad.hasCokernel_μ X
  cokernel (rad.μ.app X)

/-- The canonical cokernel projection `η_X : X ⟶ X / R(X)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def quotPi (X : C) : X ⟶ rad.quotObj X :=
  let _ := rad.hasCokernel_μ X
  cokernel.π (rad.μ.app X)

@[simp]
lemma μ_comp_quotPi (X : C) : rad.μ.app X ≫ rad.quotPi X = 0 := by
  have := rad.hasCokernel_μ X
  exact cokernel.condition (rad.μ.app X)

/-- The sequence `0 → R(X) → X → X / R(X) → 0` is short exact. -/
lemma isShortExact_μ_quotPi (X : C) : IsShortExact (rad.μ.app X) (rad.quotPi X) := by
  have := hC.regular
  exact ((rad.isNormalMono_μ X).hasCokernel_and_isShortExact hC.isProtomodular).choose_spec

/-- The canonical projection `quotPi X : X ⟶ X / R(X)` is a regular epimorphism. -/
lemma isRegularEpi_quotPi (X : C) : IsRegularEpi (rad.quotPi X) :=
  (rad.isShortExact_μ_quotPi X).isRegularEpi_f

/-- The canonical projection `quotPi X` exhibits `quotObj X` as a cokernel of `rad.μ.app X`. -/
@[nolint defsWithUnderscore]
noncomputable def isColimitQuotPi (X : C) :
    IsColimit (CokernelCofork.ofπ (rad.quotPi X) (rad.μ_comp_quotPi X)) := by
  have := rad.hasCokernel_μ X
  exact cokernelIsCokernel (rad.μ.app X)

/-- The component `rad.μ.app X` is the kernel of `rad.quotPi X`. -/
@[nolint defsWithUnderscore]
noncomputable def isLimitMuQuotPi (X : C) :
    IsLimit (KernelFork.ofι (rad.μ.app X) (rad.μ_comp_quotPi X)) :=
  (rad.isShortExact_μ_quotPi X).isLimitKernelFork

/-- The radical vanishes on every quotient `X / R(X)`. -/
lemma isZero_R_quotObj (X : C) : IsZero (rad.R.obj (rad.quotObj X)) :=
  rad.isZero_R_of_isCokernel (rad.isColimitQuotPi X)

/-- The property of objects `X` that are `R`-torsion-free, i.e., satisfy `IsZero (rad.R.obj X)`. -/
@[expose, nolint defsWithUnderscore] def torsionFree : ObjectProperty C :=
  fun X ↦ IsZero (rad.R.obj X)

@[simp]
lemma torsionFree_iff (X : C) : rad.torsionFree X ↔ IsZero (rad.R.obj X) := Iff.rfl

/-- The full subcategory `𝒳` of `R`-torsion-free objects of `C`. -/
@[nolint defsWithUnderscore]
abbrev TorsionFree : Type u := rad.torsionFree.FullSubcategory

/-- The full inclusion functor `H : 𝒳 ⥤ C` of `R`-torsion-free objects. -/
@[nolint defsWithUnderscore]
abbrev incl : rad.TorsionFree ⥤ C := rad.torsionFree.ι

lemma incl_full : rad.incl.Full := by
  change rad.torsionFree.ι.Full
  infer_instance

lemma incl_faithful : rad.incl.Faithful := by
  change rad.torsionFree.ι.Faithful
  infer_instance

/-- Every morphism `f : X ⟶ Y` into an `R`-torsion-free object `Y` annihilates `rad.μ.app X`. -/
lemma μ_comp_eq_zero_of_isZero_R {X Y : C} (hY : IsZero (rad.R.obj Y)) (f : X ⟶ Y) :
    rad.μ.app X ≫ f = 0 := by
  have hnat := rad.μ.naturality f
  dsimp at hnat
  rw [← hnat]
  have hzero : rad.R.map f = 0 := hY.eq_of_tgt _ 0
  simp [hzero]

/-- The unique descent of a morphism `f : X ⟶ Y` (with `Y` torsion-free) along
`rad.quotPi X : X ⟶ X / R(X)`. -/
@[nolint defsWithUnderscore]
noncomputable def quotDesc {X Y : C} (hY : IsZero (rad.R.obj Y)) (f : X ⟶ Y) :
    rad.quotObj X ⟶ Y :=
  (rad.isColimitQuotPi X).desc (CokernelCofork.ofπ f (rad.μ_comp_eq_zero_of_isZero_R hY f))

@[simp]
lemma quotPi_comp_quotDesc {X Y : C} (hY : IsZero (rad.R.obj Y)) (f : X ⟶ Y) :
    rad.quotPi X ≫ rad.quotDesc hY f = f :=
  (rad.isColimitQuotPi X).fac (CokernelCofork.ofπ f (rad.μ_comp_eq_zero_of_isZero_R hY f))
    WalkingParallelPair.one

lemma quotDesc_unique {X Y : C} (hY : IsZero (rad.R.obj Y)) (f : X ⟶ Y)
    (g : rad.quotObj X ⟶ Y) (hg : rad.quotPi X ≫ g = f) : g = rad.quotDesc hY f := by
  have : Epi (rad.quotPi X) := (rad.isShortExact_μ_quotPi X).epi_f
  rw [← cancel_epi (rad.quotPi X), hg, quotPi_comp_quotDesc]

/-- The reflector functor `I : C ⥤ 𝒳` sending `X` to `X / R(X)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def reflector : C ⥤ rad.TorsionFree where
  obj X := ⟨rad.quotObj X, (rad.torsionFree_iff _).mpr (rad.isZero_R_quotObj X)⟩
  map {X Y} f :=
    ObjectProperty.homMk (rad.quotDesc (rad.isZero_R_quotObj Y) (f ≫ rad.quotPi Y))
  map_id X := by
    apply ObjectProperty.hom_ext
    dsimp
    symm
    apply rad.quotDesc_unique
    simp
  map_comp {X Y Z} f g := by
    apply ObjectProperty.hom_ext
    dsimp
    symm
    apply rad.quotDesc_unique
    rw [← Category.assoc, quotPi_comp_quotDesc, Category.assoc, quotPi_comp_quotDesc,
      Category.assoc]

@[simp]
lemma reflector_obj_obj (X : C) : (rad.reflector.obj X).obj = rad.quotObj X := rfl

@[simp]
lemma quotPi_comp_reflector_map {X Y : C} (f : X ⟶ Y) :
    rad.quotPi X ≫ (rad.reflector.map f).hom = f ≫ rad.quotPi Y :=
  rad.quotPi_comp_quotDesc (rad.isZero_R_quotObj Y) (f ≫ rad.quotPi Y)

/-- The reflection adjunction `I ⊣ H` between `C` and the full subcategory `𝒳` of
`R`-torsion-free objects. -/
@[nolint defsWithUnderscore]
noncomputable def adj : rad.reflector ⊣ rad.incl :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun u := rad.quotPi X ≫ u.hom
          invFun f := ObjectProperty.homMk (rad.quotDesc ((rad.torsionFree_iff _).mp Y.property) f)
          left_inv u := by
            apply ObjectProperty.hom_ext
            dsimp
            symm
            exact rad.quotDesc_unique ((rad.torsionFree_iff _).mp Y.property)
              (rad.quotPi X ≫ u.hom) u.hom rfl
          right_inv f := rad.quotPi_comp_quotDesc ((rad.torsionFree_iff _).mp Y.property) f }
      homEquiv_naturality_left_symm {X' X Y} f g := by
        apply ObjectProperty.hom_ext
        let rf : rad.quotObj X' ⟶ rad.quotObj X := (rad.reflector.map f).hom
        let qg : rad.quotObj X ⟶ Y.obj := rad.quotDesc ((rad.torsionFree_iff _).mp Y.property) g
        change rad.quotDesc ((rad.torsionFree_iff _).mp Y.property) (f ≫ g) = rf ≫ qg
        symm
        apply rad.quotDesc_unique ((rad.torsionFree_iff _).mp Y.property)
        have hrf : rad.quotPi X' ≫ rf = f ≫ rad.quotPi X := rad.quotPi_comp_reflector_map f
        have hqg : rad.quotPi X ≫ qg = g := rad.quotPi_comp_quotDesc _ g
        rw [← Category.assoc, hrf, Category.assoc, hqg]
      homEquiv_naturality_right {X Y Y'} f g := by
        let fh : rad.quotObj X ⟶ Y.obj := f.hom
        change rad.quotPi X ≫ (fh ≫ g.hom) = (rad.quotPi X ≫ fh) ≫ g.hom
        rw [Category.assoc] }

@[simp]
lemma adj_unit_app (X : C) : rad.adj.unit.app X = rad.quotPi X := by
  change rad.quotPi X ≫ (𝟙 (rad.quotObj X)) = rad.quotPi X
  simp

lemma adj_homEquiv_apply {X : C} {Y : rad.TorsionFree} (u : rad.reflector.obj X ⟶ Y) :
    rad.adj.homEquiv X Y u = rad.quotPi X ≫ u.hom := by
  simp [adj]

lemma adj_homEquiv_symm_apply {X : C} {Y : rad.TorsionFree} (f : X ⟶ Y.obj) :
    ((rad.adj.homEquiv X Y).symm f).hom =
      rad.quotDesc ((rad.torsionFree_iff _).mp Y.property) f := by
  simp [adj]
  rfl

/-- The full subcategory `𝒳` of `R`-torsion-free objects is reflective in `C`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
noncomputable def reflective : Reflective rad.incl where
  L := rad.reflector
  adj := rad.adj
  map_surjective := rad.incl_full.map_surjective
  map_injective h := rad.incl_faithful.map_injective h

@[simp]
lemma reflective_L : rad.reflective.L = rad.reflector := rfl

@[simp]
lemma reflective_adj : rad.reflective.adj = rad.adj := rfl

/-- For any radical `(R, μ)`, naturality of `μ` and monomorphicity of `μ_X` force
`R(μ_X) = μ_{R(X)}`. -/
lemma R_map_μ_eq_μ_app_R (X : C) : rad.R.map (rad.μ.app X) = rad.μ.app (rad.R.obj X) := by
  have : Mono (rad.μ.app X) := rad.mono_μ X
  rw [← cancel_mono (rad.μ.app X)]
  have h := rad.μ.naturality (rad.μ.app X)
  dsimp at h
  exact h

/-- A radical `(R, μ)` is *idempotent* if `R(μ_X)` is an isomorphism for every object `X`. -/
@[nolint defsWithUnderscore]
def IsIdempotent : Prop :=
  ∀ X : C, IsIso (rad.R.map (rad.μ.app X))

@[simp]
lemma isIdempotent_iff : rad.IsIdempotent ↔ ∀ X : C, IsIso (rad.R.map (rad.μ.app X)) := by
  rfl

/-- Equivalently, a radical `(R, μ)` is idempotent if and only if `μ_{R(X)}` is an isomorphism
for every object `X`. -/
lemma isIdempotent_iff_isIso_μ_R :
    rad.IsIdempotent ↔ ∀ X : C, IsIso (rad.μ.app (rad.R.obj X)) := by
  simp only [isIdempotent_iff, R_map_μ_eq_μ_app_R]

end HomologicalRadical

end HomologicalRadicals

end Papers.arxiv_2607_23105
