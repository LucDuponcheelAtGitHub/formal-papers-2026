module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrey Mikhovich, "Continuous Comparison of Free Simplicial Prounipotent and Pro-p Resolutions",
arXiv:2609.21513 (v2), https://arxiv.org/abs/2609.21513. Original paper copyright (c) 2026 Andrey
Mikhovich, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2609_21513.FreeSimplicial

/-!
# Simplicial Cylinder and Relative Freeness

This module formalizes the simplicial cylinder construction (Equation (5)) and its
relative freeness property (Lemma 4.1) from Section 4 of `arXiv:2609.21513v2`:

* The simplicial cylinder `C(X)_n = ∐_{τ : [n] → [1]} X_n` (Equation (5)), its endpoint
  inclusions `i_0, i_1 : X ⟶ C(X)`, degreewise binary coproduct `X ⨿ Y`, endpoint inclusion
  `X ⨿ X ⟶ C(X)`, folding map `C(X) ⟶ X`, and induced augmentation `cylinderAug`.
* Lemma 4.1 (`cylinderRelativeFreeExtension`): for any based free simplicial
  object `X`, the endpoint inclusion `X ⨿ X ⟶ C(X)` is a relative free extension, proved via the
  unique block-collapsing epi-mono factorization of pairs `(σ, τ) : [n] → [m] × [1]`.

## Main definitions

* `Papers.arxiv_2609_21513.CylinderIdx`, `Papers.arxiv_2609_21513.constZeroHom`,
  `Papers.arxiv_2609_21513.constOneHom`, and `Papers.arxiv_2609_21513.cylinderObj`: the
  simplicial cylinder `C(X)` (Equation (5)).
* `Papers.arxiv_2609_21513.cylinderInl`, `Papers.arxiv_2609_21513.cylinderInr`,
  `Papers.arxiv_2609_21513.coprodSimplicial`, `Papers.arxiv_2609_21513.coprodSimplicialInl`,
  `Papers.arxiv_2609_21513.coprodSimplicialInr`, `Papers.arxiv_2609_21513.coprodSimplicialDesc`,
  `Papers.arxiv_2609_21513.cylinderEndpoints`, `Papers.arxiv_2609_21513.cylinderFold`, and
  `Papers.arxiv_2609_21513.cylinderAug`.
* `Papers.arxiv_2609_21513.CylinderRelGen`, `Papers.arxiv_2609_21513.PairFactor`, and
  `Papers.arxiv_2609_21513.factorPair`: nondegenerate relative generators of `X ⨿ X ⟶ C(X)` and
  block-collapsing epi-mono factorization.
* `Papers.arxiv_2609_21513.cylinderBasisEquiv`, `Papers.arxiv_2609_21513.finCoprodCongr`, and
  `Papers.arxiv_2609_21513.cylinderRelBasisIso`.

## Main results

* `Papers.arxiv_2609_21513.cylinderRelativeFreeExtension`: `X ⨿ X ⟶ C(X)` is a relative
  free extension when `X` is based free (Lemma 4.1).

## Source correspondence

* `Continuous_Comparison_revised4.tex` (`arXiv:2609.21513v2`):
  - Section 4 (Equation (5), Lemma 4.1):
    `cylinderObj`, `cylinderInl`, `cylinderInr`, `cylinderEndpoints`, `cylinderFold`,
    `cylinderAug`, `CylinderRelGen`, `factorPair`, `cylinderBasisEquiv`, `cylinderRelBasisIso`,
    `cylinderRelativeFreeExtension`.
-/

public section

open CategoryTheory Simplicial Opposite

namespace Papers.arxiv_2609_21513

universe u v w

section Cylinder

variable {C : Type u} [Category.{v, u} C] (CStr : ContinuousResolutionCat C)

/-- The finite indexing type `Hom_Δ([n], [1])` (of cardinality `n + 2`) for the cylinder
`C(X)_n = ∐_{τ : [n] → [1]} X_n` (Equation (5)). -/
@[ext]
structure CylinderIdx (n : ℕ) : Type u where
  /-- The underlying order-preserving map `[n] → [1]`. -/
  down : ⦋n⦌ ⟶ ⦋1⦌

instance instFiniteCylinderIdx (n : ℕ) : Finite (CylinderIdx.{u} n) :=
  Finite.of_injective CylinderIdx.down fun _ _ h ↦ CylinderIdx.ext h

/-- The constant simplicial map `[n] → [1]` taking value `0`. -/
@[expose]
def constZeroHom (n : ℕ) : ⦋n⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.const ⦋n⦌ ⦋1⦌ 0

/-- The constant simplicial map `[n] → [1]` taking value `1`. -/
@[expose]
def constOneHom (n : ℕ) : ⦋n⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.const ⦋n⦌ ⦋1⦌ 1

@[simp]
lemma constZeroHom_apply (n : ℕ) (i : Fin (n + 1)) : (constZeroHom n).toOrderHom i = 0 := rfl

@[simp]
lemma constOneHom_apply (n : ℕ) (i : Fin (n + 1)) : (constOneHom n).toOrderHom i = 1 := rfl

@[simp]
lemma comp_constZeroHom {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    θ ≫ constZeroHom n = constZeroHom m := by
  apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro i; rfl

@[simp]
lemma comp_constOneHom {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    θ ≫ constOneHom n = constOneHom m := by
  apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro i; rfl

/-- The simplicial cylinder `C(X)_n = ∐_{τ : [n] → [1]} X_n` (Equation (5)), where
`C(X)(θ)` maps the `τ`-summand via `X(θ)` into the `(τ ∘ θ)`-summand. -/
abbrev cylinderObj (X : SimplicialObject C) : SimplicialObject C where
  obj n := CStr.finCoprodObj (fun _ : CylinderIdx n.unop.len ↦ X.obj n)
  map {m n} f :=
    CStr.finCoprodDesc fun τ : CylinderIdx m.unop.len ↦
      X.map f ≫
        CStr.finCoprodι (fun _ : CylinderIdx n.unop.len ↦ X.obj n)
          (CylinderIdx.mk (f.unop ≫ τ.down))
  map_id n := CStr.finCoprod_hom_ext fun τ ↦ by
    rw [CStr.finCoprodι_desc, X.map_id, Category.id_comp, Category.comp_id]
    simp
  map_comp {m n k} f g := CStr.finCoprod_hom_ext fun τ ↦ by
    rw [CStr.finCoprodι_desc, ← Category.assoc, CStr.finCoprodι_desc, Category.assoc,
      CStr.finCoprodι_desc, X.map_comp, Category.assoc]
    simp

/-- Left endpoint inclusion `i_0 : X ⟶ C(X)` indexed by the constant map `0 : [n] → [1]`. -/
@[expose]
def cylinderInl (X : SimplicialObject C) : X ⟶ cylinderObj CStr X where
  app n :=
    CStr.finCoprodι (fun _ : CylinderIdx n.unop.len ↦ X.obj n)
      (CylinderIdx.mk (constZeroHom n.unop.len))
  naturality {m n} f := by
    dsimp [cylinderObj]
    rw [CStr.finCoprodι_desc]
    congr 2

/-- Right endpoint inclusion `i_1 : X ⟶ C(X)` indexed by the constant map `1 : [n] → [1]`. -/
@[expose]
def cylinderInr (X : SimplicialObject C) : X ⟶ cylinderObj CStr X where
  app n :=
    CStr.finCoprodι (fun _ : CylinderIdx n.unop.len ↦ X.obj n)
      (CylinderIdx.mk (constOneHom n.unop.len))
  naturality {m n} f := by
    dsimp [cylinderObj]
    rw [CStr.finCoprodι_desc]
    congr 2

/-- Degreewise binary coproduct `X ⨿ Y` of simplicial objects in `C`. -/
abbrev coprodSimplicial (X Y : SimplicialObject C) : SimplicialObject C where
  obj n := CStr.coprodObj (X.obj n) (Y.obj n)
  map {m n} f :=
    CStr.coprodDesc
      (X.map f ≫ CStr.coprodInl (X.obj n) (Y.obj n))
      (Y.map f ≫ CStr.coprodInr (X.obj n) (Y.obj n))
  map_id n := CStr.coprod_hom_ext
    (by rw [CStr.coprodInl_desc, X.map_id, Category.id_comp, Category.comp_id])
    (by rw [CStr.coprodInr_desc, Y.map_id, Category.id_comp, Category.comp_id])
  map_comp {m n k} f g := CStr.coprod_hom_ext
    (by rw [CStr.coprodInl_desc, ← Category.assoc, CStr.coprodInl_desc, Category.assoc,
      CStr.coprodInl_desc, X.map_comp, Category.assoc])
    (by rw [CStr.coprodInr_desc, ← Category.assoc, CStr.coprodInr_desc, Category.assoc,
      CStr.coprodInr_desc, Y.map_comp, Category.assoc])

/-- Left inclusion `X ⟶ coprodSimplicial CStr X Y`. -/
@[expose]
def coprodSimplicialInl (X Y : SimplicialObject C) : X ⟶ coprodSimplicial CStr X Y where
  app n := CStr.coprodInl (X.obj n) (Y.obj n)
  naturality {m n} f := by
    dsimp [coprodSimplicial]
    exact (CStr.coprodInl_desc _ _).symm

/-- Right inclusion `Y ⟶ coprodSimplicial CStr X Y`. -/
@[expose]
def coprodSimplicialInr (X Y : SimplicialObject C) : Y ⟶ coprodSimplicial CStr X Y where
  app n := CStr.coprodInr (X.obj n) (Y.obj n)
  naturality {m n} f := by
    dsimp [coprodSimplicial]
    exact (CStr.coprodInr_desc _ _).symm

/-- Copairing `coprodSimplicial CStr X Y ⟶ Z` of two simplicial morphisms `f : X ⟶ Z` and
`g : Y ⟶ Z`. -/
@[expose]
def coprodSimplicialDesc {X Y Z : SimplicialObject C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    coprodSimplicial CStr X Y ⟶ Z where
  app n := CStr.coprodDesc (f.app n) (g.app n)
  naturality {m n} θ := CStr.coprod_hom_ext
    (calc
      CStr.coprodInl (X.obj m) (Y.obj m) ≫ (coprodSimplicial CStr X Y).map θ ≫
          CStr.coprodDesc (f.app n) (g.app n)
        = (CStr.coprodInl (X.obj m) (Y.obj m) ≫ (coprodSimplicial CStr X Y).map θ) ≫
            CStr.coprodDesc (f.app n) (g.app n) := (Category.assoc _ _ _).symm
      _ = (X.map θ ≫ CStr.coprodInl (X.obj n) (Y.obj n)) ≫
            CStr.coprodDesc (f.app n) (g.app n) := by
          dsimp only [coprodSimplicial]; rw [CStr.coprodInl_desc]
      _ = X.map θ ≫ CStr.coprodInl (X.obj n) (Y.obj n) ≫ CStr.coprodDesc (f.app n) (g.app n) :=
          Category.assoc _ _ _
      _ = X.map θ ≫ f.app n := by rw [CStr.coprodInl_desc]
      _ = f.app m ≫ Z.map θ := f.naturality θ
      _ = (CStr.coprodInl (X.obj m) (Y.obj m) ≫ CStr.coprodDesc (f.app m) (g.app m)) ≫ Z.map θ := by
          rw [CStr.coprodInl_desc]
      _ = CStr.coprodInl (X.obj m) (Y.obj m) ≫ CStr.coprodDesc (f.app m) (g.app m) ≫ Z.map θ :=
          Category.assoc _ _ _)
    (calc
      CStr.coprodInr (X.obj m) (Y.obj m) ≫ (coprodSimplicial CStr X Y).map θ ≫
          CStr.coprodDesc (f.app n) (g.app n)
        = (CStr.coprodInr (X.obj m) (Y.obj m) ≫ (coprodSimplicial CStr X Y).map θ) ≫
            CStr.coprodDesc (f.app n) (g.app n) := (Category.assoc _ _ _).symm
      _ = (Y.map θ ≫ CStr.coprodInr (X.obj n) (Y.obj n)) ≫
            CStr.coprodDesc (f.app n) (g.app n) := by
          dsimp only [coprodSimplicial]; rw [CStr.coprodInr_desc]
      _ = Y.map θ ≫ CStr.coprodInr (X.obj n) (Y.obj n) ≫ CStr.coprodDesc (f.app n) (g.app n) :=
          Category.assoc _ _ _
      _ = Y.map θ ≫ g.app n := by rw [CStr.coprodInr_desc]
      _ = g.app m ≫ Z.map θ := g.naturality θ
      _ = (CStr.coprodInr (X.obj m) (Y.obj m) ≫ CStr.coprodDesc (f.app m) (g.app m)) ≫ Z.map θ := by
          rw [CStr.coprodInr_desc]
      _ = CStr.coprodInr (X.obj m) (Y.obj m) ≫ CStr.coprodDesc (f.app m) (g.app m) ≫ Z.map θ :=
          Category.assoc _ _ _)

@[simp]
lemma coprodSimplicialInl_desc {X Y Z : SimplicialObject C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    coprodSimplicialInl CStr X Y ≫ coprodSimplicialDesc CStr f g = f := by
  ext n; exact CStr.coprodInl_desc _ _

@[simp]
lemma coprodSimplicialInr_desc {X Y Z : SimplicialObject C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    coprodSimplicialInr CStr X Y ≫ coprodSimplicialDesc CStr f g = g := by
  ext n; exact CStr.coprodInr_desc _ _

/-- Endpoint inclusion morphism `(i_0, i_1) : X ⨿ X ⟶ C(X)`. -/
@[expose]
def cylinderEndpoints (X : SimplicialObject C) :
    coprodSimplicial CStr X X ⟶ cylinderObj CStr X :=
  coprodSimplicialDesc CStr (cylinderInl CStr X) (cylinderInr CStr X)

@[simp]
lemma coprodSimplicialInl_comp_cylinderEndpoints (X : SimplicialObject C) :
    coprodSimplicialInl CStr X X ≫ cylinderEndpoints CStr X = cylinderInl CStr X :=
  coprodSimplicialInl_desc _ _ _

@[simp]
lemma coprodSimplicialInr_comp_cylinderEndpoints (X : SimplicialObject C) :
    coprodSimplicialInr CStr X X ≫ cylinderEndpoints CStr X = cylinderInr CStr X :=
  coprodSimplicialInr_desc _ _ _

/-- Folding morphism `C(X) ⟶ X` collapsing all `τ`-summands to `X` via `𝟙 X_n`. -/
@[expose]
def cylinderFold (X : SimplicialObject C) : cylinderObj CStr X ⟶ X where
  app n := CStr.finCoprodDesc fun _ : CylinderIdx n.unop.len ↦ 𝟙 (X.obj n)
  naturality {m n} f := CStr.finCoprod_hom_ext fun τ ↦ by
    dsimp [cylinderObj]
    rw [← Category.assoc, CStr.finCoprodι_desc, Category.assoc, CStr.finCoprodι_desc,
      Category.comp_id, ← Category.assoc, CStr.finCoprodι_desc, Category.id_comp]

@[simp]
lemma cylinderFold_app (X : SimplicialObject C) (n : SimplexCategoryᵒᵖ) :
    (cylinderFold CStr X).app n =
      CStr.finCoprodDesc fun _ : CylinderIdx n.unop.len ↦ 𝟙 (X.obj n) := rfl

@[simp]
lemma cylinderInl_comp_cylinderFold (X : SimplicialObject C) :
    cylinderInl CStr X ≫ cylinderFold CStr X = 𝟙 X := by
  ext n
  exact CStr.finCoprodι_desc (fun _ : CylinderIdx n.unop.len ↦ 𝟙 (X.obj n)) _

@[simp]
lemma cylinderInr_comp_cylinderFold (X : SimplicialObject C) :
    cylinderInr CStr X ≫ cylinderFold CStr X = 𝟙 X := by
  ext n
  exact CStr.finCoprodι_desc (fun _ : CylinderIdx n.unop.len ↦ 𝟙 (X.obj n)) _

/-- Induced augmentation `C(X) ⟶ X.right` on the simplicial cylinder of an augmented simplicial
object `X`. -/
@[expose]
def cylinderAug (X : SimplicialObject.Augmented C) : SimplicialObject.Augmented C where
  left := cylinderObj CStr X.left
  right := X.right
  hom := cylinderFold CStr X.left ≫ X.hom

@[simp]
lemma cylinderAug_left (X : SimplicialObject.Augmented C) :
    (cylinderAug CStr X).left = cylinderObj CStr X.left := rfl

@[simp]
lemma cylinderAug_right (X : SimplicialObject.Augmented C) :
    (cylinderAug CStr X).right = X.right := rfl

@[simp]
lemma cylinderAug_hom (X : SimplicialObject.Augmented C) :
    (cylinderAug CStr X).hom = cylinderFold CStr X.left ≫ X.hom := rfl

end Cylinder

section CylinderRelativeFree

noncomputable section

/-- Nondegenerate relative generators in degree `r` for the cylinder extension `X ⨿ X ⟶ C(X)`:
reduced triples `(m, σ, τ, e)` where `σ : [r] ↠ [m]` and `τ : [r] ↠ [1]` are surjective and
`(σ, τ)` has no common repetition. -/
def CylinderRelGen (S : ℕ → Type u) (r : ℕ) : Type u :=
  { p : Σ (m : ℕ) (_ : SimplexSurj r m) (_ : SimplexSurj r 1), S m //
    ∀ i j : Fin (r + 1),
      p.2.1.1.toOrderHom i = p.2.1.1.toOrderHom j →
      p.2.2.1.1.toOrderHom i = p.2.2.1.1.toOrderHom j → i = j }

/-- Order-preserving pairing map `[n] → [2m + 1]` encoding `(σ, τ) : [n] → [m] × [1]`. -/
def pairHom {n m : ℕ} (σ : ⦋n⦌ ⟶ ⦋m⦌) (τ : ⦋n⦌ ⟶ ⦋1⦌) : ⦋n⦌ ⟶ ⦋2 * m + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun i ↦
        ⟨2 * (σ.toOrderHom i).val + (τ.toOrderHom i).val, by
          have hσ := (σ.toOrderHom i).isLt
          have hτ := (τ.toOrderHom i).isLt
          dsimp only [SimplexCategory.len_mk] at hσ hτ ⊢
          omega⟩
      monotone' := fun i j hij ↦ by
        have hσ : (σ.toOrderHom i).val ≤ (σ.toOrderHom j).val := σ.toOrderHom.monotone hij
        have hτ : (τ.toOrderHom i).val ≤ (τ.toOrderHom j).val := τ.toOrderHom.monotone hij
        have hτj := (τ.toOrderHom j).isLt
        dsimp only [SimplexCategory.len_mk] at hτj
        simp only [Fin.le_iff_val_le_val]
        omega }

private lemma pairHom_eq_iff {n m : ℕ} (σ : ⦋n⦌ ⟶ ⦋m⦌) (τ : ⦋n⦌ ⟶ ⦋1⦌)
    (i j : Fin (n + 1)) :
    (pairHom σ τ).toOrderHom i = (pairHom σ τ).toOrderHom j ↔
      σ.toOrderHom i = σ.toOrderHom j ∧ τ.toOrderHom i = τ.toOrderHom j := by
  have hτi : (τ.toOrderHom i).val < 2 := (τ.toOrderHom i).isLt
  have hτj : (τ.toOrderHom j).val < 2 := (τ.toOrderHom j).isLt
  constructor
  · intro h
    have hv : 2 * (σ.toOrderHom i).val + (τ.toOrderHom i).val =
        2 * (σ.toOrderHom j).val + (τ.toOrderHom j).val := congrArg Fin.val h
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨hσ, hτ⟩
    exact congrArg (fun p : Fin (m + 1) × Fin 2 ↦
      (⟨2 * p.1.val + p.2.val, by have := p.2.isLt; omega⟩ : Fin (2 * m + 1 + 1)))
      ((Prod.mk.injEq _ _ _ _).mpr ⟨hσ, hτ⟩)

private lemma pairHom_injective_iff {r m : ℕ} (σ : ⦋r⦌ ⟶ ⦋m⦌) (τ : ⦋r⦌ ⟶ ⦋1⦌) :
    Function.Injective (pairHom σ τ).toOrderHom ↔
      ∀ i j : Fin (r + 1), σ.toOrderHom i = σ.toOrderHom j →
        τ.toOrderHom i = τ.toOrderHom j → i = j := by
  refine ⟨fun hinj i j hσ hτ ↦ hinj ((pairHom_eq_iff σ τ i j).mpr ⟨hσ, hτ⟩), ?_⟩
  intro h i j hp
  obtain ⟨hσ, hτ⟩ := (pairHom_eq_iff σ τ i j).mp hp
  exact h i j hσ hτ

/-- Reduced block-collapsing factorization `[n] ↠ [r] ↪ [m] × [1]` of a pair `(σ, τ)`. -/
structure PairFactor (n m : ℕ) where
  /-- Reduced simplex dimension `r ≤ n`. -/
  r : ℕ
  /-- Bound `r ≤ n`. -/
  hr : r ≤ n
  /-- Surjective degeneracy/quotient map `[n] ↠ [r]`. -/
  ρ : SimplexSurj n r
  /-- Reduced first component `[r] ↠ [m]`. -/
  σBar : SimplexSurj r m
  /-- Reduced second component `[r] → [1]`. -/
  τBar : ⦋r⦌ ⟶ ⦋1⦌
  /-- Joint injectivity of `(σBar, τBar)` on `[r]`. -/
  hinj : ∀ i j : Fin (r + 1),
    σBar.1.toOrderHom i = σBar.1.toOrderHom j →
    τBar.toOrderHom i = τBar.toOrderHom j → i = j

/-- Auxiliary constructor building a `PairFactor` from an epi-mono factorization of `pairHom`. -/
def factorPairAux {n m r : ℕ} (σ : SimplexSurj n m) (τ : ⦋n⦌ ⟶ ⦋1⦌)
    (ρ : SimplexSurj n r) (ι : SimplexMono r (2 * m + 1))
    (hfac : ρ.1 ≫ ι.1 = pairHom σ.1 τ) : PairFactor n m :=
  let s : Fin (r + 1) → Fin (n + 1) := Function.surjInv ρ.2
  have hs_right : ∀ u : Fin (r + 1), ρ.1.toOrderHom (s u) = u :=
    Function.rightInverse_surjInv ρ.2
  have hs_mono : Monotone s := fun u v huv ↦ by
    by_contra hlt
    push Not at hlt
    have hvu : v ≤ u := by
      have h1 := ρ.1.toOrderHom.monotone (le_of_lt hlt)
      rwa [hs_right v, hs_right u] at h1
    obtain rfl : u = v := le_antisymm huv hvu
    exact lt_irrefl _ hlt
  let σBarHom : ⦋r⦌ ⟶ ⦋m⦌ :=
    SimplexCategory.Hom.mk
      ⟨fun u ↦ σ.1.toOrderHom (s u), fun _ _ h ↦ σ.1.toOrderHom.monotone (hs_mono h)⟩
  let τBar : ⦋r⦌ ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk
      ⟨fun u ↦ τ.toOrderHom (s u), fun _ _ h ↦ τ.toOrderHom.monotone (hs_mono h)⟩
  have hfac_pt : ∀ i : Fin (n + 1),
      ι.1.toOrderHom (ρ.1.toOrderHom i) = (pairHom σ.1 τ).toOrderHom i :=
    fun i ↦ DFunLike.congr_fun (congrArg SimplexCategory.Hom.toOrderHom hfac) i
  have hcomp_eq : ∀ i : Fin (n + 1),
      σ.1.toOrderHom (s (ρ.1.toOrderHom i)) = σ.1.toOrderHom i ∧
      τ.toOrderHom (s (ρ.1.toOrderHom i)) = τ.toOrderHom i := by
    intro i
    apply (pairHom_eq_iff σ.1 τ _ i).mp
    rw [← hfac_pt (s (ρ.1.toOrderHom i)), ← hfac_pt i, hs_right]
  have hσBar_surj : Function.Surjective σBarHom.toOrderHom := by
    intro y
    obtain ⟨i, hi⟩ := σ.2 y
    refine ⟨ρ.1.toOrderHom i, ?_⟩
    rw [← hi]
    exact (hcomp_eq i).1
  have hinj : ∀ u v : Fin (r + 1),
      σBarHom.toOrderHom u = σBarHom.toOrderHom v →
      τBar.toOrderHom u = τBar.toOrderHom v → u = v := by
    intro u v hσeq hτeq
    apply ι.2
    have hu := hfac_pt (s u)
    have hv := hfac_pt (s v)
    rw [hs_right] at hu hv
    rw [hu, hv]
    exact (pairHom_eq_iff σ.1 τ (s u) (s v)).mpr ⟨hσeq, hτeq⟩
  { r := r
    hr := ρ.le
    ρ := ρ
    σBar := ⟨σBarHom, hσBar_surj⟩
    τBar := τBar
    hinj := hinj }

lemma factorPairAux_σ {n m r : ℕ} (σ : SimplexSurj n m) (τ : ⦋n⦌ ⟶ ⦋1⦌)
    (ρ : SimplexSurj n r) (ι : SimplexMono r (2 * m + 1))
    (hfac : ρ.1 ≫ ι.1 = pairHom σ.1 τ) :
    (factorPairAux σ τ ρ ι hfac).ρ.comp (factorPairAux σ τ ρ ι hfac).σBar = σ := by
  apply SimplexSurj.ext
  rw [SimplexSurj.comp_def]
  dsimp [factorPairAux]
  apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro i
  have hfac_pt : ∀ j : Fin (n + 1),
      ι.1.toOrderHom (ρ.1.toOrderHom j) = (pairHom σ.1 τ).toOrderHom j :=
    fun j ↦ DFunLike.congr_fun (congrArg SimplexCategory.Hom.toOrderHom hfac) j
  have hpair : (pairHom σ.1 τ).toOrderHom (Function.surjInv ρ.2 (ρ.1.toOrderHom i)) =
      (pairHom σ.1 τ).toOrderHom i := by
    rw [← hfac_pt, ← hfac_pt, Function.rightInverse_surjInv ρ.2]
  exact ((pairHom_eq_iff σ.1 τ _ i).mp hpair).1

lemma factorPairAux_τ {n m r : ℕ} (σ : SimplexSurj n m) (τ : ⦋n⦌ ⟶ ⦋1⦌)
    (ρ : SimplexSurj n r) (ι : SimplexMono r (2 * m + 1))
    (hfac : ρ.1 ≫ ι.1 = pairHom σ.1 τ) :
    (factorPairAux σ τ ρ ι hfac).ρ.1 ≫ (factorPairAux σ τ ρ ι hfac).τBar = τ := by
  dsimp [factorPairAux]
  apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro i
  have hfac_pt : ∀ j : Fin (n + 1),
      ι.1.toOrderHom (ρ.1.toOrderHom j) = (pairHom σ.1 τ).toOrderHom j :=
    fun j ↦ DFunLike.congr_fun (congrArg SimplexCategory.Hom.toOrderHom hfac) j
  have hpair : (pairHom σ.1 τ).toOrderHom (Function.surjInv ρ.2 (ρ.1.toOrderHom i)) =
      (pairHom σ.1 τ).toOrderHom i := by
    rw [← hfac_pt, ← hfac_pt, Function.rightInverse_surjInv ρ.2]
  exact ((pairHom_eq_iff σ.1 τ _ i).mp hpair).2

/-- Canonical reduced block-collapsing factorization of `(σ, τ)` via epi-mono factorization. -/
def factorPair {n m : ℕ} (σ : SimplexSurj n m) (τ : ⦋n⦌ ⟶ ⦋1⦌) : PairFactor n m :=
  factorPairAux σ τ (epiMonoFactorization (pairHom σ.1 τ)).2.1
    (epiMonoFactorization (pairHom σ.1 τ)).2.2
    (epiMonoFactorization_fac (pairHom σ.1 τ))

private lemma factorPair_σ {n m : ℕ} (σ : SimplexSurj n m) (τ : ⦋n⦌ ⟶ ⦋1⦌) :
    (factorPair σ τ).ρ.comp (factorPair σ τ).σBar = σ :=
  factorPairAux_σ σ τ _ _ _

private lemma factorPair_τ {n m : ℕ} (σ : SimplexSurj n m) (τ : ⦋n⦌ ⟶ ⦋1⦌) :
    (factorPair σ τ).ρ.1 ≫ (factorPair σ τ).τBar = τ :=
  factorPairAux_τ σ τ _ _ _

private lemma factorPair_unique {n m : ℕ} (pf : PairFactor n m) :
    factorPair (pf.ρ.comp pf.σBar) (pf.ρ.1 ≫ pf.τBar) = pf := by
  set pf₁ := factorPair (pf.ρ.comp pf.σBar) (pf.ρ.1 ≫ pf.τBar)
  have hσ₁ : pf₁.ρ.comp pf₁.σBar = pf.ρ.comp pf.σBar :=
    factorPair_σ (pf.ρ.comp pf.σBar) (pf.ρ.1 ≫ pf.τBar)
  have hτ₁ : pf₁.ρ.1 ≫ pf₁.τBar = pf.ρ.1 ≫ pf.τBar :=
    factorPair_τ (pf.ρ.comp pf.σBar) (pf.ρ.1 ≫ pf.τBar)
  let ι₁ : SimplexMono pf₁.r (2 * m + 1) :=
    ⟨pairHom pf₁.σBar.1 pf₁.τBar, (pairHom_injective_iff pf₁.σBar.1 pf₁.τBar).mpr pf₁.hinj⟩
  let ι : SimplexMono pf.r (2 * m + 1) :=
    ⟨pairHom pf.σBar.1 pf.τBar, (pairHom_injective_iff pf.σBar.1 pf.τBar).mpr pf.hinj⟩
  have hfac₁ : pf₁.ρ.1 ≫ ι₁.1 = pairHom (pf.ρ.comp pf.σBar).1 (pf.ρ.1 ≫ pf.τBar) := by
    apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro i
    have hsi := congrArg Fin.val (DFunLike.congr_fun
      (congrArg SimplexCategory.Hom.toOrderHom (congrArg Subtype.val hσ₁)) i)
    have hti := congrArg Fin.val
      (DFunLike.congr_fun (congrArg SimplexCategory.Hom.toOrderHom hτ₁) i)
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      SimplexSurj.comp_def] at hsi hti
    apply Fin.ext
    change 2 * (pf₁.σBar.1.toOrderHom (pf₁.ρ.1.toOrderHom i)).val +
        (pf₁.τBar.toOrderHom (pf₁.ρ.1.toOrderHom i)).val =
      2 * (pf.σBar.1.toOrderHom (pf.ρ.1.toOrderHom i)).val +
        (pf.τBar.toOrderHom (pf.ρ.1.toOrderHom i)).val
    rw [hsi, hti]
  have hfac : pf.ρ.1 ≫ ι.1 = pairHom (pf.ρ.comp pf.σBar).1 (pf.ρ.1 ≫ pf.τBar) := by
    apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro i; rfl
  have huniq := epiMonoFactorization_unique (hfac₁.trans hfac.symm)
  rcases pf₁ with ⟨r₁, hr₁, ρ₁, σBar₁, τBar₁, hinj₁⟩
  rcases pf with ⟨r, hr, ρ, σBar, τBar, hinj⟩
  injection huniq with hr_eq hpair_eq
  subst hr_eq
  injection hpair_eq with hρ_eq _
  subst hρ_eq
  have hσ_eq : σBar₁ = σBar := by
    apply SimplexSurj.ext
    have hcomp : (ρ₁.comp σBar₁).1 = (ρ₁.comp σBar).1 := congrArg Subtype.val hσ₁
    have : Epi ρ₁.1 := SimplexCategory.epi_iff_surjective.mpr ρ₁.2
    exact (cancel_epi ρ₁.1).mp hcomp
  have hτ_eq : τBar₁ = τBar := by
    have hcomp : ρ₁.1 ≫ τBar₁ = ρ₁.1 ≫ τBar := hτ₁
    have : Epi ρ₁.1 := SimplexCategory.epi_iff_surjective.mpr ρ₁.2
    exact (cancel_epi ρ₁.1).mp hcomp
  subst hσ_eq hτ_eq
  rfl

private lemma hom_one_trichotomy {n : ℕ} (τ : ⦋n⦌ ⟶ ⦋1⦌) :
    τ = constZeroHom n ∨ τ = constOneHom n ∨ Function.Surjective τ.toOrderHom := by
  by_cases h0 : τ.toOrderHom 0 = 1
  · right; left
    apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro i
    have hle : (1 : Fin 2) ≤ τ.toOrderHom i := h0 ▸ τ.toOrderHom.monotone (Fin.zero_le i)
    match h : τ.toOrderHom i with
    | 0 => rw [h] at hle; cases hle
    | 1 => rfl
  · by_cases hlast : τ.toOrderHom (Fin.last n) = 0
    · left
      apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro i
      have hle : τ.toOrderHom i ≤ (0 : Fin 2) :=
        hlast ▸ τ.toOrderHom.monotone (Fin.le_last i)
      match h : τ.toOrderHom i with
      | 0 => rfl
      | 1 => rw [h] at hle; cases hle
    · right; right
      intro y
      fin_cases y
      · refine ⟨0, ?_⟩
        match h : τ.toOrderHom 0 with
        | 0 => rfl
        | 1 => exact absurd h h0
      · refine ⟨Fin.last n, ?_⟩
        match h : τ.toOrderHom (Fin.last n) with
        | 0 => exact absurd h hlast
        | 1 => rfl

/-- Partition equivalence decomposing the basis of `C(X)_n` into the two endpoint copies of `X_n`
and the nondegenerate cylinder relative generators. -/
def cylinderBasisEquiv (S : ℕ → Type u) (n : ℕ) :
    (Σ _ : CylinderIdx n, FreeBasisIdx S n) ≃
      (FreeBasisIdx S n ⊕ FreeBasisIdx S n) ⊕ FreeBasisIdx (CylinderRelGen S) n where
  toFun x :=
    if h0 : x.1.down = constZeroHom n then
      Sum.inl (Sum.inl x.2)
    else if h1 : x.1.down = constOneHom n then
      Sum.inl (Sum.inr x.2)
    else
      let pf := factorPair x.2.2.1 x.1.down
      have hsurj_τ : Function.Surjective x.1.down.toOrderHom := by
        rcases hom_one_trichotomy x.1.down with ha | hb | hc
        · exact absurd ha h0
        · exact absurd hb h1
        · exact hc
      have hsurj_τBar : Function.Surjective pf.τBar.toOrderHom := by
        intro y
        obtain ⟨i, hi⟩ := hsurj_τ y
        refine ⟨pf.ρ.1.toOrderHom i, ?_⟩
        rw [← hi]
        exact DFunLike.congr_fun
          (congrArg SimplexCategory.Hom.toOrderHom (factorPair_τ x.2.2.1 x.1.down)) i
      Sum.inr ⟨⟨pf.r, pf.hr⟩, pf.ρ,
        ⟨⟨x.2.1.1, pf.σBar, ⟨pf.τBar, hsurj_τBar⟩, x.2.2.2⟩, pf.hinj⟩⟩
  invFun
    | Sum.inl (Sum.inl b) => ⟨CylinderIdx.mk (constZeroHom n), b⟩
    | Sum.inl (Sum.inr b) => ⟨CylinderIdx.mk (constOneHom n), b⟩
    | Sum.inr ⟨⟨_, hr⟩, ρ, ⟨⟨m, σBar, τBar, e⟩, _⟩⟩ =>
      ⟨CylinderIdx.mk (ρ.1 ≫ τBar.1), ⟨⟨m, le_trans σBar.le hr⟩, ρ.comp σBar, e⟩⟩
  left_inv x := by
    rcases x with ⟨⟨τ⟩, ⟨⟨m, hm⟩, σ, e⟩⟩
    dsimp only
    split_ifs with h0 h1
    · subst h0; rfl
    · subst h1; rfl
    · dsimp only
      refine Sigma.ext (CylinderIdx.ext (factorPair_τ σ τ)) (heq_of_eq ?_)
      exact Sigma.ext rfl (heq_of_eq (Sigma.ext (factorPair_σ σ τ) (heq_of_eq rfl)))
  right_inv y := by
    rcases y with (b | b) | ⟨⟨r, hr⟩, ρ, ⟨⟨m, σBar, τBar, e⟩, hinj⟩⟩
    · simp
    · have hne : constOneHom n ≠ constZeroHom n := fun h ↦ by
        have h0 := DFunLike.congr_fun (congrArg SimplexCategory.Hom.toOrderHom h) 0
        cases h0
      simp [hne]
    · have hsurj : Function.Surjective (ρ.1 ≫ τBar.1).toOrderHom := τBar.2.comp ρ.2
      have hne0 : ρ.1 ≫ τBar.1 ≠ constZeroHom n := fun h ↦ by
        obtain ⟨i, hi⟩ := hsurj 1
        rw [h] at hi
        cases hi
      have hne1 : ρ.1 ≫ τBar.1 ≠ constOneHom n := fun h ↦ by
        obtain ⟨i, hi⟩ := hsurj 0
        rw [h] at hi
        cases hi
      simp only [hne0, ↓reduceDIte, hne1]
      have hcong : ∀ (q₁ q₂ : PairFactor n m) (_ : q₁ = q₂)
          (h₁ : Function.Surjective q₁.τBar.toOrderHom)
          (h₂ : Function.Surjective q₂.τBar.toOrderHom),
          (Sum.inr ⟨⟨q₁.r, q₁.hr⟩, q₁.ρ, ⟨⟨m, q₁.σBar, ⟨q₁.τBar, h₁⟩, e⟩, q₁.hinj⟩⟩ :
            (FreeBasisIdx S n ⊕ FreeBasisIdx S n) ⊕ FreeBasisIdx (CylinderRelGen S) n) =
          Sum.inr ⟨⟨q₂.r, q₂.hr⟩, q₂.ρ, ⟨⟨m, q₂.σBar, ⟨q₂.τBar, h₂⟩, e⟩, q₂.hinj⟩⟩ := by
        rintro q₁ _ rfl h₁ h₂
        rfl
      exact hcong _ _ (factorPair_unique ⟨r, hr, ρ, σBar, τBar.1, hinj⟩) _ τBar.2

/-- Functorial isomorphism of finite coproducts induced by a family of isomorphisms. -/
@[expose]
def finCoprodCongr {C : Type u} [Category.{v, u} C] (CStr : ContinuousResolutionCat.{u, v, w} C)
    {ι : Type w} [Finite ι] {F G : ι → C} (e : ∀ j : ι, F j ≅ G j) :
    CStr.finCoprodObj F ≅ CStr.finCoprodObj G where
  hom := CStr.finCoprodDesc fun j ↦ (e j).hom ≫ CStr.finCoprodι G j
  inv := CStr.finCoprodDesc fun j ↦ (e j).inv ≫ CStr.finCoprodι F j
  hom_inv_id := CStr.finCoprod_hom_ext fun j ↦ by
    rw [← Category.assoc, CStr.finCoprodι_desc, Category.assoc, CStr.finCoprodι_desc,
      Iso.hom_inv_id_assoc, Category.comp_id]
  inv_hom_id := CStr.finCoprod_hom_ext fun j ↦ by
    rw [← Category.assoc, CStr.finCoprodι_desc, Category.assoc, CStr.finCoprodι_desc,
      Iso.inv_hom_id_assoc, Category.comp_id]

/-- Canonical degree-`n` relative-basis isomorphism `C(X)_n ≅ (X ⨿ X)_n ⨿ F(B_n(CylinderRelGen))`
for a based free simplicial object `X`. -/
@[expose]
def cylinderRelBasisIso {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C)
    {X : SimplicialObject C} (hX : BasedFreeSimplicialObj CStr X) (n : ℕ) :
    (cylinderObj CStr X) _⦋n⦌ ≅
      CStr.coprodObj ((coprodSimplicial CStr X X) _⦋n⦌)
        (CStr.freeObj (FreeBasisIdx (CylinderRelGen hX.S) n)) :=
  let iso₁ := finCoprodCongr CStr (fun _ : CylinderIdx n ↦ hX.basisIso n)
  let iso₂ := (CStr.freeObjSigmaIso (fun _ : CylinderIdx n ↦ FreeBasisIdx hX.S n)).symm
  let iso₃ := CStr.freeObjCongr (cylinderBasisEquiv hX.S n)
  let iso₄ :=
    (CStr.freeObjSumIso (FreeBasisIdx hX.S n ⊕ FreeBasisIdx hX.S n)
      (FreeBasisIdx (CylinderRelGen hX.S) n)).trans
      (CStr.coprodCongr
        ((CStr.freeObjSumIso (FreeBasisIdx hX.S n) (FreeBasisIdx hX.S n)).trans
          (CStr.coprodCongr (hX.basisIso n).symm (hX.basisIso n).symm))
        (Iso.refl _))
  iso₁.trans (iso₂.trans (iso₃.trans iso₄))

private lemma finCoprodι_comp_cylinderObj_map {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) (X : SimplicialObject C) {a b : ℕ}
    (θ : ⦋a⦌ ⟶ ⦋b⦌) (τ : ⦋b⦌ ⟶ ⦋1⦌) :
    CStr.finCoprodι (fun _ : CylinderIdx b ↦ X _⦋b⦌) (CylinderIdx.mk τ) ≫
        (cylinderObj CStr X).map θ.op =
      X.map θ.op ≫
        CStr.finCoprodι (fun _ : CylinderIdx a ↦ X _⦋a⦌) (CylinderIdx.mk (θ ≫ τ)) :=
  CStr.finCoprodι_desc _ _

private lemma forgetGrp_map_cylinderObj_map_comp {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) (X : SimplicialObject C) {a b : ℕ}
    (θ : ⦋a⦌ ⟶ ⦋b⦌) (τ : ⦋b⦌ ⟶ ⦋1⦌) {Z : C} (f : Z ⟶ X _⦋b⦌) (x : CStr.forgetGrp.obj Z) :
    CStr.forgetGrp.map ((cylinderObj CStr X).map θ.op)
        (CStr.forgetGrp.map
          (f ≫ CStr.finCoprodι (fun _ : CylinderIdx b ↦ X _⦋b⦌) (CylinderIdx.mk τ)) x) =
      CStr.forgetGrp.map (CStr.finCoprodι (fun _ : CylinderIdx a ↦ X _⦋a⦌) (CylinderIdx.mk (θ ≫ τ)))
        (CStr.forgetGrp.map (X.map θ.op) (CStr.forgetGrp.map f x)) := by
  rw [← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, Category.assoc,
    finCoprodι_comp_cylinderObj_map, ← Category.assoc,
    CStr.forgetGrp.map_comp, GrpCat.comp_apply,
    CStr.forgetGrp.map_comp, GrpCat.comp_apply]

private lemma forgetGrp_map_cylinderObj_map_comp_comp {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) (X : SimplicialObject C) {a b c : ℕ}
    (ρ' : ⦋a⦌ ⟶ ⦋b⦌) (ι : ⦋b⦌ ⟶ ⦋c⦌) (τ : ⦋c⦌ ⟶ ⦋1⦌) {Z : C} (f : Z ⟶ X _⦋c⦌)
    (x : CStr.forgetGrp.obj Z) :
    CStr.forgetGrp.map ((cylinderObj CStr X).map ρ'.op)
        (CStr.forgetGrp.map ((cylinderObj CStr X).map ι.op)
          (CStr.forgetGrp.map
            (f ≫ CStr.finCoprodι (fun _ : CylinderIdx c ↦ X _⦋c⦌) (CylinderIdx.mk τ)) x)) =
      CStr.forgetGrp.map
        (CStr.finCoprodι (fun _ : CylinderIdx a ↦ X _⦋a⦌) (CylinderIdx.mk (ρ' ≫ ι ≫ τ)))
        (CStr.forgetGrp.map (X.map ρ'.op)
          (CStr.forgetGrp.map (X.map ι.op) (CStr.forgetGrp.map f x))) := by
  have h1 := forgetGrp_map_cylinderObj_map_comp CStr X ι τ f x
  have h2 := forgetGrp_map_cylinderObj_map_comp CStr X ρ' (ι ≫ τ) (f ≫ X.map ι.op) x
  have h2L :
      CStr.forgetGrp.map ((cylinderObj CStr X).map ρ'.op)
          (CStr.forgetGrp.map
            ((f ≫ X.map ι.op) ≫
              CStr.finCoprodι (fun _ : CylinderIdx b ↦ X _⦋b⦌) (CylinderIdx.mk (ι ≫ τ))) x) =
        CStr.forgetGrp.map ((cylinderObj CStr X).map ρ'.op)
          (CStr.forgetGrp.map
            (CStr.finCoprodι (fun _ : CylinderIdx b ↦ X _⦋b⦌) (CylinderIdx.mk (ι ≫ τ)))
            (CStr.forgetGrp.map (X.map ι.op) (CStr.forgetGrp.map f x))) := by
    rw [CStr.forgetGrp.map_comp, GrpCat.comp_apply, CStr.forgetGrp.map_comp, GrpCat.comp_apply]
  have h2R :
      CStr.forgetGrp.map
          (CStr.finCoprodι (fun _ : CylinderIdx a ↦ X _⦋a⦌) (CylinderIdx.mk (ρ' ≫ ι ≫ τ)))
          (CStr.forgetGrp.map (X.map ρ'.op) (CStr.forgetGrp.map (f ≫ X.map ι.op) x)) =
        CStr.forgetGrp.map
          (CStr.finCoprodι (fun _ : CylinderIdx a ↦ X _⦋a⦌) (CylinderIdx.mk (ρ' ≫ ι ≫ τ)))
          (CStr.forgetGrp.map (X.map ρ'.op)
            (CStr.forgetGrp.map (X.map ι.op) (CStr.forgetGrp.map f x))) := by
    rw [CStr.forgetGrp.map_comp, GrpCat.comp_apply]
  exact (congrArg (fun z ↦ CStr.forgetGrp.map ((cylinderObj CStr X).map ρ'.op) z) h1).trans
    (h2L.symm.trans (h2.trans h2R))

private lemma freeObjSigmaIso_finCoprodCongr_inv_gen {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) {X : SimplicialObject C}
    (hX : BasedFreeSimplicialObj.{u, v, w} CStr X) (n : ℕ)
    (p : Σ _ : CylinderIdx n, FreeBasisIdx hX.S n) :
    CStr.forgetGrp.map (finCoprodCongr CStr fun _ : CylinderIdx n ↦ hX.basisIso n).inv
        (CStr.forgetGrp.map
          (CStr.freeObjSigmaIso fun _ : CylinderIdx n ↦ FreeBasisIdx hX.S n).hom
          (CStr.freeGen p)) =
      CStr.forgetGrp.map
        ((hX.basisIso n).inv ≫
          CStr.finCoprodι (fun _ : CylinderIdx n ↦ X _⦋n⦌) p.1)
        (CStr.freeGen p.2) := by
  rcases p with ⟨τ, b⟩
  dsimp only [finCoprodCongr]
  rw [CStr.freeObjSigmaIso_gen,
    ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, CStr.finCoprodι_desc]

private lemma cylinderRelBasisIso_inv_of_sum {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) {X : SimplicialObject C}
    (hX : BasedFreeSimplicialObj.{u, v, w} CStr X) (n : ℕ)
    {A : Type w}
    (f : CStr.freeObj A ⟶
      CStr.coprodObj ((coprodSimplicial CStr X X) _⦋n⦌)
        (CStr.freeObj (FreeBasisIdx (CylinderRelGen hX.S) n)))
    (g : CStr.freeObj A ⟶
      CStr.freeObj
        ((FreeBasisIdx hX.S n ⊕ FreeBasisIdx hX.S n) ⊕ FreeBasisIdx (CylinderRelGen hX.S) n))
    (hf : f ≫ (cylinderRelBasisIso CStr hX n).inv =
      g ≫ (CStr.freeObjCongr (cylinderBasisEquiv hX.S n)).inv ≫
        (CStr.freeObjSigmaIso (fun _ : CylinderIdx n ↦ FreeBasisIdx hX.S n)).hom ≫
        (finCoprodCongr CStr (fun _ : CylinderIdx n ↦ hX.basisIso n)).inv)
    (a : A)
    (u : (FreeBasisIdx hX.S n ⊕ FreeBasisIdx hX.S n) ⊕ FreeBasisIdx (CylinderRelGen hX.S) n)
    (hg : CStr.forgetGrp.map g (CStr.freeGen a) = CStr.freeGen u)
    (p : Σ _ : CylinderIdx n, FreeBasisIdx hX.S n)
    (hp : (cylinderBasisEquiv hX.S n).symm u = p) :
    CStr.forgetGrp.map (f ≫ (cylinderRelBasisIso CStr hX n).inv) (CStr.freeGen a) =
      CStr.forgetGrp.map
        ((hX.basisIso n).inv ≫
          CStr.finCoprodι (fun _ : CylinderIdx n ↦ X _⦋n⦌) p.1)
        (CStr.freeGen p.2) := by
  refine (congrArg (fun k ↦ CStr.forgetGrp.map k (CStr.freeGen a)) hf).trans ?_
  rw [CStr.forgetGrp.map_comp, GrpCat.comp_apply,
    CStr.forgetGrp.map_comp, GrpCat.comp_apply,
    CStr.forgetGrp.map_comp, GrpCat.comp_apply, hg, CStr.freeObjCongr_inv_gen, hp]
  exact freeObjSigmaIso_finCoprodCongr_inv_gen CStr hX n p

private lemma cylinderRelBasisIso_inv_eq {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) {X : SimplicialObject C}
    (hX : BasedFreeSimplicialObj CStr X) (n : ℕ) :
    (cylinderRelBasisIso CStr hX n).inv =
      (CStr.coprodCongr
          ((CStr.freeObjSumIso (FreeBasisIdx hX.S n) (FreeBasisIdx hX.S n)).trans
            (CStr.coprodCongr (hX.basisIso n).symm (hX.basisIso n).symm))
          (Iso.refl _)).inv ≫
        (CStr.freeObjSumIso (FreeBasisIdx hX.S n ⊕ FreeBasisIdx hX.S n)
          (FreeBasisIdx (CylinderRelGen hX.S) n)).inv ≫
        (CStr.freeObjCongr (cylinderBasisEquiv hX.S n)).inv ≫
        (CStr.freeObjSigmaIso (fun _ : CylinderIdx n ↦ FreeBasisIdx hX.S n)).hom ≫
        (finCoprodCongr CStr (fun _ : CylinderIdx n ↦ hX.basisIso n)).inv := by
  simp only [cylinderRelBasisIso, Iso.trans_inv, Iso.symm_inv, Category.assoc]

private lemma freeObjSumIso_inv_inl_gen {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) (A B : Type w) (a : A) :
    CStr.forgetGrp.map
        (CStr.coprodInl (CStr.freeObj A) (CStr.freeObj B) ≫ (CStr.freeObjSumIso A B).inv)
        (CStr.freeGen a) =
      CStr.freeGen (Sum.inl a) := by
  rw [CStr.forgetGrp.map_comp, GrpCat.comp_apply, ← CStr.freeObjSumIso_inl,
    ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, Iso.hom_inv_id, CStr.forgetGrp.map_id,
    GrpCat.id_apply]

private lemma freeObjSumIso_inv_inr_gen {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) (A B : Type w) (b : B) :
    CStr.forgetGrp.map
        (CStr.coprodInr (CStr.freeObj A) (CStr.freeObj B) ≫ (CStr.freeObjSumIso A B).inv)
        (CStr.freeGen b) =
      CStr.freeGen (Sum.inr b) := by
  rw [CStr.forgetGrp.map_comp, GrpCat.comp_apply, ← CStr.freeObjSumIso_inr,
    ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, Iso.hom_inv_id, CStr.forgetGrp.map_id,
    GrpCat.id_apply]

private lemma cylinderRelBasisIso_inv_inr_gen {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) {X : SimplicialObject C}
    (hX : BasedFreeSimplicialObj CStr X) (n r m : ℕ) (hr : r ≤ n)
    (ρ : SimplexSurj n r) (σBar : SimplexSurj r m) (τBar : SimplexSurj r 1) (e : hX.S m)
    (hinj : ∀ i j : Fin (r + 1),
      σBar.1.toOrderHom i = σBar.1.toOrderHom j →
      τBar.1.toOrderHom i = τBar.1.toOrderHom j → i = j) :
    CStr.forgetGrp.map
        (CStr.coprodInr ((coprodSimplicial CStr X X) _⦋n⦌)
            (CStr.freeObj (FreeBasisIdx (CylinderRelGen hX.S) n)) ≫
          (cylinderRelBasisIso CStr hX n).inv)
        (CStr.freeGen ⟨⟨r, hr⟩, ρ, ⟨⟨m, σBar, τBar, e⟩, hinj⟩⟩) =
      CStr.forgetGrp.map
        ((hX.basisIso n).inv ≫
          CStr.finCoprodι (fun _ : CylinderIdx n ↦ X _⦋n⦌) (CylinderIdx.mk (ρ.1 ≫ τBar.1)))
        (CStr.freeGen ⟨⟨m, le_trans σBar.le hr⟩, ρ.comp σBar, e⟩) := by
  have h1 : CStr.coprodInr ((coprodSimplicial CStr X X) _⦋n⦌)
      (CStr.freeObj (FreeBasisIdx (CylinderRelGen hX.S) n)) ≫
      (CStr.coprodCongr
        ((CStr.freeObjSumIso (FreeBasisIdx hX.S n) (FreeBasisIdx hX.S n)).trans
          (CStr.coprodCongr (hX.basisIso n).symm (hX.basisIso n).symm))
        (Iso.refl _)).inv =
      CStr.coprodInr (CStr.freeObj (FreeBasisIdx hX.S n ⊕ FreeBasisIdx hX.S n))
        (CStr.freeObj (FreeBasisIdx (CylinderRelGen hX.S) n)) := by
    rw [ContinuousResolutionCat.coprodCongr_inv, CStr.coprodInr_desc, Iso.refl_inv,
      Category.id_comp]
  have hf :
      CStr.coprodInr ((coprodSimplicial CStr X X) _⦋n⦌)
          (CStr.freeObj (FreeBasisIdx (CylinderRelGen hX.S) n)) ≫
        (cylinderRelBasisIso CStr hX n).inv =
      (CStr.coprodInr (CStr.freeObj (FreeBasisIdx hX.S n ⊕ FreeBasisIdx hX.S n))
          (CStr.freeObj (FreeBasisIdx (CylinderRelGen hX.S) n)) ≫
        (CStr.freeObjSumIso (FreeBasisIdx hX.S n ⊕ FreeBasisIdx hX.S n)
          (FreeBasisIdx (CylinderRelGen hX.S) n)).inv) ≫
        (CStr.freeObjCongr (cylinderBasisEquiv hX.S n)).inv ≫
        (CStr.freeObjSigmaIso (fun _ : CylinderIdx n ↦ FreeBasisIdx hX.S n)).hom ≫
        (finCoprodCongr CStr (fun _ : CylinderIdx n ↦ hX.basisIso n)).inv := by
    rw [cylinderRelBasisIso_inv_eq, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun x ↦
      (x ≫ (CStr.freeObjSumIso (FreeBasisIdx hX.S n ⊕ FreeBasisIdx hX.S n)
          (FreeBasisIdx (CylinderRelGen hX.S) n)).inv) ≫
        (CStr.freeObjCongr (cylinderBasisEquiv hX.S n)).inv ≫
        (CStr.freeObjSigmaIso (fun _ : CylinderIdx n ↦ FreeBasisIdx hX.S n)).hom ≫
        (finCoprodCongr CStr (fun _ : CylinderIdx n ↦ hX.basisIso n)).inv) h1
  exact cylinderRelBasisIso_inv_of_sum CStr hX n _ _ hf
    ⟨⟨r, hr⟩, ρ, ⟨⟨m, σBar, τBar, e⟩, hinj⟩⟩
    (Sum.inr ⟨⟨r, hr⟩, ρ, ⟨⟨m, σBar, τBar, e⟩, hinj⟩⟩)
    (freeObjSumIso_inv_inr_gen CStr _ _ _)
    ⟨CylinderIdx.mk (ρ.1 ≫ τBar.1), ⟨⟨m, le_trans σBar.le hr⟩, ρ.comp σBar, e⟩⟩
    rfl

/-- **Lemma 4.1:** For any based free simplicial object `X`, the endpoint
inclusion `X ⨿ X ⟶ C(X)` is a relative free extension. -/
@[expose]
def cylinderRelativeFreeExtension {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) {X : SimplicialObject C}
    (hX : BasedFreeSimplicialObj CStr X) :
    RelativeFreeExtension CStr (cylinderEndpoints CStr X) where
  T := CylinderRelGen hX.S
  relBasisIso n := cylinderRelBasisIso CStr hX n
  aInc_comp_relBasisIso_hom n := by
    apply (Iso.eq_comp_inv (cylinderRelBasisIso CStr hX n)).mp
    have h1 : CStr.coprodInl (CStr.coprodObj (X _⦋n⦌) (X _⦋n⦌))
        (CStr.freeObj (FreeBasisIdx (CylinderRelGen hX.S) n)) ≫
        (CStr.coprodCongr
          ((CStr.freeObjSumIso (FreeBasisIdx hX.S n) (FreeBasisIdx hX.S n)).trans
            (CStr.coprodCongr (hX.basisIso n).symm (hX.basisIso n).symm))
          (Iso.refl _)).inv =
        ((CStr.freeObjSumIso (FreeBasisIdx hX.S n) (FreeBasisIdx hX.S n)).trans
            (CStr.coprodCongr (hX.basisIso n).symm (hX.basisIso n).symm)).inv ≫
          CStr.coprodInl (CStr.freeObj (FreeBasisIdx hX.S n ⊕ FreeBasisIdx hX.S n))
            (CStr.freeObj (FreeBasisIdx (CylinderRelGen hX.S) n)) := by
      rw [ContinuousResolutionCat.coprodCongr_inv, CStr.coprodInl_desc]
    have h_mid :
        CStr.coprodInl (CStr.coprodObj (X _⦋n⦌) (X _⦋n⦌))
            (CStr.freeObj (FreeBasisIdx (CylinderRelGen hX.S) n)) ≫
          (cylinderRelBasisIso CStr hX n).inv =
        (((CStr.freeObjSumIso (FreeBasisIdx hX.S n) (FreeBasisIdx hX.S n)).trans
            (CStr.coprodCongr (hX.basisIso n).symm (hX.basisIso n).symm)).inv ≫
          CStr.coprodInl (CStr.freeObj (FreeBasisIdx hX.S n ⊕ FreeBasisIdx hX.S n))
            (CStr.freeObj (FreeBasisIdx (CylinderRelGen hX.S) n))) ≫
          (CStr.freeObjSumIso (FreeBasisIdx hX.S n ⊕ FreeBasisIdx hX.S n)
            (FreeBasisIdx (CylinderRelGen hX.S) n)).inv ≫
          (CStr.freeObjCongr (cylinderBasisEquiv hX.S n)).inv ≫
          (CStr.freeObjSigmaIso (fun _ : CylinderIdx n ↦ FreeBasisIdx hX.S n)).hom ≫
          (finCoprodCongr CStr (fun _ : CylinderIdx n ↦ hX.basisIso n)).inv := by
      rw [cylinderRelBasisIso_inv_eq, ← Category.assoc, ← Category.assoc, h1, Category.assoc]
    apply CStr.coprod_hom_ext
    · have hl : CStr.coprodInl (X _⦋n⦌) (X _⦋n⦌) ≫
          (cylinderEndpoints CStr X).app (op ⦋n⦌) =
          (cylinderInl CStr X).app (op ⦋n⦌) := by
        dsimp only [cylinderEndpoints]; exact CStr.coprodInl_desc _ _
      refine hl.trans ((Iso.cancel_iso_hom_left (hX.basisIso n).symm _ _).mp ?_)
      dsimp only [Iso.symm]
      apply CStr.freeObj_hom_ext
      intro b
      have hf :
          (((hX.basisIso n).inv ≫ CStr.coprodInl (X _⦋n⦌) (X _⦋n⦌)) ≫
              CStr.coprodInl (CStr.coprodObj (X _⦋n⦌) (X _⦋n⦌))
                (CStr.freeObj (FreeBasisIdx (CylinderRelGen hX.S) n))) ≫
            (cylinderRelBasisIso CStr hX n).inv =
          ((CStr.coprodInl (CStr.freeObj (FreeBasisIdx hX.S n))
                (CStr.freeObj (FreeBasisIdx hX.S n)) ≫
              (CStr.freeObjSumIso (FreeBasisIdx hX.S n) (FreeBasisIdx hX.S n)).inv) ≫
            (CStr.coprodInl (CStr.freeObj (FreeBasisIdx hX.S n ⊕ FreeBasisIdx hX.S n))
                (CStr.freeObj (FreeBasisIdx (CylinderRelGen hX.S) n)) ≫
              (CStr.freeObjSumIso (FreeBasisIdx hX.S n ⊕ FreeBasisIdx hX.S n)
                (FreeBasisIdx (CylinderRelGen hX.S) n)).inv)) ≫
            (CStr.freeObjCongr (cylinderBasisEquiv hX.S n)).inv ≫
            (CStr.freeObjSigmaIso (fun _ : CylinderIdx n ↦ FreeBasisIdx hX.S n)).hom ≫
            (finCoprodCongr CStr (fun _ : CylinderIdx n ↦ hX.basisIso n)).inv := by
        rw [Category.assoc, Category.assoc, h_mid,
          ← Category.assoc, ← Category.assoc, Category.assoc (CStr.coprodInl _ _),
          Iso.trans_inv, ContinuousResolutionCat.coprodCongr_inv, Iso.symm_inv,
          Category.assoc (hX.basisIso n).inv,
          ← Category.assoc (CStr.coprodInl (X _⦋n⦌) (X _⦋n⦌)),
          ← Category.assoc (CStr.coprodInl (X _⦋n⦌) (X _⦋n⦌)),
          CStr.coprodInl_desc,
          Category.assoc ((hX.basisIso n).hom), Category.assoc ((hX.basisIso n).hom),
          Iso.inv_hom_id_assoc]
        simp only [Category.assoc]
      have hg :
          CStr.forgetGrp.map
              ((CStr.coprodInl (CStr.freeObj (FreeBasisIdx hX.S n))
                    (CStr.freeObj (FreeBasisIdx hX.S n)) ≫
                  (CStr.freeObjSumIso (FreeBasisIdx hX.S n) (FreeBasisIdx hX.S n)).inv) ≫
                (CStr.coprodInl (CStr.freeObj (FreeBasisIdx hX.S n ⊕ FreeBasisIdx hX.S n))
                    (CStr.freeObj (FreeBasisIdx (CylinderRelGen hX.S) n)) ≫
                  (CStr.freeObjSumIso (FreeBasisIdx hX.S n ⊕ FreeBasisIdx hX.S n)
                    (FreeBasisIdx (CylinderRelGen hX.S) n)).inv))
              (CStr.freeGen b) =
            CStr.freeGen (Sum.inl (Sum.inl b)) := by
        rw [CStr.forgetGrp.map_comp, GrpCat.comp_apply, freeObjSumIso_inv_inl_gen,
          freeObjSumIso_inv_inl_gen]
      refine
        (freeObjSigmaIso_finCoprodCongr_inv_gen CStr hX n
          ⟨CylinderIdx.mk (constZeroHom n), b⟩).symm.trans ?_
      rw [← Category.assoc, ← Category.assoc]
      refine Eq.trans ?_
        (cylinderRelBasisIso_inv_of_sum CStr hX n _ _ hf b
          (Sum.inl (Sum.inl b)) hg ⟨CylinderIdx.mk (constZeroHom n), b⟩ rfl).symm
      exact freeObjSigmaIso_finCoprodCongr_inv_gen CStr hX n ⟨CylinderIdx.mk (constZeroHom n), b⟩
    · have hr' : CStr.coprodInr (X _⦋n⦌) (X _⦋n⦌) ≫
          (cylinderEndpoints CStr X).app (op ⦋n⦌) =
          (cylinderInr CStr X).app (op ⦋n⦌) := by
        dsimp only [cylinderEndpoints]; exact CStr.coprodInr_desc _ _
      refine hr'.trans ((Iso.cancel_iso_hom_left (hX.basisIso n).symm _ _).mp ?_)
      dsimp only [Iso.symm]
      apply CStr.freeObj_hom_ext
      intro b
      have hf :
          (((hX.basisIso n).inv ≫ CStr.coprodInr (X _⦋n⦌) (X _⦋n⦌)) ≫
              CStr.coprodInl (CStr.coprodObj (X _⦋n⦌) (X _⦋n⦌))
                (CStr.freeObj (FreeBasisIdx (CylinderRelGen hX.S) n))) ≫
            (cylinderRelBasisIso CStr hX n).inv =
          ((CStr.coprodInr (CStr.freeObj (FreeBasisIdx hX.S n))
                (CStr.freeObj (FreeBasisIdx hX.S n)) ≫
              (CStr.freeObjSumIso (FreeBasisIdx hX.S n) (FreeBasisIdx hX.S n)).inv) ≫
            (CStr.coprodInl (CStr.freeObj (FreeBasisIdx hX.S n ⊕ FreeBasisIdx hX.S n))
                (CStr.freeObj (FreeBasisIdx (CylinderRelGen hX.S) n)) ≫
              (CStr.freeObjSumIso (FreeBasisIdx hX.S n ⊕ FreeBasisIdx hX.S n)
                (FreeBasisIdx (CylinderRelGen hX.S) n)).inv)) ≫
            (CStr.freeObjCongr (cylinderBasisEquiv hX.S n)).inv ≫
            (CStr.freeObjSigmaIso (fun _ : CylinderIdx n ↦ FreeBasisIdx hX.S n)).hom ≫
            (finCoprodCongr CStr (fun _ : CylinderIdx n ↦ hX.basisIso n)).inv := by
        rw [Category.assoc, Category.assoc, h_mid,
          ← Category.assoc, ← Category.assoc, Category.assoc (CStr.coprodInr _ _),
          Iso.trans_inv, ContinuousResolutionCat.coprodCongr_inv, Iso.symm_inv,
          Category.assoc (hX.basisIso n).inv,
          ← Category.assoc (CStr.coprodInr (X _⦋n⦌) (X _⦋n⦌)),
          ← Category.assoc (CStr.coprodInr (X _⦋n⦌) (X _⦋n⦌)),
          CStr.coprodInr_desc,
          Category.assoc ((hX.basisIso n).hom), Category.assoc ((hX.basisIso n).hom),
          Iso.inv_hom_id_assoc]
        simp only [Category.assoc]
      have hg :
          CStr.forgetGrp.map
              ((CStr.coprodInr (CStr.freeObj (FreeBasisIdx hX.S n))
                    (CStr.freeObj (FreeBasisIdx hX.S n)) ≫
                  (CStr.freeObjSumIso (FreeBasisIdx hX.S n) (FreeBasisIdx hX.S n)).inv) ≫
                (CStr.coprodInl (CStr.freeObj (FreeBasisIdx hX.S n ⊕ FreeBasisIdx hX.S n))
                    (CStr.freeObj (FreeBasisIdx (CylinderRelGen hX.S) n)) ≫
                  (CStr.freeObjSumIso (FreeBasisIdx hX.S n ⊕ FreeBasisIdx hX.S n)
                    (FreeBasisIdx (CylinderRelGen hX.S) n)).inv))
              (CStr.freeGen b) =
            CStr.freeGen (Sum.inl (Sum.inr b)) := by
        rw [CStr.forgetGrp.map_comp, GrpCat.comp_apply, freeObjSumIso_inv_inr_gen,
          freeObjSumIso_inv_inl_gen]
      refine
        (freeObjSigmaIso_finCoprodCongr_inv_gen CStr hX n
          ⟨CylinderIdx.mk (constOneHom n), b⟩).symm.trans ?_
      rw [← Category.assoc, ← Category.assoc]
      refine Eq.trans ?_
        (cylinderRelBasisIso_inv_of_sum CStr hX n _ _ hf b
          (Sum.inl (Sum.inr b)) hg ⟨CylinderIdx.mk (constOneHom n), b⟩ rfl).symm
      exact freeObjSigmaIso_finCoprodCongr_inv_gen CStr hX n ⟨CylinderIdx.mk (constOneHom n), b⟩
  map_relBasisGen {k n r q} hr ρ := by
    rintro ⟨⟨m, σBar, τBar, e⟩, hinj⟩ θ ρ' ι hfac
    have hid_comp : (SimplexSurj.id r).comp σBar = σBar :=
      SimplexSurj.ext (Category.id_comp _)
    rw [cylinderRelBasisIso_inv_inr_gen, cylinderRelBasisIso_inv_inr_gen,
      forgetGrp_map_cylinderObj_map_comp, forgetGrp_map_cylinderObj_map_comp_comp, hid_comp]
    let fac₀ := epiMonoFactorization (ι.1 ≫ σBar.1)
    have hfac₀ : ι.1 ≫ σBar.1 = fac₀.2.1.1 ≫ fac₀.2.2.1 := (epiMonoFactorization_fac _).symm
    have hfacL : θ ≫ (ρ.comp σBar).1 = (ρ'.comp fac₀.2.1).1 ≫ fac₀.2.2.1 := by
      rw [SimplexSurj.comp_def, SimplexSurj.comp_def]
      rw [← Category.assoc, hfac, Category.assoc, hfac₀, Category.assoc]
    have hL := hX.map_basisGen (le_trans σBar.le hr) (ρ.comp σBar) e θ (ρ'.comp fac₀.2.1)
      fac₀.2.2 hfacL
    have hL' := congrArg (fun z ↦
      CStr.forgetGrp.map (CStr.finCoprodι (fun _ : CylinderIdx k ↦ X _⦋k⦌)
          (CylinderIdx.mk (θ ≫ ρ.1 ≫ τBar.1))) z) hL
    have hR := hX.map_basisGen σBar.le σBar e ι.1 fac₀.2.1 fac₀.2.2 hfac₀
    have hR' :
        CStr.forgetGrp.map (CStr.finCoprodι (fun _ : CylinderIdx k ↦ X _⦋k⦌)
            (CylinderIdx.mk (ρ'.1 ≫ ι.1 ≫ (SimplexSurj.id r).1 ≫ τBar.1)))
          (CStr.forgetGrp.map (X.map ρ'.1.op)
            (CStr.forgetGrp.map (X.map ι.1.op)
              (CStr.forgetGrp.map (hX.basisIso r).inv
                (CStr.freeGen ⟨⟨m, σBar.le⟩, σBar, e⟩)))) =
        CStr.forgetGrp.map (CStr.finCoprodι (fun _ : CylinderIdx k ↦ X _⦋k⦌)
            (CylinderIdx.mk (ρ'.1 ≫ ι.1 ≫ (SimplexSurj.id r).1 ≫ τBar.1)))
          (CStr.forgetGrp.map (X.map ρ'.1.op)
            (CStr.forgetGrp.map (X.map fac₀.2.1.1.op)
              (CStr.forgetGrp.map (X.map fac₀.2.2.1.op)
                (CStr.forgetGrp.map (hX.basisIso m).inv
                  (CStr.freeGen ⟨⟨m, le_rfl⟩, SimplexSurj.id m, e⟩))))) :=
      congrArg (fun z ↦
        CStr.forgetGrp.map (CStr.finCoprodι (fun _ : CylinderIdx k ↦ X _⦋k⦌)
            (CylinderIdx.mk (ρ'.1 ≫ ι.1 ≫ (SimplexSurj.id r).1 ≫ τBar.1)))
          (CStr.forgetGrp.map (X.map ρ'.1.op) z)) hR
    have hmid :
        CStr.forgetGrp.map (CStr.finCoprodι (fun _ : CylinderIdx k ↦ X _⦋k⦌)
            (CylinderIdx.mk (θ ≫ (ρ.1 ≫ τBar.1))))
          (CStr.forgetGrp.map (X.map (ρ'.comp fac₀.2.1).1.op)
            (CStr.forgetGrp.map (X.map fac₀.2.2.1.op)
              (CStr.forgetGrp.map (hX.basisIso m).inv
                (CStr.freeGen ⟨⟨m, le_rfl⟩, SimplexSurj.id m, e⟩)))) =
        CStr.forgetGrp.map (CStr.finCoprodι (fun _ : CylinderIdx k ↦ X _⦋k⦌)
            (CylinderIdx.mk (ρ'.1 ≫ ι.1 ≫ (SimplexSurj.id r).1 ≫ τBar.1)))
          (CStr.forgetGrp.map (X.map ρ'.1.op)
            (CStr.forgetGrp.map (X.map fac₀.2.1.1.op)
              (CStr.forgetGrp.map (X.map fac₀.2.2.1.op)
                (CStr.forgetGrp.map (hX.basisIso m).inv
                  (CStr.freeGen ⟨⟨m, le_rfl⟩, SimplexSurj.id m, e⟩))))) := by
      rw [SimplexSurj.comp_def, op_comp, X.map_comp, CStr.forgetGrp.map_comp, GrpCat.comp_apply]
      have hα : θ ≫ (ρ.1 ≫ τBar.1) = ρ'.1 ≫ ι.1 ≫ (SimplexSurj.id r).1 ≫ τBar.1 := by
        change θ ≫ (ρ.1 ≫ τBar.1) = ρ'.1 ≫ ι.1 ≫ (𝟙 ⦋r⦌) ≫ τBar.1
        rw [Category.id_comp, ← Category.assoc, hfac, Category.assoc]
      exact congrArg (fun α : ⦋k⦌ ⟶ ⦋1⦌ ↦
        CStr.forgetGrp.map
          (CStr.finCoprodι (fun _ : CylinderIdx k ↦ X _⦋k⦌) (CylinderIdx.mk α)) _) hα
    exact hL'.trans (hmid.trans hR'.symm)

end

end CylinderRelativeFree

end Papers.arxiv_2609_21513
