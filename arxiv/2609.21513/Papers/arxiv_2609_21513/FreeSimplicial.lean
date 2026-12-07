module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrey Mikhovich, "Continuous Comparison of Free Simplicial Prounipotent and Pro-p Resolutions",
arXiv:2609.21513 (v2), https://arxiv.org/abs/2609.21513. Original paper copyright (c) 2026 Andrey
Mikhovich, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2609_21513.SimplicialKernel
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

/-!
# Free Simplicial Objects, Relative Extensions, and Simplicial Extension

This module formalizes the epi-mono factorization of simplicial operators in `SimplexCategory`,
the categorical axioms `ContinuousResolutionCat` capturing both prounipotent groups over a field of
characteristic zero and pro-`p` groups uniformly, relative projective lifting, based free
simplicial objects in the Eilenberg--Zilber unique-degeneracy convention, relative free extensions,
and the inductive simplicial extension theorem for resolutions.

## Main definitions

* `Papers.arxiv_2609_21513.SimplexSurj` and `Papers.arxiv_2609_21513.SimplexMono`: actual
  order-preserving surjections `D(n, m) = Sur_Δ([n], [m])` and injections in `SimplexCategory`.
* `Papers.arxiv_2609_21513.epiMonoFactorization`: constructive epi-mono factorization of any
  morphism `θ : ⦋n⦌ ⟶ ⦋m⦌` in `SimplexCategory` via `Finset.orderIsoOfFin`.
* `Papers.arxiv_2609_21513.ContinuousResolutionCat`: categorical axioms for a category `C` with
  underlying group functor `forgetGrp : C ⥤ GrpCat`, terminal/initial object `1`, finite limits
  and colimits, and free objects `freeObj S` satisfying the finite partition coproduct law and
  projectivity with respect to continuous surjections (`isCtsEpi`).
* `Papers.arxiv_2609_21513.BasedFreeSimplicialObj` and
  `Papers.arxiv_2609_21513.BasedFreeSimplicialObj.IsFiniteType`: based free simplicial objects
  (`X_n ≅ F(⨆_{m ≤ n} ⨆_{σ ∈ D(n, m)} S_m^σ)`) and the finite-type condition (Definition 3.2).
* `Papers.arxiv_2609_21513.RelativeFreeExtension`: relative free extensions `A_• ⟶ B_•`
  (`B_n ≅ A_n ⨿ F(⨆_{m ≤ n} ⨆_{σ ∈ D(n, m)} T_m^σ)`).
* `Papers.arxiv_2609_21513.matchingObjC` and `Papers.arxiv_2609_21513.matchingMapC`: the full
  matching objects `M_n Y` and matching maps `b_n : Y_n ⟶ M_n Y` realized internally in `C`.

## Main results

* `Papers.arxiv_2609_21513.epiMonoFactorization_fac` and
  `Papers.arxiv_2609_21513.epiMonoFactorization_unique`: existence and uniqueness of the epi-mono
  factorization in `SimplexCategory`.
* `Papers.arxiv_2609_21513.relative_lifting`: relative projective lifting along `A ⨿ F(S)`
  (Corollary 2.4).
* `Papers.arxiv_2609_21513.BasedFreeSimplicialObj.toRelativeFreeExtension`: every based free
  simplicial object `X` yields a relative free extension `constTerminal ⟶ X`.
* `Papers.arxiv_2609_21513.simplicial_extension`: inductive extension of a simplicial morphism
  `a : A_• ⟶ Y_•` over `α : G ⟶ H` along a relative free extension `A_• ⟶ B_•` into a resolution
  `Y_• → H` (Lemma 3.3).

## Source correspondence

* `Continuous_Comparison_revised4.tex` (`arXiv:2609.21513v2`):
  - Section 1 (`D(n, m)`, Equation (1)): `SimplexSurj`, `ContinuousResolutionCat`.
  - Section 2 (Proposition 2.3, Corollary 2.4):
    `ContinuousResolutionCat.freeObj_projective`, `relative_lifting`.
  - Section 3 (Definition 3.2, Lemma 3.3):
    `BasedFreeSimplicialObj`, `BasedFreeSimplicialObj.IsFiniteType`, `RelativeFreeExtension`,
    `BasedFreeSimplicialObj.toRelativeFreeExtension`, `simplicial_extension`.
-/

public section

open CategoryTheory Simplicial Opposite

namespace Papers.arxiv_2609_21513

universe u v w

section SimplexFactorization

/-- Actual order-preserving surjections `D(n, m) = Sur_Δ([n], [m])` in `SimplexCategory`. -/
@[expose]
def SimplexSurj (n m : ℕ) : Type :=
  { σ : ⦋n⦌ ⟶ ⦋m⦌ // Function.Surjective σ.toOrderHom }

/-- Actual order-preserving injections `[q] ↪ [m]` in `SimplexCategory`. -/
@[expose]
def SimplexMono (q m : ℕ) : Type :=
  { ι : ⦋q⦌ ⟶ ⦋m⦌ // Function.Injective ι.toOrderHom }

instance instFiniteSimplexSurj (n m : ℕ) : Finite (SimplexSurj n m) := Subtype.finite
instance instFiniteSimplexMono (q m : ℕ) : Finite (SimplexMono q m) := Subtype.finite

@[ext]
lemma SimplexSurj.ext {n m : ℕ} {σ₁ σ₂ : SimplexSurj n m} (h : σ₁.1 = σ₂.1) : σ₁ = σ₂ :=
  Subtype.ext h

@[ext]
lemma SimplexMono.ext {q m : ℕ} {ι₁ ι₂ : SimplexMono q m} (h : ι₁.1 = ι₂.1) : ι₁ = ι₂ :=
  Subtype.ext h

/-- A simplicial surjection `[n] ↠ [m]` satisfies `m ≤ n`. -/
lemma SimplexSurj.le {n m : ℕ} (σ : SimplexSurj n m) : m ≤ n := by
  have h := Fintype.card_le_of_surjective σ.1.toOrderHom σ.2
  simp only [Fintype.card_fin] at h; omega

/-- A simplicial injection `[q] ↪ [m]` satisfies `q ≤ m`. -/
lemma SimplexMono.le {q m : ℕ} (ι : SimplexMono q m) : q ≤ m := by
  have h := Fintype.card_le_of_injective ι.1.toOrderHom ι.2
  simp only [Fintype.card_fin] at h; omega

/-- The identity surjection `𝟙 ⦋n⦌` in `D(n, n)`. -/
@[expose]
def SimplexSurj.id (n : ℕ) : SimplexSurj n n := ⟨𝟙 ⦋n⦌, Function.surjective_id⟩

/-- The identity injection `𝟙 ⦋n⦌` on `[n]`. -/
@[expose]
def SimplexMono.id (n : ℕ) : SimplexMono n n := ⟨𝟙 ⦋n⦌, Function.injective_id⟩

/-- Composition of simplicial surjections. -/
@[expose]
def SimplexSurj.comp {n m k : ℕ} (σ : SimplexSurj n m) (τ : SimplexSurj m k) : SimplexSurj n k :=
  ⟨σ.1 ≫ τ.1, τ.2.comp σ.2⟩

lemma SimplexSurj.comp_def {n m k : ℕ} (σ : SimplexSurj n m) (τ : SimplexSurj m k) :
    σ.comp τ = ⟨σ.1 ≫ τ.1, τ.2.comp σ.2⟩ := rfl

/-- Every surjection `[n] ↠ [n]` in `SimplexCategory` is the identity. -/
lemma SimplexSurj.eq_id {n : ℕ} (σ : SimplexSurj n n) : σ = SimplexSurj.id n := by
  apply SimplexSurj.ext
  have : Epi σ.1 := SimplexCategory.epi_iff_surjective.mpr σ.2
  exact SimplexCategory.eq_id_of_epi σ.1

/-- The elementary degeneracy `SimplexCategory.σ i : ⦋n + 1⦌ ⟶ ⦋n⦌` as a `SimplexSurj`. -/
@[expose]
def SimplexSurj.ofSimplexSigma {n : ℕ} (i : Fin (n + 1)) : SimplexSurj (n + 1) n :=
  ⟨SimplexCategory.σ i, SimplexCategory.epi_iff_surjective.mp inferInstance⟩

/-- Constructive epi-mono factorization `(q, ρ, ι)` of a morphism `θ : ⦋n⦌ ⟶ ⦋m⦌` in
`SimplexCategory`, obtained by enumerating `im(θ) ⊆ Fin (m + 1)` in increasing order via
`Finset.orderIsoOfFin`. -/
@[expose]
def epiMonoFactorization {n m : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) :
    (q : ℕ) × SimplexSurj n q × SimplexMono q m :=
  let S : Finset (Fin (m + 1)) := Finset.univ.image θ.toOrderHom
  have hpos : 0 < S.card :=
    Finset.card_pos.mpr ⟨θ.toOrderHom 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  let q : ℕ := S.card - 1
  have hcard : S.card = q + 1 := (Nat.sub_add_cancel hpos).symm
  let e : Fin (q + 1) ≃o S := S.orderIsoOfFin hcard
  let ι : SimplexMono q m :=
    ⟨SimplexCategory.Hom.mk (S.orderEmbOfFin hcard).toOrderHom, (S.orderEmbOfFin hcard).injective⟩
  let ρHom : Fin (n + 1) →o Fin (q + 1) :=
    { toFun := fun i ↦
        e.symm ⟨θ.toOrderHom i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      monotone' := fun i j hij ↦
        e.symm.monotone (Subtype.mk_le_mk.mpr (θ.toOrderHom.monotone hij)) }
  let ρ : SimplexSurj n q :=
    ⟨SimplexCategory.Hom.mk ρHom, fun k ↦ by
      rcases Finset.mem_image.mp (e k).2 with ⟨i, _, hi⟩
      refine ⟨i, ?_⟩
      change e.symm ⟨θ.toOrderHom i, _⟩ = k
      rw [show (⟨θ.toOrderHom i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : S) = e k from
        Subtype.ext hi, OrderIso.symm_apply_apply]⟩
  ⟨q, ρ, ι⟩

/-- The epi-mono factorization `epiMonoFactorization θ` composes to `θ`. -/
@[simp]
theorem epiMonoFactorization_fac {n m : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) :
    (epiMonoFactorization θ).2.1.1 ≫ (epiMonoFactorization θ).2.2.1 = θ := by
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext; intro i
  dsimp [epiMonoFactorization]
  exact congrArg Subtype.val
    ((Finset.univ.image θ.toOrderHom).orderIsoOfFin _ |>.apply_symm_apply _)

private lemma simplexMono_eq_of_range_eq {q m : ℕ} (ι₁ ι₂ : SimplexMono q m)
    (hrange : Set.range ι₁.1.toOrderHom = Set.range ι₂.1.toOrderHom) : ι₁ = ι₂ := by
  apply SimplexMono.ext
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext; intro i
  rcases i with ⟨k, hk⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have bound {a b : SimplexMono q m} (hsub : Set.range a.1.toOrderHom = Set.range b.1.toOrderHom)
        (hsym : ∀ j < k, ∀ hj, a.1.toOrderHom ⟨j, hj⟩ = b.1.toOrderHom ⟨j, hj⟩) :
        b.1.toOrderHom ⟨k, hk⟩ ≤ a.1.toOrderHom ⟨k, hk⟩ := by
      rcases hsub ▸ Set.mem_range_self (⟨k, hk⟩ : Fin (q + 1)) with ⟨r, hr⟩
      have hkr : k ≤ r.1 := by
        by_contra hlt
        push Not at hlt
        have : r.1 = k := congrArg Fin.val
          (a.2 ((hsym r.1 hlt (lt_trans hlt hk)).trans hr))
        omega
      exact hr ▸ b.1.toOrderHom.monotone (Fin.mk_le_mk.mpr hkr)
    exact le_antisymm
      (bound hrange.symm fun j hj hj' ↦ (ih j hj hj').symm)
      (bound hrange ih)

/-- Uniqueness of the epi-mono factorization in `SimplexCategory`: both the intermediate simplex
dimension `q` (determined by image cardinality) and the surjective and injective factors are
uniquely determined. -/
theorem epiMonoFactorization_unique {n m q₁ q₂ : ℕ}
    {ρ₁ : SimplexSurj n q₁} {ι₁ : SimplexMono q₁ m}
    {ρ₂ : SimplexSurj n q₂} {ι₂ : SimplexMono q₂ m}
    (h : ρ₁.1 ≫ ι₁.1 = ρ₂.1 ≫ ι₂.1) :
    (⟨q₁, ρ₁, ι₁⟩ : (q : ℕ) × SimplexSurj n q × SimplexMono q m) = ⟨q₂, ρ₂, ι₂⟩ := by
  have hrange : Set.range ι₁.1.toOrderHom = Set.range ι₂.1.toOrderHom := by
    rw [← ρ₁.2.range_comp, ← ρ₂.2.range_comp]
    exact congrArg (fun f : ⦋n⦌ ⟶ ⦋m⦌ ↦ Set.range f.toOrderHom) h
  have hcard : q₁ + 1 = q₂ + 1 := by
    have himg : Finset.univ.image ι₁.1.toOrderHom = Finset.univ.image ι₂.1.toOrderHom :=
      Finset.coe_injective (by simpa [Finset.coe_image] using hrange)
    have c1 := (Finset.card_image_of_injective Finset.univ ι₁.2).trans (Finset.card_fin _)
    have c2 := (Finset.card_image_of_injective Finset.univ ι₂.2).trans (Finset.card_fin _)
    rw [← c1, ← c2, himg]
  obtain rfl : q₁ = q₂ := by omega
  obtain rfl : ι₁ = ι₂ := simplexMono_eq_of_range_eq ι₁ ι₂ hrange
  have hρ : ρ₁ = ρ₂ := by
    apply SimplexSurj.ext
    apply SimplexCategory.Hom.ext
    apply DFunLike.ext; intro i
    exact ι₁.2 (DFunLike.congr_fun (congrArg SimplexCategory.Hom.toOrderHom h) i)
  subst hρ; rfl

end SimplexFactorization

section CategoricalFramework

/-- Categorical structure on `C` capturing both prounipotent group schemes over a field of
characteristic zero and pro-`p` groups uniformly: an underlying group functor `forgetGrp`, a
zero/terminal object `1`, finite coproducts and limits preserved by `forgetGrp`, and free objects
`freeObj S` satisfying the finite partition coproduct law and projectivity with respect to
surjective morphisms (Proposition 2.3). -/
structure ContinuousResolutionCat (C : Type u) [Category.{v, u} C] :
    Type (max u (max v w) + 1) where
  /-- Underlying abstract group functor. -/
  forgetGrp : C ⥤ GrpCat.{w}
  /-- Trivial group object `1` in `C`. -/
  terminalObj : C
  /-- `terminalObj` is terminal in `C`. -/
  isTerminal : Limits.IsTerminal terminalObj
  /-- `terminalObj` is also initial in `C` (unit morphism `1 ⟶ U`). -/
  isInitial : Limits.IsInitial terminalObj
  /-- The underlying group of `terminalObj` is trivial. -/
  subsingleton_forgetGrp_terminalObj : Subsingleton (forgetGrp.obj terminalObj)
  /-- Binary coproduct object `A ⨿ B` in `C`. -/
  coprodObj : C → C → C
  /-- Left coproduct inclusion `A ⟶ A ⨿ B`. -/
  coprodInl (A B : C) : A ⟶ coprodObj A B
  /-- Right coproduct inclusion `B ⟶ A ⨿ B`. -/
  coprodInr (A B : C) : B ⟶ coprodObj A B
  /-- Universal copairing `A ⨿ B ⟶ X`. -/
  coprodDesc {A B X : C} (f : A ⟶ X) (g : B ⟶ X) : coprodObj A B ⟶ X
  /-- Left beta rule for binary coproducts. -/
  coprodInl_desc {A B X : C} (f : A ⟶ X) (g : B ⟶ X) : coprodInl A B ≫ coprodDesc f g = f
  /-- Right beta rule for binary coproducts. -/
  coprodInr_desc {A B X : C} (f : A ⟶ X) (g : B ⟶ X) : coprodInr A B ≫ coprodDesc f g = g
  /-- Uniqueness / extensionality for morphisms out of `coprodObj A B`. -/
  coprod_hom_ext {A B X : C} {f g : coprodObj A B ⟶ X}
    (hl : coprodInl A B ≫ f = coprodInl A B ≫ g)
    (hr : coprodInr A B ≫ f = coprodInr A B ≫ g) : f = g
  /-- Finite indexed coproduct object `∐_{j : ι} F j` in `C`. -/
  finCoprodObj {ι : Type w} [Finite ι] : (ι → C) → C
  /-- Indexed coproduct inclusion `F j ⟶ finCoprodObj F`. -/
  finCoprodι {ι : Type w} [Finite ι] (F : ι → C) (j : ι) : F j ⟶ finCoprodObj F
  /-- Universal copairing `finCoprodObj F ⟶ X`. -/
  finCoprodDesc {ι : Type w} [Finite ι] {F : ι → C} {X : C} (f : ∀ j, F j ⟶ X) : finCoprodObj F ⟶ X
  /-- Beta rule for finite indexed coproducts. -/
  finCoprodι_desc {ι : Type w} [Finite ι] {F : ι → C} {X : C} (f : ∀ j, F j ⟶ X) (j : ι) :
    finCoprodι F j ≫ finCoprodDesc f = f j
  /-- Extensionality for morphisms out of `finCoprodObj F`. -/
  finCoprod_hom_ext {ι : Type w} [Finite ι] {F : ι → C} {X : C} {f g : finCoprodObj F ⟶ X}
    (h : ∀ j, finCoprodι F j ≫ f = finCoprodι F j ≫ g) : f = g
  /-- Finite indexed product object `∏_{j : ι} F j` in `C`. -/
  finProdObj {ι : Type w} [Finite ι] : (ι → C) → C
  /-- Indexed product projection `finProdObj F ⟶ F j`. -/
  finProdπ {ι : Type w} [Finite ι] (F : ι → C) (j : ι) : finProdObj F ⟶ F j
  /-- Universal pairing `X ⟶ finProdObj F`. -/
  finProdLift {ι : Type w} [Finite ι] {F : ι → C} {X : C} (f : ∀ j, X ⟶ F j) : X ⟶ finProdObj F
  /-- Beta rule for finite indexed products. -/
  finProdLift_π {ι : Type w} [Finite ι] {F : ι → C} {X : C} (f : ∀ j, X ⟶ F j) (j : ι) :
    finProdLift f ≫ finProdπ F j = f j
  /-- Extensionality for morphisms into `finProdObj F`. -/
  finProd_hom_ext {ι : Type w} [Finite ι] {F : ι → C} {X : C} {f g : X ⟶ finProdObj F}
    (h : ∀ j, f ≫ finProdπ F j = g ≫ finProdπ F j) : f = g
  /-- `forgetGrp` detects equality in `finProdObj F` via projections. -/
  forgetGrp_finProd_injective {ι : Type w} [Finite ι] {F : ι → C}
    {x y : forgetGrp.obj (finProdObj F)}
    (h : ∀ j, forgetGrp.map (finProdπ F j) x = forgetGrp.map (finProdπ F j) y) : x = y
  /-- Equalizer object `eq(f, g)` in `C`. -/
  equalizerObj {U V : C} (f g : U ⟶ V) : C
  /-- Equalizer inclusion `equalizerObj f g ⟶ U`. -/
  equalizerι {U V : C} (f g : U ⟶ V) : equalizerObj f g ⟶ U
  /-- Equalizer fork identity. -/
  equalizer_condition {U V : C} (f g : U ⟶ V) : equalizerι f g ≫ f = equalizerι f g ≫ g
  /-- Universal lift into `equalizerObj f g`. -/
  equalizerLift {U V X : C} (f g : U ⟶ V) (h : X ⟶ U) (hh : h ≫ f = h ≫ g) : X ⟶ equalizerObj f g
  /-- Beta rule for equalizers. -/
  equalizerLift_ι {U V X : C} (f g : U ⟶ V) (h : X ⟶ U) (hh : h ≫ f = h ≫ g) :
    equalizerLift f g h hh ≫ equalizerι f g = h
  /-- Extensionality for morphisms into `equalizerObj f g`. -/
  equalizer_hom_ext {U V X : C} {f g : U ⟶ V} {h₁ h₂ : X ⟶ equalizerObj f g}
    (h : h₁ ≫ equalizerι f g = h₂ ≫ equalizerι f g) : h₁ = h₂
  /-- `forgetGrp` maps `equalizerι f g` injectively. -/
  forgetGrp_equalizer_injective {U V : C} (f g : U ⟶ V) :
    Function.Injective (forgetGrp.map (equalizerι f g))
  /-- Free object functor `F(S)` on an arbitrary generator set `S`. -/
  freeObj : Type w → C
  /-- Canonical generator inclusion `S → forgetGrp.obj (freeObj S)`. -/
  freeGen {S : Type w} : S → forgetGrp.obj (freeObj S)
  /-- Two morphisms out of `freeObj S` agree iff they agree on `freeGen`. -/
  freeObj_hom_ext {S : Type w} {U : C} {f g : freeObj S ⟶ U}
    (h : ∀ s : S, forgetGrp.map f (freeGen s) = forgetGrp.map g (freeGen s)) : f = g
  /-- Canonical isomorphism `freeObj S ≅ freeObj T` induced by a bijection `S ≃ T`. -/
  freeObjCongr {S T : Type w} (e : S ≃ T) : freeObj S ≅ freeObj T
  /-- `freeObjCongr e` maps `freeGen s` to `freeGen (e s)`. -/
  freeObjCongr_gen {S T : Type w} (e : S ≃ T) (s : S) :
    forgetGrp.map (freeObjCongr e).hom (freeGen s) = freeGen (e s)
  /-- Binary partition isomorphism `F(S₁ ⊕ S₂) ≅ F(S₁) ⨿ F(S₂)` (Equation (1)). -/
  freeObjSumIso (S₁ S₂ : Type w) : freeObj (S₁ ⊕ S₂) ≅ coprodObj (freeObj S₁) (freeObj S₂)
  /-- `freeObjSumIso` maps `freeGen (Sum.inl s₁)` via `coprodInl`. -/
  freeObjSumIso_inl (S₁ S₂ : Type w) (s₁ : S₁) :
    forgetGrp.map (freeObjSumIso S₁ S₂).hom (freeGen (Sum.inl s₁)) =
      forgetGrp.map (coprodInl (freeObj S₁) (freeObj S₂)) (freeGen s₁)
  /-- `freeObjSumIso` maps `freeGen (Sum.inr s₂)` via `coprodInr`. -/
  freeObjSumIso_inr (S₁ S₂ : Type w) (s₂ : S₂) :
    forgetGrp.map (freeObjSumIso S₁ S₂).hom (freeGen (Sum.inr s₂)) =
      forgetGrp.map (coprodInr (freeObj S₁) (freeObj S₂)) (freeGen s₂)
  /-- Finite indexed partition isomorphism `F(∐_{j : ι} S j) ≅ ∐_{j : ι} F(S j)`
  (Equation (1)). -/
  freeObjSigmaIso {ι : Type w} [Finite ι] (S : ι → Type w) :
    freeObj (Σ j : ι, S j) ≅ finCoprodObj (fun j ↦ freeObj (S j))
  /-- `freeObjSigmaIso` maps `freeGen ⟨j, s⟩` via `finCoprodι`. -/
  freeObjSigmaIso_gen {ι : Type w} [Finite ι] (S : ι → Type w) (j : ι) (s : S j) :
    forgetGrp.map (freeObjSigmaIso S).hom (freeGen ⟨j, s⟩) =
      forgetGrp.map (finCoprodι (fun j ↦ freeObj (S j)) j) (freeGen s)
  /-- Projectivity of `freeObj S` against surjective morphisms (Proposition 2.3). -/
  freeObj_projective {S : Type w} {U V : C} (q : U ⟶ V)
    (hq : Function.Surjective (forgetGrp.map q)) (f : freeObj S ⟶ V) :
    ∃ f' : freeObj S ⟶ U, f' ≫ q = f

namespace ContinuousResolutionCat

variable {C : Type u} [Category.{v, u} C] (CStr : ContinuousResolutionCat.{u, v, w} C)

/-- A morphism `q : U ⟶ V` in `C` is a continuous epimorphism if `forgetGrp.map q` is
surjective. -/
abbrev isCtsEpi {U V : C} (q : U ⟶ V) : Prop :=
  Function.Surjective (CStr.forgetGrp.map q)

/-- Extensionality equivalence for morphisms out of `freeObj S`. -/
theorem freeObj_hom_ext_iff {S : Type w} {U : C} (f g : CStr.freeObj S ⟶ U) :
    f = g ↔ ∀ s : S, CStr.forgetGrp.map f (CStr.freeGen s) =
      CStr.forgetGrp.map g (CStr.freeGen s) :=
  ⟨fun h s ↦ by rw [h], CStr.freeObj_hom_ext⟩

@[simp]
lemma freeObjCongr_inv_gen {S T : Type w} (e : S ≃ T) (t : T) :
    CStr.forgetGrp.map (CStr.freeObjCongr e).inv (CStr.freeGen t) = CStr.freeGen (e.symm t) := by
  have h := congrArg (CStr.forgetGrp.map (CStr.freeObjCongr e).inv)
    (CStr.freeObjCongr_gen e (e.symm t))
  rw [← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, Iso.hom_inv_id, CStr.forgetGrp.map_id,
    GrpCat.id_apply, Equiv.apply_symm_apply] at h; exact h.symm

lemma freeObjSumIso_inv_inl (S₁ S₂ : Type w) (s₁ : S₁) :
    CStr.forgetGrp.map (CStr.coprodInl (CStr.freeObj S₁) (CStr.freeObj S₂) ≫
      (CStr.freeObjSumIso S₁ S₂).inv) (CStr.freeGen s₁) = CStr.freeGen (Sum.inl s₁) := by
  rw [CStr.forgetGrp.map_comp, GrpCat.comp_apply, ← CStr.freeObjSumIso_inl,
    ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, Iso.hom_inv_id, CStr.forgetGrp.map_id,
    GrpCat.id_apply]

lemma freeObjSigmaIso_inv_gen {ι : Type w} [Finite ι] (S : ι → Type w) (j : ι) (s : S j) :
    CStr.forgetGrp.map (CStr.finCoprodι (fun j ↦ CStr.freeObj (S j)) j ≫
      (CStr.freeObjSigmaIso S).inv) (CStr.freeGen s) = CStr.freeGen ⟨j, s⟩ := by
  rw [CStr.forgetGrp.map_comp, GrpCat.comp_apply, ← CStr.freeObjSigmaIso_gen,
    ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, Iso.hom_inv_id, CStr.forgetGrp.map_id,
    GrpCat.id_apply]

/-- Functorial isomorphism on binary coproducts `A₁ ⨿ B₁ ≅ A₂ ⨿ B₂`. -/
@[expose]
def coprodCongr {A₁ A₂ B₁ B₂ : C} (eA : A₁ ≅ A₂) (eB : B₁ ≅ B₂) :
    CStr.coprodObj A₁ B₁ ≅ CStr.coprodObj A₂ B₂ where
  hom := CStr.coprodDesc (eA.hom ≫ CStr.coprodInl A₂ B₂) (eB.hom ≫ CStr.coprodInr A₂ B₂)
  inv := CStr.coprodDesc (eA.inv ≫ CStr.coprodInl A₁ B₁) (eB.inv ≫ CStr.coprodInr A₁ B₁)
  hom_inv_id := CStr.coprod_hom_ext
    (by rw [← Category.assoc, CStr.coprodInl_desc, Category.assoc, CStr.coprodInl_desc,
      Iso.hom_inv_id_assoc, Category.comp_id])
    (by rw [← Category.assoc, CStr.coprodInr_desc, Category.assoc, CStr.coprodInr_desc,
      Iso.hom_inv_id_assoc, Category.comp_id])
  inv_hom_id := CStr.coprod_hom_ext
    (by rw [← Category.assoc, CStr.coprodInl_desc, Category.assoc, CStr.coprodInl_desc,
      Iso.inv_hom_id_assoc, Category.comp_id])
    (by rw [← Category.assoc, CStr.coprodInr_desc, Category.assoc, CStr.coprodInr_desc,
      Iso.inv_hom_id_assoc, Category.comp_id])

@[simp]
lemma coprodCongr_hom {A₁ A₂ B₁ B₂ : C} (eA : A₁ ≅ A₂) (eB : B₁ ≅ B₂) :
    (CStr.coprodCongr eA eB).hom =
      CStr.coprodDesc (eA.hom ≫ CStr.coprodInl A₂ B₂) (eB.hom ≫ CStr.coprodInr A₂ B₂) := rfl

@[simp]
lemma coprodCongr_inv {A₁ A₂ B₁ B₂ : C} (eA : A₁ ≅ A₂) (eB : B₁ ≅ B₂) :
    (CStr.coprodCongr eA eB).inv =
      CStr.coprodDesc (eA.inv ≫ CStr.coprodInl A₁ B₁) (eB.inv ≫ CStr.coprodInr A₁ B₁) := rfl

private lemma coprodInl_desc_assoc {A B X Y : C} (f : A ⟶ X) (g : B ⟶ X) (h : X ⟶ Y) :
    CStr.coprodInl A B ≫ CStr.coprodDesc f g ≫ h = f ≫ h := by
  rw [← Category.assoc, CStr.coprodInl_desc]

private lemma coprodInr_desc_assoc {A B X Y : C} (f : A ⟶ X) (g : B ⟶ X) (h : X ⟶ Y) :
    CStr.coprodInr A B ≫ CStr.coprodDesc f g ≫ h = g ≫ h := by
  rw [← Category.assoc, CStr.coprodInr_desc]

/-- Associativity isomorphism `A ⨿ (B ⨿ D) ≅ (A ⨿ B) ⨿ D` for binary coproducts. -/
@[expose]
def coprodAssocIso (A B D : C) :
    CStr.coprodObj A (CStr.coprodObj B D) ≅ CStr.coprodObj (CStr.coprodObj A B) D where
  hom := CStr.coprodDesc
    (CStr.coprodInl A B ≫ CStr.coprodInl (CStr.coprodObj A B) D)
    (CStr.coprodDesc (CStr.coprodInr A B ≫ CStr.coprodInl (CStr.coprodObj A B) D)
      (CStr.coprodInr (CStr.coprodObj A B) D))
  inv := CStr.coprodDesc
    (CStr.coprodDesc (CStr.coprodInl A (CStr.coprodObj B D))
      (CStr.coprodInl B D ≫ CStr.coprodInr A (CStr.coprodObj B D)))
    (CStr.coprodInr B D ≫ CStr.coprodInr A (CStr.coprodObj B D))
  hom_inv_id := CStr.coprod_hom_ext
    (by rw [coprodInl_desc_assoc, Category.assoc (CStr.coprodInl A B), CStr.coprodInl_desc,
      CStr.coprodInl_desc, Category.comp_id])
    (CStr.coprod_hom_ext
      (by rw [coprodInr_desc_assoc, coprodInl_desc_assoc, Category.assoc (CStr.coprodInr A B),
        CStr.coprodInl_desc, CStr.coprodInr_desc, Category.comp_id])
      (by rw [coprodInr_desc_assoc, coprodInr_desc_assoc, CStr.coprodInr_desc, Category.comp_id]))
  inv_hom_id := CStr.coprod_hom_ext
    (CStr.coprod_hom_ext
      (by rw [coprodInl_desc_assoc, coprodInl_desc_assoc, CStr.coprodInl_desc, Category.comp_id])
      (by rw [coprodInl_desc_assoc, coprodInr_desc_assoc, Category.assoc (CStr.coprodInl B D),
        CStr.coprodInr_desc, CStr.coprodInl_desc, Category.comp_id]))
    (by rw [coprodInr_desc_assoc, Category.assoc (CStr.coprodInr B D), CStr.coprodInr_desc,
      CStr.coprodInr_desc, Category.comp_id])

@[simp]
lemma coprodAssocIso_hom (A B D : C) :
    (CStr.coprodAssocIso A B D).hom =
      CStr.coprodDesc
        (CStr.coprodInl A B ≫ CStr.coprodInl (CStr.coprodObj A B) D)
        (CStr.coprodDesc (CStr.coprodInr A B ≫ CStr.coprodInl (CStr.coprodObj A B) D)
          (CStr.coprodInr (CStr.coprodObj A B) D)) := rfl

@[simp]
lemma coprodAssocIso_inv (A B D : C) :
    (CStr.coprodAssocIso A B D).inv =
      CStr.coprodDesc
        (CStr.coprodDesc (CStr.coprodInl A (CStr.coprodObj B D))
          (CStr.coprodInl B D ≫ CStr.coprodInr A (CStr.coprodObj B D)))
        (CStr.coprodInr B D ≫ CStr.coprodInr A (CStr.coprodObj B D)) := rfl

/-- Left unit isomorphism `1 ⨿ X ≅ X` for `terminalObj`. -/
@[expose]
def terminalCoprodIso (X : C) : CStr.coprodObj CStr.terminalObj X ≅ X where
  hom := CStr.coprodDesc (CStr.isInitial.to X) (𝟙 X)
  inv := CStr.coprodInr CStr.terminalObj X
  hom_inv_id := CStr.coprod_hom_ext (CStr.isInitial.hom_ext _ _)
    (by rw [← Category.assoc, CStr.coprodInr_desc, Category.id_comp, Category.comp_id])
  inv_hom_id := CStr.coprodInr_desc _ _

end ContinuousResolutionCat

/-- **Corollary 2.4 (Relative lifting):**
Given a binary coproduct `A ⨿ F(S)`, a continuous epimorphism `q : U ↠ V`, and morphisms
`a : A ⟶ U` and `f : A ⨿ F(S) ⟶ V` satisfying `a ≫ q = f|_A`, there exists a lift
`f' : A ⨿ F(S) ⟶ U` extending `a` with `f' ≫ q = f`. -/
theorem relative_lifting {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C)
    {S : Type w} {A U V : C} (q : U ⟶ V) (hq : CStr.isCtsEpi q)
    (a : A ⟶ U) (f : CStr.coprodObj A (CStr.freeObj S) ⟶ V)
    (ha : a ≫ q = CStr.coprodInl A (CStr.freeObj S) ≫ f) :
    ∃ f' : CStr.coprodObj A (CStr.freeObj S) ⟶ U,
      CStr.coprodInl A (CStr.freeObj S) ≫ f' = a ∧ f' ≫ q = f := by
  obtain ⟨g, hg⟩ := CStr.freeObj_projective q hq (CStr.coprodInr A (CStr.freeObj S) ≫ f)
  refine ⟨CStr.coprodDesc a g, CStr.coprodInl_desc a g, ?_⟩
  exact CStr.coprod_hom_ext
    (by rw [← Category.assoc, CStr.coprodInl_desc, ha])
    (by rw [← Category.assoc, CStr.coprodInr_desc, hg])

end CategoricalFramework

section BasedFreeAndRelative

variable {C : Type u} [Category.{v, u} C] (CStr : ContinuousResolutionCat.{u, v, w} C)

/-- The indexing set `∐_{0 ≤ m ≤ n} ∐_{σ ∈ D(n, m)} S_m^σ` for the degree-`n` basis of a based
free simplicial object or relative free extension. -/
abbrev FreeBasisIdx (S : ℕ → Type w) (n : ℕ) : Type w :=
  Σ (p : {m : ℕ // m ≤ n}) (_ : SimplexSurj n p.1), S p.1

/-- **Definition 3.2 (Based free simplicial object):**
A simplicial object `X` in `C` equipped with sets `S m` of nondegenerate free generators and
isomorphisms `X _⦋n⦌ ≅ F(∐_{m ≤ n} ∐_{σ ∈ D(n, m)} S_m^σ)` compatible with simplicial operators via
their epi-mono factorization. -/
structure BasedFreeSimplicialObj (X : SimplicialObject C) : Type (max u (max v w) + 1) where
  /-- Nondegenerate free generators `S_m` in each degree `m`. -/
  S : ℕ → Type w
  /-- Specified free basis isomorphism in degree `n`. -/
  basisIso (n : ℕ) : X _⦋n⦌ ≅ CStr.freeObj (FreeBasisIdx S n)
  /-- Compatibility of simplicial operators `X.map θ.op` with the epi-mono factorization
  `θ ≫ σ.1 = ρ.1 ≫ ι.1`. -/
  map_basisGen :
    ∀ {k n m q : ℕ} (hm : m ≤ n) (σ : SimplexSurj n m) (e : S m)
      (θ : ⦋k⦌ ⟶ ⦋n⦌) (ρ : SimplexSurj k q) (ι : SimplexMono q m),
      θ ≫ σ.1 = ρ.1 ≫ ι.1 →
      CStr.forgetGrp.map (X.map θ.op)
        (CStr.forgetGrp.map (basisIso n).inv (CStr.freeGen ⟨⟨m, hm⟩, σ, e⟩)) =
      CStr.forgetGrp.map (X.map ρ.1.op)
        (CStr.forgetGrp.map (X.map ι.1.op)
          (CStr.forgetGrp.map (basisIso m).inv
            (CStr.freeGen ⟨⟨m, le_rfl⟩, SimplexSurj.id m, e⟩)))

/-- A based free simplicial object is of **finite type** (Definition 3.2) if each `S_m` is
finite. -/
@[expose]
def BasedFreeSimplicialObj.IsFiniteType {X : SimplicialObject C}
    (hX : BasedFreeSimplicialObj CStr X) : Prop :=
  ∀ m : ℕ, Finite (hX.S m)

@[simp]
lemma BasedFreeSimplicialObj.isFiniteType_iff {X : SimplicialObject C}
    (hX : BasedFreeSimplicialObj CStr X) :
    hX.IsFiniteType CStr ↔ ∀ m : ℕ, Finite (hX.S m) := by rfl

/-- **Relative free extension (Section 3):**
A simplicial morphism `aInc : A ⟶ B` in `C` equipped with relative nondegenerate generators `T m`
and decompositions `B_n ≅ A_n ⨿ F(∐_{m ≤ n} ∐_{σ ∈ D(n, m)} T_m^σ)` compatible with `aInc` and
simplicial operators via epi-mono factorization. -/
structure RelativeFreeExtension {A B : SimplicialObject C} (aInc : A ⟶ B) :
    Type (max u (max v w) + 1) where
  /-- New nondegenerate relative generators `T_m` in each degree `m`. -/
  T : ℕ → Type w
  /-- Relative coproduct decomposition in degree `n`. -/
  relBasisIso (n : ℕ) : B _⦋n⦌ ≅ CStr.coprodObj (A _⦋n⦌) (CStr.freeObj (FreeBasisIdx T n))
  /-- Compatibility of `aInc` with the left coproduct inclusion into `B_n`. -/
  aInc_comp_relBasisIso_hom (n : ℕ) :
    aInc.app (op ⦋n⦌) ≫ (relBasisIso n).hom =
      CStr.coprodInl (A _⦋n⦌) (CStr.freeObj (FreeBasisIdx T n))
  /-- Compatibility of simplicial operators `B.map θ.op` on relative basis generators with the
  epi-mono factorization `θ ≫ σ.1 = ρ.1 ≫ ι.1`. -/
  map_relBasisGen :
    ∀ {k n m q : ℕ} (hm : m ≤ n) (σ : SimplexSurj n m) (t : T m)
      (θ : ⦋k⦌ ⟶ ⦋n⦌) (ρ : SimplexSurj k q) (ι : SimplexMono q m),
      θ ≫ σ.1 = ρ.1 ≫ ι.1 →
      CStr.forgetGrp.map (B.map θ.op)
        (CStr.forgetGrp.map
          (CStr.coprodInr (A _⦋n⦌) (CStr.freeObj (FreeBasisIdx T n)) ≫ (relBasisIso n).inv)
          (CStr.freeGen ⟨⟨m, hm⟩, σ, t⟩)) =
      CStr.forgetGrp.map (B.map ρ.1.op)
        (CStr.forgetGrp.map (B.map ι.1.op)
          (CStr.forgetGrp.map
            (CStr.coprodInr (A _⦋m⦌) (CStr.freeObj (FreeBasisIdx T m)) ≫ (relBasisIso m).inv)
            (CStr.freeGen ⟨⟨m, le_rfl⟩, SimplexSurj.id m, t⟩)))

/-- The constant simplicial object at `terminalObj`. -/
abbrev constTerminal : SimplicialObject C := (SimplicialObject.const C).obj CStr.terminalObj

/-- The canonical terminal simplicial morphism `constTerminal ⟶ X`. -/
@[expose]
def constTerminalTo (X : SimplicialObject C) : constTerminal CStr ⟶ X where
  app n := CStr.isInitial.to (X.obj n)
  naturality _ _ _ := CStr.isInitial.hom_ext _ _

/-- Every based free simplicial object `X` yields a relative free extension
`constTerminal ⟶ X`. -/
@[expose]
def BasedFreeSimplicialObj.toRelativeFreeExtension {X : SimplicialObject C}
    (hX : BasedFreeSimplicialObj CStr X) :
    RelativeFreeExtension CStr (constTerminalTo CStr X) where
  T := hX.S
  relBasisIso n :=
    (hX.basisIso n).trans (CStr.terminalCoprodIso (CStr.freeObj (FreeBasisIdx hX.S n))).symm
  aInc_comp_relBasisIso_hom _ := CStr.isInitial.hom_ext _ _
  map_relBasisGen hm σ e θ ρ ι hfac := by
    have hr (k : ℕ) :
        CStr.coprodInr (constTerminal CStr _⦋k⦌) (CStr.freeObj (FreeBasisIdx hX.S k)) ≫
          ((hX.basisIso k).trans
            (CStr.terminalCoprodIso (CStr.freeObj (FreeBasisIdx hX.S k))).symm).inv =
        (hX.basisIso k).inv := by
      dsimp [ContinuousResolutionCat.terminalCoprodIso]
      rw [← Category.assoc, CStr.coprodInr_desc, Category.id_comp]
    rw [hr, hr]
    exact hX.map_basisGen hm σ e θ ρ ι hfac

end BasedFreeAndRelative

section SimplicialExtension

private abbrev fullIdxType (n : ℕ) : Type w :=
  ULift.{w} (Σ (p : {m : ℕ // m ≤ n}), SimplexSurj n p.1)

private abbrev degIdxType (n : ℕ) : Type w :=
  ULift.{w} (Σ (p : {m : ℕ // m < n}), SimplexSurj n p.1)

/-- Index type of pairs `i < j` in `Fin (k + 3)` for matching compatibility equations. -/
abbrev MatchingPairIdx (k : ℕ) : Type w :=
  ULift.{w} { p : Fin (k + 3) × Fin (k + 3) // p.1 < p.2 }

private def fullBasisEquiv (T : ℕ → Type w) (n : ℕ) :
    FreeBasisIdx T n ≃ Σ idx : fullIdxType n, T idx.down.1.1 where
  toFun x := ⟨ULift.up ⟨x.1, x.2.1⟩, x.2.2⟩
  invFun y := ⟨y.1.down.1, y.1.down.2, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def zeroBasisEquiv (T : ℕ → Type w) : FreeBasisIdx T 0 ≃ T 0 where
  toFun x := (Nat.eq_zero_of_le_zero x.1.2) ▸ x.2.2
  invFun t := ⟨⟨0, le_rfl⟩, SimplexSurj.id 0, t⟩
  left_inv x := by
    rcases x with ⟨⟨m, hm⟩, σ, t⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    obtain rfl : σ = SimplexSurj.id 0 := SimplexSurj.eq_id σ; rfl
  right_inv _ := rfl

private def succBasisEquiv (T : ℕ → Type w) (d : ℕ) :
    FreeBasisIdx T (d + 1) ≃ (Σ idx : degIdxType (d + 1), T idx.down.1.1) ⊕ T (d + 1) where
  toFun x :=
    if h : x.1.1 < d + 1 then Sum.inl ⟨ULift.up ⟨⟨x.1.1, h⟩, x.2.1⟩, x.2.2⟩
    else Sum.inr ((by have := x.1.2; omega : x.1.1 = d + 1) ▸ x.2.2)
  invFun
    | Sum.inl y => ⟨⟨y.1.down.1.1, le_of_lt y.1.down.1.2⟩, y.1.down.2, y.2⟩
    | Sum.inr t => ⟨⟨d + 1, le_rfl⟩, SimplexSurj.id (d + 1), t⟩
  left_inv x := by
    rcases x with ⟨⟨m, hm⟩, σ, t⟩; dsimp
    split_ifs with h
    · rfl
    · obtain rfl : m = d + 1 := by omega
      obtain rfl : σ = SimplexSurj.id (d + 1) := SimplexSurj.eq_id σ; rfl
  right_inv y := by
    rcases y with ⟨⟨⟨⟨m, hm⟩, σ⟩⟩, t⟩ | t
    · simp [hm]
    · simp

/-- Left codimension-one face map on `∏_{i : Fin (k + 3)} Y_{k+1}` defining `M_{k+2} Y`. -/
abbrev matchingLhs {C : Type u} [Category.{v, u} C] (CStr : ContinuousResolutionCat.{u, v, w} C)
    (Y : SimplicialObject.Augmented C) (k : ℕ) :
    CStr.finProdObj (fun _ : ULift.{w} (Fin (k + 3)) ↦ Y.left _⦋k + 1⦌) ⟶
      CStr.finProdObj (fun _ : MatchingPairIdx k ↦ Y.left _⦋k⦌) :=
  CStr.finProdLift fun p ↦
    CStr.finProdπ _ (ULift.up p.down.1.2) ≫
      Y.left.δ ⟨p.down.1.1.1, by
        have := Fin.lt_def.mp p.down.2; have := p.down.1.2.isLt; omega⟩

/-- Right codimension-one face map on `∏_{i : Fin (k + 3)} Y_{k+1}` defining `M_{k+2} Y`. -/
abbrev matchingRhs {C : Type u} [Category.{v, u} C] (CStr : ContinuousResolutionCat.{u, v, w} C)
    (Y : SimplicialObject.Augmented C) (k : ℕ) :
    CStr.finProdObj (fun _ : ULift.{w} (Fin (k + 3)) ↦ Y.left _⦋k + 1⦌) ⟶
      CStr.finProdObj (fun _ : MatchingPairIdx k ↦ Y.left _⦋k⦌) :=
  CStr.finProdLift fun p ↦
    CStr.finProdπ _ (ULift.up p.down.1.1) ≫
      Y.left.δ ⟨p.down.1.2.1 - 1, by have := p.down.1.2.isLt; omega⟩

/-- Internal full matching object `M_n Y` in `C` (`M_0 Y = Y.right`, `M_1 Y = eq(d_0 ε, d_1 ε)`,
and `M_{k+2} Y` the equalizer of the codimension-one face compatibility maps on
`∏_{i : Fin (k + 3)} Y_{k+1}`). -/
abbrev matchingObjC {C : Type u} [Category.{v, u} C] (CStr : ContinuousResolutionCat.{u, v, w} C)
    (Y : SimplicialObject.Augmented C) : ℕ → C
  | 0 => Y.right
  | 1 =>
    CStr.equalizerObj
      (CStr.finProdπ (fun _ : ULift.{w} (Fin 2) ↦ Y.left _⦋0⦌) (ULift.up (0 : Fin 2)) ≫
        Y.hom.app (op ⦋0⦌))
      (CStr.finProdπ (fun _ : ULift.{w} (Fin 2) ↦ Y.left _⦋0⦌) (ULift.up (1 : Fin 2)) ≫
        Y.hom.app (op ⦋0⦌))
  | k + 2 => CStr.equalizerObj (matchingLhs CStr Y k) (matchingRhs CStr Y k)

private lemma equalizer_condition_assoc {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) {U V W : C} (f g : U ⟶ V) (h : V ⟶ W) :
    CStr.equalizerι f g ≫ f ≫ h = CStr.equalizerι f g ≫ g ≫ h := by
  rw [← Category.assoc, CStr.equalizer_condition, Category.assoc]

private lemma equalizerLift_ι_assoc {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) {U V X W : C} (f g : U ⟶ V) (h : X ⟶ U)
    (hh : h ≫ f = h ≫ g) (k : U ⟶ W) :
    CStr.equalizerLift f g h hh ≫ CStr.equalizerι f g ≫ k = h ≫ k := by
  rw [← Category.assoc, CStr.equalizerLift_ι]

/-- Internal matching map `b_n : Y _⦋n⦌ ⟶ M_n Y` in `C`. -/
def matchingMapC {C : Type u} [Category.{v, u} C] (CStr : ContinuousResolutionCat.{u, v, w} C)
    (Y : SimplicialObject.Augmented C) : (n : ℕ) → (Y.left _⦋n⦌ ⟶ matchingObjC CStr Y n)
  | 0 => (Y.hom.app (op ⦋0⦌) : Y.left _⦋0⦌ ⟶ Y.right)
  | 1 =>
    CStr.equalizerLift _ _ (CStr.finProdLift fun i ↦ Y.left.δ i.down) <| by
      rw [← Category.assoc, CStr.finProdLift_π, ← Category.assoc, CStr.finProdLift_π]
      have h0 : Y.left.δ (0 : Fin 2) ≫ Y.hom.app (op ⦋0⦌) =
          Y.hom.app (op ⦋1⦌) ≫ ((SimplicialObject.const C).obj Y.right).δ 0 :=
        Y.hom.naturality (SimplexCategory.δ (0 : Fin 2)).op
      have h1 : Y.left.δ (1 : Fin 2) ≫ Y.hom.app (op ⦋0⦌) =
          Y.hom.app (op ⦋1⦌) ≫ ((SimplicialObject.const C).obj Y.right).δ 1 :=
        Y.hom.naturality (SimplexCategory.δ (1 : Fin 2)).op
      exact h0.trans h1.symm
  | k + 2 =>
    CStr.equalizerLift _ _ (CStr.finProdLift fun i ↦ Y.left.δ i.down) <| by
      unfold matchingLhs matchingRhs
      apply CStr.finProd_hom_ext; intro p
      rw [Category.assoc, CStr.finProdLift_π, ← Category.assoc, CStr.finProdLift_π,
        Category.assoc, CStr.finProdLift_π, ← Category.assoc, CStr.finProdLift_π]
      let i' : Fin (k + 2) := ⟨p.down.1.1.1, by
        have := Fin.lt_def.mp p.down.2; have := p.down.1.2.isLt; omega⟩
      let j' : Fin (k + 2) := ⟨p.down.1.2.1 - 1, by have := p.down.1.2.isLt; omega⟩
      have hij' : i' ≤ j' := by
        simp only [Fin.le_iff_val_le_val, i', j']; have := Fin.lt_def.mp p.down.2; omega
      have hj_eq : j'.succ = p.down.1.2 := by
        ext; simp only [Fin.val_succ, j']; have := Fin.lt_def.mp p.down.2; omega
      have hsim := Y.left.δ_comp_δ (n := k) hij'
      rwa [hj_eq] at hsim

/-- Functoriality `M_{d+1}(u) : M_{d+1} B ⟶ M_{d+1} Y` induced by a truncated simplicial morphism
through degree `d`. -/
def mapMatchingObjCSucc {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C)
    {B Y : SimplicialObject.Augmented C} (d : ℕ)
    (u : (n : ℕ) → (h : n ≤ d) → (B.left _⦋n⦌ ⟶ Y.left _⦋n⦌)) (α : B.right ⟶ Y.right)
    (h0 : u 0 (Nat.zero_le d) ≫ Y.hom.app (op ⦋0⦌) = B.hom.app (op ⦋0⦌) ≫ α)
    (hface : ∀ (n : ℕ) (hn : n + 1 ≤ d) (i : Fin (n + 2)),
      B.left.δ i ≫ u n (le_of_lt hn) = u (n + 1) hn ≫ Y.left.δ i) :
    matchingObjC CStr B (d + 1) ⟶ matchingObjC CStr Y (d + 1) := by
  cases d with
  | zero =>
    let mapP := CStr.finProdLift fun i : ULift.{w} (Fin 2) ↦ CStr.finProdπ _ i ≫ u 0 le_rfl
    exact CStr.equalizerLift _ _ (CStr.equalizerι _ _ ≫ mapP) <| by
      have hcond := congrArg (· ≫ α)
        (CStr.equalizer_condition
          (CStr.finProdπ (fun _ : ULift.{w} (Fin 2) ↦ B.left _⦋0⦌) { down := 0 } ≫
            B.hom.app (op ⦋0⦌))
          (CStr.finProdπ (fun _ : ULift.{w} (Fin 2) ↦ B.left _⦋0⦌) { down := 1 } ≫
            B.hom.app (op ⦋0⦌)))
      rw [Category.assoc, Category.assoc] at hcond
      rw [Category.assoc, Category.assoc, ← Category.assoc mapP, CStr.finProdLift_π,
        ← Category.assoc mapP, CStr.finProdLift_π, Category.assoc, h0, Category.assoc, h0, hcond,
        Category.assoc, Category.assoc]
  | succ k =>
    let mapP := CStr.finProdLift fun i : ULift.{w} (Fin (k + 3)) ↦
      CStr.finProdπ _ i ≫ u (k + 1) le_rfl
    exact CStr.equalizerLift _ _ (CStr.equalizerι _ _ ≫ mapP) <| by
      apply CStr.finProd_hom_ext; intro p
      have hcond := congrArg (· ≫ CStr.finProdπ _ p ≫ u k (Nat.le_succ k))
        (CStr.equalizer_condition (matchingLhs CStr B k) (matchingRhs CStr B k))
      rw [Category.assoc, Category.assoc] at hcond
      unfold matchingLhs matchingRhs at hcond ⊢
      rw [← Category.assoc (CStr.finProdLift _), CStr.finProdLift_π,
        ← Category.assoc (CStr.finProdLift _), CStr.finProdLift_π, Category.assoc,
        Category.assoc] at hcond
      rw [Category.assoc (CStr.equalizerι _ _ ≫ mapP), CStr.finProdLift_π,
        Category.assoc (CStr.equalizerι _ _ ≫ mapP), CStr.finProdLift_π,
        Category.assoc (CStr.equalizerι _ _), ← Category.assoc mapP, CStr.finProdLift_π,
        Category.assoc (CStr.equalizerι _ _), ← Category.assoc mapP, CStr.finProdLift_π,
        Category.assoc (CStr.finProdπ _ _), ← hface k le_rfl ⟨p.down.1.1.1, by
          have := Fin.lt_def.mp p.down.2; have := p.down.1.2.isLt; omega⟩,
        Category.assoc (CStr.finProdπ _ _), ← hface k le_rfl ⟨p.down.1.2.1 - 1, by
          have := p.down.1.2.isLt; omega⟩,
        hcond]

private lemma matchingMapC_succ_eq_of_face {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) {B Y : SimplicialObject.Augmented C} (d : ℕ)
    (u : (n : ℕ) → (h : n ≤ d) → (B.left _⦋n⦌ ⟶ Y.left _⦋n⦌)) (α : B.right ⟶ Y.right)
    (h0 : u 0 (Nat.zero_le d) ≫ Y.hom.app (op ⦋0⦌) = B.hom.app (op ⦋0⦌) ≫ α)
    (hface : ∀ (n : ℕ) (hn : n + 1 ≤ d) (i : Fin (n + 2)),
      B.left.δ i ≫ u n (le_of_lt hn) = u (n + 1) hn ≫ Y.left.δ i)
    {P : C} (iP : P ⟶ B.left _⦋d + 1⦌) (v : P ⟶ Y.left _⦋d + 1⦌)
    (hv : ∀ i : Fin (d + 2), iP ≫ B.left.δ i ≫ u d le_rfl = v ≫ Y.left.δ i) :
    v ≫ matchingMapC CStr Y (d + 1) =
      iP ≫ matchingMapC CStr B (d + 1) ≫ mapMatchingObjCSucc CStr d u α h0 hface := by
  cases d with
  | zero =>
    dsimp [matchingMapC, mapMatchingObjCSucc]
    apply CStr.equalizer_hom_ext
    rw [Category.assoc, CStr.equalizerLift_ι, Category.assoc, Category.assoc,
      CStr.equalizerLift_ι, equalizerLift_ι_assoc CStr]
    apply CStr.finProd_hom_ext; intro i
    rw [Category.assoc, CStr.finProdLift_π, Category.assoc,
      Category.assoc (CStr.finProdLift _), CStr.finProdLift_π,
      ← Category.assoc (CStr.finProdLift _), CStr.finProdLift_π]
    exact (hv i.down).symm
  | succ k =>
    dsimp [matchingMapC, mapMatchingObjCSucc]
    apply CStr.equalizer_hom_ext
    rw [Category.assoc, CStr.equalizerLift_ι, Category.assoc, Category.assoc,
      CStr.equalizerLift_ι, equalizerLift_ι_assoc CStr]
    apply CStr.finProd_hom_ext; intro i
    rw [Category.assoc, CStr.finProdLift_π, Category.assoc,
      Category.assoc (CStr.finProdLift _), CStr.finProdLift_π,
      ← Category.assoc (CStr.finProdLift _), CStr.finProdLift_π]
    exact (hv i.down).symm

private lemma face_eq_of_matchingMapC_succ_eq {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) {B Y : SimplicialObject.Augmented C} (d : ℕ)
    (u : (n : ℕ) → (h : n ≤ d) → (B.left _⦋n⦌ ⟶ Y.left _⦋n⦌)) (α : B.right ⟶ Y.right)
    (h0 : u 0 (Nat.zero_le d) ≫ Y.hom.app (op ⦋0⦌) = B.hom.app (op ⦋0⦌) ≫ α)
    (hface : ∀ (n : ℕ) (hn : n + 1 ≤ d) (i : Fin (n + 2)),
      B.left.δ i ≫ u n (le_of_lt hn) = u (n + 1) hn ≫ Y.left.δ i)
    (w : B.left _⦋d + 1⦌ ⟶ Y.left _⦋d + 1⦌)
    (hw : w ≫ matchingMapC CStr Y (d + 1) =
      matchingMapC CStr B (d + 1) ≫ mapMatchingObjCSucc CStr d u α h0 hface)
    (i : Fin (d + 2)) :
    B.left.δ i ≫ u d le_rfl = w ≫ Y.left.δ i := by
  cases d with
  | zero =>
    let ιY := CStr.equalizerι
      (CStr.finProdπ (fun _ : ULift.{w} (Fin 2) ↦ Y.left _⦋0⦌) { down := 0 } ≫ Y.hom.app (op ⦋0⦌))
      (CStr.finProdπ (fun _ : ULift.{w} (Fin 2) ↦ Y.left _⦋0⦌) { down := 1 } ≫ Y.hom.app (op ⦋0⦌))
    let ιB := CStr.equalizerι
      (CStr.finProdπ (fun _ : ULift.{w} (Fin 2) ↦ B.left _⦋0⦌) { down := 0 } ≫ B.hom.app (op ⦋0⦌))
      (CStr.finProdπ (fun _ : ULift.{w} (Fin 2) ↦ B.left _⦋0⦌) { down := 1 } ≫ B.hom.app (op ⦋0⦌))
    let πY := CStr.finProdπ (fun _ : ULift.{w} (Fin 2) ↦ Y.left _⦋0⦌) (ULift.up i)
    have h1 := congrArg (fun f : B.left _⦋0 + 1⦌ ⟶ matchingObjC CStr Y (0 + 1) ↦ f ≫ ιY) hw
    have hmY : matchingMapC CStr Y (0 + 1) ≫ ιY =
        CStr.finProdLift fun j : ULift.{w} (Fin 2) ↦ Y.left.δ j.down := by
      dsimp [matchingMapC]; rw [CStr.equalizerLift_ι]
    have hmB : matchingMapC CStr B (0 + 1) ≫ ιB =
        CStr.finProdLift fun j : ULift.{w} (Fin 2) ↦ B.left.δ j.down := by
      dsimp [matchingMapC]; rw [CStr.equalizerLift_ι]
    have hmap : mapMatchingObjCSucc CStr 0 u α h0 hface ≫ ιY =
        ιB ≫ CStr.finProdLift fun j : ULift.{w} (Fin 2) ↦ CStr.finProdπ _ j ≫ u 0 le_rfl := by
      dsimp [mapMatchingObjCSucc]; rw [CStr.equalizerLift_ι]
    rw [Category.assoc, hmY, Category.assoc, hmap, ← Category.assoc, hmB] at h1
    have h2 := congrArg (fun f : B.left _⦋0 + 1⦌ ⟶ CStr.finProdObj _ ↦ f ≫ πY) h1
    rw [Category.assoc, CStr.finProdLift_π, Category.assoc, CStr.finProdLift_π,
      ← Category.assoc _ _ (u 0 le_rfl), CStr.finProdLift_π] at h2
    exact h2.symm
  | succ k =>
    let ιY := CStr.equalizerι (matchingLhs CStr Y k) (matchingRhs CStr Y k)
    let ιB := CStr.equalizerι (matchingLhs CStr B k) (matchingRhs CStr B k)
    let πY := CStr.finProdπ (fun _ : ULift.{w} (Fin (k + 3)) ↦ Y.left _⦋k + 1⦌) (ULift.up i)
    have h1 := congrArg (fun f : B.left _⦋k + 1 + 1⦌ ⟶ matchingObjC CStr Y (k + 1 + 1) ↦
      f ≫ ιY) hw
    have hmY : matchingMapC CStr Y (k + 1 + 1) ≫ ιY =
        CStr.finProdLift fun j : ULift.{w} (Fin (k + 3)) ↦ Y.left.δ j.down := by
      dsimp [matchingMapC]; rw [CStr.equalizerLift_ι]
    have hmB : matchingMapC CStr B (k + 1 + 1) ≫ ιB =
        CStr.finProdLift fun j : ULift.{w} (Fin (k + 3)) ↦ B.left.δ j.down := by
      dsimp [matchingMapC]; rw [CStr.equalizerLift_ι]
    have hmap : mapMatchingObjCSucc CStr (k + 1) u α h0 hface ≫ ιY =
        ιB ≫ CStr.finProdLift fun j : ULift.{w} (Fin (k + 3)) ↦
          CStr.finProdπ _ j ≫ u (k + 1) le_rfl := by
      dsimp [mapMatchingObjCSucc]; rw [CStr.equalizerLift_ι]
    rw [Category.assoc, hmY, Category.assoc, hmap, ← Category.assoc, hmB] at h1
    have h2 := congrArg (fun f : B.left _⦋k + 1 + 1⦌ ⟶ CStr.finProdObj _ ↦ f ≫ πY) h1
    rw [Category.assoc, CStr.finProdLift_π, Category.assoc, CStr.finProdLift_π,
      ← Category.assoc _ _ (u (k + 1) le_rfl), CStr.finProdLift_π] at h2
    exact h2.symm

private lemma forgetGrp_equalizerLift_finProd_pi {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) {B X : C} {ι : Type w} [Finite ι] (Y : ι → C)
    (f g : CStr.finProdObj Y ⟶ B) (k : X ⟶ CStr.finProdObj Y) (hk : k ≫ f = k ≫ g)
    (i : ι) (x : CStr.forgetGrp.obj X) :
    CStr.forgetGrp.map (CStr.finProdπ Y i)
      (CStr.forgetGrp.map (CStr.equalizerι f g)
        (CStr.forgetGrp.map (CStr.equalizerLift f g k hk) x)) =
    CStr.forgetGrp.map (k ≫ CStr.finProdπ Y i) x := by
  rw [← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, ← GrpCat.comp_apply,
    ← CStr.forgetGrp.map_comp, equalizerLift_ι_assoc]

private lemma forgetGrp_matchingMapC_zero_pi {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) (Y : SimplicialObject.Augmented C)
    (x : (((SimplicialObject.Augmented.whiskering C GrpCat.{w}).obj CStr.forgetGrp).obj Y).left
      _⦋0 + 1⦌)
    (i : ULift.{w, 0} (Fin 2)) :
    CStr.forgetGrp.map (CStr.finProdπ _ i)
      (CStr.forgetGrp.map (CStr.equalizerι _ _)
        (CStr.forgetGrp.map (matchingMapC CStr Y 1) x)) =
    (simplicialKernelMap
      (((SimplicialObject.Augmented.whiskering C GrpCat.{w}).obj CStr.forgetGrp).obj Y) 0 x).1
      i.down := by
  let x₀ : CStr.forgetGrp.obj (Y.left _⦋1⦌) := x
  change CStr.forgetGrp.map (CStr.finProdπ _ i)
    (CStr.forgetGrp.map (CStr.equalizerι _ _)
      (CStr.forgetGrp.map (matchingMapC CStr Y 1) x₀)) = _
  dsimp [matchingMapC]
  rw [forgetGrp_equalizerLift_finProd_pi, CStr.finProdLift_π]; rfl

private lemma forgetGrp_matchingMapC_succ_pi {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) (Y : SimplicialObject.Augmented C) (k : ℕ)
    (x : (((SimplicialObject.Augmented.whiskering C GrpCat.{w}).obj CStr.forgetGrp).obj Y).left
      _⦋k + 1 + 1⦌)
    (i : ULift.{w, 0} (Fin (k + 3))) :
    CStr.forgetGrp.map (CStr.finProdπ _ i)
      (CStr.forgetGrp.map (CStr.equalizerι _ _)
        (CStr.forgetGrp.map (matchingMapC CStr Y (k + 2)) x)) =
    (simplicialKernelMap
      (((SimplicialObject.Augmented.whiskering C GrpCat.{w}).obj CStr.forgetGrp).obj Y) (k + 1) x).1
      i.down := by
  let x₀ : CStr.forgetGrp.obj (Y.left _⦋k + 2⦌) := x
  change CStr.forgetGrp.map (CStr.finProdπ _ i)
    (CStr.forgetGrp.map (CStr.equalizerι _ _)
      (CStr.forgetGrp.map (matchingMapC CStr Y (k + 2)) x₀)) = _
  dsimp [matchingMapC]
  rw [forgetGrp_equalizerLift_finProd_pi, CStr.finProdLift_π]; rfl

lemma surjective_forgetGrp_matchingMapC_succ {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) (Y : SimplicialObject.Augmented C) (d : ℕ)
    (hsurj : Function.Surjective (simplicialKernelMap
      (((SimplicialObject.Augmented.whiskering C GrpCat.{w}).obj CStr.forgetGrp).obj Y) d)) :
    Function.Surjective (CStr.forgetGrp.map (matchingMapC CStr Y (d + 1))) := by
  cases d with
  | zero =>
    intro z
    let y : Fin 2 → CStr.forgetGrp.obj (Y.left _⦋0⦌) := fun i ↦
      CStr.forgetGrp.map (CStr.equalizerι _ _ ≫ CStr.finProdπ _ (ULift.up i)) z
    have hy : y ∈ fullMatchingSubgroup
        (((SimplicialObject.Augmented.whiskering C GrpCat.{w}).obj CStr.forgetGrp).obj Y) 0 := by
      change CStr.forgetGrp.map (Y.hom.app (op ⦋0⦌)) (y 0) =
        CStr.forgetGrp.map (Y.hom.app (op ⦋0⦌)) (y 1)
      dsimp [y]
      rw [← GrpCat.comp_apply, ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp,
        ← CStr.forgetGrp.map_comp, Category.assoc, Category.assoc]
      exact DFunLike.congr_fun
        (congrArg GrpCat.Hom.hom (congrArg CStr.forgetGrp.map (CStr.equalizer_condition _ _))) z
    obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
    refine ⟨x, CStr.forgetGrp_equalizer_injective _ _ (CStr.forgetGrp_finProd_injective fun i ↦ ?_)⟩
    have hi := congrFun (congrArg Subtype.val hx) i.down
    dsimp [y] at hi
    rw [CStr.forgetGrp.map_comp, GrpCat.comp_apply] at hi
    exact (forgetGrp_matchingMapC_zero_pi CStr Y x i).trans hi
  | succ k =>
    intro z
    let y : Fin (k + 3) → CStr.forgetGrp.obj (Y.left _⦋k + 1⦌) := fun i ↦
      CStr.forgetGrp.map (CStr.equalizerι _ _ ≫ CStr.finProdπ _ (ULift.up i)) z
    have hy : y ∈ fullMatchingSubgroup
        (((SimplicialObject.Augmented.whiskering C GrpCat.{w}).obj CStr.forgetGrp).obj Y)
          (k + 1) := by
      intro i j hij
      change CStr.forgetGrp.map (Y.left.δ ⟨i.1, _⟩) (y j) =
        CStr.forgetGrp.map (Y.left.δ ⟨j.1 - 1, _⟩) (y i)
      dsimp [y]
      rw [← GrpCat.comp_apply, ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp,
        ← CStr.forgetGrp.map_comp, Category.assoc, Category.assoc]
      let p : MatchingPairIdx k := ULift.up ⟨(i, j), hij⟩
      have hcond := congrArg (· ≫ CStr.finProdπ _ p)
        (CStr.equalizer_condition (matchingLhs CStr Y k) (matchingRhs CStr Y k))
      rw [Category.assoc, Category.assoc] at hcond
      unfold matchingLhs matchingRhs at hcond ⊢
      rw [CStr.finProdLift_π, CStr.finProdLift_π] at hcond
      exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom (congrArg CStr.forgetGrp.map hcond)) z
    obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
    refine ⟨x, CStr.forgetGrp_equalizer_injective _ _ (CStr.forgetGrp_finProd_injective fun i ↦ ?_)⟩
    have hi := congrFun (congrArg Subtype.val hx) i.down
    dsimp [y] at hi
    rw [CStr.forgetGrp.map_comp, GrpCat.comp_apply] at hi
    exact (forgetGrp_matchingMapC_succ_pi CStr Y k x i).trans hi

private lemma truncated_naturality_of_δ_σ {C : Type u} [Category.{v, u} C]
    {B Y : SimplicialObject C} (d : ℕ) (u : (n : ℕ) → (h : n ≤ d) → (B _⦋n⦌ ⟶ Y _⦋n⦌))
    (hface : ∀ (n : ℕ) (hn : n + 1 ≤ d) (i : Fin (n + 2)),
      B.δ i ≫ u n (le_of_lt hn) = u (n + 1) hn ≫ Y.δ i)
    (hdegen : ∀ (n : ℕ) (hn : n + 1 ≤ d) (i : Fin (n + 1)),
      B.σ i ≫ u (n + 1) hn = u n (le_of_lt hn) ≫ Y.σ i)
    {k l : ℕ} (hk : k ≤ d) (hl : l ≤ d) (θ : ⦋k⦌ ⟶ ⦋l⦌) :
    B.map θ.op ≫ u k hk = u l hl ≫ Y.map θ.op := by
  let W : MorphismProperty (SimplexCategory.Truncated d) :=
    fun {a b} f ↦ B.map f.hom.op ≫ u a.obj.len a.property = u b.obj.len b.property ≫ Y.map f.hom.op
  have hmult : W.IsMultiplicative :=
    { id_mem := fun a ↦ by simp [W]
      comp_mem := fun {a b c} f g hf hg ↦ by
        dsimp [W] at hf hg ⊢
        rw [B.map_comp, Y.map_comp, Category.assoc, hf, ← Category.assoc, hg, Category.assoc] }
  have htop : W = ⊤ :=
    SimplexCategory.Truncated.morphismProperty_eq_top W
      (fun n hn i ↦ hface n hn i) (fun n hn i ↦ hdegen n hn i)
  have hmem : W (SimplexCategory.Truncated.Hom.tr θ hk hl) := by rw [htop]; trivial
  exact hmem

private def ExtensionTrunc {C : Type u} [Category.{v, u} C] {A : SimplicialObject C}
    {B Y : SimplicialObject.Augmented C} (aInc : A ⟶ B.left) (α : B.right ⟶ Y.right)
    (a : A ⟶ Y.left) (d : ℕ) : Type v :=
  { u : (n : ℕ) → (h : n ≤ d) → (B.left _⦋n⦌ ⟶ Y.left _⦋n⦌) //
    (∀ (n : ℕ) (hn : n ≤ d), aInc.app (op ⦋n⦌) ≫ u n hn = a.app (op ⦋n⦌)) ∧
    (u 0 (Nat.zero_le d) ≫ Y.hom.app (op ⦋0⦌) = B.hom.app (op ⦋0⦌) ≫ α) ∧
    (∀ (n : ℕ) (hn : n + 1 ≤ d) (i : Fin (n + 2)),
      B.left.δ i ≫ u n (le_of_lt hn) = u (n + 1) hn ≫ Y.left.δ i) ∧
    (∀ (n : ℕ) (hn : n + 1 ≤ d) (i : Fin (n + 1)),
      B.left.σ i ≫ u (n + 1) hn = u n (le_of_lt hn) ≫ Y.left.σ i) }

private theorem simplicialExtensionZero {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) {A : SimplicialObject C}
    {B Y : SimplicialObject.Augmented C} {aInc : A ⟶ B.left}
    (hExt : RelativeFreeExtension CStr aInc)
    (hq₀ : CStr.isCtsEpi (Y.hom.app (op ⦋0⦌)))
    (α : B.right ⟶ Y.right) (a : A ⟶ Y.left)
    (ha_aug : a.app (op ⦋0⦌) ≫ Y.hom.app (op ⦋0⦌) =
      aInc.app (op ⦋0⦌) ≫ B.hom.app (op ⦋0⦌) ≫ α) :
    Nonempty (ExtensionTrunc aInc α a 0) := by
  let iso₀ : B.left _⦋0⦌ ≅ CStr.coprodObj (A _⦋0⦌) (CStr.freeObj (hExt.T 0)) :=
    (hExt.relBasisIso 0).trans
      (CStr.coprodCongr (Iso.refl _) (CStr.freeObjCongr (zeroBasisEquiv hExt.T)))
  have ha₀_inl : aInc.app (op ⦋0⦌) ≫ iso₀.hom =
      CStr.coprodInl (A _⦋0⦌) (CStr.freeObj (hExt.T 0)) := by
    dsimp [iso₀, ContinuousResolutionCat.coprodCongr]
    rw [← Category.assoc, hExt.aInc_comp_relBasisIso_hom 0, CStr.coprodInl_desc, Category.id_comp]
  obtain ⟨u₀', hu₀'_ext, hu₀'_aug⟩ := relative_lifting CStr (Y.hom.app (op ⦋0⦌)) hq₀
    (a.app (op ⦋0⦌)) (iso₀.inv ≫ B.hom.app (op ⦋0⦌) ≫ α)
    (by rw [ha_aug, ← ha₀_inl, Category.assoc, Iso.hom_inv_id_assoc])
  let u₀ : B.left _⦋0⦌ ⟶ Y.left _⦋0⦌ := iso₀.hom ≫ u₀'
  refine ⟨⟨fun n hn ↦ (Nat.eq_zero_of_le_zero hn) ▸ u₀, ?_, ?_, fun _ h ↦ by omega,
    fun _ h ↦ by omega⟩⟩
  · intro n hn
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    dsimp [u₀]; rw [← Category.assoc, ha₀_inl, hu₀'_ext]
  · dsimp [u₀]; rw [Category.assoc, hu₀'_aug, Iso.hom_inv_id_assoc]

private theorem simplicialExtensionSucc {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C) {A : SimplicialObject C}
    {B Y : SimplicialObject.Augmented C} {aInc : A ⟶ B.left}
    (hExt : RelativeFreeExtension CStr aInc)
    (hY : IsResolution
      (((SimplicialObject.Augmented.whiskering C GrpCat.{w}).obj CStr.forgetGrp).obj Y))
    (α : B.right ⟶ Y.right) (a : A ⟶ Y.left)
    (d : ℕ) (ih : ExtensionTrunc aInc α a d) :
    ∃ next : ExtensionTrunc aInc α a (d + 1),
      ∀ (n : ℕ) (hn : n ≤ d), next.1 n (Nat.le_succ_of_le hn) = ih.1 n hn := by
  obtain ⟨uPrev, hExtPrev, hAugPrev, hFacePrev, hDegenPrev⟩ := ih
  let relGenIncl (m : ℕ) : CStr.freeObj (hExt.T m) ⟶ B.left _⦋m⦌ :=
    (CStr.finCoprodι (fun idx : fullIdxType m ↦ CStr.freeObj (hExt.T idx.down.1.1))
        (ULift.up ⟨⟨m, le_rfl⟩, SimplexSurj.id m⟩) ≫
      (CStr.freeObjSigmaIso (fun idx : fullIdxType m ↦ hExt.T idx.down.1.1)).inv) ≫
      (CStr.freeObjCongr (fullBasisEquiv hExt.T m)).inv ≫
      CStr.coprodInr (A _⦋m⦌) (CStr.freeObj (FreeBasisIdx hExt.T m)) ≫
      (hExt.relBasisIso m).inv
  have hrelGenIncl_gen (m : ℕ) (t : hExt.T m) :
      CStr.forgetGrp.map (relGenIncl m) (CStr.freeGen t) =
        CStr.forgetGrp.map
          (CStr.coprodInr (A _⦋m⦌) (CStr.freeObj (FreeBasisIdx hExt.T m)) ≫
            (hExt.relBasisIso m).inv)
          (CStr.freeGen ⟨⟨m, le_rfl⟩, SimplexSurj.id m, t⟩) := by
    dsimp [relGenIncl]
    rw [CStr.forgetGrp.map_comp, GrpCat.comp_apply, CStr.freeObjSigmaIso_inv_gen,
      CStr.forgetGrp.map_comp, GrpCat.comp_apply, CStr.freeObjCongr_inv_gen]; rfl
  let D : Type w := Σ idx : degIdxType (d + 1), hExt.T idx.down.1.1
  let P : C := CStr.coprodObj (A _⦋d + 1⦌) (CStr.freeObj D)
  let isoSplit : B.left _⦋d + 1⦌ ≅ CStr.coprodObj P (CStr.freeObj (hExt.T (d + 1))) :=
    (hExt.relBasisIso (d + 1)).trans <|
      (CStr.coprodCongr (Iso.refl _) ((CStr.freeObjCongr (succBasisEquiv hExt.T d)).trans
        (CStr.freeObjSumIso D (hExt.T (d + 1))))).trans
        (CStr.coprodAssocIso (A _⦋d + 1⦌) (CStr.freeObj D) (CStr.freeObj (hExt.T (d + 1))))
  let iP : P ⟶ B.left _⦋d + 1⦌ := CStr.coprodInl P (CStr.freeObj (hExt.T (d + 1))) ≫ isoSplit.inv
  have hiP_inl : CStr.coprodInl (A _⦋d + 1⦌) (CStr.freeObj D) ≫ iP = aInc.app (op ⦋d + 1⦌) := by
    have hcomp : aInc.app (op ⦋d + 1⦌) ≫ isoSplit.hom =
        CStr.coprodInl (A _⦋d + 1⦌) (CStr.freeObj D) ≫
          CStr.coprodInl P (CStr.freeObj (hExt.T (d + 1))) := by
      dsimp [isoSplit, ContinuousResolutionCat.coprodCongr, ContinuousResolutionCat.coprodAssocIso]
      rw [← Category.assoc, hExt.aInc_comp_relBasisIso_hom (d + 1), CStr.coprodInl_desc_assoc,
        Category.id_comp, CStr.coprodInl_desc]
    rw [← Category.assoc, ← hcomp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hiP_inr_gen (idx : degIdxType (d + 1)) (t : hExt.T idx.down.1.1) :
      CStr.forgetGrp.map (CStr.coprodInr (A _⦋d + 1⦌) (CStr.freeObj D) ≫ iP)
          (CStr.freeGen ⟨idx, t⟩) =
        CStr.forgetGrp.map
          (CStr.coprodInr (A _⦋d + 1⦌) (CStr.freeObj (FreeBasisIdx hExt.T (d + 1))) ≫
            (hExt.relBasisIso (d + 1)).inv)
          (CStr.freeGen ⟨⟨idx.down.1.1, le_of_lt idx.down.1.2⟩, idx.down.2, t⟩) := by
    have hmorph : CStr.coprodInr (A _⦋d + 1⦌) (CStr.freeObj D) ≫ iP =
        (CStr.coprodInl (CStr.freeObj D) (CStr.freeObj (hExt.T (d + 1))) ≫
          (CStr.freeObjSumIso D (hExt.T (d + 1))).inv) ≫
          (CStr.freeObjCongr (succBasisEquiv hExt.T d)).inv ≫
          CStr.coprodInr (A _⦋d + 1⦌) (CStr.freeObj (FreeBasisIdx hExt.T (d + 1))) ≫
          (hExt.relBasisIso (d + 1)).inv := by
      dsimp [iP, isoSplit, ContinuousResolutionCat.coprodCongr,
        ContinuousResolutionCat.coprodAssocIso]
      rw [Category.assoc (CStr.coprodDesc _ _),
        ContinuousResolutionCat.coprodInl_desc_assoc CStr,
        ContinuousResolutionCat.coprodInr_desc_assoc CStr,
        Category.assoc (CStr.coprodInl (CStr.freeObj D) _),
        ContinuousResolutionCat.coprodInr_desc_assoc CStr,
        ← Category.assoc, ← Category.assoc, ← Category.assoc,
        Category.assoc, Category.assoc]
    rw [hmorph, CStr.forgetGrp.map_comp, GrpCat.comp_apply, CStr.freeObjSumIso_inv_inl,
      CStr.forgetGrp.map_comp, GrpCat.comp_apply, CStr.freeObjCongr_inv_gen]; rfl
  let vDeg : CStr.freeObj D ⟶ Y.left _⦋d + 1⦌ :=
    (CStr.freeObjSigmaIso (fun idx : degIdxType (d + 1) ↦ hExt.T idx.down.1.1)).hom ≫
      CStr.finCoprodDesc fun idx ↦
        relGenIncl idx.down.1.1 ≫
          uPrev idx.down.1.1 (Nat.lt_succ_iff.mp idx.down.1.2) ≫ Y.left.map idx.down.2.1.op
  have hvDeg_gen (idx : degIdxType (d + 1)) (t : hExt.T idx.down.1.1) :
      CStr.forgetGrp.map vDeg (CStr.freeGen ⟨idx, t⟩) =
        CStr.forgetGrp.map (Y.left.map idx.down.2.1.op)
          (CStr.forgetGrp.map (uPrev idx.down.1.1 (Nat.lt_succ_iff.mp idx.down.1.2))
            (CStr.forgetGrp.map (relGenIncl idx.down.1.1) (CStr.freeGen t))) := by
    dsimp [vDeg]
    rw [CStr.forgetGrp.map_comp, GrpCat.comp_apply, CStr.freeObjSigmaIso_gen,
      ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp, CStr.finCoprodι_desc,
      CStr.forgetGrp.map_comp, GrpCat.comp_apply, CStr.forgetGrp.map_comp, GrpCat.comp_apply]
  let v : P ⟶ Y.left _⦋d + 1⦌ := CStr.coprodDesc (a.app (op ⦋d + 1⦌)) vDeg
  have hv_face : ∀ i : Fin (d + 2), iP ≫ B.left.δ i ≫ uPrev d le_rfl = v ≫ Y.left.δ i := by
    intro i
    apply CStr.coprod_hom_ext
    · rw [← Category.assoc, ← Category.assoc, hiP_inl,
        ← SimplicialObject.δ_naturality aInc i, Category.assoc, hExtPrev d le_rfl,
        SimplicialObject.δ_naturality a i, ← Category.assoc, CStr.coprodInl_desc]
    · apply CStr.freeObj_hom_ext
      rintro ⟨idx, t⟩
      let fac := epiMonoFactorization (SimplexCategory.δ i ≫ idx.down.2.1)
      have hm : idx.down.1.1 ≤ d := Nat.lt_succ_iff.mp idx.down.1.2
      have hfac : SimplexCategory.δ i ≫ idx.down.2.1 = fac.2.1.1 ≫ fac.2.2.1 :=
        (epiMonoFactorization_fac _).symm
      have hq : fac.1 ≤ d := le_trans fac.2.2.le hm
      dsimp [SimplicialObject.δ]
      rw [CStr.forgetGrp.map_comp, GrpCat.comp_apply, CStr.forgetGrp.map_comp, GrpCat.comp_apply,
        ← GrpCat.comp_apply (CStr.forgetGrp.map (CStr.coprodInr _ _)), ← CStr.forgetGrp.map_comp,
        hiP_inr_gen, CStr.forgetGrp.map_comp, GrpCat.comp_apply,
        hExt.map_relBasisGen (le_of_lt idx.down.1.2) idx.down.2 t
          (SimplexCategory.δ i) fac.2.1 fac.2.2 hfac,
        ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp,
        truncated_naturality_of_δ_σ d uPrev hFacePrev hDegenPrev le_rfl hq fac.2.1.1,
        CStr.forgetGrp.map_comp, GrpCat.comp_apply,
        ← GrpCat.comp_apply (CStr.forgetGrp.map (B.left.map fac.2.2.1.op)),
        ← CStr.forgetGrp.map_comp,
        truncated_naturality_of_δ_σ d uPrev hFacePrev hDegenPrev hq hm fac.2.2.1,
        CStr.forgetGrp.map_comp, GrpCat.comp_apply,
        ← GrpCat.comp_apply (CStr.forgetGrp.map (Y.left.map fac.2.2.1.op)),
        ← CStr.forgetGrp.map_comp, ← Y.left.map_comp, ← op_comp, ← hfac, op_comp,
        Y.left.map_comp, CStr.forgetGrp.map_comp, GrpCat.comp_apply, ← hrelGenIncl_gen _ t,
        ← hvDeg_gen idx t, ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp,
        ← Category.assoc, CStr.coprodInr_desc]
  let liftIdx (i : Fin (d + 1)) (idx : fullIdxType d) : degIdxType (d + 1) :=
    ULift.up ⟨⟨idx.down.1.1, Nat.lt_succ_of_le idx.down.1.2⟩,
      (SimplexSurj.ofSimplexSigma i).comp idx.down.2⟩
  let liftFree (i : Fin (d + 1)) : CStr.freeObj (FreeBasisIdx hExt.T d) ⟶ P :=
    (CStr.freeObjCongr (fullBasisEquiv hExt.T d)).hom ≫
      (CStr.freeObjSigmaIso (fun idx : fullIdxType d ↦ hExt.T idx.down.1.1)).hom ≫
      (CStr.finCoprodDesc fun idx ↦
        CStr.finCoprodι (fun idx' : degIdxType (d + 1) ↦ CStr.freeObj (hExt.T idx'.down.1.1))
          (liftIdx i idx)) ≫
      (CStr.freeObjSigmaIso (fun idx' : degIdxType (d + 1) ↦ hExt.T idx'.down.1.1)).inv ≫
      CStr.coprodInr (A _⦋d + 1⦌) (CStr.freeObj D)
  let liftSigma (i : Fin (d + 1)) : B.left _⦋d⦌ ⟶ P :=
    (hExt.relBasisIso d).hom ≫
      CStr.coprodDesc (A.σ i ≫ CStr.coprodInl (A _⦋d + 1⦌) (CStr.freeObj D)) (liftFree i)
  have hlift_iP (i : Fin (d + 1)) : liftSigma i ≫ iP = B.left.σ i := by
    dsimp [liftSigma]
    rw [Category.assoc, ← Iso.eq_inv_comp]
    apply CStr.coprod_hom_ext
    · rw [CStr.coprodInl_desc_assoc, Category.assoc, hiP_inl,
        ← hExt.aInc_comp_relBasisIso_hom d, Category.assoc, Iso.hom_inv_id_assoc,
        SimplicialObject.σ_naturality aInc i]
    · apply CStr.freeObj_hom_ext
      rintro ⟨⟨m, hm⟩, τ, t⟩
      dsimp only at τ t
      rw [CStr.coprodInr_desc_assoc]
      dsimp [liftFree]
      rw [Category.assoc, CStr.forgetGrp.map_comp, GrpCat.comp_apply,
        CStr.freeObjCongr_gen, CStr.forgetGrp.map_comp, GrpCat.comp_apply]
      dsimp [fullBasisEquiv]
      rw [CStr.forgetGrp.map_comp, GrpCat.comp_apply, CStr.forgetGrp.map_comp, GrpCat.comp_apply,
        CStr.freeObjSigmaIso_gen,
        ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp,
        ← GrpCat.comp_apply (CStr.forgetGrp.map (CStr.finCoprodι _ _)), ← CStr.forgetGrp.map_comp,
        ← Category.assoc (CStr.finCoprodι _ _), CStr.finCoprodι_desc,
        ← Category.assoc (CStr.finCoprodι _ _), CStr.forgetGrp.map_comp, GrpCat.comp_apply,
        CStr.forgetGrp.map_comp, GrpCat.comp_apply,
        CStr.freeObjSigmaIso_inv_gen,
        ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp,
        ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp]
      change (ConcreteCategory.hom
        (CStr.forgetGrp.map (CStr.coprodInr (A _⦋d + 1⦌) (CStr.freeObj D) ≫ iP))) _ = _
      rw [hiP_inr_gen]
      dsimp [liftIdx, SimplicialObject.σ]
      have hL := hExt.map_relBasisGen (Nat.le_succ_of_le hm)
        ((SimplexSurj.ofSimplexSigma i).comp τ) t (𝟙 ⦋d + 1⦌)
        ((SimplexSurj.ofSimplexSigma i).comp τ) (SimplexMono.id m) (by simp [SimplexMono.id])
      rw [op_id, B.left.map_id, CStr.forgetGrp.map_id, ConcreteCategory.id_apply] at hL
      rw [hL, ← Category.assoc (CStr.coprodInr _ _),
        CStr.forgetGrp.map_comp (CStr.coprodInr _ _ ≫ _), GrpCat.comp_apply,
        hExt.map_relBasisGen hm τ t (SimplexCategory.σ i)
          ((SimplexSurj.ofSimplexSigma i).comp τ) (SimplexMono.id m) (by
            simp [SimplexSurj.comp, SimplexSurj.ofSimplexSigma, SimplexMono.id])]
  have hv_degen (i : Fin (d + 1)) : liftSigma i ≫ v = uPrev d le_rfl ≫ Y.left.σ i := by
    dsimp [liftSigma]
    rw [Category.assoc, ← Iso.eq_inv_comp]
    apply CStr.coprod_hom_ext
    · rw [CStr.coprodInl_desc_assoc, Category.assoc, CStr.coprodInl_desc,
        ← hExt.aInc_comp_relBasisIso_hom d, Category.assoc, Iso.hom_inv_id_assoc,
        SimplicialObject.σ_naturality a i, ← Category.assoc, hExtPrev d le_rfl]
    · apply CStr.freeObj_hom_ext
      rintro ⟨p, τ, t⟩
      have hm : p.1 ≤ d := p.2
      rw [CStr.coprodInr_desc_assoc]
      dsimp [liftFree, v]
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, CStr.coprodInr_desc,
        CStr.forgetGrp.map_comp, GrpCat.comp_apply, CStr.forgetGrp.map_comp, GrpCat.comp_apply,
        CStr.freeObjCongr_gen, CStr.forgetGrp.map_comp, GrpCat.comp_apply]
      dsimp [fullBasisEquiv]
      rw [CStr.freeObjSigmaIso_gen, ← GrpCat.comp_apply, ← CStr.forgetGrp.map_comp,
        ← GrpCat.comp_apply (CStr.forgetGrp.map (CStr.finCoprodι _ _)), ← CStr.forgetGrp.map_comp,
        ← Category.assoc (CStr.finCoprodι _ _), CStr.finCoprodι_desc,
        ← Category.assoc (CStr.finCoprodι _ _), CStr.forgetGrp.map_comp, GrpCat.comp_apply,
        CStr.freeObjSigmaIso_inv_gen, hvDeg_gen]
      dsimp [liftIdx, SimplexSurj.comp, SimplexSurj.ofSimplexSigma, SimplicialObject.σ]
      clear hlift_iP liftSigma liftFree
      have hRel := hExt.map_relBasisGen hm τ t (𝟙 ⦋d⦌) τ (SimplexMono.id p.1)
        (by simp [SimplexMono.id])
      rw [op_id, B.left.map_id, CStr.forgetGrp.map_id, ConcreteCategory.id_apply] at hRel
      rw [SimplexMono.id, op_id, B.left.map_id, CStr.forgetGrp.map_id,
        ConcreteCategory.id_apply] at hRel
      rw [hrelGenIncl_gen p.1 t, Y.left.map_comp,
        CStr.forgetGrp.map_comp, GrpCat.comp_apply,
        ← GrpCat.comp_apply (CStr.forgetGrp.map (uPrev p.1 hm)),
        ← CStr.forgetGrp.map_comp,
        ← truncated_naturality_of_δ_σ d uPrev hFacePrev hDegenPrev le_rfl hm τ.1,
        CStr.forgetGrp.map_comp, GrpCat.comp_apply,
        ← hRel,
        CStr.forgetGrp.map_comp, GrpCat.comp_apply,
        CStr.forgetGrp.map_comp, GrpCat.comp_apply,
        CStr.forgetGrp.map_comp, GrpCat.comp_apply,
        CStr.forgetGrp.map_comp, GrpCat.comp_apply]
  let cNext : B.left _⦋d + 1⦌ ⟶ matchingObjC CStr Y (d + 1) :=
    matchingMapC CStr B (d + 1) ≫ mapMatchingObjCSucc CStr d uPrev α hAugPrev hFacePrev
  have hv_match : v ≫ matchingMapC CStr Y (d + 1) =
      CStr.coprodInl P (CStr.freeObj (hExt.T (d + 1))) ≫ isoSplit.inv ≫ cNext := by
    rw [← Category.assoc]
    exact matchingMapC_succ_eq_of_face CStr d uPrev α hAugPrev hFacePrev iP v hv_face
  obtain ⟨uNext', huNext'_ext, huNext'_match⟩ := relative_lifting CStr
    (matchingMapC CStr Y (d + 1)) (surjective_forgetGrp_matchingMapC_succ CStr Y d (hY.2 d))
    v (isoSplit.inv ≫ cNext) hv_match
  let uNext : B.left _⦋d + 1⦌ ⟶ Y.left _⦋d + 1⦌ := isoSplit.hom ≫ uNext'
  have huNext_iP : iP ≫ uNext = v := by
    dsimp [iP, uNext]; rw [Category.assoc, Iso.inv_hom_id_assoc, huNext'_ext]
  have huNext_face : ∀ i : Fin (d + 2), B.left.δ i ≫ uPrev d le_rfl = uNext ≫ Y.left.δ i := by
    intro i
    apply face_eq_of_matchingMapC_succ_eq CStr d uPrev α hAugPrev hFacePrev uNext
    dsimp [uNext]; rw [Category.assoc, huNext'_match, Iso.hom_inv_id_assoc]
  let uCur : (n : ℕ) → n ≤ d + 1 → (B.left _⦋n⦌ ⟶ Y.left _⦋n⦌) :=
    fun n hn ↦ if h : n ≤ d then uPrev n h else (by omega : n = d + 1) ▸ uNext
  refine ⟨⟨uCur, ?_, ?_, ?_, ?_⟩, fun n hn ↦ by dsimp only [uCur]; simp only [hn, ↓reduceDIte]⟩
  · intro n hn
    dsimp only [uCur]
    by_cases h : n ≤ d
    · simp only [h, ↓reduceDIte]
      exact hExtPrev n h
    · simp only [h, ↓reduceDIte]
      obtain rfl : n = d + 1 := by omega
      rw [← hiP_inl, Category.assoc, huNext_iP]; exact CStr.coprodInl_desc _ _
  · dsimp only [uCur]
    simp only [Nat.zero_le, ↓reduceDIte]
    exact hAugPrev
  · intro n hn i
    dsimp only [uCur]
    have h₁ : n ≤ d := Nat.le_of_succ_le_succ hn
    simp only [h₁, ↓reduceDIte]
    by_cases h₂ : n + 1 ≤ d
    · simp only [h₂, ↓reduceDIte]
      exact hFacePrev n h₂ i
    · simp only [h₂, ↓reduceDIte]
      obtain rfl : n = d := by omega
      exact huNext_face i
  · intro n hn i
    dsimp only [uCur]
    have h₁ : n ≤ d := Nat.le_of_succ_le_succ hn
    simp only [h₁, ↓reduceDIte]
    by_cases h₂ : n + 1 ≤ d
    · simp only [h₂, ↓reduceDIte]
      exact hDegenPrev n h₂ i
    · simp only [h₂, ↓reduceDIte]
      obtain rfl : n = d := by omega
      rw [← hlift_iP i, Category.assoc, huNext_iP]; exact hv_degen i

/-- **Lemma 3.3 (Simplicial extension):**
Let `aInc : A ⟶ B.left` be a relative free extension (Definition 3.2), `Y_• → H` a resolution
(`IsResolution`), and `α : B.right ⟶ Y.right` a morphism. Every simplicial morphism
`a : A ⟶ Y.left` over `α` extends to an augmented simplicial morphism `u : B ⟶ Y` over `α`. -/
theorem simplicial_extension {C : Type u} [Category.{v, u} C]
    (CStr : ContinuousResolutionCat.{u, v, w} C)
    {A : SimplicialObject C} {B Y : SimplicialObject.Augmented C}
    {aInc : A ⟶ B.left} (hExt : RelativeFreeExtension CStr aInc)
    (hY : IsResolution
      (((SimplicialObject.Augmented.whiskering C GrpCat.{w}).obj CStr.forgetGrp).obj Y))
    (α : B.right ⟶ Y.right) (a : A ⟶ Y.left)
    (ha_aug : a.app (op ⦋0⦌) ≫ Y.hom.app (op ⦋0⦌) =
      aInc.app (op ⦋0⦌) ≫ B.hom.app (op ⦋0⦌) ≫ α) :
    ∃ u : B ⟶ Y, u.right = α ∧ aInc ≫ u.left = a := by
  have hq₀ : CStr.isCtsEpi (Y.hom.app (op ⦋0⦌)) := fun y ↦ hY.1 y
  let seq : (d : ℕ) → ExtensionTrunc aInc α a d :=
    Nat.rec (Classical.choice (simplicialExtensionZero CStr hExt hq₀ α a ha_aug))
      (fun d prev ↦ Classical.choose (simplicialExtensionSucc CStr hExt hY α a d prev))
  let uDeg : (n : ℕ) → (B.left _⦋n⦌ ⟶ Y.left _⦋n⦌) := fun n ↦ (seq n).1 n le_rfl
  have huDeg_face (n : ℕ) (i : Fin (n + 2)) :
      B.left.δ i ≫ uDeg n = uDeg (n + 1) ≫ Y.left.δ i := by
    have hstep : (seq (n + 1)).1 n (Nat.le_succ n) = uDeg n :=
      Classical.choose_spec (simplicialExtensionSucc CStr hExt hY α a n (seq n)) n le_rfl
    simpa only [uDeg, hstep] using (seq (n + 1)).2.2.2.1 n le_rfl i
  have huDeg_degen (n : ℕ) (i : Fin (n + 1)) :
      B.left.σ i ≫ uDeg (n + 1) = uDeg n ≫ Y.left.σ i := by
    have hstep : (seq (n + 1)).1 n (Nat.le_succ n) = uDeg n :=
      Classical.choose_spec (simplicialExtensionSucc CStr hExt hY α a n (seq n)) n le_rfl
    simpa only [uDeg, hstep] using (seq (n + 1)).2.2.2.2 n le_rfl i
  let uLeft : B.left ⟶ Y.left :=
    { app := fun n ↦ uDeg n.unop.len
      naturality := fun {m n} f ↦ by
        rcases m with ⟨m⟩; rcases n with ⟨n⟩; rcases f with ⟨θ⟩
        exact truncated_naturality_of_δ_σ (max m.len n.len) (fun k _ ↦ uDeg k)
          (fun k _ i ↦ huDeg_face k i) (fun k _ i ↦ huDeg_degen k i)
          (le_max_right m.len n.len) (le_max_left m.len n.len) θ }
  refine ⟨⟨uLeft, α, ?_⟩, rfl, ?_⟩
  · ext ⟨n⟩ : 2
    let ι₀ : ⦋0⦌ ⟶ n := SimplexCategory.const ⦋0⦌ n 0
    have hB : B.left.map ι₀.op ≫ B.hom.app (op ⦋0⦌) = B.hom.app (op n) := by simp
    have hY0 : Y.left.map ι₀.op ≫ Y.hom.app (op ⦋0⦌) = Y.hom.app (op n) := by simp
    dsimp [uLeft]
    rw [← hY0, ← Category.assoc, ← uLeft.naturality ι₀.op, Category.assoc]
    dsimp [uLeft]
    rw [(seq 0).2.2.1, ← Category.assoc, hB]
  · ext ⟨n⟩ : 2
    exact (seq n.len).2.1 n.len le_rfl

end SimplicialExtension

end Papers.arxiv_2609_21513
