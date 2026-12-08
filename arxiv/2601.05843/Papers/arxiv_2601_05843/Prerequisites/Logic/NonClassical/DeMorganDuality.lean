/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Düntsch, Ewa Orłowska, "Discrete
   dualities for some algebras from rough sets", arXiv:2601.05843 (v1),
   https://arxiv.org/abs/2601.05843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.ModalAlgebra
public import PaperLib.Order.Lattice.InvolutionLattice
public import Mathlib.Order.UpperLower.CompleteLattice

/-!
# De Morgan Frames, Complex Algebras, and Discrete Duality for De Morgan Algebras

This module develops De Morgan frames (partially ordered sets equipped with an order-reversing
involution), bundled De Morgan algebra homomorphisms and isomorphisms, complex De Morgan algebras of
upper sets, canonical prime-filter De Morgan frames, discrete Stone-type duality embeddings, and
nontrivial non-Boolean separation witnesses, formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `DeMorganFrame`, `DeMorganFrame.negOp`, `DeMorganFrameEmbedding`: De Morgan frames and
  involution-preserving order embeddings.
- `DeMorganHomClass`, `DeMorganHom`, `DeMorganEquiv`: bundled homomorphisms and isomorphisms of
  De Morgan algebras.
- `InvolutionLattice.instOrderDual`, `InvolutionLattice.DeMorganAlgebra.instOrderDual`,
  `UpperSet.instInvolutionLattice`, `UpperSet.instDeMorganAlgebra`: order-dual involution lattices
  and complex De Morgan algebras of upper sets on a De Morgan frame.
- `InvolutionLattice.DeMorganAlgebra.negPrimeFilter`,
  `InvolutionLattice.DeMorganAlgebra.instDeMorganFramePrimeFilter`: canonical prime-filter De
  Morgan frame of a De Morgan algebra.
- `InvolutionLattice.DeMorganAlgebra.stoneDeMorganHom`,
  `DeMorganFrame.principalPrimeFilterEmbedding`: discrete Stone-type duality embeddings for De
  Morgan algebras and De Morgan frames.

## Main results

- `InvolutionLattice.DeMorganAlgebra.stoneDeMorganHom_le_iff`,
  `InvolutionLattice.DeMorganAlgebra.stoneDeMorganHom_injective`: order-reflection and injectivity
  of the Stone-type De Morgan algebra representation.
- `DeMorganFrame.principalPrimeFilterEmbedding_injective`: injectivity of the canonical
  principal prime-filter embedding of a De Morgan frame.
- `InvolutionLattice.DeMorganAlgebra.exists_nontrivial_deMorganAlgebra_not_boolean`,
  `InvolutionLattice.DeMorganAlgebra.exists_nontrivial_deMorganAlgebra_not_kleene`: nontrivial
  non-Boolean and non-Kleene separation witnesses for De Morgan algebras.

## References

- A. Białynicki-Birula and H. Rasiowa, *On the Representation of Quasi-Boolean Algebras*,
  Bull. Acad. Polon. Sci. Cl. III **5** (1957), 259–261.
- J. M. Dunn, *A relational representation of quasi-Boolean algebras*, Notre Dame J. Formal Logic
  **23** (1982), no. 4, 353–357, doi:10.1305/ndjfl/1093870147.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press (2002), doi:10.1017/CBO9780511809088, ISBN 0-521-78451-4.
-/

public section

/-! ### De Morgan frames and frame embeddings -/

section Frames

/-- A **De Morgan frame** is a partially ordered set $(X, \le)$ equipped with an order-reversing
involution $g : X \to X$ ($g(g(x)) = x$ and $x \le y \implies g(y) \le g(x)$). -/
class DeMorganFrame (X : Type*) extends PartialOrder X where
  /-- The order-reversing frame involution $g : X \to X$. -/
  negOp : X → X
  /-- Involutivity of the frame involution: $g(g(x)) = x$. -/
  negOp_negOp (x : X) : negOp (negOp x) = x
  /-- Antitonicity of the frame involution: $x \le y \implies g(y) \le g(x)$. -/
  negOp_antitone : ∀ ⦃x y : X⦄, x ≤ y → negOp y ≤ negOp x

attribute [simp, grind =] DeMorganFrame.negOp_negOp

namespace DeMorganFrame

/-- Two De Morgan frame structures on `X` coincide if they induce the same partial order and the
same frame involution. -/
@[ext]
theorem ext {X : Type*} {F₁ F₂ : DeMorganFrame X}
    (h_le : ∀ x y : X, F₁.le x y ↔ F₂.le x y) (h_neg : ∀ x : X, F₁.negOp x = F₂.negOp x) :
    F₁ = F₂ := by
  have hp : F₁.toPartialOrder = F₂.toPartialOrder := PartialOrder.ext h_le
  cases F₁
  cases F₂
  cases hp
  cases funext h_neg
  rfl

section Basic

variable {X : Type*} [DeMorganFrame X]

/-- The frame involution on a De Morgan frame is antitone. -/
lemma antitone_negOp : Antitone (@negOp X _) :=
  fun _ _ h ↦ negOp_antitone h

/-- The frame involution on a De Morgan frame is involutive (`Function.Involutive`). -/
lemma negOp_involutive : Function.Involutive (@negOp X _) :=
  negOp_negOp

/-- The frame involution on a De Morgan frame is bijective. -/
lemma negOp_bijective : Function.Bijective (@negOp X _) :=
  negOp_involutive.bijective

/-- Injectivity equivalence for `DeMorganFrame.negOp`: $g(x) = g(y) \iff x = y$. -/
@[simp]
lemma negOp_inj {x y : X} : negOp x = negOp y ↔ x = y :=
  negOp_involutive.injective.eq_iff

/-- Order-reversal equivalence for `DeMorganFrame.negOp`: $g(x) \le g(y) \iff y \le x$. -/
@[simp]
lemma negOp_le_negOp_iff {x y : X} : negOp x ≤ negOp y ↔ y ≤ x :=
  ⟨fun h ↦ by simpa using negOp_antitone h, fun h ↦ negOp_antitone h⟩

/-- Galois-like equivalence $g(x) \le y \iff g(y) \le x$ on a De Morgan frame. -/
lemma negOp_le_iff_le_negOp {x y : X} : negOp x ≤ y ↔ negOp y ≤ x :=
  ⟨fun h ↦ by simpa using negOp_antitone h, fun h ↦ by simpa using negOp_antitone h⟩

/-- Dual Galois-like equivalence $x \le g(y) \iff y \le g(x)$ on a De Morgan frame. -/
lemma le_negOp_iff_negOp_le {x y : X} : x ≤ negOp y ↔ y ≤ negOp x :=
  ⟨fun h ↦ by simpa using negOp_antitone h, fun h ↦ by simpa using negOp_antitone h⟩

end Basic

end DeMorganFrame

/-- An order embedding between De Morgan frames that commutes with the frame involution
`DeMorganFrame.negOp`. -/
structure DeMorganFrameEmbedding (X Y : Type*) [DeMorganFrame X] [DeMorganFrame Y]
    extends X ↪o Y where
  /-- A De Morgan frame embedding commutes with `DeMorganFrame.negOp`. -/
  map_negOp' : ∀ x : X,
    toRelEmbedding (DeMorganFrame.negOp x) = DeMorganFrame.negOp (toRelEmbedding x)

namespace DeMorganFrameEmbedding

variable {X Y Z W : Type*} [DeMorganFrame X] [DeMorganFrame Y] [DeMorganFrame Z]
  [DeMorganFrame W]

/-- Forgetting `map_negOp'` from `DeMorganFrameEmbedding X Y` to `X ↪o Y` is injective. -/
lemma toRelEmbedding_injective :
    Function.Injective (toRelEmbedding : DeMorganFrameEmbedding X Y → (X ↪o Y))
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `DFunLike` instance for De Morgan frame embeddings. -/
instance instFunLike : FunLike (DeMorganFrameEmbedding X Y) X Y where
  coe f := f.toFun
  coe_injective := DFunLike.coe_injective.comp toRelEmbedding_injective

/-- `EmbeddingLike` instance for De Morgan frame embeddings. -/
instance instEmbeddingLike : EmbeddingLike (DeMorganFrameEmbedding X Y) X Y where
  injective' f := f.inj'

/-- `OrderHomClass` instance for De Morgan frame embeddings. -/
instance instOrderHomClass : OrderHomClass (DeMorganFrameEmbedding X Y) X Y where
  map_rel f _ _ h := f.map_rel_iff'.mpr h

/-- Coercing the underlying order embedding of `f` agrees with `⇑f`. -/
@[simp, grind =]
lemma coe_toRelEmbedding (f : DeMorganFrameEmbedding X Y) : ⇑f.toRelEmbedding = f := rfl

/-- Coercion of `DeMorganFrameEmbedding.mk f hf` equals `⇑f`. -/
@[simp, grind =]
lemma coe_mk (f : X ↪o Y) (hf) : ⇑(DeMorganFrameEmbedding.mk f hf) = f := rfl

/-- Two De Morgan frame embeddings are equal if they agree pointwise. -/
@[ext]
theorem ext {f g : DeMorganFrameEmbedding X Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- A De Morgan frame embedding commutes with `DeMorganFrame.negOp`. -/
@[simp, grind =]
lemma map_negOp (f : DeMorganFrameEmbedding X Y) (x : X) :
    f (DeMorganFrame.negOp x) = DeMorganFrame.negOp (f x) :=
  f.map_negOp' x

/-- A De Morgan frame embedding preserves and reflects the partial order. -/
@[simp, grind =]
lemma map_le_map_iff (f : DeMorganFrameEmbedding X Y) {x y : X} : f x ≤ f y ↔ x ≤ y :=
  f.toRelEmbedding.map_rel_iff

/-- The underlying function of a De Morgan frame embedding is injective. -/
lemma injective (f : DeMorganFrameEmbedding X Y) : Function.Injective f :=
  f.toRelEmbedding.injective

variable (X) in
/-- The identity De Morgan frame embedding on a De Morgan frame `X`. -/
@[expose] protected def refl : DeMorganFrameEmbedding X X where
  toRelEmbedding := RelEmbedding.refl (· ≤ ·)
  map_negOp' _ := rfl

/-- Coercion of `DeMorganFrameEmbedding.refl X` is the identity function. -/
@[simp, grind =]
lemma coe_refl : ⇑(DeMorganFrameEmbedding.refl X) = _root_.id := rfl

/-- Evaluation of `DeMorganFrameEmbedding.refl X` returns its argument unchanged. -/
@[simp, grind =]
lemma refl_apply (x : X) : DeMorganFrameEmbedding.refl X x = x := rfl

/-- Composition of De Morgan frame embeddings. -/
@[expose] def trans (f : DeMorganFrameEmbedding X Y) (g : DeMorganFrameEmbedding Y Z) :
    DeMorganFrameEmbedding X Z where
  toRelEmbedding := f.toRelEmbedding.trans g.toRelEmbedding
  map_negOp' x := by
    change g (f (DeMorganFrame.negOp x)) = DeMorganFrame.negOp (g (f x))
    rw [map_negOp, map_negOp]

/-- Coercion of composed De Morgan frame embeddings is function composition. -/
@[simp, grind =]
lemma coe_trans (f : DeMorganFrameEmbedding X Y) (g : DeMorganFrameEmbedding Y Z) :
    ⇑(f.trans g) = g ∘ f := rfl

/-- Pointwise evaluation of composed De Morgan frame embeddings. -/
@[simp, grind =]
lemma trans_apply (f : DeMorganFrameEmbedding X Y) (g : DeMorganFrameEmbedding Y Z) (x : X) :
    f.trans g x = g (f x) := rfl

/-- Composition of De Morgan frame embeddings is associative. -/
@[simp, grind =]
lemma trans_assoc (f : DeMorganFrameEmbedding X Y) (g : DeMorganFrameEmbedding Y Z)
    (h : DeMorganFrameEmbedding Z W) :
    (f.trans g).trans h = f.trans (g.trans h) := rfl

/-- Left identity law for De Morgan frame embedding composition. -/
@[simp, grind =]
lemma refl_trans (f : DeMorganFrameEmbedding X Y) :
    (DeMorganFrameEmbedding.refl X).trans f = f := rfl

/-- Right identity law for De Morgan frame embedding composition. -/
@[simp, grind =]
lemma trans_refl (f : DeMorganFrameEmbedding X Y) :
    f.trans (DeMorganFrameEmbedding.refl Y) = f := rfl

end DeMorganFrameEmbedding

end Frames

/-! ### Bundled De Morgan algebra homomorphisms and isomorphisms -/

section Morphisms

/-- `DeMorganHomClass F A B` asserts that `F` is a type of bounded lattice homomorphisms
commuting with the De Morgan involution `InvolutionLattice.inv`. -/
class DeMorganHomClass (F A B : Type*) [InvolutionLattice.DeMorganAlgebra A]
    [InvolutionLattice.DeMorganAlgebra B] [FunLike F A B] : Prop
    extends BoundedLatticeHomClass F A B where
  /-- A De Morgan homomorphism preserves `InvolutionLattice.inv`. -/
  map_inv (f : F) (a : A) : f (InvolutionLattice.inv a) = InvolutionLattice.inv (f a)

attribute [simp, grind =] DeMorganHomClass.map_inv

/-- Bundled De Morgan algebra homomorphisms from `A` to `B`, i.e., bounded lattice homomorphisms
commuting with `InvolutionLattice.inv`. -/
structure DeMorganHom (A B : Type*) [InvolutionLattice.DeMorganAlgebra A]
    [InvolutionLattice.DeMorganAlgebra B] extends BoundedLatticeHom A B where
  /-- A De Morgan homomorphism preserves `InvolutionLattice.inv`. -/
  map_inv' : ∀ a : A, toFun (InvolutionLattice.inv a) = InvolutionLattice.inv (toFun a)

namespace DeMorganHom

variable {A B C D : Type*} [InvolutionLattice.DeMorganAlgebra A]
  [InvolutionLattice.DeMorganAlgebra B] [InvolutionLattice.DeMorganAlgebra C]
  [InvolutionLattice.DeMorganAlgebra D]

/-- `DFunLike` instance for bundled De Morgan homomorphisms. -/
instance instFunLike : FunLike (DeMorganHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ := f
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ := g
    congr

/-- `DeMorganHomClass` instance for bundled De Morgan homomorphisms. -/
instance instDeMorganHomClass : DeMorganHomClass (DeMorganHom A B) A B where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'
  map_inv f := f.map_inv'

/-- The underlying function `f.toFun` of a De Morgan homomorphism equals its coercion `⇑f`. -/
@[simp, grind =]
lemma toFun_eq_coe (f : DeMorganHom A B) : f.toFun = f := rfl

/-- Coercing the underlying bounded lattice homomorphism of `f` agrees with `⇑f`. -/
@[simp, grind =]
lemma coe_toBoundedLatticeHom (f : DeMorganHom A B) : ⇑f.toBoundedLatticeHom = f := rfl

/-- Coercion of `DeMorganHom.mk f hf` equals `⇑f`. -/
@[simp, grind =]
lemma coe_mk (f : BoundedLatticeHom A B) (hf) : ⇑(DeMorganHom.mk f hf) = f := rfl

/-- Two De Morgan homomorphisms are equal if they agree pointwise. -/
@[ext]
theorem ext {f g : DeMorganHom A B} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

/-- A bundled De Morgan homomorphism preserves `InvolutionLattice.inv`. -/
@[grind =]
protected lemma map_inv (f : DeMorganHom A B) (a : A) :
    f (InvolutionLattice.inv a) = InvolutionLattice.inv (f a) :=
  DeMorganHomClass.map_inv f a

variable (A) in
/-- The identity De Morgan homomorphism on a De Morgan algebra `A`. -/
@[expose] protected def id : DeMorganHom A A where
  toBoundedLatticeHom := BoundedLatticeHom.id A
  map_inv' _ := rfl

/-- Default `Inhabited` instance on endomorphisms `DeMorganHom A A` via `DeMorganHom.id A`. -/
instance instInhabited : Inhabited (DeMorganHom A A) := ⟨DeMorganHom.id A⟩

/-- Coercion of `DeMorganHom.id A` is the identity function. -/
@[simp, grind =]
lemma coe_id : ⇑(DeMorganHom.id A) = _root_.id := rfl

/-- Evaluation of `DeMorganHom.id A` returns its argument unchanged. -/
@[simp, grind =]
lemma id_apply (a : A) : DeMorganHom.id A a = a := rfl

/-- Composition of De Morgan homomorphisms. -/
@[expose] def comp (g : DeMorganHom B C) (f : DeMorganHom A B) : DeMorganHom A C where
  toBoundedLatticeHom := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  map_inv' a := by
    change g (f (InvolutionLattice.inv a)) = InvolutionLattice.inv (g (f a))
    rw [DeMorganHomClass.map_inv, DeMorganHomClass.map_inv]

/-- Coercion of composed De Morgan homomorphisms is function composition. -/
@[simp, grind =]
lemma coe_comp (g : DeMorganHom B C) (f : DeMorganHom A B) : ⇑(g.comp f) = g ∘ f := rfl

/-- Pointwise evaluation of composed De Morgan homomorphisms. -/
@[simp, grind =]
lemma comp_apply (g : DeMorganHom B C) (f : DeMorganHom A B) (a : A) : g.comp f a = g (f a) := rfl

/-- Composition of De Morgan homomorphisms is associative. -/
@[simp, grind =]
lemma comp_assoc (h : DeMorganHom C D) (g : DeMorganHom B C) (f : DeMorganHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Composing a De Morgan homomorphism on the right with `DeMorganHom.id` is the identity. -/
@[simp, grind =]
lemma comp_id (f : DeMorganHom A B) : f.comp (DeMorganHom.id A) = f := rfl

/-- Composing a De Morgan homomorphism on the left with `DeMorganHom.id` is the identity. -/
@[simp, grind =]
lemma id_comp (f : DeMorganHom A B) : (DeMorganHom.id B).comp f = f := rfl

end DeMorganHom

/-- Bundled De Morgan algebra isomorphisms from `A` to `B`, extending order isomorphisms `A ≃o B`
with preservation of `InvolutionLattice.inv`. -/
structure DeMorganEquiv (A B : Type*) [InvolutionLattice.DeMorganAlgebra A]
    [InvolutionLattice.DeMorganAlgebra B] extends A ≃o B where
  /-- A De Morgan isomorphism preserves `InvolutionLattice.inv`. -/
  map_inv' : ∀ a : A, toFun (InvolutionLattice.inv a) = InvolutionLattice.inv (toFun a)

namespace DeMorganEquiv

variable {A B C : Type*} [InvolutionLattice.DeMorganAlgebra A]
  [InvolutionLattice.DeMorganAlgebra B] [InvolutionLattice.DeMorganAlgebra C]

/-- Forgetting `map_inv'` from `DeMorganEquiv A B` to `A ≃o B` is injective. -/
lemma toRelIso_injective : Function.Injective (toRelIso : DeMorganEquiv A B → (A ≃o B))
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `DFunLike` instance for De Morgan isomorphisms. -/
instance instFunLike : FunLike (DeMorganEquiv A B) A B where
  coe e := e.toFun
  coe_injective := DFunLike.coe_injective.comp toRelIso_injective

/-- `EquivLike` instance for De Morgan isomorphisms. -/
instance instEquivLike : EquivLike (DeMorganEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := DFunLike.ext' h

/-- `OrderIsoClass` instance for De Morgan isomorphisms. -/
instance instOrderIsoClass : OrderIsoClass (DeMorganEquiv A B) A B where
  map_le_map_iff e := e.map_rel_iff'

/-- `DeMorganHomClass` instance for De Morgan isomorphisms. -/
instance instDeMorganHomClass : DeMorganHomClass (DeMorganEquiv A B) A B where
  map_sup := map_sup
  map_inf := map_inf
  map_top := map_top
  map_bot := map_bot
  map_inv e := e.map_inv'

/-- Coercing the underlying order isomorphism of `e : DeMorganEquiv A B` agrees with `⇑e`. -/
@[simp, grind =]
lemma coe_toRelIso (e : DeMorganEquiv A B) : ⇑e.toRelIso = e := rfl

/-- Coercion of `DeMorganEquiv.mk e he` equals `⇑e`. -/
@[simp, grind =]
lemma coe_mk (e : A ≃o B) (he) : ⇑(DeMorganEquiv.mk e he) = e := rfl

/-- Two De Morgan isomorphisms are equal if they agree pointwise. -/
@[ext]
theorem ext {e₁ e₂ : DeMorganEquiv A B} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Reinterpret a De Morgan isomorphism as a bundled `DeMorganHom`. -/
@[expose] def toDeMorganHom (e : DeMorganEquiv A B) : DeMorganHom A B where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_top' := map_top e
  map_bot' := map_bot e
  map_inv' := DeMorganHomClass.map_inv e

/-- Coercion of `e.toDeMorganHom` agrees with `⇑e`. -/
@[simp, grind =]
lemma coe_toDeMorganHom (e : DeMorganEquiv A B) : ⇑e.toDeMorganHom = e := rfl

/-- Pointwise evaluation of `e.toDeMorganHom` agrees with `e`. -/
@[simp, grind =]
lemma toDeMorganHom_apply (e : DeMorganEquiv A B) (a : A) : e.toDeMorganHom a = e a := rfl

variable (A) in
/-- The identity De Morgan isomorphism on a De Morgan algebra `A`. -/
@[expose] protected def refl : DeMorganEquiv A A where
  toRelIso := OrderIso.refl A
  map_inv' _ := rfl

/-- Coercion of `DeMorganEquiv.refl A` is the identity function. -/
@[simp, grind =]
lemma coe_refl : ⇑(DeMorganEquiv.refl A) = _root_.id := rfl

/-- Evaluation of `DeMorganEquiv.refl A` returns its argument unchanged. -/
@[simp, grind =]
lemma refl_apply (a : A) : DeMorganEquiv.refl A a = a := rfl

/-- Inverse of a De Morgan isomorphism. -/
@[expose] protected def symm (e : DeMorganEquiv A B) : DeMorganEquiv B A where
  toRelIso := e.toRelIso.symm
  map_inv' b := e.toRelIso.injective <| by
    change e.toFun (e.invFun (InvolutionLattice.inv b)) =
      e.toFun (InvolutionLattice.inv (e.invFun b))
    rw [e.map_inv', e.right_inv, e.right_inv]

/-- Coercion of `e.toRelIso.symm` equals `⇑e.symm`. -/
@[simp, grind =]
lemma coe_toRelIso_symm (e : DeMorganEquiv A B) : ⇑e.toRelIso.symm = e.symm := rfl

/-- Left inverse law `e.symm (e a) = a` for a De Morgan isomorphism. -/
@[simp, grind =]
lemma symm_apply_apply (e : DeMorganEquiv A B) (a : A) : e.symm (e a) = a :=
  e.toRelIso.symm_apply_apply a

/-- Right inverse law `e (e.symm b) = b` for a De Morgan isomorphism. -/
@[simp, grind =]
lemma apply_symm_apply (e : DeMorganEquiv A B) (b : B) : e (e.symm b) = b :=
  e.toRelIso.apply_symm_apply b

/-- Involution law `e.symm.symm = e` for De Morgan isomorphism inversion. -/
@[simp, grind =]
lemma symm_symm (e : DeMorganEquiv A B) : e.symm.symm = e := rfl

/-- The inverse of `DeMorganEquiv.refl A` is itself. -/
@[simp, grind =]
lemma symm_refl : (DeMorganEquiv.refl A).symm = DeMorganEquiv.refl A := rfl

/-- Composition of De Morgan isomorphisms. -/
@[expose] protected def trans (e₁ : DeMorganEquiv A B) (e₂ : DeMorganEquiv B C) :
    DeMorganEquiv A C where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_inv' a := by
    change e₂ (e₁ (InvolutionLattice.inv a)) = InvolutionLattice.inv (e₂ (e₁ a))
    rw [DeMorganHomClass.map_inv, DeMorganHomClass.map_inv]

/-- Coercion of composed De Morgan isomorphisms is function composition. -/
@[simp, grind =]
lemma coe_trans (e₁ : DeMorganEquiv A B) (e₂ : DeMorganEquiv B C) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

/-- Pointwise evaluation of composed De Morgan isomorphisms. -/
@[simp, grind =]
lemma trans_apply (e₁ : DeMorganEquiv A B) (e₂ : DeMorganEquiv B C) (a : A) :
    e₁.trans e₂ a = e₂ (e₁ a) := rfl

/-- Left identity law for De Morgan isomorphism composition. -/
@[simp, grind =]
lemma refl_trans (e : DeMorganEquiv A B) : (DeMorganEquiv.refl A).trans e = e := rfl

/-- Right identity law for De Morgan isomorphism composition. -/
@[simp, grind =]
lemma trans_refl (e : DeMorganEquiv A B) : e.trans (DeMorganEquiv.refl B) = e := rfl

/-- Pointwise evaluation of the inverse of a composed De Morgan isomorphism. -/
@[simp, grind =]
lemma symm_trans_apply (e₁ : DeMorganEquiv A B) (e₂ : DeMorganEquiv B C) (c : C) :
    (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := rfl

/-- Any bijective De Morgan homomorphism upgrades to a De Morgan isomorphism. -/
@[expose] noncomputable def ofBijective (f : DeMorganHom A B) (hf : Function.Bijective f) :
    DeMorganEquiv A B where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' {a b} := by
    change f a ≤ f b ↔ a ≤ b
    rw [← inf_eq_left, ← inf_eq_left (a := a), ← map_inf, hf.injective.eq_iff]
  map_inv' := f.map_inv

/-- Coercion of `DeMorganEquiv.ofBijective f hf` equals `⇑f`. -/
@[simp, grind =]
lemma coe_ofBijective (f : DeMorganHom A B) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = f := rfl

/-- Pointwise evaluation of `DeMorganEquiv.ofBijective f hf` equals `f`. -/
lemma ofBijective_apply (f : DeMorganHom A B) (hf : Function.Bijective f) (a : A) :
    ofBijective f hf a = f a := rfl

end DeMorganEquiv

end Morphisms

/-! ### Complex De Morgan algebras of upper sets and order duals -/

section ComplexAlgebra

namespace InvolutionLattice

/-- Order dual of an involution lattice carries the induced involution. -/
instance instOrderDual {L : Type*} [InvolutionLattice L] : InvolutionLattice Lᵒᵈ where
  inv a := OrderDual.toDual (inv (OrderDual.ofDual a))
  inv_antitone _ _ h := inv_antitone h
  inv_inv a := congrArg OrderDual.toDual (inv_inv (OrderDual.ofDual a))

/-- Evaluation of `InvolutionLattice.inv` on `OrderDual.toDual a`. -/
@[simp, grind =]
lemma inv_toDual {L : Type*} [InvolutionLattice L] (a : L) :
    inv (OrderDual.toDual a) = OrderDual.toDual (inv a) := rfl

/-- Evaluation of `OrderDual.ofDual` on `InvolutionLattice.inv a`. -/
@[simp, grind =]
lemma ofDual_inv {L : Type*} [InvolutionLattice L] (a : Lᵒᵈ) :
    OrderDual.ofDual (inv a) = inv (OrderDual.ofDual a) := rfl

/-- Order dual of a De Morgan algebra is a De Morgan algebra. -/
instance DeMorganAlgebra.instOrderDual {L : Type*} [DeMorganAlgebra L] :
    DeMorganAlgebra Lᵒᵈ where

end InvolutionLattice

namespace UpperSet

variable {X : Type*} [DeMorganFrame X]

/-- Complex involution lattice structure on `UpperSet X` for a De Morgan frame `X`, defined by
$Y' = (g[Y])^{\mathrm{c}} = \{x \in X \mid g(x) \notin Y\}$. -/
instance instInvolutionLattice : InvolutionLattice (UpperSet X) where
  inv Y :=
    ⟨(DeMorganFrame.negOp '' (Y : Set X))ᶜ, by
      intro x y hxy hx hy
      obtain ⟨z, hzY, hzy⟩ := hy
      apply hx
      refine ⟨DeMorganFrame.negOp x, ?_, DeMorganFrame.negOp_negOp x⟩
      have hle : z ≤ DeMorganFrame.negOp x := by
        calc
          z = DeMorganFrame.negOp (DeMorganFrame.negOp z) := (DeMorganFrame.negOp_negOp z).symm
          _ = DeMorganFrame.negOp y := by rw [hzy]
          _ ≤ DeMorganFrame.negOp x := DeMorganFrame.negOp_antitone hxy
      exact Y.upper hle hzY⟩
  inv_antitone := by
    intro Y₁ Y₂ hY x hx hy
    obtain ⟨z, hzY₂, hzx⟩ := hy
    exact hx ⟨z, hY hzY₂, hzx⟩
  inv_inv Y := by
    ext x
    simp only [coe_mk, Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
    refine ⟨fun h ↦ ?_, fun hx z hz hzx ↦ hz x hx (by rw [← hzx, DeMorganFrame.negOp_negOp])⟩
    by_contra hx
    exact h (DeMorganFrame.negOp x)
      (fun y hyY hyx ↦ hx (DeMorganFrame.negOp_inj.mp hyx ▸ hyY))
      (DeMorganFrame.negOp_negOp x)

/-- Underlying carrier set of `InvolutionLattice.inv Y` in `UpperSet X`. -/
@[simp, grind =]
theorem coe_inv (Y : UpperSet X) :
    ((InvolutionLattice.inv Y : UpperSet X) : Set X) = (DeMorganFrame.negOp '' (Y : Set X))ᶜ :=
  rfl

/-- Membership characterization for `InvolutionLattice.inv Y` in `UpperSet X`:
$x \in Y' \iff g(x) \notin Y$. -/
@[simp, grind =]
theorem mem_inv_iff {Y : UpperSet X} {x : X} :
    x ∈ InvolutionLattice.inv Y ↔ DeMorganFrame.negOp x ∉ Y := by
  rw [← SetLike.mem_coe, coe_inv, Set.mem_compl_iff, Set.mem_image]
  exact ⟨fun h hx ↦ h ⟨DeMorganFrame.negOp x, hx, DeMorganFrame.negOp_negOp x⟩,
    fun h ⟨y, hy, hyx⟩ ↦ h (by rw [← hyx, DeMorganFrame.negOp_negOp]; exact hy)⟩

/-- Membership characterization for `InvolutionLattice.inv` in the inclusion-ordered complex
De Morgan algebra `(UpperSet X)ᵒᵈ`. -/
@[grind =]
lemma mem_ofDual_inv_iff {u : (UpperSet X)ᵒᵈ} {x : X} :
    x ∈ OrderDual.ofDual (InvolutionLattice.inv u) ↔
      DeMorganFrame.negOp x ∉ OrderDual.ofDual u :=
  mem_inv_iff

/-- Complex De Morgan algebra structure on `UpperSet X` for a De Morgan frame `X`. -/
instance instDeMorganAlgebra : InvolutionLattice.DeMorganAlgebra (UpperSet X) where

end UpperSet

end ComplexAlgebra

/-! ### Canonical prime-filter De Morgan frame of a De Morgan algebra -/

section CanonicalFrame

namespace InvolutionLattice.DeMorganAlgebra

variable {L : Type*} [DeMorganAlgebra L]

/-- Canonical frame involution $g_L(F) = \{a \in L \mid a' \notin F\} = ((\cdot')[F])^{\mathrm{c}}$
on the prime filters of a De Morgan algebra `L`. -/
@[expose] def negPrimeFilter (F : ModalAlgebra.PrimeFilter L) : ModalAlgebra.PrimeFilter L :=
  ⟨Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def (F := {a : L | inv a ∉ F.1})
        ⟨⊤, by
          change inv (⊤ : L) ∉ F.1
          rw [inv_top]
          exact Order.PFilter.bot_notMem F.1⟩
        (fun a ha b hb ↦
          ⟨a ⊓ b, by
            change inv (a ⊓ b) ∉ F.1
            rw [inv_inf, Order.PFilter.sup_mem_iff]
            push Not
            exact ⟨ha, hb⟩,
            inf_le_left, inf_le_right⟩)
        (fun hab ha hb ↦ ha (F.1.mem_of_le (inv_antitone hab) hb)),
    { compl_ideal :=
        { IsLowerSet := fun _ _ hab hb ha ↦ hb (fun ha' ↦ ha (F.1.mem_of_le (inv_antitone hab) ha'))
          Nonempty :=
            ⟨⊥, by
              change ¬ inv (⊥ : L) ∉ F.1
              rw [inv_bot, Classical.not_not]
              exact F.1.top_mem⟩
          Directed := fun a ha b hb ↦ by
            have ha' : inv a ∈ F.1 := Classical.not_not.mp ha
            have hb' : inv b ∈ F.1 := Classical.not_not.mp hb
            refine ⟨a ⊔ b, ?_, le_sup_left, le_sup_right⟩
            change ¬ inv (a ⊔ b) ∉ F.1
            rw [inv_sup, Classical.not_not]
            exact F.1.inf_mem ha' hb' } }⟩

/-- Membership characterization for `InvolutionLattice.DeMorganAlgebra.negPrimeFilter`:
$a \in g_L(F) \iff a' \notin F$. -/
@[simp, grind =]
theorem mem_negPrimeFilter_iff {F : ModalAlgebra.PrimeFilter L} {a : L} :
    a ∈ (negPrimeFilter F).1 ↔ inv a ∉ F.1 := Iff.rfl

/-- Underlying carrier set of `(negPrimeFilter F).1` as `(inv '' (F.1 : Set L))ᶜ`. -/
theorem coe_negPrimeFilter (F : ModalAlgebra.PrimeFilter L) :
    ((negPrimeFilter F).1 : Set L) = (inv '' (F.1 : Set L))ᶜ := by
  ext a
  simp only [SetLike.mem_coe, mem_negPrimeFilter_iff, Set.mem_compl_iff, Set.mem_image]
  exact ⟨fun h ⟨b, hb, hba⟩ ↦ h (by rw [← hba, inv_inv]; exact hb),
    fun h ha ↦ h ⟨inv a, ha, inv_inv a⟩⟩

/-- Involutivity of `negPrimeFilter`: $g_L(g_L(F)) = F$. -/
@[simp, grind =]
theorem negPrimeFilter_negPrimeFilter (F : ModalAlgebra.PrimeFilter L) :
    negPrimeFilter (negPrimeFilter F) = F := by
  apply Subtype.ext
  ext a
  simp only [SetLike.mem_coe, mem_negPrimeFilter_iff, inv_inv, Classical.not_not]

/-- Antitonicity of `negPrimeFilter`: $F \subseteq G \implies g_L(G) \subseteq g_L(F)$. -/
theorem negPrimeFilter_antitone {F G : ModalAlgebra.PrimeFilter L} (hFG : F ≤ G) :
    negPrimeFilter G ≤ negPrimeFilter F := by
  intro a ha
  rw [mem_negPrimeFilter_iff] at ha ⊢
  exact fun hF ↦ ha (hFG hF)

/-- Canonical De Morgan frame structure on `ModalAlgebra.PrimeFilter L` for a De Morgan
algebra `L`. -/
instance instDeMorganFramePrimeFilter : DeMorganFrame (ModalAlgebra.PrimeFilter L) where
  negOp := negPrimeFilter
  negOp_negOp := negPrimeFilter_negPrimeFilter
  negOp_antitone _ _ := negPrimeFilter_antitone

end InvolutionLattice.DeMorganAlgebra

end CanonicalFrame

/-! ### Discrete Stone-type duality embeddings -/

section DiscreteDuality

namespace InvolutionLattice.DeMorganAlgebra

variable (L : Type*) [DeMorganAlgebra L]

/-- The Stone-type De Morgan algebra embedding
$\eta_L : L \to (\mathrm{Up}(\mathrm{PrimeFilter}(L)))^{\mathrm{op}}$ sending
$a \mapsto \{F \in \mathrm{PrimeFilter}(L) \mid a \in F\}$. -/
@[expose] def stoneDeMorganHom :
    DeMorganHom L (UpperSet (ModalAlgebra.PrimeFilter L))ᵒᵈ where
  toFun a := OrderDual.toDual
    ⟨{F : ModalAlgebra.PrimeFilter L | a ∈ F.1}, fun _ _ hFG ha ↦ hFG ha⟩
  map_sup' a b := by
    apply OrderDual.ofDual.injective
    apply UpperSet.ext
    ext F
    exact Order.PFilter.sup_mem_iff
  map_inf' a b := by
    apply OrderDual.ofDual.injective
    apply UpperSet.ext
    ext F
    exact Order.PFilter.inf_mem_iff
  map_top' := by
    apply OrderDual.ofDual.injective
    apply UpperSet.ext
    ext F
    exact iff_true_intro F.1.top_mem
  map_bot' := by
    apply OrderDual.ofDual.injective
    apply UpperSet.ext
    ext F
    exact iff_false_intro (Order.PFilter.bot_notMem F.1)
  map_inv' a := by
    apply OrderDual.ofDual.injective
    apply UpperSet.ext
    ext F
    change inv a ∈ F.1 ↔ F ∈ (DeMorganFrame.negOp '' {G : ModalAlgebra.PrimeFilter L | a ∈ G.1})ᶜ
    simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun h ⟨G, hGa, hGF⟩ ↦ ?_, fun h ↦ ?_⟩
    · change negPrimeFilter G = F at hGF
      subst hGF
      rw [mem_negPrimeFilter_iff, inv_inv] at h
      exact h hGa
    · by_contra ha
      exact h ⟨negPrimeFilter F, ha, negPrimeFilter_negPrimeFilter F⟩

variable {L}

/-- Explicit evaluation of `InvolutionLattice.DeMorganAlgebra.stoneDeMorganHom`. -/
lemma stoneDeMorganHom_apply (a : L) :
    stoneDeMorganHom L a =
      OrderDual.toDual ⟨{F : ModalAlgebra.PrimeFilter L | a ∈ F.1}, fun _ _ hFG ha ↦ hFG ha⟩ :=
  rfl

/-- Membership characterization for `InvolutionLattice.DeMorganAlgebra.stoneDeMorganHom`. -/
@[simp, grind =]
lemma mem_ofDual_stoneDeMorganHom_iff {a : L} {F : ModalAlgebra.PrimeFilter L} :
    F ∈ OrderDual.ofDual (stoneDeMorganHom L a) ↔ a ∈ F.1 :=
  Iff.rfl

/-- `InvolutionLattice.DeMorganAlgebra.stoneDeMorganHom L` preserves and reflects the lattice
order. -/
@[simp, grind =]
theorem stoneDeMorganHom_le_iff {a b : L} :
    stoneDeMorganHom L a ≤ stoneDeMorganHom L b ↔ a ≤ b := by
  refine ⟨fun hab ↦ ?_, fun hab F haF ↦ F.1.mem_of_le hab haF⟩
  by_contra hnot
  obtain ⟨P₀, hP₀, haP, hbP⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hnot
  exact hbP (@hab ⟨P₀, hP₀⟩ haP)

/-- Discrete representation theorem for De Morgan algebras: `stoneDeMorganHom L` is an injective
De Morgan algebra homomorphism for every De Morgan algebra `L`. -/
theorem stoneDeMorganHom_injective : Function.Injective (stoneDeMorganHom L) :=
  fun _ _ h ↦ le_antisymm (stoneDeMorganHom_le_iff.mp h.le) (stoneDeMorganHom_le_iff.mp h.ge)

end InvolutionLattice.DeMorganAlgebra

namespace DeMorganFrame

variable (X : Type*) [DeMorganFrame X]

/-- Canonical frame embedding
$\varepsilon_X : X \hookrightarrow \mathrm{PrimeFilter}((\mathrm{Up}(X))^{\mathrm{op}})$ sending
each point $x \in X$ to the prime filter $\{U \in \mathrm{Up}(X) \mid x \in U\}$. -/
@[expose] def principalPrimeFilterEmbedding :
    DeMorganFrameEmbedding X (ModalAlgebra.PrimeFilter (UpperSet X)ᵒᵈ) where
  toFun x :=
    ⟨{ dual :=
        { carrier := {u : ((UpperSet X)ᵒᵈ)ᵒᵈ | x ∈ OrderDual.ofDual (OrderDual.ofDual u)}
          lower' := fun {_ _} huv hx ↦ huv hx
          nonempty' := ⟨OrderDual.toDual (⊤ : (UpperSet X)ᵒᵈ), trivial⟩
          directed' := fun u hu v hv ↦ ⟨u ⊔ v, ⟨hu, hv⟩, le_sup_left, le_sup_right⟩ } },
      { compl_ideal :=
          { IsLowerSet := fun _ _ huv hv hx ↦ hv (huv hx)
            Nonempty := ⟨⊥, id⟩
            Directed := fun _ hu _ hv ↦
              ⟨_ ⊔ _, fun h ↦ h.elim hu hv, le_sup_left, le_sup_right⟩ } }⟩
  inj' x y hxy := by
    let ux : (UpperSet X)ᵒᵈ :=
      OrderDual.toDual ⟨Set.Ici x, fun _ _ hle hxz ↦ hxz.trans hle⟩
    let uy : (UpperSet X)ᵒᵈ :=
      OrderDual.toDual ⟨Set.Ici y, fun _ _ hle hyz ↦ hyz.trans hle⟩
    have hx : x ∈ OrderDual.ofDual ux := le_rfl
    have hy : y ∈ OrderDual.ofDual uy := le_rfl
    have hxy' :
        ∀ u : (UpperSet X)ᵒᵈ, x ∈ OrderDual.ofDual u ↔ y ∈ OrderDual.ofDual u :=
      fun u ↦ Set.ext_iff.mp (congrArg (fun F ↦ (F.1 : Set (UpperSet X)ᵒᵈ)) hxy) u
    exact le_antisymm ((hxy' ux).mp hx) ((hxy' uy).mpr hy)
  map_rel_iff' {x y} := by
    refine ⟨fun hxy ↦ ?_, fun hxy u hu ↦ (OrderDual.ofDual u).upper hxy hu⟩
    let ux : (UpperSet X)ᵒᵈ :=
      OrderDual.toDual ⟨Set.Ici x, fun _ _ hle hxz ↦ hxz.trans hle⟩
    exact hxy (x := ux) le_rfl
  map_negOp' x := by
    apply Subtype.ext
    ext u
    change DeMorganFrame.negOp x ∈ OrderDual.ofDual u ↔
      x ∉ OrderDual.ofDual (InvolutionLattice.inv u)
    rw [UpperSet.mem_ofDual_inv_iff, not_not]

variable {X}

/-- Membership characterization for `DeMorganFrame.principalPrimeFilterEmbedding`:
$U \in \varepsilon_X(x) \iff x \in U$. -/
@[simp, grind =]
lemma mem_principalPrimeFilterEmbedding_iff {x : X} {u : (UpperSet X)ᵒᵈ} :
    u ∈ (principalPrimeFilterEmbedding X x).1 ↔ x ∈ OrderDual.ofDual u :=
  Iff.rfl

/-- `DeMorganFrame.principalPrimeFilterEmbedding X` is an injective frame embedding. -/
theorem principalPrimeFilterEmbedding_injective :
    Function.Injective (principalPrimeFilterEmbedding X) :=
  (principalPrimeFilterEmbedding X).injective

end DeMorganFrame

end DiscreteDuality

/-! ### Nontrivial non-Boolean separation witnesses -/

section Witnesses

namespace InvolutionLattice.DeMorganAlgebra

/-- Existence of a nontrivial De Morgan algebra (`KleeneThreeChain`) admitting no Boolean algebra
structure. -/
theorem exists_nontrivial_deMorganAlgebra_not_boolean :
    ∃ (L : Type) (_ : DeMorganAlgebra L) (_ : Nontrivial L), IsEmpty (BooleanAlgebra L) :=
  ⟨KleeneThreeChain, inferInstance, inferInstance, KleeneThreeChain.isEmpty_booleanAlgebra⟩

/-- Existence of a nontrivial De Morgan algebra (`DeMorganDiamond`) failing Kleene regularity
(and hence non-Boolean). -/
theorem exists_nontrivial_deMorganAlgebra_not_kleene :
    ∃ (L : Type) (_ : DeMorganAlgebra L) (_ : Nontrivial L), ¬ IsKleeneRegular L :=
  ⟨DeMorganDiamond, inferInstance, inferInstance, DeMorganDiamond.not_isKleeneRegular⟩

/-- Concrete duality witness: the Stone homomorphism on the non-Boolean De Morgan algebra
`KleeneThreeChain` is injective. -/
theorem kleeneThreeChain_stoneDeMorganHom_injective :
    Function.Injective (stoneDeMorganHom KleeneThreeChain) :=
  stoneDeMorganHom_injective

end InvolutionLattice.DeMorganAlgebra

namespace DeMorganFrame

/-- Concrete frame duality witness: the canonical prime-filter embedding on the dual De Morgan
frame of `KleeneThreeChain` is injective. -/
theorem kleeneThreeChain_primeFilter_embedding_injective :
    Function.Injective
      (principalPrimeFilterEmbedding (ModalAlgebra.PrimeFilter KleeneThreeChain)) :=
  principalPrimeFilterEmbedding_injective

end DeMorganFrame

end Witnesses
