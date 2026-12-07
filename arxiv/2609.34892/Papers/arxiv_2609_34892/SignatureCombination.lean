module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Kurucz, Péter Bereczky, Dániel
   Horpácsi, "Dependently Typed Model Composition for Matching Logic", arXiv:2609.34892v1,
   https://arxiv.org/abs/2609.34892, DOI: https://doi.org/10.4204/EPTCS.452.13 (EPTCS 452, 2026,
   pp. 191-216). Original paper copyright (c) 2026 Á. Kurucz, P. Bereczky & D. Horpácsi, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34892.Syntax
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# Signature Equivalence, Combination, and Partial Order

This module formalizes partial isomorphisms between types, equivalence of many-sorted matching
logic signatures, the signature combinability relation and disjoint-union combinability witness,
automatic signature combining (gluing), its semilattice-up-to-equivalence laws (commutativity,
associativity, and idempotence), and the induced signature order with its bottom element and upper
bound projections.

## Main declarations

* `Papers.arxiv_2609_34892.PartialIso`, `PartialIso.to_inj`, `PartialIso.toFun_injective`,
  `PartialIso.refl`, `PartialIso.ofEquiv`, `PartialIso.trans`, `PartialIso.antisymm`,
  `inlPartial`, `inrPartial`, `subtypePartialIso`, `PartialIso.codRestrict`: partial isomorphisms
  with total forward embeddings and optional partial inverses, injectivity of forward maps,
  preorder-up-to-equivalence structure via Schröder–Bernstein, coproduct injections, and subtype
  embeddings/restrictions.
* `Papers.arxiv_2609_34892.SigEquiv`, `SigEquiv.refl`, `SigEquiv.symm`, `SigEquiv.trans`:
  signature equivalence preserving sorts, symbols, variable families, parameter sort lists, and
  return sorts.
* `Papers.arxiv_2609_34892.Combinable`, `defaultSum`, `combine`: signature combinability
  witnesses, canonical disjoint-union combinability, and composite signature construction together
  with constituent characterization equivalences and equations (`combineEVEquivOfSub₁`,
  `combineEVEquivOfSub₂`, `combineSVEquivOfSub₁`, `combineSVEquivOfSub₂`,
  `combine_params_of_sub₁`, `combine_params_of_sub₂`, `combine_ret_of_sub₁`,
  `combine_ret_of_sub₂`).
* `Papers.arxiv_2609_34892.combineCommCombinable`, `combineComm`, `combineAssoc`,
  `combineIdem`: commutativity, associativity, and idempotence of signature combining up to
  signature equivalence.
* `Papers.arxiv_2609_34892.SigLe`, `SigLe.refl`, `SigLe.trans`, `emptySignatureSigLe`,
  `sigLeLeft`, `sigLeRight`, `combineGreaterPair`, `combine_greater`: signature partial order
  induced by combining, induced sort/symbol partial isomorphisms and variable equivalences,
  bottom signature witness, and proof that every combined signature dominates both constituents.

## Source correspondence

* Section 3 (`main.tex:650–686`) — Partial isomorphisms (`PartialIso`, `PartialIso.antisymm`,
  `inlPartial`, `inrPartial`) and signature equivalence (`SigEquiv`).
* Definition 8 (`main.tex:697–714`) — Conditions for signature combining (`Combinable`) and
  disjoint-sum witness (`defaultSum`).
* Definition 9 (`main.tex:752–784`) — Composite signature construction (`combine`) and semilattice
  laws (`combineComm`, `combineAssoc`, `combineIdem`).
* Definition 10 (`main.tex:815–820`) — Signature order (`SigLe`, `SigLe.refl`, `SigLe.trans`,
  `emptySignatureSigLe`).
* Proposition 1 (`main.tex:824–825`) — Combined signature dominates its constituents (`sigLeLeft`,
  `sigLeRight`, `combineGreaterPair`, `combine_greater`).
* Lemma 3 (`main.tex:909–910`) — Injectivity of partial-isomorphism forward maps
  (`PartialIso.to_inj`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_34892

universe u v w

/-! ### Partial isomorphisms -/

/-- A partial isomorphism from `A` into `B`, consisting of a total forward map `toFun : A → B` and
a partial inverse `invFun : B → Option A` that retracts `toFun` everywhere and is right-inverse on
all elements in its domain. -/
@[ext]
structure PartialIso (A : Type u) (B : Type v) : Type (max u v) where
  /-- Total forward injection from `A` to `B`. -/
  toFun : A → B
  /-- Partial inverse returning `some a` when `b` lies in the image of `toFun`. -/
  invFun : B → Option A
  /-- Applying `invFun` after `toFun` always recovers the original input wrapped in `some`. -/
  left_inv : ∀ x : A, invFun (toFun x) = some x
  /-- Whenever `invFun x = some y`, applying `toFun` to `y` yields `x`. -/
  right_inv : ∀ (x : B) (y : A), invFun x = some y → toFun y = x

section PartialIsoAPI
variable {A : Type u} {B : Type v} {C : Type w}

/-- Simp form of `PartialIso.left_inv`. -/
@[simp] theorem PartialIso.invFun_toFun (p : PartialIso A B) (a : A) :
    p.invFun (p.toFun a) = some a :=
  p.left_inv a

/-- Characterizes `p.invFun b = some a` as `p.toFun a = b`. -/
theorem PartialIso.invFun_eq_some_iff (p : PartialIso A B) {b : B} {a : A} :
    p.invFun b = some a ↔ p.toFun a = b :=
  ⟨p.right_inv b a, fun h ↦ h ▸ p.left_inv a⟩

/-- Forward maps of partial isomorphisms are injective (`to_inj`). -/
theorem PartialIso.to_inj (sub : PartialIso A B) {x y : A} (h : sub.toFun x = sub.toFun y) :
    x = y := by
  have hinv : sub.invFun (sub.toFun x) = sub.invFun (sub.toFun y) := congrArg sub.invFun h
  rw [sub.left_inv x, sub.left_inv y] at hinv
  exact Option.some.inj hinv

/-- `Function.Injective` form of `PartialIso.to_inj`. -/
theorem PartialIso.toFun_injective (sub : PartialIso A B) : Function.Injective sub.toFun :=
  fun _ _ ↦ sub.to_inj

/-- Identity partial isomorphism on `A`. -/
@[expose] def PartialIso.refl (A : Type u) : PartialIso A A where
  toFun := id
  invFun := some
  left_inv := by intro _; rfl
  right_inv := by intro _ _ h; exact (Option.some.inj h).symm

@[simp] theorem PartialIso.refl_toFun (a : A) : (PartialIso.refl A).toFun a = a := by rfl
@[simp] theorem PartialIso.refl_invFun (a : A) : (PartialIso.refl A).invFun a = some a := by rfl

/-- Turn a full equivalence `A ≃ B` into a partial isomorphism whose partial inverse always
succeeds. -/
@[expose] def PartialIso.ofEquiv (e : A ≃ B) : PartialIso A B where
  toFun := e
  invFun b := some (e.symm b)
  left_inv := by intro a; simp
  right_inv := by
    intro b a h
    have ha : e.symm b = a := Option.some.inj h
    simp [← ha]

@[simp] theorem PartialIso.ofEquiv_toFun (e : A ≃ B) (a : A) :
    (PartialIso.ofEquiv e).toFun a = e a := by rfl

@[simp] theorem PartialIso.ofEquiv_invFun (e : A ≃ B) (b : B) :
    (PartialIso.ofEquiv e).invFun b = some (e.symm b) := by rfl

/-- Composition of partial isomorphisms, composing forward maps directly and chaining partial
inverses via `Option.bind`. -/
@[expose] def PartialIso.trans (p : PartialIso A B) (q : PartialIso B C) : PartialIso A C where
  toFun a := q.toFun (p.toFun a)
  invFun c := (q.invFun c).bind p.invFun
  left_inv := by intro a; simp
  right_inv := by
    intro c a h
    rcases hq : q.invFun c with _ | b
    · rw [hq] at h; cases h
    · rw [hq] at h
      exact (congrArg q.toFun (p.right_inv b a h)).trans (q.right_inv c b hq)

@[simp] theorem PartialIso.trans_toFun (p : PartialIso A B) (q : PartialIso B C) (a : A) :
    (p.trans q).toFun a = q.toFun (p.toFun a) := by rfl

@[simp] theorem PartialIso.trans_invFun (p : PartialIso A B) (q : PartialIso B C) (c : C) :
    (p.trans q).invFun c = (q.invFun c).bind p.invFun := by rfl

/-- Mutual partial isomorphisms between `A` and `B` induce a bijection `A ≃ B` by the
Schröder–Bernstein theorem, witnessing antisymmetry up to type equivalence. -/
theorem PartialIso.antisymm (p : PartialIso A B) (q : PartialIso B A) : Nonempty (A ≃ B) :=
  Function.Embedding.antisymm ⟨p.toFun, p.toFun_injective⟩ ⟨q.toFun, q.toFun_injective⟩

/-- Canonical partial isomorphism from `A` into the left summand of `A ⊕ B`. -/
@[expose] def inlPartial (A : Type u) (B : Type v) : PartialIso A (A ⊕ B) where
  toFun := Sum.inl
  invFun
    | .inl a => some a
    | .inr _ => none
  left_inv := by intro _; rfl
  right_inv := by
    intro x y h
    cases x with
    | inl a => cases h; rfl
    | inr b => cases h

@[simp] theorem inlPartial_toFun (a : A) : (inlPartial A B).toFun a = Sum.inl a := by rfl
@[simp] theorem inlPartial_invFun_inl (a : A) : (inlPartial A B).invFun (.inl a) = some a := by rfl
@[simp] theorem inlPartial_invFun_inr (b : B) : (inlPartial A B).invFun (.inr b) = none := by rfl

/-- Canonical partial isomorphism from `B` into the right summand of `A ⊕ B`. -/
@[expose] def inrPartial (A : Type u) (B : Type v) : PartialIso B (A ⊕ B) where
  toFun := Sum.inr
  invFun
    | .inl _ => none
    | .inr b => some b
  left_inv := by intro _; rfl
  right_inv := by
    intro x y h
    cases x with
    | inl a => cases h
    | inr b => cases h; rfl

@[simp] theorem inrPartial_toFun (b : B) : (inrPartial A B).toFun b = Sum.inr b := by rfl
@[simp] theorem inrPartial_invFun_inl (a : A) : (inrPartial A B).invFun (.inl a) = none := by rfl
@[simp] theorem inrPartial_invFun_inr (b : B) : (inrPartial A B).invFun (.inr b) = some b := by rfl

/-- Canonical partial isomorphism from a subtype `{ u : U // P u }` into the ambient type `U`,
using classical decidability of `P` for the partial inverse. -/
noncomputable def subtypePartialIso {U : Type u} (P : U → Prop) :
    PartialIso { u : U // P u } U where
  toFun := Subtype.val
  invFun u :=
    let _ : Decidable (P u) := Classical.propDecidable (P u)
    if h : P u then some ⟨u, h⟩ else none
  left_inv := by
    intro ⟨u, hu⟩
    dsimp
    split_ifs
    rfl
  right_inv := by
    intro u ⟨v, hv⟩ h
    dsimp at h
    split_ifs at h with hu
    cases h
    rfl

@[simp] theorem subtypePartialIso_toFun {U : Type u} (P : U → Prop) (x : { u : U // P u }) :
    (subtypePartialIso P).toFun x = x.1 := by rfl

/-- On elements satisfying `P`, `(subtypePartialIso P).invFun` returns `some ⟨u, hu⟩`. -/
theorem subtypePartialIso_invFun_of_pos {U : Type u} {P : U → Prop} {u : U} (hu : P u) :
    (subtypePartialIso P).invFun u = some ⟨u, hu⟩ := by
  dsimp [subtypePartialIso]
  split_ifs
  rfl

/-- On elements violating `P`, `(subtypePartialIso P).invFun` returns `none`. -/
theorem subtypePartialIso_invFun_of_neg {U : Type u} {P : U → Prop} {u : U} (hu : ¬ P u) :
    (subtypePartialIso P).invFun u = none := by
  dsimp [subtypePartialIso]
  split_ifs
  rfl

/-- Restrict the codomain of a partial isomorphism `p : PartialIso A U` to a subtype
`{ u : U // P u }` containing the image of `p.toFun`. -/
@[expose] def PartialIso.codRestrict {U : Type v} (p : PartialIso A U) (P : U → Prop)
    (hP : ∀ a, P (p.toFun a)) : PartialIso A { u : U // P u } where
  toFun a := ⟨p.toFun a, hP a⟩
  invFun u := p.invFun u.1
  left_inv := by intro a; exact p.left_inv a
  right_inv := by
    intro ⟨u, hu⟩ a h
    exact Subtype.ext (p.right_inv u a h)

@[simp] theorem PartialIso.codRestrict_toFun {U : Type v} (p : PartialIso A U) (P : U → Prop)
    (hP : ∀ a, P (p.toFun a)) (a : A) :
    (p.codRestrict P hP).toFun a = ⟨p.toFun a, hP a⟩ := by rfl

@[simp] theorem PartialIso.codRestrict_invFun {U : Type v} (p : PartialIso A U) (P : U → Prop)
    (hP : ∀ a, P (p.toFun a)) (u : { u : U // P u }) :
    (p.codRestrict P hP).invFun u = p.invFun u.1 := by rfl

end PartialIsoAPI

/-! ### Signature equivalence -/

/-- Equivalence between two matching logic signatures, consisting of bijections on sorts and
symbols, sort-indexed bijections on element and set variables, and compatibility with symbol
parameter sort lists and return sorts. -/
structure SigEquiv (sig₁ sig₂ : Signature.{u}) : Type u where
  /-- Equivalence between sort types. -/
  sortEquiv : sig₁.Sorts ≃ sig₂.Sorts
  /-- Equivalence between symbol types. -/
  symbEquiv : sig₁.Symb ≃ sig₂.Symb
  /-- Sort-indexed equivalence of element variable families. -/
  evEquiv : ∀ s : sig₁.Sorts, sig₁.EV s ≃ sig₂.EV (sortEquiv s)
  /-- Sort-indexed equivalence of set variable families. -/
  svEquiv : ∀ s : sig₁.Sorts, sig₁.SV s ≃ sig₂.SV (sortEquiv s)
  /-- Compatibility of symbol parameter lists with `sortEquiv` and `symbEquiv`. -/
  params_eq : ∀ σ : sig₁.Symb, (sig₁.params σ).map sortEquiv = sig₂.params (symbEquiv σ)
  /-- Compatibility of symbol return sorts with `sortEquiv` and `symbEquiv`. -/
  ret_eq : ∀ σ : sig₁.Symb, sortEquiv (sig₁.ret σ) = sig₂.ret (symbEquiv σ)

/-- Reflexive signature equivalence on `sig`. -/
@[expose] def SigEquiv.refl (sig : Signature.{u}) : SigEquiv sig sig where
  sortEquiv := Equiv.refl _
  symbEquiv := Equiv.refl _
  evEquiv _ := Equiv.refl _
  svEquiv _ := Equiv.refl _
  params_eq := by intro σ; simp
  ret_eq := by intro _; rfl

@[simp] theorem SigEquiv.refl_sortEquiv (sig : Signature.{u}) :
    (SigEquiv.refl sig).sortEquiv = Equiv.refl sig.Sorts := by rfl

@[simp] theorem SigEquiv.refl_symbEquiv (sig : Signature.{u}) :
    (SigEquiv.refl sig).symbEquiv = Equiv.refl sig.Symb := by rfl

/-- Symmetric inverse of a signature equivalence. -/
@[expose]
def SigEquiv.symm {sig₁ sig₂ : Signature.{u}} (e : SigEquiv sig₁ sig₂) : SigEquiv sig₂ sig₁ where
  sortEquiv := e.sortEquiv.symm
  symbEquiv := e.symbEquiv.symm
  evEquiv s :=
    (Equiv.cast (congrArg sig₂.EV (e.sortEquiv.apply_symm_apply s).symm)).trans
      (e.evEquiv (e.sortEquiv.symm s)).symm
  svEquiv s :=
    (Equiv.cast (congrArg sig₂.SV (e.sortEquiv.apply_symm_apply s).symm)).trans
      (e.svEquiv (e.sortEquiv.symm s)).symm
  params_eq := by
    intro σ
    have h := congrArg (List.map e.sortEquiv.symm) (e.params_eq (e.symbEquiv.symm σ))
    simp only [List.map_map, Equiv.symm_comp_self, List.map_id, Equiv.apply_symm_apply] at h
    exact h.symm
  ret_eq := by
    intro σ
    apply e.sortEquiv.injective
    simp [e.ret_eq]

@[simp] theorem SigEquiv.symm_sortEquiv {sig₁ sig₂ : Signature.{u}} (e : SigEquiv sig₁ sig₂) :
    e.symm.sortEquiv = e.sortEquiv.symm := by rfl

@[simp] theorem SigEquiv.symm_symbEquiv {sig₁ sig₂ : Signature.{u}} (e : SigEquiv sig₁ sig₂) :
    e.symm.symbEquiv = e.symbEquiv.symm := by rfl

/-- Transitive composition of signature equivalences. -/
@[expose] def SigEquiv.trans {sig₁ sig₂ sig₃ : Signature.{u}} (e₁₂ : SigEquiv sig₁ sig₂)
    (e₂₃ : SigEquiv sig₂ sig₃) : SigEquiv sig₁ sig₃ where
  sortEquiv := e₁₂.sortEquiv.trans e₂₃.sortEquiv
  symbEquiv := e₁₂.symbEquiv.trans e₂₃.symbEquiv
  evEquiv s := (e₁₂.evEquiv s).trans (e₂₃.evEquiv (e₁₂.sortEquiv s))
  svEquiv s := (e₁₂.svEquiv s).trans (e₂₃.svEquiv (e₁₂.sortEquiv s))
  params_eq := by
    intro σ
    change (sig₁.params σ).map (e₂₃.sortEquiv ∘ e₁₂.sortEquiv) =
      sig₃.params (e₂₃.symbEquiv (e₁₂.symbEquiv σ))
    rw [← List.map_map, e₁₂.params_eq, e₂₃.params_eq]
  ret_eq := by
    intro σ
    change e₂₃.sortEquiv (e₁₂.sortEquiv (sig₁.ret σ)) = sig₃.ret (e₂₃.symbEquiv (e₁₂.symbEquiv σ))
    rw [e₁₂.ret_eq, e₂₃.ret_eq]

@[simp] theorem SigEquiv.trans_sortEquiv {sig₁ sig₂ sig₃ : Signature.{u}}
    (e₁₂ : SigEquiv sig₁ sig₂) (e₂₃ : SigEquiv sig₂ sig₃) :
    (e₁₂.trans e₂₃).sortEquiv = e₁₂.sortEquiv.trans e₂₃.sortEquiv := by rfl

@[simp] theorem SigEquiv.trans_symbEquiv {sig₁ sig₂ sig₃ : Signature.{u}}
    (e₁₂ : SigEquiv sig₁ sig₂) (e₂₃ : SigEquiv sig₂ sig₃) :
    (e₁₂.trans e₂₃).symbEquiv = e₁₂.symbEquiv.trans e₂₃.symbEquiv := by rfl

/-! ### Signature combinability and composite signature construction -/

/-- Witness that two signatures `sig₁` and `sig₂` can be glued into a combined signature over
shared sort and symbol types `UnitedSorts` and `UnitedSymb`, with no junk elements and full
agreement on overlapping sorts and symbols. -/
structure Combinable (sig₁ sig₂ : Signature.{u}) : Type (u + 1) where
  /-- Unified sort type hosting sorts from both constituent signatures. -/
  UnitedSorts : Type u
  /-- Partial isomorphism embedding `sig₁.Sorts` into `UnitedSorts`. -/
  subSorts₁ : PartialIso sig₁.Sorts UnitedSorts
  /-- Partial isomorphism embedding `sig₂.Sorts` into `UnitedSorts`. -/
  subSorts₂ : PartialIso sig₂.Sorts UnitedSorts
  /-- Every sort in `UnitedSorts` originates from `sig₁`, `sig₂`, or both. -/
  noJunkSorts :
    ∀ s : UnitedSorts,
      (∃ s', subSorts₁.invFun s = some s') ∨ (∃ s', subSorts₂.invFun s = some s')
  /-- Element variable types agree up to equivalence on shared sorts. -/
  evAgree :
    ∀ (s : UnitedSorts) (s₁ : sig₁.Sorts) (s₂ : sig₂.Sorts),
      subSorts₁.invFun s = some s₁ → subSorts₂.invFun s = some s₂ → (sig₁.EV s₁ ≃ sig₂.EV s₂)
  /-- Set variable types agree up to equivalence on shared sorts. -/
  svAgree :
    ∀ (s : UnitedSorts) (s₁ : sig₁.Sorts) (s₂ : sig₂.Sorts),
      subSorts₁.invFun s = some s₁ → subSorts₂.invFun s = some s₂ → (sig₁.SV s₁ ≃ sig₂.SV s₂)
  /-- Unified symbol type hosting symbols from both constituent signatures. -/
  UnitedSymb : Type u
  /-- Partial isomorphism embedding `sig₁.Symb` into `UnitedSymb`. -/
  subSymb₁ : PartialIso sig₁.Symb UnitedSymb
  /-- Partial isomorphism embedding `sig₂.Symb` into `UnitedSymb`. -/
  subSymb₂ : PartialIso sig₂.Symb UnitedSymb
  /-- Every symbol in `UnitedSymb` originates from `sig₁`, `sig₂`, or both. -/
  noJunkSymb :
    ∀ σ : UnitedSymb,
      (∃ σ', subSymb₁.invFun σ = some σ') ∨ (∃ σ', subSymb₂.invFun σ = some σ')
  /-- Parameter sort lists agree in `UnitedSorts` on shared symbols. -/
  argsAgree :
    ∀ (σ : UnitedSymb) (σ₁ : sig₁.Symb) (σ₂ : sig₂.Symb),
      subSymb₁.invFun σ = some σ₁ → subSymb₂.invFun σ = some σ₂ →
        (sig₁.params σ₁).map subSorts₁.toFun = (sig₂.params σ₂).map subSorts₂.toFun
  /-- Return sorts agree in `UnitedSorts` on shared symbols. -/
  retAgree :
    ∀ (σ : UnitedSymb) (σ₁ : sig₁.Symb) (σ₂ : sig₂.Symb),
      subSymb₁.invFun σ = some σ₁ → subSymb₂.invFun σ = some σ₂ →
        subSorts₁.toFun (sig₁.ret σ₁) = subSorts₂.toFun (sig₂.ret σ₂)

/-- Canonical combinability witness for any pair of signatures via disjoint union (`⊕`) of sorts
and symbols. -/
@[expose] def defaultSum (sig₁ sig₂ : Signature.{u}) : Combinable sig₁ sig₂ where
  UnitedSorts := sig₁.Sorts ⊕ sig₂.Sorts
  subSorts₁ := inlPartial sig₁.Sorts sig₂.Sorts
  subSorts₂ := inrPartial sig₁.Sorts sig₂.Sorts
  noJunkSorts := by
    rintro (s₁ | s₂)
    · exact Or.inl ⟨s₁, rfl⟩
    · exact Or.inr ⟨s₂, rfl⟩
  evAgree s _ _ h₁ h₂ := by cases s <;> simp at h₁ h₂
  svAgree s _ _ h₁ h₂ := by cases s <;> simp at h₁ h₂
  UnitedSymb := sig₁.Symb ⊕ sig₂.Symb
  subSymb₁ := inlPartial sig₁.Symb sig₂.Symb
  subSymb₂ := inrPartial sig₁.Symb sig₂.Symb
  noJunkSymb := by
    rintro (σ₁ | σ₂)
    · exact Or.inl ⟨σ₁, rfl⟩
    · exact Or.inr ⟨σ₂, rfl⟩
  argsAgree := by intro σ _ _ h₁ h₂; cases σ <;> simp at h₁ h₂
  retAgree := by intro σ _ _ h₁ h₂; cases σ <;> simp at h₁ h₂

/-- If `G.subSorts₁.invFun s = none`, the no-junk condition guarantees `(G.subSorts₂.invFun s)`
is `some`. -/
theorem Combinable.isSome_subSorts₂_of_none {sig₁ sig₂ : Signature.{u}}
    (G : Combinable sig₁ sig₂) {s : G.UnitedSorts} (h₁ : G.subSorts₁.invFun s = none) :
    (G.subSorts₂.invFun s).isSome = true := by
  rcases G.noJunkSorts s with ⟨s₁, hs₁⟩ | ⟨s₂, hs₂⟩
  · rw [h₁] at hs₁; cases hs₁
  · simp [hs₂]

/-- If `G.subSymb₁.invFun σ = none`, the no-junk condition guarantees `(G.subSymb₂.invFun σ)`
is `some`. -/
theorem Combinable.isSome_subSymb₂_of_none {sig₁ sig₂ : Signature.{u}}
    (G : Combinable sig₁ sig₂) {σ : G.UnitedSymb} (h₁ : G.subSymb₁.invFun σ = none) :
    (G.subSymb₂.invFun σ).isSome = true := by
  rcases G.noJunkSymb σ with ⟨σ₁, hσ₁⟩ | ⟨σ₂, hσ₂⟩
  · rw [h₁] at hσ₁; cases hσ₁
  · simp [hσ₂]

/-- Combine (glue) two signatures along a `Combinable` witness `G`, preferring `sig₁` whenever
`G.subSorts₁.invFun` / `G.subSymb₁.invFun` returns `some` and falling back to `sig₂` via
`Option.get` and the no-junk axioms otherwise. -/
@[expose] def combine {sig₁ sig₂ : Signature.{u}} (G : Combinable sig₁ sig₂) : Signature.{u} where
  Sorts := G.UnitedSorts
  EV s :=
    match h₁ : G.subSorts₁.invFun s with
    | some s₁ => sig₁.EV s₁
    | none => sig₂.EV ((G.subSorts₂.invFun s).get (G.isSome_subSorts₂_of_none h₁))
  SV s :=
    match h₁ : G.subSorts₁.invFun s with
    | some s₁ => sig₁.SV s₁
    | none => sig₂.SV ((G.subSorts₂.invFun s).get (G.isSome_subSorts₂_of_none h₁))
  Symb := G.UnitedSymb
  params σ :=
    match h₁ : G.subSymb₁.invFun σ with
    | some σ₁ => (sig₁.params σ₁).map G.subSorts₁.toFun
    | none =>
      (sig₂.params ((G.subSymb₂.invFun σ).get (G.isSome_subSymb₂_of_none h₁))).map
        G.subSorts₂.toFun
  ret σ :=
    match h₁ : G.subSymb₁.invFun σ with
    | some σ₁ => G.subSorts₁.toFun (sig₁.ret σ₁)
    | none =>
      G.subSorts₂.toFun (sig₂.ret ((G.subSymb₂.invFun σ).get (G.isSome_subSymb₂_of_none h₁)))

section CombineAPI
variable {sig₁ sig₂ : Signature.{u}} (G : Combinable sig₁ sig₂)

@[simp] theorem combine_sorts : (combine G).Sorts = G.UnitedSorts := by rfl
@[simp] theorem combine_symb : (combine G).Symb = G.UnitedSymb := by rfl

/-- When `G.subSorts₁.invFun s = some s₁`, `(combine G).EV s` equals `sig₁.EV s₁`. -/
theorem combine_ev_of_sub₁ {s : G.UnitedSorts} {s₁ : sig₁.Sorts}
    (h₁ : G.subSorts₁.invFun s = some s₁) : (combine G).EV s = sig₁.EV s₁ := by
  dsimp [combine]; split
  · rename_i _ h₁'; rw [h₁] at h₁'; cases h₁'; rfl
  · rename_i h₁'; rw [h₁] at h₁'; cases h₁'

/-- When `G.subSorts₁.invFun s = some s₁`, `(combine G).SV s` equals `sig₁.SV s₁`. -/
theorem combine_sv_of_sub₁ {s : G.UnitedSorts} {s₁ : sig₁.Sorts}
    (h₁ : G.subSorts₁.invFun s = some s₁) : (combine G).SV s = sig₁.SV s₁ := by
  dsimp [combine]; split
  · rename_i _ h₁'; rw [h₁] at h₁'; cases h₁'; rfl
  · rename_i h₁'; rw [h₁] at h₁'; cases h₁'

/-- At an embedded left sort `G.subSorts₁.toFun s₁`, `(combine G).EV` equals `sig₁.EV s₁`. -/
@[simp] theorem combine_ev_toFun₁ (s₁ : sig₁.Sorts) :
    (combine G).EV (G.subSorts₁.toFun s₁) = sig₁.EV s₁ :=
  combine_ev_of_sub₁ G (G.subSorts₁.left_inv s₁)

/-- At an embedded left sort `G.subSorts₁.toFun s₁`, `(combine G).SV` equals `sig₁.SV s₁`. -/
@[simp] theorem combine_sv_toFun₁ (s₁ : sig₁.Sorts) :
    (combine G).SV (G.subSorts₁.toFun s₁) = sig₁.SV s₁ :=
  combine_sv_of_sub₁ G (G.subSorts₁.left_inv s₁)

/-- Equivalence `sig₁.EV s₁ ≃ (combine G).EV s` whenever `G.subSorts₁.invFun s = some s₁`. -/
@[expose] def combineEVEquivOfSub₁ {s : G.UnitedSorts} {s₁ : sig₁.Sorts}
    (h₁ : G.subSorts₁.invFun s = some s₁) : sig₁.EV s₁ ≃ (combine G).EV s :=
  Equiv.cast (combine_ev_of_sub₁ G h₁).symm

/-- Equivalence `sig₁.SV s₁ ≃ (combine G).SV s` whenever `G.subSorts₁.invFun s = some s₁`. -/
@[expose] def combineSVEquivOfSub₁ {s : G.UnitedSorts} {s₁ : sig₁.Sorts}
    (h₁ : G.subSorts₁.invFun s = some s₁) : sig₁.SV s₁ ≃ (combine G).SV s :=
  Equiv.cast (combine_sv_of_sub₁ G h₁).symm

/-- Equivalence `sig₁.EV s₁ ≃ (combine G).EV (G.subSorts₁.toFun s₁)`. -/
@[expose] def combineEVEquivToFun₁ (s₁ : sig₁.Sorts) :
    sig₁.EV s₁ ≃ (combine G).EV (G.subSorts₁.toFun s₁) :=
  combineEVEquivOfSub₁ G (G.subSorts₁.left_inv s₁)

/-- Equivalence `sig₁.SV s₁ ≃ (combine G).SV (G.subSorts₁.toFun s₁)`. -/
@[expose] def combineSVEquivToFun₁ (s₁ : sig₁.Sorts) :
    sig₁.SV s₁ ≃ (combine G).SV (G.subSorts₁.toFun s₁) :=
  combineSVEquivOfSub₁ G (G.subSorts₁.left_inv s₁)

/-- When `G.subSorts₁.invFun s = none` and `G.subSorts₂.invFun s = some s₂`, `(combine G).EV s`
equals `sig₂.EV s₂`. -/
theorem combine_ev_of_none_of_sub₂ {s : G.UnitedSorts} {s₂ : sig₂.Sorts}
    (h₁ : G.subSorts₁.invFun s = none) (h₂ : G.subSorts₂.invFun s = some s₂) :
    (combine G).EV s = sig₂.EV s₂ := by
  dsimp [combine]; split
  · rename_i _ h₁'; rw [h₁] at h₁'; cases h₁'
  · simp [h₂]

/-- When `G.subSorts₁.invFun s = none` and `G.subSorts₂.invFun s = some s₂`, `(combine G).SV s`
equals `sig₂.SV s₂`. -/
theorem combine_sv_of_none_of_sub₂ {s : G.UnitedSorts} {s₂ : sig₂.Sorts}
    (h₁ : G.subSorts₁.invFun s = none) (h₂ : G.subSorts₂.invFun s = some s₂) :
    (combine G).SV s = sig₂.SV s₂ := by
  dsimp [combine]; split
  · rename_i _ h₁'; rw [h₁] at h₁'; cases h₁'
  · simp [h₂]

/-- Equivalence `sig₂.EV s₂ ≃ (combine G).EV s` whenever `G.subSorts₂.invFun s = some s₂`,
dispatching either through `(G.evAgree s s₁ s₂ h₁ h₂).symm` on shared sorts or `Equiv.cast` on
sorts exclusive to `sig₂`. -/
@[expose] def combineEVEquivOfSub₂ {s : G.UnitedSorts} {s₂ : sig₂.Sorts}
    (h₂ : G.subSorts₂.invFun s = some s₂) : sig₂.EV s₂ ≃ (combine G).EV s :=
  match h₁ : G.subSorts₁.invFun s with
  | some s₁ => (G.evAgree s s₁ s₂ h₁ h₂).symm.trans (combineEVEquivOfSub₁ G h₁)
  | none => Equiv.cast (combine_ev_of_none_of_sub₂ G h₁ h₂).symm

/-- Equivalence `sig₂.SV s₂ ≃ (combine G).SV s` whenever `G.subSorts₂.invFun s = some s₂`. -/
@[expose] def combineSVEquivOfSub₂ {s : G.UnitedSorts} {s₂ : sig₂.Sorts}
    (h₂ : G.subSorts₂.invFun s = some s₂) : sig₂.SV s₂ ≃ (combine G).SV s :=
  match h₁ : G.subSorts₁.invFun s with
  | some s₁ => (G.svAgree s s₁ s₂ h₁ h₂).symm.trans (combineSVEquivOfSub₁ G h₁)
  | none => Equiv.cast (combine_sv_of_none_of_sub₂ G h₁ h₂).symm

/-- Equivalence `sig₂.EV s₂ ≃ (combine G).EV (G.subSorts₂.toFun s₂)`. -/
@[expose] def combineEVEquivToFun₂ (s₂ : sig₂.Sorts) :
    sig₂.EV s₂ ≃ (combine G).EV (G.subSorts₂.toFun s₂) :=
  combineEVEquivOfSub₂ G (G.subSorts₂.left_inv s₂)

/-- Equivalence `sig₂.SV s₂ ≃ (combine G).SV (G.subSorts₂.toFun s₂)`. -/
@[expose] def combineSVEquivToFun₂ (s₂ : sig₂.Sorts) :
    sig₂.SV s₂ ≃ (combine G).SV (G.subSorts₂.toFun s₂) :=
  combineSVEquivOfSub₂ G (G.subSorts₂.left_inv s₂)

/-- Parameter sort list of a combined symbol originating from `sig₁`. -/
theorem combine_params_of_sub₁ {σ : G.UnitedSymb} {σ₁ : sig₁.Symb}
    (h₁ : G.subSymb₁.invFun σ = some σ₁) :
    (combine G).params σ = (sig₁.params σ₁).map G.subSorts₁.toFun := by
  dsimp [combine]; split
  · rename_i _ h₁'; rw [h₁] at h₁'; cases h₁'; rfl
  · rename_i h₁'; rw [h₁] at h₁'; cases h₁'

/-- Return sort of a combined symbol originating from `sig₁`. -/
theorem combine_ret_of_sub₁ {σ : G.UnitedSymb} {σ₁ : sig₁.Symb}
    (h₁ : G.subSymb₁.invFun σ = some σ₁) :
    (combine G).ret σ = G.subSorts₁.toFun (sig₁.ret σ₁) := by
  dsimp [combine]; split
  · rename_i _ h₁'; rw [h₁] at h₁'; cases h₁'; rfl
  · rename_i h₁'; rw [h₁] at h₁'; cases h₁'

@[simp] theorem combine_params_toFun₁ (σ₁ : sig₁.Symb) :
    (combine G).params (G.subSymb₁.toFun σ₁) = (sig₁.params σ₁).map G.subSorts₁.toFun :=
  combine_params_of_sub₁ G (G.subSymb₁.left_inv σ₁)

@[simp] theorem combine_ret_toFun₁ (σ₁ : sig₁.Symb) :
    (combine G).ret (G.subSymb₁.toFun σ₁) = G.subSorts₁.toFun (sig₁.ret σ₁) :=
  combine_ret_of_sub₁ G (G.subSymb₁.left_inv σ₁)

/-- Parameter sort list of a combined symbol originating from `sig₂`. -/
theorem combine_params_of_sub₂ {σ : G.UnitedSymb} {σ₂ : sig₂.Symb}
    (h₂ : G.subSymb₂.invFun σ = some σ₂) :
    (combine G).params σ = (sig₂.params σ₂).map G.subSorts₂.toFun := by
  dsimp [combine]
  split
  · rename_i σ₁ h₁
    exact G.argsAgree σ σ₁ σ₂ h₁ h₂
  · simp [h₂]

/-- Return sort of a combined symbol originating from `sig₂`. -/
theorem combine_ret_of_sub₂ {σ : G.UnitedSymb} {σ₂ : sig₂.Symb}
    (h₂ : G.subSymb₂.invFun σ = some σ₂) :
    (combine G).ret σ = G.subSorts₂.toFun (sig₂.ret σ₂) := by
  dsimp [combine]
  split
  · rename_i σ₁ h₁
    exact G.retAgree σ σ₁ σ₂ h₁ h₂
  · simp [h₂]

@[simp] theorem combine_params_toFun₂ (σ₂ : sig₂.Symb) :
    (combine G).params (G.subSymb₂.toFun σ₂) = (sig₂.params σ₂).map G.subSorts₂.toFun :=
  combine_params_of_sub₂ G (G.subSymb₂.left_inv σ₂)

@[simp] theorem combine_ret_toFun₂ (σ₂ : sig₂.Symb) :
    (combine G).ret (G.subSymb₂.toFun σ₂) = G.subSorts₂.toFun (sig₂.ret σ₂) :=
  combine_ret_of_sub₂ G (G.subSymb₂.left_inv σ₂)

end CombineAPI

/-! ### Semilattice laws of signature combining -/

/-- Symmetric `Combinable` witness obtained by swapping the two constituent signatures and their
partial-isomorphism embeddings. -/
@[expose] def combineCommCombinable {sig₁ sig₂ : Signature.{u}} (H₁ : Combinable sig₁ sig₂) :
    Combinable sig₂ sig₁ where
  UnitedSorts := H₁.UnitedSorts
  subSorts₁ := H₁.subSorts₂
  subSorts₂ := H₁.subSorts₁
  noJunkSorts := by intro s; exact (H₁.noJunkSorts s).symm
  evAgree s s₂ s₁ h₂ h₁ := (H₁.evAgree s s₁ s₂ h₁ h₂).symm
  svAgree s s₂ s₁ h₂ h₁ := (H₁.svAgree s s₁ s₂ h₁ h₂).symm
  UnitedSymb := H₁.UnitedSymb
  subSymb₁ := H₁.subSymb₂
  subSymb₂ := H₁.subSymb₁
  noJunkSymb := by intro σ; exact (H₁.noJunkSymb σ).symm
  argsAgree := by intro σ σ₂ σ₁ h₂ h₁; exact (H₁.argsAgree σ σ₁ σ₂ h₁ h₂).symm
  retAgree := by intro σ σ₂ σ₁ h₂ h₁; exact (H₁.retAgree σ σ₁ σ₂ h₁ h₂).symm

/-- Signature combining is commutative: any `Combinable sig₁ sig₂` witness induces a symmetric
`Combinable sig₂ sig₁` witness whose combined signature is equivalent to `combine H₁`. -/
@[expose] def combineComm {sig₁ sig₂ : Signature.{u}} (H₁ : Combinable sig₁ sig₂) :
    (H₂ : Combinable sig₂ sig₁) × SigEquiv (combine H₁) (combine H₂) :=
  let H₂ := combineCommCombinable H₁
  ⟨H₂, {
    sortEquiv := Equiv.refl H₁.UnitedSorts
    symbEquiv := Equiv.refl H₁.UnitedSymb
    evEquiv s :=
      match h₁ : H₁.subSorts₁.invFun s with
      | some s₁ => (combineEVEquivOfSub₁ H₁ h₁).symm.trans (combineEVEquivOfSub₂ H₂ h₁)
      | none =>
        let h₂ : H₁.subSorts₂.invFun s =
            some ((H₁.subSorts₂.invFun s).get (H₁.isSome_subSorts₂_of_none h₁)) :=
          (Option.some_get _).symm
        (combineEVEquivOfSub₂ H₁ h₂).symm.trans (combineEVEquivOfSub₁ H₂ h₂)
    svEquiv s :=
      match h₁ : H₁.subSorts₁.invFun s with
      | some s₁ => (combineSVEquivOfSub₁ H₁ h₁).symm.trans (combineSVEquivOfSub₂ H₂ h₁)
      | none =>
        let h₂ : H₁.subSorts₂.invFun s =
            some ((H₁.subSorts₂.invFun s).get (H₁.isSome_subSorts₂_of_none h₁)) :=
          (Option.some_get _).symm
        (combineSVEquivOfSub₂ H₁ h₂).symm.trans (combineSVEquivOfSub₁ H₂ h₂)
    params_eq := by
      intro σ
      change ((combine H₁).params σ).map id = (combine H₂).params σ
      rw [List.map_id]
      rcases H₁.noJunkSymb σ with ⟨σ₁, h₁⟩ | ⟨σ₂, h₂⟩
      · rw [combine_params_of_sub₁ H₁ h₁, combine_params_of_sub₂ H₂ h₁]; rfl
      · rw [combine_params_of_sub₂ H₁ h₂, combine_params_of_sub₁ H₂ h₂]; rfl
    ret_eq := by
      intro σ
      change (combine H₁).ret σ = (combine H₂).ret σ
      rcases H₁.noJunkSymb σ with ⟨σ₁, h₁⟩ | ⟨σ₂, h₂⟩
      · rw [combine_ret_of_sub₁ H₁ h₁, combine_ret_of_sub₂ H₂ h₁]; rfl
      · rw [combine_ret_of_sub₂ H₁ h₂, combine_ret_of_sub₁ H₂ h₂]; rfl
  }⟩

section AssocHelpers
variable {sig₁ sig₂ sig₃ : Signature.{u}} (H₁ : Combinable sig₁ sig₂)
  (H₂ : Combinable (combine H₁) sig₃)

/-- Predicate cutting out the sorts in `H₂.UnitedSorts` originating from `sig₂` or `sig₃`. -/
@[expose] def AssocSortPred (u : H₂.UnitedSorts) : Prop :=
  (∃ s₂, (H₁.subSorts₂.trans H₂.subSorts₁).invFun u = some s₂) ∨
    (∃ s₃, H₂.subSorts₂.invFun u = some s₃)

/-- Predicate cutting out the symbols in `H₂.UnitedSymb` originating from `sig₂` or `sig₃`. -/
@[expose] def AssocSymbPred (w : H₂.UnitedSymb) : Prop :=
  (∃ σ₂, (H₁.subSymb₂.trans H₂.subSymb₁).invFun w = some σ₂) ∨
    (∃ σ₃, H₂.subSymb₂.invFun w = some σ₃)

/-- Right-associated inner `Combinable sig₂ sig₃` witness constructed during `combineAssoc`. -/
@[expose] def combineAssocInner : Combinable sig₂ sig₃ :=
  let p₂ := H₁.subSorts₂.trans H₂.subSorts₁
  let p₃ := H₂.subSorts₂
  let q₂ := H₁.subSymb₂.trans H₂.subSymb₁
  let q₃ := H₂.subSymb₂
  { UnitedSorts := { u : H₂.UnitedSorts // AssocSortPred H₁ H₂ u }
    subSorts₁ := p₂.codRestrict (AssocSortPred H₁ H₂) (fun s₂ ↦ Or.inl ⟨s₂, p₂.left_inv s₂⟩)
    subSorts₂ := p₃.codRestrict (AssocSortPred H₁ H₂) (fun s₃ ↦ Or.inr ⟨s₃, p₃.left_inv s₃⟩)
    noJunkSorts := by intro ⟨u, hu⟩; exact hu
    evAgree := fun ⟨u, _⟩ s₂ s₃ h₂ h₃ ↦
      match hm : H₂.subSorts₁.invFun u with
      | none =>
        False.elim (by
          change (H₂.subSorts₁.invFun u).bind _ = _ at h₂; rw [hm] at h₂; cases h₂)
      | some s₁₂ =>
        let hs₂ : H₁.subSorts₂.invFun s₁₂ = some s₂ := by
          change (H₂.subSorts₁.invFun u).bind H₁.subSorts₂.invFun = some s₂ at h₂
          rw [hm] at h₂; exact h₂
        (combineEVEquivOfSub₂ H₁ hs₂).trans (H₂.evAgree u s₁₂ s₃ hm h₃)
    svAgree := fun ⟨u, _⟩ s₂ s₃ h₂ h₃ ↦
      match hm : H₂.subSorts₁.invFun u with
      | none =>
        False.elim (by
          change (H₂.subSorts₁.invFun u).bind _ = _ at h₂; rw [hm] at h₂; cases h₂)
      | some s₁₂ =>
        let hs₂ : H₁.subSorts₂.invFun s₁₂ = some s₂ := by
          change (H₂.subSorts₁.invFun u).bind H₁.subSorts₂.invFun = some s₂ at h₂
          rw [hm] at h₂; exact h₂
        (combineSVEquivOfSub₂ H₁ hs₂).trans (H₂.svAgree u s₁₂ s₃ hm h₃)
    UnitedSymb := { w : H₂.UnitedSymb // AssocSymbPred H₁ H₂ w }
    subSymb₁ := q₂.codRestrict (AssocSymbPred H₁ H₂) (fun σ₂ ↦ Or.inl ⟨σ₂, q₂.left_inv σ₂⟩)
    subSymb₂ := q₃.codRestrict (AssocSymbPred H₁ H₂) (fun σ₃ ↦ Or.inr ⟨σ₃, q₃.left_inv σ₃⟩)
    noJunkSymb := by intro ⟨w, hw⟩; exact hw
    argsAgree := by
      intro ⟨w, _⟩ σ₂ σ₃ h₂ h₃
      change (H₂.subSymb₁.invFun w).bind H₁.subSymb₂.invFun = some σ₂ at h₂
      rcases hm : H₂.subSymb₁.invFun w with _ | σ₁₂
      · rw [hm] at h₂; cases h₂
      · rw [hm] at h₂
        apply List.map_injective_iff.mpr Subtype.val_injective
        have lhs_eq :
            ((sig₂.params σ₂).map
              (p₂.codRestrict (AssocSortPred H₁ H₂)
                (fun s₂ ↦ Or.inl ⟨s₂, p₂.left_inv s₂⟩)).toFun).map Subtype.val =
              ((sig₂.params σ₂).map H₁.subSorts₂.toFun).map H₂.subSorts₁.toFun :=
          List.map_map.trans
            (List.map_map (g := H₂.subSorts₁.toFun) (f := H₁.subSorts₂.toFun)
              (l := sig₂.params σ₂)).symm
        have rhs_eq :
            ((sig₃.params σ₃).map
              (p₃.codRestrict (AssocSortPred H₁ H₂)
                (fun s₃ ↦ Or.inr ⟨s₃, p₃.left_inv s₃⟩)).toFun).map Subtype.val =
              (sig₃.params σ₃).map H₂.subSorts₂.toFun :=
          List.map_map
        exact lhs_eq.trans
          ((congrArg (List.map H₂.subSorts₁.toFun) (combine_params_of_sub₂ H₁ h₂).symm).trans
            ((H₂.argsAgree w σ₁₂ σ₃ hm h₃).trans rhs_eq.symm))
    retAgree := by
      intro ⟨w, _⟩ σ₂ σ₃ h₂ h₃
      change (H₂.subSymb₁.invFun w).bind H₁.subSymb₂.invFun = some σ₂ at h₂
      rcases hm : H₂.subSymb₁.invFun w with _ | σ₁₂
      · rw [hm] at h₂; cases h₂
      · rw [hm] at h₂
        apply Subtype.ext
        exact (congrArg H₂.subSorts₁.toFun (combine_ret_of_sub₂ H₁ h₂).symm).trans
          (H₂.retAgree w σ₁₂ σ₃ hm h₃) }

/-- Element-variable equivalence comparing `combine (combineAssocInner H₁ H₂)` with `combine H₂`. -/
def assocInnerEVEquiv (u₂₃ : (combineAssocInner H₁ H₂).UnitedSorts) :
    (combine (combineAssocInner H₁ H₂)).EV u₂₃ ≃ (combine H₂).EV u₂₃.1 :=
  let H₃ := combineAssocInner H₁ H₂
  match h₂ : H₃.subSorts₁.invFun u₂₃ with
  | some s₂ =>
    match hm : H₂.subSorts₁.invFun u₂₃.1 with
    | none =>
      False.elim (by
        change (H₂.subSorts₁.invFun u₂₃.1).bind _ = some s₂ at h₂
        rw [hm] at h₂; cases h₂)
    | some s₁₂ =>
      let hs₂ : H₁.subSorts₂.invFun s₁₂ = some s₂ := by
        change (H₂.subSorts₁.invFun u₂₃.1).bind H₁.subSorts₂.invFun = some s₂ at h₂
        rw [hm] at h₂; exact h₂
      (combineEVEquivOfSub₁ H₃ h₂).symm.trans
        ((combineEVEquivOfSub₂ H₁ hs₂).trans (combineEVEquivOfSub₁ H₂ hm))
  | none =>
    let h₃ : H₃.subSorts₂.invFun u₂₃ =
        some ((H₃.subSorts₂.invFun u₂₃).get (H₃.isSome_subSorts₂_of_none h₂)) :=
      (Option.some_get _).symm
    (combineEVEquivOfSub₂ H₃ h₃).symm.trans (combineEVEquivOfSub₂ H₂ h₃)

/-- Set-variable equivalence comparing `combine (combineAssocInner H₁ H₂)` with `combine H₂`. -/
def assocInnerSVEquiv (u₂₃ : (combineAssocInner H₁ H₂).UnitedSorts) :
    (combine (combineAssocInner H₁ H₂)).SV u₂₃ ≃ (combine H₂).SV u₂₃.1 :=
  let H₃ := combineAssocInner H₁ H₂
  match h₂ : H₃.subSorts₁.invFun u₂₃ with
  | some s₂ =>
    match hm : H₂.subSorts₁.invFun u₂₃.1 with
    | none =>
      False.elim (by
        change (H₂.subSorts₁.invFun u₂₃.1).bind _ = some s₂ at h₂
        rw [hm] at h₂; cases h₂)
    | some s₁₂ =>
      let hs₂ : H₁.subSorts₂.invFun s₁₂ = some s₂ := by
        change (H₂.subSorts₁.invFun u₂₃.1).bind H₁.subSorts₂.invFun = some s₂ at h₂
        rw [hm] at h₂; exact h₂
      (combineSVEquivOfSub₁ H₃ h₂).symm.trans
        ((combineSVEquivOfSub₂ H₁ hs₂).trans (combineSVEquivOfSub₁ H₂ hm))
  | none =>
    let h₃ : H₃.subSorts₂.invFun u₂₃ =
        some ((H₃.subSorts₂.invFun u₂₃).get (H₃.isSome_subSorts₂_of_none h₂)) :=
      (Option.some_get _).symm
    (combineSVEquivOfSub₂ H₃ h₃).symm.trans (combineSVEquivOfSub₂ H₂ h₃)

/-- Element-variable equivalence from `sig₁` to `combine H₂` on left-embedded sorts. -/
def assocLeftEVEquiv {u : H₂.UnitedSorts} {s₁ : sig₁.Sorts}
    (h₁ : (H₁.subSorts₁.trans H₂.subSorts₁).invFun u = some s₁) :
    sig₁.EV s₁ ≃ (combine H₂).EV u :=
  match hm : H₂.subSorts₁.invFun u with
  | none =>
    False.elim (by
      change (H₂.subSorts₁.invFun u).bind _ = some s₁ at h₁
      rw [hm] at h₁; cases h₁)
  | some s₁₂ =>
    let hs₁ : H₁.subSorts₁.invFun s₁₂ = some s₁ := by
      change (H₂.subSorts₁.invFun u).bind H₁.subSorts₁.invFun = some s₁ at h₁
      rw [hm] at h₁; exact h₁
    (combineEVEquivOfSub₁ H₁ hs₁).trans (combineEVEquivOfSub₁ H₂ hm)

/-- Set-variable equivalence from `sig₁` to `combine H₂` on left-embedded sorts. -/
def assocLeftSVEquiv {u : H₂.UnitedSorts} {s₁ : sig₁.Sorts}
    (h₁ : (H₁.subSorts₁.trans H₂.subSorts₁).invFun u = some s₁) :
    sig₁.SV s₁ ≃ (combine H₂).SV u :=
  match hm : H₂.subSorts₁.invFun u with
  | none =>
    False.elim (by
      change (H₂.subSorts₁.invFun u).bind _ = some s₁ at h₁
      rw [hm] at h₁; cases h₁)
  | some s₁₂ =>
    let hs₁ : H₁.subSorts₁.invFun s₁₂ = some s₁ := by
      change (H₂.subSorts₁.invFun u).bind H₁.subSorts₁.invFun = some s₁ at h₁
      rw [hm] at h₁; exact h₁
    (combineSVEquivOfSub₁ H₁ hs₁).trans (combineSVEquivOfSub₁ H₂ hm)

private theorem assocInner_params (w₂₃ : (combineAssocInner H₁ H₂).UnitedSymb) :
    ((combine (combineAssocInner H₁ H₂)).params w₂₃).map Subtype.val =
      (combine H₂).params w₂₃.1 := by
  let H₃ := combineAssocInner H₁ H₂
  rcases H₃.noJunkSymb w₂₃ with ⟨σ₂, h₂⟩ | ⟨σ₃, h₃⟩
  · have hp := congrArg (List.map Subtype.val) (combine_params_of_sub₁ H₃ h₂)
    change (H₂.subSymb₁.invFun w₂₃.1).bind H₁.subSymb₂.invFun = some σ₂ at h₂
    rcases hm : H₂.subSymb₁.invFun w₂₃.1 with _ | σ₁₂
    · rw [hm] at h₂; cases h₂
    · rw [hm] at h₂
      have hmap : ((sig₂.params σ₂).map H₃.subSorts₁.toFun).map Subtype.val =
          ((sig₂.params σ₂).map H₁.subSorts₂.toFun).map H₂.subSorts₁.toFun :=
        List.map_map.trans
          (List.map_map (g := H₂.subSorts₁.toFun) (f := H₁.subSorts₂.toFun)
            (l := sig₂.params σ₂)).symm
      exact hp.trans (hmap.trans
        ((congrArg (List.map H₂.subSorts₁.toFun) (combine_params_of_sub₂ H₁ h₂).symm).trans
          (combine_params_of_sub₁ H₂ hm).symm))
  · have hp := congrArg (List.map Subtype.val) (combine_params_of_sub₂ H₃ h₃)
    have hmap : ((sig₃.params σ₃).map H₃.subSorts₂.toFun).map Subtype.val =
        (sig₃.params σ₃).map H₂.subSorts₂.toFun :=
      List.map_map
    exact hp.trans (hmap.trans (combine_params_of_sub₂ H₂ h₃).symm)

private theorem assocInner_ret (w₂₃ : (combineAssocInner H₁ H₂).UnitedSymb) :
    ((combine (combineAssocInner H₁ H₂)).ret w₂₃).1 = (combine H₂).ret w₂₃.1 := by
  let H₃ := combineAssocInner H₁ H₂
  rcases H₃.noJunkSymb w₂₃ with ⟨σ₂, h₂⟩ | ⟨σ₃, h₃⟩
  · rw [combine_ret_of_sub₁ H₃ h₂]
    change (H₂.subSymb₁.invFun w₂₃.1).bind H₁.subSymb₂.invFun = some σ₂ at h₂
    rcases hm : H₂.subSymb₁.invFun w₂₃.1 with _ | σ₁₂
    · rw [hm] at h₂; cases h₂
    · rw [hm] at h₂
      exact (congrArg H₂.subSorts₁.toFun (combine_ret_of_sub₂ H₁ h₂).symm).trans
        (combine_ret_of_sub₁ H₂ hm).symm
  · rw [combine_ret_of_sub₂ H₃ h₃]
    exact (combine_ret_of_sub₂ H₂ h₃).symm

private theorem assocLeft_params {w : H₂.UnitedSymb} {σ₁ : sig₁.Symb}
    (h₁ : (H₁.subSymb₁.trans H₂.subSymb₁).invFun w = some σ₁) :
    (sig₁.params σ₁).map (H₁.subSorts₁.trans H₂.subSorts₁).toFun = (combine H₂).params w := by
  change (H₂.subSymb₁.invFun w).bind H₁.subSymb₁.invFun = some σ₁ at h₁
  rcases hm : H₂.subSymb₁.invFun w with _ | σ₁₂
  · rw [hm] at h₁; cases h₁
  · rw [hm] at h₁
    exact (List.map_map (g := H₂.subSorts₁.toFun) (f := H₁.subSorts₁.toFun)
        (l := sig₁.params σ₁)).symm.trans
      ((congrArg (List.map H₂.subSorts₁.toFun) (combine_params_of_sub₁ H₁ h₁).symm).trans
        (combine_params_of_sub₁ H₂ hm).symm)

private theorem assocLeft_ret {w : H₂.UnitedSymb} {σ₁ : sig₁.Symb}
    (h₁ : (H₁.subSymb₁.trans H₂.subSymb₁).invFun w = some σ₁) :
    (H₁.subSorts₁.trans H₂.subSorts₁).toFun (sig₁.ret σ₁) = (combine H₂).ret w := by
  change (H₂.subSymb₁.invFun w).bind H₁.subSymb₁.invFun = some σ₁ at h₁
  rcases hm : H₂.subSymb₁.invFun w with _ | σ₁₂
  · rw [hm] at h₁; cases h₁
  · rw [hm] at h₁
    exact (congrArg H₂.subSorts₁.toFun (combine_ret_of_sub₁ H₁ h₁).symm).trans
      (combine_ret_of_sub₁ H₂ hm).symm

end AssocHelpers

/-- Signature combining is associative: whenever `sig₁` and `sig₂` are combinable via `H₁` and
`combine H₁` is combinable with `sig₃` via `H₂`, `sig₂` and `sig₃` are combinable via `H₃` and
`sig₁` is combinable with `combine H₃` via `H₄` with `SigEquiv (combine H₂) (combine H₄)`. -/
noncomputable def combineAssoc {sig₁ sig₂ sig₃ : Signature.{u}} (H₁ : Combinable sig₁ sig₂)
    (H₂ : Combinable (combine H₁) sig₃) :
    (H₃ : Combinable sig₂ sig₃) × (H₄ : Combinable sig₁ (combine H₃)) ×
      SigEquiv (combine H₂) (combine H₄) :=
  let H₃ : Combinable sig₂ sig₃ := combineAssocInner H₁ H₂
  let H₄ : Combinable sig₁ (combine H₃) :=
    { UnitedSorts := H₂.UnitedSorts
      subSorts₁ := H₁.subSorts₁.trans H₂.subSorts₁
      subSorts₂ := subtypePartialIso (AssocSortPred H₁ H₂)
      noJunkSorts := by
        intro u
        rcases H₂.noJunkSorts u with ⟨s₁₂, hm⟩ | ⟨s₃, h₃⟩
        · rcases H₁.noJunkSorts s₁₂ with ⟨s₁, hs₁⟩ | ⟨s₂, hs₂⟩
          · refine Or.inl ⟨s₁, ?_⟩
            change (H₂.subSorts₁.invFun u).bind H₁.subSorts₁.invFun = some s₁
            rw [hm]; exact hs₁
          · have hu : AssocSortPred H₁ H₂ u := Or.inl ⟨s₂, by
              change (H₂.subSorts₁.invFun u).bind H₁.subSorts₂.invFun = some s₂
              rw [hm]; exact hs₂⟩
            exact Or.inr ⟨⟨u, hu⟩, subtypePartialIso_invFun_of_pos hu⟩
        · have hu : AssocSortPred H₁ H₂ u := Or.inr ⟨s₃, h₃⟩
          exact Or.inr ⟨⟨u, hu⟩, subtypePartialIso_invFun_of_pos hu⟩
      evAgree := fun u s₁ u₂₃ h₁ h₂₃ ↦
        let hu : u₂₃.1 = u := (subtypePartialIso (AssocSortPred H₁ H₂)).right_inv u u₂₃ h₂₃
        (assocLeftEVEquiv H₁ H₂ h₁).trans
          ((Equiv.cast (congrArg (combine H₂).EV hu.symm)).trans
            (assocInnerEVEquiv H₁ H₂ u₂₃).symm)
      svAgree := fun u s₁ u₂₃ h₁ h₂₃ ↦
        let hu : u₂₃.1 = u := (subtypePartialIso (AssocSortPred H₁ H₂)).right_inv u u₂₃ h₂₃
        (assocLeftSVEquiv H₁ H₂ h₁).trans
          ((Equiv.cast (congrArg (combine H₂).SV hu.symm)).trans
            (assocInnerSVEquiv H₁ H₂ u₂₃).symm)
      UnitedSymb := H₂.UnitedSymb
      subSymb₁ := H₁.subSymb₁.trans H₂.subSymb₁
      subSymb₂ := subtypePartialIso (AssocSymbPred H₁ H₂)
      noJunkSymb := by
        intro w
        rcases H₂.noJunkSymb w with ⟨σ₁₂, hm⟩ | ⟨σ₃, h₃⟩
        · rcases H₁.noJunkSymb σ₁₂ with ⟨σ₁, hσ₁⟩ | ⟨σ₂, hσ₂⟩
          · refine Or.inl ⟨σ₁, ?_⟩
            change (H₂.subSymb₁.invFun w).bind H₁.subSymb₁.invFun = some σ₁
            rw [hm]; exact hσ₁
          · have hw : AssocSymbPred H₁ H₂ w := Or.inl ⟨σ₂, by
              change (H₂.subSymb₁.invFun w).bind H₁.subSymb₂.invFun = some σ₂
              rw [hm]; exact hσ₂⟩
            exact Or.inr ⟨⟨w, hw⟩, subtypePartialIso_invFun_of_pos hw⟩
        · have hw : AssocSymbPred H₁ H₂ w := Or.inr ⟨σ₃, h₃⟩
          exact Or.inr ⟨⟨w, hw⟩, subtypePartialIso_invFun_of_pos hw⟩
      argsAgree := by
        intro w σ₁ w₂₃ h₁ h₂₃
        have hw : w₂₃.1 = w := (subtypePartialIso (AssocSymbPred H₁ H₂)).right_inv w w₂₃ h₂₃
        rw [assocLeft_params H₁ H₂ h₁, ← hw]
        exact (assocInner_params H₁ H₂ w₂₃).symm
      retAgree := by
        intro w σ₁ w₂₃ h₁ h₂₃
        have hw : w₂₃.1 = w := (subtypePartialIso (AssocSymbPred H₁ H₂)).right_inv w w₂₃ h₂₃
        rw [assocLeft_ret H₁ H₂ h₁, ← hw]
        exact (assocInner_ret H₁ H₂ w₂₃).symm }
  ⟨H₃, H₄, {
    sortEquiv := Equiv.refl H₂.UnitedSorts
    symbEquiv := Equiv.refl H₂.UnitedSymb
    evEquiv u :=
      match h₁ : H₄.subSorts₁.invFun u with
      | some s₁ => (assocLeftEVEquiv H₁ H₂ h₁).symm.trans (combineEVEquivOfSub₁ H₄ h₁)
      | none =>
        let u₂₃ := (H₄.subSorts₂.invFun u).get (H₄.isSome_subSorts₂_of_none h₁)
        let h₂₃ : H₄.subSorts₂.invFun u = some u₂₃ := (Option.some_get _).symm
        let hu : u₂₃.1 = u := H₄.subSorts₂.right_inv u u₂₃ h₂₃
        (Equiv.cast (congrArg (combine H₂).EV hu.symm)).trans
          ((assocInnerEVEquiv H₁ H₂ u₂₃).symm.trans (combineEVEquivOfSub₂ H₄ h₂₃))
    svEquiv u :=
      match h₁ : H₄.subSorts₁.invFun u with
      | some s₁ => (assocLeftSVEquiv H₁ H₂ h₁).symm.trans (combineSVEquivOfSub₁ H₄ h₁)
      | none =>
        let u₂₃ := (H₄.subSorts₂.invFun u).get (H₄.isSome_subSorts₂_of_none h₁)
        let h₂₃ : H₄.subSorts₂.invFun u = some u₂₃ := (Option.some_get _).symm
        let hu : u₂₃.1 = u := H₄.subSorts₂.right_inv u u₂₃ h₂₃
        (Equiv.cast (congrArg (combine H₂).SV hu.symm)).trans
          ((assocInnerSVEquiv H₁ H₂ u₂₃).symm.trans (combineSVEquivOfSub₂ H₄ h₂₃))
    params_eq := by
      intro w
      change ((combine H₂).params w).map id = (combine H₄).params w
      rw [List.map_id]
      rcases H₄.noJunkSymb w with ⟨σ₁, h₁⟩ | ⟨w₂₃, h₂₃⟩
      · rw [combine_params_of_sub₁ H₄ h₁, assocLeft_params H₁ H₂ h₁]
      · have hw : w₂₃.1 = w := H₄.subSymb₂.right_inv w w₂₃ h₂₃
        rw [combine_params_of_sub₂ H₄ h₂₃, ← hw]
        exact (assocInner_params H₁ H₂ w₂₃).symm
    ret_eq := by
      intro w
      change (combine H₂).ret w = (combine H₄).ret w
      rcases H₄.noJunkSymb w with ⟨σ₁, h₁⟩ | ⟨w₂₃, h₂₃⟩
      · rw [combine_ret_of_sub₁ H₄ h₁, assocLeft_ret H₁ H₂ h₁]
      · have hw : w₂₃.1 = w := H₄.subSymb₂.right_inv w w₂₃ h₂₃
        rw [combine_ret_of_sub₂ H₄ h₂₃, ← hw]
        exact (assocInner_ret H₁ H₂ w₂₃).symm
  }⟩

/-- Diagonal `Combinable` witness identifying every sort and symbol of `sig` with itself. -/
@[expose] def combineIdemCombinable (sig : Signature.{u}) : Combinable sig sig where
  UnitedSorts := sig.Sorts
  subSorts₁ := PartialIso.refl sig.Sorts
  subSorts₂ := PartialIso.refl sig.Sorts
  noJunkSorts := by intro s; exact Or.inl ⟨s, rfl⟩
  evAgree s s₁ s₂ h₁ h₂ :=
    Equiv.cast (congrArg sig.EV ((Option.some.inj h₁).symm.trans (Option.some.inj h₂)))
  svAgree s s₁ s₂ h₂ h₁ :=
    Equiv.cast (congrArg sig.SV ((Option.some.inj h₂).symm.trans (Option.some.inj h₁)))
  UnitedSymb := sig.Symb
  subSymb₁ := PartialIso.refl sig.Symb
  subSymb₂ := PartialIso.refl sig.Symb
  noJunkSymb := by intro σ; exact Or.inl ⟨σ, rfl⟩
  argsAgree := by
    intro σ σ₁ σ₂ h₁ h₂
    cases Option.some.inj h₁
    cases Option.some.inj h₂
    rfl
  retAgree := by
    intro σ σ₁ σ₂ h₁ h₂
    cases Option.some.inj h₁
    cases Option.some.inj h₂
    rfl

/-- Signature combining is idempotent: every signature is combinable with itself and the resulting
composite signature is equivalent to `sig`. -/
@[expose]
def combineIdem (sig : Signature.{u}) : (H : Combinable sig sig) × SigEquiv (combine H) sig :=
  ⟨combineIdemCombinable sig, {
    sortEquiv := Equiv.refl sig.Sorts
    symbEquiv := Equiv.refl sig.Symb
    evEquiv _ := Equiv.refl _
    svEquiv _ := Equiv.refl _
    params_eq := by
      intro σ
      change ((sig.params σ).map id).map id = sig.params σ
      simp
    ret_eq := by intro _; rfl
  }⟩

/-! ### Signature order and constituent upper-bound projections -/

/-- Signature partial order `sig₁ ≼ sig₂`, witnessed by a combinability record
`H : Combinable sig₁ sig₂` together with a signature equivalence `SigEquiv (combine H) sig₂`. -/
@[expose] def SigLe (sig₁ sig₂ : Signature.{u}) : Type (u + 1) :=
  (H : Combinable sig₁ sig₂) × SigEquiv (combine H) sig₂

section SigLeAPI
variable {sig₁ sig₂ sig₃ sig : Signature.{u}}

/-- Induced partial isomorphism on sorts from `sig₁.Sorts` to `sig.Sorts` along
`H : SigLe sig₁ sig`. -/
@[expose] def SigLe.sortPartial (H : SigLe sig₁ sig) : PartialIso sig₁.Sorts sig.Sorts :=
  H.1.subSorts₁.trans (PartialIso.ofEquiv H.2.sortEquiv)

/-- Induced partial isomorphism on symbols from `sig₁.Symb` to `sig.Symb` along
`H : SigLe sig₁ sig`. -/
@[expose] def SigLe.symbPartial (H : SigLe sig₁ sig) : PartialIso sig₁.Symb sig.Symb :=
  H.1.subSymb₁.trans (PartialIso.ofEquiv H.2.symbEquiv)

/-- Unfolding equation for `(SigLe.sortPartial H).toFun`. -/
theorem SigLe.sortPartial_toFun (H : SigLe sig₁ sig) (s : sig₁.Sorts) :
    H.sortPartial.toFun s = H.2.sortEquiv (H.1.subSorts₁.toFun s) := by rfl

/-- Unfolding equation for `(SigLe.symbPartial H).toFun`. -/
theorem SigLe.symbPartial_toFun (H : SigLe sig₁ sig) (σ : sig₁.Symb) :
    H.symbPartial.toFun σ = H.2.symbEquiv (H.1.subSymb₁.toFun σ) := by rfl

/-- Induced equivalence of element variables `sig₁.EV s ≃ sig.EV (H.sortPartial.toFun s)`. -/
@[expose] def SigLe.evEquiv (H : SigLe sig₁ sig) (s : sig₁.Sorts) :
    sig₁.EV s ≃ sig.EV (H.sortPartial.toFun s) :=
  (combineEVEquivToFun₁ H.1 s).trans (H.2.evEquiv (H.1.subSorts₁.toFun s))

/-- Induced equivalence of set variables `sig₁.SV s ≃ sig.SV (H.sortPartial.toFun s)`. -/
@[expose] def SigLe.svEquiv (H : SigLe sig₁ sig) (s : sig₁.Sorts) :
    sig₁.SV s ≃ sig.SV (H.sortPartial.toFun s) :=
  (combineSVEquivToFun₁ H.1 s).trans (H.2.svEquiv (H.1.subSorts₁.toFun s))

/-- Parameter sort lists commute with `H.sortPartial` and `H.symbPartial`. -/
theorem SigLe.params_eq (H : SigLe sig₁ sig) (σ : sig₁.Symb) :
    (sig₁.params σ).map H.sortPartial.toFun = sig.params (H.symbPartial.toFun σ) :=
  (List.map_map (g := H.2.sortEquiv) (f := H.1.subSorts₁.toFun) (l := sig₁.params σ)).symm.trans
    ((congrArg (List.map H.2.sortEquiv) (combine_params_toFun₁ H.1 σ).symm).trans
      (H.2.params_eq (H.1.subSymb₁.toFun σ)))

/-- Return sorts commute with `H.sortPartial` and `H.symbPartial`. -/
theorem SigLe.ret_eq (H : SigLe sig₁ sig) (σ : sig₁.Symb) :
    H.sortPartial.toFun (sig₁.ret σ) = sig.ret (H.symbPartial.toFun σ) :=
  (congrArg H.2.sortEquiv (combine_ret_toFun₁ H.1 σ).symm).trans
    (H.2.ret_eq (H.1.subSymb₁.toFun σ))

/-- If `H.symbPartial.invFun σ = some σ₁`, then `sig.params σ` is the image of `sig₁.params σ₁`
under `H.sortPartial.toFun`. -/
theorem SigLe.params_eq_of_invFun_eq_some (H : SigLe sig₁ sig) {σ : sig.Symb} {σ₁ : sig₁.Symb}
    (h : H.symbPartial.invFun σ = some σ₁) :
    sig.params σ = (sig₁.params σ₁).map H.sortPartial.toFun := by
  rw [← H.symbPartial.right_inv σ σ₁ h]
  exact (H.params_eq σ₁).symm

/-- If `H.symbPartial.invFun σ = some σ₁`, then `sig.ret σ` equals
`H.sortPartial.toFun (sig₁.ret σ₁)`. -/
theorem SigLe.ret_eq_of_invFun_eq_some (H : SigLe sig₁ sig) {σ : sig.Symb} {σ₁ : sig₁.Symb}
    (h : H.symbPartial.invFun σ = some σ₁) :
    sig.ret σ = H.sortPartial.toFun (sig₁.ret σ₁) := by
  rw [← H.symbPartial.right_inv σ σ₁ h]
  exact (H.ret_eq σ₁).symm

/-- Construct a `SigLe sig₁ sig₂` witness from partial isomorphisms on sorts and symbols together
with compatible variable equivalences and symbol arities, using `sig₂.Sorts` and `sig₂.Symb`
directly as the unified carriers so that the induced `sortPartial` and `symbPartial` have
definitionally equal `toFun` maps. -/
@[expose] def SigLe.ofEmbedding (sortP : PartialIso sig₁.Sorts sig₂.Sorts)
    (symbP : PartialIso sig₁.Symb sig₂.Symb)
    (evE : ∀ s₁ : sig₁.Sorts, sig₁.EV s₁ ≃ sig₂.EV (sortP.toFun s₁))
    (svE : ∀ s₁ : sig₁.Sorts, sig₁.SV s₁ ≃ sig₂.SV (sortP.toFun s₁))
    (hParams : ∀ σ₁ : sig₁.Symb, (sig₁.params σ₁).map sortP.toFun = sig₂.params (symbP.toFun σ₁))
    (hRet : ∀ σ₁ : sig₁.Symb, sortP.toFun (sig₁.ret σ₁) = sig₂.ret (symbP.toFun σ₁)) :
    SigLe sig₁ sig₂ :=
  let H : Combinable sig₁ sig₂ :=
    { UnitedSorts := sig₂.Sorts
      subSorts₁ := sortP
      subSorts₂ := PartialIso.refl sig₂.Sorts
      noJunkSorts := by intro s₂; exact Or.inr ⟨s₂, rfl⟩
      evAgree := fun s₂ s₁ s₂' hs₁ hs₂ ↦
        (evE s₁).trans (Equiv.cast (congrArg sig₂.EV
          ((sortP.right_inv s₂ s₁ hs₁).trans (Option.some.inj hs₂))))
      svAgree := fun s₂ s₁ s₂' hs₁ hs₂ ↦
        (svE s₁).trans (Equiv.cast (congrArg sig₂.SV
          ((sortP.right_inv s₂ s₁ hs₁).trans (Option.some.inj hs₂))))
      UnitedSymb := sig₂.Symb
      subSymb₁ := symbP
      subSymb₂ := PartialIso.refl sig₂.Symb
      noJunkSymb := by intro σ₂; exact Or.inr ⟨σ₂, rfl⟩
      argsAgree := by
        intro σ₂ σ₁ σ₂' hσ₁ hσ₂
        cases Option.some.inj hσ₂
        have h := symbP.right_inv σ₂ σ₁ hσ₁
        rw [hParams σ₁, h]
        exact (List.map_id (sig₂.params σ₂)).symm
      retAgree := by
        intro σ₂ σ₁ σ₂' hσ₁ hσ₂
        cases Option.some.inj hσ₂
        rw [hRet σ₁, symbP.right_inv σ₂ σ₁ hσ₁]; rfl }
  ⟨H, {
    sortEquiv := Equiv.refl sig₂.Sorts
    symbEquiv := Equiv.refl sig₂.Symb
    evEquiv s₂ := (combineEVEquivOfSub₂ H (rfl : H.subSorts₂.invFun s₂ = some s₂)).symm
    svEquiv s₂ := (combineSVEquivOfSub₂ H (rfl : H.subSorts₂.invFun s₂ = some s₂)).symm
    params_eq := by
      intro (σ₂ : sig₂.Symb)
      have hp := combine_params_of_sub₂ H (rfl : H.subSymb₂.invFun σ₂ = some σ₂)
      change ((combine H).params σ₂).map id = sig₂.params σ₂
      rw [List.map_id, hp]
      exact List.map_id (sig₂.params σ₂)
    ret_eq := by
      intro (σ₂ : sig₂.Symb)
      exact combine_ret_of_sub₂ H (rfl : H.subSymb₂.invFun σ₂ = some σ₂)
  }⟩

@[simp] theorem SigLe.ofEmbedding_sortPartial (sortP : PartialIso sig₁.Sorts sig₂.Sorts)
    (symbP : PartialIso sig₁.Symb sig₂.Symb)
    (evE : ∀ s₁ : sig₁.Sorts, sig₁.EV s₁ ≃ sig₂.EV (sortP.toFun s₁))
    (svE : ∀ s₁ : sig₁.Sorts, sig₁.SV s₁ ≃ sig₂.SV (sortP.toFun s₁))
    (hParams : ∀ σ₁ : sig₁.Symb, (sig₁.params σ₁).map sortP.toFun = sig₂.params (symbP.toFun σ₁))
    (hRet : ∀ σ₁ : sig₁.Symb, sortP.toFun (sig₁.ret σ₁) = sig₂.ret (symbP.toFun σ₁)) :
    (SigLe.ofEmbedding sortP symbP evE svE hParams hRet).sortPartial = sortP := by
  cases sortP; cases symbP; ext <;> rfl

@[simp] theorem SigLe.ofEmbedding_symbPartial (sortP : PartialIso sig₁.Sorts sig₂.Sorts)
    (symbP : PartialIso sig₁.Symb sig₂.Symb)
    (evE : ∀ s₁ : sig₁.Sorts, sig₁.EV s₁ ≃ sig₂.EV (sortP.toFun s₁))
    (svE : ∀ s₁ : sig₁.Sorts, sig₁.SV s₁ ≃ sig₂.SV (sortP.toFun s₁))
    (hParams : ∀ σ₁ : sig₁.Symb, (sig₁.params σ₁).map sortP.toFun = sig₂.params (symbP.toFun σ₁))
    (hRet : ∀ σ₁ : sig₁.Symb, sortP.toFun (sig₁.ret σ₁) = sig₂.ret (symbP.toFun σ₁)) :
    (SigLe.ofEmbedding sortP symbP evE svE hParams hRet).symbPartial = symbP := by
  cases sortP; cases symbP; ext <;> rfl

@[simp] theorem SigLe.ofEmbedding_evEquiv (sortP : PartialIso sig₁.Sorts sig₂.Sorts)
    (symbP : PartialIso sig₁.Symb sig₂.Symb)
    (evE : ∀ s₁ : sig₁.Sorts, sig₁.EV s₁ ≃ sig₂.EV (sortP.toFun s₁))
    (svE : ∀ s₁ : sig₁.Sorts, sig₁.SV s₁ ≃ sig₂.SV (sortP.toFun s₁))
    (hParams : ∀ σ₁ : sig₁.Symb, (sig₁.params σ₁).map sortP.toFun = sig₂.params (symbP.toFun σ₁))
    (hRet : ∀ σ₁ : sig₁.Symb, sortP.toFun (sig₁.ret σ₁) = sig₂.ret (symbP.toFun σ₁))
    (s₁ : sig₁.Sorts) :
    (SigLe.ofEmbedding sortP symbP evE svE hParams hRet).evEquiv s₁ = evE s₁ := by
  ext x
  dsimp [SigLe.evEquiv, SigLe.ofEmbedding, combineEVEquivToFun₁, combineEVEquivOfSub₂,
    combineEVEquivOfSub₁]
  split
  · rename_i s₁' h₁'
    have hs : s₁' = s₁ := by
      have h := sortP.left_inv s₁
      rw [h] at h₁'
      exact (Option.some.inj h₁').symm
    subst hs
    exact congrArg (evE s₁') (by change cast _ (cast _ x) = x; simp)
  · rename_i h₁'
    rw [sortP.left_inv s₁] at h₁'
    cases h₁'

@[simp] theorem SigLe.ofEmbedding_svEquiv (sortP : PartialIso sig₁.Sorts sig₂.Sorts)
    (symbP : PartialIso sig₁.Symb sig₂.Symb)
    (evE : ∀ s₁ : sig₁.Sorts, sig₁.EV s₁ ≃ sig₂.EV (sortP.toFun s₁))
    (svE : ∀ s₁ : sig₁.Sorts, sig₁.SV s₁ ≃ sig₂.SV (sortP.toFun s₁))
    (hParams : ∀ σ₁ : sig₁.Symb, (sig₁.params σ₁).map sortP.toFun = sig₂.params (symbP.toFun σ₁))
    (hRet : ∀ σ₁ : sig₁.Symb, sortP.toFun (sig₁.ret σ₁) = sig₂.ret (symbP.toFun σ₁))
    (s₁ : sig₁.Sorts) :
    (SigLe.ofEmbedding sortP symbP evE svE hParams hRet).svEquiv s₁ = svE s₁ := by
  ext X
  dsimp [SigLe.svEquiv, SigLe.ofEmbedding, combineSVEquivToFun₁, combineSVEquivOfSub₂,
    combineSVEquivOfSub₁]
  split
  · rename_i s₁' h₁'
    have hs : s₁' = s₁ := by
      have h := sortP.left_inv s₁
      rw [h] at h₁'
      exact (Option.some.inj h₁').symm
    subst hs
    exact congrArg (svE s₁') (by change cast _ (cast _ X) = X; simp)
  · rename_i h₁'
    rw [sortP.left_inv s₁] at h₁'
    cases h₁'

/-- Reflexivity of the signature order `SigLe`. -/
@[expose] def SigLe.refl (sig : Signature.{u}) : SigLe sig sig :=
  combineIdem sig

@[simp] theorem SigLe.refl_sortPartial (sig : Signature.{u}) :
    (SigLe.refl sig).sortPartial = PartialIso.refl sig.Sorts := by
  cases sig; ext <;> rfl

@[simp] theorem SigLe.refl_symbPartial (sig : Signature.{u}) :
    (SigLe.refl sig).symbPartial = PartialIso.refl sig.Symb := by
  cases sig; ext <;> rfl

/-- Transitivity of the signature order `SigLe`. -/
@[expose] def SigLe.trans (H₁₂ : SigLe sig₁ sig₂) (H₂₃ : SigLe sig₂ sig₃) : SigLe sig₁ sig₃ :=
  SigLe.ofEmbedding
    (H₁₂.sortPartial.trans H₂₃.sortPartial)
    (H₁₂.symbPartial.trans H₂₃.symbPartial)
    (fun s₁ ↦ (H₁₂.evEquiv s₁).trans (H₂₃.evEquiv (H₁₂.sortPartial.toFun s₁)))
    (fun s₁ ↦ (H₁₂.svEquiv s₁).trans (H₂₃.svEquiv (H₁₂.sortPartial.toFun s₁)))
    (by
      intro σ₁
      change (sig₁.params σ₁).map (H₂₃.sortPartial.toFun ∘ H₁₂.sortPartial.toFun) =
        sig₃.params (H₂₃.symbPartial.toFun (H₁₂.symbPartial.toFun σ₁))
      rw [← List.map_map, H₁₂.params_eq, H₂₃.params_eq])
    (by
      intro σ₁
      change H₂₃.sortPartial.toFun (H₁₂.sortPartial.toFun (sig₁.ret σ₁)) =
        sig₃.ret (H₂₃.symbPartial.toFun (H₁₂.symbPartial.toFun σ₁))
      rw [H₁₂.ret_eq, H₂₃.ret_eq])

@[simp] theorem SigLe.trans_sortPartial (H₁₂ : SigLe sig₁ sig₂) (H₂₃ : SigLe sig₂ sig₃) :
    (H₁₂.trans H₂₃).sortPartial = H₁₂.sortPartial.trans H₂₃.sortPartial :=
  SigLe.ofEmbedding_sortPartial _ _ _ _ _ _

@[simp] theorem SigLe.trans_symbPartial (H₁₂ : SigLe sig₁ sig₂) (H₂₃ : SigLe sig₂ sig₃) :
    (H₁₂.trans H₂₃).symbPartial = H₁₂.symbPartial.trans H₂₃.symbPartial :=
  SigLe.ofEmbedding_symbPartial _ _ _ _ _ _

/-- Canonical partial isomorphism from `PEmpty` into any type `A`. -/
@[expose] def emptyPartialIso (A : Type u) : PartialIso PEmpty.{v + 1} A where
  toFun := PEmpty.elim
  invFun _ := none
  left_inv := by intro x; exact x.elim
  right_inv := by intro _ y _; exact y.elim

/-- The empty signature `emptySignature` is below every signature `sig` in `SigLe`, serving as the
bottom element of the signature semilattice. -/
def emptySignatureSigLe (sig : Signature.{u}) : SigLe emptySignature sig :=
  SigLe.ofEmbedding
    (emptyPartialIso sig.Sorts)
    (emptyPartialIso sig.Symb)
    (fun s ↦ s.elim)
    (fun s ↦ s.elim)
    (by intro σ; exact σ.elim)
    (by intro σ; exact σ.elim)

/-- Left constituent upper-bound witness `SigLe sig₁ (combine G)`, constructed so that
`(sigLeLeft G).sortPartial.toFun = G.subSorts₁.toFun` and
`(sigLeLeft G).symbPartial.toFun = G.subSymb₁.toFun` hold definitionally (`rfl`). -/
@[expose] def sigLeLeft (G : Combinable sig₁ sig₂) : SigLe sig₁ (combine G) :=
  SigLe.ofEmbedding
    G.subSorts₁
    G.subSymb₁
    (combineEVEquivToFun₁ G)
    (combineSVEquivToFun₁ G)
    (fun σ₁ ↦ (combine_params_toFun₁ G σ₁).symm)
    (fun σ₁ ↦ (combine_ret_toFun₁ G σ₁).symm)

@[simp] theorem sigLeLeft_sortPartial (G : Combinable sig₁ sig₂) :
    (sigLeLeft G).sortPartial = G.subSorts₁ := by
  cases G; ext <;> rfl

@[simp] theorem sigLeLeft_symbPartial (G : Combinable sig₁ sig₂) :
    (sigLeLeft G).symbPartial = G.subSymb₁ := by
  cases G; ext <;> rfl

@[simp] theorem sigLeLeft_evEquiv (G : Combinable sig₁ sig₂) (s₁ : sig₁.Sorts) :
    (sigLeLeft G).evEquiv s₁ = combineEVEquivToFun₁ G s₁ :=
  SigLe.ofEmbedding_evEquiv (sig₂ := combine G) G.subSorts₁ G.subSymb₁
    (combineEVEquivToFun₁ G) (combineSVEquivToFun₁ G) _ _ s₁

@[simp] theorem sigLeLeft_svEquiv (G : Combinable sig₁ sig₂) (s₁ : sig₁.Sorts) :
    (sigLeLeft G).svEquiv s₁ = combineSVEquivToFun₁ G s₁ :=
  SigLe.ofEmbedding_svEquiv (sig₂ := combine G) G.subSorts₁ G.subSymb₁
    (combineEVEquivToFun₁ G) (combineSVEquivToFun₁ G) _ _ s₁

/-- Right constituent upper-bound witness `SigLe sig₂ (combine G)`, constructed so that
`(sigLeRight G).sortPartial.toFun = G.subSorts₂.toFun` and
`(sigLeRight G).symbPartial.toFun = G.subSymb₂.toFun` hold definitionally (`rfl`). -/
@[expose] def sigLeRight (G : Combinable sig₁ sig₂) : SigLe sig₂ (combine G) :=
  SigLe.ofEmbedding
    G.subSorts₂
    G.subSymb₂
    (combineEVEquivToFun₂ G)
    (combineSVEquivToFun₂ G)
    (fun σ₂ ↦ (combine_params_toFun₂ G σ₂).symm)
    (fun σ₂ ↦ (combine_ret_toFun₂ G σ₂).symm)

@[simp] theorem sigLeRight_sortPartial (G : Combinable sig₁ sig₂) :
    (sigLeRight G).sortPartial = G.subSorts₂ := by
  cases G; ext <;> rfl

@[simp] theorem sigLeRight_symbPartial (G : Combinable sig₁ sig₂) :
    (sigLeRight G).symbPartial = G.subSymb₂ := by
  cases G; ext <;> rfl

@[simp] theorem sigLeRight_evEquiv (G : Combinable sig₁ sig₂) (s₂ : sig₂.Sorts) :
    (sigLeRight G).evEquiv s₂ = combineEVEquivToFun₂ G s₂ :=
  SigLe.ofEmbedding_evEquiv (sig₂ := combine G) G.subSorts₂ G.subSymb₂
    (combineEVEquivToFun₂ G) (combineSVEquivToFun₂ G) _ _ s₂

@[simp] theorem sigLeRight_svEquiv (G : Combinable sig₁ sig₂) (s₂ : sig₂.Sorts) :
    (sigLeRight G).svEquiv s₂ = combineSVEquivToFun₂ G s₂ :=
  SigLe.ofEmbedding_svEquiv (sig₂ := combine G) G.subSorts₂ G.subSymb₂
    (combineEVEquivToFun₂ G) (combineSVEquivToFun₂ G) _ _ s₂

/-- Pair of signature-order witnesses showing `sig₁ ≼ combine G` and `sig₂ ≼ combine G`. -/
def combineGreaterPair (G : Combinable sig₁ sig₂) :
    SigLe sig₁ (combine G) × SigLe sig₂ (combine G) :=
  (sigLeLeft G, sigLeRight G)

/-- Every combined signature `combine G` is greater than or equal to both constituent signatures
in the induced signature order `SigLe`. -/
theorem combine_greater (G : Combinable sig₁ sig₂) :
    Nonempty (SigLe sig₁ (combine G)) ∧ Nonempty (SigLe sig₂ (combine G)) :=
  ⟨⟨sigLeLeft G⟩, ⟨sigLeRight G⟩⟩

end SigLeAPI

end Papers.arxiv_2609_34892
