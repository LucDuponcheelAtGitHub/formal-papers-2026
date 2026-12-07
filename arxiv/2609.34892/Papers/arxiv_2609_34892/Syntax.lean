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

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Card

/-!
# Dependently Typed Matching Logic Syntax

This module formalizes the dependently typed, intrinsically sorted, locally nameless syntax of
matching $\mu$-logic together with its capture-avoiding substitutions, free-variable sets, fresh
variable selection, and auxiliary indexed data types (`In` and `HList`).

## Main declarations

* `Papers.arxiv_2609_34892.In`, `inMap`, `inMapR`, `inMapR_inMap`, `inMap_inMapR`: type-valued
  list membership serving as well-scoped, well-sorted de Bruijn indices, together with functorial
  pushforward and injective pullback.
* `Papers.arxiv_2609_34892.HList`, `HList.map`, `HList.equivMap`, `HList.mapMoveEquiv`,
  `HList.castIdx`: heterogeneous lists indexed by a list of sort indices, functorial mapping,
  pointwise equivalence lifting, index-map transport, and equality-cast equivalences.
* `Papers.arxiv_2609_34892.Signature`, `emptySignature`: many-sorted matching logic signatures
  and the initial empty signature with no sorts or symbols.
* `Papers.arxiv_2609_34892.Pattern`, `PatternList`, `PatternList.equivHList`, `Pattern.mkApp`,
  `Pattern.or`, `Pattern.imp`, `Pattern.size`: intrinsically sorted and scoped matching $\mu$-logic
  patterns and polyadic argument lists in locally nameless representation.
* `Papers.arxiv_2609_34892.Pattern.fvEV`, `Pattern.fvSV`, `Pattern.finite_fvEV`,
  `Pattern.finite_fvSV`, `Pattern.freshEV`, `Pattern.freshSV`: sort-indexed free element and set
  variable sets (defined without decidable sort equality), unconditional finiteness proofs, and
  fresh variable selection on infinite variable supplies.
* `Papers.arxiv_2609_34892.Pattern.renameBound`, `Pattern.weakenBEVar`, `Pattern.weakenBSVar`,
  `Pattern.substFEVar`, `Pattern.substFSVar`, `Pattern.substBEVarAt`, `Pattern.substBEVar0`,
  `Pattern.openBEVar`, `Pattern.substBSVarAt`, `Pattern.substBSVar0`, `Pattern.openBSVar`:
  bound-index renaming, context weakening, and capture-avoiding substitutions for all four variable
  classes, together with locally nameless binder opening.
* `Papers.arxiv_2609_34892.substBEVar0_exists_bevar0_and_bevar1`, `lnSumZeroSubpattern`,
  `lnSumZeroPattern`: benchmark substitution calculation and concrete locally nameless pattern
  formalizing $\exists_{\mathrm{nat}}.\, \mathrm{isZero}(\exists_{\mathrm{nat}}.\,
  \mathrm{plus}(\mathrm{bevar}\, 0, \mathrm{bevar}\, 1))$.

## Source correspondence

* Appendix A (`main.tex:330–648`) — Dependent-type preliminaries (`In` and `HList` inductive
  families).
* Definition 1 (`main.tex:442–452`) — Matching logic signatures (`Signature` and `emptySignature`).
* Lemma 1 (`main.tex:577–580`) — List-membership mapping (`inMap`).
* Lemma 2 (`main.tex:582–585`) — Injective list-membership pullback (`inMapR`, `inMapR_inMap`,
  `inMap_inMapR`).
* Eq. (`\dict{hlistmapmove}`, `main.tex:945`) — Index-map equivalence on heterogeneous lists
  (`HList.mapMoveEquiv`).
* Definition 2 (`main.tex:456–472`) — Intrinsically sorted locally nameless patterns (`Pattern`,
  `PatternList`, `PatternList.equivHList`, `Pattern.mkApp`, `Pattern.or`, `Pattern.imp`,
  `Pattern.fvEV`, `Pattern.fvSV`, `Pattern.freshEV`, `Pattern.freshSV`).
* Definition 3 (`main.tex:484–486`) — Capture-avoiding substitutions (`Pattern.substFEVar`,
  `Pattern.substFSVar`, `Pattern.substBEVarAt`, `Pattern.substBEVar0`, `Pattern.openBEVar`,
  `Pattern.substBSVarAt`, `Pattern.substBSVar0`, `Pattern.openBSVar`,
  `substBEVar0_exists_bevar0_and_bevar1`).
* Eq. (1) (`main.tex:476`) — Concrete locally nameless arithmetic pattern (`lnSumZeroSubpattern`,
  `lnSumZeroPattern`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_34892

universe u v w

/-! ### Type-valued list membership (de Bruijn indices) -/

/-- Type-valued membership witness of an element in a list, used as a well-scoped, well-sorted
de Bruijn index whose constructor nesting depth records the exact lookup position. -/
inductive In {A : Type u} : A → List A → Type u where
  /-- Witness that `x` occurs at head position `0` of `x :: xs`. -/
  | inEq {x : A} {xs : List A} : In x (x :: xs)
  /-- Witness shifting an occurrence of `y` in `xs` into the tail of `x :: xs`. -/
  | inCons {x y : A} {xs : List A} : In y xs → In y (x :: xs)

section InAPI
variable {A : Type u} {B : Type v} {C : Type w}

/-- Underlying natural-number de Bruijn index of a type-valued list membership witness, counting
the number of nested `In.inCons` constructors. -/
def In.toNat {x : A} {xs : List A} : In x xs → ℕ
  | .inEq => 0
  | .inCons i => i.toNat + 1

@[simp] theorem In.toNat_inEq {x : A} {xs : List A} : (In.inEq (x := x) (xs := xs)).toNat = 0 := by
  rfl
@[simp] theorem In.toNat_inCons {x y : A} {xs : List A} (i : In y xs) :
    (In.inCons (x := x) i).toNat = i.toNat + 1 := by rfl

/-- Every type-valued list membership witness has numerical index strictly bounded by the length
of its ambient list. -/
theorem In.toNat_lt_length {x : A} {xs : List A} : (i : In x xs) → i.toNat < xs.length
  | .inEq => Nat.zero_lt_succ _
  | .inCons i => Nat.succ_lt_succ i.toNat_lt_length

/-- Propositional list membership forgotten from a type-valued membership index. -/
theorem In.toMem {x : A} {xs : List A} : In x xs → x ∈ xs
  | .inEq => List.mem_cons_self
  | .inCons i => List.mem_cons_of_mem _ i.toMem

/-- Functorial pushforward of a type-valued list membership index along an arbitrary map `f`. -/
@[expose] def inMap (f : A → B) {x : A} {xs : List A} : In x xs → In (f x) (xs.map f)
  | .inEq => .inEq
  | .inCons i => .inCons (inMap f i)

@[simp] theorem inMap_inEq (f : A → B) {x : A} {xs : List A} :
    inMap f (In.inEq (x := x) (xs := xs)) = In.inEq := by rfl
@[simp] theorem inMap_inCons (f : A → B) {x y : A} {xs : List A} (i : In y xs) :
    inMap f (In.inCons (x := x) i) = In.inCons (inMap f i) := by rfl

private theorem eqRec_inEq_cons (y : A) {l₁ l₂ : List A} (h : l₁ = l₂) (hc : y :: l₁ = y :: l₂) :
    hc.symm ▸ (In.inEq : In y (y :: l₂)) = (In.inEq : In y (y :: l₁)) := by
  have heq : hc = congrArg (y :: ·) h := Subsingleton.elim _ _; subst heq; cases h; rfl

private theorem eqRec_inCons_cons (z y : A) {l₁ l₂ : List A} (h : l₁ = l₂)
    (hc : z :: l₁ = z :: l₂) (i : In y l₂) :
    hc.symm ▸ (In.inCons i : In y (z :: l₂)) = In.inCons (h.symm ▸ i) := by
  have heq : hc = congrArg (z :: ·) h := Subsingleton.elim _ _; subst heq; cases h; rfl

@[simp] theorem inMap_id {x : A} {xs : List A} (i : In x xs) :
    inMap id i = (List.map_id xs).symm ▸ i := by
  induction i with
  | @inEq y ys => exact (eqRec_inEq_cons y (List.map_id ys) (List.map_id (y :: ys))).symm
  | @inCons z y ys i ih =>
    simp only [inMap_inCons, ih]
    exact (eqRec_inCons_cons z y (List.map_id ys) (List.map_id (z :: ys)) i).symm

/-- Composing two `inMap` pushforwards agrees with `inMap` along the composed function up to
`List.map_map`. -/
@[simp] theorem inMap_comp (g : B → C) (f : A → B) {x : A} {xs : List A} (i : In x xs) :
    inMap g (inMap f i) =
      (List.map_map (g := g) (f := f) (l := xs)).symm ▸ inMap (g ∘ f) i := by
  induction i with
  | @inEq y ys => exact (eqRec_inEq_cons (g (f y)) (List.map_map (g := g) (f := f) (l := ys))
      (List.map_map (g := g) (f := f) (l := y :: ys))).symm
  | @inCons z y ys i ih =>
    simp only [inMap_inCons, ih]
    exact (eqRec_inCons_cons (g (f z)) (g (f y)) (List.map_map (g := g) (f := f) (l := ys))
      (List.map_map (g := g) (f := f) (l := z :: ys)) (inMap (g ∘ f) i)).symm

@[simp] theorem toNat_inMap (f : A → B) {x : A} {xs : List A} (i : In x xs) :
    (inMap f i).toNat = i.toNat := by
  induction i with | inEq => rfl | inCons _ ih => simp [ih]

/-- Case-split helper decomposing a membership witness in `c :: bs` into either `b = c` or a tail
witness `In b bs`. -/
@[expose] def inConsSplit {b c : B} {bs : List B} : In b (c :: bs) → PSum (b = c) (In b bs)
  | .inEq => .inl rfl
  | .inCons j => .inr j

/-- Pullback of a type-valued list membership index along an injective function `f`. -/
@[expose] def inMapR (f : A → B) (x : A) :
    (xs : List A) → (∀ a b, f a = f b → a = b) → In (f x) (xs.map f) → In x xs
  | [], _, j => nomatch j
  | y :: ys, hf, j => match inConsSplit j with
    | .inl h => hf x y h ▸ .inEq
    | .inr j' => .inCons (inMapR f x ys hf j')

/-- Pulling back a pushed-forward membership index along an injective map recovers the original
index. -/
@[simp] theorem inMapR_inMap (f : A → B) (x : A) (xs : List A)
    (hf : ∀ a b, f a = f b → a = b) (i : In x xs) : inMapR f x xs hf (inMap f i) = i := by
  induction i with
  | @inEq y ys => simp [inMapR, inConsSplit]
  | @inCons z y ys i ih => simp [inMapR, inConsSplit, ih]

private theorem inConsSplit_spec :
    ∀ {b : B} {l : List B} (j : In b l) {c : B} {bs : List B} (hl : l = c :: bs),
      (∃ h : b = c, inConsSplit (hl ▸ j) = .inl h ∧ (hl ▸ j : In b (c :: bs)) = h ▸ In.inEq) ∨
        (∃ j' : In b bs, inConsSplit (hl ▸ j) = .inr j' ∧
          (hl ▸ j : In b (c :: bs)) = In.inCons j')
  | _, _, .inEq, _, _, rfl => Or.inl ⟨rfl, rfl, rfl⟩
  | _, _, .inCons j', _, _, rfl => Or.inr ⟨j', rfl, rfl⟩

/-- Pushing forward a pulled-back membership index along an injective map recovers the original
mapped index. -/
@[simp] theorem inMap_inMapR (f : A → B) (x : A) :
    (xs : List A) → (hf : ∀ a b, f a = f b → a = b) → (j : In (f x) (xs.map f)) →
      inMap f (inMapR f x xs hf j) = j
  | [], _, j => nomatch j
  | y :: ys, hf, j => by
    rcases inConsSplit_spec j rfl with ⟨h, hsplit, hj⟩ | ⟨j', hsplit, hj⟩
    · have hxy : x = y := hf x y h; subst hxy
      have hrfl : h = rfl := Subsingleton.elim _ _; subst hrfl; subst hj; simp [inMapR, hsplit]
    · subst hj; simp [inMapR, hsplit, inMap_inMapR f x ys hf j']

end InAPI

/-! ### Heterogeneous lists -/

/-- Heterogeneous list indexed by a list of keys in `A`, where an entry corresponding to key `x`
has type `F x`. -/
inductive HList {A : Type u} (F : A → Type v) : List A → Type (max u v) where
  /-- Empty heterogeneous list over the empty index list. -/
  | hnil : HList F []
  /-- Prepend a head element of type `F x` to a heterogeneous tail over `xs`. -/
  | hcons {x : A} {xs : List A} : F x → HList F xs → HList F (x :: xs)

/-- Fiberwise map across a heterogeneous list, preserving the underlying index list. -/
@[expose] def HList.map {A : Type u} {F : A → Type v} {G : A → Type w} (f : ∀ a, F a → G a)
    {xs : List A} : HList F xs → HList G xs
  | .hnil => .hnil
  | .hcons v vs => .hcons (f _ v) (vs.map f)

section HListAPI
variable {A : Type u} {B : Type v} {F : A → Type v} {G : A → Type w}

@[simp] theorem HList.map_hnil (f : ∀ a, F a → G a) : (HList.hnil : HList F []).map f = .hnil := rfl
@[simp] theorem HList.map_hcons (f : ∀ a, F a → G a) {x : A} {xs : List A} (v : F x)
    (vs : HList F xs) : (HList.hcons v vs).map f = .hcons (f x v) (vs.map f) := by rfl

@[simp] theorem HList.map_id {xs : List A} (vs : HList F xs) : vs.map (fun _ x ↦ x) = vs := by
  induction vs with | hnil => rfl | hcons _ _ ih => simp [ih]

@[simp] theorem HList.map_comp {H : A → Type*} (g : ∀ a, G a → H a) (f : ∀ a, F a → G a)
    {xs : List A} (vs : HList F xs) : (vs.map f).map g = vs.map (fun a x ↦ g a (f a x)) := by
  induction vs with | hnil => rfl | hcons _ _ ih => simp [ih]

/-- Congruence for `HList.map` under pointwise equality of fiberwise functions. -/
theorem HList.map_congr {f g : ∀ a, F a → G a} {xs : List A} (vs : HList F xs)
    (h : ∀ a (x : F a), f a x = g a x) : vs.map f = vs.map g := by
  induction vs with | hnil => rfl | hcons _ _ ih => simp [h, ih]

/-- Lift a family of fiberwise equivalences `(∀ a, F a ≃ G a)` to an equivalence of heterogeneous
lists `HList F xs ≃ HList G xs`. -/
@[expose] def HList.equivMap (e : ∀ a, F a ≃ G a) (xs : List A) : HList F xs ≃ HList G xs where
  toFun := HList.map (fun a ↦ e a)
  invFun := HList.map (fun a ↦ (e a).symm)
  left_inv := by
    intro vs; rw [HList.map_comp]
    exact (HList.map_congr vs (fun a x ↦ (e a).symm_apply_apply x)).trans (HList.map_id vs)
  right_inv := by
    intro vs; rw [HList.map_comp]
    exact (HList.map_congr vs (fun a x ↦ (e a).apply_symm_apply x)).trans (HList.map_id vs)

@[simp] theorem HList.equivMap_apply_hnil (e : ∀ a, F a ≃ G a) :
    HList.equivMap e [] .hnil = .hnil := by rfl
@[simp] theorem HList.equivMap_apply_hcons (e : ∀ a, F a ≃ G a) {x : A} {xs : List A}
    (v : F x) (vs : HList F xs) :
    HList.equivMap e (x :: xs) (.hcons v vs) = .hcons (e x v) (HList.equivMap e xs vs) := by rfl
@[simp] theorem HList.equivMap_symm_apply_hnil (e : ∀ a, F a ≃ G a) :
    (HList.equivMap e []).symm .hnil = .hnil := by rfl
@[simp] theorem HList.equivMap_symm_apply_hcons (e : ∀ a, F a ≃ G a) {x : A} {xs : List A}
    (v : G x) (vs : HList G xs) :
    (HList.equivMap e (x :: xs)).symm (.hcons v vs) =
      .hcons ((e x).symm v) ((HList.equivMap e xs).symm vs) := by rfl

/-- Applying `HList.equivMap e xs` agrees definitionally with `HList.map (fun a ↦ e a)`. -/
theorem HList.equivMap_eq_map (e : ∀ a, F a ≃ G a) {xs : List A} (vs : HList F xs) :
    HList.equivMap e xs vs = vs.map (fun a ↦ e a) := by rfl

/-- Applying `(HList.equivMap e xs).symm` agrees definitionally with
`HList.map (fun a ↦ (e a).symm)`. -/
theorem HList.equivMap_symm_eq_map (e : ∀ a, F a ≃ G a) {xs : List A} (vs : HList G xs) :
    (HList.equivMap e xs).symm vs = vs.map (fun a ↦ (e a).symm) := by rfl

/-- Forward transport of a heterogeneous list over `l.map f` to one over `l` with fiber `F ∘ f`. -/
@[expose] def HList.mapMoveTo (F : B → Type w) (f : A → B) :
    (l : List A) → HList F (l.map f) → HList (F ∘ f) l
  | [], .hnil => .hnil
  | _ :: xs, .hcons v vs => .hcons v (HList.mapMoveTo F f xs vs)

/-- Inverse transport of a heterogeneous list with fiber `F ∘ f` over `l` to one over `l.map f`. -/
@[expose] def HList.mapMoveFrom (F : B → Type w) (f : A → B) :
    (l : List A) → HList (F ∘ f) l → HList F (l.map f)
  | [], .hnil => .hnil
  | _ :: xs, .hcons v vs => .hcons v (HList.mapMoveFrom F f xs vs)

private theorem hlistMapMove_left_inv (F : B → Type w) (f : A → B) :
    (l : List A) → (vs : HList F (l.map f)) →
      HList.mapMoveFrom F f l (HList.mapMoveTo F f l vs) = vs
  | [], .hnil => by rfl
  | _ :: xs, .hcons v vs => congrArg (HList.hcons v) (hlistMapMove_left_inv F f xs vs)

private theorem hlistMapMove_right_inv (F : B → Type w) (f : A → B) :
    (l : List A) → (vs : HList (F ∘ f) l) →
      HList.mapMoveTo F f l (HList.mapMoveFrom F f l vs) = vs
  | [], .hnil => by rfl
  | _ :: xs, .hcons v vs => congrArg (HList.hcons v) (hlistMapMove_right_inv F f xs vs)

/-- Canonical equivalence between heterogeneous lists over a mapped index list `l.map f` and
heterogeneous lists over `l` with composed fiber family `F ∘ f`. -/
@[expose] def HList.mapMoveEquiv (F : B → Type w) (f : A → B) (l : List A) :
    HList F (l.map f) ≃ HList (F ∘ f) l where
  toFun := HList.mapMoveTo F f l
  invFun := HList.mapMoveFrom F f l
  left_inv := by exact hlistMapMove_left_inv F f l
  right_inv := by exact hlistMapMove_right_inv F f l

@[simp] theorem HList.mapMoveEquiv_apply_hnil (F : B → Type w) (f : A → B) :
    HList.mapMoveEquiv F f [] .hnil = .hnil := by rfl
@[simp] theorem HList.mapMoveEquiv_apply_hcons (F : B → Type w) (f : A → B) (x : A) (xs : List A)
    (v : F (f x)) (vs : HList F (xs.map f)) :
    HList.mapMoveEquiv F f (x :: xs) (.hcons v vs) =
      .hcons v (HList.mapMoveEquiv F f xs vs) := by rfl
@[simp] theorem HList.mapMoveEquiv_symm_apply_hnil (F : B → Type w) (f : A → B) :
    (HList.mapMoveEquiv F f []).symm .hnil = .hnil := by rfl
@[simp] theorem HList.mapMoveEquiv_symm_apply_hcons (F : B → Type w) (f : A → B) (x : A)
    (xs : List A) (v : (F ∘ f) x) (vs : HList (F ∘ f) xs) :
    (HList.mapMoveEquiv F f (x :: xs)).symm (.hcons v vs) =
      .hcons v ((HList.mapMoveEquiv F f xs).symm vs) := by rfl

/-- Transport equivalence between heterogeneous lists along an equality of index lists. -/
@[expose] def HList.castIdx {l₁ l₂ : List A} (h : l₁ = l₂) : HList F l₁ ≃ HList F l₂ where
  toFun vs := h ▸ vs
  invFun vs := h.symm ▸ vs
  left_inv := by intro vs; cases h; rfl
  right_inv := by intro vs; cases h; rfl

@[simp] theorem HList.castIdx_rfl {l : List A} (vs : HList F l) : HList.castIdx rfl vs = vs := rfl
@[simp] theorem HList.castIdx_symm {l₁ l₂ : List A} (h : l₁ = l₂) :
    (HList.castIdx (F := F) h).symm = HList.castIdx h.symm := by cases h; rfl
@[simp] theorem HList.castIdx_trans {l₁ l₂ l₃ : List A} (h₁₂ : l₁ = l₂) (h₂₃ : l₂ = l₃)
    (vs : HList F l₁) :
    HList.castIdx h₂₃ (HList.castIdx h₁₂ vs) = HList.castIdx (h₁₂.trans h₂₃) vs := by
  cases h₁₂; cases h₂₃; rfl
@[simp] theorem HList.map_castIdx (f : ∀ a, F a → G a) {l₁ l₂ : List A} (h : l₁ = l₂)
    (vs : HList F l₁) : (HList.castIdx h vs).map f = HList.castIdx h (vs.map f) := by
  cases h; rfl

end HListAPI

/-! ### Matching logic signatures and locally nameless patterns -/

/-- A many-sorted matching logic signature specifying a type of sorts, sort-indexed element and set
variable types, a type of polyadic symbols, and each symbol's parameter sort list and return
sort. -/
structure Signature : Type (u + 1) where
  /-- Type of sorts of the signature. -/
  Sorts : Type u
  /-- Sort-indexed family of element variable names. -/
  EV : Sorts → Type u
  /-- Sort-indexed family of set variable names. -/
  SV : Sorts → Type u
  /-- Type of polyadic function/predicate symbols. -/
  Symb : Type u
  /-- List of argument sorts expected by each symbol. -/
  params : Symb → List Sorts
  /-- Return sort produced by each symbol. -/
  ret : Symb → Sorts

/-- The empty matching logic signature having no sorts, variables, or symbols, serving as the
bottom element of the signature order. -/
@[expose] def emptySignature : Signature.{u} where
  Sorts := PEmpty
  EV := PEmpty.elim
  SV := PEmpty.elim
  Symb := PEmpty
  params := PEmpty.elim
  ret := PEmpty.elim

mutual

/-- Intrinsically sorted and scoped matching $\mu$-logic patterns over signature `sig`.
In `Pattern sig ex mu s`, `ex` is the sorting environment of bound element-variable de Bruijn
indices, `mu` is the sorting environment of bound set-variable de Bruijn indices, and `s` is the
sort of the pattern. -/
inductive Pattern (sig : Signature.{u}) :
    List sig.Sorts → List sig.Sorts → sig.Sorts → Type u where
  /-- Free element variable of sort `s`. -/
  | fevar {s : sig.Sorts} {ex mu : List sig.Sorts} : sig.EV s → Pattern sig ex mu s
  /-- Free set variable of sort `s`. -/
  | fsvar {s : sig.Sorts} {ex mu : List sig.Sorts} : sig.SV s → Pattern sig ex mu s
  /-- Bound element variable referenced by a well-sorted de Bruijn membership index in `ex`. -/
  | bevar {s : sig.Sorts} {ex mu : List sig.Sorts} : In s ex → Pattern sig ex mu s
  /-- Bound set variable referenced by a well-sorted de Bruijn membership index in `mu`. -/
  | bsvar {s : sig.Sorts} {ex mu : List sig.Sorts} : In s mu → Pattern sig ex mu s
  /-- Polyadic application of symbol `σ` to a well-sorted argument pattern list. -/
  | app {ex mu : List sig.Sorts} (σ : sig.Symb) :
      PatternList sig ex mu (sig.params σ) → Pattern sig ex mu (sig.ret σ)
  /-- Negation of a pattern of sort `s`. -/
  | not {s : sig.Sorts} {ex mu : List sig.Sorts} :
      Pattern sig ex mu s → Pattern sig ex mu s
  /-- Conjunction of two patterns of sort `s`. -/
  | and {s : sig.Sorts} {ex mu : List sig.Sorts} :
      Pattern sig ex mu s → Pattern sig ex mu s → Pattern sig ex mu s
  /-- Existential quantification binding a fresh element variable of sort `s'` at index `0`. -/
  | exists_ {s : sig.Sorts} (s' : sig.Sorts) {ex mu : List sig.Sorts} :
      Pattern sig (s' :: ex) mu s → Pattern sig ex mu s
  /-- Least fixpoint binder introducing a bound set variable of sort `s` at index `0`. -/
  | mu {s : sig.Sorts} {ex mu : List sig.Sorts} :
      Pattern sig ex (s :: mu) s → Pattern sig ex mu s

/-- Heterogeneous list of argument patterns over signature `sig` and bound environments `ex`, `mu`,
indexed by the list of expected argument sorts. -/
inductive PatternList (sig : Signature.{u}) :
    List sig.Sorts → List sig.Sorts → List sig.Sorts → Type u where
  /-- Empty argument pattern list. -/
  | nil {ex mu : List sig.Sorts} : PatternList sig ex mu []
  /-- Prepend an argument pattern of sort `s` to a tail over `ss`. -/
  | cons {s : sig.Sorts} {ss ex mu : List sig.Sorts} :
      Pattern sig ex mu s → PatternList sig ex mu ss → PatternList sig ex mu (s :: ss)

end

section PatternListAPI
variable {sig : Signature.{u}} {ex mu ss : List sig.Sorts} {s : sig.Sorts}

/-- Convert a `PatternList` into a heterogeneous list `HList (Pattern sig ex mu) xs`. -/
@[expose] def PatternList.toHList : {xs : List sig.Sorts} → PatternList sig ex mu xs →
    HList (Pattern sig ex mu) xs
  | _, .nil => .hnil
  | _, .cons φ φs => .hcons φ φs.toHList

/-- Convert a heterogeneous list `HList (Pattern sig ex mu) xs` into a `PatternList`. -/
@[expose] def PatternList.ofHList : {xs : List sig.Sorts} → HList (Pattern sig ex mu) xs →
    PatternList sig ex mu xs
  | [], .hnil => .nil
  | _ :: _, .hcons φ φs => .cons φ (PatternList.ofHList φs)

@[simp] theorem PatternList.toHList_nil :
    (PatternList.nil : PatternList sig ex mu []).toHList = .hnil := by rfl
@[simp] theorem PatternList.toHList_cons (φ : Pattern sig ex mu s)
    (φs : PatternList sig ex mu ss) : (PatternList.cons φ φs).toHList = .hcons φ φs.toHList := rfl
@[simp] theorem PatternList.ofHList_hnil :
    PatternList.ofHList (.hnil : HList (Pattern sig ex mu) []) = .nil := by rfl
@[simp] theorem PatternList.ofHList_hcons (φ : Pattern sig ex mu s)
    (φs : HList (Pattern sig ex mu) ss) :
    PatternList.ofHList (.hcons φ φs) = .cons φ (PatternList.ofHList φs) := by rfl

@[simp] theorem PatternList.ofHList_toHList :
    {xs : List sig.Sorts} → (φs : PatternList sig ex mu xs) →
      PatternList.ofHList φs.toHList = φs
  | _, .nil => by rfl
  | _, .cons φ φs => congrArg (PatternList.cons φ) (PatternList.ofHList_toHList φs)

@[simp] theorem PatternList.toHList_ofHList {xs : List sig.Sorts}
    (φs : HList (Pattern sig ex mu) xs) : (PatternList.ofHList φs).toHList = φs := by
  induction φs with | hnil => rfl | hcons _ _ ih => simp [ih]

/-- Canonical equivalence between `PatternList sig ex mu xs` and `HList (Pattern sig ex mu) xs`. -/
@[expose] def PatternList.equivHList (ex mu xs : List sig.Sorts) :
    PatternList sig ex mu xs ≃ HList (Pattern sig ex mu) xs where
  toFun := PatternList.toHList
  invFun := PatternList.ofHList
  left_inv := by exact PatternList.ofHList_toHList
  right_inv := by exact PatternList.toHList_ofHList

@[simp] theorem PatternList.equivHList_apply {xs : List sig.Sorts}
    (φs : PatternList sig ex mu xs) : PatternList.equivHList ex mu xs φs = φs.toHList := by rfl
@[simp] theorem PatternList.equivHList_symm_apply {xs : List sig.Sorts}
    (φs : HList (Pattern sig ex mu) xs) :
    (PatternList.equivHList ex mu xs).symm φs = PatternList.ofHList φs := by rfl

/-- Transport equivalence for `PatternList` along an equality of sort-index lists. -/
@[expose] def PatternList.castIdx {l₁ l₂ : List sig.Sorts} (h : l₁ = l₂) :
    PatternList sig ex mu l₁ ≃ PatternList sig ex mu l₂ where
  toFun φs := h ▸ φs
  invFun φs := h.symm ▸ φs
  left_inv := by intro φs; cases h; rfl
  right_inv := by intro φs; cases h; rfl

@[simp] theorem PatternList.castIdx_rfl {l : List sig.Sorts} (φs : PatternList sig ex mu l) :
    PatternList.castIdx rfl φs = φs := by rfl
@[simp] theorem PatternList.castIdx_symm {l₁ l₂ : List sig.Sorts} (h : l₁ = l₂) :
    (PatternList.castIdx (sig := sig) (ex := ex) (mu := mu) h).symm =
      PatternList.castIdx h.symm := by cases h; rfl
@[simp] theorem PatternList.castIdx_trans {l₁ l₂ l₃ : List sig.Sorts} (h₁₂ : l₁ = l₂)
    (h₂₃ : l₂ = l₃) (φs : PatternList sig ex mu l₁) :
    PatternList.castIdx h₂₃ (PatternList.castIdx h₁₂ φs) =
      PatternList.castIdx (h₁₂.trans h₂₃) φs := by cases h₁₂; cases h₂₃; rfl

/-- Construct an application pattern directly from a heterogeneous list `HList (Pattern sig ex mu)`
of argument patterns. -/
@[expose] def Pattern.mkApp (σ : sig.Symb) (args : HList (Pattern sig ex mu) (sig.params σ)) :
    Pattern sig ex mu (sig.ret σ) :=
  Pattern.app σ (PatternList.ofHList args)

/-- Unfolding equation for `Pattern.mkApp`. -/
@[simp] theorem Pattern.mkApp_eq_app (σ : sig.Symb)
    (args : HList (Pattern sig ex mu) (sig.params σ)) :
    Pattern.mkApp σ args = Pattern.app σ (PatternList.ofHList args) := by rfl

/-- Applying `Pattern.mkApp` to `args.toHList` recovers `Pattern.app σ args`. -/
theorem Pattern.mkApp_toHList (σ : sig.Symb)
    (args : PatternList sig ex mu (sig.params σ)) :
    Pattern.mkApp σ args.toHList = Pattern.app σ args := by simp

/-- Derived disjunction connective $\varphi_1 \lor \varphi_2 := \lnot (\lnot \varphi_1 \land
\lnot \varphi_2)$ on patterns of the same sort and environments. -/
@[expose] def Pattern.or (φ₁ φ₂ : Pattern sig ex mu s) : Pattern sig ex mu s :=
  .not (.and (.not φ₁) (.not φ₂))

/-- Unfolding equation for `Pattern.or`. -/
theorem Pattern.or_def (φ₁ φ₂ : Pattern sig ex mu s) :
    φ₁.or φ₂ = .not (.and (.not φ₁) (.not φ₂)) := by rfl

/-- Derived implication connective $\varphi_1 \to \varphi_2 := \lnot \varphi_1 \lor \varphi_2$ on
patterns of the same sort and environments. -/
@[expose] def Pattern.imp (φ₁ φ₂ : Pattern sig ex mu s) : Pattern sig ex mu s :=
  (Pattern.not φ₁).or φ₂

/-- Unfolding equation for `Pattern.imp`. -/
theorem Pattern.imp_def (φ₁ φ₂ : Pattern sig ex mu s) : φ₁.imp φ₂ = (Pattern.not φ₁).or φ₂ := by rfl

end PatternListAPI

/-! ### Structural size, free variable sets, and fresh variable selection -/

mutual
/-- Structural node count of a pattern, assigning size `1` to all four variable constructors so
that bound-variable renamings and locally nameless variable openings preserve size. -/
@[expose] def Pattern.size {sig : Signature.{u}} :
    {ex mu : List sig.Sorts} → {s : sig.Sorts} → Pattern sig ex mu s → ℕ
  | _, _, _, .fevar _ => 1 | _, _, _, .fsvar _ => 1
  | _, _, _, .bevar _ => 1 | _, _, _, .bsvar _ => 1
  | _, _, _, .app _ args => args.size + 1
  | _, _, _, .not φ => φ.size + 1
  | _, _, _, .and φ₁ φ₂ => φ₁.size + φ₂.size + 1
  | _, _, _, .exists_ _ φ => φ.size + 1
  | _, _, _, .mu φ => φ.size + 1
/-- Total structural node count summed across an argument pattern list. -/
@[expose] def PatternList.size {sig : Signature.{u}} :
    {ex mu xs : List sig.Sorts} → PatternList sig ex mu xs → ℕ
  | _, _, _, .nil => 0
  | _, _, _, .cons φ φs => φ.size + φs.size
end

section PatternAPI
variable {sig : Signature.{u}} {ex mu ss : List sig.Sorts} {s s' : sig.Sorts}
@[simp] theorem Pattern.size_fevar (x : sig.EV s) :
    (Pattern.fevar (ex := ex) (mu := mu) x).size = 1 := by rfl
@[simp] theorem Pattern.size_fsvar (X : sig.SV s) :
    (Pattern.fsvar (ex := ex) (mu := mu) X).size = 1 := by rfl
@[simp] theorem Pattern.size_bevar (i : In s ex) : (Pattern.bevar (mu := mu) i).size = 1 := by rfl
@[simp] theorem Pattern.size_bsvar (i : In s mu) : (Pattern.bsvar (ex := ex) i).size = 1 := by rfl
@[simp] theorem Pattern.size_app (σ : sig.Symb) (args : PatternList sig ex mu (sig.params σ)) :
    (Pattern.app σ args).size = args.size + 1 := by rfl
@[simp] theorem Pattern.size_not (φ : Pattern sig ex mu s) : φ.not.size = φ.size + 1 := by rfl
@[simp] theorem Pattern.size_and (φ₁ φ₂ : Pattern sig ex mu s) :
    (φ₁.and φ₂).size = φ₁.size + φ₂.size + 1 := by rfl
@[simp] theorem Pattern.size_exists (φ : Pattern sig (s' :: ex) mu s) :
    (Pattern.exists_ s' φ).size = φ.size + 1 := by rfl
@[simp] theorem Pattern.size_mu (φ : Pattern sig ex (s :: mu) s) : φ.mu.size = φ.size + 1 := by rfl
@[simp] theorem PatternList.size_nil :
    (PatternList.nil : PatternList sig ex mu []).size = 0 := by rfl
@[simp] theorem PatternList.size_cons (φ : Pattern sig ex mu s) (φs : PatternList sig ex mu ss) :
    (PatternList.cons φ φs).size = φ.size + φs.size := by rfl
/-- Every pattern has strictly positive structural size. -/
theorem Pattern.size_pos (φ : Pattern sig ex mu s) : 0 < φ.size := by cases φ <;> simp
end PatternAPI

mutual
/-- Set of free element variables of sort `s'` occurring in a pattern, defined via existential sort
equality transport without assuming decidable equality on `sig.Sorts`. -/
@[expose] def Pattern.fvEV {sig : Signature.{u}} (s' : sig.Sorts) :
    {ex mu : List sig.Sorts} → {s : sig.Sorts} → Pattern sig ex mu s → Set (sig.EV s')
  | _, _, s, .fevar x => { y : sig.EV s' | ∃ h : s' = s, h ▸ y = x }
  | _, _, _, .fsvar _ => ∅ | _, _, _, .bevar _ => ∅ | _, _, _, .bsvar _ => ∅
  | _, _, _, .app _ args => args.fvEV s'
  | _, _, _, .not φ => φ.fvEV s'
  | _, _, _, .and φ₁ φ₂ => φ₁.fvEV s' ∪ φ₂.fvEV s'
  | _, _, _, .exists_ _ φ => φ.fvEV s'
  | _, _, _, .mu φ => φ.fvEV s'
/-- Union of free element variables of sort `s'` across an argument pattern list. -/
@[expose] def PatternList.fvEV {sig : Signature.{u}} (s' : sig.Sorts) :
    {ex mu xs : List sig.Sorts} → PatternList sig ex mu xs → Set (sig.EV s')
  | _, _, _, .nil => ∅
  | _, _, _, .cons φ φs => φ.fvEV s' ∪ φs.fvEV s'
end

mutual
/-- Set of free set variables of sort `s'` occurring in a pattern, defined without decidable sort
equality. -/
@[expose] def Pattern.fvSV {sig : Signature.{u}} (s' : sig.Sorts) :
    {ex mu : List sig.Sorts} → {s : sig.Sorts} → Pattern sig ex mu s → Set (sig.SV s')
  | _, _, _, .fevar _ => ∅ | _, _, _, .bevar _ => ∅ | _, _, _, .bsvar _ => ∅
  | _, _, s, .fsvar X => { Y : sig.SV s' | ∃ h : s' = s, h ▸ Y = X }
  | _, _, _, .app _ args => args.fvSV s'
  | _, _, _, .not φ => φ.fvSV s'
  | _, _, _, .and φ₁ φ₂ => φ₁.fvSV s' ∪ φ₂.fvSV s'
  | _, _, _, .exists_ _ φ => φ.fvSV s'
  | _, _, _, .mu φ => φ.fvSV s'
/-- Union of free set variables of sort `s'` across an argument pattern list. -/
@[expose] def PatternList.fvSV {sig : Signature.{u}} (s' : sig.Sorts) :
    {ex mu xs : List sig.Sorts} → PatternList sig ex mu xs → Set (sig.SV s')
  | _, _, _, .nil => ∅
  | _, _, _, .cons φ φs => φ.fvSV s' ∪ φs.fvSV s'
end

private theorem eqvSingleton_same {S : Type u} (F : S → Type v) {s : S} (x : F s) :
    { y : F s | ∃ h : s = s, h ▸ y = x } = {x} := by
  ext y; exact ⟨fun ⟨h, hy⟩ ↦ by cases h; exact hy, fun hy ↦ ⟨rfl, hy⟩⟩

private theorem eqvSingleton_of_ne {S : Type u} (F : S → Type v) {s s' : S} (x : F s)
    (hne : s' ≠ s) : { y : F s' | ∃ h : s' = s, h ▸ y = x } = ∅ := by
  ext y; exact ⟨fun ⟨h, _⟩ ↦ False.elim (hne h), False.elim⟩

section FreeVarsAPI
variable {sig : Signature.{u}} (s' : sig.Sorts) {ex mu ss : List sig.Sorts} {s : sig.Sorts}

@[simp] theorem Pattern.fvEV_fevar (x : sig.EV s) :
    (Pattern.fevar (ex := ex) (mu := mu) x).fvEV s' =
      { y : sig.EV s' | ∃ h : s' = s, h ▸ y = x } := by rfl
@[simp] theorem Pattern.fvEV_fsvar (X : sig.SV s) :
    (Pattern.fsvar (ex := ex) (mu := mu) X).fvEV s' = ∅ := by rfl
@[simp] theorem Pattern.fvEV_bevar (i : In s ex) :
    (Pattern.bevar (mu := mu) i).fvEV s' = ∅ := by rfl
@[simp] theorem Pattern.fvEV_bsvar (i : In s mu) :
    (Pattern.bsvar (ex := ex) i).fvEV s' = ∅ := by rfl
@[simp] theorem Pattern.fvEV_app (σ : sig.Symb) (args : PatternList sig ex mu (sig.params σ)) :
    (Pattern.app σ args).fvEV s' = args.fvEV s' := by rfl
@[simp] theorem Pattern.fvEV_not (φ : Pattern sig ex mu s) : φ.not.fvEV s' = φ.fvEV s' := by rfl
@[simp] theorem Pattern.fvEV_and (φ₁ φ₂ : Pattern sig ex mu s) :
    (φ₁.and φ₂).fvEV s' = φ₁.fvEV s' ∪ φ₂.fvEV s' := by rfl
@[simp] theorem Pattern.fvEV_exists (t : sig.Sorts) (φ : Pattern sig (t :: ex) mu s) :
    (Pattern.exists_ t φ).fvEV s' = φ.fvEV s' := by rfl
@[simp] theorem Pattern.fvEV_mu (φ : Pattern sig ex (s :: mu) s) : φ.mu.fvEV s' = φ.fvEV s' := rfl
@[simp] theorem PatternList.fvEV_nil :
    (PatternList.nil : PatternList sig ex mu []).fvEV s' = ∅ := by rfl
@[simp] theorem PatternList.fvEV_cons (φ : Pattern sig ex mu s) (φs : PatternList sig ex mu ss) :
    (PatternList.cons φ φs).fvEV s' = φ.fvEV s' ∪ φs.fvEV s' := by rfl

/-- At matching sort `s`, the free element variable set of `fevar x` is `{x}`. -/
theorem Pattern.fvEV_fevar_same (x : sig.EV s) :
    (Pattern.fevar (ex := ex) (mu := mu) x).fvEV s = {x} :=
  eqvSingleton_same sig.EV x

/-- An element variable `x` belongs to `(Pattern.fevar x).fvEV s` at its own sort `s`. -/
theorem Pattern.mem_fvEV_fevar_self (x : sig.EV s) :
    x ∈ (Pattern.fevar (ex := ex) (mu := mu) x).fvEV s := ⟨rfl, rfl⟩

/-- At any sort `s' ≠ s`, `fevar x` has no free element variables of sort `s'`. -/
theorem Pattern.fvEV_fevar_of_ne {s' : sig.Sorts} (x : sig.EV s) (hne : s' ≠ s) :
    (Pattern.fevar (ex := ex) (mu := mu) x).fvEV s' = ∅ :=
  eqvSingleton_of_ne sig.EV x hne

@[simp] theorem Pattern.fvSV_fevar (x : sig.EV s) :
    (Pattern.fvSV (s' := s') (Pattern.fevar (ex := ex) (mu := mu) x)) = ∅ := by rfl
@[simp] theorem Pattern.fvSV_fsvar (X : sig.SV s) :
    (Pattern.fsvar (ex := ex) (mu := mu) X).fvSV s' =
      { Y : sig.SV s' | ∃ h : s' = s, h ▸ Y = X } := by rfl
@[simp] theorem Pattern.fvSV_bevar (i : In s ex) :
    (Pattern.bevar (mu := mu) i).fvSV s' = ∅ := by rfl
@[simp] theorem Pattern.fvSV_bsvar (i : In s mu) :
    (Pattern.bsvar (ex := ex) i).fvSV s' = ∅ := by rfl
@[simp] theorem Pattern.fvSV_app (σ : sig.Symb) (args : PatternList sig ex mu (sig.params σ)) :
    (Pattern.app σ args).fvSV s' = args.fvSV s' := by rfl
@[simp] theorem Pattern.fvSV_not (φ : Pattern sig ex mu s) : φ.not.fvSV s' = φ.fvSV s' := by rfl
@[simp] theorem Pattern.fvSV_and (φ₁ φ₂ : Pattern sig ex mu s) :
    (φ₁.and φ₂).fvSV s' = φ₁.fvSV s' ∪ φ₂.fvSV s' := by rfl
@[simp] theorem Pattern.fvSV_exists (t : sig.Sorts) (φ : Pattern sig (t :: ex) mu s) :
    (Pattern.exists_ t φ).fvSV s' = φ.fvSV s' := by rfl
@[simp] theorem Pattern.fvSV_mu (φ : Pattern sig ex (s :: mu) s) : φ.mu.fvSV s' = φ.fvSV s' := rfl
@[simp] theorem PatternList.fvSV_nil :
    (PatternList.nil : PatternList sig ex mu []).fvSV s' = ∅ := by rfl
@[simp] theorem PatternList.fvSV_cons (φ : Pattern sig ex mu s) (φs : PatternList sig ex mu ss) :
    (PatternList.cons φ φs).fvSV s' = φ.fvSV s' ∪ φs.fvSV s' := by rfl

/-- At matching sort `s`, the free set variable set of `fsvar X` is `{X}`. -/
theorem Pattern.fvSV_fsvar_same (X : sig.SV s) :
    (Pattern.fsvar (ex := ex) (mu := mu) X).fvSV s = {X} :=
  eqvSingleton_same sig.SV X

/-- A set variable `X` belongs to `(Pattern.fsvar X).fvSV s` at its own sort `s`. -/
theorem Pattern.mem_fvSV_fsvar_self (X : sig.SV s) :
    X ∈ (Pattern.fsvar (ex := ex) (mu := mu) X).fvSV s := ⟨rfl, rfl⟩

/-- At any sort `s' ≠ s`, `fsvar X` has no free set variables of sort `s'`. -/
theorem Pattern.fvSV_fsvar_of_ne {s' : sig.Sorts} (X : sig.SV s) (hne : s' ≠ s) :
    (Pattern.fsvar (ex := ex) (mu := mu) X).fvSV s' = ∅ :=
  eqvSingleton_of_ne sig.SV X hne

end FreeVarsAPI

private theorem finite_eqvSingleton {S : Type u} (F : S → Type v) {s s' : S} (x : F s) :
    { y : F s' | ∃ h : s' = s, h ▸ y = x }.Finite := by
  by_cases h : s' = s
  · subst h; rw [eqvSingleton_same]; exact Set.finite_singleton x
  · rw [eqvSingleton_of_ne F x h]; exact Set.finite_empty

mutual
/-- For any pattern `φ` and sort `s'`, the set `φ.fvEV s'` of free element variables is finite. -/
theorem Pattern.finite_fvEV {sig : Signature.{u}} (s' : sig.Sorts) :
    {ex mu : List sig.Sorts} → {s : sig.Sorts} → (φ : Pattern sig ex mu s) → (φ.fvEV s').Finite
  | _, _, _, .fevar x => finite_eqvSingleton sig.EV x
  | _, _, _, .fsvar _ => Set.finite_empty
  | _, _, _, .bevar _ => Set.finite_empty
  | _, _, _, .bsvar _ => Set.finite_empty
  | _, _, _, .app _ args => args.finite_fvEV s'
  | _, _, _, .not φ => φ.finite_fvEV s'
  | _, _, _, .and φ₁ φ₂ => (φ₁.finite_fvEV s').union (φ₂.finite_fvEV s')
  | _, _, _, .exists_ _ φ => φ.finite_fvEV s'
  | _, _, _, .mu φ => φ.finite_fvEV s'
/-- For any argument pattern list `args`, `args.fvEV s'` is finite. -/
theorem PatternList.finite_fvEV {sig : Signature.{u}} (s' : sig.Sorts) :
    {ex mu xs : List sig.Sorts} → (args : PatternList sig ex mu xs) → (args.fvEV s').Finite
  | _, _, _, .nil => Set.finite_empty
  | _, _, _, .cons φ φs => (φ.finite_fvEV s').union (φs.finite_fvEV s')
end

mutual
/-- For any pattern `φ` and sort `s'`, the set `φ.fvSV s'` of free set variables is finite. -/
theorem Pattern.finite_fvSV {sig : Signature.{u}} (s' : sig.Sorts) :
    {ex mu : List sig.Sorts} → {s : sig.Sorts} → (φ : Pattern sig ex mu s) → (φ.fvSV s').Finite
  | _, _, _, .fevar _ => Set.finite_empty
  | _, _, _, .fsvar X => finite_eqvSingleton sig.SV X
  | _, _, _, .bevar _ => Set.finite_empty
  | _, _, _, .bsvar _ => Set.finite_empty
  | _, _, _, .app _ args => args.finite_fvSV s'
  | _, _, _, .not φ => φ.finite_fvSV s'
  | _, _, _, .and φ₁ φ₂ => (φ₁.finite_fvSV s').union (φ₂.finite_fvSV s')
  | _, _, _, .exists_ _ φ => φ.finite_fvSV s'
  | _, _, _, .mu φ => φ.finite_fvSV s'
/-- For any argument pattern list `args`, `args.fvSV s'` is finite. -/
theorem PatternList.finite_fvSV {sig : Signature.{u}} (s' : sig.Sorts) :
    {ex mu xs : List sig.Sorts} → (args : PatternList sig ex mu xs) → (args.fvSV s').Finite
  | _, _, _, .nil => Set.finite_empty
  | _, _, _, .cons φ φs => (φ.finite_fvSV s').union (φs.finite_fvSV s')
end

/-- Choose a fresh element variable of sort `s'` not occurring freely in `φ`, whenever `sig.EV s'`
is infinite. -/
noncomputable def Pattern.freshEV {sig : Signature.{u}} {ex mu : List sig.Sorts} {s : sig.Sorts}
    (φ : Pattern sig ex mu s) (s' : sig.Sorts) [Infinite (sig.EV s')] : sig.EV s' :=
  ((φ.finite_fvEV s').infinite_compl.nonempty).some

/-- The chosen element variable `φ.freshEV s'` does not belong to `φ.fvEV s'`. -/
theorem Pattern.freshEV_notMem {sig : Signature.{u}} {ex mu : List sig.Sorts} {s : sig.Sorts}
    (φ : Pattern sig ex mu s) (s' : sig.Sorts) [Infinite (sig.EV s')] :
    φ.freshEV s' ∉ φ.fvEV s' :=
  ((φ.finite_fvEV s').infinite_compl.nonempty).some_mem

/-- Choose a fresh set variable of sort `s'` not occurring freely in `φ`, whenever `sig.SV s'` is
infinite. -/
noncomputable def Pattern.freshSV {sig : Signature.{u}} {ex mu : List sig.Sorts} {s : sig.Sorts}
    (φ : Pattern sig ex mu s) (s' : sig.Sorts) [Infinite (sig.SV s')] : sig.SV s' :=
  ((φ.finite_fvSV s').infinite_compl.nonempty).some

/-- The chosen set variable `φ.freshSV s'` does not belong to `φ.fvSV s'`. -/
theorem Pattern.freshSV_notMem {sig : Signature.{u}} {ex mu : List sig.Sorts} {s : sig.Sorts}
    (φ : Pattern sig ex mu s) (s' : sig.Sorts) [Infinite (sig.SV s')] :
    φ.freshSV s' ∉ φ.fvSV s' :=
  ((φ.finite_fvSV s').infinite_compl.nonempty).some_mem

/-! ### Bound-index renaming, weakening, and capture-avoiding substitution -/

/-- Lift a bound-index map under a newly introduced binder of sort `s'` at index `0`. -/
@[expose] def liftBoundMap {A : Type u} {s' : A} {l₁ l₂ : List A}
    (ρ : ∀ t, In t l₁ → In t l₂) : ∀ t, In t (s' :: l₁) → In t (s' :: l₂)
  | _, .inEq => .inEq
  | t, .inCons i => .inCons (ρ t i)

mutual
/-- Simultaneous renaming of bound element and set de Bruijn indices across a pattern, lifting
both index maps automatically under existential and least-fixpoint binders. -/
@[expose] def Pattern.renameBound {sig : Signature.{u}} :
    {ex₁ ex₂ mu₁ mu₂ : List sig.Sorts} → {s : sig.Sorts} →
      (∀ t, In t ex₁ → In t ex₂) → (∀ t, In t mu₁ → In t mu₂) →
      Pattern sig ex₁ mu₁ s → Pattern sig ex₂ mu₂ s
  | _, _, _, _, _, _, _, .fevar x => .fevar x
  | _, _, _, _, _, _, _, .fsvar X => .fsvar X
  | _, _, _, _, _, ρEx, _, .bevar i => .bevar (ρEx _ i)
  | _, _, _, _, _, _, ρMu, .bsvar i => .bsvar (ρMu _ i)
  | _, _, _, _, _, ρEx, ρMu, .app σ args => .app σ (args.renameBound ρEx ρMu)
  | _, _, _, _, _, ρEx, ρMu, .not φ => .not (φ.renameBound ρEx ρMu)
  | _, _, _, _, _, ρEx, ρMu, .and φ₁ φ₂ =>
      .and (φ₁.renameBound ρEx ρMu) (φ₂.renameBound ρEx ρMu)
  | _, _, _, _, _, ρEx, ρMu, .exists_ s' φ => .exists_ s' (φ.renameBound (liftBoundMap ρEx) ρMu)
  | _, _, _, _, _, ρEx, ρMu, .mu φ => .mu (φ.renameBound ρEx (liftBoundMap ρMu))

/-- Simultaneous renaming of bound element and set de Bruijn indices across an argument pattern
list. -/
@[expose] def PatternList.renameBound {sig : Signature.{u}} :
    {ex₁ ex₂ mu₁ mu₂ xs : List sig.Sorts} →
      (∀ t, In t ex₁ → In t ex₂) → (∀ t, In t mu₁ → In t mu₂) →
      PatternList sig ex₁ mu₁ xs → PatternList sig ex₂ mu₂ xs
  | _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, ρEx, ρMu, .cons φ φs =>
      .cons (φ.renameBound ρEx ρMu) (φs.renameBound ρEx ρMu)
end

mutual
/-- Renaming bound de Bruijn indices preserves structural pattern size. -/
@[simp] theorem Pattern.size_renameBound {sig : Signature.{u}} :
    {ex₁ ex₂ mu₁ mu₂ : List sig.Sorts} → {s : sig.Sorts} →
      (ρEx : ∀ t, In t ex₁ → In t ex₂) → (ρMu : ∀ t, In t mu₁ → In t mu₂) →
      (φ : Pattern sig ex₁ mu₁ s) → (φ.renameBound ρEx ρMu).size = φ.size
  | _, _, _, _, _, _, _, .fevar _ => by rfl
  | _, _, _, _, _, _, _, .fsvar _ => by rfl
  | _, _, _, _, _, _, _, .bevar _ => by rfl
  | _, _, _, _, _, _, _, .bsvar _ => by rfl
  | _, _, _, _, _, ρEx, ρMu, .app _ args => congrArg (· + 1) (args.size_renameBound ρEx ρMu)
  | _, _, _, _, _, ρEx, ρMu, .not φ => congrArg (· + 1) (φ.size_renameBound ρEx ρMu)
  | _, _, _, _, _, ρEx, ρMu, .and φ₁ φ₂ => congrArg (· + 1)
      (congrArg₂ (· + ·) (φ₁.size_renameBound ρEx ρMu) (φ₂.size_renameBound ρEx ρMu))
  | _, _, _, _, _, ρEx, ρMu, .exists_ _ φ =>
      congrArg (· + 1) (φ.size_renameBound (liftBoundMap ρEx) ρMu)
  | _, _, _, _, _, ρEx, ρMu, .mu φ =>
      congrArg (· + 1) (φ.size_renameBound ρEx (liftBoundMap ρMu))

/-- Renaming bound de Bruijn indices across an argument pattern list preserves total size. -/
@[simp] theorem PatternList.size_renameBound {sig : Signature.{u}} :
    {ex₁ ex₂ mu₁ mu₂ xs : List sig.Sorts} →
      (ρEx : ∀ t, In t ex₁ → In t ex₂) → (ρMu : ∀ t, In t mu₁ → In t mu₂) →
      (args : PatternList sig ex₁ mu₁ xs) → (args.renameBound ρEx ρMu).size = args.size
  | _, _, _, _, _, _, _, .nil => by rfl
  | _, _, _, _, _, ρEx, ρMu, .cons φ φs =>
      congrArg₂ (· + ·) (φ.size_renameBound ρEx ρMu) (φs.size_renameBound ρEx ρMu)
end

/-- Weaken the bound element-variable context by prepending sort `s'` at outer de Bruijn index `0`
and shifting existing dangling bound element indices up by `1`. -/
@[expose] def Pattern.weakenBEVar {sig : Signature.{u}} {ex mu : List sig.Sorts} {s s' : sig.Sorts}
    (φ : Pattern sig ex mu s) : Pattern sig (s' :: ex) mu s :=
  φ.renameBound (fun _ i ↦ .inCons i) (fun _ i ↦ i)

/-- Weaken the bound set-variable context by prepending sort `s'` at outer de Bruijn index `0`
and shifting existing dangling bound set indices up by `1`. -/
@[expose] def Pattern.weakenBSVar {sig : Signature.{u}} {ex mu : List sig.Sorts} {s s' : sig.Sorts}
    (φ : Pattern sig ex mu s) : Pattern sig ex (s' :: mu) s :=
  φ.renameBound (fun _ i ↦ i) (fun _ i ↦ .inCons i)

section RenameAPI
variable {sig : Signature.{u}} {ex₁ ex₂ mu₁ mu₂ ex mu : List sig.Sorts} {s s' : sig.Sorts}
  (ρEx : ∀ t, In t ex₁ → In t ex₂) (ρMu : ∀ t, In t mu₁ → In t mu₂)

@[simp] theorem Pattern.renameBound_fevar (x : sig.EV s) :
    (Pattern.fevar x).renameBound ρEx ρMu = .fevar x := by rfl
@[simp] theorem Pattern.renameBound_fsvar (X : sig.SV s) :
    (Pattern.fsvar X).renameBound ρEx ρMu = .fsvar X := by rfl
@[simp] theorem Pattern.renameBound_bevar (i : In s ex₁) :
    (Pattern.bevar i).renameBound ρEx ρMu = .bevar (ρEx s i) := by rfl
@[simp] theorem Pattern.renameBound_bsvar (i : In s mu₁) :
    (Pattern.bsvar i).renameBound ρEx ρMu = .bsvar (ρMu s i) := by rfl
@[simp] theorem Pattern.renameBound_app (σ : sig.Symb)
    (args : PatternList sig ex₁ mu₁ (sig.params σ)) :
    (Pattern.app σ args).renameBound ρEx ρMu = .app σ (args.renameBound ρEx ρMu) := by rfl
@[simp] theorem Pattern.renameBound_not (φ : Pattern sig ex₁ mu₁ s) :
    φ.not.renameBound ρEx ρMu = (φ.renameBound ρEx ρMu).not := by rfl
@[simp] theorem Pattern.renameBound_and (φ₁ φ₂ : Pattern sig ex₁ mu₁ s) :
    (φ₁.and φ₂).renameBound ρEx ρMu =
      (φ₁.renameBound ρEx ρMu).and (φ₂.renameBound ρEx ρMu) := by rfl
@[simp] theorem Pattern.renameBound_exists (t : sig.Sorts) (φ : Pattern sig (t :: ex₁) mu₁ s) :
    (Pattern.exists_ t φ).renameBound ρEx ρMu =
      .exists_ t (φ.renameBound (liftBoundMap ρEx) ρMu) := by rfl
@[simp] theorem Pattern.renameBound_mu (φ : Pattern sig ex₁ (s :: mu₁) s) :
    φ.mu.renameBound ρEx ρMu = (φ.renameBound ρEx (liftBoundMap ρMu)).mu := by rfl

@[simp] theorem Pattern.weakenBEVar_fevar (x : sig.EV s) :
    (Pattern.fevar (ex := ex) (mu := mu) x).weakenBEVar (s' := s') = .fevar x := by rfl
@[simp] theorem Pattern.weakenBEVar_fsvar (X : sig.SV s) :
    (Pattern.fsvar (ex := ex) (mu := mu) X).weakenBEVar (s' := s') = .fsvar X := by rfl
@[simp] theorem Pattern.weakenBSVar_fevar (x : sig.EV s) :
    (Pattern.fevar (ex := ex) (mu := mu) x).weakenBSVar (s' := s') = .fevar x := by rfl
@[simp] theorem Pattern.weakenBSVar_fsvar (X : sig.SV s) :
    (Pattern.fsvar (ex := ex) (mu := mu) X).weakenBSVar (s' := s') = .fsvar X := by rfl
@[simp] theorem Pattern.size_weakenBEVar (φ : Pattern sig ex mu s) :
    (φ.weakenBEVar (s' := s')).size = φ.size := φ.size_renameBound _ _
@[simp] theorem Pattern.size_weakenBSVar (φ : Pattern sig ex mu s) :
    (φ.weakenBSVar (s' := s')).size = φ.size := φ.size_renameBound _ _

end RenameAPI

/-- Leaf helper replacing `fevar y` by `ψ` when `(s', x)` matches `(s, y)`, without requiring
decidable equality on sorts or variables. -/
@[expose] noncomputable def substFEVarLeaf {sig : Signature.{u}} {ex mu : List sig.Sorts}
    {s' s : sig.Sorts} (x : sig.EV s') (ψ : Pattern sig ex mu s') (y : sig.EV s) :
    Pattern sig ex mu s := by
  classical
  exact if h : ∃ hs : s' = s, hs ▸ x = y then h.choose ▸ ψ else .fevar y

/-- Leaf helper replacing `fsvar Y` by `ψ` when `(s', X)` matches `(s, Y)`, without requiring
decidable equality on sorts or variables. -/
@[expose] noncomputable def substFSVarLeaf {sig : Signature.{u}} {ex mu : List sig.Sorts}
    {s' s : sig.Sorts} (X : sig.SV s') (ψ : Pattern sig ex mu s') (Y : sig.SV s) :
    Pattern sig ex mu s := by
  classical
  exact if h : ∃ hs : s' = s, hs ▸ X = Y then h.choose ▸ ψ else .fsvar Y

mutual
/-- Capture-avoiding substitution replacing every free occurrence of element variable `x` of sort
`s'` in a pattern by `ψ`, weakening `ψ` under existential and fixpoint binders so that no dangling
bound index in `ψ` is captured. -/
@[expose]
noncomputable def Pattern.substFEVar {sig : Signature.{u}} {s' : sig.Sorts} (x : sig.EV s') :
    {ex mu : List sig.Sorts} → {s : sig.Sorts} →
      Pattern sig ex mu s' → Pattern sig ex mu s → Pattern sig ex mu s
  | _, _, _, ψ, .fevar y => substFEVarLeaf x ψ y
  | _, _, _, _, .fsvar Y => .fsvar Y
  | _, _, _, _, .bevar i => .bevar i
  | _, _, _, _, .bsvar i => .bsvar i
  | _, _, _, ψ, .app σ args => .app σ (PatternList.substFEVar x ψ args)
  | _, _, _, ψ, .not φ => .not (Pattern.substFEVar x ψ φ)
  | _, _, _, ψ, .and φ₁ φ₂ =>
      .and (Pattern.substFEVar x ψ φ₁) (Pattern.substFEVar x ψ φ₂)
  | _, _, _, ψ, .exists_ t φ => .exists_ t (Pattern.substFEVar x ψ.weakenBEVar φ)
  | _, _, _, ψ, .mu φ => .mu (Pattern.substFEVar x ψ.weakenBSVar φ)
/-- Capture-avoiding free element-variable substitution across an argument pattern list. -/
@[expose]
noncomputable def PatternList.substFEVar {sig : Signature.{u}} {s' : sig.Sorts} (x : sig.EV s') :
    {ex mu xs : List sig.Sorts} →
      Pattern sig ex mu s' → PatternList sig ex mu xs → PatternList sig ex mu xs
  | _, _, _, _, .nil => .nil
  | _, _, _, ψ, .cons φ φs =>
      .cons (Pattern.substFEVar x ψ φ) (PatternList.substFEVar x ψ φs)
end

mutual
/-- Capture-avoiding substitution replacing every free occurrence of set variable `X` of sort `s'`
in a pattern by `ψ`, weakening `ψ` under existential and fixpoint binders. -/
@[expose]
noncomputable def Pattern.substFSVar {sig : Signature.{u}} {s' : sig.Sorts} (X : sig.SV s') :
    {ex mu : List sig.Sorts} → {s : sig.Sorts} →
      Pattern sig ex mu s' → Pattern sig ex mu s → Pattern sig ex mu s
  | _, _, _, _, .fevar y => .fevar y
  | _, _, _, ψ, .fsvar Y => substFSVarLeaf X ψ Y
  | _, _, _, _, .bevar i => .bevar i
  | _, _, _, _, .bsvar i => .bsvar i
  | _, _, _, ψ, .app σ args => .app σ (PatternList.substFSVar X ψ args)
  | _, _, _, ψ, .not φ => .not (Pattern.substFSVar X ψ φ)
  | _, _, _, ψ, .and φ₁ φ₂ =>
      .and (Pattern.substFSVar X ψ φ₁) (Pattern.substFSVar X ψ φ₂)
  | _, _, _, ψ, .exists_ t φ => .exists_ t (Pattern.substFSVar X ψ.weakenBEVar φ)
  | _, _, _, ψ, .mu φ => .mu (Pattern.substFSVar X ψ.weakenBSVar φ)
/-- Capture-avoiding free set-variable substitution across an argument pattern list. -/
@[expose]
noncomputable def PatternList.substFSVar {sig : Signature.{u}} {s' : sig.Sorts} (X : sig.SV s') :
    {ex mu xs : List sig.Sorts} →
      Pattern sig ex mu s' → PatternList sig ex mu xs → PatternList sig ex mu xs
  | _, _, _, _, .nil => .nil
  | _, _, _, ψ, .cons φ φs =>
      .cons (Pattern.substFSVar X ψ φ) (PatternList.substFSVar X ψ φs)
end

section SubstFreeAPI
variable {sig : Signature.{u}} {ex mu : List sig.Sorts} {s' s : sig.Sorts}

@[simp] theorem Pattern.substFEVar_fevar_self (x : sig.EV s) (ψ : Pattern sig ex mu s) :
    Pattern.substFEVar x ψ (.fevar x) = ψ := by
  change substFEVarLeaf x ψ x = ψ; unfold substFEVarLeaf; split_ifs with h
  · have hc : h.choose = rfl := Subsingleton.elim _ _; exact Eq.recOn hc.symm rfl
  · exact False.elim (h ⟨rfl, rfl⟩)

/-- Substituting for `x` leaves a distinct free element variable `y` of the same sort unchanged. -/
theorem Pattern.substFEVar_fevar_of_ne (x y : sig.EV s) (ψ : Pattern sig ex mu s) (hne : x ≠ y) :
    Pattern.substFEVar x ψ (.fevar y) = .fevar y := by
  change substFEVarLeaf x ψ y = .fevar y; unfold substFEVarLeaf; split_ifs with h
  · rcases h with ⟨hs, hxy⟩; cases hs; exact False.elim (hne hxy)
  · rfl

/-- Substituting for `x` of sort `s'` leaves any free element variable `y` of a distinct sort `s`
unchanged. -/
theorem Pattern.substFEVar_fevar_of_sort_ne (x : sig.EV s') (y : sig.EV s)
    (ψ : Pattern sig ex mu s') (hne : s' ≠ s) :
    Pattern.substFEVar x ψ (.fevar y) = .fevar y := by
  change substFEVarLeaf x ψ y = .fevar y; unfold substFEVarLeaf; split_ifs with h
  · exact False.elim (hne h.1)
  · rfl

section
variable (x : sig.EV s') (ψ : Pattern sig ex mu s')
@[simp] theorem Pattern.substFEVar_fsvar (Y : sig.SV s) :
    Pattern.substFEVar x ψ (.fsvar Y) = .fsvar Y := by rfl
@[simp] theorem Pattern.substFEVar_bevar (i : In s ex) :
    Pattern.substFEVar x ψ (.bevar i) = .bevar i := by rfl
@[simp] theorem Pattern.substFEVar_bsvar (i : In s mu) :
    Pattern.substFEVar x ψ (.bsvar i) = .bsvar i := by rfl
@[simp] theorem Pattern.substFEVar_app (σ : sig.Symb)
    (args : PatternList sig ex mu (sig.params σ)) :
    Pattern.substFEVar x ψ (.app σ args) = .app σ (PatternList.substFEVar x ψ args) := by rfl
@[simp] theorem Pattern.substFEVar_not (φ : Pattern sig ex mu s) :
    Pattern.substFEVar x ψ φ.not = (Pattern.substFEVar x ψ φ).not := by rfl
@[simp] theorem Pattern.substFEVar_and (φ₁ φ₂ : Pattern sig ex mu s) :
    Pattern.substFEVar x ψ (φ₁.and φ₂) =
      (Pattern.substFEVar x ψ φ₁).and (Pattern.substFEVar x ψ φ₂) := by rfl
@[simp] theorem Pattern.substFEVar_exists (t : sig.Sorts) (φ : Pattern sig (t :: ex) mu s) :
    Pattern.substFEVar x ψ (.exists_ t φ) =
      .exists_ t (Pattern.substFEVar x ψ.weakenBEVar φ) := by rfl
@[simp] theorem Pattern.substFEVar_mu (φ : Pattern sig ex (s :: mu) s) :
    Pattern.substFEVar x ψ φ.mu = (Pattern.substFEVar x ψ.weakenBSVar φ).mu := by rfl
end

@[simp] theorem Pattern.substFSVar_fsvar_self (X : sig.SV s) (ψ : Pattern sig ex mu s) :
    Pattern.substFSVar X ψ (.fsvar X) = ψ := by
  change substFSVarLeaf X ψ X = ψ; unfold substFSVarLeaf; split_ifs with h
  · have hc : h.choose = rfl := Subsingleton.elim _ _; exact Eq.recOn hc.symm rfl
  · exact False.elim (h ⟨rfl, rfl⟩)

/-- Substituting for `X` leaves a distinct free set variable `Y` of the same sort unchanged. -/
theorem Pattern.substFSVar_fsvar_of_ne (X Y : sig.SV s) (ψ : Pattern sig ex mu s) (hne : X ≠ Y) :
    Pattern.substFSVar X ψ (.fsvar Y) = .fsvar Y := by
  change substFSVarLeaf X ψ Y = .fsvar Y; unfold substFSVarLeaf; split_ifs with h
  · rcases h with ⟨hs, hXY⟩; cases hs; exact False.elim (hne hXY)
  · rfl

/-- Substituting for `X` of sort `s'` leaves any free set variable `Y` of a distinct sort `s`
unchanged. -/
theorem Pattern.substFSVar_fsvar_of_sort_ne (X : sig.SV s') (Y : sig.SV s)
    (ψ : Pattern sig ex mu s') (hne : s' ≠ s) :
    Pattern.substFSVar X ψ (.fsvar Y) = .fsvar Y := by
  change substFSVarLeaf X ψ Y = .fsvar Y; unfold substFSVarLeaf; split_ifs with h
  · exact False.elim (hne h.1)
  · rfl

section
variable (X : sig.SV s') (ψ : Pattern sig ex mu s')
@[simp] theorem Pattern.substFSVar_fevar (x : sig.EV s) :
    Pattern.substFSVar X ψ (.fevar x) = .fevar x := by rfl
@[simp] theorem Pattern.substFSVar_bevar (i : In s ex) :
    Pattern.substFSVar X ψ (.bevar i) = .bevar i := by rfl
@[simp] theorem Pattern.substFSVar_bsvar (i : In s mu) :
    Pattern.substFSVar X ψ (.bsvar i) = .bsvar i := by rfl
@[simp] theorem Pattern.substFSVar_app (σ : sig.Symb)
    (args : PatternList sig ex mu (sig.params σ)) :
    Pattern.substFSVar X ψ (.app σ args) = .app σ (PatternList.substFSVar X ψ args) := by rfl
@[simp] theorem Pattern.substFSVar_not (φ : Pattern sig ex mu s) :
    Pattern.substFSVar X ψ φ.not = (Pattern.substFSVar X ψ φ).not := by rfl
@[simp] theorem Pattern.substFSVar_and (φ₁ φ₂ : Pattern sig ex mu s) :
    Pattern.substFSVar X ψ (φ₁.and φ₂) =
      (Pattern.substFSVar X ψ φ₁).and (Pattern.substFSVar X ψ φ₂) := by rfl
@[simp] theorem Pattern.substFSVar_exists (t : sig.Sorts) (φ : Pattern sig (t :: ex) mu s) :
    Pattern.substFSVar X ψ (.exists_ t φ) =
      .exists_ t (Pattern.substFSVar X ψ.weakenBEVar φ) := by rfl
@[simp] theorem Pattern.substFSVar_mu (φ : Pattern sig ex (s :: mu) s) :
    Pattern.substFSVar X ψ φ.mu = (Pattern.substFSVar X ψ.weakenBSVar φ).mu := by rfl
end

end SubstFreeAPI

/-- Decompose a membership index in `pre ++ s' :: post` into either a match at the distinguished
slot `s'` (`s = s'`) or a residual index in `pre ++ post`. -/
@[expose] def splitInMid {A : Type u} :
    (pre : List A) → {s' s : A} → {post : List A} →
      In s (pre ++ s' :: post) → PSum (s = s') (In s (pre ++ post))
  | [], _, _, _, .inEq => .inl rfl
  | [], _, _, _, .inCons i => .inr i
  | _ :: _, _, _, _, .inEq => .inr .inEq
  | _ :: pre, _, _, _, .inCons i =>
      match splitInMid pre i with
      | .inl h => .inl h
      | .inr j => .inr (.inCons j)

/-- Lift a parallel bound element-variable substitution under an existential binder of sort `t`. -/
@[expose] def liftBEVarSubst {sig : Signature.{u}} {ex₁ ex₂ mu : List sig.Sorts} {t : sig.Sorts}
    (σEx : ∀ r, In r ex₁ → Pattern sig ex₂ mu r) :
    ∀ r, In r (t :: ex₁) → Pattern sig (t :: ex₂) mu r
  | _, .inEq => .bevar .inEq
  | r, .inCons i => (σEx r i).weakenBEVar

mutual
/-- Parallel capture-avoiding bound element-variable substitution across a pattern. -/
@[expose] def Pattern.substBEVarMap {sig : Signature.{u}} :
    {ex₁ ex₂ mu : List sig.Sorts} → {s : sig.Sorts} →
      (∀ r, In r ex₁ → Pattern sig ex₂ mu r) → Pattern sig ex₁ mu s → Pattern sig ex₂ mu s
  | _, _, _, _, _, .fevar x => .fevar x
  | _, _, _, _, _, .fsvar X => .fsvar X
  | _, _, _, _, σEx, .bevar i => σEx _ i
  | _, _, _, _, _, .bsvar i => .bsvar i
  | _, _, _, _, σEx, .app σ args => .app σ (PatternList.substBEVarMap σEx args)
  | _, _, _, _, σEx, .not φ => .not (Pattern.substBEVarMap σEx φ)
  | _, _, _, _, σEx, .and φ₁ φ₂ =>
      .and (Pattern.substBEVarMap σEx φ₁) (Pattern.substBEVarMap σEx φ₂)
  | _, _, _, _, σEx, .exists_ t φ => .exists_ t (Pattern.substBEVarMap (liftBEVarSubst σEx) φ)
  | _, _, _, _, σEx, .mu φ =>
      .mu (Pattern.substBEVarMap (fun r i ↦ (σEx r i).weakenBSVar) φ)

/-- Parallel capture-avoiding bound element-variable substitution across an argument pattern
list. -/
@[expose] def PatternList.substBEVarMap {sig : Signature.{u}} :
    {ex₁ ex₂ mu xs : List sig.Sorts} →
      (∀ r, In r ex₁ → Pattern sig ex₂ mu r) →
      PatternList sig ex₁ mu xs → PatternList sig ex₂ mu xs
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, σEx, .cons φ φs =>
      .cons (Pattern.substBEVarMap σEx φ) (PatternList.substBEVarMap σEx φs)
end

/-- Single-slot bound element-variable substitution map replacing the slot right after `exPre`. -/
@[expose] def singleBEVarSubst {sig : Signature.{u}} (exPre : List sig.Sorts) {s' : sig.Sorts}
    {exPost mu : List sig.Sorts} (ψ : Pattern sig (exPre ++ exPost) mu s') :
    ∀ r, In r (exPre ++ s' :: exPost) → Pattern sig (exPre ++ exPost) mu r :=
  fun _ i ↦ match splitInMid exPre i with
    | .inl h => h ▸ ψ
    | .inr j => .bevar j

/-- Capture-avoiding substitution for the dangling bound element variable located right after
`exPre` in the context `exPre ++ s' :: exPost`, shifting the target position and weakening `ψ`
under nested quantifiers. -/
@[expose] def Pattern.substBEVarAt {sig : Signature.{u}} (exPre : List sig.Sorts) {s' s : sig.Sorts}
    {exPost mu : List sig.Sorts} (ψ : Pattern sig (exPre ++ exPost) mu s')
    (φ : Pattern sig (exPre ++ s' :: exPost) mu s) : Pattern sig (exPre ++ exPost) mu s :=
  Pattern.substBEVarMap (singleBEVarSubst exPre ψ) φ

/-- Capture-avoiding bound element-variable substitution across an argument pattern list. -/
@[expose]
def PatternList.substBEVarAt {sig : Signature.{u}} (exPre : List sig.Sorts) {s' : sig.Sorts}
    {exPost mu xs : List sig.Sorts} (ψ : Pattern sig (exPre ++ exPost) mu s')
    (args : PatternList sig (exPre ++ s' :: exPost) mu xs) :
    PatternList sig (exPre ++ exPost) mu xs :=
  PatternList.substBEVarMap (singleBEVarSubst exPre ψ) args

/-- Substitute `ψ` for the outermost dangling bound element variable (`\bevar 0`) of sort `s'`. -/
@[expose] def Pattern.substBEVar0 {sig : Signature.{u}} {s' s : sig.Sorts} {ex mu : List sig.Sorts}
    (ψ : Pattern sig ex mu s') (φ : Pattern sig (s' :: ex) mu s) : Pattern sig ex mu s :=
  Pattern.substBEVarAt [] ψ φ

/-- Locally nameless opening of an existential binder body, replacing the outermost bound element
variable (`\bevar 0`) by the free element variable `fevar x`. -/
@[expose] def Pattern.openBEVar {sig : Signature.{u}} {s' s : sig.Sorts} {ex mu : List sig.Sorts}
    (x : sig.EV s') (φ : Pattern sig (s' :: ex) mu s) : Pattern sig ex mu s :=
  Pattern.substBEVar0 (.fevar x) φ

private theorem liftBEVarSubst_single {sig : Signature.{u}} (exPre : List sig.Sorts)
    {s' t : sig.Sorts} {exPost mu : List sig.Sorts} (ψ : Pattern sig (exPre ++ exPost) mu s') :
    liftBEVarSubst (t := t) (singleBEVarSubst exPre ψ) =
      singleBEVarSubst (t :: exPre) (ψ.weakenBEVar (s' := t)) := by
  funext r i; cases i with
  | inEq => rfl
  | inCons i' =>
    simp only [liftBEVarSubst, singleBEVarSubst, splitInMid]
    cases splitInMid exPre i' with | inl h => subst h; rfl | inr _ => rfl

private theorem weakenBSVar_singleBEVarSubst {sig : Signature.{u}} (exPre : List sig.Sorts)
    {s' s : sig.Sorts} {exPost mu : List sig.Sorts} (ψ : Pattern sig (exPre ++ exPost) mu s') :
    (fun r i ↦ (singleBEVarSubst exPre ψ r i).weakenBSVar (s' := s)) =
      singleBEVarSubst exPre (ψ.weakenBSVar (s' := s)) := by
  funext r i; simp only [singleBEVarSubst]
  cases splitInMid exPre i with | inl h => subst h; rfl | inr _ => rfl

mutual
private theorem size_substBEVarMap_of_one {sig : Signature.{u}} :
    {ex₁ ex₂ mu : List sig.Sorts} → {s : sig.Sorts} →
      (σEx : ∀ r, In r ex₁ → Pattern sig ex₂ mu r) → (∀ r i, (σEx r i).size = 1) →
      (φ : Pattern sig ex₁ mu s) → (Pattern.substBEVarMap σEx φ).size = φ.size
  | _, _, _, _, _, _, .fevar _ => by rfl
  | _, _, _, _, _, _, .fsvar _ => by rfl
  | _, _, _, _, σEx, hσ, .bevar i => hσ _ i
  | _, _, _, _, _, _, .bsvar _ => by rfl
  | _, _, _, _, σEx, hσ, .app _ args =>
      congrArg (· + 1) (size_list_substBEVarMap_of_one σEx hσ args)
  | _, _, _, _, σEx, hσ, .not φ => congrArg (· + 1) (size_substBEVarMap_of_one σEx hσ φ)
  | _, _, _, _, σEx, hσ, .and φ₁ φ₂ => congrArg (· + 1)
      (congrArg₂ (· + ·) (size_substBEVarMap_of_one σEx hσ φ₁)
        (size_substBEVarMap_of_one σEx hσ φ₂))
  | _, _, _, _, σEx, hσ, .exists_ _ φ =>
      congrArg (· + 1) (size_substBEVarMap_of_one (liftBEVarSubst σEx)
        (fun r i ↦ by cases i with
          | inEq => rfl
          | inCons j => exact (σEx r j).size_weakenBEVar.trans (hσ r j)) φ)
  | _, _, _, _, σEx, hσ, .mu φ =>
      congrArg (· + 1) (size_substBEVarMap_of_one (fun r i ↦ (σEx r i).weakenBSVar)
        (fun r i ↦ (σEx r i).size_weakenBSVar.trans (hσ r i)) φ)

private theorem size_list_substBEVarMap_of_one {sig : Signature.{u}} :
    {ex₁ ex₂ mu xs : List sig.Sorts} →
      (σEx : ∀ r, In r ex₁ → Pattern sig ex₂ mu r) → (∀ r i, (σEx r i).size = 1) →
      (args : PatternList sig ex₁ mu xs) → (PatternList.substBEVarMap σEx args).size = args.size
  | _, _, _, _, _, _, .nil => by rfl
  | _, _, _, _, σEx, hσ, .cons φ φs =>
      congrArg₂ (· + ·) (size_substBEVarMap_of_one σEx hσ φ)
        (size_list_substBEVarMap_of_one σEx hσ φs)
end

/-- Lift a parallel bound set-variable substitution under a fixpoint binder of sort `t`. -/
@[expose] def liftBSVarSubst {sig : Signature.{u}} {ex mu₁ mu₂ : List sig.Sorts} {t : sig.Sorts}
    (σMu : ∀ r, In r mu₁ → Pattern sig ex mu₂ r) :
    ∀ r, In r (t :: mu₁) → Pattern sig ex (t :: mu₂) r
  | _, .inEq => .bsvar .inEq
  | r, .inCons i => (σMu r i).weakenBSVar

mutual
/-- Parallel capture-avoiding bound set-variable substitution across a pattern. -/
@[expose] def Pattern.substBSVarMap {sig : Signature.{u}} :
    {ex mu₁ mu₂ : List sig.Sorts} → {s : sig.Sorts} →
      (∀ r, In r mu₁ → Pattern sig ex mu₂ r) → Pattern sig ex mu₁ s → Pattern sig ex mu₂ s
  | _, _, _, _, _, .fevar x => .fevar x
  | _, _, _, _, _, .fsvar X => .fsvar X
  | _, _, _, _, _, .bevar i => .bevar i
  | _, _, _, _, σMu, .bsvar i => σMu _ i
  | _, _, _, _, σMu, .app σ args => .app σ (PatternList.substBSVarMap σMu args)
  | _, _, _, _, σMu, .not φ => .not (Pattern.substBSVarMap σMu φ)
  | _, _, _, _, σMu, .and φ₁ φ₂ =>
      .and (Pattern.substBSVarMap σMu φ₁) (Pattern.substBSVarMap σMu φ₂)
  | _, _, _, _, σMu, .exists_ t φ =>
      .exists_ t (Pattern.substBSVarMap (fun r i ↦ (σMu r i).weakenBEVar) φ)
  | _, _, _, _, σMu, .mu φ => .mu (Pattern.substBSVarMap (liftBSVarSubst σMu) φ)

/-- Parallel capture-avoiding bound set-variable substitution across an argument pattern list. -/
@[expose] def PatternList.substBSVarMap {sig : Signature.{u}} :
    {ex mu₁ mu₂ xs : List sig.Sorts} →
      (∀ r, In r mu₁ → Pattern sig ex mu₂ r) →
      PatternList sig ex mu₁ xs → PatternList sig ex mu₂ xs
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, σMu, .cons φ φs =>
      .cons (Pattern.substBSVarMap σMu φ) (PatternList.substBSVarMap σMu φs)
end

/-- Single-slot bound set-variable substitution map replacing the slot right after `muPre`. -/
@[expose] def singleBSVarSubst {sig : Signature.{u}} (muPre : List sig.Sorts) {s' : sig.Sorts}
    {ex muPost : List sig.Sorts} (ψ : Pattern sig ex (muPre ++ muPost) s') :
    ∀ r, In r (muPre ++ s' :: muPost) → Pattern sig ex (muPre ++ muPost) r :=
  fun _ i ↦ match splitInMid muPre i with
    | .inl h => h ▸ ψ
    | .inr j => .bsvar j

/-- Capture-avoiding substitution for the dangling bound set variable located right after `muPre`
in the context `muPre ++ s' :: muPost`, shifting the target position under fixpoint binders and
weakening `ψ` under nested quantifiers. -/
@[expose] def Pattern.substBSVarAt {sig : Signature.{u}} (muPre : List sig.Sorts) {s' s : sig.Sorts}
    {ex muPost : List sig.Sorts} (ψ : Pattern sig ex (muPre ++ muPost) s')
    (φ : Pattern sig ex (muPre ++ s' :: muPost) s) : Pattern sig ex (muPre ++ muPost) s :=
  Pattern.substBSVarMap (singleBSVarSubst muPre ψ) φ

/-- Capture-avoiding bound set-variable substitution across an argument pattern list. -/
@[expose]
def PatternList.substBSVarAt {sig : Signature.{u}} (muPre : List sig.Sorts) {s' : sig.Sorts}
    {ex muPost xs : List sig.Sorts} (ψ : Pattern sig ex (muPre ++ muPost) s')
    (args : PatternList sig ex (muPre ++ s' :: muPost) xs) :
    PatternList sig ex (muPre ++ muPost) xs :=
  PatternList.substBSVarMap (singleBSVarSubst muPre ψ) args

/-- Substitute `ψ` for the outermost dangling bound set variable (`\bsvar 0`) of sort `s'`. -/
@[expose] def Pattern.substBSVar0 {sig : Signature.{u}} {s' s : sig.Sorts} {ex mu : List sig.Sorts}
    (ψ : Pattern sig ex mu s') (φ : Pattern sig ex (s' :: mu) s) : Pattern sig ex mu s :=
  Pattern.substBSVarAt [] ψ φ

/-- Locally nameless opening of a least-fixpoint binder body, replacing the outermost bound set
variable (`\bsvar 0`) by the free set variable `fsvar X`. -/
@[expose] def Pattern.openBSVar {sig : Signature.{u}} {s' s : sig.Sorts} {ex mu : List sig.Sorts}
    (X : sig.SV s') (φ : Pattern sig ex (s' :: mu) s) : Pattern sig ex mu s :=
  Pattern.substBSVar0 (.fsvar X) φ

private theorem liftBSVarSubst_single {sig : Signature.{u}} (muPre : List sig.Sorts)
    {s' t : sig.Sorts} {ex muPost : List sig.Sorts} (ψ : Pattern sig ex (muPre ++ muPost) s') :
    liftBSVarSubst (t := t) (singleBSVarSubst muPre ψ) =
      singleBSVarSubst (t :: muPre) (ψ.weakenBSVar (s' := t)) := by
  funext r i; cases i with
  | inEq => rfl
  | inCons i' =>
    simp only [liftBSVarSubst, singleBSVarSubst, splitInMid]
    cases splitInMid muPre i' with | inl h => subst h; rfl | inr _ => rfl

private theorem weakenBEVar_singleBSVarSubst {sig : Signature.{u}} (muPre : List sig.Sorts)
    {s' t : sig.Sorts} {ex muPost : List sig.Sorts} (ψ : Pattern sig ex (muPre ++ muPost) s') :
    (fun r i ↦ (singleBSVarSubst muPre ψ r i).weakenBEVar (s' := t)) =
      singleBSVarSubst muPre (ψ.weakenBEVar (s' := t)) := by
  funext r i; simp only [singleBSVarSubst]
  cases splitInMid muPre i with | inl h => subst h; rfl | inr _ => rfl

mutual
private theorem size_substBSVarMap_of_one {sig : Signature.{u}} :
    {ex mu₁ mu₂ : List sig.Sorts} → {s : sig.Sorts} →
      (σMu : ∀ r, In r mu₁ → Pattern sig ex mu₂ r) → (∀ r i, (σMu r i).size = 1) →
      (φ : Pattern sig ex mu₁ s) → (Pattern.substBSVarMap σMu φ).size = φ.size
  | _, _, _, _, _, _, .fevar _ => by rfl
  | _, _, _, _, _, _, .fsvar _ => by rfl
  | _, _, _, _, _, _, .bevar _ => by rfl
  | _, _, _, _, σMu, hσ, .bsvar i => hσ _ i
  | _, _, _, _, σMu, hσ, .app _ args =>
      congrArg (· + 1) (size_list_substBSVarMap_of_one σMu hσ args)
  | _, _, _, _, σMu, hσ, .not φ => congrArg (· + 1) (size_substBSVarMap_of_one σMu hσ φ)
  | _, _, _, _, σMu, hσ, .and φ₁ φ₂ => congrArg (· + 1)
      (congrArg₂ (· + ·) (size_substBSVarMap_of_one σMu hσ φ₁)
        (size_substBSVarMap_of_one σMu hσ φ₂))
  | _, _, _, _, σMu, hσ, .exists_ _ φ =>
      congrArg (· + 1) (size_substBSVarMap_of_one (fun r i ↦ (σMu r i).weakenBEVar)
        (fun r i ↦ (σMu r i).size_weakenBEVar.trans (hσ r i)) φ)
  | _, _, _, _, σMu, hσ, .mu φ =>
      congrArg (· + 1) (size_substBSVarMap_of_one (liftBSVarSubst σMu)
        (fun r i ↦ by cases i with
          | inEq => rfl
          | inCons j => exact (σMu r j).size_weakenBSVar.trans (hσ r j)) φ)

private theorem size_list_substBSVarMap_of_one {sig : Signature.{u}} :
    {ex mu₁ mu₂ xs : List sig.Sorts} →
      (σMu : ∀ r, In r mu₁ → Pattern sig ex mu₂ r) → (∀ r i, (σMu r i).size = 1) →
      (args : PatternList sig ex mu₁ xs) → (PatternList.substBSVarMap σMu args).size = args.size
  | _, _, _, _, _, _, .nil => by rfl
  | _, _, _, _, σMu, hσ, .cons φ φs =>
      congrArg₂ (· + ·) (size_substBSVarMap_of_one σMu hσ φ)
        (size_list_substBSVarMap_of_one σMu hσ φs)
end

section SubstBoundAPI
variable {sig : Signature.{u}} {s' s : sig.Sorts} {ex mu exPre exPost muPre muPost : List sig.Sorts}

@[simp] theorem Pattern.substBEVarAt_fevar (ψ : Pattern sig (exPre ++ exPost) mu s')
    (x : sig.EV s) : Pattern.substBEVarAt exPre ψ (.fevar x) = .fevar x := by rfl
@[simp] theorem Pattern.substBEVarAt_fsvar (ψ : Pattern sig (exPre ++ exPost) mu s')
    (X : sig.SV s) : Pattern.substBEVarAt exPre ψ (.fsvar X) = .fsvar X := by rfl
@[simp] theorem Pattern.substBEVarAt_bsvar (ψ : Pattern sig (exPre ++ exPost) mu s')
    (i : In s mu) : Pattern.substBEVarAt exPre ψ (.bsvar i) = .bsvar i := by rfl
@[simp] theorem Pattern.substBEVarAt_app (ψ : Pattern sig (exPre ++ exPost) mu s') (σ : sig.Symb)
    (args : PatternList sig (exPre ++ s' :: exPost) mu (sig.params σ)) :
    Pattern.substBEVarAt exPre ψ (.app σ args) =
      .app σ (PatternList.substBEVarAt exPre ψ args) := by rfl
@[simp] theorem Pattern.substBEVarAt_not (ψ : Pattern sig (exPre ++ exPost) mu s')
    (φ : Pattern sig (exPre ++ s' :: exPost) mu s) :
    Pattern.substBEVarAt exPre ψ φ.not = (Pattern.substBEVarAt exPre ψ φ).not := by rfl
@[simp] theorem Pattern.substBEVarAt_and (ψ : Pattern sig (exPre ++ exPost) mu s')
    (φ₁ φ₂ : Pattern sig (exPre ++ s' :: exPost) mu s) :
    Pattern.substBEVarAt exPre ψ (φ₁.and φ₂) =
      (Pattern.substBEVarAt exPre ψ φ₁).and (Pattern.substBEVarAt exPre ψ φ₂) := by rfl
@[simp] theorem Pattern.substBEVarAt_exists (ψ : Pattern sig (exPre ++ exPost) mu s')
    (t : sig.Sorts) (φ : Pattern sig (t :: (exPre ++ s' :: exPost)) mu s) :
    Pattern.substBEVarAt exPre ψ (.exists_ t φ) =
      .exists_ t (Pattern.substBEVarAt (t :: exPre) (ψ.weakenBEVar (s' := t)) φ) := by
  simp only [Pattern.substBEVarAt, Pattern.substBEVarMap, liftBEVarSubst_single]
@[simp] theorem Pattern.substBEVarAt_mu (ψ : Pattern sig (exPre ++ exPost) mu s')
    (φ : Pattern sig (exPre ++ s' :: exPost) (s :: mu) s) :
    Pattern.substBEVarAt exPre ψ φ.mu =
      (Pattern.substBEVarAt exPre (ψ.weakenBSVar (s' := s)) φ).mu := by
  simp only [Pattern.substBEVarAt, Pattern.substBEVarMap, weakenBSVar_singleBEVarSubst]
@[simp] theorem Pattern.substBEVar0_bevar_inEq (ψ : Pattern sig ex mu s') :
    Pattern.substBEVar0 ψ (.bevar (ex := s' :: ex) (mu := mu) .inEq) = ψ := by rfl
@[simp] theorem Pattern.substBEVar0_bevar_inCons (ψ : Pattern sig ex mu s') (i : In s ex) :
    Pattern.substBEVar0 ψ (.bevar (ex := s' :: ex) (mu := mu) (.inCons i)) = .bevar i := by rfl

@[simp] theorem Pattern.openBEVar_fevar (x : sig.EV s') (y : sig.EV s) :
    Pattern.openBEVar x (.fevar (ex := s' :: ex) (mu := mu) y) = .fevar y := by rfl
@[simp] theorem Pattern.openBEVar_fsvar (x : sig.EV s') (Y : sig.SV s) :
    Pattern.openBEVar x (.fsvar (ex := s' :: ex) (mu := mu) Y) = .fsvar Y := by rfl
@[simp] theorem Pattern.openBEVar_bevar_inEq (x : sig.EV s') :
    Pattern.openBEVar x (.bevar (ex := s' :: ex) (mu := mu) .inEq) = .fevar x := by rfl
@[simp] theorem Pattern.openBEVar_bevar_inCons (x : sig.EV s') (i : In s ex) :
    Pattern.openBEVar x (.bevar (ex := s' :: ex) (mu := mu) (.inCons i)) = .bevar i := by rfl
@[simp] theorem Pattern.openBEVar_bsvar (x : sig.EV s') (i : In s mu) :
    Pattern.openBEVar x (.bsvar (ex := s' :: ex) (mu := mu) i) = .bsvar i := by rfl
@[simp] theorem Pattern.openBEVar_app (x : sig.EV s') (σ : sig.Symb)
    (args : PatternList sig (s' :: ex) mu (sig.params σ)) :
    Pattern.openBEVar x (.app σ args) = .app σ (PatternList.substBEVarAt [] (.fevar x) args) := rfl
@[simp] theorem Pattern.openBEVar_not (x : sig.EV s') (φ : Pattern sig (s' :: ex) mu s) :
    Pattern.openBEVar x φ.not = (Pattern.openBEVar x φ).not := by rfl
@[simp] theorem Pattern.openBEVar_and (x : sig.EV s') (φ₁ φ₂ : Pattern sig (s' :: ex) mu s) :
    Pattern.openBEVar x (φ₁.and φ₂) = (Pattern.openBEVar x φ₁).and (Pattern.openBEVar x φ₂) := rfl
@[simp] theorem Pattern.openBEVar_exists (x : sig.EV s') (t : sig.Sorts)
    (φ : Pattern sig (t :: s' :: ex) mu s) :
    Pattern.openBEVar x (.exists_ t φ) =
      .exists_ t (Pattern.substBEVarAt [t] (.fevar x) φ) :=
  Pattern.substBEVarAt_exists (exPre := []) (.fevar x) t φ
@[simp] theorem Pattern.openBEVar_mu (x : sig.EV s') (φ : Pattern sig (s' :: ex) (s :: mu) s) :
    Pattern.openBEVar x φ.mu = (Pattern.openBEVar x φ).mu :=
  Pattern.substBEVarAt_mu (exPre := []) (.fevar x) φ

/-- Opening a bound element variable by a free element variable preserves structural pattern
size. -/
@[simp] theorem Pattern.size_openBEVar (x : sig.EV s') (φ : Pattern sig (s' :: ex) mu s) :
    (Pattern.openBEVar x φ).size = φ.size :=
  size_substBEVarMap_of_one _ (fun _ i ↦ by cases i <;> rfl) φ

@[simp] theorem Pattern.substBSVarAt_fevar (ψ : Pattern sig ex (muPre ++ muPost) s')
    (x : sig.EV s) : Pattern.substBSVarAt muPre ψ (.fevar x) = .fevar x := by rfl
@[simp] theorem Pattern.substBSVarAt_fsvar (ψ : Pattern sig ex (muPre ++ muPost) s')
    (X : sig.SV s) : Pattern.substBSVarAt muPre ψ (.fsvar X) = .fsvar X := by rfl
@[simp] theorem Pattern.substBSVarAt_bevar (ψ : Pattern sig ex (muPre ++ muPost) s')
    (i : In s ex) : Pattern.substBSVarAt muPre ψ (.bevar i) = .bevar i := by rfl
@[simp] theorem Pattern.substBSVarAt_app (ψ : Pattern sig ex (muPre ++ muPost) s') (σ : sig.Symb)
    (args : PatternList sig ex (muPre ++ s' :: muPost) (sig.params σ)) :
    Pattern.substBSVarAt muPre ψ (.app σ args) =
      .app σ (PatternList.substBSVarAt muPre ψ args) := by rfl
@[simp] theorem Pattern.substBSVarAt_not (ψ : Pattern sig ex (muPre ++ muPost) s')
    (φ : Pattern sig ex (muPre ++ s' :: muPost) s) :
    Pattern.substBSVarAt muPre ψ φ.not = (Pattern.substBSVarAt muPre ψ φ).not := by rfl
@[simp] theorem Pattern.substBSVarAt_and (ψ : Pattern sig ex (muPre ++ muPost) s')
    (φ₁ φ₂ : Pattern sig ex (muPre ++ s' :: muPost) s) :
    Pattern.substBSVarAt muPre ψ (φ₁.and φ₂) =
      (Pattern.substBSVarAt muPre ψ φ₁).and (Pattern.substBSVarAt muPre ψ φ₂) := by rfl
@[simp] theorem Pattern.substBSVarAt_exists (ψ : Pattern sig ex (muPre ++ muPost) s')
    (t : sig.Sorts) (φ : Pattern sig (t :: ex) (muPre ++ s' :: muPost) s) :
    Pattern.substBSVarAt muPre ψ (.exists_ t φ) =
      .exists_ t (Pattern.substBSVarAt muPre (ψ.weakenBEVar (s' := t)) φ) := by
  simp only [Pattern.substBSVarAt, Pattern.substBSVarMap, weakenBEVar_singleBSVarSubst]
@[simp] theorem Pattern.substBSVarAt_mu (ψ : Pattern sig ex (muPre ++ muPost) s')
    (φ : Pattern sig ex (s :: (muPre ++ s' :: muPost)) s) :
    Pattern.substBSVarAt muPre ψ φ.mu =
      (Pattern.substBSVarAt (s :: muPre) (ψ.weakenBSVar (s' := s)) φ).mu := by
  simp only [Pattern.substBSVarAt, Pattern.substBSVarMap, liftBSVarSubst_single]
@[simp] theorem Pattern.substBSVar0_bsvar_inEq (ψ : Pattern sig ex mu s') :
    Pattern.substBSVar0 ψ (.bsvar (ex := ex) (mu := s' :: mu) .inEq) = ψ := by rfl
@[simp] theorem Pattern.substBSVar0_bsvar_inCons (ψ : Pattern sig ex mu s') (i : In s mu) :
    Pattern.substBSVar0 ψ (.bsvar (ex := ex) (mu := s' :: mu) (.inCons i)) = .bsvar i := by rfl

@[simp] theorem Pattern.openBSVar_fevar (X : sig.SV s') (x : sig.EV s) :
    Pattern.openBSVar X (.fevar (ex := ex) (mu := s' :: mu) x) = .fevar x := by rfl
@[simp] theorem Pattern.openBSVar_fsvar (X : sig.SV s') (Y : sig.SV s) :
    Pattern.openBSVar X (.fsvar (ex := ex) (mu := s' :: mu) Y) = .fsvar Y := by rfl
@[simp] theorem Pattern.openBSVar_bevar (X : sig.SV s') (i : In s ex) :
    Pattern.openBSVar X (.bevar (ex := ex) (mu := s' :: mu) i) = .bevar i := by rfl
@[simp] theorem Pattern.openBSVar_bsvar_inEq (X : sig.SV s') :
    Pattern.openBSVar X (.bsvar (ex := ex) (mu := s' :: mu) .inEq) = .fsvar X := by rfl
@[simp] theorem Pattern.openBSVar_bsvar_inCons (X : sig.SV s') (i : In s mu) :
    Pattern.openBSVar X (.bsvar (ex := ex) (mu := s' :: mu) (.inCons i)) = .bsvar i := by rfl
@[simp] theorem Pattern.openBSVar_app (X : sig.SV s') (σ : sig.Symb)
    (args : PatternList sig ex (s' :: mu) (sig.params σ)) :
    Pattern.openBSVar X (.app σ args) = .app σ (PatternList.substBSVarAt [] (.fsvar X) args) := rfl
@[simp] theorem Pattern.openBSVar_not (X : sig.SV s') (φ : Pattern sig ex (s' :: mu) s) :
    Pattern.openBSVar X φ.not = (Pattern.openBSVar X φ).not := by rfl
@[simp] theorem Pattern.openBSVar_and (X : sig.SV s') (φ₁ φ₂ : Pattern sig ex (s' :: mu) s) :
    Pattern.openBSVar X (φ₁.and φ₂) = (Pattern.openBSVar X φ₁).and (Pattern.openBSVar X φ₂) := rfl
@[simp] theorem Pattern.openBSVar_exists (X : sig.SV s') (t : sig.Sorts)
    (φ : Pattern sig (t :: ex) (s' :: mu) s) :
    Pattern.openBSVar X (.exists_ t φ) = .exists_ t (Pattern.openBSVar X φ) :=
  Pattern.substBSVarAt_exists (muPre := []) (.fsvar X) t φ
@[simp] theorem Pattern.openBSVar_mu (X : sig.SV s') (φ : Pattern sig ex (s :: s' :: mu) s) :
    Pattern.openBSVar X φ.mu = (Pattern.substBSVarAt [s] (.fsvar X) φ).mu :=
  Pattern.substBSVarAt_mu (muPre := []) (.fsvar X) φ

/-- Opening a bound set variable by a free set variable preserves structural pattern size. -/
@[simp] theorem Pattern.size_openBSVar (X : sig.SV s') (φ : Pattern sig ex (s' :: mu) s) :
    (Pattern.openBSVar X φ).size = φ.size :=
  size_substBSVarMap_of_one _ (fun _ i ↦ by cases i <;> rfl) φ

end SubstBoundAPI

/-! ### Benchmark substitution and locally nameless pattern examples -/

/-- Substituting a pattern `ψ` for the outer dangling bound element variable `\bevar 0` in
`∃_s. (\bevar 0 ∧ \bevar 1)` shifts the target index to `\bevar 1` under the binder, leaves the
inner bound `\bevar 0` intact, and replaces `\bevar 1` by the weakened pattern `ψ.weakenBEVar`. -/
theorem substBEVar0_exists_bevar0_and_bevar1 {sig : Signature.{u}} {ex mu : List sig.Sorts}
    (s : sig.Sorts) (ψ : Pattern sig ex mu s) :
    Pattern.substBEVar0 ψ
      (.exists_ s (.and (.bevar (ex := s :: s :: ex) (mu := mu) .inEq)
        (.bevar (ex := s :: s :: ex) (mu := mu) (.inCons .inEq)))) =
      .exists_ s (.and (.bevar (ex := s :: ex) (mu := mu) .inEq) ψ.weakenBEVar) := by rfl

/-- Opening `\bevar 0` by `fevar x` in `∃_s. (\bevar 0 ∧ \bevar 1)` yields
`∃_s. (\bevar 0 ∧ fevar x)` literally without bound-index capture. -/
theorem openBEVar_exists_bevar0_and_bevar1 {sig : Signature.{u}} {ex mu : List sig.Sorts}
    (s : sig.Sorts) (x : sig.EV s) :
    Pattern.openBEVar x
      (.exists_ s (.and (.bevar (ex := s :: s :: ex) (mu := mu) .inEq)
        (.bevar (ex := s :: s :: ex) (mu := mu) (.inCons .inEq)))) =
      .exists_ s (.and (.bevar (ex := s :: ex) (mu := mu) .inEq) (.fevar x)) := by rfl

/-- Sort type for the arithmetic locally nameless benchmark signature (`nat` and `bool`). -/
inductive LnExampleSort : Type
  /-- Natural-number sort. -/
  | nat
  /-- Boolean sort. -/
  | bool
  deriving DecidableEq

/-- Symbol type for the arithmetic locally nameless benchmark signature (`isZero` and `plus`). -/
inductive LnExampleSymb : Type
  /-- Unary zero-test predicate symbol `nat → bool`. -/
  | isZero
  /-- Binary addition symbol `nat × nat → nat`. -/
  | plus
  deriving DecidableEq

/-- Concrete signature with sorts `nat`, `bool` and symbols `isZero : [nat] → bool` and
`plus : [nat, nat] → nat` used for the locally nameless benchmark pattern. -/
@[expose] def lnExampleSignature : Signature.{0} where
  Sorts := LnExampleSort
  EV _ := String
  SV _ := String
  Symb := LnExampleSymb
  params | .isZero => [.nat] | .plus => [.nat, .nat]
  ret | .isZero => .bool | .plus => .nat

/-- Open locally nameless subpattern
`isZero · ⟨∃_{nat}. plus · ⟨\bevar 0, \bevar 1⟩⟩` of sort `bool` in any environment
`(nat :: ex, mu)` containing a dangling outer element index of sort `nat`. -/
@[expose] def lnSumZeroSubpattern (ex mu : List lnExampleSignature.Sorts) :
    Pattern lnExampleSignature (LnExampleSort.nat :: ex) mu LnExampleSort.bool :=
  Pattern.mkApp (sig := lnExampleSignature) LnExampleSymb.isZero
    (.hcons (Pattern.exists_ LnExampleSort.nat
      (Pattern.mkApp (sig := lnExampleSignature) LnExampleSymb.plus
        (.hcons (.bevar .inEq) (.hcons (.bevar (.inCons .inEq)) .hnil)))) .hnil)

/-- Closed locally nameless pattern
`∃_{nat}. isZero · ⟨∃_{nat}. plus · ⟨\bevar 0, \bevar 1⟩⟩` expressing that there exist two
numbers whose sum is zero. -/
@[expose] def lnSumZeroPattern : Pattern lnExampleSignature [] [] LnExampleSort.bool :=
  Pattern.exists_ LnExampleSort.nat (lnSumZeroSubpattern [] [])

/-- The closed locally nameless benchmark pattern `lnSumZeroPattern` has no free element variables
of any sort. -/
@[simp] theorem fvEV_lnSumZeroPattern (s : lnExampleSignature.Sorts) :
    lnSumZeroPattern.fvEV s = ∅ := by
  ext y
  refine ⟨?_, False.elim⟩
  change y ∈ (∅ : Set String) ∪ ((∅ : Set String) ∪ ∅) ∪ ∅ → False
  rintro ((h | (h | h)) | h) <;> exact h

end Papers.arxiv_2609_34892
