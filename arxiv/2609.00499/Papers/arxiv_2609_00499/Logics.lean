module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatole Dahan, "Subgroup Accessibility in
   Group Order Logic", arXiv:2609.00499, https://arxiv.org/abs/2609.00499. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Perm.Subgroup
public import Mathlib.ModelTheory.Graph

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Typed Finite Relational Structures, Isomorphism-Invariant Logics, and Canonical Generating Sets

This module sets up the foundational typed finite-structure semantics and isomorphism-invariance
framework from Sections 2, 3, and 5 of Anatole Dahan, *Subgroup Accessibility in Group Order Logic*
(`arXiv:2609.00499`):

1. **Typed finite relational structures (`VarSort`, `TypedRelSig`, `TypedStructure`)**:
   domain elements (`.elem`, interpreted on `A`) and numerical elements (`.numb`, interpreted on
   `A^\le = {0, ..., |A|}`), tuple carriers `Tuple A w`, structure isomorphisms `TypedEquiv`,
   the automorphism subgroup `autSubgroup sig A ≤ Equiv.Perm A`, and canonical bridges from
   Mathlib's `FirstOrder.Language` (`[L.IsRelational]`) and `SimpleGraph`.
2. **Isomorphism-invariant logics (`TypedLogic`) and group-defining formulas**:
   permutation-graph predicate `IsPermGraph`, parameterized generating sets `definedPermSet`,
   generated group `groupSpan`, and ordered generating sets `DefinesOrderedGenSet`.
3. **General isomorphism-invariance bounds**:
   - `lem_canonical_generating_set`: repaired polynomial size bound `|S| ≤ |A|^k` and conjugation
     closure `S^τ = S` (`limits.tex:12-24`; strict `<` in `limits.tex:17` fails at equality).
   - `lem_ordered_centralises`: any automorphism `τ ∈ Aut(A)` induces `τ^*` centralizing
     `⟨φ⟩` whenever the parameters are purely numerical (`ColouredAut.tex:134-142`).

## Source correspondence

- `prelim.tex:3-50`: typed signatures, numerical domain `oA`, `f*`, isomorphisms.
- `prelim.tex:65-87`: permutation graphs, generating sets `⟨φ⟩_{p.s.t}(A)`.
- `limits.tex:12-24` (`lem:canonical_generating_set`):
  `lem_canonical_generating_set` (note `limits.tex:17` writes strict `<`; the sharp bound is
  `|S| ≤ |A|^k`, with counterexample proved in `Limits.lean`).
- `SubgroupComputation.tex:14-19` (`def:ordered_generating_set`):
  `DefinesOrderedGenSet`.
- `ColouredAut.tex:134-142` (`lem:ordered_centralises`):
  `lem_ordered_centralises`.
-/

public section

namespace Papers.arxiv_2609_00499

universe u u' u'' v s

/-! ### Variable Sorts, Tuples, and Typed Finite Structures -/

/-- Variable sort distinguishing domain elements (`.elem`) from numerical elements (`.numb`). -/
inductive VarSort : Type
  | elem
  | numb
  deriving DecidableEq, Repr

/-- Carrier of sort `s` over a finite domain `A`: `A` for `.elem` and a universe-lifted copy of
`Fin (|A| + 1)` (`{0, ..., |A|}`) for `.numb`. -/
@[expose] def SortVal (A : Type u) [Fintype A] : VarSort → Type u
  | .elem => A
  | .numb => ULift.{u} (Fin (Fintype.card A + 1))

/-- Embed a canonical numerical value `k : Fin (|A| + 1)` into `SortVal A .numb`. -/
@[expose] def mkNumb {A : Type u} [Fintype A] (k : Fin (Fintype.card A + 1)) : SortVal A .numb :=
  ULift.up k

/-- Extract the canonical `Fin (|A| + 1)` value from `SortVal A .numb`. -/
@[expose] def numbFin {A : Type u} [Fintype A] (x : SortVal A .numb) : Fin (Fintype.card A + 1) :=
  ULift.down x

lemma mkNumb_def {A : Type u} [Fintype A] (k : Fin (Fintype.card A + 1)) :
    mkNumb (A := A) k = ULift.up k := by rfl

lemma numbFin_def {A : Type u} [Fintype A] (x : SortVal A .numb) :
    numbFin x = ULift.down x := by rfl

@[simp] lemma numbFin_mkNumb {A : Type u} [Fintype A] (k : Fin (Fintype.card A + 1)) :
    numbFin (mkNumb (A := A) k) = k := by rfl

@[simp] lemma mkNumb_numbFin {A : Type u} [Fintype A] (x : SortVal A .numb) :
    mkNumb (A := A) (numbFin x) = x := by rfl

lemma mkNumb_injective {A : Type u} [Fintype A] :
    Function.Injective (mkNumb (A := A)) := fun _ _ h ↦ ULift.up.inj h

lemma numbFin_injective {A : Type u} [Fintype A] :
    Function.Injective (numbFin (A := A)) := fun _ _ h ↦ ULift.down_injective h

instance instFintypeSortVal (A : Type u) [Fintype A] (s : VarSort) :
    Fintype (SortVal A s) := by
  cases s with
  | elem => exact inferInstanceAs (Fintype A)
  | numb => exact inferInstanceAs (Fintype (ULift.{u} (Fin (Fintype.card A + 1))))

instance instDecidableEqSortVal (A : Type u) [Fintype A] [DecidableEq A] (s : VarSort) :
    DecidableEq (SortVal A s) := by
  cases s with
  | elem => exact inferInstanceAs (DecidableEq A)
  | numb => exact inferInstanceAs (DecidableEq (ULift.{u} (Fin (Fintype.card A + 1))))

/-- Equivalence between `SortVal A s` and `SortVal B s` induced by a domain bijection `f : A ≃ B`
(denoted `f^*` coordinatewise in `prelim.tex:47-50`), fixing numerical indices. -/
@[expose] def mapSortVal {A : Type u} {B : Type u'} [Fintype A] [Fintype B] (f : A ≃ B) :
    ∀ s : VarSort, SortVal A s ≃ SortVal B s
  | .elem => f
  | .numb =>
    Equiv.ulift.trans
      ((finCongr (congrArg (· + 1) (Fintype.card_congr f))).trans Equiv.ulift.symm)

@[simp] lemma mapSortVal_elem {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    (f : A ≃ B) (a : A) : mapSortVal f .elem a = f a := by rfl

@[simp] lemma numbFin_mapSortVal {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    (f : A ≃ B) (x : SortVal A .numb) :
    (numbFin (mapSortVal f .numb x)).val = (numbFin x).val := by rfl

@[simp] lemma mapSortVal_refl_numb {A : Type u} [Fintype A] (x : SortVal A .numb) :
    mapSortVal (Equiv.refl A) .numb x = x := by
  apply numbFin_injective
  ext
  simp

/-- Typed tuple space `A^w` for a word `w : List VarSort` (`prelim.tex:39`). -/
@[expose] def Tuple (A : Type u) [Fintype A] (w : List VarSort) : Type u :=
  ∀ i : Fin w.length, SortVal A (w[i])

@[ext] lemma tuple_ext {A : Type u} [Fintype A] {w : List VarSort} {x y : Tuple A w}
    (h : ∀ i, x i = y i) : x = y :=
  funext h

instance instFintypeTuple (A : Type u) [Fintype A] (w : List VarSort) :
    Fintype (Tuple A w) :=
  inferInstanceAs (Fintype (∀ i : Fin w.length, SortVal A (w[i])))

instance instDecidableEqTuple (A : Type u) [Fintype A] [DecidableEq A] (w : List VarSort) :
    DecidableEq (Tuple A w) :=
  inferInstanceAs (DecidableEq (∀ i : Fin w.length, SortVal A (w[i])))

/-- The unique empty tuple of type `[]`. -/
@[expose] def nilTuple {A : Type u} [Fintype A] : Tuple A [] := fun i ↦ i.elim0

lemma tuple_nil_subsingleton {A : Type u} [Fintype A] (x y : Tuple A []) : x = y := by
  ext i; exact i.elim0

private lemma cast_congr_eq {α β γ : Type u} {a : α} {c : γ}
    (h₁ : α = β) (h₂ : β = γ) (hac : HEq a c) :
    cast h₂ (cast h₁ a) = c := by
  subst h₁; subst h₂; cases hac; rfl

private lemma cast_tuple_congr {A : Type u} [Fintype A] {w : List VarSort} {β : Type u}
    (x : Tuple A w) {j i : Fin w.length} {h₁ : SortVal A (w[j]) = β} {h₂ : β = SortVal A (w[i])}
    (hji : j.val = i.val) :
    cast h₂ (cast h₁ (x j)) = x i := by
  have hj : j = i := Fin.ext hji
  subst hj; subst h₁; rfl

/-- Equivalence between pure-element tuples `Tuple A (List.replicate k .elem)` and
`Fin k → A`. -/
@[expose] def tupleReplicateElemEquiv (A : Type u) [Fintype A] (k : ℕ) :
    Tuple A (List.replicate k .elem) ≃ (Fin k → A) where
  toFun t i :=
    have hlt : i.val < (List.replicate k VarSort.elem).length := by simp
    cast (congrArg (SortVal A) (List.getElem_replicate (h := hlt))) (t ⟨i.val, hlt⟩)
  invFun f i :=
    have heq : VarSort.elem = (List.replicate k VarSort.elem)[i] :=
      (List.getElem_replicate (h := i.isLt)).symm
    cast (congrArg (SortVal A) heq) (f ⟨i.val, by simpa using i.isLt⟩)
  left_inv t := by
    ext i
    dsimp only
    exact cast_tuple_congr t rfl
  right_inv f := by
    funext i
    dsimp only
    exact cast_congr_eq _ _ HEq.rfl

/-- Equivalence between pure-numerical tuples `Tuple A (List.replicate k .numb)` and
`Fin k → Fin (|A| + 1)`. -/
@[expose] def tupleReplicateNumbEquiv (A : Type u) [Fintype A] (k : ℕ) :
    Tuple A (List.replicate k .numb) ≃ (Fin k → Fin (Fintype.card A + 1)) where
  toFun t i :=
    have hlt : i.val < (List.replicate k VarSort.numb).length := by simp
    numbFin (cast (congrArg (SortVal A) (List.getElem_replicate (h := hlt))) (t ⟨i.val, hlt⟩))
  invFun f i :=
    have heq : VarSort.numb = (List.replicate k VarSort.numb)[i] :=
      (List.getElem_replicate (h := i.isLt)).symm
    cast (congrArg (SortVal A) heq) (mkNumb (A := A) (f ⟨i.val, by simpa using i.isLt⟩))
  left_inv t := by
    ext i
    dsimp only
    rw [mkNumb_numbFin]
    exact cast_tuple_congr t rfl
  right_inv f := by
    funext i
    dsimp only
    refine (congrArg numbFin (cast_congr_eq _ _ HEq.rfl)).trans (numbFin_mkNumb (f i))

lemma tupleReplicateNumbEquiv_apply (A : Type u) [Fintype A] (k : ℕ)
    (t : Tuple A (List.replicate k .numb)) (i : Fin k) :
    tupleReplicateNumbEquiv A k t i =
      numbFin (cast (congrArg (SortVal A) (List.getElem_replicate (h := by simp)))
        (t ⟨i.val, by simp⟩)) := by rfl

/-- Concatenate two tuples of typewords `w₁` and `w₂` into `Tuple A (w₁ ++ w₂)`. -/
@[expose] def appendTuple {A : Type u} [Fintype A] {w₁ w₂ : List VarSort}
    (x₁ : Tuple A w₁) (x₂ : Tuple A w₂) : Tuple A (w₁ ++ w₂) :=
  fun i ↦
    if h : i.val < w₁.length then
      cast (congrArg (SortVal A) (List.getElem_append_left h).symm) (x₁ ⟨i.val, h⟩)
    else
      have hi : i.val < w₁.length + w₂.length := by simpa [List.length_append] using i.isLt
      have hle : w₁.length ≤ i.val := Nat.le_of_not_lt h
      have hlt : i.val - w₁.length < w₂.length := by omega
      cast (congrArg (SortVal A) (List.getElem_append_right hle).symm)
        (x₂ ⟨i.val - w₁.length, hlt⟩)

/-- Project the prefix `Tuple A w₁` from `Tuple A (w₁ ++ w₂)`. -/
@[expose] def splitTupleLeft {A : Type u} [Fintype A] {w₁ w₂ : List VarSort}
    (x : Tuple A (w₁ ++ w₂)) : Tuple A w₁ :=
  fun i ↦
    have hlt : i.val < (w₁ ++ w₂).length := by rw [List.length_append]; omega
    cast (congrArg (SortVal A) (List.getElem_append_left i.isLt)) (x ⟨i.val, hlt⟩)

/-- Project the suffix `Tuple A w₂` from `Tuple A (w₁ ++ w₂)`. -/
@[expose] def splitTupleRight {A : Type u} [Fintype A] {w₁ w₂ : List VarSort}
    (x : Tuple A (w₁ ++ w₂)) : Tuple A w₂ :=
  fun i ↦
    have hlt : w₁.length + i.val < (w₁ ++ w₂).length := by rw [List.length_append]; omega
    have hge : w₁.length ≤ w₁.length + i.val := Nat.le_add_right _ _
    have heq : (w₁ ++ w₂)[w₁.length + i.val]'hlt = w₂[i] := by
      simp [List.getElem_append_right hge]
    cast (congrArg (SortVal A) heq) (x ⟨w₁.length + i.val, hlt⟩)

@[simp] lemma splitTupleLeft_appendTuple {A : Type u} [Fintype A] {w₁ w₂ : List VarSort}
    (x₁ : Tuple A w₁) (x₂ : Tuple A w₂) :
    splitTupleLeft (appendTuple x₁ x₂) = x₁ := by
  ext i
  simp only [splitTupleLeft, appendTuple, i.isLt, ↓reduceDIte]
  exact cast_tuple_congr x₁ rfl

@[simp] lemma splitTupleRight_appendTuple {A : Type u} [Fintype A] {w₁ w₂ : List VarSort}
    (x₁ : Tuple A w₁) (x₂ : Tuple A w₂) :
    splitTupleRight (appendTuple x₁ x₂) = x₂ := by
  ext i
  have hn : ¬ (w₁.length + i.val < w₁.length) := by omega
  simp only [splitTupleRight, appendTuple, hn, ↓reduceDIte]
  exact cast_tuple_congr x₂ (Nat.add_sub_cancel_left _ _)

@[simp] lemma appendTuple_splitTuple {A : Type u} [Fintype A] {w₁ w₂ : List VarSort}
    (x : Tuple A (w₁ ++ w₂)) :
    appendTuple (splitTupleLeft x) (splitTupleRight x) = x := by
  ext i
  simp only [appendTuple, splitTupleLeft, splitTupleRight]
  split_ifs with h
  · exact cast_tuple_congr x rfl
  · exact cast_tuple_congr x (Nat.add_sub_of_le (Nat.le_of_not_lt h))

/-- Canonical equivalence `Tuple A (w₁ ++ w₂) ≃ Tuple A w₁ × Tuple A w₂`. -/
@[expose] def tupleAppendEquiv (A : Type u) [Fintype A] (w₁ w₂ : List VarSort) :
    Tuple A (w₁ ++ w₂) ≃ Tuple A w₁ × Tuple A w₂ where
  toFun x := (splitTupleLeft x, splitTupleRight x)
  invFun p := appendTuple p.1 p.2
  left_inv := appendTuple_splitTuple
  right_inv p := by simp

lemma card_tuple_replicate_elem (A : Type u) [Fintype A] (k : ℕ) :
    Fintype.card (Tuple A (List.replicate k .elem)) = (Fintype.card A) ^ k := by
  simp [Fintype.card_congr (tupleReplicateElemEquiv A k)]

lemma card_tuple_replicate_numb (A : Type u) [Fintype A] (k : ℕ) :
    Fintype.card (Tuple A (List.replicate k .numb)) = (Fintype.card A + 1) ^ k := by
  simp [Fintype.card_congr (tupleReplicateNumbEquiv A k)]

/-- Action `f^*` of a bijection `f : A ≃ B` on typed tuples `Tuple A w ≃ Tuple B w`. -/
@[expose] def mapTuple {A : Type u} {B : Type u'} [Fintype A] [Fintype B] {w : List VarSort}
    (f : A ≃ B) : Tuple A w ≃ Tuple B w where
  toFun x i := mapSortVal f (w[i]) (x i)
  invFun y i := (mapSortVal f (w[i])).symm (y i)
  left_inv x := funext fun i ↦ (mapSortVal f (w[i])).symm_apply_apply (x i)
  right_inv y := funext fun i ↦ (mapSortVal f (w[i])).apply_symm_apply (y i)

@[simp] lemma mapTuple_apply {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    {w : List VarSort} (f : A ≃ B) (x : Tuple A w) (i : Fin w.length) :
    mapTuple f x i = mapSortVal f (w[i]) (x i) := by rfl

private lemma mapSortVal_refl {A : Type u} [Fintype A] (s : VarSort) (x : SortVal A s) :
    mapSortVal (Equiv.refl A) s x = x := by
  cases s with
  | elem => rfl
  | numb => exact mapSortVal_refl_numb x

@[simp] lemma mapTuple_refl {A : Type u} [Fintype A] {w : List VarSort} (x : Tuple A w) :
    mapTuple (Equiv.refl A) x = x := by
  ext i
  exact mapSortVal_refl (w[i]) (x i)

private lemma mapSortVal_trans {A : Type u} {B : Type u'} {C : Type u''}
    [Fintype A] [Fintype B] [Fintype C] (f : A ≃ B) (g : B ≃ C) (s : VarSort) (x : SortVal A s) :
    mapSortVal (f.trans g) s x = mapSortVal g s (mapSortVal f s x) := by
  cases s with
  | elem => rfl
  | numb =>
    apply numbFin_injective
    ext
    rfl

lemma mapTuple_trans {A : Type u} {B : Type u'} {C : Type u''} [Fintype A] [Fintype B]
    [Fintype C] {w : List VarSort} (f : A ≃ B) (g : B ≃ C) (x : Tuple A w) :
    mapTuple (f.trans g) x = mapTuple g (mapTuple f x) := by
  ext i
  simp only [mapTuple_apply]
  exact mapSortVal_trans f g (w[i]) (x i)

private lemma mapSortVal_cast {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    (f : A ≃ B) {s t : VarSort} (h : s = t) (x : SortVal A s) :
    mapSortVal f t (cast (congrArg (SortVal A) h) x) =
      cast (congrArg (SortVal B) h) (mapSortVal f s x) := by
  subst h; rfl

lemma mapTuple_append {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    {w₁ w₂ : List VarSort} (f : A ≃ B) (x₁ : Tuple A w₁) (x₂ : Tuple A w₂) :
    mapTuple f (appendTuple x₁ x₂) = appendTuple (mapTuple f x₁) (mapTuple f x₂) := by
  ext i
  simp only [mapTuple_apply, appendTuple]
  split_ifs with h
  · exact mapSortVal_cast f (List.getElem_append_left h).symm (x₁ ⟨i.val, h⟩)
  · have hle : w₁.length ≤ i.val := Nat.le_of_not_lt h
    have hi : i.val < w₁.length + w₂.length := by
      have h0 := i.isLt; simp only [List.length_append] at h0; exact h0
    exact mapSortVal_cast f (List.getElem_append_right hle).symm
      (x₂ ⟨i.val - w₁.length, by omega⟩)

lemma mapTuple_replicate_numb_self {A : Type u} [Fintype A] {k : ℕ}
    (τ : Equiv.Perm A) (μ : Tuple A (List.replicate k .numb)) :
    mapTuple τ μ = μ := by
  ext i
  have h : (List.replicate k VarSort.numb)[i] = .numb := by simp
  have h1 : ∀ (s : VarSort) (hs : s = .numb) (x : SortVal A s), mapSortVal τ s x = x := by
    intro s hs x; subst hs; exact mapSortVal_refl_numb x
  exact h1 _ h (μ i)

/-- Group homomorphism `τ ↦ τ^*` sending a permutation of `A` to the induced permutation of
`Tuple A w` (`ColouredAut.tex:133`). -/
@[expose] def mapTupleHom (w : List VarSort) (A : Type u) [Fintype A] :
    Equiv.Perm A →* Equiv.Perm (Tuple A w) where
  toFun τ := mapTuple τ
  map_one' := Equiv.ext fun x ↦ mapTuple_refl x
  map_mul' τ₁ τ₂ := Equiv.ext fun x ↦ by
    change mapTuple (τ₂.trans τ₁) x = mapTuple τ₁ (mapTuple τ₂ x)
    exact mapTuple_trans τ₂ τ₁ x

@[simp] lemma mapTupleHom_apply {w : List VarSort} {A : Type u} [Fintype A]
    (τ : Equiv.Perm A) (x : Tuple A w) :
    mapTupleHom w A τ x = mapTuple τ x := by rfl

private lemma mapSortVal_symm {A : Type u} [Fintype A] (τ : Equiv.Perm A) (s : VarSort)
    (x : SortVal A s) : (mapSortVal τ s).symm x = mapSortVal τ⁻¹ s x := by
  cases s with
  | elem => rfl
  | numb =>
    apply numbFin_injective
    ext
    rfl

lemma mapTuple_symm_eq_inv {A : Type u} [Fintype A] {w : List VarSort}
    (τ : Equiv.Perm A) (x : Tuple A w) :
    (mapTuple τ).symm x = mapTuple τ⁻¹ x := by
  ext i
  exact mapSortVal_symm τ (w[i]) (x i)

/-- A typed relational signature specifies relation symbols at each sort profile `w`. -/
structure TypedRelSig where
  /-- Relation symbols of sort profile `w : List VarSort`. -/
  Rel : List VarSort → Type v

/-- Finite typed relational `sig`-structure on a finite carrier `A`. -/
class TypedStructure (sig : TypedRelSig.{v}) (A : Type u) [Fintype A] where
  /-- Extension `R^A ⊆ Tuple A w` of each relation symbol `R : sig.Rel w`. -/
  relSet : ∀ {w : List VarSort}, sig.Rel w → Set (Tuple A w)

/-- Predicate view `R^A(xs)` of `TypedStructure.relSet R`. -/
@[expose] def TypedStructure.interp {sig : TypedRelSig.{v}} {A : Type u} [Fintype A]
    [TypedStructure sig A] {w : List VarSort} (R : sig.Rel w) (xs : Tuple A w) : Prop :=
  xs ∈ TypedStructure.relSet R

/-- Isomorphism between two finite `sig`-structures (`prelim.tex:45-50`). -/
structure TypedEquiv (sig : TypedRelSig.{v}) (A : Type u) (B : Type u')
    [Fintype A] [Fintype B] [TypedStructure sig A] [TypedStructure sig B] where
  /-- Underlying bijection on domain elements. -/
  toEquiv : A ≃ B
  /-- Preservation and reflection of every relation under `toEquiv^*`. -/
  map_rel : ∀ {w : List VarSort} (R : sig.Rel w) (xs : Tuple A w),
    TypedStructure.interp R (mapTuple toEquiv xs) ↔ TypedStructure.interp R xs

/-- Identity isomorphism on a typed structure. -/
@[expose] def TypedEquiv.refl (sig : TypedRelSig.{v}) (A : Type u)
    [Fintype A] [TypedStructure sig A] :
    TypedEquiv sig A A where
  toEquiv := Equiv.refl A
  map_rel _ _ := by rw [mapTuple_refl]

/-- Inverse of a typed-structure isomorphism. -/
@[expose] def TypedEquiv.symm {sig : TypedRelSig.{v}} {A : Type u} {B : Type u'}
    [Fintype A] [Fintype B] [TypedStructure sig A] [TypedStructure sig B]
    (e : TypedEquiv sig A B) : TypedEquiv sig B A where
  toEquiv := e.toEquiv.symm
  map_rel R ys := by
    have h := (e.map_rel R (mapTuple e.toEquiv.symm ys)).symm
    have heq : mapTuple e.toEquiv (mapTuple e.toEquiv.symm ys) = ys := by
      rw [← mapTuple_trans]; simp
    simpa [heq] using h

/-- Automorphism group `Aut(A) ≤ Sym(A)` of a finite `sig`-structure `A`. -/
def autSubgroup (sig : TypedRelSig.{v}) (A : Type u)
    [Fintype A] [TypedStructure sig A] :
    Subgroup (Equiv.Perm A) where
  carrier := {τ | ∀ {w : List VarSort} (R : sig.Rel w) (xs : Tuple A w),
    TypedStructure.interp R (mapTuple τ xs) ↔ TypedStructure.interp R xs}
  mul_mem' {τ₁ τ₂} h₁ h₂ {w} R xs := by
    change TypedStructure.interp R (mapTuple (τ₂.trans τ₁) xs) ↔ TypedStructure.interp R xs
    rw [mapTuple_trans, h₁, h₂]
  one_mem' {w} R xs := by
    change TypedStructure.interp R (mapTuple (Equiv.refl A) xs) ↔ TypedStructure.interp R xs
    rw [mapTuple_refl]
  inv_mem' {τ} h {w} R xs := by
    have h1 := (h R (mapTuple τ⁻¹ xs)).symm
    have heq : mapTuple τ (mapTuple τ⁻¹ xs) = xs := by
      rw [← mapTuple_trans]
      have htr : τ⁻¹.trans τ = Equiv.refl A := by ext x; simp
      rw [htr, mapTuple_refl]
    simpa [heq] using h1

lemma mem_autSubgroup_iff {sig : TypedRelSig.{v}} {A : Type u} [Fintype A]
    [TypedStructure sig A] {τ : Equiv.Perm A} :
    τ ∈ autSubgroup sig A ↔
      ∀ {w : List VarSort} (R : sig.Rel w) (xs : Tuple A w),
        TypedStructure.interp R (mapTuple τ xs) ↔ TypedStructure.interp R xs := by
  rfl

/-- View an automorphism `τ ∈ autSubgroup sig A` as a `TypedEquiv sig A A`. -/
@[expose]
def autToTypedEquiv {sig : TypedRelSig.{v}} {A : Type u}
    [Fintype A] [TypedStructure sig A]
    (τ : autSubgroup sig A) : TypedEquiv sig A A where
  toEquiv := τ.1
  map_rel R xs := (mem_autSubgroup_iff.mp τ.2) R xs

/-! ### Bridges from Mathlib Relational Languages and Graphs -/

/-- Convert a first-order language `L` into a pure-element `TypedRelSig`. -/
@[expose] def typedSigOfFOLanguage (L : FirstOrder.Language.{0, v}) : TypedRelSig.{v} where
  Rel w := Σ' (k : ℕ), PLift (w = List.replicate k .elem) × L.Relations k

/-- View a finite `L`-structure `A` as a `TypedStructure (typedSigOfFOLanguage L) A`. -/
@[instance_reducible]
def typedStructOfFOLanguage {L : FirstOrder.Language.{0, v}} (A : Type u)
    [Fintype A] [L.Structure A] :
    TypedStructure (typedSigOfFOLanguage L) A where
  relSet {w} R := {xs | match w, R with
    | _, ⟨k, hw, R⟩ =>
      FirstOrder.Language.Structure.RelMap R
        (tupleReplicateElemEquiv A k (cast (congrArg (Tuple A) hw.down) xs))}

/-- Naturality of `tupleReplicateElemEquiv` with respect to `mapTuple`. -/
lemma tupleReplicateElemEquiv_mapTuple {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    {k : ℕ} (f : A ≃ B) (x : Tuple A (List.replicate k .elem)) (i : Fin k) :
    tupleReplicateElemEquiv B k (mapTuple f x) i = f (tupleReplicateElemEquiv A k x i) := by
  simp only [tupleReplicateElemEquiv, mapTuple]
  have hlt : i.val < (List.replicate k VarSort.elem).length := by simp
  exact (mapSortVal_cast f (List.getElem_replicate (h := hlt)) (x ⟨i.val, hlt⟩)).symm

/-- Action of `mapTuple` on `(tupleReplicateElemEquiv A k).symm v`. -/
lemma mapTuple_tupleReplicateElemEquiv_symm {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    {k : ℕ} (f : A ≃ B) (v : Fin k → A) :
    mapTuple f ((tupleReplicateElemEquiv A k).symm v) =
      (tupleReplicateElemEquiv B k).symm (f ∘ v) := by
  apply (tupleReplicateElemEquiv B k).injective
  funext i
  rw [tupleReplicateElemEquiv_mapTuple, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- The graph signature `{E}` with a single binary relation symbol `adj` of type `[elem, elem]`. -/
@[expose] def graphSig : TypedRelSig.{0} where
  Rel w := PLift (w = [.elem, .elem])

/-- View a `SimpleGraph A` as a `TypedStructure graphSig A`. -/
@[instance_reducible]
def typedStructOfGraph {A : Type u} [Fintype A] (G : SimpleGraph A) :
    TypedStructure graphSig A where
  relSet {w} R := {xs | match w, R with
    | _, ⟨hw⟩ =>
      let p := tupleReplicateElemEquiv A 2 (cast (congrArg (Tuple A) hw) xs)
      G.Adj (p 0) (p 1)}

lemma mem_autSubgroup_graph_iff {A : Type u} [Fintype A] (G : SimpleGraph A)
    (τ : Equiv.Perm A) :
    τ ∈ @autSubgroup graphSig A _ (typedStructOfGraph G) ↔
      ∀ x y : A, G.Adj (τ x) (τ y) ↔ G.Adj x y := by
  constructor
  · intro h x y
    have hrel := (@mem_autSubgroup_iff graphSig A _ (typedStructOfGraph G) τ).mp h
      (⟨rfl⟩ : graphSig.Rel [.elem, .elem]) ((tupleReplicateElemEquiv A 2).symm ![x, y])
    have heq : mapTuple τ ((tupleReplicateElemEquiv A 2).symm ![x, y]) =
        (tupleReplicateElemEquiv A 2).symm ![τ x, τ y] := by
      rw [mapTuple_tupleReplicateElemEquiv_symm]
      congr 1
      funext j
      match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    have hmap : ∀ z w : A,
        @TypedStructure.interp graphSig A _ (typedStructOfGraph G) [.elem, .elem]
          ⟨rfl⟩ ((tupleReplicateElemEquiv A 2).symm ![z, w]) ↔ G.Adj z w := by
      intro z w
      change G.Adj (tupleReplicateElemEquiv A 2 ((tupleReplicateElemEquiv A 2).symm ![z, w]) 0)
          (tupleReplicateElemEquiv A 2 ((tupleReplicateElemEquiv A 2).symm ![z, w]) 1) ↔
        G.Adj z w
      rw [(tupleReplicateElemEquiv A 2).apply_symm_apply ![z, w]]
      rfl
    rw [heq, hmap, hmap] at hrel
    exact hrel
  · intro h
    rw [@mem_autSubgroup_iff graphSig A _ (typedStructOfGraph G) τ]
    intro w R xs
    rcases R with ⟨hw⟩
    subst hw
    have hmap := tupleReplicateElemEquiv_mapTuple (k := 2) τ xs
    change G.Adj (tupleReplicateElemEquiv A 2 (mapTuple τ xs) 0)
        (tupleReplicateElemEquiv A 2 (mapTuple τ xs) 1) ↔
      G.Adj (tupleReplicateElemEquiv A 2 xs 0) (tupleReplicateElemEquiv A 2 xs 1)
    rw [hmap 0, hmap 1]
    exact h _ _

/-! ### Abstract Isomorphism-Invariant Typed Logics and Permutation Generation -/

/-- Abstract isomorphism-invariant logic over typed finite relational structures
(`prelim.tex:11, 63`). -/
structure TypedLogic.{v₁, u₁, s₁} where
  /-- Syntax type of formulas over signature `sig` with free-variable sort profile `w`. -/
  Formula : TypedRelSig.{v₁} → List VarSort → Type s₁
  /-- Satisfaction set `realizeSet A φ = {xs | (A, xs) ⊨ φ}`. -/
  realizeSet : ∀ {sig : TypedRelSig.{v₁}} {w : List VarSort} (A : Type u₁)
    [Fintype A] [TypedStructure sig A], Formula sig w → Set (Tuple A w)
  /-- Isomorphism invariance: every structure isomorphism `e : A ≃_sig B` preserves truth. -/
  realize_equiv : ∀ {sig : TypedRelSig.{v₁}} {w : List VarSort}
    {A B : Type u₁} [Fintype A] [Fintype B] [TypedStructure sig A] [TypedStructure sig B]
    (e : TypedEquiv sig A B) (φ : Formula sig w) (xs : Tuple A w),
    mapTuple e.toEquiv xs ∈ realizeSet B φ ↔ xs ∈ realizeSet A φ

/-- Satisfaction predicate `ℒ.Realize A φ xs` (`(A, xs) ⊨ φ`). -/
@[expose] def TypedLogic.Realize (ℒ : TypedLogic.{v, u, s}) {sig : TypedRelSig.{v}}
    {w : List VarSort} (A : Type u) [Fintype A] [TypedStructure sig A]
    (φ : ℒ.Formula sig w) (xs : Tuple A w) : Prop :=
  xs ∈ ℒ.realizeSet A φ

/-- Predicate stating that a binary relation `R` on `Tuple A wt` equals `graph(σ)`
(`prelim.tex:78-81`). -/
@[expose] def IsPermGraph {A : Type u} [Fintype A] {wt : List VarSort}
    (R : Tuple A (wt ++ wt) → Prop) (σ : Equiv.Perm (Tuple A wt)) : Prop :=
  ∀ s t : Tuple A wt, R (appendTuple s t) ↔ σ s = t

lemma isPermGraph_def {A : Type u} [Fintype A] {wt : List VarSort}
    (R : Tuple A (wt ++ wt) → Prop) (σ : Equiv.Perm (Tuple A wt)) :
    IsPermGraph R σ = ∀ s t : Tuple A wt, R (appendTuple s t) ↔ σ s = t := by rfl

lemma isPermGraph_unique {A : Type u} [Fintype A] {wt : List VarSort}
    {R : Tuple A (wt ++ wt) → Prop} {σ₁ σ₂ : Equiv.Perm (Tuple A wt)}
    (h₁ : IsPermGraph R σ₁) (h₂ : IsPermGraph R σ₂) : σ₁ = σ₂ := by
  apply Equiv.ext
  intro s
  exact ((h₂ s (σ₁ s)).mp ((h₁ s (σ₁ s)).mpr rfl)).symm

lemma isPermGraph_conj {A : Type u} [Fintype A] {wt : List VarSort}
    {R : Tuple A (wt ++ wt) → Prop} {σ : Equiv.Perm (Tuple A wt)}
    (τ : Equiv.Perm A) (h : IsPermGraph R σ) :
    IsPermGraph (fun st ↦ R (mapTuple τ⁻¹ st))
      (mapTupleHom wt A τ * σ * (mapTupleHom wt A τ)⁻¹) := by
  intro s t
  have h1 : mapTuple τ⁻¹ (appendTuple s t) = appendTuple (mapTuple τ⁻¹ s) (mapTuple τ⁻¹ t) :=
    mapTuple_append τ⁻¹ s t
  dsimp only
  rw [h1, h (mapTuple τ⁻¹ s) (mapTuple τ⁻¹ t)]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, ← map_inv, mapTupleHom_apply]
  change σ (mapTuple τ⁻¹ s) = mapTuple τ⁻¹ t ↔
    mapTuple τ (σ (mapTuple τ⁻¹ s)) = t
  constructor
  · intro heq
    rw [heq, ← mapTuple_trans]
    have htr : τ⁻¹.trans τ = Equiv.refl A := by ext x; simp
    rw [htr, mapTuple_refl]
  · intro heq
    have := congrArg (mapTuple τ⁻¹) heq
    rw [← mapTuple_trans] at this
    have htr : τ.trans τ⁻¹ = Equiv.refl A := by ext x; simp
    simpa [htr, mapTuple_refl] using this

/-- The set of permutations `S ⊆ Sym(A^wt)` defined by evaluating relation `R(p, s, t)` over
parameter tuples `p : Tuple A wp` (`prelim.tex:83-87`). -/
@[expose] def definedPermSet {A : Type u} [Fintype A] {wp wt : List VarSort}
    (R : Tuple A (wp ++ (wt ++ wt)) → Prop) : Set (Equiv.Perm (Tuple A wt)) :=
  {σ | ∃ p : Tuple A wp, IsPermGraph (fun st ↦ R (appendTuple p st)) σ}

lemma definedPermSet_def {A : Type u} [Fintype A] {wp wt : List VarSort}
    (R : Tuple A (wp ++ (wt ++ wt)) → Prop) :
    definedPermSet R =
      {σ | ∃ p : Tuple A wp, IsPermGraph (fun st ↦ R (appendTuple p st)) σ} := by rfl

@[simp] lemma mem_definedPermSet_iff {A : Type u} [Fintype A] {wp wt : List VarSort}
    {R : Tuple A (wp ++ (wt ++ wt)) → Prop} {σ : Equiv.Perm (Tuple A wt)} :
    σ ∈ definedPermSet R ↔ ∃ p : Tuple A wp, IsPermGraph (fun st ↦ R (appendTuple p st)) σ :=
  Iff.rfl

/-- Subgroup `⟨φ⟩_{p.s.t}(A) ≤ Sym(A^wt)` generated by `definedPermSet R`. -/
@[expose] def groupSpan {A : Type u} [Fintype A] {wp wt : List VarSort}
    (R : Tuple A (wp ++ (wt ++ wt)) → Prop) : Subgroup (Equiv.Perm (Tuple A wt)) :=
  Subgroup.closure (definedPermSet R)

lemma groupSpan_def {A : Type u} [Fintype A] {wp wt : List VarSort}
    (R : Tuple A (wp ++ (wt ++ wt)) → Prop) :
    groupSpan R = Subgroup.closure (definedPermSet R) := by rfl

/-- Logic `ℒ` defines an ordered generating set for `G` on class `K` if there is an
`ℒ`-formula `φ` whose parameter variables are purely numerical
(`SubgroupComputation.tex:14-19`). -/
@[expose] def DefinesOrderedGenSet (ℒ : TypedLogic.{v, u, s}) {sig : TypedRelSig.{v}}
    (K : ∀ (A : Type u) [Fintype A] [TypedStructure sig A], Prop)
    (wt : List VarSort)
    (G : ∀ (A : Type u) [Fintype A] [TypedStructure sig A], Subgroup (Equiv.Perm (Tuple A wt))) :
    Prop :=
  ∃ (m : ℕ) (φ : ℒ.Formula sig (List.replicate m .numb ++ (wt ++ wt))),
    ∀ (A : Type u) [Fintype A] [TypedStructure sig A], K A →
      groupSpan (ℒ.Realize A φ) = G A

lemma definesOrderedGenSet_def (ℒ : TypedLogic.{v, u, s}) {sig : TypedRelSig.{v}}
    (K : ∀ (A : Type u) [Fintype A] [TypedStructure sig A], Prop)
    (wt : List VarSort)
    (G : ∀ (A : Type u) [Fintype A] [TypedStructure sig A], Subgroup (Equiv.Perm (Tuple A wt))) :
    DefinesOrderedGenSet ℒ K wt G =
      ∃ (m : ℕ) (φ : ℒ.Formula sig (List.replicate m .numb ++ (wt ++ wt))),
        ∀ (A : Type u) [Fintype A] [TypedStructure sig A], K A →
          groupSpan (ℒ.Realize A φ) = G A := by rfl

/-! ### Key Isomorphism-Invariance Lemmas (`lem:canonical_generating_set`,
`lem:ordered_centralises`) -/

/-- **Lemma (`lem:canonical_generating_set`, `limits.tex:12-24`, sharp bound)**:
For any isomorphism-invariant logic `ℒ` and formula `φ` with `k` element parameters
and permutation domain `wt`, the defined set `S` satisfies `|S| ≤ |A|^k` (repaired from strict
`<`) and is closed under conjugation by every `τ ∈ Aut(A)`. -/
theorem lem_canonical_generating_set (ℒ : TypedLogic.{v, u, s}) {sig : TypedRelSig.{v}}
    {k : ℕ} {wt : List VarSort} (φ : ℒ.Formula sig (List.replicate k .elem ++ (wt ++ wt)))
    (A : Type u) [Fintype A] [TypedStructure sig A] :
    let S := definedPermSet (ℒ.Realize A φ)
    S.ncard ≤ (Fintype.card A) ^ k ∧
      ∀ τ ∈ autSubgroup sig A, ∀ σ : Equiv.Perm (Tuple A wt),
        σ ∈ S ↔ mapTupleHom wt A τ * σ * (mapTupleHom wt A τ)⁻¹ ∈ S := by
  classical
  intro S
  refine ⟨?_, ?_⟩
  · have hsub : S ⊆ Set.range (fun p : Tuple A (List.replicate k .elem) ↦
        if h : ∃ σ : Equiv.Perm (Tuple A wt),
            IsPermGraph (fun st ↦ ℒ.Realize A φ (appendTuple p st)) σ
        then h.choose else 1) := by
      intro σ ⟨p, hp⟩
      refine ⟨p, ?_⟩
      dsimp only
      split_ifs with hex
      · exact isPermGraph_unique hex.choose_spec hp
      · exact False.elim (hex ⟨σ, hp⟩)
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    rw [← Set.image_univ]
    refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_tuple_replicate_elem]
  · intro τ hτ σ
    let e : TypedEquiv sig A A := autToTypedEquiv ⟨τ, hτ⟩
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨mapTuple τ p, ?_⟩
      have hconj := isPermGraph_conj τ hp
      intro s t
      have hr : ℒ.Realize A φ (appendTuple (mapTuple τ p) (appendTuple s t)) ↔
          ℒ.Realize A φ (appendTuple p (mapTuple τ⁻¹ (appendTuple s t))) := by
        have heqv := ℒ.realize_equiv e φ (appendTuple p (mapTuple τ⁻¹ (appendTuple s t)))
        have heq1 : mapTuple e.toEquiv (appendTuple p (mapTuple τ⁻¹ (appendTuple s t))) =
            appendTuple (mapTuple τ p) (appendTuple s t) := by
          rw [mapTuple_append]
          congr 1
          change mapTuple τ (mapTuple τ⁻¹ (appendTuple s t)) = appendTuple s t
          rw [← mapTuple_trans]
          have htr : τ⁻¹.trans τ = Equiv.refl A := by ext x; simp
          rw [htr, mapTuple_refl]
        rw [heq1] at heqv
        exact heqv
      exact hr.trans (hconj s t)
    · rintro ⟨p, hp⟩
      refine ⟨mapTuple τ⁻¹ p, ?_⟩
      have hconj := isPermGraph_conj τ⁻¹ hp
      have hsimp : mapTupleHom wt A τ⁻¹ *
            (mapTupleHom wt A τ * σ * (mapTupleHom wt A τ)⁻¹) *
            (mapTupleHom wt A τ⁻¹)⁻¹ = σ := by
        simp [map_inv, mul_assoc]
      rw [hsimp] at hconj
      intro s t
      have hr : ℒ.Realize A φ (appendTuple (mapTuple τ⁻¹ p) (appendTuple s t)) ↔
          ℒ.Realize A φ (appendTuple p (mapTuple τ (appendTuple s t))) := by
        have heqv := ℒ.realize_equiv e φ (appendTuple (mapTuple τ⁻¹ p) (appendTuple s t))
        have heq1 : mapTuple e.toEquiv (appendTuple (mapTuple τ⁻¹ p) (appendTuple s t)) =
            appendTuple p (mapTuple τ (appendTuple s t)) := by
          rw [mapTuple_append]
          congr 1
          change mapTuple τ (mapTuple τ⁻¹ p) = p
          rw [← mapTuple_trans]
          have htr : τ⁻¹.trans τ = Equiv.refl A := by ext x; simp
          rw [htr, mapTuple_refl]
        rw [heq1] at heqv
        exact heqv.symm
      exact hr.trans (by
        have hc := hconj s t
        have heq3 : mapTuple (τ⁻¹)⁻¹ (appendTuple s t) = mapTuple τ (appendTuple s t) := by
          simp
        simpa [heq3] using hc)

/-- **Lemma (`lem:ordered_centralises`, `ColouredAut.tex:134-142`)**:
If `φ(μ, s, t)` is a formula in an isomorphism-invariant logic `ℒ` with purely numerical
parameters `μ`, then for every structure `A` and every automorphism `π ∈ Aut(A)`, `π^*` commutes
with every element of `⟨φ⟩_{μ.s.t}(A)`. -/
theorem lem_ordered_centralises (ℒ : TypedLogic.{v, u, s}) {sig : TypedRelSig.{v}}
    {m : ℕ} {wt : List VarSort} (φ : ℒ.Formula sig (List.replicate m .numb ++ (wt ++ wt)))
    (A : Type u) [Fintype A] [TypedStructure sig A]
    {π : Equiv.Perm A} (hπ : π ∈ autSubgroup sig A) :
    ∀ σ ∈ groupSpan (ℒ.Realize A φ), Commute (mapTupleHom wt A π) σ := by
  intro σ hσ
  refine Subgroup.closure_induction (p := fun g _ ↦ Commute (mapTupleHom wt A π) g)
    ?_ (Commute.one_right _) (fun _ _ _ _ ha hb ↦ Commute.mul_right ha hb)
    (fun _ _ ha ↦ Commute.inv_right ha) hσ
  rintro g ⟨μ, hg⟩
  let e : TypedEquiv sig A A := autToTypedEquiv ⟨π, hπ⟩
  have hfix : IsPermGraph (fun st ↦ ℒ.Realize A φ (appendTuple μ st))
      (mapTupleHom wt A π * g * (mapTupleHom wt A π)⁻¹) := by
    have hconj := isPermGraph_conj π hg
    intro s t
    have hr : ℒ.Realize A φ (appendTuple μ (appendTuple s t)) ↔
        ℒ.Realize A φ (appendTuple μ (mapTuple π⁻¹ (appendTuple s t))) := by
      have heqv := ℒ.realize_equiv e φ (appendTuple μ (mapTuple π⁻¹ (appendTuple s t)))
      have heq1 : mapTuple e.toEquiv (appendTuple μ (mapTuple π⁻¹ (appendTuple s t))) =
          appendTuple μ (appendTuple s t) := by
        rw [mapTuple_append]
        congr 1
        · exact mapTuple_replicate_numb_self π μ
        · change mapTuple π (mapTuple π⁻¹ (appendTuple s t)) = appendTuple s t
          rw [← mapTuple_trans]
          have htr : π⁻¹.trans π = Equiv.refl A := by ext x; simp
          rw [htr, mapTuple_refl]
      rw [heq1] at heqv
      exact heqv
    exact hr.trans (hconj s t)
  have heq := isPermGraph_unique hg hfix
  rw [Commute, SemiconjBy]
  have heq2 : mapTupleHom wt A π * g = g * mapTupleHom wt A π := by
    calc mapTupleHom wt A π * g
        = (mapTupleHom wt A π * g * (mapTupleHom wt A π)⁻¹) * mapTupleHom wt A π := by
            simp [mul_assoc]
      _ = g * mapTupleHom wt A π := by rw [← heq]
  exact heq2

/-- Naturality of `tupleReplicateNumbEquiv` under domain bijections `f : A ≃ B`. -/
lemma tupleReplicateNumbEquiv_mapTuple {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    {k : ℕ} (f : A ≃ B) (μ : Tuple A (List.replicate k .numb)) (i : Fin k) :
    (tupleReplicateNumbEquiv B k (mapTuple f μ) i).val =
      (tupleReplicateNumbEquiv A k μ i).val := by
  simp only [tupleReplicateNumbEquiv, mapTuple]
  have hlt : i.val < (List.replicate k VarSort.numb).length := by simp
  have hcast : ∀ (s : VarSort) (hs : s = .numb) (x : SortVal A s),
      (numbFin (cast (congrArg (SortVal B) hs) (mapSortVal f s x))).val =
        (numbFin (cast (congrArg (SortVal A) hs) x)).val := by
    intro s hs x
    subst hs
    exact numbFin_mapSortVal f x
  exact hcast _ (List.getElem_replicate (h := hlt)) (μ ⟨i.val, hlt⟩)

end Papers.arxiv_2609_00499
