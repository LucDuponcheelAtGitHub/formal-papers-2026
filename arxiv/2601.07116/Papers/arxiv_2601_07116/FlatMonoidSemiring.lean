module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zidong Gao, Miaomiao Ren, Mengya Yue, "The
   Interval $[\\mathsf{V}(S_7),\\mathsf{V}(B_2^1)]$ of Semiring Varieties Has the Cardinality of
   the Continuum", arXiv:2601.07116, https://arxiv.org/abs/2601.07116. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07116.Defs

/-!
# Flat Monoid Word Semirings $M(W)$

Formalizes the flat monoid word semiring $M(W)$ (`FlatMonoidWordSemiring`) and its
isomorphisms $M(\\varepsilon) \\simeq M_2$ and $M(a) \\simeq S_7$ from Section 2 of
Zidong Gao, Miaomiao Ren, and Mengya Yue (`arXiv:2601.07116`, `GRY.tex`).

## Main declarations

- `monoidWordSubwords`, `FlatMonoidWordSemiring`,
  `flatMonoidWordSemiringOneEquivM2`, `flatMonoidWordSemiringLetterEquivS7`.

## Source correspondence

- `GRY.tex` (`arXiv:2601.07116`): Section 2 ($M(W)$,
  $M(a) \\simeq S_7$, $M(\\varepsilon) \\simeq M_2$).
-/

public section

namespace Papers.arxiv_2601_07116

universe u v

open FirstOrder FirstOrder.Language

private lemma freeMonoid_eq_of_toList_eq {α : Type*} {u v : FreeMonoid α}
    (h : u.toList = v.toList) : u = v := by
  rw [← FreeMonoid.ofList_toList u, ← FreeMonoid.ofList_toList v, h]

/-! ### Flat Monoid Word Semirings `M(W)` -/

section MonoidWordSemiring

/-- The set of contiguous subwords (including the empty word `1`) of words in
`W : Set (FreeMonoid α)`. -/
@[expose] def monoidWordSubwords {α : Type u} (W : Set (FreeMonoid α)) : Set (FreeMonoid α) :=
  {u | ∃ w ∈ W, u.toList <:+: w.toList}

theorem monoidWordSubwords_def {α : Type u} (W : Set (FreeMonoid α)) :
    monoidWordSubwords W = {u | ∃ w ∈ W, u.toList <:+: w.toList} := rfl

@[simp] theorem mem_monoidWordSubwords_iff {α : Type u} {W : Set (FreeMonoid α)}
    {u : FreeMonoid α} :
    u ∈ monoidWordSubwords W ↔ ∃ w ∈ W, u.toList <:+: w.toList := Iff.rfl

theorem subset_monoidWordSubwords {α : Type u} (W : Set (FreeMonoid α)) :
    W ⊆ monoidWordSubwords W :=
  fun w hw ↦ ⟨w, hw, List.infix_refl _⟩

theorem one_mem_monoidWordSubwords_of_nonempty {α : Type u} {W : Set (FreeMonoid α)}
    (hW : W.Nonempty) :
    (1 : FreeMonoid α) ∈ monoidWordSubwords W := by
  obtain ⟨w, hw⟩ := hW
  exact ⟨w, hw, by simp⟩

theorem left_mem_monoidWordSubwords_of_mul {α : Type u} {W : Set (FreeMonoid α)}
    {u v : FreeMonoid α} (h : u * v ∈ monoidWordSubwords W) :
    u ∈ monoidWordSubwords W := by
  obtain ⟨w, hw, hsub⟩ := h
  rw [FreeMonoid.toList_mul] at hsub
  exact ⟨w, hw, (List.prefix_append u.toList v.toList).isInfix.trans hsub⟩

theorem right_mem_monoidWordSubwords_of_mul {α : Type u} {W : Set (FreeMonoid α)}
    {u v : FreeMonoid α} (h : u * v ∈ monoidWordSubwords W) :
    v ∈ monoidWordSubwords W := by
  obtain ⟨w, hw, hsub⟩ := h
  rw [FreeMonoid.toList_mul] at hsub
  exact ⟨w, hw, (List.suffix_append u.toList v.toList).isInfix.trans hsub⟩

/-- The flat monoid word semiring `M(W)` consisting of all contiguous subwords (including `1`) of
words in `W : Set (FreeMonoid α)` adjoined with an absorbing zero `0`. -/
inductive FlatMonoidWordSemiring {α : Type u} (W : Set (FreeMonoid α)) : Type u
  /-- The absorbing zero element `0`. -/
  | zero : FlatMonoidWordSemiring W
  /-- A contiguous subword `u ∈ monoidWordSubwords W`. -/
  | word (u : FreeMonoid α) (hu : u ∈ monoidWordSubwords W) : FlatMonoidWordSemiring W

namespace FlatMonoidWordSemiring

variable {α : Type u} {W : Set (FreeMonoid α)}

instance instZero : Zero (FlatMonoidWordSemiring W) := ⟨FlatMonoidWordSemiring.zero⟩

theorem zero_eq : (FlatMonoidWordSemiring.zero : FlatMonoidWordSemiring W) = 0 := rfl

@[simp] theorem word_ne_zero (u : FreeMonoid α) (hu : u ∈ monoidWordSubwords W) :
    word u hu ≠ (0 : FlatMonoidWordSemiring W) := fun h ↦ by cases h

theorem word_inj {u v : FreeMonoid α} {hu : u ∈ monoidWordSubwords W}
    {hv : v ∈ monoidWordSubwords W} :
    word u hu = word v hv ↔ u = v :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ by subst h; rfl⟩

instance instDecidableEq [DecidableEq α] : DecidableEq (FlatMonoidWordSemiring W)
  | .zero, .zero => isTrue rfl
  | .zero, .word _ _ => isFalse (fun h ↦ by cases h)
  | .word _ _, .zero => isFalse (fun h ↦ by cases h)
  | .word u _, .word v _ =>
    if h : u.toList = v.toList then isTrue (by
      have huv := freeMonoid_eq_of_toList_eq h
      subst huv; rfl)
    else isFalse (fun h' ↦ h (by cases h'; rfl))

instance instDecidablePredSingleton [DecidableEq α] (w₀ : FreeMonoid α) :
    DecidablePred (· ∈ monoidWordSubwords ({w₀} : Set (FreeMonoid α))) :=
  fun u ↦ decidable_of_iff (u.toList <:+: w₀.toList) (by simp [monoidWordSubwords])

/-- Multiplication on `FlatMonoidWordSemiring W`. -/
@[expose] def mulOp [DecidablePred (· ∈ monoidWordSubwords W)] :
    FlatMonoidWordSemiring W → FlatMonoidWordSemiring W → FlatMonoidWordSemiring W
  | .zero, _ => .zero
  | _, .zero => .zero
  | .word u _, .word v _ =>
    if huv : u * v ∈ monoidWordSubwords W then .word (u * v) huv else .zero

instance instSemigroupWithZero [DecidablePred (· ∈ monoidWordSubwords W)] :
    SemigroupWithZero (FlatMonoidWordSemiring W) where
  zero := .zero
  mul := mulOp
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by
    cases a with
    | zero => rfl
    | word u hu =>
      cases b with
      | zero => rfl
      | word v hv =>
        cases c with
        | zero =>
          change mulOp (mulOp (word u hu) (word v hv)) .zero =
            mulOp (word u hu) (mulOp (word v hv) .zero)
          simp only [mulOp]
          split_ifs <;> rfl
        | word w hw =>
          change mulOp (mulOp (word u hu) (word v hv)) (word w hw) =
            mulOp (word u hu) (mulOp (word v hv) (word w hw))
          simp only [mulOp]
          by_cases huv : u * v ∈ monoidWordSubwords W <;>
            by_cases hvw : v * w ∈ monoidWordSubwords W
          · simp only [huv, hvw, ↓reduceDIte, mul_assoc]
          · simp only [huv, hvw, ↓reduceDIte]
            split_ifs with huvw
            · exfalso
              rw [mul_assoc] at huvw
              exact hvw (right_mem_monoidWordSubwords_of_mul huvw)
            · rfl
          · simp only [huv, hvw, ↓reduceDIte]
            split_ifs with huvw
            · exfalso
              rw [← mul_assoc] at huvw
              exact huv (left_mem_monoidWordSubwords_of_mul huvw)
            · rfl
          · simp [huv, hvw]

theorem mul_word_word [DecidablePred (· ∈ monoidWordSubwords W)] (u v : FreeMonoid α)
    (hu : u ∈ monoidWordSubwords W) (hv : v ∈ monoidWordSubwords W) :
    word u hu * word v hv =
      if huv : u * v ∈ monoidWordSubwords W then word (u * v) huv else 0 := rfl

theorem mul_word_word_of_mem [DecidablePred (· ∈ monoidWordSubwords W)] {u v : FreeMonoid α}
    (hu : u ∈ monoidWordSubwords W) (hv : v ∈ monoidWordSubwords W)
    (huv : u * v ∈ monoidWordSubwords W) :
    word u hu * word v hv = word (u * v) huv := by
  simp [mul_word_word, huv]

theorem mul_word_word_of_notMem [DecidablePred (· ∈ monoidWordSubwords W)] {u v : FreeMonoid α}
    (hu : u ∈ monoidWordSubwords W) (hv : v ∈ monoidWordSubwords W)
    (huv : u * v ∉ monoidWordSubwords W) :
    word u hu * word v hv = 0 := by
  simp [mul_word_word, huv]

theorem mul_left_cancel_of_ne_zero [DecidablePred (· ∈ monoidWordSubwords W)]
    {a b c : FlatMonoidWordSemiring W} (heq : a * b = a * c) (hne : a * b ≠ 0) : b = c := by
  cases a with
  | zero => exact (hne (zero_mul b)).elim
  | word u hu =>
    cases b with
    | zero => exact (hne (mul_zero _)).elim
    | word v hv =>
      cases c with
      | zero => exact (hne (heq.trans (mul_zero _))).elim
      | word w hw =>
        simp only [mul_word_word] at heq hne
        split_ifs at heq hne with huv huw
        · have hvw : u * v = u * w := word_inj.mp heq
          have hl : u.toList ++ v.toList = u.toList ++ w.toList := by
            simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hvw
          exact word_inj.mpr (freeMonoid_eq_of_toList_eq (List.append_cancel_left hl))
        · exact (hne heq).elim

theorem mul_right_cancel_of_ne_zero [DecidablePred (· ∈ monoidWordSubwords W)]
    {a b c : FlatMonoidWordSemiring W} (heq : a * b = c * b) (hne : a * b ≠ 0) : a = c := by
  cases b with
  | zero => exact (hne (mul_zero a)).elim
  | word v hv =>
    cases a with
    | zero => exact (hne (zero_mul _)).elim
    | word u hu =>
      cases c with
      | zero => exact (hne (heq.trans (zero_mul _))).elim
      | word w hw =>
        simp only [mul_word_word] at heq hne
        split_ifs at heq hne with huv hwv
        · have huw : u * v = w * v := word_inj.mp heq
          have hl : u.toList ++ v.toList = w.toList ++ v.toList := by
            simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList huw
          exact word_inj.mpr (freeMonoid_eq_of_toList_eq (List.append_cancel_right hl))
        · exact (hne heq).elim

instance instAddIdempSemiring [DecidableEq (FlatMonoidWordSemiring W)]
    [DecidablePred (· ∈ monoidWordSubwords W)] :
    AddIdempSemiring (FlatMonoidWordSemiring W) :=
  AddIdempSemiring.ofZeroCancellative
    (fun _ _ _ ↦ mul_left_cancel_of_ne_zero)
    (fun _ _ _ ↦ mul_right_cancel_of_ne_zero)

theorem add_eq_of_ne [DecidableEq (FlatMonoidWordSemiring W)]
    [DecidablePred (· ∈ monoidWordSubwords W)] {a b : FlatMonoidWordSemiring W} (hab : a ≠ b) :
    a + b = 0 :=
  ite_eq_right_iff.mpr (fun h ↦ (hab h).elim)

theorem nontrivial_of_nonempty (hW : W.Nonempty) : Nontrivial (FlatMonoidWordSemiring W) := by
  obtain ⟨w, hw⟩ := hW
  exact ⟨⟨word w (subset_monoidWordSubwords W hw), 0, word_ne_zero w _⟩⟩

theorem isFlatSemiring [DecidableEq (FlatMonoidWordSemiring W)]
    [DecidablePred (· ∈ monoidWordSubwords W)] (hW : W.Nonempty) :
    IsFlatSemiring (FlatMonoidWordSemiring W) := by
  have _ : Nontrivial (FlatMonoidWordSemiring W) := nontrivial_of_nonempty hW
  exact AddIdempSemiring.isFlatSemiring_ofZeroCancellative
    (fun _ _ _ ↦ mul_left_cancel_of_ne_zero)
    (fun _ _ _ ↦ mul_right_cancel_of_ne_zero)

/-- `MulOneClass` structure on `FlatMonoidWordSemiring W` with identity `word 1 h1`. -/
@[expose, instance_reducible] def mulOneClass [DecidablePred (· ∈ monoidWordSubwords W)]
    (h1 : (1 : FreeMonoid α) ∈ monoidWordSubwords W) :
    MulOneClass (FlatMonoidWordSemiring W) where
  one := word 1 h1
  mul := (· * ·)
  one_mul a := by
    cases a with
    | zero => rfl
    | word u hu =>
      change word 1 h1 * word u hu = word u hu
      rw [mul_word_word_of_mem h1 hu (by simpa using hu)]
      exact word_inj.mpr (one_mul u)
  mul_one a := by
    cases a with
    | zero => rfl
    | word u hu =>
      change word u hu * word 1 h1 = word u hu
      rw [mul_word_word_of_mem hu h1 (by simpa using hu)]
      exact word_inj.mpr (mul_one u)

end FlatMonoidWordSemiring

/-- Isomorphism `M(ε) ≃ M_2` (`GRY.tex:391`). -/
def flatMonoidWordSemiringOneEquivM2 :
    FlatMonoidWordSemiring ({(1 : FreeMonoid (Fin 1))} : Set (FreeMonoid (Fin 1))) ≃[
      addIdempSemiring] AddIdempSemiring.M2 := by
  have h1 : (1 : FreeMonoid (Fin 1)) ∈
      monoidWordSubwords ({(1 : FreeMonoid (Fin 1))} : Set (FreeMonoid (Fin 1))) :=
    subset_monoidWordSubwords _ rfl
  have huniv : ∀ u : FreeMonoid (Fin 1),
      u ∈ monoidWordSubwords ({(1 : FreeMonoid (Fin 1))} : Set (FreeMonoid (Fin 1))) → u = 1 := by
    intro u hu
    simp only [mem_monoidWordSubwords_iff, Set.mem_singleton_iff, exists_eq_left,
      FreeMonoid.toList_one, List.infix_nil] at hu
    exact freeMonoid_eq_of_toList_eq hu
  refine AddIdempSemiring.mkEquiv
    { toFun := fun x ↦ match x with
        | .zero => .one
        | .word _ _ => .zero
      invFun := fun y ↦ match y with
        | .zero => .word 1 h1
        | .one => .zero
      left_inv := fun x ↦ by
        cases x with
        | zero => rfl
        | word u hu => obtain rfl := huniv u hu; rfl
      right_inv := fun y ↦ by cases y <;> rfl }
    (fun a b ↦ by
      cases a with
      | zero => cases b with
        | zero => rfl
        | word v hv => obtain rfl := huniv v hv; rfl
      | word u hu => obtain rfl := huniv u hu; cases b with
        | zero => rfl
        | word v hv =>
          obtain rfl := huniv v hv
          cases Subsingleton.elim hu hv
          rfl)
    (fun a b ↦ by
      cases a with
      | zero => cases b with
        | zero => rfl
        | word v hv => obtain rfl := huniv v hv; rfl
      | word u hu => obtain rfl := huniv u hu; cases b with
        | zero => rfl
        | word v hv =>
          obtain rfl := huniv v hv
          rw [FlatMonoidWordSemiring.mul_word_word_of_mem h1 h1 (by simp [h1])]
          rfl)

/-- Isomorphism `M(a) ≃ S_7` (`GRY.tex:390`). -/
def flatMonoidWordSemiringLetterEquivS7 :
    FlatMonoidWordSemiring ({FreeMonoid.of (0 : Fin 1)} : Set (FreeMonoid (Fin 1))) ≃[
      addIdempSemiring] S7 := by
  let a0 : FreeMonoid (Fin 1) := FreeMonoid.of 0
  have h1 : (1 : FreeMonoid (Fin 1)) ∈
      monoidWordSubwords ({a0} : Set (FreeMonoid (Fin 1))) :=
    one_mem_monoidWordSubwords_of_nonempty ⟨a0, rfl⟩
  have ha : a0 ∈ monoidWordSubwords ({a0} : Set (FreeMonoid (Fin 1))) :=
    subset_monoidWordSubwords _ rfl
  have huniv : ∀ u : FreeMonoid (Fin 1),
      u ∈ monoidWordSubwords ({a0} : Set (FreeMonoid (Fin 1))) → u = 1 ∨ u = a0 := by
    intro u hu
    simp only [mem_monoidWordSubwords_iff, Set.mem_singleton_iff, exists_eq_left, a0,
      FreeMonoid.toList_of] at hu
    obtain ⟨s, t, hst⟩ := hu
    cases s with
    | nil =>
      simp only [List.nil_append] at hst
      cases hul : u.toList with
      | nil => exact Or.inl (freeMonoid_eq_of_toList_eq hul)
      | cons x xs =>
        rw [hul, List.cons_append] at hst
        obtain ⟨rfl, hnil⟩ := List.cons.inj hst
        have hxs : xs = [] := (List.append_eq_nil_iff.mp hnil).1
        subst hxs
        exact Or.inr (freeMonoid_eq_of_toList_eq hul)
    | cons y ys =>
      simp only [List.cons_append] at hst
      obtain ⟨rfl, hnil⟩ := List.cons.inj hst
      have hu0 : u.toList = [] :=
        (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hnil).1).2
      exact Or.inl (freeMonoid_eq_of_toList_eq hu0)
  refine AddIdempSemiring.mkEquiv
    { toFun := fun x ↦ match x with
        | .zero => .zero
        | .word u _ => if u.toList = [] then .one else .a
      invFun := fun y ↦ match y with
        | .zero => .zero
        | .a => .word a0 ha
        | .one => .word 1 h1
      left_inv := fun x ↦ by
        cases x with
        | zero => rfl
        | word u hu =>
          rcases huniv u hu with rfl | rfl
          · rfl
          · simp only [a0, FreeMonoid.toList_of, List.cons_ne_nil, ↓reduceIte]
      right_inv := fun y ↦ by
        cases y with
        | zero => rfl
        | a => simp only [a0, FreeMonoid.toList_of, List.cons_ne_nil, ↓reduceIte]
        | one => rfl }
    (fun x y ↦ by
      cases x with
      | zero => cases y with
        | zero => rfl
        | word v hv => rcases huniv v hv with rfl | rfl <;> rfl
      | word u hu =>
        cases y with
        | zero => rcases huniv u hu with rfl | rfl <;> rfl
        | word v hv =>
          rcases huniv u hu with rfl | rfl <;> rcases huniv v hv with rfl | rfl
          · cases Subsingleton.elim hu hv; rfl
          · simp only [a0]; rfl
          · simp only [a0]; rfl
          · cases Subsingleton.elim hu hv
            simp only [a0]; rfl)
    (fun x y ↦ by
      have haa : a0 * a0 ∉ monoidWordSubwords ({a0} : Set (FreeMonoid (Fin 1))) := by
        intro h
        rcases huniv (a0 * a0) h with h1' | h2'
        · exact absurd (congrArg FreeMonoid.toList h1') (by simp [a0])
        · exact absurd (congrArg FreeMonoid.toList h2') (by simp [a0])
      cases x with
      | zero => cases y with
        | zero => rfl
        | word v hv => rcases huniv v hv with rfl | rfl <;> rfl
      | word u hu =>
        cases y with
        | zero => rcases huniv u hu with rfl | rfl <;> rfl
        | word v hv =>
          rcases huniv u hu with rfl | rfl <;> rcases huniv v hv with rfl | rfl
          · rw [FlatMonoidWordSemiring.mul_word_word_of_mem h1 h1 (by simp [h1])]; rfl
          · rw [FlatMonoidWordSemiring.mul_word_word_of_mem h1 ha (by simp [ha])]
            simp only [a0]; rfl
          · rw [FlatMonoidWordSemiring.mul_word_word_of_mem ha h1 (by simp [ha])]
            simp only [a0]; rfl
          · rw [FlatMonoidWordSemiring.mul_word_word_of_notMem ha ha haa]
            simp only [a0]; rfl)

end MonoidWordSemiring

end Papers.arxiv_2601_07116
