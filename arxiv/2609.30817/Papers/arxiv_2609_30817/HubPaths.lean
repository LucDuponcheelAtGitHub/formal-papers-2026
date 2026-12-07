module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chandelkar, Samrath Singh Chadha,
   "Quadratic bounds for uncompletable words and matrix mortality", arXiv:2609.30817 (v2),
   https://arxiv.org/abs/2609.30817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30817.ExtractionDescent
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Push

/-!
# Hub Paths, Trace Uniqueness, and Acyclic Rank Bounds (`arXiv:2609.30817v2`)

Explicit state-trace paths in nonnegative integer matrix systems, correspondence between valid
traces and positive `PrefixExtraction.wordMatrix` entries, uniqueness of traces under binary word
matrices, first-return predicates and prefix decomposition at a hub state, and length bounds from
an acyclic height numbering `IsHubRank` on the non-hub states.

## Main declarations

* `Papers.arxiv_2609_30817.Hub.Trace`, `Papers.arxiv_2609_30817.Hub.Trace_def`
* `Papers.arxiv_2609_30817.Hub.label`, `Papers.arxiv_2609_30817.Hub.label_def`,
  `Papers.arxiv_2609_30817.Hub.label_nil`, `Papers.arxiv_2609_30817.Hub.label_cons`,
  `Papers.arxiv_2609_30817.Hub.label_append`, `Papers.arxiv_2609_30817.Hub.label_length`
* `Papers.arxiv_2609_30817.Hub.finish`, `Papers.arxiv_2609_30817.Hub.finish_def`,
  `Papers.arxiv_2609_30817.Hub.finish_nil`, `Papers.arxiv_2609_30817.Hub.finish_cons`,
  `Papers.arxiv_2609_30817.Hub.finish_append`
* `Papers.arxiv_2609_30817.Hub.Valid`, `Papers.arxiv_2609_30817.Hub.Valid_def`,
  `Papers.arxiv_2609_30817.Hub.valid_append`
* `Papers.arxiv_2609_30817.Hub.word_append`,
  `Papers.arxiv_2609_30817.Hub.mul_entry_lower`,
  `Papers.arxiv_2609_30817.Hub.valid_positive`,
  `Papers.arxiv_2609_30817.Hub.positive_trace`,
  `Papers.arxiv_2609_30817.Hub.unique_middle`,
  `Papers.arxiv_2609_30817.Hub.trace_unique`
* `Papers.arxiv_2609_30817.Hub.First`, `Papers.arxiv_2609_30817.Hub.First_def`,
  `Papers.arxiv_2609_30817.Hub.first_nonempty`,
  `Papers.arxiv_2609_30817.Hub.first_finish`,
  `Papers.arxiv_2609_30817.Hub.first_prefix_eq`,
  `Papers.arxiv_2609_30817.Hub.split_first`
* `Papers.arxiv_2609_30817.Hub.IsHubRank`, `Papers.arxiv_2609_30817.Hub.IsHubRank_def`,
  `Papers.arxiv_2609_30817.Hub.first_length_from`,
  `Papers.arxiv_2609_30817.Hub.first_length`

## Source correspondence

* `code-bounds-proof.tex` (Section 4, ,
  : first-return paths at a cycle hub `q`, bounded return length from
  hub deletion acyclicity, and path uniqueness under binary transition products).
* `anc/proof/Proof/HubPaths.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace Hub

open PrefixExtraction

/-- A labelled path trace over alphabet `α` and state space `Q`, recording each transition as
`(label, targetState)`. -/
abbrev Trace (α Q : Type*) := List (α × Q)

/-- Definitional unfolding of `Trace`. -/
theorem Trace_def (α Q : Type*) : Trace α Q = List (α × Q) := rfl

section TraceBasics

variable {α Q : Type*}

/-- Input word read along a trace `t`. -/
def label (t : Trace α Q) : List α := t.map Prod.fst

/-- Definitional unfolding of `label`. -/
theorem label_def (t : Trace α Q) : label t = t.map Prod.fst := rfl

/-- Final state reached after following trace `t` from starting state `p`. -/
def finish (p : Q) : Trace α Q → Q
  | [] => p
  | e :: t => finish e.2 t

/-- Definitional unfolding of `finish`. -/
theorem finish_def (p : Q) (t : Trace α Q) :
    finish p t =
      match t with
      | [] => p
      | e :: t => finish e.2 t := by
  cases t <;> rfl

/-- Validity of a trace `t` starting at `p` in the nonnegative matrix system `B`: every step
has positive entry in `B`. -/
def Valid (B : α → Matrix Q Q ℕ) (p : Q) : Trace α Q → Prop
  | [] => True
  | e :: t => 0 < B e.1 p e.2 ∧ Valid B e.2 t

/-- Definitional unfolding of `Valid`. -/
theorem Valid_def (B : α → Matrix Q Q ℕ) (p : Q) (t : Trace α Q) :
    Valid B p t =
      match t with
      | [] => True
      | e :: t => 0 < B e.1 p e.2 ∧ Valid B e.2 t := by
  cases t <;> rfl

/-- Label of the empty trace. -/
@[simp] theorem label_nil : label ([] : Trace α Q) = [] := rfl

/-- Label of a cons trace. -/
@[simp] theorem label_cons (e : α × Q) (t : Trace α Q) :
    label (e :: t) = e.1 :: label t := rfl

/-- Label distributes over trace concatenation. -/
@[simp] theorem label_append (t u : Trace α Q) :
    label (t ++ u) = label t ++ label u := List.map_append

/-- Length of `label t` equals the length of `t`. -/
@[simp] theorem label_length (t : Trace α Q) : (label t).length = t.length :=
  List.length_map _

/-- Final state of the empty trace from `p` is `p`. -/
@[simp] theorem finish_nil (p : Q) : finish p ([] : Trace α Q) = p := rfl

/-- Final state of `e :: t` from `p` is `finish e.2 t`. -/
@[simp] theorem finish_cons (p : Q) (e : α × Q) (t : Trace α Q) :
    finish p (e :: t) = finish e.2 t := rfl

/-- Final state of a concatenated trace `t ++ u` starts `u` at `finish p t`. -/
@[simp] theorem finish_append (p : Q) (t u : Trace α Q) :
    finish p (t ++ u) = finish (finish p t) u := by
  induction t generalizing p with
  | nil => rfl
  | cons e t ih => exact ih e.2

/-- Concatenation `t ++ u` is valid from `p` iff `t` is valid from `p` and `u` is valid from
`finish p t`. -/
@[simp] theorem valid_append (B : α → Matrix Q Q ℕ) (p : Q) (t u : Trace α Q) :
    Valid B p (t ++ u) ↔ Valid B p t ∧ Valid B (finish p t) u := by
  induction t generalizing p with
  | nil => simp [Valid]
  | cons e t ih => simp [Valid, ih, and_assoc]

end TraceBasics

section MatrixPaths

section EntryBounds

variable {Q : Type*} [Fintype Q]

/-- Any single summand `A p s * D s q` bounds `(A * D) p q` from below. -/
theorem mul_entry_lower (A D : Matrix Q Q ℕ) (p q s : Q) :
    A p s * D s q ≤ (A * D) p q := by
  rw [Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun j ↦ A p j * D j q)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)

/-- If `(A * D) p q ≤ 1`, then at most one intermediate state `s` gives a positive product
`A p s * D s q`. -/
theorem unique_middle (A D : Matrix Q Q ℕ) (p q s t : Q)
    (h : (A * D) p q ≤ 1)
    (hs : 0 < A p s * D s q) (ht : 0 < A p t * D t q) : s = t := by
  classical
  by_contra hne
  have hh : A p s * D s q + A p t * D t q ≤ (A * D) p q := by
    have hz := Finset.sum_le_sum_of_subset (f := fun z ↦ A p z * D z q)
      (show ({s, t} : Finset Q) ⊆ Finset.univ by simp)
    simpa [Matrix.mul_apply, hne] using hz
  omega

end EntryBounds

section WordTraces

variable {α Q : Type*} [Fintype Q] [DecidableEq Q]

/-- `wordMatrix` maps word concatenation to matrix multiplication. -/
theorem word_append (B : α → Matrix Q Q ℕ) (u v : List α) :
    wordMatrix B (u ++ v) = wordMatrix B u * wordMatrix B v := by
  induction u with
  | nil => simp [wordMatrix_nil]
  | cons a u ih => simp [wordMatrix_cons, ih, Matrix.mul_assoc]

/-- Any valid trace `t` from `p` witnesses a positive entry in `wordMatrix B (label t)`. -/
theorem valid_positive (B : α → Matrix Q Q ℕ) (p : Q) (t : Trace α Q)
    (h : Valid B p t) : 0 < wordMatrix B (label t) p (finish p t) := by
  induction t generalizing p with
  | nil => simp [wordMatrix_nil]
  | cons e t ih =>
    simp only [Valid] at h
    rw [label_cons, finish_cons, wordMatrix_cons]
    exact (Nat.mul_pos h.1 (ih e.2 h.2)).trans_le
      (mul_entry_lower (B e.1) (wordMatrix B (label t)) p _ e.2)

/-- Every positive entry of `wordMatrix B w` is realized by a valid trace from `p` to `q` with
label `w`. -/
theorem positive_trace (B : α → Matrix Q Q ℕ) (w : List α) (p q : Q)
    (h : 0 < wordMatrix B w p q) :
    ∃ t : Trace α Q, Valid B p t ∧ label t = w ∧ finish p t = q := by
  induction w generalizing p with
  | nil =>
    have hp : p = q := by
      by_contra hn
      simp [wordMatrix_nil, hn] at h
    exact ⟨[], by simp [Valid], rfl, hp⟩
  | cons a w ih =>
    have he : ∃ s, 0 < B a p s * wordMatrix B w s q := by
      by_contra hn
      push Not at hn
      have hz : wordMatrix B (a :: w) p q = 0 := by
        simp only [wordMatrix_cons, Matrix.mul_apply]
        exact Finset.sum_eq_zero (fun s _ ↦ Nat.eq_zero_of_le_zero (hn s))
      omega
    obtain ⟨s, hs⟩ := he
    obtain ⟨t, ht, hw, hq⟩ := ih s (Nat.pos_of_mul_pos_left hs)
    refine ⟨(a, s) :: t, ?_, by simp [hw], hq⟩
    simp only [Valid]
    exact ⟨Nat.pos_of_mul_pos_right hs, ht⟩

/-- When every word matrix is entrywise binary (`≤ 1`), valid traces are uniquely determined by
their initial state, label, and final state. -/
theorem trace_unique (B : α → Matrix Q Q ℕ)
    (hbinary : ∀ w p q, wordMatrix B w p q ≤ 1)
    (p : Q) (t u : Trace α Q) (ht : Valid B p t) (hu : Valid B p u)
    (hl : label t = label u) (hf : finish p t = finish p u) : t = u := by
  induction t generalizing p u with
  | nil =>
    have hlen := congrArg List.length hl
    simpa using hlen.symm
  | cons e t ih =>
    cases u with
    | nil => simp at hl
    | cons f u =>
      rw [label_cons, label_cons] at hl
      obtain ⟨ha, hw⟩ := List.cons.inj hl
      simp only [Valid] at ht hu
      have he := valid_positive B e.2 t ht.2
      have hf' := valid_positive B f.2 u hu.2
      have hs : e.2 = f.2 := by
        apply unique_middle (B e.1) (wordMatrix B (label t)) p (finish e.2 t) e.2 f.2
        · exact hbinary (e.1 :: label t) p _
        · exact Nat.mul_pos ht.1 he
        · change finish e.2 t = finish f.2 u at hf
          rw [ha, hw, hf]
          exact Nat.mul_pos hu.1 hf'
      have hef : e = f := Prod.ext ha hs
      subst f
      exact congrArg (List.cons e) (ih e.2 u ht.2 hu.2 hw hf)

end WordTraces

end MatrixPaths

section FirstReturn

variable {α Q : Type*} [DecidableEq Q]

/-- Exactly one visit to the hub `q`, at the final target of a nonempty trace. -/
def First (q : Q) : Trace α Q → Prop
  | [] => False
  | e :: t => if e.2 = q then t = [] else First q t

/-- Definitional unfolding of `First`. -/
theorem First_def (q : Q) (t : Trace α Q) :
    First q t =
      match t with
      | [] => False
      | e :: t => if e.2 = q then t = [] else First q t := by
  cases t <;> rfl

/-- Any first-return trace is nonempty. -/
theorem first_nonempty {q : Q} {t : Trace α Q} (h : First q t) : t ≠ [] := by
  rintro rfl
  exact h

/-- Any first-return trace to `q` finishes at `q`. -/
theorem first_finish {q p : Q} {t : Trace α Q} (h : First q t) : finish p t = q := by
  induction t generalizing p with
  | nil => exact h.elim
  | cons e t ih =>
    by_cases he : e.2 = q
    · have ht : t = [] := by simpa [First, he] using h
      simp [ht, he]
    · exact ih (by simpa [First, he] using h)

/-- No first-return trace to `q` can be a proper prefix of another first-return trace to `q`. -/
theorem first_prefix_eq {q : Q} {t u : Trace α Q}
    (ht : First q t) (hu : First q u) (hp : t.IsPrefix u) : t = u := by
  induction t generalizing u with
  | nil => exact ht.elim
  | cons e t ih =>
    obtain ⟨v, rfl⟩ := hp
    by_cases he : e.2 = q
    · have ht' : t = [] := by simpa [First, he] using ht
      have huv : t ++ v = [] := by simpa [First, he] using hu
      simp [ht', (List.append_eq_nil_iff.mp huv).2]
    · have ht' : First q t := by simpa [First, he] using ht
      have hu' : First q (t ++ v) := by simpa [First, he] using hu
      exact congrArg (List.cons e) (ih ht' hu' ⟨v, rfl⟩)

/-- Any nonempty trace finishing at `q` splits at its earliest visit to `q` into a first-return
prefix and a remaining suffix. -/
theorem split_first {q p : Q} (t : Trace α Q) (hne : t ≠ []) (hf : finish p t = q) :
    ∃ u v, t = u ++ v ∧ First q u := by
  induction t generalizing p with
  | nil => exact (hne rfl).elim
  | cons e t ih =>
    by_cases he : e.2 = q
    · exact ⟨[e], t, rfl, by simp [First, he]⟩
    · have htn : t ≠ [] := by
        rintro rfl
        exact he hf
      obtain ⟨u, v, h, hu⟩ := ih htn hf
      exact ⟨e :: u, v, by simp [h], by simpa [First, he] using hu⟩

end FirstReturn

section HubRankDef

variable {α Q : Type*} [Fintype Q]

/-- A topological height numbering of the support graph of `B` with hub `q` removed. -/
structure IsHubRank (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ) : Prop where
  /-- Every non-hub state has height strictly below `Fintype.card Q - 1`. -/
  bound : ∀ p, p ≠ q → height p < Fintype.card Q - 1
  /-- Positive transitions between non-hub states strictly increase `height`. -/
  increases : ∀ a p s, p ≠ q → s ≠ q → 0 < B a p s → height p < height s

/-- Definitional characterization of `IsHubRank`. -/
theorem IsHubRank_def (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ) :
    IsHubRank B q height ↔
      (∀ p, p ≠ q → height p < Fintype.card Q - 1) ∧
      (∀ a p s, p ≠ q → s ≠ q → 0 < B a p s → height p < height s) :=
  ⟨fun h ↦ ⟨h.bound, h.increases⟩, fun ⟨hb, hi⟩ ↦ ⟨hb, hi⟩⟩

end HubRankDef

section HubRankLength

variable {α Q : Type*} [Fintype Q] [DecidableEq Q]

/-- A valid first-return trace starting at a non-hub state `p` satisfies
`t.length + height p ≤ Fintype.card Q - 1`. -/
theorem first_length_from (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (p : Q) (t : Trace α Q) (hp : p ≠ q)
    (hv : Valid B p t) (hf : First q t) :
    t.length + height p ≤ Fintype.card Q - 1 := by
  induction t generalizing p with
  | nil => exact hf.elim
  | cons e t ih =>
    simp only [Valid] at hv
    by_cases he : e.2 = q
    · have ht : t = [] := by simpa [First, he] using hf
      have hb := hR.bound p hp
      simp only [ht, List.length_cons, List.length_nil]
      omega
    · have hh := hR.increases e.1 p e.2 hp he hv.1
      have hi := ih e.2 he hv.2 (by simpa [First, he] using hf)
      simp only [List.length_cons]
      omega

/-- Every valid first-return trace from the hub `q` back to `q` is nonempty and has length at
most `Fintype.card Q`. -/
theorem first_length (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) (t : Trace α Q) (hv : Valid B q t) (hf : First q t) :
    0 < t.length ∧ t.length ≤ Fintype.card Q := by
  have hn : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q⟩
  cases t with
  | nil => exact hf.elim
  | cons e t =>
    refine ⟨by simp, ?_⟩
    simp only [Valid] at hv
    by_cases he : e.2 = q
    · have ht : t = [] := by simpa [First, he] using hf
      simp only [ht, List.length_cons, List.length_nil]
      omega
    · have hi := first_length_from B q height hR e.2 t he hv.2
        (by simpa [First, he] using hf)
      simp only [List.length_cons]
      omega

end HubRankLength

end Hub

end Papers.arxiv_2609_30817
