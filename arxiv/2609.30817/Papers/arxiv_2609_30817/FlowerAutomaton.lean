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

public import Papers.arxiv_2609_30817.CodeAutomaton

/-!
# Literal Flower Automaton and Suffix Quotient (`arXiv:2609.30817v2`)

Literal flower automaton of a finite code `C` over `α`, where every internal position `j` along
every codeword petal `c ∈ C` retains its own distinct state `some ⟨c, j⟩` alongside the central
root state `none`. Defines path counts `ways`, transition matrices `transition`, the quotient
projection `projection` and intertwining matrix `quotientMatrix` onto `CodeAutomaton.State C`,
lifts and projects paths (`path_lifting`, `aggregate_paths`, `transition_quotient`), proves
unambiguity (`transition_binary`), factor-absence equivalence (`transition_zero_iff`), and
state-count identities (`card_states`, `card_states_le_totalLength`,
`card_suffix_states_le_flower`).

## Main declarations

* `Papers.arxiv_2609_30817.FlowerAutomaton.Codeword`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.Codeword_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.State`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.State_def`
* `Papers.arxiv_2609_30817.FlowerAutomaton.remainder`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.remainder_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.remainder_none`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.remainder_some`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.after`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.after_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.remainder_after`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.remainder_after_zero`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.remainder_internal_ne_nil`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.remainder_after_succ`
* `Papers.arxiv_2609_30817.FlowerAutomaton.ways`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.ways_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.ways_nil`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.ways_cons_root`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.ways_cons_internal`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.path_lifting`
* `Papers.arxiv_2609_30817.FlowerAutomaton.remainder_mem_states`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.projection`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.projection_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.projection_val`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.projection_surjective`
* `Papers.arxiv_2609_30817.FlowerAutomaton.transition`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.transition_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.transition_apply`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.transition_nil`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.ways_append_sum`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.transition_append`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.ways_le_projected`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.transition_binary`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.transition_zero_iff_suffix`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.transition_zero_iff`
* `Papers.arxiv_2609_30817.FlowerAutomaton.aggregate_paths`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.quotientMatrix`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.quotientMatrix_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.quotientMatrix_apply`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.transition_quotient`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.card_states`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.card_states_le_totalLength`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.card_suffix_states_le_flower`

## Source correspondence

* `code-bounds-proof.tex` (,
  , `\eqref{eq:absence}`, and the flower state-count identity).
* `anc/proof/Proof/FlowerAutomaton.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace FlowerAutomaton

open scoped BigOperators
open Target

section Basics

variable {α : Type*}

/-- Subtype of elements of `C`, indexing the petals of the literal flower automaton. -/
abbrev Codeword (C : Finset (List α)) := {c // c ∈ C}

/-- Definitional unfolding of `Codeword`. -/
theorem Codeword_def (C : Finset (List α)) :
    Codeword C = {c // c ∈ C} := rfl

/-- States of the literal flower automaton: `none` is the central root, and `some ⟨c, j⟩` is the
internal state after reading `j.val + 1` letters on petal `c`. -/
abbrev State (C : Finset (List α)) :=
  Option (Σ c : Codeword C, Fin (c.val.length - 1))

/-- Definitional unfolding of `State`. -/
theorem State_def (C : Finset (List α)) :
    State C = Option (Σ c : Codeword C, Fin (c.val.length - 1)) := rfl

/-- Remaining suffix of the current petal from a literal flower state to the central root. -/
def remainder (C : Finset (List α)) : State C → List α
  | none => []
  | some ⟨c, j⟩ => c.val.drop (j.val + 1)

/-- Definitional unfolding of `remainder`. -/
theorem remainder_def (C : Finset (List α)) (s : State C) :
    remainder C s =
      match s with
      | none => []
      | some ⟨c, j⟩ => c.val.drop (j.val + 1) := by
  cases s <;> rfl

/-- The central root `none` has empty remaining suffix. -/
@[simp] theorem remainder_none (C : Finset (List α)) :
    remainder C none = [] := rfl

/-- The remaining suffix at internal state `some ⟨c, j⟩` drops the first `j.val + 1` letters. -/
theorem remainder_some (C : Finset (List α)) (c : Codeword C) (j : Fin (c.val.length - 1)) :
    remainder C (some ⟨c, j⟩) = c.val.drop (j.val + 1) := rfl

/-- State reached on petal `c` after reading `j + 1` letters, returning to `none` once the petal
terminates. -/
def after (C : Finset (List α)) (c : Codeword C) (j : ℕ) : State C :=
  if h : j < c.val.length - 1 then some ⟨c, ⟨j, h⟩⟩ else none

/-- Definitional unfolding of `after`. -/
theorem after_def (C : Finset (List α)) (c : Codeword C) (j : ℕ) :
    after C c j = if h : j < c.val.length - 1 then some ⟨c, ⟨j, h⟩⟩ else none := rfl

/-- Remaining petal suffix after advancing `j + 1` letters on `c`. -/
@[simp] theorem remainder_after (C : Finset (List α)) (c : Codeword C) (j : ℕ) :
    remainder C (after C c j) = c.val.drop (j + 1) := by
  rw [after_def]
  split_ifs with h
  · rfl
  · have hj : c.val.length ≤ j + 1 := by omega
    simp [remainder_none, List.drop_eq_nil_iff.mpr hj]

/-- Remaining petal suffix immediately after leaving the central root along `c`. -/
theorem remainder_after_zero (C : Finset (List α)) (c : Codeword C) :
    remainder C (after C c 0) = c.val.tail := by
  simp

/-- Every internal flower state has a nonempty remaining suffix. -/
theorem remainder_internal_ne_nil (C : Finset (List α)) (c : Codeword C)
    (j : Fin (c.val.length - 1)) : remainder C (some ⟨c, j⟩) ≠ [] := by
  simp only [remainder_some, ne_eq, List.drop_eq_nil_iff]
  have hj := j.isLt
  omega

/-- Advancing one step along petal `c` drops the leading letter of the remaining suffix. -/
theorem remainder_after_succ (C : Finset (List α)) (c : Codeword C)
    (j : Fin (c.val.length - 1)) :
    remainder C (after C c (j.val + 1)) = (remainder C (some ⟨c, j⟩)).tail := by
  rw [remainder_after, remainder_some, List.tail_drop]

/-- Exact state count of the literal flower automaton for a code of nonempty words. -/
theorem card_states (C : Finset (List α)) (hpos : ∀ c ∈ C, 0 < c.length) :
    Fintype.card (State C) = (∑ c ∈ C, c.length) - C.card + 1 := by
  have heq : (∑ c : Codeword C, (c.val.length - 1)) + C.card = ∑ c ∈ C, c.length := by
    rw [← Finset.sum_coe_sort C]
    have hcard : C.card = ∑ _c : Codeword C, (1 : ℕ) := by simp
    rw [hcard, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    have hcl := hpos c.val c.property
    omega
  simp only [State_def, Fintype.card_option, Fintype.card_sigma, Fintype.card_fin]
  omega

/-- When `C` is a nonempty set of nonempty words, the literal flower state count is at most the
total codeword length. -/
theorem card_states_le_totalLength (C : Finset (List α)) (hne : C.Nonempty)
    (hpos : ∀ c ∈ C, 0 < c.length) :
    Fintype.card (State C) ≤ ∑ c ∈ C, c.length := by
  rw [card_states C hpos]
  have hc : 0 < C.card := Finset.card_pos.mpr hne
  have hlen : C.card ≤ ∑ c ∈ C, c.length := by
    calc
      C.card = ∑ _c ∈ C, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun c hc => hpos c hc)
  omega

end Basics

section Automaton

variable {α : Type*} [DecidableEq α]

/-- Number of paths in the literal flower automaton for `C` labelled by `w` starting at state
`s` and ending at state `t`. -/
def ways (C : Finset (List α)) : List α → State C → State C → ℕ
  | [], s, t => if s = t then 1 else 0
  | a :: w, none, t => ∑ c : Codeword C,
      if c.val.head? = some a then ways C w (after C c 0) t else 0
  | a :: w, some ⟨c, j⟩, t =>
      if (remainder C (some ⟨c, j⟩)).head? = some a then
        ways C w (after C c (j.val + 1)) t else 0

/-- Definitional unfolding of `ways`. -/
theorem ways_def (C : Finset (List α)) (w : List α) (s t : State C) :
    ways C w s t =
      match w, s with
      | [], s => if s = t then 1 else 0
      | a :: w', none => ∑ c : Codeword C,
          if c.val.head? = some a then ways C w' (after C c 0) t else 0
      | a :: w', some ⟨c, j⟩ =>
          if (remainder C (some ⟨c, j⟩)).head? = some a then
            ways C w' (after C c (j.val + 1)) t else 0 := by
  cases w <;> cases s <;> rfl

/-- Empty-word path count checks endpoint equality. -/
@[simp] theorem ways_nil (C : Finset (List α)) (s t : State C) :
    ways C [] s t = if s = t then 1 else 0 := rfl

/-- Path count from the central root `none` sums over petals whose first symbol matches `a`. -/
theorem ways_cons_root (C : Finset (List α)) (a : α) (w : List α) (t : State C) :
    ways C (a :: w) none t =
      ∑ c : Codeword C, if c.val.head? = some a then ways C w (after C c 0) t else 0 := rfl

/-- Path count from an internal state `some ⟨c, j⟩` steps deterministically along petal `c`. -/
@[simp] theorem ways_cons_internal (C : Finset (List α)) (a : α) (w : List α)
    (c : Codeword C) (j : Fin (c.val.length - 1)) (t : State C) :
    ways C (a :: w) (some ⟨c, j⟩) t =
      if (remainder C (some ⟨c, j⟩)).head? = some a then
        ways C w (after C c (j.val + 1)) t else 0 := rfl

private theorem sum_pos_iff {β : Type*} [Fintype β] (f : β → ℕ) :
    0 < ∑ i, f i ↔ ∃ i, 0 < f i := by
  constructor
  · intro h
    by_contra hn
    have hz : ∑ i, f i = 0 := Finset.sum_eq_zero (fun i _ =>
      Nat.eq_zero_of_not_pos (fun hp => hn ⟨i, hp⟩))
    omega
  · rintro ⟨i, hi⟩
    exact hi.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

private theorem suffix_cons (C : Finset (List α)) (a : α) (w s t : List α)
    (hs : s ≠ []) :
    CodeAutomaton.ways C (a :: w) s t =
      if s.head? = some a then CodeAutomaton.ways C w s.tail t else 0 := by
  cases s with
  | nil => exact (hs rfl).elim
  | cons b s => simp [CodeAutomaton.ways_cons_cons, eq_comm]

/-- Every suffix-automaton path from the projected source lifts to a path in the literal flower
with the same projected endpoint, and conversely every flower path projects. -/
theorem path_lifting (C : Finset (List α)) (w : List α) (s : State C) (t : List α) :
    0 < CodeAutomaton.ways C w (remainder C s) t ↔
      ∃ q : State C, remainder C q = t ∧ 0 < ways C w s q := by
  induction w generalizing s with
  | nil =>
    simp only [CodeAutomaton.ways_nil, ways_nil]
    constructor
    · intro h
      have heq : remainder C s = t := by split_ifs at h with hst <;> simp_all
      exact ⟨s, heq, by simp⟩
    · rintro ⟨q, hq, h⟩
      have hs : s = q := by split_ifs at h with hsq <;> simp_all
      subst q
      simp [hq]
  | cons a w ih =>
    cases s with
    | none =>
      simp only [remainder_none, CodeAutomaton.ways_cons_root]
      rw [← Finset.sum_coe_sort C, sum_pos_iff]
      constructor
      · rintro ⟨c, hc⟩
        have ha : c.val.head? = some a := by split_ifs at hc with h <;> simp_all
        simp only [ha, ↓reduceIte] at hc
        rw [← remainder_after_zero C c] at hc
        obtain ⟨q, hq, hp⟩ := (ih (after C c 0)).mp hc
        refine ⟨q, hq, ?_⟩
        rw [ways_cons_root]
        exact (sum_pos_iff _).mpr ⟨c, by simpa [ha] using hp⟩
      · rintro ⟨q, hq, hp⟩
        rw [ways_cons_root] at hp
        obtain ⟨c, hc⟩ := (sum_pos_iff _).mp hp
        have ha : c.val.head? = some a := by split_ifs at hc with h <;> simp_all
        simp only [ha, ↓reduceIte] at hc
        refine ⟨c, ?_⟩
        simp only [ha, ↓reduceIte]
        rw [← remainder_after_zero C c]
        exact (ih (after C c 0)).mpr ⟨q, hq, hc⟩
    | some s =>
      obtain ⟨c, j⟩ := s
      rw [suffix_cons C a w _ t (remainder_internal_ne_nil C c j)]
      by_cases ha : (remainder C (some ⟨c, j⟩)).head? = some a
      · simp only [ha, ↓reduceIte]
        rw [← remainder_after_succ C c j]
        simpa only [ways_cons_internal, ha, ↓reduceIte] using ih (after C c (j.val + 1))
      · simp [ways_cons_internal, ha]

/-- The remaining suffix of every literal flower state belongs to `CodeAutomaton.states C`. -/
theorem remainder_mem_states (C : Finset (List α)) (s : State C) :
    remainder C s ∈ CodeAutomaton.states C := by
  cases s with
  | none => exact CodeAutomaton.root_mem_states C
  | some s =>
    obtain ⟨c, j⟩ := s
    apply (CodeAutomaton.mem_states_iff C _).mpr
    right
    refine ⟨c.val, c.property, ?_⟩
    have hdrop : c.val.drop (j.val + 1) = c.val.tail.drop j.val := by
      simp [List.drop_tail]
    change c.val.drop (j.val + 1) <:+ c.val.tail
    rw [hdrop]
    exact List.drop_suffix _ _

/-- Quotient projection mapping each literal flower state to its remaining suffix in
`CodeAutomaton.State C`. -/
def projection (C : Finset (List α)) (s : State C) : CodeAutomaton.State C :=
  ⟨remainder C s, remainder_mem_states C s⟩

/-- Definitional unfolding of `projection`. -/
theorem projection_def (C : Finset (List α)) (s : State C) :
    projection C s = ⟨remainder C s, remainder_mem_states C s⟩ := rfl

/-- Underlying suffix word of `projection C s`. -/
@[simp] theorem projection_val (C : Finset (List α)) (s : State C) :
    (projection C s).val = remainder C s := rfl

/-- Every suffix-automaton state is hit by `projection C`. -/
theorem projection_surjective (C : Finset (List α)) :
    Function.Surjective (projection C) := by
  intro s
  rcases (CodeAutomaton.mem_states_iff C s.val).mp s.property with hs | ⟨c, hc, p, hp⟩
  · refine ⟨none, ?_⟩
    apply Subtype.ext
    exact hs.symm
  · by_cases hs : s.val = []
    · refine ⟨none, ?_⟩
      apply Subtype.ext
      exact hs.symm
    have hlen := congrArg List.length hp
    have hpos : 0 < s.val.length := List.length_pos_iff.mpr hs
    have hj : p.length < c.length - 1 := by
      simp only [List.length_append, List.length_tail] at hlen
      omega
    refine ⟨some ⟨⟨c, hc⟩, ⟨p.length, hj⟩⟩, ?_⟩
    apply Subtype.ext
    change c.drop (p.length + 1) = s.val
    have hdrop : c.drop (p.length + 1) = c.tail.drop p.length := by
      simp [List.drop_tail]
    rw [hdrop, ← hp]
    simp

/-- Path-count transition matrix of the literal flower automaton on word `w`. -/
def transition (C : Finset (List α)) (w : List α) : Matrix (State C) (State C) ℕ :=
  ways C w

/-- Definitional unfolding of `transition`. -/
theorem transition_def (C : Finset (List α)) (w : List α) :
    transition C w = ways C w := rfl

/-- Entrywise evaluation of `transition C w`. -/
theorem transition_apply (C : Finset (List α)) (w : List α) (s t : State C) :
    transition C w s t = ways C w s t := rfl

/-- The empty word induces the identity transition matrix on the literal flower automaton. -/
@[simp] theorem transition_nil (C : Finset (List α)) : transition C [] = 1 := by
  ext s t
  simp [transition_apply, ways_nil, Matrix.one_apply]

/-- Concatenation path-counting identity summed over intermediate literal flower states. -/
theorem ways_append_sum (C : Finset (List α)) (u v : List α) (s t : State C) :
    ways C (u ++ v) s t = ∑ q : State C, ways C u s q * ways C v q t := by
  induction u generalizing s with
  | nil => simp [ways_nil]
  | cons a u ih =>
    cases s with
    | none =>
      simp only [List.cons_append, ways_cons_root, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      by_cases ha : c.val.head? = some a
      · simpa [ha] using ih (after C c 0)
      · simp [ha]
    | some s =>
      obtain ⟨c, j⟩ := s
      simp only [List.cons_append, ways_cons_internal]
      by_cases ha : (remainder C (some ⟨c, j⟩)).head? = some a
      · simpa [ha] using ih (after C c (j.val + 1))
      · simp [ha]

/-- Literal flower transition matrices are multiplicative under word concatenation. -/
@[simp] theorem transition_append (C : Finset (List α)) (u v : List α) :
    transition C (u ++ v) = transition C u * transition C v := by
  ext s t
  exact ways_append_sum C u v s t

/-- Every literal flower path count is bounded above by the projected suffix-automaton count. -/
theorem ways_le_projected (C : Finset (List α)) (w : List α) (s t : State C) :
    ways C w s t ≤ CodeAutomaton.ways C w (remainder C s) (remainder C t) := by
  induction w generalizing s with
  | nil =>
    by_cases h : s = t
    · subst t; simp
    · simp [h]
  | cons a w ih =>
    cases s with
    | none =>
      simp only [ways_cons_root, remainder_none, CodeAutomaton.ways_cons_root]
      rw [← Finset.sum_coe_sort C]
      apply Finset.sum_le_sum
      intro c _
      by_cases ha : c.val.head? = some a
      · simpa [ha] using ih (after C c 0)
      · simp [ha]
    | some s =>
      obtain ⟨c, j⟩ := s
      rw [suffix_cons C a w _ _ (remainder_internal_ne_nil C c j)]
      simp only [ways_cons_internal]
      by_cases ha : (remainder C (some ⟨c, j⟩)).head? = some a
      · simpa only [ha, ↓reduceIte, remainder_after_succ] using ih (after C c (j.val + 1))
      · simp [ha]

/-- Every literal flower transition matrix entry of a uniquely decipherable code is at most `1`. -/
theorem transition_binary (C : Finset (List α)) (hcode : IsCode C)
    (w : List α) (s t : State C) : transition C w s t ≤ 1 :=
  (ways_le_projected C w s t).trans (CodeAutomaton.ways_le_one C hcode w _ _)

/-- The killing languages of the literal flower automaton and its suffix quotient coincide for any
finite set of words. -/
theorem transition_zero_iff_suffix (C : Finset (List α)) (w : List α) :
    transition C w = 0 ↔ CodeAutomaton.transition C w = 0 := by
  constructor
  · intro hz
    ext s t
    apply Nat.eq_zero_of_not_pos
    intro hp
    obtain ⟨q, hq⟩ := projection_surjective C s
    have hval : remainder C q = s.val := congrArg Subtype.val hq
    rw [CodeAutomaton.transition_apply, ← hval] at hp
    obtain ⟨q', _, hpath⟩ := (path_lifting C w q t.val).mp hp
    have hzero : ways C w q q' = 0 := by
      simpa [transition_apply] using congrFun (congrFun hz q) q'
    omega
  · intro hz
    ext s t
    have hle := ways_le_projected C w s t
    have hzero : CodeAutomaton.ways C w (remainder C s) (remainder C t) = 0 := by
      simpa [CodeAutomaton.transition_apply, projection_def] using
        congrFun (congrFun hz (projection C s)) (projection C t)
    change ways C w s t = 0
    omega

/-- The zero literal flower transition matrix characterizes uncompletable words when `C` contains
no empty codeword. -/
theorem transition_zero_iff (C : Finset (List α))
    (hpos : ∀ c ∈ C, c ≠ []) (w : List α) :
    transition C w = 0 ↔ ¬ Completable C w :=
  (transition_zero_iff_suffix C w).trans (CodeAutomaton.transition_zero_iff C hpos w)

/-- Summing flower path counts over all endpoints projected to a suffix state yields the suffix
automaton path count. -/
theorem aggregate_paths (C : Finset (List α)) (w : List α)
    (s : State C) (t : CodeAutomaton.State C) :
    (∑ q : State C, ways C w s q * if projection C q = t then 1 else 0) =
      CodeAutomaton.ways C w (remainder C s) t.val := by
  induction w generalizing s with
  | nil =>
    rw [Finset.sum_eq_single s]
    · simp [projection_def, Subtype.ext_iff]
    · intro q _ hq
      simp [Ne.symm hq]
    · simp
  | cons a w ih =>
    cases s with
    | none =>
      simp only [ways_cons_root, remainder_none, CodeAutomaton.ways_cons_root, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_coe_sort C]
      apply Finset.sum_congr rfl
      intro c _
      by_cases ha : c.val.head? = some a
      · simpa [ha] using ih (after C c 0)
      · simp [ha]
    | some s =>
      obtain ⟨c, j⟩ := s
      rw [suffix_cons C a w _ _ (remainder_internal_ne_nil C c j)]
      simp only [ways_cons_internal]
      by_cases ha : (remainder C (some ⟨c, j⟩)).head? = some a
      · simpa only [ha, ↓reduceIte, remainder_after_succ] using ih (after C c (j.val + 1))
      · simp [ha]

/-- Boolean intertwining matrix projecting literal flower states onto suffix-automaton states. -/
def quotientMatrix (C : Finset (List α)) : Matrix (State C) (CodeAutomaton.State C) ℕ :=
  fun s t => if projection C s = t then 1 else 0

/-- Definitional unfolding of `quotientMatrix`. -/
theorem quotientMatrix_def (C : Finset (List α)) :
    quotientMatrix C = fun s t => if projection C s = t then 1 else 0 := rfl

/-- Entrywise evaluation of `quotientMatrix`. -/
theorem quotientMatrix_apply (C : Finset (List α)) (s : State C) (t : CodeAutomaton.State C) :
    quotientMatrix C s t = if projection C s = t then 1 else 0 := rfl

/-- The literal flower transition matrices satisfy the quotient intertwining law with the suffix
automaton transition matrices. -/
theorem transition_quotient (C : Finset (List α)) (w : List α) :
    transition C w * quotientMatrix C = quotientMatrix C * CodeAutomaton.transition C w := by
  ext s t
  change (∑ q, ways C w s q * if projection C q = t then 1 else 0) = _
  rw [aggregate_paths]
  simp only [Matrix.mul_apply, quotientMatrix_apply, CodeAutomaton.transition_apply]
  rw [Finset.sum_eq_single (projection C s)]
  · simp
  · intro q _ hq
    simp [Ne.symm hq]
  · simp

/-- The suffix-automaton state count never exceeds the literal flower state count. -/
theorem card_suffix_states_le_flower (C : Finset (List α)) :
    Fintype.card (CodeAutomaton.State C) ≤ Fintype.card (State C) :=
  Fintype.card_le_of_surjective (projection C) (projection_surjective C)

end Automaton

end FlowerAutomaton

end Papers.arxiv_2609_30817
