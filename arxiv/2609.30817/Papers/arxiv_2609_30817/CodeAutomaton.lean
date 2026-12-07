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

public import Papers.arxiv_2609_30817.Statement
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith

/-!
# Suffix Automaton and Path Matrices (`arXiv:2609.30817v2`)

Suffix automaton of an arbitrary finite code over `α`, modeling the flower automaton quotient on
proper codeword suffixes together with the central root state `[]`. Defines recursive path counts
`ways`, reachable suffix states `states`/`State`, and path-count transition matrices `transition`,
and proves unambiguity (`ways_le_one`, `transition_binary`) and factor-absence equivalence
(`transition_zero_iff`).

## Main declarations

* `Papers.arxiv_2609_30817.CodeAutomaton.ways`,
  `Papers.arxiv_2609_30817.CodeAutomaton.ways_def`,
  `Papers.arxiv_2609_30817.CodeAutomaton.ways_nil`,
  `Papers.arxiv_2609_30817.CodeAutomaton.ways_cons_cons`,
  `Papers.arxiv_2609_30817.CodeAutomaton.ways_cons_root`,
  `Papers.arxiv_2609_30817.CodeAutomaton.ways_suffix`,
  `Papers.arxiv_2609_30817.CodeAutomaton.ways_prefix`
* `Papers.arxiv_2609_30817.CodeAutomaton.path_to_root_factorization`,
  `Papers.arxiv_2609_30817.CodeAutomaton.ways_append_lower`,
  `Papers.arxiv_2609_30817.CodeAutomaton.codeword_path`,
  `Papers.arxiv_2609_30817.CodeAutomaton.concatenation_path`,
  `Papers.arxiv_2609_30817.CodeAutomaton.ways_to_root_le_one`,
  `Papers.arxiv_2609_30817.CodeAutomaton.ways_le_one`
* `Papers.arxiv_2609_30817.CodeAutomaton.states`,
  `Papers.arxiv_2609_30817.CodeAutomaton.states_def`,
  `Papers.arxiv_2609_30817.CodeAutomaton.root_mem_states`,
  `Papers.arxiv_2609_30817.CodeAutomaton.mem_states_iff`,
  `Papers.arxiv_2609_30817.CodeAutomaton.tail_mem_states`,
  `Papers.arxiv_2609_30817.CodeAutomaton.code_tail_mem_states`,
  `Papers.arxiv_2609_30817.CodeAutomaton.state_length_lt`,
  `Papers.arxiv_2609_30817.CodeAutomaton.path_stays_in_states`,
  `Papers.arxiv_2609_30817.CodeAutomaton.State`,
  `Papers.arxiv_2609_30817.CodeAutomaton.State_def`
* `Papers.arxiv_2609_30817.CodeAutomaton.transition`,
  `Papers.arxiv_2609_30817.CodeAutomaton.transition_def`,
  `Papers.arxiv_2609_30817.CodeAutomaton.transition_apply`,
  `Papers.arxiv_2609_30817.CodeAutomaton.transition_nil`,
  `Papers.arxiv_2609_30817.CodeAutomaton.transition_binary`,
  `Papers.arxiv_2609_30817.CodeAutomaton.ways_append_sum`,
  `Papers.arxiv_2609_30817.CodeAutomaton.transition_append`,
  `Papers.arxiv_2609_30817.CodeAutomaton.state_reachable`,
  `Papers.arxiv_2609_30817.CodeAutomaton.positive_path_completable`,
  `Papers.arxiv_2609_30817.CodeAutomaton.transition_zero_iff`

## Source correspondence

* `code-bounds-proof.tex` (,
  `\eqref{eq:absence}`, and the flower-automaton path matrix formulation in ).
* `anc/proof/Proof/CodeAutomaton.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CodeAutomaton

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

private lemma nat_sum_pos_iff {β : Type*} (S : Finset β) (f : β → ℕ) :
    0 < ∑ x ∈ S, f x ↔ ∃ x ∈ S, 0 < f x := by
  constructor
  · intro h
    by_contra hn
    have hz : ∑ x ∈ S, f x = 0 := Finset.sum_eq_zero (fun x hx =>
      Nat.eq_zero_of_not_pos (fun hp => hn ⟨x, hx, hp⟩))
    omega
  · rintro ⟨x, hx, hp⟩
    exact hp.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx)

/-- Number of paths in the suffix automaton for `C` labelled by `w` starting at suffix `s`
and ending at suffix `t`. -/
def ways (C : Finset (List α)) : List α → List α → List α → ℕ
  | [], s, t => if s = t then 1 else 0
  | a :: w, [], t => ∑ c ∈ C, if c.head? = some a then ways C w c.tail t else 0
  | a :: w, b :: s, t => if a = b then ways C w s t else 0

/-- Definitional unfolding of `ways`. -/
theorem ways_def (C : Finset (List α)) (w s t : List α) :
    ways C w s t =
      match w, s with
      | [], s => if s = t then 1 else 0
      | a :: w', [] => ∑ c ∈ C, if c.head? = some a then ways C w' c.tail t else 0
      | a :: w', b :: s' => if a = b then ways C w' s' t else 0 := by
  cases w <;> cases s <;> rfl

/-- Path count for the empty word checks endpoint equality. -/
@[simp] theorem ways_nil (C : Finset (List α)) (s t : List α) :
    ways C [] s t = if s = t then 1 else 0 := rfl

/-- Path count from a nonempty suffix consumes its leading letter deterministically. -/
@[simp] theorem ways_cons_cons (C : Finset (List α)) (a b : α) (w s t : List α) :
    ways C (a :: w) (b :: s) t = if a = b then ways C w s t else 0 := rfl

/-- Path count from the central root `[]` sums over codewords beginning with the next symbol. -/
theorem ways_cons_root (C : Finset (List α)) (a : α) (w t : List α) :
    ways C (a :: w) [] t =
      ∑ c ∈ C, if c.head? = some a then ways C w c.tail t else 0 := rfl

/-- Consuming the starting suffix `s` returns to the central root `[]` before reading `w`. -/
@[simp] theorem ways_suffix (C : Finset (List α)) (s w t : List α) :
    ways C (s ++ w) s t = ways C w [] t := by
  induction s with
  | nil => rfl
  | cons a s ih => simpa using ih

/-- Every path ending at the centre spells its initial suffix followed by an actual concatenation
of codewords. -/
theorem path_to_root_factorization (C : Finset (List α)) (w s : List α)
    (h : 0 < ways C w s []) :
    ∃ cs : List (List α), (∀ c ∈ cs, c ∈ C) ∧ w = s ++ cs.flatten := by
  induction w generalizing s with
  | nil =>
    have hs : s = [] := by
      by_contra hn
      simp [hn] at h
    subst s
    exact ⟨[], by simp, rfl⟩
  | cons a w ih =>
    cases s with
    | nil =>
      rw [ways_cons_root] at h
      obtain ⟨c, hc, hpos⟩ := (nat_sum_pos_iff _ _).mp h
      have ha : c.head? = some a := by
        by_contra hn
        simp [hn] at hpos
      simp only [ha, ↓reduceIte] at hpos
      obtain ⟨cs, hcs, hw⟩ := ih c.tail hpos
      refine ⟨c :: cs, ?_, ?_⟩
      · simpa using And.intro hc hcs
      · cases c with
        | nil => simp at ha
        | cons b c =>
          simp only [List.head?_cons, Option.some.injEq] at ha
          subst b
          simpa using congrArg (List.cons a) hw
    | cons b s =>
      have hab : a = b := by
        by_contra hn
        simp [hn] at h
      subst b
      obtain ⟨cs, hcs, hw⟩ := ih s (by simpa using h)
      exact ⟨cs, hcs, by simpa using congrArg (List.cons a) hw⟩

/-- Cutting at any intermediate state gives an injection of path pairs into paths for the
concatenated word. -/
theorem ways_append_lower (C : Finset (List α)) (u v s t q : List α) :
    ways C u s q * ways C v q t ≤ ways C (u ++ v) s t := by
  induction u generalizing s with
  | nil =>
    simp only [List.nil_append, ways_nil]
    split_ifs with h
    · subst s
      simp
    · simp
  | cons a u ih =>
    cases s with
    | nil =>
      simp only [List.cons_append, ways_cons_root, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro c _
      by_cases h : c.head? = some a
      · simpa [h] using ih c.tail
      · simp [h]
    | cons b s =>
      simp only [List.cons_append, ways_cons_cons]
      by_cases h : a = b
      · simpa [h] using ih s
      · simp [h]

/-- Every nonempty codeword in `C` labels at least one closed path from the centre to itself. -/
theorem codeword_path (C : Finset (List α)) (c : List α) (hc : c ∈ C)
    (hne : c ≠ []) : 0 < ways C c [] [] := by
  cases c with
  | nil => exact (hne rfl).elim
  | cons a c =>
    rw [ways_cons_root]
    apply (nat_sum_pos_iff _ _).mpr
    refine ⟨a :: c, hc, ?_⟩
    have ht : ways C c c [] = 1 := by simpa using ways_suffix C c [] []
    simp [ht]

/-- Any concatenation of nonempty codewords in `C` labels a closed path at the centre. -/
theorem concatenation_path (C : Finset (List α))
    (hpos : ∀ c ∈ C, c ≠ []) (cs : List (List α))
    (hcs : ∀ c ∈ cs, c ∈ C) : 0 < ways C cs.flatten [] [] := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc : c ∈ C := hcs c (by simp)
    have ht := ih (fun x hx => hcs x (by simp [hx]))
    exact (Nat.mul_pos (codeword_path C c hc (hpos c hc)) ht).trans_le
      (ways_append_lower C c cs.flatten [] [] [])

omit [DecidableEq α] in
private lemma head_tail_eq {a : α} {c : List α} (h : c.head? = some a) :
    a :: c.tail = c := by
  cases c with
  | nil => simp at h
  | cons b c => simp_all

/-- Unique decipherability makes the path count to the centre binary, even when the initial
state is an arbitrary suffix. -/
theorem ways_to_root_le_one (C : Finset (List α)) (hcode : Target.IsCode C)
    (w s : List α) : ways C w s [] ≤ 1 := by
  induction w generalizing s with
  | nil => simp only [ways_nil]; split_ifs <;> omega
  | cons a w ih =>
    cases s with
    | cons b s =>
      simp only [ways_cons_cons]
      split_ifs
      · exact ih s
      · omega
    | nil =>
      rw [ways_cons_root]
      by_cases hp : ∃ c ∈ C, c.head? = some a ∧ 0 < ways C w c.tail []
      · obtain ⟨c, hc, hca, hcp⟩ := hp
        obtain ⟨cs, hcs, hwc⟩ := path_to_root_factorization C w c.tail hcp
        rw [Finset.sum_eq_single c]
        · simpa [hca] using ih c.tail
        · intro d hd hdc
          by_cases hda : d.head? = some a
          · simp only [hda, ↓reduceIte]
            by_contra hn
            obtain ⟨ds, hds, hwd⟩ := path_to_root_factorization C w d.tail
              (Nat.pos_of_ne_zero hn)
            have heq : (c :: cs).flatten = (d :: ds).flatten := by
              have hc' := congrArg (List.cons a) hwc
              have hd' := congrArg (List.cons a) hwd
              rw [← List.cons_append, head_tail_eq hca] at hc'
              rw [← List.cons_append, head_tail_eq hda] at hd'
              simpa only [List.flatten_cons] using hc'.symm.trans hd'
            rw [Target.isCode_def] at hcode
            have heq' := hcode (c :: cs) (d :: ds)
              (by simpa using And.intro hc hcs)
              (by simpa using And.intro hd hds) heq
            exact hdc (List.cons.inj heq').1.symm
          · simp [hda]
        · exact fun hn => (hn hc).elim
      · have hz : ∀ c ∈ C,
            (if c.head? = some a then ways C w c.tail [] else 0) = 0 := by
          intro c hc
          split_ifs with ha
          · exact Nat.eq_zero_of_not_pos (fun ht => hp ⟨c, hc, ha, ht⟩)
          · rfl
        rw [Finset.sum_eq_zero hz]
        omega

/-- Appending the final suffix turns a path into one ending at the centre; consequently every
transition entry is zero or one for a code. -/
theorem ways_le_one (C : Finset (List α)) (hcode : Target.IsCode C)
    (w s t : List α) : ways C w s t ≤ 1 := by
  have hl := ways_append_lower C w t s [] t
  have ht : ways C t t [] = 1 := by
    simpa using ways_suffix C t [] []
  rw [ht, mul_one] at hl
  exact hl.trans (ways_to_root_le_one C hcode (w ++ t) s)

/-- Finite set of suffix-automaton states: the central root `[]` together with all suffixes of
tails of codewords in `C`. -/
def states (C : Finset (List α)) : Finset (List α) :=
  insert [] (C.biUnion fun c => c.tail.tails.toFinset)

/-- Definitional unfolding of `states`. -/
theorem states_def (C : Finset (List α)) :
    states C = insert [] (C.biUnion fun c => c.tail.tails.toFinset) := rfl

/-- The central root `[]` always belongs to `states C`. -/
@[simp] theorem root_mem_states (C : Finset (List α)) : [] ∈ states C := by
  simp [states]

/-- Membership characterization for `states C`. -/
theorem mem_states_iff (C : Finset (List α)) (s : List α) :
    s ∈ states C ↔ s = [] ∨ ∃ c ∈ C, s <:+ c.tail := by
  simp [states, List.mem_tails]

/-- Removing the first symbol of a state remains inside `states C`. -/
theorem tail_mem_states (C : Finset (List α)) (s : List α) (hs : s ∈ states C) :
    s.tail ∈ states C := by
  rw [mem_states_iff] at hs ⊢
  rcases hs with rfl | ⟨c, hc, hsc⟩
  · simp
  · exact Or.inr ⟨c, hc, (List.tail_suffix s).trans hsc⟩

/-- The tail of any codeword in `C` belongs to `states C`. -/
theorem code_tail_mem_states (C : Finset (List α)) (c : List α) (hc : c ∈ C) :
    c.tail ∈ states C :=
  (mem_states_iff C c.tail).mpr (Or.inr ⟨c, hc, ⟨[], by simp⟩⟩)

/-- Every state has length strictly less than any positive upper bound `k` on codeword lengths. -/
theorem state_length_lt (C : Finset (List α)) (k : ℕ) (hk : 0 < k)
    (hbound : ∀ c ∈ C, c.length ≤ k) (s : List α) (hs : s ∈ states C) :
    s.length < k := by
  rw [mem_states_iff] at hs
  rcases hs with rfl | ⟨c, hc, hsc⟩
  · simpa using hk
  · have hsub := hsc.length_le
    have hlen := hbound c hc
    simp only [List.length_tail] at *
    omega

/-- Any path starting in `states C` terminates in `states C`. -/
theorem path_stays_in_states (C : Finset (List α)) (w s t : List α)
    (hs : s ∈ states C) (hp : 0 < ways C w s t) : t ∈ states C := by
  induction w generalizing s with
  | nil =>
    by_cases hst : s = t
    · simpa [hst] using hs
    · simp [hst] at hp
  | cons a w ih =>
    cases s with
    | nil =>
      rw [ways_cons_root] at hp
      obtain ⟨c, hc, hcpos⟩ := (nat_sum_pos_iff _ _).mp hp
      by_cases ha : c.head? = some a
      · exact ih c.tail (code_tail_mem_states C c hc) (by simpa [ha] using hcpos)
      · simp [ha] at hcpos
    | cons b s =>
      by_cases hab : a = b
      · exact ih s (tail_mem_states C (b :: s) hs) (by simpa [hab] using hp)
      · simp [hab] at hp

/-- Subtype of valid suffix-automaton states for `C`. -/
abbrev State (C : Finset (List α)) := {s // s ∈ states C}

/-- Definitional unfolding of `State`. -/
theorem State_def (C : Finset (List α)) :
    State C = {s // s ∈ states C} := rfl

/-- Path-count transition matrix of the suffix automaton for `C` on word `w`. -/
def transition (C : Finset (List α)) (w : List α) : Matrix (State C) (State C) ℕ :=
  fun s t => ways C w s.val t.val

/-- Definitional unfolding of `transition`. -/
theorem transition_def (C : Finset (List α)) (w : List α) :
    transition C w = fun s t => ways C w s.val t.val := rfl

/-- Entrywise evaluation of `transition C w`. -/
theorem transition_apply (C : Finset (List α)) (w : List α) (s t : State C) :
    transition C w s t = ways C w s.val t.val := rfl

/-- The empty word induces the identity transition matrix. -/
@[simp] theorem transition_nil (C : Finset (List α)) : transition C [] = 1 := by
  ext s t
  simp only [transition, ways_nil, Matrix.one_apply]
  simp only [Subtype.ext_iff]

/-- Every transition matrix entry of a uniquely decipherable code is at most `1`. -/
theorem transition_binary (C : Finset (List α)) (hcode : Target.IsCode C)
    (w : List α) (s t : State C) : transition C w s t ≤ 1 :=
  ways_le_one C hcode w s.val t.val

/-- Concatenation path-counting identity summed over intermediate states in `State C`. -/
theorem ways_append_sum (C : Finset (List α)) (u v s t : List α)
    (hs : s ∈ states C) :
    ways C (u ++ v) s t =
      ∑ q : State C, ways C u s q.val * ways C v q.val t := by
  induction u generalizing s with
  | nil =>
    simp only [List.nil_append, ways_nil]
    symm
    rw [Finset.sum_eq_single (⟨s, hs⟩ : State C)]
    · simp
    · intro q _ hne
      have hsq : s ≠ q.val := by
        intro h
        apply hne
        exact Subtype.ext h.symm
      simp [hsq]
    · simp
  | cons a u ih =>
    cases s with
    | nil =>
      simp only [List.cons_append, ways_cons_root, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c hc
      by_cases ha : c.head? = some a
      · simpa [ha] using ih c.tail (code_tail_mem_states C c hc)
      · simp [ha]
    | cons b s =>
      simp only [List.cons_append, ways_cons_cons]
      by_cases hab : a = b
      · simpa [hab] using ih s (tail_mem_states C (b :: s) hs)
      · simp [hab]

/-- Transition matrices are multiplicative under word concatenation. -/
@[simp] theorem transition_append (C : Finset (List α)) (u v : List α) :
    transition C (u ++ v) = transition C u * transition C v := by
  ext s t
  exact ways_append_sum C u v s.val t.val s.property

/-- Reading a prefix `u` from `u ++ s` reaches state `s` in one way. -/
@[simp] theorem ways_prefix (C : Finset (List α)) (u s : List α) :
    ways C u (u ++ s) s = 1 := by
  induction u with
  | nil => simp
  | cons a u ih => simpa using ih

/-- Every state in `State C` is reachable from the central root `[]`. -/
theorem state_reachable (C : Finset (List α)) (s : State C) :
    ∃ u, 0 < ways C u [] s.val := by
  rcases (mem_states_iff C s.val).mp s.property with hs | ⟨c, hc, hsc⟩
  · exact ⟨[], by simp [hs]⟩
  · by_cases hs : s.val = []
    · exact ⟨[], by simp [hs]⟩
    cases c with
    | nil =>
      have hlen := hsc.length_le
      simp only [List.tail_nil, List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at hlen
      exact (hs hlen).elim
    | cons a c =>
      obtain ⟨p, hp⟩ := hsc
      refine ⟨a :: p, ?_⟩
      rw [ways_cons_root]
      apply (nat_sum_pos_iff _ _).mpr
      refine ⟨a :: c, hc, ?_⟩
      simp only [List.head?_cons, ↓reduceIte, List.tail_cons]
      change p ++ s.val = c at hp
      rw [← hp, ways_prefix]
      omega

/-- Any positive transition entry witnesses that `w` is completable with respect to `C`. -/
theorem positive_path_completable (C : Finset (List α)) (w : List α)
    (s t : State C) (h : 0 < transition C w s t) : Target.Completable C w := by
  obtain ⟨u, hu⟩ := state_reachable C s
  have hwt : 0 < ways C (w ++ t.val) s.val [] := by
    have ht : ways C t.val t.val [] = 1 := by simpa using ways_suffix C t.val [] []
    have hl := ways_append_lower C w t.val s.val [] t.val
    rw [ht, mul_one] at hl
    exact h.trans_le hl
  have hall : 0 < ways C (u ++ (w ++ t.val)) [] [] :=
    (Nat.mul_pos hu hwt).trans_le (ways_append_lower C u (w ++ t.val) [] [] s.val)
  obtain ⟨cs, hcs, heq⟩ := path_to_root_factorization C _ [] hall
  rw [Target.completable_def]
  refine ⟨cs, hcs, u, t.val, ?_⟩
  simpa only [List.nil_append, List.append_assoc] using heq

/-- The zero transition matrix characterizes uncompletable words when `C` contains no empty
codeword. -/
theorem transition_zero_iff (C : Finset (List α))
    (hpos : ∀ c ∈ C, c ≠ []) (w : List α) :
    transition C w = 0 ↔ ¬ Target.Completable C w := by
  constructor
  · intro hz hcomp
    rw [Target.completable_def] at hcomp
    obtain ⟨cs, hcs, u, v, heq⟩ := hcomp
    have hp := concatenation_path C hpos cs hcs
    let o : State C := ⟨[], root_mem_states C⟩
    have hentry : transition C cs.flatten o o = 0 := by
      rw [← heq, transition_append, transition_append, hz, mul_zero, zero_mul]
      rfl
    exact (Nat.ne_of_gt hp) hentry
  · intro hn
    ext s t
    exact Nat.eq_zero_of_not_pos (fun hp => hn (positive_path_completable C w s t hp))

end CodeAutomaton

end Papers.arxiv_2609_30817
