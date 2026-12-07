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

public import Papers.arxiv_2609_30817.CycleCompression
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

/-!
# Code Input-Size and Automaton State Bounds (`arXiv:2609.30817v2`)

Total-length and maximum-length bounds for an explicitly given finite code `C`, cardinality and
total suffix-storage bounds for the concrete suffix-automaton state set `states C` / `State C`,
quadratic bounds on the padding exponent `longPowerLength`, and logarithmic bit-size bounds for
state indices.

## Main declarations

* `Papers.arxiv_2609_30817.CodeAutomaton.totalLength`,
  `Papers.arxiv_2609_30817.CodeAutomaton.totalLength_def`
* `Papers.arxiv_2609_30817.CodeAutomaton.maxLength`,
  `Papers.arxiv_2609_30817.CodeAutomaton.maxLength_def`
* `Papers.arxiv_2609_30817.CodeAutomaton.word_length_le_totalLength`,
  `Papers.arxiv_2609_30817.CodeAutomaton.maxLength_le_totalLength`,
  `Papers.arxiv_2609_30817.CodeAutomaton.word_length_le_maxLength`,
  `Papers.arxiv_2609_30817.CodeAutomaton.totalLength_pos`,
  `Papers.arxiv_2609_30817.CodeAutomaton.maxLength_pos`,
  `Papers.arxiv_2609_30817.CodeAutomaton.code_card_le_totalLength`,
  `Papers.arxiv_2609_30817.CodeAutomaton.pure_length_le_maxLength`,
  `Papers.arxiv_2609_30817.CodeAutomaton.pure_length_le_totalLength`,
  `Papers.arxiv_2609_30817.CodeAutomaton.longPowerLength_le_square`
* `Papers.arxiv_2609_30817.CodeAutomaton.states_eq_biUnion`,
  `Papers.arxiv_2609_30817.CodeAutomaton.states_card_le_totalLength`,
  `Papers.arxiv_2609_30817.CodeAutomaton.state_card_le_totalLength`,
  `Papers.arxiv_2609_30817.CodeAutomaton.states_storage_le`,
  `Papers.arxiv_2609_30817.CodeAutomaton.states_storage_le_square`,
  `Papers.arxiv_2609_30817.CodeAutomaton.state_index_bits`

## Source correspondence

* `code-bounds-proof.tex` (definitions of $L$ and $k$ in
  Section 1; ; Section 3 , ,
  and `\eqref{eq:bits}` bounding $|Q| \le L$ and register bit lengths in the suffix-automaton
  implementation; and ).
* `anc/proof/Proof/InputBounds.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CodeAutomaton

open scoped BigOperators

section GeneralAlphabet

variable {α : Type*}

/-- Total number of symbols in the explicitly supplied code `C`. -/
def totalLength (C : Finset (List α)) : ℕ := ∑ c ∈ C, c.length

/-- Definitional unfolding of `totalLength`. -/
theorem totalLength_def (C : Finset (List α)) :
    totalLength C = ∑ c ∈ C, c.length := rfl

/-- Maximum codeword length in `C` (defaulting to `0` when `C` is empty). -/
def maxLength (C : Finset (List α)) : ℕ := C.sup List.length

/-- Definitional unfolding of `maxLength`. -/
theorem maxLength_def (C : Finset (List α)) :
    maxLength C = C.sup List.length := rfl

/-- Every codeword in `C` has length at most `totalLength C`. -/
theorem word_length_le_totalLength (C : Finset (List α))
    (c : List α) (hc : c ∈ C) : c.length ≤ totalLength C := by
  rw [totalLength_def]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hc

/-- The maximum codeword length `maxLength C` is at most `totalLength C`. -/
theorem maxLength_le_totalLength (C : Finset (List α)) :
    maxLength C ≤ totalLength C := by
  rw [maxLength_def]
  exact Finset.sup_le (fun c hc ↦ word_length_le_totalLength C c hc)

/-- Every codeword in `C` has length at most `maxLength C`. -/
theorem word_length_le_maxLength (C : Finset (List α))
    (c : List α) (hc : c ∈ C) : c.length ≤ maxLength C := by
  rw [maxLength_def]
  exact Finset.le_sup hc

/-- A nonempty set of nonempty codewords has positive `totalLength`. -/
theorem totalLength_pos (C : Finset (List α)) (hne : C.Nonempty)
    (hpos : ∀ c ∈ C, 0 < c.length) : 0 < totalLength C := by
  obtain ⟨c, hc⟩ := hne
  exact (hpos c hc).trans_le (word_length_le_totalLength C c hc)

/-- A nonempty set of nonempty codewords has positive `maxLength`. -/
theorem maxLength_pos (C : Finset (List α)) (hne : C.Nonempty)
    (hpos : ∀ c ∈ C, 0 < c.length) : 0 < maxLength C := by
  obtain ⟨c, hc⟩ := hne
  exact (hpos c hc).trans_le (word_length_le_maxLength C c hc)

/-- When every codeword in `C` is nonempty, `C.card ≤ totalLength C`. -/
theorem code_card_le_totalLength (C : Finset (List α))
    (hpos : ∀ c ∈ C, 0 < c.length) : C.card ≤ totalLength C := by
  rw [totalLength_def]
  simpa using Finset.sum_le_sum (s := C)
    (f := fun _ ↦ 1) (g := List.length) (fun c hc ↦ hpos c hc)

/-- Any pure power `a ^ (r + 1)` in `C` satisfies `r + 1 ≤ maxLength C`. -/
theorem pure_length_le_maxLength (C : Finset (List α)) (a : α) (r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) : r + 1 ≤ maxLength C := by
  simpa using word_length_le_maxLength C _ hpow

/-- Any pure power `a ^ (r + 1)` in `C` satisfies `r + 1 ≤ totalLength C`. -/
theorem pure_length_le_totalLength (C : Finset (List α)) (a : α) (r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) : r + 1 ≤ totalLength C := by
  simpa using word_length_le_totalLength C _ hpow

/-- The padding exponent `longPowerLength k r` is at most `2 * (totalLength C) ^ 2` when
`k ≤ totalLength C` and `a ^ (r + 1) ∈ C`. -/
theorem longPowerLength_le_square (C : Finset (List α)) (a : α) (k r : ℕ)
    (hk : k ≤ totalLength C) (hpow : List.replicate (r + 1) a ∈ C) :
    longPowerLength k r ≤ 2 * (totalLength C) ^ 2 := by
  have hr := pure_length_le_totalLength C a r hpow
  rw [longPowerLength_def]
  calc
    2 * k * (r + 1) ≤ 2 * totalLength C * totalLength C :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk) hr
    _ = 2 * (totalLength C) ^ 2 := by ring

end GeneralAlphabet

section AutomatonStates

variable {α : Type*} [DecidableEq α]

/-- When `C` is nonempty, the root `[]` already lies in the suffix-tail union, so `states C`
equals the `biUnion` of all codeword tail suffixes. -/
theorem states_eq_biUnion (C : Finset (List α)) (hne : C.Nonempty) :
    states C = C.biUnion (fun c ↦ c.tail.tails.toFinset) := by
  rw [states_def]
  apply Finset.insert_eq_of_mem
  obtain ⟨c, hc⟩ := hne
  exact Finset.mem_biUnion.mpr ⟨c, hc, by simp [List.mem_tails]⟩

/-- Identifying coincident suffixes can only reduce the number of states:
`(states C).card ≤ totalLength C`. -/
theorem states_card_le_totalLength (C : Finset (List α)) (hne : C.Nonempty)
    (hpos : ∀ c ∈ C, 0 < c.length) : (states C).card ≤ totalLength C := by
  rw [states_eq_biUnion C hne, totalLength_def]
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro c hc
  have h := c.tail.tails.toFinset_card_le
  simp only [List.length_tails, List.length_tail] at h
  have hp := hpos c hc
  omega

/-- The subtype `State C` of suffix-automaton states has cardinality at most `totalLength C`. -/
theorem state_card_le_totalLength (C : Finset (List α)) (hne : C.Nonempty)
    (hpos : ∀ c ∈ C, 0 < c.length) : Fintype.card (State C) ≤ totalLength C := by
  simpa only [Fintype.card_coe] using states_card_le_totalLength C hne hpos

/-- Storing every state in `states C` explicitly as a suffix occupies at most
`totalLength C * k` symbols when every codeword has length at most `k`. -/
theorem states_storage_le (C : Finset (List α)) (k : ℕ) (hk : 0 < k)
    (hne : C.Nonempty) (hpos : ∀ c ∈ C, 0 < c.length)
    (hbound : ∀ c ∈ C, c.length ≤ k) :
    (∑ s ∈ states C, s.length) ≤ totalLength C * k := by
  calc
    (∑ s ∈ states C, s.length) ≤ ∑ _s ∈ states C, k :=
      Finset.sum_le_sum (fun s hs ↦ (state_length_lt C k hk hbound s hs).le)
    _ = (states C).card * k := by simp
    _ ≤ totalLength C * k := Nat.mul_le_mul_right _
      (states_card_le_totalLength C hne hpos)

/-- Total symbol length of all suffix states in `states C` is at most `(totalLength C) ^ 2`. -/
theorem states_storage_le_square (C : Finset (List α)) (hne : C.Nonempty)
    (hpos : ∀ c ∈ C, 0 < c.length) :
    (∑ s ∈ states C, s.length) ≤ (totalLength C) ^ 2 := by
  simpa [pow_two] using states_storage_le C (totalLength C)
    (totalLength_pos C hne hpos) hne hpos (word_length_le_totalLength C)

/-- A numerical state index requires at most `Nat.size (totalLength C)` bits. -/
theorem state_index_bits (C : Finset (List α)) (hne : C.Nonempty)
    (hpos : ∀ c ∈ C, 0 < c.length) (i : Fin (Fintype.card (State C))) :
    Nat.size i.val ≤ Nat.size (totalLength C) :=
  Nat.size_le_size (i.isLt.le.trans (state_card_le_totalLength C hne hpos))

end AutomatonStates

end CodeAutomaton

end Papers.arxiv_2609_30817
