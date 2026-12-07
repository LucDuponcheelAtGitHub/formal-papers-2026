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
public import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Rat.Cast.Order

/-!
# Finite Kraft Completeness Criterion (`arXiv:2609.30817v2`)

Finite maximum-principle proof of the equality case of the Kraft completeness criterion for finite
uniquely decipherable codes, proved under standard Lean axioms without generating series,
measure theory, or spectral theory.

## Main declarations

* `Papers.arxiv_2609_30817.KraftCompleteness.bounded_harmonic_zero`
* `Papers.arxiv_2609_30817.CodeAutomaton.kraft_eigenvector`
* `Papers.arxiv_2609_30817.CodeAutomaton.kraft_balance_complete`
* `Papers.arxiv_2609_30817.CodeAutomaton.kraft_eq_one_balance`
* `Papers.arxiv_2609_30817.CodeAutomaton.kraft_eq_one_complete`

## Source correspondence

* `code-bounds-proof.tex` ( in
  Appendix ).
* `anc/proof/Proof/KraftCompleteness.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace KraftCompleteness

open scoped BigOperators

/-- A bounded natural-valued harmonic function on a free monoid cannot have a word that sends
every prefix to zero unless the function vanishes at the empty word. Its maximum is attained, and
harmonicity propagates that maximum along arbitrary continuations. -/
theorem bounded_harmonic_zero {α : Type*} [Fintype α]
    (f : List α → ℕ) (bound : ℕ) (hb : ∀ w, f w ≤ bound)
    (hh : ∀ w, ∑ a : α, f (w ++ [a]) = Fintype.card α * f w)
    (z : List α) (hz : ∀ w, f (w ++ z) = 0) : f [] = 0 := by
  classical
  let P : ℕ → Prop := fun m => ∃ w, f w = m
  let M := Nat.findGreatest P bound
  have hm : P M := Nat.findGreatest_spec (hb []) ⟨[], rfl⟩
  have hmax : ∀ w, f w ≤ M := fun w => Nat.le_findGreatest (hb w) ⟨w, rfl⟩
  have hstep (w : List α) (hw : f w = M) (a : α) : f (w ++ [a]) = M := by
    have hs : (∑ b : α, f (w ++ [b])) = ∑ _b : α, M := by
      rw [hh, hw]
      simp
    exact (Finset.sum_eq_sum_iff_of_le (fun b _ => hmax (w ++ [b]))).mp hs a
      (Finset.mem_univ a)
  have hext (v : List α) : ∀ w, f w = M → f (w ++ v) = M := by
    induction v with
    | nil => simp
    | cons a v ih =>
      intro w hw
      simpa [List.append_assoc] using ih (w ++ [a]) (hstep w hw a)
  obtain ⟨w, hw⟩ := hm
  have hm0 : M = 0 := (hext z w hw).symm.trans (hz w)
  exact Nat.eq_zero_of_le_zero (by simpa [hm0] using hmax [])

end KraftCompleteness

namespace CodeAutomaton

open scoped BigOperators

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [Fintype α] in
private theorem delta_weight (C : Finset (List α)) (h : State C → ℕ)
    (t : List α) (ht : t ∈ states C) :
    (∑ q : State C, (if t = q.val then 1 else 0) * h q) = h ⟨t, ht⟩ := by
  have heq (q : State C) : t = q.val ↔ (⟨t, ht⟩ : State C) = q := by
    constructor
    · intro he; exact Subtype.ext he
    · intro he; exact congrArg Subtype.val he
  simp only [heq, ite_mul, one_mul, zero_mul]
  simp

private theorem root_letter_weight_sum (C : Finset (List α))
    (hpos : ∀ c ∈ C, c ≠ []) (h : List α → ℕ) :
    (∑ a : α, (transition C [a]).mulVec (fun q => h q.val) ⟨[], root_mem_states C⟩) =
      ∑ c ∈ C, h c.tail := by
  simp only [Matrix.mulVec, dotProduct, transition_apply, ways_cons_root, ways_nil,
    Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset α)) (t := Finset.univ)]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset α)) (t := C)]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (State C))) (t := C)]
  apply Finset.sum_congr rfl
  intro c hc
  have hcne := hpos c hc
  cases c with
  | nil => contradiction
  | cons a c =>
    simp only [List.head?_cons, List.tail_cons, Option.some.injEq]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    exact delta_weight C (fun q => h q.val) c (code_tail_mem_states C (a :: c) hc)

private theorem suffix_letter_weight_sum (C : Finset (List α))
    (h : List α → ℕ) (a : α) (s : List α) (hs : a :: s ∈ states C) :
    (∑ b : α, (transition C [b]).mulVec (fun q => h q.val) ⟨a :: s, hs⟩) = h s := by
  simp only [Matrix.mulVec, dotProduct, transition_apply, ways_cons_cons, ways_nil,
    ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simpa only [ite_mul, zero_mul] using
    delta_weight C (fun q => h q.val) s (tail_mem_states C (a :: s) hs)

omit [Fintype α] in
private theorem state_length_le_bound (C : Finset (List α)) (K : ℕ)
    (hbound : ∀ c ∈ C, c.length ≤ K) (s : State C) : s.val.length ≤ K := by
  rcases (mem_states_iff C s.val).mp s.property with he | ⟨c, hc, hs⟩
  · simp [he]
  · have ht : c.tail.length ≤ c.length := by simp only [List.length_tail]; omega
    exact hs.length_le.trans (ht.trans (hbound c hc))

/-- Integer Kraft balance gives a positive eigenvector for the aggregate letter transition,
directly from the suffix automaton's local definition. -/
theorem kraft_eigenvector (C : Finset (List α)) (hpos : ∀ c ∈ C, c ≠ [])
    (K : ℕ) (hbound : ∀ c ∈ C, c.length ≤ K)
    (hbalance : (∑ c ∈ C, Fintype.card α ^ (K - c.length)) = Fintype.card α ^ K)
    (s : State C) :
    (∑ a : α, (transition C [a]).mulVec
      (fun q => Fintype.card α ^ (K - q.val.length)) s) =
        Fintype.card α * Fintype.card α ^ (K - s.val.length) := by
  obtain ⟨s, hs⟩ := s
  cases s with
  | nil =>
    rw [root_letter_weight_sum C hpos (fun q => Fintype.card α ^ (K - q.length))]
    simp only [List.length_nil, Nat.sub_zero]
    calc
      (∑ c ∈ C, Fintype.card α ^ (K - c.tail.length)) =
          ∑ c ∈ C, Fintype.card α * Fintype.card α ^ (K - c.length) := by
        apply Finset.sum_congr rfl
        intro c hc
        have hp : 0 < c.length := List.length_pos_iff.mpr (hpos c hc)
        have hb := hbound c hc
        have he : K - c.tail.length = (K - c.length) + 1 := by
          simp only [List.length_tail]; omega
        rw [he, pow_succ, Nat.mul_comm]
      _ = Fintype.card α * Fintype.card α ^ K := by rw [← Finset.mul_sum, hbalance]
  | cons a s =>
    rw [suffix_letter_weight_sum C (fun q => Fintype.card α ^ (K - q.length)) a s hs]
    have hb := state_length_le_bound C K hbound ⟨a :: s, hs⟩
    simp only [List.length_cons] at hb ⊢
    have he : K - s.length = (K - (s.length + 1)) + 1 := by omega
    rw [he, pow_succ, Nat.mul_comm]

omit [DecidableEq α] in
/-- Equality in the uniform Kraft sum implies factor completeness for a finite uniquely
decipherable code. An uncompletable word would annihilate a bounded harmonic function whose value
at the root is positive. -/
theorem kraft_balance_complete (C : Finset (List α)) (hcode : Target.IsCode C)
    (hpos : ∀ c ∈ C, c ≠ []) (K : ℕ)
    (hbound : ∀ c ∈ C, c.length ≤ K) (hd : 0 < Fintype.card α)
    (hbalance : (∑ c ∈ C, Fintype.card α ^ (K - c.length)) = Fintype.card α ^ K) :
    ∀ w, Target.Completable C w := by
  classical
  let h : State C → ℕ := fun s => Fintype.card α ^ (K - s.val.length)
  let o : State C := ⟨[], root_mem_states C⟩
  let f : List α → ℕ := fun w => (transition C w).mulVec h o
  have hb : ∀ w, f w ≤ ∑ s : State C, h s := by
    intro w
    apply Finset.sum_le_sum
    intro s _
    simpa using Nat.mul_le_mul_right (h s) (transition_binary C hcode w o s)
  have heigen (s : State C) :
      (∑ a : α, (transition C [a]).mulVec h s) = Fintype.card α * h s :=
    kraft_eigenvector C hpos K hbound hbalance s
  have hh (w : List α) : (∑ a : α, f (w ++ [a])) = Fintype.card α * f w := by
    have hprod (a : α) : f (w ++ [a]) =
        ∑ s : State C, transition C w o s * (transition C [a]).mulVec h s := by
      dsimp only [f]
      rw [transition_append, ← Matrix.mulVec_mulVec]
      rfl
    simp only [hprod]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have hfw : f w = ∑ s : State C, transition C w o s * h s := rfl
    rw [hfw]
    simp only [heigen, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    exact Nat.mul_left_comm _ _ _
  intro z
  by_contra hz
  have hzero := (transition_zero_iff C hpos z).mpr hz
  have hkill (w : List α) : f (w ++ z) = 0 := by
    simp [f, transition_append, hzero]
  have hf0 := KraftCompleteness.bounded_harmonic_zero f _ hb hh z hkill
  have hp : 0 < f [] := by
    simpa [f, h, o] using (Nat.pow_pos hd : 0 < Fintype.card α ^ K)
  omega

omit [DecidableEq α] in
/-- Clearing the common denominator in a uniform Bernoulli Kraft equality. The finite upper bound
`K` may be any upper bound on the codeword lengths. -/
theorem kraft_eq_one_balance (C : Finset (List α)) (K : ℕ)
    (hbound : ∀ c ∈ C, c.length ≤ K) (hd : 0 < Fintype.card α)
    (hmass : (∑ c ∈ C, ((Fintype.card α : ℚ) ^ c.length)⁻¹) = 1) :
    (∑ c ∈ C, Fintype.card α ^ (K - c.length)) = Fintype.card α ^ K := by
  have hd0 : (Fintype.card α : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  apply Nat.cast_injective (R := ℚ)
  simp only [Nat.cast_sum, Nat.cast_pow]
  calc
    (∑ c ∈ C, (Fintype.card α : ℚ) ^ (K - c.length)) =
        ∑ c ∈ C, (Fintype.card α : ℚ) ^ K * ((Fintype.card α : ℚ) ^ c.length)⁻¹ := by
      apply Finset.sum_congr rfl
      intro c hc
      exact pow_sub₀ _ hd0 (hbound c hc)
    _ = (Fintype.card α : ℚ) ^ K := by rw [← Finset.mul_sum, hmass, mul_one]

omit [DecidableEq α] in
/-- Uniform Bernoulli mass one implies factor completeness for every finite uniquely
decipherable code, proved without using any short-witness theorem. -/
theorem kraft_eq_one_complete (C : Finset (List α)) (hcode : Target.IsCode C)
    (hpos : ∀ c ∈ C, c ≠ []) (hd : 0 < Fintype.card α)
    (hmass : (∑ c ∈ C, ((Fintype.card α : ℚ) ^ c.length)⁻¹) = 1) :
    ∀ w, Target.Completable C w := by
  let K := C.sup List.length
  have hb : ∀ c ∈ C, c.length ≤ K := fun _ hc => Finset.le_sup hc
  exact kraft_balance_complete C hcode hpos K hb hd
    (kraft_eq_one_balance C K hb hd hmass)

end CodeAutomaton

end Papers.arxiv_2609_30817
