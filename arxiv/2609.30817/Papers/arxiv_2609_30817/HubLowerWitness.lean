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

public import Papers.arxiv_2609_30817.HubLowerMachine
public import Papers.arxiv_2609_30817.HubLowerPacking
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Section 5 Matching Quadratic Killing Witness (`arXiv:2609.30817v2`)

Construction and exact minimality proof for the witness word `W_k = (a^{k-1} b a)^{k-1} a^{k-1} b`
of length `k^2 + k - 1` killing all `2k - 1` bounded states of the lower-bound counter automaton.

## Main declarations

* `Papers.arxiv_2609_30817.HubLower.root_blocks`,
  `Papers.arxiv_2609_30817.HubLower.aligned_kills`
* `Papers.arxiv_2609_30817.HubLower.witnessAux`,
  `Papers.arxiv_2609_30817.HubLower.witnessAux_def`,
  `Papers.arxiv_2609_30817.HubLower.witnessAux_zero`,
  `Papers.arxiv_2609_30817.HubLower.witnessAux_succ`,
  `Papers.arxiv_2609_30817.HubLower.witness`,
  `Papers.arxiv_2609_30817.HubLower.witness_def`,
  `Papers.arxiv_2609_30817.HubLower.witnessAux_length`,
  `Papers.arxiv_2609_30817.HubLower.witness_length`,
  `Papers.arxiv_2609_30817.HubLower.witnessAux_occurs`
* `Papers.arxiv_2609_30817.HubLower.Bounded`,
  `Papers.arxiv_2609_30817.HubLower.Bounded_def`,
  `Papers.arxiv_2609_30817.HubLower.Bounded_iff`,
  `Papers.arxiv_2609_30817.HubLower.bounded_free_iff`,
  `Papers.arxiv_2609_30817.HubLower.bounded_matching_iff`,
  `Papers.arxiv_2609_30817.HubLower.witness_kills`,
  `Papers.arxiv_2609_30817.HubLower.exact_shortest_counter`

## Source correspondence

* `code-bounds-proof.tex` (Section 5, , the
  optimal witness $W_k = (ua)^{k-1}u$ of length $k^2 + k - 1$ attaining the lower bound).
* `anc/proof/Proof/HubLowerWitness.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817.HubLower

open Counter

/-- Any word whose length is a multiple of `k` either kills `free 0` or returns to `free 0`. -/
theorem root_blocks (k : ℕ) (hk : 2 ≤ k) (t : ℕ) (w : List Bool)
    (hw : w.length = t * k) :
    run k (free 0) w = none ∨ run k (free 0) w = some (free 0) := by
  induction t generalizing w with
  | zero =>
    have he : w = [] := by simpa using hw
    exact Or.inr (by rw [he, run_nil])
  | succ t ih =>
    have hlen : k ≤ w.length := by
      rw [hw]
      nlinarith
    let u := w.take k
    let v := w.drop k
    have hu : u.length = k := by simp [u, List.length_take, Nat.min_eq_left hlen]
    have hv : v.length = t * k := by simp [v, hw, Nat.succ_mul]
    have huv : u ++ v = w := List.take_append_drop k w
    rw [← huv, run_append, root_block k hk u hu]
    split_ifs
    · simp
    · simpa using ih v hv

/-- If every `m`-letter prefix from state `s` either kills or resets to `free 0`, then any word
containing `forbidden k` at an index `j ≡ m [MOD k]` kills `s`. -/
theorem aligned_kills (k : ℕ) (hk : 2 ≤ k) (s : Counter) (m : ℕ) (_hm : m < k)
    (hreset : ∀ u : List Bool, u.length = m →
      run k s u = none ∨ run k s u = some (free 0))
    (w : List Bool) (j : ℕ) (hj : j % k = m) (ho : Occurs k w j) : run k s w = none := by
  obtain ⟨u, v, rfl, hu⟩ := (Occurs_iff k w j).mp ho
  have hd := Nat.mod_add_div j k
  rw [hj] at hd
  have hlen : m ≤ u.length := by omega
  let x := u.take m
  let y := u.drop m
  have hx : x.length = m := by simp [x, List.length_take, Nat.min_eq_left hlen]
  have hy : y.length = (j / k) * k := by
    simp only [y, List.length_drop, hu]
    nlinarith [Nat.sub_add_cancel (show m ≤ j by omega)]
  have hxy : x ++ y = u := List.take_append_drop m u
  rw [← hxy, List.append_assoc, List.append_assoc, run_append]
  rcases hreset x hx with hz | hz
  · simp [hz]
  · rw [hz]
    simp only [Option.bind_some]
    rw [← List.append_assoc, run_append, run_append]
    rcases root_blocks k hk (j / k) y hy with h | h
    · simp [h]
    · rw [h]
      simp only [Option.bind_some]
      rw [root_block k hk (forbidden k) (forbidden_length k (by omega))]
      simp

/-- Auxiliary prefix `(forbidden k ++ [false])^t ++ forbidden k` used to build the optimal killing
witness. -/
def witnessAux (k : ℕ) : ℕ → List Bool
  | 0 => forbidden k
  | t + 1 => (forbidden k ++ [false]) ++ witnessAux k t

/-- Definitional unfolding of `witnessAux`. -/
theorem witnessAux_def (k t : ℕ) :
    witnessAux k t =
      match t with
      | 0 => forbidden k
      | t' + 1 => (forbidden k ++ [false]) ++ witnessAux k t' := by
  cases t <;> rfl

/-- Base case `t = 0` of `witnessAux`. -/
@[simp] theorem witnessAux_zero (k : ℕ) : witnessAux k 0 = forbidden k := rfl

/-- Inductive step `t + 1` of `witnessAux`. -/
@[simp] theorem witnessAux_succ (k t : ℕ) :
    witnessAux k (t + 1) = (forbidden k ++ [false]) ++ witnessAux k t := rfl

/-- The explicit optimal killing word `W_k = (a^{k-1} b a)^{k-1} a^{k-1} b` of length
`k^2 + k - 1`. -/
def witness (k : ℕ) : List Bool := witnessAux k (k - 1)

/-- Definitional unfolding of `witness`. -/
theorem witness_def (k : ℕ) : witness k = witnessAux k (k - 1) := rfl

/-- Exact length `(t + 1) * k + t` of `witnessAux k t`. -/
theorem witnessAux_length (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    (witnessAux k t).length = (t + 1) * k + t := by
  induction t with
  | zero => simp [witnessAux_zero, forbidden_length k hk]
  | succ t ih =>
    simp [witnessAux_succ, forbidden_length k hk, ih]
    ring

/-- Exact length `k^2 + k - 1` of `witness k` for `2 ≤ k`. -/
theorem witness_length (k : ℕ) (hk : 2 ≤ k) : (witness k).length = k ^ 2 + k - 1 := by
  rw [witness_def, witnessAux_length k (by omega)]
  have he : k - 1 + 1 = k := by omega
  rw [he]
  have h := Nat.sub_add_cancel (show 1 ≤ k by omega)
  have hh := Nat.sub_add_cancel (show 1 ≤ k ^ 2 + k by nlinarith)
  nlinarith

/-- For every `r ≤ t`, `forbidden k` occurs inside `witnessAux k t` at position `r * (k + 1)`. -/
theorem witnessAux_occurs (k : ℕ) (hk : 1 ≤ k) (t r : ℕ) (hr : r ≤ t) :
    Occurs k (witnessAux k t) (r * (k + 1)) := by
  induction t generalizing r with
  | zero =>
    have he : r = 0 := by omega
    subst r
    exact (Occurs_iff k _ _).mpr ⟨[], [], by simp [witnessAux_zero], by simp⟩
  | succ t ih =>
    cases r with
    | zero =>
      exact (Occurs_iff k _ _).mpr
        ⟨[], [false] ++ witnessAux k t, by simp [witnessAux_succ, List.append_assoc], by simp⟩
    | succ r =>
      obtain ⟨u, v, he, hu⟩ := (Occurs_iff k _ _).mp (ih r (by omega))
      refine (Occurs_iff k _ _).mpr ⟨(forbidden k ++ [false]) ++ u, v, ?_, ?_⟩
      · simp [witnessAux_succ, he, List.append_assoc]
      · simp [forbidden_length k hk, hu]
        ring

/-- Valid states of the `(2k - 1)`-state counter automaton: `free r` (`r < k`) and
`matching m` (`m + 1 < k`). -/
def Bounded (k : ℕ) : Counter → Prop
  | free r => r < k
  | matching m => m + 1 < k

/-- Definitional unfolding of `Bounded`. -/
theorem Bounded_def (k : ℕ) (s : Counter) :
    Bounded k s =
      match s with
      | free r => r < k
      | matching m => m + 1 < k := by
  cases s <;> rfl

/-- Equivalent disjunction characterization of `Bounded`. -/
theorem Bounded_iff (k : ℕ) (s : Counter) :
    Bounded k s ↔ (∃ r, s = free r ∧ r < k) ∨ (∃ m, s = matching m ∧ m + 1 < k) := by
  cases s <;> simp [Bounded_def]

/-- Characterization of `Bounded` on `free r`. -/
@[simp] theorem bounded_free_iff (k r : ℕ) : Bounded k (free r) ↔ r < k := Iff.rfl

/-- Characterization of `Bounded` on `matching m`. -/
@[simp] theorem bounded_matching_iff (k m : ℕ) : Bounded k (matching m) ↔ m + 1 < k := Iff.rfl

/-- `witness k` kills every bounded state of the counter automaton. -/
theorem witness_kills (k : ℕ) (hk : 2 ≤ k) (s : Counter) (hs : Bounded k s) :
    run k s (witness k) = none := by
  cases s with
  | free r =>
    have hr : r < k := (bounded_free_iff k r).mp hs
    apply aligned_kills k hk (free r) r hr
      (fun u hu ↦ Or.inr (by rw [free_prefix k r u (by omega), hu, Nat.sub_self]))
      (witness k) (r * (k + 1))
    · simp [Nat.mul_add, Nat.add_mod, Nat.mod_eq_of_lt hr]
    · rw [witness_def]
      exact witnessAux_occurs k (by omega) (k - 1) r (by omega)
  | matching m =>
    have hm : m + 1 < k := (bounded_matching_iff k m).mp hs
    apply aligned_kills k hk (matching m) (m + 1) hm
      (fun u hu ↦ by rw [matching_block k m u hu]; split_ifs <;> simp)
      (witness k) ((m + 1) * (k + 1))
    · simp [Nat.mul_add, Nat.add_mod, Nat.mod_eq_of_lt hm]
    · rw [witness_def]
      exact witnessAux_occurs k (by omega) (k - 1) (m + 1) (by omega)

/-- Exact optimality of `witness k`: it kills all bounded states, has length `k^2 + k - 1`, and
no shorter word kills all bounded states. -/
theorem exact_shortest_counter (k : ℕ) (hk : 2 ≤ k) :
    (∀ s, Bounded k s → run k s (witness k) = none) ∧
    (witness k).length = k ^ 2 + k - 1 ∧
    ∀ w, (∀ s, Bounded k s → run k s w = none) → k ^ 2 + k - 1 ≤ w.length := by
  refine ⟨witness_kills k hk, witness_length k hk, ?_⟩
  intro w hw
  exact killing_length_lower k hk w (fun r hr ↦ hw (free r) ((bounded_free_iff k r).mpr hr))

end Papers.arxiv_2609_30817.HubLower
