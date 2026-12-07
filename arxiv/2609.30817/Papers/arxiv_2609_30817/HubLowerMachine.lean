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

public import Mathlib.Data.Nat.Notation
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Tactic.ByContra

/-!
# Section 5 Lower-Bound Counter Automaton (`arXiv:2609.30817v2`)

Counter-state representation of the `(2k - 1)`-state partial deterministic lower-bound automaton
over the binary alphabet (`false` encodes `a`, `true` encodes `b`), with hub `Counter.free 0`.
Establishes block execution behavior and proves that any killing word starting from `free r`
forces an occurrence of the forbidden block `a^{k-1} b` at an index congruent to `r` modulo `k`.

## Main declarations

* `Papers.arxiv_2609_30817.HubLower.Counter`
* `Papers.arxiv_2609_30817.HubLower.step`,
  `Papers.arxiv_2609_30817.HubLower.step_def`
* `Papers.arxiv_2609_30817.HubLower.run`,
  `Papers.arxiv_2609_30817.HubLower.run_def`,
  `Papers.arxiv_2609_30817.HubLower.run_nil`,
  `Papers.arxiv_2609_30817.HubLower.run_cons`,
  `Papers.arxiv_2609_30817.HubLower.run_append`
* `Papers.arxiv_2609_30817.HubLower.forbidden`,
  `Papers.arxiv_2609_30817.HubLower.forbidden_def`,
  `Papers.arxiv_2609_30817.HubLower.forbidden_length`
* `Papers.arxiv_2609_30817.HubLower.free_prefix`,
  `Papers.arxiv_2609_30817.HubLower.matching_prefix`,
  `Papers.arxiv_2609_30817.HubLower.matching_block`,
  `Papers.arxiv_2609_30817.HubLower.root_prefix`,
  `Papers.arxiv_2609_30817.HubLower.root_block`
* `Papers.arxiv_2609_30817.HubLower.Occurs`,
  `Papers.arxiv_2609_30817.HubLower.Occurs_def`,
  `Papers.arxiv_2609_30817.HubLower.Occurs_iff`,
  `Papers.arxiv_2609_30817.HubLower.occurs_bound`,
  `Papers.arxiv_2609_30817.HubLower.root_failure`,
  `Papers.arxiv_2609_30817.HubLower.initial_failure`

## Source correspondence

* `code-bounds-proof.tex` (Section 5, , the
  lower-bound automaton over $\{a, b\}$ with forbidden word $a^{k-1} b$).
* `anc/proof/Proof/HubLowerMachine.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817.HubLower

/-- Counter-indexed states for the lower-bound automaton: `free 0` is the hub `q_0`, `free r`
represents `d_{k-r}` (or remaining steps `r` to `q_0`), and `matching m` represents `m_{k-1-m}`
with `m + 1` positions remaining in the current `a`-prefix. -/
inductive Counter where
  | free : ℕ → Counter
  | matching : ℕ → Counter
  deriving DecidableEq

open Counter

/-- Single-step partial transition function of the lower-bound automaton (`false` for `a`, `true`
for `b`), returning `none` when reading `b` from the penultimate matching state `matching 0`. -/
def step (k : ℕ) : Counter → Bool → Option Counter
  | free 0, false => some (matching (k - 2))
  | free 0, true => some (free (k - 1))
  | free (r + 1), _ => some (free r)
  | matching 0, false => some (free 0)
  | matching 0, true => none
  | matching (r + 1), false => some (matching r)
  | matching (r + 1), true => some (free (r + 1))

/-- Definitional unfolding of `step`. -/
theorem step_def (k : ℕ) (s : Counter) (b : Bool) :
    step k s b =
      match s, b with
      | free 0, false => some (matching (k - 2))
      | free 0, true => some (free (k - 1))
      | free (r + 1), _ => some (free r)
      | matching 0, false => some (free 0)
      | matching 0, true => none
      | matching (r + 1), false => some (matching r)
      | matching (r + 1), true => some (free (r + 1)) := by
  cases s <;> cases b <;> rfl

/-- Multi-step partial transition along a binary word. -/
def run (k : ℕ) (s : Counter) : List Bool → Option Counter
  | [] => some s
  | a :: w => (step k s a).bind (fun t ↦ run k t w)

/-- Definitional unfolding of `run`. -/
theorem run_def (k : ℕ) (s : Counter) (w : List Bool) :
    run k s w =
      match w with
      | [] => some s
      | a :: u => (step k s a).bind (fun t ↦ run k t u) := by
  cases w <;> rfl

/-- Running the empty word leaves the current state unchanged. -/
@[simp] theorem run_nil (k : ℕ) (s : Counter) : run k s [] = some s := rfl

/-- Running a non-empty word performs one step followed by the tail run. -/
@[simp] theorem run_cons (k : ℕ) (s : Counter) (a : Bool) (w : List Bool) :
    run k s (a :: w) = (step k s a).bind (fun t ↦ run k t w) := rfl

/-- Running a concatenated word composes the two partial transitions sequentially. -/
theorem run_append (k : ℕ) (s : Counter) (u v : List Bool) :
    run k s (u ++ v) = (run k s u).bind (fun t ↦ run k t v) := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => simp [run, ih, Option.bind_assoc]

/-- The forbidden block `a^{k-1} b` encoded over `Bool`. -/
def forbidden (k : ℕ) : List Bool := List.replicate (k - 1) false ++ [true]

/-- Definitional unfolding of `forbidden`. -/
theorem forbidden_def (k : ℕ) :
    forbidden k = List.replicate (k - 1) false ++ [true] := rfl

/-- For `1 ≤ k`, the forbidden block has length `k`. -/
theorem forbidden_length (k : ℕ) (hk : 1 ≤ k) : (forbidden k).length = k := by
  simp [forbidden_def]
  omega

/-- Starting from `free r`, reading at most `r` letters decrements the counter by the word
length regardless of the letters read. -/
theorem free_prefix (k r : ℕ) (w : List Bool) (hw : w.length ≤ r) :
    run k (free r) w = some (free (r - w.length)) := by
  induction w generalizing r with
  | nil => simp [run]
  | cons a w ih =>
    cases r with
    | zero => simp at hw
    | succ r =>
      have hw' : w.length ≤ r := by simpa using hw
      cases a <;> simpa [run, step] using ih r hw'

/-- Starting from `matching m`, any word of length at most `m` survives without reaching `none`. -/
theorem matching_prefix (k m : ℕ) (w : List Bool) (hw : w.length ≤ m) :
    run k (matching m) w ≠ none := by
  induction m generalizing w with
  | zero =>
    have he : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    simp [he]
  | succ m ih =>
    cases w with
    | nil => simp [run]
    | cons a w =>
      have hw' : w.length ≤ m := by simpa using hw
      cases a with
      | false => simpa [run, step] using ih w hw'
      | true =>
        simp only [run, step, Option.bind_some]
        rw [free_prefix k (m + 1) w (by omega)]
        simp

/-- Starting from `matching m`, a block of length `m + 1` fails precisely on `a^m b` and
otherwise returns to the hub `free 0`. -/
theorem matching_block (k m : ℕ) (w : List Bool) (hw : w.length = m + 1) :
    run k (matching m) w =
      if w = List.replicate m false ++ [true] then none else some (free 0) := by
  induction m generalizing w with
  | zero =>
    cases w with
    | nil => simp at hw
    | cons a w =>
      have he : w = [] := by simpa using hw
      subst w
      cases a <;> simp [run, step]
  | succ m ih =>
    cases w with
    | nil => simp at hw
    | cons a w =>
      have hw' : w.length = m + 1 := by simpa using hw
      cases a with
      | false => simpa [run, step, List.replicate_succ] using ih w hw'
      | true =>
        simp [run, step, List.replicate_succ, free_prefix k (m + 1) w (by omega), hw']

/-- Starting from the hub `free 0`, any word shorter than `k` survives. -/
theorem root_prefix (k : ℕ) (hk : 2 ≤ k) (w : List Bool) (hw : w.length < k) :
    run k (free 0) w ≠ none := by
  cases w with
  | nil => simp [run]
  | cons a w =>
    have hlen : w.length ≤ k - 2 := by
      simp only [List.length_cons] at hw
      omega
    cases a with
    | false => simpa [run, step] using matching_prefix k (k - 2) w hlen
    | true => simp [run, step, free_prefix k (k - 1) w (by omega)]

/-- Starting from the hub `free 0`, a block of length `k` fails precisely on `forbidden k` and
otherwise returns to `free 0`. -/
theorem root_block (k : ℕ) (hk : 2 ≤ k) (w : List Bool) (hw : w.length = k) :
    run k (free 0) w = if w = forbidden k then none else some (free 0) := by
  cases w with
  | nil =>
    simp only [List.length_nil] at hw
    omega
  | cons a w =>
    have hw' : w.length = (k - 2) + 1 := by
      simp only [List.length_cons] at hw
      omega
    have he : k - 1 = (k - 2) + 1 := by omega
    cases a with
    | false =>
      simpa [run, step, forbidden_def, he, List.replicate_succ] using
        matching_block k (k - 2) w hw'
    | true =>
      simp only [run, step, Option.bind_some]
      rw [free_prefix k (k - 1) w (by omega)]
      simp [forbidden_def, he, List.replicate_succ, hw']

/-- An occurrence of the forbidden block `forbidden k` inside `w` starting at index `j`,
witnessed by an explicit prefix of length `j` and suffix. -/
def Occurs (k : ℕ) (w : List Bool) (j : ℕ) : Prop :=
  ∃ u v, w = u ++ forbidden k ++ v ∧ u.length = j

/-- Definitional unfolding of `Occurs`. -/
theorem Occurs_def (k : ℕ) (w : List Bool) (j : ℕ) :
    Occurs k w j = ∃ u v, w = u ++ forbidden k ++ v ∧ u.length = j := rfl

/-- Equivalent characterization of `Occurs`. -/
theorem Occurs_iff (k : ℕ) (w : List Bool) (j : ℕ) :
    Occurs k w j ↔ ∃ u v, w = u ++ forbidden k ++ v ∧ u.length = j := Iff.rfl

/-- An occurrence starting at `j` implies `j + k ≤ w.length`. -/
theorem occurs_bound (k : ℕ) (hk : 1 ≤ k) (w : List Bool) (j : ℕ) (h : Occurs k w j) :
    j + k ≤ w.length := by
  obtain ⟨u, v, rfl, rfl⟩ := (Occurs_iff k w j).mp h
  simp [forbidden_length k hk]

/-- Any word killing `free 0` contains an occurrence of `forbidden k` at a multiple of `k`. -/
theorem root_failure (k : ℕ) (hk : 2 ≤ k) (w : List Bool)
    (hw : run k (free 0) w = none) :
    ∃ j, j % k = 0 ∧ Occurs k w j := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    have hlen : k ≤ w.length := by
      by_contra h
      exact root_prefix k hk w (by omega) hw
    let u := w.take k
    let v := w.drop k
    have hu : u.length = k := by simp [u, List.length_take, Nat.min_eq_left hlen]
    have huv : u ++ v = w := List.take_append_drop k w
    have hb := root_block k hk u hu
    by_cases he : u = forbidden k
    · refine ⟨0, by simp, (Occurs_iff k w 0).mpr ⟨[], v, ?_, rfl⟩⟩
      simpa [he] using huv.symm
    · have hv : run k (free 0) v = none := by
        rw [← huv, run_append, hb] at hw
        simpa [he] using hw
      have hvlen : v.length < n := by
        simp only [v, List.length_drop, hn]
        omega
      obtain ⟨j, hj, ho⟩ := ih v.length hvlen v hv rfl
      obtain ⟨p, s, hvword, hp⟩ := (Occurs_iff k v j).mp ho
      refine ⟨k + j, by simp [hj], (Occurs_iff k w (k + j)).mpr ?_⟩
      refine ⟨u ++ p, s, ?_, by simp [hu, hp]⟩
      rw [← huv, hvword]
      simp [List.append_assoc]

/-- Any word killing `free r` (`r < k`) contains an occurrence of `forbidden k` at an index
congruent to `r` modulo `k`. -/
theorem initial_failure (k : ℕ) (hk : 2 ≤ k) (w : List Bool) (r : ℕ) (hr : r < k)
    (hw : run k (free r) w = none) :
    ∃ j, j % k = r ∧ Occurs k w j := by
  have hlen : r ≤ w.length := by
    by_contra h
    rw [free_prefix k r w (by omega)] at hw
    contradiction
  let u := w.take r
  let v := w.drop r
  have hu : u.length = r := by simp [u, List.length_take, Nat.min_eq_left hlen]
  have huv : u ++ v = w := List.take_append_drop r w
  have hv : run k (free 0) v = none := by
    rw [← huv, run_append, free_prefix k r u (by omega), hu, Nat.sub_self] at hw
    exact hw
  obtain ⟨j, hj, ho⟩ := root_failure k hk v hv
  obtain ⟨p, s, hvword, hp⟩ := (Occurs_iff k v j).mp ho
  refine ⟨r + j, by simp [Nat.add_mod, hj, Nat.mod_eq_of_lt hr],
    (Occurs_iff k w (r + j)).mpr ?_⟩
  refine ⟨u ++ p, s, ?_, by simp [hu, hp]⟩
  rw [← huv, hvword]
  simp [List.append_assoc]

end Papers.arxiv_2609_30817.HubLower
