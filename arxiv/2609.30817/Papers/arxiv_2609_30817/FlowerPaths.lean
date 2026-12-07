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

public import Papers.arxiv_2609_30817.FlowerAutomaton
import Mathlib.Tactic.Push

/-!
# Literal Flower Paths and Petal Deletion-Insertion Bijection (`arXiv:2609.30817v2`)

Edge-labelled paths in the literal flower automaton, preserving the identity of each chosen petal
and internal vertex, together with endpoint-preserving first-petal deletion and insertion
(`deletionInsertionEquiv`) and equivalence between positive `FlowerAutomaton.ways` entries and
explicit paths (`ways_pos_iff_path`).

## Main declarations

* `Papers.arxiv_2609_30817.FlowerPaths.Edge`,
  `Papers.arxiv_2609_30817.FlowerPaths.Path`
* `Papers.arxiv_2609_30817.FlowerPaths.Path.length`,
  `Papers.arxiv_2609_30817.FlowerPaths.Path.length_def`,
  `Papers.arxiv_2609_30817.FlowerPaths.Path.length_nil`,
  `Papers.arxiv_2609_30817.FlowerPaths.Path.length_cons`,
  `Papers.arxiv_2609_30817.FlowerPaths.Path.append`,
  `Papers.arxiv_2609_30817.FlowerPaths.Path.append_def`,
  `Papers.arxiv_2609_30817.FlowerPaths.Path.append_nil_left`,
  `Papers.arxiv_2609_30817.FlowerPaths.Path.append_cons`,
  `Papers.arxiv_2609_30817.FlowerPaths.Path.length_append`,
  `Papers.arxiv_2609_30817.FlowerPaths.Path.append_nil`,
  `Papers.arxiv_2609_30817.FlowerPaths.Path.append_assoc`,
  `Papers.arxiv_2609_30817.FlowerPaths.Path.append_left_injective`
* `Papers.arxiv_2609_30817.FlowerPaths.delay`,
  `Papers.arxiv_2609_30817.FlowerPaths.delay_def`,
  `Papers.arxiv_2609_30817.FlowerPaths.delay_root`,
  `Papers.arxiv_2609_30817.FlowerPaths.delay_internal_pos`,
  `Papers.arxiv_2609_30817.FlowerPaths.delay_next`,
  `Papers.arxiv_2609_30817.FlowerPaths.delay_bound`
* `Papers.arxiv_2609_30817.FlowerPaths.toRoot`,
  `Papers.arxiv_2609_30817.FlowerPaths.toRoot_def`,
  `Papers.arxiv_2609_30817.FlowerPaths.toRoot_none`,
  `Papers.arxiv_2609_30817.FlowerPaths.toRoot_some`,
  `Papers.arxiv_2609_30817.FlowerPaths.toRoot_length`,
  `Papers.arxiv_2609_30817.FlowerPaths.strip`,
  `Papers.arxiv_2609_30817.FlowerPaths.strip_def`,
  `Papers.arxiv_2609_30817.FlowerPaths.strip_append`,
  `Papers.arxiv_2609_30817.FlowerPaths.strip_insert`
* `Papers.arxiv_2609_30817.FlowerPaths.petal`,
  `Papers.arxiv_2609_30817.FlowerPaths.petal_def`,
  `Papers.arxiv_2609_30817.FlowerPaths.petal_length`,
  `Papers.arxiv_2609_30817.FlowerPaths.first_petal_factor`,
  `Papers.arxiv_2609_30817.FlowerPaths.firstCode`,
  `Papers.arxiv_2609_30817.FlowerPaths.firstCode_def`,
  `Papers.arxiv_2609_30817.FlowerPaths.petal_append_injective`,
  `Papers.arxiv_2609_30817.FlowerPaths.splitPetal`,
  `Papers.arxiv_2609_30817.FlowerPaths.splitPetal_def`
* `Papers.arxiv_2609_30817.FlowerPaths.Fixed`,
  `Papers.arxiv_2609_30817.FlowerPaths.Fixed_def`,
  `Papers.arxiv_2609_30817.FlowerPaths.Shorter`,
  `Papers.arxiv_2609_30817.FlowerPaths.Shorter_def`,
  `Papers.arxiv_2609_30817.FlowerPaths.insertPetal`,
  `Papers.arxiv_2609_30817.FlowerPaths.insertPetal_def`,
  `Papers.arxiv_2609_30817.FlowerPaths.deletePetal`,
  `Papers.arxiv_2609_30817.FlowerPaths.deletePetal_def`,
  `Papers.arxiv_2609_30817.FlowerPaths.insert_delete`,
  `Papers.arxiv_2609_30817.FlowerPaths.insert_injective`,
  `Papers.arxiv_2609_30817.FlowerPaths.delete_insert`,
  `Papers.arxiv_2609_30817.FlowerPaths.deletionInsertionEquiv`,
  `Papers.arxiv_2609_30817.FlowerPaths.deletionInsertionEquiv_def`,
  `Papers.arxiv_2609_30817.FlowerPaths.deletionInsertionEquiv_apply`,
  `Papers.arxiv_2609_30817.FlowerPaths.deletionInsertionEquiv_symm_apply`
* `Papers.arxiv_2609_30817.FlowerPaths.Edge.word`,
  `Papers.arxiv_2609_30817.FlowerPaths.Edge.word_def`,
  `Papers.arxiv_2609_30817.FlowerPaths.Edge.word_length`,
  `Papers.arxiv_2609_30817.FlowerPaths.Path.word`,
  `Papers.arxiv_2609_30817.FlowerPaths.Path.word_def`,
  `Papers.arxiv_2609_30817.FlowerPaths.Path.word_nil`,
  `Papers.arxiv_2609_30817.FlowerPaths.Path.word_cons`,
  `Papers.arxiv_2609_30817.FlowerPaths.Path.word_length`,
  `Papers.arxiv_2609_30817.FlowerPaths.Path.word_append`,
  `Papers.arxiv_2609_30817.FlowerPaths.toRoot_word`,
  `Papers.arxiv_2609_30817.FlowerPaths.petal_word`,
  `Papers.arxiv_2609_30817.FlowerPaths.path_count_positive`,
  `Papers.arxiv_2609_30817.FlowerPaths.ways_pos_iff_path`

## Source correspondence

* `code-bounds-proof.tex` ( and the
  first-petal deletion/insertion bijection in ).
* `anc/proof/Proof/FlowerPaths.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace FlowerPaths

open FlowerAutomaton
open scoped BigOperators

section PathSurgery

variable {α : Type*}

/-- Directed edges in the literal flower graph: `root c hc` leaves the centre along petal `c`,
and `internal c j` advances one step along internal positions of `c`. -/
inductive Edge (C : Finset (List α)) : State C → State C → Type _
  | root (c : Codeword C) (hc : 0 < c.val.length) : Edge C none (after C c 0)
  | internal (c : Codeword C) (j : Fin (c.val.length - 1)) :
      Edge C (some ⟨c, j⟩) (after C c (j.val + 1))

/-- Finite edge paths between two states of the literal flower graph. -/
inductive Path (C : Finset (List α)) : State C → State C → Type _
  | nil (s : State C) : Path C s s
  | cons {s t u : State C} (edge : Edge C s t) (tail : Path C t u) : Path C s u

namespace Path

/-- Number of edges in a literal flower path. -/
def length {C : Finset (List α)} {s t : State C} : Path C s t → ℕ
  | .nil _ => 0
  | .cons _ tail => tail.length + 1

/-- Definitional unfolding of `Path.length`. -/
theorem length_def {C : Finset (List α)} {s t : State C} (p : Path C s t) :
    p.length =
      match p with
      | .nil _ => 0
      | .cons _ tail => tail.length + 1 := by
  cases p <;> rfl

/-- The empty path has length `0`. -/
@[simp] theorem length_nil {C : Finset (List α)} (s : State C) :
    (Path.nil (C := C) s).length = 0 := rfl

/-- Prepending an edge increments path length by `1`. -/
@[simp] theorem length_cons {C : Finset (List α)} {s t u : State C}
    (e : Edge C s t) (p : Path C t u) :
    (Path.cons e p).length = p.length + 1 := rfl

/-- Concatenation of two literal flower paths with matching intermediate state. -/
def append {C : Finset (List α)} {s t u : State C} : Path C s t → Path C t u → Path C s u
  | .nil _, q => q
  | .cons e p, q => .cons e (p.append q)

/-- Definitional unfolding of `Path.append`. -/
theorem append_def {C : Finset (List α)} {s t u : State C}
    (p : Path C s t) (q : Path C t u) :
    p.append q =
      match p with
      | .nil _ => q
      | .cons e p' => .cons e (p'.append q) := by
  cases p <;> rfl

/-- Appending on the left of the empty path returns the second path. -/
@[simp] theorem append_nil_left {C : Finset (List α)} {s t : State C} (q : Path C s t) :
    (Path.nil s).append q = q := rfl

/-- Appending after a prepended edge pulls the edge outside. -/
@[simp] theorem append_cons {C : Finset (List α)} {s t u v : State C}
    (e : Edge C s t) (p : Path C t u) (q : Path C u v) :
    (Path.cons e p).append q = .cons e (p.append q) := rfl

/-- Path concatenation adds lengths. -/
@[simp] theorem length_append {C : Finset (List α)} {s t u : State C}
    (p : Path C s t) (q : Path C t u) : (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp
  | cons e p ih => simp only [append_cons, length_cons, ih]; omega

/-- Appending the empty path on the right leaves a path unchanged. -/
@[simp] theorem append_nil {C : Finset (List α)} {s t : State C}
    (p : Path C s t) : p.append (.nil t) = p := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [ih]

/-- Path concatenation is associative. -/
@[simp] theorem append_assoc {C : Finset (List α)} {s t u v : State C}
    (p : Path C s t) (q : Path C t u) (r : Path C u v) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [ih]

/-- Left concatenation of a fixed path is injective. -/
theorem append_left_injective {C : Finset (List α)} {s t u : State C}
    (p : Path C s t) : Function.Injective (fun q : Path C t u => p.append q) := by
  intro q r h
  induction p with
  | nil => exact h
  | cons e p ih =>
    simp only [append_cons, cons.injEq] at h
    exact ih (eq_of_heq h.2.2)

end Path

/-- Number of remaining internal steps from state `s` until the central root `none`. -/
def delay (C : Finset (List α)) (s : State C) : ℕ := (remainder C s).length

/-- Definitional unfolding of `delay`. -/
theorem delay_def (C : Finset (List α)) (s : State C) :
    delay C s = (remainder C s).length := rfl

/-- The central root has zero delay. -/
@[simp] theorem delay_root (C : Finset (List α)) : delay C none = 0 := rfl

/-- Every internal flower state has positive delay to the centre. -/
theorem delay_internal_pos (C : Finset (List α)) (c : Codeword C)
    (j : Fin (c.val.length - 1)) : 0 < delay C (some ⟨c, j⟩) :=
  List.length_pos_iff.mpr (remainder_internal_ne_nil C c j)

/-- Stepping one edge along an internal petal decreases the delay by `1`. -/
theorem delay_next (C : Finset (List α)) (c : Codeword C)
    (j : Fin (c.val.length - 1)) :
    delay C (after C c (j.val + 1)) + 1 = delay C (some ⟨c, j⟩) := by
  have hp := delay_internal_pos C c j
  simp only [delay_def, remainder_after_succ, List.length_tail]
  rw [delay_def] at hp
  omega

/-- The forced initial suffix path following internal edges until the first visit to `none`. -/
def toRoot (C : Finset (List α)) (s : State C) : Path C s none :=
  match s with
  | none => .nil none
  | some ⟨c, j⟩ => .cons (.internal c j) (toRoot C (after C c (j.val + 1)))
termination_by delay C s
decreasing_by
  have := delay_next C c j
  omega

/-- Definitional unfolding of `toRoot`. -/
theorem toRoot_def (C : Finset (List α)) (s : State C) :
    toRoot C s =
      match s with
      | none => .nil none
      | some ⟨c, j⟩ => .cons (.internal c j) (toRoot C (after C c (j.val + 1))) := by
  cases s with
  | none => rw [toRoot]
  | some p => obtain ⟨c, j⟩ := p; rw [toRoot]

/-- From the central root `none`, `toRoot` is the empty path. -/
theorem toRoot_none (C : Finset (List α)) :
    toRoot C none = .nil none := by
  rw [toRoot_def]

/-- From an internal state `some ⟨c, j⟩`, `toRoot` takes the unique internal edge and recurses. -/
theorem toRoot_some (C : Finset (List α)) (c : Codeword C) (j : Fin (c.val.length - 1)) :
    toRoot C (some ⟨c, j⟩) = .cons (.internal c j) (toRoot C (after C c (j.val + 1))) := by
  rw [toRoot_def]

/-- The forced path `toRoot C s` has length equal to `delay C s`. -/
@[simp] theorem toRoot_length (C : Finset (List α)) (s : State C) :
    (toRoot C s).length = delay C s := by
  induction s using toRoot.induct with
  | case1 => simp [toRoot_none]
  | case2 c j ih =>
    rw [toRoot_some]
    simp only [Path.length_cons, ih]
    exact delay_next C c j

/-- Remove the forced prefix before the first visit to the centre from any path of length at
least `delay C s`. -/
def strip (C : Finset (List α)) {s t : State C} (p : Path C s t)
    (h : delay C s ≤ p.length) : Path C none t :=
  match s, p with
  | none, p => p
  | some ⟨c, j⟩, .nil _ =>
    False.elim (by have := delay_internal_pos C c j; simp [Path.length_nil] at h; omega)
  | some ⟨c, j⟩, .cons (.internal _ _) tail =>
    strip C tail (by have := delay_next C c j; simp only [Path.length_cons] at h; omega)
termination_by p.length
decreasing_by exact Nat.lt_succ_self _

/-- Definitional unfolding of `strip`. -/
theorem strip_def (C : Finset (List α)) {s t : State C} (p : Path C s t)
    (h : delay C s ≤ p.length) :
    strip C p h =
      match s, p with
      | none, p => p
      | some ⟨c, j⟩, .nil _ =>
        False.elim (by have := delay_internal_pos C c j; simp [Path.length_nil] at h; omega)
      | some ⟨c, j⟩, .cons (.internal _ _) tail =>
        strip C tail (by have := delay_next C c j; simp only [Path.length_cons] at h; omega) := by
  cases p with
  | nil =>
    cases s with
    | none => rw [strip]
    | some q =>
      obtain ⟨c, j⟩ := q
      have := delay_internal_pos C c j
      simp only [Path.length_nil] at h
      omega
  | cons e tail =>
    cases e with
    | root c hc => rw [strip]
    | internal c j => conv_lhs => rw [strip.eq_def]

/-- Reattaching `toRoot C s` to `strip C p h` recovers `p`. -/
theorem strip_append (C : Finset (List α)) {s t : State C} (p : Path C s t)
    (h : delay C s ≤ p.length) : (toRoot C s).append (strip C p h) = p := by
  induction p with
  | nil s =>
    cases s with
    | none => rw [toRoot_none, strip_def]; rfl
    | some s =>
      obtain ⟨c, j⟩ := s
      have := delay_internal_pos C c j
      simp only [Path.length_nil] at h
      omega
  | cons e p ih =>
    cases e with
    | root c hc =>
      rw [toRoot_none, Path.append_nil_left, strip_def]
    | internal c j =>
      rw [toRoot_some, strip_def]
      simp only [Path.append_cons]
      congr 1
      apply ih

/-- Stripping after prepending `toRoot C s` recovers the original root-based continuation. -/
theorem strip_insert (C : Finset (List α)) (s : State C) {t : State C}
    (q : Path C none t) :
    strip C ((toRoot C s).append q) (by simp) = q := by
  apply Path.append_left_injective (toRoot C s)
  exact strip_append C _ _

/-- Complete codeword cycle at the central root along petal `c`. -/
def petal (C : Finset (List α)) (c : Codeword C) (hc : 0 < c.val.length) :
    Path C none none := .cons (.root c hc) (toRoot C (after C c 0))

/-- Definitional unfolding of `petal`. -/
theorem petal_def (C : Finset (List α)) (c : Codeword C) (hc : 0 < c.val.length) :
    petal C c hc = .cons (.root c hc) (toRoot C (after C c 0)) := rfl

/-- The petal path for `c` has length equal to `c.val.length`. -/
@[simp] theorem petal_length (C : Finset (List α)) (c : Codeword C)
    (hc : 0 < c.val.length) : (petal C c hc).length = c.val.length := by
  simp only [petal_def, Path.length_cons, toRoot_length, delay_def,
    remainder_after_zero, List.length_tail]
  omega

/-- Any path from `none` of length at least `k` factors uniquely as a first complete petal followed
by a remaining root-based path. -/
theorem first_petal_factor (C : Finset (List α)) (k : ℕ)
    (hbound : ∀ c ∈ C, c.length ≤ k) {t : State C} (p : Path C none t)
    (hlen : k ≤ p.length) (hk : 0 < k) :
    ∃ c : Codeword C, ∃ hc : 0 < c.val.length, ∃ q : Path C none t,
      (petal C c hc).append q = p := by
  cases p with
  | nil => simp only [Path.length_nil] at hlen; omega
  | cons e tail =>
    cases e with
    | root c hc =>
      have hd : delay C (after C c 0) ≤ tail.length := by
        have hb := hbound c.val c.property
        simp only [Path.length_cons] at hlen
        simp only [delay_def, remainder_after_zero, List.length_tail]
        omega
      refine ⟨c, hc, strip C tail hd, ?_⟩
      simp only [petal_def, Path.append_cons]
      rw [strip_append]

/-- Extracts the codeword on the first outgoing root edge, if the path begins with one. -/
def firstCode {C : Finset (List α)} {s t : State C} : Path C s t → Option (Codeword C)
  | .nil _ => none
  | .cons (.root c _) _ => some c
  | .cons (.internal _ _) _ => none

/-- Definitional unfolding of `firstCode`. -/
theorem firstCode_def {C : Finset (List α)} {s t : State C} (p : Path C s t) :
    firstCode p =
      match p with
      | .nil _ => none
      | .cons (.root c _) _ => some c
      | .cons (.internal _ _) _ => none := by
  cases p with
  | nil => rfl
  | cons e tail => cases e <;> rfl

/-- Prepended complete petals uniquely determine both the petal codeword and the continuation. -/
theorem petal_append_injective (C : Finset (List α)) {t : State C}
    (c d : Codeword C) (hc : 0 < c.val.length) (hd : 0 < d.val.length)
    (p q : Path C none t) (h : (petal C c hc).append p = (petal C d hd).append q) :
    c = d ∧ p = q := by
  have he : c = d := by
    have he' := congrArg firstCode h
    simpa only [petal_def, Path.append_cons, firstCode_def, Option.some.injEq] using he'
  subst d
  exact ⟨rfl, Path.append_left_injective (petal C c hc) h⟩

/-- Every literal flower state has delay at most `k - 1` when codeword lengths are at most `k`. -/
theorem delay_bound (C : Finset (List α)) (k : ℕ)
    (hbound : ∀ c ∈ C, c.length ≤ k) (s : State C) : delay C s ≤ k - 1 := by
  cases s with
  | none => simp
  | some s =>
    obtain ⟨c, j⟩ := s
    have hb := hbound c.val c.property
    simp only [delay_def, remainder_some, List.length_drop]
    omega

/-- Splits a root-based path of length at least `k` into its first complete petal and remaining
tail. -/
def splitPetal (C : Finset (List α)) (k : ℕ)
    (hpos : ∀ c ∈ C, 0 < c.length) (hbound : ∀ c ∈ C, c.length ≤ k)
    {t : State C} (p : Path C none t) (hlen : k ≤ p.length) (hk : 0 < k) :
    Σ c : Codeword C,
      {q : Path C none t // (petal C c (hpos c.val c.property)).append q = p} :=
  match p with
  | .nil _ => False.elim (by simp only [Path.length_nil] at hlen; omega)
  | .cons (.root c hc) tail =>
    have hd : delay C (after C c 0) ≤ tail.length := by
      have hb := hbound c.val c.property
      simp only [Path.length_cons] at hlen
      simp only [delay_def, remainder_after_zero, List.length_tail]
      omega
    ⟨c, ⟨strip C tail hd, by
      simp only [petal_def, Path.append_cons]
      rw [strip_append]⟩⟩

/-- Definitional unfolding of `splitPetal`. -/
theorem splitPetal_def (C : Finset (List α)) (k : ℕ)
    (hpos : ∀ c ∈ C, 0 < c.length) (hbound : ∀ c ∈ C, c.length ≤ k)
    {t : State C} (p : Path C none t) (hlen : k ≤ p.length) (hk : 0 < k) :
    splitPetal C k hpos hbound p hlen hk =
      match p with
      | .nil _ => False.elim (by simp only [Path.length_nil] at hlen; omega)
      | .cons (.root c hc) tail =>
        have hd : delay C (after C c 0) ≤ tail.length := by
          have hb := hbound c.val c.property
          simp only [Path.length_cons] at hlen
          simp only [delay_def, remainder_after_zero, List.length_tail]
          omega
        ⟨c, ⟨strip C tail hd, by
          simp only [petal_def, Path.append_cons]
          rw [strip_append]⟩⟩ := by
  cases p with
  | nil => simp only [Path.length_nil] at hlen; omega
  | cons e tail =>
    cases e with
    | root c hc => rfl

/-- Subtype of literal flower paths from `s` to `t` of exact length `n`. -/
abbrev Fixed (C : Finset (List α)) (n : ℕ) (s t : State C) :=
  {p : Path C s t // p.length = n}

/-- Definitional unfolding of `Fixed`. -/
theorem Fixed_def (C : Finset (List α)) (n : ℕ) (s t : State C) :
    Fixed C n s t = {p : Path C s t // p.length = n} := rfl

/-- Pairs `(c, γ)` consisting of a deleted codeword petal `c` and a shorter path `γ` from `s` to
`t` of length `n - c.val.length`. -/
abbrev Shorter (C : Finset (List α)) (n : ℕ) (s t : State C) :=
  Σ c : Codeword C, Fixed C (n - c.val.length) s t

/-- Definitional unfolding of `Shorter`. -/
theorem Shorter_def (C : Finset (List α)) (n : ℕ) (s t : State C) :
    Shorter C n s t = Σ c : Codeword C, Fixed C (n - c.val.length) s t := rfl

/-- Insert the recorded petal immediately after the shorter path's first visit to the centre,
preserving both endpoints and total length `n`. -/
def insertPetal (C : Finset (List α)) (k n : ℕ)
    (hpos : ∀ c ∈ C, 0 < c.length) (hbound : ∀ c ∈ C, c.length ≤ k)
    (_hk : 0 < k) (hn : 2 * k - 1 ≤ n) (s t : State C)
    (short : Shorter C n s t) : Fixed C n s t :=
  let c := short.1
  let q := short.2.val
  have hd : delay C s ≤ q.length := by
    have hb := hbound c.val c.property
    have hs := delay_bound C k hbound s
    have hq := short.2.property
    change q.length = n - c.val.length at hq
    omega
  let tail := strip C q hd
  ⟨(toRoot C s).append ((petal C c (hpos c.val c.property)).append tail), by
    have he := congrArg Path.length (strip_append C q hd)
    simp only [Path.length_append, toRoot_length] at he
    have hq := short.2.property
    change q.length = n - c.val.length at hq
    have hb := hbound c.val c.property
    simp only [Path.length_append, toRoot_length, petal_length]
    change delay C s + (c.val.length + (strip C q hd).length) = n
    omega⟩

/-- Definitional unfolding of `insertPetal`. -/
theorem insertPetal_def (C : Finset (List α)) (k n : ℕ)
    (hpos : ∀ c ∈ C, 0 < c.length) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hk : 0 < k) (hn : 2 * k - 1 ≤ n) (s t : State C)
    (short : Shorter C n s t) :
    insertPetal C k n hpos hbound hk hn s t short =
      let c := short.1
      let q := short.2.val
      have hd : delay C s ≤ q.length := by
        have hb := hbound c.val c.property
        have hs := delay_bound C k hbound s
        have hq := short.2.property
        change q.length = n - c.val.length at hq
        omega
      let tail := strip C q hd
      ⟨(toRoot C s).append ((petal C c (hpos c.val c.property)).append tail), by
        have he := congrArg Path.length (strip_append C q hd)
        simp only [Path.length_append, toRoot_length] at he
        have hq := short.2.property
        change q.length = n - c.val.length at hq
        have hb := hbound c.val c.property
        simp only [Path.length_append, toRoot_length, petal_length]
        change delay C s + (c.val.length + (strip C q hd).length) = n
        omega⟩ := rfl

/-- Delete the first complete petal after the first centre visit, returning the deleted codeword
and the shortened endpoint-preserving path. -/
def deletePetal (C : Finset (List α)) (k n : ℕ)
    (hpos : ∀ c ∈ C, 0 < c.length) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hk : 0 < k) (hn : 2 * k - 1 ≤ n) (s t : State C)
    (long : Fixed C n s t) : Shorter C n s t :=
  have hd : delay C s ≤ long.val.length := by
    have hs := delay_bound C k hbound s
    have hlong := long.property
    omega
  let rooted := strip C long.val hd
  have hl : k ≤ rooted.length := by
    have he := congrArg Path.length (strip_append C long.val hd)
    simp only [Path.length_append, toRoot_length] at he
    have hs := delay_bound C k hbound s
    have hlong := long.property
    change k ≤ (strip C long.val hd).length
    omega
  let pieces := splitPetal C k hpos hbound rooted hl hk
  ⟨pieces.1, ⟨(toRoot C s).append pieces.2.val, by
    have he := congrArg Path.length pieces.2.property
    simp only [Path.length_append, petal_length] at he
    have hr := congrArg Path.length (strip_append C long.val hd)
    simp only [Path.length_append, toRoot_length] at hr
    have _hlong := long.property
    simp only [Path.length_append, toRoot_length]
    change delay C s + pieces.2.val.length = n - pieces.1.val.length
    change pieces.1.val.length + pieces.2.val.length = (strip C long.val hd).length at he
    omega⟩⟩

/-- Definitional unfolding of `deletePetal`. -/
theorem deletePetal_def (C : Finset (List α)) (k n : ℕ)
    (hpos : ∀ c ∈ C, 0 < c.length) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hk : 0 < k) (hn : 2 * k - 1 ≤ n) (s t : State C)
    (long : Fixed C n s t) :
    deletePetal C k n hpos hbound hk hn s t long =
      have hd : delay C s ≤ long.val.length := by
        have hs := delay_bound C k hbound s
        have _hl := long.property
        omega
      let rooted := strip C long.val hd
      have hl : k ≤ rooted.length := by
        have he := congrArg Path.length (strip_append C long.val hd)
        simp only [Path.length_append, toRoot_length] at he
        have hs := delay_bound C k hbound s
        have _hlong := long.property
        change k ≤ (strip C long.val hd).length
        omega
      let pieces := splitPetal C k hpos hbound rooted hl hk
      ⟨pieces.1, ⟨(toRoot C s).append pieces.2.val, by
        have he := congrArg Path.length pieces.2.property
        simp only [Path.length_append, petal_length] at he
        have hr := congrArg Path.length (strip_append C long.val hd)
        simp only [Path.length_append, toRoot_length] at hr
        have _hlong := long.property
        simp only [Path.length_append, toRoot_length]
        change delay C s + pieces.2.val.length = n - pieces.1.val.length
        change pieces.1.val.length + pieces.2.val.length = (strip C long.val hd).length at he
        omega⟩⟩ := rfl

/-- Reinserting the first deleted petal recovers the original fixed-length path. -/
theorem insert_delete (C : Finset (List α)) (k n : ℕ)
    (hpos : ∀ c ∈ C, 0 < c.length) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hk : 0 < k) (hn : 2 * k - 1 ≤ n) (s t : State C) (p : Fixed C n s t) :
    insertPetal C k n hpos hbound hk hn s t (deletePetal C k n hpos hbound hk hn s t p) = p := by
  apply Subtype.ext
  rw [insertPetal_def, deletePetal_def]
  dsimp only
  rw [strip_insert]
  rw [(splitPetal C k hpos hbound _ _ hk).2.property]
  exact strip_append C p.val _

/-- Petal insertion is injective on pairs `(c, γ)`. -/
theorem insert_injective (C : Finset (List α)) (k n : ℕ)
    (hpos : ∀ c ∈ C, 0 < c.length) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hk : 0 < k) (hn : 2 * k - 1 ≤ n) (s t : State C) :
    Function.Injective (insertPetal C k n hpos hbound hk hn s t) := by
  rintro ⟨c, p⟩ ⟨d, q⟩ h
  have he := congrArg Subtype.val h
  dsimp only [insertPetal] at he
  have hr := Path.append_left_injective (toRoot C s) he
  obtain ⟨hcd, htail⟩ := petal_append_injective C c d _ _ _ _ hr
  subst d
  have hdp : delay C s ≤ p.val.length := by
    have hb := hbound c.val c.property
    have hs := delay_bound C k hbound s
    have hp := p.property
    change p.val.length = n - c.val.length at hp
    omega
  have hdq : delay C s ≤ q.val.length := by
    have hb := hbound c.val c.property
    have hs := delay_bound C k hbound s
    have hq := q.property
    change q.val.length = n - c.val.length at hq
    omega
  have hpq : p.val = q.val := by
    rw [← strip_append C p.val hdp, ← strip_append C q.val hdq]
    congr 1
  have hs : p = q := Subtype.ext hpq
  subst q
  rfl

/-- Deleting after inserting a petal recovers the original pair `(c, γ)`. -/
theorem delete_insert (C : Finset (List α)) (k n : ℕ)
    (hpos : ∀ c ∈ C, 0 < c.length) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hk : 0 < k) (hn : 2 * k - 1 ≤ n) (s t : State C) (p : Shorter C n s t) :
    deletePetal C k n hpos hbound hk hn s t (insertPetal C k n hpos hbound hk hn s t p) = p := by
  apply insert_injective C k n hpos hbound hk hn s t
  exact insert_delete C k n hpos hbound hk hn s t _

/-- Endpoint-preserving first-petal deletion/insertion bijection between length-`n` paths and
shorter-path pairs `(c, γ)` for `n ≥ 2 * k - 1`. -/
def deletionInsertionEquiv (C : Finset (List α)) (k n : ℕ)
    (hpos : ∀ c ∈ C, 0 < c.length) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hk : 0 < k) (hn : 2 * k - 1 ≤ n) (s t : State C) :
    Fixed C n s t ≃ Shorter C n s t where
  toFun := deletePetal C k n hpos hbound hk hn s t
  invFun := insertPetal C k n hpos hbound hk hn s t
  left_inv := insert_delete C k n hpos hbound hk hn s t
  right_inv := delete_insert C k n hpos hbound hk hn s t

/-- Definitional unfolding of `deletionInsertionEquiv`. -/
theorem deletionInsertionEquiv_def (C : Finset (List α)) (k n : ℕ)
    (hpos : ∀ c ∈ C, 0 < c.length) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hk : 0 < k) (hn : 2 * k - 1 ≤ n) (s t : State C) :
    deletionInsertionEquiv C k n hpos hbound hk hn s t =
      { toFun := deletePetal C k n hpos hbound hk hn s t
        invFun := insertPetal C k n hpos hbound hk hn s t
        left_inv := insert_delete C k n hpos hbound hk hn s t
        right_inv := delete_insert C k n hpos hbound hk hn s t } := rfl

/-- Forward application of `deletionInsertionEquiv` executes `deletePetal`. -/
theorem deletionInsertionEquiv_apply (C : Finset (List α)) (k n : ℕ)
    (hpos : ∀ c ∈ C, 0 < c.length) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hk : 0 < k) (hn : 2 * k - 1 ≤ n) (s t : State C) (p : Fixed C n s t) :
    deletionInsertionEquiv C k n hpos hbound hk hn s t p =
      deletePetal C k n hpos hbound hk hn s t p := rfl

/-- Inverse application of `deletionInsertionEquiv` executes `insertPetal`. -/
theorem deletionInsertionEquiv_symm_apply (C : Finset (List α)) (k n : ℕ)
    (hpos : ∀ c ∈ C, 0 < c.length) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hk : 0 < k) (hn : 2 * k - 1 ≤ n) (s t : State C) (q : Shorter C n s t) :
    (deletionInsertionEquiv C k n hpos hbound hk hn s t).symm q =
      insertPetal C k n hpos hbound hk hn s t q := rfl

/-- The singleton word label carried by a single flower edge. -/
def Edge.word {C : Finset (List α)} {s t : State C} : Edge C s t → List α
  | .root c _ => c.val.take 1
  | .internal c j => (remainder C (some ⟨c, j⟩)).take 1

/-- Definitional unfolding of `Edge.word`. -/
theorem Edge.word_def {C : Finset (List α)} {s t : State C} (e : Edge C s t) :
    e.word =
      match e with
      | .root c _ => c.val.take 1
      | .internal c j => (remainder C (some ⟨c, j⟩)).take 1 := by
  cases e <;> rfl

/-- Every edge label has length `1`. -/
theorem Edge.word_length {C : Finset (List α)} {s t : State C} (e : Edge C s t) :
    e.word.length = 1 := by
  cases e with
  | root c hc => simp only [Edge.word_def, List.length_take]; omega
  | internal c j =>
    have hp := delay_internal_pos C c j
    simp only [Edge.word_def, List.length_take]
    rw [delay_def] at hp
    omega

/-- The concatenated word label spelled along a literal flower path. -/
def Path.word {C : Finset (List α)} {s t : State C} : Path C s t → List α
  | .nil _ => []
  | .cons e p => e.word ++ p.word

/-- Definitional unfolding of `Path.word`. -/
theorem Path.word_def {C : Finset (List α)} {s t : State C} (p : Path C s t) :
    p.word =
      match p with
      | .nil _ => []
      | .cons e q => e.word ++ q.word := by
  cases p <;> rfl

/-- The empty path spells the empty word. -/
@[simp] theorem Path.word_nil {C : Finset (List α)} (s : State C) :
    (Path.nil (C := C) s).word = [] := rfl

/-- Prepending an edge prepends its singleton label to the spelled word. -/
theorem Path.word_cons {C : Finset (List α)} {s t u : State C}
    (e : Edge C s t) (p : Path C t u) :
    (Path.cons e p).word = e.word ++ p.word := rfl

/-- The word spelled by a path has length equal to the number of edges. -/
@[simp] theorem Path.word_length {C : Finset (List α)} {s t : State C} (p : Path C s t) :
    p.word.length = p.length := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [Path.word_cons, Path.length_cons, Edge.word_length, ih, Nat.add_comm]

/-- Path concatenation corresponds to word concatenation. -/
@[simp] theorem Path.word_append {C : Finset (List α)} {s t u : State C}
    (p : Path C s t) (q : Path C t u) : (p.append q).word = p.word ++ q.word := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [Path.word_cons, Path.append_cons, ih, List.append_assoc]

/-- The forced return path `toRoot C s` spells `remainder C s`. -/
@[simp] theorem toRoot_word (C : Finset (List α)) (s : State C) :
    (toRoot C s).word = remainder C s := by
  induction s using toRoot.induct with
  | case1 => simp [toRoot_none]
  | case2 c j ih =>
    rw [toRoot_some]
    simp only [Path.word_cons, Edge.word_def, ih, remainder_after_succ]
    simpa using List.take_append_drop 1 (remainder C (some ⟨c, j⟩))

/-- The petal path for `c` spells the codeword `c.val`. -/
@[simp] theorem petal_word (C : Finset (List α)) (c : Codeword C)
    (hc : 0 < c.val.length) : (petal C c hc).word = c.val := by
  simp only [petal_def, Path.word_cons, Edge.word_def, toRoot_word, remainder_after_zero]
  simpa using List.take_append_drop 1 c.val

end PathSurgery

section Counting

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
private theorem take_one_of_head {xs : List α} {a : α} (h : xs.head? = some a) :
    xs.take 1 = [a] := by
  cases xs with
  | nil => simp at h
  | cons b bs => simpa using h

/-- Any explicit path from `s` to `t` witnesses a positive entry in `FlowerAutomaton.ways`. -/
theorem path_count_positive (C : Finset (List α)) {s t : State C} (p : Path C s t) :
    0 < FlowerAutomaton.ways C p.word s t := by
  induction p with
  | nil s => simp
  | cons e p ih =>
    cases e with
    | root c hc =>
      obtain ⟨a, u, he⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hc)
      have ha : c.val.head? = some a := by simp [he]
      simp only [Path.word_cons, Edge.word_def, take_one_of_head ha, List.singleton_append]
      rw [FlowerAutomaton.ways_cons_root]
      apply lt_of_lt_of_le ?_
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c))
      simpa only [ha, ↓reduceIte] using ih
    | internal c j =>
      obtain ⟨a, u, he⟩ := List.exists_cons_of_ne_nil (remainder_internal_ne_nil C c j)
      have ha : (remainder C (some ⟨c, j⟩)).head? = some a := by simp [he]
      simpa only [Path.word_cons, Edge.word_def, take_one_of_head ha, List.singleton_append,
        FlowerAutomaton.ways_cons_internal, ha, ↓reduceIte] using ih

/-- Positive `FlowerAutomaton.ways` entries correspond precisely to explicit `Path`s spelling `w`.
-/
theorem ways_pos_iff_path (C : Finset (List α)) (w : List α) (s t : State C) :
    0 < FlowerAutomaton.ways C w s t ↔ ∃ p : Path C s t, p.word = w := by
  constructor
  · intro hp
    induction w generalizing s with
    | nil =>
      have hst : s = t := by
        by_contra h
        simp [h] at hp
      subst t
      exact ⟨.nil s, rfl⟩
    | cons a w ih =>
      cases s with
      | none =>
        rw [FlowerAutomaton.ways_cons_root] at hp
        have hex : ∃ c : Codeword C, 0 < (if c.val.head? = some a then
            FlowerAutomaton.ways C w (after C c 0) t else 0) := by
          by_contra hn
          push Not at hn
          have hz : (∑ c : Codeword C, if c.val.head? = some a then
              FlowerAutomaton.ways C w (after C c 0) t else 0) = 0 :=
            Finset.sum_eq_zero (fun c _ => by have := hn c; omega)
          omega
        obtain ⟨c, hc⟩ := hex
        have ha : c.val.head? = some a := by split_ifs at hc with h <;> simp_all
        simp only [ha, ↓reduceIte] at hc
        obtain ⟨p, hw⟩ := ih (after C c 0) hc
        have hl : 0 < c.val.length := by
          cases he : c.val with
          | nil => simp [he] at ha
          | cons b bs => simp
        refine ⟨.cons (.root c hl) p, ?_⟩
        simp only [Path.word_cons, Edge.word_def, take_one_of_head ha, List.singleton_append, hw]
      | some s =>
        obtain ⟨c, j⟩ := s
        rw [FlowerAutomaton.ways_cons_internal] at hp
        have ha : (remainder C (some ⟨c, j⟩)).head? = some a := by
          split_ifs at hp with h <;> simp_all
        simp only [ha, ↓reduceIte] at hp
        obtain ⟨p, hw⟩ := ih (after C c (j.val + 1)) hp
        refine ⟨.cons (.internal c j) p, ?_⟩
        simp only [Path.word_cons, Edge.word_def, take_one_of_head ha, List.singleton_append, hw]
  · rintro ⟨p, rfl⟩
    exact path_count_positive C p

end Counting

end FlowerPaths

end Papers.arxiv_2609_30817
