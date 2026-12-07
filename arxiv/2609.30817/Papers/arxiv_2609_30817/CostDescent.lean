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

public import Papers.arxiv_2609_30817.CostModel
import Papers.arxiv_2609_30817.MatrixCore
import Mathlib.Tactic.Linarith

/-!
# Cost-Accounted Descent Engine (`arXiv:2609.30817v2`)

Generic cost-accounted rank-descent driver over `Work`. Separates the executable operations and
specification functions (`DescentMachine`) from their correctness and rank-drop proofs
(`IsDescentMachine`), charging every candidate evaluation, strict comparison, rank check, and
recursive call directly on the executed program.

## Main declarations

* `Papers.arxiv_2609_30817.CostDescent.scan`,
  `Papers.arxiv_2609_30817.CostDescent.scan_def`,
  `Papers.arxiv_2609_30817.CostDescent.scan_some`,
  `Papers.arxiv_2609_30817.CostDescent.scan_none`,
  `Papers.arxiv_2609_30817.CostDescent.scan_cost`
* `Papers.arxiv_2609_30817.CostDescent.DescentMachine`,
  `Papers.arxiv_2609_30817.CostDescent.DescentMachine_def`,
  `Papers.arxiv_2609_30817.CostDescent.IsDescentMachine`,
  `Papers.arxiv_2609_30817.CostDescent.IsDescentMachine_def`
* `Papers.arxiv_2609_30817.CostDescent.DescentMachine.evaluate`,
  `Papers.arxiv_2609_30817.CostDescent.DescentMachine.evaluate_def`,
  `Papers.arxiv_2609_30817.CostDescent.DescentMachine.evaluate_value`
* `Papers.arxiv_2609_30817.CostDescent.DescentMachine.select`,
  `Papers.arxiv_2609_30817.CostDescent.DescentMachine.select_def`,
  `Papers.arxiv_2609_30817.CostDescent.DescentMachine.select_cost`
* `Papers.arxiv_2609_30817.CostDescent.DescentMachine.descend`,
  `Papers.arxiv_2609_30817.CostDescent.DescentMachine.descend_def`,
  `Papers.arxiv_2609_30817.CostDescent.DescentMachine.follow`,
  `Papers.arxiv_2609_30817.CostDescent.DescentMachine.follow_def`,
  `Papers.arxiv_2609_30817.CostDescent.DescentMachine.descend_spec`,
  `Papers.arxiv_2609_30817.CostDescent.DescentMachine.descend_cost`

## Source correspondence

* `code-bounds-proof.tex` (the rotation-descent loop and work
  accounting in Section 3, `thm:algorithm`, and the formal verification appendix).
* `anc/proof/Proof/CostDescent.lean` (splitting `Engine` into data
  `DescentMachine` and predicate `IsDescentMachine`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CostDescent

open CostModel

section Scan

variable {S I : Type*}

/-- A first-success candidate scan charging each evaluated candidate and strict comparison. -/
def scan (evaluate : I → Work (S × ℕ)) (limit : ℕ) : List I → Work (Option (I × S × ℕ))
  | [] => ⟨none, 0⟩
  | i :: is =>
    let candidate := evaluate i
    let compared := natLt candidate.value.2 limit
    if compared.value then
      ⟨some (i, candidate.value.1, candidate.value.2),
        candidate.cost + compared.cost + 1⟩
    else
      let tail := scan evaluate limit is
      ⟨tail.value, candidate.cost + compared.cost + 1 + tail.cost⟩

/-- Definitional unfolding of `scan`. -/
theorem scan_def (evaluate : I → Work (S × ℕ)) (limit : ℕ) (is : List I) :
    scan evaluate limit is =
      match is with
      | [] => ⟨none, 0⟩
      | i :: is =>
        let candidate := evaluate i
        let compared := natLt candidate.value.2 limit
        if compared.value then
          ⟨some (i, candidate.value.1, candidate.value.2),
            candidate.cost + compared.cost + 1⟩
        else
          let tail := scan evaluate limit is
          ⟨tail.value, candidate.cost + compared.cost + 1 + tail.cost⟩ := by
  cases is <;> rfl

/-- When `scan` returns `some q`, `q` came from a list element with value strictly below `limit`. -/
theorem scan_some (evaluate : I → Work (S × ℕ)) (limit : ℕ) (is : List I)
    (q : I × S × ℕ) (h : (scan evaluate limit is).value = some q) :
    q.1 ∈ is ∧ (evaluate q.1).value = q.2 ∧ q.2.2 < limit := by
  induction is with
  | nil =>
    rw [scan_def] at h
    simp at h
  | cons i is ih =>
    rw [scan_def] at h
    dsimp only at h
    split at h
    next hc =>
      cases Option.some.inj h
      exact ⟨List.mem_cons_self, rfl, by simpa only [natLt_value, decide_eq_true_eq] using hc⟩
    next hc =>
      obtain ⟨hm, he, hl⟩ := ih h
      exact ⟨List.mem_cons_of_mem i hm, he, hl⟩

/-- When `scan` returns `none`, every list element evaluates to at least `limit`. -/
theorem scan_none (evaluate : I → Work (S × ℕ)) (limit : ℕ) (is : List I)
    (h : (scan evaluate limit is).value = none) :
    ∀ i ∈ is, limit ≤ (evaluate i).value.2 := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [scan_def] at h
    dsimp only at h
    split at h
    next hc => contradiction
    next hc =>
      have hn : ¬ (evaluate i).value.2 < limit := by
        simpa only [natLt_value, decide_eq_true_eq] using hc
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · omega
      · exact ih h j hj

/-- Uniform upper bound on the work charged by `scan`. -/
theorem scan_cost (evaluate : I → Work (S × ℕ)) (limit : ℕ) (is : List I)
    (B C : ℕ) (hB : ∀ i ∈ is, (evaluate i).cost ≤ B)
    (hC : ∀ i ∈ is, (natLt (evaluate i).value.2 limit).cost ≤ C) :
    (scan evaluate limit is).cost ≤ is.length * (B + C + 1) := by
  induction is with
  | nil => simp [scan_def]
  | cons i is ih =>
    have hi := hB i List.mem_cons_self
    have hc := hC i List.mem_cons_self
    have ht := ih (fun j hj ↦ hB j (List.mem_cons_of_mem i hj))
      (fun j hj ↦ hC j (List.mem_cons_of_mem i hj))
    rw [scan_def]
    dsimp only
    simp only [List.length_cons]
    split
    · nlinarith
    · nlinarith

end Scan

/-- Data-only descent machine pairing executable operations `measure` and `advance` with
specification functions `rank` and `step` and candidate list `labels`. -/
structure DescentMachine (S I : Type*) where
  /-- Specification rank function on states. -/
  rank : S → ℕ
  /-- Specification transition function on states and labels. -/
  step : S → I → S
  /-- Executable rank measurement returning a value and its register cost. -/
  measure : S → Work ℕ
  /-- Executable transition returning the next state and its register cost. -/
  advance : S → I → Work S
  /-- Finite list of candidate labels scanned at each descent step. -/
  labels : List I

/-- Definitional eta identity for `DescentMachine`. -/
theorem DescentMachine_def {S I : Type*} (E : DescentMachine S I) :
    E = ⟨E.rank, E.step, E.measure, E.advance, E.labels⟩ := rfl

/-- Correctness and rank-drop specification for a `DescentMachine`. -/
structure IsDescentMachine {S I : Type*} (E : DescentMachine S I) : Prop where
  /-- `E.measure` computes `E.rank`. -/
  measure_correct : ∀ s, (E.measure s).value = E.rank s
  /-- `E.advance` computes `E.step`. -/
  advance_correct : ∀ s i, (E.advance s i).value = E.step s i
  /-- Every positive-rank state admits a candidate in `E.labels` strictly reducing rank. -/
  drop : ∀ s, 0 < E.rank s → ∃ i ∈ E.labels, E.rank (E.step s i) < E.rank s

/-- Definitional characterization of `IsDescentMachine`. -/
theorem IsDescentMachine_def {S I : Type*} (E : DescentMachine S I) :
    IsDescentMachine E ↔
      (∀ s, (E.measure s).value = E.rank s) ∧
        (∀ s i, (E.advance s i).value = E.step s i) ∧
        (∀ s, 0 < E.rank s → ∃ i ∈ E.labels, E.rank (E.step s i) < E.rank s) :=
  ⟨fun h ↦ ⟨h.measure_correct, h.advance_correct, h.drop⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace DescentMachine

section

variable {S I : Type*}

/-- Execute one transition and rank measurement for candidate label `i` from state `s`. -/
def evaluate (E : DescentMachine S I) (s : S) (i : I) : Work (S × ℕ) :=
  let t := E.advance s i
  let m := E.measure t.value
  ⟨(t.value, m.value), t.cost + m.cost⟩

/-- Definitional unfolding of `DescentMachine.evaluate`. -/
theorem evaluate_def (E : DescentMachine S I) (s : S) (i : I) :
    E.evaluate s i =
      let t := E.advance s i
      let m := E.measure t.value
      ⟨(t.value, m.value), t.cost + m.cost⟩ := rfl

/-- The value returned by `E.evaluate s i` matches `(E.step s i, E.rank (E.step s i))`. -/
@[simp] theorem evaluate_value (E : DescentMachine S I) (hE : IsDescentMachine E)
    (s : S) (i : I) :
    (E.evaluate s i).value = (E.step s i, E.rank (E.step s i)) := by
  simp [evaluate_def, hE.measure_correct, hE.advance_correct]

/-- Extract subtype proof from a successful `scan` hit during `select`. -/
lemma select_some_prop (E : DescentMachine S I) (hE : IsDescentMachine E) (s : S)
    (limit : ℕ) (hl : limit = E.rank s) (q : I × S × ℕ)
    (hr : (scan (E.evaluate s) limit E.labels).value = some q) :
    q.1 ∈ E.labels ∧ q.2.1 = E.step s q.1 ∧ E.rank q.2.1 < E.rank s := by
  have hq := scan_some (E.evaluate s) limit E.labels q hr
  have hv := congrArg Prod.fst hq.2.1
  have hm := congrArg Prod.snd hq.2.1
  simp only [evaluate_value E hE] at hv hm
  exact ⟨hq.1, hv.symm, by simpa only [hl, ← hv, ← hm] using hq.2.2⟩

/-- Contradiction when `scan` returns `none` on a positive-rank state in `select`. -/
lemma select_none_false (E : DescentMachine S I) (hE : IsDescentMachine E) (s : S)
    (limit : ℕ) (hl : limit = E.rank s) (hp : 0 < limit)
    (hr : (scan (E.evaluate s) limit E.labels).value = none) : False := by
  have hnone := scan_none (E.evaluate s) limit E.labels hr
  obtain ⟨i, hi, hd⟩ := hE.drop s (by omega)
  have hb := hnone i hi
  simp only [evaluate_value E hE] at hb
  omega

/-- Select a certified strictly decreasing transition by evaluating the finite candidate scan. -/
def select (E : DescentMachine S I) (hE : IsDescentMachine E) (s : S) (limit : ℕ)
    (hl : limit = E.rank s) (hp : 0 < limit) :
    Work {q : I × S // q.1 ∈ E.labels ∧ q.2 = E.step s q.1 ∧ E.rank q.2 < E.rank s} :=
  let result := scan (E.evaluate s) limit E.labels
  match hr : result.value with
  | some q =>
    ⟨⟨(q.1, q.2.1), select_some_prop E hE s limit hl q hr⟩, result.cost⟩
  | none => False.elim (select_none_false E hE s limit hl hp hr)

/-- Definitional unfolding of `DescentMachine.select`. -/
theorem select_def (E : DescentMachine S I) (hE : IsDescentMachine E) (s : S) (limit : ℕ)
    (hl : limit = E.rank s) (hp : 0 < limit) :
    E.select hE s limit hl hp =
      let result := scan (E.evaluate s) limit E.labels
      match hr : result.value with
      | some q =>
        ⟨⟨(q.1, q.2.1), select_some_prop E hE s limit hl q hr⟩, result.cost⟩
      | none => False.elim (select_none_false E hE s limit hl hp hr) := rfl

/-- The work charged by `select` equals the work of the underlying `scan`. -/
theorem select_cost (E : DescentMachine S I) (hE : IsDescentMachine E) (s : S) (limit : ℕ)
    (hl : limit = E.rank s) (hp : 0 < limit) :
    (E.select hE s limit hl hp).cost = (scan (E.evaluate s) limit E.labels).cost := by
  rw [select_def]
  dsimp only
  split
  · rfl
  · rename_i h
    exact False.elim (select_none_false E hE s limit hl hp h)

/-- Repeatedly descend to rank `0`, accumulating the cost of rank measurements, zero checks,
candidate scans, and recursive steps. -/
def descend (E : DescentMachine S I) (hE : IsDescentMachine E) (s : S) : Work (List I) :=
  let m := E.measure s
  if hz : m.value = 0 then
    ⟨[], m.cost + (natLt 0 m.value).cost + 1⟩
  else
    let choice := E.select hE s m.value (hE.measure_correct s) (Nat.pos_of_ne_zero hz)
    let tail := E.descend hE choice.value.val.2
    ⟨choice.value.val.1 :: tail.value,
      m.cost + (natLt 0 m.value).cost + 1 + choice.cost + tail.cost + 1⟩
termination_by E.rank s
decreasing_by exact choice.value.property.2.2

/-- Definitional unfolding of `DescentMachine.descend`. -/
theorem descend_def (E : DescentMachine S I) (hE : IsDescentMachine E) (s : S) :
    E.descend hE s =
      let m := E.measure s
      if hz : m.value = 0 then
        ⟨[], m.cost + (natLt 0 m.value).cost + 1⟩
      else
        let choice := E.select hE s m.value (hE.measure_correct s) (Nat.pos_of_ne_zero hz)
        let tail := E.descend hE choice.value.val.2
        ⟨choice.value.val.1 :: tail.value,
          m.cost + (natLt 0 m.value).cost + 1 + choice.cost + tail.cost + 1⟩ := by
  rw [descend]

/-- Execute a list of labels along `E.step`. -/
def follow (E : DescentMachine S I) (s : S) (is : List I) : S :=
  is.foldl E.step s

/-- Definitional unfolding of `DescentMachine.follow`. -/
theorem follow_def (E : DescentMachine S I) (s : S) (is : List I) :
    E.follow s is = is.foldl E.step s := rfl

/-- `descend` returns at most `E.rank s` labels reaching a state of rank `0`. -/
theorem descend_spec (E : DescentMachine S I) (hE : IsDescentMachine E) (s : S) :
    (E.descend hE s).value.length ≤ E.rank s ∧
      E.rank (E.follow s (E.descend hE s).value) = 0 := by
  have aux : ∀ n, ∀ s : S, E.rank s = n →
      (E.descend hE s).value.length ≤ E.rank s ∧
        E.rank (E.follow s (E.descend hE s).value) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hn
      rw [descend_def]
      dsimp only
      split
      next hz =>
        simp only [List.length_nil, Nat.zero_le, follow_def, List.foldl_nil, true_and]
        simpa only [hE.measure_correct] using hz
      next hz =>
        let choice := E.select hE s (E.measure s).value (hE.measure_correct s)
          (Nat.pos_of_ne_zero hz)
        have hdrop := choice.value.property.2.2
        have hrec := ih (E.rank choice.value.val.2) (by omega) choice.value.val.2 rfl
        change (choice.value.val.1 :: (E.descend hE choice.value.val.2).value).length ≤
          E.rank s ∧ E.rank (E.follow s
            (choice.value.val.1 :: (E.descend hE choice.value.val.2).value)) = 0
        constructor
        · simp only [List.length_cons]
          omega
        · simpa only [follow_def, List.foldl_cons, ← choice.value.property.2.1] using hrec.2
  exact aux (E.rank s) s rfl

/-- Work bound for `descend` in terms of uniform per-step bounds on `measure`, `evaluate`, and
the comparison costs. -/
theorem descend_cost (E : DescentMachine S I) (hE : IsDescentMachine E) (K M A C Z : ℕ)
    (hM : ∀ s, E.rank s ≤ K → (E.measure s).cost ≤ M)
    (hA : ∀ s i, E.rank s ≤ K → (E.evaluate s i).cost ≤ A)
    (hC : ∀ s i, E.rank s ≤ K →
      (natLt (E.rank (E.step s i)) (E.rank s)).cost ≤ C)
    (hZ : ∀ s, E.rank s ≤ K → (natLt 0 (E.rank s)).cost ≤ Z)
    (s : S) (hK : E.rank s ≤ K) :
    (E.descend hE s).cost ≤
      (E.rank s + 1) * (M + Z + 1) +
        E.rank s * (E.labels.length * (A + C + 1) + 1) := by
  have aux : ∀ n, ∀ s : S, E.rank s = n → E.rank s ≤ K →
      (E.descend hE s).cost ≤
        (E.rank s + 1) * (M + Z + 1) +
          E.rank s * (E.labels.length * (A + C + 1) + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hn hsK
      rw [descend_def]
      dsimp only
      split
      next hz =>
        have hs := hM s hsK
        have hz' := hZ s hsK
        have hr : E.rank s = 0 := by simpa only [hE.measure_correct] using hz
        simp only [hr, Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
        rw [hE.measure_correct]
        omega
      next hz =>
        let choice := E.select hE s (E.measure s).value (hE.measure_correct s)
          (Nat.pos_of_ne_zero hz)
        have hdrop := choice.value.property.2.2
        have hrec := ih (E.rank choice.value.val.2) (by omega) choice.value.val.2 rfl (by omega)
        have hscan : choice.cost ≤ E.labels.length * (A + C + 1) := by
          rw [select_cost]
          apply scan_cost
          · intro i _
            exact hA s i hsK
          · intro i _
            simpa only [evaluate_value E hE, hE.measure_correct] using hC s i hsK
        have hs := hM s hsK
        have hz' := hZ s hsK
        change (E.measure s).cost + (natLt 0 (E.measure s).value).cost + 1 + choice.cost +
          (E.descend hE choice.value.val.2).cost + 1 ≤ _
        rw [hE.measure_correct]
        nlinarith
  exact aux (E.rank s) s rfl hK

end

end DescentMachine

end CostDescent

end Papers.arxiv_2609_30817
