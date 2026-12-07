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
public import Papers.arxiv_2609_30817.ExtractionDescent
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost-Accounted Prefix Extraction and Table Lookup (`arXiv:2609.30817v2`)

Cost-accounted search primitives, explicit finite-range enumeration, conditional-expectation prefix
extraction, and forward suffix-table construction and lookup over `Work`, together with their
refinement and register-work bounds under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30817.CostPrefix.findW`,
  `Papers.arxiv_2609_30817.CostPrefix.findW_def`,
  `Papers.arxiv_2609_30817.CostPrefix.findW_some`,
  `Papers.arxiv_2609_30817.CostPrefix.findW_none`,
  `Papers.arxiv_2609_30817.CostPrefix.findW_cost`
* `Papers.arxiv_2609_30817.CostPrefix.finRangeW`,
  `Papers.arxiv_2609_30817.CostPrefix.finRangeW_def`,
  `Papers.arxiv_2609_30817.CostPrefix.finRangeW_value`,
  `Papers.arxiv_2609_30817.CostPrefix.finRangeW_cost`
* `Papers.arxiv_2609_30817.CostPrefix.rangeBudget`,
  `Papers.arxiv_2609_30817.CostPrefix.rangeBudget_def`,
  `Papers.arxiv_2609_30817.CostPrefix.rangeW`,
  `Papers.arxiv_2609_30817.CostPrefix.rangeW_def`,
  `Papers.arxiv_2609_30817.CostPrefix.rangeW_value`,
  `Papers.arxiv_2609_30817.CostPrefix.rangeW_cost`
* `Papers.arxiv_2609_30817.CostPrefix.coefficientScan`,
  `Papers.arxiv_2609_30817.CostPrefix.coefficientScan_def`,
  `Papers.arxiv_2609_30817.CostPrefix.coefficientScan_some`,
  `Papers.arxiv_2609_30817.CostPrefix.coefficientScan_none`,
  `Papers.arxiv_2609_30817.CostPrefix.coefficientScan_cost`
* `Papers.arxiv_2609_30817.CostPrefix.extractW`,
  `Papers.arxiv_2609_30817.CostPrefix.extractW_def`,
  `Papers.arxiv_2609_30817.CostPrefix.extractW_correct`,
  `Papers.arxiv_2609_30817.CostPrefix.extractW_correct_bounded`,
  `Papers.arxiv_2609_30817.CostPrefix.extractW_cost`
* `Papers.arxiv_2609_30817.CostPrefix.tableW`,
  `Papers.arxiv_2609_30817.CostPrefix.tableW_def`,
  `Papers.arxiv_2609_30817.CostPrefix.tableW_length`,
  `Papers.arxiv_2609_30817.CostPrefix.tableW_get`,
  `Papers.arxiv_2609_30817.CostPrefix.tableW_cost`
* `Papers.arxiv_2609_30817.CostPrefix.lookupW`,
  `Papers.arxiv_2609_30817.CostPrefix.lookupW_def`,
  `Papers.arxiv_2609_30817.CostPrefix.lookupW_value`,
  `Papers.arxiv_2609_30817.CostPrefix.lookupW_cost`
* `Papers.arxiv_2609_30817.CostPrefix.coefficientTest`,
  `Papers.arxiv_2609_30817.CostPrefix.coefficientTest_def`,
  `Papers.arxiv_2609_30817.CostPrefix.coefficientTest_cost`,
  `Papers.arxiv_2609_30817.CostPrefix.coefficientTest_value`
* `Papers.arxiv_2609_30817.CostPrefix.letterTest`,
  `Papers.arxiv_2609_30817.CostPrefix.letterTest_def`,
  `Papers.arxiv_2609_30817.CostPrefix.letterTest_cost`,
  `Papers.arxiv_2609_30817.CostPrefix.letterTest_value`

## Source correspondence

* `code-bounds-proof.tex` (,
  `\eqref{eq:prefix-invariant}`, and the finite-table prefix extraction and work accounting in
  Section 3, `thm:algorithm`, and the formal verification appendix).
* `anc/proof/Proof/CostPrefix.lean` and `CostPrefixTable.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CostPrefix

open CostModel PrefixExtraction

section SearchPrimitives

/-- First-success search over a list, charging every evaluated predicate and one structural unit
per inspected list node. -/
def findW {α : Type*} (test : α → Work Bool) : List α → Work (Option α)
  | [] => ⟨none, 0⟩
  | a :: as =>
    let checked := test a
    if checked.value then ⟨some a, checked.cost + 1⟩
    else
      let rest := findW test as
      ⟨rest.value, checked.cost + 1 + rest.cost⟩

/-- Definitional unfolding of `findW`. -/
theorem findW_def {α : Type*} (test : α → Work Bool) (as : List α) :
    findW test as =
      match as with
      | [] => ⟨none, 0⟩
      | a :: as =>
        let checked := test a
        if checked.value then ⟨some a, checked.cost + 1⟩
        else
          let rest := findW test as
          ⟨rest.value, checked.cost + 1 + rest.cost⟩ := by
  cases as <;> rfl

/-- When `findW` returns `some a`, `a` belongs to the list and satisfies `test`. -/
theorem findW_some {α : Type*} (test : α → Work Bool) (as : List α) (a : α)
    (h : (findW test as).value = some a) :
    a ∈ as ∧ (test a).value = true := by
  induction as with
  | nil =>
    rw [findW_def] at h
    simp at h
  | cons b bs ih =>
    rw [findW_def] at h
    dsimp only at h
    cases hb : (test b).value with
    | false =>
      rw [hb] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hm, ht⟩ := ih h
      exact ⟨List.mem_cons_of_mem b hm, ht⟩
    | true =>
      rw [hb] at h
      simp only [↓reduceIte] at h
      have he : b = a := Option.some.inj h
      subst b
      exact ⟨List.mem_cons_self, hb⟩

/-- `findW` returns `none` if and only if every list element fails `test`. -/
theorem findW_none {α : Type*} (test : α → Work Bool) (as : List α) :
    (findW test as).value = none ↔ ∀ a ∈ as, (test a).value = false := by
  induction as with
  | nil => simp [findW_def]
  | cons a as ih =>
    rw [findW_def]
    dsimp only
    cases ha : (test a).value <;> simp [ha, ih]

/-- Work bound for `findW` under a uniform per-element test budget. -/
theorem findW_cost {α : Type*} (test : α → Work Bool) (as : List α) (budget : ℕ)
    (h : ∀ a ∈ as, (test a).cost ≤ budget) :
    (findW test as).cost ≤ as.length * (budget + 1) := by
  induction as with
  | nil => simp [findW_def]
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have hr := ih (fun b hb ↦ h b (List.mem_cons_of_mem a hb))
    rw [findW_def]
    dsimp only
    cases ht : (test a).value <;>
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
    · calc
        (test a).cost + 1 + (findW test as).cost
            ≤ budget + 1 + as.length * (budget + 1) := by omega
        _ = (as.length + 1) * (budget + 1) := by ring
    · calc
        (test a).cost + 1 ≤ budget + 1 := by omega
        _ ≤ (as.length + 1) * (budget + 1) := by nlinarith

/-- Charged finite-index enumerator materializing `List.finRange n` and charging each index
increment. -/
def finRangeW : (n : ℕ) → Work (List (Fin n))
  | 0 => ⟨[], 1⟩
  | n + 1 =>
    let previous := finRangeW n
    let shifted := mapW (fun i : Fin n ↦ ⟨i.succ, 1 + Nat.size i.val⟩) previous.value
    ⟨0 :: shifted.value, previous.cost + shifted.cost + 1⟩

/-- Definitional unfolding of `finRangeW`. -/
theorem finRangeW_def (n : ℕ) :
    finRangeW n =
      match n with
      | 0 => ⟨[], 1⟩
      | n + 1 =>
        let previous := finRangeW n
        let shifted := mapW (fun i : Fin n ↦ ⟨i.succ, 1 + Nat.size i.val⟩) previous.value
        ⟨0 :: shifted.value, previous.cost + shifted.cost + 1⟩ := by
  cases n <;> rfl

/-- The value produced by `finRangeW n` is `List.finRange n`. -/
@[simp] theorem finRangeW_value (n : ℕ) : (finRangeW n).value = List.finRange n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finRangeW_def]
    simp [ih, List.finRange_succ]

/-- Cubic work bound for `finRangeW n`. -/
theorem finRangeW_cost (n : ℕ) : (finRangeW n).cost ≤ 4 * (n + 1) ^ 3 := by
  induction n with
  | zero => simp [finRangeW_def]
  | succ n ih =>
    have hm := mapW_cost_le (fun i : Fin n ↦ (⟨i.succ, 1 + Nat.size i.val⟩ : Work (Fin (n + 1))))
      (finRangeW n).value (1 + n) (by
        intro i _
        dsimp only
        have hs := CostModel.size_le_self i.val
        have hn := i.isLt
        omega)
    simp only [finRangeW_value, List.length_finRange] at hm
    rw [finRangeW_def]
    simp only [finRangeW_value]
    nlinarith

/-- Cubic work budget bounding the construction of an index list of length `n`. -/
def rangeBudget (n : ℕ) : ℕ := 8 * (n + 1) ^ 3

/-- Definitional unfolding of `rangeBudget`. -/
theorem rangeBudget_def (n : ℕ) : rangeBudget n = 8 * (n + 1) ^ 3 := rfl

/-- Charged natural-number range enumerator returning `List.range n`. -/
def rangeW (n : ℕ) : Work (List ℕ) :=
  let indices := finRangeW n
  let values := mapW (fun i ↦ pure i.val) indices.value
  ⟨values.value, indices.cost + values.cost⟩

/-- Definitional unfolding of `rangeW`. -/
theorem rangeW_def (n : ℕ) :
    rangeW n =
      let indices := finRangeW n
      let values := mapW (fun i ↦ pure i.val) indices.value
      ⟨values.value, indices.cost + values.cost⟩ := rfl

/-- The value produced by `rangeW n` is `List.range n`. -/
@[simp] theorem rangeW_value (n : ℕ) : (rangeW n).value = List.range n := by
  rw [rangeW_def]
  simp only [mapW_value, pure_value, finRangeW_value]
  exact List.ext_getElem (by simp) (fun i hi _ ↦ by simp)

/-- `rangeW n` charges at most `rangeBudget n`. -/
theorem rangeW_cost (n : ℕ) : (rangeW n).cost ≤ rangeBudget n := by
  have hf := finRangeW_cost n
  have hm := mapW_cost_le (fun i : Fin n ↦ pure i.val) (finRangeW n).value 0
    (by
      intro i _
      rw [CostModel.pure_def])
  simp only [finRangeW_value, List.length_finRange] at hm
  have hp : n + 1 ≤ (n + 1) ^ 3 := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by omega : 0 < n + 1) (by omega : 1 ≤ 3))
  rw [rangeW_def, rangeBudget_def]
  simp only [finRangeW_value]
  omega

/-- First-success scan over `0, ..., bound - 1`, charging both range enumeration and predicate
tests. -/
def coefficientScan (test : ℕ → Work Bool) (bound : ℕ) : Work (Option ℕ) :=
  let indices := rangeW bound
  let selection := findW test indices.value
  ⟨selection.value, indices.cost + selection.cost⟩

/-- Definitional unfolding of `coefficientScan`. -/
theorem coefficientScan_def (test : ℕ → Work Bool) (bound : ℕ) :
    coefficientScan test bound =
      let indices := rangeW bound
      let selection := findW test indices.value
      ⟨selection.value, indices.cost + selection.cost⟩ := rfl

/-- When `coefficientScan` returns `some n`, `n < bound` and `test n` evaluates to `true`. -/
theorem coefficientScan_some (test : ℕ → Work Bool) (bound n : ℕ)
    (h : (coefficientScan test bound).value = some n) :
    n < bound ∧ (test n).value = true := by
  have hh : (findW test (List.range bound)).value = some n := by
    simpa only [coefficientScan_def, rangeW_value] using h
  obtain ⟨hm, ht⟩ := findW_some test (List.range bound) n hh
  exact ⟨List.mem_range.mp hm, ht⟩

/-- `coefficientScan` returns `none` if and only if `test n` is `false` for all `n < bound`. -/
theorem coefficientScan_none (test : ℕ → Work Bool) (bound : ℕ) :
    (coefficientScan test bound).value = none ↔
      ∀ n < bound, (test n).value = false := by
  simpa only [coefficientScan_def, rangeW_value, List.mem_range] using
    findW_none test (List.range bound)

/-- Work bound for `coefficientScan` under a uniform test budget below `bound`. -/
theorem coefficientScan_cost (test : ℕ → Work Bool) (bound budget : ℕ)
    (h : ∀ n < bound, (test n).cost ≤ budget) :
    (coefficientScan test bound).cost ≤ rangeBudget bound + bound * (budget + 1) := by
  have hr := rangeW_cost bound
  have hs := findW_cost test (List.range bound) budget
    (fun n hn ↦ h n (List.mem_range.mp hn))
  simpa only [coefficientScan_def, rangeW_value, List.length_range] using Nat.add_le_add hr hs

end SearchPrimitives

section Extraction

/-- Executable prefix extractor parameterized by charged candidate-letter tests and row-vector
updates, returning `none` if no candidate succeeds. -/
def extractW {α S : Type*} (alphabet : List α)
    (test : ℕ → S → α → Work Bool)
    (update : S → α → Work S) :
    ℕ → S → Work (Option (List α))
  | 0, _ => ⟨some [], 0⟩
  | n + 1, u =>
    let selection := findW (test n u) alphabet
    match selection.value with
    | none => ⟨none, selection.cost + 1⟩
    | some a =>
      let next := update u a
      let tail := extractW alphabet test update n next.value
      ⟨tail.value.map (a :: ·), selection.cost + next.cost + tail.cost + 1⟩

/-- Definitional unfolding of `extractW`. -/
theorem extractW_def {α S : Type*} (alphabet : List α)
    (test : ℕ → S → α → Work Bool) (update : S → α → Work S) (n : ℕ) (u : S) :
    extractW alphabet test update n u =
      match n with
      | 0 => ⟨some [], 0⟩
      | n + 1 =>
        let selection := findW (test n u) alphabet
        match selection.value with
        | none => ⟨none, selection.cost + 1⟩
        | some a =>
          let next := update u a
          let tail := extractW alphabet test update n next.value
          ⟨tail.value.map (a :: ·), selection.cost + next.cost + tail.cost + 1⟩ := by
  cases n <;> rfl

/-- Functional correctness of `extractW` against `step`, `future`, `scalar`, and `run`. -/
theorem extractW_correct {α ι S : Type*} [Fintype α] [Fintype ι]
    (alphabet : List α) (hall : ∀ a, a ∈ alphabet)
    (B : α → Matrix ι ι ℕ) (y : ι → ℕ) (r : ℕ) (denote : S → ι → ℕ)
    (test : ℕ → S → α → Work Bool)
    (htest : ∀ n u a, (test n u a).value = true ↔
      scalar (step B (denote u) a) (future B y n) < r * Fintype.card α ^ n)
    (update : S → α → Work S)
    (hupdate : ∀ u a, denote (update u a).value = step B (denote u) a)
    (n : ℕ) (u : S)
    (h : scalar (denote u) (future B y n) < r * Fintype.card α ^ n) :
    ∃ w, (extractW alphabet test update n u).value = some w ∧
      w.length = n ∧ scalar (run B (denote u) w) y < r := by
  induction n generalizing u with
  | zero =>
    refine ⟨[], rfl, rfl, ?_⟩
    simpa only [future_zero, run_nil, pow_zero, mul_one] using h
  | succ n ih =>
    have hex := exists_good_letter B (denote u) y r n h
    cases hs : (findW (test n u) alphabet).value with
    | none =>
      have hn := (findW_none (test n u) alphabet).mp hs
      obtain ⟨a, ha⟩ := hex
      have ht := (htest n u a).mpr ha
      rw [hn a (hall a)] at ht
      contradiction
    | some a =>
      have hg := (htest n u a).mp (findW_some (test n u) alphabet a hs).2
      have hnext : scalar (denote (update u a).value) (future B y n) <
          r * Fintype.card α ^ n := by simpa only [hupdate] using hg
      obtain ⟨w, hw, hl, hd⟩ := ih (update u a).value hnext
      refine ⟨a :: w, ?_, by simp [hl], ?_⟩
      · rw [extractW_def]
        simp [hs, hw]
      · simpa only [run_cons, hupdate] using hd

/-- Functional correctness of `extractW` requiring test specifications only below `limit`. -/
theorem extractW_correct_bounded {α ι S : Type*} [Fintype α] [Fintype ι]
    (alphabet : List α) (hall : ∀ a, a ∈ alphabet)
    (B : α → Matrix ι ι ℕ) (y : ι → ℕ) (r limit : ℕ) (denote : S → ι → ℕ)
    (test : ℕ → S → α → Work Bool)
    (htest : ∀ n < limit, ∀ u a, (test n u a).value = true ↔
      scalar (step B (denote u) a) (future B y n) < r * Fintype.card α ^ n)
    (update : S → α → Work S)
    (hupdate : ∀ u a, denote (update u a).value = step B (denote u) a)
    (n : ℕ) (hn : n ≤ limit) (u : S)
    (h : scalar (denote u) (future B y n) < r * Fintype.card α ^ n) :
    ∃ w, (extractW alphabet test update n u).value = some w ∧
      w.length = n ∧ scalar (run B (denote u) w) y < r := by
  induction n generalizing u with
  | zero =>
    refine ⟨[], rfl, rfl, ?_⟩
    simpa only [future_zero, run_nil, pow_zero, mul_one] using h
  | succ n ih =>
    have hex := exists_good_letter B (denote u) y r n h
    cases hs : (findW (test n u) alphabet).value with
    | none =>
      have hn' := (findW_none (test n u) alphabet).mp hs
      obtain ⟨a, ha⟩ := hex
      have ht := (htest n (by omega) u a).mpr ha
      rw [hn' a (hall a)] at ht
      contradiction
    | some a =>
      have hg := (htest n (by omega) u a).mp
        (findW_some (test n u) alphabet a hs).2
      have hnext : scalar (denote (update u a).value) (future B y n) <
          r * Fintype.card α ^ n := by simpa only [hupdate] using hg
      obtain ⟨w, hw, hl, hd⟩ := ih (by omega) (update u a).value hnext
      refine ⟨a :: w, ?_, by simp [hl], ?_⟩
      · rw [extractW_def]
        simp [hs, hw]
      · simpa only [run_cons, hupdate] using hd

/-- Work bound for `extractW` under an indexed reachability invariant `Inv`. -/
theorem extractW_cost {α S : Type*}
    (alphabet : List α)
    (test : ℕ → S → α → Work Bool)
    (update : S → α → Work S)
    (Inv : ℕ → S → Prop) (testBudget updateBudget : ℕ)
    (hclosed : ∀ n u a, Inv (n + 1) u → a ∈ alphabet → Inv n (update u a).value)
    (htest : ∀ n u a, Inv (n + 1) u → a ∈ alphabet → (test n u a).cost ≤ testBudget)
    (hupdate : ∀ n u a, Inv (n + 1) u → a ∈ alphabet → (update u a).cost ≤ updateBudget)
    (n : ℕ) (u : S) (hu : Inv n u) :
    (extractW alphabet test update n u).cost ≤
      n * (alphabet.length * (testBudget + 1) + updateBudget + 1) := by
  induction n generalizing u with
  | zero => simp [extractW_def]
  | succ n ih =>
    have hs := findW_cost (test n u) alphabet testBudget
      (fun a ha ↦ htest n u a hu ha)
    cases he : (findW (test n u) alphabet).value with
    | none =>
      rw [extractW_def]
      simp only [he]
      nlinarith
    | some a =>
      have ha := (findW_some (test n u) alphabet a he).1
      have hn := ih (update u a).value (hclosed n u a hu ha)
      have hc := hupdate n u a hu ha
      rw [extractW_def]
      simp only [he]
      nlinarith

end Extraction

section TableLookup

/-- Forward pass materializing `n + 1` successive states of `advance`, ordered by increasing step
index starting from `s`. -/
def tableW {S : Type*} (advance : S → Work S) : ℕ → S → Work (List S)
  | 0, s => ⟨[s], 1⟩
  | n + 1, s =>
    let next := advance s
    let rest := tableW advance n next.value
    ⟨s :: rest.value, next.cost + rest.cost + 1⟩

/-- Definitional unfolding of `tableW`. -/
theorem tableW_def {S : Type*} (advance : S → Work S) (n : ℕ) (s : S) :
    tableW advance n s =
      match n with
      | 0 => ⟨[s], 1⟩
      | n + 1 =>
        let next := advance s
        let rest := tableW advance n next.value
        ⟨s :: rest.value, next.cost + rest.cost + 1⟩ := by
  cases n <;> rfl

/-- The list produced by `tableW advance n s` has length `n + 1`. -/
theorem tableW_length {S : Type*} (advance : S → Work S) (n : ℕ) (s : S) :
    (tableW advance n s).value.length = n + 1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [tableW_def]
    simp [ih]

/-- Denotation of entry `j` produced by `tableW` equals the `j`-fold iterate of `f`. -/
theorem tableW_get {S T : Type*} (advance : S → Work S) (denote : S → T)
    (f : T → T) (hstep : ∀ s, denote (advance s).value = f (denote s))
    (n : ℕ) (s : S) (j : ℕ) (hj : j < (tableW advance n s).value.length) :
    denote ((tableW advance n s).value[j]) = (f^[j]) (denote s) := by
  induction n generalizing s j with
  | zero =>
    rw [tableW_length] at hj
    have hjz : j = 0 := by omega
    subst j
    rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have hj' : j < (tableW advance n (advance s).value).value.length := by
        rw [tableW_length] at hj ⊢
        omega
      have hget : (tableW advance (n + 1) s).value[j + 1] =
          (tableW advance n (advance s).value).value[j] := rfl
      rw [hget, ih (advance s).value j hj', hstep]
      exact (Function.iterate_succ_apply f j (denote s)).symm

/-- Work bound for `tableW` under an indexed invariant `Inv`. -/
theorem tableW_cost {S : Type*} (advance : S → Work S)
    (Inv : ℕ → S → Prop) (budget : ℕ)
    (hstep : ∀ n s, Inv (n + 1) s → Inv n (advance s).value)
    (hcost : ∀ n s, Inv (n + 1) s → (advance s).cost ≤ budget)
    (n : ℕ) (s : S) (hs : Inv n s) :
    (tableW advance n s).cost ≤ n * (budget + 1) + 1 := by
  induction n generalizing s with
  | zero => simp [tableW_def]
  | succ n ih =>
    have ht := ih (advance s).value (hstep n s hs)
    have hc := hcost n s hs
    rw [tableW_def]
    dsimp only
    nlinarith

/-- List lookup charging index traversal and bit size at each recursive step, returning
`fallback` on out-of-range indices. -/
def lookupW {S : Type*} (fallback : S) : List S → ℕ → Work S
  | [], _ => ⟨fallback, 1⟩
  | s :: _, 0 => ⟨s, 1⟩
  | _ :: ss, n + 1 =>
    let rest := lookupW fallback ss n
    ⟨rest.value, rest.cost + 1 + Nat.size (n + 1)⟩

/-- Definitional unfolding of `lookupW`. -/
theorem lookupW_def {S : Type*} (fallback : S) (ss : List S) (n : ℕ) :
    lookupW fallback ss n =
      match ss, n with
      | [], _ => ⟨fallback, 1⟩
      | s :: _, 0 => ⟨s, 1⟩
      | _ :: ss, n + 1 =>
        let rest := lookupW fallback ss n
        ⟨rest.value, rest.cost + 1 + Nat.size (n + 1)⟩ := by
  cases ss <;> cases n <;> rfl

/-- When `n < ss.length`, `lookupW` returns `ss[n]`. -/
theorem lookupW_value {S : Type*} (fallback : S) (ss : List S) (n : ℕ)
    (hn : n < ss.length) : (lookupW fallback ss n).value = ss[n] := by
  induction ss generalizing n with
  | nil => simp at hn
  | cons s ss ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [lookupW_def]
      exact ih n (by simpa using hn)

/-- Work bound for `lookupW` in terms of `n` and `Nat.size n`. -/
theorem lookupW_cost {S : Type*} (fallback : S) (ss : List S) (n : ℕ) :
    (lookupW fallback ss n).cost ≤ (n + 1) * (1 + Nat.size n) := by
  induction ss generalizing n with
  | nil =>
    simp [lookupW_def]
    nlinarith
  | cons s ss ih =>
    cases n with
    | zero => simp [lookupW_def]
    | succ n =>
      have hh := ih n
      have hm : Nat.size n ≤ Nat.size (n + 1) := Nat.size_le_size (by omega)
      rw [lookupW_def]
      dsimp only
      nlinarith

/-- Scalar coefficient comparison against a stored `(suffix, threshold)` table entry. -/
def coefficientTest {S : Type*}
    (lookup : ℕ → Work (S × ℕ)) (dot : S → S → Work ℕ)
    (x : S) (n : ℕ) : Work Bool :=
  let entry := lookup n
  let score := dot x entry.value.1
  let compared := natLt score.value entry.value.2
  ⟨compared.value, entry.cost + score.cost + compared.cost⟩

/-- Definitional unfolding of `coefficientTest`. -/
theorem coefficientTest_def {S : Type*}
    (lookup : ℕ → Work (S × ℕ)) (dot : S → S → Work ℕ)
    (x : S) (n : ℕ) :
    coefficientTest lookup dot x n =
      let entry := lookup n
      let score := dot x entry.value.1
      let compared := natLt score.value entry.value.2
      ⟨compared.value, entry.cost + score.cost + compared.cost⟩ := rfl

/-- Candidate-letter test combining a row update with a stored suffix/threshold comparison. -/
def letterTest {α S : Type*}
    (lookup : ℕ → Work (S × ℕ)) (dot : S → S → Work ℕ)
    (update : S → α → Work S) (n : ℕ) (u : S) (a : α) : Work Bool :=
  let next := update u a
  let checked := coefficientTest lookup dot next.value n
  ⟨checked.value, next.cost + checked.cost⟩

/-- Definitional unfolding of `letterTest`. -/
theorem letterTest_def {α S : Type*}
    (lookup : ℕ → Work (S × ℕ)) (dot : S → S → Work ℕ)
    (update : S → α → Work S) (n : ℕ) (u : S) (a : α) :
    letterTest lookup dot update n u a =
      let next := update u a
      let checked := coefficientTest lookup dot next.value n
      ⟨checked.value, next.cost + checked.cost⟩ := rfl

/-- Work bound for `coefficientTest`. -/
theorem coefficientTest_cost {S : Type*}
    (lookup : ℕ → Work (S × ℕ)) (dot : S → S → Work ℕ)
    (x : S) (n lookupBudget dotBudget bits : ℕ)
    (hl : (lookup n).cost ≤ lookupBudget)
    (hd : (dot x (lookup n).value.1).cost ≤ dotBudget)
    (hb : Nat.size (dot x (lookup n).value.1).value ≤ bits)
    (ht : Nat.size (lookup n).value.2 ≤ bits) :
    (coefficientTest lookup dot x n).cost ≤ lookupBudget + dotBudget + 1 + 2 * bits := by
  simp only [coefficientTest_def, CostModel.natLt_def]
  omega

/-- Work bound for `letterTest`. -/
theorem letterTest_cost {α S : Type*}
    (lookup : ℕ → Work (S × ℕ)) (dot : S → S → Work ℕ)
    (update : S → α → Work S) (n : ℕ) (u : S) (a : α)
    (updateBudget testBudget : ℕ)
    (hu : (update u a).cost ≤ updateBudget)
    (ht : (coefficientTest lookup dot (update u a).value n).cost ≤ testBudget) :
    (letterTest lookup dot update n u a).cost ≤ updateBudget + testBudget := by
  simp only [letterTest_def]
  omega

/-- Functional refinement of `coefficientTest` below `limit`. -/
theorem coefficientTest_value {α ι S : Type*} [Fintype α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (y : ι → ℕ) (r limit : ℕ)
    (denote : S → ι → ℕ) (lookup : ℕ → Work (S × ℕ))
    (hlookup : ∀ n < limit, denote (lookup n).value.1 = future B y n ∧
      (lookup n).value.2 = r * Fintype.card α ^ n)
    (dot : S → S → Work ℕ)
    (hdot : ∀ u z, (dot u z).value = scalar (denote u) (denote z))
    (x : S) (n : ℕ) (hn : n < limit) :
    (coefficientTest lookup dot x n).value = true ↔
      scalar (denote x) (future B y n) < r * Fintype.card α ^ n := by
  simp [coefficientTest_def, CostModel.natLt_def, hdot, (hlookup n hn).1, (hlookup n hn).2]

/-- Functional refinement of `letterTest` below `limit`. -/
theorem letterTest_value {α ι S : Type*} [Fintype α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (y : ι → ℕ) (r limit : ℕ)
    (denote : S → ι → ℕ) (lookup : ℕ → Work (S × ℕ))
    (hlookup : ∀ n < limit, denote (lookup n).value.1 = future B y n ∧
      (lookup n).value.2 = r * Fintype.card α ^ n)
    (dot : S → S → Work ℕ)
    (hdot : ∀ u z, (dot u z).value = scalar (denote u) (denote z))
    (update : S → α → Work S)
    (hupdate : ∀ u a, denote (update u a).value = step B (denote u) a)
    (u : S) (n : ℕ) (hn : n < limit) (a : α) :
    (letterTest lookup dot update n u a).value = true ↔
      scalar (step B (denote u) a) (future B y n) < r * Fintype.card α ^ n := by
  rw [letterTest_def]
  dsimp only
  rw [coefficientTest_value B y r limit denote lookup hlookup dot hdot _ n hn, hupdate]

end TableLookup

end CostPrefix

end Papers.arxiv_2609_30817
