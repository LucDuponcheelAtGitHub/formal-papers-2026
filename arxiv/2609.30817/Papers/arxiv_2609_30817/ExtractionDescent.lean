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

public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2609_30817.MatrixCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Constructive Prefix Extraction and Mass Descent (`arXiv:2609.30817v2`)

Deterministic conditional-expectation word extraction, state-space reindexing invariance, and
strict mass-descent rotation selection over nonnegative integer matrices, verified in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2609_30817.PrefixExtraction.step`,
  `Papers.arxiv_2609_30817.PrefixExtraction.step_def`
* `Papers.arxiv_2609_30817.PrefixExtraction.future`,
  `Papers.arxiv_2609_30817.PrefixExtraction.future_def`,
  `Papers.arxiv_2609_30817.PrefixExtraction.future_zero`,
  `Papers.arxiv_2609_30817.PrefixExtraction.future_succ`
* `Papers.arxiv_2609_30817.PrefixExtraction.scalar`,
  `Papers.arxiv_2609_30817.PrefixExtraction.scalar_def`
* `Papers.arxiv_2609_30817.PrefixExtraction.run`,
  `Papers.arxiv_2609_30817.PrefixExtraction.run_def`,
  `Papers.arxiv_2609_30817.PrefixExtraction.run_nil`,
  `Papers.arxiv_2609_30817.PrefixExtraction.run_cons`
* `Papers.arxiv_2609_30817.PrefixExtraction.wordMatrix`,
  `Papers.arxiv_2609_30817.PrefixExtraction.wordMatrix_def`,
  `Papers.arxiv_2609_30817.PrefixExtraction.wordMatrix_nil`,
  `Papers.arxiv_2609_30817.PrefixExtraction.wordMatrix_cons`,
  `Papers.arxiv_2609_30817.PrefixExtraction.run_eq_vecMul_wordMatrix`
* `Papers.arxiv_2609_30817.PrefixExtraction.scalar_future_succ`,
  `Papers.arxiv_2609_30817.PrefixExtraction.sum_words_succ_nat`,
  `Papers.arxiv_2609_30817.PrefixExtraction.scalar_future_eq_sum_words`,
  `Papers.arxiv_2609_30817.PrefixExtraction.aggregate_lt_of_deficient`,
  `Papers.arxiv_2609_30817.PrefixExtraction.exists_good_letter`
* `Papers.arxiv_2609_30817.PrefixExtraction.chooseLetter`,
  `Papers.arxiv_2609_30817.PrefixExtraction.chooseLetter_def`,
  `Papers.arxiv_2609_30817.PrefixExtraction.chooseLetter_good`
* `Papers.arxiv_2609_30817.PrefixExtraction.extractAux`,
  `Papers.arxiv_2609_30817.PrefixExtraction.extractAux_def`,
  `Papers.arxiv_2609_30817.PrefixExtraction.extractAux_length`,
  `Papers.arxiv_2609_30817.PrefixExtraction.extractAux_correct`,
  `Papers.arxiv_2609_30817.PrefixExtraction.constructive_short_deficiency`
* `Papers.arxiv_2609_30817.PrefixExtraction.chooseDeficientLength`,
  `Papers.arxiv_2609_30817.PrefixExtraction.chooseDeficientLength_def`,
  `Papers.arxiv_2609_30817.PrefixExtraction.chooseDeficientLength_lt`,
  `Papers.arxiv_2609_30817.PrefixExtraction.chooseDeficientLength_good`
* `Papers.arxiv_2609_30817.PrefixExtraction.extractFromRange`,
  `Papers.arxiv_2609_30817.PrefixExtraction.extractFromRange_def`,
  `Papers.arxiv_2609_30817.PrefixExtraction.extractFromRange_length`,
  `Papers.arxiv_2609_30817.PrefixExtraction.extractFromRange_correct`
* `Papers.arxiv_2609_30817.PrefixExtraction.scalar_reindex`,
  `Papers.arxiv_2609_30817.PrefixExtraction.future_reindex`,
  `Papers.arxiv_2609_30817.PrefixExtraction.step_reindex`,
  `Papers.arxiv_2609_30817.PrefixExtraction.run_reindex`,
  `Papers.arxiv_2609_30817.PrefixExtraction.future_scalar_reindex`,
  `Papers.arxiv_2609_30817.PrefixExtraction.run_scalar_reindex`
* `Papers.arxiv_2609_30817.MassDescent.chooseDrop`,
  `Papers.arxiv_2609_30817.MassDescent.chooseDrop_def`,
  `Papers.arxiv_2609_30817.MassDescent.chooseDrop_good`
* `Papers.arxiv_2609_30817.MassDescent.rotations`,
  `Papers.arxiv_2609_30817.MassDescent.rotations_def`,
  `Papers.arxiv_2609_30817.MassDescent.rotations_spec`,
  `Papers.arxiv_2609_30817.MassDescent.rotations_length_lt_card`,
  `Papers.arxiv_2609_30817.MassDescent.rotations_product_zero`

## Source correspondence

* `code-bounds-proof.tex` (,
  `\eqref{eq:prefix-invariant}`, , `\eqref{eq:strict-descent}`, and the
  deterministic prefix-extraction and rotation-descent algorithms in Section 3, `thm:algorithm`).
* `anc/proof/Proof/ConstructiveExtraction.lean`,
  `ReindexExtraction.lean`, and `ConstructiveDescent.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

open scoped BigOperators

namespace PrefixExtraction

section Core

/-- The row-vector update after reading one letter. -/
def step {α ι : Type*} [Fintype ι] (B : α → Matrix ι ι ℕ) (u : ι → ℕ) (a : α) : ι → ℕ :=
  Matrix.vecMul u (B a)

/-- Definitional unfolding of `step`. -/
theorem step_def {α ι : Type*} [Fintype ι]
    (B : α → Matrix ι ι ℕ) (u : ι → ℕ) (a : α) :
    step B u a = Matrix.vecMul u (B a) := rfl

/-- The column vector of total weights of all suffixes of a prescribed length. -/
def future {α ι : Type*} [Fintype α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (y : ι → ℕ) : ℕ → ι → ℕ
  | 0 => y
  | n + 1 => Matrix.mulVec (∑ a, B a) (future B y n)

/-- Definitional unfolding of `future`. -/
theorem future_def {α ι : Type*} [Fintype α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (y : ι → ℕ) (n : ℕ) :
    future B y n =
      match n with
      | 0 => y
      | n + 1 => Matrix.mulVec (∑ a, B a) (future B y n) := by
  cases n <;> rfl

/-- `future` at length `0` is the terminal column vector `y`. -/
@[simp] theorem future_zero {α ι : Type*} [Fintype α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (y : ι → ℕ) :
    future B y 0 = y := rfl

/-- `future` at length `n + 1` multiplies `future B y n` by the sum of letter matrices. -/
@[simp] theorem future_succ {α ι : Type*} [Fintype α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (y : ι → ℕ) (n : ℕ) :
    future B y (n + 1) = Matrix.mulVec (∑ a, B a) (future B y n) := rfl

/-- Dot-product pairing of a row vector and a column vector over `ℕ`. -/
def scalar {ι : Type*} [Fintype ι] (u z : ι → ℕ) : ℕ := ∑ i, u i * z i

/-- Definitional unfolding of `scalar`. -/
theorem scalar_def {ι : Type*} [Fintype ι] (u z : ι → ℕ) :
    scalar u z = ∑ i, u i * z i := rfl

/-- Reading a concrete word by successive row-vector updates. -/
def run {α ι : Type*} [Fintype ι] (B : α → Matrix ι ι ℕ) : (ι → ℕ) → List α → ι → ℕ
  | u, [] => u
  | u, a :: w => run B (step B u a) w

/-- Definitional unfolding of `run`. -/
theorem run_def {α ι : Type*} [Fintype ι]
    (B : α → Matrix ι ι ℕ) (u : ι → ℕ) (w : List α) :
    run B u w =
      match w with
      | [] => u
      | a :: w => run B (step B u a) w := by
  cases w <;> rfl

/-- `run` on the empty word returns the initial row vector. -/
@[simp] theorem run_nil {α ι : Type*} [Fintype ι]
    (B : α → Matrix ι ι ℕ) (u : ι → ℕ) :
    run B u [] = u := rfl

/-- `run` on a nonempty word advances one letter via `step` and recurses. -/
@[simp] theorem run_cons {α ι : Type*} [Fintype ι]
    (B : α → Matrix ι ι ℕ) (u : ι → ℕ) (a : α) (w : List α) :
    run B u (a :: w) = run B (step B u a) w := rfl

/-- Matrix product corresponding to a word over `α`. -/
def wordMatrix {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : α → Matrix ι ι ℕ) : List α → Matrix ι ι ℕ
  | [] => 1
  | a :: w => B a * wordMatrix B w

/-- Definitional unfolding of `wordMatrix`. -/
theorem wordMatrix_def {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : α → Matrix ι ι ℕ) (w : List α) :
    wordMatrix B w =
      match w with
      | [] => 1
      | a :: w => B a * wordMatrix B w := by
  cases w <;> rfl

/-- `wordMatrix` of the empty word is the identity matrix. -/
@[simp] theorem wordMatrix_nil {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : α → Matrix ι ι ℕ) :
    wordMatrix B [] = 1 := rfl

/-- `wordMatrix` of `a :: w` left-multiplies `wordMatrix B w` by `B a`. -/
@[simp] theorem wordMatrix_cons {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : α → Matrix ι ι ℕ) (a : α) (w : List α) :
    wordMatrix B (a :: w) = B a * wordMatrix B w := rfl

/-- Running a word on a row vector equals multiplying the vector by `wordMatrix B w`. -/
theorem run_eq_vecMul_wordMatrix {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : α → Matrix ι ι ℕ) (u : ι → ℕ) (w : List α) :
    run B u w = Matrix.vecMul u (wordMatrix B w) := by
  induction w generalizing u with
  | nil => simp [run, wordMatrix]
  | cons a w ih => simp [run, step, wordMatrix, ih]

/-- Partitioning length-`(n + 1)` suffix weights by the first letter. -/
theorem scalar_future_succ {α ι : Type*} [Fintype α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (u y : ι → ℕ) (n : ℕ) :
    scalar u (future B y (n + 1)) =
      ∑ a : α, scalar (step B u a) (future B y n) := by
  simp only [scalar, future, step, Matrix.mulVec, Matrix.vecMul, Matrix.sum_apply, dotProduct]
  simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  simp only [mul_assoc]
  calc
    (∑ i : ι, ∑ j : ι, ∑ a : α, u i * (B a i j * future B y n j))
        = ∑ i : ι, ∑ a : α, ∑ j : ι, u i * (B a i j * future B y n j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
    _ = ∑ a : α, ∑ i : ι, ∑ j : ι, u i * (B a i j * future B y n j) := by
          rw [Finset.sum_comm]
    _ = ∑ a : α, ∑ j : ι, ∑ i : ι, u i * (B a i j * future B y n j) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]

/-- Splitting a sum over length-`(n + 1)` words by their leading letter. -/
theorem sum_words_succ_nat {α : Type*} [Fintype α] (f : List α → ℕ) (n : ℕ) :
    (∑ w : Fin (n + 1) → α, f (List.ofFn w)) =
      ∑ a : α, ∑ w : Fin n → α, f (a :: List.ofFn w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)).sum_comp]
  change (∑ z : α × (Fin n → α), f (List.ofFn (Fin.cons z.1 z.2))) = _
  simp [Fintype.sum_prod_type]

/-- The future pairing equals the sum of `scalar (run B u w) y` over all words of length `n`. -/
theorem scalar_future_eq_sum_words {α ι : Type*} [Fintype α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (u y : ι → ℕ) (n : ℕ) :
    scalar u (future B y n) =
      ∑ w : Fin n → α, scalar (run B u (List.ofFn w)) y := by
  induction n generalizing u with
  | zero => simp [scalar, future]
  | succ n ih =>
    rw [scalar_future_succ]
    rw [sum_words_succ_nat (α := α) (fun w ↦ scalar (run B u w) y) n]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih]
    apply Finset.sum_congr rfl
    intro w _
    simp [run]

/-- If every word weight is at most `r` and `v` is strictly below `r`, then the aggregate weight at
length `v.length` is strictly below `r * Fintype.card α ^ v.length`. -/
theorem aggregate_lt_of_deficient {α ι : Type*} [Fintype α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (x y : ι → ℕ) (r : ℕ) (v : List α)
    (hbound : ∀ w, scalar (run B x w) y ≤ r)
    (hv : scalar (run B x v) y < r) :
    scalar x (future B y v.length) < r * Fintype.card α ^ v.length := by
  rw [scalar_future_eq_sum_words]
  calc
    (∑ w : Fin v.length → α, scalar (run B x (List.ofFn w)) y)
        < ∑ _w : Fin v.length → α, r := by
          apply Finset.sum_lt_sum
          · intro w _
            exact hbound (List.ofFn w)
          · exact ⟨v.get, Finset.mem_univ _, by simpa using hv⟩
    _ = r * Fintype.card α ^ v.length := by
          simp [mul_comm]

/-- Averaging step: a deficient aggregate at length `n + 1` yields a letter keeping the strict
aggregate bound at length `n`. -/
theorem exists_good_letter {α ι : Type*} [Fintype α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (u y : ι → ℕ) (r n : ℕ)
    (h : scalar u (future B y (n + 1)) < r * Fintype.card α ^ (n + 1)) :
    ∃ a : α, scalar (step B u a) (future B y n) < r * Fintype.card α ^ n := by
  by_contra hn
  push Not at hn
  have hsum :
      (∑ _a : α, r * Fintype.card α ^ n) ≤
        ∑ a : α, scalar (step B u a) (future B y n) :=
    Finset.sum_le_sum fun a _ ↦ hn a
  rw [← scalar_future_succ] at hsum
  have hconst : (∑ _a : α, r * Fintype.card α ^ n) = r * Fintype.card α ^ (n + 1) := by
    simp [pow_succ, mul_left_comm, mul_comm]
  omega

/-- The first letter in the alphabet order whose conditional suffix total lies strictly below the
current average threshold. -/
def chooseLetter {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (u y : ι → ℕ) (r n : ℕ)
    (h : scalar u (future B y (n + 1)) < r * Fintype.card α ^ (n + 1)) : α :=
  let good := Finset.univ.filter
    (fun a ↦ scalar (step B u a) (future B y n) < r * Fintype.card α ^ n)
  good.min' (by
    obtain ⟨a, ha⟩ := exists_good_letter B u y r n h
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩)

/-- Definitional unfolding of `chooseLetter`. -/
theorem chooseLetter_def {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (u y : ι → ℕ) (r n : ℕ)
    (h : scalar u (future B y (n + 1)) < r * Fintype.card α ^ (n + 1)) :
    chooseLetter B u y r n h =
      let good := Finset.univ.filter
        (fun a ↦ scalar (step B u a) (future B y n) < r * Fintype.card α ^ n)
      good.min' (by
        obtain ⟨a, ha⟩ := exists_good_letter B u y r n h
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩) := rfl

/-- The letter selected by `chooseLetter` preserves the strict aggregate threshold. -/
theorem chooseLetter_good {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (u y : ι → ℕ) (r n : ℕ)
    (h : scalar u (future B y (n + 1)) < r * Fintype.card α ^ (n + 1)) :
    scalar (step B u (chooseLetter B u y r n h)) (future B y n) <
      r * Fintype.card α ^ n := by
  rw [chooseLetter_def]
  let good := Finset.univ.filter
    (fun a ↦ scalar (step B u a) (future B y n) < r * Fintype.card α ^ n)
  have hgood : good.Nonempty := by
    obtain ⟨a, ha⟩ := exists_good_letter B u y r n h
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem good hgood)).2

/-- Conditional-expectation prefix extractor selecting the first successful letter at each step. -/
def extractAux {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (y : ι → ℕ) (r : ℕ) :
    (n : ℕ) → (u : ι → ℕ) → scalar u (future B y n) < r * Fintype.card α ^ n → List α
  | 0, _u, _h => []
  | n + 1, u, h =>
    let a := chooseLetter B u y r n h
    a :: extractAux B y r n (step B u a) (chooseLetter_good B u y r n h)

/-- Definitional unfolding of `extractAux`. -/
theorem extractAux_def {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (y : ι → ℕ) (r n : ℕ) (u : ι → ℕ)
    (h : scalar u (future B y n) < r * Fintype.card α ^ n) :
    extractAux B y r n u h =
      match n, h with
      | 0, _ => []
      | n + 1, h =>
        let a := chooseLetter B u y r n h
        a :: extractAux B y r n (step B u a) (chooseLetter_good B u y r n h) := by
  cases n <;> rfl

/-- The word returned by `extractAux` has length `n`. -/
@[simp] theorem extractAux_length {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (y : ι → ℕ) (r n : ℕ) (u : ι → ℕ)
    (h : scalar u (future B y n) < r * Fintype.card α ^ n) :
    (extractAux B y r n u h).length = n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    simp only [extractAux, List.length_cons]
    rw [ih]

/-- The word returned by `extractAux` evaluates strictly below `r`. -/
theorem extractAux_correct {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (y : ι → ℕ) (r n : ℕ) (u : ι → ℕ)
    (h : scalar u (future B y n) < r * Fintype.card α ^ n) :
    scalar (run B u (extractAux B y r n u h)) y < r := by
  induction n generalizing u with
  | zero => simpa [extractAux, run, future, scalar] using h
  | succ n ih =>
    simp only [extractAux, run]
    exact ih _ _

/-- A deficient aggregate at length `n` yields an explicitly selected deficient word of length
`n`. -/
theorem constructive_short_deficiency {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (x y : ι → ℕ) (r n : ℕ)
    (h : scalar x (future B y n) < r * Fintype.card α ^ n) :
    let v := extractAux B y r n x h
    v.length = n ∧ scalar (run B x v) y < r :=
  ⟨extractAux_length B y r n x h, extractAux_correct B y r n x h⟩

/-- Least length below `bound` witnessing a strictly deficient aggregate weight. -/
def chooseDeficientLength {α ι : Type*} [Fintype α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (x y : ι → ℕ) (r bound : ℕ)
    (h : ∃ n < bound, scalar x (future B y n) < r * Fintype.card α ^ n) : ℕ :=
  let good := (Finset.range bound).filter
    (fun n ↦ scalar x (future B y n) < r * Fintype.card α ^ n)
  good.min' (by
    obtain ⟨n, hn, hgood⟩ := h
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hgood⟩⟩)

/-- Definitional unfolding of `chooseDeficientLength`. -/
theorem chooseDeficientLength_def {α ι : Type*} [Fintype α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (x y : ι → ℕ) (r bound : ℕ)
    (h : ∃ n < bound, scalar x (future B y n) < r * Fintype.card α ^ n) :
    chooseDeficientLength B x y r bound h =
      let good := (Finset.range bound).filter
        (fun n ↦ scalar x (future B y n) < r * Fintype.card α ^ n)
      good.min' (by
        obtain ⟨n, hn, hgood⟩ := h
        exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hgood⟩⟩) := rfl

/-- The length selected by `chooseDeficientLength` is strictly below `bound`. -/
theorem chooseDeficientLength_lt {α ι : Type*} [Fintype α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (x y : ι → ℕ) (r bound : ℕ)
    (h : ∃ n < bound, scalar x (future B y n) < r * Fintype.card α ^ n) :
    chooseDeficientLength B x y r bound h < bound := by
  rw [chooseDeficientLength_def]
  let good := (Finset.range bound).filter
    (fun n ↦ scalar x (future B y n) < r * Fintype.card α ^ n)
  have hgood : good.Nonempty := by
    obtain ⟨n, hn, hp⟩ := h
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hp⟩⟩
  exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem good hgood)).1

/-- The length selected by `chooseDeficientLength` satisfies the strict aggregate inequality. -/
theorem chooseDeficientLength_good {α ι : Type*} [Fintype α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (x y : ι → ℕ) (r bound : ℕ)
    (h : ∃ n < bound, scalar x (future B y n) < r * Fintype.card α ^ n) :
    scalar x (future B y (chooseDeficientLength B x y r bound h)) <
      r * Fintype.card α ^ (chooseDeficientLength B x y r bound h) := by
  rw [chooseDeficientLength_def]
  let good := (Finset.range bound).filter
    (fun n ↦ scalar x (future B y n) < r * Fintype.card α ^ n)
  have hgood : good.Nonempty := by
    obtain ⟨n, hn, hp⟩ := h
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hp⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem good hgood)).2

/-- Extract a deficient word of length strictly below `bound` from a range witness. -/
def extractFromRange {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (x y : ι → ℕ) (r bound : ℕ)
    (h : ∃ n < bound, scalar x (future B y n) < r * Fintype.card α ^ n) : List α :=
  let n := chooseDeficientLength B x y r bound h
  extractAux B y r n x (chooseDeficientLength_good B x y r bound h)

/-- Definitional unfolding of `extractFromRange`. -/
theorem extractFromRange_def {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (x y : ι → ℕ) (r bound : ℕ)
    (h : ∃ n < bound, scalar x (future B y n) < r * Fintype.card α ^ n) :
    extractFromRange B x y r bound h =
      let n := chooseDeficientLength B x y r bound h
      extractAux B y r n x (chooseDeficientLength_good B x y r bound h) := rfl

/-- The word extracted by `extractFromRange` has length strictly below `bound`. -/
theorem extractFromRange_length {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (x y : ι → ℕ) (r bound : ℕ)
    (h : ∃ n < bound, scalar x (future B y n) < r * Fintype.card α ^ n) :
    (extractFromRange B x y r bound h).length < bound := by
  rw [extractFromRange_def, extractAux_length]
  exact chooseDeficientLength_lt B x y r bound h

/-- The word extracted by `extractFromRange` evaluates strictly below `r`. -/
theorem extractFromRange_correct {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι]
    (B : α → Matrix ι ι ℕ) (x y : ι → ℕ) (r bound : ℕ)
    (h : ∃ n < bound, scalar x (future B y n) < r * Fintype.card α ^ n) :
    scalar (run B x (extractFromRange B x y r bound h)) y < r := by
  rw [extractFromRange_def]
  exact extractAux_correct B y r _ x _

end Core

section Reindex

/-- `scalar` is invariant under reindexing coordinates by an equivalence. -/
theorem scalar_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (x y : ι → ℕ) :
    scalar (x ∘ e) (y ∘ e) = scalar x y :=
  e.sum_comp (fun i ↦ x i * y i)

/-- `future` commutes with reindexing transition matrices and terminal vector by an
equivalence. -/
theorem future_reindex {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (B : α → Matrix ι ι ℕ) (y : ι → ℕ) (n : ℕ) :
    future (fun a ↦ (B a).submatrix e e) (y ∘ e) n = future B y n ∘ e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [future, ih]
    have hs : (∑ a, (B a).submatrix e e) = (∑ a, B a).submatrix e e := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.sum_apply]
    rw [hs, Matrix.submatrix_mulVec_equiv]
    simp [Function.comp_def]

/-- `step` commutes with reindexing transition matrices and row vector by an equivalence. -/
theorem step_reindex {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (B : α → Matrix ι ι ℕ) (x : ι → ℕ) (a : α) :
    step (fun a ↦ (B a).submatrix e e) (x ∘ e) a = step B x a ∘ e := by
  funext j
  exact e.sum_comp (fun i ↦ x i * B a i (e j))

/-- `run` commutes with reindexing transition matrices and row vector by an equivalence. -/
theorem run_reindex {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (B : α → Matrix ι ι ℕ) (x : ι → ℕ) (w : List α) :
    run (fun a ↦ (B a).submatrix e e) (x ∘ e) w = run B x w ∘ e := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => simp only [run, step_reindex, ih]

/-- `scalar x (future B y n)` is invariant under coordinate equivalence. -/
theorem future_scalar_reindex {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (B : α → Matrix ι ι ℕ) (x y : ι → ℕ) (n : ℕ) :
    scalar (x ∘ e) (future (fun a ↦ (B a).submatrix e e) (y ∘ e) n) =
      scalar x (future B y n) := by
  rw [future_reindex, scalar_reindex]

/-- `scalar (run B x w) y` is invariant under coordinate equivalence. -/
theorem run_scalar_reindex {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (B : α → Matrix ι ι ℕ) (x y : ι → ℕ) (w : List α) :
    scalar (run (fun a ↦ (B a).submatrix e e) (x ∘ e) w) (y ∘ e) =
      scalar (run B x w) y := by
  rw [run_reindex, scalar_reindex]

end Reindex

end PrefixExtraction

namespace MassDescent

section

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Choose the least rotation index `i` strictly decreasing the mass of `A * R i * T`. -/
def chooseDrop (A T : Matrix ι ι ℕ) (R : ι → Matrix ι ι ℕ)
    (hR : ∑ i, R i = allOnes) (hT : mass T < Fintype.card ι)
    (hA : 0 < mass A) : ι :=
  let good := Finset.univ.filter (fun i ↦ mass (A * R i * T) < mass A)
  good.min' (by
    obtain ⟨i, hi⟩ := exists_mass_drop A T R hR hT hA
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)

/-- Definitional unfolding of `chooseDrop`. -/
theorem chooseDrop_def (A T : Matrix ι ι ℕ) (R : ι → Matrix ι ι ℕ)
    (hR : ∑ i, R i = allOnes) (hT : mass T < Fintype.card ι)
    (hA : 0 < mass A) :
    chooseDrop A T R hR hT hA =
      let good := Finset.univ.filter (fun i ↦ mass (A * R i * T) < mass A)
      good.min' (by
        obtain ⟨i, hi⟩ := exists_mass_drop A T R hR hT hA
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩) := rfl

/-- The index selected by `chooseDrop` strictly decreases matrix mass. -/
theorem chooseDrop_good (A T : Matrix ι ι ℕ) (R : ι → Matrix ι ι ℕ)
    (hR : ∑ i, R i = allOnes) (hT : mass T < Fintype.card ι)
    (hA : 0 < mass A) :
    mass (A * R (chooseDrop A T R hR hT hA) * T) < mass A := by
  rw [chooseDrop_def]
  let good := Finset.univ.filter (fun i ↦ mass (A * R i * T) < mass A)
  have hgood : good.Nonempty := by
    obtain ⟨i, hi⟩ := exists_mass_drop A T R hR hT hA
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem good hgood)).2

/-- Repeatedly select the first rotation strictly decreasing mass until the matrix mass reaches
`0`. -/
def rotations (T : Matrix ι ι ℕ) (R : ι → Matrix ι ι ℕ)
    (hR : ∑ i, R i = allOnes) (hT : mass T < Fintype.card ι)
    (A : Matrix ι ι ℕ) : List ι :=
  if hA : mass A = 0 then []
  else
    let i := chooseDrop A T R hR hT (Nat.pos_of_ne_zero hA)
    i :: rotations T R hR hT (A * R i * T)
termination_by mass A
decreasing_by exact chooseDrop_good A T R hR hT (Nat.pos_of_ne_zero hA)

/-- Definitional unfolding of `rotations`. -/
theorem rotations_def (T : Matrix ι ι ℕ) (R : ι → Matrix ι ι ℕ)
    (hR : ∑ i, R i = allOnes) (hT : mass T < Fintype.card ι)
    (A : Matrix ι ι ℕ) :
    rotations T R hR hT A =
      if hA : mass A = 0 then []
      else
        let i := chooseDrop A T R hR hT (Nat.pos_of_ne_zero hA)
        i :: rotations T R hR hT (A * R i * T) := by
  rw [rotations]

/-- `rotations` returns at most `mass A` indices whose `rotatedProduct` vanishes. -/
theorem rotations_spec (T : Matrix ι ι ℕ) (R : ι → Matrix ι ι ℕ)
    (hR : ∑ i, R i = allOnes) (hT : mass T < Fintype.card ι)
    (A : Matrix ι ι ℕ) :
    (rotations T R hR hT A).length ≤ mass A ∧
      rotatedProduct T R A (rotations T R hR hT A) = 0 := by
  have aux : ∀ n, ∀ A : Matrix ι ι ℕ, mass A = n →
      (rotations T R hR hT A).length ≤ mass A ∧
        rotatedProduct T R A (rotations T R hR hT A) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A hn
      by_cases hz : mass A = 0
      · rw [rotations_def]
        simp only [hz, ↓reduceDIte, List.length_nil, Nat.zero_le, rotatedProduct_nil, true_and]
        exact (mass_eq_zero_iff A).mp hz
      · let hp : 0 < mass A := Nat.pos_of_ne_zero hz
        let i := chooseDrop A T R hR hT hp
        have hi : mass (A * R i * T) < mass A :=
          chooseDrop_good A T R hR hT hp
        have hin : mass (A * R i * T) < n := by simpa [hn] using hi
        have hrec := ih (mass (A * R i * T)) hin (A * R i * T) rfl
        rw [rotations_def]
        simp only [hz, ↓reduceDIte]
        change (i :: rotations T R hR hT (A * R i * T)).length ≤ mass A ∧
          rotatedProduct T R A (i :: rotations T R hR hT (A * R i * T)) = 0
        constructor
        · simp only [List.length_cons]
          omega
        · rw [rotatedProduct_cons]
          exact hrec.2
  exact aux (mass A) A rfl

/-- Starting from a deficient matrix `T`, `rotations` returns strictly fewer than `Fintype.card ι`
indices. -/
theorem rotations_length_lt_card (T : Matrix ι ι ℕ)
    (R : ι → Matrix ι ι ℕ) (hR : ∑ i, R i = allOnes)
    (hT : mass T < Fintype.card ι) :
    (rotations T R hR hT T).length < Fintype.card ι :=
  (rotations_spec T R hR hT T).1.trans_lt hT

/-- Starting from a deficient matrix `T`, the product over the selected rotations is zero. -/
theorem rotations_product_zero [DecidableEq ι] (T : Matrix ι ι ℕ)
    (R : ι → Matrix ι ι ℕ) (hR : ∑ i, R i = allOnes)
    (hT : mass T < Fintype.card ι) :
    T * ((rotations T R hR hT T).map (fun i ↦ R i * T)).prod = 0 := by
  rw [← rotatedProduct_eq]
  exact (rotations_spec T R hR hT T).2

end

end MassDescent

end Papers.arxiv_2609_30817
