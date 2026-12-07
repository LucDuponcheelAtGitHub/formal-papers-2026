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

public import Papers.arxiv_2609_30817.CostMatrix
public import Papers.arxiv_2609_30817.ExtractionDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost-Accounted Codeword Matrix Evaluation (`arXiv:2609.30817v2`)

Cost-accounted matrix identity construction, stored letter lookup, and word-matrix multiplication
over binary matrices in the register model `Work`, together with correctness and work bounds in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30817.CostCodeData.identityW`,
  `Papers.arxiv_2609_30817.CostCodeData.identityW_def`,
  `Papers.arxiv_2609_30817.CostCodeData.identityW_value`,
  `Papers.arxiv_2609_30817.CostCodeData.identityW_cost`
* `Papers.arxiv_2609_30817.CostCodeData.letterW`,
  `Papers.arxiv_2609_30817.CostCodeData.letterW_def`,
  `Papers.arxiv_2609_30817.CostCodeData.denoteLetters`,
  `Papers.arxiv_2609_30817.CostCodeData.denoteLetters_def`
* `Papers.arxiv_2609_30817.CostCodeData.wordW`,
  `Papers.arxiv_2609_30817.CostCodeData.wordW_def`,
  `Papers.arxiv_2609_30817.CostCodeData.wordW_value`,
  `Papers.arxiv_2609_30817.CostCodeData.binaryMultiplyBudget`,
  `Papers.arxiv_2609_30817.CostCodeData.binaryMultiplyBudget_def`,
  `Papers.arxiv_2609_30817.CostCodeData.binaryMultiply_cost`,
  `Papers.arxiv_2609_30817.CostCodeData.wordW_cost`

## Source correspondence

* `code-bounds-proof.tex` (word-matrix evaluation and binary
  matrix work accounting in Section 3 and the formal verification appendix).
* `anc/proof/Proof/CostCodeData.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CostCodeData

open CostModel
open scoped BigOperators

/-- Construct a stored `n × n` identity matrix, charging index comparisons for every entry. -/
def identityW (n : ℕ) : Work (Mat n) :=
  tabulate n (fun i ↦ tabulate n (fun j ↦
    ⟨if i = j then 1 else 0, 1 + 2 * Nat.size n⟩))

/-- Definitional unfolding of `identityW`. -/
theorem identityW_def (n : ℕ) :
    identityW n =
      tabulate n (fun i ↦ tabulate n (fun j ↦
        ⟨if i = j then 1 else 0, 1 + 2 * Nat.size n⟩)) := rfl

/-- The matrix denoted by `(identityW n).value` is the identity matrix `1`. -/
@[simp] theorem identityW_value (n : ℕ) : matDenote (identityW n).value = 1 := by
  funext i j
  rw [matDenote_def, identityW_def]
  simp only [tabulate_value, Matrix.one_apply]

/-- Work bound for constructing `identityW n`. -/
theorem identityW_cost (n : ℕ) :
    (identityW n).cost ≤ n * (n * (2 + 2 * Nat.size n) + 1) := by
  rw [identityW_def]
  apply tabulate_cost_le
  intro i
  have h := tabulate_cost_le n (fun j ↦
    (⟨if i = j then 1 else 0, 1 + 2 * Nat.size n⟩ : Work ℕ))
      (1 + 2 * Nat.size n) (fun _ ↦ le_rfl)
  convert h using 1
  ring

/-- Read the stored transition matrix for letter `a`, charging index size. -/
def letterW {n d : ℕ} (B : Vector (Mat n) d) (a : Fin d) : Work (Mat n) :=
  ⟨B[a.val], 1 + Nat.size d⟩

/-- Definitional unfolding of `letterW`. -/
theorem letterW_def {n d : ℕ} (B : Vector (Mat n) d) (a : Fin d) :
    letterW B a = ⟨B[a.val], 1 + Nat.size d⟩ := rfl

/-- Mathematical transition matrix denoted by stored matrix `B[a.val]`. -/
def denoteLetters {n d : ℕ} (B : Vector (Mat n) d) (a : Fin d) : Matrix (Fin n) (Fin n) ℕ :=
  matDenote B[a.val]

/-- Definitional unfolding of `denoteLetters`. -/
theorem denoteLetters_def {n d : ℕ} (B : Vector (Mat n) d) (a : Fin d) :
    denoteLetters B a = matDenote B[a.val] := rfl

/-- Multiply the stored letter matrices along word `w`, accumulating read and matrix-product
work. -/
def wordW {n d : ℕ} (B : Vector (Mat n) d) : List (Fin d) → Work (Mat n)
  | [] => identityW n
  | a :: w =>
    let letter := letterW B a
    let tail := wordW B w
    let result := matMulW letter.value tail.value
    ⟨result.value, letter.cost + tail.cost + result.cost + 1⟩

/-- Definitional unfolding of `wordW`. -/
theorem wordW_def {n d : ℕ} (B : Vector (Mat n) d) (w : List (Fin d)) :
    wordW B w =
      match w with
      | [] => identityW n
      | a :: w =>
        let letter := letterW B a
        let tail := wordW B w
        let result := matMulW letter.value tail.value
        ⟨result.value, letter.cost + tail.cost + result.cost + 1⟩ := by
  cases w <;> rfl

/-- The matrix denoted by `(wordW B w).value` equals `PrefixExtraction.wordMatrix` of `w`. -/
@[simp] theorem wordW_value {n d : ℕ} (B : Vector (Mat n) d) (w : List (Fin d)) :
    matDenote (wordW B w).value = PrefixExtraction.wordMatrix (denoteLetters B) w := by
  induction w with
  | nil =>
    rw [wordW_def]
    simp only [identityW_value, PrefixExtraction.wordMatrix_nil]
  | cons a w ih =>
    rw [wordW_def]
    dsimp only
    rw [matMulW_value, ih, PrefixExtraction.wordMatrix_cons, letterW_def, denoteLetters_def]

/-- Work budget for multiplying two binary (`0`/`1`) `n × n` stored matrices. -/
def binaryMultiplyBudget (n : ℕ) : ℕ := matrixMulBudget n 1

/-- Definitional unfolding of `binaryMultiplyBudget`. -/
theorem binaryMultiplyBudget_def (n : ℕ) :
    binaryMultiplyBudget n = matrixMulBudget n 1 := rfl

/-- Multiplying two binary stored matrices costs at most `binaryMultiplyBudget n`. -/
theorem binaryMultiply_cost {n : ℕ} (M P : Mat n)
    (hM : ∀ i j, matDenote M i j ≤ 1) (hP : ∀ i j, matDenote P i j ≤ 1) :
    (matMulW M P).cost ≤ binaryMultiplyBudget n := by
  rw [binaryMultiplyBudget_def]
  exact matMulW_cost_le M P 1 hM hP

/-- Work bound for evaluating `wordW B w` when all prefix/suffix word products are binary. -/
theorem wordW_cost {n d : ℕ} (B : Vector (Mat n) d)
    (hB : ∀ w i j, PrefixExtraction.wordMatrix (denoteLetters B) w i j ≤ 1)
    (w : List (Fin d)) :
    (wordW B w).cost ≤
      n * (n * (2 + 2 * Nat.size n) + 1) +
        w.length * (2 + Nat.size d + binaryMultiplyBudget n) := by
  induction w with
  | nil =>
    rw [wordW_def]
    simpa only [List.length_nil, Nat.zero_mul, Nat.add_zero] using identityW_cost n
  | cons a w ih =>
    have ha : ∀ i j, matDenote (letterW B a).value i j ≤ 1 := by
      intro i j
      have h1 := hB [a] i j
      rw [PrefixExtraction.wordMatrix_cons, PrefixExtraction.wordMatrix_nil, Matrix.mul_one,
        denoteLetters_def] at h1
      rw [letterW_def]
      exact h1
    have hw : ∀ i j, matDenote (wordW B w).value i j ≤ 1 := by
      intro i j
      simpa only [wordW_value] using hB w i j
    have hm := binaryMultiply_cost (letterW B a).value (wordW B w).value ha hw
    rw [wordW_def]
    dsimp only
    rw [letterW_def] at hm ⊢
    dsimp only at hm ⊢
    simp only [List.length_cons]
    nlinarith

end CostCodeData

end Papers.arxiv_2609_30817
