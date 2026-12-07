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

public import Papers.arxiv_2609_30817.CostDescentMatrix
public import Papers.arxiv_2609_30817.CostPrefixMatrix
public import Papers.arxiv_2609_30817.CostOutput
import Mathlib.Tactic.Linarith

/-!
# Cost-Accounted Cycle-Branch Solver (`arXiv:2609.30817v2`)

Combines the stored-matrix prefix search (`CostPrefix.searchW`), stored-matrix mass descent
(`CostDescent.matrixMachine`), and padded word emission (`CostOutput.paddedW`) into the
cycle-branch solver `solveW`, proving functional soundness (`solveW_spec`) and polynomial work
bounds (`solveW_cost`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30817.CostCycleSolver.paddingLengthW`,
  `Papers.arxiv_2609_30817.CostCycleSolver.paddingLengthW_def`
* `Papers.arxiv_2609_30817.CostCycleSolver.finishW`,
  `Papers.arxiv_2609_30817.CostCycleSolver.finishW_def`,
  `Papers.arxiv_2609_30817.CostCycleSolver.finishW_spec`,
  `Papers.arxiv_2609_30817.CostCycleSolver.finishW_cost`
* `Papers.arxiv_2609_30817.CostCycleSolver.solveW`,
  `Papers.arxiv_2609_30817.CostCycleSolver.solveW_def`,
  `Papers.arxiv_2609_30817.CostCycleSolver.solveW_spec`,
  `Papers.arxiv_2609_30817.CostCycleSolver.solveW_cost`

## Source correspondence

* `code-bounds-proof.tex` (the cycle-branch prefix search,
  rotation descent, and padded witness emission in Section 3, `thm:algorithm`, and
  ).
* `anc/proof/Proof/CostCycleSolver.lean` (adapted to
  `CostDescent.matrixMachine` and `CostDescent.isMatrixMachine`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CostCycleSolver

open CostModel CostPrefix CostDescent PrefixExtraction
open scoped BigOperators

/-- Saturating subtraction `k - 1`, charging binary operand bit sizes. -/
def paddingLengthW (k : ℕ) : Work ℕ := ⟨k - 1, 2 + Nat.size k⟩

/-- Definitional unfolding of `paddingLengthW`. -/
theorem paddingLengthW_def (k : ℕ) :
    paddingLengthW k = ⟨k - 1, 2 + Nat.size k⟩ := rfl

/-- Finish the deficient branch by descending on `matrixMachine` and emitting the padded output
word, preserving all matrix-construction, rotation, descent, and emission work. -/
def finishW {d r : ℕ} (a : Fin d) (k : ℕ) (v : List (Fin d))
    (initial : Work (Mat r)) (rotations : Work (Vector (Mat r) r))
    (hR : ∑ i : Fin r, matDenote rotations.value[i.val] = allOnes)
    (hT : mass (matDenote initial.value) < r) : Work (List (Fin d)) :=
  let descent := (matrixMachine initial.value rotations.value).descend
    (isMatrixMachine initial.value rotations.value hR hT) initial.value
  let indices := mapW (fun i : Fin r ↦ pure i.val) descent.value
  let padding := paddingLengthW k
  let output := CostOutput.paddedW a padding.value v indices.value
  ⟨output.value, initial.cost + rotations.cost + (finRangeW r).cost +
    descent.cost + indices.cost + padding.cost + output.cost + 1⟩

/-- Definitional unfolding of `finishW`. -/
theorem finishW_def {d r : ℕ} (a : Fin d) (k : ℕ) (v : List (Fin d))
    (initial : Work (Mat r)) (rotations : Work (Vector (Mat r) r))
    (hR : ∑ i : Fin r, matDenote rotations.value[i.val] = allOnes)
    (hT : mass (matDenote initial.value) < r) :
    finishW a k v initial rotations hR hT =
      let descent := (matrixMachine initial.value rotations.value).descend
        (isMatrixMachine initial.value rotations.value hR hT) initial.value
      let indices := mapW (fun i : Fin r ↦ pure i.val) descent.value
      let padding := paddingLengthW k
      let output := CostOutput.paddedW a padding.value v indices.value
      ⟨output.value, initial.cost + rotations.cost + (finRangeW r).cost +
        descent.cost + indices.cost + padding.cost + output.cost + 1⟩ := rfl

/-- Functional specification of `finishW`: returns `paddedWord a (k - 1) v is` for fewer than
`r` rotations whose `rotatedProduct` vanishes. -/
theorem finishW_spec {d r : ℕ} (a : Fin d) (k : ℕ) (v : List (Fin d))
    (initial : Work (Mat r)) (rotations : Work (Vector (Mat r) r))
    (hR : ∑ i : Fin r, matDenote rotations.value[i.val] = allOnes)
    (hT : mass (matDenote initial.value) < r) :
    ∃ is : List (Fin r), is.length < r ∧
      rotatedProduct (matDenote initial.value)
        (fun i : Fin r ↦ matDenote rotations.value[i.val])
        (matDenote initial.value) is = 0 ∧
      (finishW a k v initial rotations hR hT).value = CodeAutomaton.paddedWord a (k - 1) v is := by
  let is := ((matrixMachine initial.value rotations.value).descend
    (isMatrixMachine initial.value rotations.value hR hT) initial.value).value
  have hs := matrix_descent_spec initial.value rotations.value hR hT initial.value
  refine ⟨is, hs.1.trans_lt hT, hs.2, ?_⟩
  rw [finishW_def]
  dsimp only
  simp only [mapW_value, pure_value, paddingLengthW_def]
  exact CostOutput.paddedW_value a (k - 1) v is

/-- Polynomial register-work bound for `finishW` when `r ≤ k` and `v.length < 2 * k`. -/
theorem finishW_cost {d r : ℕ} (a : Fin d) (k : ℕ) (v : List (Fin d))
    (initial : Work (Mat r)) (rotations : Work (Vector (Mat r) r))
    (hR : ∑ i : Fin r, matDenote rotations.value[i.val] = allOnes)
    (hT : mass (matDenote initial.value) < r)
    (hr : r ≤ k) (hv : v.length < 2 * k) :
    (finishW a k v initial rotations hR hT).cost ≤
      initial.cost + rotations.cost + descentPolynomial r + 4 * (r + 1) ^ 3 +
        31 * (k + 1) ^ 2 + 1 := by
  let descent := (matrixMachine initial.value rotations.value).descend
    (isMatrixMachine initial.value rotations.value hR hT) initial.value
  let indices := mapW (fun i : Fin r ↦ pure i.val) descent.value
  have hlenlt : descent.value.length < k :=
    (matrix_descent_spec initial.value rotations.value hR hT initial.value).1.trans_lt
      (hT.trans_le hr)
  have hlen : descent.value.length ≤ k := hlenlt.le
  have hd := matrix_descent_polynomial initial.value rotations.value hR hT initial.value hT.le
  have hi : indices.cost ≤ k := by
    have hh := mapW_cost_le (fun i : Fin r ↦ pure i.val) descent.value 0 (by simp)
    simp only [zero_add, mul_one] at hh
    change (mapW (fun i : Fin r ↦ pure i.val) descent.value).cost ≤ k
    omega
  have him : indices.value.length ≤ k := by simpa [indices] using hlen
  have hir : ∀ i ∈ indices.value, i ≤ r := by
    intro i hi
    simp only [indices, mapW_value, pure_value, List.mem_map] at hi
    obtain ⟨j, _, rfl⟩ := hi
    exact j.isLt.le
  have ho := CostOutput.paddedW_polynomial a k (k - 1) r v indices.value
    (by omega) hr hv.le him hir
  have hf := finRangeW_cost r
  have hpred : (paddingLengthW k).cost ≤ k + 2 := by
    have hsize := size_le_self k
    rw [paddingLengthW_def]
    dsimp only
    omega
  rw [finishW_def]
  dsimp only [paddingLengthW_def]
  change initial.cost + rotations.cost + (finRangeW r).cost + descent.cost + indices.cost +
    (paddingLengthW k).cost + (CostOutput.paddedW a (k - 1) v indices.value).cost + 1 ≤ _
  nlinarith

/-- Execute the prefix coefficient scan and conditional-expectation extraction via `searchW`, then
construct the compressed matrix and run `finishW` on any deficient word found. -/
def solveW {d N : ℕ} (B : LetterMatrices d N) (x y : Vec N)
    (r k : ℕ) (a : Fin d) (compress : List (Fin d) → Work (Mat r))
    (rotations : Work (Vector (Mat r) r))
    (hmass : ∀ v, mass (matDenote (compress v).value) =
      scalar (run (lettersDenote B) (vecDenote x) v) (vecDenote y))
    (hR : ∑ i : Fin r, matDenote rotations.value[i.val] = allOnes) :
    Work (Option (List (Fin d))) :=
  let bound := natMul 2 k
  let searched := searchW B x y r bound.value
  match hs : searched.value with
  | none => ⟨none, bound.cost + searched.cost + rotations.cost + 1⟩
  | some v =>
      have hT : mass (matDenote (compress v).value) < r := by
        rw [hmass]
        have h := searchW_correct B x y r (2 * k)
        change (searchW B x y r (2 * k)).value = some v at hs
        rw [hs] at h
        exact h.2
      let finished := finishW a k v (compress v) rotations hR hT
      ⟨some finished.value, bound.cost + searched.cost + finished.cost + 1⟩

/-- Definitional unfolding of `solveW`. -/
theorem solveW_def {d N : ℕ} (B : LetterMatrices d N) (x y : Vec N)
    (r k : ℕ) (a : Fin d) (compress : List (Fin d) → Work (Mat r))
    (rotations : Work (Vector (Mat r) r))
    (hmass : ∀ v, mass (matDenote (compress v).value) =
      scalar (run (lettersDenote B) (vecDenote x) v) (vecDenote y))
    (hR : ∑ i : Fin r, matDenote rotations.value[i.val] = allOnes) :
    solveW B x y r k a compress rotations hmass hR =
      let bound := natMul 2 k
      let searched := searchW B x y r bound.value
      match hs : searched.value with
      | none => ⟨none, bound.cost + searched.cost + rotations.cost + 1⟩
      | some v =>
          have hT : mass (matDenote (compress v).value) < r := by
            rw [hmass]
            have h := searchW_correct B x y r (2 * k)
            change (searchW B x y r (2 * k)).value = some v at hs
            rw [hs] at h
            exact h.2
          let finished := finishW a k v (compress v) rotations hR hT
          ⟨some finished.value, bound.cost + searched.cost + finished.cost + 1⟩ := rfl

/-- Full semantic specification for `solveW`: `none` certifies all prefix thresholds up to
`2 * k`, while `some w` yields a padded witness word killing the compressed matrix product. -/
theorem solveW_spec {d N : ℕ} (B : LetterMatrices d N) (x y : Vec N)
    (r k : ℕ) (a : Fin d) (compress : List (Fin d) → Work (Mat r))
    (rotations : Work (Vector (Mat r) r))
    (hmass : ∀ v, mass (matDenote (compress v).value) =
      scalar (run (lettersDenote B) (vecDenote x) v) (vecDenote y))
    (hR : ∑ i : Fin r, matDenote rotations.value[i.val] = allOnes) :
    match (solveW B x y r k a compress rotations hmass hR).value with
    | none => ∀ n < 2 * k, r * d ^ n ≤
        scalar (vecDenote x) (future (lettersDenote B) (vecDenote y) n)
    | some w => ∃ v : List (Fin d), ∃ is : List (Fin r),
        v.length < 2 * k ∧ mass (matDenote (compress v).value) < r ∧
        is.length < r ∧
        rotatedProduct (matDenote (compress v).value)
          (fun i : Fin r ↦ matDenote rotations.value[i.val])
          (matDenote (compress v).value) is = 0 ∧
        w = CodeAutomaton.paddedWord a (k - 1) v is := by
  generalize hout : (solveW B x y r k a compress rotations hmass hR).value = out
  rw [solveW_def] at hout
  dsimp only at hout
  simp only [natMul_value] at hout
  split at hout
  · rename_i hs
    dsimp only at hout
    subst out
    have h := searchW_correct B x y r (2 * k)
    rwa [hs] at h
  · rename_i v hs
    dsimp only at hout
    subst out
    have h := searchW_correct B x y r (2 * k)
    rw [hs] at h
    have hT : mass (matDenote (compress v).value) < r := by rw [hmass]; exact h.2
    obtain ⟨is, hi, hz, hw⟩ := finishW_spec a k v (compress v) rotations hR hT
    exact ⟨v, is, h.1, hT, hi, hz, hw⟩

/-- Register-work bound for `solveW` in terms of search, compression, and rotation budgets. -/
theorem solveW_cost {d N : ℕ} (B : LetterMatrices d N) (x y : Vec N)
    (r k : ℕ) (a : Fin d) (compress : List (Fin d) → Work (Mat r))
    (rotations : Work (Vector (Mat r) r))
    (hmass : ∀ v, mass (matDenote (compress v).value) =
      scalar (run (lettersDenote B) (vecDenote x) v) (vecDenote y))
    (hR : ∑ i : Fin r, matDenote rotations.value[i.val] = allOnes)
    (S T R : ℕ) (hr : r ≤ k)
    (hS : (searchW B x y r (2 * k)).cost ≤ S)
    (hT : ∀ v, v.length < 2 * k → (compress v).cost ≤ T)
    (hrot : rotations.cost ≤ R) :
    (solveW B x y r k a compress rotations hmass hR).cost ≤
      S + T + R + descentPolynomial r + 4 * (r + 1) ^ 3 + 34 * (k + 1) ^ 2 + 2 := by
  have hb : (natMul 2 k).cost ≤ 3 * (k + 1) ^ 2 := by
    have hh := size_le_self k
    have htwo : Nat.size 2 = 2 := by simpa using (@Nat.size_pow 1)
    rw [natMul_cost, htwo]
    nlinarith
  rw [solveW_def]
  dsimp only
  simp only [natMul_value]
  split
  · dsimp only
    omega
  · rename_i v hs
    have hv := searchW_correct B x y r (2 * k)
    rw [hs] at hv
    have ht : mass (matDenote (compress v).value) < r := by rw [hmass]; exact hv.2
    have hc := finishW_cost a k v (compress v) rotations hR ht hr hv.1
    have hcomp := hT v hv.1
    dsimp only
    omega

end CostCycleSolver

end Papers.arxiv_2609_30817
