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

public import Papers.arxiv_2609_30817.CostPreprocess
public import Papers.arxiv_2609_30817.CostCodeData
public import Papers.arxiv_2609_30817.CostPrefixMatrix
public import Papers.arxiv_2609_30817.CostCompression
public import Papers.arxiv_2609_30817.ExtractionDescent

/-!
# Stored-Code Refinement Bridge (`arXiv:2609.30817v2`)

Connects the stored-array letter matrices, word products, marginal row/column vectors, and
cycle-compressed matrices constructed by `CostPreprocess` and `CostCompression` back to
`CodeAutomaton.letterTransition`, `CodeAutomaton.transition`, `CodeAutomaton.compressedRow`,
`CodeAutomaton.compressedColumn`, and `CodeAutomaton.compressed` under a state-numbering
equivalence `Fin N ≃ State cs.toFinset`.

## Main declarations

* `Papers.arxiv_2609_30817.StoredCodeBridge.letterMatrices_refine`
* `Papers.arxiv_2609_30817.StoredCodeBridge.wordMatrices_refine`
* `Papers.arxiv_2609_30817.StoredCodeBridge.stored_word_binary`
* `Papers.arxiv_2609_30817.StoredCodeBridge.wordW_refine`
* `Papers.arxiv_2609_30817.StoredCodeBridge.stored_row_refine`
* `Papers.arxiv_2609_30817.StoredCodeBridge.stored_column_refine`
* `Papers.arxiv_2609_30817.StoredCodeBridge.stored_compressed_refine`

## Source correspondence

* `code-bounds-proof.tex` (refinement of the stored suffix-matrix
  implementation back to the suffix-automaton model in Section 3, `thm:algorithm`, and
  ).
* `anc/proof/Proof/StoredCodeBridge.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace StoredCodeBridge

open CostModel CostCodeData CostPreprocess CodeAutomaton

section Bridge

variable {d N : ℕ} (cs : List (List (Fin d))) (hcs : cs.Nodup)
  (ss : Vector (State cs.toFinset) N) (e : Fin N ≃ State cs.toFinset)
  (hss : ∀ i : Fin N, ss[i.val]'i.isLt = e i)

include hcs hss

/-- Each stored letter matrix denotes `letterTransition cs.toFinset a` reindexed along `e`. -/
theorem letterMatrices_refine (a : Fin d) :
    denoteLetters (letterMatricesW cs ss).value a =
      (letterTransition cs.toFinset a).submatrix e e := by
  funext i j
  rw [denoteLetters_def, letterMatricesW_def, tabulate_value,
    letterMatrixW_refines cs hcs ss a i j, hss i, hss j]
  rfl

/-- Stored word products refine `transition cs.toFinset w` reindexed along `e`. -/
theorem wordMatrices_refine (w : List (Fin d)) :
    PrefixExtraction.wordMatrix (denoteLetters (letterMatricesW cs ss).value) w =
      (transition cs.toFinset w).submatrix e e := by
  induction w with
  | nil => simp [PrefixExtraction.wordMatrix_nil, transition_nil]
  | cons a w ih =>
    rw [PrefixExtraction.wordMatrix_cons, ih, letterMatrices_refine cs hcs ss e hss a,
      letterTransition_def, Matrix.submatrix_mul_equiv]
    exact congrArg (fun M : Matrix (State cs.toFinset) (State cs.toFinset) ℕ ↦
      M.submatrix e e) (transition_append cs.toFinset [a] w).symm

/-- Every stored word product matrix of a uniquely decipherable code is binary (`≤ 1`). -/
theorem stored_word_binary (hcode : Target.IsCode cs.toFinset)
    (w : List (Fin d)) (i j : Fin N) :
    PrefixExtraction.wordMatrix (denoteLetters (letterMatricesW cs ss).value) w i j ≤ 1 := by
  rw [wordMatrices_refine cs hcs ss e hss w]
  exact transition_binary cs.toFinset hcode w (e i) (e j)

/-- Stored `wordW` evaluation refines `transition cs.toFinset w (e i) (e j)`. -/
theorem wordW_refine (w : List (Fin d)) (i j : Fin N) :
    matDenote (wordW (letterMatricesW cs ss).value w).value i j =
      transition cs.toFinset w (e i) (e j) := by
  rw [wordW_value, wordMatrices_refine cs hcs ss e hss]
  rfl

section Cycle

variable (a : Fin d) (k r : ℕ) (hpow : List.replicate (r + 1) a ∈ cs.toFinset)
  (cycle : Vector (Fin N) (r + 1))
  (hcycle : ∀ i : Fin (r + 1), e (cycle[i.val]'i.isLt) = cycleState cs.toFinset a r hpow i)

include hcycle

/-- Stored marginal row vector `CostCompression.rowW` refines `compressedRow ∘ e`. -/
theorem stored_row_refine :
    vecDenote (CostCompression.rowW
      (wordW (letterMatricesW cs ss).value (List.replicate (longPowerLength k r) a)).value
      cycle).value = compressedRow cs.toFinset a k r hpow ∘ e := by
  funext j
  rw [CostCompression.rowW_value, Function.comp_def]
  dsimp only
  rw [compressedRow_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [cycleRight_apply, wordW_refine cs hcs ss e hss, hcycle i]

/-- Stored marginal column vector `CostCompression.columnW` refines `compressedColumn ∘ e`. -/
theorem stored_column_refine :
    vecDenote (CostCompression.columnW
      (wordW (letterMatricesW cs ss).value (List.replicate (longPowerLength k r) a)).value
      cycle).value = compressedColumn cs.toFinset a k r hpow ∘ e := by
  funext j
  rw [CostCompression.columnW_value, Function.comp_def]
  dsimp only
  rw [compressedColumn_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [cycleLeft_apply, wordW_refine cs hcs ss e hss, hcycle i]

/-- Stored compressed matrix `CostCompression.compressedW` refines `compressed` for every word. -/
theorem stored_compressed_refine (w : List (Fin d)) :
    matDenote (CostCompression.compressedW (letterMatricesW cs ss).value
      (wordW (letterMatricesW cs ss).value (List.replicate (longPowerLength k r) a)).value
      cycle w).value = compressed cs.toFinset a k r hpow w := by
  funext i j
  rw [CostCompression.compressedW_value, wordW_value,
    wordMatrices_refine cs hcs ss e hss,
    wordMatrices_refine cs hcs ss e hss,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  change (transition cs.toFinset (List.replicate (longPowerLength k r) a) *
      transition cs.toFinset w *
      transition cs.toFinset (List.replicate (longPowerLength k r) a))
        (e cycle[i.val]) (e cycle[j.val]) = _
  rw [hcycle i, hcycle j, ← transition_append, ← transition_append]
  exact (compressed_entry cs.toFinset a k r hpow w i j).symm

end Cycle

end Bridge

end StoredCodeBridge

end Papers.arxiv_2609_30817
