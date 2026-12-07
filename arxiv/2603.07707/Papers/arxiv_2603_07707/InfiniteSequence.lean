module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor A. Byzov and Igor A. Pushkarev, "On an infinite sequence of strongly regular digraphs with
parameters $(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$", arXiv:2603.07707 (v2),
https://arxiv.org/abs/2603.07707v2. Original paper copyright (c) 2026 Viktor A. Byzov and Igor A.
Pushkarev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_07707.CongruenceBot

/-!
# Section 4 (Part 3): Infinite Sequence of DSRGs and Table 1 Realizations (`n = 1..5`)

This module finishes the formalization of Theorem 5 and Table 1 of Viktor A. Byzov and Igor A.
Pushkarev, *On an infinite sequence of
strongly regular digraphs with parameters $(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$*,
`arXiv:2603.07707v2`:

1. **Main theorem**:
   - `byzovPushkarevDigraph`, `adjMatrix_byzovPushkarevDigraph`,
     `isDSRGWith_byzovPushkarevDigraph`, and `isProperDSRGWith_byzovPushkarevDigraph`: for every
     integer $n \ge 2$, the digraph whose adjacency matrix is the decompactification of
     `\eqref{eq:seq_matrix}` is a proper strongly regular digraph with parameters
     $(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$.
2. **Concrete parameter realizations**:
   - Specializations of `isProperDSRGWith_byzovPushkarevDigraph` at $n = 2, 3, 4, 5$ yielding
     proper DSRGs with parameters $(63, 21, 8, 5, 8)$, $(81, 27, 10, 7, 10)$,
     $(99, 33, 12, 9, 12)$, and $(117, 39, 14, 11, 14)$ (including the previously open $v = 63$
     and $v = 81$ parameter sets highlighted in the abstract and Section 3).
   - Explicit $n = 1$ realization (`byzovPushkarevCompactMatrixOne`, `byzovPushkarevDigraphOne`,
     `isProperDSRGWith_byzovPushkarevDigraphOne`) satisfying search constraints (1)–(7) of
     Section 3 (`IsByzovPushkarevSearchMatrix 1`) and yielding a proper
     $\mathrm{dsrg}(45, 15, 6, 3, 6)$.

## Main declarations

- `Papers.arxiv_2603_07707.byzovPushkarevCompactMatrixOne`,
  `Papers.arxiv_2603_07707.isByzovPushkarevSearchMatrix_one`,
  `Papers.arxiv_2603_07707.byzovPushkarevDigraphOne`,
  `Papers.arxiv_2603_07707.isProperDSRGWith_byzovPushkarevDigraphOne`
- `Papers.arxiv_2603_07707.byzovPushkarevDigraph`,
  `Papers.arxiv_2603_07707.byzovPushkarevDigraph_adj_iff`,
  `Papers.arxiv_2603_07707.adjMatrix_byzovPushkarevDigraph`
- `Papers.arxiv_2603_07707.isProperDSRGWith_byzovPushkarevDigraph`,
  `Papers.arxiv_2603_07707.isDSRGWith_byzovPushkarevDigraph`
- `Papers.arxiv_2603_07707.exists_isProperDSRGWith_63_21_8_5_8`,
  `Papers.arxiv_2603_07707.exists_isProperDSRGWith_81_27_10_7_10`,
  `Papers.arxiv_2603_07707.exists_isProperDSRGWith_99_33_12_9_12`,
  `Papers.arxiv_2603_07707.exists_isProperDSRGWith_117_39_14_11_14`

## Source correspondence

- `article.tex`:
  - `\label{th:main}` (`lines 308–311`): `byzovPushkarevDigraph`,
    `adjMatrix_byzovPushkarevDigraph`, `isProperDSRGWith_byzovPushkarevDigraph`,
    `isDSRGWith_byzovPushkarevDigraph`.
  - `\label{tab:dsrg_search}` parameter realizations (`lines 242–261`):
    `byzovPushkarevCompactMatrixOne`, `isByzovPushkarevSearchMatrix_one`,
    `byzovPushkarevDigraphOne`, `isProperDSRGWith_byzovPushkarevDigraphOne`,
    `exists_isProperDSRGWith_63_21_8_5_8`, `exists_isProperDSRGWith_81_27_10_7_10`,
    `exists_isProperDSRGWith_99_33_12_9_12`, `exists_isProperDSRGWith_117_39_14_11_14`.

## Formalization Notes

None.
-/

public section

open AssociationScheme Digraph
open scoped BigOperators Polynomial

namespace Papers.arxiv_2603_07707

/-! ### 1. Concrete `n = 1` Realization (`dsrg(45, 15, 6, 3, 6)`) from Table 1 -/

section RealizationOne

/-- First row of `byzovPushkarevCompactMatrixOne` over `ℤ[X] / (X^5 - 1)`. -/
noncomputable def byzovPushkarevCompactRowZeroOne :
    Fin 9 → AdjoinRoot (Polynomial.X ^ 5 - 1 : ℤ[X]) := fun c ↦
  let x := AdjoinRoot.root (Polynomial.X ^ 5 - 1 : ℤ[X])
  let P := byzovPushkarevPolyP 1
  match (c : ℕ) with
  | 0 => 0
  | 1 => P
  | 2 => x * P
  | 3 => 1 + x ^ 4
  | 4 => 1 + x ^ 4
  | 5 => x
  | 6 => 1 + x ^ 4
  | 7 => x ^ 2 + x ^ 3
  | _ => x + x ^ 2

/-- Seventh row of `byzovPushkarevCompactMatrixOne` over `ℤ[X] / (X^5 - 1)`. -/
noncomputable def byzovPushkarevCompactRowSixOne :
    Fin 9 → AdjoinRoot (Polynomial.X ^ 5 - 1 : ℤ[X]) := fun c ↦
  let x := AdjoinRoot.root (Polynomial.X ^ 5 - 1 : ℤ[X])
  let Q := byzovPushkarevPolyQ 1
  match (c : ℕ) with
  | 0 => Q
  | 1 => 1
  | 2 => x
  | 3 => x ^ 4
  | 4 => x ^ 4
  | 5 => 1 + x + x ^ 3
  | 6 => x ^ 4
  | 7 => x ^ 2
  | _ => x

/-- Explicit compactified `9 × 9` matrix over `ℤ[X] / (X^5 - 1)` realizing a proper
`dsrg(45, 15, 6, 3, 6)` (`n = 1` in `\label{tab:dsrg_search}`) and satisfying all seven search
constraints (1)–(7) of Section 3 (`IsByzovPushkarevSearchMatrix 1`). -/
noncomputable def byzovPushkarevCompactMatrixOne :
    Matrix (Fin 9) (Fin 9) (AdjoinRoot (Polynomial.X ^ 5 - 1 : ℤ[X])) :=
  Matrix.of fun r c ↦
    if (r : ℕ) < 6 then
      AdjoinRoot.root (Polynomial.X ^ 5 - 1 : ℤ[X]) ^ (r : ℕ) *
        byzovPushkarevCompactRowZeroOne c
    else
      byzovPushkarevCompactRowSixOne c

private lemma byzovPushkarevCompactMatrixOne_apply_top {r : Fin 9} (hr : (r : ℕ) < 6)
    (c : Fin 9) :
    byzovPushkarevCompactMatrixOne r c =
      AdjoinRoot.root (Polynomial.X ^ 5 - 1 : ℤ[X]) ^ (r : ℕ) *
        byzovPushkarevCompactRowZeroOne c := by
  rw [byzovPushkarevCompactMatrixOne, Matrix.of_apply, ite_eq_left_iff.mpr fun h ↦ absurd hr h]

private lemma byzovPushkarevCompactMatrixOne_apply_bot {r : Fin 9} (hr : ¬ (r : ℕ) < 6)
    (c : Fin 9) :
    byzovPushkarevCompactMatrixOne r c = byzovPushkarevCompactRowSixOne c := by
  rw [byzovPushkarevCompactMatrixOne, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hr]

/-- First-row block indicator vectors in `Fin 5 → ℤ` for the `n = 1` Table 1 realization
(`45 = 9 × 5` vertices). -/
def byzovPushkarevBlockVecOne (r c : Fin 9) : Fin 5 → ℤ :=
  if (r : ℕ) < 6 then
    fun j ↦
      match (c : ℕ), ((j - Fin.ofNat 5 (r : ℕ) : Fin 5) : ℕ) with
      | 1, 0 | 1, 1 => 1
      | 2, 1 | 2, 2 => 1
      | 3, 0 | 3, 4 => 1
      | 4, 0 | 4, 4 => 1
      | 5, 1 => 1
      | 6, 0 | 6, 4 => 1
      | 7, 2 | 7, 3 => 1
      | 8, 1 | 8, 2 => 1
      | _, _ => 0
  else
    fun j ↦
      match (c : ℕ), (j : ℕ) with
      | 0, _ => 1
      | 1, 0 => 1
      | 2, 1 => 1
      | 3, 4 => 1
      | 4, 4 => 1
      | 5, 0 | 5, 1 | 5, 3 => 1
      | 6, 4 => 1
      | 7, 2 => 1
      | 8, 1 => 1
      | _, _ => 0

private lemma byzovPushkarevBlockVecOne_apply_top {r : Fin 9} (hr : (r : ℕ) < 6) (c : Fin 9)
    (j : Fin 5) :
    byzovPushkarevBlockVecOne r c j =
      byzovPushkarevBlockVecOne 0 c (j - Fin.ofNat 5 (r : ℕ)) := by
  have h0 : ((0 : Fin 9) : ℕ) < 6 := by decide
  rw [byzovPushkarevBlockVecOne, ite_eq_left_iff.mpr fun h ↦ absurd hr h,
    byzovPushkarevBlockVecOne, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
  rw [show Fin.ofNat 5 ((0 : Fin 9) : ℕ) = 0 from rfl, sub_zero]

private lemma byzovPushkarevBlockVecOne_apply_bot {r : Fin 9} (hr : ¬ (r : ℕ) < 6)
    (c : Fin 9) :
    byzovPushkarevBlockVecOne r c = byzovPushkarevBlockVecOne 6 c := by
  have h6 : ¬ ((6 : Fin 9) : ℕ) < 6 := by decide
  rw [byzovPushkarevBlockVecOne, ite_eq_right_iff.mpr fun h ↦ absurd h hr,
    byzovPushkarevBlockVecOne, ite_eq_right_iff.mpr fun h ↦ absurd h h6]

/-- Explicit `45 × 45` integer matrix equal to the decompactification of
`byzovPushkarevCompactMatrixOne`. -/
def byzovPushkarevAdjMatrixOne : Matrix (Fin 9 × Fin 5) (Fin 9 × Fin 5) ℤ :=
  Matrix.of fun p q ↦ Matrix.rowCirculant (byzovPushkarevBlockVecOne p.1 q.1) p.2 q.2

@[simp]
theorem byzovPushkarevAdjMatrixOne_apply (p q : Fin 9 × Fin 5) :
    byzovPushkarevAdjMatrixOne p q =
      Matrix.rowCirculant (byzovPushkarevBlockVecOne p.1 q.1) p.2 q.2 := by
  rfl

private lemma byzovPushkarevCompactMatrixOne_eq_mk_circulantPoly (r c : Fin 9) :
    byzovPushkarevCompactMatrixOne r c =
      AdjoinRoot.mk (Polynomial.X ^ 5 - 1 : ℤ[X])
        (Matrix.circulantPoly (byzovPushkarevBlockVecOne r c)) := by
  have hP1 : byzovPushkarevPolyP 1 =
      1 + AdjoinRoot.root (Polynomial.X ^ 5 - 1 : ℤ[X]) := by
    rw [byzovPushkarevPolyP_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp [AdjoinRoot.mk_X]
  have hQ1 : byzovPushkarevPolyQ 1 =
      1 + AdjoinRoot.root (Polynomial.X ^ 5 - 1 : ℤ[X]) +
        AdjoinRoot.root (Polynomial.X ^ 5 - 1 : ℤ[X]) ^ 2 +
        AdjoinRoot.root (Polynomial.X ^ 5 - 1 : ℤ[X]) ^ 3 +
        AdjoinRoot.root (Polynomial.X ^ 5 - 1 : ℤ[X]) ^ 4 := by
    rw [byzovPushkarevPolyQ_def, Matrix.adjoinRootSumOne_def, Matrix.circulantPoly_const_one]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      map_add, map_one, map_pow, AdjoinRoot.mk_X]
  have hcirc : ∀ v : Fin 5 → ℤ,
      AdjoinRoot.mk (Polynomial.X ^ 5 - 1 : ℤ[X]) (Matrix.circulantPoly v) =
        (v 0 : AdjoinRoot (Polynomial.X ^ 5 - 1 : ℤ[X])) +
          (v 1 : AdjoinRoot _) * AdjoinRoot.root _ +
          (v 2 : AdjoinRoot _) * AdjoinRoot.root _ ^ 2 +
          (v 3 : AdjoinRoot _) * AdjoinRoot.root _ ^ 3 +
          (v 4 : AdjoinRoot _) * AdjoinRoot.root _ ^ 4 := by
    intro v
    rw [Matrix.circulantPoly_def, Fin.sum_univ_five]
    simp [AdjoinRoot.mk_X, pow_zero, pow_one]
  have hval5 : ((0 : Fin 5) : ℕ) = 0 ∧ ((1 : Fin 5) : ℕ) = 1 ∧ ((2 : Fin 5) : ℕ) = 2 ∧
      ((3 : Fin 5) : ℕ) = 3 ∧ ((4 : Fin 5) : ℕ) = 4 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  by_cases hr : (r : ℕ) < 6
  · have htop0 : ∀ j : Fin 9,
        byzovPushkarevCompactMatrixOne 0 j =
          AdjoinRoot.mk _ (Matrix.circulantPoly (byzovPushkarevBlockVecOne 0 j)) := by
      intro j
      have h0 : ((0 : Fin 9) : ℕ) < 6 := by decide
      rw [byzovPushkarevCompactMatrixOne_apply_top h0, Fin.val_zero, pow_zero, one_mul, hcirc,
        byzovPushkarevBlockVecOne, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
      rw [show Fin.ofNat 5 ((0 : Fin 9) : ℕ) = 0 from rfl]
      fin_cases j <;>
        · dsimp only [byzovPushkarevCompactRowZeroOne]
          simp only [hP1, sub_zero, hval5.1, hval5.2.1, hval5.2.2.1, hval5.2.2.2.1,
            hval5.2.2.2.2, Int.cast_zero, Int.cast_one]
          ring
    have hr_shift : byzovPushkarevCompactMatrixOne r c =
        AdjoinRoot.root _ ^ (r : ℕ) * byzovPushkarevCompactMatrixOne 0 c := by
      have h0 : ((0 : Fin 9) : ℕ) < 6 := by decide
      rw [byzovPushkarevCompactMatrixOne_apply_top hr,
        byzovPushkarevCompactMatrixOne_apply_top h0, Fin.val_zero, pow_zero, one_mul]
    rw [hr_shift, htop0 c, mk_X_pow_eq_circulantPoly_single 5 (r : ℕ)]
    apply (Matrix.adjoinRootEquivRowCirculant ℤ 5).injective
    apply Subtype.ext
    rw [map_mul, Subalgebra.coe_mul, Matrix.adjoinRootEquivRowCirculant_mk_circulantPoly,
      Matrix.adjoinRootEquivRowCirculant_mk_circulantPoly,
      Matrix.adjoinRootEquivRowCirculant_mk_circulantPoly, Matrix.rowCirculant_mul_rowCirculant]
    congr 1
    ext d
    rw [Finset.sum_eq_single (Fin.ofNat 5 (r : ℕ))]
    · rw [Pi.single_eq_same, one_mul, byzovPushkarevBlockVecOne_apply_top hr]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · have hbot6 : ∀ j : Fin 9,
        byzovPushkarevCompactMatrixOne 6 j =
          AdjoinRoot.mk _ (Matrix.circulantPoly (byzovPushkarevBlockVecOne 6 j)) := by
      intro j
      have h6 : ¬ ((6 : Fin 9) : ℕ) < 6 := by decide
      rw [byzovPushkarevCompactMatrixOne_apply_bot h6, hcirc, byzovPushkarevBlockVecOne,
        ite_eq_right_iff.mpr fun h ↦ absurd h h6]
      fin_cases j <;>
        · dsimp only [byzovPushkarevCompactRowSixOne]
          simp only [hQ1, hval5.1, hval5.2.1, hval5.2.2.1, hval5.2.2.2.1, hval5.2.2.2.2,
            Int.cast_zero, Int.cast_one]
          ring
    have hr6 : byzovPushkarevCompactMatrixOne r c = byzovPushkarevCompactMatrixOne 6 c := by
      have h6 : ¬ ((6 : Fin 9) : ℕ) < 6 := by decide
      rw [byzovPushkarevCompactMatrixOne_apply_bot hr,
        byzovPushkarevCompactMatrixOne_apply_bot h6]
    rw [hr6, byzovPushkarevBlockVecOne_apply_bot hr, hbot6 c]

/-- Decompactifying `byzovPushkarevCompactMatrixOne` gives `byzovPushkarevAdjMatrixOne`. -/
theorem blockDecompactifyHom_byzovPushkarevCompactMatrixOne :
    Matrix.blockDecompactifyHom ℤ 9 5 byzovPushkarevCompactMatrixOne =
      byzovPushkarevAdjMatrixOne := by
  ext ⟨r, i⟩ ⟨c, j⟩
  rw [Matrix.blockDecompactifyHom_apply, byzovPushkarevCompactMatrixOne_eq_mk_circulantPoly,
    Matrix.adjoinRootEquivRowCirculant_mk_circulantPoly, byzovPushkarevAdjMatrixOne_apply]

/-- The `n = 1` compactified matrix `byzovPushkarevCompactMatrixOne` satisfies all seven search
constraints (1)–(7) of Section 3 (`IsByzovPushkarevSearchMatrix 1`). -/
theorem isByzovPushkarevSearchMatrix_one :
    IsByzovPushkarevSearchMatrix 1 byzovPushkarevCompactMatrixOne := by
  rw [isByzovPushkarevSearchMatrix_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext r c
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply,
      byzovPushkarevCompactMatrixOne_eq_mk_circulantPoly, Matrix.adjoinRootEvalOneHom_mk,
      Matrix.circulantPoly_def, Polynomial.eval_finsetSum, Fin.sum_univ_five]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one]
    rw [byzovPushkarevCandidateMatrix_apply]
    fin_cases r <;> fin_cases c <;> decide
  · have h0 : ((0 : Fin 9) : ℕ) < 6 := by decide
    rw [byzovPushkarevCompactMatrixOne_apply_top h0, Fin.val_zero, pow_zero, one_mul]
    rfl
  · have h6 : ¬ ((6 : Fin 9) : ℕ) < 6 := by decide
    rw [byzovPushkarevCompactMatrixOne_apply_bot h6]
    rfl
  · intro j
    have h6 : ¬ ((6 : Fin 9) : ℕ) < 6 := by decide
    have h7 : ¬ ((7 : Fin 9) : ℕ) < 6 := by decide
    have h8 : ¬ ((8 : Fin 9) : ℕ) < 6 := by decide
    rw [byzovPushkarevCompactMatrixOne_apply_bot h6,
      byzovPushkarevCompactMatrixOne_apply_bot h7,
      byzovPushkarevCompactMatrixOne_apply_bot h8]
    exact ⟨rfl, rfl⟩
  · intro i hi hle j
    have hi6 : (i : ℕ) < 6 := by omega
    have hi16 : ((⟨(i : ℕ) - 1, by omega⟩ : Fin 9) : ℕ) < 6 := by simp; omega
    rw [byzovPushkarevCompactMatrixOne_apply_top hi6,
      byzovPushkarevCompactMatrixOne_apply_top hi16, ← mul_assoc]
    congr 1
    rw [← pow_succ']
    congr 1
    simp
    omega
  · intro i
    by_cases hi : (i : ℕ) < 6
    · rw [byzovPushkarevCompactMatrixOne_apply_top hi,
        byzovPushkarevCompactMatrixOne_apply_top hi]
      change _ ^ (i : ℕ) * (_ * byzovPushkarevPolyP 1) = _ * (_ ^ (i : ℕ) * byzovPushkarevPolyP 1)
      ring
    · rw [byzovPushkarevCompactMatrixOne_apply_bot hi,
        byzovPushkarevCompactMatrixOne_apply_bot hi]
      change AdjoinRoot.root _ = AdjoinRoot.root _ * 1
      rw [mul_one]
  · intro i
    by_cases hi : (i : ℕ) < 6
    · rw [byzovPushkarevCompactMatrixOne_apply_top hi,
        byzovPushkarevCompactMatrixOne_apply_top hi]
      change _ ^ (i : ℕ) * (AdjoinRoot.root _ ^ 2 + AdjoinRoot.root _ ^ 3) =
        AdjoinRoot.root _ * (_ ^ (i : ℕ) * (AdjoinRoot.root _ + AdjoinRoot.root _ ^ 2))
      ring
    · rw [byzovPushkarevCompactMatrixOne_apply_bot hi,
        byzovPushkarevCompactMatrixOne_apply_bot hi]
      change AdjoinRoot.root _ ^ 2 = AdjoinRoot.root _ * AdjoinRoot.root _
      ring

/-- `byzovPushkarevAdjMatrixOne` is a loopless `(0, 1)`-matrix. -/
theorem isLooplessBinaryMatrix_byzovPushkarevAdjMatrixOne :
    IsLooplessBinaryMatrix byzovPushkarevAdjMatrixOne := by
  rw [isLooplessBinaryMatrix_iff, isZeroOneMatrix_iff]
  refine ⟨fun ⟨r, i⟩ ⟨c, j⟩ ↦ ?_, fun ⟨r, i⟩ ↦ ?_⟩
  · fin_cases r <;> fin_cases c <;> revert i j <;> decide
  · revert r i
    decide

end RealizationOne

/-! ### 2. Main Theorem and Table 1 Existence Corollaries -/

section InfiniteSequenceTheorem

/-- The strongly regular digraph $D_n$ on `Fin 9 × Fin (2 * n + 3)` whose adjacency matrix is the
decompactification of `\eqref{eq:seq_matrix}` (`byzovPushkarevAdjMatrix n`). -/
noncomputable def byzovPushkarevDigraph (n : ℕ) : Digraph (Fin 9 × Fin (2 * n + 3)) :=
  ofArcSet (matrixRel (byzovPushkarevAdjMatrix n))

/-- Definitional unfolding of `byzovPushkarevDigraph`. -/
theorem byzovPushkarevDigraph_def (n : ℕ) :
    byzovPushkarevDigraph n = ofArcSet (matrixRel (byzovPushkarevAdjMatrix n)) := by
  rfl

@[simp, grind =]
theorem byzovPushkarevDigraph_adj_iff (n : ℕ) (u v : Fin 9 × Fin (2 * n + 3)) :
    (byzovPushkarevDigraph n).Adj u v ↔ byzovPushkarevAdjMatrix n u v = 1 := by
  rw [byzovPushkarevDigraph_def, ofArcSet_adj, mem_matrixRel_iff]

/-- For `n ≥ 2`, the `ℤ`-adjacency matrix of `byzovPushkarevDigraph n` coincides with the
decompactification `byzovPushkarevAdjMatrix n` of `\eqref{eq:seq_matrix}`. -/
theorem adjMatrix_byzovPushkarevDigraph {n : ℕ} (hn : 2 ≤ n) :
    (byzovPushkarevDigraph n).adjMatrix ℤ = byzovPushkarevAdjMatrix n :=
  adjMatrix_ofArcSet_matrixRel
    (isLooplessBinaryMatrix_iff.mp (isLooplessBinaryMatrix_byzovPushkarevAdjMatrix hn)).1

/-- Main infinite-family theorem (`\label{th:main}`, proper DSRG form): for every integer
`n ≥ 2`, the digraph `byzovPushkarevDigraph n` whose adjacency matrix coincides with the
decompactification of `\eqref{eq:seq_matrix}` is a proper strongly regular digraph with parameters
`(9(2n + 3), 3(2n + 3), 2n + 4, 2n + 1, 2n + 4)`. -/
theorem isProperDSRGWith_byzovPushkarevDigraph {n : ℕ} (hn : 2 ≤ n) :
    (byzovPushkarevDigraph n).IsProperDSRGWith
      (9 * (2 * n + 3)) (3 * (2 * n + 3)) (2 * n + 4) (2 * n + 1) (2 * n + 4) := by
  rw [byzovPushkarevDigraph_def, byzovPushkarevAdjMatrix_def]
  exact isProperDSRGWith_byzovPushkarev_of_compact
    (by
      rw [← byzovPushkarevAdjMatrix_def]
      exact isLooplessBinaryMatrix_byzovPushkarevAdjMatrix hn)
    (evalOne_byzovPushkarevCompactMatrix n)
    (by
      rw [← byzovPushkarevPolyQ_def]
      exact byzovPushkarevCompactMatrix_sq_add_three_smul hn)

/-- Main infinite-family theorem (`\label{th:main}`, DSRG form): for every `n ≥ 2`,
`(byzovPushkarevDigraph n).IsDSRGWith (9 * (2 * n + 3)) (3 * (2 * n + 3)) (2 * n + 4)
(2 * n + 1) (2 * n + 4)`. -/
theorem isDSRGWith_byzovPushkarevDigraph {n : ℕ} (hn : 2 ≤ n) :
    (byzovPushkarevDigraph n).IsDSRGWith
      (9 * (2 * n + 3)) (3 * (2 * n + 3)) (2 * n + 4) (2 * n + 1) (2 * n + 4) :=
  (isProperDSRGWith_byzovPushkarevDigraph hn).isDSRGWith

/-- Explicit 45-vertex digraph realizing the `n = 1` entry `(45, 15, 6, 3, 6)` of Table 1. -/
def byzovPushkarevDigraphOne : Digraph (Fin 9 × Fin 5) :=
  ofArcSet (matrixRel byzovPushkarevAdjMatrixOne)

/-- The 45-vertex block-circulant digraph `byzovPushkarevDigraphOne` (`n = 1` in Table 1) is a
proper strongly regular digraph with parameters `(45, 15, 6, 3, 6)`. -/
theorem isProperDSRGWith_byzovPushkarevDigraphOne :
    byzovPushkarevDigraphOne.IsProperDSRGWith 45 15 6 3 6 := by
  have hB := isByzovPushkarevSearchMatrix_one
  have hblock : ∀ br bc : Fin 9, ∀ d : Fin 5,
      (∑ bk : Fin 9, ∑ k : Fin 5,
        byzovPushkarevBlockVecOne br bk k * byzovPushkarevBlockVecOne bk bc (d - k)) +
        3 * byzovPushkarevBlockVecOne br bc d = 6 := by
    intro br bc d
    fin_cases br <;> fin_cases bc <;> revert d <;> decide
  have hsq : byzovPushkarevCompactMatrixOne ^ 2 +
      (3 : ℤ) • byzovPushkarevCompactMatrixOne =
      ((2 * (1 : ℤ) + 4) • Matrix.adjoinRootSumOne ℤ 5) • allOnes (Fin 9) _ := by
    apply Matrix.blockDecompactifyHom_injective ℤ 9 5
    rw [sq, map_add, map_mul, map_zsmul, smul_assoc, map_zsmul,
      blockDecompactifyHom_adjoinRootSumOne_allOnes 5,
      blockDecompactifyHom_byzovPushkarevCompactMatrixOne]
    ext ⟨br, i⟩ ⟨bc, j⟩
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.smul_apply,
      allOnes_apply, zsmul_eq_mul, zsmul_eq_mul, mul_one, Fintype.sum_prod_type]
    have hconv : ∀ bk : Fin 9,
        (∑ k : Fin 5,
          byzovPushkarevAdjMatrixOne (br, i) (bk, k) *
            byzovPushkarevAdjMatrixOne (bk, k) (bc, j)) =
          ∑ k : Fin 5,
            byzovPushkarevBlockVecOne br bk k *
              byzovPushkarevBlockVecOne bk bc ((j - i) - k) := fun bk ↦ by
      simp only [byzovPushkarevAdjMatrixOne_apply]
      rw [← Matrix.mul_apply, Matrix.rowCirculant_mul_rowCirculant, Matrix.rowCirculant_apply]
    simp_rw [hconv]
    simp only [byzovPushkarevAdjMatrixOne_apply, Matrix.rowCirculant_apply]
    simpa [show (2 * (1 : ℤ) + 4) = 6 by norm_num] using hblock br bc (j - i)
  have hmain := isProperDSRGWith_byzovPushkarev_of_compact (n := 1)
    (B := byzovPushkarevCompactMatrixOne)
    (by
      rw [blockDecompactifyHom_byzovPushkarevCompactMatrixOne]
      exact isLooplessBinaryMatrix_byzovPushkarevAdjMatrixOne)
    (isByzovPushkarevSearchMatrix_iff 1 |>.mp hB).1
    hsq
  simpa [byzovPushkarevDigraphOne, blockDecompactifyHom_byzovPushkarevCompactMatrixOne] using hmain

/-- Previously open parameter realization `(63, 21, 8, 5, 8)` (`n = 2` in `\label{th:main}` and
Table 1). -/
theorem exists_isProperDSRGWith_63_21_8_5_8 :
    (byzovPushkarevDigraph 2).IsProperDSRGWith 63 21 8 5 8 := by
  simpa using isProperDSRGWith_byzovPushkarevDigraph (n := 2) (by decide)

/-- Previously open parameter realization `(81, 27, 10, 7, 10)` (`n = 3` in `\label{th:main}` and
Table 1). -/
theorem exists_isProperDSRGWith_81_27_10_7_10 :
    (byzovPushkarevDigraph 3).IsProperDSRGWith 81 27 10 7 10 := by
  simpa using isProperDSRGWith_byzovPushkarevDigraph (n := 3) (by decide)

/-- Parameter realization `(99, 33, 12, 9, 12)` (`n = 4` in `\label{th:main}` and Table 1). -/
theorem exists_isProperDSRGWith_99_33_12_9_12 :
    (byzovPushkarevDigraph 4).IsProperDSRGWith 99 33 12 9 12 := by
  simpa using isProperDSRGWith_byzovPushkarevDigraph (n := 4) (by decide)

/-- Parameter realization `(117, 39, 14, 11, 14)` (`n = 5` in `\label{th:main}` and Table 1). -/
theorem exists_isProperDSRGWith_117_39_14_11_14 :
    (byzovPushkarevDigraph 5).IsProperDSRGWith 117 39 14 11 14 := by
  simpa using isProperDSRGWith_byzovPushkarevDigraph (n := 5) (by decide)

end InfiniteSequenceTheorem

end Papers.arxiv_2603_07707
