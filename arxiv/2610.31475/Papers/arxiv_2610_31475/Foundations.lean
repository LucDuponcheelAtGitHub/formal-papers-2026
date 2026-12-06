module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William F. Klostermeyer, "Prime Nullspace
   Matrices and Even Dominating Sets", arXiv:2610.31475v3, https://arxiv.org/abs/2610.31475v3.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.SimpleGraph.LightsOut.Defs
public import PaperLib.Combinatorics.SimpleGraph.LightsOut.GridSpectrum
public import PaperLib.Combinatorics.SimpleGraph.LightsOut.NullspaceMatrix
public import PaperLib.NumberTheory.FibonacciPolynomial.Basic
public import Mathlib.Algebra.EuclideanDomain.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import PaperLib.NumberTheory.FibonacciPolynomial.CharTwo
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Foundations of Binary Nullspace Matrices and Even Dominating Sets

Formalization of the introductory foundations from William F. Klostermeyer, *Prime Nullspace
Matrices and Even Dominating Sets* (`arXiv:2610.31475v3`, Section 1):

1. **Grid graph even dominating sets and closed neighborhood matrix kernel**:
   `Papers.arxiv_2610_31475.isNullspaceMatrix_iff_nonempty_evenDominatingSet`,
   `Papers.arxiv_2610_31475.closedNeighborhoodMatrix_mulVec_eq_zero_of_isNullspaceMatrix`,
   `Papers.arxiv_2610_31475.not_injective_closedNeighborhoodMatrix_of_existsNullspaceMatrix`,
   `Papers.arxiv_2610_31475.existsNullspaceMatrix_iff_not_injective_closedNeighborhoodMatrix`,
   `Papers.arxiv_2610_31475.existsNullspaceMatrix_iff_det_closedNeighborhoodMatrix_eq_zero`, and
   `exists_nonempty_evenDominatingSet_of_det_closedNeighborhoodMatrix_eq_zero`.
2. **Concrete `4 × 4` witness**: `Papers.arxiv_2610_31475.tableOneMatrix`,
   `Papers.arxiv_2610_31475.tableOneMatrix_def`,
   `Papers.arxiv_2610_31475.tableOneMatrix_apply`, and
   `Papers.arxiv_2610_31475.isNullspaceMatrix_tableOneMatrix`.
3. **Entrywise and matrix-vector row recurrences and submatrix extraction**:
   `Papers.arxiv_2610_31475.rowEntryStep`, `Papers.arxiv_2610_31475.rowEntryStep_def`,
   `Papers.arxiv_2610_31475.rowEntryStep_apply`, `Papers.arxiv_2610_31475.rowEntryRecurrence`,
   `Papers.arxiv_2610_31475.rowEntryRecurrence_zero`,
   `Papers.arxiv_2610_31475.rowEntryRecurrence_one`,
   `Papers.arxiv_2610_31475.rowEntryRecurrence_add_two`,
   `Papers.arxiv_2610_31475.rowEntryRecurrence_eq_rowSeq`,
   `Papers.arxiv_2610_31475.submatrix_isNullspaceMatrix_of_zero_row`,
   `Papers.arxiv_2610_31475.vecRowRecurrence`,
   `Papers.arxiv_2610_31475.vecRowRecurrence_zero`,
   `Papers.arxiv_2610_31475.vecRowRecurrence_one`,
   `Papers.arxiv_2610_31475.vecRowRecurrence_add_two`,
   `Papers.arxiv_2610_31475.vecRowRecurrence_eq_rowSeq`,
   `Papers.arxiv_2610_31475.existsNullspaceMatrix_of_vecRowRecurrence_eq_zero`, and
   `Papers.arxiv_2610_31475.vecRowRecurrence_eq_aeval_fibonacciPoly`.
4. **Fibonacci polynomial greatest common divisor criterion and `(2 ^ n - 3) × (2 ^ n - 1)`
   parity dichotomy**: `Papers.arxiv_2610_31475.theorem_one`,
   `Papers.arxiv_2610_31475.fact_one`, and
   `Papers.arxiv_2610_31475.not_existsNullspaceMatrix_two_pow_sub_three_even`.
5. **Reflection tiling along multiples and concrete `9 × 9` witness**:
   `Papers.arxiv_2610_31475.proposition_one`, `Papers.arxiv_2610_31475.tableTwoMatrix`,
   `Papers.arxiv_2610_31475.tableTwoMatrix_def`,
   `Papers.arxiv_2610_31475.tableTwoMatrix_apply`,
   `Papers.arxiv_2610_31475.tableTwoMatrix_eq_reflectTile`, and
   `Papers.arxiv_2610_31475.isNullspaceMatrix_tableTwoMatrix`.

## Source correspondence

* `prime2.tex` (Section 1): introductory equivalence with even
  dominating sets, singularity of the closed neighborhood matrix, `4 × 4` example, entrywise and
  tridiagonal row recurrences, Fibonacci polynomial greatest common divisor characterization,
  `(2 ^ n - 3) × (2 ^ n - 1)` existence for odd `n ≥ 3` and nonexistence for even `n > 2`, and
  square reflection tiling with its `9 × 9` example.

## Formalization Notes

None.
-/

public section

open Matrix PaperLib
open scoped Polynomial

namespace Papers.arxiv_2610_31475

section GridAndNeighborhood

/-- A binary matrix `A : Matrix (Fin m) (Fin n) (ZMod 2)` is a nullspace matrix if and only if
its `1`-entries form a nonempty even dominating set `D` of the `m × n` rectangular grid graph. -/
theorem isNullspaceMatrix_iff_nonempty_evenDominatingSet {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Combinatorics.LightsOut.IsNullspaceMatrix A ↔
      ∃ D : Finset (Fin m × Fin n),
        D.Nonempty ∧
          (Combinatorics.Grid.rectGridGraph m n).IsEvenDominatingSet D ∧
          D = Finset.univ.filter fun u ↦ A u.1 u.2 = 1 := by
  rw [Combinatorics.LightsOut.isNullspaceMatrix_iff_isEvenDominatingSet_rectGridGraph]
  constructor
  · rintro ⟨hne, hdom⟩
    exact ⟨Finset.univ.filter fun u ↦ A u.1 u.2 = 1, hne, hdom, rfl⟩
  · rintro ⟨D, hne, hdom, rfl⟩
    exact ⟨hne, hdom⟩

/-- If `A : Matrix (Fin m) (Fin n) (ZMod 2)` is a nullspace matrix, then `A ≠ 0` and its
uncurried vector lies in the kernel of the closed neighborhood matrix of `rectGridGraph m n` over
`ZMod 2`. -/
theorem closedNeighborhoodMatrix_mulVec_eq_zero_of_isNullspaceMatrix {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hA : Combinatorics.LightsOut.IsNullspaceMatrix A) :
    A ≠ 0 ∧
      (Combinatorics.Grid.rectGridGraph m n).neighborhoodMatrix (ZMod 2) *ᵥ
        Function.uncurry A = 0 :=
  (Combinatorics.LightsOut.isNullspaceMatrix_iff_neighborhoodMatrix_mulVec_eq_zero A).mp hA

/-- If an `m × n` nullspace matrix exists, then multiplication by the closed neighborhood matrix
of `rectGridGraph m n` over `ZMod 2` is not injective. -/
theorem not_injective_closedNeighborhoodMatrix_of_existsNullspaceMatrix {m n : ℕ}
    (h : Combinatorics.LightsOut.ExistsNullspaceMatrix m n) :
    ¬ Function.Injective
      ((Combinatorics.Grid.rectGridGraph m n).neighborhoodMatrix (ZMod 2)).mulVecLin := by
  obtain ⟨A, hA⟩ := (Combinatorics.LightsOut.existsNullspaceMatrix_iff m n).mp h
  obtain ⟨hAne, hmul⟩ := closedNeighborhoodMatrix_mulVec_eq_zero_of_isNullspaceMatrix hA
  intro hinj
  have hzero : Function.uncurry A = 0 := by
    apply hinj
    rw [Matrix.mulVecLin_apply, hmul, map_zero]
  apply hAne
  ext i j
  exact congrFun hzero (i, j)

/-- An `m × n` binary nullspace matrix exists if and only if multiplication by the closed
neighborhood matrix of `rectGridGraph m n` over `ZMod 2` is not injective. -/
theorem existsNullspaceMatrix_iff_not_injective_closedNeighborhoodMatrix {m n : ℕ} :
    Combinatorics.LightsOut.ExistsNullspaceMatrix m n ↔
      ¬ Function.Injective
        ((Combinatorics.Grid.rectGridGraph m n).neighborhoodMatrix (ZMod 2)).mulVecLin := by
  refine ⟨not_injective_closedNeighborhoodMatrix_of_existsNullspaceMatrix, fun hnot ↦ ?_⟩
  rw [Function.Injective] at hnot
  push Not at hnot
  obtain ⟨u, v, huv_eq, huv_ne⟩ := hnot
  let A : Matrix (Fin m) (Fin n) (ZMod 2) := Matrix.of (Function.curry (u - v))
  have huncurry : Function.uncurry A = u - v := by
    ext ⟨i, j⟩
    rfl
  have hAne : A ≠ 0 := by
    intro h0
    apply huv_ne
    apply sub_eq_zero.mp
    rw [← huncurry, h0]
    ext ⟨i, j⟩
    rfl
  have hmul :
      (Combinatorics.Grid.rectGridGraph m n).neighborhoodMatrix (ZMod 2) *ᵥ
        Function.uncurry A = 0 := by
    rw [huncurry, ← Matrix.mulVecLin_apply, map_sub, huv_eq, sub_self]
  exact (Combinatorics.LightsOut.existsNullspaceMatrix_iff m n).mpr
    ⟨A, (Combinatorics.LightsOut.isNullspaceMatrix_iff_neighborhoodMatrix_mulVec_eq_zero A).mpr
      ⟨hAne, hmul⟩⟩

/-- An `m × n` binary nullspace matrix exists if and only if the closed neighborhood matrix of
`rectGridGraph m n` over `ZMod 2` has determinant `0`. -/
theorem existsNullspaceMatrix_iff_det_closedNeighborhoodMatrix_eq_zero {m n : ℕ} :
    Combinatorics.LightsOut.ExistsNullspaceMatrix m n ↔
      ((Combinatorics.Grid.rectGridGraph m n).neighborhoodMatrix (ZMod 2)).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff, Combinatorics.LightsOut.existsNullspaceMatrix_iff]
  constructor
  · rintro ⟨A, hA⟩
    obtain ⟨hAne, hmul⟩ :=
      (Combinatorics.LightsOut.isNullspaceMatrix_iff_neighborhoodMatrix_mulVec_eq_zero A).mp hA
    refine ⟨Function.uncurry A, ?_, hmul⟩
    intro hzero
    apply hAne
    ext i j
    exact congrFun hzero (i, j)
  · rintro ⟨v, hvne, hmul⟩
    let A : Matrix (Fin m) (Fin n) (ZMod 2) := Matrix.of (Function.curry v)
    have huncurry : Function.uncurry A = v := by
      ext ⟨i, j⟩
      rfl
    refine ⟨A,
      (Combinatorics.LightsOut.isNullspaceMatrix_iff_neighborhoodMatrix_mulVec_eq_zero A).mpr
        ⟨?_, ?_⟩⟩
    · intro h0
      apply hvne
      rw [← huncurry, h0]
      ext ⟨i, j⟩
      rfl
    · rwa [huncurry]

/-- If the closed neighborhood matrix of `rectGridGraph m n` over `ZMod 2` is singular
(determinant `0`), then `rectGridGraph m n` admits a nonempty even dominating set. -/
theorem exists_nonempty_evenDominatingSet_of_det_closedNeighborhoodMatrix_eq_zero {m n : ℕ}
    (hdet : ((Combinatorics.Grid.rectGridGraph m n).neighborhoodMatrix (ZMod 2)).det = 0) :
    ∃ D : Finset (Fin m × Fin n),
      D.Nonempty ∧ (Combinatorics.Grid.rectGridGraph m n).IsEvenDominatingSet D :=
  (Combinatorics.LightsOut.existsNullspaceMatrix_iff_exists_isEvenDominatingSet m n).mp
    (existsNullspaceMatrix_iff_det_closedNeighborhoodMatrix_eq_zero.mpr hdet)

end GridAndNeighborhood

section TableOne

/-- Concrete `4 × 4` binary nullspace matrix over `ZMod 2` with rows `[1, 0, 0, 0]`,
`[1, 1, 0, 0]`, `[1, 0, 1, 0]`, and `[0, 1, 1, 1]`. -/
@[expose, nolint defsWithUnderscore] def tableOneMatrix : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 1, 1]]

/-- Definitional unfolding of `tableOneMatrix`. -/
lemma tableOneMatrix_def :
    tableOneMatrix =
      Matrix.of ![![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 1, 1]] :=
  rfl

/-- Entrywise evaluation of `tableOneMatrix`. -/
@[simp, grind =]
lemma tableOneMatrix_apply (i j : Fin 4) :
    tableOneMatrix i j =
      ![![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 1, 1]] i j :=
  rfl

/-- `tableOneMatrix` is a `4 × 4` nullspace matrix over `ZMod 2`. -/
theorem isNullspaceMatrix_tableOneMatrix :
    Combinatorics.LightsOut.IsNullspaceMatrix tableOneMatrix := by
  rw [Combinatorics.LightsOut.isNullspaceMatrix_iff]
  simp only [Combinatorics.LightsOut.closedRectSum_def]
  decide

end TableOne

section RowRecurrences

/-- Entrywise second-order row step over `ZMod 2`, summing the current entry, its left and right
neighbors (taken as `0` outside `0 .. n - 1`), and the entry two rows above. -/
@[expose, nolint defsWithUnderscore] def rowEntryStep {n : ℕ}
    (prev prev2 : Fin n → ZMod 2) (j : Fin n) : ZMod 2 :=
  prev j + (if h0 : 0 < j.1 then prev ⟨j.1 - 1, by omega⟩ else 0) +
    (if h1 : j.1 + 1 < n then prev ⟨j.1 + 1, h1⟩ else 0) + prev2 j

/-- Definitional unfolding of `rowEntryStep`. -/
lemma rowEntryStep_def {n : ℕ} (prev prev2 : Fin n → ZMod 2) (j : Fin n) :
    rowEntryStep prev prev2 j =
      prev j + (if h0 : 0 < j.1 then prev ⟨j.1 - 1, by omega⟩ else 0) +
        (if h1 : j.1 + 1 < n then prev ⟨j.1 + 1, h1⟩ else 0) + prev2 j :=
  rfl

/-- Entrywise evaluation of `rowEntryStep`. -/
@[simp, grind =]
lemma rowEntryStep_apply {n : ℕ} (prev prev2 : Fin n → ZMod 2) (j : Fin n) :
    rowEntryStep prev prev2 j =
      prev j + (if h0 : 0 < j.1 then prev ⟨j.1 - 1, by omega⟩ else 0) +
        (if h1 : j.1 + 1 < n then prev ⟨j.1 + 1, h1⟩ else 0) + prev2 j :=
  rfl

/-- Entrywise row recurrence generated by initial row `w : Fin n → ZMod 2`, starting at `0`
for index `0` and `w` for index `1`. -/
@[expose, nolint defsWithUnderscore] def rowEntryRecurrence {n : ℕ} (w : Fin n → ZMod 2) :
    ℕ → (Fin n → ZMod 2)
  | 0 => 0
  | 1 => w
  | i + 2 => rowEntryStep (rowEntryRecurrence w (i + 1)) (rowEntryRecurrence w i)

/-- Zeroth row of `rowEntryRecurrence` is `0`. -/
@[simp, grind =]
theorem rowEntryRecurrence_zero {n : ℕ} (w : Fin n → ZMod 2) :
    rowEntryRecurrence w 0 = 0 :=
  rfl

/-- First row of `rowEntryRecurrence` is `w`. -/
@[simp, grind =]
theorem rowEntryRecurrence_one {n : ℕ} (w : Fin n → ZMod 2) :
    rowEntryRecurrence w 1 = w :=
  rfl

/-- Second-order step of `rowEntryRecurrence`. -/
@[simp, grind =]
theorem rowEntryRecurrence_add_two {n : ℕ} (w : Fin n → ZMod 2) (i : ℕ) :
    rowEntryRecurrence w (i + 2) =
      rowEntryStep (rowEntryRecurrence w (i + 1)) (rowEntryRecurrence w i) :=
  rfl

private lemma dite_fin_val_eq {n : ℕ} (P : Prop) [Decidable P] (idx : P → ℕ)
    (hidx : ∀ h : P, idx h < n) (f : Fin n → ZMod 2) (k : Fin n) :
    (if h : P then if k = ⟨idx h, hidx h⟩ then f ⟨idx h, hidx h⟩ else 0 else 0) =
      if ∃ h : P, k.1 = idx h then f k else 0 := by
  classical
  by_cases hP : P
  · simp only [hP, ↓reduceDIte, exists_true_left]
    split_ifs with hk1 hk2 hk3
    · subst hk1; rfl
    · exact absurd (congrArg Fin.val hk1) hk2
    · exact absurd (Fin.ext hk3) hk1
    · rfl
  · simp [hP]

private lemma tridiagOne_mulVec_add_eq_rowEntryStep {n : ℕ}
    (prev prev2 : Fin n → ZMod 2) :
    Combinatorics.LightsOut.tridiagOne n *ᵥ prev + prev2 =
      rowEntryStep prev prev2 := by
  classical
  ext j
  rw [Pi.add_apply, rowEntryStep_apply, Matrix.mulVec, dotProduct]
  have hpt : ∀ k : Fin n,
      Combinatorics.LightsOut.tridiagOne n j k * prev k =
        (if k = j then prev j else 0) +
          (if h0 : 0 < j.1 then
            if k = ⟨j.1 - 1, by omega⟩ then prev ⟨j.1 - 1, by omega⟩ else 0
          else 0) +
          (if h1 : j.1 + 1 < n then
            if k = ⟨j.1 + 1, h1⟩ then prev ⟨j.1 + 1, h1⟩ else 0
          else 0) := by
    intro k
    rw [Combinatorics.LightsOut.tridiagOne_apply,
      dite_fin_val_eq (0 < j.1) (fun _ ↦ j.1 - 1) (fun _ ↦ by omega) prev k,
      dite_fin_val_eq (j.1 + 1 < n) (fun _ ↦ j.1 + 1) (fun h1 ↦ h1) prev k]
    by_cases hkj : k = j
    · subst hkj
      have h0 : ¬ ∃ _ : 0 < k.1, k.1 = k.1 - 1 := fun ⟨_, h⟩ ↦ by omega
      simp [h0]
    · by_cases h0 : ∃ _ : 0 < j.1, k.1 = j.1 - 1
      · obtain ⟨h0', hk0⟩ := h0
        simp [hkj, h0', hk0]
      · by_cases h1 : ∃ _ : j.1 + 1 < n, k.1 = j.1 + 1
        · obtain ⟨h1', hk1⟩ := h1
          have h0' : ¬ ∃ _ : 0 < j.1, j.1 + 1 = j.1 - 1 := fun ⟨_, h⟩ ↦ by omega
          simp [hkj, h0', h1', hk1]
        · have hdist : ¬ (((j : ℤ) - k).natAbs ≤ 1) := by
            intro hle
            rcases (by omega :
                k.1 = j.1 ∨ (0 < j.1 ∧ k.1 = j.1 - 1) ∨ (j.1 + 1 < n ∧ k.1 = j.1 + 1)) with
              h | ⟨h0', h⟩ | ⟨h1', h⟩
            · exact hkj (Fin.ext h)
            · exact h0 ⟨h0', h⟩
            · exact h1 ⟨h1', h⟩
          simp [hkj, hdist, h0, h1]
  simp_rw [hpt, Finset.sum_add_distrib]
  have hs0 : (∑ k : Fin n, if k = j then prev j else 0) = prev j := by simp
  have hs1 :
      (∑ k : Fin n,
        if h0 : 0 < j.1 then
          if k = ⟨j.1 - 1, by omega⟩ then prev ⟨j.1 - 1, by omega⟩ else 0
        else 0) =
        if h0 : 0 < j.1 then prev ⟨j.1 - 1, by omega⟩ else 0 := by
    split_ifs <;> simp
  have hs2 :
      (∑ k : Fin n,
        if h1 : j.1 + 1 < n then
          if k = ⟨j.1 + 1, h1⟩ then prev ⟨j.1 + 1, h1⟩ else 0
        else 0) =
        if h1 : j.1 + 1 < n then prev ⟨j.1 + 1, h1⟩ else 0 := by
    split_ifs <;> simp
  rw [hs0, hs1, hs2]

/-- The entrywise row recurrence `rowEntryRecurrence` coincides with
`Combinatorics.LightsOut.rowSeq`. -/
theorem rowEntryRecurrence_eq_rowSeq {n : ℕ} (w : Fin n → ZMod 2) (i : ℕ) :
    rowEntryRecurrence w i = Combinatorics.LightsOut.rowSeq n w i := by
  induction i using Nat.twoStepInduction with
  | zero =>
    rw [rowEntryRecurrence_zero, Combinatorics.LightsOut.rowSeq_zero]
  | one =>
    rw [rowEntryRecurrence_one, Combinatorics.LightsOut.rowSeq_one]
  | more i ih0 ih1 =>
    rw [rowEntryRecurrence_add_two, Combinatorics.LightsOut.rowSeq_add_two, ih0, ih1,
      tridiagOne_mulVec_add_eq_rowEntryStep]

/-- If `w : Fin n → ZMod 2` is nonzero and `rowEntryRecurrence w k = 0` for some `k ≥ 2`, then
the `(k - 1) × n` matrix with rows `rowEntryRecurrence w (i + 1)` (`0 ≤ i < k - 1`) is a
nullspace matrix. -/
theorem submatrix_isNullspaceMatrix_of_zero_row {n k : ℕ} {w : Fin n → ZMod 2}
    (hw : w ≠ 0) (hk : 2 ≤ k) (hrow : rowEntryRecurrence w k = 0) :
    Combinatorics.LightsOut.IsNullspaceMatrix
      (Matrix.of fun (i : Fin (k - 1)) (j : Fin n) ↦ rowEntryRecurrence w (i.1 + 1) j) := by
  set A : Matrix (Fin (k - 1)) (Fin n) (ZMod 2) :=
    Matrix.of fun (i : Fin (k - 1)) (j : Fin n) ↦ rowEntryRecurrence w (i.1 + 1) j
  rw [Combinatorics.LightsOut.isNullspaceMatrix_iff]
  refine ⟨?_, fun i j ↦ ?_⟩
  · intro hA0
    apply hw
    ext j
    have h0 : A ⟨0, by omega⟩ j = 0 := by rw [hA0]; rfl
    simpa [A] using h0
  · have hprev : (if h0 : 0 < i.1 then A ⟨i.1 - 1, by omega⟩ j else 0) =
        rowEntryRecurrence w i.1 j := by
      split_ifs with h0
      · simp [A, Nat.sub_add_cancel h0]
      · have hi0 : i.1 = 0 := by omega
        rw [hi0, rowEntryRecurrence_zero, Pi.zero_apply]
    have hnext : (if h1 : i.1 + 1 < k - 1 then A ⟨i.1 + 1, h1⟩ j else 0) =
        rowEntryRecurrence w (i.1 + 2) j := by
      split_ifs with h1
      · rfl
      · have hik : i.1 + 2 = k := by omega
        rw [hik, hrow, Pi.zero_apply]
    have hcur : A i j = rowEntryRecurrence w (i.1 + 1) j := rfl
    have hleft : (if h2 : 0 < j.1 then A i ⟨j.1 - 1, by omega⟩ else 0) =
        if h2 : 0 < j.1 then rowEntryRecurrence w (i.1 + 1) ⟨j.1 - 1, by omega⟩ else 0 := rfl
    have hright : (if h3 : j.1 + 1 < n then A i ⟨j.1 + 1, h3⟩ else 0) =
        if h3 : j.1 + 1 < n then rowEntryRecurrence w (i.1 + 1) ⟨j.1 + 1, h3⟩ else 0 := rfl
    rw [Combinatorics.LightsOut.closedRectSum_def, hcur, hprev, hnext, hleft, hright]
    have hstep :
        rowEntryRecurrence w (i.1 + 1) j + rowEntryRecurrence w i.1 j +
            rowEntryRecurrence w (i.1 + 2) j +
            (if h2 : 0 < j.1 then rowEntryRecurrence w (i.1 + 1) ⟨j.1 - 1, by omega⟩ else 0) +
            (if h3 : j.1 + 1 < n then rowEntryRecurrence w (i.1 + 1) ⟨j.1 + 1, h3⟩ else 0) =
          rowEntryStep (rowEntryRecurrence w (i.1 + 1)) (rowEntryRecurrence w i.1) j +
            rowEntryRecurrence w (i.1 + 2) j := by
      rw [rowEntryStep_apply]
      ring
    rw [hstep]
    change rowEntryRecurrence w (i.1 + 2) j + rowEntryRecurrence w (i.1 + 2) j = 0
    exact CharTwo.add_self_eq_zero _

/-- Matrix-vector row recurrence `r_{i + 2} = tridiagOne n *ᵥ r_{i + 1} + r_i` over `ZMod 2`
with `r_0 = 0` and `r_1 = w`. -/
@[expose, nolint defsWithUnderscore] def vecRowRecurrence {n : ℕ} (w : Fin n → ZMod 2) :
    ℕ → (Fin n → ZMod 2)
  | 0 => 0
  | 1 => w
  | i + 2 =>
    Combinatorics.LightsOut.tridiagOne n *ᵥ vecRowRecurrence w (i + 1) +
      vecRowRecurrence w i

/-- Zeroth vector of `vecRowRecurrence` is `0`. -/
@[simp, grind =]
theorem vecRowRecurrence_zero {n : ℕ} (w : Fin n → ZMod 2) :
    vecRowRecurrence w 0 = 0 :=
  rfl

/-- First vector of `vecRowRecurrence` is `w`. -/
@[simp, grind =]
theorem vecRowRecurrence_one {n : ℕ} (w : Fin n → ZMod 2) :
    vecRowRecurrence w 1 = w :=
  rfl

/-- Three-term matrix-vector recurrence for `vecRowRecurrence`. -/
@[simp, grind =]
theorem vecRowRecurrence_add_two {n : ℕ} (w : Fin n → ZMod 2) (i : ℕ) :
    vecRowRecurrence w (i + 2) =
      Combinatorics.LightsOut.tridiagOne n *ᵥ vecRowRecurrence w (i + 1) +
        vecRowRecurrence w i :=
  rfl

/-- `vecRowRecurrence` coincides with `Combinatorics.LightsOut.rowSeq`. -/
theorem vecRowRecurrence_eq_rowSeq {n : ℕ} (w : Fin n → ZMod 2) (i : ℕ) :
    vecRowRecurrence w i = Combinatorics.LightsOut.rowSeq n w i := by
  induction i using Nat.twoStepInduction with
  | zero =>
    rw [vecRowRecurrence_zero, Combinatorics.LightsOut.rowSeq_zero]
  | one =>
    rw [vecRowRecurrence_one, Combinatorics.LightsOut.rowSeq_one]
  | more i ih0 ih1 =>
    rw [vecRowRecurrence_add_two, Combinatorics.LightsOut.rowSeq_add_two, ih0, ih1]

/-- If `m ≥ 1` and `w : Fin n → ZMod 2` is nonzero with `vecRowRecurrence w (m + 1) = 0`, then
an `m × n` nullspace matrix exists. -/
theorem existsNullspaceMatrix_of_vecRowRecurrence_eq_zero {m n : ℕ}
    (hm : 1 ≤ m) {w : Fin n → ZMod 2} (hw : w ≠ 0)
    (hrow : vecRowRecurrence w (m + 1) = 0) :
    Combinatorics.LightsOut.ExistsNullspaceMatrix m n := by
  rw [Combinatorics.LightsOut.existsNullspaceMatrix_iff_exists_nonzero_rowSeq_eq_zero hm]
  exact ⟨w, hw, (vecRowRecurrence_eq_rowSeq w (m + 1)).symm.trans hrow⟩

/-- Closed-form polynomial evaluation formula for `vecRowRecurrence` via
`Polynomial.fibonacciPoly`. -/
theorem vecRowRecurrence_eq_aeval_fibonacciPoly {n : ℕ} (w : Fin n → ZMod 2) (i : ℕ) :
    vecRowRecurrence w i =
      Polynomial.aeval (Combinatorics.LightsOut.tridiagOne n)
        (Polynomial.fibonacciPoly (ZMod 2) i) *ᵥ w := by
  rw [vecRowRecurrence_eq_rowSeq, Combinatorics.LightsOut.rowSeq_eq_eval_fibonacciPoly]

end RowRecurrences

section GcdAndExponentialFamilies

/-- For positive integers `m, n ≥ 1`, an `m × n` nullspace matrix over `ZMod 2` exists if and only
if the greatest common divisor of `(fibonacciPoly (ZMod 2) (n + 1)).comp (X + 1)` and
`fibonacciPoly (ZMod 2) (m + 1)` is not `1`. -/
theorem theorem_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Combinatorics.LightsOut.ExistsNullspaceMatrix m n ↔
      EuclideanDomain.gcd
        ((Polynomial.fibonacciPoly (ZMod 2) (n + 1)).comp (Polynomial.X + 1))
        (Polynomial.fibonacciPoly (ZMod 2) (m + 1)) ≠ 1 :=
  Combinatorics.LightsOut.existsNullspaceMatrix_iff_gcd_comp_ne_one hm hn

private lemma three_dvd_two_pow_sub_two_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    3 ∣ 2 ^ n - 2 := by
  obtain ⟨t, rfl⟩ := hodd
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : 1 ≤ 2 * t + 1 := by omega
    obtain ⟨q, hq⟩ := ih h1
    have hpow : 2 ≤ 2 ^ (2 * t + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1
    have hq' : 2 ^ (2 * t + 1) = 3 * q + 2 := Nat.eq_add_of_sub_eq hpow hq
    have hstep : 2 ^ (2 * (t + 1) + 1) = 4 * 2 ^ (2 * t + 1) := by
      rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, pow_add]
      ring
    rw [hstep, hq']
    exact ⟨4 * q + 2, by omega⟩

private lemma X_add_one_dvd_fibonacciPoly_two_pow_comp {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.X + 1 : (ZMod 2)[X]) ∣
      (Polynomial.fibonacciPoly (ZMod 2) (2 ^ n)).comp (Polynomial.X + 1) := by
  rw [Polynomial.fibonacciPoly_two_pow_charTwo (ZMod 2) hn, Polynomial.pow_comp, Polynomial.X_comp]
  have h2 : 2 ≤ 2 ^ n := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  exact dvd_pow_self (Polynomial.X + 1 : (ZMod 2)[X]) (by omega)

private lemma X_add_one_dvd_fibonacciPoly_three :
    (Polynomial.X + 1 : (ZMod 2)[X]) ∣ Polynomial.fibonacciPoly (ZMod 2) 3 := by
  rw [Polynomial.fibonacciPoly_three]
  refine ⟨Polynomial.X + 1, ?_⟩
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    simpa only [map_ofNat, Nat.cast_ofNat, map_zero] using
      congrArg Polynomial.C (CharP.cast_eq_zero (ZMod 2) 2)
  calc
    (Polynomial.X : (ZMod 2)[X]) ^ 2 + 1
      = (Polynomial.X + 1) * (Polynomial.X + 1) - 2 * Polynomial.X := by ring
    _ = (Polynomial.X + 1) * (Polynomial.X + 1) := by rw [h2, zero_mul, sub_zero]

/-- For every odd integer `n ≥ 3`, there exists a `(2 ^ n - 3) × (2 ^ n - 1)` nullspace
matrix over `ZMod 2`. -/
theorem fact_one {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    Combinatorics.LightsOut.ExistsNullspaceMatrix (2 ^ n - 3) (2 ^ n - 1) := by
  have h8 : 8 ≤ 2 ^ n := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hm : 1 ≤ 2 ^ n - 3 := by omega
  have hk : 1 ≤ 2 ^ n - 1 := by omega
  rw [theorem_one hm hk]
  have hm1 : (2 ^ n - 3) + 1 = 2 ^ n - 2 := by omega
  have hk1 : (2 ^ n - 1) + 1 = 2 ^ n := by omega
  rw [hm1, hk1]
  have hdvd1 : (Polynomial.X + 1 : (ZMod 2)[X]) ∣
      (Polynomial.fibonacciPoly (ZMod 2) (2 ^ n)).comp (Polynomial.X + 1) :=
    X_add_one_dvd_fibonacciPoly_two_pow_comp (by omega : 1 ≤ n)
  have hdvd2 : (Polynomial.X + 1 : (ZMod 2)[X]) ∣
      Polynomial.fibonacciPoly (ZMod 2) (2 ^ n - 2) :=
    X_add_one_dvd_fibonacciPoly_three.trans
      (Polynomial.fibonacciPoly_dvd_of_dvd (ZMod 2)
        (three_dvd_two_pow_sub_two_of_odd (by omega : 1 ≤ n) hodd))
  have hdvd_gcd : (Polynomial.X + 1 : (ZMod 2)[X]) ∣
      EuclideanDomain.gcd
        ((Polynomial.fibonacciPoly (ZMod 2) (2 ^ n)).comp (Polynomial.X + 1))
        (Polynomial.fibonacciPoly (ZMod 2) (2 ^ n - 2)) :=
    EuclideanDomain.dvd_gcd hdvd1 hdvd2
  intro hgcd
  rw [hgcd] at hdvd_gcd
  have hdeg : (Polynomial.X + 1 : (ZMod 2)[X]).natDegree ≤ (1 : (ZMod 2)[X]).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd_gcd one_ne_zero
  have hdegX1 : (Polynomial.X + 1 : (ZMod 2)[X]).natDegree = 1 := by
    simpa only [map_one] using Polynomial.natDegree_X_add_C (1 : ZMod 2)
  rw [hdegX1, Polynomial.natDegree_one] at hdeg
  omega

private lemma fib_mod_two (k : ℕ) :
    Nat.fib k % 2 = if k % 3 = 0 then 0 else 1 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | _ | k
    · rfl
    · rfl
    · rfl
    · have h1 := ih k (by omega)
      rw [Nat.fib_add_two, Nat.fib_add_two]
      have hmod3 : (k + 3) % 3 = k % 3 := by omega
      rw [hmod3]
      omega

private lemma two_pow_two_mul_mod_three (t : ℕ) : (2 ^ (2 * t)) % 3 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow_add]
    omega

private lemma natCast_zmod2_eq_one_of_mod_two_eq_one {m : ℕ} (hm : m % 2 = 1) :
    (m : ZMod 2) = 1 := by
  rw [← Nat.div_add_mod m 2, hm]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_mul, zero_add]

/-- For every even integer `n > 2`, no `(2 ^ n - 3) × (2 ^ n - 1)` nullspace matrix exists
over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_two_pow_sub_three_even {n : ℕ} (hn : 2 < n) (heven : Even n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (2 ^ n - 3) (2 ^ n - 1) := by
  obtain ⟨t, rfl⟩ := heven
  have h16 : 16 ≤ 2 ^ (t + t) := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ t + t)
  have hm : 1 ≤ 2 ^ (t + t) - 3 := by omega
  have hk : 1 ≤ 2 ^ (t + t) - 1 := by omega
  rw [theorem_one hm hk, not_not]
  have hm1 : (2 ^ (t + t) - 3) + 1 = 2 ^ (t + t) - 2 := by omega
  have hk1 : (2 ^ (t + t) - 1) + 1 = 2 ^ (t + t) := by omega
  rw [hm1, hk1]
  set g : (ZMod 2)[X] := Polynomial.fibonacciPoly (ZMod 2) (2 ^ (t + t) - 2)
  have hmod3 : (2 ^ (t + t) - 2) % 3 = 2 := by
    have hpow : (2 ^ (2 * t)) % 3 = 1 := two_pow_two_mul_mod_three t
    have hpow_eq : 2 ^ (t + t) = 2 ^ (2 * t) := by rw [two_mul]
    rw [hpow_eq] at h16 ⊢
    omega
  have hfib_mod : Nat.fib (2 ^ (t + t) - 2) % 2 = 1 := by
    rw [fib_mod_two, hmod3]
    decide
  have heval1 : g.eval 1 = 1 := by
    rw [Polynomial.eval_one_fibonacciPoly]
    exact natCast_zmod2_eq_one_of_mod_two_eq_one hfib_mod
  have hroot : (g - 1).IsRoot 1 := by
    simp [heval1]
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hX1_sub : (Polynomial.X - Polynomial.C (1 : ZMod 2)) = Polynomial.X + 1 := by
    rw [map_one, sub_eq_add_neg, CharTwo.neg_eq]
  rw [hX1_sub] at hq
  have hcop1 : IsCoprime (Polynomial.X + 1 : (ZMod 2)[X]) g := by
    refine ⟨-q, 1, ?_⟩
    calc
      (-q) * (Polynomial.X + 1) + 1 * g
        = g - (Polynomial.X + 1) * q := by ring
      _ = g - (g - 1) := by rw [← hq]
      _ = 1 := by ring
  have hcop_pow : IsCoprime ((Polynomial.X + 1 : (ZMod 2)[X]) ^ (2 ^ (t + t) - 1)) g :=
    hcop1.pow_left
  have hcomp :
      (Polynomial.fibonacciPoly (ZMod 2) (2 ^ (t + t))).comp (Polynomial.X + 1) =
        (Polynomial.X + 1 : (ZMod 2)[X]) ^ (2 ^ (t + t) - 1) := by
    rw [Polynomial.fibonacciPoly_two_pow_charTwo (ZMod 2) (by omega : 1 ≤ t + t),
      Polynomial.pow_comp, Polynomial.X_comp]
  rw [hcomp]
  set d := EuclideanDomain.gcd ((Polynomial.X + 1 : (ZMod 2)[X]) ^ (2 ^ (t + t) - 1)) g
  obtain ⟨a, b, hab⟩ := hcop_pow
  have hdvd1 : d ∣ 1 := by
    rw [← hab]
    exact dvd_add
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) a)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) b)
  have hd_unit : IsUnit d := isUnit_of_dvd_one hdvd1
  obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp hd_unit
  have hc1 : c = 1 := by
    fin_cases c
    · exact absurd hc_unit not_isUnit_zero
    · rfl
  rw [← hc_eq, hc1, Polynomial.C_1]

end GcdAndExponentialFamilies

section ReflectionAndTableTwo

/-- If `n + 1 ∣ k + 1` and there exists an `n × n` nullspace matrix over `ZMod 2`, then there
exists a `k × k` nullspace matrix over `ZMod 2`. (In particular, existence of an `n × n`
nullspace matrix automatically forces `1 ≤ n`, and `n + 1 ∣ k + 1` forces `1 ≤ k`.) -/
theorem proposition_one {n k : ℕ} (hdvd : n + 1 ∣ k + 1)
    (h : Combinatorics.LightsOut.ExistsNullspaceMatrix n n) :
    Combinatorics.LightsOut.ExistsNullspaceMatrix k k := by
  obtain ⟨q, hq⟩ := hdvd
  have hq1 : 1 ≤ q := by
    by_contra hq0
    have hq_zero : q = 0 := by omega
    rw [hq_zero, mul_zero] at hq
    omega
  have hdim : q * (n + 1) - 1 = k := by
    have hmul : q * (n + 1) = k + 1 := by rw [mul_comm, hq]
    omega
  simpa only [hdim] using
    Combinatorics.LightsOut.existsNullspaceMatrix_mul_of_existsNullspaceMatrix h hq1 hq1

/-- Concrete `9 × 9` binary nullspace matrix over `ZMod 2` obtained by `2 × 2` reflection
tiling of `tableOneMatrix`. -/
@[expose, nolint defsWithUnderscore] def tableTwoMatrix : Matrix (Fin 9) (Fin 9) (ZMod 2) :=
  Matrix.of
    ![![1, 0, 0, 0, 0, 0, 0, 0, 1],
      ![1, 1, 0, 0, 0, 0, 0, 1, 1],
      ![1, 0, 1, 0, 0, 0, 1, 0, 1],
      ![0, 1, 1, 1, 0, 1, 1, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 1, 1, 0, 1, 1, 1, 0],
      ![1, 0, 1, 0, 0, 0, 1, 0, 1],
      ![1, 1, 0, 0, 0, 0, 0, 1, 1],
      ![1, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- Definitional unfolding of `tableTwoMatrix`. -/
lemma tableTwoMatrix_def :
    tableTwoMatrix =
      Matrix.of
        ![![1, 0, 0, 0, 0, 0, 0, 0, 1],
          ![1, 1, 0, 0, 0, 0, 0, 1, 1],
          ![1, 0, 1, 0, 0, 0, 1, 0, 1],
          ![0, 1, 1, 1, 0, 1, 1, 1, 0],
          ![0, 0, 0, 0, 0, 0, 0, 0, 0],
          ![0, 1, 1, 1, 0, 1, 1, 1, 0],
          ![1, 0, 1, 0, 0, 0, 1, 0, 1],
          ![1, 1, 0, 0, 0, 0, 0, 1, 1],
          ![1, 0, 0, 0, 0, 0, 0, 0, 1]] :=
  rfl

/-- Entrywise evaluation of `tableTwoMatrix`. -/
@[simp, grind =]
lemma tableTwoMatrix_apply (i j : Fin 9) :
    tableTwoMatrix i j =
      ![![1, 0, 0, 0, 0, 0, 0, 0, 1],
        ![1, 1, 0, 0, 0, 0, 0, 1, 1],
        ![1, 0, 1, 0, 0, 0, 1, 0, 1],
        ![0, 1, 1, 1, 0, 1, 1, 1, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 1, 1, 1, 0, 1, 1, 1, 0],
        ![1, 0, 1, 0, 0, 0, 1, 0, 1],
        ![1, 1, 0, 0, 0, 0, 0, 1, 1],
        ![1, 0, 0, 0, 0, 0, 0, 0, 1]] i j :=
  rfl

/-- `tableTwoMatrix` coincides with the `2 × 2` reflection tiling
`Combinatorics.LightsOut.reflectTile tableOneMatrix 2 2`. -/
theorem tableTwoMatrix_eq_reflectTile :
    tableTwoMatrix = Combinatorics.LightsOut.reflectTile tableOneMatrix 2 2 := by
  ext i j
  rw [Combinatorics.LightsOut.reflectTile_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- `tableTwoMatrix` is a `9 × 9` nullspace matrix over `ZMod 2`. -/
theorem isNullspaceMatrix_tableTwoMatrix :
    Combinatorics.LightsOut.IsNullspaceMatrix tableTwoMatrix := by
  rw [tableTwoMatrix_eq_reflectTile]
  exact isNullspaceMatrix_tableOneMatrix.reflectTile (by decide) (by decide)

end ReflectionAndTableTwo

end Papers.arxiv_2610_31475
