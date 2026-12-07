module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Demmel, Greg Henry, Igor Kozachenko,
   Julien Langou, Xiaoye Sherry Li, Jason Riedy, Jackson Vanover, "How to grade the accuracy of
   the BLAS", arXiv:2609.12307 (v1), https://arxiv.org/abs/2609.12307. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12307.Grading
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# TRSM/GEMM Grade Equivalence and BLAS-3 Reductions

Formalization of Sections 6 and 7 of Demmel et al., "How to grade the accuracy of the BLAS"
(`arXiv:2609.12307v1`), proved under standard Lean axioms.

## Main declarations

- **TRSM grades & strict hierarchy**: `trsmResidual`, `IsTrsmGradeA`, `IsTrsmGradeB`,
  `IsTrsmGradeC`, implications, `exists_trsm_gradeB_not_gradeA`, `exists_trsm_gradeC_not_gradeB`.
- **TRSM tests & GEMM-to-TRSM**: `trsm_embeds_gemm`, `trsm_test1_exact_zero`,
  `trsm_test1_gradeA_zero`, `recUpperTrsm`, `trsm_split_residual_eq`,
  `isTrsmGrade{A,B,C}_recUpperTrsm`.
- **TRSM-to-GEMM & Section 6.2.2 errata**: `trsmToGemmMat`, `trsmToGemmRhs`, `trsmToGemmSol`,
  `trsmToGemm{A,B,C}`, repaired `isGemmGrade{A,B,C}_trsmToGemm{A,B,C}`, and counterexamples
  `exists_trsmToGemm{C,B,A}_literal_bound_fails`.
- **Other BLAS-3**: `lowerTriMask`, `upperTriMask`, `symmetrizeLower`, `trmm`, `gemmtr`,
  `syrk`, `syr2k`, and `Grade A/B/C` error bounds.

## Source correspondence

`main_v3_long-version.tex` (`arXiv:2609.12307v1`): Table 1 and
Sections 6 (`\label{sec:trsm-residual-gemm}`), 6.1, 6.2.1 (`\label{sec:gemm-to-trsm}`),
6.2.2 (`\label{sec:trsm-grade-to-gemm}`), and 7 (`\label{sec:otherBLAS}`).

## Formalization notes

Section 6.2.2 (`arXiv:2609.12307v1`): literal Grade `C`/`B`/`A` bounds omit factors from `\hat{X}_1`
inside `\|\hat{X}\|`, `\colmax(|\hat{X}|)`, and `|\hat{X}_1| + |A||B|`
(refuted by `exists_trsmToGemm{C,B,A}_literal_bound_fails`).
-/

public section

namespace Papers.arxiv_2609_12307

section PrivateHelpers

private theorem fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp
private theorem rowmax_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    rowmax M i = max (M i 0) (M i 1) := le_antisymm
  (rowmax_le_iff.mpr fun j ↦ by rcases fin_two_cases j with rfl | rfl <;> simp)
  (max_le (le_rowmax M i 0) (le_rowmax M i 1))
private theorem colmax_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) :
    colmax M j = max (M 0 j) (M 1 j) := le_antisymm
  (colmax_le_iff.mpr fun i ↦ by rcases fin_two_cases i with rfl | rfl <;> simp)
  (max_le (le_colmax M 0 j) (le_colmax M 1 j))
private theorem entryAbs_mul_nonneg {I J K : Type*} [Fintype J]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (i : I) (k : K) :
    0 ≤ (Matrix.entryAbs A * Matrix.entryAbs B) i k := by
  rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (Matrix.entryAbs_nonneg A i j) (Matrix.entryAbs_nonneg B j k)
private theorem abs_one_matrix_le {n : ℕ} (i j : Fin n) :
    |(1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1 := by
  by_cases h : i = j
  · subst h; rw [Matrix.one_apply_eq, abs_one]
  · rw [Matrix.one_apply_ne h, abs_zero]; exact zero_le_one
private theorem div_one_sub_le {M C g eps : ℝ} (hge : g * eps < 1)
    (hM : M ≤ g * eps * (C + M)) : M ≤ C * g / (1 - g * eps) * eps := by
  have hpos : 0 < 1 - g * eps := by linarith
  calc M ≤ (C * g * eps) / (1 - g * eps) := (le_div_iff₀ hpos).mpr (by linarith)
    _ = C * g / (1 - g * eps) * eps := by ring
end PrivateHelpers

/-! ### Section 6: TRSM residual, grades, and strict hierarchy -/

section TrsmGrades

variable {I J : Type*}

/-- TRSM residual matrix `B - T * Xhat`. -/
def trsmResidual [Fintype I] (T : Matrix I I ℝ) (B Xhat : Matrix I J ℝ) : Matrix I J ℝ :=
  B - T * Xhat
/-- Definitional expansion of `trsmResidual`. -/
theorem trsmResidual_def [Fintype I] (T : Matrix I I ℝ) (B Xhat : Matrix I J ℝ) :
    trsmResidual T B Xhat = B - T * Xhat := by rfl
/-- Entrywise expansion of `trsmResidual`. -/
@[simp, grind =] theorem trsmResidual_apply [Fintype I] (T : Matrix I I ℝ)
    (B Xhat : Matrix I J ℝ) (i : I) (j : J) : trsmResidual T B Xhat i j = B i j - (T * Xhat) i j :=
  by rfl
/-- Grade A accuracy condition for TRSM: entrywise residual `≤ g * eps * (|T| * |Xhat|)`. -/
def IsTrsmGradeA [Fintype I] (g eps : ℝ) (T : Matrix I I ℝ) (B Xhat : Matrix I J ℝ) : Prop :=
  ∀ i j, |trsmResidual T B Xhat i j| ≤ g * eps * (Matrix.entryAbs T * Matrix.entryAbs Xhat) i j
/-- Definitional expansion of `IsTrsmGradeA`. -/
theorem isTrsmGradeA_def [Fintype I] (g eps : ℝ) (T : Matrix I I ℝ) (B Xhat : Matrix I J ℝ) :
    IsTrsmGradeA g eps T B Xhat = (∀ i j, |trsmResidual T B Xhat i j| ≤
      g * eps * (Matrix.entryAbs T * Matrix.entryAbs Xhat) i j) := by rfl
/-- Characterization of `IsTrsmGradeA`. -/
@[simp, grind =] theorem isTrsmGradeA_iff [Fintype I] (g eps : ℝ) (T : Matrix I I ℝ)
    (B Xhat : Matrix I J ℝ) : IsTrsmGradeA g eps T B Xhat ↔ ∀ i j, |trsmResidual T B Xhat i j| ≤
      g * eps * (Matrix.entryAbs T * Matrix.entryAbs Xhat) i j := by rfl
/-- Grade B accuracy: entrywise residual `≤ g * eps * rowmax |T| * colmax |Xhat|`. -/
def IsTrsmGradeB [Fintype I] [Nonempty I] (g eps : ℝ) (T : Matrix I I ℝ)
    (B Xhat : Matrix I J ℝ) : Prop :=
  ∀ i j, |trsmResidual T B Xhat i j| ≤
    g * eps * (rowmax (Matrix.entryAbs T) i * colmax (Matrix.entryAbs Xhat) j)
/-- Definitional expansion of `IsTrsmGradeB`. -/
theorem isTrsmGradeB_def [Fintype I] [Nonempty I] (g eps : ℝ) (T : Matrix I I ℝ)
    (B Xhat : Matrix I J ℝ) : IsTrsmGradeB g eps T B Xhat = (∀ i j, |trsmResidual T B Xhat i j| ≤
      g * eps * (rowmax (Matrix.entryAbs T) i * colmax (Matrix.entryAbs Xhat) j)) := by rfl
/-- Characterization of `IsTrsmGradeB`. -/
@[simp, grind =] theorem isTrsmGradeB_iff [Fintype I] [Nonempty I] (g eps : ℝ) (T : Matrix I I ℝ)
    (B Xhat : Matrix I J ℝ) : IsTrsmGradeB g eps T B Xhat ↔ ∀ i j, |trsmResidual T B Xhat i j| ≤
      g * eps * (rowmax (Matrix.entryAbs T) i * colmax (Matrix.entryAbs Xhat) j) := by rfl
/-- Grade C accuracy: max-norm residual `≤ g * eps * maxNorm T * maxNorm Xhat`. -/
def IsTrsmGradeC [Fintype I] [Fintype J] (g eps : ℝ) (T : Matrix I I ℝ)
    (B Xhat : Matrix I J ℝ) : Prop :=
  Matrix.maxNorm (trsmResidual T B Xhat) ≤ g * eps * (Matrix.maxNorm T * Matrix.maxNorm Xhat)
/-- Definitional expansion of `IsTrsmGradeC`. -/
theorem isTrsmGradeC_def [Fintype I] [Fintype J] (g eps : ℝ) (T : Matrix I I ℝ)
    (B Xhat : Matrix I J ℝ) : IsTrsmGradeC g eps T B Xhat =
      (Matrix.maxNorm (trsmResidual T B Xhat) ≤
        g * eps * (Matrix.maxNorm T * Matrix.maxNorm Xhat)) := by rfl
/-- Characterization of `IsTrsmGradeC`. -/
@[simp, grind =] theorem isTrsmGradeC_iff [Fintype I] [Fintype J] (g eps : ℝ) (T : Matrix I I ℝ)
    (B Xhat : Matrix I J ℝ) : IsTrsmGradeC g eps T B Xhat ↔ Matrix.maxNorm (trsmResidual T B Xhat) ≤
      g * eps * (Matrix.maxNorm T * Matrix.maxNorm Xhat) := by rfl
/-- Entrywise characterization of `IsTrsmGradeC` when `0 ≤ g` and `0 ≤ eps`. -/
theorem isTrsmGradeC_iff_forall [Fintype I] [Fintype J] {g eps : ℝ} (hg : 0 ≤ g) (heps : 0 ≤ eps)
    (T : Matrix I I ℝ) (B Xhat : Matrix I J ℝ) : IsTrsmGradeC g eps T B Xhat ↔
      ∀ i j, |trsmResidual T B Xhat i j| ≤ g * eps * (Matrix.maxNorm T * Matrix.maxNorm Xhat) :=
  Matrix.maxNorm_le_iff (mul_nonneg (mul_nonneg hg heps)
    (mul_nonneg (Matrix.maxNorm_nonneg T) (Matrix.maxNorm_nonneg Xhat)))
/-- Monotonicity of `IsTrsmGradeA` in the dimensional factor `g`. -/
theorem IsTrsmGradeA.mono [Fintype I] {g₁ g₂ eps : ℝ} {T : Matrix I I ℝ} {B Xhat : Matrix I J ℝ}
    (h : IsTrsmGradeA g₁ eps T B Xhat) (hg : g₁ ≤ g₂) (heps : 0 ≤ eps) :
    IsTrsmGradeA g₂ eps T B Xhat := fun i j ↦ (h i j).trans
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg heps) (entryAbs_mul_nonneg T Xhat i j))
/-- Monotonicity of `IsTrsmGradeB` in the dimensional factor `g`. -/
theorem IsTrsmGradeB.mono [Fintype I] [Nonempty I] {g₁ g₂ eps : ℝ}
    {T : Matrix I I ℝ} {B Xhat : Matrix I J ℝ} (h : IsTrsmGradeB g₁ eps T B Xhat) (hg : g₁ ≤ g₂)
    (heps : 0 ≤ eps) : IsTrsmGradeB g₂ eps T B Xhat := fun i j ↦ (h i j).trans
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg heps)
    (mul_nonneg (rowmax_entryAbs_nonneg T i) (colmax_entryAbs_nonneg Xhat j)))
/-- Monotonicity of `IsTrsmGradeC` in the dimensional factor `g`. -/
theorem IsTrsmGradeC.mono [Fintype I] [Fintype J] {g₁ g₂ eps : ℝ}
    {T : Matrix I I ℝ} {B Xhat : Matrix I J ℝ} (h : IsTrsmGradeC g₁ eps T B Xhat) (hg : g₁ ≤ g₂)
    (heps : 0 ≤ eps) : IsTrsmGradeC g₂ eps T B Xhat := le_trans h
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg heps)
    (mul_nonneg (Matrix.maxNorm_nonneg T) (Matrix.maxNorm_nonneg Xhat)))
/-- TRSM Grade `A` implies TRSM Grade `B` up to the matrix dimension `Fintype.card I`. -/
theorem IsTrsmGradeA.isTrsmGradeB [Fintype I] [Nonempty I]
    {g eps : ℝ} {T : Matrix I I ℝ} {B Xhat : Matrix I J ℝ}
    (hA : IsTrsmGradeA g eps T B Xhat) (hg : 0 ≤ g) (heps : 0 ≤ eps) :
    IsTrsmGradeB ((Fintype.card I : ℝ) * g) eps T B Xhat := fun i j ↦
  ((hA i j).trans (mul_le_mul_of_nonneg_left (entryAbs_mul_le_card_mul_rowmax_colmax T Xhat i j)
    (mul_nonneg hg heps))).trans_eq (by ring)
/-- TRSM Grade `B` implies TRSM Grade `C` with the same factor `g`. -/
theorem IsTrsmGradeB.isTrsmGradeC [Fintype I] [Fintype J] [Nonempty I]
    {g eps : ℝ} {T : Matrix I I ℝ} {B Xhat : Matrix I J ℝ}
    (hB : IsTrsmGradeB g eps T B Xhat) (hg : 0 ≤ g) (heps : 0 ≤ eps) :
    IsTrsmGradeC g eps T B Xhat := (isTrsmGradeC_iff_forall hg heps T B Xhat).mpr fun i j ↦
  (hB i j).trans (mul_le_mul_of_nonneg_left (rowmax_mul_colmax_le_maxNorm T Xhat i j)
    (mul_nonneg hg heps))
/-- TRSM Grade `A` implies TRSM Grade `C` up to the matrix dimension `Fintype.card I`. -/
theorem IsTrsmGradeA.isTrsmGradeC [Fintype I] [Fintype J]
    {g eps : ℝ} {T : Matrix I I ℝ} {B Xhat : Matrix I J ℝ}
    (hA : IsTrsmGradeA g eps T B Xhat) (hg : 0 ≤ g) (heps : 0 ≤ eps) :
    IsTrsmGradeC ((Fintype.card I : ℝ) * g) eps T B Xhat := by
  rw [isTrsmGradeC_iff_forall (mul_nonneg (Nat.cast_nonneg _) hg) heps]; intro i j
  have hTX : (Matrix.entryAbs T * Matrix.entryAbs Xhat) i j ≤
      (Fintype.card I : ℝ) * (Matrix.maxNorm T * Matrix.maxNorm Xhat) := by
    rw [Matrix.mul_apply]
    calc ∑ k : I, Matrix.entryAbs T i k * Matrix.entryAbs Xhat k j
        ≤ ∑ _k : I, Matrix.maxNorm T * Matrix.maxNorm Xhat := Finset.sum_le_sum fun k _ ↦ by
            rw [Matrix.entryAbs_apply, Matrix.entryAbs_apply]
            exact mul_le_mul (Matrix.abs_apply_le_maxNorm T i k)
              (Matrix.abs_apply_le_maxNorm Xhat k j) (abs_nonneg _) (Matrix.maxNorm_nonneg T)
      _ = (Fintype.card I : ℝ) * (Matrix.maxNorm T * Matrix.maxNorm Xhat) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ((hA i j).trans (mul_le_mul_of_nonneg_left hTX (mul_nonneg hg heps))).trans_eq (by ring)

/-- Strict separation witness on `Fin 2` with invertible triangular `T`: TRSM Grade `B` does
not imply TRSM Grade `A` for any `g : ℝ`. -/
theorem exists_trsm_gradeB_not_gradeA (eps : ℝ) (heps : 0 < eps) :
    ∃ T B Xhat : Matrix (Fin 2) (Fin 2) ℝ, T.IsUpperTriangular ∧ T.IsLowerTriangular ∧
      (∀ i, T i i ≠ 0) ∧ IsTrsmGradeB 1 eps T B Xhat ∧ ∀ g : ℝ, ¬ IsTrsmGradeA g eps T B Xhat := by
  let T : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Xhat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then eps else if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨T, B, Xhat, fun _ _ h ↦ Matrix.one_apply_ne h.ne',
    fun _ _ h ↦ Matrix.one_apply_ne (OrderDual.toDual_lt_toDual.mp h).ne, fun i ↦ by simp [T],
    fun i j ↦ ?_, fun g hA ↦ ?_⟩
  · rw [trsmResidual_apply, show T * Xhat = Xhat from Matrix.one_mul Xhat]
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
    · rw [rowmax_fin_two, colmax_fin_two]; simp [T, B, Xhat, abs_of_pos heps]
    all_goals
      simp only [B, Xhat, Matrix.of_apply, Fin.isValue]; norm_num
      exact mul_nonneg heps.le
        (mul_nonneg (rowmax_entryAbs_nonneg _ _) (colmax_entryAbs_nonneg _ _))
  · have h00 := hA 0 0
    have habs : (Matrix.entryAbs T * Matrix.entryAbs Xhat) 0 0 = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [T, Xhat]
    rw [trsmResidual_apply, show T * Xhat = Xhat from Matrix.one_mul Xhat, habs, mul_zero,
      show B 0 0 - Xhat 0 0 = eps by simp [B, Xhat], abs_of_pos heps] at h00; linarith

/-- Strict separation witness on `Fin 2` with invertible triangular `T`: TRSM Grade `C` does
not imply TRSM Grade `B` for any `g : ℝ`. -/
theorem exists_trsm_gradeC_not_gradeB (eps : ℝ) (heps : 0 < eps) :
    ∃ T B Xhat : Matrix (Fin 2) (Fin 2) ℝ, T.IsUpperTriangular ∧ T.IsLowerTriangular ∧
      (∀ i, T i i ≠ 0) ∧ IsTrsmGradeC 1 eps T B Xhat ∧ ∀ g : ℝ, ¬ IsTrsmGradeB g eps T B Xhat := by
  let T : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Xhat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then eps else if i = 1 ∧ j = 1 then 1 else 0
  refine ⟨T, B, Xhat, fun _ _ h ↦ Matrix.one_apply_ne h.ne',
    fun _ _ h ↦ Matrix.one_apply_ne (OrderDual.toDual_lt_toDual.mp h).ne, fun i ↦ by simp [T],
    ?_, fun g hB ↦ ?_⟩
  · rw [isTrsmGradeC_iff]
    have hErr : Matrix.maxNorm (trsmResidual T B Xhat) ≤ eps := (Matrix.maxNorm_le_iff heps.le).mpr
      fun i j ↦ by
        rw [trsmResidual_apply, show T * Xhat = Xhat from Matrix.one_mul Xhat]
        rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
          simp [B, Xhat, abs_of_pos heps, heps.le]
    have hT1 : 1 ≤ Matrix.maxNorm T := by simpa [T] using Matrix.abs_apply_le_maxNorm T 0 0
    have hX1 : 1 ≤ Matrix.maxNorm Xhat := by simpa [Xhat] using Matrix.abs_apply_le_maxNorm Xhat 1 1
    calc _ ≤ eps := hErr
      _ = 1 * eps * (1 * 1) := by ring
      _ ≤ _ := by gcongr
  · have h00 := hB 0 0
    have hc : colmax (Matrix.entryAbs Xhat) 0 = 0 := by rw [colmax_fin_two]; simp [Xhat]
    rw [trsmResidual_apply, show T * Xhat = Xhat from Matrix.one_mul Xhat, hc, mul_zero, mul_zero,
      show B 0 0 - Xhat 0 0 = eps by simp [B, Xhat], abs_of_pos heps] at h00; linarith

end TrsmGrades

/-! ### Section 6.1: TRSM tests (GEMM embedding and structural zeros) -/

section TrsmTests

private theorem fromBlocks_mul_elim {I J K : Type*} [Fintype I] [Fintype J]
    (P : Matrix I I ℝ) (Q : Matrix I J ℝ) (R : Matrix J I ℝ) (S : Matrix J J ℝ)
    (U : Matrix I K ℝ) (V : Matrix J K ℝ) : Matrix.fromBlocks P Q R S * Matrix.of (Sum.elim U V) =
      Matrix.of (Sum.elim (P * U + Q * V) (R * U + S * V)) := by
  ext x k; rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply]
  rcases x with i | j <;> simp only [Sum.elim, Matrix.add_apply, Matrix.mul_apply] <;> rfl
/-- Embedding GEMM inside an upper-triangular block TRSM (`[[1, -A], [0, 1]] * [Chat; B]`). -/
theorem trsm_embeds_gemm {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (Chat : Matrix I K ℝ) :
    let T : Matrix (I ⊕ J) (I ⊕ J) ℝ := Matrix.fromBlocks 1 (-A) 0 1
    let rhs : Matrix (I ⊕ J) K ℝ := Matrix.of (Sum.elim (0 : Matrix I K ℝ) B)
    let Xhat : Matrix (I ⊕ J) K ℝ := Matrix.of (Sum.elim Chat B)
    T * Xhat = Matrix.of (Sum.elim (Chat - A * B) B) ∧
      trsmResidual T rhs Xhat = Matrix.of (Sum.elim (-gemmError A B Chat) 0) := by
  intro T rhs Xhat
  have hmul : T * Xhat = Matrix.of (Sum.elim (Chat - A * B) B) := by
    rw [show T = Matrix.fromBlocks 1 (-A) 0 1 from rfl,
      show Xhat = Matrix.of (Sum.elim Chat B) from rfl, fromBlocks_mul_elim]
    simp only [Matrix.one_mul, Matrix.neg_mul, Matrix.zero_mul, zero_add, ← sub_eq_add_neg]
  refine ⟨hmul, ?_⟩; ext x k; rw [trsmResidual_apply, hmul]; rcases x with i | j
  · change 0 - (Chat - A * B) i k = (-gemmError A B Chat) i k
    rw [Matrix.sub_apply, Matrix.neg_apply, gemmError_apply]; ring
  · change B j k - B j k = 0; ring
/-- Structural-zero preservation for Grade `A` TRSM: for lower-triangular invertible `L`,
if `B[I_j, j] = 0` and `L[I_j, I_jᶜ] = 0`, any Grade `A` solution with `g * eps < 1` vanishes
on `I_j × {j}`. -/
theorem trsm_test1_gradeA_zero {n : ℕ} {J : Type*}
    (L : Matrix (Fin n) (Fin n) ℝ) (B Xhat : Matrix (Fin n) J ℝ)
    (hLtri : L.IsLowerTriangular) (hLdiag : ∀ i, L i i ≠ 0) (j : J) (I_j : Finset (Fin n))
    (hB : ∀ i ∈ I_j, B i j = 0) (hL : ∀ i ∈ I_j, ∀ k ∉ I_j, L i k = 0)
    {g eps : ℝ} (hge : g * eps < 1) (hA : IsTrsmGradeA g eps L B Xhat) :
    ∀ i ∈ I_j, Xhat i j = 0 := fun i hi ↦ by
  have hstrong : ∀ m : ℕ, ∀ i : Fin n, i.val = m → i ∈ I_j → Xhat i j = 0 := by
    intro m; induction m using Nat.strong_induction_on with | ind m ih =>
      intro i rfl hi_mem
      have htz : ∀ k : Fin n, k ≠ i → L i k * Xhat k j = 0 := fun k hki ↦ by
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · by_cases hk : k ∈ I_j
          · rw [ih k.val hlt k rfl hk, mul_zero]
          · rw [hL i hi_mem k hk, zero_mul]
        · rw [hLtri (OrderDual.toDual_lt_toDual.mpr hgt), zero_mul]
      have hmul : (L * Xhat) i j = L i i * Xhat i j := by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_single i (fun k _ h ↦ htz k h)
          (fun h ↦ absurd (Finset.mem_univ i) h)
      have habs : (Matrix.entryAbs L * Matrix.entryAbs Xhat) i j = |L i i| * |Xhat i j| := by
        rw [Matrix.mul_apply]; trans Matrix.entryAbs L i i * Matrix.entryAbs Xhat i j
        · exact Finset.sum_eq_single i (fun k _ hki ↦ by
            rw [Matrix.entryAbs_apply, Matrix.entryAbs_apply, ← abs_mul, htz k hki, abs_zero])
            (fun h ↦ absurd (Finset.mem_univ i) h)
        · rw [Matrix.entryAbs_apply, Matrix.entryAbs_apply]
      have hiA := hA i j
      rw [trsmResidual_apply, hB i hi_mem, hmul, zero_sub, abs_neg, abs_mul, habs] at hiA
      have hle : |Xhat i j| ≤ g * eps * |Xhat i j| := le_of_mul_le_mul_left
        (by linarith : |L i i| * |Xhat i j| ≤ |L i i| * (g * eps * |Xhat i j|))
        (abs_pos.mpr (hLdiag i))
      exact abs_nonpos_iff.mp (by nlinarith [abs_nonneg (Xhat i j)])
  exact hstrong i.val i rfl hi
/-- Exact structural-zero criterion: any exact solution `L * X = B` vanishes on `I_j × {j}` under
the sparsity pattern of `trsm_test1_gradeA_zero`. -/
theorem trsm_test1_exact_zero {n : ℕ} {J : Type*}
    (L : Matrix (Fin n) (Fin n) ℝ) (B X : Matrix (Fin n) J ℝ)
    (hLtri : L.IsLowerTriangular) (hLdiag : ∀ i, L i i ≠ 0) (j : J) (I_j : Finset (Fin n))
    (hB : ∀ i ∈ I_j, B i j = 0) (hL : ∀ i ∈ I_j, ∀ k ∉ I_j, L i k = 0) (hsol : L * X = B) :
    ∀ i ∈ I_j, X i j = 0 :=
  trsm_test1_gradeA_zero L B X hLtri hLdiag j I_j hB hL (g := 0) (eps := 0) (by norm_num)
    fun i j ↦ by rw [trsmResidual_apply, congrFun (congrFun hsol i) j, sub_self, abs_zero]; norm_num
end TrsmTests
/-! ### Section 6.2.1: GEMM to TRSM reduction -/
section GemmToTrsm
private def splitEquiv (n₁ n₂ n : ℕ) (h : n₁ + n₂ = n) : Fin n₁ ⊕ Fin n₂ ≃ Fin n :=
  finSumFinEquiv.trans (finCongr h)
private theorem splitEquiv_lt_inl_inl {n₁ n₂ n : ℕ} (h : n₁ + n₂ = n) {i j : Fin n₁} :
    splitEquiv n₁ n₂ n h (Sum.inl i) < splitEquiv n₁ n₂ n h (Sum.inl j) ↔ i < j := by
  simp only [splitEquiv, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
    Fin.lt_def, Fin.val_cast, Fin.val_castAdd]
private theorem splitEquiv_lt_inr_inr {n₁ n₂ n : ℕ} (h : n₁ + n₂ = n) {i j : Fin n₂} :
    splitEquiv n₁ n₂ n h (Sum.inr i) < splitEquiv n₁ n₂ n h (Sum.inr j) ↔ i < j := by
  simp only [splitEquiv, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
    Fin.lt_def, Fin.val_cast, Fin.val_natAdd, Nat.add_lt_add_iff_left]
private theorem splitEquiv_lt_inl_inr {n₁ n₂ n : ℕ} (h : n₁ + n₂ = n) (i : Fin n₁) (j : Fin n₂) :
    splitEquiv n₁ n₂ n h (Sum.inl i) < splitEquiv n₁ n₂ n h (Sum.inr j) := by
  simp only [splitEquiv, Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    finCongr_apply, Fin.lt_def, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]; omega
/-- Single-split residual identity for an upper-triangular `2 × 2` block system
`[[U₁₁, U₁₂], [0, U₂₂]] * [Xhat₁; Xhat₂] ≈ [B₁; B₂]`. -/
theorem trsm_split_residual_eq {I₁ I₂ J : Type*} [Fintype I₁] [Fintype I₂]
    (U₁₁ : Matrix I₁ I₁ ℝ) (U₁₂ : Matrix I₁ I₂ ℝ) (U₂₂ : Matrix I₂ I₂ ℝ)
    (B₁ Z Xhat₁ : Matrix I₁ J ℝ) (B₂ Xhat₂ : Matrix I₂ J ℝ) (P δ : Matrix I₁ J ℝ)
    (hZ : ∀ i j, Z i j = (B₁ i j - P i j) * (1 + δ i j)) (hδ : ∀ i j, 1 + δ i j ≠ 0) :
    let T : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) ℝ := Matrix.fromBlocks U₁₁ U₁₂ 0 U₂₂
    let B : Matrix (I₁ ⊕ I₂) J ℝ := Matrix.of (Sum.elim B₁ B₂)
    let Xhat : Matrix (I₁ ⊕ I₂) J ℝ := Matrix.of (Sum.elim Xhat₁ Xhat₂)
    (∀ i j, trsmResidual T B Xhat (Sum.inl i) j =
      trsmResidual U₁₁ Z Xhat₁ i j / (1 + δ i j) -
        (δ i j / (1 + δ i j)) * (U₁₁ * Xhat₁) i j + gemmError U₁₂ Xhat₂ P i j) ∧
    (∀ i j, trsmResidual T B Xhat (Sum.inr i) j = trsmResidual U₂₂ B₂ Xhat₂ i j) := by
  intro T B Xhat
  have hmul : T * Xhat = Matrix.of (Sum.elim (U₁₁ * Xhat₁ + U₁₂ * Xhat₂) (U₂₂ * Xhat₂)) := by
    rw [show T = Matrix.fromBlocks U₁₁ U₁₂ 0 U₂₂ from rfl,
      show Xhat = Matrix.of (Sum.elim Xhat₁ Xhat₂) from rfl, fromBlocks_mul_elim]
    simp only [Matrix.zero_mul, zero_add]
  refine ⟨fun i j ↦ ?_, fun i j ↦ by rw [trsmResidual_apply, hmul]; rfl⟩
  rw [trsmResidual_apply, hmul, show B = Matrix.of (Sum.elim B₁ B₂) from rfl,
    Matrix.of_apply, Matrix.of_apply]
  dsimp only [Sum.elim]; rw [Matrix.add_apply, trsmResidual_apply, gemmError_apply, hZ i j]
  have hne := hδ i j; field_simp; ring
/-- Single-split residual magnitude bound derived from `trsm_split_residual_eq` when
`Z i j` rounds `B₁ i j - P i j` with unit roundoff `0 ≤ u ≤ 1 / 2`. -/
theorem trsm_split_residual_abs_le {I₁ I₂ J : Type*} [Fintype I₁] [Fintype I₂]
    (U₁₁ : Matrix I₁ I₁ ℝ) (U₁₂ : Matrix I₁ I₂ ℝ) (U₂₂ : Matrix I₂ I₂ ℝ)
    (B₁ Z Xhat₁ : Matrix I₁ J ℝ) (B₂ Xhat₂ : Matrix I₂ J ℝ) (P : Matrix I₁ J ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hu2 : u ≤ 1 / 2)
    (hZ : ∀ i j, FloatingPoint.IsFloatRound u (B₁ i j - P i j) (Z i j)) :
    let T : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) ℝ := Matrix.fromBlocks U₁₁ U₁₂ 0 U₂₂
    let B : Matrix (I₁ ⊕ I₂) J ℝ := Matrix.of (Sum.elim B₁ B₂)
    let Xhat : Matrix (I₁ ⊕ I₂) J ℝ := Matrix.of (Sum.elim Xhat₁ Xhat₂)
    ∀ i j, |trsmResidual T B Xhat (Sum.inl i) j| ≤
      2 * |trsmResidual U₁₁ Z Xhat₁ i j| + 2 * u * |(U₁₁ * Xhat₁) i j| +
        |gemmError U₁₂ Xhat₂ P i j| := by
  classical
  let δ : Matrix I₁ J ℝ := Matrix.of fun i j ↦
    Classical.choose ((FloatingPoint.isFloatRound_iff _ _ _).mp (hZ i j))
  have hδu : ∀ i j, |δ i j| ≤ u := fun i j ↦
    (Classical.choose_spec ((FloatingPoint.isFloatRound_iff _ _ _).mp (hZ i j))).1
  have hZeq : ∀ i j, Z i j = (B₁ i j - P i j) * (1 + δ i j) := fun i j ↦
    (Classical.choose_spec ((FloatingPoint.isFloatRound_iff _ _ _).mp (hZ i j))).2
  have h1δ : ∀ i j, 0 < 1 + δ i j := fun i j ↦ by linarith [(abs_le.mp (hδu i j)).1, hu2]
  obtain ⟨hsplit, _⟩ := trsm_split_residual_eq U₁₁ U₁₂ U₂₂ B₁ Z Xhat₁ B₂ Xhat₂ P δ hZeq
    (fun i j ↦ (h1δ i j).ne')
  intro T B Xhat i j; have hpos := h1δ i j
  have hge : (1 / 2 : ℝ) ≤ 1 + δ i j := by linarith [(abs_le.mp (hδu i j)).1, hu2]
  have hinv_le : (1 + δ i j)⁻¹ ≤ 2 := (inv_le_comm₀ hpos (by norm_num)).mpr (by linarith)
  have hdiv : |trsmResidual U₁₁ Z Xhat₁ i j / (1 + δ i j)| ≤
      2 * |trsmResidual U₁₁ Z Xhat₁ i j| := by
    rw [abs_div, abs_of_pos hpos, div_eq_mul_inv]
    nlinarith [abs_nonneg (trsmResidual U₁₁ Z Xhat₁ i j)]
  have hmul : |(δ i j / (1 + δ i j)) * (U₁₁ * Xhat₁) i j| ≤
      2 * u * |(U₁₁ * Xhat₁) i j| := by
    rw [abs_mul, abs_div, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).mpr (by nlinarith [hδu i j]))
      (abs_nonneg _)
  have hsub := abs_sub (trsmResidual U₁₁ Z Xhat₁ i j / (1 + δ i j))
    ((δ i j / (1 + δ i j)) * (U₁₁ * Xhat₁) i j)
  rw [hsplit i j]; exact (abs_add_le _ _).trans (by linarith)
/-- Recursive block upper-triangular TRSM implementation built from `gemm`, scalar division
`flDiv`, and matrix subtraction `flSubMat`. -/
noncomputable def recUpperTrsm
    (gemm : ∀ {a b c : ℕ}, Matrix (Fin a) (Fin b) ℝ → Matrix (Fin b) (Fin c) ℝ →
      Matrix (Fin a) (Fin c) ℝ) (flDiv : ℝ → ℝ → ℝ)
    (flSubMat : ∀ {a b : ℕ}, Matrix (Fin a) (Fin b) ℝ → Matrix (Fin a) (Fin b) ℝ →
      Matrix (Fin a) (Fin b) ℝ) :
    {n p : ℕ} → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ
  | 0, _, _, _ => 0
  | 1, _, U, B => Matrix.of fun _ j ↦ flDiv (B 0 j) (U 0 0)
  | n + 2, _, U, B =>
    let n₁ := (n + 2) / 2; let n₂ := (n + 2) - (n + 2) / 2
    let e := splitEquiv n₁ n₂ (n + 2) (Nat.add_sub_of_le (Nat.div_le_self (n + 2) 2))
    let U' := U.submatrix e e
    let B₁ : Matrix (Fin n₁) _ ℝ := Matrix.of fun i j ↦ B (e (Sum.inl i)) j
    let B₂ : Matrix (Fin n₂) _ ℝ := Matrix.of fun i j ↦ B (e (Sum.inr i)) j
    let Xhat₂ := recUpperTrsm gemm flDiv flSubMat U'.toBlocks₂₂ B₂
    let Z := flSubMat B₁ (gemm U'.toBlocks₁₂ Xhat₂)
    let Xhat₁ := recUpperTrsm gemm flDiv flSubMat U'.toBlocks₁₁ Z
    Matrix.of fun i j ↦ Sum.elim (fun i₁ ↦ Xhat₁ i₁ j) (fun i₂ ↦ Xhat₂ i₂ j) (e.symm i)
termination_by n _ _ _ => n
decreasing_by all_goals omega
private def geomRec (C : ℝ) (k : ℕ) : ℝ := (C + 2) * (2 : ℝ) ^ k - C
private theorem geomRec_zero (C : ℝ) : geomRec C 0 = 2 := by simp [geomRec]
private theorem geomRec_succ (C : ℝ) (k : ℕ) : geomRec C (k + 1) = 2 * geomRec C k + C := by
  simp only [geomRec, pow_succ]; ring
private theorem geomRec_nonneg {C : ℝ} (hC : 0 ≤ C) (k : ℕ) : 0 ≤ geomRec C k := by
  induction k with | zero => rw [geomRec_zero]; norm_num | succ k ih => rw [geomRec_succ]; linarith
private theorem geomRec_mono {C : ℝ} (hC : 0 ≤ C) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    geomRec C k₁ ≤ geomRec C k₂ := by
  simp only [geomRec]; linarith [mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk) (by linarith : 0 ≤ C + 2)]
private theorem pow_clog_two_lt_two_mul : ∀ n : ℕ, 1 ≤ n → 2 ^ Nat.clog 2 n < 2 * n := by
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn1
    · simp
    · rw [Nat.clog_of_two_le (by norm_num) hn1, pow_succ', show n + 2 - 1 = n + 1 by omega]
      have hih := ih ((n + 1) / 2) (by omega) (by omega)
      rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · omega
      · have hpos : 1 ≤ Nat.clog 2 ((n + 1) / 2) := Nat.clog_pos (by norm_num) (by omega)
        obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : Nat.clog 2 ((n + 1) / 2) ≠ 0)
        omega

private theorem geomRec_clog_le {C : ℝ} (hC : 0 ≤ C) {n : ℕ} (hn : 1 ≤ n) :
    geomRec C (Nat.clog 2 n) ≤ 2 * (n : ℝ) * (C + 2) := by
  have hpow : (2 : ℝ) ^ Nat.clog 2 n ≤ 2 * (n : ℝ) := by
    exact_mod_cast (pow_clog_two_lt_two_mul n hn).le
  change (C + 2) * (2 : ℝ) ^ Nat.clog 2 n - C ≤ 2 * (n : ℝ) * (C + 2); nlinarith
private noncomputable def phiB {a b p : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (X : Matrix (Fin b) (Fin p) ℝ) (i : Fin a) (j : Fin p) : ℝ :=
  if hb : b = 0 then 0 else
    @rowmax _ _ _ (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hb)) (Matrix.entryAbs A) i *
    @colmax _ _ _ (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hb)) (Matrix.entryAbs X) j
private theorem phiB_eq {a b p : ℕ} [NeZero b] (A : Matrix (Fin a) (Fin b) ℝ)
    (X : Matrix (Fin b) (Fin p) ℝ) (i : Fin a) (j : Fin p) :
    phiB A X i j = rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs X) j := by
  simp only [phiB]; split_ifs with h0
  · exact absurd h0 (NeZero.ne b)
  · rfl
private theorem phiB_nonneg {a b p : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (X : Matrix (Fin b) (Fin p) ℝ) (i : Fin a) (j : Fin p) : 0 ≤ phiB A X i j := by
  by_cases hb : b = 0
  · simp [phiB, hb]
  · have hnz : NeZero b := ⟨hb⟩; rw [phiB_eq]
    exact mul_nonneg (rowmax_entryAbs_nonneg A i) (colmax_entryAbs_nonneg X j)
private theorem trsm_split_residual_inr {I₁ I₂ J : Type*} [Fintype I₁] [Fintype I₂]
    (U₁₁ : Matrix I₁ I₁ ℝ) (U₁₂ : Matrix I₁ I₂ ℝ) (U₂₂ : Matrix I₂ I₂ ℝ)
    (B₁ Xhat₁ : Matrix I₁ J ℝ) (B₂ Xhat₂ : Matrix I₂ J ℝ) (i₂ : I₂) (j : J) :
    trsmResidual (Matrix.fromBlocks U₁₁ U₁₂ 0 U₂₂)
      (Matrix.of (Sum.elim B₁ B₂)) (Matrix.of (Sum.elim Xhat₁ Xhat₂)) (Sum.inr i₂) j =
      trsmResidual U₂₂ B₂ Xhat₂ i₂ j := by
  have hmul : Matrix.fromBlocks U₁₁ U₁₂ 0 U₂₂ * Matrix.of (Sum.elim Xhat₁ Xhat₂) =
      Matrix.of (Sum.elim (U₁₁ * Xhat₁ + U₁₂ * Xhat₂) (U₂₂ * Xhat₂)) := by
    rw [fromBlocks_mul_elim]; simp only [Matrix.zero_mul, zero_add]
  rw [trsmResidual_apply, hmul]; rfl
section RecHelpers

variable (gemm : ∀ {a b c : ℕ}, Matrix (Fin a) (Fin b) ℝ → Matrix (Fin b) (Fin c) ℝ →
    Matrix (Fin a) (Fin c) ℝ) (flDiv : ℝ → ℝ → ℝ)
  (flSubMat : ∀ {a b : ℕ}, Matrix (Fin a) (Fin b) ℝ → Matrix (Fin a) (Fin b) ℝ →
    Matrix (Fin a) (Fin b) ℝ)

private theorem recUpperTrsm_one_abs_le {p : ℕ} (U : Matrix (Fin 1) (Fin 1) ℝ)
    (B : Matrix (Fin 1) (Fin p) ℝ) (hU0 : U 0 0 ≠ 0) {u eps : ℝ} (hu : 0 ≤ u) (hu2 : u ≤ 1 / 2)
    (hue : u ≤ eps) (hflDiv : ∀ x y : ℝ, y ≠ 0 → FloatingPoint.IsFloatRound u (x / y) (flDiv x y))
    (j : Fin p) : |trsmResidual U B (recUpperTrsm gemm flDiv flSubMat U B) 0 j| ≤
      2 * eps * (|U 0 0| * |recUpperTrsm gemm flDiv flSubMat U B 0 j|) := by
  set Xhat := recUpperTrsm gemm flDiv flSubMat U B
  obtain ⟨δ, hδu, hδeq⟩ := (FloatingPoint.isFloatRound_iff _ _ _).mp (hflDiv (B 0 j) (U 0 0) hU0)
  have h1δ : 0 < 1 + δ := by linarith [(abs_le.mp hδu).1]
  have hres : trsmResidual U B Xhat 0 j = -(δ / (1 + δ)) * (U 0 0 * Xhat 0 j) := by
    rw [trsmResidual_apply, Matrix.mul_apply, Fin.sum_univ_one,
      show Xhat 0 j = flDiv (B 0 j) (U 0 0) by simp [Xhat, recUpperTrsm], hδeq]
    have hne := h1δ.ne'; field_simp [hU0, hne]; ring
  rw [hres, abs_mul, abs_neg, abs_div, abs_of_pos h1δ, abs_mul]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ h1δ).mpr (by nlinarith [(abs_le.mp hδu).1]))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))
private theorem recUpperTrsm_split_inl {n p : ℕ} (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (B : Matrix (Fin (n + 2)) (Fin p) ℝ) (i₁ : Fin ((n + 2) / 2)) (j : Fin p) :
    let n₁ := (n + 2) / 2; let n₂ := (n + 2) - (n + 2) / 2
    let e := splitEquiv n₁ n₂ (n + 2) (Nat.add_sub_of_le (Nat.div_le_self (n + 2) 2))
    let U' := U.submatrix e e
    let B₁ : Matrix (Fin n₁) (Fin p) ℝ := Matrix.of fun i j ↦ B (e (Sum.inl i)) j
    let B₂ : Matrix (Fin n₂) (Fin p) ℝ := Matrix.of fun i j ↦ B (e (Sum.inr i)) j
    let Z := flSubMat B₁ (gemm U'.toBlocks₁₂ (recUpperTrsm gemm flDiv flSubMat U'.toBlocks₂₂ B₂))
    recUpperTrsm gemm flDiv flSubMat U B (e (Sum.inl i₁)) j =
      recUpperTrsm gemm flDiv flSubMat U'.toBlocks₁₁ Z i₁ j := by
  intro _ _ _ _ _ _ _; rw [recUpperTrsm, Matrix.of_apply, Equiv.symm_apply_apply]; rfl
private theorem recUpperTrsm_split_inr {n p : ℕ} (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (B : Matrix (Fin (n + 2)) (Fin p) ℝ) (i₂ : Fin ((n + 2) - (n + 2) / 2)) (j : Fin p) :
    let n₁ := (n + 2) / 2; let n₂ := (n + 2) - (n + 2) / 2
    let e := splitEquiv n₁ n₂ (n + 2) (Nat.add_sub_of_le (Nat.div_le_self (n + 2) 2))
    let U' := U.submatrix e e
    let B₂ : Matrix (Fin n₂) (Fin p) ℝ := Matrix.of fun i j ↦ B (e (Sum.inr i)) j
    recUpperTrsm gemm flDiv flSubMat U B (e (Sum.inr i₂)) j =
      recUpperTrsm gemm flDiv flSubMat U'.toBlocks₂₂ B₂ i₂ j := by
  intro _ _ _ _ _; rw [recUpperTrsm, Matrix.of_apply, Equiv.symm_apply_apply]; rfl
private theorem recUpperTrsm_bound_aux {N p : ℕ}
    (Φ : ∀ {a b : ℕ}, Matrix (Fin a) (Fin b) ℝ → Matrix (Fin b) (Fin p) ℝ → Fin a → Fin p → ℝ)
    (K F u eps : ℝ) (hK : 0 ≤ K) (hF : 0 ≤ F) (hu : 0 ≤ u) (hu2 : u ≤ 1 / 2) (hue : u ≤ eps)
    (hΦ_nn : ∀ {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (X : Matrix (Fin b) (Fin p) ℝ) i j,
      0 ≤ Φ A X i j)
    (hΦ_one : ∀ (U : Matrix (Fin 1) (Fin 1) ℝ) (X : Matrix (Fin 1) (Fin p) ℝ) j,
      |U 0 0| * |X 0 j| ≤ Φ U X 0 j)
    (hΦ_split : ∀ {n : ℕ}, n + 2 ≤ N → ∀ (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
      (B : Matrix (Fin (n + 2)) (Fin p) ℝ), U.IsUpperTriangular →
      let n₁ := (n + 2) / 2; let n₂ := (n + 2) - (n + 2) / 2
      let e := splitEquiv n₁ n₂ (n + 2) (Nat.add_sub_of_le (Nat.div_le_self (n + 2) 2))
      let U' := U.submatrix e e
      let B₁ : Matrix (Fin n₁) (Fin p) ℝ := Matrix.of fun i j ↦ B (e (Sum.inl i)) j
      let B₂ : Matrix (Fin n₂) (Fin p) ℝ := Matrix.of fun i j ↦ B (e (Sum.inr i)) j
      let Xhat₂ := recUpperTrsm gemm flDiv flSubMat U'.toBlocks₂₂ B₂
      let Xhat₁ := recUpperTrsm gemm flDiv flSubMat U'.toBlocks₁₁
        (flSubMat B₁ (gemm U'.toBlocks₁₂ Xhat₂))
      let Xhat := recUpperTrsm gemm flDiv flSubMat U B
      (∀ i₁ j, Φ U'.toBlocks₁₁ Xhat₁ i₁ j ≤ Φ U Xhat (e (Sum.inl i₁)) j) ∧
      (∀ i₁ j, Φ U'.toBlocks₁₂ Xhat₂ i₁ j ≤ Φ U Xhat (e (Sum.inl i₁)) j) ∧
      (∀ i₂ j, Φ U'.toBlocks₂₂ Xhat₂ i₂ j ≤ Φ U Xhat (e (Sum.inr i₂)) j) ∧
      (∀ i₁ j, |(U'.toBlocks₁₁ * Xhat₁) i₁ j| ≤ K * Φ U Xhat (e (Sum.inl i₁)) j))
    (hflDiv : ∀ x y : ℝ, y ≠ 0 → FloatingPoint.IsFloatRound u (x / y) (flDiv x y))
    (hflSubMat : ∀ {a b : ℕ} (X Y : Matrix (Fin a) (Fin b) ℝ) i j,
      FloatingPoint.IsFloatRound u (X i j - Y i j) (flSubMat X Y i j))
    (hgemm : ∀ {a b : ℕ}, a ≤ N → b ≤ N → 1 ≤ b →
      ∀ (X : Matrix (Fin a) (Fin b) ℝ) (Y : Matrix (Fin b) (Fin p) ℝ) i j,
        |gemmError X Y (gemm X Y) i j| ≤ F * eps * Φ X Y i j) :
    ∀ m : ℕ, 1 ≤ m → m ≤ N → ∀ (U : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ),
      U.IsUpperTriangular → (∀ i, U i i ≠ 0) →
      ∀ i j, |trsmResidual U B (recUpperTrsm gemm flDiv flSubMat U B) i j| ≤
        geomRec (2 * K + F) (Nat.clog 2 m) * eps *
          Φ U (recUpperTrsm gemm flDiv flSubMat U B) i j := by
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro hm1 hmN U B hUtri hUdiag i j
    have heps_nn : 0 ≤ eps := le_trans hu hue; have hC_nn : 0 ≤ 2 * K + F := by linarith
    rcases m with _ | _ | n
    · omega
    · have hi : i = 0 := Fin.ext (by omega); subst hi; rw [Nat.clog_one_right, geomRec_zero]
      exact (recUpperTrsm_one_abs_le gemm flDiv flSubMat U B (hUdiag 0) hu hu2 hue hflDiv j).trans
        (mul_le_mul_of_nonneg_left (hΦ_one U _ j) (by linarith))
    · set n₁ := (n + 2) / 2; set n₂ := (n + 2) - (n + 2) / 2
      have hsum : n₁ + n₂ = n + 2 := Nat.add_sub_of_le (Nat.div_le_self (n + 2) 2)
      let e := splitEquiv n₁ n₂ (n + 2) hsum; let U' := U.submatrix e e
      let U₁₁ := U'.toBlocks₁₁; let U₁₂ := U'.toBlocks₁₂; let U₂₂ := U'.toBlocks₂₂
      let B₁ : Matrix (Fin n₁) (Fin p) ℝ := Matrix.of fun a b ↦ B (e (Sum.inl a)) b
      let B₂ : Matrix (Fin n₂) (Fin p) ℝ := Matrix.of fun a b ↦ B (e (Sum.inr a)) b
      let Xhat₂ := recUpperTrsm gemm flDiv flSubMat U₂₂ B₂; let P := gemm U₁₂ Xhat₂
      let Z := flSubMat B₁ P; let Xhat₁ := recUpperTrsm gemm flDiv flSubMat U₁₁ Z
      let Xhat := recUpperTrsm gemm flDiv flSubMat U B
      have hU'_blocks : U' = Matrix.fromBlocks U₁₁ U₁₂ 0 U₂₂ := by
        rw [← Matrix.fromBlocks_toBlocks U', show U'.toBlocks₂₁ = 0 from by
          ext a b; exact hUtri (splitEquiv_lt_inl_inr hsum b a)]
      have hih1 := ih n₁ (by omega) (by omega) (by omega) U₁₁ Z
        (fun a b h ↦ hUtri ((splitEquiv_lt_inl_inl hsum).mpr h)) (fun a ↦ hUdiag _)
      have hih2 := ih n₂ (by omega) (by omega) (by omega) U₂₂ B₂
        (fun a b h ↦ hUtri ((splitEquiv_lt_inr_inr hsum).mpr h)) (fun a ↦ hUdiag _)
      obtain ⟨hΦ11, hΦ12, hΦ22, hKux⟩ := hΦ_split hmN U B hUtri
      let B' : Matrix (Fin n₁ ⊕ Fin n₂) (Fin p) ℝ := Matrix.of (Sum.elim B₁ B₂)
      let Xhat' : Matrix (Fin n₁ ⊕ Fin n₂) (Fin p) ℝ := Matrix.of (Sum.elim Xhat₁ Xhat₂)
      have hX_inl := recUpperTrsm_split_inl gemm flDiv flSubMat U B
      have hX_inr := recUpperTrsm_split_inr gemm flDiv flSubMat U B
      have hres_eq : ∀ x b, trsmResidual U B Xhat (e x) b = trsmResidual U' B' Xhat' x b := by
        intro x b; rw [trsmResidual_apply, trsmResidual_apply, show B (e x) b = B' x b by
          rcases x <;> rfl]; congr 1; rw [Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp]
        exact Finset.sum_congr rfl fun y _ ↦ by
          rcases y with a | a
          · rw [show Xhat (e (Sum.inl a)) b = Xhat₁ a b from hX_inl a b]; rfl
          · rw [show Xhat (e (Sum.inr a)) b = Xhat₂ a b from hX_inr a b]; rfl
      have hclog_eq : Nat.clog 2 (n + 2) = Nat.clog 2 n₂ + 1 := by
        rw [Nat.clog_of_two_le (by norm_num) (by omega), show (n + 2 + 2 - 1) / 2 = n₂ by omega]
      have hrec_nn := geomRec_nonneg hC_nn (Nat.clog 2 n₂)
      obtain ⟨x, rfl⟩ := e.surjective i; rw [hres_eq]; rcases x with i₁ | i₂
      · have hsplit := trsm_split_residual_abs_le U₁₁ U₁₂ U₂₂ B₁ Z Xhat₁ B₂ Xhat₂ P hu hu2
          (hflSubMat B₁ P) i₁ j; rw [← hU'_blocks] at hsplit
        have h1_le := (hih1 i₁ j).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (geomRec_mono hC_nn (Nat.clog_mono_right 2 (by omega))) heps_nn)
          (hΦ_nn U₁₁ Xhat₁ i₁ j)).trans (mul_le_mul_of_nonneg_left (hΦ11 i₁ j)
          (mul_nonneg hrec_nn heps_nn)))
        have hux_le : 2 * u * |(U₁₁ * Xhat₁) i₁ j| ≤ 2 * K * eps * Φ U Xhat (e (Sum.inl i₁)) j :=
          (mul_le_mul (by linarith : 2 * u ≤ 2 * eps) (hKux i₁ j) (abs_nonneg _)
            (by positivity)).trans_eq (by ring)
        have hm_le := (hgemm (by omega) (by omega) (by omega : 1 ≤ n₂) U₁₂ Xhat₂ i₁ j).trans
          (mul_le_mul_of_nonneg_left (hΦ12 i₁ j) (mul_nonneg hF heps_nn))
        calc |trsmResidual U' B' Xhat' (Sum.inl i₁) j| ≤ _ := hsplit
          _ ≤ 2 * (geomRec (2 * K + F) (Nat.clog 2 n₂) * eps * Φ U Xhat (e (Sum.inl i₁)) j) +
                2 * K * eps * Φ U Xhat (e (Sum.inl i₁)) j +
                F * eps * Φ U Xhat (e (Sum.inl i₁)) j := by linarith
          _ = geomRec (2 * K + F) (Nat.clog 2 (n + 2)) * eps * Φ U Xhat (e (Sum.inl i₁)) j := by
              rw [hclog_eq, geomRec_succ]; ring
      · rw [hU'_blocks, trsm_split_residual_inr]
        exact (hih2 i₂ j).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (geomRec_mono hC_nn (Nat.clog_mono_right 2 (by omega : n₂ ≤ n + 2))) heps_nn)
          (hΦ_nn U₂₂ Xhat₂ i₂ j)).trans (mul_le_mul_of_nonneg_left (hΦ22 i₂ j)
          (mul_nonneg (geomRec_nonneg hC_nn _) heps_nn)))

end RecHelpers

/-- GEMM Grade `A` yields TRSM Grade `A` via `recUpperTrsm` with factor `2 * n * (F + 4)`. -/
theorem isTrsmGradeA_recUpperTrsm {n p : ℕ}
    (gemm : ∀ {a b c : ℕ}, Matrix (Fin a) (Fin b) ℝ → Matrix (Fin b) (Fin c) ℝ →
      Matrix (Fin a) (Fin c) ℝ) (flDiv : ℝ → ℝ → ℝ)
    (flSubMat : ∀ {a b : ℕ}, Matrix (Fin a) (Fin b) ℝ → Matrix (Fin a) (Fin b) ℝ →
      Matrix (Fin a) (Fin b) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (hUtri : U.IsUpperTriangular) (hUdiag : ∀ i, U i i ≠ 0)
    {F u eps : ℝ} (hF : 0 ≤ F) (hu : 0 ≤ u) (hu2 : u ≤ 1 / 2) (hue : u ≤ eps)
    (hflDiv : ∀ x y : ℝ, y ≠ 0 → FloatingPoint.IsFloatRound u (x / y) (flDiv x y))
    (hflSubMat : ∀ {a b : ℕ} (X Y : Matrix (Fin a) (Fin b) ℝ) (i : Fin a) (j : Fin b),
      FloatingPoint.IsFloatRound u (X i j - Y i j) (flSubMat X Y i j))
    (hgemm : ∀ {a b : ℕ}, a ≤ n → b ≤ n → ∀ (X : Matrix (Fin a) (Fin b) ℝ)
      (Y : Matrix (Fin b) (Fin p) ℝ), IsGemmGradeA F eps X Y (gemm X Y)) :
    IsTrsmGradeA (2 * (n : ℝ) * (F + 4)) eps U B (recUpperTrsm gemm flDiv flSubMat U B) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro i; exact Fin.elim0 i
  · let Φ : ∀ {a b : ℕ}, Matrix (Fin a) (Fin b) ℝ → Matrix (Fin b) (Fin p) ℝ → Fin a → Fin p → ℝ :=
      fun A X i j ↦ (Matrix.entryAbs A * Matrix.entryAbs X) i j
    have hbound := recUpperTrsm_bound_aux gemm flDiv flSubMat Φ 1 F u eps zero_le_one hF hu hu2
      hue (fun A X i j ↦ entryAbs_mul_nonneg A X i j) (fun U1 X1 j ↦ by
        simp only [Φ, Matrix.mul_apply, Fin.sum_univ_one, Matrix.entryAbs_apply]; rfl)
      (fun {m} _ U0 B0 hU0 ↦ by
        intro n₁ n₂ e U' B₁ B₂ Xhat₂ Xhat₁ Xhat
        let U₁₁ := U'.toBlocks₁₁; let U₁₂ := U'.toBlocks₁₂; let U₂₂ := U'.toBlocks₂₂
        have hsum : n₁ + n₂ = m + 2 := Nat.add_sub_of_le (Nat.div_le_self (m + 2) 2)
        have hX_inl := recUpperTrsm_split_inl gemm flDiv flSubMat U0 B0
        have hX_inr := recUpperTrsm_split_inr gemm flDiv flSubMat U0 B0
        have habs_inl : ∀ i₁ j, Φ U0 Xhat (e (Sum.inl i₁)) j =
            Φ U₁₁ Xhat₁ i₁ j + Φ U₁₂ Xhat₂ i₁ j := fun i₁ j ↦ by
          simp only [Φ]; rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type]; congr 1
          · exact Finset.sum_congr rfl fun k _ ↦ by
              simp only [Matrix.entryAbs_apply]
              rw [show Xhat (e (Sum.inl k)) j = Xhat₁ k j from hX_inl k j]; rfl
          · exact Finset.sum_congr rfl fun k _ ↦ by
              simp only [Matrix.entryAbs_apply]
              rw [show Xhat (e (Sum.inr k)) j = Xhat₂ k j from hX_inr k j]; rfl
        have habs_inr : ∀ i₂ j, Φ U0 Xhat (e (Sum.inr i₂)) j = Φ U₂₂ Xhat₂ i₂ j := fun i₂ j ↦ by
          simp only [Φ]; rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type]
          rw [Finset.sum_eq_zero (fun k _ ↦ by
            rw [Matrix.entryAbs_apply, hU0 (splitEquiv_lt_inl_inr hsum k i₂), abs_zero, zero_mul]),
            zero_add]
          exact Finset.sum_congr rfl fun k _ ↦ by
            simp only [Matrix.entryAbs_apply]
            rw [show Xhat (e (Sum.inr k)) j = Xhat₂ k j from hX_inr k j]; rfl
        refine ⟨fun i₁ j ↦ ?_, fun i₁ j ↦ ?_, fun i₂ j ↦ by rw [habs_inr], fun i₁ j ↦ ?_⟩
        · rw [habs_inl]; linarith [entryAbs_mul_nonneg U₁₂ Xhat₂ i₁ j]
        · rw [habs_inl]; linarith [entryAbs_mul_nonneg U₁₁ Xhat₁ i₁ j]
        · rw [habs_inl, one_mul]
          have hle : |(U₁₁ * Xhat₁) i₁ j| ≤ Φ U₁₁ Xhat₁ i₁ j := by
            rw [← Matrix.entryAbs_apply]; exact Matrix.entryAbs_mul_le U₁₁ Xhat₁ i₁ j
          linarith [entryAbs_mul_nonneg U₁₂ Xhat₂ i₁ j])
      hflDiv hflSubMat
      (fun ha hb _ X Y i j ↦ (isGemmGradeA_iff F eps X Y (gemm X Y)).mp (hgemm ha hb X Y) i j)
      n hn le_rfl U B hUtri hUdiag
    exact IsTrsmGradeA.mono hbound
      (by nlinarith [geomRec_clog_le (by linarith : 0 ≤ 2 * (1 : ℝ) + F) hn]) (le_trans hu hue)

private theorem rowmax_submatrix_le {a b m : ℕ} [NeZero b] [NeZero m]
    (U : Matrix (Fin m) (Fin m) ℝ) (f : Fin a → Fin m) (g : Fin b → Fin m) (i : Fin a) :
    rowmax (Matrix.entryAbs (U.submatrix f g)) i ≤ rowmax (Matrix.entryAbs U) (f i) :=
  rowmax_le_iff.mpr fun j ↦ (Matrix.entryAbs_apply _ i j).trans_le
    ((Matrix.entryAbs_apply U (f i) (g j)).symm.trans_le (le_rowmax (Matrix.entryAbs U) (f i) _))
private theorem colmax_reindex_le {a m p : ℕ} [NeZero a] [NeZero m]
    (X : Matrix (Fin m) (Fin p) ℝ) (Xsub : Matrix (Fin a) (Fin p) ℝ)
    (f : Fin a → Fin m) (hX : ∀ i j, X (f i) j = Xsub i j) (j : Fin p) :
    colmax (Matrix.entryAbs Xsub) j ≤ colmax (Matrix.entryAbs X) j :=
  colmax_le_iff.mpr fun i ↦ by rw [Matrix.entryAbs_apply, ← hX i j]; exact
    (Matrix.entryAbs_apply X (f i) j).symm.trans_le (le_colmax (Matrix.entryAbs X) (f i) j)
private theorem maxNorm_reindex_le {a b m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (Msub : Matrix (Fin a) (Fin b) ℝ) (f : Fin a → Fin m) (g : Fin b → Fin p)
    (hM : ∀ i j, M (f i) (g j) = Msub i j) : Matrix.maxNorm Msub ≤ Matrix.maxNorm M :=
  (Matrix.maxNorm_le_iff (Matrix.maxNorm_nonneg M)).mpr fun i j ↦ by
    rw [← hM i j]; exact Matrix.abs_apply_le_maxNorm M (f i) (g j)

/-- GEMM Grade `B` yields TRSM Grade `B` via `recUpperTrsm` with factor `2n(2n + F + 2)`. -/
theorem isTrsmGradeB_recUpperTrsm {n p : ℕ} [NeZero n]
    (gemm : ∀ {a b c : ℕ}, Matrix (Fin a) (Fin b) ℝ → Matrix (Fin b) (Fin c) ℝ →
      Matrix (Fin a) (Fin c) ℝ) (flDiv : ℝ → ℝ → ℝ)
    (flSubMat : ∀ {a b : ℕ}, Matrix (Fin a) (Fin b) ℝ → Matrix (Fin a) (Fin b) ℝ →
      Matrix (Fin a) (Fin b) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (hUtri : U.IsUpperTriangular) (hUdiag : ∀ i, U i i ≠ 0)
    {F u eps : ℝ} (hF : 0 ≤ F) (hu : 0 ≤ u) (hu2 : u ≤ 1 / 2) (hue : u ≤ eps)
    (hflDiv : ∀ x y : ℝ, y ≠ 0 → FloatingPoint.IsFloatRound u (x / y) (flDiv x y))
    (hflSubMat : ∀ {a b : ℕ} (X Y : Matrix (Fin a) (Fin b) ℝ) (i : Fin a) (j : Fin b),
      FloatingPoint.IsFloatRound u (X i j - Y i j) (flSubMat X Y i j))
    (hgemm : ∀ {a b : ℕ} [NeZero b], a ≤ n → b ≤ n →
      ∀ (X : Matrix (Fin a) (Fin b) ℝ) (Y : Matrix (Fin b) (Fin p) ℝ),
        IsGemmGradeB F eps X Y (gemm X Y)) :
    IsTrsmGradeB (2 * (n : ℝ) * (2 * (n : ℝ) + F + 2)) eps U B
      (recUpperTrsm gemm flDiv flSubMat U B) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hbound := recUpperTrsm_bound_aux gemm flDiv flSubMat phiB (n : ℝ) F u eps (Nat.cast_nonneg _)
    hF hu hu2 hue (fun A X i j ↦ phiB_nonneg A X i j)
    (fun U1 X1 j ↦ by
      rw [phiB_eq, le_antisymm (rowmax_le_iff.mpr fun k ↦ by
          have : k = 0 := Fin.ext (by omega); subst this; rw [Matrix.entryAbs_apply])
        ((Matrix.entryAbs_apply U1 0 0).symm.trans_le (le_rowmax (Matrix.entryAbs U1) 0 0)),
        le_antisymm (colmax_le_iff.mpr fun k ↦ by
          have : k = 0 := Fin.ext (by omega); subst this; rw [Matrix.entryAbs_apply])
        ((Matrix.entryAbs_apply X1 0 j).symm.trans_le (le_colmax (Matrix.entryAbs X1) 0 j))])
    (fun {m} hmN U0 B0 _ ↦ by
      intro n₁ n₂ e U' B₁ B₂ Xhat₂ Xhat₁ Xhat
      let U₁₁ := U'.toBlocks₁₁; let U₁₂ := U'.toBlocks₁₂; let U₂₂ := U'.toBlocks₂₂
      have hnz1 : NeZero n₁ := ⟨by omega⟩; have hnz2 : NeZero n₂ := ⟨by omega⟩
      have hnz_m : NeZero (m + 2) := ⟨by omega⟩
      have hr11 := rowmax_submatrix_le U0 (fun k ↦ e (Sum.inl k)) (fun k ↦ e (Sum.inl k))
      have hc1 := colmax_reindex_le Xhat Xhat₁ (fun k ↦ e (Sum.inl k))
        (recUpperTrsm_split_inl gemm flDiv flSubMat U0 B0)
      have hc2 := colmax_reindex_le Xhat Xhat₂ (fun k ↦ e (Sum.inr k))
        (recUpperTrsm_split_inr gemm flDiv flSubMat U0 B0)
      refine ⟨fun i₁ j ↦ ?_, fun i₁ j ↦ ?_, fun i₂ j ↦ ?_, fun i₁ j ↦ ?_⟩
      · rw [phiB_eq, phiB_eq]; exact mul_le_mul (hr11 i₁) (hc1 j) (colmax_entryAbs_nonneg _ j)
          (rowmax_entryAbs_nonneg _ _)
      · rw [phiB_eq, phiB_eq]; exact mul_le_mul (rowmax_submatrix_le U0 (fun k ↦ e (Sum.inl k))
          (fun k ↦ e (Sum.inr k)) i₁) (hc2 j) (colmax_entryAbs_nonneg _ j)
          (rowmax_entryAbs_nonneg _ _)
      · rw [phiB_eq, phiB_eq]; exact mul_le_mul (rowmax_submatrix_le U0 (fun k ↦ e (Sum.inr k))
          (fun k ↦ e (Sum.inr k)) i₂) (hc2 j) (colmax_entryAbs_nonneg _ j)
          (rowmax_entryAbs_nonneg _ _)
      · rw [phiB_eq]
        have h1 : |(U₁₁ * Xhat₁) i₁ j| ≤ (Matrix.entryAbs U₁₁ * Matrix.entryAbs Xhat₁) i₁ j := by
          rw [← Matrix.entryAbs_apply]; exact Matrix.entryAbs_mul_le U₁₁ Xhat₁ i₁ j
        have h2 := entryAbs_mul_le_card_mul_rowmax_colmax U₁₁ Xhat₁ i₁ j
        simp only [Fintype.card_fin] at h2
        exact (h1.trans h2).trans (mul_le_mul
          (by exact_mod_cast le_trans (by omega : n₁ ≤ m + 2) hmN)
          (mul_le_mul (hr11 i₁) (hc1 j) (colmax_entryAbs_nonneg _ j) (rowmax_entryAbs_nonneg _ _))
          (mul_nonneg (rowmax_entryAbs_nonneg _ _) (colmax_entryAbs_nonneg _ _))
          (Nat.cast_nonneg n)))
    hflDiv hflSubMat
    (fun {a b} ha hb _ X Y i j ↦ by
      have hnz : NeZero b := ⟨by omega⟩; rw [phiB_eq]
      exact (isGemmGradeB_iff F eps X Y (gemm X Y)).mp (hgemm ha hb X Y) i j)
    n hn le_rfl U B hUtri hUdiag
  exact IsTrsmGradeB.mono (fun i j ↦ by simpa only [phiB_eq] using hbound i j)
    (geomRec_clog_le (by positivity) hn) (le_trans hu hue)

/-- GEMM Grade `C` yields TRSM Grade `C` via `recUpperTrsm` with factor `2n(2n + F + 2)`. -/
theorem isTrsmGradeC_recUpperTrsm {n p : ℕ}
    (gemm : ∀ {a b c : ℕ}, Matrix (Fin a) (Fin b) ℝ → Matrix (Fin b) (Fin c) ℝ →
      Matrix (Fin a) (Fin c) ℝ) (flDiv : ℝ → ℝ → ℝ)
    (flSubMat : ∀ {a b : ℕ}, Matrix (Fin a) (Fin b) ℝ → Matrix (Fin a) (Fin b) ℝ →
      Matrix (Fin a) (Fin b) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (hUtri : U.IsUpperTriangular) (hUdiag : ∀ i, U i i ≠ 0)
    {F u eps : ℝ} (hF : 0 ≤ F) (hu : 0 ≤ u) (hu2 : u ≤ 1 / 2) (hue : u ≤ eps)
    (hflDiv : ∀ x y : ℝ, y ≠ 0 → FloatingPoint.IsFloatRound u (x / y) (flDiv x y))
    (hflSubMat : ∀ {a b : ℕ} (X Y : Matrix (Fin a) (Fin b) ℝ) (i : Fin a) (j : Fin b),
      FloatingPoint.IsFloatRound u (X i j - Y i j) (flSubMat X Y i j))
    (hgemm : ∀ {a b : ℕ}, a ≤ n → b ≤ n → ∀ (X : Matrix (Fin a) (Fin b) ℝ)
      (Y : Matrix (Fin b) (Fin p) ℝ), IsGemmGradeC F eps X Y (gemm X Y)) :
    IsTrsmGradeC (2 * (n : ℝ) * (2 * (n : ℝ) + F + 2)) eps U B
      (recUpperTrsm gemm flDiv flSubMat U B) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [isTrsmGradeC_iff_forall (by norm_num) (le_trans hu hue)]; intro i; exact Fin.elim0 i
  · let Φ : ∀ {a b : ℕ}, Matrix (Fin a) (Fin b) ℝ → Matrix (Fin b) (Fin p) ℝ → Fin a → Fin p → ℝ :=
      fun A X _ _ ↦ Matrix.maxNorm A * Matrix.maxNorm X
    have hbound := recUpperTrsm_bound_aux gemm flDiv flSubMat Φ (n : ℝ) F u eps (Nat.cast_nonneg _)
      hF hu hu2 hue (fun A X _ _ ↦ mul_nonneg (Matrix.maxNorm_nonneg A) (Matrix.maxNorm_nonneg X))
      (fun U1 X1 j ↦ mul_le_mul (Matrix.abs_apply_le_maxNorm U1 0 0)
        (Matrix.abs_apply_le_maxNorm X1 0 j) (abs_nonneg _) (Matrix.maxNorm_nonneg U1))
      (fun {m} hmN U0 B0 _ ↦ by
        intro n₁ n₂ e U' B₁ B₂ Xhat₂ Xhat₁ Xhat
        let U₁₁ := U'.toBlocks₁₁; let U₁₂ := U'.toBlocks₁₂; let U₂₂ := U'.toBlocks₂₂
        have hU11_n := maxNorm_reindex_le U0 U₁₁ (fun i ↦ e (Sum.inl i)) (fun j ↦ e (Sum.inl j))
          fun _ _ ↦ rfl
        have hX1_n := maxNorm_reindex_le Xhat Xhat₁ (fun i ↦ e (Sum.inl i)) id
          (recUpperTrsm_split_inl gemm flDiv flSubMat U0 B0)
        have hX2_n := maxNorm_reindex_le Xhat Xhat₂ (fun i ↦ e (Sum.inr i)) id
          (recUpperTrsm_split_inr gemm flDiv flSubMat U0 B0)
        refine ⟨fun _ _ ↦ mul_le_mul hU11_n hX1_n (Matrix.maxNorm_nonneg _)
            (Matrix.maxNorm_nonneg _),
          fun _ _ ↦ mul_le_mul (maxNorm_reindex_le U0 U₁₂ (fun i ↦ e (Sum.inl i))
            (fun j ↦ e (Sum.inr j)) fun _ _ ↦ rfl) hX2_n (Matrix.maxNorm_nonneg _)
            (Matrix.maxNorm_nonneg _),
          fun _ _ ↦ mul_le_mul (maxNorm_reindex_le U0 U₂₂ (fun i ↦ e (Sum.inr i))
            (fun j ↦ e (Sum.inr j)) fun _ _ ↦ rfl) hX2_n (Matrix.maxNorm_nonneg _)
            (Matrix.maxNorm_nonneg _),
          fun i₁ j ↦ ?_⟩
        have h2 : Matrix.maxNorm (U₁₁ * Xhat₁) ≤
            (n₁ : ℝ) * (Matrix.maxNorm U₁₁ * Matrix.maxNorm Xhat₁) := by
          simpa only [Fintype.card_fin, mul_assoc] using Matrix.maxNorm_mul_le U₁₁ Xhat₁
        exact ((Matrix.abs_apply_le_maxNorm (U₁₁ * Xhat₁) i₁ j).trans h2).trans
          (mul_le_mul (by exact_mod_cast le_trans (by omega : n₁ ≤ m + 2) hmN)
            (mul_le_mul hU11_n hX1_n (Matrix.maxNorm_nonneg _) (Matrix.maxNorm_nonneg _))
            (mul_nonneg (Matrix.maxNorm_nonneg _) (Matrix.maxNorm_nonneg _)) (Nat.cast_nonneg n)))
      hflDiv hflSubMat
      (fun ha hb _ X Y i j ↦
        (isGemmGradeC_iff_forall hF (le_trans hu hue) X Y (gemm X Y)).mp (hgemm ha hb X Y) i j)
      n hn le_rfl U B hUtri hUdiag
    exact IsTrsmGradeC.mono ((isTrsmGradeC_iff_forall (geomRec_nonneg (by positivity) _)
      (le_trans hu hue) U B _).mpr hbound) (geomRec_clog_le (by positivity) hn)
      (le_trans hu hue)

end GemmToTrsm

/-! ### Section 6.2.2: TRSM to GEMM reduction (repaired bounds and counterexamples) -/

section TrsmToGemm

private def triEquiv (n : ℕ) : Fin n ⊕ (Fin n ⊕ Fin n) ≃ Fin (3 * n) :=
  ((Equiv.refl (Fin n)).sumCongr finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (by ring)))

private theorem triEquiv_lt_iff {n : ℕ} (x y : Fin n ⊕ (Fin n ⊕ Fin n)) :
    (triEquiv n x).val < (triEquiv n y).val ↔
      match x, y with
      | Sum.inl i, Sum.inl j => i.val < j.val
      | Sum.inl _, Sum.inr _ => True
      | Sum.inr _, Sum.inl _ => False
      | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => i.val < j.val
      | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => True
      | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => False
      | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => i.val < j.val := by
  rcases x with i | (i | i) <;> rcases y with j | (j | j) <;> simp [triEquiv] <;> omega

/-- Block upper-triangular `3n × 3n` matrix `[[I, -A, 0], [0, I, -B], [0, 0, I]]`. -/
def trsmToGemmMat {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ :=
  (Matrix.of fun x y : Fin n ⊕ (Fin n ⊕ Fin n) ↦ match x, y with
    | Sum.inl i, Sum.inl j => (1 : Matrix (Fin n) (Fin n) ℝ) i j
    | Sum.inl i, Sum.inr (Sum.inl j) => -A i j
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => (1 : Matrix (Fin n) (Fin n) ℝ) i j
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr j) => -B i j
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => (1 : Matrix (Fin n) (Fin n) ℝ) i j
    | _, _ => 0).submatrix (triEquiv n).symm (triEquiv n).symm
/-- Right-hand side `[0; 0; I]` of size `(3n) × n` for the TRSM-to-GEMM reduction. -/
def trsmToGemmRhs (n : ℕ) : Matrix (Fin (3 * n)) (Fin n) ℝ :=
  Matrix.of fun r j ↦ match (triEquiv n).symm r with
    | Sum.inr (Sum.inr i) => (1 : Matrix (Fin n) (Fin n) ℝ) i j | _ => 0
/-- Exact-lower-block solution `[X₁; B; I]` of size `(3n) × n` for `trsmToGemmMat A B`. -/
def trsmToGemmSol {n : ℕ} (X₁ B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (3 * n)) (Fin n) ℝ :=
  Matrix.of fun r j ↦ match (triEquiv n).symm r with
    | Sum.inl i => X₁ i j | Sum.inr (Sum.inl i) => B i j
    | Sum.inr (Sum.inr i) => (1 : Matrix (Fin n) (Fin n) ℝ) i j
/-- Top `n × n` block row of a `(3n) × n` matrix. -/
def trsmToGemmBlock1 {n : ℕ} (X : Matrix (Fin (3 * n)) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ X (triEquiv n (Sum.inl i)) j
/-- Middle `n × n` block row of a `(3n) × n` matrix. -/
def trsmToGemmBlock2 {n : ℕ} (X : Matrix (Fin (3 * n)) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ X (triEquiv n (Sum.inr (Sum.inl i))) j
/-- Bottom `n × n` block row of a `(3n) × n` matrix. -/
def trsmToGemmBlock3 {n : ℕ} (X : Matrix (Fin (3 * n)) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ X (triEquiv n (Sum.inr (Sum.inr i))) j
/-- `trsmToGemmMat A B` is upper triangular. -/
theorem trsmToGemmMat_isUpperTriangular {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (trsmToGemmMat A B).IsUpperTriangular := fun r c hcr ↦ by
  obtain ⟨x, rfl⟩ := (triEquiv n).surjective r; obtain ⟨y, rfl⟩ := (triEquiv n).surjective c
  have hlt := (triEquiv_lt_iff y x).mp hcr
  simp only [trsmToGemmMat, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.of_apply]
  rcases x with i | (i | i) <;> rcases y with j | (j | j) <;>
    first | rfl | exact absurd hlt id | exact Matrix.one_apply_ne (Fin.ne_of_gt hlt)
/-- Every diagonal entry of `trsmToGemmMat A B` equals `1`. -/
theorem trsmToGemmMat_diag {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (r : Fin (3 * n)) :
    trsmToGemmMat A B r r = 1 := by
  obtain ⟨x, rfl⟩ := (triEquiv n).surjective r
  simp only [trsmToGemmMat, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.of_apply]
  rcases x with i | (i | i) <;> simp

private theorem trsmToGemm_residual_top {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (Xhat : Matrix (Fin (3 * n)) (Fin n) ℝ)
    (hX2 : trsmToGemmBlock2 Xhat = B) (hX3 : trsmToGemmBlock3 Xhat = 1) :
    let X₁ := trsmToGemmBlock1 Xhat
    (∀ i j, trsmResidual (trsmToGemmMat A B) (trsmToGemmRhs n) Xhat (triEquiv n (Sum.inl i)) j =
      -gemmError A B X₁ i j) ∧
    (∀ i j, trsmResidual (trsmToGemmMat A B) (trsmToGemmRhs n) Xhat
      (triEquiv n (Sum.inr (Sum.inl i))) j = 0) ∧
    (∀ i j, trsmResidual (trsmToGemmMat A B) (trsmToGemmRhs n) Xhat
      (triEquiv n (Sum.inr (Sum.inr i))) j = 0) ∧
    (∀ i j, (Matrix.entryAbs (trsmToGemmMat A B) * Matrix.entryAbs Xhat)
      (triEquiv n (Sum.inl i)) j = |X₁ i j| + (Matrix.entryAbs A * Matrix.entryAbs B) i j) := by
  intro X₁
  have hx2 : ∀ i j, Xhat (triEquiv n (Sum.inr (Sum.inl i))) j = B i j := fun i j ↦
    congrFun (congrFun hX2 i) j
  have hx3 : ∀ i j, Xhat (triEquiv n (Sum.inr (Sum.inr i))) j =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j := fun i j ↦ congrFun (congrFun hX3 i) j
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [trsmResidual_apply, gemmError_apply, Matrix.mul_apply, ← (triEquiv n).sum_comp,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [trsmToGemmMat, trsmToGemmRhs, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, Matrix.one_apply, ite_mul,
      one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [show (∑ k : Fin n, -A i k * Xhat (triEquiv n (Sum.inr (Sum.inl k))) j) = -(A * B) i j by
      rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hx2 k j]; ring]
    change 0 - (X₁ i j + -(A * B) i j) = -(X₁ i j - (A * B) i j); ring
  · rw [trsmResidual_apply, Matrix.mul_apply, ← (triEquiv n).sum_comp, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp only [trsmToGemmMat, trsmToGemmRhs, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add, Matrix.one_apply, ite_mul,
      one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hx2, hx3, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq']; ring
  · rw [trsmResidual_apply, Matrix.mul_apply, ← (triEquiv n).sum_comp, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp only [trsmToGemmMat, trsmToGemmRhs, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add, Matrix.one_apply, ite_mul,
      one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hx3, sub_self]
  · rw [Matrix.mul_apply, ← (triEquiv n).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Matrix.entryAbs_apply, trsmToGemmMat, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.of_apply, abs_zero, zero_mul, Finset.sum_const_zero, add_zero,
      Matrix.one_apply, apply_ite abs, abs_one, ite_mul, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    congr 1; rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [abs_neg, hx2 k j, Matrix.entryAbs_apply, Matrix.entryAbs_apply]

private theorem maxNorm_trsmToGemmMat_le_one {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : Matrix.maxNorm A ≤ 1) (hB : Matrix.maxNorm B ≤ 1) :
    Matrix.maxNorm (trsmToGemmMat A B) ≤ 1 := (Matrix.maxNorm_le_iff zero_le_one).mpr fun r c ↦ by
  obtain ⟨x, rfl⟩ := (triEquiv n).surjective r; obtain ⟨y, rfl⟩ := (triEquiv n).surjective c
  simp only [trsmToGemmMat, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.of_apply]
  rcases x with i | (i | i) <;> rcases y with j | (j | j)
  · exact abs_one_matrix_le i j
  · rw [abs_neg]; exact (Matrix.abs_apply_le_maxNorm A i j).trans hA
  · simp
  · simp
  · exact abs_one_matrix_le i j
  · rw [abs_neg]; exact (Matrix.abs_apply_le_maxNorm B i j).trans hB
  · simp
  · simp
  · exact abs_one_matrix_le i j

private theorem abs_le_mul_add_gemmError {I J K : Type*} [Fintype J] (A : Matrix I J ℝ)
    (B : Matrix J K ℝ) (X : Matrix I K ℝ) (i : I) (j : K) :
    |X i j| ≤ |(A * B) i j| + |gemmError A B X i j| := by
  rw [gemmError_apply]
  exact (by ring_nf : |X i j| = |(A * B) i j + (X i j - (A * B) i j)|).trans_le (abs_add_le _ _)

/-- GEMM computed from a Grade `C` TRSM via `‖A‖`/`‖B‖` normalization. -/
noncomputable def trsmToGemmC
    (trsm : ∀ {m p : ℕ}, Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin p) ℝ →
      Matrix (Fin m) (Fin p) ℝ) {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let nA := Matrix.maxNorm A; let nB := Matrix.maxNorm B
  if nA = 0 ∨ nB = 0 then 0 else (nA * nB) • trsmToGemmBlock1
    (trsm (trsmToGemmMat ((1 / nA) • A) ((1 / nB) • B)) (trsmToGemmRhs n))

/-- GEMM computed from a Grade `B` TRSM via `rowmax(|A|)`/`colmax(|B|)` diagonal scaling. -/
noncomputable def trsmToGemmB
    (trsm : ∀ {m p : ℕ}, Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin p) ℝ →
      Matrix (Fin m) (Fin p) ℝ) {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  if hn : n = 0 then 0 else
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    let dA := fun i ↦ rowmax (Matrix.entryAbs A) i; let dB := fun j ↦ colmax (Matrix.entryAbs B) j
    let A_s : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ if dA i = 0 then 0 else A i k / dA i
    let B_s : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k j ↦ if dB j = 0 then 0 else B k j / dB j
    let X₁ := trsmToGemmBlock1 (trsm (trsmToGemmMat A_s B_s) (trsmToGemmRhs n))
    Matrix.of fun i j ↦ dA i * X₁ i j * dB j

/-- GEMM computed directly from a Grade `A` TRSM without scaling. -/
def trsmToGemmA
    (trsm : ∀ {m p : ℕ}, Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin p) ℝ →
      Matrix (Fin m) (Fin p) ℝ) {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := trsmToGemmBlock1 (trsm (trsmToGemmMat A B) (trsmToGemmRhs n))

private theorem abs_ite_div_le_one {a d : ℝ} (hd : 0 ≤ d) (ha : |a| ≤ d) :
    |(if d = 0 then 0 else a / d)| ≤ 1 := by
  split_ifs with h
  · simp
  · have hp : 0 < d := lt_of_le_of_ne hd (Ne.symm h); rwa [abs_div, abs_of_pos hp, div_le_one hp]
private theorem mul_ite_div_eq {a d : ℝ} (ha : |a| ≤ d) : d * (if d = 0 then 0 else a / d) = a := by
  split_ifs with h
  · rw [h, zero_mul]; exact (abs_eq_zero.mp (le_antisymm (h ▸ ha) (abs_nonneg _))).symm
  · exact mul_div_cancel₀ _ h

/-- Repaired Grade `C` bound for `trsmToGemmC`: factor `(n * g) / (1 - g * eps)`. -/
theorem isGemmGradeC_trsmToGemmC
    (trsm : ∀ {m p : ℕ}, Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin p) ℝ →
      Matrix (Fin m) (Fin p) ℝ) {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {g eps : ℝ}
    (hg : 0 ≤ g) (heps : 0 ≤ eps) (hge : g * eps < 1)
    (htrsm : let nA := Matrix.maxNorm A; let nB := Matrix.maxNorm B
      let A_s := if nA = 0 then 0 else (1 / nA) • A
      let B_s := if nB = 0 then 0 else (1 / nB) • B
      let Xhat := trsm (trsmToGemmMat A_s B_s) (trsmToGemmRhs n)
      IsTrsmGradeC g eps (trsmToGemmMat A_s B_s) (trsmToGemmRhs n) Xhat ∧
        trsmToGemmBlock2 Xhat = B_s ∧ trsmToGemmBlock3 Xhat = 1) :
    IsGemmGradeC ((n : ℝ) * g / (1 - g * eps)) eps A B (trsmToGemmC trsm A B) := by
  dsimp only [trsmToGemmC]; set nA := Matrix.maxNorm A; set nB := Matrix.maxNorm B
  by_cases h0 : nA = 0 ∨ nB = 0
  · simp only [h0, ↓reduceIte]
    have hAB : A * B = 0 := by
      rcases h0 with h | h
      · rw [show A = 0 from by ext i k; exact abs_eq_zero.mp (le_antisymm
          (h ▸ Matrix.abs_apply_le_maxNorm A i k) (abs_nonneg _)), Matrix.zero_mul]
      · rw [show B = 0 from by ext k j; exact abs_eq_zero.mp (le_antisymm
          (h ▸ Matrix.abs_apply_le_maxNorm B k j) (abs_nonneg _)), Matrix.mul_zero]
    rw [isGemmGradeC_iff, gemmError_def, hAB, sub_zero, Matrix.maxNorm_zero]
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hg) (by linarith))
      heps) (mul_nonneg (Matrix.maxNorm_nonneg A) (Matrix.maxNorm_nonneg B))
  · simp only [h0, ↓reduceIte]; push Not at h0
    have hnA : 0 < nA := lt_of_le_of_ne (Matrix.maxNorm_nonneg A) h0.1.symm
    have hnB : 0 < nB := lt_of_le_of_ne (Matrix.maxNorm_nonneg B) h0.2.symm
    have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun hn0 ↦
      h0.1 (by subst hn0; dsimp only [nA]; rw [Subsingleton.elim A 0, Matrix.maxNorm_zero])
    let A_s := (1 / nA) • A; let B_s := (1 / nB) • B
    let Xhat := trsm (trsmToGemmMat A_s B_s) (trsmToGemmRhs n); let X₁ := trsmToGemmBlock1 Xhat
    rcases show IsTrsmGradeC g eps (trsmToGemmMat A_s B_s) (trsmToGemmRhs n) Xhat ∧
        trsmToGemmBlock2 Xhat = B_s ∧ trsmToGemmBlock3 Xhat = 1 by
      simpa only [A_s, B_s, Xhat, h0.1, h0.2, ↓reduceIte] using htrsm with ⟨hC, hX2, hX3⟩
    have hsm : ∀ {M : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}, 0 < c → c = Matrix.maxNorm M →
        Matrix.maxNorm ((1 / c) • M) ≤ 1 := fun {M} {_} hc hcM ↦
      (Matrix.maxNorm_le_iff zero_le_one).mpr fun i j ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, one_div, abs_inv, abs_of_pos hc]
        exact (inv_mul_le_iff₀ hc).mpr (by simpa [← hcM] using Matrix.abs_apply_le_maxNorm M i j)
    have hAs_le := hsm hnA rfl; have hBs_le := hsm hnB rfl
    have hT_le := maxNorm_trsmToGemmMat_le_one hAs_le hBs_le
    obtain ⟨hres1, _, _, _⟩ := trsmToGemm_residual_top A_s B_s Xhat hX2 hX3
    have hAB_le : Matrix.maxNorm (A_s * B_s) ≤ (n : ℝ) := by
      have hm := Matrix.maxNorm_mul_le A_s B_s; simp only [Fintype.card_fin] at hm
      linarith [hm, mul_le_mul (mul_le_mul_of_nonneg_left hAs_le (Nat.cast_nonneg n)) hBs_le
        (Matrix.maxNorm_nonneg B_s) (by positivity)]
    have hnn := add_nonneg (Nat.cast_nonneg n) (Matrix.maxNorm_nonneg (gemmError A_s B_s X₁))
    have hXhat_le : Matrix.maxNorm Xhat ≤ (n : ℝ) + Matrix.maxNorm (gemmError A_s B_s X₁) :=
      (Matrix.maxNorm_le_iff hnn).mpr fun r j ↦ by
        obtain ⟨x, rfl⟩ := (triEquiv n).surjective r; rcases x with i | (i | i)
        · exact (abs_le_mul_add_gemmError A_s B_s X₁ i j).trans (add_le_add
            ((Matrix.abs_apply_le_maxNorm _ i j).trans hAB_le) (Matrix.abs_apply_le_maxNorm _ i j))
        · rw [show Xhat (triEquiv n (Sum.inr (Sum.inl i))) j = B_s i j from
            congrFun (congrFun hX2 i) j]
          exact ((Matrix.abs_apply_le_maxNorm B_s i j).trans hBs_le).trans
            (le_add_of_le_of_nonneg (by exact_mod_cast hn_pos) (Matrix.maxNorm_nonneg _))
        · rw [show Xhat (triEquiv n (Sum.inr (Sum.inr i))) j = (1 : Matrix (Fin n) (Fin n) ℝ) i j
            from congrFun (congrFun hX3 i) j]
          exact (abs_one_matrix_le i j).trans
            (le_add_of_le_of_nonneg (by exact_mod_cast hn_pos) (Matrix.maxNorm_nonneg _))
    have hEs := div_one_sub_le hge <|
      (Matrix.maxNorm_le_iff (mul_nonneg (mul_nonneg hg heps) hnn)).mpr fun i j ↦ by
        rw [← abs_neg (gemmError A_s B_s X₁ i j), ← hres1 i j]
        have h1 : (trsmToGemmMat A_s B_s).maxNorm * Xhat.maxNorm ≤
            (n : ℝ) + (gemmError A_s B_s X₁).maxNorm := by
          simpa only [one_mul] using mul_le_mul hT_le hXhat_le (Matrix.maxNorm_nonneg _) zero_le_one
        exact ((Matrix.abs_apply_le_maxNorm _ (triEquiv n (Sum.inl i)) j).trans hC).trans
          (mul_le_mul_of_nonneg_left h1 (mul_nonneg hg heps))
    have hE_eq : gemmError A B ((nA * nB) • X₁) = (nA * nB) • gemmError A_s B_s X₁ := by
      have hmul : A * B = (nA * nB) • (A_s * B_s) := by
        simp only [A_s, B_s, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [show nA * nB * (1 / nB * (1 / nA)) = 1 by field_simp, one_smul]
      ext i j; simp only [gemmError_apply, Matrix.smul_apply, smul_eq_mul, hmul]; ring
    rw [isGemmGradeC_iff, hE_eq]
    exact (Matrix.maxNorm_le_iff (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg
      (Nat.cast_nonneg n) hg) (by linarith)) heps) (mul_pos hnA hnB).le)).mpr fun i j ↦ by
      rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (mul_pos hnA hnB)]
      exact (mul_le_mul_of_nonneg_left ((Matrix.abs_apply_le_maxNorm _ i j).trans hEs)
        (mul_pos hnA hnB).le).trans_eq (by ring)

/-- Repaired Grade `B` bound for `trsmToGemmB`: factor `(n * g) / (1 - g * eps)`. -/
theorem isGemmGradeB_trsmToGemmB
    (trsm : ∀ {m p : ℕ}, Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin p) ℝ →
      Matrix (Fin m) (Fin p) ℝ) {n : ℕ} [NeZero n] (A B : Matrix (Fin n) (Fin n) ℝ) {g eps : ℝ}
    (hg : 0 ≤ g) (heps : 0 ≤ eps) (hge : g * eps < 1)
    (htrsm : let dA := fun i ↦ rowmax (Matrix.entryAbs A) i
      let dB := fun j ↦ colmax (Matrix.entryAbs B) j
      let A_s : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ if dA i = 0 then 0 else A i k / dA i
      let B_s : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k j ↦ if dB j = 0 then 0 else B k j / dB j
      let Xhat := trsm (trsmToGemmMat A_s B_s) (trsmToGemmRhs n)
      IsTrsmGradeB g eps (trsmToGemmMat A_s B_s) (trsmToGemmRhs n) Xhat ∧
        trsmToGemmBlock2 Xhat = B_s ∧ trsmToGemmBlock3 Xhat = 1) :
    IsGemmGradeB ((n : ℝ) * g / (1 - g * eps)) eps A B (trsmToGemmB trsm A B) := by
  have hn0 : n ≠ 0 := NeZero.ne n; have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  let dA := fun i ↦ rowmax (Matrix.entryAbs A) i; let dB := fun j ↦ colmax (Matrix.entryAbs B) j
  let A_s : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ if dA i = 0 then 0 else A i k / dA i
  let B_s : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k j ↦ if dB j = 0 then 0 else B k j / dB j
  let Xhat := trsm (trsmToGemmMat A_s B_s) (trsmToGemmRhs n); let X₁ := trsmToGemmBlock1 Xhat
  rcases htrsm with ⟨hB_trsm, hX2, hX3⟩
  have hAs_le : ∀ i k, |A_s i k| ≤ 1 := fun i k ↦ abs_ite_div_le_one (rowmax_entryAbs_nonneg A i)
    (by simpa only [Matrix.entryAbs_apply] using le_rowmax (Matrix.entryAbs A) i k)
  have hBs_le : ∀ k j, |B_s k j| ≤ 1 := fun k j ↦ abs_ite_div_le_one (colmax_entryAbs_nonneg B j)
    (by simpa only [Matrix.entryAbs_apply] using le_colmax (Matrix.entryAbs B) k j)
  have hrT : ∀ i, rowmax (Matrix.entryAbs (trsmToGemmMat A_s B_s)) (triEquiv n (Sum.inl i)) ≤ 1 :=
    fun i ↦ rowmax_le_iff.mpr fun c ↦ by
      obtain ⟨y, rfl⟩ := (triEquiv n).surjective c; simp only [Matrix.entryAbs_apply, trsmToGemmMat,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.of_apply]
      rcases y with k | (k | k) <;>
        first | exact abs_one_matrix_le i k | (rw [abs_neg]; exact hAs_le i k) | simp
  obtain ⟨hres1, _, _, _⟩ := trsmToGemm_residual_top A_s B_s Xhat hX2 hX3
  have hEs : ∀ j, colmax (Matrix.entryAbs (gemmError A_s B_s X₁)) j ≤
      (n : ℝ) * g / (1 - g * eps) * eps := fun j ↦ by
    have hcol_X : colmax (Matrix.entryAbs Xhat) j ≤
        (n : ℝ) + colmax (Matrix.entryAbs (gemmError A_s B_s X₁)) j :=
      colmax_le_iff.mpr fun r ↦ by
        obtain ⟨x, rfl⟩ := (triEquiv n).surjective r; rw [Matrix.entryAbs_apply]
        rcases x with i | (i | i)
        · have hAB : |(A_s * B_s) i j| ≤ (n : ℝ) := by
            rw [Matrix.mul_apply]
            calc |∑ k : Fin n, A_s i k * B_s k j| ≤ ∑ k : Fin n, |A_s i k * B_s k j| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
                  rw [abs_mul]; nlinarith [hAs_le i k, hBs_le k j, abs_nonneg (A_s i k),
                    abs_nonneg (B_s k j)]
              _ = (n : ℝ) := by simp
          exact (abs_le_mul_add_gemmError A_s B_s X₁ i j).trans (add_le_add hAB
            ((Matrix.entryAbs_apply (gemmError A_s B_s X₁) i j).symm.trans_le
              (le_colmax (Matrix.entryAbs (gemmError A_s B_s X₁)) i j)))
        · rw [show Xhat (triEquiv n (Sum.inr (Sum.inl i))) j = B_s i j from
            congrFun (congrFun hX2 i) j]
          exact (hBs_le i j).trans (le_add_of_le_of_nonneg (by exact_mod_cast hn_pos)
            (colmax_entryAbs_nonneg _ j))
        · rw [show Xhat (triEquiv n (Sum.inr (Sum.inr i))) j = (1 : Matrix (Fin n) (Fin n) ℝ) i j
            from congrFun (congrFun hX3 i) j]
          exact (abs_one_matrix_le i j).trans (le_add_of_le_of_nonneg (by exact_mod_cast hn_pos)
            (colmax_entryAbs_nonneg _ j))
    exact div_one_sub_le hge <| colmax_le_iff.mpr fun i ↦ by
      rw [Matrix.entryAbs_apply, ← abs_neg (gemmError A_s B_s X₁ i j), ← hres1 i j]
      exact (hB_trsm (triEquiv n (Sum.inl i)) j).trans (mul_le_mul_of_nonneg_left
        (by simpa only [one_mul] using
          mul_le_mul (hrT i) hcol_X (colmax_entryAbs_nonneg Xhat j) zero_le_one)
        (mul_nonneg hg heps))
  rw [isGemmGradeB_iff]; intro i j
  have hdA_mul : ∀ k, dA i * A_s i k = A i k := fun k ↦ mul_ite_div_eq
    (by simpa only [Matrix.entryAbs_apply] using le_rowmax (Matrix.entryAbs A) i k)
  have hdB_mul : ∀ k, B_s k j * dB j = B k j := fun k ↦ (mul_comm _ _).trans <|
    mul_ite_div_eq (by simpa only [Matrix.entryAbs_apply] using le_colmax (Matrix.entryAbs B) k j)
  have hE_ij : gemmError A B (trsmToGemmB trsm A B) i j =
      dA i * gemmError A_s B_s X₁ i j * dB j := by
    simp only [trsmToGemmB, hn0, ↓reduceDIte, gemmError_apply, Matrix.of_apply]
    rw [Matrix.mul_apply, Matrix.mul_apply,
      show ∑ k : Fin n, A i k * B k j = dA i * (∑ k : Fin n, A_s i k * B_s k j) * dB j by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← hdA_mul k, ← hdB_mul k]; ring]; ring
  rw [hE_ij, abs_mul, abs_mul, abs_of_nonneg (rowmax_entryAbs_nonneg A i),
    abs_of_nonneg (colmax_entryAbs_nonneg B j)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (((Matrix.entryAbs_apply
    (gemmError A_s B_s X₁) i j).symm.trans_le (le_colmax (Matrix.entryAbs (gemmError A_s B_s X₁))
    i j)).trans (hEs j)) (rowmax_entryAbs_nonneg A i))
    (colmax_entryAbs_nonneg B j)).trans_eq (by ring)

/-- Repaired Grade `A` bound for `trsmToGemmA`: factor `2 * g / (1 - g * eps)`. -/
theorem isGemmGradeA_trsmToGemmA
    (trsm : ∀ {m p : ℕ}, Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin p) ℝ →
      Matrix (Fin m) (Fin p) ℝ) {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {g eps : ℝ}
    (hg : 0 ≤ g) (heps : 0 ≤ eps) (hge : g * eps < 1)
    (htrsm : let Xhat := trsm (trsmToGemmMat A B) (trsmToGemmRhs n)
      IsTrsmGradeA g eps (trsmToGemmMat A B) (trsmToGemmRhs n) Xhat ∧
        trsmToGemmBlock2 Xhat = B ∧ trsmToGemmBlock3 Xhat = 1) :
    IsGemmGradeA (2 * g / (1 - g * eps)) eps A B (trsmToGemmA trsm A B) := by
  rw [isGemmGradeA_iff]; intro i j; rcases htrsm with ⟨hA_trsm, hX2, hX3⟩
  let Xhat := trsm (trsmToGemmMat A B) (trsmToGemmRhs n); let X₁ := trsmToGemmBlock1 Xhat
  obtain ⟨hres1, _, _, habs⟩ := trsmToGemm_residual_top A B Xhat hX2 hX3
  have hX1_abs : |trsmToGemmBlock1 Xhat i j| ≤
      (Matrix.entryAbs A * Matrix.entryAbs B) i j + |gemmError A B X₁ i j| :=
    (abs_le_mul_add_gemmError A B X₁ i j).trans (add_le_add
      (by rw [← Matrix.entryAbs_apply]; exact Matrix.entryAbs_mul_le A B i j) le_rfl)
  have hstep := hA_trsm (triEquiv n (Sum.inl i)) j; rw [hres1 i j, abs_neg, habs i j] at hstep
  exact (div_one_sub_le (C := 2 * (Matrix.entryAbs A * Matrix.entryAbs B) i j) hge <|
    hstep.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hg heps))).trans_eq (by ring)

private def ones2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
private theorem abs_two_div_sub_two {eps : ℝ} (h0 : 0 < eps) (h1 : eps < 1) :
    |2 / (1 - eps) - (2 : ℝ)| = 2 * eps / (1 - eps) := by
  rw [show 2 / (1 - eps) - (2 : ℝ) = 2 * eps / (1 - eps) by field_simp; ring,
    abs_of_pos (by positivity)]
private theorem fin2_ones_trsm_props {eps : ℝ} (h0 : 0 < eps) (h1 : eps < 1) :
    let X₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 2 / (1 - eps)
    let Xhat := trsmToGemmSol X₁ ones2
    Matrix.maxNorm ones2 = 1 ∧ (∀ i, rowmax (Matrix.entryAbs ones2) i = 1) ∧
    (∀ j, colmax (Matrix.entryAbs ones2) j = 1) ∧ (∀ i j, (ones2 * ones2) i j = 2) ∧
    trsmToGemmBlock1 Xhat = X₁ ∧ trsmToGemmBlock2 Xhat = ones2 ∧ trsmToGemmBlock3 Xhat = 1 ∧
    IsTrsmGradeC 1 eps (trsmToGemmMat ones2 ones2) (trsmToGemmRhs 2) Xhat ∧
    IsTrsmGradeB 1 eps (trsmToGemmMat ones2 ones2) (trsmToGemmRhs 2) Xhat := by
  intro X₁ Xhat
  have hmaxO : Matrix.maxNorm ones2 = 1 := le_antisymm ((Matrix.maxNorm_le_iff zero_le_one).mpr
    fun _ _ ↦ by simp [ones2]) (by simpa [ones2] using Matrix.abs_apply_le_maxNorm ones2 0 0)
  have hdR : ∀ i, rowmax (Matrix.entryAbs ones2) i = 1 := fun i ↦ le_antisymm
    (rowmax_le_iff.mpr fun _ ↦ by simp [ones2])
    (by simpa [ones2] using le_rowmax ones2.entryAbs i 0)
  have hdC : ∀ j, colmax (Matrix.entryAbs ones2) j = 1 := fun j ↦ le_antisymm
    (colmax_le_iff.mpr fun _ ↦ by simp [ones2])
    (by simpa [ones2] using le_colmax ones2.entryAbs 0 j)
  have hOO : ∀ i j, (ones2 * ones2) i j = 2 := fun i j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [ones2]; norm_num
  have hb1 : trsmToGemmBlock1 Xhat = X₁ := by ext i j; simp [trsmToGemmBlock1, Xhat, trsmToGemmSol]
  have hb2 : trsmToGemmBlock2 Xhat = ones2 := by
    ext i j; simp [trsmToGemmBlock2, Xhat, trsmToGemmSol]
  have hb3 : trsmToGemmBlock3 Xhat = 1 := by ext i j; simp [trsmToGemmBlock3, Xhat, trsmToGemmSol]
  obtain ⟨hres1, hres2, hres3, _⟩ := trsmToGemm_residual_top ones2 ones2 Xhat hb2 hb3
  have hpos : 0 < 2 / (1 - eps) := by positivity
  have herr := abs_two_div_sub_two h0 h1
  refine ⟨hmaxO, hdR, hdC, hOO, hb1, hb2, hb3, ?_, ?_⟩
  · rw [isTrsmGradeC_iff]
    have hres_le : Matrix.maxNorm (trsmResidual (trsmToGemmMat ones2 ones2) (trsmToGemmRhs 2)
        Xhat) ≤ 2 * eps / (1 - eps) := (Matrix.maxNorm_le_iff (by positivity)).mpr fun r j ↦ by
      obtain ⟨x, rfl⟩ := (triEquiv 2).surjective r; rcases x with i | (i | i)
      · rw [hres1 i j, abs_neg, gemmError_apply, hb1, hOO i j]; simpa [X₁] using herr.le
      · rw [hres2 i j, abs_zero]; positivity
      · rw [hres3 i j, abs_zero]; positivity
    have hX1 : 2 / (1 - eps) ≤ Matrix.maxNorm Xhat := by
      have h00 := Matrix.abs_apply_le_maxNorm Xhat (triEquiv 2 (Sum.inl 0)) 0
      rwa [show Xhat (triEquiv 2 (Sum.inl 0)) 0 = 2 / (1 - eps) from congrFun (congrFun hb1 0) 0,
        abs_of_pos hpos] at h00
    have hT1 : 1 ≤ Matrix.maxNorm (trsmToGemmMat ones2 ones2) := by
      simpa [trsmToGemmMat_diag ones2 ones2 0] using
        Matrix.abs_apply_le_maxNorm (trsmToGemmMat ones2 ones2) 0 0
    calc _ ≤ 2 * eps / (1 - eps) := hres_le
      _ = 1 * eps * (1 * (2 / (1 - eps))) := by ring
      _ ≤ _ := by gcongr
  · intro r j; obtain ⟨x, rfl⟩ := (triEquiv 2).surjective r
    have hrow_ge : 1 ≤ rowmax (Matrix.entryAbs (trsmToGemmMat ones2 ones2)) (triEquiv 2 x) := by
      simpa [trsmToGemmMat_diag ones2 ones2 (triEquiv 2 x)] using
        le_rowmax (Matrix.entryAbs (trsmToGemmMat ones2 ones2)) (triEquiv 2 x) (triEquiv 2 x)
    have hcol_ge : 2 / (1 - eps) ≤ colmax (Matrix.entryAbs Xhat) j := by
      have hc := le_colmax (Matrix.entryAbs Xhat) (triEquiv 2 (Sum.inl 0)) j
      rwa [Matrix.entryAbs_apply, show Xhat (triEquiv 2 (Sum.inl 0)) j = 2 / (1 - eps) from
        congrFun (congrFun hb1 0) j, abs_of_pos hpos] at hc
    rcases x with i | (i | i)
    · rw [hres1 i j, abs_neg, gemmError_apply, hb1, hOO i j]; simp only [X₁, Matrix.of_apply, herr]
      calc _ = 1 * eps * (1 * (2 / (1 - eps))) := by ring
        _ ≤ _ := by gcongr
    all_goals
      first | rw [hres2 i j, abs_zero] | rw [hres3 i j, abs_zero]
      exact mul_nonneg (mul_nonneg zero_le_one h0.le)
        (mul_nonneg (rowmax_entryAbs_nonneg _ _) (colmax_entryAbs_nonneg _ _))
/-- Counterexample refuting the literal TRSM-to-GEMM Grade `C` bound `‖E‖ ≤ g * eps * ‖A‖ * ‖B‖`. -/
theorem exists_trsmToGemmC_literal_bound_fails {eps : ℝ} (h0 : 0 < eps) (h1 : eps < 1) :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, ∃ Xhat : Matrix (Fin (3 * 2)) (Fin 2) ℝ,
      IsTrsmGradeC 1 eps (trsmToGemmMat A B) (trsmToGemmRhs 2) Xhat ∧
      trsmToGemmBlock2 Xhat = B ∧ trsmToGemmBlock3 Xhat = 1 ∧
      ∀ trsm, trsm (trsmToGemmMat A B) (trsmToGemmRhs 2) = Xhat →
        ¬ IsGemmGradeC 1 eps A B (trsmToGemmC trsm A B) := by
  let X₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 2 / (1 - eps)
  obtain ⟨hmaxO, _, _, hOO, hb1, hb2, hb3, hTC, _⟩ := fin2_ones_trsm_props h0 h1
  refine ⟨ones2, ones2, trsmToGemmSol X₁ ones2, hTC, hb2, hb3, fun trsm htrsm hC ↦ ?_⟩
  have heq : trsmToGemmC trsm ones2 ones2 = X₁ := by
    dsimp only [trsmToGemmC]; rw [hmaxO]
    simp only [one_ne_zero, or_self, ↓reduceIte, one_div, inv_one, one_smul, one_mul, htrsm]
    exact hb1
  rw [isGemmGradeC_iff, heq, hmaxO] at hC; have h00 := (Matrix.abs_apply_le_maxNorm _ 0 0).trans hC
  rw [gemmError_apply, hOO 0 0] at h00; simp only [X₁, Matrix.of_apply] at h00
  rw [abs_two_div_sub_two h0 h1] at h00
  have : 2 * eps ≤ eps * (1 - eps) := (div_le_iff₀ (by linarith)).mp (by linarith); nlinarith
/-- Counterexample refuting the literal TRSM-to-GEMM Grade `B` bound. -/
theorem exists_trsmToGemmB_literal_bound_fails {eps : ℝ} (h0 : 0 < eps) (h1 : eps < 1) :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, ∃ Xhat : Matrix (Fin (3 * 2)) (Fin 2) ℝ,
      IsTrsmGradeB 1 eps (trsmToGemmMat A B) (trsmToGemmRhs 2) Xhat ∧
      trsmToGemmBlock2 Xhat = B ∧ trsmToGemmBlock3 Xhat = 1 ∧
      ∀ trsm, trsm (trsmToGemmMat A B) (trsmToGemmRhs 2) = Xhat →
        ¬ IsGemmGradeB 1 eps A B (trsmToGemmB trsm A B) := by
  let X₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 2 / (1 - eps)
  obtain ⟨_, hdR, hdC, hOO, hb1, hb2, hb3, _, hTB⟩ := fin2_ones_trsm_props h0 h1
  refine ⟨ones2, ones2, trsmToGemmSol X₁ ones2, hTB, hb2, hb3, fun trsm htrsm hB ↦ ?_⟩
  have heq : trsmToGemmB trsm ones2 ones2 = X₁ := by
    dsimp only [trsmToGemmB]; ext i j
    simp only [Nat.succ_ne_zero, ↓reduceDIte, hdR, hdC, one_ne_zero, ↓reduceIte, div_one,
      one_mul, mul_one, Matrix.of_apply]
    rw [show (Matrix.of fun i k ↦ ones2 i k) = ones2 from rfl, htrsm]
    exact congrFun (congrFun hb1 i) j
  rw [isGemmGradeB_iff] at hB; have h00 := hB 0 0
  rw [heq, gemmError_apply, hOO 0 0, hdR 0, hdC 0] at h00
  simp only [X₁, Matrix.of_apply] at h00; rw [abs_two_div_sub_two h0 h1] at h00
  have : 2 * eps ≤ eps * (1 - eps) := (div_le_iff₀ (by linarith)).mp (by linarith); nlinarith
/-- Counterexample refuting the literal TRSM-to-GEMM Grade `A` bound `|E| ≤ (2n - 1) * g * eps *
(|A| * |B|)`. -/
theorem exists_trsmToGemmA_literal_bound_fails {eps : ℝ} (h0 : 0 < eps) (h1 : eps < 1) :
    ∃ A B : Matrix (Fin 1) (Fin 1) ℝ, ∃ Xhat : Matrix (Fin (3 * 1)) (Fin 1) ℝ,
      IsTrsmGradeA 1 eps (trsmToGemmMat A B) (trsmToGemmRhs 1) Xhat ∧
      trsmToGemmBlock2 Xhat = B ∧ trsmToGemmBlock3 Xhat = 1 ∧
      ∀ trsm, trsm (trsmToGemmMat A B) (trsmToGemmRhs 1) = Xhat →
        ¬ IsGemmGradeA (2 * (1 : ℝ) - 1) eps A B (trsmToGemmA trsm A B) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let X₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 + 2 * eps / (1 - eps)
  let Xhat := trsmToGemmSol X₁ A
  have hb1 : trsmToGemmBlock1 Xhat = X₁ := by ext i j; simp [trsmToGemmBlock1, Xhat, trsmToGemmSol]
  have hb2 : trsmToGemmBlock2 Xhat = A := by ext i j; simp [trsmToGemmBlock2, Xhat, trsmToGemmSol]
  have hb3 : trsmToGemmBlock3 Xhat = 1 := by ext i j; simp [trsmToGemmBlock3, Xhat, trsmToGemmSol]
  obtain ⟨hres1, hres2, hres3, habs⟩ := trsmToGemm_residual_top A A Xhat hb2 hb3
  have habs_AA : (Matrix.entryAbs A * Matrix.entryAbs A) 0 0 = 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_one]; simp [A]
  have herr : |(1 + 2 * eps / (1 - eps)) - 1| = 2 * eps / (1 - eps) := by
    rw [show (1 + 2 * eps / (1 - eps)) - 1 = 2 * eps / (1 - eps) by ring,
      abs_of_pos (by positivity)]
  refine ⟨A, A, Xhat, ?_, hb2, hb3, fun trsm htrsm hA ↦ ?_⟩
  · intro r j; obtain ⟨x, rfl⟩ := (triEquiv 1).surjective r; rcases x with i | (i | i)
    · have : i = 0 := Fin.ext (by omega); have : j = 0 := Fin.ext (by omega); subst_vars
      rw [hres1 0 0, abs_neg, habs 0 0, gemmError_apply, hb1, habs_AA]
      simp only [X₁, A, Matrix.mul_one, Matrix.one_apply_eq, Matrix.of_apply]
      rw [abs_of_pos (by positivity : 0 < 1 + 2 * eps / (1 - eps)), herr]
      linarith [show 1 * eps * (1 + 2 * eps / (1 - eps) + 1) = 2 * eps / (1 - eps) by
        field_simp; ring]
    all_goals
      first | rw [hres2 i j, abs_zero] | rw [hres3 i j, abs_zero]
      exact mul_nonneg (mul_nonneg zero_le_one h0.le) (entryAbs_mul_nonneg _ _ _ _)
  · rw [isGemmGradeA_iff] at hA; have h00 := hA 0 0
    rw [show trsmToGemmA trsm A A = X₁ from by rw [trsmToGemmA, htrsm, hb1],
      gemmError_apply, habs_AA] at h00
    simp only [X₁, A, Matrix.mul_one, Matrix.one_apply_eq, Matrix.of_apply] at h00; rw [herr] at h00
    have : 2 * eps ≤ eps * (1 - eps) := (div_le_iff₀ (by linarith)).mp (by linarith); nlinarith

end TrsmToGemm

/-! ### Section 7: Other BLAS 3-like operations (`TRMM`, `GEMMTR`, `SYRK`, `SYR2K`) -/

section OtherBlas3

/-- Lower-triangular projection (`M i j` for `j ≤ i`, `0` otherwise). -/
def lowerTriMask {I : Type*} [LinearOrder I] (M : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ if j ≤ i then M i j else 0
/-- Entrywise expansion of `lowerTriMask`. -/
@[simp, grind =] theorem lowerTriMask_apply {I : Type*} [LinearOrder I] (M : Matrix I I ℝ)
    (i j : I) : lowerTriMask M i j = if j ≤ i then M i j else 0 := by rfl
/-- `lowerTriMask M` is structurally lower triangular. -/
theorem lowerTriMask_isLowerTriangular {I : Type*} [LinearOrder I] (M : Matrix I I ℝ) :
    (lowerTriMask M).IsLowerTriangular := fun _ _ h ↦ by
  simp only [lowerTriMask_apply]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_le.mpr h)
/-- Upper-triangular projection (`M i j` for `i ≤ j`, `0` otherwise). -/
def upperTriMask {I : Type*} [LinearOrder I] (M : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then M i j else 0
/-- Entrywise expansion of `upperTriMask`. -/
@[simp, grind =] theorem upperTriMask_apply {I : Type*} [LinearOrder I] (M : Matrix I I ℝ)
    (i j : I) : upperTriMask M i j = if i ≤ j then M i j else 0 := by rfl
/-- `upperTriMask M` is structurally upper triangular. -/
theorem upperTriMask_isUpperTriangular {I : Type*} [LinearOrder I] (M : Matrix I I ℝ) :
    (upperTriMask M).IsUpperTriangular := fun _ _ h ↦ by
  simp only [upperTriMask_apply]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_le.mpr h)
/-- Lower-triangle symmetrization (`M i j` for `j ≤ i`, `M j i` otherwise). -/
def symmetrizeLower {I : Type*} [LinearOrder I] (M : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ if j ≤ i then M i j else M j i
/-- Entrywise expansion of `symmetrizeLower`. -/
@[simp, grind =] theorem symmetrizeLower_apply {I : Type*} [LinearOrder I] (M : Matrix I I ℝ)
    (i j : I) : symmetrizeLower M i j = if j ≤ i then M i j else M j i := by rfl
/-- `symmetrizeLower M` is structurally symmetric. -/
theorem symmetrizeLower_isSymm {I : Type*} [LinearOrder I] (M : Matrix I I ℝ) :
    (symmetrizeLower M).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, symmetrizeLower_apply]
  split_ifs with h1 h2 h3
  · rw [le_antisymm h1 h2]
  · rfl
  · rfl
  · exact absurd (le_total i j) (not_or.mpr ⟨h1, h3⟩)
/-- Triangular matrix-matrix product `TRMM(T, B) = gemm T B`. -/
def trmm {I K : Type*} (gemm : Matrix I I ℝ → Matrix I K ℝ → Matrix I K ℝ)
    (T : Matrix I I ℝ) (B : Matrix I K ℝ) : Matrix I K ℝ := gemm T B
/-- Triangular GEMM update `GEMMTR`: upper or lower triangle of `gemm A B`. -/
def gemmtr {I J : Type*} [LinearOrder I] (upper : Bool)
    (gemm : Matrix I J ℝ → Matrix J I ℝ → Matrix I I ℝ) (A : Matrix I J ℝ) (B : Matrix J I ℝ) :
    Matrix I I ℝ := if upper then upperTriMask (gemm A B) else lowerTriMask (gemm A B)
/-- Symmetric rank-`k` update `SYRK(A) = symmetrizeLower (gemm A Aᵀ)`. -/
def syrk {I J : Type*} [LinearOrder I] (gemm : Matrix I J ℝ → Matrix J I ℝ → Matrix I I ℝ)
    (A : Matrix I J ℝ) : Matrix I I ℝ := symmetrizeLower (gemm A A.transpose)
/-- Definitional expansion of `syrk`. -/
theorem syrk_def {I J : Type*} [LinearOrder I]
    (gemm : Matrix I J ℝ → Matrix J I ℝ → Matrix I I ℝ) (A : Matrix I J ℝ) :
    syrk gemm A = symmetrizeLower (gemm A A.transpose) := by rfl
/-- Symmetric rank-`2k` update `SYR2K(A, B) = symmetrizeLower (gemm A Bᵀ + gemm B Aᵀ)`. -/
def syr2k {I J : Type*} [LinearOrder I] (gemm : Matrix I J ℝ → Matrix J I ℝ → Matrix I I ℝ)
    (A B : Matrix I J ℝ) : Matrix I I ℝ := symmetrizeLower (gemm A B.transpose + gemm B A.transpose)
/-- Upper `gemmtr` is structurally upper triangular. -/
theorem gemmtr_true_isUpperTriangular {I J : Type*} [LinearOrder I]
    (gemm : Matrix I J ℝ → Matrix J I ℝ → Matrix I I ℝ) (A : Matrix I J ℝ) (B : Matrix J I ℝ) :
    (gemmtr true gemm A B).IsUpperTriangular := upperTriMask_isUpperTriangular _
/-- Lower `gemmtr` is structurally lower triangular. -/
theorem gemmtr_false_isLowerTriangular {I J : Type*} [LinearOrder I]
    (gemm : Matrix I J ℝ → Matrix J I ℝ → Matrix I I ℝ) (A : Matrix I J ℝ) (B : Matrix J I ℝ) :
    (gemmtr false gemm A B).IsLowerTriangular := lowerTriMask_isLowerTriangular _
/-- `syrk gemm A` is structurally symmetric. -/
theorem syrk_isSymm {I J : Type*} [LinearOrder I]
    (gemm : Matrix I J ℝ → Matrix J I ℝ → Matrix I I ℝ) (A : Matrix I J ℝ) :
    (syrk gemm A).IsSymm := symmetrizeLower_isSymm _
/-- `syr2k gemm A B` is structurally symmetric. -/
theorem syr2k_isSymm {I J : Type*} [LinearOrder I]
    (gemm : Matrix I J ℝ → Matrix J I ℝ → Matrix I I ℝ) (A B : Matrix I J ℝ) :
    (syr2k gemm A B).IsSymm := symmetrizeLower_isSymm _
private theorem maxNorm_transpose {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℝ) :
    Matrix.maxNorm M.transpose = Matrix.maxNorm M := le_antisymm
  ((Matrix.maxNorm_le_iff (Matrix.maxNorm_nonneg M)).mpr fun i j ↦
    Matrix.abs_apply_le_maxNorm M j i)
  ((Matrix.maxNorm_le_iff (Matrix.maxNorm_nonneg _)).mpr fun i j ↦
    Matrix.abs_apply_le_maxNorm M.transpose j i)
private theorem colmax_entryAbs_transpose {I J : Type*} [Fintype J] [Nonempty J]
    (M : Matrix I J ℝ) (k : I) :
    colmax (Matrix.entryAbs M.transpose) k = rowmax (Matrix.entryAbs M) k := by
  rw [colmax_def, rowmax_def]; simp only [Matrix.entryAbs_apply, Matrix.transpose_apply]
private theorem symmetrizeLower_sub_symm_le {I : Type*} [LinearOrder I]
    (M E : Matrix I I ℝ) (hE : E.IsSymm) (B : I → I → ℝ) (hB : ∀ i k, B k i = B i k)
    (hb : ∀ i k, |M i k - E i k| ≤ B i k) (i k : I) : |symmetrizeLower M i k - E i k| ≤ B i k := by
  simp only [symmetrizeLower_apply]; split_ifs
  · exact hb i k
  · rw [← congrFun (congrFun hE i) k, ← hB i k]; exact hb k i
/-- `trmm` preserves GEMM Grade `A`, `B`, and `C` with the same factor `f`. -/
theorem trmm_preserves_grades {I K : Type*} [Fintype I] [Fintype K] [Nonempty I]
    (gemm : Matrix I I ℝ → Matrix I K ℝ → Matrix I K ℝ) (T : Matrix I I ℝ) (B : Matrix I K ℝ)
    {f eps : ℝ} : (IsGemmGradeA f eps T B (gemm T B) → IsGemmGradeA f eps T B (trmm gemm T B)) ∧
    (IsGemmGradeB f eps T B (gemm T B) → IsGemmGradeB f eps T B (trmm gemm T B)) ∧
    (IsGemmGradeC f eps T B (gemm T B) → IsGemmGradeC f eps T B (trmm gemm T B)) :=
  ⟨fun h ↦ h, fun h ↦ h, fun h ↦ h⟩
/-- `gemmtr` error against `(upper/lower)TriMask (A * B)` is bounded entrywise by
`|gemmError A B (gemm A B)|`. -/
theorem gemmtr_error_le {I J : Type*} [LinearOrder I] [Fintype J] (upper : Bool)
    (gemm : Matrix I J ℝ → Matrix J I ℝ → Matrix I I ℝ) (A : Matrix I J ℝ) (B : Matrix J I ℝ)
    (i k : I) : |gemmtr upper gemm A B i k -
      (if upper then upperTriMask (A * B) else lowerTriMask (A * B)) i k| ≤
      |gemmError A B (gemm A B) i k| := by
  cases upper <;> simp only [gemmtr, Bool.false_eq_true, ↓reduceIte, lowerTriMask_apply,
    upperTriMask_apply, gemmError_apply] <;> split_ifs <;> simp [abs_nonneg]

/-- `syrk` error against `A * Aᵀ` satisfies Grade `A`, `B`, and `C` with the same factor `f`. -/
theorem syrk_error_bounds {I J : Type*} [LinearOrder I] [Fintype I] [Fintype J]
    (gemm : Matrix I J ℝ → Matrix J I ℝ → Matrix I I ℝ) (A : Matrix I J ℝ) {f eps : ℝ} :
    (IsGemmGradeA f eps A A.transpose (gemm A A.transpose) → ∀ i k,
      |syrk gemm A i k - (A * A.transpose) i k| ≤
        f * eps * (Matrix.entryAbs A * Matrix.entryAbs A.transpose) i k) ∧
    (∀ [Nonempty J], IsGemmGradeB f eps A A.transpose (gemm A A.transpose) → ∀ i k,
      |syrk gemm A i k - (A * A.transpose) i k| ≤
        f * eps * (rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs A.transpose) k)) ∧
    (IsGemmGradeC f eps A A.transpose (gemm A A.transpose) → Matrix.maxNorm (syrk gemm A -
      A * A.transpose) ≤ f * eps * (Matrix.maxNorm A * Matrix.maxNorm A.transpose)) := by
  have hsymm : (A * A.transpose).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine ⟨fun hA i k ↦ symmetrizeLower_sub_symm_le _ (A * A.transpose) hsymm
      (fun a b ↦ f * eps * (Matrix.entryAbs A * Matrix.entryAbs A.transpose) a b) (fun a b ↦ by
        rw [Matrix.mul_apply, Matrix.mul_apply]; exact congrArg _ (Finset.sum_congr rfl fun j _ ↦
          by simp only [Matrix.entryAbs_apply, Matrix.transpose_apply]; ring))
      (fun p q ↦ by
        simpa [gemmError_apply] using (isGemmGradeA_iff f eps A A.transpose _).mp hA p q) i k,
    fun [Nonempty J] hB i k ↦ symmetrizeLower_sub_symm_le _ (A * A.transpose) hsymm
      (fun a b ↦ f * eps * (rowmax (Matrix.entryAbs A) a * colmax (Matrix.entryAbs A.transpose) b))
      (fun _ _ ↦ by rw [colmax_entryAbs_transpose, colmax_entryAbs_transpose]; ring)
      (fun p q ↦ by
        simpa [gemmError_apply] using (isGemmGradeB_iff f eps A A.transpose _).mp hB p q)
      i k, fun hC ↦ ?_⟩
  have hC' := (isGemmGradeC_iff f eps A A.transpose (gemm A A.transpose)).mp hC
  exact (Matrix.maxNorm_le_iff (le_trans (Matrix.maxNorm_nonneg _) hC')).mpr fun i k ↦
    symmetrizeLower_sub_symm_le _ (A * A.transpose) hsymm
      (fun _ _ ↦ f * eps * (Matrix.maxNorm A * Matrix.maxNorm A.transpose)) (fun _ _ ↦ rfl)
      (fun p q ↦ by simpa [gemmError_apply] using (Matrix.abs_apply_le_maxNorm _ p q).trans hC') i k

/-- `syr2k` error against `A * Bᵀ + B * Aᵀ` satisfies Grade `A`, `B`, and `C` bounds. -/
theorem syr2k_error_bounds {I J : Type*} [LinearOrder I] [Fintype I] [Fintype J]
    (gemm : Matrix I J ℝ → Matrix J I ℝ → Matrix I I ℝ) (A B : Matrix I J ℝ) {f eps : ℝ} :
    (IsGemmGradeA f eps A B.transpose (gemm A B.transpose) →
      IsGemmGradeA f eps B A.transpose (gemm B A.transpose) → ∀ i k,
      |syr2k gemm A B i k - (A * B.transpose + B * A.transpose) i k| ≤
        f * eps * (Matrix.entryAbs A * Matrix.entryAbs B.transpose +
          Matrix.entryAbs B * Matrix.entryAbs A.transpose) i k) ∧
    (∀ [Nonempty J], IsGemmGradeB f eps A B.transpose (gemm A B.transpose) →
      IsGemmGradeB f eps B A.transpose (gemm B A.transpose) → ∀ i k,
      |syr2k gemm A B i k - (A * B.transpose + B * A.transpose) i k| ≤
        f * eps * (rowmax (Matrix.entryAbs A) i * rowmax (Matrix.entryAbs B) k +
          rowmax (Matrix.entryAbs B) i * rowmax (Matrix.entryAbs A) k)) ∧
    (IsGemmGradeC f eps A B.transpose (gemm A B.transpose) →
      IsGemmGradeC f eps B A.transpose (gemm B A.transpose) →
      Matrix.maxNorm (syr2k gemm A B - (A * B.transpose + B * A.transpose)) ≤
        (2 * f) * eps * (Matrix.maxNorm A * Matrix.maxNorm B)) := by
  have hsymm : (A * B.transpose + B * A.transpose).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, add_comm]
  have herr_pt : ∀ i k, |(gemm A B.transpose + gemm B A.transpose) i k -
      (A * B.transpose + B * A.transpose) i k| ≤
      |gemmError A B.transpose (gemm A B.transpose) i k| +
        |gemmError B A.transpose (gemm B A.transpose) i k| := fun i k ↦ by
    rw [Matrix.add_apply, Matrix.add_apply, gemmError_apply, gemmError_apply,
      show gemm A B.transpose i k + gemm B A.transpose i k - ((A * B.transpose) i k +
        (B * A.transpose) i k) = (gemm A B.transpose i k - (A * B.transpose) i k) +
        (gemm B A.transpose i k - (B * A.transpose) i k) by ring]; exact abs_add_le _ _
  refine ⟨fun hA1 hA2 i k ↦ symmetrizeLower_sub_symm_le _ (A * B.transpose + B * A.transpose) hsymm
      (fun a b ↦ f * eps * (Matrix.entryAbs A * Matrix.entryAbs B.transpose +
        Matrix.entryAbs B * Matrix.entryAbs A.transpose) a b)
      (fun a b ↦ by simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.entryAbs_apply,
        Matrix.transpose_apply]; rw [add_comm]; congr 1; congr 1 <;>
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
      (fun p q ↦ (herr_pt p q).trans ((add_le_add ((isGemmGradeA_iff f eps A B.transpose _).mp hA1
        p q) ((isGemmGradeA_iff f eps B A.transpose _).mp hA2 p q)).trans_eq
        (by rw [Matrix.add_apply]; ring))) i k,
    fun [Nonempty J] hB1 hB2 i k ↦ symmetrizeLower_sub_symm_le _ (A * B.transpose + B * A.transpose)
      hsymm (fun a b ↦ f * eps * (rowmax (Matrix.entryAbs A) a * rowmax (Matrix.entryAbs B) b +
        rowmax (Matrix.entryAbs B) a * rowmax (Matrix.entryAbs A) b)) (fun _ _ ↦ by ring)
      (fun p q ↦ (herr_pt p q).trans ((add_le_add ((isGemmGradeB_iff f eps A B.transpose _).mp hB1
        p q) ((isGemmGradeB_iff f eps B A.transpose _).mp hB2 p q)).trans_eq
        (by rw [colmax_entryAbs_transpose, colmax_entryAbs_transpose]; ring))) i k,
    fun hC1 hC2 ↦ ?_⟩
  have hC1' := (isGemmGradeC_iff f eps A B.transpose (gemm A B.transpose)).mp hC1
  have hC2' := (isGemmGradeC_iff f eps B A.transpose (gemm B A.transpose)).mp hC2
  have hnn : 0 ≤ (2 * f) * eps * (Matrix.maxNorm A * Matrix.maxNorm B) := by
    have h1 := le_trans (Matrix.maxNorm_nonneg _) hC1'; rw [maxNorm_transpose] at h1; linarith
  refine (Matrix.maxNorm_le_iff hnn).mpr fun i k ↦ symmetrizeLower_sub_symm_le _
    (A * B.transpose + B * A.transpose) hsymm (fun _ _ ↦ (2 * f) * eps *
      (Matrix.maxNorm A * Matrix.maxNorm B)) (fun _ _ ↦ rfl) (fun p q ↦ (herr_pt p q).trans
        ((add_le_add ((Matrix.abs_apply_le_maxNorm _ p q).trans hC1')
          ((Matrix.abs_apply_le_maxNorm _ p q).trans hC2')).trans_eq
          (by rw [maxNorm_transpose B, maxNorm_transpose A]; ring))) i k

end OtherBlas3

end Papers.arxiv_2609_12307
