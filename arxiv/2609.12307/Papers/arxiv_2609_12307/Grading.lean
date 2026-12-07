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

public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Multiplication Error Grades and Scaling Properties

Formalization of the three-tier GEMM accuracy grading hierarchy (`A`, `B`, `C`), classical
floating-point compliance, diagonal scaling invariance and counterexamples, Dumitrescu's outer
diagonal scaling upgrade (`C` to `B`), and the Ballard–Benson–Druinsky–Lipshitz–Schwartz inner
diagonal scaling norm-reduction bound, proved under standard Lean axioms.

## Main declarations

- **Row and column maxima**: `rowmax`, `colmax`, with lattice characterization lemmas
  (`le_rowmax`, `le_colmax`, `rowmax_le_iff`, `colmax_le_iff`, `exists_eq_rowmax`,
  `exists_eq_colmax`) and entrywise absolute-value / diagonal scaling properties.
- **GEMM error grades**: `gemmError`, `IsGemmGradeA`, `IsGemmGradeB`, `IsGemmGradeC`.
- **Strict grading hierarchy**: `entryAbs_mul_le_card_mul_rowmax_colmax`,
  `rowmax_mul_colmax_le_maxNorm`, `IsGemmGradeA.isGemmGradeB`, `IsGemmGradeB.isGemmGradeC`,
  `IsGemmGradeA.isGemmGradeC`, and strict `Fin 2` separation witnesses
  `exists_gradeB_not_gradeA` and `exists_gradeC_not_gradeB`.
- **Conventional floating-point GEMM**: `isGemmGradeA_flMatMul`.
- **Diagonal scaling**: `IsGemmGradeA.of_outer_diagonal_scaling`,
  `IsGemmGradeA.of_inner_diagonal_scaling`, `IsGemmGradeB.of_outer_diagonal_scaling`, and
  `exists_gradeB_inner_scaling_not_gradeB`.
- **Dumitrescu outer-scaling upgrade**: `dumitrescuLeftScale`, `dumitrescuRightScale`,
  `dumitrescuMatMul`, `isGemmGradeB_dumitrescuMatMul`.
- **Ballard et al. inner-scaling bound**: `ballardInnerLeftZeroed`, `ballardInnerRightZeroed`,
  `ballardInnerScale`, `ballardInnerLeftZeroed_mul_ballardInnerRightZeroed`,
  `maxNorm_ballardInnerScale_mul_le`, and `exists_ballardInnerScale_strict_lt`.

## Source correspondence

- `main_v3_long-version.tex` (arXiv:2609.12307v1):
  - Table 1 (`\label{tab:notation-grades}`): `gemmError`, `IsGemmGradeA`, `IsGemmGradeB`,
    `IsGemmGradeC`.
  - Section 3 (`\label{sec:grading}`): `rowmax`, `colmax`, the strict implication hierarchy
    `A ⇒ B ⇒ C`, conventional floating-point Grade `A` compliance, outer and inner diagonal
    scaling invariance properties, Dumitrescu's outer-scaling `C → B` upgrade, and Ballard et al.'s
    inner-scaling max-norm bound.

-/

public section

namespace Papers.arxiv_2609_12307

/-! ### Private matrix-diagonal and `Fin 2` helpers -/

section Helpers

private theorem diagonal_mul_apply {I J : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℝ) (A : Matrix I J ℝ) (i : I) (j : J) :
    (Matrix.diagonal d * A) i j = d i * A i j :=
  Matrix.diagonal_mul d A i j

private theorem mul_diagonal_apply {I J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) (d : J → ℝ) (i : I) (j : J) :
    (A * Matrix.diagonal d) i j = A i j * d j :=
  Matrix.mul_diagonal d A i j

private theorem outer_scaled_mul_apply {I J K : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype K] [DecidableEq K]
    (d₁ : I → ℝ) (d₂ : K → ℝ) (A : Matrix I J ℝ) (B : Matrix J K ℝ) (i : I) (k : K) :
    ((Matrix.diagonal d₁ * A) * (B * Matrix.diagonal d₂)) i k =
      d₁ i * (A * B) i k * d₂ k := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [diagonal_mul_apply, mul_diagonal_apply]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem outer_scaled_entryAbs_mul_apply {I J K : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype K] [DecidableEq K]
    (d₁ : I → ℝ) (d₂ : K → ℝ) (A : Matrix I J ℝ) (B : Matrix J K ℝ) (i : I) (k : K) :
    (Matrix.entryAbs (Matrix.diagonal d₁ * A) *
      Matrix.entryAbs (B * Matrix.diagonal d₂)) i k =
      |d₁ i| * (Matrix.entryAbs A * Matrix.entryAbs B) i k * |d₂ k| := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.entryAbs_apply, diagonal_mul_apply, mul_diagonal_apply, abs_mul]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem inner_scaled_mul_eq {I J K : Type*} [Fintype J] [DecidableEq J]
    (d₃ : J → ℝ) (hd₃ : ∀ j, d₃ j ≠ 0) (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    (A * Matrix.diagonal d₃) * (Matrix.diagonal (fun j ↦ (d₃ j)⁻¹) * B) = A * B := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_diagonal_apply, diagonal_mul_apply]
  calc A i j * d₃ j * ((d₃ j)⁻¹ * B j k)
      = A i j * (d₃ j * (d₃ j)⁻¹) * B j k := by ring
    _ = A i j * B j k := by rw [mul_inv_cancel₀ (hd₃ j), mul_one]

private theorem inner_scaled_entryAbs_mul_eq {I J K : Type*} [Fintype J] [DecidableEq J]
    (d₃ : J → ℝ) (hd₃ : ∀ j, d₃ j ≠ 0) (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    Matrix.entryAbs (A * Matrix.diagonal d₃) *
        Matrix.entryAbs (Matrix.diagonal (fun j ↦ (d₃ j)⁻¹) * B) =
      Matrix.entryAbs A * Matrix.entryAbs B := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.entryAbs_apply, Matrix.entryAbs_apply, Matrix.entryAbs_apply,
    Matrix.entryAbs_apply, mul_diagonal_apply, diagonal_mul_apply, abs_mul, abs_mul, abs_inv]
  calc |A i j| * |d₃ j| * (|d₃ j|⁻¹ * |B j k|)
      = |A i j| * (|d₃ j| * |d₃ j|⁻¹) * |B j k| := by ring
    _ = |A i j| * |B j k| := by rw [mul_inv_cancel₀ (abs_ne_zero.mpr (hd₃ j)), mul_one]

private theorem fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  rcases j with ⟨_ | _ | _, h⟩
  · left; rfl
  · right; rfl
  · exact absurd h (by omega)

end Helpers

/-! ### Row and column maxima -/

section RowColMax

variable {I J : Type*}

/-- Entrywise row maximum of a real matrix `M`, returning `max_j M i j` for each row `i`. -/
def rowmax [Fintype J] [Nonempty J] (M : Matrix I J ℝ) (i : I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ M i j)

/-- Entrywise column maximum of a real matrix `M`, returning `max_i M i j` for each column `j`. -/
def colmax [Fintype I] [Nonempty I] (M : Matrix I J ℝ) (j : J) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ M i j)

/-- Definitional expansion of `rowmax`. -/
theorem rowmax_def [Fintype J] [Nonempty J] (M : Matrix I J ℝ) (i : I) :
    rowmax M i = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ M i j) := by rfl

/-- Definitional expansion of `colmax`. -/
theorem colmax_def [Fintype I] [Nonempty I] (M : Matrix I J ℝ) (j : J) :
    colmax M j = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ M i j) := by rfl

/-- Every entry in row `i` is bounded above by `rowmax M i`. -/
theorem le_rowmax [Fintype J] [Nonempty J] (M : Matrix I J ℝ) (i : I) (j : J) :
    M i j ≤ rowmax M i :=
  Finset.le_sup' (fun j ↦ M i j) (Finset.mem_univ j)

/-- Every entry in column `j` is bounded above by `colmax M j`. -/
theorem le_colmax [Fintype I] [Nonempty I] (M : Matrix I J ℝ) (i : I) (j : J) :
    M i j ≤ colmax M j :=
  Finset.le_sup' (fun i ↦ M i j) (Finset.mem_univ i)

/-- Characterization of upper bounds on `rowmax M i`. -/
theorem rowmax_le_iff [Fintype J] [Nonempty J] {M : Matrix I J ℝ} {i : I} {r : ℝ} :
    rowmax M i ≤ r ↔ ∀ j, M i j ≤ r := by
  rw [rowmax_def, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- Characterization of upper bounds on `colmax M j`. -/
theorem colmax_le_iff [Fintype I] [Nonempty I] {M : Matrix I J ℝ} {j : J} {r : ℝ} :
    colmax M j ≤ r ↔ ∀ i, M i j ≤ r := by
  rw [colmax_def, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- There exists a column index `j` attaining `rowmax M i`. -/
theorem exists_eq_rowmax [Fintype J] [Nonempty J] (M : Matrix I J ℝ) (i : I) :
    ∃ j : J, rowmax M i = M i j := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ M i j)
  exact ⟨j, hj⟩

/-- There exists a row index `i` attaining `colmax M j`. -/
theorem exists_eq_colmax [Fintype I] [Nonempty I] (M : Matrix I J ℝ) (j : J) :
    ∃ i : I, colmax M j = M i j := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ M i j)
  exact ⟨i, hi⟩

/-- `rowmax (Matrix.entryAbs A) i` is nonnegative. -/
theorem rowmax_entryAbs_nonneg [Fintype J] [Nonempty J] (A : Matrix I J ℝ) (i : I) :
    0 ≤ rowmax (Matrix.entryAbs A) i :=
  le_trans (Matrix.entryAbs_nonneg A i (Classical.arbitrary J)) (le_rowmax _ i _)

/-- `colmax (Matrix.entryAbs A) j` is nonnegative. -/
theorem colmax_entryAbs_nonneg [Fintype I] [Nonempty I] (A : Matrix I J ℝ) (j : J) :
    0 ≤ colmax (Matrix.entryAbs A) j :=
  le_trans (Matrix.entryAbs_nonneg A (Classical.arbitrary I) j) (le_colmax _ _ j)

/-- Row maxima of entrywise magnitudes are bounded by `Matrix.maxNorm`. -/
theorem rowmax_entryAbs_le_maxNorm [Fintype I] [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (i : I) :
    rowmax (Matrix.entryAbs A) i ≤ Matrix.maxNorm A :=
  rowmax_le_iff.mpr fun j ↦ by
    rw [Matrix.entryAbs_apply]
    exact Matrix.abs_apply_le_maxNorm A i j

/-- Column maxima of entrywise magnitudes are bounded by `Matrix.maxNorm`. -/
theorem colmax_entryAbs_le_maxNorm [Fintype I] [Fintype J] [Nonempty I]
    (A : Matrix I J ℝ) (j : J) :
    colmax (Matrix.entryAbs A) j ≤ Matrix.maxNorm A :=
  colmax_le_iff.mpr fun i ↦ by
    rw [Matrix.entryAbs_apply]
    exact Matrix.abs_apply_le_maxNorm A i j

/-- Left diagonal scaling scales `rowmax (Matrix.entryAbs A) i` by `|d i|`. -/
theorem rowmax_diagonal_mul_entryAbs [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
    (d : I → ℝ) (A : Matrix I J ℝ) (i : I) :
    rowmax (Matrix.entryAbs (Matrix.diagonal d * A)) i =
      |d i| * rowmax (Matrix.entryAbs A) i := by
  refine le_antisymm ?_ ?_
  · rw [rowmax_le_iff]
    intro j
    rw [Matrix.entryAbs_apply, diagonal_mul_apply, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (by rw [← Matrix.entryAbs_apply]; exact le_rowmax (Matrix.entryAbs A) i j) (abs_nonneg _)
  · obtain ⟨j, hj⟩ := exists_eq_rowmax (Matrix.entryAbs A) i
    rw [hj]
    calc |d i| * Matrix.entryAbs A i j
        = Matrix.entryAbs (Matrix.diagonal d * A) i j := by
          rw [Matrix.entryAbs_apply, Matrix.entryAbs_apply, diagonal_mul_apply, abs_mul]
      _ ≤ rowmax (Matrix.entryAbs (Matrix.diagonal d * A)) i := le_rowmax _ i j

/-- Right diagonal scaling scales `colmax (Matrix.entryAbs A) j` by `|d j|`. -/
theorem colmax_entryAbs_mul_diagonal [Fintype I] [Fintype J] [DecidableEq J] [Nonempty I]
    (A : Matrix I J ℝ) (d : J → ℝ) (j : J) :
    colmax (Matrix.entryAbs (A * Matrix.diagonal d)) j =
      colmax (Matrix.entryAbs A) j * |d j| := by
  refine le_antisymm ?_ ?_
  · rw [colmax_le_iff]
    intro i
    rw [Matrix.entryAbs_apply, mul_diagonal_apply, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (by rw [← Matrix.entryAbs_apply]; exact le_colmax (Matrix.entryAbs A) i j) (abs_nonneg _)
  · obtain ⟨i, hi⟩ := exists_eq_colmax (Matrix.entryAbs A) j
    rw [hi]
    calc Matrix.entryAbs A i j * |d j|
        = Matrix.entryAbs (A * Matrix.diagonal d) i j := by
          rw [Matrix.entryAbs_apply, Matrix.entryAbs_apply, mul_diagonal_apply, abs_mul]
      _ ≤ colmax (Matrix.entryAbs (A * Matrix.diagonal d)) j := le_colmax _ i j

/-- `rowmax (Matrix.entryAbs A) i = 0` iff row `i` of `A` is identically zero. -/
theorem rowmax_entryAbs_eq_zero_iff [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (i : I) :
    rowmax (Matrix.entryAbs A) i = 0 ↔ ∀ j, A i j = 0 := by
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · have hle : |A i j| ≤ 0 := by
      calc |A i j| = Matrix.entryAbs A i j := (Matrix.entryAbs_apply A i j).symm
        _ ≤ rowmax (Matrix.entryAbs A) i := le_rowmax _ i j
        _ = 0 := h
    exact abs_nonpos_iff.mp hle
  · refine le_antisymm ?_ (rowmax_entryAbs_nonneg A i)
    rw [rowmax_le_iff]
    intro j
    rw [Matrix.entryAbs_apply, h j, abs_zero]

/-- `colmax (Matrix.entryAbs A) j = 0` iff column `j` of `A` is identically zero. -/
theorem colmax_entryAbs_eq_zero_iff [Fintype I] [Nonempty I]
    (A : Matrix I J ℝ) (j : J) :
    colmax (Matrix.entryAbs A) j = 0 ↔ ∀ i, A i j = 0 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hle : |A i j| ≤ 0 := by
      calc |A i j| = Matrix.entryAbs A i j := (Matrix.entryAbs_apply A i j).symm
        _ ≤ colmax (Matrix.entryAbs A) j := le_colmax _ i j
        _ = 0 := h
    exact abs_nonpos_iff.mp hle
  · refine le_antisymm ?_ (colmax_entryAbs_nonneg A j)
    rw [colmax_le_iff]
    intro i
    rw [Matrix.entryAbs_apply, h i, abs_zero]

end RowColMax

section FinTwoHelpers

private theorem rowmax_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    rowmax M i = max (M i 0) (M i 1) := by
  refine le_antisymm ?_ (max_le (le_rowmax M i 0) (le_rowmax M i 1))
  rw [rowmax_le_iff]
  intro j
  rcases fin_two_cases j with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem colmax_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) :
    colmax M j = max (M 0 j) (M 1 j) := by
  refine le_antisymm ?_ (max_le (le_colmax M 0 j) (le_colmax M 1 j))
  rw [colmax_le_iff]
  intro i
  rcases fin_two_cases i with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

end FinTwoHelpers

/-! ### GEMM residual and Grades A, B, C -/

section Grades

variable {I J K : Type*}

/-- GEMM residual matrix `Chat - A * B`. -/
def gemmError [Fintype J] (A : Matrix I J ℝ) (B : Matrix J K ℝ) (Chat : Matrix I K ℝ) :
    Matrix I K ℝ :=
  Chat - A * B

/-- Definitional expansion of `gemmError`. -/
theorem gemmError_def [Fintype J] (A : Matrix I J ℝ) (B : Matrix J K ℝ)
    (Chat : Matrix I K ℝ) :
    gemmError A B Chat = Chat - A * B := by rfl

/-- Entrywise expansion of `gemmError`. -/
@[simp, grind =] theorem gemmError_apply [Fintype J] (A : Matrix I J ℝ) (B : Matrix J K ℝ)
    (Chat : Matrix I K ℝ) (i : I) (k : K) :
    gemmError A B Chat i k = Chat i k - (A * B) i k := by rfl

/-- Grade A accuracy condition for GEMM: entrywise error bounded by
`f * eps * (|A| * |B|)`. -/
def IsGemmGradeA [Fintype J] (f eps : ℝ) (A : Matrix I J ℝ) (B : Matrix J K ℝ)
    (Chat : Matrix I K ℝ) : Prop :=
  ∀ i k, |gemmError A B Chat i k| ≤ f * eps * (Matrix.entryAbs A * Matrix.entryAbs B) i k

/-- Definitional expansion of `IsGemmGradeA`. -/
theorem isGemmGradeA_def [Fintype J] (f eps : ℝ) (A : Matrix I J ℝ) (B : Matrix J K ℝ)
    (Chat : Matrix I K ℝ) :
    IsGemmGradeA f eps A B Chat =
      (∀ i k, |gemmError A B Chat i k| ≤ f * eps * (Matrix.entryAbs A * Matrix.entryAbs B) i k) :=
  by rfl

/-- Characterization of `IsGemmGradeA`. -/
@[simp, grind =] theorem isGemmGradeA_iff [Fintype J] (f eps : ℝ) (A : Matrix I J ℝ)
    (B : Matrix J K ℝ) (Chat : Matrix I K ℝ) :
    IsGemmGradeA f eps A B Chat ↔
      ∀ i k, |gemmError A B Chat i k| ≤ f * eps * (Matrix.entryAbs A * Matrix.entryAbs B) i k :=
  by rfl

/-- Grade B accuracy condition for GEMM: entrywise error bounded by
`f * eps * (rowmax |A| * colmax |B|)`. -/
def IsGemmGradeB [Fintype J] [Nonempty J] (f eps : ℝ) (A : Matrix I J ℝ) (B : Matrix J K ℝ)
    (Chat : Matrix I K ℝ) : Prop :=
  ∀ i k, |gemmError A B Chat i k| ≤
    f * eps * (rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs B) k)

/-- Definitional expansion of `IsGemmGradeB`. -/
theorem isGemmGradeB_def [Fintype J] [Nonempty J] (f eps : ℝ) (A : Matrix I J ℝ)
    (B : Matrix J K ℝ) (Chat : Matrix I K ℝ) :
    IsGemmGradeB f eps A B Chat =
      (∀ i k, |gemmError A B Chat i k| ≤
        f * eps * (rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs B) k)) := by rfl

/-- Characterization of `IsGemmGradeB`. -/
@[simp, grind =] theorem isGemmGradeB_iff [Fintype J] [Nonempty J] (f eps : ℝ)
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (Chat : Matrix I K ℝ) :
    IsGemmGradeB f eps A B Chat ↔
      ∀ i k, |gemmError A B Chat i k| ≤
        f * eps * (rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs B) k) := by rfl

/-- Grade C accuracy condition for GEMM: max-norm error bounded by
`f * eps * (maxNorm A * maxNorm B)`. -/
def IsGemmGradeC [Fintype I] [Fintype J] [Fintype K] (f eps : ℝ) (A : Matrix I J ℝ)
    (B : Matrix J K ℝ) (Chat : Matrix I K ℝ) : Prop :=
  Matrix.maxNorm (gemmError A B Chat) ≤ f * eps * (Matrix.maxNorm A * Matrix.maxNorm B)

/-- Definitional expansion of `IsGemmGradeC`. -/
theorem isGemmGradeC_def [Fintype I] [Fintype J] [Fintype K] (f eps : ℝ)
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (Chat : Matrix I K ℝ) :
    IsGemmGradeC f eps A B Chat =
      (Matrix.maxNorm (gemmError A B Chat) ≤ f * eps * (Matrix.maxNorm A * Matrix.maxNorm B)) :=
  by rfl

/-- Characterization of `IsGemmGradeC`. -/
@[simp, grind =] theorem isGemmGradeC_iff [Fintype I] [Fintype J] [Fintype K] (f eps : ℝ)
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (Chat : Matrix I K ℝ) :
    IsGemmGradeC f eps A B Chat ↔
      Matrix.maxNorm (gemmError A B Chat) ≤ f * eps * (Matrix.maxNorm A * Matrix.maxNorm B) :=
  by rfl

/-- Entrywise characterization of `IsGemmGradeC` when `0 ≤ f` and `0 ≤ eps`. -/
theorem isGemmGradeC_iff_forall [Fintype I] [Fintype J] [Fintype K]
    {f eps : ℝ} (hf : 0 ≤ f) (heps : 0 ≤ eps)
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (Chat : Matrix I K ℝ) :
    IsGemmGradeC f eps A B Chat ↔
      ∀ i k, |gemmError A B Chat i k| ≤ f * eps * (Matrix.maxNorm A * Matrix.maxNorm B) := by
  have hnn : 0 ≤ f * eps * (Matrix.maxNorm A * Matrix.maxNorm B) :=
    mul_nonneg (mul_nonneg hf heps) (mul_nonneg (Matrix.maxNorm_nonneg A) (Matrix.maxNorm_nonneg B))
  rw [isGemmGradeC_iff, Matrix.maxNorm_le_iff hnn]

/-- Monotonicity of `IsGemmGradeA` in the dimensional factor `f`. -/
theorem IsGemmGradeA.mono [Fintype J] {f₁ f₂ eps : ℝ}
    {A : Matrix I J ℝ} {B : Matrix J K ℝ} {Chat : Matrix I K ℝ}
    (h : IsGemmGradeA f₁ eps A B Chat) (hf : f₁ ≤ f₂) (heps : 0 ≤ eps) :
    IsGemmGradeA f₂ eps A B Chat := by
  intro i k
  have hAB : 0 ≤ (Matrix.entryAbs A * Matrix.entryAbs B) i k := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Matrix.entryAbs_nonneg A i j) (Matrix.entryAbs_nonneg B j k)
  exact le_trans (h i k) (by gcongr)

/-- Monotonicity of `IsGemmGradeB` in the dimensional factor `f`. -/
theorem IsGemmGradeB.mono [Fintype J] [Nonempty J] {f₁ f₂ eps : ℝ}
    {A : Matrix I J ℝ} {B : Matrix J K ℝ} {Chat : Matrix I K ℝ}
    (h : IsGemmGradeB f₁ eps A B Chat) (hf : f₁ ≤ f₂) (heps : 0 ≤ eps) :
    IsGemmGradeB f₂ eps A B Chat := by
  intro i k
  have hrc : 0 ≤ rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs B) k :=
    mul_nonneg (rowmax_entryAbs_nonneg A i) (colmax_entryAbs_nonneg B k)
  exact le_trans (h i k) (by gcongr)

/-- Monotonicity of `IsGemmGradeC` in the dimensional factor `f`. -/
theorem IsGemmGradeC.mono [Fintype I] [Fintype J] [Fintype K] {f₁ f₂ eps : ℝ}
    {A : Matrix I J ℝ} {B : Matrix J K ℝ} {Chat : Matrix I K ℝ}
    (h : IsGemmGradeC f₁ eps A B Chat) (hf : f₁ ≤ f₂) (heps : 0 ≤ eps) :
    IsGemmGradeC f₂ eps A B Chat := by
  have hnm : 0 ≤ Matrix.maxNorm A * Matrix.maxNorm B :=
    mul_nonneg (Matrix.maxNorm_nonneg A) (Matrix.maxNorm_nonneg B)
  exact le_trans h (by gcongr)

end Grades

/-! ### Strict grading hierarchy: Grade A ⇒ Grade B ⇒ Grade C -/

section Hierarchy

variable {I J K : Type*}

/-- Componentwise product bound by the inner dimension times `rowmax (|A|) * colmax (|B|)`. -/
theorem entryAbs_mul_le_card_mul_rowmax_colmax [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (i : I) (k : K) :
    (Matrix.entryAbs A * Matrix.entryAbs B) i k ≤
      (Fintype.card J : ℝ) * (rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs B) k) := by
  rw [Matrix.mul_apply]
  calc ∑ j : J, Matrix.entryAbs A i j * Matrix.entryAbs B j k
      ≤ ∑ _j : J, rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs B) k :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul (le_rowmax (Matrix.entryAbs A) i j) (le_colmax (Matrix.entryAbs B) j k)
            (Matrix.entryAbs_nonneg B j k) (rowmax_entryAbs_nonneg A i)
    _ = (Fintype.card J : ℝ) *
          (rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs B) k) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Bound on `rowmax (|A|) * colmax (|B|)` by `Matrix.maxNorm A * Matrix.maxNorm B`. -/
theorem rowmax_mul_colmax_le_maxNorm [Fintype I] [Fintype J] [Fintype K] [Nonempty J]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (i : I) (k : K) :
    rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs B) k ≤
      Matrix.maxNorm A * Matrix.maxNorm B :=
  mul_le_mul (rowmax_entryAbs_le_maxNorm A i) (colmax_entryAbs_le_maxNorm B k)
    (colmax_entryAbs_nonneg B k) (Matrix.maxNorm_nonneg A)

/-- Grade `A` implies Grade `B` up to the inner dimension factor `Fintype.card J`. -/
theorem IsGemmGradeA.isGemmGradeB [Fintype J] [Nonempty J]
    {f eps : ℝ} {A : Matrix I J ℝ} {B : Matrix J K ℝ} {Chat : Matrix I K ℝ}
    (hA : IsGemmGradeA f eps A B Chat) (hf : 0 ≤ f) (heps : 0 ≤ eps) :
    IsGemmGradeB ((Fintype.card J : ℝ) * f) eps A B Chat := by
  intro i k
  calc |gemmError A B Chat i k|
      ≤ f * eps * (Matrix.entryAbs A * Matrix.entryAbs B) i k := hA i k
    _ ≤ f * eps * ((Fintype.card J : ℝ) *
          (rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs B) k)) :=
        mul_le_mul_of_nonneg_left (entryAbs_mul_le_card_mul_rowmax_colmax A B i k)
          (mul_nonneg hf heps)
    _ = (Fintype.card J : ℝ) * f * eps *
          (rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs B) k) := by ring

/-- Grade `B` implies Grade `C` with the same factor `f`. -/
theorem IsGemmGradeB.isGemmGradeC [Fintype I] [Fintype J] [Fintype K] [Nonempty J]
    {f eps : ℝ} {A : Matrix I J ℝ} {B : Matrix J K ℝ} {Chat : Matrix I K ℝ}
    (hB : IsGemmGradeB f eps A B Chat) (hf : 0 ≤ f) (heps : 0 ≤ eps) :
    IsGemmGradeC f eps A B Chat := by
  rw [isGemmGradeC_iff_forall hf heps]
  intro i k
  calc |gemmError A B Chat i k|
      ≤ f * eps * (rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs B) k) := hB i k
    _ ≤ f * eps * (Matrix.maxNorm A * Matrix.maxNorm B) :=
        mul_le_mul_of_nonneg_left (rowmax_mul_colmax_le_maxNorm A B i k) (mul_nonneg hf heps)

/-- Grade `A` implies Grade `C` up to the inner dimension factor `Fintype.card J`. -/
theorem IsGemmGradeA.isGemmGradeC [Fintype I] [Fintype J] [Fintype K]
    {f eps : ℝ} {A : Matrix I J ℝ} {B : Matrix J K ℝ} {Chat : Matrix I K ℝ}
    (hA : IsGemmGradeA f eps A B Chat) (hf : 0 ≤ f) (heps : 0 ≤ eps) :
    IsGemmGradeC ((Fintype.card J : ℝ) * f) eps A B Chat := by
  have hcard_nn : 0 ≤ (Fintype.card J : ℝ) * f := mul_nonneg (Nat.cast_nonneg _) hf
  rw [isGemmGradeC_iff_forall hcard_nn heps]
  intro i k
  have hAB : (Matrix.entryAbs A * Matrix.entryAbs B) i k ≤
      (Fintype.card J : ℝ) * (Matrix.maxNorm A * Matrix.maxNorm B) := by
    rw [Matrix.mul_apply]
    calc ∑ j : J, Matrix.entryAbs A i j * Matrix.entryAbs B j k
        ≤ ∑ _j : J, Matrix.maxNorm A * Matrix.maxNorm B :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [Matrix.entryAbs_apply, Matrix.entryAbs_apply]
            exact mul_le_mul (Matrix.abs_apply_le_maxNorm A i j)
              (Matrix.abs_apply_le_maxNorm B j k) (abs_nonneg _) (Matrix.maxNorm_nonneg A)
      _ = (Fintype.card J : ℝ) * (Matrix.maxNorm A * Matrix.maxNorm B) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc |gemmError A B Chat i k|
      ≤ f * eps * (Matrix.entryAbs A * Matrix.entryAbs B) i k := hA i k
    _ ≤ f * eps * ((Fintype.card J : ℝ) * (Matrix.maxNorm A * Matrix.maxNorm B)) :=
        mul_le_mul_of_nonneg_left hAB (mul_nonneg hf heps)
    _ = (Fintype.card J : ℝ) * f * eps * (Matrix.maxNorm A * Matrix.maxNorm B) := by ring

/-- Strict separation witness on `Fin 2`: Grade `B` does not imply Grade `A` for any `f ≥ 0`. -/
theorem exists_gradeB_not_gradeA (eps : ℝ) (heps : 0 < eps) :
    ∃ A B Chat : Matrix (Fin 2) (Fin 2) ℝ,
      IsGemmGradeB 1 eps A B Chat ∧ ∀ f, 0 ≤ f → ¬ IsGemmGradeA f eps A B Chat := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j k ↦ if j = 0 ∧ k = 0 then 1 else 0
  let Chat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i k ↦ if i = 0 ∧ k = 0 then eps else 0
  refine ⟨A, B, Chat, ?_, ?_⟩
  · intro i k
    have hmul : (A * B) i k = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      rcases fin_two_cases i with rfl | rfl <;>
        rcases fin_two_cases k with rfl | rfl <;> simp [A, B]
    rw [gemmError_apply, hmul, sub_zero]
    rcases fin_two_cases i with rfl | rfl <;>
      rcases fin_two_cases k with rfl | rfl
    · have hr : rowmax (Matrix.entryAbs A) 0 = 1 := by
        rw [rowmax_fin_two]; simp [A]
      have hc : colmax (Matrix.entryAbs B) 0 = 1 := by
        rw [colmax_fin_two]; simp [B]
      rw [hr, hc]
      simp [Chat, abs_of_pos heps]
    · have h0 : Chat 0 1 = 0 := by simp [Chat]
      rw [h0, abs_zero]
      exact mul_nonneg (mul_nonneg zero_le_one heps.le)
        (mul_nonneg (rowmax_entryAbs_nonneg A 0) (colmax_entryAbs_nonneg B 1))
    · have h0 : Chat 1 0 = 0 := by simp [Chat]
      rw [h0, abs_zero]
      exact mul_nonneg (mul_nonneg zero_le_one heps.le)
        (mul_nonneg (rowmax_entryAbs_nonneg A 1) (colmax_entryAbs_nonneg B 0))
    · have h0 : Chat 1 1 = 0 := by simp [Chat]
      rw [h0, abs_zero]
      exact mul_nonneg (mul_nonneg zero_le_one heps.le)
        (mul_nonneg (rowmax_entryAbs_nonneg A 1) (colmax_entryAbs_nonneg B 1))
  · intro f _hf hA
    have h00 := hA 0 0
    have hmul : (A * B) 0 0 = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [A, B]
    have habs : (Matrix.entryAbs A * Matrix.entryAbs B) 0 0 = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [A, B]
    rw [gemmError_apply, hmul, sub_zero, habs, mul_zero] at h00
    have hChat : Chat 0 0 = eps := by simp [Chat]
    rw [hChat, abs_of_pos heps] at h00
    linarith

/-- Strict separation witness on `Fin 2`: Grade `C` does not imply Grade `B` for any `f ≥ 0`. -/
theorem exists_gradeC_not_gradeB (eps : ℝ) (heps : 0 < eps) :
    ∃ A B Chat : Matrix (Fin 2) (Fin 2) ℝ,
      IsGemmGradeC 1 eps A B Chat ∧ ∀ f, 0 ≤ f → ¬ IsGemmGradeB f eps A B Chat := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j k ↦ if j = 1 ∧ k = 1 then 1 else 0
  let Chat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i k ↦ if i = 0 ∧ k = 0 then eps else if i = 1 ∧ k = 1 then 1 else 0
  have hmul : ∀ i k, (A * B) i k = if i = 1 ∧ k = 1 then 1 else 0 := by
    intro i k
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin_two_cases i with rfl | rfl <;>
      rcases fin_two_cases k with rfl | rfl <;> simp [A, B]
  refine ⟨A, B, Chat, ?_, ?_⟩
  · rw [isGemmGradeC_iff]
    have hErr : Matrix.maxNorm (gemmError A B Chat) ≤ eps := by
      rw [Matrix.maxNorm_le_iff heps.le]
      intro i k
      rw [gemmError_apply, hmul i k]
      rcases fin_two_cases i with rfl | rfl <;>
        rcases fin_two_cases k with rfl | rfl
      · simp [Chat, abs_of_pos heps]
      · simp [Chat, heps.le]
      · simp [Chat, heps.le]
      · simp [Chat, heps.le]
    have hA1 : 1 ≤ Matrix.maxNorm A := by
      calc (1 : ℝ) = |A 1 1| := by simp [A]
        _ ≤ Matrix.maxNorm A := Matrix.abs_apply_le_maxNorm A 1 1
    have hB1 : 1 ≤ Matrix.maxNorm B := by
      calc (1 : ℝ) = |B 1 1| := by simp [B]
        _ ≤ Matrix.maxNorm B := Matrix.abs_apply_le_maxNorm B 1 1
    calc Matrix.maxNorm (gemmError A B Chat)
        ≤ eps := hErr
      _ = 1 * eps * (1 * 1) := by ring
      _ ≤ 1 * eps * (Matrix.maxNorm A * Matrix.maxNorm B) := by gcongr
  · intro f _hf hB
    have h00 := hB 0 0
    have hr : rowmax (Matrix.entryAbs A) 0 = 0 := by
      rw [rowmax_fin_two]; simp [A]
    have hc : colmax (Matrix.entryAbs B) 0 = 0 := by
      rw [colmax_fin_two]; simp [B]
    rw [gemmError_apply, hmul 0 0, hr, hc] at h00
    have hChat : Chat 0 0 = eps := by simp [Chat]
    simp [hChat, abs_of_pos heps] at h00
    linarith

end Hierarchy

/-! ### Conventional floating-point GEMM earns Grade A -/

section ConventionalFloatingPoint

/-- Conventional floating-point GEMM (`FloatingPoint.flMatMul`) satisfies `IsGemmGradeA`
with `f = ((1 + u) ^ n - 1) / u` and `eps = u` whenever `0 < u`. -/
theorem isGemmGradeA_flMatMul {I K : Type*} {n : ℕ}
    (A : Matrix I (Fin n) ℝ) (B : Matrix (Fin n) K ℝ)
    (δ η : I → K → Fin n → ℝ) {u : ℝ} (hu : 0 < u)
    (hδ : ∀ i k j, |δ i k j| ≤ u) (hη : ∀ i k j, |η i k j| ≤ u) :
    IsGemmGradeA (((1 + u) ^ n - 1) / u) u A B (FloatingPoint.flMatMul A B δ η) := by
  intro i k
  have h := FloatingPoint.entryAbs_mul_sub_flMatMul_le_mul A B δ η hu.le hδ hη i k
  simp only [Matrix.entryAbs_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [gemmError_apply, abs_sub_comm, div_mul_cancel₀ _ hu.ne']
  exact h

end ConventionalFloatingPoint

/-! ### Diagonal scaling invariance and counterexamples -/

section DiagonalScaling

variable {I J K : Type*}

/-- Grade `A` is invariant under outer diagonal scaling `(D₁ * A, B * D₂)` with invertible
diagonal factors `D₁` and `D₂`. -/
theorem IsGemmGradeA.of_outer_diagonal_scaling
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype K] [DecidableEq K]
    {f eps : ℝ} {A : Matrix I J ℝ} {B : Matrix J K ℝ} {Chat' : Matrix I K ℝ}
    (d₁ : I → ℝ) (hd₁ : ∀ i, d₁ i ≠ 0) (d₂ : K → ℝ) (hd₂ : ∀ k, d₂ k ≠ 0)
    (hA : IsGemmGradeA f eps (Matrix.diagonal d₁ * A) (B * Matrix.diagonal d₂) Chat') :
    IsGemmGradeA f eps A B
      (Matrix.diagonal (fun i ↦ (d₁ i)⁻¹) * Chat' * Matrix.diagonal (fun k ↦ (d₂ k)⁻¹)) := by
  intro i k
  have hChat :
      (Matrix.diagonal (fun i ↦ (d₁ i)⁻¹) * Chat' * Matrix.diagonal (fun k ↦ (d₂ k)⁻¹)) i k =
        (d₁ i)⁻¹ * Chat' i k * (d₂ k)⁻¹ := by
    rw [mul_diagonal_apply, diagonal_mul_apply]
  have hErr :
      gemmError A B
        (Matrix.diagonal (fun i ↦ (d₁ i)⁻¹) * Chat' * Matrix.diagonal (fun k ↦ (d₂ k)⁻¹)) i k =
        (d₁ i)⁻¹ *
          gemmError (Matrix.diagonal d₁ * A) (B * Matrix.diagonal d₂) Chat' i k *
          (d₂ k)⁻¹ := by
    rw [gemmError_apply, hChat, gemmError_apply, outer_scaled_mul_apply]
    have h1 := inv_mul_cancel₀ (hd₁ i)
    have h2 := mul_inv_cancel₀ (hd₂ k)
    calc (d₁ i)⁻¹ * Chat' i k * (d₂ k)⁻¹ - (A * B) i k
        = (d₁ i)⁻¹ * Chat' i k * (d₂ k)⁻¹ -
            ((d₁ i)⁻¹ * d₁ i) * (A * B) i k * (d₂ k * (d₂ k)⁻¹) := by rw [h1, h2, one_mul, mul_one]
      _ = (d₁ i)⁻¹ * (Chat' i k - d₁ i * (A * B) i k * d₂ k) * (d₂ k)⁻¹ := by ring
  rw [hErr, abs_mul, abs_mul, abs_inv, abs_inv]
  have hbound := hA i k
  have hstep :
      |d₁ i|⁻¹ * |gemmError (Matrix.diagonal d₁ * A) (B * Matrix.diagonal d₂) Chat' i k| *
          |d₂ k|⁻¹ ≤
        |d₁ i|⁻¹ *
          (f * eps *
            (Matrix.entryAbs (Matrix.diagonal d₁ * A) *
              Matrix.entryAbs (B * Matrix.diagonal d₂)) i k) *
          |d₂ k|⁻¹ := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (abs_nonneg _)))
      (inv_nonneg.mpr (abs_nonneg _))
  rw [outer_scaled_entryAbs_mul_apply] at hstep
  have h1abs : |d₁ i|⁻¹ * |d₁ i| = 1 := inv_mul_cancel₀ (abs_ne_zero.mpr (hd₁ i))
  have h2abs : |d₂ k| * |d₂ k|⁻¹ = 1 := mul_inv_cancel₀ (abs_ne_zero.mpr (hd₂ k))
  have hrhs :
      |d₁ i|⁻¹ * (f * eps * (|d₁ i| * (Matrix.entryAbs A * Matrix.entryAbs B) i k * |d₂ k|)) *
          |d₂ k|⁻¹ =
        f * eps * (Matrix.entryAbs A * Matrix.entryAbs B) i k := by
    calc |d₁ i|⁻¹ *
          (f * eps * (|d₁ i| * (Matrix.entryAbs A * Matrix.entryAbs B) i k * |d₂ k|)) *
          |d₂ k|⁻¹
        = f * eps * (Matrix.entryAbs A * Matrix.entryAbs B) i k *
            ((|d₁ i|⁻¹ * |d₁ i|) * (|d₂ k| * |d₂ k|⁻¹)) := by ring
      _ = f * eps * (Matrix.entryAbs A * Matrix.entryAbs B) i k := by
          rw [h1abs, h2abs, mul_one, mul_one]
  exact hstep.trans_eq hrhs

/-- Grade `A` is invariant under inner diagonal scaling `(A * D₃, D₃⁻¹ * B)` with an invertible
diagonal factor `D₃`. -/
theorem IsGemmGradeA.of_inner_diagonal_scaling [Fintype J] [DecidableEq J]
    {f eps : ℝ} {A : Matrix I J ℝ} {B : Matrix J K ℝ} {Chat : Matrix I K ℝ}
    (d₃ : J → ℝ) (hd₃ : ∀ j, d₃ j ≠ 0)
    (hA : IsGemmGradeA f eps (A * Matrix.diagonal d₃)
      (Matrix.diagonal (fun j ↦ (d₃ j)⁻¹) * B) Chat) :
    IsGemmGradeA f eps A B Chat := by
  intro i k
  have h := hA i k
  rw [gemmError_apply, inner_scaled_mul_eq d₃ hd₃, inner_scaled_entryAbs_mul_eq d₃ hd₃] at h
  exact h

/-- Grade `B` is invariant under outer diagonal scaling `(D₁ * A, B * D₂)` with invertible
diagonal factors `D₁` and `D₂`. -/
theorem IsGemmGradeB.of_outer_diagonal_scaling
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype K] [DecidableEq K] [Nonempty J]
    {f eps : ℝ} {A : Matrix I J ℝ} {B : Matrix J K ℝ} {Chat' : Matrix I K ℝ}
    (d₁ : I → ℝ) (hd₁ : ∀ i, d₁ i ≠ 0) (d₂ : K → ℝ) (hd₂ : ∀ k, d₂ k ≠ 0)
    (hB : IsGemmGradeB f eps (Matrix.diagonal d₁ * A) (B * Matrix.diagonal d₂) Chat') :
    IsGemmGradeB f eps A B
      (Matrix.diagonal (fun i ↦ (d₁ i)⁻¹) * Chat' * Matrix.diagonal (fun k ↦ (d₂ k)⁻¹)) := by
  intro i k
  have hChat :
      (Matrix.diagonal (fun i ↦ (d₁ i)⁻¹) * Chat' * Matrix.diagonal (fun k ↦ (d₂ k)⁻¹)) i k =
        (d₁ i)⁻¹ * Chat' i k * (d₂ k)⁻¹ := by
    rw [mul_diagonal_apply, diagonal_mul_apply]
  have hErr :
      gemmError A B
        (Matrix.diagonal (fun i ↦ (d₁ i)⁻¹) * Chat' * Matrix.diagonal (fun k ↦ (d₂ k)⁻¹)) i k =
        (d₁ i)⁻¹ *
          gemmError (Matrix.diagonal d₁ * A) (B * Matrix.diagonal d₂) Chat' i k *
          (d₂ k)⁻¹ := by
    rw [gemmError_apply, hChat, gemmError_apply, outer_scaled_mul_apply]
    have h1 := inv_mul_cancel₀ (hd₁ i)
    have h2 := mul_inv_cancel₀ (hd₂ k)
    calc (d₁ i)⁻¹ * Chat' i k * (d₂ k)⁻¹ - (A * B) i k
        = (d₁ i)⁻¹ * Chat' i k * (d₂ k)⁻¹ -
            ((d₁ i)⁻¹ * d₁ i) * (A * B) i k * (d₂ k * (d₂ k)⁻¹) := by rw [h1, h2, one_mul, mul_one]
      _ = (d₁ i)⁻¹ * (Chat' i k - d₁ i * (A * B) i k * d₂ k) * (d₂ k)⁻¹ := by ring
  rw [hErr, abs_mul, abs_mul, abs_inv, abs_inv]
  have hstep :
      |d₁ i|⁻¹ * |gemmError (Matrix.diagonal d₁ * A) (B * Matrix.diagonal d₂) Chat' i k| *
          |d₂ k|⁻¹ ≤
        |d₁ i|⁻¹ *
          (f * eps *
            (rowmax (Matrix.entryAbs (Matrix.diagonal d₁ * A)) i *
              colmax (Matrix.entryAbs (B * Matrix.diagonal d₂)) k)) *
          |d₂ k|⁻¹ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB i k) (inv_nonneg.mpr (abs_nonneg _)))
      (inv_nonneg.mpr (abs_nonneg _))
  rw [rowmax_diagonal_mul_entryAbs, colmax_entryAbs_mul_diagonal] at hstep
  have h1abs : |d₁ i|⁻¹ * |d₁ i| = 1 := inv_mul_cancel₀ (abs_ne_zero.mpr (hd₁ i))
  have h2abs : |d₂ k| * |d₂ k|⁻¹ = 1 := mul_inv_cancel₀ (abs_ne_zero.mpr (hd₂ k))
  have hrhs :
      |d₁ i|⁻¹ *
          (f * eps *
            ((|d₁ i| * rowmax (Matrix.entryAbs A) i) *
              (colmax (Matrix.entryAbs B) k * |d₂ k|))) *
          |d₂ k|⁻¹ =
        f * eps * (rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs B) k) := by
    calc |d₁ i|⁻¹ *
          (f * eps *
            ((|d₁ i| * rowmax (Matrix.entryAbs A) i) *
              (colmax (Matrix.entryAbs B) k * |d₂ k|))) *
          |d₂ k|⁻¹
        = f * eps * (rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs B) k) *
            ((|d₁ i|⁻¹ * |d₁ i|) * (|d₂ k| * |d₂ k|⁻¹)) := by ring
      _ = f * eps * (rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs B) k) := by
          rw [h1abs, h2abs, mul_one, mul_one]
  exact hstep.trans_eq hrhs

/-- Concrete `Fin 2` witness showing Grade `B` is not invariant under inner diagonal scaling
with the same dimensional factor `f`. -/
theorem exists_gradeB_inner_scaling_not_gradeB (eps f : ℝ) (heps : 0 < eps) (hf : 0 < f) :
    ∃ (A B Chat : Matrix (Fin 2) (Fin 2) ℝ) (d₃ : Fin 2 → ℝ),
      (∀ j, d₃ j ≠ 0) ∧
      IsGemmGradeB f eps (A * Matrix.diagonal d₃)
        (Matrix.diagonal (fun j ↦ (d₃ j)⁻¹) * B) Chat ∧
      ¬ IsGemmGradeB f eps A B Chat := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ k ↦ if k = 0 then 1 else 0
  let d₃ : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 else 1
  let Chat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i k ↦ if i = 0 ∧ k = 0 then 2 + 2 * f * eps else 0
  have hd₃ : ∀ j, d₃ j ≠ 0 := by
    intro j
    rcases fin_two_cases j with rfl | rfl <;> simp [d₃]
  have hmul : ∀ i k, (A * B) i k = if i = 0 ∧ k = 0 then 2 else 0 := by
    intro i k
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin_two_cases i with rfl | rfl <;>
      rcases fin_two_cases k with rfl | rfl
    · simp [A, B]; norm_num
    · simp [A, B]
    · simp [A, B]
    · simp [A, B]
  have hfe_pos : 0 < f * eps := mul_pos hf heps
  refine ⟨A, B, Chat, d₃, hd₃, ?_, ?_⟩
  · intro i k
    rw [gemmError_apply, inner_scaled_mul_eq d₃ hd₃, hmul i k]
    rcases fin_two_cases i with rfl | rfl <;>
      rcases fin_two_cases k with rfl | rfl
    · have hr : rowmax (Matrix.entryAbs (A * Matrix.diagonal d₃)) 0 = 2 := by
        rw [rowmax_fin_two]
        simp only [Matrix.entryAbs_apply, mul_diagonal_apply, A, d₃]
        norm_num
      have hc : colmax (Matrix.entryAbs (Matrix.diagonal (fun j ↦ (d₃ j)⁻¹) * B)) 0 = 1 := by
        rw [colmax_fin_two]
        simp only [Matrix.entryAbs_apply, diagonal_mul_apply, B, d₃]
        norm_num
      have hChat : Chat 0 0 = 2 + 2 * f * eps := by simp [Chat]
      rw [hChat, hr, hc]
      simp only [Fin.isValue, and_self, ↓reduceIte, add_sub_cancel_left]
      rw [abs_of_pos (by linarith)]
      linarith
    · have hChat : Chat 0 1 = 0 := by simp [Chat]
      rw [hChat]
      simp only [Fin.isValue, one_ne_zero, and_false, ↓reduceIte, sub_zero, abs_zero]
      exact mul_nonneg hfe_pos.le
        (mul_nonneg (rowmax_entryAbs_nonneg _ 0) (colmax_entryAbs_nonneg _ 1))
    · have hChat : Chat 1 0 = 0 := by simp [Chat]
      rw [hChat]
      simp only [Fin.isValue, one_ne_zero, and_true, ↓reduceIte, sub_zero, abs_zero]
      exact mul_nonneg hfe_pos.le
        (mul_nonneg (rowmax_entryAbs_nonneg _ 1) (colmax_entryAbs_nonneg _ 0))
    · have hChat : Chat 1 1 = 0 := by simp [Chat]
      rw [hChat]
      simp only [Fin.isValue, one_ne_zero, and_self, ↓reduceIte, sub_zero, abs_zero]
      exact mul_nonneg hfe_pos.le
        (mul_nonneg (rowmax_entryAbs_nonneg _ 1) (colmax_entryAbs_nonneg _ 1))
  · intro hB
    have h00 := hB 0 0
    have hr : rowmax (Matrix.entryAbs A) 0 = 1 := by
      rw [rowmax_fin_two]; simp [A]
    have hc : colmax (Matrix.entryAbs B) 0 = 1 := by
      rw [colmax_fin_two]; simp [B]
    have hChat : Chat 0 0 = 2 + 2 * f * eps := by simp [Chat]
    rw [gemmError_apply, hmul 0 0, hChat, hr, hc] at h00
    simp only [Fin.isValue, and_self, ↓reduceIte, add_sub_cancel_left, mul_one] at h00
    rw [abs_of_pos (by linarith)] at h00
    linarith

end DiagonalScaling

/-! ### Dumitrescu outer-scaling upgrade from Grade C to Grade B -/

section Dumitrescu

variable {I J K : Type*}

/-- Left diagonal scaling vector for Dumitrescu's outer-scaling `C → B` upgrade: scales each
nonzero row `i` of `A` by `(rowmax (Matrix.entryAbs A) i)⁻¹`, and uses `1` on zero rows. -/
noncomputable def dumitrescuLeftScale [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (i : I) : ℝ :=
  if rowmax (Matrix.entryAbs A) i = 0 then 1 else (rowmax (Matrix.entryAbs A) i)⁻¹

/-- Right diagonal scaling vector for Dumitrescu's outer-scaling `C → B` upgrade: scales each
nonzero column `k` of `B` by `(colmax (Matrix.entryAbs B) k)⁻¹`, and uses `1` on zero
columns. -/
noncomputable def dumitrescuRightScale [Fintype J] [Nonempty J]
    (B : Matrix J K ℝ) (k : K) : ℝ :=
  if colmax (Matrix.entryAbs B) k = 0 then 1 else (colmax (Matrix.entryAbs B) k)⁻¹

/-- Definitional expansion of `dumitrescuLeftScale`. -/
theorem dumitrescuLeftScale_def [Fintype J] [Nonempty J] (A : Matrix I J ℝ) (i : I) :
    dumitrescuLeftScale A i =
      if rowmax (Matrix.entryAbs A) i = 0 then 1 else (rowmax (Matrix.entryAbs A) i)⁻¹ := by rfl

/-- Definitional expansion of `dumitrescuRightScale`. -/
theorem dumitrescuRightScale_def [Fintype J] [Nonempty J] (B : Matrix J K ℝ) (k : K) :
    dumitrescuRightScale B k =
      if colmax (Matrix.entryAbs B) k = 0 then 1 else (colmax (Matrix.entryAbs B) k)⁻¹ := by rfl

/-- Positivity of `dumitrescuLeftScale`. -/
theorem dumitrescuLeftScale_pos [Fintype J] [Nonempty J] (A : Matrix I J ℝ) (i : I) :
    0 < dumitrescuLeftScale A i := by
  rw [dumitrescuLeftScale_def]
  split_ifs with h
  · exact one_pos
  · exact inv_pos.mpr (lt_of_le_of_ne (rowmax_entryAbs_nonneg A i) (Ne.symm h))

/-- Positivity of `dumitrescuRightScale`. -/
theorem dumitrescuRightScale_pos [Fintype J] [Nonempty J] (B : Matrix J K ℝ) (k : K) :
    0 < dumitrescuRightScale B k := by
  rw [dumitrescuRightScale_def]
  split_ifs with h
  · exact one_pos
  · exact inv_pos.mpr (lt_of_le_of_ne (colmax_entryAbs_nonneg B k) (Ne.symm h))

/-- Nonvanishing of `dumitrescuLeftScale`. -/
theorem dumitrescuLeftScale_ne_zero [Fintype J] [Nonempty J] (A : Matrix I J ℝ) (i : I) :
    dumitrescuLeftScale A i ≠ 0 :=
  (dumitrescuLeftScale_pos A i).ne'

/-- Nonvanishing of `dumitrescuRightScale`. -/
theorem dumitrescuRightScale_ne_zero [Fintype J] [Nonempty J] (B : Matrix J K ℝ) (k : K) :
    dumitrescuRightScale B k ≠ 0 :=
  (dumitrescuRightScale_pos B k).ne'

/-- Dumitrescu's outer-scaled matrix multiplication wrapper: scales nonzero rows of `A` and
columns of `B` to unit max norm, calls `mult` on the scaled pair, unscales the result, and
explicitly zeros entries corresponding to zero rows of `A` or zero columns of `B`. -/
noncomputable def dumitrescuMatMul [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype K] [DecidableEq K] [Nonempty J]
    (mult : Matrix I J ℝ → Matrix J K ℝ → Matrix I K ℝ)
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) : Matrix I K ℝ :=
  let Chat' :=
    mult (Matrix.diagonal (dumitrescuLeftScale A) * A)
      (B * Matrix.diagonal (dumitrescuRightScale B))
  Matrix.of fun i k ↦
    if rowmax (Matrix.entryAbs A) i = 0 ∨ colmax (Matrix.entryAbs B) k = 0 then 0
    else rowmax (Matrix.entryAbs A) i * Chat' i k * colmax (Matrix.entryAbs B) k

/-- Definitional expansion of `dumitrescuMatMul`. -/
theorem dumitrescuMatMul_def [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype K] [DecidableEq K] [Nonempty J]
    (mult : Matrix I J ℝ → Matrix J K ℝ → Matrix I K ℝ)
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    dumitrescuMatMul mult A B =
      Matrix.of fun i k ↦
        if rowmax (Matrix.entryAbs A) i = 0 ∨ colmax (Matrix.entryAbs B) k = 0 then 0
        else rowmax (Matrix.entryAbs A) i *
          mult (Matrix.diagonal (dumitrescuLeftScale A) * A)
            (B * Matrix.diagonal (dumitrescuRightScale B)) i k *
          colmax (Matrix.entryAbs B) k := by rfl

/-- Entrywise expansion of `dumitrescuMatMul`. -/
@[simp, grind =] theorem dumitrescuMatMul_apply [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype K] [DecidableEq K] [Nonempty J]
    (mult : Matrix I J ℝ → Matrix J K ℝ → Matrix I K ℝ)
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (i : I) (k : K) :
    dumitrescuMatMul mult A B i k =
      if rowmax (Matrix.entryAbs A) i = 0 ∨ colmax (Matrix.entryAbs B) k = 0 then 0
      else rowmax (Matrix.entryAbs A) i *
        mult (Matrix.diagonal (dumitrescuLeftScale A) * A)
          (B * Matrix.diagonal (dumitrescuRightScale B)) i k *
        colmax (Matrix.entryAbs B) k := by rfl

/-- The Dumitrescu left-scaled matrix has max norm at most `1`. -/
theorem maxNorm_diagonal_dumitrescuLeftScale_mul_le_one
    [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J] (A : Matrix I J ℝ) :
    Matrix.maxNorm (Matrix.diagonal (dumitrescuLeftScale A) * A) ≤ 1 := by
  rw [Matrix.maxNorm_le_iff zero_le_one]
  intro i j
  rw [diagonal_mul_apply, abs_mul, dumitrescuLeftScale_def]
  split_ifs with h
  · have hA : A i j = 0 := (rowmax_entryAbs_eq_zero_iff A i).mp h j
    rw [hA, abs_zero, mul_zero]
    exact zero_le_one
  · have hr_pos : 0 < rowmax (Matrix.entryAbs A) i :=
      lt_of_le_of_ne (rowmax_entryAbs_nonneg A i) (Ne.symm h)
    rw [abs_of_pos (inv_pos.mpr hr_pos)]
    calc (rowmax (Matrix.entryAbs A) i)⁻¹ * |A i j|
        ≤ (rowmax (Matrix.entryAbs A) i)⁻¹ * rowmax (Matrix.entryAbs A) i :=
          mul_le_mul_of_nonneg_left
            (by rw [← Matrix.entryAbs_apply]; exact le_rowmax (Matrix.entryAbs A) i j)
            (inv_nonneg.mpr hr_pos.le)
      _ = 1 := inv_mul_cancel₀ h

/-- The Dumitrescu right-scaled matrix has max norm at most `1`. -/
theorem maxNorm_mul_diagonal_dumitrescuRightScale_le_one
    [Fintype J] [Fintype K] [DecidableEq K] [Nonempty J] (B : Matrix J K ℝ) :
    Matrix.maxNorm (B * Matrix.diagonal (dumitrescuRightScale B)) ≤ 1 := by
  rw [Matrix.maxNorm_le_iff zero_le_one]
  intro j k
  rw [mul_diagonal_apply, abs_mul, dumitrescuRightScale_def]
  split_ifs with h
  · have hB : B j k = 0 := (colmax_entryAbs_eq_zero_iff B k).mp h j
    rw [hB, abs_zero, zero_mul]
    exact zero_le_one
  · have hc_pos : 0 < colmax (Matrix.entryAbs B) k :=
      lt_of_le_of_ne (colmax_entryAbs_nonneg B k) (Ne.symm h)
    rw [abs_of_pos (inv_pos.mpr hc_pos)]
    calc |B j k| * (colmax (Matrix.entryAbs B) k)⁻¹
        ≤ colmax (Matrix.entryAbs B) k * (colmax (Matrix.entryAbs B) k)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (by rw [← Matrix.entryAbs_apply]; exact le_colmax (Matrix.entryAbs B) j k)
            (inv_nonneg.mpr hc_pos.le)
      _ = 1 := mul_inv_cancel₀ h

/-- Dumitrescu's outer-scaling `C → B` upgrade: if `mult` satisfies Grade `C` on the scaled pair
`(Matrix.diagonal (dumitrescuLeftScale A) * A, B * Matrix.diagonal (dumitrescuRightScale B))`,
then `dumitrescuMatMul mult A B` satisfies Grade `B` on `(A, B)` with the same factor `f`. -/
theorem isGemmGradeB_dumitrescuMatMul
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype K] [DecidableEq K] [Nonempty J]
    (mult : Matrix I J ℝ → Matrix J K ℝ → Matrix I K ℝ)
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) {f eps : ℝ}
    (hf : 0 ≤ f) (heps : 0 ≤ eps)
    (hC : IsGemmGradeC f eps
      (Matrix.diagonal (dumitrescuLeftScale A) * A)
      (B * Matrix.diagonal (dumitrescuRightScale B))
      (mult (Matrix.diagonal (dumitrescuLeftScale A) * A)
        (B * Matrix.diagonal (dumitrescuRightScale B)))) :
    IsGemmGradeB f eps A B (dumitrescuMatMul mult A B) := by
  intro i k
  rw [gemmError_apply, dumitrescuMatMul_apply]
  split_ifs with hzero
  · have hAB : (A * B) i k = 0 := by
      rw [Matrix.mul_apply]
      rcases hzero with hr | hc
      · exact Finset.sum_eq_zero fun j _ ↦ by
          rw [(rowmax_entryAbs_eq_zero_iff A i).mp hr j, zero_mul]
      · exact Finset.sum_eq_zero fun j _ ↦ by
          rw [(colmax_entryAbs_eq_zero_iff B k).mp hc j, mul_zero]
    rw [hAB, sub_zero, abs_zero]
    exact mul_nonneg (mul_nonneg hf heps)
      (mul_nonneg (rowmax_entryAbs_nonneg A i) (colmax_entryAbs_nonneg B k))
  · rcases not_or.mp hzero with ⟨hr_ne, hc_ne⟩
    set A' := Matrix.diagonal (dumitrescuLeftScale A) * A
    set B' := B * Matrix.diagonal (dumitrescuRightScale B)
    set Chat' := mult A' B'
    set r := rowmax (Matrix.entryAbs A) i
    set c := colmax (Matrix.entryAbs B) k
    have hr_pos : 0 < r := lt_of_le_of_ne (rowmax_entryAbs_nonneg A i) (Ne.symm hr_ne)
    have hc_pos : 0 < c := lt_of_le_of_ne (colmax_entryAbs_nonneg B k) (Ne.symm hc_ne)
    have hd₁ : dumitrescuLeftScale A i = r⁻¹ := by
      rw [dumitrescuLeftScale_def]
      split_ifs with h
      · exact absurd h hr_ne
      · rfl
    have hd₂ : dumitrescuRightScale B k = c⁻¹ := by
      rw [dumitrescuRightScale_def]
      split_ifs with h
      · exact absurd h hc_ne
      · rfl
    have hmul' : (A' * B') i k = r⁻¹ * (A * B) i k * c⁻¹ := by
      rw [outer_scaled_mul_apply, hd₁, hd₂]
    have hid : r * Chat' i k * c - (A * B) i k = r * gemmError A' B' Chat' i k * c := by
      rw [gemmError_apply, hmul']
      calc r * Chat' i k * c - (A * B) i k
          = r * Chat' i k * c - (r * r⁻¹) * (A * B) i k * (c⁻¹ * c) := by
            rw [mul_inv_cancel₀ hr_ne, inv_mul_cancel₀ hc_ne, one_mul, mul_one]
        _ = r * (Chat' i k - r⁻¹ * (A * B) i k * c⁻¹) * c := by ring
    have hnorm : Matrix.maxNorm A' * Matrix.maxNorm B' ≤ 1 := by
      calc Matrix.maxNorm A' * Matrix.maxNorm B'
          ≤ 1 * 1 :=
            mul_le_mul (maxNorm_diagonal_dumitrescuLeftScale_mul_le_one A)
              (maxNorm_mul_diagonal_dumitrescuRightScale_le_one B)
              (Matrix.maxNorm_nonneg B') zero_le_one
        _ = 1 := one_mul 1
    rw [hid, abs_mul, abs_mul, abs_of_pos hr_pos, abs_of_pos hc_pos]
    calc r * |gemmError A' B' Chat' i k| * c
        ≤ r * Matrix.maxNorm (gemmError A' B' Chat') * c :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Matrix.abs_apply_le_maxNorm _ i k) hr_pos.le) hc_pos.le
      _ ≤ r * (f * eps * (Matrix.maxNorm A' * Matrix.maxNorm B')) * c :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hC hr_pos.le) hc_pos.le
      _ ≤ r * (f * eps * 1) * c :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hnorm (mul_nonneg hf heps)) hr_pos.le) hc_pos.le
      _ = f * eps * (r * c) := by ring

end Dumitrescu

/-! ### Ballard et al. inner-scaling bound -/

section BallardInnerScaling

variable {I J K : Type*}

/-- Left factor for Ballard et al. inner scaling with unmatched zero columns/rows zeroed out:
column `j` of `A` is zeroed whenever `colmax (Matrix.entryAbs A) j = 0` or
`rowmax (Matrix.entryAbs B) j = 0`. -/
noncomputable def ballardInnerLeftZeroed [Fintype I] [Nonempty I] [Fintype K] [Nonempty K]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j ↦
    if colmax (Matrix.entryAbs A) j = 0 ∨ rowmax (Matrix.entryAbs B) j = 0 then 0 else A i j

/-- Right factor for Ballard et al. inner scaling with unmatched zero columns/rows zeroed out:
row `j` of `B` is zeroed whenever `colmax (Matrix.entryAbs A) j = 0` or
`rowmax (Matrix.entryAbs B) j = 0`. -/
noncomputable def ballardInnerRightZeroed [Fintype I] [Nonempty I] [Fintype K] [Nonempty K]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) : Matrix J K ℝ :=
  Matrix.of fun j k ↦
    if colmax (Matrix.entryAbs A) j = 0 ∨ rowmax (Matrix.entryAbs B) j = 0 then 0 else B j k

/-- Ballard et al. inner diagonal scaling vector `d₃ j = √(rowmax |B| j / colmax |A| j)` on
active indices `j` where both `colmax (Matrix.entryAbs A) j ≠ 0` and
`rowmax (Matrix.entryAbs B) j ≠ 0`, and `1` otherwise. -/
noncomputable def ballardInnerScale [Fintype I] [Nonempty I] [Fintype K] [Nonempty K]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (j : J) : ℝ :=
  if colmax (Matrix.entryAbs A) j = 0 ∨ rowmax (Matrix.entryAbs B) j = 0 then 1
  else Real.sqrt (rowmax (Matrix.entryAbs B) j / colmax (Matrix.entryAbs A) j)

/-- Definitional expansion of `ballardInnerLeftZeroed`. -/
theorem ballardInnerLeftZeroed_def [Fintype I] [Nonempty I] [Fintype K] [Nonempty K]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    ballardInnerLeftZeroed A B =
      Matrix.of fun i j ↦
        if colmax (Matrix.entryAbs A) j = 0 ∨ rowmax (Matrix.entryAbs B) j = 0 then 0 else A i j :=
  by rfl

/-- Entrywise expansion of `ballardInnerLeftZeroed`. -/
@[simp, grind =] theorem ballardInnerLeftZeroed_apply
    [Fintype I] [Nonempty I] [Fintype K] [Nonempty K]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (i : I) (j : J) :
    ballardInnerLeftZeroed A B i j =
      if colmax (Matrix.entryAbs A) j = 0 ∨ rowmax (Matrix.entryAbs B) j = 0 then 0 else A i j :=
  by rfl

/-- Definitional expansion of `ballardInnerRightZeroed`. -/
theorem ballardInnerRightZeroed_def [Fintype I] [Nonempty I] [Fintype K] [Nonempty K]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    ballardInnerRightZeroed A B =
      Matrix.of fun j k ↦
        if colmax (Matrix.entryAbs A) j = 0 ∨ rowmax (Matrix.entryAbs B) j = 0 then 0 else B j k :=
  by rfl

/-- Entrywise expansion of `ballardInnerRightZeroed`. -/
@[simp, grind =] theorem ballardInnerRightZeroed_apply
    [Fintype I] [Nonempty I] [Fintype K] [Nonempty K]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (j : J) (k : K) :
    ballardInnerRightZeroed A B j k =
      if colmax (Matrix.entryAbs A) j = 0 ∨ rowmax (Matrix.entryAbs B) j = 0 then 0 else B j k :=
  by rfl

/-- Definitional expansion of `ballardInnerScale`. -/
theorem ballardInnerScale_def [Fintype I] [Nonempty I] [Fintype K] [Nonempty K]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (j : J) :
    ballardInnerScale A B j =
      if colmax (Matrix.entryAbs A) j = 0 ∨ rowmax (Matrix.entryAbs B) j = 0 then 1
      else Real.sqrt (rowmax (Matrix.entryAbs B) j / colmax (Matrix.entryAbs A) j) := by rfl

/-- Positivity of `ballardInnerScale`. -/
theorem ballardInnerScale_pos [Fintype I] [Nonempty I] [Fintype K] [Nonempty K]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (j : J) :
    0 < ballardInnerScale A B j := by
  rw [ballardInnerScale_def]
  split_ifs with h
  · exact one_pos
  · rcases not_or.mp h with ⟨hc, hr⟩
    have hc_pos : 0 < colmax (Matrix.entryAbs A) j :=
      lt_of_le_of_ne (colmax_entryAbs_nonneg A j) (Ne.symm hc)
    have hr_pos : 0 < rowmax (Matrix.entryAbs B) j :=
      lt_of_le_of_ne (rowmax_entryAbs_nonneg B j) (Ne.symm hr)
    exact Real.sqrt_pos.mpr (div_pos hr_pos hc_pos)

/-- Nonvanishing of `ballardInnerScale`. -/
theorem ballardInnerScale_ne_zero [Fintype I] [Nonempty I] [Fintype K] [Nonempty K]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (j : J) :
    ballardInnerScale A B j ≠ 0 :=
  (ballardInnerScale_pos A B j).ne'

/-- Zeroing out unmatched zero columns of `A` and zero rows of `B` preserves the matrix
product `A * B`. -/
theorem ballardInnerLeftZeroed_mul_ballardInnerRightZeroed
    [Fintype I] [Nonempty I] [Fintype J] [Fintype K] [Nonempty K]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    ballardInnerLeftZeroed A B * ballardInnerRightZeroed A B = A * B := by
  ext i k
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ballardInnerLeftZeroed_apply, ballardInnerRightZeroed_apply]
  split_ifs with h
  · rw [zero_mul]
    rcases h with hA | hB
    · rw [(colmax_entryAbs_eq_zero_iff A j).mp hA i, zero_mul]
    · rw [(rowmax_entryAbs_eq_zero_iff B j).mp hB k, mul_zero]
  · rfl

/-- Max-norm bound on the Ballard et al. inner-scaled left factor. -/
theorem maxNorm_ballardInnerLeft_le_sqrt
    [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J] [Fintype K] [Nonempty K]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    Matrix.maxNorm (ballardInnerLeftZeroed A B * Matrix.diagonal (ballardInnerScale A B)) ≤
      Real.sqrt (Matrix.maxNorm A * Matrix.maxNorm B) := by
  rw [Matrix.maxNorm_le_iff (Real.sqrt_nonneg _)]
  intro i j
  rw [mul_diagonal_apply, ballardInnerLeftZeroed_apply, ballardInnerScale_def]
  split_ifs with h
  · rw [zero_mul, abs_zero]
    exact Real.sqrt_nonneg _
  · rcases not_or.mp h with ⟨hc, hr⟩
    set c := colmax (Matrix.entryAbs A) j
    set r := rowmax (Matrix.entryAbs B) j
    have hc_nn : 0 ≤ c := colmax_entryAbs_nonneg A j
    have hr_nn : 0 ≤ r := rowmax_entryAbs_nonneg B j
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc |A i j| * Real.sqrt (r / c)
        ≤ c * Real.sqrt (r / c) :=
          mul_le_mul_of_nonneg_right
            (by rw [← Matrix.entryAbs_apply]; exact le_colmax (Matrix.entryAbs A) i j)
            (Real.sqrt_nonneg _)
      _ = Real.sqrt (c ^ 2) * Real.sqrt (r / c) := by rw [Real.sqrt_sq hc_nn]
      _ = Real.sqrt (c ^ 2 * (r / c)) := (Real.sqrt_mul (sq_nonneg c) (r / c)).symm
      _ = Real.sqrt (c * r) := by rw [sq, mul_assoc, mul_div_cancel₀ _ hc]
      _ ≤ Real.sqrt (Matrix.maxNorm A * Matrix.maxNorm B) :=
          Real.sqrt_le_sqrt (mul_le_mul (colmax_entryAbs_le_maxNorm A j)
            (rowmax_entryAbs_le_maxNorm B j) hr_nn (Matrix.maxNorm_nonneg A))

/-- Max-norm bound on the Ballard et al. inner-scaled right factor. -/
theorem maxNorm_ballardInnerRight_le_sqrt
    [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J] [Fintype K] [Nonempty K]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    Matrix.maxNorm
        (Matrix.diagonal (fun j ↦ (ballardInnerScale A B j)⁻¹) * ballardInnerRightZeroed A B) ≤
      Real.sqrt (Matrix.maxNorm A * Matrix.maxNorm B) := by
  rw [Matrix.maxNorm_le_iff (Real.sqrt_nonneg _)]
  intro j k
  rw [diagonal_mul_apply, ballardInnerRightZeroed_apply, ballardInnerScale_def]
  split_ifs with h
  · rw [mul_zero, abs_zero]
    exact Real.sqrt_nonneg _
  · rcases not_or.mp h with ⟨hc, hr⟩
    set c := colmax (Matrix.entryAbs A) j
    set r := rowmax (Matrix.entryAbs B) j
    have hc_nn : 0 ≤ c := colmax_entryAbs_nonneg A j
    have hr_nn : 0 ≤ r := rowmax_entryAbs_nonneg B j
    have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc)
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr)
    have hprod : Real.sqrt (r / c) * Real.sqrt (c * r) = r := by
      rw [← Real.sqrt_mul (div_nonneg hr_nn hc_nn)]
      have hid : r / c * (c * r) = r ^ 2 := by
        calc r / c * (c * r) = r * r * (c / c) := by ring
          _ = r ^ 2 := by rw [div_self hc, mul_one, sq]
      rw [hid, Real.sqrt_sq hr_nn]
    have heq : (Real.sqrt (r / c))⁻¹ * r = Real.sqrt (c * r) :=
      (inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr (div_pos hr_pos hc_pos)).ne').mpr hprod.symm
    rw [abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc (Real.sqrt (r / c))⁻¹ * |B j k|
        ≤ (Real.sqrt (r / c))⁻¹ * r :=
          mul_le_mul_of_nonneg_left
            (by rw [← Matrix.entryAbs_apply]; exact le_rowmax (Matrix.entryAbs B) j k)
            (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = Real.sqrt (c * r) := heq
      _ ≤ Real.sqrt (Matrix.maxNorm A * Matrix.maxNorm B) :=
          Real.sqrt_le_sqrt (mul_le_mul (colmax_entryAbs_le_maxNorm A j)
            (rowmax_entryAbs_le_maxNorm B j) hr_nn (Matrix.maxNorm_nonneg A))

/-- Ballard et al. inner-scaling inequality: optimal column-row balancing never increases the
product of matrix max norms `maxNorm A' * maxNorm B' ≤ maxNorm A * maxNorm B`. -/
theorem maxNorm_ballardInnerScale_mul_le
    [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J] [Fintype K] [Nonempty K]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    Matrix.maxNorm (ballardInnerLeftZeroed A B * Matrix.diagonal (ballardInnerScale A B)) *
        Matrix.maxNorm
          (Matrix.diagonal (fun j ↦ (ballardInnerScale A B j)⁻¹) * ballardInnerRightZeroed A B) ≤
      Matrix.maxNorm A * Matrix.maxNorm B := by
  have hprod_nn : 0 ≤ Matrix.maxNorm A * Matrix.maxNorm B :=
    mul_nonneg (Matrix.maxNorm_nonneg A) (Matrix.maxNorm_nonneg B)
  calc Matrix.maxNorm (ballardInnerLeftZeroed A B * Matrix.diagonal (ballardInnerScale A B)) *
        Matrix.maxNorm
          (Matrix.diagonal (fun j ↦ (ballardInnerScale A B j)⁻¹) * ballardInnerRightZeroed A B)
      ≤ Real.sqrt (Matrix.maxNorm A * Matrix.maxNorm B) *
          Real.sqrt (Matrix.maxNorm A * Matrix.maxNorm B) :=
        mul_le_mul (maxNorm_ballardInnerLeft_le_sqrt A B) (maxNorm_ballardInnerRight_le_sqrt A B)
          (Matrix.maxNorm_nonneg _) (Real.sqrt_nonneg _)
    _ = Matrix.maxNorm A * Matrix.maxNorm B := Real.mul_self_sqrt hprod_nn

/-- Strict improvement witness on `Fin 2` for Ballard et al. inner scaling. -/
theorem exists_ballardInnerScale_strict_lt :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      Matrix.maxNorm (ballardInnerLeftZeroed A B * Matrix.diagonal (ballardInnerScale A B)) *
          Matrix.maxNorm
            (Matrix.diagonal (fun j ↦ (ballardInnerScale A B j)⁻¹) *
              ballardInnerRightZeroed A B) <
        Matrix.maxNorm A * Matrix.maxNorm B := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 4 else 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j _ ↦ if j = 0 then 1 else 4
  have hc0 : colmax (Matrix.entryAbs A) 0 = 4 := by
    rw [colmax_fin_two]; simp [A]
  have hc1 : colmax (Matrix.entryAbs A) 1 = 1 := by
    rw [colmax_fin_two]; simp [A]
  have hr0 : rowmax (Matrix.entryAbs B) 0 = 1 := by
    rw [rowmax_fin_two]; simp [B]
  have hr1 : rowmax (Matrix.entryAbs B) 1 = 4 := by
    rw [rowmax_fin_two]; simp [B]
  have hd0 : ballardInnerScale A B 0 = 1 / 2 := by
    rw [ballardInnerScale_def, hc0, hr0]
    simp only [OfNat.ofNat_ne_zero, one_ne_zero, or_self, ↓reduceIte]
    rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd1 : ballardInnerScale A B 1 = 2 := by
    rw [ballardInnerScale_def, hc1, hr1]
    simp only [one_ne_zero, OfNat.ofNat_ne_zero, or_self, ↓reduceIte]
    rw [show (4 : ℝ) / 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hL :
      Matrix.maxNorm (ballardInnerLeftZeroed A B * Matrix.diagonal (ballardInnerScale A B)) ≤
        2 := by
    rw [Matrix.maxNorm_le_iff (by norm_num)]
    intro i j
    rw [mul_diagonal_apply, ballardInnerLeftZeroed_apply]
    rcases fin_two_cases j with rfl | rfl
    · rw [hc0, hr0, hd0]
      simp [A]; norm_num
    · rw [hc1, hr1, hd1]
      simp [A]
  have hR :
      Matrix.maxNorm
        (Matrix.diagonal (fun j ↦ (ballardInnerScale A B j)⁻¹) * ballardInnerRightZeroed A B) ≤
          2 := by
    rw [Matrix.maxNorm_le_iff (by norm_num)]
    intro j k
    rw [diagonal_mul_apply, ballardInnerRightZeroed_apply]
    rcases fin_two_cases j with rfl | rfl
    · rw [hc0, hr0, hd0]
      simp [B]
    · rw [hc1, hr1, hd1]
      simp [B]; norm_num
  have hA4 : 4 ≤ Matrix.maxNorm A := by
    calc (4 : ℝ) = |A 0 0| := by simp [A]
      _ ≤ Matrix.maxNorm A := Matrix.abs_apply_le_maxNorm A 0 0
  have hB4 : 4 ≤ Matrix.maxNorm B := by
    calc (4 : ℝ) = |B 1 0| := by simp [B]
      _ ≤ Matrix.maxNorm B := Matrix.abs_apply_le_maxNorm B 1 0
  refine ⟨A, B, ?_⟩
  have hLHS :
      Matrix.maxNorm (ballardInnerLeftZeroed A B * Matrix.diagonal (ballardInnerScale A B)) *
          Matrix.maxNorm
            (Matrix.diagonal (fun j ↦ (ballardInnerScale A B j)⁻¹) *
              ballardInnerRightZeroed A B) ≤ 4 := by
    calc Matrix.maxNorm (ballardInnerLeftZeroed A B * Matrix.diagonal (ballardInnerScale A B)) *
          Matrix.maxNorm
            (Matrix.diagonal (fun j ↦ (ballardInnerScale A B j)⁻¹) *
              ballardInnerRightZeroed A B)
        ≤ 2 * 2 := mul_le_mul hL hR (Matrix.maxNorm_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have hRHS : 16 ≤ Matrix.maxNorm A * Matrix.maxNorm B := by
    calc (16 : ℝ) = 4 * 4 := by norm_num
      _ ≤ Matrix.maxNorm A * Matrix.maxNorm B := mul_le_mul hA4 hB4 (by norm_num) (by linarith)
  linarith

end BallardInnerScaling

end Papers.arxiv_2609_12307
