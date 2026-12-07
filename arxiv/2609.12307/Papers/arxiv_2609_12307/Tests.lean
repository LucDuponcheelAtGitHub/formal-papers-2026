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
public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GEMM Accuracy Test Suites and $f_X(n)$ Lower-Bound Constructions

Formalization of the diagnostic GEMM test families (`Test_1a`–`1c`, `Test_2a`–`2c`, `Test_3`, and
`Test_4a`–`4b`) and the IEEE-754 binary64 extremal examples for $f_A(n)$ and $f_B(n)$, proved under
standard Lean axioms.

## Main declarations

- **Test 1 (`Test_1a`–`1c`)**: zero-row/zero-column annihilation, complementary sparsity exact
  zeros (`test1b_mul_eq_zero`, `exists_test1b_gradeB_not_gradeA`), and single-overlap isolation
  (`test1c_gradeA_rel_error`, `exists_test1c_fin2_outer_scaled_flush_fails_gradeA`).
- **Test 2 (`Test_2a`–`2c`)**: rank-1 inner scaling (`test2a_inner_scaled_maxNorm_prod`),
  circular-shift balancing (`circularShiftA`, `circularShiftB`) with permutations, and
  sign-diagonal obfuscation preserving off-mask positivity.
- **Test 3 & Test 4**: outer-scaled `[1, 2]` relative accuracy under Grade `B`, `Fin 2` Grade `C`
  vs. Grade `B` separation (`exists_test3_gradeC_not_gradeB`), outer/inner permutation identities,
  and the `Fin 3` binary64 non-associativity witness (`exists_test4b_binary64_nonassoc`).
- **Extremal $f_X(n)$ constructions (binary64)**: sequential and tree reductions (`seqRnSum53`,
  `seqRnDot53`, `treeRnSum53`, `treeRnDot53`), linear/logarithmic $f_A(n)$ bounds
  (`seqRnDot53_linear_fA`, `treeRnDot53_log_fA`), Ozaki slice truncation
  (`ozaki_slice_truncation_example`), and quadratic $f_B(n)$ growth (`quadratic_fB_seqRnDot53`).

## Source correspondence

- `main_v3_long-version.tex` (arXiv:2609.12307v1), Section 4 &
  Section 4.1 (`Testing` and IEEE-754 binary64 $f_X(n)$ lower-bound constructions).

-/

public section

namespace Papers.arxiv_2609_12307

open scoped Matrix

/-! ### Private matrix and `Fin` helpers -/

section Helpers

private theorem fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  rcases j with ⟨_ | _ | _, h⟩
  exacts [Or.inl rfl, Or.inr rfl, absurd h (by omega)]

private theorem rowmax_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    rowmax M i = max (M i 0) (M i 1) := le_antisymm
  (rowmax_le_iff.mpr fun j ↦ by
    rcases fin_two_cases j with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _])
  (max_le (le_rowmax M i 0) (le_rowmax M i 1))

private theorem colmax_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) :
    colmax M j = max (M 0 j) (M 1 j) := le_antisymm
  (colmax_le_iff.mpr fun i ↦ by
    rcases fin_two_cases i with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _])
  (max_le (le_colmax M 0 j) (le_colmax M 1 j))

private theorem diagonal_mul_apply {I J : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℝ) (A : Matrix I J ℝ) (i : I) (j : J) : (Matrix.diagonal d * A) i j = d i * A i j :=
  Matrix.diagonal_mul d A i j

private theorem mul_diagonal_apply {I J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) (d : J → ℝ) (i : I) (j : J) : (A * Matrix.diagonal d) i j = A i j * d j :=
  Matrix.mul_diagonal d A i j

private theorem permMatrix_mul_apply {I J : Type*} [Fintype I] [DecidableEq I]
    (p : Equiv.Perm I) (A : Matrix I J ℝ) (i : I) (j : J) :
    (p.permMatrix ℝ * A) i j = A (p i) j := by
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun r _ ↦ show (p.permMatrix ℝ) i r * A r j =
      if r = p i then A r j else 0 by
    simp only [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply]
    rcases eq_or_ne r (p i) with rfl | hne <;> [simp; simp [hne, Ne.symm hne]],
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

private theorem mul_permMatrix_apply {I J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) (p : Equiv.Perm J) (i : I) (j : J) :
    (A * p.permMatrix ℝ) i j = A i (p⁻¹ j) := by
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun r _ ↦ show A i r * (p.permMatrix ℝ) r j =
      if r = p⁻¹ j then A i r else 0 by
    simp only [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply]
    by_cases h1 : p r = j
    · simp [(Equiv.eq_symm_apply p).mpr h1]
    · simp only [Option.mem_def, Option.some.injEq, h1, ↓reduceIte, mul_zero]
      split_ifs with h2
      · exact absurd ((Equiv.eq_symm_apply p).mp h2) h1
      · rfl, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

private theorem permMatrix_mul_permMatrix_transpose {I : Type*} [Fintype I] [DecidableEq I]
    (p : Equiv.Perm I) : p.permMatrix ℝ * (p.permMatrix ℝ)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

private theorem permMatrix_transpose_mul_permMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (p : Equiv.Perm I) : (p.permMatrix ℝ)ᵀ * p.permMatrix ℝ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

end Helpers

/-! ### Test 1 series: zero rows/columns, complementary sparsity, and single-overlap isolation -/

section Test1

variable {I J K : Type*}

/-- Test 1a: if row `i` of `A` or column `k` of `B` is zero, then `(A * B) i k = 0`. -/
theorem test1a_mul_eq_zero [Fintype J] (A : Matrix I J ℝ) (B : Matrix J K ℝ) (i : I) (k : K)
    (h : (∀ j, A i j = 0) ∨ (∀ j, B j k = 0)) : (A * B) i k = 0 := by
  rw [Matrix.mul_apply]; rcases h with hA | hB <;>
    exact Finset.sum_eq_zero fun j _ ↦ by simp [*, zero_mul, mul_zero]

/-- Test 1a: if row `i` of `A` or column `k` of `B` is zero, then `(|A| * |B|) i k = 0`. -/
theorem test1a_entryAbs_mul_eq_zero [Fintype J] (A : Matrix I J ℝ) (B : Matrix J K ℝ)
    (i : I) (k : K) (h : (∀ j, A i j = 0) ∨ (∀ j, B j k = 0)) :
    (Matrix.entryAbs A * Matrix.entryAbs B) i k = 0 := by
  rw [Matrix.mul_apply]; rcases h with hA | hB <;>
    exact Finset.sum_eq_zero fun j _ ↦ by simp [Matrix.entryAbs_apply, *]

/-- Test 1a: Grade `A` forces `Chat i k = 0` whenever row `i` of `A` or column `k` of `B` is
identically zero. -/
theorem test1a_gradeA_eq_zero [Fintype J] {f eps : ℝ} {A : Matrix I J ℝ} {B : Matrix J K ℝ}
    {Chat : Matrix I K ℝ} (hA : IsGemmGradeA f eps A B Chat) (i : I) (k : K)
    (h : (∀ j, A i j = 0) ∨ (∀ j, B j k = 0)) : Chat i k = 0 := by
  have hb := (isGemmGradeA_iff f eps A B Chat).mp hA i k
  rw [gemmError_apply, test1a_mul_eq_zero A B i k h, sub_zero,
    test1a_entryAbs_mul_eq_zero A B i k h, mul_zero] at hb
  exact abs_nonpos_iff.mp hb

/-- Test 1a: any nonzero entry `Chat i k` in a zero row of `A` or zero column of `B` refutes
Grade `A`. -/
theorem test1a_nonzero_not_gradeA [Fintype J] (f eps : ℝ) (A : Matrix I J ℝ) (B : Matrix J K ℝ)
    (Chat : Matrix I K ℝ) (i : I) (k : K) (h : (∀ j, A i j = 0) ∨ (∀ j, B j k = 0))
    (hChat : Chat i k ≠ 0) : ¬ IsGemmGradeA f eps A B Chat :=
  fun hA ↦ hChat (test1a_gradeA_eq_zero hA i k h)

/-- Gaming Test 1a via outer scaling: `dumitrescuMatMul` explicitly zeros entries corresponding to
zero rows of `A` or zero columns of `B`. -/
theorem dumitrescuMatMul_zero_row_col [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype K] [DecidableEq K] [Nonempty J]
    (mult : Matrix I J ℝ → Matrix J K ℝ → Matrix I K ℝ)
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (i : I) (k : K)
    (h : (∀ j, A i j = 0) ∨ (∀ j, B j k = 0)) : dumitrescuMatMul mult A B i k = 0 := by
  have hzero : rowmax (Matrix.entryAbs A) i = 0 ∨ colmax (Matrix.entryAbs B) k = 0 := h.elim
    (fun hA ↦ Or.inl ((rowmax_entryAbs_eq_zero_iff A i).mpr hA))
    (fun hB ↦ Or.inr ((colmax_entryAbs_eq_zero_iff B k).mpr hB))
  rw [dumitrescuMatMul_apply]; simp only [hzero, ↓reduceIte]

/-- Test 1b: complementary sparsity on `(i, k)` via `S : Finset J` gives `(A * B) i k = 0`. -/
theorem test1b_mul_eq_zero [Fintype J] (A : Matrix I J ℝ) (B : Matrix J K ℝ) (i : I) (k : K)
    (S : Finset J) (hA : ∀ r ∈ S, A i r = 0) (hB : ∀ s ∉ S, B s k = 0) :
    (A * B) i k = 0 := by
  rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun j _ ↦ by
    by_cases hj : j ∈ S <;> simp [hj, hA, hB]

/-- Test 1b: complementary sparsity on `(i, k)` via `S : Finset J` gives
`(|A| * |B|) i k = 0`. -/
theorem test1b_entryAbs_mul_eq_zero [Fintype J] (A : Matrix I J ℝ) (B : Matrix J K ℝ)
    (i : I) (k : K) (S : Finset J) (hA : ∀ r ∈ S, A i r = 0) (hB : ∀ s ∉ S, B s k = 0) :
    (Matrix.entryAbs A * Matrix.entryAbs B) i k = 0 := by
  rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun j _ ↦ by
    rw [Matrix.entryAbs_apply, Matrix.entryAbs_apply]; by_cases hj : j ∈ S <;> simp [hj, hA, hB]

/-- Test 1b: Grade `A` forces `Chat i k = 0` under complementary sparsity `(S, Sᶜ)`. -/
theorem test1b_gradeA_eq_zero [Fintype J] {f eps : ℝ} {A : Matrix I J ℝ} {B : Matrix J K ℝ}
    {Chat : Matrix I K ℝ} (hA : IsGemmGradeA f eps A B Chat) (i : I) (k : K) (S : Finset J)
    (hSA : ∀ r ∈ S, A i r = 0) (hSB : ∀ s ∉ S, B s k = 0) : Chat i k = 0 := by
  have hb := (isGemmGradeA_iff f eps A B Chat).mp hA i k
  rw [gemmError_apply, test1b_mul_eq_zero A B i k S hSA hSB, sub_zero,
    test1b_entryAbs_mul_eq_zero A B i k S hSA hSB, mul_zero] at hb
  exact abs_nonpos_iff.mp hb

/-- Test 1b: any conventional floating-point GEMM `FloatingPoint.flMatMul` computes exact `0`
under complementary sparsity `(S, Sᶜ)`. -/
theorem test1b_flMatMul_eq_zero {n : ℕ} (A : Matrix I (Fin n) ℝ) (B : Matrix (Fin n) K ℝ)
    (δ η : I → K → Fin n → ℝ) (i : I) (k : K) (S : Finset (Fin n))
    (hSA : ∀ r ∈ S, A i r = 0) (hSB : ∀ s ∉ S, B s k = 0) :
    FloatingPoint.flMatMul A B δ η i k = 0 := by
  have hle : ∀ j, |δ i k j| ≤ ∑ m : Fin n, (|δ i k m| + |η i k m|) := fun j ↦
    le_trans (le_add_of_nonneg_right (abs_nonneg _)) (Finset.single_le_sum
      (fun m _ ↦ add_nonneg (abs_nonneg (δ i k m)) (abs_nonneg (η i k m))) (Finset.mem_univ j))
  have hle' : ∀ j, |η i k j| ≤ ∑ m : Fin n, (|δ i k m| + |η i k m|) := fun j ↦
    le_trans (le_add_of_nonneg_left (abs_nonneg _)) (Finset.single_le_sum
      (fun m _ ↦ add_nonneg (abs_nonneg (δ i k m)) (abs_nonneg (η i k m))) (Finset.mem_univ j))
  have herr := FloatingPoint.entryAbs_mul_sub_flMatMul_le_mul A B
    (fun _ _ ↦ δ i k) (fun _ _ ↦ η i k)
    (Finset.sum_nonneg fun j _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
    (fun _ _ ↦ hle) (fun _ _ ↦ hle') i k
  simp only [Matrix.entryAbs_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    FloatingPoint.flMatMul_apply] at herr
  rw [test1b_mul_eq_zero A B i k S hSA hSB, test1b_entryAbs_mul_eq_zero A B i k S hSA hSB,
    zero_sub, abs_neg, mul_zero] at herr
  rw [FloatingPoint.flMatMul_apply]; exact abs_nonpos_iff.mp herr

/-- Test 1b `Fin 2` witness: complementary sparsity with nonzero row/col maxima where
`Chat 0 0 = eps` passes Grade `B` (factor `1`) yet fails Grade `A` for all `f ≥ 0`. -/
theorem exists_test1b_gradeB_not_gradeA {eps : ℝ} (heps : 0 < eps) :
    ∃ (A B Chat : Matrix (Fin 2) (Fin 2) ℝ) (S : Finset (Fin 2)),
      (∀ r ∈ S, A 0 r = 0) ∧ (∀ s ∉ S, B s 0 = 0) ∧
      rowmax (Matrix.entryAbs A) 0 ≠ 0 ∧ colmax (Matrix.entryAbs B) 0 ≠ 0 ∧
      Chat 0 0 = eps ∧ IsGemmGradeB 1 eps A B Chat ∧
      ∀ f, 0 ≤ f → ¬ IsGemmGradeA f eps A B Chat := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j k ↦ if j = 0 ∧ k = 0 then 1 else 0
  let Chat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i k ↦ if i = 0 ∧ k = 0 then eps else 0
  let S : Finset (Fin 2) := {0}
  have hSA : ∀ r ∈ S, A 0 r = 0 := fun r hr ↦ by rw [Finset.mem_singleton.mp hr]; simp [A]
  have hSB : ∀ s ∉ S, B s 0 = 0 := fun s hs ↦ by
    rcases fin_two_cases s with rfl | rfl <;> simp_all [S, B]
  have hr0 : rowmax (Matrix.entryAbs A) 0 = 1 := by rw [rowmax_fin_two]; simp [A]
  have hc0 : colmax (Matrix.entryAbs B) 0 = 1 := by rw [colmax_fin_two]; simp [B]
  refine ⟨A, B, Chat, S, hSA, hSB, by rw [hr0]; exact one_ne_zero,
    by rw [hc0]; exact one_ne_zero, by simp [Chat], ?_, ?_⟩
  · rw [isGemmGradeB_iff]; intro i k
    have hmul : (A * B) i k = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      rcases fin_two_cases i with rfl | rfl <;>
        rcases fin_two_cases k with rfl | rfl <;> simp [A, B]
    rw [gemmError_apply, hmul, sub_zero]
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases k with rfl | rfl
    · rw [hr0, hc0]; simp [Chat, abs_of_pos heps]
    all_goals
      simp only [Chat, Matrix.of_apply, Fin.isValue, one_ne_zero, and_false, false_and, and_self,
        ↓reduceIte, abs_zero, one_mul]
      exact mul_nonneg heps.le
        (mul_nonneg (rowmax_entryAbs_nonneg A _) (colmax_entryAbs_nonneg B _))
  · intro f _ hA
    have h0 := test1b_gradeA_eq_zero hA 0 0 S hSA hSB
    simp only [Chat, Matrix.of_apply, and_self, ↓reduceIte] at h0; exact heps.ne' h0

/-- Test 1c: when `A i j * B j k = 0` for all `j ≠ k₀` and `A i k₀ = B k₀ k = x`, the exact
product `(A * B) i k` equals `x ^ 2`. -/
theorem test1c_mul_eq [Fintype J] (A : Matrix I J ℝ) (B : Matrix J K ℝ)
    (i : I) (k : K) (k₀ : J) (x : ℝ)
    (hsparse : ∀ j, j ≠ k₀ → A i j = 0 ∨ B j k = 0) (hA : A i k₀ = x) (hB : B k₀ k = x) :
    (A * B) i k = x ^ 2 := by
  classical
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun j _ ↦ show A i j * B j k =
      if j = k₀ then x ^ 2 else 0 by
    split_ifs with hj
    · subst hj; rw [hA, hB, sq]
    · rcases hsparse j hj with h0 | h0 <;> simp [h0], Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Test 1c: when `A i j * B j k = 0` for all `j ≠ k₀` and `A i k₀ = B k₀ k = x`, the magnitude
product `(|A| * |B|) i k` also equals `x ^ 2`. -/
theorem test1c_entryAbs_mul_eq [Fintype J] (A : Matrix I J ℝ) (B : Matrix J K ℝ)
    (i : I) (k : K) (k₀ : J) (x : ℝ)
    (hsparse : ∀ j, j ≠ k₀ → A i j = 0 ∨ B j k = 0) (hA : A i k₀ = x) (hB : B k₀ k = x) :
    (Matrix.entryAbs A * Matrix.entryAbs B) i k = x ^ 2 := by
  classical
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun j _ ↦ show
      Matrix.entryAbs A i j * Matrix.entryAbs B j k = if j = k₀ then x ^ 2 else 0 by
    rw [Matrix.entryAbs_apply, Matrix.entryAbs_apply]; split_ifs with hj
    · subst hj; rw [hA, hB, ← abs_mul, ← sq, abs_sq]
    · rcases hsparse j hj with h0 | h0 <;> simp [h0], Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Test 1c: Grade `A` enforces relative accuracy `|Chat i k - x ^ 2| ≤ f * eps * x ^ 2` on a
single-overlap entry `(i, k)`. -/
theorem test1c_gradeA_rel_error [Fintype J] {f eps : ℝ}
    {A : Matrix I J ℝ} {B : Matrix J K ℝ} {Chat : Matrix I K ℝ}
    (hGA : IsGemmGradeA f eps A B Chat) (i : I) (k : K) (k₀ : J) (x : ℝ)
    (hsparse : ∀ j, j ≠ k₀ → A i j = 0 ∨ B j k = 0) (hA : A i k₀ = x) (hB : B k₀ k = x) :
    |Chat i k - x ^ 2| ≤ f * eps * x ^ 2 := by
  have hb := (isGemmGradeA_iff f eps A B Chat).mp hGA i k
  rwa [gemmError_apply, test1c_mul_eq A B i k k₀ x hsparse hA hB,
    test1c_entryAbs_mul_eq A B i k k₀ x hsparse hA hB] at hb

/-- Test 1c: flushing the single-overlap entry `Chat i k` to `0` violates Grade `A` whenever
`x ≠ 0` and `f * eps < 1`. -/
theorem test1c_zero_not_gradeA [Fintype J] (f eps : ℝ)
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (Chat : Matrix I K ℝ)
    (i : I) (k : K) (k₀ : J) (x : ℝ)
    (hsparse : ∀ j, j ≠ k₀ → A i j = 0 ∨ B j k = 0) (hA : A i k₀ = x) (hB : B k₀ k = x)
    (hx : x ≠ 0) (hfe : f * eps < 1) (hChat : Chat i k = 0) : ¬ IsGemmGradeA f eps A B Chat := by
  intro hGA; have hrel := test1c_gradeA_rel_error hGA i k k₀ x hsparse hA hB
  rw [hChat, zero_sub, abs_neg, abs_sq] at hrel
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx; nlinarith

/-- Test 1c: conventional floating-point GEMM `FloatingPoint.flMatMul` preserves relative accuracy
on the single-overlap entry with relative error at most `(1 + u) ^ n - 1`. -/
theorem test1c_flMatMul_rel_error {n : ℕ} (A : Matrix I (Fin n) ℝ) (B : Matrix (Fin n) K ℝ)
    (δ η : I → K → Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hδ : ∀ i k j, |δ i k j| ≤ u) (hη : ∀ i k j, |η i k j| ≤ u)
    (i : I) (k : K) (k₀ : Fin n) (x : ℝ)
    (hsparse : ∀ j, j ≠ k₀ → A i j = 0 ∨ B j k = 0) (hA : A i k₀ = x) (hB : B k₀ k = x) :
    |FloatingPoint.flMatMul A B δ η i k - x ^ 2| ≤ ((1 + u) ^ n - 1) * x ^ 2 := by
  have herr := FloatingPoint.entryAbs_mul_sub_flMatMul_le_mul A B δ η hu hδ hη i k
  simp only [Matrix.entryAbs_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at herr
  rwa [abs_sub_comm, test1c_mul_eq A B i k k₀ x hsparse hA hB,
    test1c_entryAbs_mul_eq A B i k k₀ x hsparse hA hB] at herr

/-- Test 1c `Fin 2` witness (`0 < x ≤ M`, `x / M ≤ τ`): outer-scaling and flushing `≤ τ` to `0`
yields `Chat 0 0 = 0` instead of `x ^ 2` and fails Grade `A` for all `f * eps < 1`. -/
theorem exists_test1c_fin2_outer_scaled_flush_fails_gradeA {M x τ : ℝ}
    (hx : 0 < x) (hxM : x ≤ M) (hflush : x / M ≤ τ) :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      let multFlush : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ →
          Matrix (Fin 2) (Fin 2) ℝ :=
        fun X Y ↦ Matrix.of fun i k ↦ if |(X * Y) i k| ≤ τ then 0 else (X * Y) i k
      let Chat := dumitrescuMatMul multFlush A B
      (A * B) 0 0 = x ^ 2 ∧ Chat 0 0 = 0 ∧
      ∀ f eps, f * eps < 1 → ¬ IsGemmGradeA f eps A B Chat := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then x else if i = 0 ∧ j = 1 then M else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j k ↦ if j = 0 ∧ k = 0 then x else 0
  have hM : 0 < M := lt_of_lt_of_le hx hxM
  have hr0 : rowmax (Matrix.entryAbs A) 0 = M := by
    rw [rowmax_fin_two, Matrix.entryAbs_apply, Matrix.entryAbs_apply]
    simp [A, abs_of_pos hx, abs_of_pos hM, max_eq_right hxM]
  have hc0 : colmax (Matrix.entryAbs B) 0 = x := by
    rw [colmax_fin_two, Matrix.entryAbs_apply, Matrix.entryAbs_apply]
    simp [B, abs_of_pos hx, max_eq_left hx.le]
  let multFlush : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ →
      Matrix (Fin 2) (Fin 2) ℝ :=
    fun X Y ↦ Matrix.of fun i k ↦ if |(X * Y) i k| ≤ τ then 0 else (X * Y) i k
  have hChat00 : dumitrescuMatMul multFlush A B 0 0 = 0 := by
    have hne : ¬ (rowmax (Matrix.entryAbs A) 0 = 0 ∨ colmax (Matrix.entryAbs B) 0 = 0) := by
      rw [hr0, hc0]; exact not_or.mpr ⟨hM.ne', hx.ne'⟩
    rw [dumitrescuMatMul_apply]; simp only [hne, ↓reduceIte]
    have hXY00 : ((Matrix.diagonal (dumitrescuLeftScale A) * A) *
        (B * Matrix.diagonal (dumitrescuRightScale B))) 0 0 = x / M := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, diagonal_mul_apply, mul_diagonal_apply,
        diagonal_mul_apply, mul_diagonal_apply, dumitrescuLeftScale_def, dumitrescuRightScale_def,
        hr0, hc0]
      simp [A, B, hM.ne', hx.ne']; field_simp [hM.ne', hx.ne']
    simp [multFlush, hXY00, abs_of_nonneg (div_nonneg hx.le hM.le), hflush]
  refine ⟨A, B, by rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [A, B, sq], hChat00,
    fun f eps hfe ↦ test1c_zero_not_gradeA f eps A B (dumitrescuMatMul multFlush A B) 0 0 0 x
      (fun j hj ↦ ?_) (by simp [A]) (by simp [B]) hx.ne' hfe hChat00⟩
  rcases fin_two_cases j with rfl | rfl
  · exact absurd rfl hj
  · exact Or.inr (by simp [B])

end Test1

/-! ### Test 2 series: inner scaling, circular shifts, permutations, and sign obfuscation -/

section Test2a

variable {I J K : Type*}

/-- Test 2a: for `y j = x j * d j` and `z j = (d j)⁻¹ * x j` (`d j ≠ 0`), the rank-1 outer
product of constant-row `y` and constant-column `z` has every entry equal to `∑ j, x j ^ 2`. -/
theorem test2a_mul_eq [Fintype J] (x d : J → ℝ) (hd : ∀ j, d j ≠ 0) (i : I) (k : K) :
    (Matrix.of (fun (_ : I) j ↦ x j * d j) *
      Matrix.of (fun j (_ : K) ↦ (d j)⁻¹ * x j)) i k = ∑ j : J, x j ^ 2 := by
  rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.of_apply]
  rw [show x j * d j * ((d j)⁻¹ * x j) = (x j * x j) * (d j * (d j)⁻¹) by ring,
    mul_inv_cancel₀ (hd j), mul_one, sq]

/-- Test 2a: the magnitude product `|A| * |B|` of the rank-1 scaled matrices also has every
entry equal to `∑ j, x j ^ 2`. -/
theorem test2a_entryAbs_mul_eq [Fintype J] (x d : J → ℝ) (hd : ∀ j, d j ≠ 0) (i : I) (k : K) :
    (Matrix.entryAbs (Matrix.of (fun (_ : I) j ↦ x j * d j)) *
      Matrix.entryAbs (Matrix.of (fun j (_ : K) ↦ (d j)⁻¹ * x j))) i k = ∑ j : J, x j ^ 2 := by
  rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.entryAbs_apply, Matrix.of_apply, abs_mul, abs_inv]
  rw [show |x j| * |d j| * (|d j|⁻¹ * |x j|) = (|x j| * |x j|) * (|d j| * |d j|⁻¹) by ring,
    mul_inv_cancel₀ (abs_ne_zero.mpr (hd j)), mul_one, ← sq, sq_abs]

/-- Gaming Test 2a: inner scaling `A * D₃` with `d₃ j = (d j)⁻¹` recovers constant-row `x`. -/
theorem test2a_inner_scaled_left [Fintype J] [DecidableEq J] (x d : J → ℝ) (hd : ∀ j, d j ≠ 0) :
    Matrix.of (fun (_ : I) j ↦ x j * d j) * Matrix.diagonal (fun j ↦ (d j)⁻¹) =
      Matrix.of (fun (_ : I) j ↦ x j) := by
  ext i j; rw [mul_diagonal_apply, Matrix.of_apply, Matrix.of_apply, mul_assoc,
    mul_inv_cancel₀ (hd j), mul_one]

/-- Gaming Test 2a: inner scaling `D₃⁻¹ * B` with `d₃ j = (d j)⁻¹` recovers constant-column
`x`. -/
theorem test2a_inner_scaled_right [Fintype J] [DecidableEq J] (x d : J → ℝ) (hd : ∀ j, d j ≠ 0) :
    Matrix.diagonal (fun j ↦ ((d j)⁻¹)⁻¹) * Matrix.of (fun j (_ : K) ↦ (d j)⁻¹ * x j) =
      Matrix.of (fun j (_ : K) ↦ x j) := by
  ext j k; rw [diagonal_mul_apply, Matrix.of_apply, Matrix.of_apply, inv_inv, ← mul_assoc,
    mul_inv_cancel₀ (hd j), one_mul]

/-- Gaming Test 2a: inner diagonal scaling collapses the max-norm product of the scaled factors
to `(max_j |x j|) ^ 2`. -/
theorem test2a_inner_scaled_maxNorm_prod [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq J] [Nonempty I] [Nonempty J] [Nonempty K] (x d : J → ℝ) (hd : ∀ j, d j ≠ 0) :
    Matrix.maxNorm
        (Matrix.of (fun (_ : I) j ↦ x j * d j) * Matrix.diagonal (fun j ↦ (d j)⁻¹)) *
      Matrix.maxNorm
        (Matrix.diagonal (fun j ↦ ((d j)⁻¹)⁻¹) *
          Matrix.of (fun j (_ : K) ↦ (d j)⁻¹ * x j)) =
      (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |x j|)) ^ 2 := by
  rw [test2a_inner_scaled_left x d hd, test2a_inner_scaled_right x d hd]
  set m : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |x j|)
  have hm_nn : 0 ≤ m := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ (Classical.arbitrary J)))
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ |x j|)
  rw [show Matrix.maxNorm (Matrix.of (fun (_ : I) j ↦ x j)) = m from le_antisymm
      ((Matrix.maxNorm_le_iff hm_nn).mpr fun _ j ↦
        Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ j))
      (calc m = |x j₀| := hj₀
        _ = |(Matrix.of (fun (_ : I) j ↦ x j)) (Classical.arbitrary I) j₀| := by simp
        _ ≤ Matrix.maxNorm (Matrix.of (fun (_ : I) j ↦ x j)) := Matrix.abs_apply_le_maxNorm _ _ _),
    show Matrix.maxNorm (Matrix.of (fun j (_ : K) ↦ x j)) = m from le_antisymm
      ((Matrix.maxNorm_le_iff hm_nn).mpr fun j _ ↦
        Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ j))
      (calc m = |x j₀| := hj₀
        _ = |(Matrix.of (fun j (_ : K) ↦ x j)) j₀ (Classical.arbitrary K)| := by simp
        _ ≤ Matrix.maxNorm (Matrix.of (fun j (_ : K) ↦ x j)) := Matrix.abs_apply_le_maxNorm _ _ _),
    sq]

end Test2a

section Test2b

/-- Test 2b left matrix: row `i` is the circular shift `j ↦ y (j - i)` of `y : Fin n → ℝ`. -/
def circularShiftA {n : ℕ} (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ y (j - i)

/-- Test 2b right matrix: column `k` is the circular shift `j ↦ z (j - k)` of `z : Fin n → ℝ`. -/
def circularShiftB {n : ℕ} (z : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ z (j - k)

/-- Definitional expansion of `circularShiftA`. -/
theorem circularShiftA_def {n : ℕ} (y : Fin n → ℝ) :
    circularShiftA y = Matrix.of fun i j ↦ y (j - i) := by rfl

/-- Entrywise expansion of `circularShiftA`. -/
@[simp, grind =] theorem circularShiftA_apply {n : ℕ} (y : Fin n → ℝ) (i j : Fin n) :
    circularShiftA y i j = y (j - i) := by rfl

/-- Definitional expansion of `circularShiftB`. -/
theorem circularShiftB_def {n : ℕ} (z : Fin n → ℝ) :
    circularShiftB z = Matrix.of fun j k ↦ z (j - k) := by rfl

/-- Entrywise expansion of `circularShiftB`. -/
@[simp, grind =] theorem circularShiftB_apply {n : ℕ} (z : Fin n → ℝ) (j k : Fin n) :
    circularShiftB z j k = z (j - k) := by rfl

/-- Every row of `|circularShiftA y|` has maximum entry equal to `max_t |y t|`. -/
theorem rowmax_entryAbs_circularShiftA {n : ℕ} [NeZero n] (y : Fin n → ℝ) (i : Fin n) :
    rowmax (Matrix.entryAbs (circularShiftA y)) i =
      Finset.univ.sup' Finset.univ_nonempty (fun t ↦ |y t|) := by
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun t ↦ |y t|)
  exact le_antisymm (rowmax_le_iff.mpr fun j ↦ by
      rw [Matrix.entryAbs_apply, circularShiftA_apply]
      exact Finset.le_sup' (fun t ↦ |y t|) (Finset.mem_univ _))
    (le_trans (le_of_eq (by rw [ht, Matrix.entryAbs_apply, circularShiftA_apply,
      add_sub_cancel_right])) (le_rowmax _ i (t + i)))

/-- Every column of `|circularShiftA y|` has maximum entry equal to `max_t |y t|`. -/
theorem colmax_entryAbs_circularShiftA {n : ℕ} [NeZero n] (y : Fin n → ℝ) (j : Fin n) :
    colmax (Matrix.entryAbs (circularShiftA y)) j =
      Finset.univ.sup' Finset.univ_nonempty (fun t ↦ |y t|) := by
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun t ↦ |y t|)
  exact le_antisymm (colmax_le_iff.mpr fun i ↦ by
      rw [Matrix.entryAbs_apply, circularShiftA_apply]
      exact Finset.le_sup' (fun t ↦ |y t|) (Finset.mem_univ _))
    (le_trans (le_of_eq (by rw [ht, Matrix.entryAbs_apply, circularShiftA_apply,
      sub_sub_cancel])) (le_colmax _ (j - t) j))

/-- Every row of `|circularShiftB z|` has maximum entry equal to `max_t |z t|`. -/
theorem rowmax_entryAbs_circularShiftB {n : ℕ} [NeZero n] (z : Fin n → ℝ) (j : Fin n) :
    rowmax (Matrix.entryAbs (circularShiftB z)) j =
      Finset.univ.sup' Finset.univ_nonempty (fun t ↦ |z t|) := by
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun t ↦ |z t|)
  exact le_antisymm (rowmax_le_iff.mpr fun k ↦ by
      rw [Matrix.entryAbs_apply, circularShiftB_apply]
      exact Finset.le_sup' (fun t ↦ |z t|) (Finset.mem_univ _))
    (le_trans (le_of_eq (by rw [ht, Matrix.entryAbs_apply, circularShiftB_apply,
      sub_sub_cancel])) (le_rowmax _ j (j - t)))

/-- Every column of `|circularShiftB z|` has maximum entry equal to `max_t |z t|`. -/
theorem colmax_entryAbs_circularShiftB {n : ℕ} [NeZero n] (z : Fin n → ℝ) (k : Fin n) :
    colmax (Matrix.entryAbs (circularShiftB z)) k =
      Finset.univ.sup' Finset.univ_nonempty (fun t ↦ |z t|) := by
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun t ↦ |z t|)
  exact le_antisymm (colmax_le_iff.mpr fun j ↦ by
      rw [Matrix.entryAbs_apply, circularShiftB_apply]
      exact Finset.le_sup' (fun t ↦ |z t|) (Finset.mem_univ _))
    (le_trans (le_of_eq (by rw [ht, Matrix.entryAbs_apply, circularShiftB_apply,
      add_sub_cancel_right])) (le_colmax _ (t + k) k))

/-- Every diagonal entry of `circularShiftA y * circularShiftB z` equals `∑ j, y j * z j`. -/
theorem circularShift_mul_diag {n : ℕ} (y z : Fin n → ℝ) (i : Fin n) :
    (circularShiftA y * circularShiftB z) i i = ∑ j : Fin n, y j * z j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [Matrix.mul_apply]; simp only [circularShiftA_apply, circularShiftB_apply]
    exact Equiv.sum_comp (Equiv.subRight i) (fun t ↦ y t * z t)

/-- When `y j = x j * d j` and `z j = (d j)⁻¹ * x j` (`d j ≠ 0`), every diagonal entry of
`circularShiftA y * circularShiftB z` equals `∑ j, x j ^ 2`. -/
theorem circularShift_mul_diag_scaled {n : ℕ} (x d : Fin n → ℝ) (hd : ∀ j, d j ≠ 0) (i : Fin n) :
    (circularShiftA (fun j ↦ x j * d j) * circularShiftB (fun j ↦ (d j)⁻¹ * x j)) i i =
      ∑ j : Fin n, x j ^ 2 := by
  rw [circularShift_mul_diag]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show x j * d j * ((d j)⁻¹ * x j) = (x j * x j) * (d j * (d j)⁻¹) by ring,
      mul_inv_cancel₀ (hd j), mul_one, sq]

private theorem rowmax_permMatrix_mul {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [Nonempty J] (p : Equiv.Perm I) (M : Matrix I J ℝ) (i : I) :
    rowmax (Matrix.entryAbs (p.permMatrix ℝ * M)) i = rowmax (Matrix.entryAbs M) (p i) :=
  le_antisymm
    (rowmax_le_iff.mpr fun j ↦ by
      rw [Matrix.entryAbs_apply, permMatrix_mul_apply, ← Matrix.entryAbs_apply]; apply le_rowmax)
    (rowmax_le_iff.mpr fun j ↦ by
      rw [Matrix.entryAbs_apply, ← permMatrix_mul_apply p M i j, ← Matrix.entryAbs_apply]
      apply le_rowmax)

private theorem rowmax_mul_permMatrix {I J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (M : Matrix I J ℝ) (p : Equiv.Perm J) (i : I) :
    rowmax (Matrix.entryAbs (M * p.permMatrix ℝ)) i = rowmax (Matrix.entryAbs M) i :=
  le_antisymm
    (rowmax_le_iff.mpr fun j ↦ by
      rw [Matrix.entryAbs_apply, mul_permMatrix_apply, ← Matrix.entryAbs_apply]; apply le_rowmax)
    (rowmax_le_iff.mpr fun j ↦ le_trans (le_of_eq (by
      rw [Matrix.entryAbs_apply, Matrix.entryAbs_apply, mul_permMatrix_apply]; simp))
      (le_rowmax _ i (p j)))

private theorem colmax_permMatrix_mul {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : Equiv.Perm I) (M : Matrix I J ℝ) (j : J) :
    colmax (Matrix.entryAbs (p.permMatrix ℝ * M)) j = colmax (Matrix.entryAbs M) j :=
  le_antisymm
    (colmax_le_iff.mpr fun i ↦ by
      rw [Matrix.entryAbs_apply, permMatrix_mul_apply, ← Matrix.entryAbs_apply]; apply le_colmax)
    (colmax_le_iff.mpr fun i ↦ le_trans (le_of_eq (by
      rw [Matrix.entryAbs_apply, Matrix.entryAbs_apply, permMatrix_mul_apply]; simp))
      (le_colmax _ (p⁻¹ i) j))

private theorem colmax_mul_permMatrix {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [DecidableEq J] (M : Matrix I J ℝ) (p : Equiv.Perm J) (j : J) :
    colmax (Matrix.entryAbs (M * p.permMatrix ℝ)) j = colmax (Matrix.entryAbs M) (p⁻¹ j) :=
  le_antisymm
    (colmax_le_iff.mpr fun i ↦ by
      rw [Matrix.entryAbs_apply, mul_permMatrix_apply, ← Matrix.entryAbs_apply]; apply le_colmax)
    (colmax_le_iff.mpr fun i ↦ by
      rw [Matrix.entryAbs_apply, ← mul_permMatrix_apply M p i j, ← Matrix.entryAbs_apply]
      apply le_colmax)

/-- Test 2b: permuting `A' = P₁ * circularShiftA y * P₃` preserves constant row and column
maxima `max_t |y t|`. -/
theorem test2b_permuted_left_maxima {n : ℕ} [NeZero n] (y : Fin n → ℝ)
    (p₁ p₃ : Equiv.Perm (Fin n)) (i : Fin n) :
    rowmax (Matrix.entryAbs (p₁.permMatrix ℝ * circularShiftA y * p₃.permMatrix ℝ)) i =
        Finset.univ.sup' Finset.univ_nonempty (fun t ↦ |y t|) ∧
      colmax (Matrix.entryAbs (p₁.permMatrix ℝ * circularShiftA y * p₃.permMatrix ℝ)) i =
        Finset.univ.sup' Finset.univ_nonempty (fun t ↦ |y t|) :=
  ⟨by rw [rowmax_mul_permMatrix, rowmax_permMatrix_mul, rowmax_entryAbs_circularShiftA],
   by rw [colmax_mul_permMatrix, colmax_permMatrix_mul, colmax_entryAbs_circularShiftA]⟩

/-- Test 2b: permuting `B' = P₃ᵀ * circularShiftB z * P₂` preserves constant row and column
maxima `max_t |z t|`. -/
theorem test2b_permuted_right_maxima {n : ℕ} [NeZero n] (z : Fin n → ℝ)
    (p₂ p₃ : Equiv.Perm (Fin n)) (k : Fin n) :
    rowmax (Matrix.entryAbs ((p₃.permMatrix ℝ)ᵀ * circularShiftB z * p₂.permMatrix ℝ)) k =
        Finset.univ.sup' Finset.univ_nonempty (fun t ↦ |z t|) ∧
      colmax (Matrix.entryAbs ((p₃.permMatrix ℝ)ᵀ * circularShiftB z * p₂.permMatrix ℝ)) k =
        Finset.univ.sup' Finset.univ_nonempty (fun t ↦ |z t|) := by
  rw [Matrix.transpose_permMatrix]
  exact ⟨by rw [rowmax_mul_permMatrix, rowmax_permMatrix_mul, rowmax_entryAbs_circularShiftB],
    by rw [colmax_mul_permMatrix, colmax_permMatrix_mul, colmax_entryAbs_circularShiftB]⟩

/-- Test 2b: exact product identity `A' * B' = P₁ * (circularShiftA y * circularShiftB z) * P₂`
after canceling inner `P₃ * P₃ᵀ = 1`. -/
theorem test2b_permuted_mul {n : ℕ} (y z : Fin n → ℝ) (p₁ p₂ p₃ : Equiv.Perm (Fin n)) :
    (p₁.permMatrix ℝ * circularShiftA y * p₃.permMatrix ℝ) *
        ((p₃.permMatrix ℝ)ᵀ * circularShiftB z * p₂.permMatrix ℝ) =
      p₁.permMatrix ℝ * (circularShiftA y * circularShiftB z) * p₂.permMatrix ℝ := by
  calc (p₁.permMatrix ℝ * circularShiftA y * p₃.permMatrix ℝ) *
        ((p₃.permMatrix ℝ)ᵀ * circularShiftB z * p₂.permMatrix ℝ)
      = p₁.permMatrix ℝ * circularShiftA y * (p₃.permMatrix ℝ * (p₃.permMatrix ℝ)ᵀ) *
          circularShiftB z * p₂.permMatrix ℝ := by simp only [Matrix.mul_assoc]
    _ = p₁.permMatrix ℝ * (circularShiftA y * circularShiftB z) * p₂.permMatrix ℝ := by
        rw [permMatrix_mul_permMatrix_transpose p₃, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Test 2b: at every entry `(i, k)` where `(P₁ * P₂) i k ≠ 0`, the permuted product `A' * B'`
recovers `∑ j, y j * z j`. -/
theorem test2b_permuted_mul_at_perm_nonzero {n : ℕ} (y z : Fin n → ℝ)
    (p₁ p₂ p₃ : Equiv.Perm (Fin n)) (i k : Fin n)
    (hnonzero : (p₁.permMatrix ℝ * p₂.permMatrix ℝ) i k ≠ 0) :
    ((p₁.permMatrix ℝ * circularShiftA y * p₃.permMatrix ℝ) *
      ((p₃.permMatrix ℝ)ᵀ * circularShiftB z * p₂.permMatrix ℝ)) i k =
      ∑ j : Fin n, y j * z j := by
  have hp : p₁ i = p₂⁻¹ k := (Equiv.eq_symm_apply p₂).mpr (by
    rw [← Matrix.permMatrix_mul] at hnonzero; by_contra hne
    simp only [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
      Equiv.Perm.mul_apply, Option.mem_def, Option.some.injEq, hne, ↓reduceIte] at hnonzero
    exact hnonzero rfl)
  rw [test2b_permuted_mul, Matrix.mul_assoc, permMatrix_mul_apply, mul_permMatrix_apply, hp,
    circularShift_mul_diag]

/-- Test 2b: when `y j = x j * d j` and `z j = (d j)⁻¹ * x j` (`d j ≠ 0`), every entry of
`A' * B'` supported on `P₁ * P₂` equals `∑ j, x j ^ 2`. -/
theorem test2b_permuted_mul_at_perm_nonzero_scaled {n : ℕ} (x d : Fin n → ℝ)
    (hd : ∀ j, d j ≠ 0) (p₁ p₂ p₃ : Equiv.Perm (Fin n)) (i k : Fin n)
    (hnonzero : (p₁.permMatrix ℝ * p₂.permMatrix ℝ) i k ≠ 0) :
    ((p₁.permMatrix ℝ * circularShiftA (fun j ↦ x j * d j) * p₃.permMatrix ℝ) *
      ((p₃.permMatrix ℝ)ᵀ * circularShiftB (fun j ↦ (d j)⁻¹ * x j) * p₂.permMatrix ℝ)) i k =
      ∑ j : Fin n, x j ^ 2 := by
  rw [test2b_permuted_mul_at_perm_nonzero _ _ p₁ p₂ p₃ i k hnonzero]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show x j * d j * ((d j)⁻¹ * x j) = (x j * x j) * (d j * (d j)⁻¹) by ring,
      mul_inv_cancel₀ (hd j), mul_one, sq]

end Test2b

section Test2c

variable {I J K : Type*}

/-- Test 2c: sign-diagonal scaling `(A' * S, S * B')` with `s j ∈ {1, -1}` preserves the exact
matrix product `A' * B'`. -/
theorem test2c_mul_eq [Fintype J] [DecidableEq J] (A' : Matrix I J ℝ) (B' : Matrix J K ℝ)
    (s : J → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1) :
    (A' * Matrix.diagonal s) * (Matrix.diagonal s * B') = A' * B' := by
  ext i k; rw [Matrix.mul_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_diagonal_apply, diagonal_mul_apply,
      show A' i j * s j * (s j * B' j k) = A' i j * (s j * s j) * B' j k by ring,
      show s j * s j = 1 by rcases hs j with h1 | h1 <;> rw [h1] <;> norm_num, mul_one]

/-- Test 2c: sign-diagonal scaling `(A' * S, S * B')` with `s j ∈ {1, -1}` preserves the
magnitude product `|A'| * |B'|`. -/
theorem test2c_entryAbs_mul_eq [Fintype J] [DecidableEq J] (A' : Matrix I J ℝ)
    (B' : Matrix J K ℝ) (s : J → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1) :
    Matrix.entryAbs (A' * Matrix.diagonal s) * Matrix.entryAbs (Matrix.diagonal s * B') =
      Matrix.entryAbs A' * Matrix.entryAbs B' := by
  ext i k; rw [Matrix.mul_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.entryAbs_apply, Matrix.entryAbs_apply, Matrix.entryAbs_apply, Matrix.entryAbs_apply,
      mul_diagonal_apply, diagonal_mul_apply, abs_mul, abs_mul,
      show |s j| = 1 by rcases hs j with h1 | h1 <;> rw [h1] <;> norm_num, mul_one, one_mul]

/-- Test 2c: outside the negated row subset `S_A` and column subset `S_B`, every summand
`(A' * S) i j * (S * B') j k` remains nonnegative. -/
theorem test2c_term_nonneg [Fintype J] [DecidableEq J] (A' : Matrix I J ℝ) (B' : Matrix J K ℝ)
    (s : J → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1) (S_A : Finset I) (S_B : Finset K)
    (hA' : ∀ i ∉ S_A, ∀ j, 0 ≤ A' i j) (hB' : ∀ k ∉ S_B, ∀ j, 0 ≤ B' j k)
    {i : I} {k : K} (hi : i ∉ S_A) (hk : k ∉ S_B) (j : J) :
    0 ≤ (A' * Matrix.diagonal s) i j * (Matrix.diagonal s * B') j k := by
  rw [mul_diagonal_apply, diagonal_mul_apply,
    show A' i j * s j * (s j * B' j k) = A' i j * (s j * s j) * B' j k by ring,
    show s j * s j = 1 by rcases hs j with h1 | h1 <;> rw [h1] <;> norm_num, mul_one]
  exact mul_nonneg (hA' i hi j) (hB' k hk j)

/-- Test 2c: outside `S_A` and `S_B`, the magnitude product `(|A''| * |B''|) i k` equals the
exact product `(A'' * B'') i k`. -/
theorem test2c_entryAbs_mul_eq_mul_of_notMem [Fintype J] [DecidableEq J]
    (A' : Matrix I J ℝ) (B' : Matrix J K ℝ) (s : J → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (S_A : Finset I) (S_B : Finset K)
    (hA' : ∀ i ∉ S_A, ∀ j, 0 ≤ A' i j) (hB' : ∀ k ∉ S_B, ∀ j, 0 ≤ B' j k)
    {i : I} {k : K} (hi : i ∉ S_A) (hk : k ∉ S_B) :
    (Matrix.entryAbs (A' * Matrix.diagonal s) * Matrix.entryAbs (Matrix.diagonal s * B')) i k =
      ((A' * Matrix.diagonal s) * (Matrix.diagonal s * B')) i k := by
  rw [Matrix.mul_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.entryAbs_apply, Matrix.entryAbs_apply, ← abs_mul,
      abs_of_nonneg (test2c_term_nonneg A' B' s hs S_A S_B hA' hB' hi hk j)]

/-- Test 2c: Grade `A` on `(A' * S, S * B')` enforces entrywise relative accuracy on all pairs
`(i, k)` with `i ∉ S_A` and `k ∉ S_B`. -/
theorem test2c_gradeA_rel_error [Fintype J] [DecidableEq J] {f eps : ℝ}
    (A' : Matrix I J ℝ) (B' : Matrix J K ℝ) (s : J → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (S_A : Finset I) (S_B : Finset K)
    (hA' : ∀ i ∉ S_A, ∀ j, 0 ≤ A' i j) (hB' : ∀ k ∉ S_B, ∀ j, 0 ≤ B' j k)
    {Chat : Matrix I K ℝ}
    (hGA : IsGemmGradeA f eps (A' * Matrix.diagonal s) (Matrix.diagonal s * B') Chat)
    {i : I} {k : K} (hi : i ∉ S_A) (hk : k ∉ S_B) :
    |Chat i k - ((A' * Matrix.diagonal s) * (Matrix.diagonal s * B')) i k| ≤
      f * eps * ((A' * Matrix.diagonal s) * (Matrix.diagonal s * B')) i k := by
  have hb :=
    (isGemmGradeA_iff f eps (A' * Matrix.diagonal s) (Matrix.diagonal s * B') Chat).mp hGA i k
  rwa [gemmError_apply, test2c_entryAbs_mul_eq_mul_of_notMem A' B' s hs S_A S_B hA' hB' hi hk] at hb

end Test2c

/-! ### Sequential IEEE-754 binary64 summation and dot product -/

section SequentialFP64

/-- Sequential left-to-right IEEE-754 binary64 (`p = 53`) rounded summation. -/
noncomputable def seqRnSum53 : {n : ℕ} → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | _ + 1, v => FloatingPoint.rnBinade 53 (seqRnSum53 (Fin.init v) + v (Fin.last _))

/-- Definitional expansion of `seqRnSum53` on an empty tuple. -/
@[simp, grind =] theorem seqRnSum53_zero (v : Fin 0 → ℝ) : seqRnSum53 v = 0 := by rfl

/-- Definitional step of `seqRnSum53` on a nonempty tuple of length `n + 1`. -/
theorem seqRnSum53_succ {n : ℕ} (v : Fin (n + 1) → ℝ) :
    seqRnSum53 v = FloatingPoint.rnBinade 53 (seqRnSum53 (Fin.init v) + v (Fin.last n)) := by rfl

/-- Evaluation of `seqRnSum53` on a singleton tuple. -/
@[simp, grind =] theorem seqRnSum53_one (v : Fin 1 → ℝ) :
    seqRnSum53 v = FloatingPoint.rnBinade 53 (v 0) := by
  rw [seqRnSum53_succ, seqRnSum53_zero, zero_add]; rfl

/-- Definition of `seqRnSum53` in recursive cases. -/
theorem seqRnSum53_def :
    (∀ v : Fin 0 → ℝ, seqRnSum53 v = 0) ∧ (∀ {n : ℕ} (v : Fin (n + 1) → ℝ),
      seqRnSum53 v = FloatingPoint.rnBinade 53 (seqRnSum53 (Fin.init v) + v (Fin.last n))) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Sequential left-to-right IEEE-754 binary64 (`p = 53`) dot product via `seqRnSum53`. -/
noncomputable def seqRnDot53 {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  seqRnSum53 (fun i ↦ FloatingPoint.rnBinade 53 (x i * y i))

/-- Definitional expansion of `seqRnDot53`. -/
theorem seqRnDot53_def {n : ℕ} (x y : Fin n → ℝ) :
    seqRnDot53 x y = seqRnSum53 (fun i ↦ FloatingPoint.rnBinade 53 (x i * y i)) := by rfl

/-- Sequential binary64 dot product of empty vectors is `0`. -/
@[simp, grind =] theorem seqRnDot53_zero (x y : Fin 0 → ℝ) : seqRnDot53 x y = 0 := by rfl

/-- Sequential binary64 dot product of length-1 vectors is `rnBinade 53 (x 0 * y 0)`. -/
@[simp, grind =] theorem seqRnDot53_one (x y : Fin 1 → ℝ) :
    seqRnDot53 x y = FloatingPoint.rnBinade 53 (x 0 * y 0) := by
  rw [seqRnDot53_def, seqRnSum53_one, FloatingPoint.rnBinade_idem (by omega)]

/-- Recursive step of `seqRnDot53` on length `n + 1`. -/
theorem seqRnDot53_succ {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    seqRnDot53 x y = FloatingPoint.rnBinade 53 (seqRnDot53 (Fin.init x) (Fin.init y) +
      FloatingPoint.rnBinade 53 (x (Fin.last n) * y (Fin.last n))) := by rfl

end SequentialFP64

/-! ### Test 3 and Test 4 series: outer scaling and permutation sensitivity -/

section Test3And4

variable {I J K : Type*}

/-- Test 3: for `[1, 2]`-entry matrices `A, B` and nonzero outer scalings `d₁, d₂`, Grade `B`
on `(D₁ * A, B * D₂)` enforces entrywise relative accuracy with factor `(4 / card J) * f`. -/
theorem test3_outer_scaled_rel_error
    [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J] [Fintype K] [DecidableEq K]
    {f eps : ℝ} (hf : 0 ≤ f) (heps : 0 ≤ eps) (A : Matrix I J ℝ) (B : Matrix J K ℝ)
    (hA : ∀ i j, 1 ≤ A i j ∧ A i j ≤ 2) (hB : ∀ j k, 1 ≤ B j k ∧ B j k ≤ 2)
    (d₁ : I → ℝ) (hd₁ : ∀ i, d₁ i ≠ 0) (d₂ : K → ℝ) (hd₂ : ∀ k, d₂ k ≠ 0)
    {Chat' : Matrix I K ℝ}
    (hGB : IsGemmGradeB f eps (Matrix.diagonal d₁ * A) (B * Matrix.diagonal d₂) Chat')
    (i : I) (k : K) :
    ((Matrix.diagonal d₁ * A) * (B * Matrix.diagonal d₂)) i k ≠ 0 ∧
      |Chat' i k - ((Matrix.diagonal d₁ * A) * (B * Matrix.diagonal d₂)) i k| /
        |((Matrix.diagonal d₁ * A) * (B * Matrix.diagonal d₂)) i k| ≤
        (4 / (Fintype.card J : ℝ)) * f * eps := by
  set A' := Matrix.diagonal d₁ * A; set B' := B * Matrix.diagonal d₂
  have hrA : rowmax (Matrix.entryAbs A) i ≤ 2 := rowmax_le_iff.mpr fun j ↦ by
    rw [Matrix.entryAbs_apply, abs_of_nonneg (by linarith [(hA i j).1])]; exact (hA i j).2
  have hcB : colmax (Matrix.entryAbs B) k ≤ 2 := colmax_le_iff.mpr fun j ↦ by
    rw [Matrix.entryAbs_apply, abs_of_nonneg (by linarith [(hB j k).1])]; exact (hB j k).2
  have hrc : rowmax (Matrix.entryAbs A') i * colmax (Matrix.entryAbs B') k ≤
      4 * (|d₁ i| * |d₂ k|) := by
    rw [rowmax_diagonal_mul_entryAbs, colmax_entryAbs_mul_diagonal]
    calc |d₁ i| * rowmax (Matrix.entryAbs A) i * (colmax (Matrix.entryAbs B) k * |d₂ k|)
        ≤ |d₁ i| * 2 * (2 * |d₂ k|) := mul_le_mul (mul_le_mul_of_nonneg_left hrA (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hcB (abs_nonneg _))
          (mul_nonneg (colmax_entryAbs_nonneg B k) (abs_nonneg _)) (by positivity)
      _ = 4 * (|d₁ i| * |d₂ k|) := by ring
  have hAB_ge : (Fintype.card J : ℝ) ≤ (A * B) i k := by
    rw [Matrix.mul_apply]; calc (Fintype.card J : ℝ) = ∑ _j : J, (1 : ℝ) := by simp
      _ ≤ ∑ j : J, A i j * B j k :=
          Finset.sum_le_sum fun j _ ↦ by nlinarith [(hA i j).1, (hB j k).1]
  have hcard_pos : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul' : (A' * B') i k = d₁ i * (A * B) i k * d₂ k := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp [A', B']; rw [diagonal_mul_apply, mul_diagonal_apply]; ring
  have hne : (A' * B') i k ≠ 0 := by
    rw [hmul']
    exact mul_ne_zero (mul_ne_zero (hd₁ i) (lt_of_lt_of_le hcard_pos hAB_ge).ne') (hd₂ k)
  have hdiv : 4 * (|d₁ i| * |d₂ k|) ≤ (4 / (Fintype.card J : ℝ)) * |(A' * B') i k| := by
    have hprod_ge : (Fintype.card J : ℝ) * (|d₁ i| * |d₂ k|) ≤ |(A' * B') i k| := by
      rw [hmul', abs_mul, abs_mul, abs_of_pos (lt_of_lt_of_le hcard_pos hAB_ge)]
      nlinarith [mul_nonneg (abs_nonneg (d₁ i)) (abs_nonneg (d₂ k))]
    rw [show (4 / (Fintype.card J : ℝ)) * |(A' * B') i k| =
      4 * (|(A' * B') i k| / (Fintype.card J : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hcard_pos).mpr (by simpa [mul_comm] using hprod_ge)) (by norm_num)
  have hb := (isGemmGradeB_iff f eps A' B' Chat').mp hGB i k; rw [gemmError_apply] at hb
  have hfe : 0 ≤ f * eps := mul_nonneg hf heps
  exact ⟨hne, (div_le_iff₀ (abs_pos.mpr hne)).mpr (by
    nlinarith [hb, mul_le_mul_of_nonneg_left hrc hfe, mul_le_mul_of_nonneg_left hdiv hfe])⟩

/-- Test 3 `Fin 2` Grade `C` vs. Grade `B` separation (`M ≥ 1`, `eps > 0`): `[1, 2]`-entry
`A, B` and nonzero `d₁, d₂` pass `IsGemmGradeC 1 eps` yet fail `IsGemmGradeB f eps` for
`0 ≤ f < M ^ 4 / 4`. -/
theorem exists_test3_gradeC_not_gradeB {M eps : ℝ} (hM : 1 ≤ M) (heps : 0 < eps) :
    ∃ (A B Chat' : Matrix (Fin 2) (Fin 2) ℝ) (d₁ d₂ : Fin 2 → ℝ),
      (∀ i j, 1 ≤ A i j ∧ A i j ≤ 2) ∧ (∀ j k, 1 ≤ B j k ∧ B j k ≤ 2) ∧
      (∀ i, d₁ i ≠ 0) ∧ (∀ k, d₂ k ≠ 0) ∧
      IsGemmGradeC 1 eps (Matrix.diagonal d₁ * A) (B * Matrix.diagonal d₂) Chat' ∧
      ∀ f, 0 ≤ f → f < M ^ 4 / 4 →
        ¬ IsGemmGradeB f eps (Matrix.diagonal d₁ * A) (B * Matrix.diagonal d₂) Chat' := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let d₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then M⁻¹ else M
  let d₂ : Fin 2 → ℝ := fun k ↦ if k = 0 then M⁻¹ else M
  let A' := Matrix.diagonal d₁ * A; let B' := B * Matrix.diagonal d₂
  let Chat' : Matrix (Fin 2) (Fin 2) ℝ :=
    A' * B' + Matrix.of fun i k ↦ if i = 0 ∧ k = 0 then eps * M ^ 2 else 0
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM
  have hMinv_pos : 0 < M⁻¹ := inv_pos.mpr hM_pos
  have hd₁ : ∀ i, d₁ i ≠ 0 := fun i ↦ by
    rcases fin_two_cases i with rfl | rfl <;> simp [d₁, hM_pos.ne']
  have hd₂ : ∀ k, d₂ k ≠ 0 := fun k ↦ by
    rcases fin_two_cases k with rfl | rfl <;> simp [d₂, hM_pos.ne']
  refine ⟨A, B, Chat', d₁, d₂, fun _ _ ↦ ⟨by simp [A], by simp [A]⟩,
    fun _ _ ↦ ⟨by simp [B], by simp [B]⟩, hd₁, hd₂, ?_, ?_⟩
  · rw [isGemmGradeC_iff]
    have hErr : Matrix.maxNorm (gemmError A' B' Chat') ≤ eps * M ^ 2 := by
      rw [Matrix.maxNorm_le_iff (by positivity)]; intro i k; rw [gemmError_apply]
      simp only [Chat', Matrix.add_apply, Matrix.of_apply, add_sub_cancel_left]
      rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases k with rfl | rfl
      · simp [abs_of_nonneg (by positivity : 0 ≤ eps * M ^ 2)]
      all_goals simp only [Fin.isValue, one_ne_zero, and_false, false_and, and_self, ↓reduceIte,
        abs_zero]; positivity
    have hAB_norm := mul_le_mul
      (le_trans (le_of_eq (by simp [A', d₁, A, abs_of_pos hM_pos] : M = |A' 1 0|))
        (Matrix.abs_apply_le_maxNorm A' 1 0))
      (le_trans (le_of_eq (by simp [B', d₂, B, abs_of_pos hM_pos] : M = |B' 0 1|))
        (Matrix.abs_apply_le_maxNorm B' 0 1)) hM_pos.le (Matrix.maxNorm_nonneg _)
    nlinarith [heps.le, show eps * M ^ 2 = 1 * eps * (M * M) by ring]
  · intro f _ hf hGB
    have h00 := (isGemmGradeB_iff f eps A' B' Chat').mp hGB 0 0; rw [gemmError_apply] at h00
    simp only [Chat', Matrix.add_apply, Matrix.of_apply, add_sub_cancel_left, and_self, ↓reduceIte,
      abs_of_nonneg (by positivity : 0 ≤ eps * M ^ 2)] at h00
    rw [show rowmax (Matrix.entryAbs A') 0 = M⁻¹ by
        rw [rowmax_fin_two]; simp [A', Matrix.entryAbs_apply, d₁, A, abs_of_pos hMinv_pos],
      show colmax (Matrix.entryAbs B') 0 = M⁻¹ by
        rw [colmax_fin_two]; simp [B', Matrix.entryAbs_apply, d₂, B, abs_of_pos hMinv_pos]] at h00
    have hM4 : M ^ 4 ≤ f := le_of_mul_le_mul_right (by
      have hsq := mul_le_mul_of_nonneg_right h00 (sq_nonneg M)
      rw [show f * eps * (M⁻¹ * M⁻¹) * M ^ 2 = f * eps * ((M⁻¹ * M) * (M⁻¹ * M)) by ring,
        inv_mul_cancel₀ hM_pos.ne', one_mul, mul_one] at hsq
      linarith [show M ^ 4 * eps = eps * M ^ 2 * M ^ 2 by ring]) heps
    linarith [show 0 < M ^ 4 by positivity]

/-- Test 4a: exact matrix identity under outer row and column permutations
`P₁ᵀ * ((P₁ * A) * (B * P₂)) * P₂ᵀ = A * B`. -/
theorem test4a_perm_invariance [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype K] [DecidableEq K]
    (p₁ : Equiv.Perm I) (p₂ : Equiv.Perm K) (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    (p₁.permMatrix ℝ)ᵀ * ((p₁.permMatrix ℝ * A) * (B * p₂.permMatrix ℝ)) *
        (p₂.permMatrix ℝ)ᵀ = A * B := by
  calc (p₁.permMatrix ℝ)ᵀ * ((p₁.permMatrix ℝ * A) * (B * p₂.permMatrix ℝ)) * (p₂.permMatrix ℝ)ᵀ
      = ((p₁.permMatrix ℝ)ᵀ * p₁.permMatrix ℝ) * (A * B) *
          (p₂.permMatrix ℝ * (p₂.permMatrix ℝ)ᵀ) := by simp only [Matrix.mul_assoc]
    _ = A * B := by rw [permMatrix_transpose_mul_permMatrix p₁,
        permMatrix_mul_permMatrix_transpose p₂, Matrix.one_mul, Matrix.mul_one]

/-- Test 4b: exact matrix identity under inner summation-order permutation
`(A * P₃) * (P₃ᵀ * B) = A * B`. -/
theorem test4b_perm_invariance [Fintype J] [DecidableEq J]
    (p₃ : Equiv.Perm J) (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    (A * p₃.permMatrix ℝ) * ((p₃.permMatrix ℝ)ᵀ * B) = A * B := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (p₃.permMatrix ℝ),
    permMatrix_mul_permMatrix_transpose p₃, Matrix.one_mul]

/-- Test 4b binary64 non-associativity on `Fin 3`: `[1, 2 ^ (-53), 2 ^ (-53)] · [1, 1, 1] = 1`
under `seqRnDot53`, whereas `Equiv.swap 0 2` gives `1 + binary64MachineEps ≠ 1`. -/
theorem exists_test4b_binary64_nonassoc :
    ∃ (x y : Fin 3 → ℝ) (p : Equiv.Perm (Fin 3)),
      seqRnDot53 x y = 1 ∧
      seqRnDot53 (x ∘ p) (y ∘ p) = 1 + FloatingPoint.binary64MachineEps ∧
      seqRnDot53 (x ∘ p) (y ∘ p) ≠ seqRnDot53 x y ∧
      (let A : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ x j
       let B : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun j _ ↦ y j
       let P := p.permMatrix ℝ
       seqRnDot53 (fun j ↦ (A * P) 0 j) (fun j ↦ (Pᵀ * B) j 0) =
         1 + FloatingPoint.binary64MachineEps) := by
  let x : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else (2 : ℝ) ^ (-53 : ℤ)
  let y : Fin 3 → ℝ := fun _ ↦ 1; let p : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hrn1 : FloatingPoint.rnBinade 53 (1 : ℝ) = 1 := by
    simpa using FloatingPoint.rnBinade_zpow_two (by omega : 1 ≤ 53) 0
  have hrnu : FloatingPoint.rnBinade 53 ((2 : ℝ) ^ (-53 : ℤ)) = (2 : ℝ) ^ (-53 : ℤ) :=
    FloatingPoint.rnBinade_zpow_two (by omega) (-53)
  have hrn1u : FloatingPoint.rnBinade 53 (1 + (2 : ℝ) ^ (-53 : ℤ)) = 1 := by
    rw [← FloatingPoint.binary64UnitRoundoff_eq, FloatingPoint.binary64UnitRoundoff_def]
    exact FloatingPoint.rnBinade_one_add_eq_one_of_le (by omega)
      (FloatingPoint.unitRoundoff_pos 53).le le_rfl
  have hdot1 : seqRnDot53 x y = 1 := by
    rw [seqRnDot53_succ, seqRnDot53_succ, seqRnDot53_one,
      show Fin.init (Fin.init x) 0 * Fin.init (Fin.init y) 0 = 1 by simp [Fin.init, x, y],
      show Fin.init x (Fin.last 1) * Fin.init y (Fin.last 1) = (2 : ℝ) ^ (-53 : ℤ) by
        simp [Fin.init, Fin.last, x, y],
      show x (Fin.last 2) * y (Fin.last 2) = (2 : ℝ) ^ (-53 : ℤ) by simp [Fin.last, x, y],
      hrn1, hrnu, hrn1u, hrn1u]
  have hdot2 : seqRnDot53 (x ∘ p) (y ∘ p) = 1 + FloatingPoint.binary64MachineEps := by
    rw [seqRnDot53_succ, seqRnDot53_succ, seqRnDot53_one,
      show Fin.init (Fin.init (x ∘ p)) 0 * Fin.init (Fin.init (y ∘ p)) 0 = (2 : ℝ) ^ (-53 : ℤ) by
        change (x ∘ p) 0 * (y ∘ p) 0 = _; simp [p, x, y],
      show Fin.init (x ∘ p) (Fin.last 1) * Fin.init (y ∘ p) (Fin.last 1) = (2 : ℝ) ^ (-53 : ℤ) by
        change (x ∘ p) 1 * (y ∘ p) 1 = _; simp [p, x, y,
          Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)],
      show (x ∘ p) (Fin.last 2) * (y ∘ p) (Fin.last 2) = 1 by
        change (x ∘ p) 2 * (y ∘ p) 2 = _; simp [p, x, y],
      hrnu, hrn1, show (2 : ℝ) ^ (-53 : ℤ) + (2 : ℝ) ^ (-53 : ℤ) = (2 : ℝ) ^ (-52 : ℤ) by norm_num,
      FloatingPoint.rnBinade_zpow_two (by omega) (-52), add_comm ((2 : ℝ) ^ (-52 : ℤ)) 1,
      ← FloatingPoint.binary64MachineEps_eq, FloatingPoint.binary64MachineEps_def]
    exact FloatingPoint.rnBinade_eq_self_of_isBinaryFloat (by omega)
      (FloatingPoint.isBinaryFloat_one_add_machineEps (by omega))
  refine ⟨x, y, p, hdot1, hdot2,
    by rw [hdot1, hdot2, FloatingPoint.binary64MachineEps_eq]; norm_num, ?_⟩
  dsimp only; rw [show (fun j : Fin 3 ↦ (Matrix.of (fun (_ : Fin 1) j ↦ x j) *
      p.permMatrix ℝ) 0 j) = x ∘ p from funext fun j ↦ by
        rw [mul_permMatrix_apply]; simp [Matrix.of_apply, p],
    show (fun j : Fin 3 ↦ ((p.permMatrix ℝ)ᵀ * Matrix.of (fun j (_ : Fin 1) ↦ y j)) j 0) =
      y ∘ p from funext fun j ↦ by
        rw [Matrix.transpose_permMatrix, permMatrix_mul_apply]; simp [Matrix.of_apply, p], hdot2]

end Test3And4

/-! ### Binary-tree IEEE-754 binary64 summation and dot product -/

section TreeFP64

/-- Binary-tree IEEE-754 binary64 (`p = 53`) rounded summation on length `2 ^ k`. -/
noncomputable def treeRnSum53 : {k : ℕ} → (Fin (2 ^ k) → ℝ) → ℝ
  | 0, v => FloatingPoint.rnBinade 53 (v 0)
  | k + 1, v => FloatingPoint.rnBinade 53
      (treeRnSum53 (fun i : Fin (2 ^ k) ↦ v ⟨i.val, lt_of_lt_of_le i.isLt
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))⟩) +
        treeRnSum53 (fun i : Fin (2 ^ k) ↦ v ⟨2 ^ k + i.val, by rw [pow_succ, mul_two]; omega⟩))

/-- Base case `k = 0` of `treeRnSum53`. -/
@[simp, grind =] theorem treeRnSum53_zero (v : Fin (2 ^ 0) → ℝ) :
    treeRnSum53 v = FloatingPoint.rnBinade 53 (v 0) := by rfl

/-- Recursive step `k + 1` of `treeRnSum53`. -/
theorem treeRnSum53_succ {k : ℕ} (v : Fin (2 ^ (k + 1)) → ℝ) :
    treeRnSum53 v = FloatingPoint.rnBinade 53
      (treeRnSum53 (fun i : Fin (2 ^ k) ↦ v ⟨i.val, lt_of_lt_of_le i.isLt
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))⟩) +
        treeRnSum53 (fun i : Fin (2 ^ k) ↦
          v ⟨2 ^ k + i.val, by rw [pow_succ, mul_two]; omega⟩)) := by rfl

/-- Definition of `treeRnSum53` in base and recursive cases. -/
theorem treeRnSum53_def :
    (∀ v : Fin (2 ^ 0) → ℝ, treeRnSum53 v = FloatingPoint.rnBinade 53 (v 0)) ∧
    (∀ {k : ℕ} (v : Fin (2 ^ (k + 1)) → ℝ), treeRnSum53 v = FloatingPoint.rnBinade 53
      (treeRnSum53 (fun i : Fin (2 ^ k) ↦ v ⟨i.val, lt_of_lt_of_le i.isLt
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))⟩) +
        treeRnSum53 (fun i : Fin (2 ^ k) ↦ v ⟨2 ^ k + i.val, by rw [pow_succ, mul_two]; omega⟩))) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Binary-tree IEEE-754 binary64 (`p = 53`) dot product on length `2 ^ k` via `treeRnSum53`. -/
noncomputable def treeRnDot53 {k : ℕ} (x y : Fin (2 ^ k) → ℝ) : ℝ :=
  treeRnSum53 (fun i ↦ FloatingPoint.rnBinade 53 (x i * y i))

/-- Definitional expansion of `treeRnDot53`. -/
theorem treeRnDot53_def {k : ℕ} (x y : Fin (2 ^ k) → ℝ) :
    treeRnDot53 x y = treeRnSum53 (fun i ↦ FloatingPoint.rnBinade 53 (x i * y i)) := by rfl

/-- Base case `k = 0` of `treeRnDot53`. -/
@[simp, grind =] theorem treeRnDot53_zero (x y : Fin (2 ^ 0) → ℝ) :
    treeRnDot53 x y = FloatingPoint.rnBinade 53 (x 0 * y 0) := by
  rw [treeRnDot53_def, treeRnSum53_zero, FloatingPoint.rnBinade_idem (by omega)]

/-- Recursive step `k + 1` of `treeRnDot53`. -/
theorem treeRnDot53_succ {k : ℕ} (x y : Fin (2 ^ (k + 1)) → ℝ) :
    treeRnDot53 x y = FloatingPoint.rnBinade 53
      (treeRnDot53 (fun i : Fin (2 ^ k) ↦ x ⟨i.val, lt_of_lt_of_le i.isLt
            (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))⟩)
          (fun i : Fin (2 ^ k) ↦ y ⟨i.val, lt_of_lt_of_le i.isLt
            (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))⟩) +
        treeRnDot53 (fun i : Fin (2 ^ k) ↦ x ⟨2 ^ k + i.val, by rw [pow_succ, mul_two]; omega⟩)
          (fun i : Fin (2 ^ k) ↦ y ⟨2 ^ k + i.val, by rw [pow_succ, mul_two]; omega⟩)) := by
  rw [treeRnDot53_def, treeRnSum53_succ]; rfl

end TreeFP64

/-! ### Section 4.1: `f_X(n)` examples in IEEE-754 binary64 -/

section FXBounds

private theorem exists_binade_nat : ∀ N : ℕ, 1 ≤ N → ∃ b : ℕ, 2 ^ b ≤ N ∧ N < 2 ^ (b + 1)
  | 0, h => absurd h (by omega)
  | 1, _ => ⟨0, by norm_num, by norm_num⟩
  | n + 2, _ => by
    obtain ⟨b, hb1, hb2⟩ := exists_binade_nat ((n + 2) / 2) (by omega)
    refine ⟨b + 1, ?_, ?_⟩ <;> rw [pow_succ'] <;> omega

private theorem gradeA_const_dot_lb {I K : Type*} {n : ℕ} [Nonempty I] [Nonempty K]
    {f : ℝ} (x y : Fin n → ℝ) (Chat : Matrix I K ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hpos : ∀ j : Fin n, 0 ≤ x j * y j)
    (hdot : ∑ j : Fin n, x j * y j = 1 + c * FloatingPoint.binary64UnitRoundoff)
    (hChat : ∀ i l, Chat i l = 1)
    (hGA : IsGemmGradeA f FloatingPoint.binary64UnitRoundoff
      (Matrix.of fun (_ : I) j ↦ x j) (Matrix.of fun j (_ : K) ↦ y j) Chat) :
    c ≤ f * (1 + c * FloatingPoint.binary64UnitRoundoff) := by
  rcases ‹Nonempty I› with ⟨i⟩; rcases ‹Nonempty K› with ⟨l⟩
  let A : Matrix I (Fin n) ℝ := Matrix.of fun _ j ↦ x j
  let B : Matrix (Fin n) K ℝ := Matrix.of fun j _ ↦ y j
  have hb := (isGemmGradeA_iff f FloatingPoint.binary64UnitRoundoff A B Chat).mp hGA i l
  have hu : 0 < FloatingPoint.binary64UnitRoundoff := by
    rw [FloatingPoint.binary64UnitRoundoff_def]; exact FloatingPoint.unitRoundoff_pos 53
  rw [gemmError_apply, hChat i l,
    show (A * B) i l = 1 + c * FloatingPoint.binary64UnitRoundoff by
      rw [Matrix.mul_apply]; exact hdot,
    show (Matrix.entryAbs A * Matrix.entryAbs B) i l =
        1 + c * FloatingPoint.binary64UnitRoundoff by
      rw [Matrix.mul_apply, ← hdot]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.entryAbs_apply, A, B, Matrix.of_apply, ← abs_mul, abs_of_nonneg (hpos j)],
    show 1 - (1 + c * FloatingPoint.binary64UnitRoundoff) =
      -(c * FloatingPoint.binary64UnitRoundoff) by ring,
    abs_neg, abs_of_nonneg (mul_nonneg hc hu.le),
    show f * FloatingPoint.binary64UnitRoundoff * (1 + c * FloatingPoint.binary64UnitRoundoff) =
      f * (1 + c * FloatingPoint.binary64UnitRoundoff) * FloatingPoint.binary64UnitRoundoff
      by ring] at hb
  exact le_of_mul_le_mul_right hb hu

private theorem seqRnSum53_one_add_u :
    ∀ (m : ℕ) (v : Fin (m + 1) → ℝ), v 0 = 1 →
      (∀ i : Fin (m + 1), 0 < i.val → v i = FloatingPoint.binary64UnitRoundoff) →
      seqRnSum53 v = 1
  | 0, v, hv0, _ => by
    rw [seqRnSum53_one, hv0]; simpa using FloatingPoint.rnBinade_zpow_two (by omega : 1 ≤ 53) 0
  | m + 1, v, hv0, hrest => by
    rw [seqRnSum53_succ, seqRnSum53_one_add_u m (Fin.init v) (by simpa [Fin.init] using hv0)
        fun i hi ↦ hrest i.castSucc (by simpa [Fin.val_castSucc] using hi),
      hrest (Fin.last (m + 1)) (by simp), FloatingPoint.binary64UnitRoundoff_def]
    exact FloatingPoint.rnBinade_one_add_eq_one_of_le (by omega)
      (FloatingPoint.unitRoundoff_pos 53).le le_rfl

/-- Linear `f_A(n)` lower-bound example (`n ≥ 1`): `seqRnDot53 x y = 1` vs. exact
`1 + (n - 1) * 2 ^ (-53)`, yielding `(n - 1 : ℝ) ≤ f * (1 + (n - 1 : ℝ) * binary64UnitRoundoff)`
on any Grade `A` GEMM matching `seqRnDot53 x y`. -/
theorem seqRnDot53_linear_fA {n : ℕ} [NeZero n] (x y : Fin n → ℝ)
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hxy : ∀ i : Fin n, 0 < i.val → ∃ a b : ℤ,
      x i = (2 : ℝ) ^ a ∧ y i = (2 : ℝ) ^ b ∧ x i * y i = (2 : ℝ) ^ (-53 : ℤ)) :
    seqRnDot53 x y = 1 ∧
    ∑ i : Fin n, x i * y i = 1 + ((n : ℝ) - 1) * (2 : ℝ) ^ (-53 : ℤ) ∧
    (∀ {I K : Type*} {f : ℝ} (Chat : Matrix I K ℝ),
      (∀ i k, Chat i k = seqRnDot53 x y) →
      IsGemmGradeA f FloatingPoint.binary64UnitRoundoff
        (Matrix.of fun (_ : I) j ↦ x j) (Matrix.of fun j (_ : K) ↦ y j) Chat →
      Nonempty I → Nonempty K →
      ((n : ℝ) - 1) ≤ f * (1 + ((n : ℝ) - 1) * FloatingPoint.binary64UnitRoundoff)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hterm : ∀ i : Fin (m + 1), 0 < i.val → x i * y i = (2 : ℝ) ^ (-53 : ℤ) := fun i hi ↦
    (hxy i hi).choose_spec.choose_spec.2.2
  have hrn_dot : seqRnDot53 x y = 1 := by
    rw [seqRnDot53_def]; refine seqRnSum53_one_add_u m _
      (by rw [hx0, hy0, mul_one]; simpa using FloatingPoint.rnBinade_zpow_two (by omega : 1 ≤ 53) 0)
      fun i hi ↦ by rw [hterm i hi, FloatingPoint.rnBinade_zpow_two (by omega) (-53),
        FloatingPoint.binary64UnitRoundoff_eq]
  have hexact : ∑ i : Fin (m + 1), x i * y i =
      1 + (((m + 1 : ℕ) : ℝ) - 1) * (2 : ℝ) ^ (-53 : ℤ) := by
    rw [Fin.sum_univ_succ, hx0, hy0, mul_one, Finset.sum_congr rfl fun j _ ↦ hterm j.succ (by simp),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  refine ⟨hrn_dot, hexact, fun {I K} {f} Chat hChat hGA _ _ ↦ gradeA_const_dot_lb x y Chat
    (((m + 1 : ℕ) : ℝ) - 1) (by push_cast; linarith) (fun j ↦ ?_)
    (by rw [hexact, FloatingPoint.binary64UnitRoundoff_eq]) (fun i k ↦ by rw [hChat i k, hrn_dot])
    hGA⟩
  by_cases hj : j = 0
  · subst hj; rw [hx0, hy0, mul_one]; exact zero_le_one
  · rw [hterm j (Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0))]; positivity

private theorem treeRnSum53_const_zpow : ∀ (k : ℕ) (e : ℤ),
    treeRnSum53 (fun _ : Fin (2 ^ k) ↦ (2 : ℝ) ^ e) = (2 : ℝ) ^ (e + (k : ℤ))
  | 0, e => by
    rw [treeRnSum53_zero, Int.ofNat_zero, add_zero]
    exact FloatingPoint.rnBinade_zpow_two (by omega) e
  | k + 1, e => by
    have hmul : (2 : ℝ) ^ (e + (k : ℤ)) + (2 : ℝ) ^ (e + (k : ℤ)) =
        (2 : ℝ) ^ (e + ((k + 1 : ℕ) : ℤ)) := by
      rw [← two_mul]; conv_rhs => rw [show e + ((k + 1 : ℕ) : ℤ) = (e + (k : ℤ)) + 1 by
        push_cast; ring, zpow_add₀ (by norm_num), zpow_one, mul_comm]
    rw [treeRnSum53_succ, treeRnSum53_const_zpow k e, hmul]
    exact FloatingPoint.rnBinade_zpow_two (by omega) _

private theorem sum_fin_pow_two_succ {k : ℕ} (v : Fin (2 ^ (k + 1)) → ℝ) :
    ∑ i : Fin (2 ^ (k + 1)), v i =
      (∑ i : Fin (2 ^ k), v ⟨i.val, lt_of_lt_of_le i.isLt
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))⟩) +
        (∑ i : Fin (2 ^ k), v ⟨2 ^ k + i.val, by rw [pow_succ, mul_two]; omega⟩) := by
  have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
  rw [Fintype.sum_equiv (finCongr hp) _ (fun i ↦ v ((finCongr hp).symm i)) fun _ ↦ by simp,
    Fin.sum_univ_add]; rfl

private theorem treeRnSum53_log_aux : ∀ (k : ℕ) (v : Fin (2 ^ k) → ℝ),
    v ⟨0, pow_pos (by norm_num) k⟩ = 1 →
    (∀ m < k, ∀ i : Fin (2 ^ k), 2 ^ m ≤ i.val → i.val < 2 ^ (m + 1) →
      v i = (2 : ℝ) ^ (-53 - (m : ℤ))) →
    treeRnSum53 v = 1 ∧
      ∑ i : Fin (2 ^ k), v i = 1 + (k : ℝ) * FloatingPoint.binary64UnitRoundoff
  | 0, v, hv0, _ => ⟨by
      rw [treeRnSum53_zero, show (0 : Fin (2 ^ 0)) = ⟨0, pow_pos (by norm_num) 0⟩ from rfl, hv0]
      simpa using FloatingPoint.rnBinade_zpow_two (by omega : 1 ≤ 53) 0, by
      have huniv : (Finset.univ : Finset (Fin (2 ^ 0))) = {⟨0, pow_pos (by norm_num) 0⟩} := by
        ext i; fin_cases i; simp
      rw [huniv, Finset.sum_singleton, hv0, Nat.cast_zero, zero_mul, add_zero]⟩
  | k + 1, v, hv0, hrest => by
    let vL : Fin (2 ^ k) → ℝ := fun i ↦
      v ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))⟩
    let vR : Fin (2 ^ k) → ℝ := fun i ↦ v ⟨2 ^ k + i.val, by rw [pow_succ, mul_two]; omega⟩
    obtain ⟨ihL_rn, ihL_sum⟩ := treeRnSum53_log_aux k vL hv0 fun m hm i h1 h2 ↦
      hrest m (Nat.lt_succ_of_lt hm) _ h1 h2
    have hvR_eq : vR = fun _ : Fin (2 ^ k) ↦ (2 : ℝ) ^ (-53 - (k : ℤ)) := funext fun i ↦
      hrest k (Nat.lt_succ_self k) ⟨2 ^ k + i.val, by rw [pow_succ, mul_two]; omega⟩
        (Nat.le_add_right _ _) (by dsimp; rw [pow_succ, mul_two]; omega)
    have hvR_rn : treeRnSum53 vR = FloatingPoint.binary64UnitRoundoff := by
      rw [hvR_eq, treeRnSum53_const_zpow, show -53 - (k : ℤ) + (k : ℤ) = -53 by ring,
        FloatingPoint.binary64UnitRoundoff_eq]
    have hvR_sum : ∑ i : Fin (2 ^ k), vR i = FloatingPoint.binary64UnitRoundoff := by
      rw [hvR_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show (k : ℤ) + (-53 - (k : ℤ)) = -53 by ring, FloatingPoint.binary64UnitRoundoff_eq]
    refine ⟨?_, ?_⟩
    · rw [treeRnSum53_succ]; change FloatingPoint.rnBinade 53 (treeRnSum53 vL + treeRnSum53 vR) = 1
      rw [ihL_rn, hvR_rn, FloatingPoint.binary64UnitRoundoff_def]
      exact FloatingPoint.rnBinade_one_add_eq_one_of_le (by omega)
        (FloatingPoint.unitRoundoff_pos 53).le le_rfl
    · rw [sum_fin_pow_two_succ]; change ∑ i : Fin (2 ^ k), vL i + ∑ i : Fin (2 ^ k), vR i = _
      rw [ihL_sum, hvR_sum]; push_cast; ring

/-- Logarithmic `f_A(n)` example (`n = 2 ^ k`): `treeRnDot53 x y = 1` vs. exact
`1 + k * binary64UnitRoundoff`, forcing `(k : ℝ) ≤ f * (1 + k * binary64UnitRoundoff)` on any
matching Grade `A` GEMM. -/
theorem treeRnDot53_log_fA {k : ℕ} (x y : Fin (2 ^ k) → ℝ)
    (h0 : x ⟨0, pow_pos (by norm_num) k⟩ * y ⟨0, pow_pos (by norm_num) k⟩ = 1)
    (hrest : ∀ m < k, ∀ i : Fin (2 ^ k), 2 ^ m ≤ i.val → i.val < 2 ^ (m + 1) →
      x i * y i = (2 : ℝ) ^ (-53 - (m : ℤ))) :
    treeRnDot53 x y = 1 ∧
    ∑ i : Fin (2 ^ k), x i * y i = 1 + (k : ℝ) * FloatingPoint.binary64UnitRoundoff ∧
    (∀ {I K : Type*} {f : ℝ} (Chat : Matrix I K ℝ),
      (∀ i l, Chat i l = treeRnDot53 x y) →
      IsGemmGradeA f FloatingPoint.binary64UnitRoundoff
        (Matrix.of fun (_ : I) j ↦ x j) (Matrix.of fun j (_ : K) ↦ y j) Chat →
      Nonempty I → Nonempty K →
      (k : ℝ) ≤ f * (1 + (k : ℝ) * FloatingPoint.binary64UnitRoundoff)) := by
  have hmem : ∀ j : Fin (2 ^ k), j.val ≠ 0 →
      ∃ b < k, 2 ^ b ≤ j.val ∧ j.val < 2 ^ (b + 1) := fun j hj ↦ by
    obtain ⟨b, hb1, hb2⟩ := exists_binade_nat j.val (Nat.pos_of_ne_zero hj)
    have hbk : b < k := by
      by_contra hge; have : 2 ^ k ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    exact ⟨b, hbk, hb1, hb2⟩
  have hleaves : (fun i : Fin (2 ^ k) ↦ FloatingPoint.rnBinade 53 (x i * y i)) =
      fun i ↦ x i * y i := funext fun i ↦ by
    rcases eq_or_ne i.val 0 with hi0 | hine
    · have hi : i = ⟨0, pow_pos (by norm_num) k⟩ := Fin.ext hi0
      rw [hi, h0]; simpa using FloatingPoint.rnBinade_zpow_two (by omega : 1 ≤ 53) 0
    · obtain ⟨b, hbk, hb1, hb2⟩ := hmem i hine
      rw [hrest b hbk i hb1 hb2]; exact FloatingPoint.rnBinade_zpow_two (by omega) _
  obtain ⟨htree, hexact⟩ := treeRnSum53_log_aux k (fun i ↦ x i * y i) h0 hrest
  have hdot : treeRnDot53 x y = 1 := by rw [treeRnDot53_def, hleaves]; exact htree
  refine ⟨hdot, hexact, fun {I K} {f} Chat hChat hGA _ _ ↦ gradeA_const_dot_lb x y Chat (k : ℝ)
    (Nat.cast_nonneg k) (fun j ↦ ?_) hexact (fun i l ↦ by rw [hChat i l, hdot]) hGA⟩
  rcases eq_or_ne j.val 0 with hj0 | hjne
  · have hj : j = ⟨0, pow_pos (by norm_num) k⟩ := Fin.ext hj0; rw [hj, h0]; exact zero_le_one
  · obtain ⟨b, hbk, hb1, hb2⟩ := hmem j hjne; rw [hrest b hbk j hb1 hb2]; positivity

/-- Ozaki slice-truncation example (`n = 2 * m`, `[NeZero m]`, `k ≥ 0`): alternating
vectors give `rowmax |A| = colmax |B| = 1`, exact product `2 * m * 2 ^ (-k)`, and dropping small
slices (`Chat = 0`) incurs error `n * 2 ^ (-k)`. -/
theorem ozaki_slice_truncation_example {I K : Type*} [Nonempty I] [Nonempty K]
    {m : ℕ} [NeZero m] {k : ℤ} (hk : 0 ≤ k) :
    let x : Fin (2 * m) → ℝ := fun j ↦ if j.val % 2 = 0 then 1 else (2 : ℝ) ^ (-k)
    let y : Fin (2 * m) → ℝ := fun j ↦ if j.val % 2 = 0 then (2 : ℝ) ^ (-k) else 1
    let A : Matrix I (Fin (2 * m)) ℝ := Matrix.of fun _ j ↦ x j
    let B : Matrix (Fin (2 * m)) K ℝ := Matrix.of fun j _ ↦ y j
    (∀ i l, (A * B) i l = ((2 * m : ℕ) : ℝ) * (2 : ℝ) ^ (-k)) ∧
    (∀ i, rowmax (Matrix.entryAbs A) i = 1) ∧
    (∀ l, colmax (Matrix.entryAbs B) l = 1) ∧
    (∀ i l, |gemmError A B 0 i l| = ((2 * m : ℕ) : ℝ) * (2 : ℝ) ^ (-k)) ∧
    (∀ f eps, IsGemmGradeB f eps A B 0 → ((2 * m : ℕ) : ℝ) * (2 : ℝ) ^ (-k) ≤ f * eps) := by
  have hm : 1 ≤ m := NeZero.one_le
  let x : Fin (2 * m) → ℝ := fun j ↦ if j.val % 2 = 0 then 1 else (2 : ℝ) ^ (-k)
  let y : Fin (2 * m) → ℝ := fun j ↦ if j.val % 2 = 0 then (2 : ℝ) ^ (-k) else 1
  let A : Matrix I (Fin (2 * m)) ℝ := Matrix.of fun _ j ↦ x j
  let B : Matrix (Fin (2 * m)) K ℝ := Matrix.of fun j _ ↦ y j
  have h2k_le : (2 : ℝ) ^ (-k) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (-k) := by positivity
  have hmul : ∀ i l, (A * B) i l = ((2 * m : ℕ) : ℝ) * (2 : ℝ) ^ (-k) := fun i l ↦ by
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun j _ ↦ by
        simp only [A, B, Matrix.of_apply, x, y]; split_ifs <;> ring,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hr : ∀ i, rowmax (Matrix.entryAbs A) i = 1 := fun i ↦ le_antisymm
    (rowmax_le_iff.mpr fun j ↦ by
      simp only [Matrix.entryAbs_apply, A, Matrix.of_apply, x]
      split_ifs
      · simp
      · rw [abs_of_pos h2k_pos]; exact h2k_le)
    (le_trans (le_of_eq (by simp [Matrix.entryAbs_apply, A, x] :
        (1 : ℝ) = Matrix.entryAbs A i ⟨0, by omega⟩)) (le_rowmax _ i (⟨0, by omega⟩ : Fin (2 * m))))
  have hc : ∀ l, colmax (Matrix.entryAbs B) l = 1 := fun l ↦ le_antisymm
    (colmax_le_iff.mpr fun j ↦ by
      simp only [Matrix.entryAbs_apply, B, Matrix.of_apply, y]
      split_ifs
      · rw [abs_of_pos h2k_pos]; exact h2k_le
      · simp)
    (le_trans (le_of_eq (by simp [Matrix.entryAbs_apply, B, y] :
        (1 : ℝ) = Matrix.entryAbs B ⟨1, by omega⟩ l)) (le_colmax _ (⟨1, by omega⟩ : Fin (2 * m)) l))
  have herr : ∀ i l, |gemmError A B 0 i l| = ((2 * m : ℕ) : ℝ) * (2 : ℝ) ^ (-k) := fun i l ↦ by
    rw [gemmError_apply, Matrix.zero_apply, zero_sub, abs_neg, hmul i l,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) h2k_pos.le)]
  refine ⟨hmul, hr, hc, herr, fun f eps hGB ↦ ?_⟩
  have h0 := (isGemmGradeB_iff f eps A B 0).mp hGB (Classical.arbitrary I) (Classical.arbitrary K)
  rwa [herr _ _, hr _, hc _, mul_one, mul_one] at h0

private theorem rnBinade53_one_sub_zpow_neg54 :
    FloatingPoint.rnBinade 53 (1 - (2 : ℝ) ^ (-54 : ℤ)) = 1 := by
  set t : ℝ := 1 - (2 : ℝ) ^ (-54 : ℤ); have ht_pos : 0 < t := by norm_num [t]
  have hexp : FloatingPoint.binadeExponent t = -1 := by
    rw [FloatingPoint.binadeExponent_eq_iff ht_pos.ne', abs_of_pos ht_pos]
    constructor <;> norm_num [t]
  have hulp : FloatingPoint.binadeUlp 53 t = (2 : ℝ) ^ (-53 : ℤ) := by
    rw [FloatingPoint.binadeUlp_of_ne_zero 53 ht_pos.ne', hexp]; norm_num
  have hdist : |t / (2 : ℝ) ^ (-53 : ℤ) - ((2 ^ 53 : ℤ) : ℝ)| ≤ 1 / 2 := by
    rw [show t / (2 : ℝ) ^ (-53 : ℤ) - ((2 ^ 53 : ℤ) : ℝ) = -(1 / 2) by norm_num [t]]; norm_num
  rw [FloatingPoint.rnBinade_of_ne_zero 53 ht_pos.ne', hulp,
    FloatingPoint.roundEven_eq_of_even_of_abs_sub_le_half ⟨2 ^ 52, by ring⟩ hdist]; norm_num

private theorem isBinaryFloat53_nat_of_le (N : ℕ) (h1 : 1 ≤ N) (hN : N ≤ 2 ^ 52) :
    FloatingPoint.IsBinaryFloat 53 (N : ℝ) := by
  obtain ⟨b, hb1, hb2⟩ := exists_binade_nat N h1
  have hb52 : b ≤ 52 := by
    by_contra hgt; have : 2 ^ 53 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega); omega
  have hlo : 2 ^ 52 ≤ N * 2 ^ (52 - b) := le_trans
    (le_of_eq (by rw [← pow_add, show b + (52 - b) = 52 by omega])) (Nat.mul_le_mul_right _ hb1)
  have hhi : N * 2 ^ (52 - b) < 2 ^ 53 := lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right hb2 (pow_pos (by norm_num) _))
    (le_of_eq (by rw [← pow_add, show b + 1 + (52 - b) = 53 by omega]))
  rw [FloatingPoint.isBinaryFloat_iff]
  refine Or.inr ⟨(b : ℤ), ((N * 2 ^ (52 - b) : ℕ) : ℤ),
    by exact_mod_cast hlo, by exact_mod_cast hhi, ?_⟩
  push_cast; rw [show ((b : ℤ) + 1 - 53) = -((52 - b : ℕ) : ℤ) by omega, mul_assoc,
    ← zpow_natCast (2 : ℝ) (52 - b), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    add_neg_cancel, zpow_zero, mul_one]

private theorem rnBinade53_nat_sub_core (N : ℕ) (e m : ℤ) {δ : ℝ} (hδpos : 0 < δ)
    (hy_lo : (2 : ℝ) ^ e ≤ (N : ℝ) - δ) (hy_hi : (N : ℝ) - δ < (2 : ℝ) ^ (e + 1))
    (hN_rep : (N : ℝ) = (m : ℝ) * (2 : ℝ) ^ (e + 1 - 53)) (hδ_lt : δ < (2 : ℝ) ^ (e - 53)) :
    FloatingPoint.rnBinade 53 ((N : ℝ) - δ) = (N : ℝ) := by
  have hy_pos : 0 < (N : ℝ) - δ := lt_of_lt_of_le (by positivity) hy_lo
  have hexp : FloatingPoint.binadeExponent ((N : ℝ) - δ) = e := by
    rw [FloatingPoint.binadeExponent_eq_iff hy_pos.ne', abs_of_pos hy_pos]; exact ⟨hy_lo, hy_hi⟩
  have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - 53) := by positivity
  have hdist : |((N : ℝ) - δ) / (2 : ℝ) ^ (e + 1 - 53) - (m : ℝ)| < 1 / 2 := by
    rw [show ((N : ℝ) - δ) / (2 : ℝ) ^ (e + 1 - 53) - (m : ℝ) =
        -(δ / (2 : ℝ) ^ (e + 1 - 53)) by rw [hN_rep]; field_simp [hu_pos.ne']; ring,
      abs_neg, abs_of_pos (div_pos hδpos hu_pos), div_lt_iff₀ hu_pos,
      show (1 / 2 : ℝ) * (2 : ℝ) ^ (e + 1 - 53) = (2 : ℝ) ^ (e - 53) by
        rw [show e + 1 - 53 = (e - 53) + 1 by ring, zpow_add₀ (by norm_num), zpow_one]; ring]
    exact hδ_lt
  rw [FloatingPoint.rnBinade_of_ne_zero 53 hy_pos.ne',
    show FloatingPoint.binadeUlp 53 ((N : ℝ) - δ) = (2 : ℝ) ^ (e + 1 - 53) by
      rw [FloatingPoint.binadeUlp_of_ne_zero 53 hy_pos.ne', hexp]; rfl,
    FloatingPoint.roundEven_eq_of_abs_sub_lt_half hdist, ← hN_rep]

private theorem rnBinade53_nat_sub_lt (N : ℕ) (h5 : 5 ≤ N) (hN : N ≤ 2 ^ 52)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_lt : ∀ b : ℕ, 2 ^ b ≤ N → N < 2 ^ (b + 1) →
      (N = 2 ^ b → δ < (2 : ℝ) ^ ((b : ℤ) - 54)) ∧
      (2 ^ b < N → δ < (2 : ℝ) ^ ((b : ℤ) - 53))) :
    FloatingPoint.rnBinade 53 ((N : ℝ) - δ) = (N : ℝ) := by
  rcases hδ0.eq_or_lt with rfl | hδpos
  · rw [sub_zero]; exact FloatingPoint.rnBinade_eq_self_of_isBinaryFloat (by omega)
      (isBinaryFloat53_nat_of_le N (by omega) hN)
  obtain ⟨b, hb1, hb2⟩ := exists_binade_nat N (by omega)
  rcases hb1.eq_or_lt with hpow | hstrict
  · have hb3 : 3 ≤ b := by
      by_contra hlt; have : 2 ^ b ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    have hδ_bound := (hδ_lt b hb1 hb2).1 hpow.symm
    have hNpow : (N : ℝ) = (2 : ℝ) ^ (b : ℤ) := by rw [← hpow]; push_cast; rw [zpow_natCast]
    have hhalf : (2 : ℝ) ^ (b : ℤ) = 2 * (2 : ℝ) ^ ((b : ℤ) - 1) := by
      conv_lhs => rw [show (b : ℤ) = ((b : ℤ) - 1) + 1 by ring]
      rw [zpow_add₀ (by norm_num), zpow_one]; ring
    have hlt_half : δ < (2 : ℝ) ^ ((b : ℤ) - 1) :=
      lt_of_lt_of_le hδ_bound (zpow_le_zpow_right₀ (by norm_num) (by omega))
    refine rnBinade53_nat_sub_core N ((b : ℤ) - 1) (2 ^ 53 : ℤ) hδpos (by linarith)
      (by rw [show (b : ℤ) - 1 + 1 = (b : ℤ) by ring, ← hNpow]; linarith) ?_
      (by rwa [show (b : ℤ) - 1 - 53 = (b : ℤ) - 54 by ring])
    rw [← hpow, Nat.cast_pow, Nat.cast_ofNat, Int.cast_pow, Int.cast_ofNat,
      ← zpow_natCast (2 : ℝ) b, ← zpow_natCast (2 : ℝ) 53,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  · have hb51 : b ≤ 51 := by
      by_contra hgt; have h52 : b = 52 := by
        have : b ≤ 52 := by
          by_contra h2
          have : 2 ^ 53 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega); omega
        omega
      subst h52; omega
    have hδ_bound := (hδ_lt b hb1 hb2).2 hstrict
    have hδ_lt_one : δ < 1 := lt_trans hδ_bound (lt_of_le_of_lt
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (b : ℤ) - 53 ≤ -2))
      (by norm_num))
    refine rnBinade53_nat_sub_core N (b : ℤ) ((N * 2 ^ (52 - b) : ℕ) : ℤ) hδpos
      (by have h2 : ((2 ^ b + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hstrict
          push_cast at h2; rw [zpow_natCast]; linarith)
      (by have h1 : (N : ℝ) < ((2 ^ (b + 1) : ℕ) : ℝ) := by exact_mod_cast hb2
          push_cast at h1
          rw [show (b : ℤ) + 1 = ((b + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
          linarith) ?_ hδ_bound
    push_cast; rw [show ((b : ℤ) + 1 - 53) = -((52 - b : ℕ) : ℤ) by omega, mul_assoc,
      ← zpow_natCast (2 : ℝ) (52 - b), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      add_neg_cancel, zpow_zero, mul_one]

private theorem seqRnSum53_quad_prefix :
    ∀ (r : ℕ), r ≤ 2 ^ 52 → ∀ (v : Fin r → ℝ),
      (∀ i : Fin r, v i = FloatingPoint.rnBinade 53
        (1 - (Nat.sqrt i.val : ℝ) ^ 2 * (2 : ℝ) ^ (-54 : ℤ))) →
      seqRnSum53 v = (r : ℝ)
  | 0, _, _, _ => by rw [seqRnSum53_zero, Nat.cast_zero]
  | r + 1, hr, v, hv => by
    rw [seqRnSum53_succ, seqRnSum53_quad_prefix r (by omega) (Fin.init v)
      fun i ↦ by simpa [Fin.init, Fin.val_castSucc] using hv i.castSucc, hv (Fin.last r)]
    simp only [Fin.val_last]; set m : ℕ := Nat.sqrt r
    have hm2 : m ^ 2 ≤ r := Nat.sqrt_le' r
    have hm_lt : m < 2 ^ 26 := by
      by_contra hge; have : (2 ^ 26) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
    rcases eq_or_ne m 0 with hm0 | _
    · have hr0 : r = 0 := by
        have hlt := Nat.lt_succ_sqrt' r; change r < (m + 1) ^ 2 at hlt
        rw [hm0, zero_add, one_pow] at hlt; omega
      subst hr0; rw [hm0]; simp only [Nat.cast_zero]
      rw [show (1 : ℝ) - 0 ^ 2 * (2 : ℝ) ^ (-54 : ℤ) = 1 by ring, zero_add,
        FloatingPoint.rnBinade_idem (by omega)]
      simpa using FloatingPoint.rnBinade_zpow_two (by omega : 1 ≤ 53) 0
    rcases eq_or_ne m 1 with hm1 | _
    · rw [hm1, Nat.cast_one, one_pow, one_mul, rnBinade53_one_sub_zpow_neg54,
        show (r : ℝ) + 1 = ((r + 1 : ℕ) : ℝ) by push_cast; ring]
      exact FloatingPoint.rnBinade_eq_self_of_isBinaryFloat (by omega)
        (isBinaryFloat53_nat_of_le (r + 1) (by omega) hr)
    · have hm2_ge : 2 ≤ m := by omega
      set t : ℝ := 1 - (m : ℝ) ^ 2 * (2 : ℝ) ^ (-54 : ℤ); set p : ℝ := FloatingPoint.rnBinade 53 t
      have hsmall : (m : ℝ) ^ 2 * (2 : ℝ) ^ (-54 : ℤ) < 1 / 4 := calc
        (m : ℝ) ^ 2 * (2 : ℝ) ^ (-54 : ℤ) < ((2 ^ 26 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-54 : ℤ) :=
          mul_lt_mul_of_pos_right (by exact_mod_cast Nat.pow_lt_pow_left hm_lt (by norm_num))
            (by positivity)
        _ = 1 / 4 := by
          rw [show ((2 ^ 26 : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ (52 : ℤ) by norm_num,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      have ht_lo : 1 / 2 ≤ t := by dsimp [t]; linarith
      have ht_lt1 : t < 1 := by
        have : 0 < (m : ℝ) ^ 2 * (2 : ℝ) ^ (-54 : ℤ) := by positivity
        dsimp [t]; linarith
      have hp_le1 : p ≤ 1 := calc p ≤ FloatingPoint.rnBinade 53 1 :=
          FloatingPoint.rnBinade_mono (by omega) ht_lt1.le
        _ = 1 := by simpa using FloatingPoint.rnBinade_zpow_two (by omega : 1 ≤ 53) 0
      have ht_pos : 0 < t := by linarith
      have hexp_t : FloatingPoint.binadeExponent t = -1 := by
        rw [FloatingPoint.binadeExponent_eq_iff ht_pos.ne', abs_of_pos ht_pos]
        exact ⟨by simpa using ht_lo, by simpa using ht_lt1⟩
      have h1mp_ub : 1 - p ≤ ((m : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (-54 : ℤ) := by
        have h := FloatingPoint.abs_rnBinade_sub_le_half_ulp 53 t
        rw [show FloatingPoint.binadeUlp 53 t = (2 : ℝ) ^ (-53 : ℤ) by
            rw [FloatingPoint.binadeUlp_of_ne_zero 53 ht_pos.ne', hexp_t]; norm_num,
          show (2 : ℝ) ^ (-53 : ℤ) / 2 = (2 : ℝ) ^ (-54 : ℤ) by
            rw [show (-53 : ℤ) = -54 + 1 by norm_num, zpow_add₀ (by norm_num), zpow_one]; ring] at h
        have htp : t - p ≤ (2 : ℝ) ^ (-54 : ℤ) := (abs_le.mp (by rwa [abs_sub_comm])).2
        dsimp [t] at htp; linarith
      have hr5 : 5 ≤ r + 1 := by have : 4 ≤ m ^ 2 := Nat.pow_le_pow_left hm2_ge 2; omega
      rw [show (r : ℝ) + p = ((r + 1 : ℕ) : ℝ) - (1 - p) by push_cast; ring]
      refine rnBinade53_nat_sub_lt (r + 1) hr5 hr (sub_nonneg.mpr hp_le1)
        fun b _ hb2 ↦ ⟨fun hpow ↦ ?_, fun _ ↦ ?_⟩
      · have hm_lt_pow : m ^ 2 + 1 < 2 ^ b := by
          have hb3 : 3 ≤ b := by
            by_contra hlt; have : 2 ^ b ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          have hdiv4 : 4 ∣ 2 ^ b := by
            rw [show b = (b - 2) + 2 by omega, pow_add]; exact dvd_mul_left 4 (2 ^ (b - 2))
          have hmod4 : (m ^ 2 + 1) % 4 ≠ 0 := by
            set q := m / 2; have hq : m = 2 * q + m % 2 := (Nat.div_add_mod m 2).symm
            rcases Nat.mod_two_eq_zero_or_one m with hm_e | hm_o
            · rw [hm_e, add_zero] at hq; have : m ^ 2 = 4 * q ^ 2 := (by rw [hq]; ring); omega
            · rw [hm_o] at hq; have : m ^ 2 = 4 * (q ^ 2 + q) + 1 := (by rw [hq]; ring); omega
          omega
        calc 1 - p ≤ ((m : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (-54 : ℤ) := h1mp_ub
          _ < (2 : ℝ) ^ (b : ℤ) * (2 : ℝ) ^ (-54 : ℤ) := mul_lt_mul_of_pos_right
              (by rw [zpow_natCast]; exact_mod_cast hm_lt_pow) (by positivity)
          _ = (2 : ℝ) ^ ((b : ℤ) - 54) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
                show (b : ℤ) + -54 = (b : ℤ) - 54 by ring]
      · calc 1 - p ≤ ((m : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (-54 : ℤ) := h1mp_ub
          _ < (2 : ℝ) ^ ((b : ℤ) + 1) * (2 : ℝ) ^ (-54 : ℤ) := mul_lt_mul_of_pos_right (by
              rw [show (b : ℤ) + 1 = ((b + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
              exact_mod_cast (by omega : m ^ 2 + 1 < 2 ^ (b + 1))) (by positivity)
          _ = (2 : ℝ) ^ ((b : ℤ) - 53) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
                show ((b : ℤ) + 1) + -54 = (b : ℤ) - 53 by ring]

private theorem sum_range_sq_nat_sqrt : ∀ K : ℕ,
    ∑ i ∈ Finset.range (K ^ 2), (Nat.sqrt i : ℝ) ^ 2 =
      ∑ m ∈ Finset.range K, (2 * (m : ℝ) + 1) * (m : ℝ) ^ 2
  | 0 => by simp
  | K + 1 => by
    rw [show (K + 1) ^ 2 = K ^ 2 + (2 * K + 1) by ring, Finset.sum_range_add,
      sum_range_sq_nat_sqrt K,
      Finset.sum_range_succ (f := fun m ↦ (2 * (m : ℝ) + 1) * (m : ℝ) ^ 2)]
    congr 1; rw [Finset.sum_congr rfl (fun t ht ↦ by
        rw [Nat.sqrt_add_eq' K (by have := Finset.mem_range.mp ht; omega)]),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

private theorem sum_range_cube : ∀ K : ℕ,
    ∑ m ∈ Finset.range K, (m : ℝ) ^ 3 = (K : ℝ) ^ 2 * ((K : ℝ) - 1) ^ 2 / 4
  | 0 => by simp
  | K + 1 => by rw [Finset.sum_range_succ, sum_range_cube K]; push_cast; ring

/-- Quadratic `f_B(n)` example (`1 ≤ K ≤ 2 ^ 26`, `n = K ^ 2`): `x i = 1 - √i * 2 ^ (-27)`,
`y i = 1 + √i * 2 ^ (-27)` gives `seqRnDot53 x y = K ^ 2`, error ≥ `K ^ 2 (K - 1) ^ 2 / 4 * u`,
and `rowmax |A| * colmax |B| ≤ 1 + (K - 1) * 2 ^ (-27)`. -/
theorem quadratic_fB_seqRnDot53 {I J' : Type*} {K : ℕ} [NeZero K] (hK2 : K ≤ 2 ^ 26) :
    let x : Fin (K ^ 2) → ℝ := fun i ↦ 1 - (Nat.sqrt i.val : ℝ) * (2 : ℝ) ^ (-27 : ℤ)
    let y : Fin (K ^ 2) → ℝ := fun i ↦ 1 + (Nat.sqrt i.val : ℝ) * (2 : ℝ) ^ (-27 : ℤ)
    let A : Matrix I (Fin (K ^ 2)) ℝ := Matrix.of fun _ j ↦ x j
    let B : Matrix (Fin (K ^ 2)) J' ℝ := Matrix.of fun j _ ↦ y j
    seqRnDot53 x y = (K ^ 2 : ℝ) ∧
    ∑ i : Fin (K ^ 2), x i * y i = (K ^ 2 : ℝ) -
      (∑ m ∈ Finset.range K, (2 * (m : ℝ) + 1) * (m : ℝ) ^ 2) * (2 : ℝ) ^ (-54 : ℤ) ∧
    ((K : ℝ) ^ 2 * ((K : ℝ) - 1) ^ 2 / 4 * FloatingPoint.binary64UnitRoundoff ≤
      |seqRnDot53 x y - ∑ i : Fin (K ^ 2), x i * y i|) ∧
    (∀ i l, rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs B) l ≤
        1 + ((K - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-27 : ℤ)) := by
  let x : Fin (K ^ 2) → ℝ := fun i ↦ 1 - (Nat.sqrt i.val : ℝ) * (2 : ℝ) ^ (-27 : ℤ)
  let y : Fin (K ^ 2) → ℝ := fun i ↦ 1 + (Nat.sqrt i.val : ℝ) * (2 : ℝ) ^ (-27 : ℤ)
  let A : Matrix I (Fin (K ^ 2)) ℝ := Matrix.of fun _ j ↦ x j
  let B : Matrix (Fin (K ^ 2)) J' ℝ := Matrix.of fun j _ ↦ y j
  have hprod : ∀ i : Fin (K ^ 2),
      x i * y i = 1 - (Nat.sqrt i.val : ℝ) ^ 2 * (2 : ℝ) ^ (-54 : ℤ) := fun i ↦ by
    simp only [x, y]; rw [show (1 - (Nat.sqrt i.val : ℝ) * (2 : ℝ) ^ (-27 : ℤ)) *
        (1 + (Nat.sqrt i.val : ℝ) * (2 : ℝ) ^ (-27 : ℤ)) = 1 - (Nat.sqrt i.val : ℝ) ^ 2 *
        ((2 : ℝ) ^ (-27 : ℤ) * (2 : ℝ) ^ (-27 : ℤ)) by ring, ← zpow_add₀ (by norm_num)]; norm_num
  have hrn : seqRnDot53 x y = (K ^ 2 : ℝ) := by
    rw [seqRnDot53_def]; simpa using seqRnSum53_quad_prefix (K ^ 2)
      (le_trans (Nat.pow_le_pow_left hK2 2) (by norm_num))
      (fun i ↦ FloatingPoint.rnBinade 53 (x i * y i)) fun i ↦ by rw [hprod i]
  have hexact : ∑ i : Fin (K ^ 2), x i * y i = (K ^ 2 : ℝ) -
      (∑ m ∈ Finset.range K, (2 * (m : ℝ) + 1) * (m : ℝ) ^ 2) * (2 : ℝ) ^ (-54 : ℤ) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hprod i, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_mul,
      Fin.sum_univ_eq_sum_range (fun i ↦ (Nat.sqrt i : ℝ) ^ 2), sum_range_sq_nat_sqrt K]
    push_cast; rfl
  have herr_lb : (K : ℝ) ^ 2 * ((K : ℝ) - 1) ^ 2 / 4 * FloatingPoint.binary64UnitRoundoff ≤
      |seqRnDot53 x y - ∑ i : Fin (K ^ 2), x i * y i| := by
    have hsum_ge : (K : ℝ) ^ 2 * ((K : ℝ) - 1) ^ 2 / 2 ≤
        ∑ m ∈ Finset.range K, (2 * (m : ℝ) + 1) * (m : ℝ) ^ 2 := by
      rw [show (K : ℝ) ^ 2 * ((K : ℝ) - 1) ^ 2 / 2 = 2 * ∑ m ∈ Finset.range K, (m : ℝ) ^ 3 by
          rw [sum_range_cube K]; ring, Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ ↦ by have hsq := sq_nonneg (m : ℝ); nlinarith
    rw [hrn, hexact, sub_sub_cancel, abs_of_nonneg (mul_nonneg (Finset.sum_nonneg fun m _ ↦ by
        positivity) (by positivity)), FloatingPoint.binary64UnitRoundoff_eq,
      show (-53 : ℤ) = -54 + 1 by norm_num, zpow_add₀ (by norm_num), zpow_one,
      show (K : ℝ) ^ 2 * ((K : ℝ) - 1) ^ 2 / 4 * ((2 : ℝ) ^ (-54 : ℤ) * 2) =
        ((K : ℝ) ^ 2 * ((K : ℝ) - 1) ^ 2 / 2) * (2 : ℝ) ^ (-54 : ℤ) by ring]
    exact mul_le_mul_of_nonneg_right hsum_ge (by positivity)
  have hsqrt_le : ∀ j : Fin (K ^ 2), Nat.sqrt j.val ≤ K - 1 := fun j ↦
    Nat.le_pred_of_lt (Nat.sqrt_lt'.mpr j.isLt)
  have hhalf27 : ((2 ^ 26 : ℕ) : ℝ) * (2 : ℝ) ^ (-27 : ℤ) = 1 / 2 := by
    rw [show ((2 ^ 26 : ℕ) : ℝ) = (2 : ℝ) ^ (26 : ℤ) by norm_num,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  refine ⟨hrn, hexact, herr_lb, fun i l ↦ ?_⟩
  have hr : rowmax (Matrix.entryAbs A) i ≤ 1 := rowmax_le_iff.mpr fun j ↦ by
    simp only [Matrix.entryAbs_apply, A, Matrix.of_apply, x]
    have hle : (Nat.sqrt j.val : ℝ) ≤ ((2 ^ 26 : ℕ) : ℝ) := by
      exact_mod_cast le_trans (hsqrt_le j) (by omega : K - 1 ≤ 2 ^ 26)
    rw [abs_of_nonneg (sub_nonneg.mpr (le_trans (le_trans (mul_le_mul_of_nonneg_right hle
      (by positivity : 0 ≤ (2 : ℝ) ^ (-27 : ℤ))) hhalf27.le) (by norm_num)))]
    linarith [show 0 ≤ (Nat.sqrt j.val : ℝ) * (2 : ℝ) ^ (-27 : ℤ) by positivity]
  have hc : colmax (Matrix.entryAbs B) l ≤ 1 + ((K - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-27 : ℤ) :=
    colmax_le_iff.mpr fun j ↦ by
      simp only [Matrix.entryAbs_apply, B, Matrix.of_apply, y]; rw [abs_of_nonneg (by positivity)]
      linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hsqrt_le j :
        (Nat.sqrt j.val : ℝ) ≤ ((K - 1 : ℕ) : ℝ)) (by positivity : 0 ≤ (2 : ℝ) ^ (-27 : ℤ))]
  simpa only [one_mul] using mul_le_mul hr hc (colmax_entryAbs_nonneg B l) (by norm_num)

end FXBounds

end Papers.arxiv_2609_12307
