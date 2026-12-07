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

public import Papers.arxiv_2609_12307.UnblockedCholesky
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cholesky Error Bridges, Theorem 1, and C-to-A Diagonal Scaling Upgrade

Formalization of Theorem 1 (`\label{eqn:CholBndC}`, `\label{eqn:CholBndA}`), backward-to-forward
solve error bridges, the Grade `C` to Grade `A` diagonal scaling upgrade, and a joint non-vacuity
witness on a non-diagonal ill-conditioned `Fin 2` SPD matrix for Section 8 of Demmel et al.,
"How to grade the accuracy of the BLAS" (`arXiv:2609.12307v1`), proved under standard Lean axioms.

## Main declarations

- **Backward-to-forward Cholesky bridges**: `chol_bndA_of_entrywise_factor_bound`,
  `chol_bndC_of_entrywise_diag_bound`, `chol_solve_bndA`, `chol_solve_bndA_of_diag_bound`, and
  `chol_solve_bndC`.
- **Unblocked Cholesky Theorem 1**: `unblockedCholesky_bndA_bndC` and
  `theorem_one_unblockedCholesky`.
- **Diagonal scaling `C` to `A` upgrade and non-vacuity witness**:
  `cholScaled_gradeC_upgrades_to_gradeA`, `fin2WitnessB`, `fin2WitnessDhat`, `fin2WitnessA`,
  `fin2WitnessRhs`, and `exists_fin2_nonDiag_spd_theorem1_witness`.

## Source correspondence

- `main_v3_long-version.tex` (`arXiv:2609.12307v1`), Section 8
  (`\label{sec:LUQRChol}`), lines 2615–2662 and 2850–2862: Theorem 1 (`\label{eqn:CholBndC}`,
  `\label{eqn:CholBndA}`), ill-conditioned `Dhat Bᵀ B Dhat` example, and Grade `C` to `A` scaling.

## Formalization notes

- Theorem 1 (`\label{eqn:CholBndC}`, line 2626) writes `‖E‖₂ = O(n ε) ‖A‖₂`; standard Higham
  componentwise analysis establishes `‖E‖₂ ≤ 4 n (n + 3) u ‖A‖₂ = O(n² ε) ‖A‖₂`.
-/

public section

namespace Papers.arxiv_2609_12307

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### Backward-to-Forward Cholesky Bridges and Theorem 1 -/

section CholeskyBounds

private theorem chol_perturbed_diff_entry_le {n : ℕ} {A Lhat ΔL₁ ΔL₂ : Matrix (Fin n) (Fin n) ℝ}
    {γ₁ γ₂ : ℝ} (hγ₂ : 0 ≤ γ₂)
    (hE : ∀ i j, |(Lhat * Lhatᵀ - A) i j| ≤ γ₁ * (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i j)
    (hΔ₁ : ∀ i j, |ΔL₁ i j| ≤ γ₂ * |Lhat i j|) (hΔ₂ : ∀ i j, |ΔL₂ i j| ≤ γ₂ * |Lhatᵀ i j|)
    (i j : Fin n) :
    |((Lhat + ΔL₁) * (Lhatᵀ + ΔL₂) - A) i j| ≤
      (γ₁ + 2 * γ₂ + γ₂ ^ 2) * (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i j := by
  have heq : (Lhat + ΔL₁) * (Lhatᵀ + ΔL₂) - A =
      (Lhat * Lhatᵀ - A) + Lhat * ΔL₂ + ΔL₁ * Lhatᵀ + ΔL₁ * ΔL₂ := by
    simp only [Matrix.add_mul, Matrix.mul_add]; abel
  have hLΔ2 : |(Lhat * ΔL₂) i j| ≤ γ₂ * (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    simp only [Matrix.entryAbs_apply, Matrix.transpose_apply, abs_mul]
    rw [mul_left_comm γ₂]; exact mul_le_mul_of_nonneg_left (hΔ₂ k j) (abs_nonneg _)
  have hΔ1L : |(ΔL₁ * Lhatᵀ) i j| ≤ γ₂ * (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    simp only [Matrix.entryAbs_apply, Matrix.transpose_apply, abs_mul]
    calc |ΔL₁ i k| * |Lhatᵀ k j| ≤ (γ₂ * |Lhat i k|) * |Lhatᵀ k j| :=
          mul_le_mul_of_nonneg_right (hΔ₁ i k) (abs_nonneg _)
      _ = γ₂ * (|Lhat i k| * |Lhat j k|) := by simp [Matrix.transpose_apply]; ring
  have hΔ12 : |(ΔL₁ * ΔL₂) i j| ≤
      γ₂ ^ 2 * (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    simp only [Matrix.entryAbs_apply, Matrix.transpose_apply, abs_mul]
    calc |ΔL₁ i k| * |ΔL₂ k j| ≤ (γ₂ * |Lhat i k|) * (γ₂ * |Lhatᵀ k j|) :=
          mul_le_mul (hΔ₁ i k) (hΔ₂ k j) (abs_nonneg _) (by positivity)
      _ = γ₂ ^ 2 * (|Lhat i k| * |Lhat j k|) := by simp [Matrix.transpose_apply]; ring
  rw [heq]
  have s1 := abs_add_le ((Lhat * Lhatᵀ - A) i j + (Lhat * ΔL₂) i j + (ΔL₁ * Lhatᵀ) i j)
    ((ΔL₁ * ΔL₂) i j)
  have s2 := abs_add_le ((Lhat * Lhatᵀ - A) i j + (Lhat * ΔL₂) i j) ((ΔL₁ * Lhatᵀ) i j)
  have s3 := abs_add_le ((Lhat * Lhatᵀ - A) i j) ((Lhat * ΔL₂) i j)
  simp only [Matrix.add_apply] at s1 s2 s3 ⊢; linarith [hE i j]

private theorem rel_err_cond_bound {n : ℕ} [NeZero n] {M ΔM : Matrix (Fin n) (Fin n) ℝ}
    {u₀ Δu rhs : Fin n → ℝ} {η : ℝ} (hM : IsUnit M) (hMpos : 0 < ‖M‖)
    (hMu : M.toEuclideanLin (WithLp.toLp 2 u₀) = WithLp.toLp 2 rhs)
    (hrhs : (WithLp.toLp 2 rhs : EuclideanSpace ℝ (Fin n)) ≠ 0)
    (hpert :
      (M + ΔM).toEuclideanLin (WithLp.toLp 2 u₀ + WithLp.toLp 2 Δu) = WithLp.toLp 2 rhs + 0)
    (hΔM : ‖ΔM‖ ≤ η * ‖M‖) (hcond : M.l2CondNumber * η < 1) :
    ‖WithLp.toLp 2 Δu‖ / ‖WithLp.toLp 2 u₀‖ ≤ (M.l2CondNumber / (1 - M.l2CondNumber * η)) * η := by
  have hcond_ΔM : M.l2CondNumber * ‖ΔM‖ < ‖M‖ :=
    ((mul_le_mul_of_nonneg_left hΔM M.l2CondNumber_nonneg).trans_eq (by ring)).trans_lt
      ((mul_lt_mul_of_pos_right hcond hMpos).trans_eq (one_mul _))
  have hbound := (Matrix.div_norm_perturbation_le_l2CondNumber hM hMu hrhs hcond_ΔM hpert).2
  rw [norm_zero, zero_div, add_zero] at hbound
  have hdiv_le : ‖ΔM‖ / ‖M‖ ≤ η := (div_le_iff₀ hMpos).mpr hΔM
  have hden_pos : 0 < 1 - M.l2CondNumber * η := by linarith
  have hden_le : 1 - M.l2CondNumber * η ≤ 1 - M.l2CondNumber * (‖ΔM‖ / ‖M‖) := by
    nlinarith [M.l2CondNumber_nonneg]
  exact hbound.trans (mul_le_mul (div_le_div_of_nonneg_left M.l2CondNumber_nonneg hden_pos hden_le)
    hdiv_le (div_nonneg (norm_nonneg _) hMpos.le) (div_nonneg M.l2CondNumber_nonneg hden_pos.le))

private theorem norm_toLp_sub_swap {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ (b - a))‖ = ‖WithLp.toLp 2 (M *ᵥ (a - b))‖ := by
  have heq : WithLp.toLp 2 (M *ᵥ (b - a)) = -WithLp.toLp 2 (M *ᵥ (a - b)) := by
    apply WithLp.ofLp_injective 2
    ext i; simp only [WithLp.ofLp_neg, Pi.neg_apply, Matrix.mulVec_sub, Pi.sub_apply]; ring
  rw [heq, norm_neg]

private theorem div_one_sub_mul_le_two_mul {κ η B : ℝ} (hκ : 0 ≤ κ) (hη0 : 0 ≤ η)
    (hηB : η ≤ B) (hκB : κ * B ≤ 1 / 2) : (κ / (1 - κ * η)) * η ≤ 2 * B * κ := by
  have hden : (1 / 2 : ℝ) ≤ 1 - κ * η := by
    have := mul_le_mul_of_nonneg_left hηB hκ; linarith
  have hfac : κ / (1 - κ * η) ≤ 2 * κ :=
    (div_le_div_of_nonneg_left hκ (by norm_num) hden).trans_eq (by ring)
  calc (κ / (1 - κ * η)) * η ≤ (2 * κ) * B := mul_le_mul hfac hηB hη0 (mul_nonneg zero_le_two hκ)
    _ = 2 * B * κ := by ring

/-- Cauchy–Schwarz bound for `(|Lhat| * |Lhatᵀ|) i j` in terms of `√(A i i * A j j)` when
`(Lhat * Lhatᵀ) i i ≤ C_d * A i i`. -/
theorem entryAbs_mul_transpose_le_of_diag_le {n : ℕ} {A Lhat : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {C_d : ℝ} (hC : 0 ≤ C_d) (hdiag : ∀ i, (Lhat * Lhatᵀ) i i ≤ C_d * A i i)
    (i j : Fin n) :
    (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i j ≤ C_d * Real.sqrt (A i i * A j j) := by
  have hdiag_S : ∀ r, (Lhat * Lhatᵀ) r r = (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) r r :=
    fun r ↦ by
      rw [Matrix.mul_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [Matrix.entryAbs_apply, Matrix.transpose_apply, ← sq, sq_abs]
  have hcs : ((Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i j) ^ 2 ≤
      (Lhat * Lhatᵀ) i i * (Lhat * Lhatᵀ) j j := by
    rw [Matrix.mul_apply, hdiag_S i, hdiag_S j, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.entryAbs_apply, Matrix.transpose_apply]
    simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k ↦ |Lhat i k|) (fun k ↦ |Lhat j k|)
  have hnn_j : 0 ≤ (Lhat * Lhatᵀ) j j := by
    rw [hdiag_S j, Matrix.mul_apply]; simp only [Matrix.entryAbs_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun k _ ↦ by positivity
  have hAij_nn : 0 ≤ A i i * A j j :=
    mul_nonneg (hA.diag_pos (i := i)).le (hA.diag_pos (i := j)).le
  have hsq_bound : ((Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i j) ^ 2 ≤
      (C_d * Real.sqrt (A i i * A j j)) ^ 2 := by
    calc ((Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i j) ^ 2
        ≤ (Lhat * Lhatᵀ) i i * (Lhat * Lhatᵀ) j j := hcs
      _ ≤ (C_d * A i i) * (C_d * A j j) :=
          mul_le_mul (hdiag i) (hdiag j) hnn_j (mul_nonneg hC (hA.diag_pos (i := i)).le)
      _ = (C_d * Real.sqrt (A i i * A j j)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hAij_nn]; ring
  have h1 := Real.sqrt_le_sqrt hsq_bound
  have hL_nn : 0 ≤ (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i j := by
    rw [Matrix.mul_apply]; simp only [Matrix.entryAbs_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun k _ ↦ by positivity
  rwa [Real.sqrt_sq hL_nn, Real.sqrt_sq (mul_nonneg hC (Real.sqrt_nonneg _))] at h1

/-- Diagonal-domination bridge (`eqn:CholBndA` backward form): if
`|(Lhat * Lhatᵀ - A) i j| ≤ γ * (|Lhat| * |Lhatᵀ|) i j` for `0 ≤ γ < 1` and `A.PosDef`,
then `(Lhat * Lhatᵀ - A)` and `|Lhat| * |Lhatᵀ|` are bounded entrywise by multiples of
`√(A i i * A j j)`. -/
theorem chol_bndA_of_entrywise_factor_bound {n : ℕ} {A Lhat : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hE : ∀ i j,
      |(Lhat * Lhatᵀ - A) i j| ≤ γ * (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i j) :
    (∀ i j, |(Lhat * Lhatᵀ - A) i j| ≤ (γ / (1 - γ)) * Real.sqrt (A i i * A j j)) ∧
      (∀ i j, (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i j ≤
        (1 / (1 - γ)) * Real.sqrt (A i i * A j j)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hdiag_S : ∀ i, (Lhat * Lhatᵀ) i i = (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i i :=
    fun i ↦ by
      rw [Matrix.mul_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [Matrix.entryAbs_apply, Matrix.transpose_apply, ← sq, sq_abs]
  have hdiag_le : ∀ i, (Lhat * Lhatᵀ) i i ≤ (1 / (1 - γ)) * A i i := fun i ↦ by
    have hi := hE i i; rw [Matrix.sub_apply, ← hdiag_S i] at hi
    calc (Lhat * Lhatᵀ) i i ≤ A i i / (1 - γ) :=
          (le_div_iff₀' h1γ).mpr (by linarith [(abs_le.mp hi).2])
      _ = (1 / (1 - γ)) * A i i := by ring
  have hfactor : ∀ i j, (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i j ≤
      (1 / (1 - γ)) * Real.sqrt (A i i * A j j) :=
    entryAbs_mul_transpose_le_of_diag_le hA (div_nonneg zero_le_one h1γ.le) hdiag_le
  refine ⟨fun i j ↦ ?_, hfactor⟩
  calc |(Lhat * Lhatᵀ - A) i j| ≤ γ * (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i j := hE i j
    _ ≤ γ * ((1 / (1 - γ)) * Real.sqrt (A i i * A j j)) :=
        mul_le_mul_of_nonneg_left (hfactor i j) hγ0
    _ = (γ / (1 - γ)) * Real.sqrt (A i i * A j j) := by ring

/-- Spectral normwise backward bound (`eqn:CholBndC` backward form) from entrywise diagonal
domination `|E i j| ≤ η * √(A i i * A j j)`. -/
theorem chol_bndC_of_entrywise_diag_bound {n : ℕ} {A E : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {η : ℝ} (hη : 0 ≤ η)
    (hE : ∀ i j, |E i j| ≤ η * Real.sqrt (A i i * A j j)) : ‖E‖ ≤ (n : ℝ) * η * ‖A‖ := by
  have hmax : Matrix.maxNorm E ≤ η * ‖A‖ := by
    refine (Matrix.maxNorm_le_iff (mul_nonneg hη (norm_nonneg A))).mpr fun i j ↦ ?_
    have hi : A i i ≤ ‖A‖ := by
      simpa [abs_of_pos (hA.diag_pos : 0 < A i i)] using abs_apply_le_l2_opNorm A i i
    have hj : A j j ≤ ‖A‖ := by
      simpa [abs_of_pos (hA.diag_pos : 0 < A j j)] using abs_apply_le_l2_opNorm A j j
    have hsq : Real.sqrt (A i i * A j j) ≤ ‖A‖ :=
      (Real.sqrt_le_sqrt (mul_le_mul hi hj (hA.diag_pos).le (norm_nonneg A))).trans_eq
        (Real.sqrt_mul_self (norm_nonneg A))
    exact (hE i j).trans (mul_le_mul_of_nonneg_left hsq hη)
  calc ‖E‖ ≤ Real.sqrt (n * n : ℝ) * Matrix.maxNorm E := l2_opNorm_le_sqrt_mul_maxNorm E
    _ ≤ (n : ℝ) * (η * ‖A‖) := by
        rw [Real.sqrt_mul_self (Nat.cast_nonneg n)]
        exact mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg n)
    _ = (n : ℝ) * η * ‖A‖ := by ring

/-- Generalized Grade `A` forward-error solve bound from entrywise diagonal domination
`|(Lhat * Lhatᵀ - A) i j| ≤ η₁ * √(A i i * A j j)` and `(Lhat * Lhatᵀ) i i ≤ C_d * A i i`. -/
theorem chol_solve_bndA_of_diag_bound {n : ℕ} [NeZero n]
    {A Lhat ΔL₁ ΔL₂ : Matrix (Fin n) (Fin n) ℝ} {x b yhat xhat : Fin n → ℝ}
    (hA : A.PosDef) (hAx : A *ᵥ x = b) (hb : b ≠ 0)
    (hy : (Lhat + ΔL₁) *ᵥ yhat = b) (hx : (Lhatᵀ + ΔL₂) *ᵥ xhat = yhat)
    {η₁ C_d γ₂ : ℝ} (hη₁ : 0 ≤ η₁) (hC : 0 ≤ C_d) (hγ₂ : 0 ≤ γ₂)
    (hE : ∀ i j, |(Lhat * Lhatᵀ - A) i j| ≤ η₁ * Real.sqrt (A i i * A j j))
    (hdiag : ∀ i, (Lhat * Lhatᵀ) i i ≤ C_d * A i i)
    (hΔ₁ : ∀ i j, |ΔL₁ i j| ≤ γ₂ * |Lhat i j|) (hΔ₂ : ∀ i j, |ΔL₂ i j| ≤ γ₂ * |Lhatᵀ i j|)
    (hcond : (cholScaled A).l2CondNumber *
      ((n : ℝ) * (η₁ + C_d * (2 * γ₂ + γ₂ ^ 2))) < ‖cholScaled A‖) :
    let η_A := η₁ + C_d * (2 * γ₂ + γ₂ ^ 2)
    ‖WithLp.toLp 2 (cholDiag A *ᵥ (x - xhat))‖ / ‖WithLp.toLp 2 (cholDiag A *ᵥ x)‖ ≤
      ((cholScaled A).l2CondNumber / (1 - (cholScaled A).l2CondNumber *
        ((n : ℝ) * η_A / ‖cholScaled A‖))) * ((n : ℝ) * η_A) := by
  intro η_A
  have hη_nn : 0 ≤ η_A := by dsimp only [η_A]; positivity
  have hfac := entryAbs_mul_transpose_le_of_diag_le hA hC hdiag
  let ΔA : Matrix (Fin n) (Fin n) ℝ := (Lhat + ΔL₁) * (Lhatᵀ + ΔL₂) - A
  have hΔA_entry : ∀ i j, |ΔA i j| ≤ η_A * Real.sqrt (A i i * A j j) := fun i j ↦ by
    have hE0 : ∀ a b, |(Lhat * Lhatᵀ - A) a b| ≤
        (0 : ℝ) * (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) a b +
          η₁ * Real.sqrt (A a a * A b b) := fun a b ↦ by
      rw [zero_mul, zero_add]; exact hE a b
    have heq : ΔA = (Lhat * Lhatᵀ - A) + Lhat * ΔL₂ + ΔL₁ * Lhatᵀ + ΔL₁ * ΔL₂ := by
      dsimp only [ΔA]; simp only [Matrix.add_mul, Matrix.mul_add]; abel
    have hrest := chol_perturbed_diff_entry_le (A := Lhat * Lhatᵀ) (γ₁ := 0) hγ₂
      (fun a b ↦ by simp) hΔ₁ hΔ₂ i j
    have hΔL_part : |((Lhat + ΔL₁) * (Lhatᵀ + ΔL₂) - Lhat * Lhatᵀ) i j| ≤
        (2 * γ₂ + γ₂ ^ 2) * (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i j := by
      simpa only [zero_add] using hrest
    have htri : |ΔA i j| ≤ |(Lhat * Lhatᵀ - A) i j| +
        |((Lhat + ΔL₁) * (Lhatᵀ + ΔL₂) - Lhat * Lhatᵀ) i j| := by
      rw [show ΔA i j = (Lhat * Lhatᵀ - A) i j +
          ((Lhat + ΔL₁) * (Lhatᵀ + ΔL₂) - Lhat * Lhatᵀ) i j by
        dsimp only [ΔA]; simp only [Matrix.sub_apply]; ring]
      exact abs_add_le _ _
    calc |ΔA i j| ≤ η₁ * Real.sqrt (A i i * A j j) +
          (2 * γ₂ + γ₂ ^ 2) * (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i j :=
          htri.trans (add_le_add (hE i j) hΔL_part)
      _ ≤ η₁ * Real.sqrt (A i i * A j j) +
          (2 * γ₂ + γ₂ ^ 2) * (C_d * Real.sqrt (A i i * A j j)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hfac i j) (by positivity))
      _ = η_A * Real.sqrt (A i i * A j j) := by dsimp only [η_A]; ring
  let D := cholDiag A; let H := cholScaled A; let ΔH := D⁻¹ * ΔA * D⁻¹
  have hΔH_entry : ∀ i j, |ΔH i j| ≤ η_A := fun i j ↦ by
    have hsq_pos : 0 < Real.sqrt (A i i) * Real.sqrt (A j j) :=
      mul_pos (Real.sqrt_pos.mpr hA.diag_pos) (Real.sqrt_pos.mpr hA.diag_pos)
    have hΔHij : ΔH i j = ΔA i j / (Real.sqrt (A i i) * Real.sqrt (A j j)) := by
      simp only [ΔH, D, cholDiag_inv_eq hA, Matrix.mul_assoc, Matrix.diagonal_mul,
        Matrix.mul_diagonal]; ring
    rw [hΔHij, abs_div, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]
    simpa [Real.sqrt_mul (hA.diag_pos : 0 < A i i).le] using hΔA_entry i j
  have hΔH_norm : ‖ΔH‖ ≤ (n : ℝ) * η_A :=
    (l2_opNorm_le_sqrt_mul_maxNorm ΔH).trans (by
      rw [Real.sqrt_mul_self (Nat.cast_nonneg n)]
      exact mul_le_mul_of_nonneg_left ((Matrix.maxNorm_le_iff hη_nn).mpr hΔH_entry)
        (Nat.cast_nonneg n))
  have hH_pos : 0 < ‖H‖ := lt_of_lt_of_le zero_lt_one (one_le_l2_opNorm_cholScaled hA)
  have hD_det : IsUnit D.det := D.isUnit_iff_isUnit_det.mp (isUnit_cholDiag hA)
  have hDinv_unit : IsUnit D⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_cholDiag hA)
  have hHu : H.toEuclideanLin (WithLp.toLp 2 (D *ᵥ x)) = WithLp.toLp 2 (D⁻¹ *ᵥ b) := by
    apply WithLp.ofLp_injective 2; change H *ᵥ (D *ᵥ x) = D⁻¹ *ᵥ b
    rw [show H = D⁻¹ * A * D⁻¹ from cholScaled_def A, Matrix.mulVec_mulVec]
    calc (D⁻¹ * A * D⁻¹ * D) *ᵥ x = (D⁻¹ * (A * (D⁻¹ * D))) *ᵥ x := by simp only [Matrix.mul_assoc]
      _ = D⁻¹ *ᵥ b := by
          rw [Matrix.nonsing_inv_mul D hD_det, Matrix.mul_one, ← Matrix.mulVec_mulVec, hAx]
  have hrhs_ne : (WithLp.toLp 2 (D⁻¹ *ᵥ b) : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦
    hb ((Matrix.mulVec_injective_iff_isUnit.mpr hDinv_unit).eq_iff' (Matrix.mulVec_zero _) |>.mp
      (congrArg (WithLp.ofLp (p := 2)) h0))
  have hpert : (H + ΔH).toEuclideanLin
      (WithLp.toLp 2 (D *ᵥ x) + WithLp.toLp 2 (D *ᵥ (xhat - x))) =
      WithLp.toLp 2 (D⁻¹ *ᵥ b) + 0 := by
    rw [add_zero]; apply WithLp.ofLp_injective 2
    have hu_sum : (WithLp.toLp 2 (D *ᵥ x) + WithLp.toLp 2 (D *ᵥ (xhat - x))).ofLp = D *ᵥ xhat := by
      ext i; simp only [WithLp.ofLp_add, Pi.add_apply, Matrix.mulVec_sub, Pi.sub_apply]; ring
    change (H + ΔH) *ᵥ (WithLp.toLp 2 (D *ᵥ x) + WithLp.toLp 2 (D *ᵥ (xhat - x))).ofLp = D⁻¹ *ᵥ b
    have hHΔH : H + ΔH = D⁻¹ * ((Lhat + ΔL₁) * (Lhatᵀ + ΔL₂)) * D⁻¹ := by
      calc H + ΔH = D⁻¹ * (A + ΔA) * D⁻¹ := by
            rw [show H = D⁻¹ * A * D⁻¹ from cholScaled_def A, show ΔH = D⁻¹ * ΔA * D⁻¹ from rfl]
            simp only [Matrix.mul_add, Matrix.add_mul]
        _ = D⁻¹ * ((Lhat + ΔL₁) * (Lhatᵀ + ΔL₂)) * D⁻¹ := by
            rw [show A + ΔA = (Lhat + ΔL₁) * (Lhatᵀ + ΔL₂) by dsimp only [ΔA]; abel]
    rw [hu_sum, hHΔH, Matrix.mulVec_mulVec]
    calc (D⁻¹ * ((Lhat + ΔL₁) * (Lhatᵀ + ΔL₂)) * D⁻¹ * D) *ᵥ xhat
        = (D⁻¹ * ((Lhat + ΔL₁) * (Lhatᵀ + ΔL₂) * (D⁻¹ * D))) *ᵥ xhat := by
          simp only [Matrix.mul_assoc]
      _ = D⁻¹ *ᵥ b := by rw [Matrix.nonsing_inv_mul D hD_det, Matrix.mul_one,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx, hy]
  have hcond'' : H.l2CondNumber * ((n : ℝ) * η_A / ‖H‖) < 1 := by
    rw [show H.l2CondNumber * ((n : ℝ) * η_A / ‖H‖) =
          (H.l2CondNumber * ((n : ℝ) * η_A)) / ‖H‖ by ring, div_lt_one hH_pos]; exact hcond
  have hΔH_mul : ‖ΔH‖ ≤ ((n : ℝ) * η_A / ‖H‖) * ‖H‖ := by
    rw [div_mul_cancel₀ _ hH_pos.ne']; exact hΔH_norm
  have hbound := rel_err_cond_bound (cholScaled_posDef hA).isUnit hH_pos hHu hrhs_ne hpert
    hΔH_mul hcond''
  have hdiv_le : (n : ℝ) * η_A / ‖H‖ ≤ (n : ℝ) * η_A :=
    (div_le_div_of_nonneg_left (by positivity) zero_lt_one
      (one_le_l2_opNorm_cholScaled hA)).trans_eq (div_one _)
  rw [← norm_toLp_sub_swap D x xhat]
  exact hbound.trans (mul_le_mul_of_nonneg_left hdiv_le
    (div_nonneg H.l2CondNumber_nonneg (by linarith)))

/-- Grade `A` forward-error solve bound (`eqn:CholBndA` forward form) via `cholScaled A`. -/
theorem chol_solve_bndA {n : ℕ} [NeZero n] {A Lhat ΔL₁ ΔL₂ : Matrix (Fin n) (Fin n) ℝ}
    {x b yhat xhat : Fin n → ℝ} (hA : A.PosDef) (hAx : A *ᵥ x = b) (hb : b ≠ 0)
    (hy : (Lhat + ΔL₁) *ᵥ yhat = b) (hx : (Lhatᵀ + ΔL₂) *ᵥ xhat = yhat)
    {γ₁ γ₂ : ℝ} (hγ₁0 : 0 ≤ γ₁) (hγ₁1 : γ₁ < 1)
    (hE : ∀ i j, |(Lhat * Lhatᵀ - A) i j| ≤ γ₁ * (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i j)
    (hΔ₁ : ∀ i j, |ΔL₁ i j| ≤ γ₂ * |Lhat i j|) (hΔ₂ : ∀ i j, |ΔL₂ i j| ≤ γ₂ * |Lhatᵀ i j|)
    (hcond : (cholScaled A).l2CondNumber *
      ((n : ℝ) * ((γ₁ + 2 * γ₂ + γ₂ ^ 2) / (1 - γ₁))) < ‖cholScaled A‖) :
    let η_A := (γ₁ + 2 * γ₂ + γ₂ ^ 2) / (1 - γ₁)
    ‖WithLp.toLp 2 (cholDiag A *ᵥ (x - xhat))‖ / ‖WithLp.toLp 2 (cholDiag A *ᵥ x)‖ ≤
      ((cholScaled A).l2CondNumber / (1 - (cholScaled A).l2CondNumber *
        ((n : ℝ) * η_A / ‖cholScaled A‖))) * ((n : ℝ) * η_A) := by
  intro η_A
  have hγ₂0 : 0 ≤ γ₂ := by
    have h00 := hE 0 0
    have hS00 : (Lhat * Lhatᵀ) 0 0 = (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) 0 0 := by
      rw [Matrix.mul_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [Matrix.entryAbs_apply, Matrix.transpose_apply, ← sq, sq_abs]
    rw [Matrix.sub_apply, ← hS00] at h00
    have hA0 : 0 < A 0 0 := hA.diag_pos
    have hle : A 0 0 ≤ (1 + γ₁) * (Lhat * Lhatᵀ) 0 0 := by linarith [(abs_le.mp h00).1]
    have hS_pos : 0 < ∑ k : Fin n, |Lhat 0 k| * |Lhat 0 k| := by
      simpa only [Matrix.mul_apply, Matrix.entryAbs_apply, Matrix.transpose_apply] using
        (show 0 < (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) 0 0 by rw [← hS00]; nlinarith)
    obtain ⟨k, hk⟩ : ∃ k : Fin n, 0 < |Lhat 0 k| * |Lhat 0 k| := by
      by_contra! hle2; linarith [Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) ↦ hle2 k]
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hΔ₁ 0 k))
      (pos_of_mul_pos_left hk (abs_nonneg _))
  have h1γ₁ : 0 < 1 - γ₁ := sub_pos.mpr hγ₁1
  obtain ⟨hEbnd, -⟩ := chol_bndA_of_entrywise_factor_bound hA hγ₁0 hγ₁1 hE
  have hdiag_S : ∀ i, (Lhat * Lhatᵀ) i i = (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i i :=
    fun i ↦ by
      rw [Matrix.mul_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [Matrix.entryAbs_apply, Matrix.transpose_apply, ← sq, sq_abs]
  have hdiag : ∀ i, (Lhat * Lhatᵀ) i i ≤ (1 / (1 - γ₁)) * A i i := fun i ↦ by
    have hi := hE i i; rw [Matrix.sub_apply, ← hdiag_S i] at hi
    calc (Lhat * Lhatᵀ) i i ≤ A i i / (1 - γ₁) :=
          (le_div_iff₀' h1γ₁).mpr (by linarith [(abs_le.mp hi).2])
      _ = (1 / (1 - γ₁)) * A i i := by ring
  have heq : γ₁ / (1 - γ₁) + (1 / (1 - γ₁)) * (2 * γ₂ + γ₂ ^ 2) = η_A := by
    dsimp only [η_A]; ring
  simpa only [heq] using chol_solve_bndA_of_diag_bound hA hAx hb hy hx (div_nonneg hγ₁0 h1γ₁.le)
    (div_nonneg zero_le_one h1γ₁.le) hγ₂0 hEbnd hdiag hΔ₁ hΔ₂ (by simpa only [heq] using hcond)

/-- Grade `C` forward-error solve bound (`eqn:CholBndC` forward form) on `A`. -/
theorem chol_solve_bndC {n : ℕ} [NeZero n] {A Lhat ΔL₁ ΔL₂ : Matrix (Fin n) (Fin n) ℝ}
    {x b yhat xhat : Fin n → ℝ} (hA : A.PosDef) (hAx : A *ᵥ x = b) (hb : b ≠ 0)
    (hy : (Lhat + ΔL₁) *ᵥ yhat = b) (hx : (Lhatᵀ + ΔL₂) *ᵥ xhat = yhat)
    {γ₁ γ₂ : ℝ} (hγ₂ : 0 ≤ γ₂) (hE : ‖Lhat * Lhatᵀ - A‖ ≤ γ₁ * ‖A‖)
    (hΔ₁ : ∀ i j, |ΔL₁ i j| ≤ γ₂ * |Lhat i j|) (hΔ₂ : ∀ i j, |ΔL₂ i j| ≤ γ₂ * |Lhatᵀ i j|)
    (hcond : A.l2CondNumber * (γ₁ + (2 * γ₂ * Real.sqrt n + γ₂ ^ 2 * n) * (1 + γ₁)) < 1) :
    let η_C := γ₁ + (2 * γ₂ * Real.sqrt n + γ₂ ^ 2 * n) * (1 + γ₁)
    ‖WithLp.toLp 2 (x - xhat)‖ / ‖WithLp.toLp 2 x‖ ≤
      (A.l2CondNumber / (1 - A.l2CondNumber * η_C)) * η_C := by
  intro η_C
  have hA_pos : 0 < ‖A‖ := by
    have h1 : 1 ≤ A.l2CondNumber := Matrix.one_le_l2CondNumber hA.isUnit
    rw [A.l2CondNumber_def] at h1
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (norm_nonneg A), zero_mul] at h1; linarith
  have hγ₁ : 0 ≤ γ₁ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hE) hA_pos
  have hLL : ‖Lhat * Lhatᵀ‖ = ‖Lhat‖ ^ 2 := by
    have h2 : Lhat * Lhatᵀ = (Lhatᵀ)ᵀ * Lhatᵀ := by rw [Matrix.transpose_transpose]
    rw [h2, Matrix.l2_opNorm_transpose_mul_self Lhatᵀ, Matrix.l2_opNorm_transpose]
  have htriL : ‖Lhat * Lhatᵀ‖ ≤ ‖Lhat * Lhatᵀ - A‖ + ‖A‖ := by
    have hsub : Lhat * Lhatᵀ = (Lhat * Lhatᵀ - A) + A := (sub_add_cancel _ _).symm
    conv_lhs => rw [hsub]
    exact norm_add_le _ _
  have hLsq : ‖Lhat‖ ^ 2 ≤ (1 + γ₁) * ‖A‖ := by linarith
  have hΔ₁_norm : ‖ΔL₁‖ ≤ γ₂ * Real.sqrt n * ‖Lhat‖ :=
    @l2_opNorm_le_of_abs_le_mul_abs n n ΔL₁ Lhat γ₂ hγ₂ hΔ₁
  have hΔ₂_norm : ‖ΔL₂‖ ≤ γ₂ * Real.sqrt n * ‖Lhat‖ := by
    have h := @l2_opNorm_le_of_abs_le_mul_abs n n ΔL₂ Lhatᵀ γ₂ hγ₂ hΔ₂
    rw [Matrix.l2_opNorm_transpose Lhat] at h; exact h
  let ΔA : Matrix (Fin n) (Fin n) ℝ := (Lhat + ΔL₁) * (Lhatᵀ + ΔL₂) - A
  have hΔA_norm : ‖ΔA‖ ≤ η_C * ‖A‖ := by
    have ht1 : ‖Lhat * ΔL₂‖ ≤ γ₂ * Real.sqrt n * (1 + γ₁) * ‖A‖ := by
      calc ‖Lhat * ΔL₂‖ ≤ ‖Lhat‖ * ‖ΔL₂‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖Lhat‖ * (γ₂ * Real.sqrt n * ‖Lhat‖) :=
            mul_le_mul_of_nonneg_left hΔ₂_norm (norm_nonneg _)
        _ = γ₂ * Real.sqrt n * ‖Lhat‖ ^ 2 := by ring
        _ ≤ γ₂ * Real.sqrt n * ((1 + γ₁) * ‖A‖) := mul_le_mul_of_nonneg_left hLsq (by positivity)
        _ = γ₂ * Real.sqrt n * (1 + γ₁) * ‖A‖ := by ring
    have ht2 : ‖ΔL₁ * Lhatᵀ‖ ≤ γ₂ * Real.sqrt n * (1 + γ₁) * ‖A‖ := by
      calc ‖ΔL₁ * Lhatᵀ‖ ≤ ‖ΔL₁‖ * ‖Lhatᵀ‖ := Matrix.l2_opNorm_mul _ _
        _ = ‖ΔL₁‖ * ‖Lhat‖ := by rw [Matrix.l2_opNorm_transpose]
        _ ≤ (γ₂ * Real.sqrt n * ‖Lhat‖) * ‖Lhat‖ :=
            mul_le_mul_of_nonneg_right hΔ₁_norm (norm_nonneg _)
        _ = γ₂ * Real.sqrt n * ‖Lhat‖ ^ 2 := by ring
        _ ≤ γ₂ * Real.sqrt n * ((1 + γ₁) * ‖A‖) := mul_le_mul_of_nonneg_left hLsq (by positivity)
        _ = γ₂ * Real.sqrt n * (1 + γ₁) * ‖A‖ := by ring
    have ht3 : ‖ΔL₁ * ΔL₂‖ ≤ γ₂ ^ 2 * n * (1 + γ₁) * ‖A‖ := by
      calc ‖ΔL₁ * ΔL₂‖ ≤ ‖ΔL₁‖ * ‖ΔL₂‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (γ₂ * Real.sqrt n * ‖Lhat‖) * (γ₂ * Real.sqrt n * ‖Lhat‖) :=
            mul_le_mul hΔ₁_norm hΔ₂_norm (norm_nonneg _) (by positivity)
        _ = γ₂ ^ 2 * (Real.sqrt n) ^ 2 * ‖Lhat‖ ^ 2 := by ring
        _ = γ₂ ^ 2 * n * ‖Lhat‖ ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
        _ ≤ γ₂ ^ 2 * n * ((1 + γ₁) * ‖A‖) := mul_le_mul_of_nonneg_left hLsq (by positivity)
        _ = γ₂ ^ 2 * n * (1 + γ₁) * ‖A‖ := by ring
    have hΔA_eq : ΔA = (Lhat * Lhatᵀ - A) + Lhat * ΔL₂ + ΔL₁ * Lhatᵀ + ΔL₁ * ΔL₂ := by
      dsimp only [ΔA]; simp only [Matrix.add_mul, Matrix.mul_add]; abel
    have htri : ‖ΔA‖ ≤ ‖Lhat * Lhatᵀ - A‖ + ‖Lhat * ΔL₂‖ + ‖ΔL₁ * Lhatᵀ‖ + ‖ΔL₁ * ΔL₂‖ := by
      rw [hΔA_eq]
      have s1 := norm_add_le ((Lhat * Lhatᵀ - A) + Lhat * ΔL₂ + ΔL₁ * Lhatᵀ) (ΔL₁ * ΔL₂)
      have s2 := norm_add_le ((Lhat * Lhatᵀ - A) + Lhat * ΔL₂) (ΔL₁ * Lhatᵀ)
      have s3 := norm_add_le (Lhat * Lhatᵀ - A) (Lhat * ΔL₂); linarith
    calc ‖ΔA‖ ≤ γ₁ * ‖A‖ + γ₂ * Real.sqrt n * (1 + γ₁) * ‖A‖ +
          γ₂ * Real.sqrt n * (1 + γ₁) * ‖A‖ + γ₂ ^ 2 * n * (1 + γ₁) * ‖A‖ := by linarith
      _ = η_C * ‖A‖ := by dsimp only [η_C]; ring
  have hAx₀ : A.toEuclideanLin (WithLp.toLp 2 x) = WithLp.toLp 2 b := by
    apply WithLp.ofLp_injective 2; exact hAx
  have hb₀ : (WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    fun h0 ↦ hb (congrArg (WithLp.ofLp (p := 2)) h0)
  have hpert : (A + ΔA).toEuclideanLin (WithLp.toLp 2 x + WithLp.toLp 2 (xhat - x)) =
      WithLp.toLp 2 b + 0 := by
    rw [add_zero]; apply WithLp.ofLp_injective 2
    have hx_sum : (WithLp.toLp 2 x + WithLp.toLp 2 (xhat - x)).ofLp = xhat := by
      ext i; simp only [WithLp.ofLp_add, Pi.add_apply, Pi.sub_apply]; ring
    change (A + ΔA) *ᵥ (WithLp.toLp 2 x + WithLp.toLp 2 (xhat - x)).ofLp = b
    rw [hx_sum, show A + ΔA = (Lhat + ΔL₁) * (Lhatᵀ + ΔL₂) by dsimp only [ΔA]; abel,
      ← Matrix.mulVec_mulVec, hx, hy]
  have hbound := rel_err_cond_bound hA.isUnit hA_pos hAx₀ hb₀ hpert hΔA_norm hcond
  have hnorm_x := norm_toLp_sub_swap (1 : Matrix (Fin n) (Fin n) ℝ) x xhat
  simp only [Matrix.one_mulVec] at hnorm_x; rwa [← hnorm_x]

/-- Unblocked Cholesky Grade `A` and Grade `C` backward error bounds when
`((n : ℝ) + 3) * u ≤ 1 / 4`. -/
theorem unblockedCholesky_bndA_bndC (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) (flSqrt : ℝ → ℝ)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    {u : ℝ} (hu : 0 ≤ u) (hnu : ((n : ℝ) + 3) * u ≤ 1 / 4)
    (hflAdd : ∀ x y, FloatingPoint.IsFloatRound u (x + y) (flAdd x y))
    (hflSub : ∀ x y, FloatingPoint.IsFloatRound u (x - y) (flSub x y))
    (hflMul : ∀ x y, FloatingPoint.IsFloatRound u (x * y) (flMul x y))
    (hflDiv : ∀ x y, y ≠ 0 → FloatingPoint.IsFloatRound u (x / y) (flDiv x y))
    (hflSqrt : ∀ x, 0 < x → FloatingPoint.IsFloatRound u (Real.sqrt x) (flSqrt x))
    (hcomp : UnblockedCholeskyCompletes flAdd flSub flMul flDiv flSqrt A) :
    let Lhat := unblockedCholesky flAdd flSub flMul flDiv flSqrt A
    let E := Lhat * Lhatᵀ - A
    (∀ i j, |E i j| ≤ 4 * ((n : ℝ) + 3) * u * Real.sqrt (A i i * A j j)) ∧
      ‖E‖ ≤ 4 * (n : ℝ) * ((n : ℝ) + 3) * u * ‖A‖ := by
  intro Lhat E
  have hE := unblockedCholesky_entrywise_error flAdd flSub flMul flDiv flSqrt A
    (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) hu (by linarith) hflAdd hflSub hflMul hflDiv
    hflSqrt hcomp
  let γ := 2 * ((n : ℝ) + 3) * u
  have hγ0 : 0 ≤ γ := by positivity
  obtain ⟨hA_bnd, -⟩ := chol_bndA_of_entrywise_factor_bound hA hγ0 (by dsimp only [γ]; linarith) hE
  have hdiv_le : γ / (1 - γ) ≤ 4 * ((n : ℝ) + 3) * u := by
    calc γ / (1 - γ) ≤ γ / (1 / 2) :=
          div_le_div_of_nonneg_left hγ0 (by norm_num) (by dsimp only [γ]; linarith)
      _ = 4 * ((n : ℝ) + 3) * u := by dsimp only [γ]; ring
  have hA_fin : ∀ i j, |E i j| ≤ 4 * ((n : ℝ) + 3) * u * Real.sqrt (A i i * A j j) := fun i j ↦
    (hA_bnd i j).trans (mul_le_mul_of_nonneg_right hdiv_le (Real.sqrt_nonneg _))
  have hC_fin : ‖E‖ ≤ 4 * (n : ℝ) * ((n : ℝ) + 3) * u * ‖A‖ := by
    linarith [chol_bndC_of_entrywise_diag_bound hA (by positivity) hA_fin,
      show (n : ℝ) * (4 * ((n : ℝ) + 3) * u) * ‖A‖ = 4 * (n : ℝ) * ((n : ℝ) + 3) * u * ‖A‖ by ring]
  exact ⟨hA_fin, hC_fin⟩

/-- **Unblocked Cholesky Grade `A` and Grade `C` accuracy theorem**: under floating-point rounding
at precision `u`, Cholesky completion, and condition-number smallness assumptions for `A` and
`H = cholScaled A`, the computed factor `Lhat` and solution `xhat` satisfy both the `"C"`-grade
and stronger `"A"`-grade backward and forward error bounds. -/
theorem theorem_one_unblockedCholesky (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) (flSqrt : ℝ → ℝ)
    {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (x b : Fin n → ℝ)
    (hAx : A *ᵥ x = b) (hb : b ≠ 0) {u : ℝ} (hu : 0 ≤ u)
    (hflAdd : ∀ a c, FloatingPoint.IsFloatRound u (a + c) (flAdd a c))
    (hflSub : ∀ a c, FloatingPoint.IsFloatRound u (a - c) (flSub a c))
    (hflMul : ∀ a c, FloatingPoint.IsFloatRound u (a * c) (flMul a c))
    (hflDiv : ∀ a c, c ≠ 0 → FloatingPoint.IsFloatRound u (a / c) (flDiv a c))
    (hflSqrt : ∀ a, 0 < a → FloatingPoint.IsFloatRound u (Real.sqrt a) (flSqrt a))
    (hcomp : UnblockedCholeskyCompletes flAdd flSub flMul flDiv flSqrt A)
    (hcondA : A.l2CondNumber * (16 * (n : ℝ) * ((n : ℝ) + 3) * u) ≤ 1 / 2)
    (hcondH : (cholScaled A).l2CondNumber * (16 * (n : ℝ) * ((n : ℝ) + 3) * u) ≤ 1 / 2) :
    let Lhat := unblockedCholesky flAdd flSub flMul flDiv flSqrt A
    let yhat := forwardSubst flAdd flSub flMul flDiv Lhat b
    let xhat := backSubst flAdd flSub flMul flDiv Lhatᵀ yhat
    let E := Lhat * Lhatᵀ - A; let D := cholDiag A; let H := cholScaled A
    ‖E‖ ≤ 4 * (n : ℝ) * ((n : ℝ) + 3) * u * ‖A‖ ∧
      ‖WithLp.toLp 2 (x - xhat)‖ / ‖WithLp.toLp 2 x‖ ≤
        32 * (n : ℝ) * ((n : ℝ) + 3) * u * A.l2CondNumber ∧
      (∀ i j, |E i j| ≤ 4 * ((n : ℝ) + 3) * u * Real.sqrt (A i i * A j j)) ∧
      ‖WithLp.toLp 2 (D *ᵥ (x - xhat))‖ / ‖WithLp.toLp 2 (D *ᵥ x)‖ ≤
        32 * (n : ℝ) * ((n : ℝ) + 3) * u * H.l2CondNumber := by
  intro Lhat yhat xhat E D H
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hkA_ge : 1 ≤ A.l2CondNumber := Matrix.one_le_l2CondNumber hA.isUnit
  have hkH_ge : 1 ≤ H.l2CondNumber := Matrix.one_le_l2CondNumber (cholScaled_posDef hA).isUnit
  have h16_le : 16 * (n : ℝ) * ((n : ℝ) + 3) * u ≤ 1 / 2 := by nlinarith
  have hnu4 : ((n : ℝ) + 3) * u ≤ 1 / 4 := by nlinarith
  have hnu2 : ((n : ℝ) + 3) * u ≤ 1 / 2 := by linarith
  have hu1 : u < 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) + 3 := by exact_mod_cast (show 3 ≤ n + 3 by omega)
    nlinarith
  obtain ⟨hE_A, hE_C⟩ := unblockedCholesky_bndA_bndC flAdd flSub flMul flDiv flSqrt A hA hu hnu4
    hflAdd hflSub hflMul hflDiv hflSqrt hcomp
  have hLtri := unblockedCholesky_isLowerTriangular flAdd flSub flMul flDiv flSqrt A
  have hLdiag : ∀ i, Lhat i i ≠ 0 := fun i ↦
    (unblockedCholesky_diag_pos flAdd flSub flMul flDiv flSqrt A hu1 hflSqrt hcomp i).ne'
  obtain ⟨ΔL₁, hsolve1, hbnd1⟩ := forwardSubst_backward_error flAdd flSub flMul flDiv Lhat b
    hLtri hLdiag hu hnu2 hflAdd hflSub hflMul hflDiv
  obtain ⟨ΔL₂, hsolve2, hbnd2⟩ := backSubst_backward_error flAdd flSub flMul flDiv Lhatᵀ yhat
    (fun i j hij ↦ hLtri hij) hLdiag hu hnu2 hflAdd hflSub hflMul hflDiv
  let γ₁ := 2 * ((n : ℝ) + 3) * u; let γ₂ := 2 * ((n : ℝ) + 2) * u
  have hγ₁0 : 0 ≤ γ₁ := by dsimp only [γ₁]; positivity
  have hγ₂0 : 0 ≤ γ₂ := by dsimp only [γ₂]; positivity
  have hγ₁12 : γ₁ ≤ 1 / 2 := by dsimp only [γ₁]; linarith
  have hγ₂_le : γ₂ ≤ γ₁ := by dsimp only [γ₁, γ₂]; linarith
  have hηA_le : (γ₁ + 2 * γ₂ + γ₂ ^ 2) / (1 - γ₁) ≤ 16 * ((n : ℝ) + 3) * u := by
    have hnum : γ₁ + 2 * γ₂ + γ₂ ^ 2 ≤ 4 * γ₁ := by nlinarith
    calc (γ₁ + 2 * γ₂ + γ₂ ^ 2) / (1 - γ₁) ≤ (4 * γ₁) / (1 / 2) :=
          div_le_div₀ (by positivity) hnum (by norm_num) (by linarith)
      _ = 16 * ((n : ℝ) + 3) * u := by dsimp only [γ₁]; ring
  have hnηA_le : (n : ℝ) * ((γ₁ + 2 * γ₂ + γ₂ ^ 2) / (1 - γ₁)) ≤
      16 * (n : ℝ) * ((n : ℝ) + 3) * u :=
    (mul_le_mul_of_nonneg_left hηA_le (by positivity)).trans_eq (by ring)
  have hH_ge1 : 1 ≤ ‖H‖ := one_le_l2_opNorm_cholScaled hA
  have hcondH_lt : H.l2CondNumber * ((n : ℝ) * ((γ₁ + 2 * γ₂ + γ₂ ^ 2) / (1 - γ₁))) < ‖H‖ :=
    ((mul_le_mul_of_nonneg_left hnηA_le H.l2CondNumber_nonneg).trans hcondH).trans_lt (by linarith)
  have hE_raw := unblockedCholesky_entrywise_error flAdd flSub flMul flDiv flSqrt A
    (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) hu hnu2 hflAdd hflSub hflMul hflDiv hflSqrt
    hcomp
  have hfwdA_raw := chol_solve_bndA hA hAx hb hsolve1 hsolve2 hγ₁0 (by linarith) hE_raw
    hbnd1 hbnd2 hcondH_lt
  have hdiv_le_B : (n : ℝ) * ((γ₁ + 2 * γ₂ + γ₂ ^ 2) / (1 - γ₁)) / ‖H‖ ≤
      16 * (n : ℝ) * ((n : ℝ) + 3) * u :=
    (div_le_div₀ (by positivity) hnηA_le zero_lt_one hH_ge1).trans (by rw [div_one])
  have hnηA_nn : 0 ≤ (n : ℝ) * ((γ₁ + 2 * γ₂ + γ₂ ^ 2) / (1 - γ₁)) :=
    mul_nonneg (Nat.cast_nonneg n)
      (div_nonneg (add_nonneg (add_nonneg hγ₁0 (mul_nonneg zero_le_two hγ₂0)) (sq_nonneg γ₂))
        (by linarith))
  have hfwdA : ‖WithLp.toLp 2 (D *ᵥ (x - xhat))‖ / ‖WithLp.toLp 2 (D *ᵥ x)‖ ≤
      32 * (n : ℝ) * ((n : ℝ) + 3) * u * H.l2CondNumber := by
    have hden : (1 / 2 : ℝ) ≤
        1 - H.l2CondNumber * ((n : ℝ) * ((γ₁ + 2 * γ₂ + γ₂ ^ 2) / (1 - γ₁)) / ‖H‖) := by
      have := mul_le_mul_of_nonneg_left hdiv_le_B H.l2CondNumber_nonneg; linarith
    have hfac : H.l2CondNumber /
        (1 - H.l2CondNumber * ((n : ℝ) * ((γ₁ + 2 * γ₂ + γ₂ ^ 2) / (1 - γ₁)) / ‖H‖)) *
        ((n : ℝ) * ((γ₁ + 2 * γ₂ + γ₂ ^ 2) / (1 - γ₁))) ≤
        2 * (16 * (n : ℝ) * ((n : ℝ) + 3) * u) * H.l2CondNumber := by
      calc _ ≤ (2 * H.l2CondNumber) * (16 * (n : ℝ) * ((n : ℝ) + 3) * u) :=
            mul_le_mul ((div_le_div_of_nonneg_left H.l2CondNumber_nonneg (by norm_num)
              hden).trans_eq (by ring)) hnηA_le hnηA_nn (by positivity)
        _ = _ := by ring
    exact hfwdA_raw.trans (hfac.trans_eq (by ring))
  let γ₁' := 4 * (n : ℝ) * ((n : ℝ) + 3) * u
  let η_C := γ₁' + (2 * γ₂ * Real.sqrt n + γ₂ ^ 2 * n) * (1 + γ₁')
  have hηC_le : η_C ≤ 16 * (n : ℝ) * ((n : ℝ) + 3) * u := by
    have hsqrt_le : Real.sqrt n ≤ (n : ℝ) :=
      (Real.sqrt_le_sqrt (by nlinarith : (n : ℝ) ≤ (n : ℝ) ^ 2)).trans_eq
        (Real.sqrt_sq (Nat.cast_nonneg n))
    have hγ₁'_le1 : γ₁' ≤ 1 := by dsimp only [γ₁']; linarith
    have hγ₂n_le1 : γ₂ * (n : ℝ) ≤ 1 := by
      have : γ₂ * (n : ℝ) ≤ 2 * (n : ℝ) * ((n : ℝ) + 3) * u := by dsimp only [γ₂]; nlinarith
      linarith
    have h1 : 2 * γ₂ * Real.sqrt n ≤ 4 * (n : ℝ) * ((n : ℝ) + 3) * u := by
      have : 2 * γ₂ * Real.sqrt n ≤ 2 * γ₂ * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      dsimp only [γ₂] at this ⊢; nlinarith
    have h2 : γ₂ ^ 2 * (n : ℝ) ≤ 2 * (n : ℝ) * ((n : ℝ) + 3) * u :=
      ((mul_le_mul_of_nonneg_right hγ₂n_le1 hγ₂0).trans_eq' (by ring)).trans
        (by dsimp only [γ₂]; nlinarith)
    have hprod : (2 * γ₂ * Real.sqrt n + γ₂ ^ 2 * (n : ℝ)) * (1 + γ₁') ≤
        (6 * (n : ℝ) * ((n : ℝ) + 3) * u) * 2 :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    dsimp only [η_C, γ₁'] at hprod ⊢; linarith
  have hcondC_lt : A.l2CondNumber * η_C < 1 :=
    (mul_le_mul_of_nonneg_left hηC_le A.l2CondNumber_nonneg).trans_lt (by linarith)
  have hηC_nn : 0 ≤ η_C := by dsimp only [η_C, γ₁']; positivity
  have hfwdC_step := (chol_solve_bndC hA hAx hb hsolve1 hsolve2 hγ₂0 hE_C hbnd1 hbnd2 hcondC_lt)
    |>.trans (div_one_sub_mul_le_two_mul A.l2CondNumber_nonneg hηC_nn hηC_le hcondA)
  have hfwdC : ‖WithLp.toLp 2 (x - xhat)‖ / ‖WithLp.toLp 2 x‖ ≤
      32 * (n : ℝ) * ((n : ℝ) + 3) * u * A.l2CondNumber := hfwdC_step.trans_eq (by ring)
  exact ⟨hE_C, hfwdC, hE_A, hfwdA⟩

end CholeskyBounds

/-! ### Diagonal Scaling C-to-A Upgrade and Non-Vacuity Witness -/

section UpgradeAndWitness

/-- **Diagonal scaling upgrade from Grade `C` to Grade `A` Cholesky**: factoring and solving the
equilibrated system `A' * x' = b'` (`A' = cholScaled A`, `b' = (cholDiag A)⁻¹ *ᵥ b`) with a
Grade `C` solver and reconstructing `Lhat = cholDiag A * Lhat'` and `xhat = (cholDiag A)⁻¹ *ᵥ xhat'`
attains both Grade `A` bounds on `(A, b)`. -/
theorem cholScaled_gradeC_upgrades_to_gradeA {n : ℕ} {A Lhat' : Matrix (Fin n) (Fin n) ℝ}
    {x xhat' : Fin n → ℝ} (hA : A.PosDef)
    {c₁ c₂ eps : ℝ} (hc₁ : 0 ≤ c₁) (heps : 0 ≤ eps)
    (hE' : ‖Lhat' * Lhat'ᵀ - cholScaled A‖ ≤ c₁ * eps * ‖cholScaled A‖)
    (hx' : ‖WithLp.toLp 2 (cholDiag A *ᵥ x - xhat')‖ / ‖WithLp.toLp 2 (cholDiag A *ᵥ x)‖ ≤
      c₂ * eps * (cholScaled A).l2CondNumber) :
    let D := cholDiag A; let Lhat := D * Lhat'; let xhat := D⁻¹ *ᵥ xhat'
    (∀ i j, |(Lhat * Lhatᵀ - A) i j| ≤ c₁ * (n : ℝ) * eps * Real.sqrt (A i i * A j j)) ∧
      ‖WithLp.toLp 2 (D *ᵥ (x - xhat))‖ / ‖WithLp.toLp 2 (D *ᵥ x)‖ ≤
        c₂ * eps * (cholScaled A).l2CondNumber := by
  intro D Lhat xhat
  have hD_det : IsUnit D.det := D.isUnit_iff_isUnit_det.mp (isUnit_cholDiag hA)
  refine ⟨fun i j ↦ ?_, ?_⟩
  · have hE_eq : Lhat * Lhatᵀ - A = D * (Lhat' * Lhat'ᵀ - cholScaled A) * D := by
      have hDT : Dᵀ = D := (cholDiag_isSymm A).eq
      calc D * Lhat' * (D * Lhat')ᵀ - A
          = D * Lhat' * (Lhat'ᵀ * Dᵀ) - D * cholScaled A * D := by
            rw [Matrix.transpose_mul, cholDiag_mul_cholScaled_mul_cholDiag hA]
        _ = D * (Lhat' * Lhat'ᵀ - cholScaled A) * D := by
            rw [hDT, Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
    have hE_entry : (Lhat * Lhatᵀ - A) i j =
        Real.sqrt (A i i) * (Lhat' * Lhat'ᵀ - cholScaled A) i j * Real.sqrt (A j j) := by
      rw [hE_eq]; dsimp only [D]
      rw [Matrix.mul_assoc, cholDiag_def, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
    have hE'_entry : |(Lhat' * Lhat'ᵀ - cholScaled A) i j| ≤ c₁ * (n : ℝ) * eps :=
      (abs_apply_le_l2_opNorm _ i j).trans (hE'.trans
        ((mul_le_mul_of_nonneg_left (l2_opNorm_cholScaled_le hA) (mul_nonneg hc₁ heps)).trans_eq
          (by ring)))
    rw [hE_entry, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (A i i) * |(Lhat' * Lhat'ᵀ - cholScaled A) i j| * Real.sqrt (A j j)
        = |(Lhat' * Lhat'ᵀ - cholScaled A) i j| * (Real.sqrt (A i i) * Real.sqrt (A j j)) := by ring
      _ ≤ (c₁ * (n : ℝ) * eps) * (Real.sqrt (A i i) * Real.sqrt (A j j)) :=
          mul_le_mul_of_nonneg_right hE'_entry
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = c₁ * (n : ℝ) * eps * Real.sqrt (A i i * A j j) := by rw [Real.sqrt_mul (hA.diag_pos).le]
  · have hx_sub : D *ᵥ (x - xhat) = D *ᵥ x - xhat' := by
      rw [Matrix.mulVec_sub]; congr 1; dsimp only [xhat]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv D hD_det, Matrix.one_mulVec]
    simpa only [hx_sub] using hx'

/-- Upper triangular factor `B = ![![1, 1/2], ![0, 1]]` for the `Fin 2` Cholesky witness. -/
noncomputable def fin2WitnessB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1 / 2], ![0, 1]]
theorem fin2WitnessB_def : fin2WitnessB = Matrix.of ![![1, 1 / 2], ![0, 1]] := by rfl
@[simp, grind =] theorem fin2WitnessB_apply (i j : Fin 2) :
    fin2WitnessB i j = ![![(1 : ℝ), 1 / 2], ![0, 1]] i j := by rfl

/-- Diagonal scaling matrix `diag(2^20, 1)` for the `Fin 2` Cholesky witness. -/
noncomputable def fin2WitnessDhat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![((2 : ℝ) ^ (20 : ℤ)), 1]
theorem fin2WitnessDhat_def : fin2WitnessDhat = Matrix.diagonal ![((2 : ℝ) ^ (20 : ℤ)), 1] := by
  rfl
@[simp, grind =] theorem fin2WitnessDhat_apply (i j : Fin 2) :
    fin2WitnessDhat i j = if i = j then ![((2 : ℝ) ^ (20 : ℤ)), 1] i else 0 := by
  simp [fin2WitnessDhat_def, Matrix.diagonal_apply]

/-- Non-diagonal ill-conditioned SPD matrix `A = Dhat * (Bᵀ * B) * Dhat` on `Fin 2`. -/
noncomputable def fin2WitnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  fin2WitnessDhat * (fin2WitnessBᵀ * fin2WitnessB) * fin2WitnessDhat
theorem fin2WitnessA_def :
    fin2WitnessA = fin2WitnessDhat * (fin2WitnessBᵀ * fin2WitnessB) * fin2WitnessDhat := by rfl

/-- Right-hand side `![1, 1]` for the `Fin 2` Cholesky witness. -/
def fin2WitnessRhs : Fin 2 → ℝ := ![1, 1]
theorem fin2WitnessRhs_def : fin2WitnessRhs = ![1, 1] := by rfl

/-- Joint intended-domain non-vacuity witness on `Fin 2`: `fin2WitnessA` is non-diagonal positive
definite, has `(cholScaled A).l2CondNumber ≤ 5` while `2 ^ 40 ≤ A.l2CondNumber`, completes
under IEEE-754 binary64 `rnBinade 53` unblocked Cholesky, and satisfies all hypotheses of
`theorem_one_unblockedCholesky`. -/
theorem exists_fin2_nonDiag_spd_theorem1_witness :
    let A := fin2WitnessA; let b := fin2WitnessRhs; let u := FloatingPoint.binary64UnitRoundoff
    let flAdd := fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a + c)
    let flSub := fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a - c)
    let flMul := fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a * c)
    let flDiv := fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a / c)
    let flSqrt := fun a ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (Real.sqrt a)
    A.PosDef ∧ ∃ x : Fin 2 → ℝ,
      A 0 1 ≠ 0 ∧ (cholScaled A).l2CondNumber ≤ 5 ∧ (2 : ℝ) ^ (40 : ℕ) ≤ A.l2CondNumber ∧
      A *ᵥ x = b ∧ b ≠ 0 ∧ 0 ≤ u ∧ UnblockedCholeskyCompletes flAdd flSub flMul flDiv flSqrt A ∧
      A.l2CondNumber * (16 * (2 : ℝ) * ((2 : ℝ) + 3) * u) ≤ 1 / 2 ∧
      (cholScaled A).l2CondNumber * (16 * (2 : ℝ) * ((2 : ℝ) + 3) * u) ≤ 1 / 2 := by
  intro A b u flAdd flSub flMul flDiv flSqrt
  have hBB_pd : (fin2WitnessBᵀ * fin2WitnessB).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_transpose_mul_self _)) fun x hx ↦ ?_
    have hexp : star x ⬝ᵥ ((fin2WitnessBᵀ * fin2WitnessB) *ᵥ x) =
        (x 0 + (1 / 2) * x 1) ^ 2 + x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, fin2WitnessB_def,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    rw [hexp]; by_contra! hle; apply hx
    have hx1 : x 1 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0 + (1 / 2) * x 1), sq_nonneg (x 1)])
    have hx0 : x 0 = 0 := by
      have h0 : x 0 + (1 / 2) * x 1 = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0 + (1 / 2) * x 1), sq_nonneg (x 1)])
      linarith
    ext i; fin_cases i <;> first | exact hx0 | exact hx1
  have hD_unit : IsUnit fin2WitnessDhat := by
    refine ⟨⟨fin2WitnessDhat, Matrix.diagonal ![((2 : ℝ) ^ (-20 : ℤ)), 1], ?_, ?_⟩, rfl⟩
    all_goals
      rw [fin2WitnessDhat_def, Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Fin 2 ↦ ![((2 : ℝ) ^ (20 : ℤ)), 1] i *
          ![((2 : ℝ) ^ (-20 : ℤ)), 1] i) = 1 := by funext i; fin_cases i <;> norm_num
      have h2 : (fun i : Fin 2 ↦ ![((2 : ℝ) ^ (-20 : ℤ)), 1] i *
          ![((2 : ℝ) ^ (20 : ℤ)), 1] i) = 1 := by funext i; fin_cases i <;> norm_num
      first | (rw [h1]; rfl) | (rw [h2]; rfl)
  have hA_pd : A.PosDef := by
    have hinj := Matrix.vecMul_injective_iff_isUnit.mpr hD_unit
    have hDT : fin2WitnessDhatᴴ = fin2WitnessDhat := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, fin2WitnessDhat_def,
        Matrix.diagonal_transpose]
    have hpd := hBB_pd.mul_mul_conjTranspose_same hinj
    rwa [hDT, ← fin2WitnessA_def] at hpd
  have hA00 : A 0 0 = (2 : ℝ) ^ (40 : ℤ) := by
    simp [A, fin2WitnessA_def, fin2WitnessDhat_def, fin2WitnessB_def, Matrix.mul_apply,
      Fin.sum_univ_two]; norm_num
  have hA01 : A 0 1 = (2 : ℝ) ^ (19 : ℤ) := by
    simp [A, fin2WitnessA_def, fin2WitnessDhat_def, fin2WitnessB_def, Matrix.mul_apply,
      Fin.sum_univ_two]; norm_num
  have hA10 : A 1 0 = (2 : ℝ) ^ (19 : ℤ) := by
    simp [A, fin2WitnessA_def, fin2WitnessDhat_def, fin2WitnessB_def, Matrix.mul_apply,
      Fin.sum_univ_two]; norm_num
  have hA11 : A 1 1 = 5 / 4 := by
    simp [A, fin2WitnessA_def, fin2WitnessDhat_def, fin2WitnessB_def, Matrix.mul_apply,
      Fin.sum_univ_two]; norm_num
  have hrt4 : Real.sqrt (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 2 := by
    rw [show (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hH_le5 : (cholScaled A).l2CondNumber ≤ 5 := by
    let H := cholScaled A; let c : ℝ := 1 / Real.sqrt 5
    have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
    have hc_sq : c ^ 2 = 1 / 5 := by
      dsimp only [c]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hH00 : H 0 0 = 1 := cholScaled_diag_eq_one hA_pd 0
    have hH11 : H 1 1 = 1 := cholScaled_diag_eq_one hA_pd 1
    have hsqrt40 : Real.sqrt (A 0 0) = (2 : ℝ) ^ (20 : ℤ) := by
      rw [hA00, show (2 : ℝ) ^ (40 : ℤ) = ((2 : ℝ) ^ (20 : ℤ)) ^ 2 by norm_num,
        Real.sqrt_sq (by positivity)]
    have hsqrt54 : Real.sqrt (A 1 1) = Real.sqrt 5 / 2 := by
      rw [hA11, show (5 : ℝ) / 4 = 5 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hH01 : H 0 1 = c := by
      rw [show H = cholScaled A from rfl, cholScaled_apply hA_pd, hA01, hsqrt40, hsqrt54]
      dsimp only [c]; have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h5]
    have hH10 : H 1 0 = c := by
      have hsym := congrFun (congrFun (cholScaled_posDef hA_pd).isHermitian.eq 1) 0
      simp only [Matrix.conjTranspose_apply, star_trivial] at hsym; exact hsym.symm.trans hH01
    let Hinv : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![5 / 4, -(5 / 4) * c], ![-(5 / 4) * c, 5 / 4]]
    have hH_inv : H⁻¹ = Hinv := by
      refine Matrix.inv_eq_right_inv ?_
      have h00 : (H * Hinv) 0 0 = 1 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two, hH00, hH01]; simp [Hinv]; ring_nf; linarith [hc_sq]
      have h01 : (H * Hinv) 0 1 = 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two, hH00, hH01]; simp [Hinv]; ring
      have h10 : (H * Hinv) 1 0 = 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two, hH10, hH11]; simp [Hinv]; ring
      have h11 : (H * Hinv) 1 1 = 1 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two, hH10, hH11]; simp [Hinv]; ring_nf; linarith [hc_sq]
      ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.one_apply]
      · exact h00
      · exact h01
      · exact h10
      · exact h11
    have hmax_Hinv : Matrix.maxNorm H⁻¹ ≤ 5 / 4 := by
      rw [hH_inv]; refine (Matrix.maxNorm_le_iff (by norm_num)).mpr fun i j ↦ ?_
      have b00 : |Hinv 0 0| ≤ 5 / 4 := by simp [Hinv]; norm_num
      have b01 : |Hinv 0 1| ≤ 5 / 4 := by
        simp [Hinv, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4), abs_of_nonneg hc_nn]
        nlinarith [hc_sq]
      fin_cases i <;> fin_cases j <;> first | exact b00 | exact b01
    have hnorm_Hinv : ‖H⁻¹‖ ≤ 5 / 2 :=
      (l2_opNorm_le_sqrt_mul_maxNorm H⁻¹).trans (by rw [hrt4]; nlinarith [hmax_Hinv])
    rw [H.l2CondNumber_def]
    exact (mul_le_mul (l2_opNorm_cholScaled_le hA_pd) hnorm_Hinv (norm_nonneg _)
      (by norm_num)).trans (by norm_num)
  let Ainv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(5 / 4) * (2 : ℝ) ^ (-40 : ℤ), -(1 / 2) * (2 : ℝ) ^ (-20 : ℤ)],
      ![-(1 / 2) * (2 : ℝ) ^ (-20 : ℤ), 1]]
  have hA_inv : A⁻¹ = Ainv := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Ainv, hA00, hA01, hA10, hA11] <;> norm_num
  have hA_norm_ge : (2 : ℝ) ^ (40 : ℕ) ≤ ‖A‖ := by
    have h00 := abs_apply_le_l2_opNorm A 0 0
    rw [hA00, abs_of_pos (by positivity),
      show (2 : ℝ) ^ (40 : ℤ) = (2 : ℝ) ^ (40 : ℕ) by norm_num] at h00; exact h00
  have hAinv_norm_ge : 1 ≤ ‖A⁻¹‖ := by
    calc (1 : ℝ) = |A⁻¹ 1 1| := by rw [hA_inv]; simp [Ainv]
      _ ≤ ‖A⁻¹‖ := abs_apply_le_l2_opNorm A⁻¹ 1 1
  have hcondA_ge : (2 : ℝ) ^ (40 : ℕ) ≤ A.l2CondNumber := by
    rw [A.l2CondNumber_def, ← mul_one ((2 : ℝ) ^ (40 : ℕ))]
    exact mul_le_mul hA_norm_ge hAinv_norm_ge zero_le_one (by positivity)
  have hmax_A : Matrix.maxNorm A ≤ (2 : ℝ) ^ (40 : ℕ) := by
    refine (Matrix.maxNorm_le_iff (by positivity)).mpr fun i j ↦ ?_
    have b00 : |A 0 0| ≤ (2 : ℝ) ^ (40 : ℕ) := by rw [hA00, abs_of_pos (by positivity)]; norm_num
    have b01 : |A 0 1| ≤ (2 : ℝ) ^ (40 : ℕ) := by rw [hA01, abs_of_pos (by positivity)]; norm_num
    have b10 : |A 1 0| ≤ (2 : ℝ) ^ (40 : ℕ) := by rw [hA10, abs_of_pos (by positivity)]; norm_num
    have b11 : |A 1 1| ≤ (2 : ℝ) ^ (40 : ℕ) := by rw [hA11]; norm_num
    fin_cases i <;> fin_cases j <;> first | exact b00 | exact b01 | exact b10 | exact b11
  have hmax_Ainv : Matrix.maxNorm A⁻¹ ≤ 1 := by
    rw [hA_inv]; refine (Matrix.maxNorm_le_iff zero_le_one).mpr fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [Ainv] <;> norm_num
  have hcondA_le : A.l2CondNumber ≤ (2 : ℝ) ^ (42 : ℕ) := by
    have hA_le : ‖A‖ ≤ 2 * (2 : ℝ) ^ (40 : ℕ) :=
      (l2_opNorm_le_sqrt_mul_maxNorm A).trans (by rw [hrt4]; nlinarith [hmax_A])
    have hAinv_le : ‖A⁻¹‖ ≤ 2 :=
      (l2_opNorm_le_sqrt_mul_maxNorm A⁻¹).trans (by rw [hrt4]; nlinarith [hmax_Ainv])
    rw [A.l2CondNumber_def]
    exact (mul_le_mul hA_le hAinv_le (norm_nonneg _) (by positivity)).trans (by norm_num)
  have hu_eq : u = (2 : ℝ) ^ (-53 : ℤ) := FloatingPoint.binary64UnitRoundoff_eq
  have hcomp : UnblockedCholeskyCompletes flAdd flSub flMul flDiv flSqrt A := by
    have hp : 1 ≤ FloatingPoint.binary64Precision := by
      rw [FloatingPoint.binary64Precision_def]; norm_num
    have hrad0 : cholStepRadicand flAdd flSub flMul flDiv flSqrt A 0 = (2 : ℝ) ^ (40 : ℤ) := by
      rw [cholStepRadicand_def]; dsimp only [flSub]
      have hdot0 : flDotFin flAdd flMul (fun k : Fin (0 : Fin 2).val ↦
            unblockedCholesky flAdd flSub flMul flDiv flSqrt A 0
              ⟨k.val, lt_trans k.isLt (0 : Fin 2).isLt⟩)
          (fun k : Fin (0 : Fin 2).val ↦
            unblockedCholesky flAdd flSub flMul flDiv flSqrt A 0
              ⟨k.val, lt_trans k.isLt (0 : Fin 2).isLt⟩) = 0 := flDotFin_zero _ _ _ _
      rw [hdot0, sub_zero, hA00]; exact FloatingPoint.rnBinade_zpow_two hp 40
    have hL00 : unblockedCholesky flAdd flSub flMul flDiv flSqrt A 0 0 = (2 : ℝ) ^ (20 : ℤ) := by
      rw [unblockedCholesky_apply_diag, hrad0]; dsimp only [flSqrt]
      rw [show Real.sqrt ((2 : ℝ) ^ (40 : ℤ)) = (2 : ℝ) ^ (20 : ℤ) by
        rw [show (2 : ℝ) ^ (40 : ℤ) = ((2 : ℝ) ^ (20 : ℤ)) ^ 2 by norm_num,
          Real.sqrt_sq (by positivity)]]
      exact FloatingPoint.rnBinade_zpow_two hp 20
    have hL10 : unblockedCholesky flAdd flSub flMul flDiv flSqrt A 1 0 = (2 : ℝ) ^ (-1 : ℤ) := by
      rw [unblockedCholesky_apply_lt flAdd flSub flMul flDiv flSqrt A (by decide : (0 : Fin 2) < 1)]
      have hdot0 : flDotFin flAdd flMul
          (fun k : Fin (0 : Fin 2).val ↦ unblockedCholesky flAdd flSub flMul flDiv flSqrt A 1
            ⟨k.val, lt_trans k.isLt (by decide)⟩)
          (fun k : Fin (0 : Fin 2).val ↦ unblockedCholesky flAdd flSub flMul flDiv flSqrt A 0
            ⟨k.val, lt_trans k.isLt (by decide)⟩) = 0 := flDotFin_zero _ _ _ _
      dsimp only [flDiv, flSub]
      rw [hdot0, sub_zero, hA10, hL00, FloatingPoint.rnBinade_zpow_two hp 19,
        show (2 : ℝ) ^ (19 : ℤ) / (2 : ℝ) ^ (20 : ℤ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num]
      exact FloatingPoint.rnBinade_zpow_two hp (-1)
    have hrad1 : cholStepRadicand flAdd flSub flMul flDiv flSqrt A 1 = 1 := by
      rw [cholStepRadicand_def]; dsimp only [flSub, flMul]
      have hdot1 : flDotFin flAdd
          (fun a c ↦ FloatingPoint.rnBinade FloatingPoint.binary64Precision (a * c))
          (fun k : Fin (1 : Fin 2).val ↦
            unblockedCholesky flAdd flSub flMul flDiv flSqrt A 1
              ⟨k.val, lt_trans k.isLt (1 : Fin 2).isLt⟩)
          (fun k : Fin (1 : Fin 2).val ↦
            unblockedCholesky flAdd flSub flMul flDiv flSqrt A 1
              ⟨k.val, lt_trans k.isLt (1 : Fin 2).isLt⟩) =
          FloatingPoint.rnBinade FloatingPoint.binary64Precision
            (unblockedCholesky flAdd flSub flMul flDiv flSqrt A 1 0 *
              unblockedCholesky flAdd flSub flMul flDiv flSqrt A 1 0) := by
        rw [flDotFin_one]; rfl
      rw [hdot1, hL10, hA11,
        show (2 : ℝ) ^ (-1 : ℤ) * (2 : ℝ) ^ (-1 : ℤ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num,
        FloatingPoint.rnBinade_zpow_two hp (-2),
        show (5 : ℝ) / 4 - (2 : ℝ) ^ (-2 : ℤ) = 1 by norm_num]
      exact FloatingPoint.rnBinade_one hp
    have hpos0 : 0 < cholStepRadicand flAdd flSub flMul flDiv flSqrt A 0 := by
      rw [hrad0]; positivity
    have hpos1 : 0 < cholStepRadicand flAdd flSub flMul flDiv flSqrt A 1 := by
      rw [hrad1]; norm_num
    rw [unblockedCholeskyCompletes_iff]; intro i; fin_cases i <;> first | exact hpos0 | exact hpos1
  have hAx_sol : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA_pd.isUnit
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdetA, Matrix.one_mulVec]
  refine ⟨hA_pd, A⁻¹ *ᵥ b, by rw [hA01]; positivity, hH_le5, hcondA_ge, hAx_sol,
    fun h0 ↦ by have h0' := congr_fun h0 0; simp [b, fin2WitnessRhs_def] at h0',
    by rw [hu_eq]; positivity, hcomp, ?_, ?_⟩
  · calc A.l2CondNumber * (16 * (2 : ℝ) * ((2 : ℝ) + 3) * u)
        ≤ (2 : ℝ) ^ (42 : ℕ) * (16 * (2 : ℝ) * ((2 : ℝ) + 3) * (2 : ℝ) ^ (-53 : ℤ)) := by
          rw [← hu_eq]; exact mul_le_mul_of_nonneg_right hcondA_le (by positivity)
      _ ≤ 1 / 2 := by norm_num
  · calc (cholScaled A).l2CondNumber * (16 * (2 : ℝ) * ((2 : ℝ) + 3) * u)
        ≤ 5 * (16 * (2 : ℝ) * ((2 : ℝ) + 3) * (2 : ℝ) ^ (-53 : ℤ)) := by
          rw [← hu_eq]; exact mul_le_mul_of_nonneg_right hH_le5 (by positivity)
      _ ≤ 1 / 2 := by norm_num

end UpgradeAndWitness

end Papers.arxiv_2609_12307
