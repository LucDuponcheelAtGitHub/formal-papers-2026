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

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LU Column Scaling Invariance, Cholesky Equilibration, and Van der Sluis's Theorem

Formalization of Sections 8.0 and 8.1 of Demmel et al., "How to grade the accuracy of the BLAS"
(`arXiv:2609.12307v1`), proved under standard Lean axioms.

## Main declarations

- **Euclidean operator norm and gamma helpers**: `abs_apply_le_l2_opNorm`, `maxNorm_le_l2_opNorm`,
  `l2_opNorm_le_sqrt_mul_maxNorm`, `l2_opNorm_le_of_abs_le_mul_abs`,
  `one_add_pow_sub_one_le_two_mul`, `one_sub_mul_le_one_sub_pow`, `inv_one_sub_pow_sub_one_le`.
- **LU column scaling invariance**: `pow2Diag`, `isUnit_pow2Diag`, `lu_column_scaling_eq`,
  `mul_diagonal_mulVec_iff`, `inv_mul_diagonal_mulVec`, `rnBinade_add_mul_zpow_two`,
  `rnBinade_sub_mul_zpow_two`, `rnBinade_mul_right_zpow_two`, `rnBinade_div_left_zpow_two`,
  `rnBinade_div_right_zpow_two`, `rnBinade_div_both_zpow_two`,
  `isFloatRound_mul_zpow_two_iff`, and `lu_column_scaling_isFloatRound`.
- **Cholesky equilibration and Van der Sluis's theorem**: `cholDiag`, `cholScaled`,
  `cholDiag_mul_cholScaled_mul_cholDiag`, `cholScaled_posDef`, `cholScaled_diag_eq_one`,
  `abs_cholScaled_apply_le_one`, `one_le_l2_opNorm_cholScaled`, `l2_opNorm_cholScaled_le`, and
  `l2CondNumber_cholScaled_le`.

## Source correspondence

- `main_v3_long-version.tex` (`arXiv:2609.12307v1`), Section 8
  (`\label{sec:LUQRChol}`), lines 2524–2545 and 2604–2613: LU column scaling invariance,
  `D H D` Cholesky equilibration, and Van der Sluis's theorem.

-/

public section

namespace Papers.arxiv_2609_12307

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### Shared Euclidean Operator Norm and Gamma Product Helpers -/

section NormAndGammaHelpers

/-- Every entry of a real matrix is bounded in absolute value by its `ℓ₂` operator norm. -/
theorem abs_apply_le_l2_opNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    |M i j| ≤ ‖M‖ := by
  let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have he : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Finset.sum_eq_single j (fun k _ hk ↦ by simp [e, hk])
      (fun h ↦ absurd (Finset.mem_univ j) h)]; simp [e]
  have hact : (M.toEuclideanLin e).ofLp i = M i j := by
    change (M *ᵥ Pi.single j (1 : ℝ)) i = M i j; simp [Matrix.mulVec_single]
  have h1 : |M i j| ≤ ‖M.toEuclideanLin e‖ := by
    rw [← Real.norm_eq_abs, ← hact]; exact PiLp.norm_apply_le (M.toEuclideanLin e) i
  exact h1.trans (by simpa [he] using Matrix.norm_toEuclideanLin_le M e)

/-- The entrywise max norm of a real matrix is bounded by its `ℓ₂` operator norm. -/
theorem maxNorm_le_l2_opNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.maxNorm M ≤ ‖M‖ := (Matrix.maxNorm_le_iff (norm_nonneg M)).mpr (abs_apply_le_l2_opNorm M)

/-- The `ℓ₂` operator norm of an `m × n` real matrix is at most `√(m * n) * maxNorm M`. -/
theorem l2_opNorm_le_sqrt_mul_maxNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ≤ Real.sqrt (m * n : ℝ) * Matrix.maxNorm M := by
  have hf := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul M).1
  have hsum : ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ 2 ≤ (m * n : ℝ) * Matrix.maxNorm M ^ 2 := by
    calc ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ 2
        ≤ ∑ _i : Fin m, ∑ _j : Fin n, Matrix.maxNorm M ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (Matrix.abs_apply_le_maxNorm M i j) 2
      _ = (m * n : ℝ) * Matrix.maxNorm M ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact hf.trans ((Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Matrix.maxNorm_nonneg M)]))

/-- Entrywise domination `|Δ i j| ≤ c * |M i j|` implies `‖Δ‖ ≤ c * √n * ‖M‖`. -/
theorem l2_opNorm_le_of_abs_le_mul_abs {m n : ℕ} {Δ M : Matrix (Fin m) (Fin n) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hΔ : ∀ i j, |Δ i j| ≤ c * |M i j|) : ‖Δ‖ ≤ c * Real.sqrt (n : ℝ) * ‖M‖ := by
  have h1 := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul Δ).1
  have h2 := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul M).2
  have hsum : ∑ i : Fin m, ∑ j : Fin n, ‖Δ i j‖ ^ 2 ≤
      c ^ 2 * ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hΔ i j) 2
  have hsqrt : Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ‖Δ i j‖ ^ 2) ≤
      c * Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ 2) :=
    (Real.sqrt_le_sqrt hsum).trans_eq (by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc])
  have hrank := Real.sqrt_le_sqrt (by exact_mod_cast Matrix.rank_le_width M : (M.rank : ℝ) ≤ n)
  calc ‖Δ‖ ≤ c * Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ 2) := h1.trans hsqrt
    _ ≤ c * (Real.sqrt (M.rank : ℝ) * ‖M‖) := mul_le_mul_of_nonneg_left h2 hc
    _ ≤ c * Real.sqrt (n : ℝ) * ‖M‖ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hrank (norm_nonneg M)) hc

/-- Elementary gamma bound `(1 + u) ^ n - 1 ≤ 2 * n * u` for `0 ≤ u` and `n * u ≤ 1 / 2`. -/
theorem one_add_pow_sub_one_le_two_mul {n : ℕ} {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u ≤ 1 / 2) :
    (1 + u) ^ n - 1 ≤ 2 * (n : ℝ) * u := by
  suffices h : (1 + u) ^ n ≤ 1 + 2 * (n : ℝ) * u by linarith
  induction n with
  | zero => simp
  | succ k ih =>
    have hku : (k : ℝ) * u ≤ 1 / 2 := le_trans (by push_cast; nlinarith) hnu
    have h2ku : 2 * (k : ℝ) * u ≤ 1 := by linarith
    calc (1 + u) ^ (k + 1) = (1 + u) ^ k * (1 + u) := pow_succ _ _
      _ ≤ (1 + 2 * (k : ℝ) * u) * (1 + u) := mul_le_mul_of_nonneg_right (ih hku) (by linarith)
      _ ≤ 1 + 2 * ((k + 1 : ℕ) : ℝ) * u := by push_cast; nlinarith

/-- Bernoulli lower bound `1 - k * u ≤ (1 - u) ^ k` for `u ≤ 1`. -/
theorem one_sub_mul_le_one_sub_pow {k : ℕ} {u : ℝ} (hu1 : u ≤ 1) :
    1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    calc 1 - ((m + 1 : ℕ) : ℝ) * u ≤ (1 - (m : ℝ) * u) * (1 - u) := by
          push_cast; nlinarith [sq_nonneg u]
      _ ≤ (1 - u) ^ (m + 1) := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)

/-- Inverse gamma bound `(1 - u)⁻¹ ^ k - 1 ≤ 2 * k * u` for `0 ≤ u` and `k * u ≤ 1 / 2`. -/
theorem inv_one_sub_pow_sub_one_le {k : ℕ} {u : ℝ} (hu : 0 ≤ u) (hku : (k : ℝ) * u ≤ 1 / 2) :
    (1 - u)⁻¹ ^ k - 1 ≤ 2 * (k : ℝ) * u := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hden_pos : 0 < 1 - (k : ℝ) * u := by linarith
    have hinv_le : (1 - u)⁻¹ ^ k ≤ (1 - (k : ℝ) * u)⁻¹ := by
      rw [inv_pow]; exact inv_anti₀ hden_pos (one_sub_mul_le_one_sub_pow (by nlinarith))
    have hdiv : (k : ℝ) * u / (1 - (k : ℝ) * u) ≤ (k : ℝ) * u / (1 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have heq : (1 - (k : ℝ) * u)⁻¹ - 1 = (k : ℝ) * u / (1 - (k : ℝ) * u) := by
      field_simp [hden_pos.ne']; ring
    linarith

end NormAndGammaHelpers

/-! ### Section 8.0: LU Column Scaling Invariance -/

section LuColumnScaling

/-- Diagonal matrix of powers of two `diag(2^(k 0), ..., 2^(k (n - 1)))`. -/
noncomputable def pow2Diag {n : ℕ} (k : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun j ↦ (2 : ℝ) ^ k j)
theorem pow2Diag_def {n : ℕ} (k : Fin n → ℤ) :
    pow2Diag k = Matrix.diagonal (fun j ↦ (2 : ℝ) ^ k j) := by rfl
@[simp, grind =] theorem pow2Diag_apply {n : ℕ} (k : Fin n → ℤ) (i j : Fin n) :
    pow2Diag k i j = if i = j then (2 : ℝ) ^ k i else 0 := by
  simp [pow2Diag_def, Matrix.diagonal_apply]

/-- Multiplying `pow2Diag k` by `pow2Diag (-k)` yields the identity matrix. -/
@[simp, grind =] theorem pow2Diag_mul_neg {n : ℕ} (k : Fin n → ℤ) :
    pow2Diag k * pow2Diag (-k) = 1 := by
  rw [pow2Diag_def, pow2Diag_def, Matrix.diagonal_mul_diagonal]
  have h1 : (fun i : Fin n ↦ (2 : ℝ) ^ k i * (2 : ℝ) ^ ((-k) i)) = 1 := funext fun i ↦ by
    rw [Pi.neg_apply, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero,
      Pi.one_apply]
  rw [h1]; rfl

/-- Multiplying `pow2Diag (-k)` by `pow2Diag k` yields the identity matrix. -/
@[simp, grind =] theorem pow2Diag_neg_mul {n : ℕ} (k : Fin n → ℤ) :
    pow2Diag (-k) * pow2Diag k = 1 := by simpa using pow2Diag_mul_neg (-k)

/-- Every power-of-two diagonal matrix is invertible. -/
theorem isUnit_pow2Diag {n : ℕ} (k : Fin n → ℤ) : IsUnit (pow2Diag k) :=
  ⟨⟨pow2Diag k, pow2Diag (-k), pow2Diag_mul_neg k, pow2Diag_neg_mul k⟩, rfl⟩

/-- Algebraic LU column-scaling identity: `A * D = P * L * (U * D)`. -/
theorem lu_column_scaling_eq {l m n o : ℕ} (A : Matrix (Fin l) (Fin o) ℝ)
    (P : Matrix (Fin l) (Fin m) ℝ) (L : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin o) ℝ) (d : Fin o → ℝ) (hLU : A = P * L * U) :
    A * Matrix.diagonal d = P * L * (U * Matrix.diagonal d) := by
  calc A * Matrix.diagonal d = (P * L * U) * Matrix.diagonal d := by rw [hLU]
    _ = P * L * (U * Matrix.diagonal d) := Matrix.mul_assoc (P * L) U (Matrix.diagonal d)

/-- Solution correspondence for column-scaled systems: `(A * D) *ᵥ xhat = b` iff
`A *ᵥ (D *ᵥ xhat) = b`. -/
theorem mul_diagonal_mulVec_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d xhat : Fin n → ℝ)
    (b : Fin m → ℝ) :
    (A * Matrix.diagonal d) *ᵥ xhat = b ↔ A *ᵥ (Matrix.diagonal d *ᵥ xhat) = b := by
  have h : (A * Matrix.diagonal d) *ᵥ xhat = A *ᵥ (Matrix.diagonal d *ᵥ xhat) := by
    rw [Matrix.mulVec_mulVec]
  rw [h]

/-- Multiplying an invertible matrix on the right by a nonsingular diagonal matrix is invertible. -/
theorem isUnit_mul_diagonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {d : Fin n → ℝ} (hd : ∀ j, d j ≠ 0) : IsUnit (A * Matrix.diagonal d) := by
  refine hA.mul ⟨⟨Matrix.diagonal d, Matrix.diagonal (fun j ↦ (d j)⁻¹), ?_, ?_⟩, rfl⟩
  all_goals
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun j : Fin n ↦ d j * (d j)⁻¹) = 1 := funext fun j ↦ mul_inv_cancel₀ (hd j)
    have h2 : (fun j : Fin n ↦ (d j)⁻¹ * d j) = 1 := funext fun j ↦ inv_mul_cancel₀ (hd j)
    first | (rw [h1]; rfl) | (rw [h2]; rfl)

/-- Exact inverse formula `(A * diag d)⁻¹ *ᵥ b = diag(d⁻¹) *ᵥ (A⁻¹ *ᵥ b)`. -/
theorem inv_mul_diagonal_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {d : Fin n → ℝ} (hd : ∀ j, d j ≠ 0) (b : Fin n → ℝ) :
    (A * Matrix.diagonal d)⁻¹ *ᵥ b = Matrix.diagonal (fun j ↦ (d j)⁻¹) *ᵥ (A⁻¹ *ᵥ b) := by
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hinv : (A * Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun j ↦ (d j)⁻¹) * A⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (A * Matrix.diagonal d) * (Matrix.diagonal (fun j ↦ (d j)⁻¹) * A⁻¹)
        = A * ((Matrix.diagonal d * Matrix.diagonal (fun j ↦ (d j)⁻¹)) * A⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = A * ((1 : Matrix (Fin n) (Fin n) ℝ) * A⁻¹) := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          have h1 : (fun j : Fin n ↦ d j * (d j)⁻¹) = 1 := funext fun j ↦ mul_inv_cancel₀ (hd j)
          rw [h1]; rfl
      _ = 1 := by rw [Matrix.one_mul, Matrix.mul_nonsing_inv A hdetA]
  rw [hinv, Matrix.mulVec_mulVec]

/-- Power-of-two scaling equivariance of binary floating-point addition. -/
theorem rnBinade_add_mul_zpow_two (p : ℕ) (a b : ℝ) (k : ℤ) :
    FloatingPoint.rnBinade p (a * (2 : ℝ) ^ k + b * (2 : ℝ) ^ k) =
      FloatingPoint.rnBinade p (a + b) * (2 : ℝ) ^ k := by
  have h : a * (2 : ℝ) ^ k + b * (2 : ℝ) ^ k = (a + b) * (2 : ℝ) ^ k := by ring
  rw [h]
  exact FloatingPoint.rnBinade_mul_zpow_two p (a + b) k

/-- Power-of-two scaling equivariance of binary floating-point subtraction. -/
theorem rnBinade_sub_mul_zpow_two (p : ℕ) (a b : ℝ) (k : ℤ) :
    FloatingPoint.rnBinade p (a * (2 : ℝ) ^ k - b * (2 : ℝ) ^ k) =
      FloatingPoint.rnBinade p (a - b) * (2 : ℝ) ^ k := by
  have h : a * (2 : ℝ) ^ k - b * (2 : ℝ) ^ k = (a - b) * (2 : ℝ) ^ k := by ring
  rw [h]
  exact FloatingPoint.rnBinade_mul_zpow_two p (a - b) k

/-- Power-of-two scaling equivariance of binary floating-point multiplication. -/
theorem rnBinade_mul_right_zpow_two (p : ℕ) (a b : ℝ) (k : ℤ) :
    FloatingPoint.rnBinade p (a * (b * (2 : ℝ) ^ k)) =
      FloatingPoint.rnBinade p (a * b) * (2 : ℝ) ^ k := by
  have h : a * (b * (2 : ℝ) ^ k) = (a * b) * (2 : ℝ) ^ k := by ring
  rw [h]
  exact FloatingPoint.rnBinade_mul_zpow_two p (a * b) k

/-- Power-of-two scaling equivariance of binary floating-point division in the numerator. -/
theorem rnBinade_div_left_zpow_two (p : ℕ) (a b : ℝ) (k : ℤ) :
    FloatingPoint.rnBinade p ((a * (2 : ℝ) ^ k) / b) =
      FloatingPoint.rnBinade p (a / b) * (2 : ℝ) ^ k := by
  have h : (a * (2 : ℝ) ^ k) / b = (a / b) * (2 : ℝ) ^ k := by ring
  rw [h]
  exact FloatingPoint.rnBinade_mul_zpow_two p (a / b) k

/-- Power-of-two scaling equivariance of binary floating-point division in the denominator. -/
theorem rnBinade_div_right_zpow_two (p : ℕ) (a b : ℝ) (k : ℤ) :
    FloatingPoint.rnBinade p (a / (b * (2 : ℝ) ^ k)) =
      FloatingPoint.rnBinade p (a / b) * (2 : ℝ) ^ (-k) := by
  rw [show a / (b * (2 : ℝ) ^ k) = (a / b) * (2 : ℝ) ^ (-k) by
    rw [zpow_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc],
    FloatingPoint.rnBinade_mul_zpow_two]

/-- Simultaneous power-of-two scaling of numerator and denominator cancels under `rnBinade`. -/
theorem rnBinade_div_both_zpow_two (p : ℕ) (a b : ℝ) (k : ℤ) :
    FloatingPoint.rnBinade p ((a * (2 : ℝ) ^ k) / (b * (2 : ℝ) ^ k)) =
      FloatingPoint.rnBinade p (a / b) := by
  have hk : (2 : ℝ) ^ k ≠ 0 := by positivity
  have h : (a * (2 : ℝ) ^ k) / (b * (2 : ℝ) ^ k) = a / b := mul_div_mul_right a b hk
  rw [h]

/-- Scaling both input and rounded output by `(2 : ℝ) ^ k` preserves `IsFloatRound u`. -/
theorem isFloatRound_mul_zpow_two_iff (u x xhat : ℝ) (k : ℤ) :
    FloatingPoint.IsFloatRound u (x * (2 : ℝ) ^ k) (xhat * (2 : ℝ) ^ k) ↔
      FloatingPoint.IsFloatRound u x xhat := by
  have hk : (2 : ℝ) ^ k ≠ 0 := by positivity
  simp only [FloatingPoint.isFloatRound_iff]
  exact ⟨fun ⟨δ, hδ, heq⟩ ↦ ⟨δ, hδ, mul_right_cancel₀ hk (by linarith)⟩,
    fun ⟨δ, hδ, heq⟩ ↦ ⟨δ, hδ, by rw [heq]; ring⟩⟩

/-- Column-by-column floating-point LU residual relation is invariant under power-of-two column
scaling `D = pow2Diag k`, absorbing `D` into `U * D`. -/
theorem lu_column_scaling_isFloatRound {n : ℕ} (A L U : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n → ℤ) {γ : ℝ}
    (hLU : ∀ i j, |A i j - (L * U) i j| ≤ γ * (Matrix.entryAbs L * Matrix.entryAbs U) i j) :
    let D := pow2Diag k
    ∀ i j, |(A * D - L * (U * D)) i j| ≤ γ * (Matrix.entryAbs L * Matrix.entryAbs (U * D)) i j := by
  intro D i j; have hpos : (0 : ℝ) < (2 : ℝ) ^ k j := by positivity
  have heq1 : (A * D - L * (U * D)) i j = (A i j - (L * U) i j) * (2 : ℝ) ^ k j := by
    simp only [Matrix.sub_apply, D, pow2Diag_def, ← Matrix.mul_assoc, Matrix.mul_diagonal]; ring
  have heq2 : (Matrix.entryAbs L * Matrix.entryAbs (U * D)) i j =
      (Matrix.entryAbs L * Matrix.entryAbs U) i j * (2 : ℝ) ^ k j := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.entryAbs_apply, D, pow2Diag_def, Matrix.mul_diagonal, abs_mul,
      abs_of_pos hpos]; ring
  rw [heq1, abs_mul, abs_of_pos hpos, heq2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hLU i j) hpos.le

end LuColumnScaling

/-! ### Section 8.1: Cholesky Equilibration and Van der Sluis's Theorem -/

section EquilibrationAndVanDerSluis

/-- Diagonal equilibration factor `D = diag(√(A₀₀), ..., √(Aₙ₋₁,ₙ₋₁))`. -/
noncomputable def cholDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (A i i))
theorem cholDiag_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    cholDiag A = Matrix.diagonal (fun i ↦ Real.sqrt (A i i)) := by rfl
@[simp, grind =] theorem cholDiag_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    cholDiag A i j = if i = j then Real.sqrt (A i i) else 0 := by
  simp [cholDiag_def, Matrix.diagonal_apply]
/-- Diagonal entry formula `cholDiag A i i = √(A i i)`. -/
theorem cholDiag_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    cholDiag A i i = Real.sqrt (A i i) := by simp
/-- `cholDiag A` is symmetric. -/
theorem cholDiag_isSymm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : (cholDiag A).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Equilibrated matrix `H = D⁻¹ A D⁻¹` with `D = cholDiag A`. -/
noncomputable def cholScaled {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (cholDiag A)⁻¹ * A * (cholDiag A)⁻¹
theorem cholScaled_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    cholScaled A = (cholDiag A)⁻¹ * A * (cholDiag A)⁻¹ := by rfl

/-- Explicit diagonal formula for `(cholDiag A)⁻¹` when `A.PosDef`. -/
theorem cholDiag_inv_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (cholDiag A)⁻¹ = Matrix.diagonal (fun i ↦ (Real.sqrt (A i i))⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_; rw [cholDiag_def, Matrix.diagonal_mul_diagonal]
  have h1 : (fun i : Fin n ↦ Real.sqrt (A i i) * (Real.sqrt (A i i))⁻¹) = 1 :=
    funext fun i ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (hA.diag_pos)).ne'
  rw [h1]; rfl
theorem cholDiag_inv_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (i j : Fin n) :
    (cholDiag A)⁻¹ i j = if i = j then (Real.sqrt (A i i))⁻¹ else 0 := by
  rw [cholDiag_inv_eq hA, Matrix.diagonal_apply]

/-- `cholDiag A` is invertible whenever `A.PosDef`. -/
theorem isUnit_cholDiag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    IsUnit (cholDiag A) := by
  refine ⟨⟨cholDiag A, (cholDiag A)⁻¹, ?_, ?_⟩, rfl⟩
  all_goals
    rw [cholDiag_inv_eq hA, cholDiag_def, Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin n ↦ Real.sqrt (A i i) * (Real.sqrt (A i i))⁻¹) = 1 :=
      funext fun i ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (hA.diag_pos)).ne'
    have h2 : (fun i : Fin n ↦ (Real.sqrt (A i i))⁻¹ * Real.sqrt (A i i)) = 1 :=
      funext fun i ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (hA.diag_pos)).ne'
    first | (rw [h1]; rfl) | (rw [h2]; rfl)

/-- Entrywise formula for `cholScaled A` when `A.PosDef`. -/
theorem cholScaled_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (i j : Fin n) :
    cholScaled A i j = A i j / (Real.sqrt (A i i) * Real.sqrt (A j j)) := by
  rw [cholScaled_def, cholDiag_inv_eq hA, Matrix.mul_assoc, Matrix.diagonal_mul,
    Matrix.mul_diagonal]; ring

/-- Reconstruction identity `D * H * D = A` for `D = cholDiag A` and `H = cholScaled A`. -/
theorem cholDiag_mul_cholScaled_mul_cholDiag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) : cholDiag A * cholScaled A * cholDiag A = A := by
  have hdet : IsUnit (cholDiag A).det := (cholDiag A).isUnit_iff_isUnit_det.mp (isUnit_cholDiag hA)
  calc cholDiag A * cholScaled A * cholDiag A
      = (cholDiag A * (cholDiag A)⁻¹) * A * ((cholDiag A)⁻¹ * cholDiag A) := by
        rw [cholScaled_def]; simp only [Matrix.mul_assoc]
    _ = A := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mul, Matrix.mul_one]

/-- The equilibrated matrix `cholScaled A` is positive definite whenever `A.PosDef`. -/
theorem cholScaled_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (cholScaled A).PosDef := by
  have hinj : Function.Injective (cholDiag A)⁻¹.vecMul :=
    Matrix.vecMul_injective_iff_isUnit.mpr (Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_cholDiag hA))
  have hsymm : ((cholDiag A)⁻¹)ᴴ = (cholDiag A)⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, cholDiag_inv_eq hA, Matrix.diagonal_transpose]
  have hres := hA.mul_mul_conjTranspose_same hinj
  rwa [hsymm, ← cholScaled_def] at hres

/-- Every diagonal entry of `cholScaled A` equals `1` when `A.PosDef`. -/
theorem cholScaled_diag_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (i : Fin n) : cholScaled A i i = 1 := by
  rw [cholScaled_apply hA, Real.mul_self_sqrt (hA.diag_pos).le, div_self (hA.diag_pos).ne']

/-- Every entry of `cholScaled A` has absolute value at most `1` when `A.PosDef`. -/
theorem abs_cholScaled_apply_le_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (i j : Fin n) : |cholScaled A i j| ≤ 1 := by
  let H := cholScaled A; have hH : H.PosDef := cholScaled_posDef hA
  have hsymm : H j i = H i j := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      (congrFun (congrFun hH.isHermitian.eq j) i).symm
  have hHii : H i i = 1 := cholScaled_diag_eq_one hA i
  have hHjj : H j j = 1 := cholScaled_diag_eq_one hA j
  have hquad : ∀ s : ℝ, s ^ 2 = 1 → 0 ≤ 2 + 2 * s * H i j := fun s hs ↦ by
    let ei : Fin n → ℝ := Pi.single i (1 : ℝ); let ej : Fin n → ℝ := Pi.single j (1 : ℝ)
    have hnn := hH.posSemidef.dotProduct_mulVec_nonneg (ei + s • ej)
    have hstar : star (ei + s • ej) = ei + s • ej := rfl; rw [hstar] at hnn
    have hdot : ∀ a b : Fin n, Pi.single a (1 : ℝ) ⬝ᵥ (H *ᵥ Pi.single b (1 : ℝ)) = H a b :=
      fun a b ↦ by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hexp : (ei + s • ej) ⬝ᵥ (H *ᵥ (ei + s • ej)) = 2 + 2 * s * H i j := by
      calc (ei + s • ej) ⬝ᵥ (H *ᵥ (ei + s • ej))
          = ei ⬝ᵥ (H *ᵥ ei) + s * (ei ⬝ᵥ (H *ᵥ ej)) +
              s * (ej ⬝ᵥ (H *ᵥ ei)) + s ^ 2 * (ej ⬝ᵥ (H *ᵥ ej)) := by
            simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
              dotProduct_smul, smul_dotProduct]; ring
        _ = H i i + s * H i j + s * H j i + s ^ 2 * H j j := by
            rw [hdot i i, hdot i j, hdot j i, hdot j j]
        _ = 2 + 2 * s * H i j := by rw [hHii, hHjj, hsymm, hs]; ring
    linarith
  rw [abs_le]; constructor <;> linarith [hquad 1 (by norm_num), hquad (-1) (by norm_num)]

/-- When `n ≠ 0` and `A.PosDef`, `1 ≤ ‖cholScaled A‖`. -/
theorem one_le_l2_opNorm_cholScaled {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) : 1 ≤ ‖cholScaled A‖ := by
  have h00 := abs_apply_le_l2_opNorm (cholScaled A) 0 0
  rwa [cholScaled_diag_eq_one hA 0, abs_one] at h00

/-- Euclidean spectral norm bound `‖cholScaled A‖ ≤ n` when `A.PosDef`. -/
theorem l2_opNorm_cholScaled_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ‖cholScaled A‖ ≤ (n : ℝ) := by
  have hmax : Matrix.maxNorm (cholScaled A) ≤ 1 :=
    (Matrix.maxNorm_le_iff zero_le_one).mpr (abs_cholScaled_apply_le_one hA)
  calc ‖cholScaled A‖ ≤ Real.sqrt (n * n : ℝ) * Matrix.maxNorm (cholScaled A) :=
        l2_opNorm_le_sqrt_mul_maxNorm (cholScaled A)
    _ ≤ (n : ℝ) * 1 := by
        rw [Real.sqrt_mul_self (Nat.cast_nonneg n)]
        exact mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg n)
    _ = (n : ℝ) := mul_one _

/-- **Van der Sluis's theorem**: for any nonsingular diagonal scaling `D' = diagonal d'`,
the equilibrated matrix `cholScaled A` satisfies `κ₂(cholScaled A) ≤ n * κ₂(D' A D')`. -/
theorem l2CondNumber_cholScaled_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {d' : Fin n → ℝ} (hd' : ∀ i, d' i ≠ 0) :
    (cholScaled A).l2CondNumber ≤
      (n : ℝ) * (Matrix.diagonal d' * A * Matrix.diagonal d').l2CondNumber := by
  let D' := Matrix.diagonal d'; let D := cholDiag A; let H := cholScaled A
  let M := D' * A * D'; let δ : Fin n → ℝ := fun i ↦ d' i * Real.sqrt (A i i)
  let Δ := Matrix.diagonal δ
  have hδ_ne : ∀ i, δ i ≠ 0 := fun i ↦ mul_ne_zero (hd' i) (Real.sqrt_pos.mpr (hA.diag_pos)).ne'
  have hΔ_eq : Δ = D' * D := by
    simp only [Δ, D', D, cholDiag_def, Matrix.diagonal_mul_diagonal]; rfl
  have hΔ_comm : D * D' = Δ := by
    simp only [D, D', Δ, cholDiag_def, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm _ _
  have hM_eq : M = Δ * H * Δ := by
    calc M = D' * (D * H * D) * D' := by rw [cholDiag_mul_cholScaled_mul_cholDiag hA]
      _ = (D' * D) * H * (D * D') := by simp only [Matrix.mul_assoc]
      _ = Δ * H * Δ := by rw [← hΔ_eq, hΔ_comm]
  have hΔ_unit : IsUnit Δ := by
    refine ⟨⟨Δ, Matrix.diagonal (fun i ↦ (δ i)⁻¹), ?_, ?_⟩, rfl⟩
    · simp only [Δ, Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Fin n ↦ δ i * (δ i)⁻¹) = 1 := funext fun i ↦ mul_inv_cancel₀ (hδ_ne i)
      rw [h1]; rfl
    · simp only [Δ, Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Fin n ↦ (δ i)⁻¹ * δ i) = 1 := funext fun i ↦ inv_mul_cancel₀ (hδ_ne i)
      rw [h1]; rfl
  have hM_unit : IsUnit M := by
    rw [hM_eq]; exact (hΔ_unit.mul (cholScaled_posDef hA).isUnit).mul hΔ_unit
  have hdetM : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM_unit
  have hdetΔ : IsUnit Δ.det := Δ.isUnit_iff_isUnit_det.mp hΔ_unit
  have hH_eq : H = Δ⁻¹ * M * Δ⁻¹ := by
    rw [hM_eq]; simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv Δ hdetΔ, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul Δ hdetΔ, Matrix.one_mul]
  have hHinv_eq : H⁻¹ = Δ * M⁻¹ * Δ := by
    refine Matrix.inv_eq_right_inv ?_
    calc H * (Δ * M⁻¹ * Δ) = Δ⁻¹ * (M * (Δ⁻¹ * Δ) * M⁻¹) * Δ := by
          rw [hH_eq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul Δ hdetΔ, Matrix.mul_one,
          Matrix.mul_nonsing_inv M hdetM, Matrix.mul_one, Matrix.nonsing_inv_mul Δ hdetΔ]
  have hΔ_sq : ‖Δ‖ ^ 2 ≤ ‖M‖ := by
    have hM_diag : ∀ i, M i i = δ i ^ 2 := fun i ↦ by
      simp only [M, D', Matrix.diagonal_mul, Matrix.mul_diagonal, δ]
      rw [mul_pow, Real.sq_sqrt (hA.diag_pos).le]; ring
    have hpi : ‖δ‖ ≤ Real.sqrt ‖M‖ := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
      rw [Real.norm_eq_abs]; have hMi := abs_apply_le_l2_opNorm M i i
      rw [hM_diag i, abs_of_nonneg (sq_nonneg (δ i)), ← sq_abs (δ i)] at hMi
      exact Real.le_sqrt_of_sq_le hMi
    calc ‖Δ‖ ^ 2 = ‖δ‖ ^ 2 := by rw [Matrix.l2_opNorm_diagonal δ]
      _ ≤ (Real.sqrt ‖M‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpi 2
      _ = ‖M‖ := Real.sq_sqrt (norm_nonneg _)
  have hHinv_le : ‖H⁻¹‖ ≤ M.l2CondNumber := by
    calc ‖H⁻¹‖ = ‖Δ * M⁻¹ * Δ‖ := by rw [hHinv_eq]
      _ ≤ ‖Δ * M⁻¹‖ * ‖Δ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Δ‖ * ‖M⁻¹‖) * ‖Δ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖Δ‖ ^ 2 * ‖M⁻¹‖ := by ring
      _ ≤ ‖M‖ * ‖M⁻¹‖ := mul_le_mul_of_nonneg_right hΔ_sq (norm_nonneg _)
      _ = M.l2CondNumber := (M.l2CondNumber_def).symm
  rw [H.l2CondNumber_def]
  exact mul_le_mul (l2_opNorm_cholScaled_le hA) hHinv_le (norm_nonneg _) (Nat.cast_nonneg n)

end EquilibrationAndVanDerSluis

end Papers.arxiv_2609_12307
