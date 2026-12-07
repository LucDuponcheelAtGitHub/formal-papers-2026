module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, "A Variational Equation and
   Lower Bound for the Linear Least-Squares Backward Error", arXiv:2605.09211 (v1),
   https://arxiv.org/abs/2605.09211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquaresBackwardError.Basic

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquaresBackwardError.Spectral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singular-Matrix Counterexamples and Pseudoinverse Repairs for Least-Squares Backward Error

Concrete rank-deficient `2 × 2` counterexamples over `ℝ` witnessing two singular-matrix inverse
discrepancies in Eric Hallman, *A Variational Equation and Lower Bound for the Linear
Least-Squares Backward Error* (`arXiv:2605.09211v1`), together with their Moore–Penrose
pseudoinverse repairs:

1. **Rank-deficient least-squares witness (`rank_deficient_witness_setup`)**:
   for `A = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then √2 else 0` (`= diagonal ![√2, 0]`),
   `X = 0`, `B = Matrix.of fun i _ ↦ if i = 0 then -1 else 0`, `θ = 1`, and `r = ![1, 0]`, the
   range consistency condition holds, `Matrix.lsConsistentR A B X 1⁻¹` equals
   `Matrix.fromCols 0 (Matrix.replicateCol (Fin 1) r)` (with second column block
   `Matrix.replicateCol (Fin 1) r`), `‖WithLp.toLp 2 r‖ = 1`, `A.rank = 1`, and
   `Matrix.lsBackwardError A B X 1 = Matrix.lsBinaryBackwardError A (replicateCol (Fin 1) r) = 1`.
2. **Fixed-point equation discrepancy (`exists_cor_backward_error_fixed_point_counterexample`)**:
   at `μ = 1 = ‖WithLp.toLp 2 r‖`, the matrix
   `M(μ) = Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - μ ^ 2) • 1 = diagonal ![2, 0]` is singular
   (`(M 1).det = 0`, `¬ IsUnit (M 1).det`). Even under totalized `Matrix.inv` (`0⁻¹ = 0`),
   `(M 1)⁻¹ = 0`, so `μ ^ 2 ≠ r ⬝ᵥ (A *ᵥ ((M μ)⁻¹ *ᵥ (Aᵀ *ᵥ r)))`, and the least nonnegative
   solution to `μ' ^ 2 = r ⬝ᵥ (A *ᵥ ((M μ')⁻¹ *ᵥ (Aᵀ *ᵥ r)))` is `√2 ≠ 1`. Replacing `.inv`
   by the Moore–Penrose pseudoinverse `.pinv` repairs the fixed-point equation at `μ = 1` and
   makes `μ = 1` the least nonnegative solution.
3. **Single-right-hand-side optimal direction discrepancy
   (`exists_thm_main_single_rhs_counterexample`)**:
   for the same `(A, r)` with `0 < μ = 1`, the variational supremum over unit vectors equals `1`,
   yet `M(1)` is singular and totalized `.inv` yields `pHat_inv = 0` and normalized `p_inv = 0`
   (`‖WithLp.toLp 2 p_inv‖ = 0 ≠ 1`, objective `0 ≠ 1`). Replacing `.inv` by `.pinv` yields
   `pHat_pinv = ![1 / √2, 0] ≠ 0` and unit vector `p_pinv = ![1, 0]` attaining the exact
   backward error `1`.

## Main declarations

- `Papers.arxiv_2605_09211.witnessA`, `Papers.arxiv_2605_09211.witnessA_def`,
  `Papers.arxiv_2605_09211.witnessB`, `Papers.arxiv_2605_09211.witnessB_def`,
  `Papers.arxiv_2605_09211.witnessX`, `Papers.arxiv_2605_09211.witnessX_def`,
  `Papers.arxiv_2605_09211.witnessR`, `Papers.arxiv_2605_09211.witnessR_def`.
- `Papers.arxiv_2605_09211.rank_deficient_witness_setup`.
- `Papers.arxiv_2605_09211.exists_cor_backward_error_fixed_point_counterexample`.
- `Papers.arxiv_2605_09211.exists_thm_main_single_rhs_counterexample`.

## Source correspondence

- `main.tex`:
  - Condition 1 (`main.tex:154-157`) and Eq. (1) (`main.tex:138-140`):
    `rank_deficient_witness_setup`.
  - Corollary 1 (`main.tex:394-399`):
    `exists_cor_backward_error_fixed_point_counterexample`.
  - Theorem 4 (`main.tex:467-473`):
    `exists_thm_main_single_rhs_counterexample`.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2605_09211

/-! ### 1. Rank-Deficient `2 × 2` Least-Squares Witness -/

section WitnessSetup

/-- Rank-deficient `2 × 2` design matrix `Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then √2 else 0`
(`= Matrix.diagonal ![√2, 0]`). -/
@[expose] noncomputable def witnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then Real.sqrt 2 else 0

/-- Definitional expansion of `witnessA`. -/
theorem witnessA_def :
    witnessA = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then Real.sqrt 2 else 0 := rfl

/-- Right-hand-side column vector `Matrix.of fun i _ ↦ if i = 0 then (-1 : ℝ) else 0`. -/
@[expose] def witnessB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then (-1 : ℝ) else 0

/-- Definitional expansion of `witnessB`. -/
theorem witnessB_def :
    witnessB = Matrix.of fun i _ ↦ if i = 0 then (-1 : ℝ) else 0 := rfl

/-- Zero approximate solution `0 : Matrix (Fin 2) (Fin 1) ℝ`. -/
@[expose] def witnessX : Matrix (Fin 2) (Fin 1) ℝ := 0

/-- Definitional expansion of `witnessX`. -/
theorem witnessX_def : witnessX = (0 : Matrix (Fin 2) (Fin 1) ℝ) := rfl

/-- Normalized single right-hand-side residual vector `![1, 0] : Fin 2 → ℝ`. -/
@[expose] def witnessR : Fin 2 → ℝ := ![1, 0]

/-- Definitional expansion of `witnessR`. -/
theorem witnessR_def : witnessR = (![1, 0] : Fin 2 → ℝ) := rfl

private lemma witnessA_eq_diagonal : witnessA = Matrix.diagonal ![Real.sqrt 2, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessA_def]

private lemma witnessA_transpose_mul_self : witnessAᵀ * witnessA = Matrix.diagonal ![2, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessA_def, Matrix.mul_apply]

private lemma witnessA_mul_transpose : witnessA * witnessAᵀ = Matrix.diagonal ![2, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessA_def, Matrix.mul_apply]

private lemma witnessA_mulVec (p : Fin 2 → ℝ) : witnessA *ᵥ p = ![Real.sqrt 2 * p 0, 0] := by
  ext i; fin_cases i <;> simp [witnessA_def, Matrix.mulVec, dotProduct]

private lemma witnessA_transpose_mulVec_witnessR :
    witnessAᵀ *ᵥ witnessR = ![Real.sqrt 2, 0] := by
  ext i; fin_cases i <;> simp [witnessA_def, witnessR_def, Matrix.mulVec, dotProduct]

private lemma norm_witnessR : ‖WithLp.toLp 2 witnessR‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [EuclideanSpace.norm_sq_eq]; simp [witnessR_def])

private lemma witnessA_rank : witnessA.rank = 1 := by
  rw [witnessA_eq_diagonal, Matrix.rank_diagonal]
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  have heqv : {i : Fin 2 // ![Real.sqrt 2, 0] i ≠ 0} ≃ {i : Fin 2 // i = 0} :=
    Equiv.subtypeEquivRight fun i ↦ by fin_cases i <;> simp [hne]
  rw [Fintype.card_congr heqv]; simp

private lemma witness_lsConsistentR_eq :
    Matrix.lsConsistentR witnessA witnessB witnessX (1 : ℝ)⁻¹ =
      Matrix.fromCols (0 : Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix.replicateCol (Fin 1) witnessR) := by
  let C : Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℝ :=
    Matrix.fromRows witnessX (-(1 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))
  let P : Matrix (Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
    Matrix.fromCols (0 : Matrix (Fin 1) (Fin 2) ℝ) (-1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hCpinv : C.pinv = P := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [← Matrix.ext_iff]; rintro (i | i) j <;> fin_cases i <;> fin_cases j <;>
        simp [C, P, witnessX_def, Matrix.mul_apply]
    · rw [← Matrix.ext_iff]; rintro i (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [C, P, witnessX_def, Matrix.mul_apply]
    all_goals
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.ext_iff]
    · rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [C, P, witnessX_def, Matrix.mul_apply]
    · intro i j; fin_cases i; fin_cases j; simp [C, P, witnessX_def, Matrix.mul_apply]
  rw [Matrix.lsConsistentR_def]
  change (witnessB - witnessA * witnessX) * C.pinv =
    Matrix.fromCols (0 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.replicateCol (Fin 1) witnessR)
  rw [hCpinv, ← Matrix.ext_iff]
  rintro i (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [P, witnessB_def, witnessX_def, witnessR_def, Matrix.mul_apply]

private lemma witness_lsBinaryBackwardError_of_mul_transpose {d : Type*} [Fintype d]
    (R : Matrix (Fin 2) d ℝ) (hRRt : R * Rᵀ = Matrix.diagonal ![1, 0]) :
    Matrix.lsBinaryBackwardError witnessA R = 1 := by
  have hgram : witnessA * witnessAᵀ - R * Rᵀ = Matrix.diagonal ![1, 0] := by
    rw [witnessA_mul_transpose, hRRt]; ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hRnorm : ‖R‖ ^ 2 = 1 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_mul_transpose, hRRt]; simp
  have heig : ∑ i : Fin 2,
      min ((Matrix.isHermitian_sub_mul_transpose witnessA R).eigenvalues i) 0 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ min_eq_right ?_
    have hmem :=
      (Matrix.isHermitian_sub_mul_transpose witnessA R).eigenvalues_mem_spectrum_real i
    rw [congrArg (spectrum ℝ) hgram, spectrum_diagonal] at hmem
    rcases hmem with ⟨j, hj⟩; fin_cases j <;> simp at hj <;> linarith
  exact (sq_eq_sq₀ (Matrix.lsBinaryBackwardError_nonneg witnessA R) zero_le_one).mp
    (by rw [Matrix.lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum,
      hRnorm, heig, add_zero, one_pow])

private lemma witness_lsBinaryBackwardError_eq :
    Matrix.lsBinaryBackwardError witnessA (Matrix.replicateCol (Fin 1) witnessR) = 1 := by
  refine witness_lsBinaryBackwardError_of_mul_transpose _ ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessR_def, Matrix.mul_apply, Function.swap]

/-- Standing consistency assumptions and exact backward error for the rank-deficient `2 × 2`
least-squares problem `(witnessA, witnessB, witnessX)` at unit weight `θ = 1`: the range
consistency condition holds, `Matrix.lsConsistentR witnessA witnessB witnessX 1⁻¹` equals
`Matrix.fromCols 0 (Matrix.replicateCol (Fin 1) witnessR)` (with second column block
`Matrix.replicateCol (Fin 1) witnessR`), `‖WithLp.toLp 2 witnessR‖ = 1`, `witnessA.rank = 1`,
and the backward error equals `1`. -/
theorem rank_deficient_witness_setup :
    (LinearMap.range (witnessB - witnessA * witnessX)ᵀ.mulVecLin ≤
      LinearMap.range
        (Matrix.fromRows witnessX
          (-(1 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)))ᵀ.mulVecLin) ∧
    Matrix.lsConsistentR witnessA witnessB witnessX (1 : ℝ)⁻¹ =
      Matrix.fromCols (0 : Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix.replicateCol (Fin 1) witnessR) ∧
    (Matrix.lsConsistentR witnessA witnessB witnessX (1 : ℝ)⁻¹).toCols₂ =
      Matrix.replicateCol (Fin 1) witnessR ∧
    ‖WithLp.toLp 2 witnessR‖ = 1 ∧
    Matrix.lsBinaryBackwardError witnessA (Matrix.replicateCol (Fin 1) witnessR) = 1 ∧
    Matrix.lsBinaryBackwardError witnessA
      (Matrix.lsConsistentR witnessA witnessB witnessX (1 : ℝ)⁻¹) = 1 ∧
    Matrix.lsBackwardError witnessA witnessB witnessX 1 = 1 ∧
    witnessA.rank = 1 := by
  have hcons := witness_lsConsistentR_eq
  have hbinCons :
      Matrix.lsBinaryBackwardError witnessA
        (Matrix.lsConsistentR witnessA witnessB witnessX (1 : ℝ)⁻¹) = 1 := by
    refine witness_lsBinaryBackwardError_of_mul_transpose _ ?_
    rw [hcons]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessR_def, Matrix.mul_apply, Fintype.sum_sum_type]
  exact ⟨Matrix.range_transpose_mulVecLin_le_fromRows_of_ne_zero witnessA witnessB witnessX
      (inv_ne_zero one_ne_zero),
    hcons, by rw [hcons, Matrix.toCols₂_fromCols], norm_witnessR,
    witness_lsBinaryBackwardError_eq, hbinCons,
    by rw [Matrix.lsBackwardError_eq_lsBinaryBackwardError witnessA witnessB witnessX one_pos,
      hbinCons],
    witnessA_rank⟩

end WitnessSetup

/-! ### 2. Counterexample 1: Fixed-Point Backward-Error Equation -/

section FixedPointCounterexample

private noncomputable def witnessM (μ' : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  witnessAᵀ * witnessA + (‖WithLp.toLp 2 witnessR‖ ^ 2 - μ' ^ 2) • 1

private lemma pinv_diagonal_fin_two (a b : ℝ) :
    (Matrix.diagonal ![a, b]).pinv = Matrix.diagonal ![a⁻¹, b⁻¹] := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, Matrix.mul_apply]
  all_goals
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.ext_iff]
    intro i j
    rw [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma witnessM_eq (μ' : ℝ) :
    witnessM μ' = Matrix.diagonal ![3 - μ' ^ 2, 1 - μ' ^ 2] := by
  dsimp [witnessM]; rw [witnessA_transpose_mul_self, norm_witnessR, one_pow]
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

private lemma witnessM_det (μ' : ℝ) :
    (witnessM μ').det = (3 - μ' ^ 2) * (1 - μ' ^ 2) := by
  rw [witnessM_eq, Matrix.det_diagonal, Fin.prod_univ_two]; simp

private lemma witnessM_inv_eq_zero_of_det_eq_zero {μ' : ℝ} (hdet : (witnessM μ').det = 0) :
    (witnessM μ')⁻¹ = 0 := by
  rw [Matrix.inv_def, hdet, Ring.inverse_zero, zero_smul]

private lemma witness_quad_diagonal (d0 d1 : ℝ) :
    dotProduct witnessR
      (witnessA *ᵥ (Matrix.diagonal ![d0, d1] *ᵥ (witnessAᵀ *ᵥ witnessR))) = 2 * d0 := by
  rw [witnessA_transpose_mulVec_witnessR]
  have h : Real.sqrt 2 * (d0 * Real.sqrt 2) = 2 * d0 := by
    rw [mul_left_comm, Real.mul_self_sqrt (by norm_num), mul_comm]
  simpa [witnessR_def, witnessA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h

private lemma witness_rhsInv_eq_of_ne {μ' : ℝ} (h3 : 3 - μ' ^ 2 ≠ 0) (h1 : 1 - μ' ^ 2 ≠ 0) :
    dotProduct witnessR (witnessA *ᵥ ((witnessM μ')⁻¹ *ᵥ (witnessAᵀ *ᵥ witnessR))) =
      2 / (3 - μ' ^ 2) := by
  have hinv : (witnessM μ')⁻¹ = Matrix.diagonal ![(3 - μ' ^ 2)⁻¹, (1 - μ' ^ 2)⁻¹] := by
    rw [witnessM_eq]; apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [h3, h1]
  rw [hinv, witness_quad_diagonal, div_eq_mul_inv]

private lemma witness_rhsPinv_eq (μ' : ℝ) :
    dotProduct witnessR (witnessA *ᵥ ((witnessM μ').pinv *ᵥ (witnessAᵀ *ᵥ witnessR))) =
      2 / (3 - μ' ^ 2) := by
  rw [witnessM_eq, pinv_diagonal_fin_two, witness_quad_diagonal, div_eq_mul_inv]

private lemma witness_fixedPoint_inv_set :
    {μ' : ℝ | 0 ≤ μ' ∧ μ' ^ 2 =
      dotProduct witnessR (witnessA *ᵥ ((witnessM μ')⁻¹ *ᵥ (witnessAᵀ *ᵥ witnessR)))} =
      {Real.sqrt 2} := by
  ext μ'; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
  · rintro ⟨hμ'0, hfp⟩
    by_cases hdet : (witnessM μ').det = 0
    · rw [witnessM_inv_eq_zero_of_det_eq_zero hdet, Matrix.zero_mulVec, Matrix.mulVec_zero,
        dotProduct_zero] at hfp
      rw [witnessM_det, hfp] at hdet; norm_num at hdet
    · have hmul : (3 - μ' ^ 2) * (1 - μ' ^ 2) ≠ 0 := by rwa [← witnessM_det]
      have h3 : 3 - μ' ^ 2 ≠ 0 := left_ne_zero_of_mul hmul
      have h1 : 1 - μ' ^ 2 ≠ 0 := right_ne_zero_of_mul hmul
      rw [witness_rhsInv_eq_of_ne h3 h1, eq_div_iff h3] at hfp
      rcases mul_eq_zero.mp (show (μ' ^ 2 - 1) * (μ' ^ 2 - 2) = 0 by linarith) with h | h
      · exfalso; apply h1; linarith
      · exact (sq_eq_sq₀ hμ'0 (Real.sqrt_nonneg 2)).mp
          (by rw [Real.sq_sqrt (by norm_num)]; linarith)
  · rintro rfl; refine ⟨Real.sqrt_nonneg 2, ?_⟩
    have h3 : 3 - Real.sqrt 2 ^ 2 ≠ 0 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    have h1 : 1 - Real.sqrt 2 ^ 2 ≠ 0 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [witness_rhsInv_eq_of_ne h3 h1, Real.sq_sqrt (by norm_num)]; norm_num

private lemma witness_fixedPoint_pinv_isLeast :
    IsLeast {μ' : ℝ | 0 ≤ μ' ∧ μ' ^ 2 =
      dotProduct witnessR (witnessA *ᵥ ((witnessM μ').pinv *ᵥ (witnessAᵀ *ᵥ witnessR)))} 1 := by
  refine ⟨⟨zero_le_one, by rw [witness_rhsPinv_eq]; norm_num⟩, ?_⟩
  rintro μ' ⟨hμ'0, hfp⟩; rw [witness_rhsPinv_eq] at hfp
  by_cases h3 : 3 - μ' ^ 2 = 0
  · rw [h3, div_zero] at hfp; rw [hfp] at h3; norm_num at h3
  · rw [eq_div_iff h3] at hfp
    rcases mul_eq_zero.mp (show (μ' ^ 2 - 1) * (μ' ^ 2 - 2) = 0 by linarith) with h | h
    · exact ((sq_eq_sq₀ hμ'0 zero_le_one).mp (by linarith)).ge
    · nlinarith

/-- Rank-deficient `2 × 2` counterexample to the unguarded inverse fixed-point backward-error
equation and its Moore–Penrose pseudoinverse repair: at
`μ = Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) = 1 = ‖WithLp.toLp 2 r‖`, the
matrix `M(μ) = Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - μ ^ 2) • 1` is singular (`(M μ).det = 0`,
`¬ IsUnit (M μ).det`), totalized `Matrix.inv` yields `(M μ)⁻¹ = 0` so
`μ ^ 2 ≠ r ⬝ᵥ (A *ᵥ ((M μ)⁻¹ *ᵥ (Aᵀ *ᵥ r)))`, and the least nonnegative fixed point with `.inv`
is `Real.sqrt 2 ≠ μ`; replacing `.inv` by `Matrix.pinv` restores exact equality at `μ` and makes
`μ` the least nonnegative fixed point. -/
theorem exists_cor_backward_error_fixed_point_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (r : Fin 2 → ℝ),
      let μ : ℝ := Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r)
      let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
        fun μ' ↦ Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - μ' ^ 2) • 1
      let rhsInv : ℝ → ℝ :=
        fun μ' ↦ dotProduct r (A *ᵥ ((M μ')⁻¹ *ᵥ (Aᵀ *ᵥ r)))
      let rhsPinv : ℝ → ℝ :=
        fun μ' ↦ dotProduct r (A *ᵥ ((M μ').pinv *ᵥ (Aᵀ *ᵥ r)))
      μ = 1 ∧
      (M μ).det = 0 ∧
      ¬ IsUnit (M μ).det ∧
      (M μ)⁻¹ = 0 ∧
      μ ^ 2 ≠ rhsInv μ ∧
      IsLeast {μ' : ℝ | 0 ≤ μ' ∧ μ' ^ 2 = rhsInv μ'} (Real.sqrt 2) ∧
      Real.sqrt 2 ≠ μ ∧
      μ ^ 2 = rhsPinv μ ∧
      IsLeast {μ' : ℝ | 0 ≤ μ' ∧ μ' ^ 2 = rhsPinv μ'} μ := by
  refine ⟨witnessA, witnessR, ?_⟩
  dsimp only
  rw [witness_lsBinaryBackwardError_eq]
  change (1 : ℝ) = 1 ∧ (witnessM 1).det = 0 ∧ ¬ IsUnit (witnessM 1).det ∧ (witnessM 1)⁻¹ = 0 ∧
    (1 : ℝ) ^ 2 ≠ dotProduct witnessR
      (witnessA *ᵥ ((witnessM 1)⁻¹ *ᵥ (witnessAᵀ *ᵥ witnessR))) ∧
    IsLeast {μ' : ℝ | 0 ≤ μ' ∧ μ' ^ 2 =
      dotProduct witnessR (witnessA *ᵥ ((witnessM μ')⁻¹ *ᵥ (witnessAᵀ *ᵥ witnessR)))}
      (Real.sqrt 2) ∧
    Real.sqrt 2 ≠ 1 ∧
    (1 : ℝ) ^ 2 = dotProduct witnessR
      (witnessA *ᵥ ((witnessM 1).pinv *ᵥ (witnessAᵀ *ᵥ witnessR))) ∧
    IsLeast {μ' : ℝ | 0 ≤ μ' ∧ μ' ^ 2 =
      dotProduct witnessR (witnessA *ᵥ ((witnessM μ').pinv *ᵥ (witnessAᵀ *ᵥ witnessR)))} 1
  have hdet1 : (witnessM 1).det = 0 := by rw [witnessM_det]; norm_num
  have hinv1 : (witnessM 1)⁻¹ = 0 := witnessM_inv_eq_zero_of_det_eq_zero hdet1
  have hneInv1 : (1 : ℝ) ^ 2 ≠
      dotProduct witnessR (witnessA *ᵥ ((witnessM 1)⁻¹ *ᵥ (witnessAᵀ *ᵥ witnessR))) := by
    rw [hinv1, Matrix.zero_mulVec, Matrix.mulVec_zero, dotProduct_zero]; norm_num
  have hsqrt2_ne : Real.sqrt 2 ≠ 1 := fun h ↦ by
    have hsq := congrArg (· ^ 2) h; rw [Real.sq_sqrt (by norm_num), one_pow] at hsq; norm_num at hsq
  exact ⟨rfl, hdet1, hdet1 ▸ not_isUnit_zero, hinv1, hneInv1,
    witness_fixedPoint_inv_set ▸ isLeast_singleton, hsqrt2_ne,
    by rw [witness_rhsPinv_eq]; norm_num, witness_fixedPoint_pinv_isLeast⟩

end FixedPointCounterexample

/-! ### 3. Counterexample 2: Single-Right-Hand-Side Optimal Direction Formula -/

section SingleRhsDirectionCounterexample

private lemma norm_witnessA_mulVec_add_smul (p : Fin 2 → ℝ) (c : ℝ) :
    ‖WithLp.toLp 2 (witnessA *ᵥ p + c • witnessR)‖ = |Real.sqrt 2 * p 0 + c| := by
  have hvec : witnessA *ᵥ p + c • witnessR = ![Real.sqrt 2 * p 0 + c, 0] := by
    rw [witnessA_mulVec]; ext i; fin_cases i <;> simp [witnessR_def]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    (by rw [hvec, EuclideanSpace.norm_sq_eq]; simp [sq_abs])

private lemma single_rhs_rayleigh_le_one (p : Fin 2 → ℝ) :
    2 * |dotProduct p (witnessAᵀ *ᵥ witnessR)| /
      (‖WithLp.toLp 2 (witnessA *ᵥ p + witnessR)‖ +
        ‖WithLp.toLp 2 (witnessA *ᵥ p - witnessR)‖) ≤ 1 := by
  let u : ℝ := Real.sqrt 2 * p 0
  have hdot : dotProduct p (witnessAᵀ *ᵥ witnessR) = u := by
    rw [witnessA_transpose_mulVec_witnessR]; simp [u, dotProduct]; ring
  have hnum : 2 * |u| ≤ |u + 1| + |u - 1| := by
    have h := abs_add_le (u + 1) (u - 1)
    rwa [show (u + 1) + (u - 1) = 2 * u by ring, abs_mul, abs_of_pos two_pos] at h
  have hden : (2 : ℝ) ≤ |u + 1| + |u - 1| := by
    have h := abs_add_le (u + 1) (-(u - 1)); rw [abs_neg] at h
    rwa [show (u + 1) + -(u - 1) = (2 : ℝ) by ring, abs_of_pos two_pos] at h
  have hadd : ‖WithLp.toLp 2 (witnessA *ᵥ p + witnessR)‖ = |u + 1| := by
    simpa only [one_smul] using norm_witnessA_mulVec_add_smul p 1
  have hsub : ‖WithLp.toLp 2 (witnessA *ᵥ p - witnessR)‖ = |u - 1| := by
    simpa only [sub_eq_add_neg, neg_one_smul, ← sub_eq_add_neg] using
      norm_witnessA_mulVec_add_smul p (-1)
  rw [hdot, hadd, hsub]
  exact div_le_one_of_le₀ hnum (by linarith)

private lemma witness_single_rhs_obj_one :
    2 * |dotProduct witnessR (witnessAᵀ *ᵥ witnessR)| /
      (‖WithLp.toLp 2 (witnessA *ᵥ witnessR + witnessR)‖ +
        ‖WithLp.toLp 2 (witnessA *ᵥ witnessR - witnessR)‖) = 1 := by
  have hadd : ‖WithLp.toLp 2 (witnessA *ᵥ witnessR + witnessR)‖ = |Real.sqrt 2 * witnessR 0 + 1| :=
    by simpa only [one_smul] using norm_witnessA_mulVec_add_smul witnessR 1
  have hsub : ‖WithLp.toLp 2 (witnessA *ᵥ witnessR - witnessR)‖ = |Real.sqrt 2 * witnessR 0 - 1| :=
    by simpa only [sub_eq_add_neg, neg_one_smul] using norm_witnessA_mulVec_add_smul witnessR (-1)
  have hdot : dotProduct witnessR (witnessAᵀ *ᵥ witnessR) = Real.sqrt 2 := by
    rw [witnessA_transpose_mulVec_witnessR]; simp [witnessR_def, dotProduct]
  have hmul : Real.sqrt 2 * witnessR 0 = Real.sqrt 2 := by simp [witnessR_def]
  have h1lt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  rw [hadd, hsub, hdot, hmul, abs_of_pos (by positivity), abs_of_pos (by linarith),
    abs_of_pos (by linarith)]
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]; ring

/-- Rank-deficient `2 × 2` counterexample to the unguarded inverse optimal-direction formula for
single-right-hand-side least-squares backward error and its Moore–Penrose pseudoinverse repair: for
`(A, r)` with `0 < μ = 1`, the variational supremum over unit vectors equals `μ`, yet
`M₀ = Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - μ ^ 2) • 1` is singular and totalized `Matrix.inv`
produces `pHat_inv = 0` and normalized `p_inv = 0` (`‖WithLp.toLp 2 p_inv‖ = 0 ≠ 1`, objective
`0 ≠ μ`), whereas `Matrix.pinv` yields `pHat_pinv ≠ 0` whose unit normalization `p_pinv` attains
the exact backward error `μ`. -/
theorem exists_thm_main_single_rhs_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (r : Fin 2 → ℝ),
      let μ : ℝ := Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r)
      let M0 : Matrix (Fin 2) (Fin 2) ℝ :=
        Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - μ ^ 2) • 1
      let pHatInv : Fin 2 → ℝ := M0⁻¹ *ᵥ (Aᵀ *ᵥ r)
      let pInv : Fin 2 → ℝ := (‖WithLp.toLp 2 pHatInv‖)⁻¹ • pHatInv
      let pHatPinv : Fin 2 → ℝ := M0.pinv *ᵥ (Aᵀ *ᵥ r)
      let pPinv : Fin 2 → ℝ := (‖WithLp.toLp 2 pHatPinv‖)⁻¹ • pHatPinv
      0 < μ ∧
      μ = 1 ∧
      ¬ IsUnit M0.det ∧
      pHatInv = 0 ∧
      pInv = 0 ∧
      ‖WithLp.toLp 2 pInv‖ ≠ 1 ∧
      2 * |dotProduct pInv (Aᵀ *ᵥ r)| /
        (‖WithLp.toLp 2 (A *ᵥ pInv + r)‖ + ‖WithLp.toLp 2 (A *ᵥ pInv - r)‖) ≠ μ ∧
      pHatPinv ≠ 0 ∧
      ‖WithLp.toLp 2 pPinv‖ = 1 ∧
      2 * |dotProduct pPinv (Aᵀ *ᵥ r)| /
        (‖WithLp.toLp 2 (A *ᵥ pPinv + r)‖ + ‖WithLp.toLp 2 (A *ᵥ pPinv - r)‖) = μ ∧
      sSup {x : ℝ | ∃ p : Fin 2 → ℝ, ‖WithLp.toLp 2 p‖ = 1 ∧
        x = 2 * |dotProduct p (Aᵀ *ᵥ r)| /
          (‖WithLp.toLp 2 (A *ᵥ p + r)‖ + ‖WithLp.toLp 2 (A *ᵥ p - r)‖)} = μ := by
  refine ⟨witnessA, witnessR, ?_⟩; dsimp only; rw [witness_lsBinaryBackwardError_eq]
  set M0 : Matrix (Fin 2) (Fin 2) ℝ :=
    witnessAᵀ * witnessA + (‖WithLp.toLp 2 witnessR‖ ^ 2 - (1 : ℝ) ^ 2) • 1
  set pHatInv : Fin 2 → ℝ := M0⁻¹ *ᵥ (witnessAᵀ *ᵥ witnessR)
  set pInv : Fin 2 → ℝ := (‖WithLp.toLp 2 pHatInv‖)⁻¹ • pHatInv
  set pHatPinv : Fin 2 → ℝ := M0.pinv *ᵥ (witnessAᵀ *ᵥ witnessR)
  set pPinv : Fin 2 → ℝ := (‖WithLp.toLp 2 pHatPinv‖)⁻¹ • pHatPinv
  have hM0 : M0 = witnessM 1 := rfl
  have hdet0 : M0.det = 0 := by rw [hM0, witnessM_det]; norm_num
  have hpHatInv : pHatInv = 0 := by
    dsimp [pHatInv]
    rw [hM0, witnessM_inv_eq_zero_of_det_eq_zero (hM0 ▸ hdet0), Matrix.zero_mulVec]
  have hpInv : pInv = 0 := by dsimp [pInv]; rw [hpHatInv, smul_zero]
  have hpInvObj : 2 * |dotProduct pInv (witnessAᵀ *ᵥ witnessR)| /
      (‖WithLp.toLp 2 (witnessA *ᵥ pInv + witnessR)‖ +
        ‖WithLp.toLp 2 (witnessA *ᵥ pInv - witnessR)‖) ≠ 1 := by
    rw [hpInv, zero_dotProduct, abs_zero, mul_zero, zero_div]; exact zero_ne_one
  have hpHatPinv_eq : pHatPinv = ![1 / Real.sqrt 2, 0] := by
    dsimp [pHatPinv]
    rw [hM0, witnessM_eq, pinv_diagonal_fin_two, witnessA_transpose_mulVec_witnessR]
    ext i; fin_cases i
    · have h : (3 - (1 : ℝ) ^ 2)⁻¹ * Real.sqrt 2 = 1 / Real.sqrt 2 := by
        have hne : Real.sqrt 2 ≠ 0 := by positivity
        field_simp [hne]; rw [Real.sq_sqrt (by norm_num)]; norm_num
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    · simp [Matrix.mulVec, dotProduct]
  have hpPinv_eq : pPinv = witnessR := by
    have hnorm : ‖WithLp.toLp 2 pHatPinv‖ = 1 / Real.sqrt 2 := by
      rw [hpHatPinv_eq]
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [EuclideanSpace.norm_sq_eq]; simp)
    dsimp [pPinv]; rw [hnorm, hpHatPinv_eq]; have hne : Real.sqrt 2 ≠ 0 := by positivity
    ext i; fin_cases i <;> simp [witnessR_def, hne]
  exact ⟨one_pos, rfl, hdet0 ▸ not_isUnit_zero, hpHatInv, hpInv,
    by rw [hpInv, WithLp.toLp_zero, norm_zero]; exact zero_ne_one, hpInvObj,
    by rw [hpHatPinv_eq]; intro h0; have h00 := congrFun h0 0; simp at h00,
    hpPinv_eq ▸ norm_witnessR, hpPinv_eq ▸ witness_single_rhs_obj_one,
    le_antisymm (Real.sSup_le (by rintro _ ⟨p, _, rfl⟩; exact single_rhs_rayleigh_le_one p)
      zero_le_one) (le_csSup ⟨1, by rintro _ ⟨p, _, rfl⟩; exact single_rhs_rayleigh_le_one p⟩
      ⟨witnessR, norm_witnessR, witness_single_rhs_obj_one.symm⟩)⟩

end SingleRhsDirectionCounterexample

end Papers.arxiv_2605_09211
