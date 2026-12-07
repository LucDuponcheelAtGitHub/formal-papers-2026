module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Outrata, Aman Rani, "Spectral
   analysis of a class of IRK stage preconditioners for linear wave equations",
   arXiv:2609.34620, https://arxiv.org/abs/2609.34620. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Papers.arxiv_2609_34620.StageSystem

/-!
# Modal Transform Norms, Block-Kronecker Conditioning, and Eigenbasis Scaling Bounds

This module establishes the exact Euclidean operator $\ell_2$ norms and spectral condition numbers
of the $2 \times 2$ modal similarity transform $F_\lambda$ and its inverse $F_\lambda^{-1}$,
develops an operator $\ell_2$ norm and condition-number calculus for reindexed matrices,
permutation matrices, block-diagonal matrices, two-block diagonal matrices, and identity Kronecker
products (including $\mathcal{V} = I_s \otimes I_2 \otimes V$ and $\Pi$), and proves the exact
modal scaling identity and scaling bound for the modal transform family $\{F_{\lambda_k}\}_k$ in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_34620.conjTranspose_modeTransformTwo_mul_self`,
  `Papers.arxiv_2609_34620.modeTransformTwoInv_mul_conjTranspose_self`,
  `Papers.arxiv_2609_34620.l2_opNorm_modeTransformTwo`,
  `Papers.arxiv_2609_34620.l2_opNorm_modeTransformTwoInv`,
  `Papers.arxiv_2609_34620.l2_opNorm_inv_modeTransformTwo`,
  `Papers.arxiv_2609_34620.l2CondNumber_modeTransformTwo`: Gram diagonalization and exact
  Euclidean operator $\ell_2$ norms and condition number of $F_\lambda$ and $F_\lambda^{-1}$.
* `Papers.arxiv_2609_34620.modeTransformTwo_opNorm_ne_printed`,
  `Papers.arxiv_2609_34620.exists_spd_pencil_modeTransformTwo_opNorm_ne_printed`: counterexample
  witnesses for the inverted $\sqrt{2}$ factors in the printed formulas for $\|F_\lambda\|_2$ and
  $\|F_\lambda^{-1}\|_2$.
* `Papers.arxiv_2609_34620.l2_opNorm_submatrix_equiv`,
  `Papers.arxiv_2609_34620.l2CondNumber_submatrix_equiv`,
  `Papers.arxiv_2609_34620.l2_opNorm_blockDiagonal`,
  `Papers.arxiv_2609_34620.l2CondNumber_blockDiagonal`,
  `Papers.arxiv_2609_34620.l2_opNorm_fromBlocks_zero`,
  `Papers.arxiv_2609_34620.l2_opNorm_one_kronecker`,
  `Papers.arxiv_2609_34620.l2CondNumber_stageWaveBlockLift`: Euclidean operator $\ell_2$ norm and
  conditioning invariance under equivalences, permutations, block-diagonalization, and Kronecker
  stage-companion lifts.
* `Papers.arxiv_2609_34620.lamMaxNorm`, `Papers.arxiv_2609_34620.lamMinNorm`,
  `Papers.arxiv_2609_34620.modalScalingFactor`,
  `Papers.arxiv_2609_34620.mul_sup_modeTransformTwo_eq_modalScalingFactor`,
  `Papers.arxiv_2609_34620.div_sup_inf_modeTransformTwo_le_modalScalingFactor`: extremal pencil
  eigenvalue magnitudes, the four-branch modal scaling factor, exact product identity for
  $(\max_k \|F_{\lambda_k}^{-1}\|_2)(\max_k \|F_{\lambda_k}\|_2)$, and the upper bound on
  $(\max_k \|F_{\lambda_k}\|_2) / (\min_k \|F_{\lambda_k}\|_2)$.

## Source correspondence

* Eq. (13) (`arXiv:2609.34620v1`, Section 2, lines 403–407):
  `conjTranspose_modeTransformTwo_mul_self`,
  `modeTransformTwoInv_mul_conjTranspose_self`, `l2_opNorm_modeTransformTwo`,
  `l2_opNorm_modeTransformTwoInv`, `l2_opNorm_inv_modeTransformTwo`,
  `l2CondNumber_modeTransformTwo`, `l2CondNumber_modeTransformTwo_eq_max`,
  `modeTransformTwo_opNorm_ne_printed_of_ne_zero`, `modeTransformTwo_opNorm_ne_printed`,
  `exists_spd_pencil_modeTransformTwo_opNorm_ne_printed`.
* Eq. (19) (`arXiv:2609.34620v1`, Section 2,
  lines 333 and 396–401): `l2_opNorm_submatrix_equiv`, `l2CondNumber_submatrix_equiv`,
  `conjTranspose_submatrix_one_mul_self`, `submatrix_one_mul_conjTranspose_self`,
  `submatrix_one_mem_unitaryGroup`, `l2_opNorm_submatrix_one`, `l2_opNorm_submatrix_one_mul`,
  `l2_opNorm_mul_submatrix_one`, `conjTranspose_modePermMatrix_mul_self`,
  `modePermMatrix_mul_conjTranspose_self`, `l2_opNorm_modePermMatrix`,
  `l2_opNorm_modePermMatrix_mul`, `l2_opNorm_mul_modePermMatrix`, `l2_opNorm_blockDiagonal`,
  `inv_blockDiagonal_of_isUnit`, `isUnit_blockDiagonal_of_isUnit`, `l2_opNorm_blockDiagonal_inv`,
  `l2CondNumber_blockDiagonal`, `l2_opNorm_fromBlocks_zero`, `inv_fromBlocks_zero`,
  `l2_opNorm_fromBlocks_zero_inv`, `l2CondNumber_fromBlocks_zero`, `l2_opNorm_one_kronecker`,
  `l2CondNumber_one_kronecker`, `l2_opNorm_kronecker_one`, `l2CondNumber_kronecker_one`,
  `l2_opNorm_waveBlockLift`, `l2CondNumber_waveBlockLift`, `l2_opNorm_stageWaveBlockLift`,
  `l2CondNumber_stageWaveBlockLift`, `l2CondNumber_blockDiagonal_modeTransformTwo`,
  `l2CondNumber_blockDiagonal_one_kronecker_modeTransformTwo`.
* Eq. (20) (`arXiv:2609.34620v1`, Section 2, lines 409–413):
  `lamMaxNorm`, `lamMaxNorm_def`, `lamMinNorm`, `lamMinNorm_def`,
  `modalScalingFactor`, `modalScalingFactor_def`, `lamMinNorm_le_norm`, `norm_le_lamMaxNorm`,
  `lamMinNorm_pos`, `lamMaxNorm_pos`, `lamMinNorm_le_lamMaxNorm`, `one_le_modalScalingFactor`,
  `sup_opNorm_modeTransformTwo`, `inf_opNorm_modeTransformTwo`, `sup_opNorm_inv_modeTransformTwo`,
  `mul_sup_modeTransformTwo_eq_modalScalingFactor`,
  `div_sup_inf_modeTransformTwo_le_modalScalingFactor`,
  `div_sup_inf_modeTransformTwo_eq_one_of_one_le_norm`,
  `modalScalingFactor_eq_sqrt_lamMaxNorm_of_one_le_norm`,
  `div_sup_inf_lt_modalScalingFactor_of_one_le_norm`.

## Formalization Notes

* In `arXiv:2609.34620v1`, Section 2, lines 404–406, the displayed Euclidean operator norms of
  $F_{\theta_k}$ and $F_{\theta_k}^{-1}$ place the factor $\sqrt{2}$ in the opposite position:
  $\|F_{\theta_k}\|_2$ is printed as $1 / (\sqrt{2} \min\{1, |\sqrt{\lambda_k}|\})$ rather than
  $\sqrt{2} / \min\{1, \sqrt{|\lambda_k|}\}$, and $\|F_{\theta_k}^{-1}\|_2$ is printed as
  $\sqrt{2} \max\{1, |\sqrt{\lambda_k}|\}$ rather than
  $(1 / \sqrt{2}) \max\{1, \sqrt{|\lambda_k|}\}$ (the factors cancel in $\kappa_2(F_{\theta_k})$).
  The exact formulas are proved in `l2_opNorm_modeTransformTwo` and
  `l2_opNorm_inv_modeTransformTwo`, with disproof witnesses `modeTransformTwo_opNorm_ne_printed`
  and `exists_spd_pencil_modeTransformTwo_opNorm_ne_printed`.
-/

public section

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_34620

/-! ### Exact Operator $\ell_2$ Norms and Condition Number of $F_\lambda$ and $F_\lambda^{-1}$ -/

private lemma norm_fin_two_vec (a b : ℂ) : ‖![a, b]‖ = max ‖a‖ ‖b‖ := by
  refine le_antisymm ?_ (max_le (norm_le_pi_norm ![a, b] 0) (norm_le_pi_norm ![a, b] 1))
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg a))).mpr fun i ↦ ?_
  fin_cases i
  · exact le_max_left ‖a‖ ‖b‖
  · exact le_max_right ‖a‖ ‖b‖

private lemma star_mul_self_ofReal (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  rw [RCLike.star_def, RCLike.conj_mul]
  exact rfl

private lemma star_cpow_neg_half_mul_self {lam : ℂ} (hlam : lam ≠ 0) :
    star (lam ^ (-1 / 2 : ℂ)) * lam ^ (-1 / 2 : ℂ) = ((1 / ‖lam‖ : ℝ) : ℂ) := by
  have hmul : lam ^ (-1 / 2 : ℂ) * lam ^ (-1 / 2 : ℂ) = lam⁻¹ := by
    rw [← Complex.cpow_add _ _ hlam, show (-1 / 2 : ℂ) + (-1 / 2 : ℂ) = -1 by ring,
      Complex.cpow_neg_one]
  have hsq : ‖lam ^ (-1 / 2 : ℂ)‖ ^ 2 = 1 / ‖lam‖ := by
    rw [sq, ← norm_mul, hmul, norm_inv, one_div]
  rw [star_mul_self_ofReal, hsq]

private lemma cpow_half_mul_star_self {lam : ℂ} (hlam : lam ≠ 0) :
    lam ^ (1 / 2 : ℂ) * star (lam ^ (1 / 2 : ℂ)) = (‖lam‖ : ℂ) := by
  have hmul : lam ^ (1 / 2 : ℂ) * lam ^ (1 / 2 : ℂ) = lam := by
    rw [← Complex.cpow_add _ _ hlam, show (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 by ring,
      Complex.cpow_one]
  have hsq : ‖lam ^ (1 / 2 : ℂ)‖ ^ 2 = ‖lam‖ := by
    rw [sq, ← norm_mul, hmul]
  rw [mul_comm, star_mul_self_ofReal, hsq]

/-- Orthogonal-column Gram matrix identity $F_\lambda^{\mathrm{H}} F_\lambda = \mathrm{diag}(2,
2 / \|\lambda\|)$ for $\lambda \neq 0$. -/
theorem conjTranspose_modeTransformTwo_mul_self {lam : ℂ} (hlam : lam ≠ 0) :
    (modeTransformTwo lam)ᴴ * modeTransformTwo lam =
      Matrix.diagonal ![(2 : ℂ), ((2 / ‖lam‖ : ℝ) : ℂ)] := by
  have hc := star_cpow_neg_half_mul_self hlam
  have hI : star Complex.I * Complex.I = 1 := by
    rw [star_mul_self_ofReal]
    simp
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.conjTranspose_apply, modeTransformTwo_apply,
      Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, star_neg, neg_mul, mul_neg, neg_neg]
  · linear_combination 2 * hI
  · ring
  · ring
  · rw [hc]
    push_cast
    ring

/-- Orthogonal-row Gram matrix identity $F_\lambda^{-1} (F_\lambda^{-1})^{\mathrm{H}} =
\frac{1}{2} \mathrm{diag}(1, \|\lambda\|)$ for $\lambda \neq 0$. -/
theorem modeTransformTwoInv_mul_conjTranspose_self {lam : ℂ} (hlam : lam ≠ 0) :
    modeTransformTwoInv lam * (modeTransformTwoInv lam)ᴴ =
      (1 / 2 : ℂ) • Matrix.diagonal ![(1 : ℂ), ((‖lam‖ : ℝ) : ℂ)] := by
  have hd := cpow_half_mul_star_self hlam
  have hI : Complex.I * star Complex.I = 1 := by
    rw [mul_comm, star_mul_self_ofReal]
    simp
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.conjTranspose_apply, modeTransformTwoInv_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero, star_mul', star_div₀, star_one, star_ofNat, star_neg]
  · linear_combination (1 / 2 : ℂ) * hI
  · ring
  · ring
  · linear_combination (1 / 2 : ℂ) * hd

/-- Exact Euclidean operator $\ell_2$ norm
$\|F_\lambda\|_2 = \sqrt{2} / \min(1, \sqrt{\|\lambda\|})$ for $\lambda \neq 0$. -/
theorem l2_opNorm_modeTransformTwo {lam : ℂ} (hlam : lam ≠ 0) :
    ‖modeTransformTwo lam‖ = Real.sqrt 2 / min 1 (Real.sqrt ‖lam‖) := by
  have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  have hspos : 0 < Real.sqrt ‖lam‖ := Real.sqrt_pos.mpr hpos
  have hmin_pos : 0 < min 1 (Real.sqrt ‖lam‖) := lt_min zero_lt_one hspos
  have hgram := Matrix.l2_opNorm_conjTranspose_mul_self (modeTransformTwo lam)
  rw [conjTranspose_modeTransformTwo_mul_self hlam, Matrix.l2_opNorm_diagonal,
    norm_fin_two_vec] at hgram
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hnorm_div : ‖((2 / ‖lam‖ : ℝ) : ℂ)‖ = 2 / ‖lam‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm2, hnorm_div] at hgram
  have hrhs_sq : (Real.sqrt 2 / min 1 (Real.sqrt ‖lam‖)) ^ 2 = max 2 (2 / ‖lam‖) := by
    rcases le_total 1 (Real.sqrt ‖lam‖) with h1 | h1
    · have hlam_ge : 1 ≤ ‖lam‖ := by nlinarith [Real.sq_sqrt hpos.le]
      have hdiv_le : 2 / ‖lam‖ ≤ 2 := by
        rw [div_le_iff₀ hpos]
        linarith
      rw [min_eq_left h1, div_one, Real.sq_sqrt (by norm_num), max_eq_left hdiv_le]
    · have hlam_le : ‖lam‖ ≤ 1 := by nlinarith [Real.sq_sqrt hpos.le, hspos]
      have hdiv_ge : 2 ≤ 2 / ‖lam‖ := by
        rw [le_div_iff₀ hpos]
        linarith
      rw [min_eq_right h1, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hpos.le,
        max_eq_right hdiv_ge]
  have hsq : ‖modeTransformTwo lam‖ ^ 2 = (Real.sqrt 2 / min 1 (Real.sqrt ‖lam‖)) ^ 2 := by
    rw [sq, ← hgram, hrhs_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg 2) hmin_pos.le)).mp hsq

/-- Exact Euclidean operator $\ell_2$ norm $\|F_\lambda^{-1}\|_2 = (\sqrt{2} / 2) \max(1,
\sqrt{\|\lambda\|})$ of the explicit inverse matrix `modeTransformTwoInv` for $\lambda \neq 0$. -/
theorem l2_opNorm_modeTransformTwoInv {lam : ℂ} (hlam : lam ≠ 0) :
    ‖modeTransformTwoInv lam‖ = Real.sqrt 2 / 2 * max 1 (Real.sqrt ‖lam‖) := by
  have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  have hgram := Matrix.l2_opNorm_conjTranspose_mul_self (modeTransformTwoInv lam)ᴴ
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose,
    modeTransformTwoInv_mul_conjTranspose_self hlam, norm_smul, Matrix.l2_opNorm_diagonal,
    norm_fin_two_vec] at hgram
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h1 : ‖(1 : ℂ)‖ = 1 := by norm_num
  have hlam_norm : ‖((‖lam‖ : ℝ) : ℂ)‖ = ‖lam‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  rw [hhalf, h1, hlam_norm] at hgram
  have hrhs_sq : (Real.sqrt 2 / 2 * max 1 (Real.sqrt ‖lam‖)) ^ 2 = 1 / 2 * max 1 ‖lam‖ := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    rcases le_total 1 (Real.sqrt ‖lam‖) with hle | hle
    · have hlam_ge : 1 ≤ ‖lam‖ := by nlinarith [Real.sq_sqrt hpos.le]
      rw [max_eq_right hle, max_eq_right hlam_ge, Real.sq_sqrt hpos.le]
      ring
    · have hlam_le : ‖lam‖ ≤ 1 := by nlinarith [Real.sq_sqrt hpos.le, Real.sqrt_nonneg ‖lam‖]
      rw [max_eq_left hle, max_eq_left hlam_le]
      ring
  have hsq : ‖modeTransformTwoInv lam‖ ^ 2 =
      (Real.sqrt 2 / 2 * max 1 (Real.sqrt ‖lam‖)) ^ 2 := by
    rw [sq, ← hgram, hrhs_sq]
  have hrhs_nonneg : 0 ≤ Real.sqrt 2 / 2 * max 1 (Real.sqrt ‖lam‖) :=
    mul_nonneg (by positivity) (le_max_of_le_left zero_le_one)
  exact (sq_eq_sq₀ (norm_nonneg _) hrhs_nonneg).mp hsq

/-- Exact Euclidean operator $\ell_2$ norm $\|(F_\lambda)^{-1}\|_2 = (1 / \sqrt{2}) \max(1,
\sqrt{\|\lambda\|})$ for $\lambda \neq 0$. -/
theorem l2_opNorm_inv_modeTransformTwo {lam : ℂ} (hlam : lam ≠ 0) :
    ‖(modeTransformTwo lam)⁻¹‖ = 1 / Real.sqrt 2 * max 1 (Real.sqrt ‖lam‖) := by
  rw [inv_modeTransformTwo hlam, l2_opNorm_modeTransformTwoInv hlam]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  congr 1
  field_simp [hne]
  linarith [hsq2]

/-- Exact Euclidean spectral condition number $\kappa_2(F_\lambda) = \max(1, \sqrt{\|\lambda\|}) /
\min(1, \sqrt{\|\lambda\|})$ for $\lambda \neq 0$. -/
theorem l2CondNumber_modeTransformTwo {lam : ℂ} (hlam : lam ≠ 0) :
    (modeTransformTwo lam).l2CondNumber =
      max 1 (Real.sqrt ‖lam‖) / min 1 (Real.sqrt ‖lam‖) := by
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [Matrix.l2CondNumber_def, l2_opNorm_modeTransformTwo hlam, l2_opNorm_inv_modeTransformTwo hlam]
  field_simp [hne]

/-- Equivalent two-branch formula $\kappa_2(F_\lambda) = \max(\sqrt{\|\lambda\|},
1 / \sqrt{\|\lambda\|})$ for $\lambda \neq 0$. -/
theorem l2CondNumber_modeTransformTwo_eq_max {lam : ℂ} (hlam : lam ≠ 0) :
    (modeTransformTwo lam).l2CondNumber = max (Real.sqrt ‖lam‖) (1 / Real.sqrt ‖lam‖) := by
  rw [l2CondNumber_modeTransformTwo hlam]
  have hs : 0 < Real.sqrt ‖lam‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hlam)
  rcases le_total 1 (Real.sqrt ‖lam‖) with h1 | h1
  · have hinv_le : 1 / Real.sqrt ‖lam‖ ≤ Real.sqrt ‖lam‖ := by
      rw [div_le_iff₀ hs]
      nlinarith
    rw [max_eq_right h1, min_eq_left h1, div_one, max_eq_left hinv_le]
  · have hle_inv : Real.sqrt ‖lam‖ ≤ 1 / Real.sqrt ‖lam‖ := by
      rw [le_div_iff₀ hs]
      nlinarith
    rw [max_eq_left h1, min_eq_right h1, max_eq_right hle_inv]

/-- For every nonzero $\lambda \in \mathbb{C}$, the Euclidean operator $\ell_2$ norms of
$F_\lambda$ and $F_\lambda^{-1}$ differ from the expressions with inverted $\sqrt{2}$ factors. -/
theorem modeTransformTwo_opNorm_ne_printed_of_ne_zero {lam : ℂ} (hlam : lam ≠ 0) :
    ‖modeTransformTwo lam‖ ≠ 1 / (Real.sqrt 2 * min 1 (Real.sqrt ‖lam‖)) ∧
      ‖(modeTransformTwo lam)⁻¹‖ ≠ Real.sqrt 2 * max 1 (Real.sqrt ‖lam‖) := by
  have hs : 0 < Real.sqrt ‖lam‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hlam)
  have hmin : 0 < min 1 (Real.sqrt ‖lam‖) := lt_min zero_lt_one hs
  have hmax : 0 < max 1 (Real.sqrt ‖lam‖) := zero_lt_one.trans_le (le_max_left _ _)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [l2_opNorm_modeTransformTwo hlam]
    intro hEq
    have hmul : Real.sqrt 2 ^ 2 = 1 := by
      have hmin_ne : min 1 (Real.sqrt ‖lam‖) ≠ 0 := hmin.ne'
      field_simp [hne2, hmin_ne] at hEq
      linarith
    linarith [hsq2, hmul]
  · rw [l2_opNorm_inv_modeTransformTwo hlam]
    intro hEq
    have hmul : 1 = Real.sqrt 2 ^ 2 := by
      have hmax_ne : max 1 (Real.sqrt ‖lam‖) ≠ 0 := hmax.ne'
      field_simp [hne2, hmax_ne] at hEq
      linarith
    linarith [hsq2, hmul]

/-- Explicit numerical disproof at $\lambda = 4$ and $\lambda = 1$ showing that both printed
operator-norm formulas with inverted $\sqrt{2}$ factors fail. -/
theorem modeTransformTwo_opNorm_ne_printed :
    (let lam : ℂ := 4;
      lam ≠ 0 ∧
        ‖modeTransformTwo lam‖ ≠ 1 / (Real.sqrt 2 * min 1 (Real.sqrt ‖lam‖)) ∧
        ‖(modeTransformTwo lam)⁻¹‖ ≠ Real.sqrt 2 * max 1 (Real.sqrt ‖lam‖)) ∧
    (let lam : ℂ := 1;
      lam ≠ 0 ∧
        ‖modeTransformTwo lam‖ ≠ 1 / (Real.sqrt 2 * min 1 (Real.sqrt ‖lam‖)) ∧
        ‖(modeTransformTwo lam)⁻¹‖ ≠ Real.sqrt 2 * max 1 (Real.sqrt ‖lam‖)) := by
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  have h1 : (1 : ℂ) ≠ 0 := by norm_num
  exact ⟨⟨h4, modeTransformTwo_opNorm_ne_printed_of_ne_zero h4⟩,
    ⟨h1, modeTransformTwo_opNorm_ne_printed_of_ne_zero h1⟩⟩

private lemma posDef_diagonal_pos_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal ![a, b]).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isSymm_diagonal ![a, b]) fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h
    apply hx
    ext i
    fin_cases i <;> simp [h]
  have hval : star x ⬝ᵥ (Matrix.diagonal ![a, b] *ᵥ x) = a * x 0 ^ 2 + b * x 1 ^ 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [hval]
  rcases hne with h0 | h1
  · have hx0 : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
    nlinarith [sq_nonneg (x 1)]
  · have hx1 : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
    nlinarith [sq_nonneg (x 0)]

/-- Concrete $2 \times 2$ real symmetric positive-definite pencil $(M, E) = (I_2,
\mathrm{diag}(4, 1))$ realizing $\lambda_1 = 4$ and $\lambda_2 = 1$ and witnessing that both
printed operator-norm expressions fail at every mode of the pencil. -/
theorem exists_spd_pencil_modeTransformTwo_opNorm_ne_printed :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(4 : ℝ), 1]
    let lamM : Fin 2 → ℝ := ![(1 : ℝ), 1]
    let lamE : Fin 2 → ℝ := ![(4 : ℝ), 1]
    M.PosDef ∧ E.PosDef ∧ IsPencilDiagonalization M E 1 1 lamM lamE ∧
      ∀ k : Fin 2,
        let lam : ℂ := (genEigenvalue lamM lamE k : ℝ);
        lam ≠ 0 ∧
          ‖modeTransformTwo lam‖ ≠ 1 / (Real.sqrt 2 * min 1 (Real.sqrt ‖lam‖)) ∧
          ‖(modeTransformTwo lam)⁻¹‖ ≠ Real.sqrt 2 * max 1 (Real.sqrt ‖lam‖) := by
  intro M E lamM lamE
  have hM_eq : M = Matrix.diagonal ![(1 : ℝ), 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hMpos : M.PosDef := hM_eq ▸ posDef_diagonal_pos_two zero_lt_one zero_lt_one
  have hEpos : E.PosDef := posDef_diagonal_pos_two (by norm_num) zero_lt_one
  have hpencil : IsPencilDiagonalization M E 1 1 lamM lamE := by
    refine ⟨isUnit_one, isUnit_one, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [M, lamM]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [E, lamE]
  refine ⟨hMpos, hEpos, hpencil, fun k ↦ ?_⟩
  have hk_ne : ((genEigenvalue lamM lamE k : ℝ) : ℂ) ≠ 0 := by
    fin_cases k <;> simp [genEigenvalue_apply, lamM, lamE]
  exact ⟨hk_ne, modeTransformTwo_opNorm_ne_printed_of_ne_zero hk_ne⟩

/-! ### Reindexing, Permutation, Block-Diagonal, and Kronecker Conditioning Calculus -/

private noncomputable def reindexEuclidean {α β : Type*} (e : α ≃ β) (v : EuclideanSpace ℂ α) :
    EuclideanSpace ℂ β :=
  WithLp.toLp 2 (v.ofLp ∘ e.symm)

private lemma norm_reindexEuclidean {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (v : EuclideanSpace ℂ α) : ‖reindexEuclidean e v‖ = ‖v‖ := by
  have hsq : ‖reindexEuclidean e v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp e.symm (fun a ↦ ‖v.ofLp a‖ ^ 2)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma l2_opNorm_submatrix_equiv_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (A : Matrix m₂ n₂ ℂ) (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) :
    ‖A.submatrix e₁ e₂‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  set T₁ := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (A.submatrix e₁ e₂)
  set T₂ := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A
  refine ContinuousLinearMap.opNorm_le_bound T₁ (norm_nonneg T₂) fun v ↦ ?_
  have hEq : T₁ v = reindexEuclidean e₁.symm (T₂ (reindexEuclidean e₂ v)) := by
    apply WithLp.ofLp_injective 2
    ext i
    change ∑ j : n₁, A (e₁ i) (e₂ j) * v.ofLp j =
      ∑ k : n₂, A (e₁ i) k * v.ofLp (e₂.symm k)
    have hcomp := Equiv.sum_comp e₂.symm (fun j : n₁ ↦ A (e₁ i) (e₂ j) * v.ofLp j)
    refine hcomp.symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [e₂.apply_symm_apply]
  rw [hEq, norm_reindexEuclidean]
  exact (T₂.le_opNorm (reindexEuclidean e₂ v)).trans_eq (by rw [norm_reindexEuclidean])

/-- Reindexing rows and columns along bijections preserves the Euclidean operator $\ell_2$ norm. -/
theorem l2_opNorm_submatrix_equiv {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (A : Matrix m₂ n₂ ℂ) (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) :
    ‖A.submatrix e₁ e₂‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_submatrix_equiv_le A e₁ e₂) ?_
  have hsymm := l2_opNorm_submatrix_equiv_le (A.submatrix e₁ e₂) e₁.symm e₂.symm
  have hid : (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = A := by
    ext i j
    simp
  rwa [hid] at hsymm

private lemma submatrix_equiv_inv {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] (A : Matrix m₂ m₂ ℂ) (e : m₁ ≃ m₂) :
    (A.submatrix e e)⁻¹ = A⁻¹.submatrix e e := by
  by_cases hA : IsUnit A
  · apply Matrix.inv_eq_right_inv
    rw [Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA),
      Matrix.submatrix_one_equiv]
  · have hnot₂ : ¬ IsUnit A.det := mt A.isUnit_iff_isUnit_det.mpr hA
    have hnot₁ : ¬ IsUnit (A.submatrix e e).det := by
      rwa [Matrix.det_submatrix_equiv_self]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hnot₁, Matrix.nonsing_inv_apply_not_isUnit _ hnot₂]
    rfl

/-- Principal reindexing along an equivalence preserves the Euclidean condition number. -/
theorem l2CondNumber_submatrix_equiv {m₁ m₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (A : Matrix m₂ m₂ ℂ) (e : m₁ ≃ m₂) :
    (A.submatrix e e).l2CondNumber = A.l2CondNumber := by
  rw [Matrix.l2CondNumber_def, Matrix.l2CondNumber_def, submatrix_equiv_inv,
    l2_opNorm_submatrix_equiv, l2_opNorm_submatrix_equiv]

private lemma conjTranspose_submatrix_one {α β : Type*} [DecidableEq α] (e : β ≃ α) :
    ((1 : Matrix α α ℂ).submatrix e id)ᴴ = (1 : Matrix α α ℂ).submatrix id e := by
  ext i j
  simp [Matrix.one_apply, eq_comm]

/-- Column-orthonormality $P^{\mathrm{H}} P = I$ of a permutation matrix
$P = I.{\mathrm{submatrix}}(e, \mathrm{id})$. -/
theorem conjTranspose_submatrix_one_mul_self {α β : Type*} [DecidableEq α] [Fintype β]
    (e : β ≃ α) :
    ((1 : Matrix α α ℂ).submatrix e id)ᴴ * (1 : Matrix α α ℂ).submatrix e id = 1 := by
  classical
  ext i j
  rw [conjTranspose_submatrix_one, Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, Matrix.one_apply, id_eq, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (e.symm i)]
  · simp
  · intro b _ hb
    have hne : i ≠ e b := fun h ↦ hb (by rw [h, e.symm_apply_apply])
    simp [hne]
  · intro habs
    exact False.elim (habs (Finset.mem_univ _))

/-- Row-orthonormality $P P^{\mathrm{H}} = I$ of a permutation matrix
$P = I.{\mathrm{submatrix}}(e, \mathrm{id})$. -/
theorem submatrix_one_mul_conjTranspose_self {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] (e : β ≃ α) :
    (1 : Matrix α α ℂ).submatrix e id * ((1 : Matrix α α ℂ).submatrix e id)ᴴ = 1 := by
  have hid : (id : α → α) = ⇑(Equiv.refl α) := rfl
  rw [conjTranspose_submatrix_one, hid, Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl α), one_mul,
    Matrix.submatrix_one_equiv]

/-- Every square permutation matrix $(I_\alpha).{\mathrm{submatrix}}(e, \mathrm{id})$ belongs to
`Matrix.unitaryGroup α ℂ`. -/
theorem submatrix_one_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α] (e : α ≃ α) :
    (1 : Matrix α α ℂ).submatrix e id ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  exact submatrix_one_mul_conjTranspose_self e

/-- A permutation matrix on a nonempty index type has Euclidean operator $\ell_2$ norm $1$. -/
@[simp]
theorem l2_opNorm_submatrix_one {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] (e : β ≃ α) :
    ‖(1 : Matrix α α ℂ).submatrix e id‖ = 1 := by
  have hid : (id : α → α) = ⇑(Equiv.refl α) := rfl
  rw [hid, l2_opNorm_submatrix_equiv, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  simp

/-- Left multiplication by a permutation matrix preserves the Euclidean operator $\ell_2$ norm. -/
@[simp]
theorem l2_opNorm_submatrix_one_mul {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [Fintype γ] [DecidableEq γ] (e : β ≃ α) (B : Matrix α γ ℂ) :
    ‖(1 : Matrix α α ℂ).submatrix e id * B‖ = ‖B‖ := by
  have hmul : (1 : Matrix α α ℂ).submatrix e id * B = B.submatrix e (Equiv.refl γ) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [hmul, l2_opNorm_submatrix_equiv]

/-- Right multiplication by a permutation matrix preserves the Euclidean operator $\ell_2$ norm. -/
@[simp]
theorem l2_opNorm_mul_submatrix_one {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype γ] (B : Matrix γ β ℂ) (e : β ≃ α) :
    ‖B * (1 : Matrix α α ℂ).submatrix e id‖ = ‖B‖ := by
  have hmul : B * (1 : Matrix α α ℂ).submatrix e id = B.submatrix (Equiv.refl γ) e.symm := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, Matrix.one_apply, id_eq, mul_ite, mul_one, mul_zero,
      Equiv.refl_apply, ← e.eq_symm_apply]
    simp
  rw [hmul, l2_opNorm_submatrix_equiv]

/-- Column-orthonormality $\Pi^{\mathrm{H}} \Pi = I$ of the mode-grouping permutation $\Pi$. -/
@[simp]
theorem conjTranspose_modePermMatrix_mul_self (σ n : Type*) [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] :
    (modePermMatrix ℂ σ n)ᴴ * modePermMatrix ℂ σ n = 1 := by
  rw [modePermMatrix_def]
  exact conjTranspose_submatrix_one_mul_self (modePermEquiv σ n).symm

/-- Row-orthonormality $\Pi \Pi^{\mathrm{H}} = I$ of the mode-grouping permutation $\Pi$. -/
@[simp]
theorem modePermMatrix_mul_conjTranspose_self (σ n : Type*) [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] :
    modePermMatrix ℂ σ n * (modePermMatrix ℂ σ n)ᴴ = 1 := by
  rw [modePermMatrix_def]
  exact submatrix_one_mul_conjTranspose_self (modePermEquiv σ n).symm

/-- On nonempty stage and spatial index sets, the mode-grouping permutation $\Pi$ has Euclidean
operator $\ell_2$ norm $1$. -/
@[simp]
theorem l2_opNorm_modePermMatrix (σ n : Type*) [Fintype σ] [DecidableEq σ] [Nonempty σ]
    [Fintype n] [DecidableEq n] [Nonempty n] :
    ‖modePermMatrix ℂ σ n‖ = 1 := by
  rw [modePermMatrix_def]
  exact l2_opNorm_submatrix_one (modePermEquiv σ n).symm

/-- Left multiplication by $\Pi$ preserves the Euclidean operator $\ell_2$ norm. -/
@[simp]
theorem l2_opNorm_modePermMatrix_mul {σ n γ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] [Fintype γ] [DecidableEq γ]
    (B : Matrix ((σ × Fin 2) × n) γ ℂ) :
    ‖modePermMatrix ℂ σ n * B‖ = ‖B‖ := by
  rw [modePermMatrix_def]
  exact l2_opNorm_submatrix_one_mul (modePermEquiv σ n).symm B

/-- Right multiplication by $\Pi$ preserves the Euclidean operator $\ell_2$ norm. -/
@[simp]
theorem l2_opNorm_mul_modePermMatrix {σ n γ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] [Fintype γ]
    (B : Matrix γ (σ × (Fin 2 × n)) ℂ) :
    ‖B * modePermMatrix ℂ σ n‖ = ‖B‖ := by
  rw [modePermMatrix_def]
  exact l2_opNorm_mul_submatrix_one B (modePermEquiv σ n).symm

private noncomputable def blockSlice {o m : Type*} (v : EuclideanSpace ℂ (m × o)) (k : o) :
    EuclideanSpace ℂ m :=
  WithLp.toLp 2 (fun i : m ↦ v.ofLp (i, k))

private lemma norm_sq_eq_sum_blockSlice {o m : Type*} [Fintype o] [Fintype m]
    (v : EuclideanSpace ℂ (m × o)) :
    ‖v‖ ^ 2 = ∑ k : o, ‖blockSlice v k‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, blockSlice]
  rw [Fintype.sum_prod_type_right]

private lemma blockSlice_toEuclideanLin_blockDiagonal {o m : Type*} [Fintype o] [DecidableEq o]
    [Fintype m] [DecidableEq m] (B : o → Matrix m m ℂ) (v : EuclideanSpace ℂ (m × o)) (k : o) :
    blockSlice ((Matrix.blockDiagonal B).toEuclideanLin v) k =
      (B k).toEuclideanLin (blockSlice v k) := by
  apply WithLp.ofLp_injective 2
  ext i
  change ∑ jk : m × o, Matrix.blockDiagonal B (i, k) jk * v.ofLp jk =
    ∑ j : m, B k i j * v.ofLp (j, k)
  rw [Fintype.sum_prod_type_right]
  simp [Matrix.blockDiagonal_apply]

/-- The Euclidean operator $\ell_2$ norm of a finite nonempty block-diagonal matrix equals the
supremum of the Euclidean operator $\ell_2$ norms of its diagonal blocks. -/
theorem l2_opNorm_blockDiagonal {o m : Type*} [Fintype o] [DecidableEq o] [Nonempty o]
    [Fintype m] [DecidableEq m] (B : o → Matrix m m ℂ) :
    ‖Matrix.blockDiagonal B‖ = sSup (Set.range fun k : o ↦ ‖B k‖) := by
  set S : ℝ := sSup (Set.range fun k : o ↦ ‖B k‖)
  have hbdd : BddAbove (Set.range fun k : o ↦ ‖B k‖) := (Set.finite_range _).bddAbove
  have hS_ge : ∀ k : o, ‖B k‖ ≤ S := fun k ↦ le_csSup hbdd ⟨k, rfl⟩
  obtain ⟨k₀⟩ := ‹Nonempty o›
  have hS_nonneg : 0 ≤ S := (norm_nonneg (B k₀)).trans (hS_ge k₀)
  refine le_antisymm ?_ ?_
  · rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hS_nonneg fun v ↦ ?_
    have hv_sq : ‖(Matrix.toEuclideanCLM (n := m × o) (𝕜 := ℂ) (Matrix.blockDiagonal B)) v‖ ^ 2 ≤
        (S * ‖v‖) ^ 2 := by
      have hact : (Matrix.toEuclideanCLM (n := m × o) (𝕜 := ℂ) (Matrix.blockDiagonal B)) v =
          (Matrix.blockDiagonal B).toEuclideanLin v := rfl
      rw [hact, norm_sq_eq_sum_blockSlice, mul_pow, norm_sq_eq_sum_blockSlice, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [blockSlice_toEuclideanLin_blockDiagonal]
      have hk : ‖(B k).toEuclideanLin (blockSlice v k)‖ ≤ S * ‖blockSlice v k‖ := by
        have h1 := (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) (B k)).le_opNorm (blockSlice v k)
        have h2 : ‖Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) (B k)‖ = ‖B k‖ := rfl
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (hS_ge k) (norm_nonneg _))
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hS_nonneg (norm_nonneg _))).mpr hk |>.trans_eq
        (mul_pow S _ 2)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hS_nonneg (norm_nonneg _))).mp hv_sq
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (Matrix.blockDiagonal B)) fun u ↦ ?_
    let w : EuclideanSpace ℂ (m × o) :=
      WithLp.toLp 2 (fun ik : m × o ↦ if ik.2 = k then u.ofLp ik.1 else 0)
    have hslice_w : blockSlice w k = u := by
      apply WithLp.ofLp_injective 2
      ext i
      simp [blockSlice, w]
    have hw_norm : ‖w‖ = ‖u‖ := by
      have hsq : ‖w‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [norm_sq_eq_sum_blockSlice, Finset.sum_eq_single k]
        · rw [hslice_w]
        · intro k' _ hk'
          have h0 : blockSlice w k' = 0 := by
            apply WithLp.ofLp_injective 2
            ext i
            simp [blockSlice, w, hk']
          rw [h0, norm_zero, sq, mul_zero]
        · intro hk_abs
          exact False.elim (hk_abs (Finset.mem_univ k))
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hslice_eq : blockSlice ((Matrix.blockDiagonal B).toEuclideanLin w) k =
        (B k).toEuclideanLin u := by
      rw [blockSlice_toEuclideanLin_blockDiagonal, hslice_w]
    have hle_slice : ‖(B k).toEuclideanLin u‖ ≤ ‖(Matrix.blockDiagonal B).toEuclideanLin w‖ := by
      have hsq : ‖(B k).toEuclideanLin u‖ ^ 2 ≤
          ‖(Matrix.blockDiagonal B).toEuclideanLin w‖ ^ 2 := by
        rw [← hslice_eq, norm_sq_eq_sum_blockSlice]
        exact Finset.single_le_sum
          (f := fun k' : o ↦ ‖blockSlice ((Matrix.blockDiagonal B).toEuclideanLin w) k'‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hbound :=
      (Matrix.toEuclideanCLM (n := m × o) (𝕜 := ℂ) (Matrix.blockDiagonal B)).le_opNorm w
    exact hle_slice.trans (hbound.trans_eq (by rw [Matrix.l2_opNorm_toEuclideanCLM, hw_norm]))

/-- Nonsingular inverse of a block-diagonal matrix with invertible diagonal blocks. -/
theorem inv_blockDiagonal_of_isUnit {o m : Type*} [Fintype o] [DecidableEq o]
    [Fintype m] [DecidableEq m] {B : o → Matrix m m ℂ} (hB : ∀ k, IsUnit (B k)) :
    (Matrix.blockDiagonal B)⁻¹ = Matrix.blockDiagonal fun k ↦ (B k)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.blockDiagonal_mul]
  have h1 : (fun k : o ↦ B k * (B k)⁻¹) = (1 : o → Matrix m m ℂ) :=
    funext fun k ↦ Matrix.mul_nonsing_inv (B k) ((B k).isUnit_iff_isUnit_det.mp (hB k))
  rw [h1, Matrix.blockDiagonal_one]

/-- A block-diagonal matrix whose diagonal blocks are invertible is invertible. -/
theorem isUnit_blockDiagonal_of_isUnit {o m : Type*} [Fintype o] [DecidableEq o]
    [Fintype m] [DecidableEq m] {B : o → Matrix m m ℂ} (hB : ∀ k, IsUnit (B k)) :
    IsUnit (Matrix.blockDiagonal B) := by
  rw [(Matrix.blockDiagonal B).isUnit_iff_isUnit_det, Matrix.det_blockDiagonal,
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro k _
  exact isUnit_iff_ne_zero.mp ((B k).isUnit_iff_isUnit_det.mp (hB k))

/-- Euclidean operator $\ell_2$ norm of the inverse of a block-diagonal matrix with invertible
diagonal blocks. -/
theorem l2_opNorm_blockDiagonal_inv {o m : Type*} [Fintype o] [DecidableEq o] [Nonempty o]
    [Fintype m] [DecidableEq m] {B : o → Matrix m m ℂ} (hB : ∀ k, IsUnit (B k)) :
    ‖(Matrix.blockDiagonal B)⁻¹‖ = sSup (Set.range fun k : o ↦ ‖(B k)⁻¹‖) := by
  rw [inv_blockDiagonal_of_isUnit hB, l2_opNorm_blockDiagonal]

/-- Euclidean spectral condition number of a block-diagonal matrix with invertible blocks. -/
theorem l2CondNumber_blockDiagonal {o m : Type*} [Fintype o] [DecidableEq o] [Nonempty o]
    [Fintype m] [DecidableEq m] {B : o → Matrix m m ℂ} (hB : ∀ k, IsUnit (B k)) :
    (Matrix.blockDiagonal B).l2CondNumber =
      sSup (Set.range fun k : o ↦ ‖B k‖) * sSup (Set.range fun k : o ↦ ‖(B k)⁻¹‖) := by
  rw [Matrix.l2CondNumber_def, l2_opNorm_blockDiagonal, l2_opNorm_blockDiagonal_inv hB]

private lemma norm_sq_sum_inl_inr {α β : Type*} [Fintype α] [Fintype β]
    (v : EuclideanSpace ℂ (α ⊕ β)) :
    ‖v‖ ^ 2 = ‖(WithLp.toLp 2 fun i : α ↦ v.ofLp (Sum.inl i) : EuclideanSpace ℂ α)‖ ^ 2 +
      ‖(WithLp.toLp 2 fun j : β ↦ v.ofLp (Sum.inr j) : EuclideanSpace ℂ β)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  exact Fintype.sum_sum_type _

/-- The Euclidean operator $\ell_2$ norm of a two-block diagonal matrix
$\mathrm{fromBlocks}(B_1, 0, 0, B_2)$ equals $\max(\|B_1\|_2, \|B_2\|_2)$. -/
theorem l2_opNorm_fromBlocks_zero {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (B₁ : Matrix m₁ n₁ ℂ) (B₂ : Matrix m₂ n₂ ℂ) :
    ‖Matrix.fromBlocks B₁ 0 0 B₂‖ = max ‖B₁‖ ‖B₂‖ := by
  set M := Matrix.fromBlocks B₁ 0 0 B₂
  set T := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M
  set T₁ := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) B₁
  set T₂ := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) B₂
  have hM : ‖M‖ = ‖T‖ := rfl
  have hB₁ : ‖B₁‖ = ‖T₁‖ := rfl
  have hB₂ : ‖B₂‖ = ‖T₂‖ := rfl
  rw [hM, hB₁, hB₂]
  set C := max ‖T₁‖ ‖T₂‖
  have hC_nonneg : 0 ≤ C := le_max_of_le_left (norm_nonneg T₁)
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine ContinuousLinearMap.opNorm_le_bound T hC_nonneg fun v ↦ ?_
    set v₁ : EuclideanSpace ℂ n₁ := WithLp.toLp 2 fun j ↦ v.ofLp (Sum.inl j)
    set v₂ : EuclideanSpace ℂ n₂ := WithLp.toLp 2 fun j ↦ v.ofLp (Sum.inr j)
    have hTv₁ : (WithLp.toLp 2 fun i : m₁ ↦ (T v).ofLp (Sum.inl i) : EuclideanSpace ℂ m₁) =
        T₁ v₁ := by
      apply WithLp.ofLp_injective 2
      ext i
      change ∑ j : n₁ ⊕ n₂, M (Sum.inl i) j * v.ofLp j = ∑ j : n₁, B₁ i j * v₁.ofLp j
      rw [Fintype.sum_sum_type]
      simp [M, v₁]
    have hTv₂ : (WithLp.toLp 2 fun i : m₂ ↦ (T v).ofLp (Sum.inr i) : EuclideanSpace ℂ m₂) =
        T₂ v₂ := by
      apply WithLp.ofLp_injective 2
      ext i
      change ∑ j : n₁ ⊕ n₂, M (Sum.inr i) j * v.ofLp j = ∑ j : n₂, B₂ i j * v₂.ofLp j
      rw [Fintype.sum_sum_type]
      simp [M, v₂]
    have h1 : ‖T₁ v₁‖ ^ 2 ≤ C ^ 2 * ‖v₁‖ ^ 2 := by
      have hb : ‖T₁ v₁‖ ≤ C * ‖v₁‖ :=
        (T₁.le_opNorm v₁).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nonneg (norm_nonneg _))).mpr hb |>.trans_eq
        (mul_pow C _ 2)
    have h2 : ‖T₂ v₂‖ ^ 2 ≤ C ^ 2 * ‖v₂‖ ^ 2 := by
      have hb : ‖T₂ v₂‖ ≤ C * ‖v₂‖ :=
        (T₂.le_opNorm v₂).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nonneg (norm_nonneg _))).mpr hb |>.trans_eq
        (mul_pow C _ 2)
    have hsq : ‖T v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
      rw [norm_sq_sum_inl_inr (T v), hTv₁, hTv₂, mul_pow, norm_sq_sum_inl_inr v, mul_add]
      exact add_le_add h1 h2
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nonneg (norm_nonneg _))).mp hsq
  · refine ContinuousLinearMap.opNorm_le_bound T₁ (norm_nonneg T) fun u₁ ↦ ?_
    let w : EuclideanSpace ℂ (n₁ ⊕ n₂) := WithLp.toLp 2 (Sum.elim u₁.ofLp 0)
    have hw : ‖w‖ = ‖u₁‖ := by
      have hsq : ‖w‖ ^ 2 = ‖u₁‖ ^ 2 := by
        rw [norm_sq_sum_inl_inr w]
        simp [w, EuclideanSpace.norm_sq_eq]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hTw : ‖T₁ u₁‖ ≤ ‖T w‖ := by
      have hsq : ‖T₁ u₁‖ ^ 2 ≤ ‖T w‖ ^ 2 := by
        rw [norm_sq_sum_inl_inr (T w)]
        have hinl : (WithLp.toLp 2 fun i : m₁ ↦ (T w).ofLp (Sum.inl i) : EuclideanSpace ℂ m₁) =
            T₁ u₁ := by
          apply WithLp.ofLp_injective 2
          ext i
          change ∑ j : n₁ ⊕ n₂, M (Sum.inl i) j * w.ofLp j = ∑ j : n₁, B₁ i j * u₁.ofLp j
          rw [Fintype.sum_sum_type]
          simp [M, w]
        rw [hinl]
        exact le_add_of_nonneg_right (sq_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact hTw.trans ((T.le_opNorm w).trans_eq (by rw [hw]))
  · refine ContinuousLinearMap.opNorm_le_bound T₂ (norm_nonneg T) fun u₂ ↦ ?_
    let w : EuclideanSpace ℂ (n₁ ⊕ n₂) := WithLp.toLp 2 (Sum.elim 0 u₂.ofLp)
    have hw : ‖w‖ = ‖u₂‖ := by
      have hsq : ‖w‖ ^ 2 = ‖u₂‖ ^ 2 := by
        rw [norm_sq_sum_inl_inr w]
        simp [w, EuclideanSpace.norm_sq_eq]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hTw : ‖T₂ u₂‖ ≤ ‖T w‖ := by
      have hsq : ‖T₂ u₂‖ ^ 2 ≤ ‖T w‖ ^ 2 := by
        rw [norm_sq_sum_inl_inr (T w)]
        have hinr : (WithLp.toLp 2 fun i : m₂ ↦ (T w).ofLp (Sum.inr i) : EuclideanSpace ℂ m₂) =
            T₂ u₂ := by
          apply WithLp.ofLp_injective 2
          ext i
          change ∑ j : n₁ ⊕ n₂, M (Sum.inr i) j * w.ofLp j = ∑ j : n₂, B₂ i j * u₂.ofLp j
          rw [Fintype.sum_sum_type]
          simp [M, w]
        rw [hinr]
        exact le_add_of_nonneg_left (sq_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact hTw.trans ((T.le_opNorm w).trans_eq (by rw [hw]))

/-- Nonsingular inverse of a two-block diagonal matrix with invertible blocks. -/
theorem inv_fromBlocks_zero {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] {B₁ : Matrix m₁ m₁ ℂ} {B₂ : Matrix m₂ m₂ ℂ}
    (hB₁ : IsUnit B₁) (hB₂ : IsUnit B₂) :
    (Matrix.fromBlocks B₁ 0 0 B₂)⁻¹ = Matrix.fromBlocks B₁⁻¹ 0 0 B₂⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.mul_nonsing_inv B₁ (B₁.isUnit_iff_isUnit_det.mp hB₁),
    Matrix.mul_nonsing_inv B₂ (B₂.isUnit_iff_isUnit_det.mp hB₂)]

/-- Euclidean operator $\ell_2$ norm of the inverse of an invertible two-block diagonal matrix. -/
theorem l2_opNorm_fromBlocks_zero_inv {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] {B₁ : Matrix m₁ m₁ ℂ} {B₂ : Matrix m₂ m₂ ℂ}
    (hB₁ : IsUnit B₁) (hB₂ : IsUnit B₂) :
    ‖(Matrix.fromBlocks B₁ 0 0 B₂)⁻¹‖ = max ‖B₁⁻¹‖ ‖B₂⁻¹‖ := by
  rw [inv_fromBlocks_zero hB₁ hB₂, l2_opNorm_fromBlocks_zero]

/-- Euclidean spectral condition number of an invertible two-block diagonal matrix. -/
theorem l2CondNumber_fromBlocks_zero {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] {B₁ : Matrix m₁ m₁ ℂ} {B₂ : Matrix m₂ m₂ ℂ}
    (hB₁ : IsUnit B₁) (hB₂ : IsUnit B₂) :
    (Matrix.fromBlocks B₁ 0 0 B₂).l2CondNumber = max ‖B₁‖ ‖B₂‖ * max ‖B₁⁻¹‖ ‖B₂⁻¹‖ := by
  rw [Matrix.l2CondNumber_def, l2_opNorm_fromBlocks_zero, l2_opNorm_fromBlocks_zero_inv hB₁ hB₂]

private lemma kronecker_one_eq_blockDiagonal {σ m : Type*} [DecidableEq σ] (B : Matrix m m ℂ) :
    B ⊗ₖ (1 : Matrix σ σ ℂ) = Matrix.blockDiagonal fun _ : σ ↦ B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hab : a = b <;> simp [Matrix.blockDiagonal_apply, hab]

private lemma one_kronecker_eq_submatrix_blockDiagonal {σ m : Type*} [DecidableEq σ]
    (B : Matrix m m ℂ) :
    (1 : Matrix σ σ ℂ) ⊗ₖ B =
      (Matrix.blockDiagonal fun _ : σ ↦ B).submatrix (Equiv.prodComm σ m) (Equiv.prodComm σ m) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b <;> simp [Matrix.blockDiagonal_apply, hab]

/-- Right Kronecker product with a nonempty identity matrix preserves the Euclidean operator
$\ell_2$ norm. -/
@[simp]
theorem l2_opNorm_kronecker_one {σ m : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    [Fintype m] [DecidableEq m] (B : Matrix m m ℂ) :
    ‖B ⊗ₖ (1 : Matrix σ σ ℂ)‖ = ‖B‖ := by
  rw [kronecker_one_eq_blockDiagonal, l2_opNorm_blockDiagonal, Set.range_const, csSup_singleton]

/-- Left Kronecker product with a nonempty identity matrix preserves the Euclidean operator
$\ell_2$ norm. -/
@[simp]
theorem l2_opNorm_one_kronecker {σ m : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    [Fintype m] [DecidableEq m] (B : Matrix m m ℂ) :
    ‖(1 : Matrix σ σ ℂ) ⊗ₖ B‖ = ‖B‖ := by
  rw [one_kronecker_eq_submatrix_blockDiagonal, l2_opNorm_submatrix_equiv,
    l2_opNorm_blockDiagonal, Set.range_const, csSup_singleton]

/-- Right Kronecker product with a nonempty identity matrix preserves the Euclidean spectral
condition number unconditionally. -/
@[simp]
theorem l2CondNumber_kronecker_one {σ m : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    [Fintype m] [DecidableEq m] (B : Matrix m m ℂ) :
    (B ⊗ₖ (1 : Matrix σ σ ℂ)).l2CondNumber = B.l2CondNumber := by
  rw [kronecker_one_eq_blockDiagonal]
  by_cases hB : IsUnit B
  · rw [l2CondNumber_blockDiagonal (fun _ ↦ hB), Set.range_const, Set.range_const,
      csSup_singleton, csSup_singleton, Matrix.l2CondNumber_def]
  · have hdetB : B.det = 0 := by
      by_contra hne
      exact hB (B.isUnit_iff_isUnit_det.mpr (Ne.isUnit hne))
    obtain ⟨k₀⟩ := ‹Nonempty σ›
    have hdet_blk : (Matrix.blockDiagonal fun _ : σ ↦ B).det = 0 := by
      rw [Matrix.det_blockDiagonal, Finset.prod_eq_zero (Finset.mem_univ k₀) hdetB]
    rw [Matrix.l2CondNumber_eq_zero_of_det_eq_zero hdet_blk,
      Matrix.l2CondNumber_eq_zero_of_det_eq_zero hdetB]

/-- Left Kronecker product with a nonempty identity matrix preserves the Euclidean spectral
condition number unconditionally. -/
@[simp]
theorem l2CondNumber_one_kronecker {σ m : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    [Fintype m] [DecidableEq m] (B : Matrix m m ℂ) :
    ((1 : Matrix σ σ ℂ) ⊗ₖ B).l2CondNumber = B.l2CondNumber := by
  rw [one_kronecker_eq_submatrix_blockDiagonal, l2CondNumber_submatrix_equiv,
    ← kronecker_one_eq_blockDiagonal, l2CondNumber_kronecker_one]

/-- The companion lift $\mathsf{V} = I_2 \otimes V$ preserves the Euclidean operator $\ell_2$
norm. -/
@[simp]
theorem l2_opNorm_waveBlockLift {n : Type*} [Fintype n] [DecidableEq n] (V : Matrix n n ℂ) :
    ‖waveBlockLift V‖ = ‖V‖ := by
  rw [waveBlockLift_def, l2_opNorm_one_kronecker]

/-- The companion lift $\mathsf{V} = I_2 \otimes V$ preserves the Euclidean spectral condition
number. -/
@[simp]
theorem l2CondNumber_waveBlockLift {n : Type*} [Fintype n] [DecidableEq n] (V : Matrix n n ℂ) :
    (waveBlockLift V).l2CondNumber = V.l2CondNumber := by
  rw [waveBlockLift_def, l2CondNumber_one_kronecker]

/-- On a nonempty stage set, $\mathcal{V} = I_s \otimes (I_2 \otimes V)$ preserves the Euclidean
operator $\ell_2$ norm. -/
@[simp]
theorem l2_opNorm_stageWaveBlockLift {σ n : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    [Fintype n] [DecidableEq n] (V : Matrix n n ℂ) :
    ‖stageWaveBlockLift σ V‖ = ‖V‖ := by
  rw [stageWaveBlockLift_def, l2_opNorm_one_kronecker, l2_opNorm_waveBlockLift]

/-- On a nonempty stage set, $\mathcal{V} = I_s \otimes (I_2 \otimes V)$ preserves the Euclidean
spectral condition number $\kappa_2(\mathcal{V}) = \kappa_2(V)$. -/
@[simp]
theorem l2CondNumber_stageWaveBlockLift {σ n : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    [Fintype n] [DecidableEq n] (V : Matrix n n ℂ) :
    (stageWaveBlockLift σ V).l2CondNumber = V.l2CondNumber := by
  rw [stageWaveBlockLift_def, l2CondNumber_one_kronecker, l2CondNumber_waveBlockLift]

/-! ### Modal Scaling Factor, Conditioning of $\mathcal{F}$, and Eigenbasis Scaling Bounds -/

/-- Largest magnitude $\max_k \|\lambda_k\|$ of a family of generalized eigenvalues. -/
noncomputable def lamMaxNorm {n : Type*} (lam : n → ℂ) : ℝ :=
  sSup (Set.range fun k : n ↦ ‖lam k‖)

theorem lamMaxNorm_def {n : Type*} (lam : n → ℂ) :
    lamMaxNorm lam = sSup (Set.range fun k : n ↦ ‖lam k‖) := by rfl

/-- Smallest magnitude $\min_k \|\lambda_k\|$ of a family of generalized eigenvalues. -/
noncomputable def lamMinNorm {n : Type*} (lam : n → ℂ) : ℝ :=
  sInf (Set.range fun k : n ↦ ‖lam k‖)

theorem lamMinNorm_def {n : Type*} (lam : n → ℂ) :
    lamMinNorm lam = sInf (Set.range fun k : n ↦ ‖lam k‖) := by rfl

/-- Four-branch modal scaling factor
$\max\{1, \sqrt{|\lambda_{\max}|}, 1 / \sqrt{|\lambda_{\min}|},
\sqrt{|\lambda_{\max}|} / \sqrt{|\lambda_{\min}|}\}$. -/
noncomputable def modalScalingFactor {n : Type*} (lam : n → ℂ) : ℝ :=
  max (max 1 (Real.sqrt (lamMaxNorm lam)))
    (max (1 / Real.sqrt (lamMinNorm lam))
      (Real.sqrt (lamMaxNorm lam) / Real.sqrt (lamMinNorm lam)))

theorem modalScalingFactor_def {n : Type*} (lam : n → ℂ) :
    modalScalingFactor lam =
      max (max 1 (Real.sqrt (lamMaxNorm lam)))
        (max (1 / Real.sqrt (lamMinNorm lam))
          (Real.sqrt (lamMaxNorm lam) / Real.sqrt (lamMinNorm lam))) := by rfl

private lemma exists_eq_csSup_range {n : Type*} [Finite n] [Nonempty n] (f : n → ℝ) :
    ∃ k : n, f k = sSup (Set.range f) := by
  cases nonempty_fintype n
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  refine ⟨k₀, le_antisymm (le_csSup (Set.finite_range f).bddAbove ⟨k₀, rfl⟩) ?_⟩
  refine csSup_le (Set.range_nonempty f) ?_
  rintro _ ⟨k, rfl⟩
  exact hk₀ ▸ Finset.le_sup' f (Finset.mem_univ k)

private lemma exists_eq_csInf_range {n : Type*} [Finite n] [Nonempty n] (f : n → ℝ) :
    ∃ k : n, f k = sInf (Set.range f) := by
  cases nonempty_fintype n
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  have hlow : ∀ k : n, f k₀ ≤ f k := fun k ↦ hk₀ ▸ Finset.inf'_le f (Finset.mem_univ k)
  refine ⟨k₀, le_antisymm ?_ ?_⟩
  · refine le_csInf (Set.range_nonempty f) ?_
    rintro _ ⟨k, rfl⟩
    exact hlow k
  · exact csInf_le ⟨f k₀, by rintro _ ⟨k, rfl⟩; exact hlow k⟩ ⟨k₀, rfl⟩

/-- Every eigenvalue norm is bounded below by `lamMinNorm lam`. -/
theorem lamMinNorm_le_norm {n : Type*} (lam : n → ℂ) (k : n) :
    lamMinNorm lam ≤ ‖lam k‖ :=
  csInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact norm_nonneg (lam j)⟩ ⟨k, rfl⟩

/-- On a finite index type, every eigenvalue norm is bounded above by `lamMaxNorm lam`. -/
theorem norm_le_lamMaxNorm {n : Type*} [Finite n] (lam : n → ℂ) (k : n) :
    ‖lam k‖ ≤ lamMaxNorm lam :=
  le_csSup (Set.finite_range _).bddAbove ⟨k, rfl⟩

/-- On a finite nonempty index type with all $\lambda_k \neq 0$, `0 < lamMinNorm lam`. -/
theorem lamMinNorm_pos {n : Type*} [Finite n] [Nonempty n] {lam : n → ℂ}
    (hlam : ∀ k, lam k ≠ 0) : 0 < lamMinNorm lam := by
  obtain ⟨k₀, hk₀⟩ := exists_eq_csInf_range (fun k : n ↦ ‖lam k‖)
  rw [lamMinNorm_def, ← hk₀]
  exact norm_pos_iff.mpr (hlam k₀)

/-- On a finite nonempty index type with all $\lambda_k \neq 0$, `0 < lamMaxNorm lam`. -/
theorem lamMaxNorm_pos {n : Type*} [Finite n] [Nonempty n] {lam : n → ℂ}
    (hlam : ∀ k, lam k ≠ 0) : 0 < lamMaxNorm lam :=
  (lamMinNorm_pos hlam).trans_le
    (let ⟨k₀⟩ := ‹Nonempty n›; (lamMinNorm_le_norm lam k₀).trans (norm_le_lamMaxNorm lam k₀))

/-- On a finite nonempty index type, `lamMinNorm lam ≤ lamMaxNorm lam`. -/
theorem lamMinNorm_le_lamMaxNorm {n : Type*} [Finite n] [Nonempty n] (lam : n → ℂ) :
    lamMinNorm lam ≤ lamMaxNorm lam := by
  obtain ⟨k₀⟩ := ‹Nonempty n›
  exact (lamMinNorm_le_norm lam k₀).trans (norm_le_lamMaxNorm lam k₀)

/-- The modal scaling factor is always at least $1$. -/
theorem one_le_modalScalingFactor {n : Type*} (lam : n → ℂ) : 1 ≤ modalScalingFactor lam :=
  (le_max_left 1 _).trans (le_max_left _ _)

/-- Exact supremum $\sup_k \|F_{\lambda_k}\|_2 = \sqrt{2} / \min(1, \sqrt{\lambda_{\min}})$ over a
finite nonempty mode set with $\lambda_k \neq 0$. -/
theorem sup_opNorm_modeTransformTwo {n : Type*} [Finite n] [Nonempty n] {lam : n → ℂ}
    (hlam : ∀ k, lam k ≠ 0) :
    sSup (Set.range fun k : n ↦ ‖modeTransformTwo (lam k)‖) =
      Real.sqrt 2 / min 1 (Real.sqrt (lamMinNorm lam)) := by
  have hm_pos : 0 < Real.sqrt (lamMinNorm lam) := Real.sqrt_pos.mpr (lamMinNorm_pos hlam)
  have hmin_pos : 0 < min 1 (Real.sqrt (lamMinNorm lam)) := lt_min zero_lt_one hm_pos
  obtain ⟨k₀, hk₀⟩ := exists_eq_csInf_range (fun k : n ↦ ‖lam k‖)
  rw [← lamMinNorm_def] at hk₀
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [l2_opNorm_modeTransformTwo (hlam k)]
    have hle_min : min 1 (Real.sqrt (lamMinNorm lam)) ≤ min 1 (Real.sqrt ‖lam k‖) :=
      min_le_min_left 1 (Real.sqrt_le_sqrt (lamMinNorm_le_norm lam k))
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg 2) hmin_pos hle_min
  · have hmem : ‖modeTransformTwo (lam k₀)‖ ≤
        sSup (Set.range fun k : n ↦ ‖modeTransformTwo (lam k)‖) :=
      le_csSup (Set.finite_range _).bddAbove ⟨k₀, rfl⟩
    rwa [l2_opNorm_modeTransformTwo (hlam k₀), hk₀] at hmem

/-- Exact infimum $\inf_k \|F_{\lambda_k}\|_2 = \sqrt{2} / \min(1, \sqrt{\lambda_{\max}})$ over a
finite nonempty mode set with $\lambda_k \neq 0$. -/
theorem inf_opNorm_modeTransformTwo {n : Type*} [Finite n] [Nonempty n] {lam : n → ℂ}
    (hlam : ∀ k, lam k ≠ 0) :
    sInf (Set.range fun k : n ↦ ‖modeTransformTwo (lam k)‖) =
      Real.sqrt 2 / min 1 (Real.sqrt (lamMaxNorm lam)) := by
  obtain ⟨k₁, hk₁⟩ := exists_eq_csSup_range (fun k : n ↦ ‖lam k‖)
  rw [← lamMaxNorm_def] at hk₁
  have hlow : ∀ k : n,
      Real.sqrt 2 / min 1 (Real.sqrt (lamMaxNorm lam)) ≤ ‖modeTransformTwo (lam k)‖ := by
    intro k
    rw [l2_opNorm_modeTransformTwo (hlam k)]
    have hpos_k : 0 < min 1 (Real.sqrt ‖lam k‖) :=
      lt_min zero_lt_one (Real.sqrt_pos.mpr (norm_pos_iff.mpr (hlam k)))
    have hle_min : min 1 (Real.sqrt ‖lam k‖) ≤ min 1 (Real.sqrt (lamMaxNorm lam)) :=
      min_le_min_left 1 (Real.sqrt_le_sqrt (norm_le_lamMaxNorm lam k))
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg 2) hpos_k hle_min
  refine le_antisymm ?_ ?_
  · have hmem : sInf (Set.range fun k : n ↦ ‖modeTransformTwo (lam k)‖) ≤
        ‖modeTransformTwo (lam k₁)‖ :=
      csInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩ ⟨k₁, rfl⟩
    rwa [l2_opNorm_modeTransformTwo (hlam k₁), hk₁] at hmem
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    exact hlow k

/-- Exact supremum $\sup_k \|F_{\lambda_k}^{-1}\|_2 = (1 / \sqrt{2}) \max(1,
\sqrt{\lambda_{\max}})$ over a finite nonempty mode set with $\lambda_k \neq 0$. -/
theorem sup_opNorm_inv_modeTransformTwo {n : Type*} [Finite n] [Nonempty n] {lam : n → ℂ}
    (hlam : ∀ k, lam k ≠ 0) :
    sSup (Set.range fun k : n ↦ ‖(modeTransformTwo (lam k))⁻¹‖) =
      1 / Real.sqrt 2 * max 1 (Real.sqrt (lamMaxNorm lam)) := by
  obtain ⟨k₁, hk₁⟩ := exists_eq_csSup_range (fun k : n ↦ ‖lam k‖)
  rw [← lamMaxNorm_def] at hk₁
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [l2_opNorm_inv_modeTransformTwo (hlam k)]
    exact mul_le_mul_of_nonneg_left
      (max_le_max_left 1 (Real.sqrt_le_sqrt (norm_le_lamMaxNorm lam k))) (by positivity)
  · have hmem : ‖(modeTransformTwo (lam k₁))⁻¹‖ ≤
        sSup (Set.range fun k : n ↦ ‖(modeTransformTwo (lam k))⁻¹‖) :=
      le_csSup (Set.finite_range _).bddAbove ⟨k₁, rfl⟩
    rwa [l2_opNorm_inv_modeTransformTwo (hlam k₁), hk₁] at hmem

private lemma max_div_min_eq_four_branch {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M) :
    max 1 M / min 1 m = max (max 1 M) (max (1 / m) (M / m)) := by
  rcases le_total 1 M with hM1 | hM1 <;> rcases le_total 1 m with hm1 | hm1
  · have h1m : 1 / m ≤ M := ((div_le_one hm).mpr hm1).trans hM1
    have hMm : M / m ≤ M := div_le_self hM hm1
    rw [max_eq_right hM1, min_eq_left hm1, div_one, max_eq_left (max_le h1m hMm)]
  · have hM_le : M ≤ M / m := by
      rw [le_div_iff₀ hm]
      nlinarith
    have h1m_le : 1 / m ≤ M / m := div_le_div_of_nonneg_right hM1 hm.le
    rw [max_eq_right hM1, min_eq_right hm1, max_eq_right h1m_le, max_eq_right hM_le]
  · have h1m : 1 / m ≤ 1 := (div_le_one hm).mpr hm1
    have hMm : M / m ≤ 1 := (div_le_one hm).mpr (hM1.trans hm1)
    rw [max_eq_left hM1, min_eq_left hm1, div_one, max_eq_left (max_le h1m hMm)]
  · have h1_le : 1 ≤ 1 / m := by
      rw [le_div_iff₀ hm]
      linarith
    have hMm_le : M / m ≤ 1 / m := div_le_div_of_nonneg_right hM1 hm.le
    rw [max_eq_left hM1, min_eq_right hm1, max_eq_left hMm_le, max_eq_right h1_le]

/-- Exact modal product identity:
$(\sup_k \|F_{\lambda_k}^{-1}\|_2)(\sup_k \|F_{\lambda_k}\|_2) =
\mathrm{modalScalingFactor}(\lambda)$ for any finite nonempty family of nonzero eigenvalues. -/
theorem mul_sup_modeTransformTwo_eq_modalScalingFactor {n : Type*} [Finite n] [Nonempty n]
    {lam : n → ℂ} (hlam : ∀ k, lam k ≠ 0) :
    sSup (Set.range fun k : n ↦ ‖(modeTransformTwo (lam k))⁻¹‖) *
      sSup (Set.range fun k : n ↦ ‖modeTransformTwo (lam k)‖) =
      modalScalingFactor lam := by
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hm_pos : 0 < Real.sqrt (lamMinNorm lam) := Real.sqrt_pos.mpr (lamMinNorm_pos hlam)
  rw [sup_opNorm_inv_modeTransformTwo hlam, sup_opNorm_modeTransformTwo hlam,
    modalScalingFactor_def, ← max_div_min_eq_four_branch hm_pos (Real.sqrt_nonneg _)]
  field_simp [hne2]

/-- Exact spectral condition number $\kappa_2(\mathrm{diag}_k(F_{\lambda_k})) =
\mathrm{modalScalingFactor}(\lambda)$. -/
theorem l2CondNumber_blockDiagonal_modeTransformTwo {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {lam : n → ℂ} (hlam : ∀ k, lam k ≠ 0) :
    (Matrix.blockDiagonal fun k : n ↦ modeTransformTwo (lam k)).l2CondNumber =
      modalScalingFactor lam := by
  rw [l2CondNumber_blockDiagonal (fun k ↦ isUnit_modeTransformTwo (hlam k)), mul_comm,
    mul_sup_modeTransformTwo_eq_modalScalingFactor hlam]

/-- Exact spectral condition number $\kappa_2(\mathrm{diag}_k(I_s \otimes F_{\lambda_k})) =
\mathrm{modalScalingFactor}(\lambda)$ on a nonempty stage set. -/
theorem l2CondNumber_blockDiagonal_one_kronecker_modeTransformTwo {σ n : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype n] [DecidableEq n] [Nonempty n]
    {lam : n → ℂ} (hlam : ∀ k, lam k ≠ 0) :
    (Matrix.blockDiagonal fun k : n ↦ (1 : Matrix σ σ ℂ) ⊗ₖ modeTransformTwo (lam k)).l2CondNumber =
      modalScalingFactor lam := by
  have hunit : ∀ k : n, IsUnit ((1 : Matrix σ σ ℂ) ⊗ₖ modeTransformTwo (lam k)) := fun k ↦ by
    rw [one_kronecker_eq_submatrix_blockDiagonal, Matrix.isUnit_iff_isUnit_det,
      Matrix.det_submatrix_equiv_self]
    exact (Matrix.blockDiagonal fun _ : σ ↦ modeTransformTwo (lam k)).isUnit_iff_isUnit_det.mp
      (isUnit_blockDiagonal_of_isUnit (o := σ) (fun _ ↦ isUnit_modeTransformTwo (hlam k)))
  have hinv_norm : ∀ k : n,
      ‖((1 : Matrix σ σ ℂ) ⊗ₖ modeTransformTwo (lam k))⁻¹‖ = ‖(modeTransformTwo (lam k))⁻¹‖ := by
    intro k
    rw [one_kronecker_eq_submatrix_blockDiagonal, submatrix_equiv_inv,
      l2_opNorm_submatrix_equiv,
      l2_opNorm_blockDiagonal_inv (fun _ ↦ isUnit_modeTransformTwo (hlam k)),
      Set.range_const, csSup_singleton]
  rw [l2CondNumber_blockDiagonal hunit]
  simp_rw [l2_opNorm_one_kronecker, hinv_norm]
  rw [mul_comm, mul_sup_modeTransformTwo_eq_modalScalingFactor hlam]

/-- Modal norm-ratio scaling bound:
$(\sup_k \|F_{\lambda_k}\|_2) / (\inf_k \|F_{\lambda_k}\|_2) \le
\mathrm{modalScalingFactor}(\lambda)$ for any finite nonempty family of nonzero eigenvalues. -/
theorem div_sup_inf_modeTransformTwo_le_modalScalingFactor {n : Type*} [Finite n] [Nonempty n]
    {lam : n → ℂ} (hlam : ∀ k, lam k ≠ 0) :
    sSup (Set.range fun k : n ↦ ‖modeTransformTwo (lam k)‖) /
      sInf (Set.range fun k : n ↦ ‖modeTransformTwo (lam k)‖) ≤
      modalScalingFactor lam := by
  obtain ⟨k₀, hk₀⟩ := exists_eq_csInf_range (fun k : n ↦ ‖modeTransformTwo (lam k)‖)
  have h1le := Matrix.one_le_l2CondNumber (isUnit_modeTransformTwo (hlam k₀))
  rw [Matrix.l2CondNumber_def] at h1le
  have hpos₀ : 0 < ‖modeTransformTwo (lam k₀)‖ := by
    by_contra hle
    have h0 : ‖modeTransformTwo (lam k₀)‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, zero_mul] at h1le
    linarith
  have hinv_le : 1 / ‖modeTransformTwo (lam k₀)‖ ≤
      sSup (Set.range fun k : n ↦ ‖(modeTransformTwo (lam k))⁻¹‖) := by
    have hstep : 1 / ‖modeTransformTwo (lam k₀)‖ ≤ ‖(modeTransformTwo (lam k₀))⁻¹‖ :=
      (div_le_iff₀' hpos₀).mpr h1le
    exact hstep.trans (le_csSup (Set.finite_range _).bddAbove ⟨k₀, rfl⟩)
  have hsup_nonneg : 0 ≤ sSup (Set.range fun k : n ↦ ‖modeTransformTwo (lam k)‖) :=
    (norm_nonneg (modeTransformTwo (lam k₀))).trans
      (le_csSup (Set.finite_range _).bddAbove ⟨k₀, rfl⟩)
  rw [← hk₀, div_eq_mul_one_div, ← mul_sup_modeTransformTwo_eq_modalScalingFactor hlam, mul_comm]
  exact mul_le_mul_of_nonneg_right hinv_le hsup_nonneg

/-- Whenever every mode satisfies $1 \le \|\lambda_k\|$, every $\|F_{\lambda_k}\|_2 = \sqrt{2}$ and
the norm ratio $(\sup_k \|F_{\lambda_k}\|_2) / (\inf_k \|F_{\lambda_k}\|_2)$ collapses to $1$. -/
theorem div_sup_inf_modeTransformTwo_eq_one_of_one_le_norm {n : Type*} [Nonempty n]
    {lam : n → ℂ} (hlam : ∀ k, 1 ≤ ‖lam k‖) :
    sSup (Set.range fun k : n ↦ ‖modeTransformTwo (lam k)‖) /
      sInf (Set.range fun k : n ↦ ‖modeTransformTwo (lam k)‖) = 1 := by
  have hconst : (fun k : n ↦ ‖modeTransformTwo (lam k)‖) = fun _ ↦ Real.sqrt 2 := by
    ext k
    have hk_ne : lam k ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hlam k))
    have hsqrt_ge : 1 ≤ Real.sqrt ‖lam k‖ := by
      simpa using Real.sqrt_le_sqrt (hlam k)
    rw [l2_opNorm_modeTransformTwo hk_ne, min_eq_left hsqrt_ge, div_one]
  rw [hconst, Set.range_const, csSup_singleton, csInf_singleton]
  exact div_self (Real.sqrt_ne_zero'.mpr (by norm_num))

/-- Whenever every mode on a finite nonempty index set satisfies $1 \le \|\lambda_k\|$, the modal
scaling factor equals $\sqrt{\lambda_{\max}}$. -/
theorem modalScalingFactor_eq_sqrt_lamMaxNorm_of_one_le_norm {n : Type*} [Finite n] [Nonempty n]
    {lam : n → ℂ} (hlam : ∀ k, 1 ≤ ‖lam k‖) :
    modalScalingFactor lam = Real.sqrt (lamMaxNorm lam) := by
  obtain ⟨k₀⟩ := ‹Nonempty n›
  have hmax_ge1 : 1 ≤ lamMaxNorm lam := (hlam k₀).trans (norm_le_lamMaxNorm lam k₀)
  have hmin_ge1 : 1 ≤ lamMinNorm lam := by
    rw [lamMinNorm_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    exact hlam k
  have hsmax : 1 ≤ Real.sqrt (lamMaxNorm lam) := by simpa using Real.sqrt_le_sqrt hmax_ge1
  have hsmin : 1 ≤ Real.sqrt (lamMinNorm lam) := by simpa using Real.sqrt_le_sqrt hmin_ge1
  have hsmin_pos : 0 < Real.sqrt (lamMinNorm lam) := zero_lt_one.trans_le hsmin
  have h1div : 1 / Real.sqrt (lamMinNorm lam) ≤ Real.sqrt (lamMaxNorm lam) :=
    ((div_le_one hsmin_pos).mpr hsmin).trans hsmax
  have hdiv : Real.sqrt (lamMaxNorm lam) / Real.sqrt (lamMinNorm lam) ≤
      Real.sqrt (lamMaxNorm lam) :=
    div_le_self (Real.sqrt_nonneg _) hsmin
  rw [modalScalingFactor_def, max_eq_right hsmax, max_eq_left (max_le h1div hdiv)]

/-- In the high-frequency regime $1 \le \|\lambda_k\|$ with at least one mode satisfying
$1 < \|\lambda_{k_*}\|$, the norm ratio equals $1$ whereas `modalScalingFactor lam` equals
$\sqrt{\lambda_{\max}} > 1$. -/
theorem div_sup_inf_lt_modalScalingFactor_of_one_le_norm {n : Type*} [Finite n] [Nonempty n]
    {lam : n → ℂ} (hlam : ∀ k, 1 ≤ ‖lam k‖) (hlt : ∃ k, 1 < ‖lam k‖) :
    sSup (Set.range fun k : n ↦ ‖modeTransformTwo (lam k)‖) /
        sInf (Set.range fun k : n ↦ ‖modeTransformTwo (lam k)‖) = 1 ∧
      modalScalingFactor lam = Real.sqrt (lamMaxNorm lam) ∧
      1 < modalScalingFactor lam := by
  obtain ⟨k₁, hk₁⟩ := hlt
  have hmax_gt1 : 1 < lamMaxNorm lam := hk₁.trans_le (norm_le_lamMaxNorm lam k₁)
  have hsmax_gt1 : 1 < Real.sqrt (lamMaxNorm lam) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hmax_gt1
  refine ⟨div_sup_inf_modeTransformTwo_eq_one_of_one_le_norm hlam,
    modalScalingFactor_eq_sqrt_lamMaxNorm_of_one_le_norm hlam, ?_⟩
  rw [modalScalingFactor_eq_sqrt_lamMaxNorm_of_one_le_norm hlam]
  exact hsmax_gt1

end Papers.arxiv_2609_34620
