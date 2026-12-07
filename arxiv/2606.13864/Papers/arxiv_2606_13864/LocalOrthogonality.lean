module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Archakov, Peter Reinhard Hansen, "The
   Generalized Fisher Transformation: Finite-Sample Properties and Inference", arXiv:2606.13864
   (v1), https://arxiv.org/abs/2606.13864. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13864.SpectralBound
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Second-Order Local Orthogonality of the GFT

This module formalizes perturbation eigenvalue bounds around the identity correlation matrix $I_n$,
the spectral expansion of $\tfrac{1}{2}(C \otimes I_n + I_n \otimes C)$, the exact remainder
decomposition $E_l A_C^{-1} P_C = E_l A_C^{-1} - R_C$, the quantitative quadratic spectral-norm
bound $\|V_\gamma(I_n + \Delta) - (1 + \kappa) I_d\|_2 \le 98 |1 + \kappa| \|\Delta\|_2^2$, the
asymptotic expansion $V_\gamma(I_n + \Delta) = (1 + \kappa) I_d + O(\|\Delta\|_2^2)$ of
Corollary 1 (`cor:secondorderorthogonality`), and the sharpness limit
$\|V_\gamma(I_n + \Delta)\|_2 \to (1 + \kappa)\|\Pi_{I_n}\|_2^2 = 1 + \kappa$ as $\Delta \to 0$
(Theorem 1, `thm:spectral`) from `arXiv:2606.13864v1` (*The Generalized Fisher Transformation:
Finite-Sample Properties and Inference* by Ilya Archakov and Peter Reinhard Hansen).

## Main declarations

* `Papers.«arxiv-2606.13864».abs_symmEigenvalues_one_add_sub_one_le`,
  `Papers.«arxiv-2606.13864».symmEigenvalues_one_add_bounds`,
  `Papers.«arxiv-2606.13864».posDef_one_add_of_norm_le_half`,
  `Papers.«arxiv-2606.13864».isCorrelationMatrix_one_add_of_norm_le_half`: eigenvalue stability and
  positive definiteness of $I_n + \Delta$ for symmetric perturbations with $\|\Delta\|_2 \le 1 / 2$.
* `Papers.«arxiv-2606.13864».l2_opNorm_avarGft_one_add_sub_le`,
  `Papers.«arxiv-2606.13864».isBigO_avarGft_one_add_sub`: Corollary 1
  (`cor:secondorderorthogonality`, GFT equation),
  $V_\gamma(I_n + \Delta) = (1 + \kappa) I_d + O(\|\Delta\|_2^2)$.
* `Papers.«arxiv-2606.13864».tendsto_l2_opNorm_avarGft_one`: sharpness limit of Theorem 1
  (`thm:spectral`) as $C = I_n + \Delta \to I_n$.

## Source correspondence

* `GFTfinitesample.tex` (`arXiv:2606.13864v1`):
  * Section 4.1 (Theorem 1, line 628) and Appendix A (lines 854–856): sharpness of
    the spectral bound as $C \to I_n$.
  * Section 4.2 (Corollary 1, lines 635–661) and Appendix A
    (lines 862–890): second-order local orthogonality of $V_\gamma(I_n + \Delta)$ around $I_n$.

## Formalization notes

* `GFTfinitesample.tex:628,854–856` (`thm:spectral`, `arXiv:2606.13864v1`):
  `tendsto_l2_opNorm_avarGft_one` ($\|V_\gamma(I_n + \Delta)\|_2 \to (1 + \kappa)\|\Pi_{I_n}\|_2^2$)
  holds for all $n \in \mathbb{N}$, while `tendsto_l2_opNorm_avarGft_one_eq`
  ($\|V_\gamma(I_n + \Delta)\|_2 \to 1 + \kappa$) requires `2 ≤ n` because $d = n(n - 1)/2 = 0$ for
  $n < 2$.
-/

public section

noncomputable section

open Matrix Filter Topology Asymptotics
open scoped Kronecker MatrixOrder RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_13864

/-! ### 1. Operator norm bounds for $E_l$ and eigenvalue perturbation bounds around $I_n$ -/

/-- The rows of $E_l$ are orthonormal, so $\|E_l\|_2 \le 1$. -/
theorem l2_opNorm_elimMatrix_le_one (n : ℕ) :
    ‖elimMatrix n‖ ≤ 1 := by
  have hsq : ‖elimMatrix n‖ ^ 2 ≤ 1 := by
    calc ‖elimMatrix n‖ ^ 2
      _ = ‖(elimMatrix n)ᴴ‖ * ‖(elimMatrix n)ᴴ‖ := by
        rw [sq, Matrix.l2_opNorm_conjTranspose]
      _ = ‖((elimMatrix n)ᴴ)ᴴ * (elimMatrix n)ᴴ‖ :=
        (Matrix.l2_opNorm_conjTranspose_mul_self (elimMatrix n)ᴴ).symm
      _ = ‖elimMatrix n * (elimMatrix n)ᵀ‖ := by
        rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      _ ≤ 1 := by
        rw [elimMatrix_mul_transpose]
        exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg (elimMatrix n)]

/-- The columns of $E_l'$ are orthonormal, so $\|E_l'\|_2 \le 1$. -/
theorem l2_opNorm_elimMatrix_transpose_le_one (n : ℕ) :
    ‖(elimMatrix n)ᵀ‖ ≤ 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  exact l2_opNorm_elimMatrix_le_one n

/-- For any symmetric perturbation $\Delta \in \mathbb{R}^{n \times n}$, every eigenvalue
$\lambda_i$ of $I_n + \Delta$ satisfies $|\lambda_i - 1| \le \|\Delta\|_2$. -/
theorem abs_symmEigenvalues_one_add_sub_one_le {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : Δ.IsSymm) (i : Fin n) :
    |symmEigenvalues (1 + Δ) i - 1| ≤ ‖Δ‖ := by
  have hC : (1 + Δ).IsHermitian :=
    Matrix.isHermitian_one.add
      (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hΔ.eq])
  set Q := symmEigenvectorMatrix (1 + Δ)
  have hQtQ : Qᵀ * Q = 1 := symmEigenvectorMatrix_transpose_mul_self (1 + Δ)
  have hQQt : Q * Qᵀ = 1 := symmEigenvectorMatrix_mul_transpose_self (1 + Δ)
  have hdiag :
      Qᵀ * Δ * Q = Matrix.diagonal (fun j ↦ symmEigenvalues (1 + Δ) j - 1) := by
    have h1 := transpose_mul_self_mul_symmEigenvectorMatrix hC
    change Qᵀ * (1 + Δ) * Q = Matrix.diagonal (symmEigenvalues (1 + Δ)) at h1
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hQtQ] at h1
    calc Qᵀ * Δ * Q
      _ = (1 + Qᵀ * Δ * Q) - 1 := by abel
      _ = Matrix.diagonal (symmEigenvalues (1 + Δ)) - 1 := by rw [h1]
      _ = Matrix.diagonal (fun j ↦ symmEigenvalues (1 + Δ) j - 1) := by
        ext j k
        simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs <;> ring
  have hentry :
      |symmEigenvalues (1 + Δ) i - 1| ≤
        ‖Matrix.diagonal (fun j ↦ symmEigenvalues (1 + Δ) j - 1)‖ := by
    simpa using Matrix.norm_apply_le_l2_opNorm
      (Matrix.diagonal (fun j ↦ symmEigenvalues (1 + Δ) j - 1)) i i
  have hnorm : ‖Qᵀ * Δ * Q‖ = ‖Δ‖ := by
    simpa using l2_opNorm_orthog_conj (U := Qᵀ) (by simpa using hQQt) (by simpa using hQtQ) Δ
  rw [← hdiag, hnorm] at hentry
  exact hentry

/-- For a symmetric perturbation $\Delta$ with $\|\Delta\|_2 \le 1 / 2$, every eigenvalue
$\lambda_i$ of $I_n + \Delta$ satisfies $1 / 2 \le \lambda_i \le 3 / 2$. -/
theorem symmEigenvalues_one_add_bounds {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : Δ.IsSymm) (hΔnorm : ‖Δ‖ ≤ 1 / 2) (i : Fin n) :
    (1 / 2 : ℝ) ≤ symmEigenvalues (1 + Δ) i ∧ symmEigenvalues (1 + Δ) i ≤ 3 / 2 := by
  have habs := (abs_symmEigenvalues_one_add_sub_one_le hΔ i).trans hΔnorm
  rw [abs_le] at habs
  constructor <;> linarith

/-- For a symmetric matrix $\Delta$ with $\|\Delta\|_2 \le 1 / 2$, $I_n + \Delta$ is positive
definite. -/
theorem posDef_one_add_of_norm_le_half {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : Δ.IsSymm) (hΔnorm : ‖Δ‖ ≤ 1 / 2) :
    (1 + Δ).PosDef := by
  have hC : (1 + Δ).IsHermitian :=
    Matrix.isHermitian_one.add
      (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hΔ.eq])
  have hdiag : (Matrix.diagonal (symmEigenvalues (1 + Δ))).PosDef :=
    Matrix.PosDef.diagonal fun i ↦
      lt_of_lt_of_le (by norm_num) (symmEigenvalues_one_add_bounds hΔ hΔnorm i).1
  have hu : IsUnit (symmEigenvectorMatrix (1 + Δ)) :=
    isUnit_iff_exists.mpr
      ⟨(symmEigenvectorMatrix (1 + Δ))ᵀ,
        symmEigenvectorMatrix_mul_transpose_self (1 + Δ),
        symmEigenvectorMatrix_transpose_mul_self (1 + Δ)⟩
  have hform :
      1 + Δ =
        symmEigenvectorMatrix (1 + Δ) * Matrix.diagonal (symmEigenvalues (1 + Δ)) *
          star (symmEigenvectorMatrix (1 + Δ)) := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    exact spectral_decomposition hC
  rw [hform]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hu).mpr hdiag

/-- For a symmetric zero-diagonal matrix $\Delta$ with $\|\Delta\|_2 \le 1 / 2$, $I_n + \Delta$ is
a positive-definite correlation matrix. -/
theorem isCorrelationMatrix_one_add_of_norm_le_half {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔsym : Δ.IsSymm) (hΔdiag : ∀ i, Δ i i = 0) (hΔnorm : ‖Δ‖ ≤ 1 / 2) :
    IsCorrelationMatrix (1 + Δ) := by
  refine ⟨posDef_one_add_of_norm_le_half hΔsym hΔnorm, fun i ↦ ?_⟩
  simp [hΔdiag i]

/-- For a symmetric perturbation $\Delta$ with $\|\Delta\|_2 \le 1 / 2$, the eigenvalue spread
ratio $(\lambda_i - \lambda_j)^2 / (4 \lambda_i \lambda_j)$ of $I_n + \Delta$ is at most
$4 \|\Delta\|_2^2$. -/
private lemma eigenvalue_spread_ratio_le {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : Δ.IsSymm) (hΔnorm : ‖Δ‖ ≤ 1 / 2) (i j : Fin n) :
    (symmEigenvalues (1 + Δ) i - symmEigenvalues (1 + Δ) j) ^ 2 /
        (4 * symmEigenvalues (1 + Δ) i * symmEigenvalues (1 + Δ) j) ≤
      4 * ‖Δ‖ ^ 2 := by
  have hi_abs := abs_symmEigenvalues_one_add_sub_one_le hΔ i
  have hj_abs := abs_symmEigenvalues_one_add_sub_one_le hΔ j
  have hi_lo := (symmEigenvalues_one_add_bounds hΔ hΔnorm i).1
  have hj_lo := (symmEigenvalues_one_add_bounds hΔ hΔnorm j).1
  have hdiff : |symmEigenvalues (1 + Δ) i - symmEigenvalues (1 + Δ) j| ≤ 2 * ‖Δ‖ := by
    calc |symmEigenvalues (1 + Δ) i - symmEigenvalues (1 + Δ) j|
      _ = |(symmEigenvalues (1 + Δ) i - 1) - (symmEigenvalues (1 + Δ) j - 1)| := by ring_nf
      _ ≤ |symmEigenvalues (1 + Δ) i - 1| + |symmEigenvalues (1 + Δ) j - 1| := abs_sub _ _
      _ ≤ ‖Δ‖ + ‖Δ‖ := add_le_add hi_abs hj_abs
      _ = 2 * ‖Δ‖ := by ring
  have hsq : (symmEigenvalues (1 + Δ) i - symmEigenvalues (1 + Δ) j) ^ 2 ≤ 4 * ‖Δ‖ ^ 2 := by
    rw [← sq_abs]
    calc |symmEigenvalues (1 + Δ) i - symmEigenvalues (1 + Δ) j| ^ 2
      _ ≤ (2 * ‖Δ‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      _ = 4 * ‖Δ‖ ^ 2 := by ring
  have hden : 1 ≤ 4 * symmEigenvalues (1 + Δ) i * symmEigenvalues (1 + Δ) j := by
    nlinarith
  calc (symmEigenvalues (1 + Δ) i - symmEigenvalues (1 + Δ) j) ^ 2 /
        (4 * symmEigenvalues (1 + Δ) i * symmEigenvalues (1 + Δ) j)
    _ ≤ (symmEigenvalues (1 + Δ) i - symmEigenvalues (1 + Δ) j) ^ 2 / 1 :=
      div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one hden
    _ ≤ 4 * ‖Δ‖ ^ 2 := by simpa using hsq

/-! ### 2. Spectral expansion of $E_l A_C^{-1} P_C$ and Corollary 1
(`cor:secondorderorthogonality`) -/

/-- Spectral representation of $\tfrac{1}{2}(C \otimes I_n + I_n \otimes C)$ for a symmetric
matrix $C$:
$\tfrac{1}{2}(C \otimes I_n + I_n \otimes C) =
(Q \otimes Q)\,\mathrm{diag}\bigl(\tfrac{\lambda_i + \lambda_j}{2}\bigr)(Q' \otimes Q')$. -/
theorem half_kronecker_add_eq_spectral {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.IsHermitian) :
    (1 / 2 : ℝ) •
        (C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) + (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C) =
      (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) *
        Matrix.diagonal (fun ij : Fin n × Fin n ↦
          (symmEigenvalues C ij.1 + symmEigenvalues C ij.2) / 2) *
        ((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ) := by
  set Q := symmEigenvectorMatrix C
  set lam := symmEigenvalues C
  have hQQt : Q * Qᵀ = 1 := symmEigenvectorMatrix_mul_transpose_self C
  have hC1 :
      C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) =
        (Q ⊗ₖ Q) * Matrix.diagonal (fun ij : Fin n × Fin n ↦ lam ij.1) * (Qᵀ ⊗ₖ Qᵀ) := by
    have hdiag :
        Matrix.diagonal lam ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) =
          Matrix.diagonal (fun ij : Fin n × Fin n ↦ lam ij.1) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
    conv_lhs => rw [spectral_decomposition hC, ← hQQt]
    rw [← Matrix.mul_one Q, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, Matrix.mul_one,
      hdiag]
  have h1C :
      (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C =
        (Q ⊗ₖ Q) * Matrix.diagonal (fun ij : Fin n × Fin n ↦ lam ij.2) * (Qᵀ ⊗ₖ Qᵀ) := by
    have hdiag :
        (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal lam =
          Matrix.diagonal (fun ij : Fin n × Fin n ↦ lam ij.2) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
    conv_lhs => rw [spectral_decomposition hC, ← hQQt]
    rw [← Matrix.mul_one Q, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, Matrix.mul_one,
      hdiag]
  rw [hC1, h1C, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add,
    ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext p q
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The $n^2 \times n^2$ diagonal remainder matrix
$r_C = \mathrm{diag}\bigl(\tfrac{\lambda_i + \lambda_j}{2\,\Xi(\lambda_i, \lambda_j)} - 1\bigr)$
appearing in the expansion of $E_l A_C^{-1} P_C$. -/
private def arithLogMeanDefectDiag {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.diagonal fun ij ↦
    (symmEigenvalues C ij.1 + symmEigenvalues C ij.2) /
      (2 * logMean (symmEigenvalues C ij.1) (symmEigenvalues C ij.2)) - 1

/-- The $d \times n^2$ remainder matrix
$R_C = E_l (Q \otimes Q)\,r_C\,(Q' \otimes Q') M_d$ such that
$E_l A_C^{-1} P_C = E_l A_C^{-1} - R_C$. -/
private def gftLeftRemainder {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (StrictLowerTri n) (Fin n × Fin n) ℝ :=
  elimMatrix n * (symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C) *
    arithLogMeanDefectDiag C *
    ((symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ) * diagSelectMatrix n

/-- Exact decomposition $E_l A_C^{-1} P_C = E_l A_C^{-1} - R_C$ for any positive-definite matrix
$C$, obtained via $E_l M_d = 0$. -/
private lemma elimMatrix_mul_expJacobian_inv_mul_corrJacobian_eq {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    elimMatrix n * (expJacobian C)⁻¹ * corrJacobian C =
      elimMatrix n * (expJacobian C)⁻¹ - gftLeftRemainder C := by
  set Q2 := symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C
  set Q2t := (symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ
  have hQtQ : Q2t * Q2 = 1 := symmEigenvectorMatrix_kronecker_transpose_mul_self C
  have hQQt : Q2 * Q2t = 1 := symmEigenvectorMatrix_kronecker_mul_transpose_self C
  have hprod :
      (expJacobian C)⁻¹ *
          ((1 / 2 : ℝ) •
            (C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) + (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C)) =
        1 + Q2 * arithLogMeanDefectDiag C * Q2t := by
    rw [expJacobian_inv_eq hC, half_kronecker_add_eq_spectral hC.isHermitian]
    have hdiag :
        xiInvMatrix C *
            Matrix.diagonal (fun ij : Fin n × Fin n ↦
              (symmEigenvalues C ij.1 + symmEigenvalues C ij.2) / 2) =
          1 + arithLogMeanDefectDiag C := by
      rw [xiInvMatrix_def, arithLogMeanDefectDiag, Matrix.diagonal_mul_diagonal,
        ← Matrix.diagonal_one, Matrix.diagonal_add]
      congr 1
      ext ij
      ring
    calc (Q2 * xiInvMatrix C * Q2t) *
          (Q2 *
            Matrix.diagonal (fun ij : Fin n × Fin n ↦
              (symmEigenvalues C ij.1 + symmEigenvalues C ij.2) / 2) *
            Q2t)
      _ = Q2 *
            (xiInvMatrix C * (Q2t * Q2) *
              Matrix.diagonal (fun ij : Fin n × Fin n ↦
                (symmEigenvalues C ij.1 + symmEigenvalues C ij.2) / 2)) *
            Q2t := by
        simp only [Matrix.mul_assoc]
      _ = Q2 * (1 + arithLogMeanDefectDiag C) * Q2t := by
        rw [hQtQ, Matrix.mul_one, hdiag]
      _ = 1 + Q2 * arithLogMeanDefectDiag C * Q2t := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hQQt]
  rw [corrJacobian_eq_sub_kronecker_add, Matrix.mul_sub, Matrix.mul_one]
  congr 1
  calc elimMatrix n * (expJacobian C)⁻¹ *
        ((1 / 2 : ℝ) •
          ((C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) + (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C) *
            diagSelectMatrix n))
    _ = elimMatrix n *
          ((expJacobian C)⁻¹ *
            ((1 / 2 : ℝ) •
              (C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) + (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C))) *
          diagSelectMatrix n := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = elimMatrix n * (1 + Q2 * arithLogMeanDefectDiag C * Q2t) * diagSelectMatrix n := by
      rw [hprod]
    _ = gftLeftRemainder C := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, elimMatrix_mul_diagSelectMatrix,
        zero_add, gftLeftRemainder]
      simp only [Q2, Q2t, Matrix.mul_assoc]

/-- Exact algebraic decomposition of $V_\gamma(C) - (1 + \kappa) I_d$ into three second-order
remainder terms for any positive-definite matrix $C$. -/
private lemma avarGft_sub_smul_one_eq {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    (κ : ℝ) :
    avarGft C κ - (1 + κ) • (1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ) =
      (2 * (1 + κ)) •
        (elimMatrix n * ((expJacobian C)⁻¹ * (C ⊗ₖ C) * (expJacobian C)⁻¹ - 1) *
            symmMatrix n * (elimMatrix n)ᵀ -
          (elimMatrix n * (expJacobian C)⁻¹) * ((C ⊗ₖ C) * symmMatrix n) *
            (gftLeftRemainder C)ᵀ -
          gftLeftRemainder C * ((C ⊗ₖ C) * symmMatrix n) *
            (elimMatrix n * (expJacobian C)⁻¹ * corrJacobian C)ᵀ) := by
  set L₀ := elimMatrix n * (expJacobian C)⁻¹
  set R := gftLeftRemainder C
  set L₁ := elimMatrix n * (expJacobian C)⁻¹ * corrJacobian C
  set M := (C ⊗ₖ C) * symmMatrix n
  have hL₁ : L₁ = L₀ - R := elimMatrix_mul_expJacobian_inv_mul_corrJacobian_eq hC
  have hV :
      avarGft C κ = (2 * (1 + κ)) • (L₁ * M * L₁ᵀ) := by
    rw [avarGft_def, asymptoticCovCorr_def, ← two_smul_symmMatrix]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [mul_comm (1 + κ) 2]
    congr 1
    dsimp [L₁, M]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, expJacobian_inv_transpose]
    simp only [Matrix.mul_assoc]
  have hL₀ML₀ :
      L₀ * M * L₀ᵀ - (1 / 2 : ℝ) • 1 =
        elimMatrix n * ((expJacobian C)⁻¹ * (C ⊗ₖ C) * (expJacobian C)⁻¹ - 1) *
          symmMatrix n * (elimMatrix n)ᵀ := by
    have h1 :
        L₀ * M * L₀ᵀ =
          elimMatrix n * ((expJacobian C)⁻¹ * (C ⊗ₖ C) * (expJacobian C)⁻¹) *
            symmMatrix n * (elimMatrix n)ᵀ := by
      dsimp [L₀, M]
      rw [Matrix.transpose_mul, expJacobian_inv_transpose]
      calc elimMatrix n * (expJacobian C)⁻¹ * ((C ⊗ₖ C) * symmMatrix n) *
            ((expJacobian C)⁻¹ * (elimMatrix n)ᵀ)
        _ = elimMatrix n * (expJacobian C)⁻¹ * (C ⊗ₖ C) *
              (symmMatrix n * (expJacobian C)⁻¹) * (elimMatrix n)ᵀ := by
          simp only [Matrix.mul_assoc]
        _ = elimMatrix n * ((expJacobian C)⁻¹ * (C ⊗ₖ C) * (expJacobian C)⁻¹) *
              symmMatrix n * (elimMatrix n)ᵀ := by
          rw [symmMatrix_mul_expJacobian_inv]
          simp only [Matrix.mul_assoc]
    rw [h1, ← elimMatrix_mul_symmMatrix_mul_transpose n, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.sub_mul, Matrix.mul_one]
  have h1 :
      (1 + κ) • (1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ) =
        (2 * (1 + κ)) • ((1 / 2 : ℝ) • 1) := by
    rw [smul_smul]
    congr 1
    ring
  rw [hV, h1, ← smul_sub]
  congr 1
  have hexp :
      L₁ * M * L₁ᵀ = L₀ * M * L₀ᵀ - L₀ * M * Rᵀ - R * M * L₁ᵀ := by
    calc L₁ * M * L₁ᵀ
      _ = (L₀ - R) * M * L₁ᵀ := by rw [← hL₁]
      _ = L₀ * M * L₁ᵀ - R * M * L₁ᵀ := by rw [Matrix.sub_mul, Matrix.sub_mul]
      _ = L₀ * M * (L₀ - R)ᵀ - R * M * L₁ᵀ := by rw [hL₁]
      _ = L₀ * M * L₀ᵀ - L₀ * M * Rᵀ - R * M * L₁ᵀ := by
        rw [Matrix.transpose_sub, Matrix.mul_sub]
  rw [hexp, ← hL₀ML₀]
  abel

/-- **Quantitative second-order local orthogonality bound for the GFT asymptotic covariance matrix**
(`cor:secondorderorthogonality`, third equation, line 653): for any symmetric perturbation
$\Delta \in \mathbb{R}^{n \times n}$ with $\|\Delta\|_2 \le 1 / 2$,
$\|V_\gamma(I_n + \Delta) - (1 + \kappa) I_d\|_2 \le 98 |1 + \kappa| \|\Delta\|_2^2$. -/
theorem l2_opNorm_avarGft_one_add_sub_le {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : Δ.IsSymm) (hΔnorm : ‖Δ‖ ≤ 1 / 2) (κ : ℝ) :
    ‖avarGft (1 + Δ) κ - (1 + κ) • (1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ)‖ ≤
      98 * |1 + κ| * ‖Δ‖ ^ 2 := by
  set C := (1 : Matrix (Fin n) (Fin n) ℝ) + Δ
  have hC : C.PosDef := posDef_one_add_of_norm_le_half hΔ hΔnorm
  set Q2 := symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C
  set Q2t := (symmEigenvectorMatrix C)ᵀ ⊗ₖ (symmEigenvectorMatrix C)ᵀ
  have hQ2_norm : ‖Q2‖ ≤ 1 :=
    l2_opNorm_le_one_of_transpose_mul_self_eq_one
      (by
        rw [Matrix.transpose_kronecker]
        exact symmEigenvectorMatrix_kronecker_transpose_mul_self C)
  have hQ2t_norm : ‖Q2t‖ ≤ 1 :=
    l2_opNorm_le_one_of_transpose_mul_self_eq_one
      (by
        dsimp [Q2t]
        rw [Matrix.transpose_kronecker, Matrix.transpose_transpose]
        exact symmEigenvectorMatrix_kronecker_mul_transpose_self C)
  have hEl_norm : ‖elimMatrix n‖ ≤ 1 := l2_opNorm_elimMatrix_le_one n
  have hElt_norm : ‖(elimMatrix n)ᵀ‖ ≤ 1 := l2_opNorm_elimMatrix_transpose_le_one n
  have hNn_norm : ‖symmMatrix n‖ ≤ 1 := l2_opNorm_symmMatrix_le_one n
  have hMd_norm : ‖diagSelectMatrix n‖ ≤ 1 := l2_opNorm_diagSelectMatrix_le_one n
  have hG_sub :
      ‖(expJacobian C)⁻¹ * (C ⊗ₖ C) * (expJacobian C)⁻¹ - 1‖ ≤ 4 * ‖Δ‖ ^ 2 := by
    rw [← norm_neg, neg_sub, one_sub_expJacobian_inv_mul_kronecker_mul_inv_eq hC,
      ← Matrix.transpose_kronecker (symmEigenvectorMatrix C) (symmEigenvectorMatrix C),
      l2_opNorm_orthog_conj (U := symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C)
        (symmEigenvectorMatrix_kronecker_transpose_mul_self C)
        (symmEigenvectorMatrix_kronecker_mul_transpose_self C),
      ← Matrix.diagonal_one, contractionDiag_def, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ij ↦ ?_
    have hb := one_sub_mul_div_logMean_sq_bounds
      (symmEigenvalues_pos hC ij.1) (symmEigenvalues_pos hC ij.2)
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2.trans (eigenvalue_spread_ratio_le hΔ hΔnorm ij.1 ij.2)
  have hDef_norm : ‖arithLogMeanDefectDiag C‖ ≤ 4 * ‖Δ‖ ^ 2 := by
    rw [arithLogMeanDefectDiag, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ij ↦ ?_
    have hb := add_div_two_mul_logMean_sub_one_bounds
      (symmEigenvalues_pos hC ij.1) (symmEigenvalues_pos hC ij.2)
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2.trans (eigenvalue_spread_ratio_le hΔ hΔnorm ij.1 ij.2)
  have hR_norm : ‖gftLeftRemainder C‖ ≤ 4 * ‖Δ‖ ^ 2 := by
    dsimp [gftLeftRemainder]
    calc ‖elimMatrix n * Q2 * arithLogMeanDefectDiag C * Q2t * diagSelectMatrix n‖
      _ ≤ ‖elimMatrix n * Q2 * arithLogMeanDefectDiag C * Q2t‖ * ‖diagSelectMatrix n‖ :=
        Matrix.l2_opNorm_mul _ _
      _ ≤ (‖elimMatrix n * Q2 * arithLogMeanDefectDiag C‖ * ‖Q2t‖) * ‖diagSelectMatrix n‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖elimMatrix n * Q2‖ * ‖arithLogMeanDefectDiag C‖) * ‖Q2t‖) * ‖diagSelectMatrix n‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
          (norm_nonneg _)
      _ ≤ (((‖elimMatrix n‖ * ‖Q2‖) * ‖arithLogMeanDefectDiag C‖) * ‖Q2t‖) *
            ‖diagSelectMatrix n‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
            (norm_nonneg _))
          (norm_nonneg _)
      _ ≤ (((1 * 1) * (4 * ‖Δ‖ ^ 2)) * 1) * 1 := by
        gcongr
      _ = 4 * ‖Δ‖ ^ 2 := by ring
  have hRt_norm : ‖(gftLeftRemainder C)ᵀ‖ ≤ 4 * ‖Δ‖ ^ 2 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    exact hR_norm
  have hAinv_norm : ‖(expJacobian C)⁻¹‖ ≤ 2 := by
    rw [expJacobian_inv_eq hC,
      ← Matrix.transpose_kronecker (symmEigenvectorMatrix C) (symmEigenvectorMatrix C),
      l2_opNorm_orthog_conj (U := symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C)
        (symmEigenvectorMatrix_kronecker_transpose_mul_self C)
        (symmEigenvectorMatrix_kronecker_mul_transpose_self C),
      xiInvMatrix_def, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_two).mpr fun ij ↦ ?_
    have hi := (symmEigenvalues_one_add_bounds hΔ hΔnorm ij.1).1
    have hj := (symmEigenvalues_one_add_bounds hΔ hΔnorm ij.2).1
    have hLM_pos := logMean_pos (symmEigenvalues_pos hC ij.1) (symmEigenvalues_pos hC ij.2)
    have hGM := sqrt_mul_le_logMean (symmEigenvalues_pos hC ij.1) (symmEigenvalues_pos hC ij.2)
    have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt (symmEigenvalues C ij.1 * symmEigenvalues C ij.2) := by
      have h14 : (1 / 2 : ℝ) ^ 2 ≤ symmEigenvalues C ij.1 * symmEigenvalues C ij.2 := by
        nlinarith
      have hsq := Real.sqrt_le_sqrt h14
      rwa [Real.sqrt_sq (by norm_num)] at hsq
    have hLM_ge : (1 / 2 : ℝ) ≤ logMean (symmEigenvalues C ij.1) (symmEigenvalues C ij.2) :=
      hhalf.trans hGM
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hLM_pos.le)]
    calc (logMean (symmEigenvalues C ij.1) (symmEigenvalues C ij.2))⁻¹
      _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hLM_ge
      _ = 2 := by norm_num
  have hCC_norm : ‖C ⊗ₖ C‖ ≤ 9 / 4 := by
    rw [kronecker_self_eq_spectral hC.isHermitian,
      ← Matrix.transpose_kronecker (symmEigenvectorMatrix C) (symmEigenvectorMatrix C),
      l2_opNorm_orthog_conj (U := symmEigenvectorMatrix C ⊗ₖ symmEigenvectorMatrix C)
        (symmEigenvectorMatrix_kronecker_transpose_mul_self C)
        (symmEigenvectorMatrix_kronecker_mul_transpose_self C),
      Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun ij ↦ ?_
    have hi_pos := symmEigenvalues_pos hC ij.1
    have hj_pos := symmEigenvalues_pos hC ij.2
    have hi_hi := (symmEigenvalues_one_add_bounds hΔ hΔnorm ij.1).2
    have hj_hi := (symmEigenvalues_one_add_bounds hΔ hΔnorm ij.2).2
    rw [Real.norm_of_nonneg (mul_pos hi_pos hj_pos).le]
    nlinarith
  have hL0_norm : ‖elimMatrix n * (expJacobian C)⁻¹‖ ≤ 2 := by
    calc ‖elimMatrix n * (expJacobian C)⁻¹‖
      _ ≤ ‖elimMatrix n‖ * ‖(expJacobian C)⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * 2 := by gcongr
      _ = 2 := by ring
  have hM_norm : ‖(C ⊗ₖ C) * symmMatrix n‖ ≤ 9 / 4 := by
    calc ‖(C ⊗ₖ C) * symmMatrix n‖
      _ ≤ ‖C ⊗ₖ C‖ * ‖symmMatrix n‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (9 / 4) * 1 := by gcongr
      _ = 9 / 4 := by ring
  have hR_le_one : ‖gftLeftRemainder C‖ ≤ 1 := by
    have hsq_quarter : ‖Δ‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg Δ) hΔnorm 2
    nlinarith
  have hL1t_norm : ‖(elimMatrix n * (expJacobian C)⁻¹ * corrJacobian C)ᵀ‖ ≤ 3 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose,
      elimMatrix_mul_expJacobian_inv_mul_corrJacobian_eq hC]
    calc ‖elimMatrix n * (expJacobian C)⁻¹ - gftLeftRemainder C‖
      _ ≤ ‖elimMatrix n * (expJacobian C)⁻¹‖ + ‖gftLeftRemainder C‖ := norm_sub_le _ _
      _ ≤ 2 + 1 := add_le_add hL0_norm hR_le_one
      _ = 3 := by ring
  have hT1 :
      ‖elimMatrix n * ((expJacobian C)⁻¹ * (C ⊗ₖ C) * (expJacobian C)⁻¹ - 1) *
          symmMatrix n * (elimMatrix n)ᵀ‖ ≤
        4 * ‖Δ‖ ^ 2 := by
    calc ‖elimMatrix n * ((expJacobian C)⁻¹ * (C ⊗ₖ C) * (expJacobian C)⁻¹ - 1) *
            symmMatrix n * (elimMatrix n)ᵀ‖
      _ ≤ ‖elimMatrix n * ((expJacobian C)⁻¹ * (C ⊗ₖ C) * (expJacobian C)⁻¹ - 1) *
            symmMatrix n‖ * ‖(elimMatrix n)ᵀ‖ :=
        Matrix.l2_opNorm_mul _ _
      _ ≤ (‖elimMatrix n * ((expJacobian C)⁻¹ * (C ⊗ₖ C) * (expJacobian C)⁻¹ - 1)‖ *
            ‖symmMatrix n‖) * ‖(elimMatrix n)ᵀ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖elimMatrix n‖ * ‖(expJacobian C)⁻¹ * (C ⊗ₖ C) * (expJacobian C)⁻¹ - 1‖) *
            ‖symmMatrix n‖) * ‖(elimMatrix n)ᵀ‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
          (norm_nonneg _)
      _ ≤ ((1 * (4 * ‖Δ‖ ^ 2)) * 1) * 1 := by
        gcongr
      _ = 4 * ‖Δ‖ ^ 2 := by ring
  have hT2 :
      ‖(elimMatrix n * (expJacobian C)⁻¹) * ((C ⊗ₖ C) * symmMatrix n) *
          (gftLeftRemainder C)ᵀ‖ ≤
        18 * ‖Δ‖ ^ 2 := by
    calc ‖(elimMatrix n * (expJacobian C)⁻¹) * ((C ⊗ₖ C) * symmMatrix n) *
            (gftLeftRemainder C)ᵀ‖
      _ ≤ ‖(elimMatrix n * (expJacobian C)⁻¹) * ((C ⊗ₖ C) * symmMatrix n)‖ *
            ‖(gftLeftRemainder C)ᵀ‖ :=
        Matrix.l2_opNorm_mul _ _
      _ ≤ (‖elimMatrix n * (expJacobian C)⁻¹‖ * ‖(C ⊗ₖ C) * symmMatrix n‖) *
            ‖(gftLeftRemainder C)ᵀ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (2 * (9 / 4)) * (4 * ‖Δ‖ ^ 2) := by
        gcongr
      _ = 18 * ‖Δ‖ ^ 2 := by ring
  have hT3 :
      ‖gftLeftRemainder C * ((C ⊗ₖ C) * symmMatrix n) *
          (elimMatrix n * (expJacobian C)⁻¹ * corrJacobian C)ᵀ‖ ≤
        27 * ‖Δ‖ ^ 2 := by
    calc ‖gftLeftRemainder C * ((C ⊗ₖ C) * symmMatrix n) *
            (elimMatrix n * (expJacobian C)⁻¹ * corrJacobian C)ᵀ‖
      _ ≤ ‖gftLeftRemainder C * ((C ⊗ₖ C) * symmMatrix n)‖ *
            ‖(elimMatrix n * (expJacobian C)⁻¹ * corrJacobian C)ᵀ‖ :=
        Matrix.l2_opNorm_mul _ _
      _ ≤ (‖gftLeftRemainder C‖ * ‖(C ⊗ₖ C) * symmMatrix n‖) *
            ‖(elimMatrix n * (expJacobian C)⁻¹ * corrJacobian C)ᵀ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((4 * ‖Δ‖ ^ 2) * (9 / 4)) * 3 := by
        gcongr
      _ = 27 * ‖Δ‖ ^ 2 := by ring
  rw [avarGft_sub_smul_one_eq hC κ, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  set T₁ := elimMatrix n * ((expJacobian C)⁻¹ * (C ⊗ₖ C) * (expJacobian C)⁻¹ - 1) *
    symmMatrix n * (elimMatrix n)ᵀ
  set T₂ := (elimMatrix n * (expJacobian C)⁻¹) * ((C ⊗ₖ C) * symmMatrix n) *
    (gftLeftRemainder C)ᵀ
  set T₃ := gftLeftRemainder C * ((C ⊗ₖ C) * symmMatrix n) *
    (elimMatrix n * (expJacobian C)⁻¹ * corrJacobian C)ᵀ
  have hsum : ‖T₁ - T₂ - T₃‖ ≤ 49 * ‖Δ‖ ^ 2 := by
    have h12 : ‖T₁ - T₂‖ ≤ ‖T₁‖ + ‖T₂‖ := norm_sub_le _ _
    calc ‖T₁ - T₂ - T₃‖
      _ ≤ ‖T₁ - T₂‖ + ‖T₃‖ := norm_sub_le _ _
      _ ≤ (‖T₁‖ + ‖T₂‖) + ‖T₃‖ := add_le_add h12 le_rfl
      _ ≤ (4 * ‖Δ‖ ^ 2 + 18 * ‖Δ‖ ^ 2) + 27 * ‖Δ‖ ^ 2 :=
        add_le_add (add_le_add hT1 hT2) hT3
      _ = 49 * ‖Δ‖ ^ 2 := by ring
  calc 2 * |1 + κ| * ‖T₁ - T₂ - T₃‖
    _ ≤ 2 * |1 + κ| * (49 * ‖Δ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 98 * |1 + κ| * ‖Δ‖ ^ 2 := by ring

/-- **Corollary 1 (`cor:secondorderorthogonality`, third equation)**:
as $\|\Delta\|_2 \to 0$ over symmetric zero-diagonal perturbations $\Delta$:
$V_\gamma(I_n + \Delta) - (1 + \kappa) I_d = O(\|\Delta\|_2^2)$. -/
theorem isBigO_avarGft_one_add_sub (n : ℕ) (κ : ℝ) :
    (fun Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} ↦
      avarGft (1 + Δ.1) κ - (1 + κ) • (1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ))
      =O[𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩]
      (fun Δ ↦ ‖Δ.1‖ ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (98 * |1 + κ|) ?_
  have hcont : Continuous (fun Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} ↦
      ‖Δ.1‖) :=
    continuous_norm.comp continuous_subtype_val
  have hev : ∀ᶠ Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} in
      𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩, ‖Δ.1‖ < 1 / 2 := by
    have hopen : IsOpen (Set.Iio (1 / 2 : ℝ)) := isOpen_Iio
    have h0 : ‖(⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩ :
        {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0}).1‖ ∈ Set.Iio (1 / 2 : ℝ) := by
      change ‖(0 : Matrix (Fin n) (Fin n) ℝ)‖ < 1 / 2
      rw [norm_zero]
      norm_num
    exact hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds h0)
  filter_upwards [hev] with Δ hΔlt
  rw [Real.norm_of_nonneg (sq_nonneg ‖Δ.1‖)]
  exact l2_opNorm_avarGft_one_add_sub_le Δ.2.1 hΔlt.le κ

/-- **Sharpness limit of Theorem 1 (`thm:spectral`, lines 628, 854–856)**:
for all $n \in \mathbb{N}$ and $0 \le 1 + \kappa$, as $\Delta \to 0$ over symmetric perturbations,
$\|V_\gamma(I_n + \Delta)\|_2 \to (1 + \kappa)\|\Pi_{I_n}\|_2^2$. -/
theorem tendsto_l2_opNorm_avarGft_one (n : ℕ) {κ : ℝ} (hκ : 0 ≤ 1 + κ) :
    Tendsto
      (fun Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} ↦
        ‖avarGft (1 + Δ.1) κ‖)
      (𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩)
      (𝓝 ((1 + κ) * ‖piMatrix (1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2)) := by
  rw [← l2_opNorm_avarGft_one_eq_bound n hκ, Metric.tendsto_nhds]
  intro ε hε
  have hcont : Continuous (fun Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} ↦
      ‖Δ.1‖) :=
    continuous_norm.comp continuous_subtype_val
  have hev_half : ∀ᶠ Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} in
      𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩, ‖Δ.1‖ < 1 / 2 := by
    have h0 : ‖(⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩ :
        {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0}).1‖ ∈ Set.Iio (1 / 2 : ℝ) := by
      change ‖(0 : Matrix (Fin n) (Fin n) ℝ)‖ < 1 / 2
      rw [norm_zero]; norm_num
    exact hcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds h0)
  let δ : ℝ := Real.sqrt (ε / (98 * |1 + κ| + 1))
  have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos hε (by positivity))
  have hev_δ : ∀ᶠ Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} in
      𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩, ‖Δ.1‖ < δ := by
    have h0 : ‖(⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩ :
        {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0}).1‖ ∈ Set.Iio δ := by
      change ‖(0 : Matrix (Fin n) (Fin n) ℝ)‖ < δ
      rwa [norm_zero]
    exact hcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds h0)
  filter_upwards [hev_half, hev_δ] with Δ hΔ_half hΔ_δ
  rw [Real.dist_eq]
  have hdiff :
      |‖avarGft (1 + Δ.1) κ‖ - ‖avarGft (1 : Matrix (Fin n) (Fin n) ℝ) κ‖| ≤
        ‖avarGft (1 + Δ.1) κ - avarGft (1 : Matrix (Fin n) (Fin n) ℝ) κ‖ :=
    abs_norm_sub_norm_le _ _
  have hquad :
      ‖avarGft (1 + Δ.1) κ - avarGft (1 : Matrix (Fin n) (Fin n) ℝ) κ‖ ≤
        98 * |1 + κ| * ‖Δ.1‖ ^ 2 := by
    rw [avarGft_one]
    exact l2_opNorm_avarGft_one_add_sub_le Δ.2.1 hΔ_half.le κ
  have hsq_lt : ‖Δ.1‖ ^ 2 < ε / (98 * |1 + κ| + 1) := by
    have hsq1 : ‖Δ.1‖ ^ 2 < δ ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hδ]; exact hΔ_δ)
    rwa [Real.sq_sqrt (div_pos hε (by positivity)).le] at hsq1
  have hmul : (98 * |1 + κ| + 1) * ‖Δ.1‖ ^ 2 < ε :=
    (lt_div_iff₀' (by positivity)).mp hsq_lt
  have hle : 98 * |1 + κ| * ‖Δ.1‖ ^ 2 ≤ (98 * |1 + κ| + 1) * ‖Δ.1‖ ^ 2 := by
    nlinarith [sq_nonneg ‖Δ.1‖]
  linarith

/-- **Sharpness limit of Theorem 1 (`thm:spectral`, lines 854–856)**: for $n \ge 2$ and
$0 \le 1 + \kappa$, as $\Delta \to 0$ over symmetric zero-diagonal perturbations,
$\|V_\gamma(I_n + \Delta)\|_2 \to 1 + \kappa$. -/
theorem tendsto_l2_opNorm_avarGft_one_eq {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 ≤ 1 + κ) :
    Tendsto
      (fun Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} ↦
        ‖avarGft (1 + Δ.1) κ‖)
      (𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩)
      (𝓝 (1 + κ)) := by
  have h := tendsto_l2_opNorm_avarGft_one n hκ
  rwa [l2_opNorm_piMatrix_one hn, one_pow, mul_one] at h

end Papers.arxiv_2606_13864
