module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiahua Jiang and Carmeliza Navasca, "Proximal Gradient-based Low Rank Tensor Decomposition for
State Dependent Riccati Equation", arXiv:2605.21885, https://arxiv.org/abs/2605.21885. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2605_21885.TensorCP

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Sparse CP Optimization, ISTA Majorization-Minimization, Golub-Kahan Hybrid Reduction, and PGS

Formalization of Section 3.1 (Tensor Rank via Sparse Optimization, Eq. (12a), Eq. (13),
Majorization-Minimization / Iterative Soft Thresholding Algorithm, and Flexible Hybrid /
Golub-Kahan bidiagonalization reduction) and Section 4.3 Algorithm 2 (Proximal Gradient-Sparse
and `PGS+ALSk`) of Jiang and Navasca (2026), `arXiv:2605.21885`:

1. **Sparse CP objective and smooth gradient (Eq. (12a), Eq. (13))**:
   `SparseProximal.cpSmoothLoss`, `SparseProximal.cpSparseObj`, `SparseProximal.cpNormObj`,
   `SparseProximal.cpSmoothLoss_eq_half_frobeniusNorm_sq`,
   `SparseProximal.hasGradientAt_cpSmoothLoss`, and Lipschitz gradient bound
   `SparseProximal.norm_grad_cpSmoothLoss_sub_le`.
2. **Majorization-Minimization (MM) quadratic surrogate and ISTA update**:
   `SparseProximal.cpQuadraticMajorizer`, `SparseProximal.cpSmoothLoss_le_quadraticMajorizer`,
   `SparseProximal.istaAlphaStep`, `SparseProximal.isMinOn_mmSurrogate_istaAlphaStep`,
   `SparseProximal.mmSurrogate_le_forall_iff_eq_istaAlphaStep`,
   `SparseProximal.cpSparseObj_istaAlphaStep_le`, and support/sparsity thresholding
   `SparseProximal.istaAlphaStep_apply_eq_zero_iff` / `SparseProximal.l0Norm_istaAlphaStep_le`.
3. **Flexible hybrid reweighting and Golub-Kahan bidiagonalization reduction**:
   `SparseProximal.hybridReweightedObj`, `SparseProximal.hybridHatObj`,
   `SparseProximal.hybridReweightedObj_eq_hybridHatObj`,
   `SparseProximal.golubKahanReducedObj`, `SparseProximal.hybrid_subspace_reduction_iff`,
   `SparseProximal.hybridTikhonovObj`, `SparseProximal.hybridTikhonovHatObj`,
   `SparseProximal.hybridTikhonovObj_eq_hybridTikhonovHatObj`,
   `SparseProximal.golubKahanReducedNormObj`,
   `SparseProximal.sq_norm_design_sub_target_eq_golubKahan`,
   `SparseProximal.hybrid_subspace_reduction_sq_iff`,
   `SparseProximal.hybrid_subspace_reduction_norm_iff`, and tridiagonal normal-equation
   structure `SparseProximal.golubKahan_tridiagonal_normal_eq` for lower bidiagonal `M_k`.
4. **Proximal Gradient-Sparse (Algorithm 2) & `PGS+ALSk`**:
   `SparseProximal.pgsStep`, `SparseProximal.pgsIter`, `SparseProximal.estimatedRank`,
   `SparseProximal.pgsAlsK`, monotone objective descent `SparseProximal.cpSparseObj_pgsStep_le`,
   and concrete `2 × 2 × 2` rank-selection and Golub-Kahan witnesses.

## Main declarations

* `SparseProximal.cpSmoothLoss`, `SparseProximal.cpSparseObj`, `SparseProximal.cpNormObj`,
  `SparseProximal.cpSmoothLoss_eq_half_frobeniusNorm_sq`,
  `SparseProximal.hasGradientAt_cpSmoothLoss`, `SparseProximal.norm_grad_cpSmoothLoss_sub_le`.
* `SparseProximal.cpQuadraticMajorizer`, `SparseProximal.cpSmoothLoss_le_quadraticMajorizer`,
  `SparseProximal.istaAlphaStep`, `SparseProximal.isMinOn_mmSurrogate_istaAlphaStep`,
  `SparseProximal.mmSurrogate_le_forall_iff_eq_istaAlphaStep`,
  `SparseProximal.cpSparseObj_istaAlphaStep_le`,
  `SparseProximal.istaAlphaStep_apply_eq_zero_iff`, `SparseProximal.l0Norm_istaAlphaStep_le`.
* `SparseProximal.hybridReweightedObj`, `SparseProximal.hybridHatObj`,
  `SparseProximal.hybridReweightedObj_eq_hybridHatObj`,
  `SparseProximal.golubKahanReducedObj`, `SparseProximal.hybrid_subspace_reduction_iff`,
  `SparseProximal.hybridTikhonovObj`, `SparseProximal.hybridTikhonovHatObj`,
  `SparseProximal.hybridTikhonovObj_eq_hybridTikhonovHatObj`,
  `SparseProximal.golubKahanReducedNormObj`,
  `SparseProximal.sq_norm_design_sub_target_eq_golubKahan`,
  `SparseProximal.hybrid_subspace_reduction_sq_iff`,
  `SparseProximal.hybrid_subspace_reduction_norm_iff`,
  `SparseProximal.golubKahan_tridiagonal_normal_eq`.
* `SparseProximal.pgsStep`, `SparseProximal.pgsIter`, `SparseProximal.estimatedRank`,
  `SparseProximal.pgsAlsK`, `SparseProximal.cpSparseObj_pgsStep_le`,
  `SparseProximal.exists_ista_rank_recovery_fin_two`,
  `SparseProximal.exists_pgsStep_descent_fin_two`,
  `SparseProximal.exists_golubKahan_reduction_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.21885`, dated 2026-05-21):
* Section 3.1, Eq. (12a) & Eq. (13) (lines 230-245):
  `SparseProximal.cpSmoothLoss`, `SparseProximal.cpSparseObj`, `SparseProximal.cpNormObj`,
  `SparseProximal.cpSmoothLoss_eq_half_frobeniusNorm_sq`,
  `SparseProximal.hasGradientAt_cpSmoothLoss`.
* Section 3.1, ISTA & Majorization-Minimization (lines 247-254):
  `SparseProximal.cpQuadraticMajorizer`, `SparseProximal.cpSmoothLoss_le_quadraticMajorizer`,
  `SparseProximal.istaAlphaStep`, `SparseProximal.isMinOn_mmSurrogate_istaAlphaStep`,
  `SparseProximal.cpSparseObj_istaAlphaStep_le`.
* Section 3.1, Flexible Hybrid & Golub-Kahan bidiagonalization (lines 255-263):
  `SparseProximal.hybridReweightedObj`, `SparseProximal.hybridHatObj`,
  `SparseProximal.hybridReweightedObj_eq_hybridHatObj`,
  `SparseProximal.golubKahanReducedObj`, `SparseProximal.hybrid_subspace_reduction_iff`,
  `SparseProximal.hybridTikhonovObj`, `SparseProximal.hybridTikhonovHatObj`,
  `SparseProximal.sq_norm_design_sub_target_eq_golubKahan`,
  `SparseProximal.hybrid_subspace_reduction_sq_iff`,
  `SparseProximal.hybrid_subspace_reduction_norm_iff`,
  `SparseProximal.golubKahan_tridiagonal_normal_eq`.
* Section 4.3, Algorithm 2 and `PGS+ALSk` (lines 283-325):
  `SparseProximal.pgsStep`, `SparseProximal.pgsIter`, `SparseProximal.estimatedRank`,
  `SparseProximal.pgsAlsK`, `SparseProximal.cpSparseObj_pgsStep_le`.

See `README.md` for formalization notes.
-/

public section

namespace Papers.arxiv_2605_21885.SparseProximal

open Filter
open scoped InnerProductSpace Matrix

/-! ### 1. Sparse CP Objective (Eq. (12a), Eq. (13)) and Exact Gradient -/

section SparseCPObjective

variable {I J K R : ℕ}

/-- Smooth quadratic data-fidelity term
`f(α) = (1 / 2) * ‖Qᵀ *ᵥ α - t‖₂² = (1 / 2) * ‖T - [α; X, Y, Z]_R‖_F²` in Eq. (13). -/
noncomputable def cpSmoothLoss (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (α : EuclideanSpace ℝ (Fin R)) : ℝ :=
  (1 / 2 : ℝ) * ‖(TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin α - TensorCP.vec3 T‖ ^ 2

theorem cpSmoothLoss_def (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (α : EuclideanSpace ℝ (Fin R)) :
    cpSmoothLoss T X Y Z α =
      (1 / 2 : ℝ) * ‖(TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin α - TensorCP.vec3 T‖ ^ 2 :=
  (rfl)

/-- Exact equality between `cpSmoothLoss` and
`(1 / 2) * Matrix.frobeniusNorm (T - [α; X, Y, Z]_R) ^ 2`. -/
theorem cpSmoothLoss_eq_half_frobeniusNorm_sq (T : TensorCP.Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (α : EuclideanSpace ℝ (Fin R)) :
    cpSmoothLoss T X Y Z α =
      (1 / 2 : ℝ) * Matrix.frobeniusNorm (T - TensorCP.cpReconstruct3 α.ofLp X Y Z) ^ 2 := by
  rw [cpSmoothLoss_def, TensorCP.frobeniusNorm_sub_cpReconstruct3_sq]

/-- Composite sparse CP objective `F(α) = cpSmoothLoss T X Y Z α + lam * EuclideanSpace.l1Norm α`
for the LASSO weight subproblem Eq. (13). -/
noncomputable def cpSparseObj (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) (lam : ℝ)
    (α : EuclideanSpace ℝ (Fin R)) : ℝ :=
  cpSmoothLoss T X Y Z α + lam * EuclideanSpace.l1Norm α

theorem cpSparseObj_def (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) (lam : ℝ)
    (α : EuclideanSpace ℝ (Fin R)) :
    cpSparseObj T X Y Z lam α = cpSmoothLoss T X Y Z α + lam * EuclideanSpace.l1Norm α := (rfl)

/-- Non-squared Frobenius-plus-`ℓ₁` objective `‖T - [α; X, Y, Z]_R‖_F + lam * ‖α‖₁` in
Eq. (12a). -/
noncomputable def cpNormObj (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) (lam : ℝ)
    (α : EuclideanSpace ℝ (Fin R)) : ℝ :=
  Matrix.frobeniusNorm (T - TensorCP.cpReconstruct3 α.ofLp X Y Z) +
    lam * EuclideanSpace.l1Norm α

theorem cpNormObj_def (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) (lam : ℝ)
    (α : EuclideanSpace ℝ (Fin R)) :
    cpNormObj T X Y Z lam α =
      Matrix.frobeniusNorm (T - TensorCP.cpReconstruct3 α.ofLp X Y Z) +
        lam * EuclideanSpace.l1Norm α := (rfl)

/-- Exact Euclidean gradient of `cpSmoothLoss`:
`∇_α f(α) = Q *ᵥ (Qᵀ *ᵥ α - t)`, matching `(αᵀ Q - t) Qᵀ` in Section 3.1 (line 244). -/
noncomputable def cpSmoothLossGrad (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (α : EuclideanSpace ℝ (Fin R)) : EuclideanSpace ℝ (Fin R) :=
  (TensorCP.cpDesignMatrix X Y Z).toEuclideanLin
    ((TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin α - TensorCP.vec3 T)

theorem cpSmoothLossGrad_def (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (α : EuclideanSpace ℝ (Fin R)) :
    cpSmoothLossGrad T X Y Z α =
      (TensorCP.cpDesignMatrix X Y Z).toEuclideanLin
        ((TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin α - TensorCP.vec3 T) := (rfl)

private lemma inner_cpDesignMatrix_toEuclideanLin (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (u : EuclideanSpace ℝ (Fin I × Fin J × Fin K)) (v : EuclideanSpace ℝ (Fin R)) :
    ⟪(TensorCP.cpDesignMatrix X Y Z).toEuclideanLin u, v⟫_ℝ =
      ⟪u, (TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin v⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
    conj_trivial, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-- **Fréchet gradient of `cpSmoothLoss`**: `HasGradientAt (cpSmoothLoss T X Y Z)
(cpSmoothLossGrad T X Y Z α) α`. -/
theorem hasGradientAt_cpSmoothLoss (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (α : EuclideanSpace ℝ (Fin R)) :
    HasGradientAt (cpSmoothLoss T X Y Z) (cpSmoothLossGrad T X Y Z α) α := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let Qt : EuclideanSpace ℝ (Fin R) →L[ℝ] EuclideanSpace ℝ (Fin I × Fin J × Fin K) :=
    (TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin.toContinuousLinearMap
  let r : EuclideanSpace ℝ (Fin R) → EuclideanSpace ℝ (Fin I × Fin J × Fin K) :=
    fun β ↦ Qt β - TensorCP.vec3 T
  have hr : HasFDerivAt r Qt α := Qt.hasFDerivAt.sub_const (TensorCP.vec3 T)
  have heq : cpSmoothLoss T X Y Z = fun β ↦ (1 / 2 : ℝ) * ⟪r β, r β⟫_ℝ :=
    funext fun β ↦ by simp only [cpSmoothLoss_def, real_inner_self_eq_norm_sq, r, Qt,
      LinearMap.coe_toContinuousLinearMap']
  rw [heq]
  refine ((hr.inner ℝ hr).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext h
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, Qt, r,
    LinearMap.coe_toContinuousLinearMap', cpSmoothLossGrad_def]
  rw [inner_cpDesignMatrix_toEuclideanLin, real_inner_comm]
  ring

/-- Global Lipschitz bound on `cpSmoothLossGrad` with constant
`‖(cpDesignMatrix X Y Z)ᵀ.toEuclideanLin.toContinuousLinearMap‖ ^ 2`. -/
theorem norm_grad_cpSmoothLoss_sub_le (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (α β : EuclideanSpace ℝ (Fin R)) :
    ‖cpSmoothLossGrad T X Y Z α - cpSmoothLossGrad T X Y Z β‖ ≤
      ‖(TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ‖α - β‖ := by
  let Qclm : EuclideanSpace ℝ (Fin I × Fin J × Fin K) →L[ℝ] EuclideanSpace ℝ (Fin R) :=
    (TensorCP.cpDesignMatrix X Y Z).toEuclideanLin.toContinuousLinearMap
  let Qtclm : EuclideanSpace ℝ (Fin R) →L[ℝ] EuclideanSpace ℝ (Fin I × Fin J × Fin K) :=
    (TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin.toContinuousLinearMap
  have hQ_norm : ‖Qclm‖ ≤ ‖Qtclm‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Qtclm) fun u ↦ ?_
    by_cases hu : Qclm u = 0
    · rw [hu, norm_zero]; positivity
    · have hpos : 0 < ‖Qclm u‖ := norm_pos_iff.mpr hu
      have hsq : ‖Qclm u‖ ^ 2 ≤ ‖Qtclm‖ * ‖u‖ * ‖Qclm u‖ := by
        rw [← real_inner_self_eq_norm_sq (Qclm u)]
        have hid : ⟪Qclm u, Qclm u⟫_ℝ = ⟪u, Qtclm (Qclm u)⟫_ℝ :=
          inner_cpDesignMatrix_toEuclideanLin X Y Z u (Qclm u)
        rw [hid]
        calc ⟪u, Qtclm (Qclm u)⟫_ℝ
            ≤ ‖u‖ * ‖Qtclm (Qclm u)‖ := real_inner_le_norm _ _
          _ ≤ ‖u‖ * (‖Qtclm‖ * ‖Qclm u‖) :=
              mul_le_mul_of_nonneg_left (Qtclm.le_opNorm _) (norm_nonneg _)
          _ = ‖Qtclm‖ * ‖u‖ * ‖Qclm u‖ := by ring
      exact le_of_mul_le_mul_right (by simpa only [sq] using hsq) hpos
  have hdiff : cpSmoothLossGrad T X Y Z α - cpSmoothLossGrad T X Y Z β =
      Qclm (Qtclm (α - β)) := by
    simp only [cpSmoothLossGrad_def, Qclm, Qtclm, LinearMap.coe_toContinuousLinearMap',
      ← map_sub, sub_sub_sub_cancel_right]
  rw [hdiff]
  calc ‖Qclm (Qtclm (α - β))‖
      ≤ ‖Qclm‖ * ‖Qtclm (α - β)‖ := Qclm.le_opNorm _
    _ ≤ ‖Qtclm‖ * (‖Qtclm‖ * ‖α - β‖) :=
        mul_le_mul hQ_norm (Qtclm.le_opNorm _) (norm_nonneg _) (norm_nonneg _)
    _ = ‖Qtclm‖ ^ 2 * ‖α - β‖ := by ring

end SparseCPObjective

/-! ### 2. Majorization-Minimization Quadratic Surrogate and ISTA Proximal Step -/

section MajorizationMinimizationISTA

variable {I J K R : ℕ}

/-- Majorization-Minimization quadratic surrogate around `α₀` with step-curvature `τ`:
`Q_τ(α; α₀) = f(α₀) + ⟪∇f(α₀), α - α₀⟫_ℝ + (τ / 2) * ‖α - α₀‖²` (lines 250-254). -/
noncomputable def cpQuadraticMajorizer (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) (τ : ℝ)
    (α₀ α : EuclideanSpace ℝ (Fin R)) : ℝ :=
  cpSmoothLoss T X Y Z α₀ + ⟪cpSmoothLossGrad T X Y Z α₀, α - α₀⟫_ℝ +
    (τ / 2) * ‖α - α₀‖ ^ 2

theorem cpQuadraticMajorizer_def (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) (τ : ℝ)
    (α₀ α : EuclideanSpace ℝ (Fin R)) :
    cpQuadraticMajorizer T X Y Z τ α₀ α =
      cpSmoothLoss T X Y Z α₀ + ⟪cpSmoothLossGrad T X Y Z α₀, α - α₀⟫_ℝ +
        (τ / 2) * ‖α - α₀‖ ^ 2 := (rfl)

@[simp, grind =] theorem cpQuadraticMajorizer_self (T : TensorCP.Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (τ : ℝ) (α₀ : EuclideanSpace ℝ (Fin R)) :
    cpQuadraticMajorizer T X Y Z τ α₀ α₀ = cpSmoothLoss T X Y Z α₀ := by
  simp [cpQuadraticMajorizer_def]

/-- Exact quadratic expansion of `cpSmoothLoss`:
`f(α) = f(α₀) + ⟪∇f(α₀), α - α₀⟫_ℝ + (1 / 2) * ‖Qᵀ (α - α₀)‖²`. -/
theorem cpSmoothLoss_eq_taylor (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (α₀ α : EuclideanSpace ℝ (Fin R)) :
    cpSmoothLoss T X Y Z α =
      cpSmoothLoss T X Y Z α₀ + ⟪cpSmoothLossGrad T X Y Z α₀, α - α₀⟫_ℝ +
        (1 / 2 : ℝ) * ‖(TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin (α - α₀)‖ ^ 2 := by
  let Qt := (TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin
  let r₀ := Qt α₀ - TensorCP.vec3 T
  let d := Qt (α - α₀)
  have hr : Qt α - TensorCP.vec3 T = r₀ + d := by
    dsimp only [r₀, d, Qt]; rw [map_sub]; abel
  have hinner : ⟪cpSmoothLossGrad T X Y Z α₀, α - α₀⟫_ℝ = ⟪r₀, d⟫_ℝ := by
    rw [cpSmoothLossGrad_def]; exact inner_cpDesignMatrix_toEuclideanLin X Y Z r₀ (α - α₀)
  simp only [cpSmoothLoss_def]
  change (1 / 2 : ℝ) * ‖Qt α - TensorCP.vec3 T‖ ^ 2 =
    (1 / 2 : ℝ) * ‖r₀‖ ^ 2 + ⟪cpSmoothLossGrad T X Y Z α₀, α - α₀⟫_ℝ + (1 / 2 : ℝ) * ‖d‖ ^ 2
  rw [hr, hinner, norm_add_sq_real]; ring

/-- **Majorization-Minimization descent lemma**: whenever `‖Qᵀ‖² ≤ τ`,
`cpSmoothLoss T X Y Z α ≤ cpQuadraticMajorizer T X Y Z τ α₀ α` for all `α, α₀`. -/
theorem cpSmoothLoss_le_quadraticMajorizer (T : TensorCP.Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    {τ : ℝ}
    (hτ : ‖(TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ τ)
    (α₀ α : EuclideanSpace ℝ (Fin R)) :
    cpSmoothLoss T X Y Z α ≤ cpQuadraticMajorizer T X Y Z τ α₀ α := by
  rw [cpSmoothLoss_eq_taylor T X Y Z α₀ α, cpQuadraticMajorizer_def]
  let Qtclm := (TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin.toContinuousLinearMap
  have hnorm : ‖Qtclm (α - α₀)‖ ^ 2 ≤ τ * ‖α - α₀‖ ^ 2 := by
    calc ‖Qtclm (α - α₀)‖ ^ 2
        ≤ (‖Qtclm‖ * ‖α - α₀‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (Qtclm.le_opNorm _) 2
      _ = ‖Qtclm‖ ^ 2 * ‖α - α₀‖ ^ 2 := by ring
      _ ≤ τ * ‖α - α₀‖ ^ 2 := mul_le_mul_of_nonneg_right hτ (sq_nonneg _)
  change ‖(TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin (α - α₀)‖ ^ 2 ≤
    τ * ‖α - α₀‖ ^ 2 at hnorm
  linarith

/-- Iterative Soft Thresholding Algorithm (ISTA) closed-form proximal gradient update
`softThreshold (lam / τ) (α₀ - (1 / τ) • ∇f(α₀))` solving lines 250-254. -/
noncomputable def istaAlphaStep (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) (τ lam : ℝ)
    (α₀ : EuclideanSpace ℝ (Fin R)) : EuclideanSpace ℝ (Fin R) :=
  EuclideanSpace.softThreshold (lam / τ) (α₀ - (1 / τ) • cpSmoothLossGrad T X Y Z α₀)

theorem istaAlphaStep_def (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) (τ lam : ℝ)
    (α₀ : EuclideanSpace ℝ (Fin R)) :
    istaAlphaStep T X Y Z τ lam α₀ =
      EuclideanSpace.softThreshold (lam / τ) (α₀ - (1 / τ) • cpSmoothLossGrad T X Y Z α₀) := (rfl)

private lemma mmSurrogate_eq_scaled_proximal (T : TensorCP.Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) (lam : ℝ) (α₀ α : EuclideanSpace ℝ (Fin R)) :
    cpQuadraticMajorizer T X Y Z τ α₀ α + lam * EuclideanSpace.l1Norm α =
      τ * ((1 / 2 : ℝ) * ‖(α₀ - (1 / τ) • cpSmoothLossGrad T X Y Z α₀) - α‖ ^ 2 +
        (lam / τ) * ∑ r : Fin R, |α r|) +
        (cpSmoothLoss T X Y Z α₀ - (1 / (2 * τ)) * ‖cpSmoothLossGrad T X Y Z α₀‖ ^ 2) := by
  let g := cpSmoothLossGrad T X Y Z α₀
  let y := α₀ - (1 / τ) • g
  have hy_sub : y - α = (α₀ - α) - (1 / τ) • g := by dsimp only [y]; abel
  have hnorm : ‖y - α‖ ^ 2 =
      ‖α - α₀‖ ^ 2 - 2 * (1 / τ) * ⟪g, α₀ - α⟫_ℝ + (1 / τ) ^ 2 * ‖g‖ ^ 2 := by
    rw [hy_sub, norm_sub_sq_real, norm_sub_rev, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, real_inner_comm (α₀ - α) g]
    ring
  have hinner_neg : ⟪g, α₀ - α⟫_ℝ = -⟪g, α - α₀⟫_ℝ := by
    rw [← neg_sub α α₀, inner_neg_right]
  rw [cpQuadraticMajorizer_def, EuclideanSpace.l1Norm_def]
  change cpSmoothLoss T X Y Z α₀ + ⟪g, α - α₀⟫_ℝ + (τ / 2) * ‖α - α₀‖ ^ 2 +
      lam * ∑ r : Fin R, |α r| =
    τ * ((1 / 2 : ℝ) * ‖y - α‖ ^ 2 + (lam / τ) * ∑ r : Fin R, |α r|) +
      (cpSmoothLoss T X Y Z α₀ - (1 / (2 * τ)) * ‖g‖ ^ 2)
  rw [hnorm, hinner_neg]
  field_simp [hτ]
  ring

/-- **Unique global optimality of ISTA proximal step for the MM surrogate (lines 250-254)**:
for `0 < τ` and `0 ≤ lam`, `α` globally minimizes
`β ↦ cpQuadraticMajorizer T X Y Z τ α₀ β + lam * EuclideanSpace.l1Norm β` iff
`α = istaAlphaStep T X Y Z τ lam α₀`. -/
theorem mmSurrogate_le_forall_iff_eq_istaAlphaStep (T : TensorCP.Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 ≤ lam) (α₀ α : EuclideanSpace ℝ (Fin R)) :
    (∀ β : EuclideanSpace ℝ (Fin R),
        cpQuadraticMajorizer T X Y Z τ α₀ α + lam * EuclideanSpace.l1Norm α ≤
          cpQuadraticMajorizer T X Y Z τ α₀ β + lam * EuclideanSpace.l1Norm β) ↔
      α = istaAlphaStep T X Y Z τ lam α₀ := by
  let y := α₀ - (1 / τ) • cpSmoothLossGrad T X Y Z α₀
  have hiff := EuclideanSpace.proximal_le_forall_iff_eq_softThreshold (div_nonneg hlam hτ.le) y α
  rw [istaAlphaStep_def]
  change (∀ β : EuclideanSpace ℝ (Fin R),
      cpQuadraticMajorizer T X Y Z τ α₀ α + lam * EuclideanSpace.l1Norm α ≤
        cpQuadraticMajorizer T X Y Z τ α₀ β + lam * EuclideanSpace.l1Norm β) ↔
    α = EuclideanSpace.softThreshold (lam / τ) y
  rw [← hiff]
  refine ⟨fun h β ↦ ?_, fun h β ↦ ?_⟩
  · have hβ := h β
    rw [mmSurrogate_eq_scaled_proximal T X Y Z hτ.ne' lam α₀ α,
      mmSurrogate_eq_scaled_proximal T X Y Z hτ.ne' lam α₀ β] at hβ
    exact (mul_le_mul_iff_of_pos_left hτ).mp (by linarith)
  · rw [mmSurrogate_eq_scaled_proximal T X Y Z hτ.ne' lam α₀ α,
      mmSurrogate_eq_scaled_proximal T X Y Z hτ.ne' lam α₀ β]
    have hmul := (mul_le_mul_iff_of_pos_left hτ).mpr (h β)
    linarith

/-- `istaAlphaStep` is a global minimizer on `Set.univ` of the Majorization-Minimization objective
`β ↦ cpQuadraticMajorizer T X Y Z τ α₀ β + lam * EuclideanSpace.l1Norm β`. -/
theorem isMinOn_mmSurrogate_istaAlphaStep (T : TensorCP.Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 ≤ lam) (α₀ : EuclideanSpace ℝ (Fin R)) :
    IsMinOn (fun β : EuclideanSpace ℝ (Fin R) ↦
      cpQuadraticMajorizer T X Y Z τ α₀ β + lam * EuclideanSpace.l1Norm β)
      Set.univ (istaAlphaStep T X Y Z τ lam α₀) :=
  isMinOn_univ_iff.mpr
    ((mmSurrogate_le_forall_iff_eq_istaAlphaStep T X Y Z hτ hlam α₀ _).mpr rfl)

/-- **Monotone composite objective descent of ISTA**: when `0 < τ`, `‖Qᵀ‖² ≤ τ`, and `0 ≤ lam`,
`cpSparseObj T X Y Z lam (istaAlphaStep T X Y Z τ lam α₀) ≤ cpSparseObj T X Y Z lam α₀`. -/
theorem cpSparseObj_istaAlphaStep_le (T : TensorCP.Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    {τ lam : ℝ} (hτ : 0 < τ)
    (hLip : ‖(TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ τ)
    (hlam : 0 ≤ lam) (α₀ : EuclideanSpace ℝ (Fin R)) :
    cpSparseObj T X Y Z lam (istaAlphaStep T X Y Z τ lam α₀) ≤ cpSparseObj T X Y Z lam α₀ := by
  have hmaj := cpSmoothLoss_le_quadraticMajorizer T X Y Z hLip α₀
    (istaAlphaStep T X Y Z τ lam α₀)
  have hmin := (mmSurrogate_le_forall_iff_eq_istaAlphaStep T X Y Z hτ hlam α₀
    (istaAlphaStep T X Y Z τ lam α₀)).mpr rfl α₀
  rw [cpQuadraticMajorizer_self] at hmin
  simp only [cpSparseObj_def] at *
  linarith

/-- Coordinatewise soft-thresholding sparsity criterion: the `r`-th weight vanishes after an ISTA
step iff `|(α₀ - (1 / τ) • ∇f(α₀)) r| ≤ lam / τ`. -/
theorem istaAlphaStep_apply_eq_zero_iff (T : TensorCP.Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 ≤ lam) (α₀ : EuclideanSpace ℝ (Fin R)) (r : Fin R) :
    istaAlphaStep T X Y Z τ lam α₀ r = 0 ↔
      |(α₀ - (1 / τ) • cpSmoothLossGrad T X Y Z α₀) r| ≤ lam / τ :=
  EuclideanSpace.softThreshold_apply_eq_zero_iff (div_nonneg hlam hτ.le) _ r

/-- Estimated rank `‖istaAlphaStep ...‖₀` never exceeds the candidate rank `R`. -/
theorem l0Norm_istaAlphaStep_le (T : TensorCP.Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (τ lam : ℝ) (α₀ : EuclideanSpace ℝ (Fin R)) :
    EuclideanSpace.l0Norm (istaAlphaStep T X Y Z τ lam α₀) ≤ R := by
  simpa only [Fintype.card_fin] using
    EuclideanSpace.l0Norm_le_card (istaAlphaStep T X Y Z τ lam α₀)

end MajorizationMinimizationISTA

/-! ### 3. Flexible Hybrid Reweighting and Golub-Kahan Bidiagonalization Reduction -/

section FlexibleHybridGolubKahan

variable {I J K R k : ℕ}

/-- Flexible hybrid `L_k`-reweighted objective
`‖Qᵀ α - t‖₂² + lam * ‖L_k α‖₂` (matching `main.tex:255-257` literally). -/
noncomputable def hybridReweightedObj (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (L : Matrix (Fin R) (Fin R) ℝ) (lam : ℝ) (α : EuclideanSpace ℝ (Fin R)) : ℝ :=
  ‖(TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin α - TensorCP.vec3 T‖ ^ 2 +
    lam * ‖L.toEuclideanLin α‖

theorem hybridReweightedObj_def (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (L : Matrix (Fin R) (Fin R) ℝ) (lam : ℝ) (α : EuclideanSpace ℝ (Fin R)) :
    hybridReweightedObj T X Y Z L lam α =
      ‖(TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin α - TensorCP.vec3 T‖ ^ 2 +
        lam * ‖L.toEuclideanLin α‖ := (rfl)

/-- Transformed hybrid objective in `αHat = L_k α`:
`‖Qᵀ L_k⁻¹ αHat - t‖₂² + lam * ‖αHat‖₂` (matching `main.tex:256-258` literally). -/
noncomputable def hybridHatObj (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (L : Matrix (Fin R) (Fin R) ℝ) (lam : ℝ) (αHat : EuclideanSpace ℝ (Fin R)) : ℝ :=
  ‖(TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin (L⁻¹.toEuclideanLin αHat) -
      TensorCP.vec3 T‖ ^ 2 + lam * ‖αHat‖

theorem hybridHatObj_def (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (L : Matrix (Fin R) (Fin R) ℝ) (lam : ℝ) (αHat : EuclideanSpace ℝ (Fin R)) :
    hybridHatObj T X Y Z L lam αHat =
      ‖(TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin (L⁻¹.toEuclideanLin αHat) -
          TensorCP.vec3 T‖ ^ 2 + lam * ‖αHat‖ := (rfl)

private lemma toEuclideanLin_mul_apply {m n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ)
    (v : EuclideanSpace ℝ p) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) : (1 : Matrix n n ℝ).toEuclideanLin v = v := by
  ext i
  simp [Matrix.toEuclideanLin]

/-- **Change-of-variables equivalence (`αHat = L_k α`)**: when `IsUnit L`, substituting
`α = L⁻¹ αHat` identifies `hybridReweightedObj` with `hybridHatObj`. -/
theorem hybridReweightedObj_eq_hybridHatObj (T : TensorCP.Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    {L : Matrix (Fin R) (Fin R) ℝ} (hL : IsUnit L) (lam : ℝ)
    (αHat : EuclideanSpace ℝ (Fin R)) :
    hybridReweightedObj T X Y Z L lam (L⁻¹.toEuclideanLin αHat) =
      hybridHatObj T X Y Z L lam αHat := by
  rw [hybridReweightedObj_def, hybridHatObj_def]
  have hmul : L.toEuclideanLin (L⁻¹.toEuclideanLin αHat) = αHat := by
    rw [← toEuclideanLin_mul_apply,
      Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det L).mp hL),
      toEuclideanLin_one_apply]
  rw [hmul]

/-- Standard squared-penalty Tikhonov / IRLS flexible hybrid objective
`‖Qᵀ α - t‖₂² + lam * ‖L_k α‖₂²`. -/
noncomputable def hybridTikhonovObj (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (L : Matrix (Fin R) (Fin R) ℝ) (lam : ℝ) (α : EuclideanSpace ℝ (Fin R)) : ℝ :=
  ‖(TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin α - TensorCP.vec3 T‖ ^ 2 +
    lam * ‖L.toEuclideanLin α‖ ^ 2

theorem hybridTikhonovObj_def (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (L : Matrix (Fin R) (Fin R) ℝ) (lam : ℝ) (α : EuclideanSpace ℝ (Fin R)) :
    hybridTikhonovObj T X Y Z L lam α =
      ‖(TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin α - TensorCP.vec3 T‖ ^ 2 +
        lam * ‖L.toEuclideanLin α‖ ^ 2 := (rfl)

/-- Transformed squared-penalty Tikhonov / IRLS objective in `αHat = L_k α`:
`‖Qᵀ L_k⁻¹ αHat - t‖₂² + lam * ‖αHat‖₂²`. -/
noncomputable def hybridTikhonovHatObj (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (L : Matrix (Fin R) (Fin R) ℝ) (lam : ℝ) (αHat : EuclideanSpace ℝ (Fin R)) : ℝ :=
  ‖(TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin (L⁻¹.toEuclideanLin αHat) -
      TensorCP.vec3 T‖ ^ 2 + lam * ‖αHat‖ ^ 2

theorem hybridTikhonovHatObj_def (T : TensorCP.Tensor3 I J K) (X : Matrix (Fin I) (Fin R) ℝ)
    (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (L : Matrix (Fin R) (Fin R) ℝ) (lam : ℝ) (αHat : EuclideanSpace ℝ (Fin R)) :
    hybridTikhonovHatObj T X Y Z L lam αHat =
      ‖(TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin (L⁻¹.toEuclideanLin αHat) -
          TensorCP.vec3 T‖ ^ 2 + lam * ‖αHat‖ ^ 2 := (rfl)

/-- **Change-of-variables equivalence (`αHat = L_k α`) for `hybridTikhonovObj`**: when
`IsUnit L`, substituting `α = L⁻¹ αHat` identifies `hybridTikhonovObj` with
`hybridTikhonovHatObj`. -/
theorem hybridTikhonovObj_eq_hybridTikhonovHatObj (T : TensorCP.Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    {L : Matrix (Fin R) (Fin R) ℝ} (hL : IsUnit L) (lam : ℝ)
    (αHat : EuclideanSpace ℝ (Fin R)) :
    hybridTikhonovObj T X Y Z L lam (L⁻¹.toEuclideanLin αHat) =
      hybridTikhonovHatObj T X Y Z L lam αHat := by
  rw [hybridTikhonovObj_def, hybridTikhonovHatObj_def]
  have hmul : L.toEuclideanLin (L⁻¹.toEuclideanLin αHat) = αHat := by
    rw [← toEuclideanLin_mul_apply,
      Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det L).mp hL),
      toEuclideanLin_one_apply]
  rw [hmul]

/-- Golub-Kahan projected `(k + 1) × k` objective with squared residual and unsquared penalty
`‖M_k y - β₁ e₁‖₂² + lam * ‖y‖₂`, matching the literal penalty convention of `main.tex:257`. -/
noncomputable def golubKahanReducedObj (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (β₁ lam : ℝ)
    (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ‖M.toEuclideanLin y - EuclideanSpace.single 0 β₁‖ ^ 2 + lam * ‖y‖

theorem golubKahanReducedObj_def (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (β₁ lam : ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    golubKahanReducedObj M β₁ lam y =
      ‖M.toEuclideanLin y - EuclideanSpace.single 0 β₁‖ ^ 2 + lam * ‖y‖ := (rfl)

/-- Golub-Kahan projected `(k + 1) × k` non-squared objective
`‖M_k y - β₁ e₁‖₂ + lam * ‖y‖₂` (line 260). -/
noncomputable def golubKahanReducedNormObj (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (β₁ lam : ℝ)
    (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ‖M.toEuclideanLin y - EuclideanSpace.single 0 β₁‖ + lam * ‖y‖

theorem golubKahanReducedNormObj_def (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (β₁ lam : ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    golubKahanReducedNormObj M β₁ lam y =
      ‖M.toEuclideanLin y - EuclideanSpace.single 0 β₁‖ + lam * ‖y‖ := (rfl)

private lemma inner_toEuclideanLin_transpose_apply {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    ⟪Aᵀ.toEuclideanLin u, v⟫_ℝ = ⟪u, A.toEuclideanLin v⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
    conj_trivial, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_orthonormal_cols_toEuclideanLin {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {U : Matrix m n ℝ} (hU : Uᵀ * U = 1)
    (y : EuclideanSpace ℝ n) : ‖U.toEuclideanLin y‖ = ‖y‖ := by
  classical
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq (U.toEuclideanLin y), ← real_inner_self_eq_norm_sq y,
    ← inner_toEuclideanLin_transpose_apply, ← toEuclideanLin_mul_apply, hU,
    toEuclideanLin_one_apply]

/-- Norm invariance along Golub-Kahan basis `Z_k = L_k⁻¹ V_k` when `IsUnit L_k` and `V_kᵀ V_k = 1`:
`‖L_k (Z_k y)‖ = ‖y‖`. -/
theorem norm_L_mulVec_Z_mulVec {L : Matrix (Fin R) (Fin R) ℝ} (hL : IsUnit L)
    {V : Matrix (Fin R) (Fin k) ℝ} (hV : Vᵀ * V = 1) (y : EuclideanSpace ℝ (Fin k)) :
    ‖L.toEuclideanLin ((L⁻¹ * V).toEuclideanLin y)‖ = ‖y‖ := by
  rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det L).mp hL), Matrix.one_mul]
  exact norm_orthonormal_cols_toEuclideanLin hV y

/-- **Pythagorean Golub-Kahan residual identity (lines 259-262)**:
when `Uᵀ * U = 1`, `Qᵀ * Z_k = U * M_k`, and `Uᵀ *ᵥ t = β₁ e₁`, for any
`y : EuclideanSpace ℝ (Fin k)`,
`‖Qᵀ (Z_k y) - t‖² = ‖M_k y - β₁ e₁‖² + ‖t - U (β₁ e₁)‖²`. -/
theorem sq_norm_design_sub_target_eq_golubKahan (T : TensorCP.Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (Zk : Matrix (Fin R) (Fin k) ℝ) (U : Matrix (Fin I × Fin J × Fin K) (Fin (k + 1)) ℝ)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (β₁ : ℝ)
    (hU : Uᵀ * U = 1) (hGK : (TensorCP.cpDesignMatrix X Y Z)ᵀ * Zk = U * M)
    (ht : Uᵀ.toEuclideanLin (TensorCP.vec3 T) = EuclideanSpace.single 0 β₁)
    (y : EuclideanSpace ℝ (Fin k)) :
    ‖(TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin (Zk.toEuclideanLin y) - TensorCP.vec3 T‖ ^ 2 =
      ‖M.toEuclideanLin y - EuclideanSpace.single 0 β₁‖ ^ 2 +
        ‖TensorCP.vec3 T - U.toEuclideanLin (EuclideanSpace.single 0 β₁)‖ ^ 2 := by
  let e₁ : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single 0 β₁
  let tPerp := TensorCP.vec3 T - U.toEuclideanLin e₁
  have hQZk : (TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin (Zk.toEuclideanLin y) =
      U.toEuclideanLin (M.toEuclideanLin y) := by
    rw [← toEuclideanLin_mul_apply, hGK, toEuclideanLin_mul_apply]
  have hdecomp : (TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin (Zk.toEuclideanLin y) -
      TensorCP.vec3 T = U.toEuclideanLin (M.toEuclideanLin y - e₁) - tPerp := by
    rw [hQZk, map_sub]; dsimp only [tPerp]; abel
  have horth : ⟪U.toEuclideanLin (M.toEuclideanLin y - e₁), tPerp⟫_ℝ = 0 := by
    rw [real_inner_comm, ← inner_toEuclideanLin_transpose_apply]
    have hUt : Uᵀ.toEuclideanLin tPerp = 0 := by
      dsimp only [tPerp]
      rw [map_sub, ← toEuclideanLin_mul_apply, hU, toEuclideanLin_one_apply, ht, sub_self]
    rw [hUt, inner_zero_left]
  rw [hdecomp, norm_sub_sq_real, horth, norm_orthonormal_cols_toEuclideanLin hU]
  ring

/-- **Exact Golub-Kahan subspace reduction for the literal `main.tex:257` objective**:
under `IsUnit L`, `Uᵀ * U = 1`, `Vᵀ * V = 1`, `Z_k = L⁻¹ * V`, `Qᵀ * Z_k = U * M_k`, and
`Uᵀ *ᵥ t = β₁ e₁`, `y` minimizes `golubKahanReducedObj M β₁ lam` iff `Z_k y` minimizes
`hybridReweightedObj T X Y Z L lam` over the subspace `Set.range Zk.toEuclideanLin`. -/
theorem hybrid_subspace_reduction_iff (T : TensorCP.Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (L : Matrix (Fin R) (Fin R) ℝ) (V : Matrix (Fin R) (Fin k) ℝ)
    (U : Matrix (Fin I × Fin J × Fin K) (Fin (k + 1)) ℝ)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (β₁ lam : ℝ)
    (hL : IsUnit L) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hGK : (TensorCP.cpDesignMatrix X Y Z)ᵀ * (L⁻¹ * V) = U * M)
    (ht : Uᵀ.toEuclideanLin (TensorCP.vec3 T) = EuclideanSpace.single 0 β₁)
    (y : EuclideanSpace ℝ (Fin k)) :
    IsMinOn (golubKahanReducedObj M β₁ lam) Set.univ y ↔
      IsMinOn (hybridReweightedObj T X Y Z L lam)
        (Set.range (L⁻¹ * V).toEuclideanLin) ((L⁻¹ * V).toEuclideanLin y) := by
  let Zk := L⁻¹ * V
  let c := ‖TensorCP.vec3 T - U.toEuclideanLin (EuclideanSpace.single 0 β₁)‖ ^ 2
  have hval (z : EuclideanSpace ℝ (Fin k)) :
      hybridReweightedObj T X Y Z L lam (Zk.toEuclideanLin z) =
        golubKahanReducedObj M β₁ lam z + c := by
    rw [hybridReweightedObj_def, golubKahanReducedObj_def,
      sq_norm_design_sub_target_eq_golubKahan T X Y Z Zk U M β₁ hU hGK ht z,
      norm_L_mulVec_Z_mulVec hL hV z]
    dsimp only [c]; ring
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
    Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
  · rw [hval y, hval z]; linarith [h z]
  · have hz := h z; rw [hval y, hval z] at hz; linarith

/-- **Exact Golub-Kahan Tikhonov subspace reduction (lines 257-262)**:
under `IsUnit L`, `Uᵀ * U = 1`, `Vᵀ * V = 1`, `Z_k = L⁻¹ * V`, `Qᵀ * Z_k = U * M_k`, and
`Uᵀ *ᵥ t = β₁ e₁`, `y` minimizes the projected `(k + 1) × k` Tikhonov objective
`M.tikhonovObjective (EuclideanSpace.single 0 β₁) lam` iff `Z_k y` minimizes
`hybridTikhonovObj T X Y Z L lam` over the subspace `Set.range Zk.toEuclideanLin`. -/
theorem hybrid_subspace_reduction_sq_iff (T : TensorCP.Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (L : Matrix (Fin R) (Fin R) ℝ) (V : Matrix (Fin R) (Fin k) ℝ)
    (U : Matrix (Fin I × Fin J × Fin K) (Fin (k + 1)) ℝ)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (β₁ lam : ℝ)
    (hL : IsUnit L) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hGK : (TensorCP.cpDesignMatrix X Y Z)ᵀ * (L⁻¹ * V) = U * M)
    (ht : Uᵀ.toEuclideanLin (TensorCP.vec3 T) = EuclideanSpace.single 0 β₁)
    (y : EuclideanSpace ℝ (Fin k)) :
    IsMinOn (M.tikhonovObjective (EuclideanSpace.single 0 β₁) lam) Set.univ y ↔
      IsMinOn (hybridTikhonovObj T X Y Z L lam)
        (Set.range (L⁻¹ * V).toEuclideanLin) ((L⁻¹ * V).toEuclideanLin y) := by
  let Zk := L⁻¹ * V
  let c := ‖TensorCP.vec3 T - U.toEuclideanLin (EuclideanSpace.single 0 β₁)‖ ^ 2
  have hval (z : EuclideanSpace ℝ (Fin k)) :
      hybridTikhonovObj T X Y Z L lam (Zk.toEuclideanLin z) =
        M.tikhonovObjective (EuclideanSpace.single 0 β₁) lam z + c := by
    rw [hybridTikhonovObj_def, Matrix.tikhonovObjective_def,
      sq_norm_design_sub_target_eq_golubKahan T X Y Z Zk U M β₁ hU hGK ht z,
      norm_L_mulVec_Z_mulVec hL hV z]
    dsimp only [c]; ring
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
    Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
  · rw [hval y, hval z]; linarith [h z]
  · have hz := h z; rw [hval y, hval z] at hz; linarith

/-- **Exact Golub-Kahan non-squared norm reduction (line 260)** when `t = U (β₁ e₁)`:
under `IsUnit L`, `Uᵀ * U = 1`, `Vᵀ * V = 1`, `Qᵀ * (L⁻¹ * V) = U * M`, and
`TensorCP.vec3 T = U.toEuclideanLin (EuclideanSpace.single 0 β₁)`, `y` minimizes
`golubKahanReducedNormObj M β₁ lam` iff `Z_k y` minimizes `α ↦ ‖Qᵀ α - t‖₂ + lam * ‖L α‖₂` over
`Set.range (L⁻¹ * V).toEuclideanLin`. -/
theorem hybrid_subspace_reduction_norm_iff (T : TensorCP.Tensor3 I J K)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ)
    (L : Matrix (Fin R) (Fin R) ℝ) (V : Matrix (Fin R) (Fin k) ℝ)
    (U : Matrix (Fin I × Fin J × Fin K) (Fin (k + 1)) ℝ)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (β₁ lam : ℝ)
    (hL : IsUnit L) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hGK : (TensorCP.cpDesignMatrix X Y Z)ᵀ * (L⁻¹ * V) = U * M)
    (ht_span : TensorCP.vec3 T = U.toEuclideanLin (EuclideanSpace.single 0 β₁))
    (y : EuclideanSpace ℝ (Fin k)) :
    IsMinOn (golubKahanReducedNormObj M β₁ lam) Set.univ y ↔
      IsMinOn (fun α : EuclideanSpace ℝ (Fin R) ↦
        ‖(TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin α - TensorCP.vec3 T‖ +
          lam * ‖L.toEuclideanLin α‖)
        (Set.range (L⁻¹ * V).toEuclideanLin) ((L⁻¹ * V).toEuclideanLin y) := by
  let Zk := L⁻¹ * V
  have ht : Uᵀ.toEuclideanLin (TensorCP.vec3 T) = EuclideanSpace.single 0 β₁ := by
    rw [ht_span, ← toEuclideanLin_mul_apply, hU, toEuclideanLin_one_apply]
  have hnorm_eq (z : EuclideanSpace ℝ (Fin k)) :
      ‖(TensorCP.cpDesignMatrix X Y Z)ᵀ.toEuclideanLin (Zk.toEuclideanLin z) -
          TensorCP.vec3 T‖ =
        ‖M.toEuclideanLin z - EuclideanSpace.single 0 β₁‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [sq_norm_design_sub_target_eq_golubKahan T X Y Z Zk U M β₁ hU hGK ht z, ht_span, sub_self,
      norm_zero, zero_pow two_ne_zero, add_zero]
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
    Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, golubKahanReducedNormObj_def]
  refine ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
  · rw [hnorm_eq y, hnorm_eq z, norm_L_mulVec_Z_mulVec hL hV y, norm_L_mulVec_Z_mulVec hL hV z]
    exact h z
  · have hz := h z
    rw [hnorm_eq y, hnorm_eq z, norm_L_mulVec_Z_mulVec hL hV y,
      norm_L_mulVec_Z_mulVec hL hV z] at hz
    exact hz

/-- When `M_k : Matrix (Fin (k + 1)) (Fin k) ℝ` is lower bidiagonal (the standard rectangular
Golub-Kahan bidiagonal shape), both normal-equation Gram matrices `M_kᵀ * M_k` and `M_k * M_kᵀ`
are tridiagonal. -/
theorem golubKahan_tridiagonal_normal_eq {M : Matrix (Fin (k + 1)) (Fin k) ℝ}
    (hM : M.IsLowerBidiagonal) : (Mᵀ * M).IsTridiagonal ∧ (M * Mᵀ).IsTridiagonal := by
  have hMt : Mᵀ.IsUpperBidiagonal :=
    Matrix.isLowerBidiagonal_transpose_iff.mp (by simpa using hM)
  exact ⟨by simpa using hMt.isTridiagonal_mul_transpose_self,
    by simpa using hMt.isTridiagonal_transpose_mul_self⟩

end FlexibleHybridGolubKahan

/-! ### 4. Proximal Gradient-Sparse (Algorithm 2) and `PGS+ALSk` -/

section AlgorithmPGS

variable {I J K R : ℕ}

/-- State tuple `(X, Y, Z, α)` for Algorithm 2 (Proximal Gradient-Sparse). -/
abbrev PGSState (I J K R : ℕ) :=
  Matrix (Fin I) (Fin R) ℝ × Matrix (Fin J) (Fin R) ℝ × Matrix (Fin K) (Fin R) ℝ ×
    EuclideanSpace ℝ (Fin R)

/-- One sweep of Algorithm 2: updates `X`, `Y`, `Z` via ALS least-squares
steps on the scaled factor matrices `X * diag(α)`, `Y * diag(α)`, `Z * diag(α)` and updates
`α` via `istaAlphaStep` with step-curvature `τ`. -/
noncomputable def pgsStep (T : TensorCP.Tensor3 I J K) (τ lam : ℝ)
    (st : PGSState I J K R) : PGSState I J K R :=
  let D := Matrix.diagonal st.2.2.2.ofLp
  let X' := TensorCP.alsMode1Update T (st.2.1 * D) st.2.2.1
  let Y' := TensorCP.alsMode2Update T X' (st.2.2.1 * D)
  let Z' := TensorCP.alsMode3Update T X' (Y' * D)
  let α' := istaAlphaStep T X' Y' Z' τ lam st.2.2.2
  (X', Y', Z', α')

/-- Definitional expansion of `SparseProximal.pgsStep`. -/
theorem pgsStep_def (T : TensorCP.Tensor3 I J K) (τ lam : ℝ) (st : PGSState I J K R) :
    pgsStep T τ lam st =
      let D := Matrix.diagonal st.2.2.2.ofLp
      let X' := TensorCP.alsMode1Update T (st.2.1 * D) st.2.2.1
      let Y' := TensorCP.alsMode2Update T X' (st.2.2.1 * D)
      let Z' := TensorCP.alsMode3Update T X' (Y' * D)
      let α' := istaAlphaStep T X' Y' Z' τ lam st.2.2.2
      (X', Y', Z', α') := (rfl)

/-- First factor component of `SparseProximal.pgsStep` (independent of `τ` and `lam`). -/
theorem pgsStep_fst (T : TensorCP.Tensor3 I J K) (τ lam : ℝ) (st : PGSState I J K R) :
    (pgsStep T τ lam st).1 =
      TensorCP.alsMode1Update T (st.2.1 * Matrix.diagonal st.2.2.2.ofLp) st.2.2.1 := (rfl)

/-- Second factor component of `SparseProximal.pgsStep` (independent of `τ` and `lam`). -/
theorem pgsStep_snd_fst (T : TensorCP.Tensor3 I J K) (τ lam : ℝ) (st : PGSState I J K R) :
    (pgsStep T τ lam st).2.1 =
      TensorCP.alsMode2Update T (pgsStep T τ lam st).1
        (st.2.2.1 * Matrix.diagonal st.2.2.2.ofLp) := (rfl)

/-- Third factor component of `SparseProximal.pgsStep` (independent of `τ` and `lam`). -/
theorem pgsStep_snd_snd_fst (T : TensorCP.Tensor3 I J K) (τ lam : ℝ) (st : PGSState I J K R) :
    (pgsStep T τ lam st).2.2.1 =
      TensorCP.alsMode3Update T (pgsStep T τ lam st).1
        ((pgsStep T τ lam st).2.1 * Matrix.diagonal st.2.2.2.ofLp) := (rfl)

/-- Weight-vector component of `SparseProximal.pgsStep`. -/
theorem pgsStep_snd_snd_snd (T : TensorCP.Tensor3 I J K) (τ lam : ℝ) (st : PGSState I J K R) :
    (pgsStep T τ lam st).2.2.2 =
      istaAlphaStep T (pgsStep T τ lam st).1 (pgsStep T τ lam st).2.1
        (pgsStep T τ lam st).2.2.1 τ lam st.2.2.2 := (rfl)

/-- `n`-step iterate of Algorithm 2. -/
noncomputable def pgsIter (T : TensorCP.Tensor3 I J K) (τ lam : ℝ)
    (init : PGSState I J K R) : ℕ → PGSState I J K R
  | 0 => init
  | n + 1 => pgsStep T τ lam (pgsIter T τ lam init n)

@[simp, grind =] theorem pgsIter_zero (T : TensorCP.Tensor3 I J K) (τ lam : ℝ)
    (init : PGSState I J K R) : pgsIter T τ lam init 0 = init := (rfl)

@[simp, grind =] theorem pgsIter_succ (T : TensorCP.Tensor3 I J K) (τ lam : ℝ)
    (init : PGSState I J K R) (n : ℕ) :
    pgsIter T τ lam init (n + 1) = pgsStep T τ lam (pgsIter T τ lam init n) := (rfl)

/-- Estimated tensor rank `R = ‖α‖₀` returned by Algorithm 2 (line 323). -/
noncomputable def estimatedRank (α : EuclideanSpace ℝ (Fin R)) : ℕ :=
  EuclideanSpace.l0Norm α

theorem estimatedRank_def (α : EuclideanSpace ℝ (Fin R)) :
    estimatedRank α = EuclideanSpace.l0Norm α := (rfl)

/-- Combined `PGS+ALSk` refinement (Section 4.3, lines 284-285): given the PGS weight vector `α`
with estimated rank `R_est = estimatedRank α` and `k ≥ 1`, runs `n_als` sweeps of ALS at target
rank `estimatedRank α + (k - 1)`. -/
noncomputable def pgsAlsK (T : TensorCP.Tensor3 I J K) (α : EuclideanSpace ℝ (Fin R)) (k : ℕ)
    (init : Matrix (Fin I) (Fin (estimatedRank α + (k - 1))) ℝ ×
      Matrix (Fin J) (Fin (estimatedRank α + (k - 1))) ℝ ×
      Matrix (Fin K) (Fin (estimatedRank α + (k - 1))) ℝ)
    (n_als : ℕ) :
    Matrix (Fin I) (Fin (estimatedRank α + (k - 1))) ℝ ×
      Matrix (Fin J) (Fin (estimatedRank α + (k - 1))) ℝ ×
      Matrix (Fin K) (Fin (estimatedRank α + (k - 1))) ℝ :=
  TensorCP.alsIter T init n_als

/-- Definitional expansion of `SparseProximal.pgsAlsK`. -/
theorem pgsAlsK_def (T : TensorCP.Tensor3 I J K) (α : EuclideanSpace ℝ (Fin R)) (k : ℕ)
    (init : Matrix (Fin I) (Fin (estimatedRank α + (k - 1))) ℝ ×
      Matrix (Fin J) (Fin (estimatedRank α + (k - 1))) ℝ ×
      Matrix (Fin K) (Fin (estimatedRank α + (k - 1))) ℝ)
    (n_als : ℕ) :
    pgsAlsK T α k init n_als = TensorCP.alsIter T init n_als := (rfl)

private lemma cpReconstruct3_mul_diagonal_left (α : Fin R → ℝ)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) :
    TensorCP.cpReconstruct3 (fun _ ↦ 1) (X * Matrix.diagonal α) Y Z =
      TensorCP.cpReconstruct3 α X Y Z := by
  apply (TensorCP.mat1LinearEquiv I J K).injective
  rw [TensorCP.mat1LinearEquiv_apply, TensorCP.mat1LinearEquiv_apply,
    TensorCP.mat1_cpReconstruct3_ones, TensorCP.mat1_cpReconstruct3]

private lemma cpReconstruct3_mul_diagonal_mid (α : Fin R → ℝ)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) :
    TensorCP.cpReconstruct3 (fun _ ↦ 1) X (Y * Matrix.diagonal α) Z =
      TensorCP.cpReconstruct3 α X Y Z := by
  apply (TensorCP.mat2LinearEquiv I J K).injective
  rw [TensorCP.mat2LinearEquiv_apply, TensorCP.mat2LinearEquiv_apply,
    TensorCP.mat2_cpReconstruct3_ones, TensorCP.mat2_cpReconstruct3]

private lemma cpReconstruct3_mul_diagonal_right (α : Fin R → ℝ)
    (X : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin J) (Fin R) ℝ) (Z : Matrix (Fin K) (Fin R) ℝ) :
    TensorCP.cpReconstruct3 (fun _ ↦ 1) X Y (Z * Matrix.diagonal α) =
      TensorCP.cpReconstruct3 α X Y Z := by
  apply (TensorCP.mat3LinearEquiv I J K).injective
  rw [TensorCP.mat3LinearEquiv_apply, TensorCP.mat3LinearEquiv_apply,
    TensorCP.mat3_cpReconstruct3_ones, TensorCP.mat3_cpReconstruct3]

/-- **Monotone composite objective descent of a full PGS sweep (Algorithm 2)**:
when `0 < τ`, `‖Q_newᵀ‖² ≤ τ`, and `0 ≤ lam`, `pgsStep T τ lam st` never increases
`cpSparseObj T X Y Z lam α`. -/
theorem cpSparseObj_pgsStep_le (T : TensorCP.Tensor3 I J K) {τ lam : ℝ} (hτ : 0 < τ)
    (hlam : 0 ≤ lam) (st : PGSState I J K R)
    (hLip : ‖(TensorCP.cpDesignMatrix (pgsStep T τ lam st).1 (pgsStep T τ lam st).2.1
      (pgsStep T τ lam st).2.2.1)ᵀ.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ τ) :
    cpSparseObj T (pgsStep T τ lam st).1 (pgsStep T τ lam st).2.1
      (pgsStep T τ lam st).2.2.1 lam (pgsStep T τ lam st).2.2.2 ≤
      cpSparseObj T st.1 st.2.1 st.2.2.1 lam st.2.2.2 := by
  rcases st with ⟨X, Y, Z, α⟩
  set D := Matrix.diagonal α.ofLp
  set X' := TensorCP.alsMode1Update T (Y * D) Z
  set Y' := TensorCP.alsMode2Update T X' (Z * D)
  set Z' := TensorCP.alsMode3Update T X' (Y' * D)
  have h1 : Matrix.frobeniusNorm (T - TensorCP.cpReconstruct3 α.ofLp X' Y Z) ≤
      Matrix.frobeniusNorm (T - TensorCP.cpReconstruct3 α.ofLp X Y Z) := by
    rw [← cpReconstruct3_mul_diagonal_mid α.ofLp X' Y Z,
      ← cpReconstruct3_mul_diagonal_mid α.ofLp X Y Z]
    exact TensorCP.frobeniusNorm_alsMode1Update_le T X (Y * D) Z
  have h2 : Matrix.frobeniusNorm (T - TensorCP.cpReconstruct3 α.ofLp X' Y' Z) ≤
      Matrix.frobeniusNorm (T - TensorCP.cpReconstruct3 α.ofLp X' Y Z) := by
    rw [← cpReconstruct3_mul_diagonal_right α.ofLp X' Y' Z,
      ← cpReconstruct3_mul_diagonal_right α.ofLp X' Y Z]
    exact TensorCP.frobeniusNorm_alsMode2Update_le T X' Y (Z * D)
  have h3 : Matrix.frobeniusNorm (T - TensorCP.cpReconstruct3 α.ofLp X' Y' Z') ≤
      Matrix.frobeniusNorm (T - TensorCP.cpReconstruct3 α.ofLp X' Y' Z) := by
    rw [← cpReconstruct3_mul_diagonal_mid α.ofLp X' Y' Z',
      ← cpReconstruct3_mul_diagonal_mid α.ofLp X' Y' Z]
    exact TensorCP.frobeniusNorm_alsMode3Update_le T X' (Y' * D) Z
  have hals_sq : cpSmoothLoss T X' Y' Z' α ≤ cpSmoothLoss T X Y Z α := by
    rw [cpSmoothLoss_eq_half_frobeniusNorm_sq, cpSmoothLoss_eq_half_frobeniusNorm_sq]
    have h123 := h3.trans (h2.trans h1)
    have hsq := pow_le_pow_left₀ (Matrix.frobeniusNorm_nonneg _) h123 2
    linarith
  have hista := cpSparseObj_istaAlphaStep_le T X' Y' Z' hτ hLip hlam α
  have hstep : pgsStep T τ lam (X, Y, Z, α) =
      (X', Y', Z', istaAlphaStep T X' Y' Z' τ lam α) := rfl
  rw [hstep]
  simp only [cpSparseObj_def] at hista ⊢
  linarith

end AlgorithmPGS

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- **Concrete `2 × 2 × 2` ISTA rank-selection witness**: starting from rank-`2` factors where
component `0` matches the rank-`1` tensor `e₀ ∘ e₀ ∘ e₀` and component `1` is zero, one ISTA step
with `τ = 2`, `lam = 1 / 2`, and `α₀ = ![1, 1 / 8]` (so `estimatedRank α₀ = 2` and `T ≠ 0`) shrinks
component `1` to `0` while keeping component `0` nonzero, recovering exact estimated rank
`estimatedRank α₁ = 1 < 2`. -/
theorem exists_ista_rank_recovery_fin_two :
    ∃ (T : TensorCP.Tensor3 2 2 2) (X Y Z : Matrix (Fin 2) (Fin 2) ℝ)
      (α₀ α₁ : EuclideanSpace ℝ (Fin 2)),
      T ≠ 0 ∧ estimatedRank α₀ = 2 ∧
      α₁ = istaAlphaStep T X Y Z 2 (1 / 2) α₀ ∧
      α₁ 0 ≠ 0 ∧ α₁ 1 = 0 ∧ estimatedRank α₁ = 1 ∧
      cpSparseObj T X Y Z (1 / 2) α₁ ≤ cpSparseObj T X Y Z (1 / 2) α₀ := by
  let e₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i r ↦ if i = 0 ∧ r = 0 then 1 else 0
  let T : TensorCP.Tensor3 2 2 2 := TensorCP.cpReconstruct3 ![1, 0] e₀ e₀ e₀
  let α₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 8]
  let α₁ : EuclideanSpace ℝ (Fin 2) := istaAlphaStep T e₀ e₀ e₀ 2 (1 / 2) α₀
  have hQ : TensorCP.cpDesignMatrix e₀ e₀ e₀ =
      Matrix.of fun (r : Fin 2) (p : Fin 2 × Fin 2 × Fin 2) ↦
        if r = 0 ∧ p = (0, 0, 0) then 1 else 0 := by
    ext r ⟨i, j, k⟩
    fin_cases r <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [TensorCP.cpDesignMatrix_apply, e₀, Matrix.of_apply]
  have hgrad0 : cpSmoothLossGrad T e₀ e₀ e₀ α₀ 0 = 0 := by
    simp only [cpSmoothLossGrad_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, PiLp.sub_apply, Matrix.transpose_apply, hQ, Matrix.of_apply, T,
      TensorCP.vec3_apply, TensorCP.cpReconstruct3_apply, TensorCP.idx3_zero, TensorCP.idx3_one,
      TensorCP.idx3_two, α₀, e₀, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
    norm_num
  have hgrad1 : cpSmoothLossGrad T e₀ e₀ e₀ α₀ 1 = 0 := by
    simp only [cpSmoothLossGrad_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, PiLp.sub_apply, Matrix.transpose_apply, hQ, Matrix.of_apply, T,
      TensorCP.vec3_apply, TensorCP.cpReconstruct3_apply, TensorCP.idx3_zero, TensorCP.idx3_one,
      TensorCP.idx3_two, α₀, e₀, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
    norm_num
  have hα₁0 : α₁ 0 = 3 / 4 := by
    dsimp only [α₁]; rw [istaAlphaStep_def, EuclideanSpace.softThreshold_apply]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad0, mul_zero, sub_zero, α₀,
      Matrix.cons_val_zero, Real.softThreshold_def]
    norm_num
  have hα₁1 : α₁ 1 = 0 := by
    rw [istaAlphaStep_apply_eq_zero_iff T e₀ e₀ e₀ (by norm_num) (by norm_num)]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad1, mul_zero, sub_zero, α₀,
      Matrix.cons_val_one]
    norm_num
  have hTne : T ≠ 0 := by
    intro h
    have h0 := congrFun h (TensorCP.idx3 0 0 0)
    simp [T, TensorCP.cpReconstruct3_apply, e₀] at h0
  have hrank0 : estimatedRank α₀ = 2 := by
    classical
    rw [estimatedRank_def, EuclideanSpace.l0Norm_def]
    have hfilt : (Finset.univ.filter fun r : Fin 2 ↦ α₀ r ≠ 0) = Finset.univ := by
      ext r; fin_cases r <;> simp [α₀]
    rw [hfilt, Finset.card_fin]
  have hrank : estimatedRank α₁ = 1 := by
    classical
    rw [estimatedRank_def, EuclideanSpace.l0Norm_def]
    have hfilt : (Finset.univ.filter fun r : Fin 2 ↦ α₁ r ≠ 0) = {0} := by
      ext r; fin_cases r <;> simp [hα₁0, hα₁1]
    rw [hfilt, Finset.card_singleton]
  let Qtclm := (TensorCP.cpDesignMatrix e₀ e₀ e₀)ᵀ.toEuclideanLin.toContinuousLinearMap
  have hLip : ‖Qtclm‖ ^ 2 ≤ 2 := by
    have hop : ‖Qtclm‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp only [Qtclm, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, hQ,
        Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
      norm_num
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    nlinarith [norm_nonneg Qtclm]
  refine ⟨T, e₀, e₀, e₀, α₀, α₁, hTne, hrank0, rfl, ?_, hα₁1, hrank,
    cpSparseObj_istaAlphaStep_le T e₀ e₀ e₀ (by norm_num) hLip (by norm_num) α₀⟩
  rw [hα₁0]; norm_num

/-- **Concrete Golub-Kahan subspace reduction witness**: for `k = 1`, `R = 2`, invertible
diagonal weight `L = diag(2, 1)`, lower bidiagonal `M₁ : Matrix (Fin 2) (Fin 1) ℝ`
(with tridiagonal normal-equation Gram matrices `M₁ᵀ * M₁` and `M₁ * M₁ᵀ`), and `β₁ = 6`,
`hybrid_subspace_reduction_iff` reduces the literal `2`-variable objective `hybridReweightedObj`
and `hybrid_subspace_reduction_sq_iff` reduces the squared-Tikhonov objective `hybridTikhonovObj`
to the corresponding `1`-variable `2 × 1` bidiagonal problem. -/
theorem exists_golubKahan_reduction_witness :
    ∃ (T : TensorCP.Tensor3 1 1 2) (X Y : Matrix (Fin 1) (Fin 2) ℝ)
      (Z : Matrix (Fin 2) (Fin 2) ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ)
      (V : Matrix (Fin 2) (Fin 1) ℝ) (U : Matrix (Fin 1 × Fin 1 × Fin 2) (Fin 2) ℝ)
      (M : Matrix (Fin 2) (Fin 1) ℝ),
      IsUnit L ∧ Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ M.IsLowerBidiagonal ∧
      (Mᵀ * M).IsTridiagonal ∧ (M * Mᵀ).IsTridiagonal ∧
      (TensorCP.cpDesignMatrix X Y Z)ᵀ * (L⁻¹ * V) = U * M ∧
      Uᵀ.toEuclideanLin (TensorCP.vec3 T) = EuclideanSpace.single 0 (6 : ℝ) ∧
      (∀ y : EuclideanSpace ℝ (Fin 1),
        IsMinOn (golubKahanReducedObj M 6 1) Set.univ y ↔
          IsMinOn (hybridReweightedObj T X Y Z L 1)
            (Set.range (L⁻¹ * V).toEuclideanLin) ((L⁻¹ * V).toEuclideanLin y)) ∧
      (∀ y : EuclideanSpace ℝ (Fin 1),
        IsMinOn (M.tikhonovObjective (EuclideanSpace.single 0 (6 : ℝ)) 1) Set.univ y ↔
          IsMinOn (hybridTikhonovObj T X Y Z L 1)
            (Set.range (L⁻¹ * V).toEuclideanLin) ((L⁻¹ * V).toEuclideanLin y)) := by
  let X : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let Y : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let Z : Matrix (Fin 2) (Fin 2) ℝ := (6 : ℝ) • 1
  let T : TensorCP.Tensor3 1 1 2 := TensorCP.cpReconstruct3 ![1, 0] X Y Z
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = 0 then 1 else 0
  let U : Matrix (Fin 1 × Fin 1 × Fin 2) (Fin 2) ℝ :=
    Matrix.of fun p c ↦ if p.2.2 = c then 1 else 0
  let M : Matrix (Fin 2) (Fin 1) ℝ := (Matrix.rectUpperBidiag ![3] ![0])ᵀ
  have hL : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num [L]
  have hLinv : L⁻¹ = Matrix.diagonal ![(1 : ℝ) / 2, 1] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, Matrix.diagonal, Matrix.mul_apply]
  have hU : Uᵀ * U = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [U, Matrix.mul_apply, Fintype.sum_prod_type]
  have hV : Vᵀ * V = 1 := by
    ext a b; fin_cases a; fin_cases b; simp [V, Matrix.mul_apply]
  have hM : M.IsLowerBidiagonal :=
    Matrix.isLowerBidiagonal_transpose_iff.mpr (Matrix.isUpperBidiagonal_rectUpperBidiag _ _)
  have hMtri : (Mᵀ * M).IsTridiagonal ∧ (M * Mᵀ).IsTridiagonal :=
    golubKahan_tridiagonal_normal_eq hM
  have hGK : (TensorCP.cpDesignMatrix X Y Z)ᵀ * (L⁻¹ * V) = U * M := by
    ext ⟨i, j, k⟩ c
    fin_cases i; fin_cases j; fin_cases k
    · fin_cases c
      simp [TensorCP.cpDesignMatrix_apply, X, Y, Z, hLinv, V, U, M, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.rectUpperBidiag_def]
      norm_num
    · fin_cases c
      simp [TensorCP.cpDesignMatrix_apply, X, Y, Z, hLinv, V, U, M, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.rectUpperBidiag_def]
  have ht : Uᵀ.toEuclideanLin (TensorCP.vec3 T) = EuclideanSpace.single 0 (6 : ℝ) := by
    ext c; fin_cases c <;>
      simp [U, T, TensorCP.vec3_apply, TensorCP.cpReconstruct3_apply, X, Y, Z,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  exact ⟨T, X, Y, Z, L, V, U, M, hL, hU, hV, hM, hMtri.1, hMtri.2, hGK, ht,
    hybrid_subspace_reduction_iff T X Y Z L V U M 6 1 hL hU hV hGK ht,
    hybrid_subspace_reduction_sq_iff T X Y Z L V U M 6 1 hL hU hV hGK ht⟩

open scoped ComplexOrder in
private lemma pinv_diagProdFinTwo (c : ℝ) (hc : c ≠ 0) :
    (Matrix.of fun (p : Fin 2 × Fin 2) (r : Fin 2) ↦ if p = (r, r) then c else 0).pinv =
      Matrix.of fun r (p : Fin 2 × Fin 2) ↦ if p = (r, r) then c⁻¹ else 0 := by
  let A : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ :=
    Matrix.of fun p r ↦ if p = (r, r) then c else 0
  let G : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
    Matrix.of fun r p ↦ if p = (r, r) then c⁻¹ else 0
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    (Matrix.isMoorePenroseInverse_iff.mpr ⟨?_, ?_, ?_, ?_⟩)
  · ext ⟨k, j⟩ r
    fin_cases k <;> fin_cases j <;> fin_cases r <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hc]
  · ext r ⟨k, j⟩
    fin_cases r <;> fin_cases k <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hc]
  · refine Matrix.IsHermitian.ext fun ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ ↦ ?_
    fin_cases k₁ <;> fin_cases j₁ <;> fin_cases k₂ <;> fin_cases j₂ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hc]
  · refine Matrix.IsHermitian.ext fun r₁ r₂ ↦ ?_
    fin_cases r₁ <;> fin_cases r₂ <;>
      simp [Matrix.mul_apply, hc]

/-- **Concrete `2 × 2 × 2` PGS monotone-descent witness (`cpSparseObj_pgsStep_le`)**:
starting from the rank-`2` tensor `TensorCP.idTensor3FinTwo` (`T ≠ 0`), initial factors `(1, 1, 1)`,
and weights `α₀ = ![2, 2]`, one full `pgsStep` with `τ = 1` and `lam = 1 / 2` satisfies the
step-size bound `‖Q_newᵀ‖² ≤ τ`, instantiates `cpSparseObj_pgsStep_le`, and strictly decreases
the composite objective `cpSparseObj` from `3` to `25 / 16`. -/
theorem exists_pgsStep_descent_fin_two :
    ∃ (T : TensorCP.Tensor3 2 2 2) (τ lam : ℝ) (st₀ st₁ : PGSState 2 2 2 2),
      T ≠ 0 ∧ 0 < τ ∧ 0 < lam ∧
      ‖(TensorCP.cpDesignMatrix (pgsStep T τ lam st₀).1 (pgsStep T τ lam st₀).2.1
        (pgsStep T τ lam st₀).2.2.1)ᵀ.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ τ ∧
      st₁ = pgsStep T τ lam st₀ ∧
      cpSparseObj T st₁.1 st₁.2.1 st₁.2.2.1 lam st₁.2.2.2 ≤
        cpSparseObj T st₀.1 st₀.2.1 st₀.2.2.1 lam st₀.2.2.2 ∧
      cpSparseObj T st₁.1 st₁.2.1 st₁.2.2.1 lam st₁.2.2.2 <
        cpSparseObj T st₀.1 st₀.2.1 st₀.2.2.1 lam st₀.2.2.2 := by
  let T : TensorCP.Tensor3 2 2 2 := TensorCP.idTensor3FinTwo
  let α₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  let st₀ : PGSState 2 2 2 2 := (1, 1, 1, α₀)
  let τ : ℝ := 1
  let lam : ℝ := 1 / 2
  let st₁ : PGSState 2 2 2 2 := pgsStep T τ lam st₀
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal α₀.ofLp
  let X' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i r ↦ if i = r then (1 / 2 : ℝ) else 0
  let Y' : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Z' : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hKR1 : TensorCP.khatriRao (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 * D) =
      Matrix.of fun (p : Fin 2 × Fin 2) (r : Fin 2) ↦ if p = (r, r) then (2 : ℝ) else 0 := by
    ext ⟨k, j⟩ r
    fin_cases k <;> fin_cases j <;> fin_cases r <;>
      simp [TensorCP.khatriRao_apply, D, α₀]
  have hX' : (pgsStep T τ lam st₀).1 = X' := by
    rw [pgsStep_fst]
    change TensorCP.alsMode1Update T (1 * D) 1 = X'
    ext i r
    rw [TensorCP.alsMode1Update_apply, hKR1, pinv_diagProdFinTwo 2 (by norm_num)]
    fin_cases i <;> fin_cases r <;>
      simp [T, TensorCP.mat1_apply, TensorCP.idTensor3FinTwo_apply, X']
  have hKR2 : TensorCP.khatriRao (1 * D) X' =
      Matrix.of fun (p : Fin 2 × Fin 2) (r : Fin 2) ↦ if p = (r, r) then (1 : ℝ) else 0 := by
    ext ⟨k, i⟩ r
    fin_cases k <;> fin_cases i <;> fin_cases r <;>
      simp [TensorCP.khatriRao_apply, D, α₀, X']
  have hY' : (pgsStep T τ lam st₀).2.1 = Y' := by
    rw [pgsStep_snd_fst, hX']
    change TensorCP.alsMode2Update T X' (1 * D) = Y'
    ext j r
    rw [TensorCP.alsMode2Update_apply, hKR2, pinv_diagProdFinTwo 1 one_ne_zero]
    fin_cases j <;> fin_cases r <;>
      simp [T, TensorCP.mat2_apply, TensorCP.idTensor3FinTwo_apply, Y']
  have hKR3 : TensorCP.khatriRao (Y' * D) X' =
      Matrix.of fun (p : Fin 2 × Fin 2) (r : Fin 2) ↦ if p = (r, r) then (1 : ℝ) else 0 := by
    ext ⟨j, i⟩ r
    fin_cases j <;> fin_cases i <;> fin_cases r <;>
      simp [TensorCP.khatriRao_apply, D, α₀, X', Y']
  have hZ' : (pgsStep T τ lam st₀).2.2.1 = Z' := by
    rw [pgsStep_snd_snd_fst, hX', hY']
    change TensorCP.alsMode3Update T X' (Y' * D) = Z'
    ext k r
    rw [TensorCP.alsMode3Update_apply, hKR3, pinv_diagProdFinTwo 1 one_ne_zero]
    fin_cases k <;> fin_cases r <;>
      simp [T, TensorCP.mat3_apply, TensorCP.idTensor3FinTwo_apply, Z']
  have hQ' : TensorCP.cpDesignMatrix X' Y' Z' =
      Matrix.of fun (r : Fin 2) (p : Fin 2 × Fin 2 × Fin 2) ↦
        if p = (r, r, r) then (1 / 2 : ℝ) else 0 := by
    ext r ⟨i, j, k⟩
    fin_cases r <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [TensorCP.cpDesignMatrix_apply, X', Y', Z']
  let Qtclm := (TensorCP.cpDesignMatrix (pgsStep T τ lam st₀).1 (pgsStep T τ lam st₀).2.1
    (pgsStep T τ lam st₀).2.2.1)ᵀ.toEuclideanLin.toContinuousLinearMap
  have hLip : ‖Qtclm‖ ^ 2 ≤ τ := by
    have hop : ‖Qtclm‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp only [Qtclm, hX', hY', hZ', LinearMap.coe_toContinuousLinearMap',
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, hQ', Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.isValue]
      norm_num
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    dsimp only [τ]
    nlinarith [norm_nonneg Qtclm]
  have hle := cpSparseObj_pgsStep_le T (τ := τ) (lam := lam) (by norm_num) (by norm_num) st₀ hLip
  have hgrad : cpSmoothLossGrad T X' Y' Z' α₀ = 0 := by
    ext r
    fin_cases r <;>
      simp [cpSmoothLossGrad_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, hQ', T, TensorCP.vec3_apply, TensorCP.idTensor3FinTwo_apply, α₀,
        Matrix.vecHead, Matrix.vecTail]
  have hα' : (pgsStep T τ lam st₀).2.2.2 = WithLp.toLp 2 ![3 / 2, 3 / 2] := by
    rw [pgsStep_snd_snd_snd, hX', hY', hZ']
    change istaAlphaStep T X' Y' Z' τ lam α₀ = WithLp.toLp 2 ![3 / 2, 3 / 2]
    ext r
    rw [istaAlphaStep_def, EuclideanSpace.softThreshold_apply]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad, PiLp.zero_apply, mul_zero,
      sub_zero, τ, lam, α₀, Real.softThreshold_def]
    fin_cases r <;> norm_num
  have hTne : T ≠ 0 := by
    intro h
    have h0 := congrFun h (TensorCP.idx3 0 0 0)
    simp [T, TensorCP.idTensor3FinTwo_apply] at h0
  have hobj0 : cpSparseObj T st₀.1 st₀.2.1 st₀.2.2.1 lam st₀.2.2.2 = 3 := by
    simp [cpSparseObj_def, cpSmoothLoss_def, EuclideanSpace.l1Norm_def, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      TensorCP.cpDesignMatrix_apply, TensorCP.vec3_apply, TensorCP.idTensor3FinTwo_apply,
      EuclideanSpace.real_norm_sq_eq, st₀, T, α₀, lam, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hobj1 : cpSparseObj T st₁.1 st₁.2.1 st₁.2.2.1 lam st₁.2.2.2 = 25 / 16 := by
    have hs1 : st₁.1 = X' := hX'
    have hs2 : st₁.2.1 = Y' := hY'
    have hs3 : st₁.2.2.1 = Z' := hZ'
    have hs4 : st₁.2.2.2 = WithLp.toLp 2 ![3 / 2, 3 / 2] := hα'
    rw [cpSparseObj_def, cpSmoothLoss_def, EuclideanSpace.l1Norm_def, hs1, hs2, hs3, hs4,
      EuclideanSpace.real_norm_sq_eq]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hQ', T, TensorCP.vec3_apply,
      TensorCP.idTensor3FinTwo_apply, lam, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.vecHead, Matrix.vecTail]
    norm_num
  refine ⟨T, τ, lam, st₀, st₁, hTne, by norm_num, by norm_num, hLip, rfl, hle, ?_⟩
  rw [hobj0, hobj1]
  norm_num

end Witnesses

end Papers.arxiv_2605_21885.SparseProximal
