module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pablo Herrera, Jamie M. Taylor, Carlos Uriarte,
Ignacio Muga, David Pardo, and Kristoffer G. van der Zee, "RUNNs: Ritz-Uzawa Neural Networks for
Solving Variational Problems", arXiv:2603.12982 (v2), https://arxiv.org/abs/2603.12982.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

import Mathlib.Analysis.Matrix.PosDef

/-!
# Hybrid LS/Adam Training with Diagonal Output Generator Normalization

Formalization of Section 3.3 and Algorithm 1 of
*RUNNs: Ritz-Uzawa Neural Networks for Solving Variational Problems* (`arXiv:2603.12982v2`):

- Quadratic output-layer objective `quadOutputLoss`, Gram-matrix reduction of Hilbert-space Ritz
  objectives (`ritzObjective_eq_quadOutputLoss`, `shiftedRitzObjective_eq_quadOutputLoss`), and
  normal-equation global optimality (`isLeast_quadOutputLoss_iff`).
- Diagonal scaling (`diagScaleMatrix`, `diagInvScaleMatrix`, `normalizedHessian`, `normalizedLoad`),
  unit diagonal and trace $\mathrm{Tr}(\tilde{\mathbf{H}}) = n$, headline spectral width bound
  $\lambda_{\max}(\tilde{\mathbf{H}}) \le \mathrm{Tr}(\tilde{\mathbf{H}}) = n$
  (`maxEigenvalue_normalizedHessian_le_width`), and symmetric positive definiteness of
  $\tilde{\mathbf{H}} + \lambda \mathbf{I}$ (`posDef_normalizedHessian_add_smul_one`).
- Diagonally-scaled Tikhonov least-squares step (`lsNormalizedTildeW`, `lsNormalizedUpdate`,
  `diagTikhonovLoss`, `isLeast_diagTikhonovLoss_iff`), Euclidean spectral condition number bound
  $(n + \lambda) / \lambda$ (`spectralCond_normalizedHessian_add_smul_one_le`), and sharpness on
  a singular rank-1 Gram matrix (`exists_singular_gram_normalizedHessian_sharp_witness`).

## Main declarations

* `Papers.arxiv_2603_12982.quadOutputLoss`,
  `Papers.arxiv_2603_12982.ritzObjective_eq_quadOutputLoss`,
  `Papers.arxiv_2603_12982.isLeast_quadOutputLoss_iff`,
  `Papers.arxiv_2603_12982.diagScaleMatrix`, `Papers.arxiv_2603_12982.diagInvScaleMatrix`,
  `Papers.arxiv_2603_12982.normalizedHessian`, `Papers.arxiv_2603_12982.normalizedLoad`.
* `Papers.arxiv_2603_12982.maxEigenvalue_normalizedHessian_le_trace`,
  `Papers.arxiv_2603_12982.maxEigenvalue_normalizedHessian_le_width`,
  `Papers.arxiv_2603_12982.posDef_normalizedHessian_add_smul_one`.
* `Papers.arxiv_2603_12982.lsNormalizedTildeW`, `Papers.arxiv_2603_12982.lsNormalizedUpdate`,
  `Papers.arxiv_2603_12982.diagTikhonovLoss`,
  `Papers.arxiv_2603_12982.isLeast_diagTikhonovLoss_iff`,
  `Papers.arxiv_2603_12982.spectralCond_normalizedHessian_add_smul_one_le`,
  `Papers.arxiv_2603_12982.exists_singular_gram_normalizedHessian_sharp_witness`.

## Source correspondence

From `main.tex` (`arXiv:2603.12982v2`), Section 3.3 and
Algorithm 1 (`\label{alg:hybrid_training}`, lines 530–575):

* `quadOutputLoss`, `ritzObjective_eq_quadOutputLoss`, `shiftedRitzObjective_eq_quadOutputLoss`,
  `isLeast_quadOutputLoss_iff`, `existsUnique_isLeast_quadOutputLoss`, `diagScaleMatrix`,
  `diagInvScaleMatrix`, `normalizedHessian`, `normalizedLoad`,
  `diagScaleMatrix_mul_diagInvScaleMatrix`, `diagInvScaleMatrix_mul_diagScaleMatrix`,
  `normalizedHessian_diag`, `trace_normalizedHessian`, `isSymm_normalizedHessian`,
  `posSemidef_normalizedHessian`, `eigenvalue_normalizedHessian_mem_Icc`,
  `maxEigenvalue_normalizedHessian_le_trace`, `maxEigenvalue_normalizedHessian_le_width`,
  `posDef_normalizedHessian_add_smul_one`, `lsNormalizedTildeW`, `lsNormalizedUpdate`,
  `diagTikhonovLoss`, `isLeast_diagTikhonovLoss_iff`, `existsUnique_isLeast_diagTikhonovLoss`,
  `spectralCond_normalizedHessian_add_smul_one_le`,
  `exists_singular_gram_normalizedHessian_sharp_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix Topology ENNReal RealInnerProductSpace

namespace Papers.arxiv_2603_12982

/-! ### Section 3.3 & Algorithm 1: Diagonally-Scaled Tikhonov Least-Squares Step -/

section HybridTraining

variable {n : ℕ}

private lemma dotProduct_self_pos_of_ne_zero {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  simp only [dotProduct, ← sq]
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ j₀))

/-- Quadratic output-layer objective `L(w) = (1/2) wᵀ H w - fᵀ w + q`. -/
def quadOutputLoss (H : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (q : ℝ) (w : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (w ⬝ᵥ (H *ᵥ w)) - f ⬝ᵥ w + q

lemma quadOutputLoss_def (H : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (q : ℝ) (w : Fin n → ℝ) :
    quadOutputLoss H f q w = (1 / 2 : ℝ) * (w ⬝ᵥ (H *ᵥ w)) - f ⬝ᵥ w + q := rfl

@[simp, grind =]
lemma quadOutputLoss_zero_w (H : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (q : ℝ) :
    quadOutputLoss H f q 0 = q := by simp [quadOutputLoss_def]

/-- Reduction of any Hilbert-space Ritz energy `(1/2) ‖T (∑ j, w_j φ_j)‖² - ℓ(∑ j, w_j φ_j) + q`
to `quadOutputLoss` with positive semidefinite Hessian `Matrix.gramMass T φ`. -/
theorem ritzObjective_eq_quadOutputLoss {U_lin E : Type*}
    [AddCommGroup U_lin] [Module ℝ U_lin] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : U_lin →ₗ[ℝ] E) (ℓ : U_lin →ₗ[ℝ] ℝ) (φ : Fin n → U_lin) (q : ℝ) (w : Fin n → ℝ) :
    (1 / 2 : ℝ) * ‖T (∑ j : Fin n, w j • φ j)‖ ^ 2 - ℓ (∑ j : Fin n, w j • φ j) + q =
      quadOutputLoss (Matrix.gramMass T φ) (fun j ↦ ℓ (φ j)) q w ∧
      (Matrix.gramMass T φ).PosSemidef := by
  refine ⟨?_, Matrix.posSemidef_gramMass T φ⟩
  rw [quadOutputLoss_def, Matrix.dotProduct_mulVec_gramMass_self]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct, mul_comm]

/-- Reduction of any shifted Hilbert-space residual energy
`(1/2) ‖T (∑ j, w_j φ_j) - e₀‖² - ℓ(∑ j, w_j φ_j)` to `quadOutputLoss`. -/
theorem shiftedRitzObjective_eq_quadOutputLoss {U_lin E : Type*}
    [AddCommGroup U_lin] [Module ℝ U_lin] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : U_lin →ₗ[ℝ] E) (ℓ : U_lin →ₗ[ℝ] ℝ) (φ : Fin n → U_lin) (e₀ : E) (w : Fin n → ℝ) :
    (1 / 2 : ℝ) * ‖T (∑ j : Fin n, w j • φ j) - e₀‖ ^ 2 - ℓ (∑ j : Fin n, w j • φ j) =
      quadOutputLoss (Matrix.gramMass T φ) (fun j ↦ ⟪e₀, T (φ j)⟫ + ℓ (φ j))
        ((1 / 2 : ℝ) * ‖e₀‖ ^ 2) w := by
  rw [norm_sub_sq_real, quadOutputLoss_def, Matrix.dotProduct_mulVec_gramMass_self]
  have hinner : ⟪T (∑ j : Fin n, w j • φ j), e₀⟫ = ∑ j : Fin n, ⟪e₀, T (φ j)⟫ * w j := by
    rw [real_inner_comm, map_sum, inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, real_inner_smul_right, mul_comm]
  have hlin : ℓ (∑ j : Fin n, w j • φ j) = ∑ j : Fin n, ℓ (φ j) * w j := by
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  rw [hinner, hlin]
  simp only [dotProduct, add_mul, Finset.sum_add_distrib]; ring

lemma quadOutputLoss_sub_eq {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (f : Fin n → ℝ) (q : ℝ) (w w' : Fin n → ℝ) :
    quadOutputLoss H f q w' - quadOutputLoss H f q w =
      (w' - w) ⬝ᵥ (H *ᵥ w - f) + (1 / 2 : ℝ) * ((w' - w) ⬝ᵥ (H *ᵥ (w' - w))) := by
  let d := w' - w
  have hw' : w' = w + d := (add_sub_cancel w w').symm
  have hsym : w ⬝ᵥ (H *ᵥ d) = d ⬝ᵥ (H *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH.eq, dotProduct_comm]
  have h1 : (w + d) ⬝ᵥ (H *ᵥ (w + d)) =
      w ⬝ᵥ (H *ᵥ w) + 2 * (d ⬝ᵥ (H *ᵥ w)) + d ⬝ᵥ (H *ᵥ d) := by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym]; ring
  have h2 : f ⬝ᵥ (w + d) = f ⬝ᵥ w + d ⬝ᵥ f := by rw [dotProduct_add, dotProduct_comm f d]
  have h3 : d ⬝ᵥ (H *ᵥ w - f) = d ⬝ᵥ (H *ᵥ w) - d ⬝ᵥ f := dotProduct_sub d (H *ᵥ w) f
  change quadOutputLoss H f q w' - quadOutputLoss H f q w =
    d ⬝ᵥ (H *ᵥ w - f) + (1 / 2 : ℝ) * (d ⬝ᵥ (H *ᵥ d))
  rw [hw', quadOutputLoss_def, quadOutputLoss_def, h1, h2, h3]
  ring

/-- For a positive semidefinite Hessian `H`, `w` is a global minimizer of `quadOutputLoss H f q`
if and only if `H *ᵥ w = f`. -/
theorem isLeast_quadOutputLoss_iff_of_posSemidef {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (f : Fin n → ℝ) (q : ℝ) (w : Fin n → ℝ) :
    IsLeast (quadOutputLoss H f q '' Set.univ) (quadOutputLoss H f q w) ↔ H *ᵥ w = f := by
  have hSymm : H.IsSymm := hH.isHermitian.isSymm
  constructor
  · rintro ⟨_, hlb⟩
    let r := H *ᵥ w - f
    let b := r ⬝ᵥ r
    let a := r ⬝ᵥ (H *ᵥ r)
    have hstep : ∀ t : ℝ, 0 ≤ -t * b + (1 / 2 : ℝ) * t ^ 2 * a := fun t ↦ by
      have hle : quadOutputLoss H f q w ≤ quadOutputLoss H f q (w - t • r) :=
        hlb ⟨w - t • r, trivial, rfl⟩
      have hdiff := quadOutputLoss_sub_eq hSymm f q w (w - t • r)
      have hd1 : (-(t • r)) ⬝ᵥ r = -t * b := by
        rw [neg_dotProduct, smul_dotProduct, smul_eq_mul, neg_mul]
      have hd2 : (-(t • r)) ⬝ᵥ (H *ᵥ (-(t • r))) = t ^ 2 * a := by
        rw [Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_neg, neg_dotProduct, neg_neg,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      rw [sub_sub_cancel_left] at hdiff
      change quadOutputLoss H f q (w - t • r) - quadOutputLoss H f q w =
        (-(t • r)) ⬝ᵥ r + (1 / 2 : ℝ) * ((-(t • r)) ⬝ᵥ (H *ᵥ (-(t • r)))) at hdiff
      rw [hd1, hd2] at hdiff
      linarith
    have hb_zero : b = 0 := by
      rcases le_or_gt a 0 with ha | ha
      · have hbn : 0 ≤ b := by simpa only [b, star_trivial] using dotProduct_self_star_nonneg r
        linarith [hstep 1]
      · have ht := hstep (b / a)
        have hcalc : -(b / a) * b + (1 / 2 : ℝ) * (b / a) ^ 2 * a = -(b ^ 2) / (2 * a) := by
          field_simp [ha.ne']; ring
        rw [hcalc] at ht
        have hpos : 0 < 2 * a := by linarith
        have hmul : -(b ^ 2) / (2 * a) * (2 * a) = -(b ^ 2) := div_mul_cancel₀ _ hpos.ne'
        have hneg : b ^ 2 ≤ 0 := by linarith [mul_nonneg ht hpos.le]
        exact sq_eq_zero_iff.mp (le_antisymm hneg (sq_nonneg b))
    have hr_zero : r = 0 := by
      by_contra hr_ne; linarith [dotProduct_self_pos_of_ne_zero hr_ne]
    exact sub_eq_zero.mp hr_zero
  · intro heq
    refine ⟨⟨w, trivial, rfl⟩, ?_⟩
    rintro _ ⟨w', _, rfl⟩
    have hdiff := quadOutputLoss_sub_eq hSymm f q w w'
    have hpsd : 0 ≤ (w' - w) ⬝ᵥ (H *ᵥ (w' - w)) := by
      simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg (w' - w)
    rw [heq, sub_self, dotProduct_zero, zero_add] at hdiff
    linarith

/-- When `H` is positive definite, minimizing `quadOutputLoss H f q` globally on `ℝ^n` is
equivalent to solving `H *ᵥ w = f`. -/
theorem isLeast_quadOutputLoss_iff {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (f : Fin n → ℝ) (q : ℝ) (w : Fin n → ℝ) :
    IsLeast (quadOutputLoss H f q '' Set.univ) (quadOutputLoss H f q w) ↔ H *ᵥ w = f :=
  isLeast_quadOutputLoss_iff_of_posSemidef hH.posSemidef f q w

/-- For positive definite `H`, `H⁻¹ *ᵥ f` is the unique global minimizer of
`quadOutputLoss H f q`. -/
theorem existsUnique_isLeast_quadOutputLoss {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (f : Fin n → ℝ) (q : ℝ) :
    (∀ w : Fin n → ℝ,
      IsLeast (quadOutputLoss H f q '' Set.univ) (quadOutputLoss H f q w) ↔ w = H⁻¹ *ᵥ f) ∧
      ∃! w : Fin n → ℝ, IsLeast (quadOutputLoss H f q '' Set.univ) (quadOutputLoss H f q w) := by
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have hmul : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hdet
  have hinv_mul : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hdet
  have hiff : ∀ w : Fin n → ℝ,
      IsLeast (quadOutputLoss H f q '' Set.univ) (quadOutputLoss H f q w) ↔ w = H⁻¹ *ᵥ f := by
    intro w
    rw [isLeast_quadOutputLoss_iff hH]
    refine ⟨fun hw ↦ ?_, fun hw ↦ by rw [hw, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]⟩
    calc w = (H⁻¹ * H) *ᵥ w := by rw [hinv_mul, Matrix.one_mulVec]
      _ = H⁻¹ *ᵥ (H *ᵥ w) := (Matrix.mulVec_mulVec w H⁻¹ H).symm
      _ = H⁻¹ *ᵥ f := by rw [hw]
  exact ⟨hiff, H⁻¹ *ᵥ f, (hiff _).mpr rfl, fun w hw ↦ (hiff w).mp hw⟩

/-! #### Output Generator Diagonal Normalization and Spectral Width Bound -/

/-- Diagonal scaling matrix `S = diag(√H_{11}, ..., √H_{nn})` of output generator norms. -/
def diagScaleMatrix (H : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun j ↦ Real.sqrt (H j j)

lemma diagScaleMatrix_def (H : Matrix (Fin n) (Fin n) ℝ) :
    diagScaleMatrix H = Matrix.diagonal fun j ↦ Real.sqrt (H j j) := rfl

/-- Inverse diagonal scaling matrix `S⁻¹ = diag((√H_{11})⁻¹, ..., (√H_{nn})⁻¹)`. -/
def diagInvScaleMatrix (H : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun j ↦ (Real.sqrt (H j j))⁻¹

lemma diagInvScaleMatrix_def (H : Matrix (Fin n) (Fin n) ℝ) :
    diagInvScaleMatrix H = Matrix.diagonal fun j ↦ (Real.sqrt (H j j))⁻¹ := rfl

/-- Diagonally normalized Hessian `H̃ = S⁻¹ H S⁻¹`. -/
def normalizedHessian (H : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagInvScaleMatrix H * H * diagInvScaleMatrix H

lemma normalizedHessian_def (H : Matrix (Fin n) (Fin n) ℝ) :
    normalizedHessian H = diagInvScaleMatrix H * H * diagInvScaleMatrix H := rfl

lemma normalizedHessian_apply (H : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    normalizedHessian H i j = (Real.sqrt (H i i))⁻¹ * H i j * (Real.sqrt (H j j))⁻¹ := by
  rw [normalizedHessian_def, diagInvScaleMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    mul_assoc]

/-- Diagonally normalized load vector `f̃ = S⁻¹ f`. -/
def normalizedLoad (H : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) : Fin n → ℝ :=
  diagInvScaleMatrix H *ᵥ f

lemma normalizedLoad_def (H : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) :
    normalizedLoad H f = diagInvScaleMatrix H *ᵥ f := rfl

@[simp, grind =]
lemma normalizedLoad_apply (H : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (j : Fin n) :
    normalizedLoad H f j = (Real.sqrt (H j j))⁻¹ * f j := by
  rw [normalizedLoad_def, diagInvScaleMatrix_def, Matrix.mulVec_diagonal]

/-- When all diagonal entries of `H` are strictly positive, `S * S⁻¹ = I`. -/
theorem diagScaleMatrix_mul_diagInvScaleMatrix {H : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ j : Fin n, 0 < H j j) :
    diagScaleMatrix H * diagInvScaleMatrix H = 1 := by
  rw [diagScaleMatrix_def, diagInvScaleMatrix_def, Matrix.diagonal_mul_diagonal]
  have h1 : (fun j : Fin n ↦ Real.sqrt (H j j) * (Real.sqrt (H j j))⁻¹) = fun _ ↦ 1 :=
    funext fun j ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (hdiag j)).ne'
  rw [h1, Matrix.diagonal_one]

/-- When all diagonal entries of `H` are strictly positive, `S⁻¹ * S = I`. -/
theorem diagInvScaleMatrix_mul_diagScaleMatrix {H : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ j : Fin n, 0 < H j j) :
    diagInvScaleMatrix H * diagScaleMatrix H = 1 := by
  rw [diagScaleMatrix_def, diagInvScaleMatrix_def, Matrix.diagonal_mul_diagonal]
  have h1 : (fun j : Fin n ↦ (Real.sqrt (H j j))⁻¹ * Real.sqrt (H j j)) = fun _ ↦ 1 :=
    funext fun j ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (hdiag j)).ne'
  rw [h1, Matrix.diagonal_one]

/-- Every diagonal entry of `normalizedHessian H` equals `1` when `∀ j, 0 < H j j`. -/
@[simp]
theorem normalizedHessian_diag {H : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ j : Fin n, 0 < H j j) (j : Fin n) :
    normalizedHessian H j j = 1 := by
  rw [normalizedHessian_apply]
  have hs_ne : Real.sqrt (H j j) ≠ 0 := (Real.sqrt_pos.mpr (hdiag j)).ne'
  calc (Real.sqrt (H j j))⁻¹ * H j j * (Real.sqrt (H j j))⁻¹
      = (Real.sqrt (H j j))⁻¹ * (Real.sqrt (H j j) * Real.sqrt (H j j)) *
          (Real.sqrt (H j j))⁻¹ := by rw [Real.mul_self_sqrt (hdiag j).le]
    _ = 1 := by field_simp [hs_ne]

/-- The trace of `normalizedHessian H` equals the network width `n` when `∀ j, 0 < H j j`. -/
@[simp]
theorem trace_normalizedHessian {H : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ j : Fin n, 0 < H j j) :
    (normalizedHessian H).trace = (n : ℝ) := by
  simp [Matrix.trace, Matrix.diag_apply, normalizedHessian_diag hdiag]

/-- If `H` is positive semidefinite, then `normalizedHessian H` is symmetric. -/
theorem isSymm_normalizedHessian {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef) :
    (normalizedHessian H).IsSymm := by
  rw [normalizedHessian_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    diagInvScaleMatrix_def, Matrix.diagonal_transpose, hH.isHermitian.isSymm.eq, Matrix.mul_assoc]

/-- If `H` is positive semidefinite, then `normalizedHessian H` is positive semidefinite. -/
theorem posSemidef_normalizedHessian {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef) :
    (normalizedHessian H).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_normalizedHessian hH)) fun c ↦ ?_
  rw [star_trivial, normalizedHessian_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec]
  have hdiag_symm : Matrix.vecMul c (diagInvScaleMatrix H) = diagInvScaleMatrix H *ᵥ c := by
    ext j; rw [diagInvScaleMatrix_def, Matrix.vecMul_diagonal, Matrix.mulVec_diagonal, mul_comm]
  rw [hdiag_symm]
  simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg (diagInvScaleMatrix H *ᵥ c)

private lemma maxEigenvalue_le_trace_of_posSemidef [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) : hA.isHermitian.isSymm.maxEigenvalue ≤ A.trace := by
  classical
  have htrace : A.trace = ∑ j : Fin n, hA.isHermitian.eigenvalues j := by
    conv_lhs => rw [hA.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply,
      Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
    simp
  rw [Matrix.IsSymm.maxEigenvalue_def, htrace]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨i, rfl⟩
  exact Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i)

private lemma dotProduct_mulVec_le_trace_mul_of_posSemidef {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (c : Fin n → ℝ) :
    c ⬝ᵥ (A *ᵥ c) ≤ A.trace * (c ⬝ᵥ c) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dotProduct]
  · have : NeZero n := ⟨hn.ne'⟩
    have hcn : 0 ≤ c ⬝ᵥ c := by simpa only [star_trivial] using dotProduct_self_star_nonneg c
    exact (hA.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul c).trans
      (mul_le_mul_of_nonneg_right (maxEigenvalue_le_trace_of_posSemidef hA) hcn)

/-- Headline spectral trace bound: on a positive-width network (`[NeZero n]`), the maximum
eigenvalue of `normalizedHessian H` never exceeds `(normalizedHessian H).trace`. -/
theorem maxEigenvalue_normalizedHessian_le_trace [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) :
    (isSymm_normalizedHessian hH).maxEigenvalue ≤ (normalizedHessian H).trace :=
  maxEigenvalue_le_trace_of_posSemidef (posSemidef_normalizedHessian hH)

/-- Headline spectral width bound (`λ_max(H̃) ≤ Tr(H̃) = n`): when `H` is positive semidefinite with
strictly positive diagonal entries and `[NeZero n]`, `(isSymm_normalizedHessian hH).maxEigenvalue`
is bounded above by the network width `n`. -/
theorem maxEigenvalue_normalizedHessian_le_width [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (hdiag : ∀ j : Fin n, 0 < H j j) :
    (isSymm_normalizedHessian hH).maxEigenvalue ≤ (n : ℝ) := by
  simpa [trace_normalizedHessian hdiag] using maxEigenvalue_normalizedHessian_le_trace hH

/-- Every eigenvalue of `normalizedHessian H` lies in `[0, n]` when `H` is positive semidefinite
with strictly positive diagonal entries and `[NeZero n]`. -/
theorem eigenvalue_normalizedHessian_mem_Icc [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (hdiag : ∀ j : Fin n, 0 < H j j) :
    (∀ i : Fin n, (posSemidef_normalizedHessian hH).isHermitian.eigenvalues i ∈
      Set.Icc (0 : ℝ) (n : ℝ)) ∧
    ∀ {μ : ℝ} {v : Fin n → ℝ}, v ≠ 0 → normalizedHessian H *ᵥ v = μ • v →
      μ ∈ Set.Icc (0 : ℝ) (n : ℝ) := by
  have hmin : 0 ≤ (isSymm_normalizedHessian hH).minEigenvalue :=
    (isSymm_normalizedHessian hH).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
      rw [zero_mul]
      simpa only [star_trivial] using (posSemidef_normalizedHessian hH).dotProduct_mulVec_nonneg c
  have hmax := maxEigenvalue_normalizedHessian_le_width hH hdiag
  have hmem_of_eig : ∀ {μ : ℝ} {v : Fin n → ℝ}, v ≠ 0 → normalizedHessian H *ᵥ v = μ • v →
      μ ∈ Set.Icc (0 : ℝ) (n : ℝ) := fun hv heig ↦
    let hm := (isSymm_normalizedHessian hH).eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig
    ⟨le_trans hmin hm.1, le_trans hm.2 hmax⟩
  refine ⟨fun i ↦ ?_, hmem_of_eig⟩
  let hHerm := (posSemidef_normalizedHessian hH).isHermitian
  have hv_ne : (⇑(hHerm.eigenvectorBasis i) : Fin n → ℝ) ≠ 0 := fun hv0 ↦ by
    have h1 : ‖hHerm.eigenvectorBasis i‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
    have h0 : ‖hHerm.eigenvectorBasis i‖ = 0 := by
      rw [← sq_eq_zero_iff, EuclideanSpace.real_norm_sq_eq]; simp [hv0]
    linarith
  exact hmem_of_eig hv_ne (hHerm.mulVec_eigenvectorBasis i)

/-! #### Diagonally-Scaled Tikhonov Regularization and Condition Number Bound -/

private lemma rayleigh_lower_normalizedHessian_add_smul_one {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (lam : ℝ) (c : Fin n → ℝ) :
    lam * (c ⬝ᵥ c) ≤ c ⬝ᵥ ((normalizedHessian H + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ c) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  have hpsd : 0 ≤ c ⬝ᵥ (normalizedHessian H *ᵥ c) := by
    simpa only [star_trivial] using (posSemidef_normalizedHessian hH).dotProduct_mulVec_nonneg c
  linarith

private lemma rayleigh_upper_normalizedHessian_add_smul_one {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (hdiag : ∀ j : Fin n, 0 < H j j) (lam : ℝ) (c : Fin n → ℝ) :
    c ⬝ᵥ ((normalizedHessian H + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ c) ≤
      ((n : ℝ) + lam) * (c ⬝ᵥ c) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, add_mul]
  have hhi := dotProduct_mulVec_le_trace_mul_of_posSemidef (posSemidef_normalizedHessian hH) c
  rw [trace_normalizedHessian hdiag] at hhi
  linarith

/-- For every positive semidefinite `H` (even when singular) and every `0 < lam`, the regularized
normalized matrix `H̃ + lam • I` is symmetric positive definite. -/
theorem posDef_normalizedHessian_add_smul_one {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (normalizedHessian H + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  have hSymm := (isSymm_normalizedHessian hH).add (Matrix.isSymm_one.smul lam)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    fun c hc ↦ ?_
  rw [star_trivial]
  exact lt_of_lt_of_le (mul_pos hlam (dotProduct_self_pos_of_ne_zero hc))
    (rayleigh_lower_normalizedHessian_add_smul_one hH lam c)

/-- Normalized Tikhonov least-squares solution `w̃ = (H̃ + lam • I)⁻¹ f̃` (Algorithm 1, Step 1). -/
def lsNormalizedTildeW (H : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (lam : ℝ) : Fin n → ℝ :=
  (normalizedHessian H + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ normalizedLoad H f

lemma lsNormalizedTildeW_def (H : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (lam : ℝ) :
    lsNormalizedTildeW H f lam =
      (normalizedHessian H + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ normalizedLoad H f := rfl

/-- Recovered output weight update `w_out = S⁻¹ w̃` from the normalized Tikhonov step. -/
def lsNormalizedUpdate (H : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (lam : ℝ) : Fin n → ℝ :=
  diagInvScaleMatrix H *ᵥ lsNormalizedTildeW H f lam

lemma lsNormalizedUpdate_def (H : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (lam : ℝ) :
    lsNormalizedUpdate H f lam = diagInvScaleMatrix H *ᵥ lsNormalizedTildeW H f lam := rfl

/-- `lsNormalizedTildeW H f lam` solves `(H̃ + lam • I) *ᵥ w̃ = f̃` when `H.PosSemidef` and
`0 < lam`. -/
theorem normalizedHessian_add_smul_mulVec_lsNormalizedTildeW {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (f : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (normalizedHessian H + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
      lsNormalizedTildeW H f lam = normalizedLoad H f := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (posDef_normalizedHessian_add_smul_one hH hlam).isUnit
  rw [lsNormalizedTildeW_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- Diagonally-weighted Tikhonov objective
`L_λ(w) = (1/2) wᵀ H w - fᵀ w + q + (λ/2) ∑ j, H_{jj} w_j²` in original output-weight
coordinates. -/
def diagTikhonovLoss (H : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (q lam : ℝ)
    (w : Fin n → ℝ) : ℝ :=
  quadOutputLoss H f q w + (lam / 2 : ℝ) * ∑ j : Fin n, H j j * (w j) ^ 2

lemma diagTikhonovLoss_def (H : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (q lam : ℝ)
    (w : Fin n → ℝ) :
    diagTikhonovLoss H f q lam w =
      quadOutputLoss H f q w + (lam / 2 : ℝ) * ∑ j : Fin n, H j j * (w j) ^ 2 := rfl

private lemma diagTikhonovLoss_eq_quadOutputLoss (H : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → ℝ) (q lam : ℝ) (w : Fin n → ℝ) :
    diagTikhonovLoss H f q lam w =
      quadOutputLoss (H + lam • Matrix.diagonal H.diag) f q w := by
  rw [diagTikhonovLoss_def, quadOutputLoss_def, quadOutputLoss_def, Matrix.add_mulVec,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hdiag : w ⬝ᵥ (Matrix.diagonal H.diag *ᵥ w) = ∑ j : Fin n, H j j * (w j) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Matrix.diag_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiag]; ring

private lemma posDef_add_smul_diagonal_diag {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (hdiag : ∀ j : Fin n, 0 < H j j) {lam : ℝ} (hlam : 0 < lam) :
    (H + lam • Matrix.diagonal H.diag).PosDef := by
  have hSymm := hH.isHermitian.isSymm.add ((Matrix.isSymm_diagonal H.diag).smul lam)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    fun c hc ↦ ?_
  rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  have hpsd : 0 ≤ c ⬝ᵥ (H *ᵥ c) := by simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg c
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc
  have hsum_pos : 0 < c ⬝ᵥ (Matrix.diagonal H.diag *ᵥ c) := by
    have hsum_eq : c ⬝ᵥ (Matrix.diagonal H.diag *ᵥ c) = ∑ j : Fin n, H j j * (c j) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Matrix.diag_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq]
    exact lt_of_lt_of_le (mul_pos (hdiag j₀) (sq_pos_of_ne_zero hj₀))
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hdiag j).le (sq_nonneg (c j)))
        (Finset.mem_univ j₀))
  nlinarith

/-- Global optimality characterization for `diagTikhonovLoss`: `w` globally minimizes
`diagTikhonovLoss H f q lam` if and only if `w = lsNormalizedUpdate H f lam`. -/
theorem isLeast_diagTikhonovLoss_iff {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (hdiag : ∀ j : Fin n, 0 < H j j) (f : Fin n → ℝ) (q : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (w : Fin n → ℝ) :
    IsLeast (diagTikhonovLoss H f q lam '' Set.univ) (diagTikhonovLoss H f q lam w) ↔
      w = lsNormalizedUpdate H f lam := by
  rw [funext (diagTikhonovLoss_eq_quadOutputLoss H f q lam),
    isLeast_quadOutputLoss_iff (posDef_add_smul_diagonal_diag hH hdiag hlam)]
  have hS_inv := diagScaleMatrix_mul_diagInvScaleMatrix hdiag
  have hinv_S := diagInvScaleMatrix_mul_diagScaleMatrix hdiag
  have hS_sq : diagScaleMatrix H * diagScaleMatrix H = Matrix.diagonal H.diag := by
    rw [diagScaleMatrix_def, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun j ↦ Real.mul_self_sqrt (hdiag j).le)
  have hcong : diagScaleMatrix H *
      (normalizedHessian H + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) * diagScaleMatrix H =
      H + lam • Matrix.diagonal H.diag := by
    rw [Matrix.mul_add, Matrix.add_mul, normalizedHessian_def, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hS_sq]
    have h1 : diagScaleMatrix H * (diagInvScaleMatrix H * H * diagInvScaleMatrix H) *
        diagScaleMatrix H = H := by
      calc diagScaleMatrix H * (diagInvScaleMatrix H * H * diagInvScaleMatrix H) *
            diagScaleMatrix H
          = (diagScaleMatrix H * diagInvScaleMatrix H) * H *
              (diagInvScaleMatrix H * diagScaleMatrix H) := by simp only [Matrix.mul_assoc]
        _ = H := by rw [hS_inv, hinv_S, Matrix.one_mul, Matrix.mul_one]
    rw [h1]
  have hsol : (H + lam • Matrix.diagonal H.diag) *ᵥ lsNormalizedUpdate H f lam = f := by
    calc (H + lam • Matrix.diagonal H.diag) *ᵥ lsNormalizedUpdate H f lam
        = (diagScaleMatrix H *
            (normalizedHessian H + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *
            diagScaleMatrix H) *ᵥ
            (diagInvScaleMatrix H *ᵥ lsNormalizedTildeW H f lam) := by
              rw [hcong, lsNormalizedUpdate_def]
      _ = (diagScaleMatrix H *
            (normalizedHessian H + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *
            (diagScaleMatrix H * diagInvScaleMatrix H)) *ᵥ lsNormalizedTildeW H f lam := by
              rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = diagScaleMatrix H *ᵥ
            ((normalizedHessian H + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
              lsNormalizedTildeW H f lam) := by
              rw [hS_inv, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      _ = f := by
              rw [normalizedHessian_add_smul_mulVec_lsNormalizedTildeW hH f hlam,
                normalizedLoad_def, Matrix.mulVec_mulVec, hS_inv, Matrix.one_mulVec]
  refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hsol⟩
  have hinv := Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_add_smul_diagonal_diag hH hdiag hlam).isUnit)
  calc w = ((H + lam • Matrix.diagonal H.diag)⁻¹ * (H + lam • Matrix.diagonal H.diag)) *ᵥ w := by
          rw [hinv, Matrix.one_mulVec]
    _ = (H + lam • Matrix.diagonal H.diag)⁻¹ *ᵥ
          ((H + lam • Matrix.diagonal H.diag) *ᵥ lsNormalizedUpdate H f lam) := by
          rw [← Matrix.mulVec_mulVec, hw, hsol]
    _ = lsNormalizedUpdate H f lam := by rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-- Existence and uniqueness of the global minimizer of `diagTikhonovLoss`, attained at
`lsNormalizedUpdate H f lam`. -/
theorem existsUnique_isLeast_diagTikhonovLoss {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (hdiag : ∀ j : Fin n, 0 < H j j) (f : Fin n → ℝ) (q : ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! w : Fin n → ℝ,
      IsLeast (diagTikhonovLoss H f q lam '' Set.univ) (diagTikhonovLoss H f q lam w) :=
  ⟨lsNormalizedUpdate H f lam, (isLeast_diagTikhonovLoss_iff hH hdiag f q hlam _).mpr rfl,
    fun w hw ↦ (isLeast_diagTikhonovLoss_iff hH hdiag f q hlam w).mp hw⟩

/-- Euclidean spectral condition number bound for diagonally-normalized Tikhonov regularization:
when `H` is positive semidefinite with strictly positive diagonal entries, `[NeZero n]`, and
`0 < lam`, `κ₂(H̃ + lam • I) ≤ (n + lam) / lam`. -/
theorem spectralCond_normalizedHessian_add_smul_one_le [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (hdiag : ∀ j : Fin n, 0 < H j j) {lam : ℝ} (hlam : 0 < lam) :
    (posDef_normalizedHessian_add_smul_one hH hlam).spectralCond ≤ (n + lam) / lam :=
  (posDef_normalizedHessian_add_smul_one hH hlam).spectralCond_le_of_rayleigh_bounds hlam
    (rayleigh_lower_normalizedHessian_add_smul_one hH lam)
    (rayleigh_upper_normalizedHessian_add_smul_one hH hdiag lam)

/-! #### Singular Rank-1 Gram Matrix Sharpness Witness -/

/-- Domain-authentic sharpness witness for collinear output generators on `Fin 2`: the rank-1
Gram matrix `H = Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)` has `H.det = 0` (`¬ H.PosDef`), satisfies
`H.PosSemidef` and `∀ j, 0 < H j j`, attains `(isSymm_normalizedHessian hH).maxEigenvalue = 2`,
and for every `0 < lam` attains exact condition number `(2 + lam) / lam`. -/
theorem exists_singular_gram_normalizedHessian_sharp_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)
    ∃ (hH : H.PosSemidef),
      H = Matrix.gramMass LinearMap.id (fun _ : Fin 2 ↦ (1 : ℝ)) ∧
      (∀ j : Fin 2, 0 < H j j) ∧ H.det = 0 ∧ ¬ H.PosDef ∧
      (isSymm_normalizedHessian hH).maxEigenvalue = (2 : ℝ) ∧
      ∀ {lam : ℝ} (hlam : 0 < lam),
        (posDef_normalizedHessian_add_smul_one hH hlam).spectralCond = (2 + lam) / lam := by
  intro H
  have hgram : H = Matrix.gramMass LinearMap.id (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext i j; simp [H, Matrix.gramMass_apply]
  have hH : H.PosSemidef :=
    hgram ▸ Matrix.posSemidef_gramMass LinearMap.id (fun _ : Fin 2 ↦ (1 : ℝ))
  have hdiag : ∀ j : Fin 2, 0 < H j j := fun _ ↦ one_pos
  have hdet : H.det = 0 := by simp [H, Matrix.det_fin_two]
  have hnot_pd : ¬ H.PosDef := fun hpd ↦
    not_isUnit_zero (hdet ▸ (Matrix.isUnit_iff_isUnit_det H).mp hpd.isUnit)
  have hnorm_eq : normalizedHessian H = H := by ext i j; simp [normalizedHessian_apply, H]
  have hv_pos : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
  have heig_two : normalizedHessian H *ᵥ ![1, 1] = (2 : ℝ) • ![1, 1] := by
    rw [hnorm_eq]; ext i; fin_cases i <;> norm_num [H, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmax_eq : (isSymm_normalizedHessian hH).maxEigenvalue = (2 : ℝ) :=
    le_antisymm (by simpa using maxEigenvalue_normalizedHessian_le_width hH hdiag)
      ((isSymm_normalizedHessian hH).eigenvalue_mem_Icc_of_mulVec_eq_smul hv_pos heig_two).2
  refine ⟨hH, hgram, hdiag, hdet, hnot_pd, hmax_eq, fun {lam} hlam ↦ ?_⟩
  let hM := posDef_normalizedHessian_add_smul_one hH hlam
  have hv_neg : (![1, -1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
  have heig_zero : normalizedHessian H *ᵥ ![1, -1] = 0 := by
    rw [hnorm_eq]; ext i; fin_cases i <;> norm_num [H, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have heig_lo : (normalizedHessian H + lam • 1) *ᵥ ![1, -1] = lam • ![1, -1] := by
    rw [Matrix.add_mulVec, heig_zero, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec]
  have heig_hi : (normalizedHessian H + lam • 1) *ᵥ ![1, 1] = (2 + lam) • ![1, 1] := by
    rw [Matrix.add_mulVec, heig_two, Matrix.smul_mulVec, Matrix.one_mulVec, ← add_smul]
  have hmin_eq : hM.isHermitian.isSymm.minEigenvalue = lam :=
    le_antisymm (hM.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_neg heig_lo).1
      (hM.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le
        (rayleigh_lower_normalizedHessian_add_smul_one hH lam))
  have hmax_M_eq : hM.isHermitian.isSymm.maxEigenvalue = 2 + lam :=
    le_antisymm (hM.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
        simpa using rayleigh_upper_normalizedHessian_add_smul_one hH hdiag lam c)
      (hM.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_pos heig_hi).2
  rw [Matrix.PosDef.spectralCond_def, hmax_M_eq, hmin_eq]

end HybridTraining

end Papers.arxiv_2603_12982
