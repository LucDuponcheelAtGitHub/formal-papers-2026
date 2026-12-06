module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingjie Zhou, Shubin Fu, Eric Tsz Shun
   Chung, "An algebraic multiscale preconditioner for large sparse SPD matrices",
   arXiv:2606.04864, https://arxiv.org/abs/2606.04864v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RitzProjection
public import Papers.arxiv_2606_04864.Conditioning

import PaperLib.Analysis.Matrix.GeneralizedSpectrum
import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Xu–Zikatanov Abstract Two-Level Error Propagation and Coarse Approximation Theory

Under standard Lean axioms, this module formalizes the abstract two-level algebraic multigrid
convergence identity (Xu–Zikatanov 2017) and weighted coarse-approximation error bound used
in Section 4 of `arXiv:2606.04864`:

1. **Symmetrized smoothers and two-level operators**: primal and dual symmetrized smoothers
   `R̄ = R + Rᵀ - Rᵀ A R` and `R̃ = R + Rᵀ - R A Rᵀ`, Moore–Penrose coarse `A`-Ritz projector
   `Π_A = W (Wᵀ A W)† Wᵀ A`, nonsymmetric two-level error propagation operator
   `E_TG = (I - Π_A)(I - R A)`, and symmetrized three-step two-level preconditioner `P_TL`.
2. **Exact Xu–Zikatanov identity and weighted `S`-metric bound**: smoother spectral comparison
   constant `C = λ_max(S^{-1/2} R̃^{-1} S^{-1/2})`, Xu–Zikatanov coarse approximation constant
   `K(R̃⁻¹)`, exact identity `‖E_TG‖_A^2 = 1 - 1 / K(R̃⁻¹)`, weighted `S`-metric convergence and
   condition number bounds `‖E_TG‖_A^2 ≤ 1 - μ / C` and `κ(P_TL^{-1} A) ≤ C / μ`, and automatic
   compatibility `μ ≤ C`.

## Main declarations

- `Papers.arxiv_2606_04864.symmetrizedSmoother`,
  `Papers.arxiv_2606_04864.dualSymmetrizedSmoother`,
  `Papers.arxiv_2606_04864.coarseProjector`, `Papers.arxiv_2606_04864.twoLevelErrorOp`,
  `Papers.arxiv_2606_04864.twoLevelPrecondInv`, `Papers.arxiv_2606_04864.twoLevelPrecond`,
  `Papers.arxiv_2606_04864.twoLevelSymmErrorOp`,
  `Papers.arxiv_2606_04864.smootherSpectralConst`, `Papers.arxiv_2606_04864.xzApproxConst`,
  `Papers.arxiv_2606_04864.energyOpNorm_sq_twoLevelErrorOp_eq_xz`,
  `Papers.arxiv_2606_04864.energyOpNorm_sq_twoLevelErrorOp_le_of_approx`,
  `Papers.arxiv_2606_04864.approx_const_le_smootherSpectralConst_of_ne`.

## Source correspondence

- `main-text.tex`, Section 4,
  Xu–Zikatanov two-level convergence framework (Xu–Zikatanov 2017, lines 594–654):
  `symmetrizedSmoother`, `dualSymmetrizedSmoother`, `coarseProjector`, `twoLevelErrorOp`,
  `smootherSpectralConst`, `xzApproxConst`, `energyOpNorm_sq_twoLevelErrorOp_eq_xz`,
  `energyOpNorm_sq_twoLevelErrorOp_le_of_approx`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2606_04864

section SqrtHelpers

variable {I : Type*} [Fintype I]

private lemma minEigenvalue_congr {M₁ M₂ : Matrix I I ℝ} (h : M₁ = M₂) (h₁ : M₁.IsSymm)
    (h₂ : M₂.IsSymm) : h₁.minEigenvalue = h₂.minEigenvalue := by subst h; rfl

section DecidableSqrt

variable [DecidableEq I]

private lemma isSymm_inv_sqrt (A : Matrix I I ℝ) : ((CFC.sqrt A)⁻¹).IsSymm := by
  have hsym : (CFC.sqrt A).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsym.eq]

private lemma isUnit_sqrt_of_posDef {A : Matrix I I ℝ} (hA : A.PosDef) : IsUnit (CFC.sqrt A) :=
  hA.isStrictlyPositive.isUnit_cfcSqrt A

private lemma isUnit_det_sqrt_of_posDef {A : Matrix I I ℝ} (hA : A.PosDef) :
    IsUnit (CFC.sqrt A).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sqrt_of_posDef hA)

private lemma mul_inv_sqrt_eq_sqrt {A : Matrix I I ℝ} (hA : A.PosDef) :
    A * (CFC.sqrt A)⁻¹ = CFC.sqrt A := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  calc A * (CFC.sqrt A)⁻¹ = (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by rw [hsq]
    _ = CFC.sqrt A := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_det_sqrt_of_posDef hA), Matrix.mul_one]

private lemma inv_sqrt_mul_eq_sqrt {A : Matrix I I ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * A = CFC.sqrt A := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  calc (CFC.sqrt A)⁻¹ * A = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * CFC.sqrt A) := by rw [hsq]
    _ = CFC.sqrt A := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_sqrt_of_posDef hA),
        Matrix.one_mul]

private lemma energyQuad_eq_norm_sqrt_sq {A : Matrix I I ℝ} (hA : A.PosDef) (x : I → ℝ) :
    Matrix.energyQuad A x = ‖(CFC.sqrt A).toEuclideanLin (WithLp.toLp 2 x)‖ ^ 2 := by
  have hsym : (CFC.sqrt A).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hsq : (CFC.sqrt A)ᵀ * CFC.sqrt A = A := by
    rw [hsym.eq, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  rw [← Matrix.weightedNorm_eq_norm_toEuclideanLin hsq,
    Matrix.weightedNorm_sq_of_posSemidef hA.posSemidef, Matrix.inner_toEuclideanLin_eq_dotProduct,
    Matrix.energyQuad_apply]

private lemma l2_opNorm_eq_max_abs_eigenvalues [Nonempty I] {Y : Matrix I I ℝ} (hY : Y.IsSymm) :
    ‖Y‖ = max |hY.minEigenvalue| |hY.maxEigenvalue| := by
  let hH : Y.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hY
  rw [hH.l2_opNorm_eq_norm_eigenvalues]
  refine le_antisymm
    ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).mpr fun i ↦ ?_) (max_le ?_ ?_)
  · rw [Real.norm_eq_abs, abs_le]
    have hlo : hY.minEigenvalue ≤ hH.eigenvalues i :=
      csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
    have hhi : hH.eigenvalues i ≤ hY.maxEigenvalue :=
      le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
    have hmax1 := le_max_left |hY.minEigenvalue| |hY.maxEigenvalue|
    have hmax2 := le_max_right |hY.minEigenvalue| |hY.maxEigenvalue|
    have hneg := neg_le_neg (le_abs_self (-hY.minEigenvalue))
    rw [abs_neg, neg_neg] at hneg
    exact ⟨by linarith, by linarith [le_abs_self hY.maxEigenvalue]⟩
  · obtain ⟨i, hi⟩ : hY.minEigenvalue ∈ Set.range hH.eigenvalues :=
      (Set.range_nonempty _).csInf_mem (Set.finite_range _)
    simpa only [hi, Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i
  · obtain ⟨i, hi⟩ : hY.maxEigenvalue ∈ Set.range hH.eigenvalues :=
      (Set.range_nonempty _).csSup_mem (Set.finite_range _)
    simpa only [hi, Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i

private lemma minEigenvalue_one_sub [Nonempty I] {M : Matrix I I ℝ} (hM : M.IsSymm) :
    (Matrix.isSymm_one.sub hM).minEigenvalue = 1 - hM.maxEigenvalue := by
  have hsub := Matrix.isSymm_one.sub hM
  refine le_antisymm ?_ (hsub.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_)
  · obtain ⟨v, hv1, hveig⟩ := hM.exists_unit_eigenvector_maxEigenvalue
    have hlo := hsub.minEigenvalue_mul_dotProduct_le v
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, hveig, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hv1, mul_one, mul_one] at hlo
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_mul, one_mul]
    linarith [hM.dotProduct_mulVec_le_maxEigenvalue_mul c]

end DecidableSqrt

end SqrtHelpers

/-! ### 1. Symmetrized Smoothers and Two-Level Propagation Operators -/

section Smoothers

section FintypeOnly

variable {I : Type*} [Fintype I]

/-- The primal symmetrized smoother `R̄ = R + Rᵀ - Rᵀ * A * R` associated with `A` and `R`. -/
def symmetrizedSmoother (A R : Matrix I I ℝ) : Matrix I I ℝ := R + Rᵀ - Rᵀ * A * R

/-- Definitional expansion of `symmetrizedSmoother`. -/
theorem symmetrizedSmoother_def (A R : Matrix I I ℝ) :
    symmetrizedSmoother A R = R + Rᵀ - Rᵀ * A * R := by rfl

/-- The dual symmetrized smoother `R̃ = R + Rᵀ - R * A * Rᵀ` associated with `A` and `R`. -/
def dualSymmetrizedSmoother (A R : Matrix I I ℝ) : Matrix I I ℝ := R + Rᵀ - R * A * Rᵀ

/-- Definitional expansion of `dualSymmetrizedSmoother`. -/
theorem dualSymmetrizedSmoother_def (A R : Matrix I I ℝ) :
    dualSymmetrizedSmoother A R = R + Rᵀ - R * A * Rᵀ := by rfl

/-- Duality identity `dualSymmetrizedSmoother A R = symmetrizedSmoother A Rᵀ`. -/
theorem dualSymmetrizedSmoother_eq_symmetrizedSmoother_transpose (A R : Matrix I I ℝ) :
    dualSymmetrizedSmoother A R = symmetrizedSmoother A Rᵀ := by
  rw [dualSymmetrizedSmoother_def, symmetrizedSmoother_def, Matrix.transpose_transpose, add_comm]

/-- Symmetry of `symmetrizedSmoother A R` when `A` is symmetric. -/
theorem isSymm_symmetrizedSmoother {A : Matrix I I ℝ} (hA : A.IsSymm) (R : Matrix I I ℝ) :
    (symmetrizedSmoother A R).IsSymm := by
  rw [symmetrizedSmoother_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm Rᵀ R, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]

/-- Symmetry of `dualSymmetrizedSmoother A R` when `A` is symmetric. -/
theorem isSymm_dualSymmetrizedSmoother {A : Matrix I I ℝ} (hA : A.IsSymm) (R : Matrix I I ℝ) :
    (dualSymmetrizedSmoother A R).IsSymm := by
  rw [dualSymmetrizedSmoother_eq_symmetrizedSmoother_transpose]
  exact isSymm_symmetrizedSmoother hA Rᵀ

end FintypeOnly

section DecidableSmoothers

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exact quadratic defect identity `(1 - R * A)ᵀ * A * (1 - R * A) = A - A * R̄ * A`. -/
theorem transpose_one_sub_mul_mul_self {A : Matrix I I ℝ} (hA : A.IsSymm) (R : Matrix I I ℝ) :
    (1 - R * A)ᵀ * A * (1 - R * A) = A - A * symmetrizedSmoother A R * A := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hA.eq,
    symmetrizedSmoother_def]; noncomm_ring

/-- Dual quadratic defect identity `(1 - Rᵀ * A)ᵀ * A * (1 - Rᵀ * A) = A - A * R̃ * A`. -/
theorem transpose_one_sub_transpose_mul_mul_self {A : Matrix I I ℝ} (hA : A.IsSymm)
    (R : Matrix I I ℝ) :
    (1 - Rᵀ * A)ᵀ * A * (1 - Rᵀ * A) = A - A * dualSymmetrizedSmoother A R * A :=
  dualSymmetrizedSmoother_eq_symmetrizedSmoother_transpose A R ▸
    transpose_one_sub_mul_mul_self hA Rᵀ

private lemma norm_one_sub_mul_eq_transpose {A : Matrix I I ℝ} (hA : A.PosDef) (R : Matrix I I ℝ) :
    energyOpNorm A (1 - Rᵀ * A) = energyOpNorm A (1 - R * A) := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hadj : aAdjoint A (1 - R * A) = 1 - Rᵀ * A := by
    rw [aAdjoint_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      hA.isHermitian.isSymm.eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      Matrix.nonsing_inv_mul A hdetA, ← Matrix.mul_assoc A⁻¹ A Rᵀ,
      Matrix.nonsing_inv_mul A hdetA, Matrix.one_mul]
  rw [← hadj, energyOpNorm_aAdjoint hA]

/-- On `[Nonempty I]`, `(symmetrizedSmoother A R).PosDef ↔ energyOpNorm A (1 - R * A) < 1`. -/
theorem posDef_symmetrizedSmoother_iff_energyOpNorm_lt_one [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.PosDef) (R : Matrix I I ℝ) :
    (symmetrizedSmoother A R).PosDef ↔ energyOpNorm A (1 - R * A) < 1 := by
  let Y : Matrix I I ℝ := CFC.sqrt A * (1 - R * A) * (CFC.sqrt A)⁻¹
  have hdetS := isUnit_det_sqrt_of_posDef hA
  have hsymA : (CFC.sqrt A).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hsqA : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hYT_Y : 1 - Yᵀ * Y = CFC.sqrt A * symmetrizedSmoother A R * CFC.sqrt A := by
    have h1 : Yᵀ * Y = (CFC.sqrt A)⁻¹ * ((1 - R * A)ᵀ * A * (1 - R * A)) * (CFC.sqrt A)⁻¹ := by
      simp only [Y, Matrix.transpose_mul, hsymA.eq, (isSymm_inv_sqrt A).eq]
      calc (CFC.sqrt A)⁻¹ * ((1 - R * A)ᵀ * CFC.sqrt A) *
            (CFC.sqrt A * (1 - R * A) * (CFC.sqrt A)⁻¹)
          = (CFC.sqrt A)⁻¹ * ((1 - R * A)ᵀ * (CFC.sqrt A * CFC.sqrt A) * (1 - R * A)) *
              (CFC.sqrt A)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hsqA]
    rw [h1, transpose_one_sub_mul_mul_self hA.isHermitian.isSymm R, Matrix.mul_sub, Matrix.sub_mul,
      inv_sqrt_mul_eq_sqrt hA, Matrix.mul_nonsing_inv _ hdetS]
    have hA2 : (CFC.sqrt A)⁻¹ * (A * symmetrizedSmoother A R * A) * (CFC.sqrt A)⁻¹ =
        CFC.sqrt A * symmetrizedSmoother A R * CFC.sqrt A := by
      calc (CFC.sqrt A)⁻¹ * (A * symmetrizedSmoother A R * A) * (CFC.sqrt A)⁻¹
          = ((CFC.sqrt A)⁻¹ * A) * symmetrizedSmoother A R * (A * (CFC.sqrt A)⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [inv_sqrt_mul_eq_sqrt hA, mul_inv_sqrt_eq_sqrt hA]
    rw [hA2, sub_sub_cancel]
  have hcongr_iff : (symmetrizedSmoother A R).PosDef ↔ (1 - Yᵀ * Y).PosDef := by
    have hstar : star (CFC.sqrt A) = CFC.sqrt A := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hsymA.eq]
    rw [hYT_Y]; nth_rewrite 1 [← hstar]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff (isUnit_sqrt_of_posDef hA)).symm
  rw [hcongr_iff, energyOpNorm_def]; change (1 - Yᵀ * Y).PosDef ↔ ‖Y‖ < 1
  have hGram_symm : (Yᵀ * Y).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hGram_psd : (Yᵀ * Y).PosSemidef :=
    Matrix.conjTranspose_eq_transpose_of_trivial Y ▸ Matrix.posSemidef_conjTranspose_mul_self Y
  have hnorm_sq : ‖Y‖ ^ 2 = hGram_symm.maxEigenvalue := by
    have h1 := l2_opNorm_eq_max_abs_eigenvalues hGram_symm
    have hmin_nn : 0 ≤ hGram_symm.minEigenvalue :=
      hGram_symm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
        rw [zero_mul]; simpa only [star_trivial] using hGram_psd.dotProduct_mulVec_nonneg c
    have hmax_nn := hmin_nn.trans hGram_symm.minEigenvalue_le_maxEigenvalue
    rw [abs_of_nonneg hmin_nn, abs_of_nonneg hmax_nn,
      max_eq_right hGram_symm.minEigenvalue_le_maxEigenvalue] at h1
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_eq_transpose_of_trivial, h1]
  refine ⟨fun hpd ↦ ?_, fun hlt ↦ ?_⟩
  · have hmin_pos : 0 < (Matrix.isSymm_one.sub hGram_symm).minEigenvalue :=
      minEigenvalue_congr rfl (Matrix.isSymm_one.sub hGram_symm) hpd.isHermitian.isSymm ▸
        hpd.isSymm_minEigenvalue_pos
    rw [minEigenvalue_one_sub hGram_symm, sub_pos, ← hnorm_sq] at hmin_pos
    nlinarith [norm_nonneg Y]
  · have hsq_lt : hGram_symm.maxEigenvalue < 1 := hnorm_sq ▸ by nlinarith [norm_nonneg Y]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub hGram_symm)) fun x hx ↦ ?_
    rw [star_trivial]
    have hx_pos : 0 < x ⬝ᵥ x := by
      simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx
    have hlo := (Matrix.isSymm_one.sub hGram_symm).minEigenvalue_mul_dotProduct_le x
    rw [minEigenvalue_one_sub hGram_symm] at hlo
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hsq_lt) hx_pos) hlo

end DecidableSmoothers

/-- Equivalence of `PosDef` between primal and dual symmetrized smoothers for `A.PosDef`. -/
theorem posDef_symmetrizedSmoother_iff_dualSymmetrizedSmoother {I : Type*} [Fintype I]
    {A : Matrix I I ℝ} (hA : A.PosDef) (R : Matrix I I ℝ) :
    (symmetrizedSmoother A R).PosDef ↔ (dualSymmetrizedSmoother A R).PosDef := by
  classical
  by_cases hI : Nonempty I
  · rw [posDef_symmetrizedSmoother_iff_energyOpNorm_lt_one hA R,
      dualSymmetrizedSmoother_eq_symmetrizedSmoother_transpose,
      posDef_symmetrizedSmoother_iff_energyOpNorm_lt_one hA Rᵀ, norm_one_sub_mul_eq_transpose hA R]
  · rw [not_nonempty_iff] at hI
    exact ⟨fun _ ↦ Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_dualSymmetrizedSmoother hA.isHermitian.isSymm R))
      fun x hx ↦ (hx (Subsingleton.elim x 0)).elim,
      fun _ ↦ Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmetrizedSmoother hA.isHermitian.isSymm R))
      fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩

/-- Energy comparison `energyQuad A x ≤ energyQuad (dualSymmetrizedSmoother A R)⁻¹ x`. -/
theorem energyQuad_le_inv_dualSymmetrizedSmoother {I : Type*} [Fintype I] [DecidableEq I]
    {A R : Matrix I I ℝ} (hA : A.PosDef) (hR : (symmetrizedSmoother A R).PosDef) (x : I → ℝ) :
    Matrix.energyQuad A x ≤ Matrix.energyQuad (dualSymmetrizedSmoother A R)⁻¹ x := by
  let Rtilde := dualSymmetrizedSmoother A R
  have hRtilde := (posDef_symmetrizedSmoother_iff_dualSymmetrizedSmoother hA R).mp hR
  have hpsd_diff : (A - A * Rtilde * A).PosSemidef := by
    rw [← transpose_one_sub_transpose_mul_mul_self hA.isHermitian.isSymm R,
      ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA.posSemidef.conjTranspose_mul_mul_same (1 - Rᵀ * A)
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hARA_pd : (A * Rtilde * A).PosDef := by
    rw [show A * Rtilde * A = Aᴴ * Rtilde * A by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hA.isHermitian.isSymm.eq]]
    exact hRtilde.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hA.isUnit)
  have hinv_le : A⁻¹ ≤ (A * Rtilde * A)⁻¹ := hARA_pd.inv_le_inv (Matrix.le_iff.mpr hpsd_diff)
  have hARA_inv : (A * Rtilde * A)⁻¹ = A⁻¹ * Rtilde⁻¹ * A⁻¹ := Matrix.inv_eq_left_inv <| by
    have hdetR := (Matrix.isUnit_iff_isUnit_det Rtilde).mp hRtilde.isUnit
    calc (A⁻¹ * Rtilde⁻¹ * A⁻¹) * (A * Rtilde * A)
        = A⁻¹ * Rtilde⁻¹ * (A⁻¹ * A) * Rtilde * A := by simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.nonsing_inv_mul A hdetA, Matrix.mul_one,
              Matrix.mul_assoc A⁻¹ Rtilde⁻¹ Rtilde, Matrix.nonsing_inv_mul Rtilde hdetR,
              Matrix.mul_one, Matrix.nonsing_inv_mul A hdetA]
  rw [hARA_inv] at hinv_le
  have hcongr2 : Aᴴ * (A⁻¹ * Rtilde⁻¹ * A⁻¹ - A⁻¹) * A = Rtilde⁻¹ - A := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hA.isHermitian.isSymm.eq, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_nonsing_inv A hdetA, Matrix.one_mul]
    have h1 : A * (A⁻¹ * Rtilde⁻¹ * A⁻¹) * A = Rtilde⁻¹ := by
      calc A * (A⁻¹ * Rtilde⁻¹ * A⁻¹) * A = (A * A⁻¹) * Rtilde⁻¹ * (A⁻¹ * A) := by
            simp only [Matrix.mul_assoc]
        _ = Rtilde⁻¹ := by
              rw [Matrix.mul_nonsing_inv A hdetA, Matrix.nonsing_inv_mul A hdetA,
                Matrix.one_mul, Matrix.mul_one]
    rw [h1]
  have hpsd_final : (Rtilde⁻¹ - A).PosSemidef :=
    hcongr2 ▸ (Matrix.le_iff.mp hinv_le).conjTranspose_mul_mul_same A
  have hnn : 0 ≤ x ⬝ᵥ ((Rtilde⁻¹ - A) *ᵥ x) := by
    simpa only [star_trivial] using hpsd_final.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.energyQuad_apply, ← Matrix.energyQuad_apply]
    at hnn
  linarith

end Smoothers

section CoarseProjectorFintype

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The Moore–Penrose `A`-orthogonal coarse projector `Π_A = W * (Wᵀ * A * W).pinv * Wᵀ * A`. -/
noncomputable def coarseProjector (A : Matrix I I ℝ) (W : Matrix I J ℝ) : Matrix I I ℝ :=
  W * (Wᵀ * A * W).pinv * Wᵀ * A

/-- Definitional expansion of `coarseProjector`. -/
theorem coarseProjector_def (A : Matrix I I ℝ) (W : Matrix I J ℝ) :
    coarseProjector A W = W * (Wᵀ * A * W).pinv * Wᵀ * A := by rfl

/-- Action bridge `coarseProjector A W *ᵥ x = Matrix.ritzProjection A W (A *ᵥ x)`. -/
theorem coarseProjector_mulVec_eq_ritzProjection (A : Matrix I I ℝ) (W : Matrix I J ℝ)
    (x : I → ℝ) :
    coarseProjector A W *ᵥ x = Matrix.ritzProjection A W (A *ᵥ x) := by
  rw [coarseProjector_def, Matrix.ritzProjection_def, Matrix.ritzCoeff_def]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Idempotence `coarseProjector A W * coarseProjector A W = coarseProjector A W` for `A.PosDef`. -/
theorem coarseProjector_mul_self {A : Matrix I I ℝ} (hA : A.PosDef) (W : Matrix I J ℝ) :
    coarseProjector A W * coarseProjector A W = coarseProjector A W := by
  classical
  ext i j
  have h := congrFun (hA.ritzProjection_idempotent W (A *ᵥ Pi.single j 1)) i
  rwa [← coarseProjector_mulVec_eq_ritzProjection, ← coarseProjector_mulVec_eq_ritzProjection,
    Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h

/-- Exact coarse-space reproduction `coarseProjector A W * W = W` for `A.PosDef`. -/
theorem coarseProjector_mul_prolongation {A : Matrix I I ℝ} (hA : A.PosDef) (W : Matrix I J ℝ) :
    coarseProjector A W * W = W := by
  classical
  ext i k
  have hcol : coarseProjector A W *ᵥ (W *ᵥ Pi.single k 1) = W *ᵥ Pi.single k 1 := by
    rw [coarseProjector_mulVec_eq_ritzProjection]
    exact (hA.mulVec_eq_ritzProjection_of_normal_eq W (A *ᵥ (W *ᵥ Pi.single k 1))
      (Pi.single k 1) (by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc])).symm
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hcol
  exact congrFun hcol i

/-- `A`-self-adjointness `(coarseProjector A W)ᵀ * A = A * coarseProjector A W` for `A.IsSymm`. -/
theorem transpose_coarseProjector_mul {A : Matrix I I ℝ} (hA : A.IsSymm) (W : Matrix I J ℝ) :
    (coarseProjector A W)ᵀ * A = A * coarseProjector A W := by
  have hWAW_symm : (Wᵀ * A * W).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
  have hpinv_symm : ((Wᵀ * A * W).pinv)ᵀ = (Wᵀ * A * W).pinv := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.pinv_conjTranspose, hWAW_symm.eq]
  rw [coarseProjector_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hA.eq, hpinv_symm]
  simp only [Matrix.mul_assoc]

end CoarseProjectorFintype

section TwoLevelOperators

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- `A`-self-adjointness of `1 - coarseProjector A W` for symmetric `A`. -/
theorem transpose_one_sub_coarseProjector_mul {A : Matrix I I ℝ} (hA : A.IsSymm)
    (W : Matrix I J ℝ) :
    (1 - coarseProjector A W)ᵀ * A = A * (1 - coarseProjector A W) := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul,
    transpose_coarseProjector_mul hA W, Matrix.mul_sub, Matrix.mul_one]

/-- Idempotence of `1 - coarseProjector A W` for symmetric positive definite `A`. -/
theorem one_sub_coarseProjector_mul_self {A : Matrix I I ℝ} (hA : A.PosDef) (W : Matrix I J ℝ) :
    (1 - coarseProjector A W) * (1 - coarseProjector A W) = 1 - coarseProjector A W := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, coarseProjector_mul_self hA W, sub_self, sub_zero]

/-- Galerkin orthogonality `Wᵀ * A * (1 - coarseProjector A W) = 0` for `A.PosDef`. -/
theorem transpose_mul_mul_one_sub_coarseProjector {A : Matrix I I ℝ} (hA : A.PosDef)
    (W : Matrix I J ℝ) :
    Wᵀ * A * (1 - coarseProjector A W) = 0 := by
  ext k j
  have h := congrFun (hA.transpose_mulVec_sub_ritzProjection W (A *ᵥ Pi.single j 1)) k
  have hvec : (Wᵀ * A * (1 - coarseProjector A W)) *ᵥ Pi.single j 1 =
      Wᵀ *ᵥ (A *ᵥ Pi.single j 1 - A *ᵥ Matrix.ritzProjection A W (A *ᵥ Pi.single j 1)) := by
    rw [Matrix.mul_assoc Wᵀ A, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_sub, coarseProjector_mulVec_eq_ritzProjection]
  have hlhs : ((Wᵀ * A * (1 - coarseProjector A W)) *ᵥ Pi.single j 1) k = 0 := by rw [hvec, h]; rfl
  rwa [Matrix.mulVec_single_one] at hlhs

/-- Nonsymmetric two-level error operator `(1 - coarseProjector A W) * (1 - R * A)`. -/
noncomputable def twoLevelErrorOp (A R : Matrix I I ℝ) (W : Matrix I J ℝ) : Matrix I I ℝ :=
  (1 - coarseProjector A W) * (1 - R * A)

/-- Definitional expansion of `twoLevelErrorOp`. -/
theorem twoLevelErrorOp_def (A R : Matrix I I ℝ) (W : Matrix I J ℝ) :
    twoLevelErrorOp A R W = (1 - coarseProjector A W) * (1 - R * A) := by rfl

/-- Inverse action `R̄ + (1 - Rᵀ * A) * W * (Wᵀ * A * W).pinv * Wᵀ * (1 - A * R)` of the
symmetrized three-step two-level preconditioner. -/
noncomputable def twoLevelPrecondInv (A R : Matrix I I ℝ) (W : Matrix I J ℝ) : Matrix I I ℝ :=
  symmetrizedSmoother A R + (1 - Rᵀ * A) * W * (Wᵀ * A * W).pinv * Wᵀ * (1 - A * R)

/-- Definitional expansion of `twoLevelPrecondInv`. -/
theorem twoLevelPrecondInv_def (A R : Matrix I I ℝ) (W : Matrix I J ℝ) :
    twoLevelPrecondInv A R W =
      symmetrizedSmoother A R + (1 - Rᵀ * A) * W * (Wᵀ * A * W).pinv * Wᵀ * (1 - A * R) := by rfl

/-- The symmetrized two-level preconditioner `P_TL = (twoLevelPrecondInv A R W)⁻¹`. -/
noncomputable def twoLevelPrecond (A R : Matrix I I ℝ) (W : Matrix I J ℝ) : Matrix I I ℝ :=
  (twoLevelPrecondInv A R W)⁻¹

/-- Definitional expansion of `twoLevelPrecond`. -/
theorem twoLevelPrecond_def (A R : Matrix I I ℝ) (W : Matrix I J ℝ) :
    twoLevelPrecond A R W = (twoLevelPrecondInv A R W)⁻¹ := by rfl

/-- Symmetrized three-step two-level error operator `1 - twoLevelPrecondInv A R W * A`. -/
noncomputable def twoLevelSymmErrorOp (A R : Matrix I I ℝ) (W : Matrix I J ℝ) : Matrix I I ℝ :=
  1 - twoLevelPrecondInv A R W * A

/-- Definitional expansion of `twoLevelSymmErrorOp`. -/
theorem twoLevelSymmErrorOp_def (A R : Matrix I I ℝ) (W : Matrix I J ℝ) :
    twoLevelSymmErrorOp A R W = 1 - twoLevelPrecondInv A R W * A := by rfl

/-- Exact factorization
`twoLevelSymmErrorOp A R W = (1 - Rᵀ * A) * (1 - coarseProjector A W) * (1 - R * A)`. -/
theorem twoLevelSymmErrorOp_eq (A R : Matrix I I ℝ) (W : Matrix I J ℝ) :
    twoLevelSymmErrorOp A R W = (1 - Rᵀ * A) * (1 - coarseProjector A W) * (1 - R * A) := by
  let Q : Matrix I I ℝ := W * (Wᵀ * A * W).pinv * Wᵀ
  have hterm : (1 - Rᵀ * A) * W * (Wᵀ * A * W).pinv * Wᵀ * (1 - A * R) * A =
      (1 - Rᵀ * A) * (Q * A) * (1 - R * A) := by
    simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [twoLevelSymmErrorOp_def, twoLevelPrecondInv_def, Matrix.add_mul, hterm,
    show coarseProjector A W = Q * A by simp only [coarseProjector_def, Q, Matrix.mul_assoc],
    symmetrizedSmoother_def]
  noncomm_ring

/-- `A`-adjoint formula
`aAdjoint A (twoLevelErrorOp A R W) = (1 - Rᵀ * A) * (1 - coarseProjector A W)`. -/
theorem aAdjoint_twoLevelErrorOp {A : Matrix I I ℝ} (hA : A.PosDef) (R : Matrix I I ℝ)
    (W : Matrix I J ℝ) :
    aAdjoint A (twoLevelErrorOp A R W) = (1 - Rᵀ * A) * (1 - coarseProjector A W) := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have h1 : (1 - R * A)ᵀ * A = A * (1 - Rᵀ * A) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      hA.isHermitian.isSymm.eq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_assoc]
  calc aAdjoint A (twoLevelErrorOp A R W)
      = A⁻¹ * ((1 - R * A)ᵀ * ((1 - coarseProjector A W)ᵀ * A)) := by
          rw [aAdjoint_def, twoLevelErrorOp_def, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (A⁻¹ * A) * (1 - Rᵀ * A) * (1 - coarseProjector A W) := by
          rw [transpose_one_sub_coarseProjector_mul hA.isHermitian.isSymm W,
            ← Matrix.mul_assoc (1 - R * A)ᵀ A, h1]; simp only [Matrix.mul_assoc]
    _ = (1 - Rᵀ * A) * (1 - coarseProjector A W) := by
          rw [Matrix.nonsing_inv_mul A hdetA, Matrix.one_mul]

/-- Exact `A`-energy norm identity
`energyOpNorm A (twoLevelSymmErrorOp A R W) = energyOpNorm A (twoLevelErrorOp A R W) ^ 2`. -/
theorem energyOpNorm_twoLevelSymmErrorOp {A : Matrix I I ℝ} (hA : A.PosDef) (R : Matrix I I ℝ)
    (W : Matrix I J ℝ) :
    energyOpNorm A (twoLevelSymmErrorOp A R W) = energyOpNorm A (twoLevelErrorOp A R W) ^ 2 := by
  have hfact : twoLevelSymmErrorOp A R W =
      aAdjoint A (twoLevelErrorOp A R W) * twoLevelErrorOp A R W := by
    rw [aAdjoint_twoLevelErrorOp hA R W, twoLevelErrorOp_def, twoLevelSymmErrorOp_eq A R W]
    calc (1 - Rᵀ * A) * (1 - coarseProjector A W) * (1 - R * A)
        = (1 - Rᵀ * A) * ((1 - coarseProjector A W) * (1 - coarseProjector A W)) *
            (1 - R * A) := by rw [one_sub_coarseProjector_mul_self hA W]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hfact, energyOpNorm_aAdjoint_mul_self hA]

/-- Positive definiteness of `twoLevelPrecondInv A R W` when `A` and `R̄` are `PosDef`. -/
theorem posDef_twoLevelPrecondInv {A R : Matrix I I ℝ} (hA : A.PosDef)
    (hR : (symmetrizedSmoother A R).PosDef) (W : Matrix I J ℝ) :
    (twoLevelPrecondInv A R W).PosDef := by
  have hWAW_psd : (Wᵀ * A * W).PosSemidef :=
    Matrix.conjTranspose_eq_transpose_of_trivial W ▸ hA.posSemidef.conjTranspose_mul_mul_same W
  have hpinv_psd : (Wᵀ * A * W).pinv.PosSemidef := by
    have heq : (Wᵀ * A * W).pinv = ((Wᵀ * A * W).pinv)ᴴ * (Wᵀ * A * W) * (Wᵀ * A * W).pinv := by
      rw [← Matrix.pinv_conjTranspose, hWAW_psd.isHermitian.eq]
      exact (Matrix.isMoorePenroseInverse_pinv (Wᵀ * A * W)).2.1.symm
    rw [heq]; exact hWAW_psd.conjTranspose_mul_mul_same _
  have hterm_psd : ((1 - Rᵀ * A) * W * (Wᵀ * A * W).pinv * Wᵀ * (1 - A * R)).PosSemidef := by
    have heq : (1 - Rᵀ * A) * W * (Wᵀ * A * W).pinv * Wᵀ * (1 - A * R) =
        (Wᵀ * (1 - A * R))ᴴ * (Wᵀ * A * W).pinv * (Wᵀ * (1 - A * R)) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_mul, hA.isHermitian.isSymm.eq]; simp only [Matrix.mul_assoc]
    rw [heq]; exact hpinv_psd.conjTranspose_mul_mul_same _
  rw [twoLevelPrecondInv_def]; exact hR.add_posSemidef hterm_psd

/-- Positive definiteness of `twoLevelPrecond A R W` when `A` and `R̄` are `PosDef`. -/
theorem posDef_twoLevelPrecond {A R : Matrix I I ℝ} (hA : A.PosDef)
    (hR : (symmetrizedSmoother A R).PosDef) (W : Matrix I J ℝ) :
    (twoLevelPrecond A R W).PosDef := by
  exact twoLevelPrecond_def A R W ▸ (posDef_twoLevelPrecondInv hA hR W).inv

/-- Inverse cancellation `(twoLevelPrecond A R W)⁻¹ = twoLevelPrecondInv A R W`. -/
theorem inv_twoLevelPrecond {A R : Matrix I I ℝ} (hA : A.PosDef)
    (hR : (symmetrizedSmoother A R).PosDef) (W : Matrix I J ℝ) :
    (twoLevelPrecond A R W)⁻¹ = twoLevelPrecondInv A R W := by
  rw [twoLevelPrecond_def, Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_twoLevelPrecondInv hA hR W).isUnit)]

/-- `twoLevelPrecondInv A R W * A` is nonexpansive in `energyQuad A`. -/
theorem energyQuad_twoLevelPrecondInv_mul_le {A R : Matrix I I ℝ} (hA : A.PosDef)
    (hR : (symmetrizedSmoother A R).PosDef) (W : Matrix I J ℝ) (x : I → ℝ) :
    Matrix.energyQuad A ((twoLevelPrecondInv A R W * A) *ᵥ x) ≤ Matrix.energyQuad A x := by
  by_cases hI : Nonempty I
  · have hE_psd : (A * twoLevelSymmErrorOp A R W).PosSemidef := by
      have h1 : (1 - R * A)ᵀ * A = A * (1 - Rᵀ * A) := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
          hA.isHermitian.isSymm.eq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
          Matrix.mul_one, Matrix.mul_assoc]
      have heq : A * twoLevelSymmErrorOp A R W =
          (twoLevelErrorOp A R W)ᴴ * A * twoLevelErrorOp A R W := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, twoLevelErrorOp_def,
          Matrix.transpose_mul, twoLevelSymmErrorOp_eq A R W]
        calc A * ((1 - Rᵀ * A) * (1 - coarseProjector A W) * (1 - R * A))
            = (A * (1 - Rᵀ * A)) *
                ((1 - coarseProjector A W) * (1 - coarseProjector A W)) * (1 - R * A) := by
                  rw [one_sub_coarseProjector_mul_self hA W]; simp only [Matrix.mul_assoc]
          _ = (1 - R * A)ᵀ * (A * (1 - coarseProjector A W)) *
                ((1 - coarseProjector A W) * (1 - R * A)) := by
                  rw [← h1]; simp only [Matrix.mul_assoc]
          _ = (1 - R * A)ᵀ * (1 - coarseProjector A W)ᵀ * A *
                ((1 - coarseProjector A W) * (1 - R * A)) := by
                  rw [← transpose_one_sub_coarseProjector_mul hA.isHermitian.isSymm W]
                  simp only [Matrix.mul_assoc]
      rw [heq]; exact hA.posSemidef.conjTranspose_mul_mul_same _
    let P := twoLevelPrecond A R W
    have hP : P.PosDef := posDef_twoLevelPrecond hA hR W
    have hPinv : P⁻¹ = twoLevelPrecondInv A R W := inv_twoLevelPrecond hA hR W
    have h1_sub_M : 1 - symmPrecondMatrix A P =
        ((CFC.sqrt A)⁻¹)ᴴ * (A * twoLevelSymmErrorOp A R W) * (CFC.sqrt A)⁻¹ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_inv_sqrt A).eq,
        twoLevelSymmErrorOp_def, ← hPinv, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub,
        Matrix.sub_mul, symmPrecondMatrix_def, inv_sqrt_mul_eq_sqrt hA,
        Matrix.mul_nonsing_inv _ (isUnit_det_sqrt_of_posDef hA)]
      have h2 : (CFC.sqrt A)⁻¹ * (A * (P⁻¹ * A)) * (CFC.sqrt A)⁻¹ =
          CFC.sqrt A * P⁻¹ * CFC.sqrt A := by
        calc (CFC.sqrt A)⁻¹ * (A * (P⁻¹ * A)) * (CFC.sqrt A)⁻¹
            = ((CFC.sqrt A)⁻¹ * A) * P⁻¹ * (A * (CFC.sqrt A)⁻¹) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [inv_sqrt_mul_eq_sqrt hA, mul_inv_sqrt_eq_sqrt hA]
      rw [h2]
    have h1_sub_psd : (1 - symmPrecondMatrix A P).PosSemidef :=
      h1_sub_M ▸ hE_psd.conjTranspose_mul_mul_same _
    let hM := posDef_symmPrecondMatrix hA hP
    let hS := hM.isHermitian.isSymm
    have hmax_le_one : hS.maxEigenvalue ≤ 1 :=
      hS.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
        have hnn : 0 ≤ c ⬝ᵥ ((1 - symmPrecondMatrix A P) *ᵥ c) := by
          simpa only [star_trivial] using h1_sub_psd.dotProduct_mulVec_nonneg c
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hnn; rw [one_mul]; linarith
    have hnorm_le_one : energyOpNorm A (P⁻¹ * A) ≤ 1 := by
      rw [energyOpNorm_def, sqrt_mul_inv_mul_mul_inv_sqrt hA P, l2_opNorm_eq_max_abs_eigenvalues hS,
        abs_of_pos hM.isSymm_minEigenvalue_pos, abs_of_pos hM.maxEigenvalue_pos,
        max_eq_right hS.minEigenvalue_le_maxEigenvalue]; exact hmax_le_one
    rw [← hPinv]
    simpa only [one_pow, one_mul] using
      (energyOpNorm_le_iff_forall_energyQuad hA zero_le_one).mp hnorm_le_one x
  · rw [not_nonempty_iff] at hI
    rw [Subsingleton.elim ((twoLevelPrecondInv A R W * A) *ᵥ x) 0, Subsingleton.elim x 0]

end TwoLevelOperators

/-! ### 2. Smoother Spectral Constant and Xu–Zikatanov Two-Level Convergence -/

section SmootherSpectralConst

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Positive definiteness of
`(CFC.sqrt S)⁻¹ * (dualSymmetrizedSmoother A R)⁻¹ * (CFC.sqrt S)⁻¹`. -/
theorem posDef_inv_sqrt_mul_inv_dual_mul_inv_sqrt {A S R : Matrix I I ℝ}
    (hA : A.PosDef) (hS : S.PosDef) (hR : (symmetrizedSmoother A R).PosDef) :
    ((CFC.sqrt S)⁻¹ * (dualSymmetrizedSmoother A R)⁻¹ * (CFC.sqrt S)⁻¹).PosDef := by
  have hRtilde := (posDef_symmetrizedSmoother_iff_dualSymmetrizedSmoother hA R).mp hR
  rw [show (CFC.sqrt S)⁻¹ * (dualSymmetrizedSmoother A R)⁻¹ * (CFC.sqrt S)⁻¹ =
    ((CFC.sqrt S)⁻¹)ᴴ * (dualSymmetrizedSmoother A R)⁻¹ * (CFC.sqrt S)⁻¹ by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_inv_sqrt S).eq]]
  exact hRtilde.inv.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_iff_isUnit.mpr
      (Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_sqrt_of_posDef hS)))

/-- Smoother spectral comparison constant `C = λ_max(S^{-1/2} R̃^{-1} S^{-1/2})`. -/
noncomputable def smootherSpectralConst (A S R : Matrix I I ℝ) (hA : A.PosDef) (hS : S.PosDef)
    (hR : (symmetrizedSmoother A R).PosDef) : ℝ :=
  (posDef_inv_sqrt_mul_inv_dual_mul_inv_sqrt hA hS hR).isHermitian.isSymm.maxEigenvalue

/-- Definitional expansion of `smootherSpectralConst`. -/
theorem smootherSpectralConst_def (A S R : Matrix I I ℝ) (hA : A.PosDef) (hS : S.PosDef)
    (hR : (symmetrizedSmoother A R).PosDef) :
    smootherSpectralConst A S R hA hS hR =
      (posDef_inv_sqrt_mul_inv_dual_mul_inv_sqrt hA hS hR).isHermitian.isSymm.maxEigenvalue := by
  rfl

/-- Strict positivity of `smootherSpectralConst` on `[Nonempty I]`. -/
theorem smootherSpectralConst_pos [Nonempty I] (A S R : Matrix I I ℝ) (hA : A.PosDef)
    (hS : S.PosDef) (hR : (symmetrizedSmoother A R).PosDef) :
    0 < smootherSpectralConst A S R hA hS hR :=
  (posDef_inv_sqrt_mul_inv_dual_mul_inv_sqrt hA hS hR).maxEigenvalue_pos

/-- Spectral quadratic form bound
`energyQuad (dualSymmetrizedSmoother A R)⁻¹ x ≤ C * energyQuad S x`. -/
theorem energyQuad_inv_dualSymmetrizedSmoother_le (A S R : Matrix I I ℝ) (hA : A.PosDef)
    (hS : S.PosDef) (hR : (symmetrizedSmoother A R).PosDef) (x : I → ℝ) :
    Matrix.energyQuad (dualSymmetrizedSmoother A R)⁻¹ x ≤
      smootherSpectralConst A S R hA hS hR * Matrix.energyQuad S x := by
  let y : I → ℝ := CFC.sqrt S *ᵥ x
  have hx_eq : (CFC.sqrt S)⁻¹ *ᵥ y = x := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_sqrt_of_posDef hS),
      Matrix.one_mulVec]
  have hy_dot : y ⬝ᵥ y = Matrix.energyQuad S x := by
    have hsymS : (CFC.sqrt S).IsSymm := by
      rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
    calc (CFC.sqrt S *ᵥ x) ⬝ᵥ (CFC.sqrt S *ᵥ x)
        = (CFC.sqrt S *ᵥ x) ᵥ* (CFC.sqrt S)ᵀ ⬝ᵥ x := by
            rw [Matrix.dotProduct_mulVec, hsymS.eq]
      _ = Matrix.energyQuad S x := by
            rw [Matrix.vecMul_transpose, dotProduct_comm, Matrix.mulVec_mulVec,
              CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, Matrix.energyQuad_apply]
  have hleft : y ⬝ᵥ (((CFC.sqrt S)⁻¹ * (dualSymmetrizedSmoother A R)⁻¹ * (CFC.sqrt S)⁻¹) *ᵥ y) =
      Matrix.energyQuad (dualSymmetrizedSmoother A R)⁻¹ x := by
    calc y ⬝ᵥ (((CFC.sqrt S)⁻¹ * (dualSymmetrizedSmoother A R)⁻¹ * (CFC.sqrt S)⁻¹) *ᵥ y)
        = y ⬝ᵥ ((CFC.sqrt S)⁻¹ *ᵥ ((dualSymmetrizedSmoother A R)⁻¹ *ᵥ x)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx_eq]
      _ = Matrix.energyQuad (dualSymmetrizedSmoother A R)⁻¹ x := by
            rw [Matrix.dotProduct_mulVec, ← (isSymm_inv_sqrt S).eq, Matrix.vecMul_transpose, hx_eq,
              Matrix.energyQuad_apply]
  have hray := (posDef_inv_sqrt_mul_inv_dual_mul_inv_sqrt
    hA hS hR).isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul y
  rwa [hleft, hy_dot, ← smootherSpectralConst_def] at hray

/-- Combined energy bound `energyQuad A x ≤ C * energyQuad S x`. -/
theorem energyQuad_le_smootherSpectralConst_mul (A S R : Matrix I I ℝ) (hA : A.PosDef)
    (hS : S.PosDef) (hR : (symmetrizedSmoother A R).PosDef) (x : I → ℝ) :
    Matrix.energyQuad A x ≤ smootherSpectralConst A S R hA hS hR * Matrix.energyQuad S x :=
  (energyQuad_le_inv_dualSymmetrizedSmoother hA hR x).trans
    (energyQuad_inv_dualSymmetrizedSmoother_le A S R hA hS hR x)

end SmootherSpectralConst

section XZIdentity

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- The Xu–Zikatanov coarse approximation constant `K(R̃⁻¹)`, defined as the greatest lower bound
of all `K ≥ 1` such that `∀ v, (⨅ y, energyQuad R̃⁻¹ (v - W *ᵥ y)) ≤ K * energyQuad A v`. -/
noncomputable def xzApproxConst (A R : Matrix I I ℝ) (W : Matrix I J ℝ) : ℝ :=
  sInf {K : ℝ | 1 ≤ K ∧ ∀ v : I → ℝ,
    (⨅ y : J → ℝ, Matrix.energyQuad (dualSymmetrizedSmoother A R)⁻¹ (v - W *ᵥ y)) ≤
      K * Matrix.energyQuad A v}

/-- Definitional expansion of `xzApproxConst`. -/
theorem xzApproxConst_def (A R : Matrix I I ℝ) (W : Matrix I J ℝ) :
    xzApproxConst A R W =
      sInf {K : ℝ | 1 ≤ K ∧ ∀ v : I → ℝ,
        (⨅ y : J → ℝ, Matrix.energyQuad (dualSymmetrizedSmoother A R)⁻¹ (v - W *ᵥ y)) ≤
          K * Matrix.energyQuad A v} := by rfl

omit [DecidableEq I] in
private lemma bddBelow_energyQuad_sub {M : Matrix I I ℝ} (hM : M.PosDef) (v : I → ℝ)
    (W : Matrix I J ℝ) :
    BddBelow (Set.range fun y : J → ℝ ↦ Matrix.energyQuad M (v - W *ᵥ y)) :=
  ⟨0, by rintro _ ⟨y, rfl⟩; exact hM.energyQuad_nonneg _⟩

omit [DecidableEq I] in
private lemma exists_min_energyQuad_sub {M : Matrix I I ℝ} (hM : M.PosDef) (W : Matrix I J ℝ)
    (v : I → ℝ) :
    ∃ y₀ : J → ℝ,
      Matrix.energyQuad M (v - W *ᵥ y₀) = (⨅ y : J → ℝ, Matrix.energyQuad M (v - W *ᵥ y)) ∧
      Wᵀ *ᵥ (M *ᵥ (v - W *ᵥ y₀)) = 0 := by
  let y₀ : J → ℝ := Matrix.ritzCoeff M W (M *ᵥ v)
  have hle_all : ∀ y : J → ℝ,
      Matrix.energyQuad M (v - W *ᵥ y₀) ≤ Matrix.energyQuad M (v - W *ᵥ y) := fun y ↦ by
    simpa only [y₀, ← Matrix.ritzProjection_def] using hM.energyQuad_sub_ritzProjection_le W v y
  refine ⟨y₀, le_antisymm (le_ciInf hle_all) (ciInf_le (bddBelow_energyQuad_sub hM v W) y₀), ?_⟩
  simpa only [y₀, ← Matrix.ritzProjection_def, Matrix.mulVec_sub] using
    hM.transpose_mulVec_sub_ritzProjection W (M *ᵥ v)

omit [DecidableEq I] in
private lemma dotProduct_mulVec_eq_zero_of_transpose_orth {A : Matrix I I ℝ} {W : Matrix I J ℝ}
    {z : I → ℝ} (hz : Wᵀ *ᵥ (A *ᵥ z) = 0) (y : J → ℝ) : (W *ᵥ y) ⬝ᵥ (A *ᵥ z) = 0 := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec y Wᵀ (A *ᵥ z), hz, dotProduct_zero]

omit [DecidableEq I] in
private lemma dotProduct_symm_mulVec_comm {A : Matrix I I ℝ} (hA : A.IsSymm) (x y : I → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← hA.eq, Matrix.vecMul_transpose, hA.eq, dotProduct_comm]

private lemma energyQuad_one_sub_coarseProjector_le {A : Matrix I I ℝ} (hA : A.PosDef)
    (W : Matrix I J ℝ) (w : I → ℝ) :
    Matrix.energyQuad A ((1 - coarseProjector A W) *ᵥ w) ≤ Matrix.energyQuad A w := by
  simpa only [Matrix.sub_mulVec, Matrix.one_mulVec, coarseProjector_mulVec_eq_ritzProjection]
    using hA.energyQuad_sub_ritzProjection_le_self W w

private lemma energyQuad_one_sub_transpose_mul_defect {A R : Matrix I I ℝ} (hA : A.IsSymm)
    (z : I → ℝ) :
    Matrix.energyQuad A ((1 - Rᵀ * A) *ᵥ z) =
      Matrix.energyQuad A z - Matrix.energyQuad (dualSymmetrizedSmoother A R) (A *ᵥ z) := by
  calc ((1 - Rᵀ * A) *ᵥ z) ⬝ᵥ (A *ᵥ ((1 - Rᵀ * A) *ᵥ z))
      = (z ᵥ* (1 - Rᵀ * A)ᵀ) ⬝ᵥ (A *ᵥ ((1 - Rᵀ * A) *ᵥ z)) := by rw [Matrix.vecMul_transpose]
    _ = z ⬝ᵥ ((A - A * dualSymmetrizedSmoother A R * A) *ᵥ z) := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            transpose_one_sub_transpose_mul_mul_self hA R]
    _ = Matrix.energyQuad A z - Matrix.energyQuad (dualSymmetrizedSmoother A R) (A *ᵥ z) := by
          rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.energyQuad_apply, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, dotProduct_symm_mulVec_comm hA, dotProduct_comm,
            ← Matrix.energyQuad_apply]

/-- Forward Xu–Zikatanov inequality: if `1 ≤ K` and
`∀ v, (⨅ y, energyQuad R̃⁻¹ (v - W *ᵥ y)) ≤ K * energyQuad A v`, then
`energyOpNorm A (twoLevelErrorOp A R W) ^ 2 ≤ 1 - 1 / K`. -/
theorem energyOpNorm_sq_twoLevelErrorOp_le_of_forall_ciInf [Nonempty I] {A R : Matrix I I ℝ}
    (hA : A.PosDef) (hR : (symmetrizedSmoother A R).PosDef) (W : Matrix I J ℝ) {K : ℝ}
    (hK1 : 1 ≤ K) (hKv : ∀ v : I → ℝ,
      (⨅ y : J → ℝ, Matrix.energyQuad (dualSymmetrizedSmoother A R)⁻¹ (v - W *ᵥ y)) ≤
        K * Matrix.energyQuad A v) :
    energyOpNorm A (twoLevelErrorOp A R W) ^ 2 ≤ 1 - 1 / K := by
  let Rtilde := dualSymmetrizedSmoother A R
  have hRtilde := (posDef_symmetrizedSmoother_iff_dualSymmetrizedSmoother hA R).mp hR
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  rw [← energyOpNorm_aAdjoint hA, energyOpNorm_sq_le_iff_forall_energyQuad hA]
  intro w; rw [aAdjoint_twoLevelErrorOp hA R W, ← Matrix.mulVec_mulVec]
  let z : I → ℝ := (1 - coarseProjector A W) *ᵥ w
  change Matrix.energyQuad A ((1 - Rᵀ * A) *ᵥ z) ≤ (1 - 1 / K) * Matrix.energyQuad A w
  have hz_le_w := energyQuad_one_sub_coarseProjector_le hA W w
  by_cases hz0 : z = 0
  · rw [hz0, Matrix.mulVec_zero, Matrix.energyQuad_zero]
    exact mul_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hK1 hK_pos.le)) (hA.energyQuad_nonneg w)
  obtain ⟨y₀, hy₀_eq, -⟩ := exists_min_energyQuad_sub hRtilde.inv W z
  have hz_orth : Wᵀ *ᵥ (A *ᵥ z) = 0 := by
    have h := congrArg (· *ᵥ w) (transpose_mul_mul_one_sub_coarseProjector hA W)
    simpa only [z, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.zero_mulVec] using h
  have hpair : Matrix.energyQuad A z = (z - W *ᵥ y₀) ⬝ᵥ (A *ᵥ z) := by
    rw [Matrix.energyQuad_apply, sub_dotProduct,
      dotProduct_mulVec_eq_zero_of_transpose_orth hz_orth y₀, sub_zero]
  have hcs := pow_le_pow_left₀ (abs_nonneg _)
    (PaperLib.Matrix.PosDef.abs_dotProduct_le_weightedNorm_inv_mul_weightedNorm hRtilde
      (z - W *ᵥ y₀) (A *ᵥ z)) 2
  rw [sq_abs, mul_pow, Matrix.weightedNorm_sq_of_posSemidef hRtilde.inv.posSemidef,
    Matrix.weightedNorm_sq_of_posSemidef hRtilde.posSemidef,
    Matrix.inner_toEuclideanLin_eq_dotProduct, Matrix.inner_toEuclideanLin_eq_dotProduct] at hcs
  have hcs_sq : Matrix.energyQuad A z ^ 2 ≤
      Matrix.energyQuad Rtilde⁻¹ (z - W *ᵥ y₀) * Matrix.energyQuad Rtilde (A *ᵥ z) := by
    simpa only [WithLp.ofLp_toLp, ← hpair, ← Matrix.energyQuad_apply] using hcs
  have hsq_le := hcs_sq.trans (mul_le_mul_of_nonneg_right (hy₀_eq.trans_le (hKv z))
    (hRtilde.energyQuad_nonneg _))
  have hRtilde_ge : (1 / K) * Matrix.energyQuad A z ≤ Matrix.energyQuad Rtilde (A *ᵥ z) := by
    rw [one_div, inv_mul_le_iff₀ hK_pos]
    exact le_of_mul_le_mul_right (by linarith) (hA.energyQuad_pos hz0)
  have h1_sub_nn : 0 ≤ 1 - 1 / K := sub_nonneg.mpr (div_le_one_of_le₀ hK1 hK_pos.le)
  calc Matrix.energyQuad A ((1 - Rᵀ * A) *ᵥ z)
      = Matrix.energyQuad A z - Matrix.energyQuad Rtilde (A *ᵥ z) :=
          energyQuad_one_sub_transpose_mul_defect hA.isHermitian.isSymm z
    _ ≤ (1 - 1 / K) * Matrix.energyQuad A z := by linarith
    _ ≤ (1 - 1 / K) * Matrix.energyQuad A w := mul_le_mul_of_nonneg_left hz_le_w h1_sub_nn

/-- Converse Xu–Zikatanov inequality: `energyOpNorm A (twoLevelErrorOp A R W) < 1` and
`K₀ = (1 - energyOpNorm A (twoLevelErrorOp A R W) ^ 2)⁻¹` satisfies `1 ≤ K₀` and bounds the
`R̃⁻¹`-coarse approximation ratio. -/
theorem energyOpNorm_twoLevelErrorOp_lt_one_and_ciInf_le [Nonempty I] {A R : Matrix I I ℝ}
    (hA : A.PosDef) (hR : (symmetrizedSmoother A R).PosDef) (W : Matrix I J ℝ) :
    energyOpNorm A (twoLevelErrorOp A R W) < 1 ∧
      let K₀ := (1 - energyOpNorm A (twoLevelErrorOp A R W) ^ 2)⁻¹
      1 ≤ K₀ ∧ ∀ v : I → ℝ,
        (⨅ y : J → ℝ, Matrix.energyQuad (dualSymmetrizedSmoother A R)⁻¹ (v - W *ᵥ y)) ≤
          K₀ * Matrix.energyQuad A v := by
  have hproj_le_one : energyOpNorm A (1 - coarseProjector A W) ≤ 1 :=
    (energyOpNorm_le_iff_forall_energyQuad hA zero_le_one).mpr fun w ↦ by
      simpa only [one_pow, one_mul] using energyQuad_one_sub_coarseProjector_le hA W w
  have hsm_lt_one := (posDef_symmetrizedSmoother_iff_energyOpNorm_lt_one hA R).mp hR
  have hE_lt_one : energyOpNorm A (twoLevelErrorOp A R W) < 1 := by
    calc energyOpNorm A (twoLevelErrorOp A R W)
        ≤ energyOpNorm A (1 - coarseProjector A W) * energyOpNorm A (1 - R * A) := by
          rw [twoLevelErrorOp_def]; exact energyOpNorm_mul_le hA _ _
      _ < 1 := by
          linarith [mul_le_mul_of_nonneg_right hproj_le_one (energyOpNorm_nonneg A (1 - R * A))]
  let δ := energyOpNorm A (twoLevelErrorOp A R W)
  have h1_sub_pos : 0 < 1 - δ ^ 2 := by
    have := energyOpNorm_nonneg A (twoLevelErrorOp A R W); nlinarith
  let K₀ := (1 - δ ^ 2)⁻¹
  have hK₀_ge : 1 ≤ K₀ := by
    rw [show (1 : ℝ) = 1⁻¹ by norm_num]; exact inv_anti₀ h1_sub_pos (by nlinarith [sq_nonneg δ])
  refine ⟨hE_lt_one, hK₀_ge, fun v ↦ ?_⟩
  let Rtilde := dualSymmetrizedSmoother A R
  have hRtilde := (posDef_symmetrizedSmoother_iff_dualSymmetrizedSmoother hA R).mp hR
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  let y_p : J → ℝ := (Wᵀ * A * W).pinv *ᵥ (Wᵀ *ᵥ (A *ᵥ v))
  let z : I → ℝ := (1 - coarseProjector A W) *ᵥ v
  obtain ⟨y₀, -, hy₀_orth⟩ := exists_min_energyQuad_sub hRtilde.inv W z
  have hinf_le : (⨅ y : J → ℝ, Matrix.energyQuad Rtilde⁻¹ (v - W *ᵥ y)) ≤
      Matrix.energyQuad Rtilde⁻¹ (z - W *ᵥ y₀) := by
    have hv_decomp : v - W *ᵥ (y_p + y₀) = z - W *ᵥ y₀ := by
      simp only [z, y_p, coarseProjector_def, Matrix.mulVec_add, ← sub_sub, Matrix.sub_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [← hv_decomp]; exact ciInf_le (bddBelow_energyQuad_sub hRtilde.inv v W) (y_p + y₀)
  let e : I → ℝ := z - W *ᵥ y₀
  by_cases he0 : e = 0
  · refine hinf_le.trans ?_; change Matrix.energyQuad Rtilde⁻¹ e ≤ K₀ * Matrix.energyQuad A v
    rw [he0, Matrix.energyQuad_zero]; exact mul_nonneg (by linarith) (hA.energyQuad_nonneg v)
  let w : I → ℝ := A⁻¹ *ᵥ (Rtilde⁻¹ *ᵥ e)
  have hAw : A *ᵥ w = Rtilde⁻¹ *ᵥ e := by
    change A *ᵥ (A⁻¹ *ᵥ (Rtilde⁻¹ *ᵥ e)) = Rtilde⁻¹ *ᵥ e
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdetA, Matrix.one_mulVec]
  have hw_orth : Wᵀ *ᵥ (A *ᵥ w) = 0 := hAw ▸ hy₀_orth
  have h1proj_w : (1 - coarseProjector A W) *ᵥ w = w := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, coarseProjector_def, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hw_orth, Matrix.mulVec_zero, sub_zero]
  have hadj_le : Matrix.energyQuad A ((1 - Rᵀ * A) *ᵥ w) ≤ δ ^ 2 * Matrix.energyQuad A w := by
    have hq := energyQuad_mulVec_le_energyOpNorm_sq hA (aAdjoint A (twoLevelErrorOp A R W)) w
    rwa [energyOpNorm_aAdjoint hA, aAdjoint_twoLevelErrorOp hA R W, ← Matrix.mulVec_mulVec,
      h1proj_w] at hq
  have hRt_Aw : Matrix.energyQuad Rtilde (A *ᵥ w) = Matrix.energyQuad Rtilde⁻¹ e := by
    rw [hAw, Matrix.energyQuad_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Rtilde ((Matrix.isUnit_iff_isUnit_det Rtilde).mp hRtilde.isUnit),
      Matrix.one_mulVec, dotProduct_comm, Matrix.energyQuad_apply]
  have hw_le_K0 : (1 - δ ^ 2) * Matrix.energyQuad A w ≤ Matrix.energyQuad Rtilde⁻¹ e := by
    linarith [hadj_le, energyQuad_one_sub_transpose_mul_defect (R := R) hA.isHermitian.isSymm w,
      hRt_Aw]
  have he_pair : Matrix.energyQuad Rtilde⁻¹ e = z ⬝ᵥ (A *ᵥ w) := by
    rw [Matrix.energyQuad_apply, ← hAw, show e = z - W *ᵥ y₀ from rfl, sub_dotProduct,
      dotProduct_mulVec_eq_zero_of_transpose_orth hw_orth y₀, sub_zero]
  have hcs_A : (z ⬝ᵥ (A *ᵥ w)) ^ 2 ≤ Matrix.energyQuad A z * Matrix.energyQuad A w := by
    have hinner : z ⬝ᵥ (A *ᵥ w) =
        ⟪(CFC.sqrt A).toEuclideanLin (WithLp.toLp 2 z),
          (CFC.sqrt A).toEuclideanLin (WithLp.toLp 2 w)⟫_ℝ := by
      have hsymA : (CFC.sqrt A).IsSymm := by
        rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change z ⬝ᵥ (A *ᵥ w) = (CFC.sqrt A *ᵥ w) ⬝ᵥ (CFC.sqrt A *ᵥ z); symm
      calc (CFC.sqrt A *ᵥ w) ⬝ᵥ (CFC.sqrt A *ᵥ z)
          = ((CFC.sqrt A *ᵥ w) ᵥ* (CFC.sqrt A)ᵀ) ⬝ᵥ z := by
              rw [Matrix.dotProduct_mulVec, hsymA.eq]
        _ = z ⬝ᵥ (A *ᵥ w) := by
              rw [Matrix.vecMul_transpose, dotProduct_comm, Matrix.mulVec_mulVec,
                CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
    have hcs_eucl := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm ((CFC.sqrt A).toEuclideanLin (WithLp.toLp 2 z))
        ((CFC.sqrt A).toEuclideanLin (WithLp.toLp 2 w))) 2
    rwa [sq_abs, mul_pow, ← hinner, ← energyQuad_eq_norm_sqrt_sq hA z,
      ← energyQuad_eq_norm_sqrt_sq hA w] at hcs_eucl
  have hchain : (1 - δ ^ 2) * Matrix.energyQuad Rtilde⁻¹ e ^ 2 ≤
      Matrix.energyQuad A z * Matrix.energyQuad Rtilde⁻¹ e :=
    (mul_le_mul_of_nonneg_left (he_pair ▸ hcs_A) h1_sub_pos.le).trans
      ((by ring : (1 - δ ^ 2) * (Matrix.energyQuad A z * Matrix.energyQuad A w) =
        Matrix.energyQuad A z * ((1 - δ ^ 2) * Matrix.energyQuad A w)).trans_le
        (mul_le_mul_of_nonneg_left hw_le_K0 (hA.energyQuad_nonneg z)))
  have he_le_z : (1 - δ ^ 2) * Matrix.energyQuad Rtilde⁻¹ e ≤ Matrix.energyQuad A z :=
    le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using hchain)
      (hRtilde.inv.energyQuad_pos he0)
  exact hinf_le.trans ((le_inv_mul_iff₀ h1_sub_pos).mpr
    (he_le_z.trans (energyQuad_one_sub_coarseProjector_le hA W v)))

/-- **Xu–Zikatanov Exact Two-Level Identity**: for symmetric positive definite `A` and
`symmetrizedSmoother A R` on `[Nonempty I]`, `1 ≤ xzApproxConst A R W` and
`energyOpNorm A (twoLevelErrorOp A R W) ^ 2 = 1 - 1 / xzApproxConst A R W`. -/
theorem energyOpNorm_sq_twoLevelErrorOp_eq_xz [Nonempty I] {A R : Matrix I I ℝ}
    (hA : A.PosDef) (hR : (symmetrizedSmoother A R).PosDef) (W : Matrix I J ℝ) :
    1 ≤ xzApproxConst A R W ∧
      energyOpNorm A (twoLevelErrorOp A R W) ^ 2 = 1 - 1 / xzApproxConst A R W := by
  let S_set : Set ℝ := {K : ℝ | 1 ≤ K ∧ ∀ v : I → ℝ,
    (⨅ y : J → ℝ, Matrix.energyQuad (dualSymmetrizedSmoother A R)⁻¹ (v - W *ᵥ y)) ≤
      K * Matrix.energyQuad A v}
  obtain ⟨hE_lt, hK0_1, hK0_v⟩ := energyOpNorm_twoLevelErrorOp_lt_one_and_ciInf_le hA hR W
  let δ := energyOpNorm A (twoLevelErrorOp A R W)
  let K₀ := (1 - δ ^ 2)⁻¹
  have hK0_mem : K₀ ∈ S_set := ⟨hK0_1, hK0_v⟩
  have h1_le : 1 ≤ xzApproxConst A R W := le_csInf ⟨K₀, hK0_mem⟩ fun K hK ↦ hK.1
  have hxz_le_K0 : xzApproxConst A R W ≤ K₀ := csInf_le ⟨1, fun K hK ↦ hK.1⟩ hK0_mem
  have hK0_le_xz : K₀ ≤ xzApproxConst A R W :=
    le_csInf ⟨K₀, hK0_mem⟩ fun K ⟨hK1, hKv⟩ ↦ by
      have hforw := energyOpNorm_sq_twoLevelErrorOp_le_of_forall_ciInf hA hR W hK1 hKv
      have h1_sub_pos : 0 < 1 - δ ^ 2 := by
        have := energyOpNorm_nonneg A (twoLevelErrorOp A R W); nlinarith
      exact (inv_le_comm₀ (zero_lt_one.trans_le hK1) h1_sub_pos).mp (by rw [← one_div]; linarith)
  refine ⟨h1_le, ?_⟩
  rw [le_antisymm hxz_le_K0 hK0_le_xz]; change δ ^ 2 = 1 - 1 / (1 - δ ^ 2)⁻¹
  rw [one_div, inv_inv, sub_sub_cancel]

/-- **Weighted `S`-Metric Two-Level Convergence Bound**: if `0 < μ ≤ C` with
`C = smootherSpectralConst A S R hA hS hR` and every `v` admits `y` satisfying
`energyQuad S (v - W *ᵥ y) ≤ (1 / μ) * energyQuad A v`, then
`energyOpNorm A (twoLevelErrorOp A R W) ^ 2 ≤ 1 - μ / C` and
`precondCondNumber hA (posDef_twoLevelPrecond hA hR W) ≤ C / μ`. -/
theorem energyOpNorm_sq_twoLevelErrorOp_le_of_approx [Nonempty I] {A S R : Matrix I I ℝ}
    (hA : A.PosDef) (hS : S.PosDef) (hR : (symmetrizedSmoother A R).PosDef)
    (W : Matrix I J ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hμC : μ ≤ smootherSpectralConst A S R hA hS hR)
    (happrox : ∀ v : I → ℝ, ∃ y : J → ℝ,
      Matrix.energyQuad S (v - W *ᵥ y) ≤ (1 / μ) * Matrix.energyQuad A v) :
    let C := smootherSpectralConst A S R hA hS hR
    energyOpNorm A (twoLevelErrorOp A R W) ^ 2 ≤ 1 - μ / C ∧
      precondCondNumber hA (posDef_twoLevelPrecond hA hR W) ≤ C / μ := by
  intro C
  have hC_pos : 0 < C := smootherSpectralConst_pos A S R hA hS hR
  have hKv : ∀ v : I → ℝ,
      (⨅ y : J → ℝ, Matrix.energyQuad (dualSymmetrizedSmoother A R)⁻¹ (v - W *ᵥ y)) ≤
        (C / μ) * Matrix.energyQuad A v := fun v ↦ by
    obtain ⟨y, hy⟩ := happrox v
    have hRtilde := (posDef_symmetrizedSmoother_iff_dualSymmetrizedSmoother hA R).mp hR
    calc (⨅ y' : J → ℝ, Matrix.energyQuad (dualSymmetrizedSmoother A R)⁻¹ (v - W *ᵥ y'))
        ≤ Matrix.energyQuad (dualSymmetrizedSmoother A R)⁻¹ (v - W *ᵥ y) :=
          ciInf_le (bddBelow_energyQuad_sub hRtilde.inv v W) y
      _ ≤ C * Matrix.energyQuad S (v - W *ᵥ y) :=
          energyQuad_inv_dualSymmetrizedSmoother_le A S R hA hS hR (v - W *ᵥ y)
      _ ≤ C * ((1 / μ) * Matrix.energyQuad A v) := mul_le_mul_of_nonneg_left hy hC_pos.le
      _ = (C / μ) * Matrix.energyQuad A v := by ring
  have hforw := energyOpNorm_sq_twoLevelErrorOp_le_of_forall_ciInf hA hR W
    ((one_le_div hμ).mpr hμC) hKv
  rw [one_div_div] at hforw
  refine ⟨hforw, ?_⟩
  have hsymm_err : energyOpNorm A (1 - (twoLevelPrecond A R W)⁻¹ * A) ≤ 1 - μ / C := by
    rwa [inv_twoLevelPrecond hA hR W, ← twoLevelSymmErrorOp_def,
      energyOpNorm_twoLevelSymmErrorOp hA R W]
  have hquad : ∀ x : I → ℝ,
      Matrix.energyQuad A (((twoLevelPrecond A R W)⁻¹ * A) *ᵥ x) ≤ Matrix.energyQuad A x := by
    intro x; rw [inv_twoLevelPrecond hA hR W]; exact energyQuad_twoLevelPrecondInv_mul_le hA hR W x
  have hcond := precondCondNumber_le_one_div_sub_of_energyQuad_le hA
    (posDef_twoLevelPrecond hA hR W) hquad hsymm_err (sub_lt_self 1 (div_pos hμ hC_pos))
  rwa [sub_sub_cancel, one_div_div] at hcond

/-- Whenever `1 - coarseProjector A W ≠ 0`, any `S`-metric coarse approximation constant `μ > 0`
automatically satisfies `μ ≤ smootherSpectralConst A S R hA hS hR`. -/
theorem approx_const_le_smootherSpectralConst_of_ne [Nonempty I] {A S R : Matrix I I ℝ}
    (hA : A.PosDef) (hS : S.PosDef) (hR : (symmetrizedSmoother A R).PosDef)
    {W : Matrix I J ℝ} (hW : 1 - coarseProjector A W ≠ 0) {μ : ℝ} (hμ : 0 < μ)
    (happrox : ∀ v : I → ℝ, ∃ y : J → ℝ,
      Matrix.energyQuad S (v - W *ᵥ y) ≤ (1 / μ) * Matrix.energyQuad A v) :
    μ ≤ smootherSpectralConst A S R hA hS hR := by
  have hex : ∃ w : I → ℝ, (1 - coarseProjector A W) *ᵥ w ≠ 0 := by
    by_contra! hall; apply hW; ext i j
    have hj := congrFun (hall (Pi.single j 1)) i; rwa [Matrix.mulVec_single_one] at hj
  obtain ⟨w, hw⟩ := hex
  let z := (1 - coarseProjector A W) *ᵥ w
  obtain ⟨y, hy⟩ := happrox z
  have hz_orth : Wᵀ *ᵥ (A *ᵥ z) = 0 := by
    have h := congrArg (· *ᵥ w) (transpose_mul_mul_one_sub_coarseProjector hA W)
    simpa only [z, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.zero_mulVec] using h
  have hWy_orth2 := dotProduct_mulVec_eq_zero_of_transpose_orth hz_orth y
  have hpyth : Matrix.energyQuad A z ≤ Matrix.energyQuad A (z - W *ᵥ y) := by
    have hexp : Matrix.energyQuad A (z - W *ᵥ y) =
        Matrix.energyQuad A z + Matrix.energyQuad A (W *ᵥ y) := by
      rw [Matrix.energyQuad_apply, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
        dotProduct_sub, dotProduct_symm_mulVec_comm hA.isHermitian.isSymm z (W *ᵥ y), hWy_orth2,
        sub_zero, zero_sub, sub_neg_eq_add, ← Matrix.energyQuad_apply, ← Matrix.energyQuad_apply]
    linarith [hA.energyQuad_nonneg (W *ᵥ y)]
  let C := smootherSpectralConst A S R hA hS hR
  have hC_pos : 0 < C := smootherSpectralConst_pos A S R hA hS hR
  have hchain : Matrix.energyQuad A z ≤ (C / μ) * Matrix.energyQuad A z :=
    hpyth.trans ((energyQuad_le_smootherSpectralConst_mul A S R hA hS hR (z - W *ᵥ y)).trans
      ((mul_le_mul_of_nonneg_left hy hC_pos.le).trans_eq (by ring)))
  exact (one_le_div hμ).mp (le_of_mul_le_mul_right (by linarith) (hA.energyQuad_pos hw))

end XZIdentity

end Papers.arxiv_2606_04864
