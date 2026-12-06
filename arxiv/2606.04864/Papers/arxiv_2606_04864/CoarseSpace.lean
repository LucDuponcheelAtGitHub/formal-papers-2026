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

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import PaperLib.NumericalAnalysis.LinearAlgebra.RitzProjection
public import Papers.arxiv_2606_04864.DomainDecomp

/-!
# Local GHEP-to-HEP Spectral Reduction and Multiscale Coarse Space

This module formalizes the local generalized eigenvalue problems, their symmetric rescaling to
standard symmetric eigenvalue problems, the local spectral projection, the global multiscale
prolongation and restriction operators, the Galerkin coarse matrix and pseudoinverse
preconditioner, and the global coarse-space approximation theorem of Yingjie Zhou, Shubin Fu,
and Eric Tsz Shun Chung, *An algebraic multiscale preconditioner for large sparse SPD matrices*
(`arXiv:2606.04864v1`).

## Main declarations

* `Papers.arxiv_2606_04864.localInvSqrtWeight`,
  `Papers.arxiv_2606_04864.standardLocalMatrix`,
  `Papers.arxiv_2606_04864.posSemidef_standardLocalMatrix`,
  `Papers.arxiv_2606_04864.transpose_localInvSqrtWeight_mul_localWeightMatrix`,
  `Papers.arxiv_2606_04864.dotProduct_localInvSqrtWeight_localWeightMatrix`,
  `Papers.arxiv_2606_04864.isPencilEigenpair_iff_standard`.
* `Papers.arxiv_2606_04864.localEigenvalue`,
  `Papers.arxiv_2606_04864.localStdEigenvector`,
  `Papers.arxiv_2606_04864.localEigenvector`,
  `Papers.arxiv_2606_04864.localEigenvalue_mono`,
  `Papers.arxiv_2606_04864.localEigenvalue_nonneg`,
  `Papers.arxiv_2606_04864.isPencilEigenpair_localEigenvector`,
  `Papers.arxiv_2606_04864.localEigenvector_orthonormal`,
  `Papers.arxiv_2606_04864.localEigenvalue_le_two`,
  `Papers.arxiv_2606_04864.localSpectralProj`,
  `Papers.arxiv_2606_04864.localEigenvalue_mul_energyQuad_sub_localSpectralProj_le`.
* `Papers.arxiv_2606_04864.CoarseIdx`,
  `Papers.arxiv_2606_04864.coarseSystemMatrix`,
  `Papers.arxiv_2606_04864.coarsePseudoinversePrecond`,
  `Papers.arxiv_2606_04864.coarsePseudoinversePrecond_mulVec_eq_ritzProjection`,
  `Papers.arxiv_2606_04864.multiscaleProlongation`,
  `Papers.arxiv_2606_04864.multiscaleRestriction`,
  `Papers.arxiv_2606_04864.multiscaleCoarseSpace`,
  `Papers.arxiv_2606_04864.transpose_multiscaleProlongation_mul_globalWeightMatrix`,
  `Papers.arxiv_2606_04864.mulVec_multiscaleProlongation_injective`,
  `Papers.arxiv_2606_04864.posDef_coarseSystemMatrix_multiscale`,
  `Papers.arxiv_2606_04864.coarsePseudoinversePrecond_multiscale_eq_inv`,
  `Papers.arxiv_2606_04864.exists_mem_multiscaleCoarseSpace_globalWeightMatrix_le`.

## Source correspondence

* `main-text.tex`:
  * Section 3.1 (lines 334–371): `CoarseIdx`, `multiscaleCoarseSpace`,
    `multiscaleProlongation`, `multiscaleRestriction`, `coarseSystemMatrix`,
    `coarsePseudoinversePrecond`.
  * Section 3.2 (lines 412–438): `localEigenvalue`, `localEigenvector`,
    `isPencilEigenpair_localEigenvector`, `localEigenvector_orthonormal`.
  * Section 4, Theorem 4 spectral projection step (lines 611–635): `localSpectralProj`,
    `sum_prolongation_localSpectralProj_mem_coarseSpace`,
    `localEigenvalue_mul_energyQuad_sub_localSpectralProj_le`,
    `exists_mem_multiscaleCoarseSpace_globalWeightMatrix_le`.
  * Section 5.3 (lines 912–954): `localInvSqrtWeight`, `standardLocalMatrix`,
    `isPencilEigenpair_iff_standard`, `dotProduct_localInvSqrtWeight_localWeightMatrix`.

## Formalization Notes

* None in this module; the omitted hypotheses of Lemma 3 (Section 4, lines 540–593) required by
  `exists_mem_multiscaleCoarseSpace_globalWeightMatrix_le` are documented and witnessed by 1D
  elliptic Galerkin counterexamples in `Papers/arxiv_2606_04864/Errata.lean`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2606_04864

/-! ### 1. GHEP-to-HEP Spectral Reduction and Local Eigenpairs -/

section LocalSpectral

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Inverse square root $\mathsf{S}_s^{-1/2} = \mathrm{diag}(s_u^{-1/2})$ of the local diagonal
weighting matrix on subdomain $s$. -/
noncomputable def localInvSqrtWeight (A : Matrix I I ℝ) (s : Finset I) : Matrix s s ℝ :=
  Matrix.diagonal fun u ↦ (Real.sqrt (localWeightDiag A s u))⁻¹

/-- Definitional unfolding of `localInvSqrtWeight`. -/
theorem localInvSqrtWeight_def (A : Matrix I I ℝ) (s : Finset I) :
    localInvSqrtWeight A s = Matrix.diagonal fun u ↦ (Real.sqrt (localWeightDiag A s u))⁻¹ := by rfl

/-- Symmetry of `localInvSqrtWeight A s`. -/
@[simp] theorem isSymm_localInvSqrtWeight (A : Matrix I I ℝ) (s : Finset I) :
    (localInvSqrtWeight A s).IsSymm := by exact Matrix.isSymm_diagonal _

/-- Symmetrically rescaled standard local matrix
$\widetilde{\mathsf{A}}_s = \mathsf{S}_s^{-1/2} \widehat{\mathsf{A}}_s \mathsf{S}_s^{-1/2}$. -/
noncomputable def standardLocalMatrix (A : Matrix I I ℝ) (s : Finset I) : Matrix s s ℝ :=
  localInvSqrtWeight A s * localNeumannMatrix A s * localInvSqrtWeight A s

/-- Definitional unfolding of `standardLocalMatrix`. -/
theorem standardLocalMatrix_def (A : Matrix I I ℝ) (s : Finset I) :
    standardLocalMatrix A s =
      localInvSqrtWeight A s * localNeumannMatrix A s * localInvSqrtWeight A s := by rfl

/-- Symmetry of `standardLocalMatrix A s` when `A` is symmetric. -/
theorem isSymm_standardLocalMatrix {A : Matrix I I ℝ} (hA : A.IsSymm) (s : Finset I) :
    (standardLocalMatrix A s).IsSymm := by
  rw [standardLocalMatrix_def, Matrix.IsSymm]
  simp only [Matrix.transpose_mul, (isSymm_localInvSqrtWeight A s).eq,
    (isSymm_localNeumannMatrix hA s).eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `standardLocalMatrix A s` under nonpositive off-diagonals. -/
theorem posSemidef_standardLocalMatrix {A : Matrix I I ℝ} (hA : A.IsSymm)
    (hoff : ∀ j k : I, j ≠ k → A j k ≤ 0) (s : Finset I) :
    (standardLocalMatrix A s).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_standardLocalMatrix hA s)) fun z ↦ ?_
  rw [star_trivial, standardLocalMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (isSymm_localInvSqrtWeight A s).eq]
  simpa only [Matrix.energyQuad_apply] using
    (posSemidef_localNeumannMatrix hA hoff s).energyQuad_nonneg (localInvSqrtWeight A s *ᵥ z)

private noncomputable def localSqrtWeight (A : Matrix I I ℝ) (s : Finset I) : Matrix s s ℝ :=
  Matrix.diagonal fun u ↦ Real.sqrt (localWeightDiag A s u)

private lemma localSqrtWeight_mul_self {A : Matrix I I ℝ} {s : Finset I}
    (hs : (localWeightMatrix A s).PosDef) :
    localSqrtWeight A s * localSqrtWeight A s = localWeightMatrix A s := by
  have hpos := (posDef_localWeightMatrix_iff A s).mp hs
  rw [localSqrtWeight, Matrix.diagonal_mul_diagonal, localWeightMatrix_def]
  congr 1; ext u; exact Real.mul_self_sqrt (hpos u).le

private lemma localSqrtWeight_mul_invSqrt {A : Matrix I I ℝ} {s : Finset I}
    (hs : (localWeightMatrix A s).PosDef) :
    localSqrtWeight A s * localInvSqrtWeight A s = 1 := by
  have hpos := (posDef_localWeightMatrix_iff A s).mp hs
  rw [localSqrtWeight, localInvSqrtWeight_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext u; exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hpos u))

private lemma localInvSqrtWeight_mul_sqrt {A : Matrix I I ℝ} {s : Finset I}
    (hs : (localWeightMatrix A s).PosDef) :
    localInvSqrtWeight A s * localSqrtWeight A s = 1 := by
  have hpos := (posDef_localWeightMatrix_iff A s).mp hs
  rw [localSqrtWeight, localInvSqrtWeight_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext u; exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hpos u))

private lemma localInvSqrtWeight_mul_weight_mul_self {A : Matrix I I ℝ} {s : Finset I}
    (hs : (localWeightMatrix A s).PosDef) :
    localInvSqrtWeight A s * localWeightMatrix A s * localInvSqrtWeight A s = 1 := by
  rw [← localSqrtWeight_mul_self hs, ← Matrix.mul_assoc, localInvSqrtWeight_mul_sqrt hs,
    Matrix.one_mul, localSqrtWeight_mul_invSqrt hs]

/-- Congruence identity $\mathsf{S}_s^{-1/2} \mathsf{S}_s \mathsf{S}_s^{-1/2} = I$ when
`localWeightMatrix A s` is positive definite. -/
theorem transpose_localInvSqrtWeight_mul_localWeightMatrix {A : Matrix I I ℝ} {s : Finset I}
    (hs : (localWeightMatrix A s).PosDef) :
    (localInvSqrtWeight A s)ᵀ * localWeightMatrix A s * localInvSqrtWeight A s = 1 := by
  rw [(isSymm_localInvSqrtWeight A s).eq]; exact localInvSqrtWeight_mul_weight_mul_self hs

/-- Isometric inner-product transfer between standard Euclidean inner products and
$\mathsf{S}_s$-weighted inner products under $\mathsf{S}_s^{-1/2}$. -/
theorem dotProduct_localInvSqrtWeight_localWeightMatrix {A : Matrix I I ℝ} {s : Finset I}
    (hs : (localWeightMatrix A s).PosDef) (z₁ z₂ : s → ℝ) :
    dotProduct z₁ z₂ =
      dotProduct (localInvSqrtWeight A s *ᵥ z₁)
        (localWeightMatrix A s *ᵥ (localInvSqrtWeight A s *ᵥ z₂)) := by
  symm
  conv_lhs =>
    lhs; rw [← (isSymm_localInvSqrtWeight A s).eq, Matrix.mulVec_transpose]
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    localInvSqrtWeight_mul_weight_mul_self hs, Matrix.one_mulVec]

/-- Equivalence between eigenpairs $(z, \lambda)$ of `standardLocalMatrix A s` and generalized
eigenpairs $(\mathsf{S}_s^{-1/2} z, \lambda)$ of `(localNeumannMatrix A s, localWeightMatrix A s)`
when `localWeightMatrix A s` is positive definite. -/
theorem isPencilEigenpair_iff_standard {A : Matrix I I ℝ} {s : Finset I}
    (hs : (localWeightMatrix A s).PosDef) (lam : ℝ) (z : s → ℝ) :
    (z ≠ 0 ∧ standardLocalMatrix A s *ᵥ z = lam • z) ↔
      PaperLib.Matrix.IsPencilEigenpair (localNeumannMatrix A s) (localWeightMatrix A s) lam
        (localInvSqrtWeight A s *ᵥ z) := by
  rw [PaperLib.Matrix.isPencilEigenpair_iff]
  have hzero : (localInvSqrtWeight A s *ᵥ z = 0) ↔ z = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    calc z = localSqrtWeight A s *ᵥ (localInvSqrtWeight A s *ᵥ z) := by
          rw [Matrix.mulVec_mulVec, localSqrtWeight_mul_invSqrt hs, Matrix.one_mulVec]
      _ = 0 := by simp [h]
  have hne : (localInvSqrtWeight A s *ᵥ z ≠ 0) ↔ z ≠ 0 := not_congr hzero
  rw [hne]; refine and_congr_right fun _ ↦ ⟨fun heig ↦ ?_, fun hpencil ↦ ?_⟩
  · have hmul := congrArg (localSqrtWeight A s *ᵥ ·) heig
    rw [standardLocalMatrix_def, Matrix.mul_assoc, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc (localSqrtWeight A s), localSqrtWeight_mul_invSqrt hs, Matrix.one_mul,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_smul] at hmul
    have hrhs : localSqrtWeight A s *ᵥ z =
        localWeightMatrix A s *ᵥ (localInvSqrtWeight A s *ᵥ z) := by
      rw [← localSqrtWeight_mul_self hs, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        localSqrtWeight_mul_invSqrt hs, Matrix.mul_one]
    rwa [hrhs] at hmul
  · rw [standardLocalMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hpencil, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, localInvSqrtWeight_mul_weight_mul_self hs,
      Matrix.one_mulVec]

/-- The $k$-th local eigenvalue $\lambda_k^{(s)}$ ($0 \le k < |s|$) of `standardLocalMatrix A s`,
indexed in nondecreasing order $\lambda_0^{(s)} \le \lambda_1^{(s)} \le \dots$. -/
noncomputable def localEigenvalue {A : Matrix I I ℝ} (hA : A.IsSymm) (s : Finset I)
    (k : Fin s.card) : ℝ :=
  (Matrix.isHermitian_iff_isSymm.mpr (isSymm_standardLocalMatrix hA s)).eigenvalues₀
    ((Fin.cast (Fintype.card_coe s).symm k).rev)

/-- Definitional unfolding of `localEigenvalue`. -/
theorem localEigenvalue_def {A : Matrix I I ℝ} (hA : A.IsSymm) (s : Finset I) (k : Fin s.card) :
    localEigenvalue hA s k =
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_standardLocalMatrix hA s)).eigenvalues₀
        ((Fin.cast (Fintype.card_coe s).symm k).rev) := by rfl

/-- The $k$-th Euclidean unit eigenvector $z_k^{(s)}$ of `standardLocalMatrix A s`. -/
noncomputable def localStdEigenvector {A : Matrix I I ℝ} (hA : A.IsSymm) (s : Finset I)
    (k : Fin s.card) : s → ℝ :=
  ⇑((Matrix.isHermitian_iff_isSymm.mpr (isSymm_standardLocalMatrix hA s)).eigenvectorBasis
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card s))
      ((Fin.cast (Fintype.card_coe s).symm k).rev)))

/-- Definitional unfolding of `localStdEigenvector`. -/
theorem localStdEigenvector_def {A : Matrix I I ℝ} (hA : A.IsSymm) (s : Finset I)
    (k : Fin s.card) :
    localStdEigenvector hA s k =
      ⇑((Matrix.isHermitian_iff_isSymm.mpr (isSymm_standardLocalMatrix hA s)).eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card s))
          ((Fin.cast (Fintype.card_coe s).symm k).rev))) := by rfl

/-- The $k$-th local generalized eigenvector
$\boldsymbol{\psi}_k^{(s)} = \mathsf{S}_s^{-1/2} z_k^{(s)}$ on subdomain $s$. -/
noncomputable def localEigenvector {A : Matrix I I ℝ} (hA : A.IsSymm) (s : Finset I)
    (k : Fin s.card) : s → ℝ :=
  localInvSqrtWeight A s *ᵥ localStdEigenvector hA s k

/-- Definitional unfolding of `localEigenvector`. -/
theorem localEigenvector_def {A : Matrix I I ℝ} (hA : A.IsSymm) (s : Finset I) (k : Fin s.card) :
    localEigenvector hA s k = localInvSqrtWeight A s *ᵥ localStdEigenvector hA s k := by rfl

omit [Fintype I] in
private noncomputable def localSpectralEquiv (s : Finset I) : Fin s.card ≃ s :=
  ((Fin.castOrderIso (Fintype.card_coe s).symm).toEquiv.trans Fin.revPerm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card s)))

private lemma localEigenvalue_eq_eigenvalues {A : Matrix I I ℝ} (hA : A.IsSymm) (s : Finset I)
    (k : Fin s.card) :
    localEigenvalue hA s k =
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_standardLocalMatrix hA s)).eigenvalues
        (localSpectralEquiv s k) := by
  simp [localEigenvalue_def, localSpectralEquiv, Matrix.IsHermitian.eigenvalues]

private noncomputable def localStdBasis {A : Matrix I I ℝ} (hA : A.IsSymm) (s : Finset I) :
    OrthonormalBasis (Fin s.card) ℝ (EuclideanSpace ℝ s) :=
  (Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_standardLocalMatrix hA s)).eigenvectorBasis.reindex (localSpectralEquiv s).symm

private lemma localStdBasis_apply_ofLp {A : Matrix I I ℝ} (hA : A.IsSymm) (s : Finset I)
    (k : Fin s.card) : ⇑(localStdBasis hA s k) = localStdEigenvector hA s k := by
  simp [localStdBasis, localStdEigenvector_def, localSpectralEquiv]

/-- Monotonicity $\lambda_j^{(s)} \le \lambda_k^{(s)}$ for $j \le k$ of `localEigenvalue hA s`. -/
theorem localEigenvalue_mono {A : Matrix I I ℝ} (hA : A.IsSymm) (s : Finset I) :
    Monotone (localEigenvalue hA s) := fun _ _ hjk ↦
  (Matrix.isHermitian_iff_isSymm.mpr (isSymm_standardLocalMatrix hA s)).eigenvalues₀_antitone
    (Fin.rev_anti ((Fin.castOrderIso (Fintype.card_coe s).symm).monotone hjk))

/-- Nonnegativity $0 \le \lambda_k^{(s)}$ under nonpositive off-diagonals. -/
theorem localEigenvalue_nonneg {A : Matrix I I ℝ} (hA : A.IsSymm)
    (hoff : ∀ j k : I, j ≠ k → A j k ≤ 0) (s : Finset I) (k : Fin s.card) :
    0 ≤ localEigenvalue hA s k := by
  rw [localEigenvalue_eq_eigenvalues]
  exact (posSemidef_standardLocalMatrix hA hoff s).eigenvalues_nonneg _

/-- Standard eigenvalue equation for `localStdEigenvector`. -/
theorem standardLocalMatrix_mulVec_localStdEigenvector {A : Matrix I I ℝ} (hA : A.IsSymm)
    (s : Finset I) (k : Fin s.card) :
    standardLocalMatrix A s *ᵥ localStdEigenvector hA s k =
      localEigenvalue hA s k • localStdEigenvector hA s k := by
  rw [← localStdBasis_apply_ofLp, localEigenvalue_eq_eigenvalues]
  simpa [localStdBasis] using
    (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_standardLocalMatrix hA s)).mulVec_eigenvectorBasis (localSpectralEquiv s k)

/-- Euclidean orthonormality $z_k^{(s)} \cdot z_l^{(s)} = \delta_{k, l}$ of
`localStdEigenvector`. -/
theorem dotProduct_localStdEigenvector {A : Matrix I I ℝ} (hA : A.IsSymm) (s : Finset I)
    (k l : Fin s.card) :
    dotProduct (localStdEigenvector hA s k) (localStdEigenvector hA s l) =
      if k = l then 1 else 0 := by
  rw [← localStdBasis_apply_ofLp, ← localStdBasis_apply_ofLp]
  have h1 := orthonormal_iff_ite.mp (localStdBasis hA s).orthonormal k l
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h1

/-- Each `localStdEigenvector hA s k` is nonzero. -/
theorem localStdEigenvector_ne_zero {A : Matrix I I ℝ} (hA : A.IsSymm) (s : Finset I)
    (k : Fin s.card) : localStdEigenvector hA s k ≠ 0 := fun h0 ↦ by
  have h1 := dotProduct_localStdEigenvector hA s k k; simp [h0] at h1

/-- When `localWeightMatrix A s` is positive definite, `localEigenvector hA s k` is a generalized
pencil eigenpair of `(localNeumannMatrix A s, localWeightMatrix A s)`. -/
theorem isPencilEigenpair_localEigenvector {A : Matrix I I ℝ} (hA : A.IsSymm) {s : Finset I}
    (hs : (localWeightMatrix A s).PosDef) (k : Fin s.card) :
    PaperLib.Matrix.IsPencilEigenpair (localNeumannMatrix A s) (localWeightMatrix A s)
      (localEigenvalue hA s k) (localEigenvector hA s k) :=
  (isPencilEigenpair_iff_standard hs (localEigenvalue hA s k) (localStdEigenvector hA s k)).mp
    ⟨localStdEigenvector_ne_zero hA s k, standardLocalMatrix_mulVec_localStdEigenvector hA s k⟩

/-- $\mathsf{S}_s$-orthonormality of `localEigenvector` when `localWeightMatrix A s` is PD. -/
theorem localEigenvector_orthonormal {A : Matrix I I ℝ} (hA : A.IsSymm) {s : Finset I}
    (hs : (localWeightMatrix A s).PosDef) (k l : Fin s.card) :
    dotProduct (localEigenvector hA s k) (localWeightMatrix A s *ᵥ localEigenvector hA s l) =
      if k = l then 1 else 0 := by
  rw [localEigenvector_def, localEigenvector_def,
    ← dotProduct_localInvSqrtWeight_localWeightMatrix hs, dotProduct_localStdEigenvector]

/-- Upper spectral bound $\lambda_k^{(s)} \le 2$ under `hoff` and `PosDef` local weights. -/
theorem localEigenvalue_le_two {A : Matrix I I ℝ} (hA : A.IsSymm)
    (hoff : ∀ j k : I, j ≠ k → A j k ≤ 0) {s : Finset I}
    (hs : (localWeightMatrix A s).PosDef) (k : Fin s.card) :
    localEigenvalue hA s k ≤ 2 := by
  have hnorm : dotProduct (localEigenvector hA s k)
      (localWeightMatrix A s *ᵥ localEigenvector hA s k) = 1 := by
    rw [localEigenvector_orthonormal hA hs k k, ite_eq_left_iff]; exact fun h ↦ absurd rfl h
  rw [(isPencilEigenpair_localEigenvector hA hs k).eq_rayleigh_div_of_posDef hs, hnorm, div_one]
  simpa only [Matrix.energyQuad_apply, hnorm, mul_one] using
    energyQuad_localNeumannMatrix_le_two_mul_localWeightMatrix hA hoff s (localEigenvector hA s k)

/-- Local $\mathsf{S}_s$-orthogonal spectral projection $\Pi_s$ onto the first $m$ local modes. -/
noncomputable def localSpectralProj {A : Matrix I I ℝ} (hA : A.IsSymm) (s : Finset I) (m : ℕ)
    (y : s → ℝ) : s → ℝ :=
  ∑ k : Fin s.card,
    if k.1 < m then
      dotProduct (localEigenvector hA s k) (localWeightMatrix A s *ᵥ y) • localEigenvector hA s k
    else 0

/-- Definitional unfolding of `localSpectralProj`. -/
theorem localSpectralProj_def {A : Matrix I I ℝ} (hA : A.IsSymm) (s : Finset I) (m : ℕ)
    (y : s → ℝ) :
    localSpectralProj hA s m y = ∑ k : Fin s.card,
      if k.1 < m then
        dotProduct (localEigenvector hA s k) (localWeightMatrix A s *ᵥ y) • localEigenvector hA s k
      else 0 := by rfl

/-- `localSpectralProj` maps `0` to `0`. -/
@[simp] theorem localSpectralProj_zero {A : Matrix I I ℝ} (hA : A.IsSymm) (s : Finset I) (m : ℕ) :
    localSpectralProj hA s m 0 = 0 := by simp [localSpectralProj_def]

/-- When `m = 0`, `localSpectralProj hA s 0` vanishes identically. -/
@[simp] theorem localSpectralProj_zero_modes {A : Matrix I I ℝ} (hA : A.IsSymm) (s : Finset I)
    (y : s → ℝ) : localSpectralProj hA s 0 y = 0 := by simp [localSpectralProj_def]

private lemma dotProduct_localEigenvector_weight_eq_repr {A : Matrix I I ℝ} (hA : A.IsSymm)
    {s : Finset I} (hs : (localWeightMatrix A s).PosDef) (y : s → ℝ) (k : Fin s.card) :
    dotProduct (localEigenvector hA s k) (localWeightMatrix A s *ᵥ y) =
      (localStdBasis hA s).repr (WithLp.toLp 2 (localSqrtWeight A s *ᵥ y)) k := by
  rw [(localStdBasis hA s).repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, WithLp.ofLp_toLp, localStdBasis_apply_ofLp, localEigenvector_def]
  have hy : localInvSqrtWeight A s *ᵥ (localSqrtWeight A s *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, localInvSqrtWeight_mul_sqrt hs, Matrix.one_mulVec]
  have h1 : dotProduct (localInvSqrtWeight A s *ᵥ localStdEigenvector hA s k)
      (localWeightMatrix A s *ᵥ y) =
      dotProduct (localInvSqrtWeight A s *ᵥ localStdEigenvector hA s k)
        (localWeightMatrix A s *ᵥ
          (localInvSqrtWeight A s *ᵥ (localSqrtWeight A s *ᵥ y))) := by
    rw [hy]
  rw [h1, ← dotProduct_localInvSqrtWeight_localWeightMatrix hs, dotProduct_comm]

private lemma localVec_eq_sum_localEigenvector {A : Matrix I I ℝ} (hA : A.IsSymm) {s : Finset I}
    (hs : (localWeightMatrix A s).PosDef) (y : s → ℝ) :
    y = ∑ k : Fin s.card,
      dotProduct (localEigenvector hA s k) (localWeightMatrix A s *ᵥ y) •
        localEigenvector hA s k := by
  let b := localStdBasis hA s
  let z : EuclideanSpace ℝ s := WithLp.toLp 2 (localSqrtWeight A s *ᵥ y)
  have hz : localSqrtWeight A s *ᵥ y =
      ∑ k : Fin s.card, b.repr z k • localStdEigenvector hA s k := by
    have hsum := congrArg WithLp.ofLp (b.sum_repr z).symm
    simp only [z, WithLp.ofLp_sum, WithLp.ofLp_smul] at hsum
    conv_lhs => rw [hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [localStdBasis_apply_ofLp]
  calc y = localInvSqrtWeight A s *ᵥ (localSqrtWeight A s *ᵥ y) := by
          rw [Matrix.mulVec_mulVec, localInvSqrtWeight_mul_sqrt hs, Matrix.one_mulVec]
    _ = ∑ k : Fin s.card, b.repr z k • (localInvSqrtWeight A s *ᵥ localStdEigenvector hA s k) := by
          rw [hz, Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Matrix.mulVec_smul _ _ _
    _ = _ := Finset.sum_congr rfl fun k _ ↦ by
          rw [dotProduct_localEigenvector_weight_eq_repr hA hs y k, localEigenvector_def]

/-- When `s.card ≤ m` and `localWeightMatrix A s` is PD, `localSpectralProj` is the identity. -/
theorem localSpectralProj_eq_self_of_card_le {A : Matrix I I ℝ} (hA : A.IsSymm) {s : Finset I}
    (hs : (localWeightMatrix A s).PosDef) {m : ℕ} (hm : s.card ≤ m) (y : s → ℝ) :
    localSpectralProj hA s m y = y := by
  rw [localSpectralProj_def]; conv_rhs => rw [localVec_eq_sum_localEigenvector hA hs y]
  exact Finset.sum_congr rfl fun k _ ↦
    ite_eq_left_iff.mpr fun hk ↦ absurd (lt_of_lt_of_le k.2 hm) hk

/-- Local spectral remainder inequality
$\lambda_m^{(s)}\, \|y - \Pi_s y\|_{\mathsf{S}_s}^2 \le \|y\|_{\widehat{\mathsf{A}}_s}^2$ for
`m < s.card`. -/
theorem localEigenvalue_mul_energyQuad_sub_localSpectralProj_le {A : Matrix I I ℝ}
    (hA : A.IsSymm) (hoff : ∀ j k : I, j ≠ k → A j k ≤ 0)
    {s : Finset I} (hs : (localWeightMatrix A s).PosDef)
    {m : ℕ} (hm : m < s.card) (y : s → ℝ) :
    localEigenvalue hA s ⟨m, hm⟩ *
      Matrix.energyQuad (localWeightMatrix A s) (y - localSpectralProj hA s m y) ≤
      Matrix.energyQuad (localNeumannMatrix A s) y := by
  let b := localStdBasis hA s
  let z : EuclideanSpace ℝ s := WithLp.toLp 2 (localSqrtWeight A s *ᵥ y)
  let c : Fin s.card → ℝ := fun k ↦ b.repr z k
  have hc_eq := dotProduct_localEigenvector_weight_eq_repr hA hs y
  let r_std : s → ℝ := ∑ k : Fin s.card, if k.1 < m then 0 else c k • localStdEigenvector hA s k
  have hrem_eq : y - localSpectralProj hA s m y = localInvSqrtWeight A s *ᵥ r_std := by
    have hproj : localSpectralProj hA s m y =
        ∑ k : Fin s.card, if k.1 < m then c k • localEigenvector hA s k else 0 := by
      rw [localSpectralProj_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k.1 < m
      · simp [hk, hc_eq k, c, b, z]
      · simp [hk]
    have hy_sum : y = ∑ k : Fin s.card, c k • localEigenvector hA s k := by
      conv_lhs => rw [localVec_eq_sum_localEigenvector hA hs y]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [hc_eq k, c, b, z]
    rw [hproj, hy_sum, ← Finset.sum_sub_distrib]
    dsimp only [r_std]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · simp
    · simp [localEigenvector_def, Matrix.mulVec_smul]
  have hrem_energy : Matrix.energyQuad (localWeightMatrix A s) (y - localSpectralProj hA s m y) =
      ∑ k : Fin s.card, if k.1 < m then 0 else c k ^ 2 := by
    rw [Matrix.energyQuad_apply, hrem_eq,
      ← dotProduct_localInvSqrtWeight_localWeightMatrix hs r_std r_std]
    dsimp only [r_std]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [dotProduct_sum]
    split_ifs with hk
    · simp
    · rw [Finset.sum_eq_single k]
      · simp [hk, smul_dotProduct, dotProduct_smul, dotProduct_localStdEigenvector, sq]
      · intro l _ hlk
        split_ifs with hl
        · simp
        · simp [smul_dotProduct, dotProduct_smul, dotProduct_localStdEigenvector, Ne.symm hlk]
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
  have hz_exp : localSqrtWeight A s *ᵥ y = ∑ k : Fin s.card, c k • localStdEigenvector hA s k := by
    have hsum := congrArg WithLp.ofLp (b.sum_repr z).symm
    simp only [z, WithLp.ofLp_sum, WithLp.ofLp_smul] at hsum
    conv_lhs => rw [hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [localStdBasis_apply_ofLp]
  have hneum_energy : Matrix.energyQuad (localNeumannMatrix A s) y =
      ∑ k : Fin s.card, localEigenvalue hA s k * c k ^ 2 := by
    let w : s → ℝ := localSqrtWeight A s *ᵥ y
    have hy_inv : y = localInvSqrtWeight A s *ᵥ w := by
      simp only [w, Matrix.mulVec_mulVec, localInvSqrtWeight_mul_sqrt hs, Matrix.one_mulVec]
    have hquad_std : Matrix.energyQuad (localNeumannMatrix A s) y =
        dotProduct w (standardLocalMatrix A s *ᵥ w) := by
      rw [Matrix.energyQuad_apply, hy_inv]
      conv_lhs => lhs; rw [← (isSymm_localInvSqrtWeight A s).eq, Matrix.mulVec_transpose]
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← standardLocalMatrix_def]
    rw [hquad_std, show w = ∑ k : Fin s.card, c k • localStdEigenvector hA s k from hz_exp,
      Matrix.mulVec_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dotProduct_sum, Finset.sum_eq_single k]
    · rw [Matrix.mulVec_smul, standardLocalMatrix_mulVec_localStdEigenvector,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_localStdEigenvector,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      simp [sq]; ring
    · intro l _ hlk
      rw [Matrix.mulVec_smul, standardLocalMatrix_mulVec_localStdEigenvector,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_localStdEigenvector,
        ite_eq_right_iff.mpr fun h ↦ absurd h hlk.symm]; simp
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  rw [hrem_energy, hneum_energy, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs with hk
  · rw [mul_zero]; exact mul_nonneg (localEigenvalue_nonneg hA hoff s k) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (localEigenvalue_mono hA s (Fin.mk_le_of_le_val (Nat.not_lt.mp hk))) (sq_nonneg _)

end LocalSpectral

/-! ### 2. Global Multiscale Coarse Space, Prolongation, and Coarse-Grid Approximation -/

section MultiscaleCoarseSpace

/-- Sigma index type `Σ i : ι, Fin (m i)` indexing the global multiscale coarse basis. -/
abbrev CoarseIdx {ι : Type*} (m : ι → ℕ) : Type _ := Σ i : ι, Fin (m i)

/-- Cardinality formula `Fintype.card (CoarseIdx m) = ∑ i, m i`. -/
theorem card_coarseIdx {ι : Type*} [Fintype ι] (m : ι → ℕ) :
    Fintype.card (CoarseIdx m) = ∑ i, m i := by simp [CoarseIdx]

/-- The Galerkin coarse-scale system matrix $\mathsf{A}_0 = \mathsf{R}_0 \mathsf{A}
\mathsf{R}_0^{\intercal}$. -/
def coarseSystemMatrix {I J : Type*} [Fintype I] (A : Matrix I I ℝ) (R₀ : Matrix J I ℝ) :
    Matrix J J ℝ := R₀ * A * R₀ᵀ

/-- Definitional unfolding of `coarseSystemMatrix`. -/
theorem coarseSystemMatrix_def {I J : Type*} [Fintype I] (A : Matrix I I ℝ) (R₀ : Matrix J I ℝ) :
    coarseSystemMatrix A R₀ = R₀ * A * R₀ᵀ := by rfl

/-- Symmetry of `coarseSystemMatrix A R₀` when `A` is symmetric. -/
theorem isSymm_coarseSystemMatrix {I J : Type*} [Fintype I] {A : Matrix I I ℝ} (hA : A.IsSymm)
    (R₀ : Matrix J I ℝ) : (coarseSystemMatrix A R₀).IsSymm := by
  rw [coarseSystemMatrix_def, Matrix.IsSymm]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]

/-- Symmetric positive definiteness of `coarseSystemMatrix A R₀` when `A` is PD and `R₀ᵀ.mulVec`
is injective. -/
theorem posDef_coarseSystemMatrix_of_injective {I J : Type*} [Fintype I] [Fintype J]
    {A : Matrix I I ℝ} (hA : A.PosDef) {R₀ : Matrix J I ℝ} (hinj : Function.Injective R₀ᵀ.mulVec) :
    (coarseSystemMatrix A R₀).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_coarseSystemMatrix hA.isHermitian.isSymm R₀))
    fun y hy ↦ ?_
  rw [star_trivial, coarseSystemMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simpa only [star_trivial] using
    hA.dotProduct_mulVec_pos (show R₀ᵀ *ᵥ y ≠ 0 from fun h0 ↦ hy (hinj (by simpa using h0)))

/-- The Moore–Penrose pseudoinverse coarse-space preconditioner
$\mathsf{P}_0^{-1} = \mathsf{R}_0^{\intercal} \mathsf{A}_0^{\dagger} \mathsf{R}_0$. -/
noncomputable def coarsePseudoinversePrecond {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℝ) (R₀ : Matrix J I ℝ) : Matrix I I ℝ :=
  R₀ᵀ * (coarseSystemMatrix A R₀).pinv * R₀

/-- Definitional unfolding of `coarsePseudoinversePrecond`. -/
theorem coarsePseudoinversePrecond_def {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℝ) (R₀ : Matrix J I ℝ) :
    coarsePseudoinversePrecond A R₀ = R₀ᵀ * (coarseSystemMatrix A R₀).pinv * R₀ := by rfl

/-- Action of `coarsePseudoinversePrecond A R₀` coincides with `Matrix.ritzProjection A R₀ᵀ`. -/
theorem coarsePseudoinversePrecond_mulVec_eq_ritzProjection {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℝ) (R₀ : Matrix J I ℝ) (b : I → ℝ) :
    coarsePseudoinversePrecond A R₀ *ᵥ b = Matrix.ritzProjection A R₀ᵀ b := by
  rw [coarsePseudoinversePrecond_def, Matrix.ritzProjection_def, Matrix.ritzCoeff_def,
    coarseSystemMatrix_def, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

section MultiscaleDefs

variable {ι I : Type*} [Fintype I] [DecidableEq I]

/-- The multiscale coarse prolongation matrix $\mathsf{R}_0^{\intercal}$, whose column `(i, k)` is
the zero-extension $\mathsf{R}_i^{\intercal} \boldsymbol{\psi}_k^{(i)}$ when $k < |\Omega_i|$. -/
noncomputable def multiscaleProlongation {A : Matrix I I ℝ} (hA : A.IsSymm) (Ω : ι → Finset I)
    (m : ι → ℕ) : Matrix I (CoarseIdx m) ℝ :=
  Matrix.of fun j idx ↦
    if hk : idx.2.1 < (Ω idx.1).card then
      ((subdomainRestriction (Ω idx.1))ᵀ *ᵥ localEigenvector hA (Ω idx.1) ⟨idx.2.1, hk⟩) j
    else 0

/-- Definitional unfolding of `multiscaleProlongation`. -/
theorem multiscaleProlongation_def {A : Matrix I I ℝ} (hA : A.IsSymm) (Ω : ι → Finset I)
    (m : ι → ℕ) :
    multiscaleProlongation hA Ω m = Matrix.of fun j idx ↦
      if hk : idx.2.1 < (Ω idx.1).card then
        ((subdomainRestriction (Ω idx.1))ᵀ *ᵥ localEigenvector hA (Ω idx.1) ⟨idx.2.1, hk⟩) j
      else 0 := by rfl

/-- Column formula for `multiscaleProlongation hA Ω m`. -/
theorem multiscaleProlongation_col {A : Matrix I I ℝ} (hA : A.IsSymm) (Ω : ι → Finset I)
    (m : ι → ℕ) (idx : CoarseIdx m) :
    (fun j ↦ multiscaleProlongation hA Ω m j idx) =
      if hk : idx.2.1 < (Ω idx.1).card then
        (subdomainRestriction (Ω idx.1))ᵀ *ᵥ localEigenvector hA (Ω idx.1) ⟨idx.2.1, hk⟩
      else 0 := by ext j; rw [multiscaleProlongation_def, Matrix.of_apply]; split_ifs <;> rfl

/-- The multiscale coarse restriction matrix
$\mathsf{R}_0 = (\mathsf{R}_0^{\intercal})^{\intercal}$. -/
noncomputable def multiscaleRestriction {A : Matrix I I ℝ} (hA : A.IsSymm) (Ω : ι → Finset I)
    (m : ι → ℕ) : Matrix (CoarseIdx m) I ℝ := (multiscaleProlongation hA Ω m)ᵀ

/-- Definitional unfolding of `multiscaleRestriction`. -/
theorem multiscaleRestriction_def {A : Matrix I I ℝ} (hA : A.IsSymm) (Ω : ι → Finset I)
    (m : ι → ℕ) : multiscaleRestriction hA Ω m = (multiscaleProlongation hA Ω m)ᵀ := by rfl

/-- Transpose of `multiscaleRestriction` recovers `multiscaleProlongation`. -/
@[simp] theorem transpose_multiscaleRestriction {A : Matrix I I ℝ} (hA : A.IsSymm)
    (Ω : ι → Finset I) (m : ι → ℕ) :
    (multiscaleRestriction hA Ω m)ᵀ = multiscaleProlongation hA Ω m := by
  exact Matrix.transpose_transpose _

end MultiscaleDefs

variable {ι I : Type*} [Fintype ι] [Fintype I] [DecidableEq I]

/-- The multiscale coarse space $W_H^{\mathrm{c}} \subseteq \mathbb{R}^I$, defined as the column
space of `multiscaleProlongation hA Ω m`. -/
noncomputable def multiscaleCoarseSpace {A : Matrix I I ℝ} (hA : A.IsSymm) (Ω : ι → Finset I)
    (m : ι → ℕ) : Submodule ℝ (I → ℝ) :=
  LinearMap.range (multiscaleProlongation hA Ω m).mulVecLin

/-- Definitional unfolding of `multiscaleCoarseSpace`. -/
theorem multiscaleCoarseSpace_def {A : Matrix I I ℝ} (hA : A.IsSymm) (Ω : ι → Finset I)
    (m : ι → ℕ) :
    multiscaleCoarseSpace hA Ω m =
      LinearMap.range (multiscaleProlongation hA Ω m).mulVecLin := by rfl

/-- Membership characterization for `multiscaleCoarseSpace`. -/
@[grind =] theorem mem_multiscaleCoarseSpace_iff {A : Matrix I I ℝ} (hA : A.IsSymm)
    (Ω : ι → Finset I) (m : ι → ℕ) (w : I → ℝ) :
    w ∈ multiscaleCoarseSpace hA Ω m ↔
      ∃ y : CoarseIdx m → ℝ, multiscaleProlongation hA Ω m *ᵥ y = w := by exact Iff.rfl

/-- Every global assembly $\sum_i \mathsf{R}_i^{\intercal} \Pi_i x_i$ of local spectral
projections belongs to `multiscaleCoarseSpace hA Ω m`. -/
theorem sum_prolongation_localSpectralProj_mem_coarseSpace {A : Matrix I I ℝ} (hA : A.IsSymm)
    (Ω : ι → Finset I) (m : ι → ℕ) (x_loc : ∀ i, Ω i → ℝ) :
    (∑ i, (subdomainRestriction (Ω i))ᵀ *ᵥ localSpectralProj hA (Ω i) (m i) (x_loc i)) ∈
      multiscaleCoarseSpace hA Ω m := by
  rw [mem_multiscaleCoarseSpace_iff]
  refine ⟨fun idx ↦
    if hk : idx.2.1 < (Ω idx.1).card then
      dotProduct (localEigenvector hA (Ω idx.1) ⟨idx.2.1, hk⟩)
        (localWeightMatrix A (Ω idx.1) *ᵥ x_loc idx.1)
    else 0, ?_⟩
  ext j
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [localSpectralProj_def, Matrix.mulVec_sum, Finset.sum_apply]
  let f : ℕ → ℝ := fun n ↦
    if hn : n < (Ω i).card then
      if n < m i then
        dotProduct (localEigenvector hA (Ω i) ⟨n, hn⟩) (localWeightMatrix A (Ω i) *ᵥ x_loc i) *
          ((subdomainRestriction (Ω i))ᵀ *ᵥ localEigenvector hA (Ω i) ⟨n, hn⟩) j
      else 0
    else 0
  have hlhs : ∑ k : Fin (m i),
      (if hk : k.1 < (Ω i).card then
        ((subdomainRestriction (Ω i))ᵀ *ᵥ localEigenvector hA (Ω i) ⟨k.1, hk⟩) j else 0) *
      (if hk : k.1 < (Ω i).card then
        dotProduct (localEigenvector hA (Ω i) ⟨k.1, hk⟩)
          (localWeightMatrix A (Ω i) *ᵥ x_loc i) else 0) = ∑ n ∈ Finset.range (m i), f n := by
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f]
    by_cases hk : k.1 < (Ω i).card
    · simp [hk, k.2, mul_comm]
    · simp [hk]
  have hrhs : (∑ k : Fin (Ω i).card,
      ((subdomainRestriction (Ω i))ᵀ *ᵥ
        (if k.1 < m i then
          dotProduct (localEigenvector hA (Ω i) k) (localWeightMatrix A (Ω i) *ᵥ x_loc i) •
            localEigenvector hA (Ω i) k else 0)) j) =
      ∑ n ∈ Finset.range (Ω i).card, f n := by
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f]
    by_cases hk : k.1 < m i
    · simp [k.2, hk, Matrix.mulVec_smul]
    · simp [k.2, hk]
  have hcol_lhs : ∑ k : Fin (m i),
      multiscaleProlongation hA Ω m j ⟨i, k⟩ *
        (if hk : k.1 < (Ω i).card then
          dotProduct (localEigenvector hA (Ω i) ⟨k.1, hk⟩)
            (localWeightMatrix A (Ω i) *ᵥ x_loc i) else 0) =
      ∑ n ∈ Finset.range (m i), f n := by
    simpa only [multiscaleProlongation_def, Matrix.of_apply] using hlhs
  rw [hcol_lhs, hrhs]
  rcases le_total (m i) (Ω i).card with hle | hle
  · refine Finset.sum_subset (Finset.range_mono hle) fun n _ hnm ↦ ?_
    dsimp only [f]; rw [Finset.mem_range] at hnm; split_ifs <;> simp_all
  · refine (Finset.sum_subset (Finset.range_mono hle) fun n _ hno ↦ ?_).symm
    dsimp only [f]; rw [Finset.mem_range] at hno; simp [hno]

/-- Monotonicity of `multiscaleCoarseSpace` in the local mode counts `m ≤ m'`. -/
theorem multiscaleCoarseSpace_mono {A : Matrix I I ℝ} (hA : A.IsSymm) (Ω : ι → Finset I)
    {m m' : ι → ℕ} (hm : ∀ i, m i ≤ m' i) :
    multiscaleCoarseSpace hA Ω m ≤ multiscaleCoarseSpace hA Ω m' := by
  rintro w ⟨y, rfl⟩; rw [mem_multiscaleCoarseSpace_iff]
  refine ⟨fun idx ↦ if h : idx.2.1 < m idx.1 then y ⟨idx.1, ⟨idx.2.1, h⟩⟩ else 0, ?_⟩
  ext j
  change (multiscaleProlongation hA Ω m' *ᵥ
      fun idx ↦ if h : idx.2.1 < m idx.1 then y ⟨idx.1, ⟨idx.2.1, h⟩⟩ else 0) j =
    (multiscaleProlongation hA Ω m *ᵥ y) j
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma,
    Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let g : ℕ → ℝ := fun n ↦
    if hn : n < m i then
      (if hk : n < (Ω i).card then
        ((subdomainRestriction (Ω i))ᵀ *ᵥ localEigenvector hA (Ω i) ⟨n, hk⟩) j else 0) *
        y ⟨i, ⟨n, hn⟩⟩
    else 0
  have hlhs : (∑ k : Fin (m' i),
      multiscaleProlongation hA Ω m' j ⟨i, k⟩ *
      (if h : k.1 < m i then y ⟨i, ⟨k.1, h⟩⟩ else 0)) = ∑ n ∈ Finset.range (m' i), g n := by
    simp only [multiscaleProlongation_def, Matrix.of_apply]
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g]
    by_cases h : k.1 < m i
    · by_cases hk : k.1 < (Ω i).card <;> simp [h, hk]
    · simp [h]
  have hrhs : (∑ k : Fin (m i),
      multiscaleProlongation hA Ω m j ⟨i, k⟩ * y ⟨i, k⟩) = ∑ n ∈ Finset.range (m i), g n := by
    simp only [multiscaleProlongation_def, Matrix.of_apply]
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g]
    by_cases hk : k.1 < (Ω i).card <;> simp [k.2, hk]
  rw [hlhs, hrhs]; refine (Finset.sum_subset (Finset.range_mono (hm i)) fun n _ hnm ↦ ?_).symm
  rw [Finset.mem_range] at hnm; dsimp only [g]; rw [dite_eq_right hnm]

/-- Global $\mathsf{S}$-orthonormality
$(\mathsf{R}_0^{\intercal})^{\intercal} \mathsf{S} \mathsf{R}_0^{\intercal} = I$ of the multiscale
coarse basis when `Ω` is a subdomain partition with PD local weights and `m i ≤ (Ω i).card`. -/
theorem transpose_multiscaleProlongation_mul_globalWeightMatrix [DecidableEq ι]
    {A : Matrix I I ℝ} (hA : A.IsSymm) {Ω : ι → Finset I} (hpart : IsSubdomainPartition Ω)
    (hs : ∀ i, (localWeightMatrix A (Ω i)).PosDef) {m : ι → ℕ} (hm : ∀ i, m i ≤ (Ω i).card) :
    (multiscaleProlongation hA Ω m)ᵀ * globalWeightMatrix A Ω *
      multiscaleProlongation hA Ω m = 1 := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  have hk₁ : k₁.1 < (Ω i₁).card := lt_of_lt_of_le k₁.2 (hm i₁)
  have hk₂ : k₂.1 < (Ω i₂).card := lt_of_lt_of_le k₂.2 (hm i₂)
  have hentry : ((multiscaleProlongation hA Ω m)ᵀ * globalWeightMatrix A Ω *
      multiscaleProlongation hA Ω m) ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ =
      dotProduct (fun j ↦ multiscaleProlongation hA Ω m j ⟨i₁, k₁⟩)
        (globalWeightMatrix A Ω *ᵥ fun j ↦ multiscaleProlongation hA Ω m j ⟨i₂, k₂⟩) := by
    rw [Matrix.mul_assoc]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hentry, multiscaleProlongation_col, dite_eq_left hk₁,
    multiscaleProlongation_col, dite_eq_left hk₂,
    globalWeightMatrix_def, Matrix.sum_mulVec, dotProduct_sum]
  dsimp only
  by_cases hi : i₁ = i₂
  · subst hi; rw [Finset.sum_eq_single i₁]
    · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        subdomainRestriction_mulVec_transpose_self, Matrix.dotProduct_mulVec,
        ← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.vecMul_vecMul,
        subdomainRestriction_mul_transpose_self, Matrix.vecMul_one,
        localEigenvector_orthonormal hA (hs i₁)]
      simp [Matrix.one_apply, Sigma.ext_iff, Fin.ext_iff]
    · intro i _ hii₁
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        subdomainRestriction_mulVec_transpose_of_disjoint (hpart.disjoint hii₁)]; simp
    · intro hmem; exact absurd (Finset.mem_univ i₁) hmem
  · rw [Finset.sum_eq_zero fun i _ ↦ ?_, Matrix.one_apply]; · simp [hi]
    by_cases hii₂ : i = i₂
    · subst hii₂
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        subdomainRestriction_mulVec_transpose_self, Matrix.dotProduct_mulVec,
        ← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.vecMul_vecMul,
        subdomainRestriction_mul_transpose_of_disjoint (hpart.disjoint hi)]; simp
    · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        subdomainRestriction_mulVec_transpose_of_disjoint (hpart.disjoint hii₂)]; simp

/-- Full column rank (`Function.Injective`) of `multiscaleProlongation hA Ω m` when `Ω` is a
subdomain partition with PD local weights and `m i ≤ (Ω i).card`. -/
theorem mulVec_multiscaleProlongation_injective {A : Matrix I I ℝ} (hA : A.IsSymm)
    {Ω : ι → Finset I} (hpart : IsSubdomainPartition Ω)
    (hs : ∀ i, (localWeightMatrix A (Ω i)).PosDef) {m : ι → ℕ} (hm : ∀ i, m i ≤ (Ω i).card) :
    Function.Injective (multiscaleProlongation hA Ω m).mulVec := by
  classical
  intro y₁ y₂ hy
  have horth := transpose_multiscaleProlongation_mul_globalWeightMatrix hA hpart hs hm
  calc y₁ = ((multiscaleProlongation hA Ω m)ᵀ * globalWeightMatrix A Ω) *ᵥ
          (multiscaleProlongation hA Ω m *ᵥ y₁) := by
          rw [Matrix.mulVec_mulVec, horth, Matrix.one_mulVec]
    _ = ((multiscaleProlongation hA Ω m)ᵀ * globalWeightMatrix A Ω) *ᵥ
          (multiscaleProlongation hA Ω m *ᵥ y₂) := by rw [hy]
    _ = y₂ := by rw [Matrix.mulVec_mulVec, horth, Matrix.one_mulVec]

omit [Fintype ι] in
/-- Symmetric positive definiteness of the multiscale Galerkin coarse matrix when `A` is PD, `Ω`
is a subdomain partition with PD local weights, and `m i ≤ (Ω i).card`. -/
theorem posDef_coarseSystemMatrix_multiscale [Finite ι] {A : Matrix I I ℝ} (hA_pd : A.PosDef)
    {Ω : ι → Finset I} (hpart : IsSubdomainPartition Ω)
    (hs : ∀ i, (localWeightMatrix A (Ω i)).PosDef) {m : ι → ℕ} (hm : ∀ i, m i ≤ (Ω i).card) :
    (coarseSystemMatrix A (multiscaleRestriction hA_pd.isHermitian.isSymm Ω m)).PosDef := by
  cases nonempty_fintype ι
  refine posDef_coarseSystemMatrix_of_injective hA_pd ?_
  rw [transpose_multiscaleRestriction]
  exact mulVec_multiscaleProlongation_injective hA_pd.isHermitian.isSymm hpart hs hm

/-- Nonsingular inverse specialization
$\mathsf{R}_0^{\intercal} \mathsf{A}_0^{\dagger} \mathsf{R}_0 =
\mathsf{R}_0^{\intercal} \mathsf{A}_0^{-1} \mathsf{R}_0$ of `coarsePseudoinversePrecond` when `A`
is PD, `Ω` is a subdomain partition with PD local weights, and `m i ≤ (Ω i).card`. -/
theorem coarsePseudoinversePrecond_multiscale_eq_inv [DecidableEq ι]
    {A : Matrix I I ℝ} (hA_pd : A.PosDef) {Ω : ι → Finset I} (hpart : IsSubdomainPartition Ω)
    (hs : ∀ i, (localWeightMatrix A (Ω i)).PosDef) {m : ι → ℕ} (hm : ∀ i, m i ≤ (Ω i).card) :
    coarsePseudoinversePrecond A (multiscaleRestriction hA_pd.isHermitian.isSymm Ω m) =
      multiscaleProlongation hA_pd.isHermitian.isSymm Ω m *
        (coarseSystemMatrix A (multiscaleRestriction hA_pd.isHermitian.isSymm Ω m))⁻¹ *
        multiscaleRestriction hA_pd.isHermitian.isSymm Ω m := by
  have hpd := posDef_coarseSystemMatrix_multiscale hA_pd hpart hs hm
  rw [coarsePseudoinversePrecond_def, transpose_multiscaleRestriction,
    Matrix.IsUnit.pinv_eq_inv hpd.isUnit]

/-- Global multiscale coarse-space approximation bound: if `A` is symmetric with nonpositive
off-diagonals and nonnegative row sums, `Ω` is a subdomain partition with PD local weights, and
`μ_c ≤ localEigenvalue hA (Ω i) ⟨m i, hi⟩` whenever `m i < (Ω i).card`, then every `x : I → ℝ`
admits `x_c ∈ multiscaleCoarseSpace hA Ω m` with
$\mu_c\, \|x - x_c\|_{\mathsf{S}}^2 \le \|x\|_{\mathsf{A}}^2$. -/
theorem exists_mem_multiscaleCoarseSpace_globalWeightMatrix_le
    {A : Matrix I I ℝ} (hA : A.IsSymm) (hoff : ∀ j k : I, j ≠ k → A j k ≤ 0)
    (hrow : ∀ j : I, 0 ≤ ∑ k : I, A j k) {Ω : ι → Finset I} (hpart : IsSubdomainPartition Ω)
    (hs : ∀ i, (localWeightMatrix A (Ω i)).PosDef) (m : ι → ℕ) {μ_c : ℝ}
    (hμ : ∀ i (hi : m i < (Ω i).card), μ_c ≤ localEigenvalue hA (Ω i) ⟨m i, hi⟩) (x : I → ℝ) :
    ∃ x_c ∈ multiscaleCoarseSpace hA Ω m,
      μ_c * Matrix.energyQuad (globalWeightMatrix A Ω) (x - x_c) ≤ Matrix.energyQuad A x := by
  let x_loc : ∀ i, Ω i → ℝ := fun i ↦ subdomainRestriction (Ω i) *ᵥ x
  let x_c : I → ℝ :=
    ∑ i, (subdomainRestriction (Ω i))ᵀ *ᵥ localSpectralProj hA (Ω i) (m i) (x_loc i)
  refine ⟨x_c, sum_prolongation_localSpectralProj_mem_coarseSpace hA Ω m x_loc, ?_⟩
  have hdiff : x - x_c = ∑ i, (subdomainRestriction (Ω i))ᵀ *ᵥ
      (x_loc i - localSpectralProj hA (Ω i) (m i) (x_loc i)) := by
    conv_lhs => rw [← hpart.sum_prolongation_restriction x]
    dsimp only [x_c, x_loc]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (Matrix.mulVec_sub _ _ _).symm
  rw [hdiff, energyQuad_globalWeightMatrix_sum_prolongation A hpart, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_)
    (sum_energyQuad_localNeumannMatrix_le hA hoff hrow hpart x)
  by_cases hi : m i < (Ω i).card
  · exact le_trans (mul_le_mul_of_nonneg_right (hμ i hi) ((hs i).energyQuad_nonneg _))
      (localEigenvalue_mul_energyQuad_sub_localSpectralProj_le hA hoff (hs i) hi (x_loc i))
  · rw [localSpectralProj_eq_self_of_card_le hA (hs i) (Nat.not_lt.mp hi), sub_self,
      Matrix.energyQuad_zero, mul_zero]
    exact (posSemidef_localNeumannMatrix hA hoff (Ω i)).energyQuad_nonneg _

end MultiscaleCoarseSpace

end Papers.arxiv_2606_04864
