module
/-
Source paper attribution (adapted work):
Authors: Jinglong Zhao
Title: "Optimal Control Variates for Survey Sampling and Causal Inference"
Source: arXiv:2608.15333 (v2), https://arxiv.org/abs/2608.15333v2
Copyright: Copyright (c) 2026 Jinglong Zhao. Retained under CC BY 4.0.
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided on an "AS IS" and "AS AVAILABLE" basis without
  warranties or conditions of any kind (see Section 5 of CC BY 4.0).
Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the
  source paper above. Modifications: translated informal mathematical definitions,
  statements, and proofs into Lean 4 syntax, types, and proof terms.
Non-endorsement: Nothing in this adaptation constitutes or implies permission to assert
  or imply that the original author(s) or licensor endorse, sponsor, or are connected
  with this adaptation or its use.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Statistics.Whitening.PCAOptimality

/-!
# Matrix Preliminaries: Square Roots, Pseudoinverses, Rayleigh Quotient, and Fan's Principle

This module formalizes the matrix-analytic definitions and preliminary lemmas from the
e-companion of Jinglong Zhao, *"Optimal Control Variates for Survey Sampling and Causal
Inference"* (`arXiv:2608.15333v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_15333.psdSqrt`: symmetric positive-semidefinite matrix square root
  $E^{1/2}$.
- `Papers.arxiv_2608_15333.psdPinv`: Moore–Penrose pseudoinverse $E^{-1}$.
- `Papers.arxiv_2608_15333.psdInvSqrt`: Moore–Penrose pseudoinverse square root $E^{-1/2}$.
- `Papers.arxiv_2608_15333.psdRangeProj`: orthogonal range projection
  $P_E = E^{-1/2} E E^{-1/2}$.
- `Papers.arxiv_2608_15333.sortedEigenvalue`,
  `Papers.arxiv_2608_15333.sortedEigenmatrix`, and
  `Papers.arxiv_2608_15333.sortedEigenvector`: canonical antitone eigenvalues
  $\lambda_1(M) \ge \dots \ge \lambda_n(M)$, orthogonal eigenmatrix, and unit eigenvectors
  $u_l(M)$ of a symmetric matrix $M \in \mathbb{R}^{n \times n}$.
- `Papers.arxiv_2608_15333.sortedEigenvector_mem_range_of_pos`: eigenvectors of
  $M = \Sigma^{1/2} E \Sigma^{1/2}$ with positive eigenvalue lie in $\mathrm{range}(\Sigma)$
  and are fixed by $P_\Sigma$.
- `Papers.arxiv_2608_15333.rayleighQuotient_le_sortedEigenvalue_zero`: Rayleigh quotient
  variational characterization of the largest eigenvalue $\lambda_1(E)$.
- `Papers.arxiv_2608_15333.fanPrinciple_trace_le` and
  `Papers.arxiv_2608_15333.trace_psdPinv_quadratic_le_sum_sortedEigenvalue`: Ky Fan's trace
  maximization principle and the generalized pseudoinverse trace bound.
- `Papers.arxiv_2608_15333.dotProduct_mulVec_psdPinv_quadratic_le`: projection variance
  reduction inequality $y^T \Sigma B (B^T \Sigma B)^{-1} B^T \Sigma y \le y^T \Sigma y$.

## Source correspondence

- Section EC.2 (`main.tex:2123–2167`):
  `psdSqrt`, `psdPinv`, `psdInvSqrt`, `psdRangeProj`, and their spectral and algebraic identities.
- Lemma EC.3 (`main.tex:2213`):
  `rayleighQuotient_le_sortedEigenvalue_zero`,
  `rayleighQuotient_le_sortedEigenvalue_zero_of_norm_eq_one`,
  `rayleighQuotient_sortedEigenvector_zero`.
- Lemma EC.4 (`main.tex:2227`):
  `fanPrinciple_trace_le`, `fanPrinciple_trace_eq`,
  `trace_psdPinv_quadratic_le_sum_sortedEigenvalue`.
- Lemma EC.6 (`main.tex:2716`) and
  Lemma EC.9 (`main.tex:4771`):
  `sortedEigenvector_mem_range_of_pos`, `psdRangeProj_mulVec_sortedEigenvector_of_pos`,
  `dotProduct_psdInvSqrt_sortedEigenvector_self_of_pos`,
  `dotProduct_psdInvSqrt_sortedEigenvector_of_ne_of_pos`.
-/

public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2608_15333

/-! ### Section EC.2: Matrix square root, pseudoinverse, pseudoinverse square root, and range
projection -/

section MatrixDefinitions

variable {ι : Type*} [Fintype ι]

/-- The symmetric positive-semidefinite square root $E^{1/2}$ of a real square matrix $E$. -/
noncomputable def psdSqrt (E : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.covSqrt E

/-- Definitional unfolding of `psdSqrt`. -/
theorem psdSqrt_def (E : Matrix ι ι ℝ) : psdSqrt E = Matrix.covSqrt E := by
  rfl

/-- The Moore–Penrose pseudoinverse $E^{-1}$ of a real square matrix $E$. -/
noncomputable def psdPinv (E : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  E.pinv

/-- Definitional unfolding of `psdPinv`. -/
theorem psdPinv_def (E : Matrix ι ι ℝ) : psdPinv E = E.pinv := by
  rfl

/-- The Moore–Penrose pseudoinverse square root $E^{-1/2} = (E^{1/2})^+$ of a real square
matrix $E$. -/
noncomputable def psdInvSqrt (E : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (Matrix.covSqrt E).pinv

/-- Definitional unfolding of `psdInvSqrt`. -/
theorem psdInvSqrt_def (E : Matrix ι ι ℝ) : psdInvSqrt E = (Matrix.covSqrt E).pinv := by
  rfl

/-- `psdInvSqrt E` is the Moore–Penrose pseudoinverse of `psdSqrt E`. -/
theorem psdInvSqrt_eq_psdPinv_psdSqrt (E : Matrix ι ι ℝ) :
    psdInvSqrt E = psdPinv (psdSqrt E) := by
  rfl

/-- The range projection matrix $P_E = E^{-1/2} E E^{-1/2}$ of a real square matrix $E$. -/
noncomputable def psdRangeProj (E : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  psdInvSqrt E * E * psdInvSqrt E

/-- Definitional unfolding of `psdRangeProj`. -/
theorem psdRangeProj_def (E : Matrix ι ι ℝ) :
    psdRangeProj E = psdInvSqrt E * E * psdInvSqrt E := by
  rfl

/-- The matrix square root `psdSqrt E` is always positive semidefinite. -/
theorem posSemidef_psdSqrt (E : Matrix ι ι ℝ) : (psdSqrt E).PosSemidef := by
  exact Matrix.posSemidef_covSqrt E

/-- The matrix square root `psdSqrt E` is always symmetric. -/
theorem isSymm_psdSqrt (E : Matrix ι ι ℝ) : (psdSqrt E).IsSymm := by
  exact Matrix.isSymm_covSqrt E

/-- For a symmetric real matrix `E`, its Moore–Penrose pseudoinverse `psdPinv E` is symmetric. -/
theorem isSymm_psdPinv {E : Matrix ι ι ℝ} (hE : E.IsSymm) : (psdPinv E).IsSymm := by
  have h1 : (E.pinv)ᵀ = (Eᵀ).pinv := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.pinv_conjTranspose E).symm
  rw [psdPinv, Matrix.IsSymm, h1, hE.eq]

omit [Fintype ι] in
private lemma isSymm_of_posSemidef {E : Matrix ι ι ℝ} (hE : E.PosSemidef) : E.IsSymm := by
  rw [Matrix.IsSymm]
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hE.isHermitian

/-- The pseudoinverse square root `psdInvSqrt E` is always symmetric. -/
theorem isSymm_psdInvSqrt (E : Matrix ι ι ℝ) : (psdInvSqrt E).IsSymm := by
  exact isSymm_psdPinv (isSymm_psdSqrt E)

/-- For a symmetric real matrix `E`, the range projection `psdRangeProj E` is symmetric. -/
theorem isSymm_psdRangeProj {E : Matrix ι ι ℝ} (hE : E.IsSymm) : (psdRangeProj E).IsSymm := by
  rw [Matrix.IsSymm, psdRangeProj, Matrix.transpose_mul, Matrix.transpose_mul,
    (isSymm_psdInvSqrt E).eq, hE.eq, Matrix.mul_assoc]

/-- For positive-semidefinite `E`, `psdSqrt E * psdSqrt E = E`. -/
@[simp, grind =]
theorem psdSqrt_mul_self {E : Matrix ι ι ℝ} (hE : E.PosSemidef) :
    psdSqrt E * psdSqrt E = E := by
  exact hE.covSqrt_mul_self

/-- First Penrose identity for `psdSqrt E` and `psdInvSqrt E`. -/
@[simp, grind =]
theorem psdSqrt_mul_psdInvSqrt_mul_psdSqrt (E : Matrix ι ι ℝ) :
    psdSqrt E * psdInvSqrt E * psdSqrt E = psdSqrt E := by
  exact Matrix.mul_pinv_mul_self (psdSqrt E)

/-- Second Penrose identity for `psdSqrt E` and `psdInvSqrt E`. -/
@[simp, grind =]
theorem psdInvSqrt_mul_psdSqrt_mul_psdInvSqrt (E : Matrix ι ι ℝ) :
    psdInvSqrt E * psdSqrt E * psdInvSqrt E = psdInvSqrt E := by
  exact Matrix.pinv_mul_self_mul_pinv (psdSqrt E)

/-- For any symmetric real matrix `E`, `E` and `psdPinv E` commute. -/
theorem mul_psdPinv_comm {E : Matrix ι ι ℝ} (hE : E.IsSymm) :
    E * psdPinv E = psdPinv E * E := by
  have hH : (E * E.pinv).IsSymm := by
    rw [Matrix.IsSymm]
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_pinv E
  calc E * psdPinv E
    _ = (E * E.pinv)ᵀ := hH.eq.symm
    _ = (psdPinv E)ᵀ * Eᵀ := Matrix.transpose_mul E E.pinv
    _ = psdPinv E * E := by rw [(isSymm_psdPinv hE).eq, hE.eq]

/-- `psdSqrt E` and `psdInvSqrt E` always commute. -/
theorem psdSqrt_mul_psdInvSqrt_comm (E : Matrix ι ι ℝ) :
    psdSqrt E * psdInvSqrt E = psdInvSqrt E * psdSqrt E := by
  exact mul_psdPinv_comm (isSymm_psdSqrt E)

/-- The pseudoinverse square root `psdInvSqrt E` is always positive semidefinite. -/
theorem posSemidef_psdInvSqrt (E : Matrix ι ι ℝ) : (psdInvSqrt E).PosSemidef := by
  have h1 : psdInvSqrt E = psdInvSqrt E * psdSqrt E * (psdInvSqrt E)ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_psdInvSqrt E).eq,
      psdInvSqrt_mul_psdSqrt_mul_psdInvSqrt]
  rw [h1]
  exact (posSemidef_psdSqrt E).mul_mul_conjTranspose_same (psdInvSqrt E)

/-- For positive-semidefinite `E`, the Moore–Penrose pseudoinverse `psdPinv E` is positive
semidefinite. -/
theorem posSemidef_psdPinv {E : Matrix ι ι ℝ} (hE : E.PosSemidef) :
    (psdPinv E).PosSemidef := by
  have hsymm : (psdPinv E).IsSymm := isSymm_psdPinv (isSymm_of_posSemidef hE)
  have h1 : psdPinv E = psdPinv E * E * (psdPinv E)ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hsymm.eq,
      psdPinv, Matrix.pinv_mul_self_mul_pinv]
  rw [h1]
  exact hE.mul_mul_conjTranspose_same (psdPinv E)

/-- For positive-semidefinite `E`, the range projection `psdRangeProj E` is positive
semidefinite. -/
theorem posSemidef_psdRangeProj {E : Matrix ι ι ℝ} (hE : E.PosSemidef) :
    (psdRangeProj E).PosSemidef := by
  have h1 : psdRangeProj E = psdInvSqrt E * E * (psdInvSqrt E)ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_psdInvSqrt E).eq, psdRangeProj]
  rw [h1]
  exact hE.mul_mul_conjTranspose_same (psdInvSqrt E)

/-- For positive-semidefinite `E`, `psdRangeProj E = psdInvSqrt E * psdSqrt E`. -/
theorem psdRangeProj_eq_psdInvSqrt_mul_psdSqrt {E : Matrix ι ι ℝ} (hE : E.PosSemidef) :
    psdRangeProj E = psdInvSqrt E * psdSqrt E := by
  calc psdRangeProj E
    _ = psdInvSqrt E * (psdSqrt E * psdSqrt E) * psdInvSqrt E := by
      rw [psdRangeProj, psdSqrt_mul_self hE]
    _ = psdInvSqrt E * (psdSqrt E * (psdSqrt E * psdInvSqrt E)) := by
      simp only [Matrix.mul_assoc]
    _ = (psdInvSqrt E * psdSqrt E * psdInvSqrt E) * psdSqrt E := by
      rw [psdSqrt_mul_psdInvSqrt_comm E]
      simp only [Matrix.mul_assoc]
    _ = psdInvSqrt E * psdSqrt E := by rw [psdInvSqrt_mul_psdSqrt_mul_psdInvSqrt]

/-- For positive-semidefinite `E`, `psdRangeProj E = psdSqrt E * psdInvSqrt E`. -/
theorem psdRangeProj_eq_psdSqrt_mul_psdInvSqrt {E : Matrix ι ι ℝ} (hE : E.PosSemidef) :
    psdRangeProj E = psdSqrt E * psdInvSqrt E := by
  rw [psdRangeProj_eq_psdInvSqrt_mul_psdSqrt hE, psdSqrt_mul_psdInvSqrt_comm]

/-- For positive-semidefinite `E`, `psdRangeProj E * psdSqrt E = psdSqrt E`. -/
@[simp, grind =]
theorem psdRangeProj_mul_psdSqrt {E : Matrix ι ι ℝ} (hE : E.PosSemidef) :
    psdRangeProj E * psdSqrt E = psdSqrt E := by
  rw [psdRangeProj_eq_psdSqrt_mul_psdInvSqrt hE, psdSqrt_mul_psdInvSqrt_mul_psdSqrt]

/-- For positive-semidefinite `E`, `psdSqrt E * psdRangeProj E = psdSqrt E`. -/
@[simp, grind =]
theorem psdSqrt_mul_psdRangeProj {E : Matrix ι ι ℝ} (hE : E.PosSemidef) :
    psdSqrt E * psdRangeProj E = psdSqrt E := by
  rw [psdRangeProj_eq_psdInvSqrt_mul_psdSqrt hE, ← Matrix.mul_assoc,
    psdSqrt_mul_psdInvSqrt_mul_psdSqrt]

/-- For positive-semidefinite `E`, `psdRangeProj E * psdInvSqrt E = psdInvSqrt E`. -/
@[simp, grind =]
theorem psdRangeProj_mul_psdInvSqrt {E : Matrix ι ι ℝ} (hE : E.PosSemidef) :
    psdRangeProj E * psdInvSqrt E = psdInvSqrt E := by
  rw [psdRangeProj_eq_psdInvSqrt_mul_psdSqrt hE, psdInvSqrt_mul_psdSqrt_mul_psdInvSqrt]

/-- For positive-semidefinite `E`, `psdInvSqrt E * psdRangeProj E = psdInvSqrt E`. -/
@[simp, grind =]
theorem psdInvSqrt_mul_psdRangeProj {E : Matrix ι ι ℝ} (hE : E.PosSemidef) :
    psdInvSqrt E * psdRangeProj E = psdInvSqrt E := by
  rw [psdRangeProj_eq_psdSqrt_mul_psdInvSqrt hE, ← Matrix.mul_assoc,
    psdInvSqrt_mul_psdSqrt_mul_psdInvSqrt]

/-- For positive-semidefinite `E`, `psdRangeProj E` is idempotent. -/
@[simp, grind =]
theorem psdRangeProj_mul_self {E : Matrix ι ι ℝ} (hE : E.PosSemidef) :
    psdRangeProj E * psdRangeProj E = psdRangeProj E := by
  calc psdRangeProj E * psdRangeProj E
    _ = (psdRangeProj E * psdInvSqrt E) * psdSqrt E := by
      rw [Matrix.mul_assoc, ← psdRangeProj_eq_psdInvSqrt_mul_psdSqrt hE]
    _ = psdRangeProj E := by
      rw [psdRangeProj_mul_psdInvSqrt hE, psdRangeProj_eq_psdInvSqrt_mul_psdSqrt hE]

/-- For positive-semidefinite `E`, `psdRangeProj E * E = E`. -/
@[simp, grind =]
theorem psdRangeProj_mul_self_right {E : Matrix ι ι ℝ} (hE : E.PosSemidef) :
    psdRangeProj E * E = E := by
  calc psdRangeProj E * E
    _ = (psdRangeProj E * psdSqrt E) * psdSqrt E := by
      rw [Matrix.mul_assoc, psdSqrt_mul_self hE]
    _ = E := by rw [psdRangeProj_mul_psdSqrt hE, psdSqrt_mul_self hE]

/-- For positive-semidefinite `E`, `E * psdRangeProj E = E`. -/
@[simp, grind =]
theorem self_mul_psdRangeProj {E : Matrix ι ι ℝ} (hE : E.PosSemidef) :
    E * psdRangeProj E = E := by
  calc E * psdRangeProj E
    _ = psdSqrt E * (psdSqrt E * psdRangeProj E) := by
      rw [← Matrix.mul_assoc, psdSqrt_mul_self hE]
    _ = E := by rw [psdSqrt_mul_psdRangeProj hE, psdSqrt_mul_self hE]

/-- For positive-semidefinite `E`, `psdInvSqrt E * psdInvSqrt E = psdPinv E`. -/
theorem psdInvSqrt_mul_self {E : Matrix ι ι ℝ} (hE : E.PosSemidef) :
    psdInvSqrt E * psdInvSqrt E = psdPinv E := by
  rw [psdPinv, Matrix.eq_pinv_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  have h1 : E * (psdInvSqrt E * psdInvSqrt E) = psdRangeProj E := by
    calc E * (psdInvSqrt E * psdInvSqrt E)
      _ = (psdSqrt E * psdSqrt E) * (psdInvSqrt E * psdInvSqrt E) := by
        rw [psdSqrt_mul_self hE]
      _ = (psdSqrt E * (psdSqrt E * psdInvSqrt E)) * psdInvSqrt E := by
        simp only [Matrix.mul_assoc]
      _ = (psdSqrt E * psdRangeProj E) * psdInvSqrt E := by
        rw [← psdRangeProj_eq_psdSqrt_mul_psdInvSqrt hE]
      _ = psdRangeProj E := by
        rw [psdSqrt_mul_psdRangeProj hE, ← psdRangeProj_eq_psdSqrt_mul_psdInvSqrt hE]
  have h2 : (psdInvSqrt E * psdInvSqrt E) * E = psdRangeProj E := by
    calc (psdInvSqrt E * psdInvSqrt E) * E
      _ = (psdInvSqrt E * psdInvSqrt E) * (psdSqrt E * psdSqrt E) := by
        rw [psdSqrt_mul_self hE]
      _ = (psdInvSqrt E * (psdInvSqrt E * psdSqrt E)) * psdSqrt E := by
        simp only [Matrix.mul_assoc]
      _ = (psdInvSqrt E * psdRangeProj E) * psdSqrt E := by
        rw [← psdRangeProj_eq_psdInvSqrt_mul_psdSqrt hE]
      _ = psdRangeProj E := by
        rw [psdInvSqrt_mul_psdRangeProj hE, ← psdRangeProj_eq_psdInvSqrt_mul_psdSqrt hE]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, psdRangeProj_mul_self_right hE]
  · rw [h2, ← Matrix.mul_assoc, psdRangeProj_mul_psdInvSqrt hE]
  · rw [h1]
    exact isSymm_psdRangeProj (isSymm_of_posSemidef hE)
  · rw [h2]
    exact isSymm_psdRangeProj (isSymm_of_posSemidef hE)

/-- For positive-semidefinite `E`, `psdPinv E * E = psdRangeProj E`. -/
theorem psdPinv_mul_self {E : Matrix ι ι ℝ} (hE : E.PosSemidef) :
    psdPinv E * E = psdRangeProj E := by
  calc psdPinv E * E
    _ = (psdInvSqrt E * psdInvSqrt E) * (psdSqrt E * psdSqrt E) := by
      rw [psdInvSqrt_mul_self hE, psdSqrt_mul_self hE]
    _ = (psdInvSqrt E * (psdInvSqrt E * psdSqrt E)) * psdSqrt E := by
      simp only [Matrix.mul_assoc]
    _ = (psdInvSqrt E * psdRangeProj E) * psdSqrt E := by
      rw [← psdRangeProj_eq_psdInvSqrt_mul_psdSqrt hE]
    _ = psdRangeProj E := by
      rw [psdInvSqrt_mul_psdRangeProj hE, psdRangeProj_eq_psdInvSqrt_mul_psdSqrt hE]

/-- For positive-semidefinite `E`, `E * psdPinv E = psdRangeProj E`. -/
theorem self_mul_psdPinv {E : Matrix ι ι ℝ} (hE : E.PosSemidef) :
    E * psdPinv E = psdRangeProj E := by
  rw [mul_psdPinv_comm (isSymm_of_posSemidef hE), psdPinv_mul_self hE]

/-- For positive-definite `E`, the Moore–Penrose pseudoinverse `psdPinv E` coincides with the
nonsingular inverse `E⁻¹`. -/
theorem psdPinv_eq_inv_of_posDef [DecidableEq ι] {E : Matrix ι ι ℝ} (hE : E.PosDef) :
    psdPinv E = E⁻¹ := by
  exact Matrix.IsUnit.pinv_eq_inv hE.isUnit

/-- For positive-definite `E`, the pseudoinverse square root `psdInvSqrt E` coincides with
`Matrix.posDefInvSqrt E = (psdSqrt E)⁻¹`. -/
theorem psdInvSqrt_eq_posDefInvSqrt_of_posDef [DecidableEq ι] {E : Matrix ι ι ℝ}
    (hE : E.PosDef) :
    psdInvSqrt E = Matrix.posDefInvSqrt E := by
  exact Matrix.IsUnit.pinv_eq_inv hE.posDef_covSqrt.isUnit

/-- For positive-definite `E`, the range projection `psdRangeProj E` is the identity matrix `1`. -/
theorem psdRangeProj_eq_one_of_posDef [DecidableEq ι] {E : Matrix ι ι ℝ} (hE : E.PosDef) :
    psdRangeProj E = 1 := by
  rw [← psdPinv_mul_self hE.posSemidef, psdPinv_eq_inv_of_posDef hE,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE.det_pos.ne')]

/-- For positive-semidefinite `E`, the column space of `psdSqrt E` equals the column space of
`E`. -/
theorem range_psdSqrt_eq_range {E : Matrix ι ι ℝ} (hE : E.PosSemidef) :
    Set.range (psdSqrt E).mulVec = Set.range E.mulVec := by
  ext y
  simp only [Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(psdInvSqrt E).mulVec x, ?_⟩
    rw [Matrix.mulVec_mulVec]
    have hE_mul : E * psdInvSqrt E = psdSqrt E := by
      calc E * psdInvSqrt E
        _ = psdSqrt E * (psdSqrt E * psdInvSqrt E) := by
          rw [← Matrix.mul_assoc, psdSqrt_mul_self hE]
        _ = psdSqrt E * psdRangeProj E := by
          rw [← psdRangeProj_eq_psdSqrt_mul_psdInvSqrt hE]
        _ = psdSqrt E := psdSqrt_mul_psdRangeProj hE
    rw [hE_mul]
  · rintro ⟨x, rfl⟩
    refine ⟨(psdSqrt E).mulVec x, ?_⟩
    rw [Matrix.mulVec_mulVec, psdSqrt_mul_self hE]

/-- The range projection `psdRangeProj E` fixes every vector in the column space of a
positive-semidefinite matrix `E`. -/
theorem psdRangeProj_mulVec_of_mem_range {E : Matrix ι ι ℝ} (hE : E.PosSemidef)
    {x : ι → ℝ} (hx : x ∈ Set.range E.mulVec) :
    (psdRangeProj E).mulVec x = x := by
  rcases hx with ⟨z, rfl⟩
  rw [Matrix.mulVec_mulVec, psdRangeProj_mul_self_right hE]

end MatrixDefinitions

/-! ### Spectral characterizations of `psdSqrt`, `psdPinv`, `psdInvSqrt`, and `psdRangeProj` -/

section SpectralCharacterizations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]

/-- Every eigenvalue in a sorted orthogonal eigendecomposition of a positive-semidefinite matrix
`E` is nonnegative. -/
theorem eigenvalues_nonneg_of_posSemidef {E U : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hE : E.PosSemidef) (heig : Matrix.IsSortedEigenDecomp E lam U) (i : ι) :
    0 ≤ lam i := by
  rcases heig with ⟨hU, _, hdecomp⟩
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  have hdiag_eq : Uᵀ * E * U = Matrix.diagonal lam := by
    rw [hdecomp]
    calc Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U
      _ = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  have hpsd : (Matrix.diagonal lam).PosSemidef := by
    rw [← hdiag_eq]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hE.conjTranspose_mul_mul_same U
  simpa using hpsd.diag_nonneg (i := i)

/-- Spectral decomposition formula `psdSqrt E = U * diag(√λ) * Uᵀ` for positive-semidefinite
`E`. -/
theorem psdSqrt_eq_of_isSortedEigenDecomp {E U : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hE : E.PosSemidef) (heig : Matrix.IsSortedEigenDecomp E lam U) :
    psdSqrt E = U * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Uᵀ := by
  have hnn : ∀ i, 0 ≤ lam i := eigenvalues_nonneg_of_posSemidef hE heig
  rcases heig with ⟨hU, _, hdecomp⟩
  let B := U * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Uᵀ
  have hBpsd : B.PosSemidef := by
    have hd : (Matrix.diagonal fun i ↦ Real.sqrt (lam i)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun _ ↦ Real.sqrt_nonneg _
    simpa only [B, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hd.mul_mul_conjTranspose_same U
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  have hBsq : B * B = E := by
    have hd2 : Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) *
        Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) = Matrix.diagonal lam := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Real.mul_self_sqrt (hnn i)]
      · simp [hij]
    calc B * B
      _ = U * (Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ Real.sqrt (lam i))) * Uᵀ := by
        simp only [B, Matrix.mul_assoc]
      _ = E := by rw [hUtU, Matrix.mul_one, hd2, ← hdecomp]
  exact ((hE.eq_covSqrt_iff hBpsd).mpr hBsq).symm

omit [Preorder ι] in
private lemma isMoorePenroseInverse_orthogonal_conjugate_diagonal
    {U : Matrix ι ι ℝ} (hU : U ∈ Matrix.orthogonalGroup ι ℝ)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    Matrix.IsMoorePenroseInverse (U * Matrix.diagonal d * Uᵀ)
      (U * Matrix.diagonal (fun i ↦ if 0 < d i then (d i)⁻¹ else 0) * Uᵀ) := by
  let dp : ι → ℝ := fun i ↦ if 0 < d i then (d i)⁻¹ else 0
  let p : ι → ℝ := fun i ↦ if 0 < d i then 1 else 0
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  have hddp : Matrix.diagonal d * Matrix.diagonal dp = Matrix.diagonal p := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, dp, p]
      split_ifs with hpos
      · exact mul_inv_cancel₀ hpos.ne'
      · exact mul_zero _
    · simp [hij]
  have hdpd : Matrix.diagonal dp * Matrix.diagonal d = Matrix.diagonal p := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, dp, p]
      split_ifs with hpos
      · exact inv_mul_cancel₀ hpos.ne'
      · exact zero_mul _
    · simp [hij]
  have hpd : Matrix.diagonal p * Matrix.diagonal d = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, p]
      split_ifs with hpos
      · exact one_mul _
      · have h0 : d i = 0 := le_antisymm (not_lt.mp hpos) (hd i)
        simp [h0]
    · simp [hij]
  have hpdp : Matrix.diagonal p * Matrix.diagonal dp = Matrix.diagonal dp := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, dp, p]
      split_ifs <;> ring
    · simp [hij]
  have hAG : (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal dp * Uᵀ) =
      U * Matrix.diagonal p * Uᵀ := by
    calc (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal dp * Uᵀ)
      _ = U * (Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal dp) * Uᵀ := by
        simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal p * Uᵀ := by rw [hUtU, Matrix.mul_one, hddp]
  have hGA : (U * Matrix.diagonal dp * Uᵀ) * (U * Matrix.diagonal d * Uᵀ) =
      U * Matrix.diagonal p * Uᵀ := by
    calc (U * Matrix.diagonal dp * Uᵀ) * (U * Matrix.diagonal d * Uᵀ)
      _ = U * (Matrix.diagonal dp * (Uᵀ * U) * Matrix.diagonal d) * Uᵀ := by
        simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal p * Uᵀ := by rw [hUtU, Matrix.mul_one, hdpd]
  have hsymP : (U * Matrix.diagonal p * Uᵀ).IsHermitian := by
    change (U * Matrix.diagonal p * Uᵀ)ᵀ = U * Matrix.diagonal p * Uᵀ
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, hAG.symm ▸ hsymP, hGA.symm ▸ hsymP⟩
  · calc (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal dp * Uᵀ) *
          (U * Matrix.diagonal d * Uᵀ)
      _ = (U * Matrix.diagonal p * Uᵀ) * (U * Matrix.diagonal d * Uᵀ) := by rw [hAG]
      _ = U * (Matrix.diagonal p * (Uᵀ * U) * Matrix.diagonal d) * Uᵀ := by
        simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * Uᵀ := by rw [hUtU, Matrix.mul_one, hpd]
  · calc (U * Matrix.diagonal dp * Uᵀ) * (U * Matrix.diagonal d * Uᵀ) *
          (U * Matrix.diagonal dp * Uᵀ)
      _ = (U * Matrix.diagonal p * Uᵀ) * (U * Matrix.diagonal dp * Uᵀ) := by rw [hGA]
      _ = U * (Matrix.diagonal p * (Uᵀ * U) * Matrix.diagonal dp) * Uᵀ := by
        simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal dp * Uᵀ := by rw [hUtU, Matrix.mul_one, hpdp]

/-- Spectral decomposition formula
`psdPinv E = U * diag(if 0 < λ_i then λ_i⁻¹ else 0) * Uᵀ` for positive-semidefinite `E`. -/
theorem psdPinv_eq_of_isSortedEigenDecomp {E U : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hE : E.PosSemidef) (heig : Matrix.IsSortedEigenDecomp E lam U) :
    psdPinv E = U * Matrix.diagonal (fun i ↦ if 0 < lam i then (lam i)⁻¹ else 0) * Uᵀ := by
  have hnn : ∀ i, 0 ≤ lam i := eigenvalues_nonneg_of_posSemidef hE heig
  rw [psdPinv, Matrix.pinv_eq_iff_isMoorePenroseInverse, heig.2.2]
  exact isMoorePenroseInverse_orthogonal_conjugate_diagonal heig.1 hnn

/-- Spectral decomposition formula
`psdInvSqrt E = U * diag(if 0 < λ_i then (√λ_i)⁻¹ else 0) * Uᵀ` for positive-semidefinite `E`. -/
theorem psdInvSqrt_eq_of_isSortedEigenDecomp {E U : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hE : E.PosSemidef) (heig : Matrix.IsSortedEigenDecomp E lam U) :
    psdInvSqrt E =
      U * Matrix.diagonal (fun i ↦ if 0 < lam i then (Real.sqrt (lam i))⁻¹ else 0) * Uᵀ := by
  have hsqrt := psdSqrt_eq_of_isSortedEigenDecomp hE heig
  have hMP := isMoorePenroseInverse_orthogonal_conjugate_diagonal heig.1
    (fun i ↦ Real.sqrt_nonneg (lam i))
  have hcond : (fun i ↦ if 0 < Real.sqrt (lam i) then (Real.sqrt (lam i))⁻¹ else 0) =
      (fun i ↦ if 0 < lam i then (Real.sqrt (lam i))⁻¹ else 0) := by
    ext i
    simp only [Real.sqrt_pos]
  rw [hcond] at hMP
  rw [psdInvSqrt_eq_psdPinv_psdSqrt, psdPinv, Matrix.pinv_eq_iff_isMoorePenroseInverse, hsqrt]
  exact hMP

/-- Spectral decomposition formula
`psdRangeProj E = U * diag(if 0 < λ_i then 1 else 0) * Uᵀ` for positive-semidefinite `E`. -/
theorem psdRangeProj_eq_of_isSortedEigenDecomp {E U : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hE : E.PosSemidef) (heig : Matrix.IsSortedEigenDecomp E lam U) :
    psdRangeProj E = U * Matrix.diagonal (fun i ↦ if 0 < lam i then 1 else 0) * Uᵀ := by
  rw [← psdPinv_mul_self hE, psdPinv_eq_of_isSortedEigenDecomp hE heig]
  rcases heig with ⟨hU, _, hdecomp⟩
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  have hdpd : Matrix.diagonal (fun i ↦ if 0 < lam i then (lam i)⁻¹ else 0) *
      Matrix.diagonal lam = Matrix.diagonal (fun i ↦ if 0 < lam i then 1 else 0) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
      split_ifs with hpos
      · exact inv_mul_cancel₀ hpos.ne'
      · exact zero_mul _
    · simp [hij]
  rw [hdecomp]
  calc (U * Matrix.diagonal (fun i ↦ if 0 < lam i then (lam i)⁻¹ else 0) * Uᵀ) *
        (U * Matrix.diagonal lam * Uᵀ)
    _ = U * (Matrix.diagonal (fun i ↦ if 0 < lam i then (lam i)⁻¹ else 0) *
          (Uᵀ * U) * Matrix.diagonal lam) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i ↦ if 0 < lam i then 1 else 0) * Uᵀ := by
      rw [hUtU, Matrix.mul_one, hdpd]

end SpectralCharacterizations

/-! ### Canonical sorted eigenvalues and eigenvectors on `Fin n` -/

section SortedEigen

variable {n : ℕ}

/-- The canonical antitone eigenvalue profile $\lambda_1(M) \ge \dots \ge \lambda_n(M)$ of a
symmetric matrix $M \in \mathbb{R}^{n \times n}$ (0-indexed on `Fin n`). -/
noncomputable def sortedEigenvalue (M : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  if hM : M.IsSymm then (Matrix.IsHermitian.exists_isSortedEigenDecomp hM).choose else 0

/-- Definitional unfolding of `sortedEigenvalue`. -/
theorem sortedEigenvalue_def (M : Matrix (Fin n) (Fin n) ℝ) :
    sortedEigenvalue M =
      if hM : M.IsSymm then (Matrix.IsHermitian.exists_isSortedEigenDecomp hM).choose else 0 := by
  rfl

/-- An associated orthogonal matrix of eigenvectors $U = [u_1(M), \dots, u_n(M)]$ satisfying
$M = U \mathrm{diag}(\lambda(M)) U^T$. -/
noncomputable def sortedEigenmatrix (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  if hM : M.IsSymm then
    (Matrix.IsHermitian.exists_isSortedEigenDecomp hM).choose_spec.choose
  else 1

/-- Definitional unfolding of `sortedEigenmatrix`. -/
theorem sortedEigenmatrix_def (M : Matrix (Fin n) (Fin n) ℝ) :
    sortedEigenmatrix M =
      if hM : M.IsSymm then
        (Matrix.IsHermitian.exists_isSortedEigenDecomp hM).choose_spec.choose
      else 1 := by
  rfl

/-- The $l$-th canonical unit eigenvector $u_l(M)$ (the $l$-th column of `sortedEigenmatrix M`). -/
noncomputable def sortedEigenvector (M : Matrix (Fin n) (Fin n) ℝ) (l : Fin n) : Fin n → ℝ :=
  fun i ↦ sortedEigenmatrix M i l

/-- Definitional unfolding of `sortedEigenvector`. -/
theorem sortedEigenvector_def (M : Matrix (Fin n) (Fin n) ℝ) (l : Fin n) :
    sortedEigenvector M l = fun i ↦ sortedEigenmatrix M i l := by
  rfl

@[simp, grind =]
theorem sortedEigenvector_apply (M : Matrix (Fin n) (Fin n) ℝ) (l i : Fin n) :
    sortedEigenvector M l i = sortedEigenmatrix M i l := by
  rfl

/-- For any symmetric matrix `M : Matrix (Fin n) (Fin n) ℝ`, `(sortedEigenvalue M,
sortedEigenmatrix M)` forms a sorted orthogonal eigendecomposition of `M`. -/
theorem isSortedEigenDecomp_sortedEigenmatrix {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    Matrix.IsSortedEigenDecomp M (sortedEigenvalue M) (sortedEigenmatrix M) := by
  unfold sortedEigenvalue sortedEigenmatrix
  rw [dite_eq_left_of_eq_true (eq_true hM), dite_eq_left_of_eq_true (eq_true hM)]
  exact (Matrix.IsHermitian.exists_isSortedEigenDecomp hM).choose_spec.choose_spec

/-- Any sorted orthogonal eigendecomposition of `M` has eigenvalue profile equal to
`sortedEigenvalue M`. -/
theorem sortedEigenvalue_eq_of_isSortedEigenDecomp {M U : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (heig : Matrix.IsSortedEigenDecomp M lam U) :
    sortedEigenvalue M = lam := by
  have hM : M.IsSymm := by
    rw [Matrix.IsSymm, heig.2.2]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  exact (isSortedEigenDecomp_sortedEigenmatrix hM).lam_unique heig

/-- The sorted eigenvalues `sortedEigenvalue M` of a symmetric matrix `M` are antitone. -/
theorem sortedEigenvalue_antitone {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    Antitone (sortedEigenvalue M) := by
  exact (isSortedEigenDecomp_sortedEigenmatrix hM).2.1

/-- The eigenmatrix `sortedEigenmatrix M` of a symmetric matrix `M` belongs to the orthogonal
group. -/
theorem sortedEigenmatrix_mem_orthogonalGroup {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    sortedEigenmatrix M ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  exact (isSortedEigenDecomp_sortedEigenmatrix hM).1

/-- Spectral reconstruction `sortedEigenmatrix M * diag(sortedEigenvalue M) *
(sortedEigenmatrix M)ᵀ = M`. -/
theorem sortedEigenmatrix_mul_diagonal_mul_transpose {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) :
    sortedEigenmatrix M * Matrix.diagonal (sortedEigenvalue M) * (sortedEigenmatrix M)ᵀ = M := by
  exact (isSortedEigenDecomp_sortedEigenmatrix hM).2.2.symm

/-- Diagonalization `(sortedEigenmatrix M)ᵀ * M * sortedEigenmatrix M =
diag(sortedEigenvalue M)`. -/
theorem transpose_sortedEigenmatrix_mul_mul_sortedEigenmatrix {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) :
    (sortedEigenmatrix M)ᵀ * M * sortedEigenmatrix M =
      Matrix.diagonal (sortedEigenvalue M) := by
  have hUtU : (sortedEigenmatrix M)ᵀ * sortedEigenmatrix M = 1 := by
    have h := sortedEigenmatrix_mem_orthogonalGroup hM
    rwa [Matrix.mem_orthogonalGroup_iff'] at h
  nth_rw 2 [← sortedEigenmatrix_mul_diagonal_mul_transpose hM]
  calc (sortedEigenmatrix M)ᵀ *
        (sortedEigenmatrix M * Matrix.diagonal (sortedEigenvalue M) * (sortedEigenmatrix M)ᵀ) *
        sortedEigenmatrix M
    _ = ((sortedEigenmatrix M)ᵀ * sortedEigenmatrix M) *
          Matrix.diagonal (sortedEigenvalue M) *
          ((sortedEigenmatrix M)ᵀ * sortedEigenmatrix M) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (sortedEigenvalue M) := by
      rw [hUtU, Matrix.one_mul, Matrix.mul_one]

/-- Eigenvector equation `M *ᵥ sortedEigenvector M l = sortedEigenvalue M l • sortedEigenvector M l`
for every `l : Fin n`. -/
theorem mulVec_sortedEigenvector {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (l : Fin n) :
    M.mulVec (sortedEigenvector M l) = sortedEigenvalue M l • sortedEigenvector M l := by
  have hUtU : (sortedEigenmatrix M)ᵀ * sortedEigenmatrix M = 1 := by
    have h := sortedEigenmatrix_mem_orthogonalGroup hM
    rwa [Matrix.mem_orthogonalGroup_iff'] at h
  have hMU : M * sortedEigenmatrix M =
      sortedEigenmatrix M * Matrix.diagonal (sortedEigenvalue M) := by
    nth_rw 1 [← sortedEigenmatrix_mul_diagonal_mul_transpose hM]
    calc sortedEigenmatrix M * Matrix.diagonal (sortedEigenvalue M) *
          (sortedEigenmatrix M)ᵀ * sortedEigenmatrix M
      _ = sortedEigenmatrix M * Matrix.diagonal (sortedEigenvalue M) *
            ((sortedEigenmatrix M)ᵀ * sortedEigenmatrix M) := by
        simp only [Matrix.mul_assoc]
      _ = sortedEigenmatrix M * Matrix.diagonal (sortedEigenvalue M) := by
        rw [hUtU, Matrix.mul_one]
  ext i
  have hentry : (M * sortedEigenmatrix M) i l =
      sortedEigenmatrix M i l * sortedEigenvalue M l := by
    rw [hMU, Matrix.mul_diagonal]
  rw [Matrix.mul_apply] at hentry
  simpa only [Matrix.mulVec, dotProduct, sortedEigenvector_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm] using hentry

/-- Orthonormality of the canonical eigenvectors `sortedEigenvector M l₁` and
`sortedEigenvector M l₂`. -/
theorem dotProduct_sortedEigenvector {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (l₁ l₂ : Fin n) :
    dotProduct (sortedEigenvector M l₁) (sortedEigenvector M l₂) =
      if l₁ = l₂ then 1 else 0 := by
  have hUtU : (sortedEigenmatrix M)ᵀ * sortedEigenmatrix M = 1 := by
    have h := sortedEigenmatrix_mem_orthogonalGroup hM
    rwa [Matrix.mem_orthogonalGroup_iff'] at h
  have h := congrArg (fun A ↦ A l₁ l₂) hUtU
  simpa only [dotProduct, sortedEigenvector_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.one_apply] using h

/-- Each canonical eigenvector `sortedEigenvector M l` has unit Euclidean norm. -/
@[simp, grind =]
theorem dotProduct_sortedEigenvector_self {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (l : Fin n) :
    dotProduct (sortedEigenvector M l) (sortedEigenvector M l) = 1 := by
  simp [dotProduct_sortedEigenvector hM]

/-- Distinct canonical eigenvectors `sortedEigenvector M l₁` and `sortedEigenvector M l₂` are
orthogonal. -/
theorem dotProduct_sortedEigenvector_of_ne {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    {l₁ l₂ : Fin n} (h : l₁ ≠ l₂) :
    dotProduct (sortedEigenvector M l₁) (sortedEigenvector M l₂) = 0 := by
  simp [dotProduct_sortedEigenvector hM, h]

/-- Every sorted eigenvalue of a positive-semidefinite matrix `M` is nonnegative. -/
theorem sortedEigenvalue_nonneg_of_posSemidef {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (l : Fin n) :
    0 ≤ sortedEigenvalue M l := by
  exact eigenvalues_nonneg_of_posSemidef hM
    (isSortedEigenDecomp_sortedEigenmatrix (isSymm_of_posSemidef hM)) l

/-- The trace of a symmetric matrix `M` equals the sum of its sorted eigenvalues. -/
theorem trace_eq_sum_sortedEigenvalue {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    M.trace = ∑ l : Fin n, sortedEigenvalue M l := by
  have hUUt : sortedEigenmatrix M * (sortedEigenmatrix M)ᵀ = 1 := by
    have h := sortedEigenmatrix_mem_orthogonalGroup hM
    rwa [Matrix.mem_orthogonalGroup_iff] at h
  calc M.trace
    _ = ((sortedEigenmatrix M * (sortedEigenmatrix M)ᵀ) * M).trace := by
      rw [hUUt, Matrix.one_mul]
    _ = ((sortedEigenmatrix M)ᵀ * M * sortedEigenmatrix M).trace := by
      rw [Matrix.mul_assoc,
        Matrix.trace_mul_comm (sortedEigenmatrix M) ((sortedEigenmatrix M)ᵀ * M)]
    _ = (Matrix.diagonal (sortedEigenvalue M)).trace :=
      congrArg Matrix.trace (transpose_sortedEigenmatrix_mul_mul_sortedEigenmatrix hM)
    _ = ∑ l : Fin n, sortedEigenvalue M l := Matrix.trace_diagonal _

private lemma dotProduct_mulVec_eq_sum_sortedEigenvalue {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (v : Fin n → ℝ) :
    dotProduct v (M.mulVec v) =
      ∑ l : Fin n, sortedEigenvalue M l * (((sortedEigenmatrix M)ᵀ.mulVec v) l) ^ 2 := by
  let U := sortedEigenmatrix M
  let lam := sortedEigenvalue M
  have hdecomp : M = U * Matrix.diagonal lam * Uᵀ :=
    (sortedEigenmatrix_mul_diagonal_mul_transpose hM).symm
  calc dotProduct v (M.mulVec v)
    _ = dotProduct v ((U * (Matrix.diagonal lam * Uᵀ)).mulVec v) := by
      rw [hdecomp, Matrix.mul_assoc]
    _ = dotProduct (Uᵀ.mulVec v) ((Matrix.diagonal lam).mulVec (Uᵀ.mulVec v)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        ← Matrix.mulVec_mulVec]
    _ = ∑ l : Fin n, lam l * ((Uᵀ.mulVec v) l) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun l _ ↦ by ring

private lemma dotProduct_self_eq_sum_transpose_sortedEigenmatrix_mulVec_sq
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (v : Fin n → ℝ) :
    dotProduct v v = ∑ l : Fin n, (((sortedEigenmatrix M)ᵀ.mulVec v) l) ^ 2 := by
  let U := sortedEigenmatrix M
  have hUUt : U * Uᵀ = 1 := by
    have h := sortedEigenmatrix_mem_orthogonalGroup hM
    rwa [Matrix.mem_orthogonalGroup_iff] at h
  calc dotProduct v v
    _ = dotProduct v ((U * Uᵀ).mulVec v) := by rw [hUUt, Matrix.one_mulVec]
    _ = dotProduct (Uᵀ.mulVec v) (Uᵀ.mulVec v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = ∑ l : Fin n, ((Uᵀ.mulVec v) l) ^ 2 := by
      simp only [dotProduct, sq]

/-- If every eigenvalue of a symmetric matrix `M` is at least `c`, then
`c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)` for all vectors `v`. -/
theorem le_dotProduct_mulVec_of_forall_le_sortedEigenvalue {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) {c : ℝ} (hc : ∀ l : Fin n, c ≤ sortedEigenvalue M l) (v : Fin n → ℝ) :
    c * dotProduct v v ≤ dotProduct v (M.mulVec v) := by
  rw [dotProduct_mulVec_eq_sum_sortedEigenvalue hM v,
    dotProduct_self_eq_sum_transpose_sortedEigenmatrix_mulVec_sq hM v, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (hc l) (sq_nonneg _)

/-- If `0 < c` and every eigenvalue of a symmetric matrix `M` is at least `c`, then `M` is
positive definite. -/
theorem posDef_of_forall_le_sortedEigenvalue {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) {c : ℝ} (hcpos : 0 < c) (hc : ∀ l : Fin n, c ≤ sortedEigenvalue M l) :
    M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hM, fun v hv ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hvv : 0 < dotProduct v v := by
    have h1 : 0 < v i * v i := mul_self_pos.mpr hi
    have h2 : v i * v i ≤ ∑ j : Fin n, v j * v j :=
      Finset.single_le_sum (f := fun j ↦ v j * v j) (fun j _ ↦ mul_self_nonneg (v j))
        (Finset.mem_univ i)
    exact lt_of_lt_of_le h1 h2
  exact lt_of_lt_of_le (mul_pos hcpos hvv)
    (le_dotProduct_mulVec_of_forall_le_sortedEigenvalue hM hc v)

/-- Spectral formula for the inverse `M⁻¹` of a symmetric matrix with positive eigenvalues. -/
theorem inv_eq_of_forall_pos_sortedEigenvalue {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (hpos : ∀ l : Fin n, 0 < sortedEigenvalue M l) :
    M⁻¹ = sortedEigenmatrix M *
      Matrix.diagonal (fun l ↦ (sortedEigenvalue M l)⁻¹) * (sortedEigenmatrix M)ᵀ := by
  let U := sortedEigenmatrix M
  let lam := sortedEigenvalue M
  have hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ := sortedEigenmatrix_mem_orthogonalGroup hM
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  have hUUt : U * Uᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hU
  have hdd : Matrix.diagonal lam * Matrix.diagonal (fun l ↦ (lam l)⁻¹) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (hpos i).ne'
    · simp [hij]
  have hmul : M * (U * Matrix.diagonal (fun l ↦ (lam l)⁻¹) * Uᵀ) = 1 := by
    nth_rw 1 [← sortedEigenmatrix_mul_diagonal_mul_transpose hM]
    calc (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal (fun l ↦ (lam l)⁻¹) * Uᵀ)
      _ = U * (Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal (fun l ↦ (lam l)⁻¹)) * Uᵀ := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUtU, Matrix.mul_one, hdd, Matrix.mul_one, hUUt]
  exact Matrix.inv_eq_right_inv hmul

/-- If `0 < c` and every eigenvalue of a symmetric matrix `M` is at least `c`, then
`v ⬝ᵥ (M⁻¹ *ᵥ v) ≤ c⁻¹ * (v ⬝ᵥ v)` for all vectors `v`. -/
theorem dotProduct_inv_mulVec_le_of_forall_le_sortedEigenvalue {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) {c : ℝ} (hcpos : 0 < c) (hc : ∀ l : Fin n, c ≤ sortedEigenvalue M l)
    (v : Fin n → ℝ) :
    dotProduct v (M⁻¹.mulVec v) ≤ c⁻¹ * dotProduct v v := by
  let U := sortedEigenmatrix M
  let lam := sortedEigenvalue M
  have hpos : ∀ l, 0 < lam l := fun l ↦ lt_of_lt_of_le hcpos (hc l)
  have hinv := inv_eq_of_forall_pos_sortedEigenvalue hM hpos
  have hquad : dotProduct v (M⁻¹.mulVec v) =
      ∑ l : Fin n, (lam l)⁻¹ * ((Uᵀ.mulVec v) l) ^ 2 := by
    calc dotProduct v (M⁻¹.mulVec v)
      _ = dotProduct v ((U * (Matrix.diagonal (fun l ↦ (lam l)⁻¹) * Uᵀ)).mulVec v) := by
        rw [hinv, Matrix.mul_assoc]
      _ = dotProduct (Uᵀ.mulVec v)
            ((Matrix.diagonal (fun l ↦ (lam l)⁻¹)).mulVec (Uᵀ.mulVec v)) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          ← Matrix.mulVec_mulVec]
      _ = ∑ l : Fin n, (lam l)⁻¹ * ((Uᵀ.mulVec v) l) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hquad, dotProduct_self_eq_sum_transpose_sortedEigenmatrix_mulVec_sq hM v, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hcpos (hc l)) (sq_nonneg _)

/-- If `0 < c` and every eigenvalue of a symmetric matrix `M` is at least `c`, then every entry of
`M⁻¹` has absolute value at most `c⁻¹`. -/
theorem abs_inv_apply_le_of_forall_le_sortedEigenvalue {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) {c : ℝ} (hcpos : 0 < c) (hc : ∀ l : Fin n, c ≤ sortedEigenvalue M l)
    (i j : Fin n) :
    |M⁻¹ i j| ≤ c⁻¹ := by
  have hpos : ∀ l, 0 < sortedEigenvalue M l := fun l ↦ lt_of_lt_of_le hcpos (hc l)
  have hU : sortedEigenmatrix M ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    sortedEigenmatrix_mem_orthogonalGroup hM
  have hUUt : sortedEigenmatrix M * (sortedEigenmatrix M)ᵀ = 1 := by
    rwa [Matrix.mem_orthogonalGroup_iff] at hU
  have hrow : ∀ r : Fin n, ∑ l : Fin n, (sortedEigenmatrix M r l) ^ 2 = 1 := fun r ↦ by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq, Matrix.one_apply_eq] using
      congrArg (fun A ↦ A r r) hUUt
  have hsum_abs : ∑ l : Fin n, |sortedEigenmatrix M i l| * |sortedEigenmatrix M j l| ≤ 1 := by
    have h2 : 2 * (∑ l : Fin n, |sortedEigenmatrix M i l| * |sortedEigenmatrix M j l|) ≤
        (∑ l : Fin n, (sortedEigenmatrix M i l) ^ 2) +
          (∑ l : Fin n, (sortedEigenmatrix M j l) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hsq : 0 ≤ (|sortedEigenmatrix M i l| - |sortedEigenmatrix M j l|) ^ 2 := sq_nonneg _
      have hi2 : |sortedEigenmatrix M i l| ^ 2 = (sortedEigenmatrix M i l) ^ 2 :=
        sq_abs (sortedEigenmatrix M i l)
      have hj2 : |sortedEigenmatrix M j l| ^ 2 = (sortedEigenmatrix M j l) ^ 2 :=
        sq_abs (sortedEigenmatrix M j l)
      linarith
    rw [hrow i, hrow j] at h2
    linarith
  have hentry : M⁻¹ i j =
      ∑ l : Fin n,
        sortedEigenmatrix M i l * (sortedEigenvalue M l)⁻¹ * sortedEigenmatrix M j l := by
    rw [inv_eq_of_forall_pos_sortedEigenvalue hM hpos, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [hentry]
  calc |∑ l : Fin n,
        sortedEigenmatrix M i l * (sortedEigenvalue M l)⁻¹ * sortedEigenmatrix M j l|
    _ ≤ ∑ l : Fin n,
          |sortedEigenmatrix M i l * (sortedEigenvalue M l)⁻¹ * sortedEigenmatrix M j l| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l : Fin n,
          (sortedEigenvalue M l)⁻¹ * (|sortedEigenmatrix M i l| * |sortedEigenmatrix M j l|) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hpos l))]
      ring
    _ ≤ ∑ l : Fin n, c⁻¹ * (|sortedEigenmatrix M i l| * |sortedEigenmatrix M j l|) := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hcpos (hc l))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = c⁻¹ * ∑ l : Fin n, |sortedEigenmatrix M i l| * |sortedEigenmatrix M j l| :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr hcpos.le)
    _ = c⁻¹ := mul_one _

/-- For a `2 × 2` symmetric matrix `M`, a lower bound `c ≤ sortedEigenvalue M 1` on the second
(smallest) eigenvalue bounds all eigenvalues of `M` below by `c`. -/
theorem forall_le_sortedEigenvalue_of_le_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) {c : ℝ} (hc : c ≤ sortedEigenvalue M 1) (l : Fin 2) :
    c ≤ sortedEigenvalue M l := by
  fin_cases l
  · exact hc.trans (sortedEigenvalue_antitone hM (by decide : (0 : Fin 2) ≤ 1))
  · exact hc

/-- For a `2 × 2` symmetric matrix `M` with `0 < c ≤ sortedEigenvalue M 1`, `M` is positive
definite. -/
theorem posDef_of_le_sortedEigenvalue_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) {c : ℝ} (hcpos : 0 < c) (hc : c ≤ sortedEigenvalue M 1) :
    M.PosDef := by
  exact posDef_of_forall_le_sortedEigenvalue hM hcpos (forall_le_sortedEigenvalue_of_le_one hM hc)

/-- For a `2 × 2` symmetric matrix `M` with `c ≤ sortedEigenvalue M 1`,
`c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)` for all `v : Fin 2 → ℝ`. -/
theorem le_dotProduct_mulVec_of_le_sortedEigenvalue_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) {c : ℝ} (hc : c ≤ sortedEigenvalue M 1) (v : Fin 2 → ℝ) :
    c * dotProduct v v ≤ dotProduct v (M.mulVec v) := by
  exact le_dotProduct_mulVec_of_forall_le_sortedEigenvalue hM
    (forall_le_sortedEigenvalue_of_le_one hM hc) v

/-- For a `2 × 2` symmetric matrix `M` with `0 < c ≤ sortedEigenvalue M 1`,
`v ⬝ᵥ (M⁻¹ *ᵥ v) ≤ c⁻¹ * (v ⬝ᵥ v)` for all `v : Fin 2 → ℝ`. -/
theorem dotProduct_inv_mulVec_le_of_le_sortedEigenvalue_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) {c : ℝ} (hcpos : 0 < c) (hc : c ≤ sortedEigenvalue M 1) (v : Fin 2 → ℝ) :
    dotProduct v (M⁻¹.mulVec v) ≤ c⁻¹ * dotProduct v v := by
  exact dotProduct_inv_mulVec_le_of_forall_le_sortedEigenvalue hM hcpos
    (forall_le_sortedEigenvalue_of_le_one hM hc) v

/-- For a `2 × 2` symmetric matrix `M` with `0 < c ≤ sortedEigenvalue M 1`, every entry of `M⁻¹`
is bounded in absolute value by `c⁻¹`. -/
theorem abs_inv_apply_le_of_le_sortedEigenvalue_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) {c : ℝ} (hcpos : 0 < c) (hc : c ≤ sortedEigenvalue M 1) (i j : Fin 2) :
    |M⁻¹ i j| ≤ c⁻¹ := by
  exact abs_inv_apply_le_of_forall_le_sortedEigenvalue hM hcpos
    (forall_le_sortedEigenvalue_of_le_one hM hc) i j

end SortedEigen

/-! ### Lemmas EC.6 and EC.9: Column-space inclusion for eigenvectors of
$\Sigma^{1/2} E \Sigma^{1/2}$ -/

section ColumnSpaceLemmas

variable {n : ℕ}

private lemma dotProduct_mulVec_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (x : κ → ℝ) (y : ι → ℝ) :
    dotProduct (A.mulVec x) y = dotProduct x (Aᵀ.mulVec y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- For any symmetric matrix `E` and any matrix `S`, the sandwich matrix
`psdSqrt S * E * psdSqrt S` is symmetric. -/
theorem isSymm_psdSqrt_mul_mul_psdSqrt {ι : Type*} [Fintype ι]
    (S : Matrix ι ι ℝ) {E : Matrix ι ι ℝ} (hE : E.IsSymm) :
    (psdSqrt S * E * psdSqrt S).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_psdSqrt S).eq,
    hE.eq, Matrix.mul_assoc]

/-- For positive-semidefinite `E` and any matrix `S`, the sandwich matrix
`psdSqrt S * E * psdSqrt S` is positive semidefinite. -/
theorem posSemidef_psdSqrt_mul_mul_psdSqrt {ι : Type*} [Fintype ι]
    (S : Matrix ι ι ℝ) {E : Matrix ι ι ℝ} (hE : E.PosSemidef) :
    (psdSqrt S * E * psdSqrt S).PosSemidef := by
  have h1 : psdSqrt S * E * psdSqrt S = psdSqrt S * E * (psdSqrt S)ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_psdSqrt S).eq]
  rw [h1]
  exact hE.mul_mul_conjTranspose_same (psdSqrt S)

/-- For positive-semidefinite `S` and symmetric `E`, if the $l$-th sorted eigenvalue of
$M = S^{1/2} E S^{1/2}$ is strictly positive, then the corresponding eigenvector
$u_l(M)$ belongs to the column space $\mathrm{range}(S)$. -/
theorem sortedEigenvector_mem_range_of_pos {S E : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hE : E.IsSymm) {l : Fin n}
    (hl : 0 < sortedEigenvalue (psdSqrt S * E * psdSqrt S) l) :
    sortedEigenvector (psdSqrt S * E * psdSqrt S) l ∈ Set.range S.mulVec := by
  rw [← range_psdSqrt_eq_range hS]
  let M := psdSqrt S * E * psdSqrt S
  have hM : M.IsSymm := isSymm_psdSqrt_mul_mul_psdSqrt S hE
  have heig := mulVec_sortedEigenvector hM l
  refine ⟨(sortedEigenvalue M l)⁻¹ • (E * psdSqrt S).mulVec (sortedEigenvector M l), ?_⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  change (sortedEigenvalue M l)⁻¹ • M.mulVec (sortedEigenvector M l) = sortedEigenvector M l
  rw [heig, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]

/-- For positive-semidefinite `S` and symmetric `E`, if the $l$-th sorted eigenvalue of
$M = S^{1/2} E S^{1/2}$ is strictly positive, then the range projection `psdRangeProj S` fixes
`sortedEigenvector (psdSqrt S * E * psdSqrt S) l`. -/
theorem psdRangeProj_mulVec_sortedEigenvector_of_pos {S E : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hE : E.IsSymm) {l : Fin n}
    (hl : 0 < sortedEigenvalue (psdSqrt S * E * psdSqrt S) l) :
    (psdRangeProj S).mulVec (sortedEigenvector (psdSqrt S * E * psdSqrt S) l) =
      sortedEigenvector (psdSqrt S * E * psdSqrt S) l := by
  exact psdRangeProj_mulVec_of_mem_range hS (sortedEigenvector_mem_range_of_pos hS hE hl)

/-- For positive-semidefinite `S` and symmetric `E` with
$\lambda_l(S^{1/2} E S^{1/2}) > 0$, the transformed basis vector
$v_l = S^{-1/2} u_l(S^{1/2} E S^{1/2})$ has unit $S$-quadratic form
$v_l^T S v_l = 1$. -/
theorem dotProduct_psdInvSqrt_sortedEigenvector_self_of_pos {S E : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hE : E.IsSymm) {l : Fin n}
    (hl : 0 < sortedEigenvalue (psdSqrt S * E * psdSqrt S) l) :
    let u := sortedEigenvector (psdSqrt S * E * psdSqrt S) l
    dotProduct ((psdInvSqrt S).mulVec u) (S.mulVec ((psdInvSqrt S).mulVec u)) = 1 := by
  intro u
  have hM : (psdSqrt S * E * psdSqrt S).IsSymm := isSymm_psdSqrt_mul_mul_psdSqrt S hE
  calc dotProduct ((psdInvSqrt S).mulVec u) (S.mulVec ((psdInvSqrt S).mulVec u))
    _ = dotProduct u ((psdRangeProj S).mulVec u) := by
      rw [dotProduct_mulVec_left, (isSymm_psdInvSqrt S).eq, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, ← psdRangeProj_def]
    _ = dotProduct u u := by
      rw [psdRangeProj_mulVec_sortedEigenvector_of_pos hS hE hl]
    _ = 1 := dotProduct_sortedEigenvector_self hM l

/-- For positive-semidefinite `S`, symmetric `E`, and distinct indices $l_1 \ne l_2$ with
$\lambda_{l_2}(S^{1/2} E S^{1/2}) > 0$, the transformed basis vectors
$v_{l_1} = S^{-1/2} u_{l_1}$ and $v_{l_2} = S^{-1/2} u_{l_2}$ are $S$-orthogonal:
$v_{l_1}^T S v_{l_2} = 0$. -/
theorem dotProduct_psdInvSqrt_sortedEigenvector_of_ne_of_pos {S E : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hE : E.IsSymm) {l₁ l₂ : Fin n} (hne : l₁ ≠ l₂)
    (hl₂ : 0 < sortedEigenvalue (psdSqrt S * E * psdSqrt S) l₂) :
    let u₁ := sortedEigenvector (psdSqrt S * E * psdSqrt S) l₁
    let u₂ := sortedEigenvector (psdSqrt S * E * psdSqrt S) l₂
    dotProduct ((psdInvSqrt S).mulVec u₁) (S.mulVec ((psdInvSqrt S).mulVec u₂)) = 0 := by
  intro u₁ u₂
  have hM : (psdSqrt S * E * psdSqrt S).IsSymm := isSymm_psdSqrt_mul_mul_psdSqrt S hE
  calc dotProduct ((psdInvSqrt S).mulVec u₁) (S.mulVec ((psdInvSqrt S).mulVec u₂))
    _ = dotProduct u₁ ((psdRangeProj S).mulVec u₂) := by
      rw [dotProduct_mulVec_left, (isSymm_psdInvSqrt S).eq, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, ← psdRangeProj_def]
    _ = dotProduct u₁ u₂ := by
      rw [psdRangeProj_mulVec_sortedEigenvector_of_pos hS hE hl₂]
    _ = 0 := dotProduct_sortedEigenvector_of_ne hM hne

end ColumnSpaceLemmas

/-! ### Rayleigh quotient, Fan's principle, and pseudoinverse trace and projection inequalities -/

section RayleighAndFan

variable {n : ℕ}

/-- **Rayleigh quotient bound.**
For any symmetric matrix $E \in \mathbb{R}^{n \times n}$ ($n > 0$) and any vector
$v \in \mathbb{R}^n$, one has $v^T E v \le \lambda_1(E) (v^T v)$. -/
theorem rayleighQuotient_le_sortedEigenvalue_zero {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.IsSymm) (hn : 0 < n) (v : Fin n → ℝ) :
    dotProduct v (E.mulVec v) ≤ sortedEigenvalue E ⟨0, hn⟩ * dotProduct v v := by
  rw [dotProduct_mulVec_eq_sum_sortedEigenvalue hE v,
    dotProduct_self_eq_sum_transpose_sortedEigenmatrix_mulVec_sq hE v, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have h0l : (⟨0, hn⟩ : Fin n) ≤ l := Fin.mk_le_mk.mpr (Nat.zero_le l.1)
  exact mul_le_mul_of_nonneg_right (sortedEigenvalue_antitone hE h0l) (sq_nonneg _)

/-- **Rayleigh quotient bound on the unit sphere.**
For any symmetric matrix $E \in \mathbb{R}^{n \times n}$ ($n > 0$) and any unit vector
$v \in \mathbb{R}^n$ with $v^T v = 1$, one has $v^T E v \le \lambda_1(E)$. -/
theorem rayleighQuotient_le_sortedEigenvalue_zero_of_norm_eq_one {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.IsSymm) (hn : 0 < n) {v : Fin n → ℝ} (hv : dotProduct v v = 1) :
    dotProduct v (E.mulVec v) ≤ sortedEigenvalue E ⟨0, hn⟩ := by
  simpa only [hv, mul_one] using rayleighQuotient_le_sortedEigenvalue_zero hE hn v

/-- **Rayleigh quotient attainment at the principal eigenvector.**
The principal eigenvector $u_1(E) = \mathrm{sortedEigenvector}\ E\ \langle 0, hn \rangle$ has
unit norm and attains $u_1(E)^T E u_1(E) = \lambda_1(E)$. -/
theorem rayleighQuotient_sortedEigenvector_zero {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.IsSymm) (hn : 0 < n) :
    let u₀ := sortedEigenvector E ⟨0, hn⟩
    dotProduct u₀ u₀ = 1 ∧ dotProduct u₀ (E.mulVec u₀) = sortedEigenvalue E ⟨0, hn⟩ := by
  intro u₀
  refine ⟨dotProduct_sortedEigenvector_self hE ⟨0, hn⟩, ?_⟩
  rw [mulVec_sortedEigenvector hE ⟨0, hn⟩, dotProduct_smul, smul_eq_mul,
    dotProduct_sortedEigenvector_self hE ⟨0, hn⟩, mul_one]

private lemma sum_ite_lt_eq_sum_fin {p : ℕ} (hp : p ≤ n) (f : Fin n → ℝ) :
    ∑ j : Fin n, (if j.1 < p then f j else 0) =
      ∑ i : Fin p, f ⟨i.1, Nat.lt_of_lt_of_le i.2 hp⟩ := by
  let emb : Fin p ↪ Fin n :=
    ⟨fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hp⟩, fun a b h ↦ Fin.ext (Fin.mk.injEq .. ▸ h)⟩
  have hset : Finset.univ.filter (fun j : Fin n ↦ j.1 < p) = Finset.univ.map emb := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    refine ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, ?_⟩
    rintro ⟨i, rfl⟩
    exact i.2
  rw [← Finset.sum_filter, hset, Finset.sum_map]
  rfl

private lemma sum_antitone_mul_le_prefix_sum {p : ℕ} (hp : p ≤ n)
    {lam w : Fin n → ℝ} (hanti : Antitone lam)
    (hw0 : ∀ j : Fin n, 0 ≤ w j) (hw1 : ∀ j : Fin n, w j ≤ 1)
    (hsum : (∑ j : Fin n, w j = p) ∨ (∑ j : Fin n, w j ≤ p ∧ ∀ j : Fin n, 0 ≤ lam j)) :
    ∑ j : Fin n, lam j * w j ≤ ∑ i : Fin p, lam ⟨i.1, Nat.lt_of_lt_of_le i.2 hp⟩ := by
  rcases Nat.eq_zero_or_pos p with rfl | hppos
  · have hwz : ∀ j : Fin n, w j = 0 := by
      have hle0 : ∑ j : Fin n, w j ≤ 0 := by
        rcases hsum with h1 | ⟨h2, _⟩
        · simpa using h1.le
        · simpa using h2
      have h0 : ∑ j : Fin n, w j = 0 :=
        le_antisymm hle0 (Finset.sum_nonneg fun j _ ↦ hw0 j)
      intro j
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hw0 k).mp h0 j (Finset.mem_univ j)
    simp [hwz]
  let idx : Fin n := ⟨p - 1, by omega⟩
  let c : ℝ := lam idx
  have hwc : (∑ j : Fin n, w j) * c ≤ (p : ℝ) * c := by
    rcases hsum with h1 | ⟨h2, hnn⟩
    · rw [h1]
    · exact mul_le_mul_of_nonneg_right h2 (hnn idx)
  have hterm : ∀ j : Fin n,
      (lam j - c) * w j ≤ if j.1 < p then lam j - c else 0 := by
    intro j
    split_ifs with hj
    · have hjle : j ≤ idx := Fin.mk_le_mk.mpr (by omega)
      have hdiff : 0 ≤ lam j - c := sub_nonneg.mpr (hanti hjle)
      nlinarith [hw1 j]
    · have hidxle : idx ≤ j := Fin.mk_le_mk.mpr (by omega)
      have hdiff : lam j - c ≤ 0 := sub_nonpos.mpr (hanti hidxle)
      exact mul_nonpos_of_nonpos_of_nonneg hdiff (hw0 j)
  have hdecomp : ∑ j : Fin n, lam j * w j =
      (∑ j : Fin n, (lam j - c) * w j) + (∑ j : Fin n, w j) * c := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hbound : ∑ j : Fin n, (lam j - c) * w j ≤
      (∑ i : Fin p, lam ⟨i.1, Nat.lt_of_lt_of_le i.2 hp⟩) - (p : ℝ) * c := by
    calc ∑ j : Fin n, (lam j - c) * w j
      _ ≤ ∑ j : Fin n, (if j.1 < p then lam j - c else 0) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
      _ = ∑ i : Fin p, (lam ⟨i.1, Nat.lt_of_lt_of_le i.2 hp⟩ - c) :=
        sum_ite_lt_eq_sum_fin hp (fun j ↦ lam j - c)
      _ = (∑ i : Fin p, lam ⟨i.1, Nat.lt_of_lt_of_le i.2 hp⟩) - (p : ℝ) * c := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
  linarith

private lemma trace_transpose_mul_mul_eq_sum_sortedEigenvalue {p : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsSymm) (V : Matrix (Fin n) (Fin p) ℝ) :
    (Vᵀ * E * V).trace =
      ∑ j : Fin n, sortedEigenvalue E j * (∑ i : Fin p, ((Vᵀ * sortedEigenmatrix E) i j) ^ 2) := by
  have hmat : Vᵀ * E * V =
      (Vᵀ * sortedEigenmatrix E) * Matrix.diagonal (sortedEigenvalue E) *
        (Vᵀ * sortedEigenmatrix E)ᵀ := by
    nth_rw 1 [← sortedEigenmatrix_mul_diagonal_mul_transpose hE]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hmat, Matrix.trace]
  simp only [Matrix.diag_apply]
  have hdiag : ∀ i : Fin p,
      ((Vᵀ * sortedEigenmatrix E) * Matrix.diagonal (sortedEigenvalue E) *
        (Vᵀ * sortedEigenmatrix E)ᵀ) i i =
        ∑ j : Fin n, sortedEigenvalue E j * ((Vᵀ * sortedEigenmatrix E) i j) ^ 2 := fun i ↦ by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  simp_rw [hdiag]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

private lemma diag_le_one_of_isSymm_of_idempotent {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℝ} (hQsymm : Q.IsSymm) (hQidem : Q * Q = Q) (j : ι) :
    Q j j ≤ 1 := by
  have hentry : Q j j = ∑ k : ι, (Q j k) ^ 2 := by
    have h := congrArg (fun A ↦ A j j) hQidem.symm
    simp only [Matrix.mul_apply] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkj : Q k j = Q j k := by
      simpa only [Matrix.transpose_apply] using congrArg (fun A ↦ A j k) hQsymm.eq
    rw [hkj, sq]
  have hle : (Q j j) ^ 2 ≤ ∑ k : ι, (Q j k) ^ 2 :=
    Finset.single_le_sum (f := fun k ↦ (Q j k) ^ 2) (fun k _ ↦ sq_nonneg (Q j k))
      (Finset.mem_univ j)
  rw [← hentry] at hle
  nlinarith

private lemma weight_nonneg_and_le_one_and_sum_eq_trace {p : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsSymm)
    {V : Matrix (Fin n) (Fin p) ℝ} (hV : V * (Vᵀ * V) = V) :
    let D := Vᵀ * sortedEigenmatrix E
    let w : Fin n → ℝ := fun j ↦ ∑ i : Fin p, (D i j) ^ 2
    (∀ j : Fin n, 0 ≤ w j) ∧
    (∀ j : Fin n, w j ≤ 1) ∧
    (∑ j : Fin n, w j = (Vᵀ * V).trace) ∧
    ((Vᵀ * V).trace ≤ p) := by
  intro D w
  have hU : sortedEigenmatrix E ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    sortedEigenmatrix_mem_orthogonalGroup hE
  have hUUt : sortedEigenmatrix E * (sortedEigenmatrix E)ᵀ = 1 := by
    rwa [Matrix.mem_orthogonalGroup_iff] at hU
  have hDDt : D * Dᵀ = Vᵀ * V := by
    calc (Vᵀ * sortedEigenmatrix E) * (Vᵀ * sortedEigenmatrix E)ᵀ
      _ = Vᵀ * (sortedEigenmatrix E * (sortedEigenmatrix E)ᵀ) * V := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Vᵀ * V := by rw [hUUt, Matrix.mul_one]
  let Q : Matrix (Fin n) (Fin n) ℝ := Dᵀ * D
  have hQsymm : Q.IsSymm := by
    change (Dᵀ * D)ᵀ = Dᵀ * D
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hQidem : Q * Q = Q := by
    calc (Dᵀ * D) * (Dᵀ * D)
      _ = Dᵀ * ((D * Dᵀ) * D) := by simp only [Matrix.mul_assoc]
      _ = Dᵀ * ((Vᵀ * V) * (Vᵀ * sortedEigenmatrix E)) := by rw [hDDt]
      _ = Dᵀ * ((V * (Vᵀ * V))ᵀ * sortedEigenmatrix E) := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Dᵀ * D := by rw [hV]
  have hwQ : ∀ j : Fin n, w j = Q j j := fun j ↦ by
    simp only [w, Q, Matrix.mul_apply, Matrix.transpose_apply, sq]
  let P : Matrix (Fin p) (Fin p) ℝ := Vᵀ * V
  have hPsymm : P.IsSymm := by
    change (Vᵀ * V)ᵀ = Vᵀ * V
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hPidem : P * P = P := by
    calc (Vᵀ * V) * (Vᵀ * V)
      _ = Vᵀ * (V * (Vᵀ * V)) := by simp only [Matrix.mul_assoc]
      _ = Vᵀ * V := by rw [hV]
  refine ⟨fun j ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _,
    fun j ↦ hwQ j ▸ diag_le_one_of_isSymm_of_idempotent hQsymm hQidem j, ?_, ?_⟩
  · calc ∑ j : Fin n, ∑ i : Fin p, (D i j) ^ 2
      _ = ∑ i : Fin p, ∑ j : Fin n, (D i j) ^ 2 := Finset.sum_comm
      _ = (D * Dᵀ).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
      _ = (Vᵀ * V).trace := by rw [hDDt]
  · calc (Vᵀ * V).trace
      _ = ∑ i : Fin p, P i i := rfl
      _ ≤ ∑ _i : Fin p, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ diag_le_one_of_isSymm_of_idempotent hPsymm hPidem i
      _ = p := by simp

/-- **Ky Fan's trace inequality.**
For any symmetric matrix $E \in \mathbb{R}^{n \times n}$, any $p \le n$, and any matrix
$V \in \mathbb{R}^{n \times p}$ with orthonormal columns ($V^T V = I_p$), one has
$\mathrm{Tr}(V^T E V) \le \sum_{i=1}^p \lambda_i(E)$. -/
theorem fanPrinciple_trace_le {p : ℕ} (hp : p ≤ n)
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsSymm)
    {V : Matrix (Fin n) (Fin p) ℝ} (hV : Vᵀ * V = 1) :
    (Vᵀ * E * V).trace ≤ ∑ i : Fin p, sortedEigenvalue E ⟨i.1, Nat.lt_of_lt_of_le i.2 hp⟩ := by
  have hVV : V * (Vᵀ * V) = V := by rw [hV, Matrix.mul_one]
  rcases weight_nonneg_and_le_one_and_sum_eq_trace hE hVV with ⟨hw0, hw1, hsum, _⟩
  rw [hV, Matrix.trace_one, Fintype.card_fin] at hsum
  rw [trace_transpose_mul_mul_eq_sum_sortedEigenvalue hE V]
  exact sum_antitone_mul_le_prefix_sum hp (sortedEigenvalue_antitone hE) hw0 hw1 (Or.inl hsum)

/-- **Ky Fan's trace equality at the leading $p$ eigenvectors.**
The matrix $V \in \mathbb{R}^{n \times p}$ whose columns are the leading $p$ canonical
eigenvectors of $E$ satisfies $V^T V = I_p$ and $\mathrm{Tr}(V^T E V) = \sum_{i=1}^p \lambda_i(E)$.
-/
theorem fanPrinciple_trace_eq {p : ℕ} (hp : p ≤ n)
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsSymm) :
    let V : Matrix (Fin n) (Fin p) ℝ :=
      fun j i ↦ sortedEigenvector E ⟨i.1, Nat.lt_of_lt_of_le i.2 hp⟩ j
    Vᵀ * V = 1 ∧
      (Vᵀ * E * V).trace = ∑ i : Fin p, sortedEigenvalue E ⟨i.1, Nat.lt_of_lt_of_le i.2 hp⟩ := by
  intro V
  have hVtV : Vᵀ * V = 1 := by
    ext i₁ i₂
    have hdot := dotProduct_sortedEigenvector hE
      ⟨i₁.1, Nat.lt_of_lt_of_le i₁.2 hp⟩ ⟨i₂.1, Nat.lt_of_lt_of_le i₂.2 hp⟩
    change ∑ k : Fin n, V k i₁ * V k i₂ = (1 : Matrix (Fin p) (Fin p) ℝ) i₁ i₂
    change ∑ k : Fin n, V k i₁ * V k i₂ =
      if (⟨i₁.1, Nat.lt_of_lt_of_le i₁.2 hp⟩ : Fin n) = ⟨i₂.1, Nat.lt_of_lt_of_le i₂.2 hp⟩
      then 1 else 0 at hdot
    rw [hdot, Matrix.one_apply]
    by_cases hi : i₁ = i₂
    · subst hi
      simp
    · have hne : (⟨i₁.1, Nat.lt_of_lt_of_le i₁.2 hp⟩ : Fin n) ≠
          ⟨i₂.1, Nat.lt_of_lt_of_le i₂.2 hp⟩ :=
        fun h ↦ hi (Fin.ext (Fin.mk.injEq .. ▸ h))
      simp [hi, hne]
  refine ⟨hVtV, ?_⟩
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let l : Fin n := ⟨i.1, Nat.lt_of_lt_of_le i.2 hp⟩
  have hentry : (Vᵀ * E * V) i i =
      dotProduct (sortedEigenvector E l) (E.mulVec (sortedEigenvector E l)) := by
    change ∑ k : Fin n, (∑ j : Fin n, sortedEigenvector E l j * E j k) *
        sortedEigenvector E l k =
      ∑ j : Fin n, sortedEigenvector E l j * ∑ k : Fin n, E j k * sortedEigenvector E l k
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Matrix.diag_apply, hentry, mulVec_sortedEigenvector hE l, dotProduct_smul, smul_eq_mul,
    dotProduct_sortedEigenvector_self hE l, mul_one]

/-- **Generalized pseudoinverse trace inequality.**
For any positive-semidefinite matrices $S, M \in \mathbb{R}^{n \times n}$, any $p \le n$,
and any basis matrix $B \in \mathbb{R}^{n \times p}$ (of arbitrary rank $\le p$), one has
$\mathrm{Tr}\big((B^T S B)^{-1} (B^T S^{1/2} M S^{1/2} B)\big) \le
\sum_{i=1}^p \lambda_i(M)$. -/
theorem trace_psdPinv_quadratic_le_sum_sortedEigenvalue {p : ℕ} (hp : p ≤ n)
    {S M : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hM : M.PosSemidef)
    (B : Matrix (Fin n) (Fin p) ℝ) :
    (psdPinv (Bᵀ * S * B) * (Bᵀ * psdSqrt S * M * psdSqrt S * B)).trace ≤
      ∑ i : Fin p, sortedEigenvalue M ⟨i.1, Nat.lt_of_lt_of_le i.2 hp⟩ := by
  let X : Matrix (Fin n) (Fin p) ℝ := psdSqrt S * B
  have hXtX : Xᵀ * X = Bᵀ * S * B := by
    calc (psdSqrt S * B)ᵀ * (psdSqrt S * B)
      _ = Bᵀ * (psdSqrt S * psdSqrt S) * B := by
        simp only [Matrix.transpose_mul, (isSymm_psdSqrt S).eq, Matrix.mul_assoc]
      _ = Bᵀ * S * B := by rw [psdSqrt_mul_self hS]
  have hGpsd : (Xᵀ * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  let V : Matrix (Fin n) (Fin p) ℝ := X * psdInvSqrt (Xᵀ * X)
  have hVtV : Vᵀ * V = psdRangeProj (Xᵀ * X) := by
    calc (X * psdInvSqrt (Xᵀ * X))ᵀ * (X * psdInvSqrt (Xᵀ * X))
      _ = psdInvSqrt (Xᵀ * X) * (Xᵀ * X) * psdInvSqrt (Xᵀ * X) := by
        simp only [Matrix.transpose_mul, (isSymm_psdInvSqrt (Xᵀ * X)).eq, Matrix.mul_assoc]
      _ = psdRangeProj (Xᵀ * X) := rfl
  have hVV : V * (Vᵀ * V) = V := by
    calc V * (Vᵀ * V)
      _ = X * (psdInvSqrt (Xᵀ * X) * psdRangeProj (Xᵀ * X)) := by
        rw [hVtV, Matrix.mul_assoc]
      _ = V := by rw [psdInvSqrt_mul_psdRangeProj hGpsd]
  have htr_eq : (psdPinv (Bᵀ * S * B) * (Bᵀ * psdSqrt S * M * psdSqrt S * B)).trace =
      (Vᵀ * M * V).trace := by
    have hquad : Bᵀ * psdSqrt S * M * psdSqrt S * B = Xᵀ * M * X := by
      simp only [X, Matrix.transpose_mul, (isSymm_psdSqrt S).eq, Matrix.mul_assoc]
    have hV : Vᵀ * M * V = psdInvSqrt (Xᵀ * X) * (Xᵀ * M * X) * psdInvSqrt (Xᵀ * X) := by
      simp only [V, Matrix.transpose_mul, (isSymm_psdInvSqrt (Xᵀ * X)).eq, Matrix.mul_assoc]
    rw [← hXtX, hquad, ← psdInvSqrt_mul_self hGpsd, Matrix.mul_assoc,
      Matrix.trace_mul_comm (psdInvSqrt (Xᵀ * X)) (psdInvSqrt (Xᵀ * X) * (Xᵀ * M * X)),
      ← hV]
  rw [htr_eq]
  have hMsymm : M.IsSymm := isSymm_of_posSemidef hM
  rcases weight_nonneg_and_le_one_and_sum_eq_trace hMsymm hVV with
    ⟨hw0, hw1, hsum, htr_le⟩
  rw [trace_transpose_mul_mul_eq_sum_sortedEigenvalue hMsymm V]
  exact sum_antitone_mul_le_prefix_sum hp (sortedEigenvalue_antitone hMsymm) hw0 hw1
    (Or.inr ⟨hsum.trans_le htr_le, sortedEigenvalue_nonneg_of_posSemidef hM⟩)

/-- **Projection quadratic inequality.**
For any positive-semidefinite matrix $S$, any basis matrix $B$, and any vector $y$, one has
$y^T S B (B^T S B)^{-1} B^T S y \le y^T S y$. -/
theorem dotProduct_mulVec_psdPinv_quadratic_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (B : Matrix ι κ ℝ) (y : ι → ℝ) :
    dotProduct y ((S * B * psdPinv (Bᵀ * S * B) * Bᵀ * S).mulVec y) ≤
      dotProduct y (S.mulVec y) := by
  classical
  let X : Matrix ι κ ℝ := psdSqrt S * B
  have hXtX : Xᵀ * X = Bᵀ * S * B := by
    calc (psdSqrt S * B)ᵀ * (psdSqrt S * B)
      _ = Bᵀ * (psdSqrt S * psdSqrt S) * B := by
        simp only [Matrix.transpose_mul, (isSymm_psdSqrt S).eq, Matrix.mul_assoc]
      _ = Bᵀ * S * B := by rw [psdSqrt_mul_self hS]
  have hGpsd : (Xᵀ * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  let V : Matrix ι κ ℝ := X * psdInvSqrt (Xᵀ * X)
  let Q : Matrix ι ι ℝ := V * Vᵀ
  have hQsymm : Q.IsSymm := by
    change (V * Vᵀ)ᵀ = V * Vᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hVV : V * (Vᵀ * V) = V := by
    have hVtV : Vᵀ * V = psdRangeProj (Xᵀ * X) := by
      simp only [V, psdRangeProj, Matrix.transpose_mul, (isSymm_psdInvSqrt (Xᵀ * X)).eq,
        Matrix.mul_assoc]
    rw [hVtV, Matrix.mul_assoc, psdInvSqrt_mul_psdRangeProj hGpsd]
  have hQidem : Q * Q = Q := by
    calc (V * Vᵀ) * (V * Vᵀ)
      _ = (V * (Vᵀ * V)) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = Q := by rw [hVV]
  have h1Q : (1 - Q)ᵀ * (1 - Q) = 1 - Q := by
    simp only [Matrix.transpose_sub, Matrix.transpose_one, hQsymm.eq, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hQidem, sub_self, sub_zero]
  let z : ι → ℝ := (psdSqrt S).mulVec y
  have hnn : 0 ≤ dotProduct ((1 - Q).mulVec z) ((1 - Q).mulVec z) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (((1 - Q).mulVec z) i)
  have hdiff : dotProduct ((1 - Q).mulVec z) ((1 - Q).mulVec z) =
      dotProduct z z - dotProduct z (Q.mulVec z) := by
    calc dotProduct ((1 - Q).mulVec z) ((1 - Q).mulVec z)
      _ = dotProduct z (((1 - Q)ᵀ * (1 - Q)).mulVec z) := by
        rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec]
      _ = dotProduct z ((1 - Q).mulVec z) := by rw [h1Q]
      _ = dotProduct z z - dotProduct z (Q.mulVec z) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  have hzz : dotProduct z z = dotProduct y (S.mulVec y) := by
    calc dotProduct ((psdSqrt S).mulVec y) ((psdSqrt S).mulVec y)
      _ = dotProduct y ((psdSqrt S * psdSqrt S).mulVec y) := by
        rw [dotProduct_mulVec_left, (isSymm_psdSqrt S).eq, Matrix.mulVec_mulVec]
      _ = dotProduct y (S.mulVec y) := by rw [psdSqrt_mul_self hS]
  have hQmat : psdSqrt S * Q * psdSqrt S = S * B * psdPinv (Bᵀ * S * B) * Bᵀ * S := by
    have hQeq : Q = X * psdPinv (Xᵀ * X) * Xᵀ := by
      calc V * Vᵀ
        _ = X * (psdInvSqrt (Xᵀ * X) * psdInvSqrt (Xᵀ * X)) * Xᵀ := by
          simp only [V, Matrix.transpose_mul, (isSymm_psdInvSqrt (Xᵀ * X)).eq, Matrix.mul_assoc]
        _ = X * psdPinv (Xᵀ * X) * Xᵀ := by rw [psdInvSqrt_mul_self hGpsd]
    rw [hQeq, hXtX]
    calc psdSqrt S * (psdSqrt S * B * psdPinv (Bᵀ * S * B) * (psdSqrt S * B)ᵀ) * psdSqrt S
      _ = (psdSqrt S * psdSqrt S) * B * psdPinv (Bᵀ * S * B) * Bᵀ *
            (psdSqrt S * psdSqrt S) := by
        simp only [Matrix.transpose_mul, (isSymm_psdSqrt S).eq, Matrix.mul_assoc]
      _ = S * B * psdPinv (Bᵀ * S * B) * Bᵀ * S := by rw [psdSqrt_mul_self hS]
  have hzQz : dotProduct z (Q.mulVec z) =
      dotProduct y ((S * B * psdPinv (Bᵀ * S * B) * Bᵀ * S).mulVec y) := by
    calc dotProduct ((psdSqrt S).mulVec y) (Q.mulVec ((psdSqrt S).mulVec y))
      _ = dotProduct y ((psdSqrt S * Q * psdSqrt S).mulVec y) := by
        rw [dotProduct_mulVec_left, (isSymm_psdSqrt S).eq, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec]
      _ = dotProduct y ((S * B * psdPinv (Bᵀ * S * B) * Bᵀ * S).mulVec y) := by rw [hQmat]
  linarith

end RayleighAndFan

end Papers.arxiv_2608_15333
