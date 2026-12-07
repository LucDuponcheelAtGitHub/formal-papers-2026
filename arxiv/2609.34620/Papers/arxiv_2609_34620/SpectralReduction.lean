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

public import Papers.arxiv_2609_34620.StageSystem

/-!
# Kronecker Spectral Reduction and Mixed Singular-Regular Block Diagonalization

This module formalizes the modal diagonalization of the $2 \times 2$ and $2s \times 2s$ wave
blocks, the global similarity transformation $\mathcal{Q}$, the invertibility characterization of
the IRK stage preconditioner $\mathcal{P}$, and the unified mixed singular-regular global
similarity reduction of $(\mathcal{Z}^{\mathrm{prec}})^{-1} \mathcal{Z}^{\mathrm{sys}}$ and
$\mathcal{P}^{-1} \mathcal{T}$ to $s \times s$ parametric blocks $X_{\pm \theta_k}$ and
singular $\lambda_k = 0$ blocks under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_34620.scalarWaveBlockTwo`, `Papers.arxiv_2609_34620.scalarDiagTwo`,
  `Papers.arxiv_2609_34620.modeTransformTwo_mul_scalarWaveBlockTwo_mul_inv`,
  `Papers.arxiv_2609_34620.scalarWaveBlockTwo_eq_inv_mul_scalarDiagTwo_mul`: modal
  diagonalization of $\beta I_2 + \gamma \Lambda_\lambda$ for $\lambda \neq 0$.
* `Papers.arxiv_2609_34620.stageModeTransform`, `Papers.arxiv_2609_34620.redBlackEquiv`,
  `Papers.arxiv_2609_34620.redBlackPermMatrix`, `Papers.arxiv_2609_34620.modePlusMinusMatrix`,
  `Papers.arxiv_2609_34620.tildeZBlock_conj_eq_fromBlocks`,
  `Papers.arxiv_2609_34620.tildeZBlock_eq_mul_fromBlocks_mul`,
  `Papers.arxiv_2609_34620.exists_tildeZBlock_printed_orientation_ne`: Kronecker lift
  $\tilde{F}_\lambda = I_s \otimes F_\lambda$, red-black reordering $\tilde{\Pi}$, reduction of
  $\tilde{Z}_\lambda$ to $\mathrm{diag}(Z_{\lambda,+}, Z_{\lambda,-})$, and orientation erratum
  witness.
* `Papers.arxiv_2609_34620.globalBlockEquiv`, `Papers.arxiv_2609_34620.localModeSimilarity`,
  `Papers.arxiv_2609_34620.globalSimilarityMatrix`,
  `Papers.arxiv_2609_34620.isUnit_globalSimilarityMatrix`,
  `Papers.arxiv_2609_34620.singularModeBlock`, `Papers.arxiv_2609_34620.modePrecondBlock`,
  `Papers.arxiv_2609_34620.redBlackPermMatrix_transpose_mul_tildeZBlock_zero`,
  `Papers.arxiv_2609_34620.fromBlocks_precond_inv_mul_stage`,
  `Papers.arxiv_2609_34620.kroneckerWaveBlock_inv_mul_eq_conj`,
  `Papers.arxiv_2609_34620.isUnit_irkPreconditioner_iff`,
  `Papers.arxiv_2609_34620.irkPreconditioner_inv_mul_irkStageMatrix_mixed_eq_conj`,
  `Papers.arxiv_2609_34620.irkPreconditioner_inv_mul_irkStageMatrix_eq_conj`: invertibility and
  unified mixed singular-regular similarity reduction of $\mathcal{P}^{-1} \mathcal{T}$.

## Source correspondence

* Eq. (13): `scalarWaveBlockTwo`,
  `scalarDiagTwo`, `modeTransformTwo_mul_scalarWaveBlockTwo_mul_inv`,
  `scalarWaveBlockTwo_eq_inv_mul_scalarDiagTwo_mul`.
* Eq. (14): `stageModeTransform`, `redBlackEquiv`,
  `redBlackPermMatrix`, `modePlusMinusMatrix`, `tildeZBlock_conj_eq_fromBlocks`,
  `tildeZBlock_eq_mul_fromBlocks_mul`, `exists_tildeZBlock_printed_orientation_ne`.
* Eq. (15), Eq. (16): `globalBlockEquiv`, `localModeSimilarity`,
  `globalSimilarityMatrix`, `isUnit_globalSimilarityMatrix`, `kroneckerWaveBlock_inv_mul_eq_conj`,
  `isUnit_irkPreconditioner_iff`, `irkPreconditioner_inv_mul_irkStageMatrix_eq_conj`.
* Eq. (17), Eq. (21): `singularModeBlock`, `modePrecondBlock`,
  `redBlackPermMatrix_transpose_mul_tildeZBlock_zero`, `fromBlocks_precond_inv_mul_stage`,
  `irkPreconditioner_inv_mul_irkStageMatrix_mixed_eq_conj`.

## Formalization Notes

* In the unnumbered display (line 298), Eq. (14) (line 310), and $\mathcal{F}$ (line 333) of
  Section 2 (`arXiv:2609.34620v1`), the conjugation writes
  $\tilde{F}_{\lambda_k}^{-1} \tilde{Z}_{\lambda_k} \tilde{F}_{\lambda_k}$ and
  $(\tilde{F}_{\lambda_k} \tilde{\Pi})^{-1} \tilde{Z}_{\lambda_k} \tilde{F}_{\lambda_k}
  \tilde{\Pi}$; consistent with Eq. (13),
  the block-diagonalizing conjugation is
  $\tilde{\Pi}^\top (\tilde{F}_{\lambda_k} \tilde{Z}_{\lambda_k} \tilde{F}_{\lambda_k}^{-1})
  \tilde{\Pi} = \mathrm{diag}(Z_{\lambda_k,+}, Z_{\lambda_k,-})$, i.e. similarity by
  $\tilde{F}_{\lambda_k}^{-1} \tilde{\Pi}$ (`tildeZBlock_conj_eq_fromBlocks`, disproof witness
  `exists_tildeZBlock_printed_orientation_ne`).
-/

public section

open Matrix
open scoped BigOperators Kronecker

namespace Papers.arxiv_2609_34620

/-! ### 1. $2 \times 2$ Scalar Modal Block Diagonalization -/

/-- The $2 \times 2$ scalar modal companion block
$\beta I_2 + \gamma \Lambda_\lambda = \begin{bmatrix} \beta & \gamma \\ -\gamma \lambda & \beta
\end{bmatrix}$. -/
def scalarWaveBlockTwo {R : Type*} [Ring R] (β γ lam : R) : Matrix (Fin 2) (Fin 2) R :=
  β • 1 + γ • modeAntidiagTwo lam

theorem scalarWaveBlockTwo_def {R : Type*} [Ring R] (β γ lam : R) :
    scalarWaveBlockTwo β γ lam = β • 1 + γ • modeAntidiagTwo lam := by rfl

@[simp, grind =]
theorem scalarWaveBlockTwo_apply {R : Type*} [Ring R] (β γ lam : R) (i j : Fin 2) :
    scalarWaveBlockTwo β γ lam i j =
      β * (1 : Matrix (Fin 2) (Fin 2) R) i j + γ * modeAntidiagTwo lam i j := by rfl

/-- The $2 \times 2$ diagonal modal matrix
$\mathrm{diag}(\beta + \mathbf{i} \gamma \lambda^{1/2}, \beta - \mathbf{i} \gamma \lambda^{1/2})$
over $\mathbb{C}$. -/
noncomputable def scalarDiagTwo (β γ lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![β + Complex.I * γ * lam ^ (1 / 2 : ℂ), β - Complex.I * γ * lam ^ (1 / 2 : ℂ)]

theorem scalarDiagTwo_def (β γ lam : ℂ) :
    scalarDiagTwo β γ lam =
      Matrix.diagonal
        ![β + Complex.I * γ * lam ^ (1 / 2 : ℂ), β - Complex.I * γ * lam ^ (1 / 2 : ℂ)] := by rfl

@[simp, grind =]
theorem scalarDiagTwo_apply (β γ lam : ℂ) (i j : Fin 2) :
    scalarDiagTwo β γ lam i j =
      if i = j then
        ![β + Complex.I * γ * lam ^ (1 / 2 : ℂ), β - Complex.I * γ * lam ^ (1 / 2 : ℂ)] i
      else 0 := by
  rw [scalarDiagTwo_def, Matrix.diagonal_apply]

private lemma modeTransformTwo_mul_modeAntidiagTwo_mul_inv {lam : ℂ} (hlam : lam ≠ 0) :
    modeTransformTwo lam * modeAntidiagTwo lam * (modeTransformTwo lam)⁻¹ =
      Matrix.diagonal ![Complex.I * lam ^ (1 / 2 : ℂ), -Complex.I * lam ^ (1 / 2 : ℂ)] := by
  rw [inv_modeTransformTwo hlam]
  have hpow : lam ^ (-1 / 2 : ℂ) * lam = lam ^ (1 / 2 : ℂ) := by
    calc
      lam ^ (-1 / 2 : ℂ) * lam = lam ^ (-1 / 2 : ℂ) * lam ^ (1 : ℂ) := by rw [Complex.cpow_one]
      _ = lam ^ ((-1 / 2 : ℂ) + 1) := (Complex.cpow_add _ _ hlam).symm
      _ = lam ^ (1 / 2 : ℂ) := by norm_num
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, modeTransformTwo_apply, modeAntidiagTwo_apply,
      modeTransformTwoInv_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, and_self,
      and_false, false_and, Matrix.cons_val_zero]
    linear_combination (1 / 2 : ℂ) * Complex.I * hpow
  · simp only [Fin.zero_eta, Fin.mk_one, modeTransformTwo_apply, modeAntidiagTwo_apply,
      modeTransformTwoInv_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, and_self,
      and_false, false_and]
    linear_combination -(1 / 2 : ℂ) * Complex.I * hpow
  · simp only [Fin.zero_eta, Fin.mk_one, modeTransformTwo_apply, modeAntidiagTwo_apply,
      modeTransformTwoInv_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, and_self,
      and_false, false_and]
    linear_combination (1 / 2 : ℂ) * Complex.I * hpow
  · simp only [Fin.mk_one, modeTransformTwo_apply, modeAntidiagTwo_apply,
      modeTransformTwoInv_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, and_self,
      and_false, false_and, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination -(1 / 2 : ℂ) * Complex.I * hpow

/-- Conjugating the $2 \times 2$ scalar wave block $\beta I_2 + \gamma \Lambda_\lambda$ by
$F_\lambda$ produces $\mathrm{diag}(\beta + \mathbf{i} \gamma \lambda^{1/2},
\beta - \mathbf{i} \gamma \lambda^{1/2})$ for every $\lambda \neq 0$. -/
theorem modeTransformTwo_mul_scalarWaveBlockTwo_mul_inv (β γ : ℂ) {lam : ℂ} (hlam : lam ≠ 0) :
    modeTransformTwo lam * scalarWaveBlockTwo β γ lam * (modeTransformTwo lam)⁻¹ =
      scalarDiagTwo β γ lam := by
  have hFF : modeTransformTwo lam * (modeTransformTwo lam)⁻¹ = 1 := by
    rw [inv_modeTransformTwo hlam]; exact modeTransformTwo_mul_modeTransformTwoInv hlam
  rw [scalarWaveBlockTwo_def, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hFF,
    Matrix.mul_smul, Matrix.smul_mul, modeTransformTwo_mul_modeAntidiagTwo_mul_inv hlam,
    scalarDiagTwo_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Inverse-isolated modal factorization $\beta I_2 + \gamma \Lambda_\lambda =
F_\lambda^{-1} \mathrm{diag}(\beta + \mathbf{i} \gamma \lambda^{1/2},
\beta - \mathbf{i} \gamma \lambda^{1/2}) F_\lambda$ for $\lambda \neq 0$. -/
theorem scalarWaveBlockTwo_eq_inv_mul_scalarDiagTwo_mul (β γ : ℂ) {lam : ℂ} (hlam : lam ≠ 0) :
    scalarWaveBlockTwo β γ lam =
      (modeTransformTwo lam)⁻¹ * scalarDiagTwo β γ lam * modeTransformTwo lam := by
  have hinv : (modeTransformTwo lam)⁻¹ * modeTransformTwo lam = 1 := by
    rw [inv_modeTransformTwo hlam]; exact modeTransformTwoInv_mul_modeTransformTwo hlam
  rw [← modeTransformTwo_mul_scalarWaveBlockTwo_mul_inv β γ hlam]
  calc
    scalarWaveBlockTwo β γ lam = 1 * scalarWaveBlockTwo β γ lam * 1 := by simp
    _ = ((modeTransformTwo lam)⁻¹ * modeTransformTwo lam) * scalarWaveBlockTwo β γ lam *
          ((modeTransformTwo lam)⁻¹ * modeTransformTwo lam) := by rw [hinv]
    _ = (modeTransformTwo lam)⁻¹ *
          (modeTransformTwo lam * scalarWaveBlockTwo β γ lam * (modeTransformTwo lam)⁻¹) *
          modeTransformTwo lam := by simp only [Matrix.mul_assoc]

/-! ### 2. Stage-Mode $2s \times 2s$ Block Diagonalization and Red-Black Reordering -/

/-- The $2s \times 2s$ stage-modal Kronecker transform $\tilde{F}_\lambda = I_s \otimes F_\lambda$.
-/
noncomputable def stageModeTransform (σ : Type*) [DecidableEq σ] (lam : ℂ) :
    Matrix (σ × Fin 2) (σ × Fin 2) ℂ :=
  (1 : Matrix σ σ ℂ) ⊗ₖ modeTransformTwo lam

theorem stageModeTransform_def (σ : Type*) [DecidableEq σ] (lam : ℂ) :
    stageModeTransform σ lam = (1 : Matrix σ σ ℂ) ⊗ₖ modeTransformTwo lam := by rfl

@[simp, grind =]
theorem stageModeTransform_apply (σ : Type*) [DecidableEq σ] (lam : ℂ) (i j : σ × Fin 2) :
    stageModeTransform σ lam i j =
      if i.1 = j.1 then modeTransformTwo lam i.2 j.2 else 0 := by
  rcases i with ⟨a, c⟩; rcases j with ⟨b, d⟩
  by_cases hab : a = b <;> simp [stageModeTransform_def, hab]

private lemma stageModeTransform_mul_kronecker_inv {σ : Type*} [Fintype σ] [DecidableEq σ]
    {lam : ℂ} (hlam : lam ≠ 0) :
    stageModeTransform σ lam * ((1 : Matrix σ σ ℂ) ⊗ₖ modeTransformTwoInv lam) = 1 := by
  rw [stageModeTransform_def, ← Matrix.mul_kronecker_mul, one_mul,
    modeTransformTwo_mul_modeTransformTwoInv hlam, Matrix.one_kronecker_one]

private lemma kronecker_inv_mul_stageModeTransform {σ : Type*} [Fintype σ] [DecidableEq σ]
    {lam : ℂ} (hlam : lam ≠ 0) :
    ((1 : Matrix σ σ ℂ) ⊗ₖ modeTransformTwoInv lam) * stageModeTransform σ lam = 1 := by
  rw [stageModeTransform_def, ← Matrix.mul_kronecker_mul, one_mul,
    modeTransformTwoInv_mul_modeTransformTwo hlam, Matrix.one_kronecker_one]

/-- For $\lambda \neq 0$, the stage-modal Kronecker transform $\tilde{F}_\lambda$ is invertible. -/
theorem isUnit_stageModeTransform {σ : Type*} [Fintype σ] [DecidableEq σ] {lam : ℂ}
    (hlam : lam ≠ 0) : IsUnit (stageModeTransform σ lam) :=
  ⟨⟨stageModeTransform σ lam, (1 : Matrix σ σ ℂ) ⊗ₖ modeTransformTwoInv lam,
    stageModeTransform_mul_kronecker_inv hlam, kronecker_inv_mul_stageModeTransform hlam⟩, rfl⟩

/-- Explicit Kronecker inverse $\tilde{F}_\lambda^{-1} = I_s \otimes F_\lambda^{-1}$ for
$\lambda \neq 0$. -/
theorem inv_stageModeTransform {σ : Type*} [Fintype σ] [DecidableEq σ] {lam : ℂ}
    (hlam : lam ≠ 0) :
    (stageModeTransform σ lam)⁻¹ = (1 : Matrix σ σ ℂ) ⊗ₖ modeTransformTwoInv lam :=
  Matrix.inv_eq_right_inv (stageModeTransform_mul_kronecker_inv hlam)

/-- Red-black index equivalence `(σ ⊕ σ) ≃ (σ × Fin 2)` sending `Sum.inl i` to `(i, 0)` and
`Sum.inr i` to `(i, 1)`. -/
def redBlackEquiv (σ : Type*) : (σ ⊕ σ) ≃ (σ × Fin 2) where
  toFun := Sum.elim (fun i ↦ (i, 0)) (fun i ↦ (i, 1))
  invFun ic := if ic.2 = 0 then Sum.inl ic.1 else Sum.inr ic.1
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by rintro ⟨i, c⟩; fin_cases c <;> rfl

theorem redBlackEquiv_def (σ : Type*) :
    ⇑(redBlackEquiv σ) = Sum.elim (fun i ↦ (i, (0 : Fin 2))) (fun i ↦ (i, (1 : Fin 2))) := by rfl

@[simp, grind =]
theorem redBlackEquiv_inl {σ : Type*} (i : σ) : redBlackEquiv σ (Sum.inl i) = (i, 0) := by rfl

@[simp, grind =]
theorem redBlackEquiv_inr {σ : Type*} (i : σ) : redBlackEquiv σ (Sum.inr i) = (i, 1) := by rfl

@[simp, grind =]
theorem redBlackEquiv_symm_zero {σ : Type*} (i : σ) :
    (redBlackEquiv σ).symm (i, 0) = Sum.inl i := by rfl

@[simp, grind =]
theorem redBlackEquiv_symm_one {σ : Type*} (i : σ) :
    (redBlackEquiv σ).symm (i, 1) = Sum.inr i := by rfl

theorem redBlackEquiv_symm_apply {σ : Type*} (ic : σ × Fin 2) :
    (redBlackEquiv σ).symm ic = if ic.2 = 0 then Sum.inl ic.1 else Sum.inr ic.1 := by rfl

/-- Red-black permutation matrix $\tilde{\Pi}$ reordering `(σ ⊕ σ)` to `(σ × Fin 2)`. -/
def redBlackPermMatrix (R σ : Type*) [Semiring R] [DecidableEq σ] :
    Matrix (σ × Fin 2) (σ ⊕ σ) R :=
  (1 : Matrix (σ ⊕ σ) (σ ⊕ σ) R).submatrix (redBlackEquiv σ).symm id

theorem redBlackPermMatrix_def (R σ : Type*) [Semiring R] [DecidableEq σ] :
    redBlackPermMatrix R σ =
      (1 : Matrix (σ ⊕ σ) (σ ⊕ σ) R).submatrix (redBlackEquiv σ).symm id := by rfl

@[simp, grind =]
theorem redBlackPermMatrix_apply (R σ : Type*) [Semiring R] [DecidableEq σ]
    (i : σ × Fin 2) (j : σ ⊕ σ) :
    redBlackPermMatrix R σ i j = if (redBlackEquiv σ).symm i = j then 1 else 0 := by
  simp [redBlackPermMatrix_def, Matrix.one_apply]

@[simp]
theorem transpose_redBlackPermMatrix_mul_self (R σ : Type*) [Semiring R]
    [Fintype σ] [DecidableEq σ] :
    (redBlackPermMatrix R σ)ᵀ * redBlackPermMatrix R σ = 1 := by
  rw [redBlackPermMatrix_def, Matrix.transpose_submatrix, Matrix.transpose_one,
    Matrix.submatrix_mul_equiv _ _ _ (redBlackEquiv σ).symm, one_mul, Matrix.submatrix_id_id]

@[simp]
theorem redBlackPermMatrix_mul_transpose_self (R σ : Type*) [Semiring R]
    [Fintype σ] [DecidableEq σ] :
    redBlackPermMatrix R σ * (redBlackPermMatrix R σ)ᵀ = 1 := by
  have hid : (id : σ ⊕ σ → σ ⊕ σ) = ⇑(Equiv.refl _) := rfl
  rw [redBlackPermMatrix_def, Matrix.transpose_submatrix, Matrix.transpose_one, hid,
    Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _), one_mul, Matrix.submatrix_one_equiv]

private lemma mul_redBlackPermMatrix_eq_submatrix {σ R : Type*} [Semiring R]
    [Fintype σ] [DecidableEq σ] (X : Matrix (σ × Fin 2) (σ × Fin 2) R) :
    (redBlackPermMatrix R σ)ᵀ * X * redBlackPermMatrix R σ =
      X.submatrix (redBlackEquiv σ) (redBlackEquiv σ) := by
  have hX : X = (X.submatrix (redBlackEquiv σ) (redBlackEquiv σ)).submatrix
      (redBlackEquiv σ).symm (redBlackEquiv σ).symm := by ext; simp
  conv_lhs => rw [hX]
  rw [redBlackPermMatrix_def, Matrix.transpose_submatrix, Matrix.transpose_one,
    Matrix.submatrix_mul_equiv _ _ _ (redBlackEquiv σ).symm, one_mul,
    Matrix.submatrix_mul_equiv _ _ _ (redBlackEquiv σ).symm, mul_one]
  ext; simp

/-- The $s \times s$ signed modal stage matrix
$Z_{\lambda, \pm} = B \pm (\mathbf{i} \lambda^{1/2}) \Gamma$. -/
noncomputable def modePlusMinusMatrix {σ : Type*} (B Γ : Matrix σ σ ℂ) (lam : ℂ) (sgn : Bool) :
    Matrix σ σ ℂ :=
  if sgn then B + (Complex.I * lam ^ (1 / 2 : ℂ)) • Γ
  else B - (Complex.I * lam ^ (1 / 2 : ℂ)) • Γ

theorem modePlusMinusMatrix_def {σ : Type*} (B Γ : Matrix σ σ ℂ) (lam : ℂ) (sgn : Bool) :
    modePlusMinusMatrix B Γ lam sgn =
      if sgn then B + (Complex.I * lam ^ (1 / 2 : ℂ)) • Γ
      else B - (Complex.I * lam ^ (1 / 2 : ℂ)) • Γ := by rfl

@[simp, grind =]
theorem modePlusMinusMatrix_true {σ : Type*} (B Γ : Matrix σ σ ℂ) (lam : ℂ) :
    modePlusMinusMatrix B Γ lam true = B + (Complex.I * lam ^ (1 / 2 : ℂ)) • Γ := by rfl

@[simp, grind =]
theorem modePlusMinusMatrix_false {σ : Type*} (B Γ : Matrix σ σ ℂ) (lam : ℂ) :
    modePlusMinusMatrix B Γ lam false = B - (Complex.I * lam ^ (1 / 2 : ℂ)) • Γ := by rfl

/-- Stage-mode block diagonalization of $\tilde{Z}_\lambda$ for $\lambda \neq 0$: conjugating
$\tilde{Z}_\lambda$ by $\tilde{F}_\lambda$ and applying the red-black permutation $\tilde{\Pi}$
produces $\mathrm{diag}(Z_{\lambda,+}, Z_{\lambda,-})$. -/
theorem tildeZBlock_conj_eq_fromBlocks {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B Γ : Matrix σ σ ℂ) {lam : ℂ} (hlam : lam ≠ 0) :
    (redBlackPermMatrix ℂ σ)ᵀ *
        (stageModeTransform σ lam * tildeZBlock B Γ lam * (stageModeTransform σ lam)⁻¹) *
        redBlackPermMatrix ℂ σ =
      Matrix.fromBlocks (modePlusMinusMatrix B Γ lam true) 0 0
        (modePlusMinusMatrix B Γ lam false) := by
  have hFF : modeTransformTwo lam * (modeTransformTwo lam)⁻¹ = 1 := by
    rw [inv_modeTransformTwo hlam]; exact modeTransformTwo_mul_modeTransformTwoInv hlam
  have hinner :
      stageModeTransform σ lam * tildeZBlock B Γ lam * (stageModeTransform σ lam)⁻¹ =
        B ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          Γ ⊗ₖ Matrix.diagonal ![Complex.I * lam ^ (1 / 2 : ℂ),
            -Complex.I * lam ^ (1 / 2 : ℂ)] := by
    rw [inv_stageModeTransform hlam, stageModeTransform_def, ← inv_modeTransformTwo hlam,
      tildeZBlock_def, mul_add, add_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [one_mul, mul_one]
    rw [hFF, modeTransformTwo_mul_modeAntidiagTwo_mul_inv hlam]
  rw [mul_redBlackPermMatrix_eq_submatrix, hinner]
  ext (i | i) (j | j)
  · simp only [Matrix.submatrix_apply, redBlackEquiv_inl, Matrix.add_apply, Matrix.kronecker_apply,
      Matrix.one_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      Matrix.fromBlocks_apply₁₁, modePlusMinusMatrix_true, Matrix.smul_apply, smul_eq_mul,
      ↓reduceIte]
    ring
  · simp
  · simp
  · simp only [Matrix.submatrix_apply, redBlackEquiv_inr, Matrix.add_apply, Matrix.sub_apply,
      Matrix.kronecker_apply, Matrix.one_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.fromBlocks_apply₂₂, modePlusMinusMatrix_false,
      Matrix.smul_apply, smul_eq_mul, ↓reduceIte]
    ring

/-- Equivalent inverse-isolated factorization
$\tilde{Z}_\lambda = (\tilde{F}_\lambda^{-1} \tilde{\Pi}) \, \mathrm{diag}(Z_{\lambda,+},
Z_{\lambda,-}) \, (\tilde{\Pi}^\top \tilde{F}_\lambda)$ for $\lambda \neq 0$. -/
theorem tildeZBlock_eq_mul_fromBlocks_mul {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B Γ : Matrix σ σ ℂ) {lam : ℂ} (hlam : lam ≠ 0) :
    tildeZBlock B Γ lam =
      ((stageModeTransform σ lam)⁻¹ * redBlackPermMatrix ℂ σ) *
        Matrix.fromBlocks (modePlusMinusMatrix B Γ lam true) 0 0
          (modePlusMinusMatrix B Γ lam false) *
        ((redBlackPermMatrix ℂ σ)ᵀ * stageModeTransform σ lam) := by
  have hF1 : (stageModeTransform σ lam)⁻¹ * stageModeTransform σ lam = 1 := by
    rw [inv_stageModeTransform hlam]; exact kronecker_inv_mul_stageModeTransform hlam
  have hP := redBlackPermMatrix_mul_transpose_self ℂ σ
  rw [← tildeZBlock_conj_eq_fromBlocks B Γ hlam]
  set F := stageModeTransform σ lam
  set P := redBlackPermMatrix ℂ σ
  calc
    tildeZBlock B Γ lam = (F⁻¹ * F) * tildeZBlock B Γ lam * (F⁻¹ * F) := by rw [hF1]; simp
    _ = F⁻¹ * 1 * (F * tildeZBlock B Γ lam * F⁻¹) * 1 * F := by
        simp only [Matrix.mul_assoc, mul_one]
    _ = F⁻¹ * (P * Pᵀ) * (F * tildeZBlock B Γ lam * F⁻¹) * (P * Pᵀ) * F := by rw [hP]
    _ = (F⁻¹ * P) * (Pᵀ * (F * tildeZBlock B Γ lam * F⁻¹) * P) * (Pᵀ * F) := by
        simp only [Matrix.mul_assoc]

/-- Concrete $2$-stage witness ($\sigma = \mathrm{Fin}\,2$, $\lambda = 4$, $B = I_2$,
$\Gamma = -I_2$) showing that the inverted conjugation orientation
$\tilde{\Pi}^\top (\tilde{F}_\lambda^{-1} \tilde{Z}_\lambda \tilde{F}_\lambda) \tilde{\Pi}$
does not equal $\mathrm{diag}(Z_{\lambda,+}, Z_{\lambda,-})$. -/
theorem exists_tildeZBlock_printed_orientation_ne :
    let lam : ℂ := 4
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Γ : Matrix (Fin 2) (Fin 2) ℂ := -1
    lam ≠ 0 ∧
      (redBlackPermMatrix ℂ (Fin 2))ᵀ *
          ((stageModeTransform (Fin 2) lam)⁻¹ * tildeZBlock B Γ lam *
            stageModeTransform (Fin 2) lam) *
          redBlackPermMatrix ℂ (Fin 2) ≠
        Matrix.fromBlocks (modePlusMinusMatrix B Γ lam true) 0 0
          (modePlusMinusMatrix B Γ lam false) := by
  intro lam B Γ
  have hlam : lam ≠ 0 := by norm_num [lam]
  refine ⟨hlam, fun hEq ↦ ?_⟩
  rw [mul_redBlackPermMatrix_eq_submatrix] at hEq
  have hpow_half : (4 : ℂ) ^ (1 / 2 : ℂ) = 2 := by
    have h1 : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
    have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, h2, ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_eq_rpow]
    have hs : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]; norm_num
  have hpow_neg : (4 : ℂ) ^ (-1 / 2 : ℂ) = 1 / 2 := by
    have hmul : (4 : ℂ) ^ (-1 / 2 : ℂ) * (4 : ℂ) ^ (1 / 2 : ℂ) = 1 := by
      rw [← Complex.cpow_add _ _ (by norm_num)]; norm_num
    rw [hpow_half] at hmul
    linear_combination (1 / 2 : ℂ) * hmul
  have hmat :
      (stageModeTransform (Fin 2) lam)⁻¹ * tildeZBlock B Γ lam *
          stageModeTransform (Fin 2) lam =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          (modeTransformTwoInv lam * (1 - modeAntidiagTwo lam) * modeTransformTwo lam) := by
    rw [inv_stageModeTransform hlam, stageModeTransform_def, tildeZBlock_def]
    have hsub : B ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + Γ ⊗ₖ modeAntidiagTwo lam =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 - modeAntidiagTwo lam) := by
      ext ⟨a, c⟩ ⟨b, d⟩
      by_cases hab : a = b <;> fin_cases c <;> fin_cases d <;>
        simp [B, Γ, hab, sub_eq_add_neg]
    rw [hsub, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, one_mul]
  have h01 := congr_fun (congr_fun hEq (Sum.inl 0)) (Sum.inr 0)
  rw [hmat] at h01
  simp only [Matrix.submatrix_apply, redBlackEquiv_inl, redBlackEquiv_inr, Matrix.kronecker_apply,
    Matrix.one_apply, ↓reduceIte, one_mul, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] at h01
  change (modeTransformTwoInv lam * (1 - modeAntidiagTwo lam) * modeTransformTwo lam) 0 1 = 0
    at h01
  dsimp only [lam] at h01
  rw [modeTransformTwoInv_def, modeTransformTwo_def, hpow_half, hpow_neg] at h01
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, modeAntidiagTwo_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one, one_ne_zero, and_self, and_false, false_and] at h01
  have him := congr_arg Complex.im h01
  norm_num at him

/-! ### 3. Unified Preconditioned System Similarity and Spectral Properties -/

/-- Global block-reordering equivalence `((σ ⊕ σ) × n) ≃ (σ × (Fin 2 × n))` composing the
per-mode red-black equivalence with the mode-grouping equivalence. -/
def globalBlockEquiv (σ n : Type*) : ((σ ⊕ σ) × n) ≃ (σ × (Fin 2 × n)) :=
  (Equiv.prodCongrLeft fun _ ↦ redBlackEquiv σ).trans (modePermEquiv σ n)

theorem globalBlockEquiv_def (σ n : Type*) :
    globalBlockEquiv σ n =
      (Equiv.prodCongrLeft fun _ ↦ redBlackEquiv σ).trans (modePermEquiv σ n) := by rfl

@[simp, grind =]
theorem globalBlockEquiv_inl {σ n : Type*} (i : σ) (k : n) :
    globalBlockEquiv σ n (Sum.inl i, k) = (i, (0, k)) := by
  simp [globalBlockEquiv_def]

@[simp, grind =]
theorem globalBlockEquiv_inr {σ n : Type*} (i : σ) (k : n) :
    globalBlockEquiv σ n (Sum.inr i, k) = (i, (1, k)) := by
  simp [globalBlockEquiv_def]

@[simp, grind =]
theorem globalBlockEquiv_symm_apply {σ n : Type*} (y : σ × (Fin 2 × n)) :
    (globalBlockEquiv σ n).symm y =
      (if y.2.1 = 0 then Sum.inl y.1 else Sum.inr y.1, y.2.2) := by
  rcases y with ⟨a, c, k⟩
  fin_cases c <;> simp [globalBlockEquiv_def]

/-- Local $2s \times 2s$ modal transformation equal to $\tilde{\Pi}$ when $\lambda = 0$ and
$\tilde{F}_\lambda^{-1} \tilde{\Pi}$ when $\lambda \neq 0$. -/
noncomputable def localModeSimilarity {σ : Type*} [Fintype σ] [DecidableEq σ] (lam : ℂ) :
    Matrix (σ × Fin 2) (σ ⊕ σ) ℂ :=
  if lam = 0 then redBlackPermMatrix ℂ σ else (stageModeTransform σ lam)⁻¹ * redBlackPermMatrix ℂ σ

theorem localModeSimilarity_def {σ : Type*} [Fintype σ] [DecidableEq σ] (lam : ℂ) :
    localModeSimilarity (σ := σ) lam =
      if lam = 0 then redBlackPermMatrix ℂ σ
      else (stageModeTransform σ lam)⁻¹ * redBlackPermMatrix ℂ σ := by rfl

@[simp, grind =]
theorem localModeSimilarity_zero {σ : Type*} [Fintype σ] [DecidableEq σ] :
    localModeSimilarity (σ := σ) 0 = redBlackPermMatrix ℂ σ := by
  simp [localModeSimilarity_def]

theorem localModeSimilarity_of_ne_zero {σ : Type*} [Fintype σ] [DecidableEq σ] {lam : ℂ}
    (hlam : lam ≠ 0) :
    localModeSimilarity (σ := σ) lam = (stageModeTransform σ lam)⁻¹ * redBlackPermMatrix ℂ σ := by
  simp [localModeSimilarity_def, hlam]

private noncomputable def localModeSimilarityInv {σ : Type*} [Fintype σ] [DecidableEq σ]
    (lam : ℂ) : Matrix (σ ⊕ σ) (σ × Fin 2) ℂ :=
  if lam = 0 then (redBlackPermMatrix ℂ σ)ᵀ
  else (redBlackPermMatrix ℂ σ)ᵀ * stageModeTransform σ lam

private lemma localModeSimilarity_mul_inv {σ : Type*} [Fintype σ] [DecidableEq σ] (lam : ℂ) :
    localModeSimilarity (σ := σ) lam * localModeSimilarityInv (σ := σ) lam = 1 := by
  by_cases hlam : lam = 0
  · subst hlam; simp [localModeSimilarityInv]
  · simp only [localModeSimilarity_of_ne_zero hlam, localModeSimilarityInv, hlam, ↓reduceIte]
    have hF : (stageModeTransform σ lam)⁻¹ * stageModeTransform σ lam = 1 := by
      rw [inv_stageModeTransform hlam]; exact kronecker_inv_mul_stageModeTransform hlam
    calc
      (stageModeTransform σ lam)⁻¹ * redBlackPermMatrix ℂ σ *
          ((redBlackPermMatrix ℂ σ)ᵀ * stageModeTransform σ lam)
        = (stageModeTransform σ lam)⁻¹ *
            (redBlackPermMatrix ℂ σ * (redBlackPermMatrix ℂ σ)ᵀ) *
            stageModeTransform σ lam := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [redBlackPermMatrix_mul_transpose_self, Matrix.mul_one, hF]

private lemma inv_mul_localModeSimilarity {σ : Type*} [Fintype σ] [DecidableEq σ] (lam : ℂ) :
    localModeSimilarityInv (σ := σ) lam * localModeSimilarity (σ := σ) lam = 1 := by
  by_cases hlam : lam = 0
  · subst hlam; simp [localModeSimilarityInv]
  · simp only [localModeSimilarity_of_ne_zero hlam, localModeSimilarityInv, hlam, ↓reduceIte]
    have hF : stageModeTransform σ lam * (stageModeTransform σ lam)⁻¹ = 1 := by
      rw [inv_stageModeTransform hlam]; exact stageModeTransform_mul_kronecker_inv hlam
    calc
      (redBlackPermMatrix ℂ σ)ᵀ * stageModeTransform σ lam *
          ((stageModeTransform σ lam)⁻¹ * redBlackPermMatrix ℂ σ)
        = (redBlackPermMatrix ℂ σ)ᵀ *
            (stageModeTransform σ lam * (stageModeTransform σ lam)⁻¹) *
            redBlackPermMatrix ℂ σ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hF, Matrix.mul_one, transpose_redBlackPermMatrix_mul_self]

/-- Global $2Ns \times 2Ns$ similarity transformation $\mathcal{Q}$ assembling the spatial pencil
eigenvectors $\mathcal{V}$, mode-grouping permutation $\Pi$, local modal transformations, and
global block reindexing. -/
noncomputable def globalSimilarityMatrix {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] (V : Matrix n n ℂ) (lam : n → ℂ) :
    Matrix (σ × (Fin 2 × n)) (σ × (Fin 2 × n)) ℂ :=
  stageWaveBlockLift σ V * modePermMatrix ℂ σ n *
    Matrix.blockDiagonal (fun k : n ↦ localModeSimilarity (lam k)) *
    ((1 : Matrix ((σ ⊕ σ) × n) ((σ ⊕ σ) × n) ℂ).submatrix (globalBlockEquiv σ n).symm id)ᵀ

theorem globalSimilarityMatrix_def {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] (V : Matrix n n ℂ) (lam : n → ℂ) :
    globalSimilarityMatrix (σ := σ) V lam =
      stageWaveBlockLift σ V * modePermMatrix ℂ σ n *
        Matrix.blockDiagonal (fun k : n ↦ localModeSimilarity (lam k)) *
        ((1 : Matrix ((σ ⊕ σ) × n) ((σ ⊕ σ) × n) ℂ).submatrix (globalBlockEquiv σ n).symm id)ᵀ := by
  rfl

private def globalPermMatrix (R σ n : Type*) [Semiring R] [DecidableEq σ] [DecidableEq n] :
    Matrix (σ × (Fin 2 × n)) ((σ ⊕ σ) × n) R :=
  (1 : Matrix ((σ ⊕ σ) × n) ((σ ⊕ σ) × n) R).submatrix (globalBlockEquiv σ n).symm id

private lemma transpose_globalPermMatrix_mul_self (R σ n : Type*) [Semiring R]
    [Fintype σ] [DecidableEq σ] [Fintype n] [DecidableEq n] :
    (globalPermMatrix R σ n)ᵀ * globalPermMatrix R σ n = 1 := by
  dsimp only [globalPermMatrix]
  rw [Matrix.transpose_submatrix, Matrix.transpose_one,
    Matrix.submatrix_mul_equiv _ _ _ (globalBlockEquiv σ n).symm, one_mul, Matrix.submatrix_id_id]

private lemma globalPermMatrix_mul_transpose_self (R σ n : Type*) [Semiring R]
    [Fintype σ] [DecidableEq σ] [Fintype n] [DecidableEq n] :
    globalPermMatrix R σ n * (globalPermMatrix R σ n)ᵀ = 1 := by
  have hid : (id : (σ ⊕ σ) × n → (σ ⊕ σ) × n) = ⇑(Equiv.refl _) := rfl
  dsimp only [globalPermMatrix]
  rw [Matrix.transpose_submatrix, Matrix.transpose_one, hid,
    Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _), one_mul, Matrix.submatrix_one_equiv]

private lemma globalPermMatrix_mul_transpose_eq_submatrix {σ n R : Type*} [Semiring R]
    [Fintype σ] [DecidableEq σ] [Fintype n] [DecidableEq n]
    (Y : Matrix ((σ ⊕ σ) × n) ((σ ⊕ σ) × n) R) :
    globalPermMatrix R σ n * Y * (globalPermMatrix R σ n)ᵀ =
      Y.submatrix (globalBlockEquiv σ n).symm (globalBlockEquiv σ n).symm := by
  have hY : Y = Y.submatrix (Equiv.refl _) (Equiv.refl _) := by ext; rfl
  have hid : (id : (σ ⊕ σ) × n → (σ ⊕ σ) × n) = ⇑(Equiv.refl _) := rfl
  rw [globalPermMatrix, Matrix.transpose_submatrix, Matrix.transpose_one, hid]
  conv_lhs => enter [1, 2]; rw [hY]
  rw [Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _), one_mul,
    Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _), Matrix.mul_one]

private lemma stageWaveBlockLift_mul {σ n R : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [CommSemiring R] (A B : Matrix n n R) :
    stageWaveBlockLift σ A * stageWaveBlockLift σ B = stageWaveBlockLift σ (A * B) := by
  classical
  rw [stageWaveBlockLift_def, stageWaveBlockLift_def, stageWaveBlockLift_def,
    waveBlockLift_def, waveBlockLift_def, waveBlockLift_def,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, one_mul]

private lemma stageWaveBlockLift_one (σ n R : Type*) [DecidableEq σ] [DecidableEq n]
    [Semiring R] : stageWaveBlockLift σ (1 : Matrix n n R) = 1 := by
  rw [stageWaveBlockLift_def, waveBlockLift_def, Matrix.one_kronecker_one,
    Matrix.one_kronecker_one]

/-- Whenever the right pencil factor $V$ is invertible, the global similarity matrix
$\mathcal{Q} = \mathrm{globalSimilarityMatrix}\, V\, \lambda$ is invertible for any mode tuple
$\lambda$. -/
theorem isUnit_globalSimilarityMatrix {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] {V : Matrix n n ℂ} (hV : IsUnit V) (lam : n → ℂ) :
    IsUnit (globalSimilarityMatrix (σ := σ) V lam) := by
  have hVdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  let W := stageWaveBlockLift σ V
  let W' := stageWaveBlockLift σ V⁻¹
  let P := modePermMatrix ℂ σ n
  let B := Matrix.blockDiagonal (fun k : n ↦ localModeSimilarity (σ := σ) (lam k))
  let B' := Matrix.blockDiagonal (fun k : n ↦ localModeSimilarityInv (σ := σ) (lam k))
  let G := globalPermMatrix ℂ σ n
  have hWW' : W * W' = 1 := by
    dsimp only [W, W']
    rw [stageWaveBlockLift_mul, Matrix.mul_nonsing_inv V hVdet, stageWaveBlockLift_one]
  have hW'W : W' * W = 1 := by
    dsimp only [W, W']
    rw [stageWaveBlockLift_mul, Matrix.nonsing_inv_mul V hVdet, stageWaveBlockLift_one]
  have hBB' : B * B' = 1 := by
    dsimp only [B, B']
    rw [← Matrix.blockDiagonal_mul]
    have h1 : (fun k : n ↦ localModeSimilarity (σ := σ) (lam k) *
        localModeSimilarityInv (σ := σ) (lam k)) = 1 :=
      funext fun k ↦ localModeSimilarity_mul_inv (lam k)
    rw [h1, Matrix.blockDiagonal_one]
  have hB'B : B' * B = 1 := by
    dsimp only [B, B']
    rw [← Matrix.blockDiagonal_mul]
    have h1 : (fun k : n ↦ localModeSimilarityInv (σ := σ) (lam k) *
        localModeSimilarity (σ := σ) (lam k)) = 1 :=
      funext fun k ↦ inv_mul_localModeSimilarity (lam k)
    rw [h1, Matrix.blockDiagonal_one]
  refine ⟨⟨W * P * B * Gᵀ, G * B' * Pᵀ * W', ?_, ?_⟩, rfl⟩
  · calc
      (W * P * B * Gᵀ) * (G * B' * Pᵀ * W')
        = W * P * B * (Gᵀ * G) * B' * Pᵀ * W' := by simp only [Matrix.mul_assoc]
      _ = W * P * (B * B') * Pᵀ * W' := by
          rw [transpose_globalPermMatrix_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = W * (P * Pᵀ) * W' := by
          rw [hBB', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [modePermMatrix_mul_transpose_self, Matrix.mul_one, hWW']
  · calc
      (G * B' * Pᵀ * W') * (W * P * B * Gᵀ)
        = G * B' * Pᵀ * (W' * W) * P * B * Gᵀ := by simp only [Matrix.mul_assoc]
      _ = G * B' * (Pᵀ * P) * B * Gᵀ := by
          rw [hW'W, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = G * (B' * B) * Gᵀ := by
          rw [transpose_modePermMatrix_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hB'B, Matrix.mul_one, globalPermMatrix_mul_transpose_self]

/-- The $2s \times 2s$ upper-block-unitriangular singular-mode matrix
$\begin{bmatrix} I_s & h_t (\tilde{A} - A) \\ 0 & I_s \end{bmatrix}$ arising at $\lambda_k = 0$. -/
def singularModeBlock {σ R : Type*} [DecidableEq σ] [Ring R] (A tildeA : Matrix σ σ R) (ht : R) :
    Matrix (σ ⊕ σ) (σ ⊕ σ) R :=
  Matrix.fromBlocks 1 (ht • (tildeA - A)) 0 1

theorem singularModeBlock_def {σ R : Type*} [DecidableEq σ] [Ring R] (A tildeA : Matrix σ σ R)
    (ht : R) :
    singularModeBlock A tildeA ht = Matrix.fromBlocks 1 (ht • (tildeA - A)) 0 1 := by rfl

@[simp, grind =]
theorem singularModeBlock_inl_inl {σ R : Type*} [DecidableEq σ] [Ring R]
    (A tildeA : Matrix σ σ R) (ht : R) (i j : σ) :
    singularModeBlock A tildeA ht (Sum.inl i) (Sum.inl j) = (1 : Matrix σ σ R) i j := by rfl

@[simp, grind =]
theorem singularModeBlock_inl_inr {σ R : Type*} [DecidableEq σ] [Ring R]
    (A tildeA : Matrix σ σ R) (ht : R) (i j : σ) :
    singularModeBlock A tildeA ht (Sum.inl i) (Sum.inr j) = ht * (tildeA i j - A i j) := by
  simp [singularModeBlock_def]

@[simp, grind =]
theorem singularModeBlock_inr_inl {σ R : Type*} [DecidableEq σ] [Ring R]
    (A tildeA : Matrix σ σ R) (ht : R) (i j : σ) :
    singularModeBlock A tildeA ht (Sum.inr i) (Sum.inl j) = 0 := by rfl

@[simp, grind =]
theorem singularModeBlock_inr_inr {σ R : Type*} [DecidableEq σ] [Ring R]
    (A tildeA : Matrix σ σ R) (ht : R) (i j : σ) :
    singularModeBlock A tildeA ht (Sum.inr i) (Sum.inr j) = (1 : Matrix σ σ R) i j := by rfl

/-- Unified $2s \times 2s$ modal block of the preconditioned IRK stage system: equal to
`singularModeBlock A tildeA ht` when $\lambda = 0$ and $\mathrm{diag}(X_{\theta}, X_{-\theta})$
when $\lambda \neq 0$. -/
noncomputable def modePrecondBlock {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A tildeA : Matrix σ σ ℂ) (ht lam : ℂ) : Matrix (σ ⊕ σ) (σ ⊕ σ) ℂ :=
  if lam = 0 then singularModeBlock A tildeA ht
  else Matrix.fromBlocks (paramSystemMatrix A tildeA (waveTheta ht lam)) 0 0
    (paramSystemMatrix A tildeA (-waveTheta ht lam))

theorem modePrecondBlock_def {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A tildeA : Matrix σ σ ℂ) (ht lam : ℂ) :
    modePrecondBlock A tildeA ht lam =
      if lam = 0 then singularModeBlock A tildeA ht
      else Matrix.fromBlocks (paramSystemMatrix A tildeA (waveTheta ht lam)) 0 0
        (paramSystemMatrix A tildeA (-waveTheta ht lam)) := by rfl

@[simp, grind =]
theorem modePrecondBlock_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A tildeA : Matrix σ σ ℂ) (ht : ℂ) :
    modePrecondBlock A tildeA ht 0 = singularModeBlock A tildeA ht := by
  simp [modePrecondBlock_def]

theorem modePrecondBlock_of_ne_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A tildeA : Matrix σ σ ℂ) (ht : ℂ) {lam : ℂ} (hlam : lam ≠ 0) :
    modePrecondBlock A tildeA ht lam =
      Matrix.fromBlocks (paramSystemMatrix A tildeA (waveTheta ht lam)) 0 0
        (paramSystemMatrix A tildeA (-waveTheta ht lam)) := by
  simp [modePrecondBlock_def, hlam]

/-- Red-black reordering of the singular-mode block $\tilde{Z}_0$ gives the upper-block-triangular
form $\begin{bmatrix} B & \Gamma \\ 0 & B \end{bmatrix}$. -/
theorem redBlackPermMatrix_transpose_mul_tildeZBlock_zero {σ R : Type*}
    [Fintype σ] [DecidableEq σ] [Ring R] (B Γ : Matrix σ σ R) :
    (redBlackPermMatrix R σ)ᵀ * tildeZBlock B Γ 0 * redBlackPermMatrix R σ =
      Matrix.fromBlocks B Γ 0 B := by
  rw [mul_redBlackPermMatrix_eq_submatrix]
  ext (i | i) (j | j) <;> simp

/-- Explicit product $\begin{bmatrix} I_s & -h_t \tilde{A} \\ 0 & I_s \end{bmatrix}^{-1}
\begin{bmatrix} I_s & -h_t A \\ 0 & I_s \end{bmatrix} =
\begin{bmatrix} I_s & h_t (\tilde{A} - A) \\ 0 & I_s \end{bmatrix}$ for the singular mode
$\lambda_k = 0$. -/
theorem fromBlocks_precond_inv_mul_stage {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (A tildeA : Matrix σ σ R) (ht : R) :
    (Matrix.fromBlocks (1 : Matrix σ σ R) (-(ht • tildeA)) 0 (1 : Matrix σ σ R))⁻¹ *
        Matrix.fromBlocks (1 : Matrix σ σ R) (-(ht • A)) 0 (1 : Matrix σ σ R) =
      singularModeBlock A tildeA ht := by
  have hinv :
      (Matrix.fromBlocks (1 : Matrix σ σ R) (-(ht • tildeA)) 0 (1 : Matrix σ σ R))⁻¹ =
        Matrix.fromBlocks (1 : Matrix σ σ R) (ht • tildeA) 0 (1 : Matrix σ σ R) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  rw [hinv, Matrix.fromBlocks_multiply, singularModeBlock_def]
  ext (i | i) (j | j) <;> simp [sub_eq_add_neg, add_comm]

private lemma localModeSimilarityInv_mul_tildeZBlock_mul {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B Γ : Matrix σ σ ℂ) (lam : ℂ) :
    localModeSimilarityInv (σ := σ) lam * tildeZBlock B Γ lam *
        localModeSimilarity (σ := σ) lam =
      if lam = 0 then Matrix.fromBlocks B Γ 0 B
      else Matrix.fromBlocks (modePlusMinusMatrix B Γ lam true) 0 0
        (modePlusMinusMatrix B Γ lam false) := by
  by_cases hlam : lam = 0
  · subst hlam
    simpa [localModeSimilarityInv] using redBlackPermMatrix_transpose_mul_tildeZBlock_zero B Γ
  · simp only [localModeSimilarity_of_ne_zero hlam, localModeSimilarityInv, hlam, ↓reduceIte]
    have hassoc :
        (redBlackPermMatrix ℂ σ)ᵀ * stageModeTransform σ lam * tildeZBlock B Γ lam *
            ((stageModeTransform σ lam)⁻¹ * redBlackPermMatrix ℂ σ) =
          (redBlackPermMatrix ℂ σ)ᵀ *
            (stageModeTransform σ lam * tildeZBlock B Γ lam * (stageModeTransform σ lam)⁻¹) *
            redBlackPermMatrix ℂ σ := by simp only [Matrix.mul_assoc]
    rw [hassoc, tildeZBlock_conj_eq_fromBlocks B Γ hlam]

private noncomputable def leftGlobalTransform {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) (lamM lam : n → ℂ) :
    Matrix (σ × (Fin 2 × n)) (σ × (Fin 2 × n)) ℂ :=
  globalPermMatrix ℂ σ n *
    Matrix.blockDiagonal (fun k : n ↦ (lamM k)⁻¹ • localModeSimilarityInv (σ := σ) (lam k)) *
    (stageWaveBlockLift σ U * modePermMatrix ℂ σ n)ᵀ

private lemma isUnit_leftGlobalTransform {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] {U : Matrix n n ℂ} (hU : IsUnit U)
    {lamM : n → ℂ} (hM : ∀ k, lamM k ≠ 0) (lam : n → ℂ) :
    IsUnit (leftGlobalTransform (σ := σ) U lamM lam) := by
  have hUdet : IsUnit Uᵀ.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hU_tr : (stageWaveBlockLift σ U)ᵀ = stageWaveBlockLift σ Uᵀ := by
    rw [stageWaveBlockLift_def, stageWaveBlockLift_def, waveBlockLift_def, waveBlockLift_def,
      ← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
      Matrix.transpose_one]
  let G := globalPermMatrix ℂ σ n
  let P := modePermMatrix ℂ σ n
  let W := stageWaveBlockLift σ Uᵀ
  let W' := stageWaveBlockLift σ (Uᵀ)⁻¹
  let B := Matrix.blockDiagonal
    (fun k : n ↦ (lamM k)⁻¹ • localModeSimilarityInv (σ := σ) (lam k))
  let B' := Matrix.blockDiagonal (fun k : n ↦ lamM k • localModeSimilarity (σ := σ) (lam k))
  have hWW' : W * W' = 1 := by
    dsimp only [W, W']
    rw [stageWaveBlockLift_mul, Matrix.mul_nonsing_inv Uᵀ hUdet, stageWaveBlockLift_one]
  have hW'W : W' * W = 1 := by
    dsimp only [W, W']
    rw [stageWaveBlockLift_mul, Matrix.nonsing_inv_mul Uᵀ hUdet, stageWaveBlockLift_one]
  have hBB' : B * B' = 1 := by
    dsimp only [B, B']
    rw [← Matrix.blockDiagonal_mul]
    have h1 : (fun k : n ↦ ((lamM k)⁻¹ • localModeSimilarityInv (σ := σ) (lam k)) *
        (lamM k • localModeSimilarity (σ := σ) (lam k))) = 1 := by
      funext k
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (hM k), one_smul]
      exact inv_mul_localModeSimilarity (lam k)
    rw [h1, Matrix.blockDiagonal_one]
  have hB'B : B' * B = 1 := by
    dsimp only [B, B']
    rw [← Matrix.blockDiagonal_mul]
    have h1 : (fun k : n ↦ (lamM k • localModeSimilarity (σ := σ) (lam k)) *
        ((lamM k)⁻¹ • localModeSimilarityInv (σ := σ) (lam k))) = 1 := by
      funext k
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (hM k), one_smul]
      exact localModeSimilarity_mul_inv (lam k)
    rw [h1, Matrix.blockDiagonal_one]
  have hL_eq : leftGlobalTransform (σ := σ) U lamM lam = G * B * (Pᵀ * W) := by
    dsimp only [leftGlobalTransform, G, B, P, W]; rw [Matrix.transpose_mul, hU_tr]
  rw [hL_eq]
  refine ⟨⟨G * B * (Pᵀ * W), W' * P * B' * Gᵀ, ?_, ?_⟩, rfl⟩
  · calc
      (G * B * (Pᵀ * W)) * (W' * P * B' * Gᵀ)
        = G * B * Pᵀ * (W * W') * P * B' * Gᵀ := by simp only [Matrix.mul_assoc]
      _ = G * B * (Pᵀ * P) * B' * Gᵀ := by
          rw [hWW', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = G * (B * B') * Gᵀ := by
          rw [transpose_modePermMatrix_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBB', Matrix.mul_one, globalPermMatrix_mul_transpose_self]
  · calc
      (W' * P * B' * Gᵀ) * (G * B * (Pᵀ * W))
        = W' * P * B' * (Gᵀ * G) * B * Pᵀ * W := by simp only [Matrix.mul_assoc]
      _ = W' * P * (B' * B) * Pᵀ * W := by
          rw [transpose_globalPermMatrix_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = W' * (P * Pᵀ) * W := by
          rw [hB'B, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [modePermMatrix_mul_transpose_self, Matrix.mul_one, hW'W]

private lemma leftGlobalTransform_mul_kroneckerWaveBlock_mul {σ n : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype n] [DecidableEq n]
    {M E U V : Matrix n n ℂ} {lamM lamE : n → ℂ} (B Γ : Matrix σ σ ℂ)
    (h : IsPencilDiagonalization M E U V lamM lamE) (hM : ∀ k, lamM k ≠ 0) :
    let lam := genEigenvalue lamM lamE
    leftGlobalTransform U lamM lam * kroneckerWaveBlock M E B Γ *
        globalSimilarityMatrix V lam =
      (Matrix.blockDiagonal (fun k : n ↦
        if lam k = 0 then Matrix.fromBlocks B Γ 0 B
        else Matrix.fromBlocks (modePlusMinusMatrix B Γ (lam k) true) 0 0
          (modePlusMinusMatrix B Γ (lam k) false))).submatrix
        (globalBlockEquiv σ n).symm (globalBlockEquiv σ n).symm := by
  intro lam
  have hmid := modePerm_transpose_mul_kroneckerWaveBlock_mul B Γ h hM
  dsimp only [leftGlobalTransform, globalSimilarityMatrix_def]
  have reassoc :
      globalPermMatrix ℂ σ n *
          Matrix.blockDiagonal (fun k : n ↦ (lamM k)⁻¹ • localModeSimilarityInv (lam k)) *
          (stageWaveBlockLift σ U * modePermMatrix ℂ σ n)ᵀ *
          kroneckerWaveBlock M E B Γ *
          (stageWaveBlockLift σ V * modePermMatrix ℂ σ n *
            Matrix.blockDiagonal (fun k : n ↦ localModeSimilarity (lam k)) *
            (globalPermMatrix ℂ σ n)ᵀ) =
        globalPermMatrix ℂ σ n *
          (Matrix.blockDiagonal (fun k : n ↦ (lamM k)⁻¹ • localModeSimilarityInv (lam k)) *
            ((stageWaveBlockLift σ U * modePermMatrix ℂ σ n)ᵀ * kroneckerWaveBlock M E B Γ *
              (stageWaveBlockLift σ V * modePermMatrix ℂ σ n)) *
            Matrix.blockDiagonal (fun k : n ↦ localModeSimilarity (lam k))) *
          (globalPermMatrix ℂ σ n)ᵀ := by
    dsimp only [globalPermMatrix]; simp only [Matrix.mul_assoc]
  change globalPermMatrix ℂ σ n *
      Matrix.blockDiagonal (fun k : n ↦ (lamM k)⁻¹ • localModeSimilarityInv (lam k)) *
      (stageWaveBlockLift σ U * modePermMatrix ℂ σ n)ᵀ *
      kroneckerWaveBlock M E B Γ *
      (stageWaveBlockLift σ V * modePermMatrix ℂ σ n *
        Matrix.blockDiagonal (fun k : n ↦ localModeSimilarity (lam k)) *
        (globalPermMatrix ℂ σ n)ᵀ) = _
  rw [reassoc, hmid, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul,
    ← Matrix.blockDiagonal_mul, globalPermMatrix_mul_transpose_eq_submatrix]
  refine congr_arg (fun X ↦ (Matrix.blockDiagonal X).submatrix _ _) (funext fun k ↦ ?_)
  simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
  rw [mul_inv_cancel₀ (hM k), one_smul]
  exact localModeSimilarityInv_mul_tildeZBlock_mul B Γ (lam k)

private lemma units_conj_inv_mul_eq {R : Type*} [Ring R] {L Q P T : R}
    (hL : IsUnit L) (hP : IsUnit P)
    {pInv : R} (hpInv : P * pInv = 1)
    {qInv : R} (hqInv : Q * qInv = 1)
    {dInv : R} (hdInv : (L * P * Q) * dInv = 1) :
    pInv * T = Q * (dInv * (L * T * Q)) * qInv := by
  obtain ⟨uL, rfl⟩ := hL
  have h1 : (Q * dInv * uL.val) * P = 1 := by
    have hmul : uL.inv * ((uL.val * P * Q) * dInv) * uL.val = uL.inv * 1 * uL.val := by rw [hdInv]
    have hmul' : P * (Q * dInv * uL.val) = 1 := by simpa [mul_assoc] using hmul
    obtain ⟨uP, rfl⟩ := hP
    simpa [mul_assoc] using congr_arg (fun x ↦ uP.inv * x * uP.val) hmul'
  have hp_eq : pInv = Q * dInv * uL.val := by
    calc
      pInv = (Q * dInv * uL.val * P) * pInv := by rw [h1, one_mul]
      _ = (Q * dInv * uL.val) * (P * pInv) := by simp only [mul_assoc]
      _ = Q * dInv * uL.val := by rw [hpInv, mul_one]
  rw [hp_eq]
  calc
    Q * dInv * uL.val * T = Q * dInv * uL.val * T * (Q * qInv) := by rw [hqInv, mul_one]
    _ = Q * (dInv * (uL.val * T * Q)) * qInv := by simp only [mul_assoc]

private lemma isUnit_mul_mul_iff {R : Type*} [Monoid R] {L Q : R} (hL : IsUnit L)
    (hQ : IsUnit Q) (X : R) : IsUnit (L * X * Q) ↔ IsUnit X :=
  ⟨fun h ↦ by
    obtain ⟨uL, rfl⟩ := hL; obtain ⟨uQ, rfl⟩ := hQ
    simpa [mul_assoc] using (uL⁻¹.isUnit.mul h).mul uQ⁻¹.isUnit,
   fun h ↦ (hL.mul h).mul hQ⟩

private lemma isUnit_submatrix_equiv_iff {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix m m R) (e : n ≃ m) :
    IsUnit (A.submatrix e e) ↔ IsUnit A := by
  let φ : Matrix m m R ≃+* Matrix n n R := (Matrix.reindexAlgEquiv R R e.symm).toRingEquiv
  exact ⟨fun h ↦ by simpa using h.map φ.symm, fun h ↦ h.map φ⟩

private lemma submatrix_inv_mul {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] {A : Matrix m m R} (B : Matrix m m R)
    (hA : IsUnit A) (e : n ≃ m) :
    (A.submatrix e e)⁻¹ * B.submatrix e e = (A⁻¹ * B).submatrix e e := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  let φ : Matrix m m R ≃+* Matrix n n R := (Matrix.reindexAlgEquiv R R e.symm).toRingEquiv
  have hinv : (A.submatrix e e)⁻¹ = φ A⁻¹ := by
    apply Matrix.inv_eq_right_inv
    change φ A * φ A⁻¹ = 1
    rw [← map_mul, Matrix.mul_nonsing_inv A hAdet, map_one]
  rw [hinv]; exact (map_mul φ A⁻¹ B).symm

private lemma isUnit_blockDiagonal_iff {ι m R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] [CommRing R] (M : ι → Matrix m m R) :
    IsUnit (Matrix.blockDiagonal M) ↔ ∀ k, IsUnit (M k) := by
  simp only [Matrix.isUnit_iff_isUnit_det, Matrix.det_blockDiagonal, IsUnit.prod_univ_iff]

private lemma blockDiagonal_inv_mul {ι m R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] [CommRing R] {A : ι → Matrix m m R} (B : ι → Matrix m m R)
    (hA : ∀ k, IsUnit (A k)) :
    (Matrix.blockDiagonal A)⁻¹ * Matrix.blockDiagonal B =
      Matrix.blockDiagonal (fun k ↦ (A k)⁻¹ * B k) := by
  have hinv : (Matrix.blockDiagonal A)⁻¹ = Matrix.blockDiagonal (fun k ↦ (A k)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.blockDiagonal_mul]
    have h1 : (fun k ↦ A k * (A k)⁻¹) = 1 :=
      funext fun k ↦ Matrix.mul_nonsing_inv (A k) ((Matrix.isUnit_iff_isUnit_det _).mp (hA k))
    rw [h1, Matrix.blockDiagonal_one]
  rw [hinv, ← Matrix.blockDiagonal_mul]

private lemma kroneckerWaveBlock_inv_mul_mixed_raw {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] {M E U V : Matrix n n ℂ} {lamM lamE : n → ℂ}
    (B_prec Γ_prec B_sys Γ_sys : Matrix σ σ ℂ)
    (h : IsPencilDiagonalization M E U V lamM lamE) (hM : ∀ k, lamM k ≠ 0)
    (hprec : IsUnit (kroneckerWaveBlock M E B_prec Γ_prec)) :
    let lam := genEigenvalue lamM lamE
    let Q := globalSimilarityMatrix V lam
    (∀ k : n, IsUnit (if lam k = 0 then Matrix.fromBlocks B_prec Γ_prec 0 B_prec
        else Matrix.fromBlocks (modePlusMinusMatrix B_prec Γ_prec (lam k) true) 0 0
          (modePlusMinusMatrix B_prec Γ_prec (lam k) false))) ∧
      (kroneckerWaveBlock M E B_prec Γ_prec)⁻¹ * kroneckerWaveBlock M E B_sys Γ_sys =
        Q * (Matrix.blockDiagonal (fun k : n ↦
          (if lam k = 0 then Matrix.fromBlocks B_prec Γ_prec 0 B_prec
           else Matrix.fromBlocks (modePlusMinusMatrix B_prec Γ_prec (lam k) true) 0 0
             (modePlusMinusMatrix B_prec Γ_prec (lam k) false))⁻¹ *
          (if lam k = 0 then Matrix.fromBlocks B_sys Γ_sys 0 B_sys
           else Matrix.fromBlocks (modePlusMinusMatrix B_sys Γ_sys (lam k) true) 0 0
             (modePlusMinusMatrix B_sys Γ_sys (lam k) false)))).submatrix
          (globalBlockEquiv σ n).symm (globalBlockEquiv σ n).symm * Q⁻¹ := by
  intro lam Q
  have hL : IsUnit (leftGlobalTransform (σ := σ) U lamM lam) :=
    isUnit_leftGlobalTransform h.isUnit_left hM lam
  have hQ : IsUnit Q := isUnit_globalSimilarityMatrix h.isUnit_right lam
  have hD_prec := leftGlobalTransform_mul_kroneckerWaveBlock_mul B_prec Γ_prec h hM
  have hD_sys := leftGlobalTransform_mul_kroneckerWaveBlock_mul B_sys Γ_sys h hM
  dsimp only at hD_prec hD_sys
  have hDP_unit : IsUnit (leftGlobalTransform U lamM (genEigenvalue lamM lamE) *
      kroneckerWaveBlock M E B_prec Γ_prec * globalSimilarityMatrix V (genEigenvalue lamM lamE)) :=
    (hL.mul hprec).mul hQ
  rw [hD_prec] at hDP_unit
  have hYP_unit := (isUnit_submatrix_equiv_iff _ (globalBlockEquiv σ n).symm).mp hDP_unit
  have hblk_unit := (isUnit_blockDiagonal_iff _).mp hYP_unit
  refine ⟨hblk_unit, ?_⟩
  have hPdet := (Matrix.isUnit_iff_isUnit_det _).mp hprec
  have hQdet := (Matrix.isUnit_iff_isUnit_det _).mp hQ
  have hDPdet := (Matrix.isUnit_iff_isUnit_det _).mp hDP_unit
  have hconj := units_conj_inv_mul_eq (T := kroneckerWaveBlock M E B_sys Γ_sys) hL hprec
    (Matrix.mul_nonsing_inv _ hPdet) (Matrix.mul_nonsing_inv _ hQdet)
    (by rw [hD_prec]; exact Matrix.mul_nonsing_inv _ hDPdet)
  rw [hD_sys] at hconj
  rw [hconj, submatrix_inv_mul _ hYP_unit (globalBlockEquiv σ n).symm,
    blockDiagonal_inv_mul _ hblk_unit]

/-- General Kronecker similarity reduction of $(\mathcal{Z}^{\mathrm{prec}})^{-1}
\mathcal{Z}^{\mathrm{sys}}$ to $2N$ uncoupled $s \times s$ blocks
$(Z_{\lambda_k,\pm}^{\mathrm{prec}})^{-1} Z_{\lambda_k,\pm}^{\mathrm{sys}}$ when all generalized
eigenvalues $\lambda_k$ are nonzero. -/
theorem kroneckerWaveBlock_inv_mul_eq_conj {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] {M E U V : Matrix n n ℂ} {lamM lamE : n → ℂ}
    (B_prec Γ_prec B_sys Γ_sys : Matrix σ σ ℂ)
    (h : IsPencilDiagonalization M E U V lamM lamE) (hM : ∀ k, lamM k ≠ 0)
    (hlam : ∀ k, genEigenvalue lamM lamE k ≠ 0)
    (hprec : IsUnit (kroneckerWaveBlock M E B_prec Γ_prec)) :
    let lam := genEigenvalue lamM lamE
    let Q := globalSimilarityMatrix V lam
    (kroneckerWaveBlock M E B_prec Γ_prec)⁻¹ * kroneckerWaveBlock M E B_sys Γ_sys =
      Q * (Matrix.blockDiagonal (fun k : n ↦
        Matrix.fromBlocks
          ((modePlusMinusMatrix B_prec Γ_prec (lam k) true)⁻¹ *
            modePlusMinusMatrix B_sys Γ_sys (lam k) true) 0 0
          ((modePlusMinusMatrix B_prec Γ_prec (lam k) false)⁻¹ *
            modePlusMinusMatrix B_sys Γ_sys (lam k) false))).submatrix
        (globalBlockEquiv σ n).symm (globalBlockEquiv σ n).symm * Q⁻¹ := by
  intro lam Q
  obtain ⟨hblk_unit, hraw⟩ :=
    kroneckerWaveBlock_inv_mul_mixed_raw B_prec Γ_prec B_sys Γ_sys h hM hprec
  rw [hraw]
  refine congr_arg (fun X ↦ Q * (Matrix.blockDiagonal X).submatrix _ _ * Q⁻¹) (funext fun k ↦ ?_)
  have hk0 : genEigenvalue lamM lamE k ≠ 0 := hlam k
  have hku := hblk_unit k
  dsimp only [lam] at hku ⊢
  simp only [hk0, ↓reduceIte] at hku ⊢
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁, IsUnit.mul_iff] at hku
  have hinv_fb :
      (Matrix.fromBlocks (modePlusMinusMatrix B_prec Γ_prec (genEigenvalue lamM lamE k) true) 0 0
          (modePlusMinusMatrix B_prec Γ_prec (genEigenvalue lamM lamE k) false))⁻¹ =
        Matrix.fromBlocks
          (modePlusMinusMatrix B_prec Γ_prec (genEigenvalue lamM lamE k) true)⁻¹ 0 0
          (modePlusMinusMatrix B_prec Γ_prec (genEigenvalue lamM lamE k) false)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [Matrix.mul_nonsing_inv _ hku.1, Matrix.mul_nonsing_inv _ hku.2, Matrix.fromBlocks_one]
  rw [hinv_fb, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

private lemma modePlusMinusMatrix_precond_true {σ : Type*} [DecidableEq σ]
    (tildeA : Matrix σ σ ℂ) (ht lam : ℂ) :
    modePlusMinusMatrix (1 : Matrix σ σ ℂ) (-(ht • tildeA)) lam true =
      paramPrecondMatrix tildeA (waveTheta ht lam) := by
  ext i j; simp [waveTheta_apply, paramPrecondMatrix_apply]; ring

private lemma modePlusMinusMatrix_precond_false {σ : Type*} [DecidableEq σ]
    (tildeA : Matrix σ σ ℂ) (ht lam : ℂ) :
    modePlusMinusMatrix (1 : Matrix σ σ ℂ) (-(ht • tildeA)) lam false =
      paramPrecondMatrix tildeA (-waveTheta ht lam) := by
  ext i j; simp [waveTheta_apply, paramPrecondMatrix_apply]; ring

private lemma modePlusMinusMatrix_stage_true {σ : Type*} [DecidableEq σ]
    (A : Matrix σ σ ℂ) (ht lam : ℂ) :
    modePlusMinusMatrix (1 : Matrix σ σ ℂ) (-(ht • A)) lam true =
      paramStageMatrix A (waveTheta ht lam) := by
  ext i j; simp [waveTheta_apply, paramStageMatrix_apply]; ring

private lemma modePlusMinusMatrix_stage_false {σ : Type*} [DecidableEq σ]
    (A : Matrix σ σ ℂ) (ht lam : ℂ) :
    modePlusMinusMatrix (1 : Matrix σ σ ℂ) (-(ht • A)) lam false =
      paramStageMatrix A (-waveTheta ht lam) := by
  ext i j; simp [waveTheta_apply, paramStageMatrix_apply]; ring

/-- Exact invertibility characterization of the IRK Kronecker stage preconditioner $\mathcal{P}$:
singular spatial modes ($\lambda_k = 0$) are automatically invertible, while each nonzero mode
requires invertibility of both $P_{\theta_k}$ and $P_{-\theta_k}$. -/
theorem isUnit_irkPreconditioner_iff {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] {M E U V : Matrix n n ℂ} {lamM lamE : n → ℂ}
    (ht : ℂ) (tildeA : Matrix σ σ ℂ)
    (h : IsPencilDiagonalization M E U V lamM lamE) (hM : ∀ k, lamM k ≠ 0) :
    IsUnit (irkPreconditioner M E ht tildeA) ↔
      ∀ k, genEigenvalue lamM lamE k ≠ 0 →
        IsUnit (paramPrecondMatrix tildeA (waveTheta ht (genEigenvalue lamM lamE k))) ∧
          IsUnit (paramPrecondMatrix tildeA (-waveTheta ht (genEigenvalue lamM lamE k))) := by
  have hL := isUnit_leftGlobalTransform (σ := σ) h.isUnit_left hM (genEigenvalue lamM lamE)
  have hQ := isUnit_globalSimilarityMatrix (σ := σ) h.isUnit_right (genEigenvalue lamM lamE)
  have hD := leftGlobalTransform_mul_kroneckerWaveBlock_mul (1 : Matrix σ σ ℂ) (-(ht • tildeA)) h hM
  dsimp only at hD
  rw [irkPreconditioner_eq_kroneckerWaveBlock, ← isUnit_mul_mul_iff hL hQ, hD,
    isUnit_submatrix_equiv_iff, isUnit_blockDiagonal_iff]
  refine forall_congr' fun k ↦ ?_
  split_ifs with hk
  · simp only [hk, ne_eq, not_true_eq_false, IsEmpty.forall_iff, iff_true]
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    exact isUnit_one
  · simp only [hk, ne_eq, not_false_eq_true, forall_const,
      modePlusMinusMatrix_precond_true, modePlusMinusMatrix_precond_false]
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁, IsUnit.mul_iff,
      ← Matrix.isUnit_iff_isUnit_det, ← Matrix.isUnit_iff_isUnit_det]

/-- Unified global similarity reduction of $\mathcal{P}^{-1} \mathcal{T}$ covering arbitrary mixes
of zero ($\lambda_k = 0$) and nonzero ($\lambda_k \neq 0$) generalized eigenvalues. -/
theorem irkPreconditioner_inv_mul_irkStageMatrix_mixed_eq_conj {σ n : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype n] [DecidableEq n]
    {M E U V : Matrix n n ℂ} {lamM lamE : n → ℂ} {ht : ℂ} {A tildeA : Matrix σ σ ℂ}
    (h : IsPencilDiagonalization M E U V lamM lamE) (hM : ∀ k, lamM k ≠ 0)
    (hP : IsUnit (irkPreconditioner M E ht tildeA)) :
    let lam := genEigenvalue lamM lamE
    let Q := globalSimilarityMatrix V lam
    (irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A =
      Q * (Matrix.blockDiagonal (fun k : n ↦ modePrecondBlock A tildeA ht (lam k))).submatrix
        (globalBlockEquiv σ n).symm (globalBlockEquiv σ n).symm * Q⁻¹ := by
  intro lam Q
  have hP' : IsUnit (kroneckerWaveBlock M E (1 : Matrix σ σ ℂ) (-(ht • tildeA))) := by
    rwa [← irkPreconditioner_eq_kroneckerWaveBlock]
  rw [irkPreconditioner_eq_kroneckerWaveBlock, irkStageMatrix_eq_kroneckerWaveBlock]
  obtain ⟨hblk_unit, hraw⟩ := kroneckerWaveBlock_inv_mul_mixed_raw
    (1 : Matrix σ σ ℂ) (-(ht • tildeA)) (1 : Matrix σ σ ℂ) (-(ht • A)) h hM hP'
  rw [hraw]
  refine congr_arg (fun X ↦ Q * (Matrix.blockDiagonal X).submatrix _ _ * Q⁻¹) (funext fun k ↦ ?_)
  have hku := hblk_unit k
  dsimp only [lam] at hku ⊢
  by_cases hk : genEigenvalue lamM lamE k = 0
  · simp only [hk, ↓reduceIte, modePrecondBlock_zero]
    exact fromBlocks_precond_inv_mul_stage A tildeA ht
  · simp only [hk, ↓reduceIte, modePlusMinusMatrix_precond_true,
      modePlusMinusMatrix_precond_false] at hku
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁, IsUnit.mul_iff] at hku
    simp only [hk, ↓reduceIte, modePrecondBlock_of_ne_zero A tildeA ht hk,
      modePlusMinusMatrix_precond_true tildeA, modePlusMinusMatrix_precond_false tildeA,
      modePlusMinusMatrix_stage_true A, modePlusMinusMatrix_stage_false A]
    have hinv_fb :
        (Matrix.fromBlocks (paramPrecondMatrix tildeA (waveTheta ht (genEigenvalue lamM lamE k)))
            0 0 (paramPrecondMatrix tildeA (-waveTheta ht (genEigenvalue lamM lamE k))))⁻¹ =
          Matrix.fromBlocks
            (paramPrecondMatrix tildeA (waveTheta ht (genEigenvalue lamM lamE k)))⁻¹ 0 0
            (paramPrecondMatrix tildeA (-waveTheta ht (genEigenvalue lamM lamE k)))⁻¹ := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [Matrix.mul_nonsing_inv _ hku.1, Matrix.mul_nonsing_inv _ hku.2, Matrix.fromBlocks_one]
    rw [hinv_fb, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [paramSystemMatrix_def, paramSystemMatrix_def]

/-- Global similarity reduction of $\mathcal{P}^{-1} \mathcal{T}$ to $2N$ blocks $X_{\pm \theta_k}$
when all generalized eigenvalues $\lambda_k$ are nonzero. -/
theorem irkPreconditioner_inv_mul_irkStageMatrix_eq_conj {σ n : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype n] [DecidableEq n]
    {M E U V : Matrix n n ℂ} {lamM lamE : n → ℂ} {ht : ℂ} {A tildeA : Matrix σ σ ℂ}
    (h : IsPencilDiagonalization M E U V lamM lamE) (hM : ∀ k, lamM k ≠ 0)
    (hlam : ∀ k, genEigenvalue lamM lamE k ≠ 0)
    (hP : IsUnit (irkPreconditioner M E ht tildeA)) :
    let lam := genEigenvalue lamM lamE
    let Q := globalSimilarityMatrix V lam
    (irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A =
      Q * (Matrix.blockDiagonal (fun k : n ↦
        Matrix.fromBlocks (paramSystemMatrix A tildeA (waveTheta ht (lam k))) 0 0
          (paramSystemMatrix A tildeA (-waveTheta ht (lam k))))).submatrix
        (globalBlockEquiv σ n).symm (globalBlockEquiv σ n).symm * Q⁻¹ := by
  intro lam Q
  rw [irkPreconditioner_inv_mul_irkStageMatrix_mixed_eq_conj h hM hP]
  refine congr_arg (fun X ↦ Q * (Matrix.blockDiagonal X).submatrix _ _ * Q⁻¹) (funext fun k ↦ ?_)
  exact modePrecondBlock_of_ne_zero A tildeA ht (hlam k)

end Papers.arxiv_2609_34620
