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

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2609_34620.SpectralReduction

import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition

/-!
# Parametric Spectrum, Conjugation Symmetry, and Singular-Mode Jordan Structure

This module establishes the characteristic polynomial factorization, global spectrum
characterization, eigenvector lifting from $s \times s$ parametric blocks $X_{\pm\theta_k}$, complex
conjugation symmetry $X_{\bar{\theta}} = \overline{X_\theta}$ for real Runge-Kutta matrices, and
the exact Jordan normal form, eigenspace dimension, and global non-diagonalizability caused by
singular spatial modes $\lambda_k = 0$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_34620.charpoly_irkPreconditioner_inv_mul_irkStageMatrix`,
  `Papers.arxiv_2609_34620.spectrum_irkPreconditioner_inv_mul_irkStageMatrix`,
  `Papers.arxiv_2609_34620.exists_eigenvector_irkPreconditioner_inv_mul_of_paramSystemMatrix`:
  characteristic polynomial factorization, union spectral decomposition, and column lifting of
  $X_{\pm\theta_k}$ eigenvectors via $\mathcal{Q}$.
* `Papers.arxiv_2609_34620.paramSystemMatrix_conj`,
  `Papers.arxiv_2609_34620.paramSystemMatrix_mulVec_conj_iff`,
  `Papers.arxiv_2609_34620.waveTheta_conj_of_nonneg`: conjugation symmetry $X_{\bar{\theta}} =
  \overline{X_\theta}$ and eigenpair pairing for real pencils.
* `Papers.arxiv_2609_34620.charpoly_singularModeBlock`,
  `Papers.arxiv_2609_34620.singularModeBlock_sub_one_sq`,
  `Papers.arxiv_2609_34620.rank_singularModeBlock_sub_one`,
  `Papers.arxiv_2609_34620.finrank_ker_singularModeBlock_sub_one_eq_add_ker`,
  `Papers.arxiv_2609_34620.finrank_ker_singularModeBlock_sub_one`,
  `Papers.arxiv_2609_34620.isDiagonalizable_singularModeBlock_iff`,
  `Papers.arxiv_2609_34620.exists_isSimilar_jordanNormalMatrix_singularModeBlock`,
  `Papers.arxiv_2609_34620.exists_singularModeBlock_eigenspace_dim_ne_printed`,
  `Papers.arxiv_2609_34620.not_isDiagonalizable_irkPreconditioner_inv_mul_of_lamE_eq_zero`:
  exact Jordan normal form of singular $\lambda_k = 0$ blocks ($2s - \mathrm{rank}(\tilde{A} - A)$
  eigenvectors) and global non-diagonalizability.

## Source correspondence

* Eq. (15), Eq. (16):
  `charpoly_irkPreconditioner_inv_mul_irkStageMatrix`,
  `spectrum_irkPreconditioner_inv_mul_irkStageMatrix`,
  `exists_eigenvector_irkPreconditioner_inv_mul_of_paramSystemMatrix`,
  `paramSystemMatrix_conj`, `paramSystemMatrix_mulVec_conj_iff`, `waveTheta_conj_of_nonneg`.
* Eq. (17), Section 3: `charpoly_singularModeBlock`, `singularModeBlock_sub_one_sq`,
  `rank_singularModeBlock_sub_one`, `finrank_ker_singularModeBlock_sub_one_eq_add_ker`,
  `finrank_ker_singularModeBlock_sub_one`, `isDiagonalizable_singularModeBlock_iff`,
  `exists_isSimilar_jordanNormalMatrix_singularModeBlock`,
  `exists_singularModeBlock_eigenspace_dim_ne_printed`,
  `not_isDiagonalizable_irkPreconditioner_inv_mul_of_lamE_eq_zero`.

## Formalization Notes

* In Section 2, line 387 (`arXiv:2609.34620v1`), following Eq. (17), the eigenspace dimension of
  $\begin{bmatrix} I_s & h_t(\tilde{A} - A) \\ 0 & I_s \end{bmatrix}$ for $h_t \neq 0$ is printed
  as $s + \mathrm{rank}(\tilde{A} - A)$; the exact eigenspace dimension is
  $2s - \mathrm{rank}(\tilde{A} - A) = s + \dim \ker(\tilde{A} - A)$
  (`finrank_ker_singularModeBlock_sub_one`, disproof witness
  `exists_singularModeBlock_eigenspace_dim_ne_printed`).
-/

public section

namespace Matrix
export PaperLib.Matrix (IsDiagonalizable)
end Matrix

open Matrix
open scoped BigOperators Kronecker Polynomial

namespace Papers.arxiv_2609_34620

/-! ### 1. Characteristic Polynomial, Spectrum, Eigenvector Lifting, and Conjugation Symmetry -/

private lemma charpoly_fromBlocks_zero {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix m m R) (B : Matrix n n R) :
    (Matrix.fromBlocks A 0 0 B).charpoly = A.charpoly * B.charpoly := by
  change (Matrix.charmatrix (Matrix.fromBlocks A 0 0 B)).det =
    (Matrix.charmatrix A).det * (Matrix.charmatrix B).det
  have hcm : Matrix.charmatrix (Matrix.fromBlocks A 0 0 B) =
      Matrix.fromBlocks (Matrix.charmatrix A) 0 0 (Matrix.charmatrix B) := by
    ext (i | i) (j | j) <;> simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [hcm, Matrix.det_fromBlocks_zero₂₁]

private lemma charpoly_blockDiagonal_eq_prod {ι m R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] [CommRing R] (M : ι → Matrix m m R) :
    (Matrix.blockDiagonal M).charpoly = ∏ k : ι, (M k).charpoly := by
  change (Matrix.charmatrix (Matrix.blockDiagonal M)).det =
    ∏ k : ι, (Matrix.charmatrix (M k)).det
  have hcm : Matrix.charmatrix (Matrix.blockDiagonal M) =
      Matrix.blockDiagonal (fun k ↦ Matrix.charmatrix (M k)) := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    by_cases hk : k = k'
    · subst hk; simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply]
    · simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.blockDiagonal_apply, hk]
  rw [hcm, Matrix.det_blockDiagonal]

/-- Characteristic polynomial factorization of $\mathcal{P}^{-1} \mathcal{T}$ into the product of
the characteristic polynomials of $X_{\theta_k}$ and $X_{-\theta_k}$ across all spatial modes. -/
theorem charpoly_irkPreconditioner_inv_mul_irkStageMatrix {σ n : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype n] [DecidableEq n]
    {M E U V : Matrix n n ℂ} {lamM lamE : n → ℂ} {ht : ℂ} {A tildeA : Matrix σ σ ℂ}
    (h : IsPencilDiagonalization M E U V lamM lamE) (hM : ∀ k, lamM k ≠ 0)
    (hlam : ∀ k, genEigenvalue lamM lamE k ≠ 0)
    (hP : IsUnit (irkPreconditioner M E ht tildeA)) :
    ((irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A).charpoly =
      ∏ k : n,
        (paramSystemMatrix A tildeA (waveTheta ht (genEigenvalue lamM lamE k))).charpoly *
          (paramSystemMatrix A tildeA (-waveTheta ht (genEigenvalue lamM lamE k))).charpoly := by
  rw [irkPreconditioner_inv_mul_irkStageMatrix_eq_conj h hM hlam hP]
  set lam := genEigenvalue lamM lamE
  set Q := globalSimilarityMatrix (σ := σ) V lam
  set B := Matrix.blockDiagonal (fun k : n ↦
    Matrix.fromBlocks (paramSystemMatrix A tildeA (waveTheta ht (lam k))) 0 0
      (paramSystemMatrix A tildeA (-waveTheta ht (lam k))))
  have hQdet := (Matrix.isUnit_iff_isUnit_det Q).mp (isUnit_globalSimilarityMatrix h.isUnit_right _)
  have hsim : Matrix.IsSimilar
      (B.submatrix (globalBlockEquiv σ n).symm (globalBlockEquiv σ n).symm)
      (Q * B.submatrix (globalBlockEquiv σ n).symm (globalBlockEquiv σ n).symm * Q⁻¹) :=
    ⟨⟨Q, Q⁻¹, Matrix.mul_nonsing_inv Q hQdet, Matrix.nonsing_inv_mul Q hQdet⟩, rfl⟩
  rw [← hsim.charpoly_eq]
  change (B.reindex (globalBlockEquiv σ n) (globalBlockEquiv σ n)).charpoly = _
  rw [Matrix.charpoly_reindex, charpoly_blockDiagonal_eq_prod]
  exact Finset.prod_congr rfl fun k _ ↦ charpoly_fromBlocks_zero _ _

/-- Spectral decomposition of $\mathcal{P}^{-1} \mathcal{T}$ as the union of the spectra of
$X_{\theta_k}$ and $X_{-\theta_k}$ over all spatial modes $k$ when $\lambda_k \neq 0$. -/
theorem spectrum_irkPreconditioner_inv_mul_irkStageMatrix {σ n : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype n] [DecidableEq n]
    {M E U V : Matrix n n ℂ} {lamM lamE : n → ℂ} {ht : ℂ} {A tildeA : Matrix σ σ ℂ}
    (h : IsPencilDiagonalization M E U V lamM lamE) (hM : ∀ k, lamM k ≠ 0)
    (hlam : ∀ k, genEigenvalue lamM lamE k ≠ 0)
    (hP : IsUnit (irkPreconditioner M E ht tildeA)) :
    spectrum ℂ ((irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A) =
      ⋃ k : n,
        (spectrum ℂ (paramSystemMatrix A tildeA (waveTheta ht (genEigenvalue lamM lamE k))) ∪
          spectrum ℂ (paramSystemMatrix A tildeA (-waveTheta ht (genEigenvalue lamM lamE k)))) := by
  rw [irkPreconditioner_inv_mul_irkStageMatrix_eq_conj h hM hlam hP]
  set lam := genEigenvalue lamM lamE
  set Q := globalSimilarityMatrix (σ := σ) V lam
  set B := Matrix.blockDiagonal (fun k : n ↦
    Matrix.fromBlocks (paramSystemMatrix A tildeA (waveTheta ht (lam k))) 0 0
      (paramSystemMatrix A tildeA (-waveTheta ht (lam k))))
  have hQ : IsUnit Q := isUnit_globalSimilarityMatrix h.isUnit_right lam
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have hQinv : IsUnit Q⁻¹ :=
    ⟨⟨Q⁻¹, Q, Matrix.nonsing_inv_mul Q hQdet, Matrix.mul_nonsing_inv Q hQdet⟩, rfl⟩
  ext μ
  simp only [spectrum.mem_iff, Set.mem_iUnion, Set.mem_union]
  have hconj :
      algebraMap ℂ _ μ -
          Q * B.submatrix (globalBlockEquiv σ n).symm (globalBlockEquiv σ n).symm * Q⁻¹ =
        Q * (algebraMap ℂ _ μ -
          B.submatrix (globalBlockEquiv σ n).symm (globalBlockEquiv σ n).symm) * Q⁻¹ := by
    rw [Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, mul_one, Matrix.mul_nonsing_inv Q hQdet]
  have hsub_re :
      algebraMap ℂ _ μ - B.submatrix (globalBlockEquiv σ n).symm (globalBlockEquiv σ n).symm =
        (algebraMap ℂ _ μ - B).submatrix (globalBlockEquiv σ n).symm
          (globalBlockEquiv σ n).symm := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      (globalBlockEquiv σ n).symm.injective.eq_iff]
  have hblk_alg :
      algebraMap ℂ _ μ - B =
        Matrix.blockDiagonal (fun k : n ↦
          Matrix.fromBlocks
            (algebraMap ℂ _ μ - paramSystemMatrix A tildeA (waveTheta ht (lam k))) 0 0
            (algebraMap ℂ _ μ - paramSystemMatrix A tildeA (-waveTheta ht (lam k)))) := by
    ext ⟨x, k⟩ ⟨y, k'⟩
    by_cases hk : k = k'
    · subst hk
      rcases x with x | x <;> rcases y with y | y <;> by_cases hxy : x = y <;>
        simp [B, Algebra.algebraMap_eq_smul_one, hxy]
    · simp [B, Algebra.algebraMap_eq_smul_one, Matrix.blockDiagonal_apply, hk]
  have hisUnit_conj : ∀ X : Matrix (σ × (Fin 2 × n)) (σ × (Fin 2 × n)) ℂ,
      IsUnit (Q * X * Q⁻¹) ↔ IsUnit X := fun X ↦
    ⟨fun hX ↦ by
      have hX_eq : X = Q⁻¹ * (Q * X * Q⁻¹) * Q := by
        calc X = (Q⁻¹ * Q) * X * (Q⁻¹ * Q) := by
                rw [Matrix.nonsing_inv_mul Q hQdet, one_mul, mul_one]
             _ = Q⁻¹ * (Q * X * Q⁻¹) * Q := by simp only [Matrix.mul_assoc]
      rw [hX_eq]
      exact (hQinv.mul hX).mul hQ,
     fun hX ↦ (hQ.mul hX).mul hQinv⟩
  have hisUnit_sub : ∀ Y : Matrix ((σ ⊕ σ) × n) ((σ ⊕ σ) × n) ℂ,
      IsUnit (Y.submatrix (globalBlockEquiv σ n).symm (globalBlockEquiv σ n).symm) ↔
        IsUnit Y := fun Y ↦ by
    let φ : Matrix ((σ ⊕ σ) × n) ((σ ⊕ σ) × n) ℂ ≃+*
        Matrix (σ × (Fin 2 × n)) (σ × (Fin 2 × n)) ℂ :=
      (Matrix.reindexAlgEquiv ℂ ℂ (globalBlockEquiv σ n)).toRingEquiv
    exact ⟨fun hY ↦ by simpa using hY.map φ.symm, fun hY ↦ hY.map φ⟩
  rw [hconj, hisUnit_conj, hsub_re, hisUnit_sub, hblk_alg,
    Matrix.isUnit_iff_isUnit_det, Matrix.det_blockDiagonal, IsUnit.prod_univ_iff]
  push Not
  refine exists_congr fun k ↦ ?_
  rw [Matrix.det_fromBlocks_zero₂₁, IsUnit.mul_iff,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.isUnit_iff_isUnit_det]
  tauto

/-- Lifting any nonzero eigenvector $s \in \mathbb{C}^s$ of the parametric matrix
$X_{\pm \theta_k}$ ($\lambda_k \neq 0$) via the columns of $\mathcal{Q}$ produces a nonzero
eigenvector of $\mathcal{P}^{-1} \mathcal{T}$ with the same eigenvalue $\xi$. -/
theorem exists_eigenvector_irkPreconditioner_inv_mul_of_paramSystemMatrix {σ n : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype n] [DecidableEq n]
    {M E U V : Matrix n n ℂ} {lamM lamE : n → ℂ} {ht : ℂ} {A tildeA : Matrix σ σ ℂ}
    (h : IsPencilDiagonalization M E U V lamM lamE) (hM : ∀ j, lamM j ≠ 0)
    (hP : IsUnit (irkPreconditioner M E ht tildeA))
    {k : n} (hlam_k : genEigenvalue lamM lamE k ≠ 0) (sgn : Bool)
    {s : σ → ℂ} (hs : s ≠ 0) {ξ : ℂ}
    (heig : paramSystemMatrix A tildeA
        (if sgn then waveTheta ht (genEigenvalue lamM lamE k)
         else -waveTheta ht (genEigenvalue lamM lamE k)) *ᵥ s = ξ • s) :
    let lam := genEigenvalue lamM lamE
    let Q := globalSimilarityMatrix V lam
    let c : σ × (Fin 2 × n) → ℂ :=
      fun i ↦ if i.2.2 = k ∧ i.2.1 = (if sgn then 0 else 1) then s i.1 else 0
    Q *ᵥ c ≠ 0 ∧
      ((irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A) *ᵥ (Q *ᵥ c) =
        ξ • (Q *ᵥ c) := by
  intro lam Q c
  have hQdet := (Matrix.isUnit_iff_isUnit_det Q).mp (isUnit_globalSimilarityMatrix h.isUnit_right _)
  have hc_ne : c ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, s i₀ ≠ 0 := Function.ne_iff.mp hs
    intro hc0
    have hval := congr_fun hc0 (i₀, (if sgn then 0 else 1, k))
    have hval' : s i₀ = 0 := by simpa [c] using hval
    exact hi₀ hval'
  have hw_ne : Q *ᵥ c ≠ 0 := fun hw0 ↦
    hc_ne (by simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hQdet] using
      congr_arg (Q⁻¹ *ᵥ ·) hw0)
  refine ⟨hw_ne, ?_⟩
  rw [irkPreconditioner_inv_mul_irkStageMatrix_mixed_eq_conj h hM hP]
  set B := Matrix.blockDiagonal (fun j : n ↦ modePrecondBlock A tildeA ht (lam j))
  set B' := B.submatrix (globalBlockEquiv σ n).symm (globalBlockEquiv σ n).symm
  have hcancel : (Q * B' * Q⁻¹) *ᵥ (Q *ᵥ c) = Q *ᵥ (B' *ᵥ c) := by
    have hQQ : Q * B' * Q⁻¹ * Q = Q * B' := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hQdet, mul_one]
    rw [Matrix.mulVec_mulVec, hQQ, ← Matrix.mulVec_mulVec]
  rw [hcancel]
  suffices hBc : B' *ᵥ c = ξ • c by rw [hBc, Matrix.mulVec_smul]
  let v₀ : (σ ⊕ σ) × n → ℂ :=
    fun xj ↦ if xj.2 = k then (if sgn then Sum.elim s 0 xj.1 else Sum.elim 0 s xj.1) else 0
  have hv_eq : c = v₀ ∘ (globalBlockEquiv σ n).symm := by
    ext ⟨a, b, j⟩; fin_cases b <;> cases sgn <;> simp [c, v₀]
  have hsub_mv : B' *ᵥ c = (B *ᵥ v₀) ∘ (globalBlockEquiv σ n).symm := by
    ext a
    rw [hv_eq, Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.mulVec, dotProduct]
    exact Equiv.sum_comp (globalBlockEquiv σ n).symm
      (fun y ↦ B ((globalBlockEquiv σ n).symm a) y * v₀ y)
  have hBv₀ : B *ᵥ v₀ = ξ • v₀ := by
    ext ⟨x, j⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right]
    by_cases hj : j = k
    · subst hj
      rw [Finset.sum_eq_single j]
      · have hmk : modePrecondBlock A tildeA ht (lam j) =
            Matrix.fromBlocks
              (paramSystemMatrix A tildeA (waveTheta ht (genEigenvalue lamM lamE j))) 0 0
              (paramSystemMatrix A tildeA (-waveTheta ht (genEigenvalue lamM lamE j))) :=
          modePrecondBlock_of_ne_zero A tildeA ht hlam_k
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte] at heig
          rcases x with i | i
          · simp [B, hmk, v₀, Fintype.sum_sum_type]
          · have hi := congr_fun heig i
            simpa [B, hmk, v₀, Fintype.sum_sum_type, Matrix.mulVec, dotProduct] using hi
        · simp only [↓reduceIte] at heig
          rcases x with i | i
          · have hi := congr_fun heig i
            simpa [B, hmk, v₀, Fintype.sum_sum_type, Matrix.mulVec, dotProduct] using hi
          · simp [B, hmk, v₀, Fintype.sum_sum_type]
      · intro j' _ hj'; exact Finset.sum_eq_zero fun y _ ↦ by simp [v₀, hj']
      · intro hm; exact False.elim (hm (Finset.mem_univ j))
    · simp only [v₀, hj, ↓reduceIte, Pi.smul_apply, smul_zero]
      refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hj' : j' = k
      · subst hj'; simp [B, Matrix.blockDiagonal_apply, hj]
      · simp [hj']
  rw [hsub_mv, hBv₀, hv_eq]; rfl

private lemma map_inv_starRingEnd {σ : Type*} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ ℂ) :
    (M.map (starRingEnd ℂ))⁻¹ = M⁻¹.map (starRingEnd ℂ) := by
  by_cases hM : IsUnit M
  · have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
    apply Matrix.inv_eq_right_inv
    change (RingHom.mapMatrix (starRingEnd ℂ)) M * (RingHom.mapMatrix (starRingEnd ℂ)) M⁻¹ = 1
    rw [← map_mul, Matrix.mul_nonsing_inv M hMdet, map_one]
  · have hnot1 : ¬ IsUnit M.det := mt (Matrix.isUnit_iff_isUnit_det M).mpr hM
    have hdet_map : (M.map (starRingEnd ℂ)).det = starRingEnd ℂ M.det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    have hnot2 : ¬ IsUnit (M.map (starRingEnd ℂ)).det := by
      rw [hdet_map, isUnit_iff_ne_zero, map_ne_zero, ← isUnit_iff_ne_zero]
      exact hnot1
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hnot1,
      Matrix.nonsing_inv_apply_not_isUnit _ hnot2, Matrix.map_zero _ (map_zero _)]

/-- For real Runge-Kutta stage matrices $A, \tilde{A} \in \mathbb{R}^{s \times s}$, complex
conjugation of the spectral parameter $\theta$ conjugates the entries of $X_\theta$:
$X_{\bar{\theta}} = \overline{X_\theta}$. -/
theorem paramSystemMatrix_conj {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A tildeA : Matrix σ σ ℝ) (θ : ℂ) :
    paramSystemMatrix (A.map Complex.ofReal) (tildeA.map Complex.ofReal) (starRingEnd ℂ θ) =
      (paramSystemMatrix (A.map Complex.ofReal) (tildeA.map Complex.ofReal) θ).map
        (starRingEnd ℂ) := by
  have hPre : paramPrecondMatrix (tildeA.map Complex.ofReal) (starRingEnd ℂ θ) =
      (paramPrecondMatrix (tildeA.map Complex.ofReal) θ).map (starRingEnd ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [paramPrecondMatrix_apply, hij]
  have hStg : paramStageMatrix (A.map Complex.ofReal) (starRingEnd ℂ θ) =
      (paramStageMatrix (A.map Complex.ofReal) θ).map (starRingEnd ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [paramStageMatrix_apply, hij]
  rw [paramSystemMatrix_def, paramSystemMatrix_def, hPre, hStg, map_inv_starRingEnd]
  exact ((RingHom.mapMatrix (starRingEnd ℂ)).map_mul _ _).symm

/-- For real Runge-Kutta matrices $A, \tilde{A}$, $(\xi, s)$ is an eigenpair of $X_\theta$ if and
only if $(\bar{\xi}, \bar{s})$ is an eigenpair of $X_{\bar{\theta}}$. -/
theorem paramSystemMatrix_mulVec_conj_iff {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A tildeA : Matrix σ σ ℝ) (θ ξ : ℂ) (s : σ → ℂ) :
    paramSystemMatrix (A.map Complex.ofReal) (tildeA.map Complex.ofReal) (starRingEnd ℂ θ) *ᵥ
        (starRingEnd ℂ ∘ s) = (starRingEnd ℂ ξ) • (starRingEnd ℂ ∘ s) ↔
      paramSystemMatrix (A.map Complex.ofReal) (tildeA.map Complex.ofReal) θ *ᵥ s = ξ • s := by
  rw [paramSystemMatrix_conj]
  set X := paramSystemMatrix (A.map Complex.ofReal) (tildeA.map Complex.ofReal) θ
  have hmv : X.map (starRingEnd ℂ) *ᵥ (starRingEnd ℂ ∘ s) = starRingEnd ℂ ∘ (X *ᵥ s) := by
    ext i; simp [Matrix.mulVec, dotProduct]
  rw [hmv]
  exact ⟨fun h ↦ funext fun i ↦ (starRingEnd ℂ).injective (by simpa using congr_fun h i),
    fun h ↦ funext fun i ↦ by simpa using congr_arg (starRingEnd ℂ) (congr_fun h i)⟩

/-- For real time step $h_t \in \mathbb{R}$ and nonnegative real generalized eigenvalue
$\lambda \ge 0$, the wave parameter $\theta = \mathbf{i} h_t \lambda^{1/2}$ is purely imaginary,
satisfying $\bar{\theta} = -\theta$. -/
theorem waveTheta_conj_of_nonneg (ht : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    starRingEnd ℂ (waveTheta (ht : ℂ) (lam : ℂ)) = -waveTheta (ht : ℂ) (lam : ℂ) := by
  have hpow : (lam : ℂ) ^ (1 / 2 : ℂ) = ((lam ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h12, Complex.ofReal_cpow hlam]
  rw [waveTheta_def, hpow]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

/-! ### 2. Singular Mode $\lambda_k = 0$ Jordan Structure and Global Non-Diagonalizability -/

private lemma singularModeBlock_sub_one_eq {σ R : Type*} [DecidableEq σ] [Ring R]
    (A tildeA : Matrix σ σ R) (ht : R) :
    singularModeBlock A tildeA ht - 1 =
      Matrix.fromBlocks (0 : Matrix σ σ R) (ht • (tildeA - A)) 0 0 := by
  ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [hij]

private lemma singularModeBlock_sub_one_mulVec {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] (A tildeA : Matrix σ σ R) (ht : R) (z : σ ⊕ σ → R) :
    (singularModeBlock A tildeA ht - 1) *ᵥ z =
      Sum.elim (ht • ((tildeA - A) *ᵥ (z ∘ Sum.inr))) 0 := by
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | i) <;> rfl
  conv_lhs => rw [singularModeBlock_sub_one_eq, hz]
  rw [Matrix.fromBlocks_mulVec]
  ext (i | i) <;> simp [Matrix.smul_mulVec]

/-- The singular-mode block $\begin{bmatrix} I_s & h_t (\tilde{A} - A) \\ 0 & I_s \end{bmatrix}$
has characteristic polynomial $(X - 1)^{2s}$, so $1$ has algebraic multiplicity $2s$. -/
theorem charpoly_singularModeBlock {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K]
    (A tildeA : Matrix σ σ K) (ht : K) :
    (singularModeBlock A tildeA ht).charpoly = (Polynomial.X - 1) ^ (2 * Fintype.card σ) := by
  change (Matrix.charmatrix (singularModeBlock A tildeA ht)).det =
    (Polynomial.X - 1) ^ (2 * Fintype.card σ)
  have hcm : Matrix.charmatrix (singularModeBlock A tildeA ht) =
      Matrix.fromBlocks (Matrix.charmatrix (1 : Matrix σ σ K))
        (-(ht • (tildeA - A)).map Polynomial.C) 0
        (Matrix.charmatrix (1 : Matrix σ σ K)) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [singularModeBlock_def, Matrix.charmatrix, Matrix.scalar_apply, hij]
  have hdet1 : (Matrix.charmatrix (1 : Matrix σ σ K)).det =
      (Polynomial.X - 1) ^ Fintype.card σ := by
    have hdiag : Matrix.charmatrix (1 : Matrix σ σ K) =
        Matrix.diagonal (fun _ : σ ↦ (Polynomial.X - 1 : K[X])) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.charmatrix, Matrix.scalar_apply, hij]
    rw [hdiag, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
  rw [hcm, Matrix.det_fromBlocks_zero₂₁, hdet1, ← pow_add, ← two_mul]

/-- Subtracting $I_{2s}$ from `singularModeBlock A tildeA ht` yields a square-zero matrix, bounding
all Jordan chain lengths at $\lambda_k = 0$ by $2$. -/
theorem singularModeBlock_sub_one_sq {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K]
    (A tildeA : Matrix σ σ K) (ht : K) :
    (singularModeBlock A tildeA ht - 1) ^ 2 = 0 := by
  rw [singularModeBlock_sub_one_eq, sq, Matrix.fromBlocks_multiply]; simp

/-- For $h_t \neq 0$, the rank of $\mathrm{singularModeBlock}\, A\, \tilde{A}\, h_t - I_{2s}$
equals $\mathrm{rank}(\tilde{A} - A)$. -/
theorem rank_singularModeBlock_sub_one {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K]
    (A tildeA : Matrix σ σ K) {ht : K} (hht : ht ≠ 0) :
    (singularModeBlock A tildeA ht - 1).rank = (tildeA - A).rank := by
  let N := singularModeBlock A tildeA ht - 1
  let D := tildeA - A
  change Module.finrank K (LinearMap.range N.mulVecLin) =
    Module.finrank K (LinearMap.range D.mulVecLin)
  let ι : (σ → K) →ₗ[K] (σ ⊕ σ → K) :=
    { toFun := fun w ↦ Sum.elim w 0
      map_add' := fun u v ↦ by ext (i | i) <;> simp
      map_smul' := fun c u ↦ by ext (i | i) <;> simp }
  have hι_inj : Function.Injective ι := fun u v huv ↦ funext fun i ↦ congr_fun huv (Sum.inl i)
  have hrange : LinearMap.range N.mulVecLin = Submodule.map ι (LinearMap.range D.mulVecLin) := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_map]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨D *ᵥ (ht • (z ∘ Sum.inr)), ⟨ht • (z ∘ Sum.inr), rfl⟩, ?_⟩
      change Sum.elim (D *ᵥ (ht • (z ∘ Sum.inr))) 0 = (singularModeBlock A tildeA ht - 1) *ᵥ z
      rw [singularModeBlock_sub_one_mulVec, Matrix.mulVec_smul]
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨Sum.elim 0 (ht⁻¹ • v), ?_⟩
      change (singularModeBlock A tildeA ht - 1) *ᵥ Sum.elim 0 (ht⁻¹ • v) = Sum.elim (D *ᵥ v) 0
      rw [singularModeBlock_sub_one_mulVec]
      have hcomp : (Sum.elim (0 : σ → K) (ht⁻¹ • v)) ∘ Sum.inr = ht⁻¹ • v := rfl
      rw [hcomp, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hht, one_smul]
  rw [hrange]
  exact (Submodule.equivMapOfInjective ι hι_inj (LinearMap.range D.mulVecLin)).finrank_eq.symm

/-- For $h_t \neq 0$, the eigenspace of `singularModeBlock A tildeA ht` at eigenvalue $1$ has
dimension $s + \dim \ker(\tilde{A} - A)$. -/
theorem finrank_ker_singularModeBlock_sub_one_eq_add_ker {σ K : Type*}
    [Fintype σ] [DecidableEq σ] [Field K] (A tildeA : Matrix σ σ K) {ht : K} (hht : ht ≠ 0) :
    Module.finrank K (LinearMap.ker ((singularModeBlock A tildeA ht - 1).mulVecLin)) =
      Fintype.card σ + Module.finrank K (LinearMap.ker (tildeA - A).mulVecLin) := by
  let N := singularModeBlock A tildeA ht - 1
  let D := tildeA - A
  let e : LinearMap.ker N.mulVecLin ≃ₗ[K] (σ → K) × LinearMap.ker D.mulVecLin :=
    { toFun := fun z ↦
        (z.1 ∘ Sum.inl, ⟨z.1 ∘ Sum.inr, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          have hz := LinearMap.mem_ker.mp z.2
          rw [Matrix.mulVecLin_apply] at hz
          change (singularModeBlock A tildeA ht - 1) *ᵥ z.1 = 0 at hz
          rw [singularModeBlock_sub_one_mulVec] at hz
          have hinl : ht • (D *ᵥ (z.1 ∘ Sum.inr)) = 0 := funext fun i ↦ congr_fun hz (Sum.inl i)
          exact (smul_eq_zero.mp hinl).resolve_left hht⟩)
      invFun := fun uv ↦
        ⟨Sum.elim uv.1 uv.2.1, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          change (singularModeBlock A tildeA ht - 1) *ᵥ Sum.elim uv.1 uv.2.1 = 0
          rw [singularModeBlock_sub_one_mulVec]
          have hv : D *ᵥ uv.2.1 = 0 := LinearMap.mem_ker.mp uv.2.2
          have hcomp : Sum.elim uv.1 uv.2.1 ∘ Sum.inr = uv.2.1 := rfl
          rw [hcomp, hv, smul_zero]; ext (i | i) <;> rfl⟩
      left_inv := fun z ↦ by ext (i | i) <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_fintype_fun_eq_card]

/-- Repaired geometric multiplicity of eigenvalue $1$ in `singularModeBlock A tildeA ht` for
$h_t \neq 0$: the eigenspace dimension equals $2s - \mathrm{rank}(\tilde{A} - A)$. -/
theorem finrank_ker_singularModeBlock_sub_one {σ K : Type*}
    [Fintype σ] [DecidableEq σ] [Field K] (A tildeA : Matrix σ σ K) {ht : K} (hht : ht ≠ 0) :
    Module.finrank K (LinearMap.ker ((singularModeBlock A tildeA ht - 1).mulVecLin)) =
      2 * Fintype.card σ - (tildeA - A).rank := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (singularModeBlock A tildeA ht - 1).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, ← two_mul] at hrn
  have hrk := rank_singularModeBlock_sub_one A tildeA hht
  change Module.finrank K (LinearMap.range (singularModeBlock A tildeA ht - 1).mulVecLin) =
    (tildeA - A).rank at hrk
  omega

/-- For $h_t \neq 0$, the singular-mode block $\begin{bmatrix} I_s & h_t (\tilde{A} - A) \\
0 & I_s \end{bmatrix}$ is diagonalizable if and only if $\tilde{A} = A$. -/
theorem isDiagonalizable_singularModeBlock_iff {σ K : Type*}
    [Fintype σ] [DecidableEq σ] [Field K] (A tildeA : Matrix σ σ K) {ht : K} (hht : ht ≠ 0) :
    (singularModeBlock A tildeA ht).IsDiagonalizable ↔ tildeA = A := by
  constructor
  · intro hdiag
    have hshift : (singularModeBlock A tildeA ht - 1).IsDiagonalizable := by
      simpa using
        (PaperLib.Matrix.isDiagonalizable_sub_smul_one_iff
          (singularModeBlock A tildeA ht) 1).mpr hdiag
    have hzero := hshift.eq_zero_of_isNilpotent ⟨2, singularModeBlock_sub_one_sq A tildeA ht⟩
    ext i j
    have hij := congr_fun (congr_fun hzero (Sum.inl i)) (Sum.inr j)
    simp only [Matrix.sub_apply, singularModeBlock_inl_inr, Matrix.one_apply, reduceCtorEq,
      ↓reduceIte, sub_zero, Matrix.zero_apply, mul_eq_zero] at hij
    exact sub_eq_zero.mp (hij.resolve_left hht)
  · intro hEq
    subst hEq
    have h1 : singularModeBlock tildeA tildeA ht = 1 := by
      rw [singularModeBlock_def, sub_self, smul_zero, Matrix.fromBlocks_one]
    rw [h1]; exact PaperLib.Matrix.isDiagonalizable_one

/-- Exact Jordan normal form of `singularModeBlock A tildeA ht` for $h_t \neq 0$: it is similar
(after indexing by `Fin (2 * Fintype.card σ)`) to the Jordan normal matrix having
$\mathrm{rank}(\tilde{A} - A)$ Jordan blocks of size $2$ and
$2s - 2\,\mathrm{rank}(\tilde{A} - A)$ Jordan blocks of size $1$, all at eigenvalue $1$. -/
theorem exists_isSimilar_jordanNormalMatrix_singularModeBlock {σ K : Type*}
    [Fintype σ] [DecidableEq σ] [Field K] (A tildeA : Matrix σ σ K) {ht : K} (hht : ht ≠ 0) :
    let k := (tildeA - A).rank
    let p := k + (2 * Fintype.card σ - 2 * k)
    let r : Fin p → ℕ := Fin.addCases (fun _ ↦ 2) (fun _ ↦ 1)
    let μ : Fin p → K := fun _ ↦ 1
    ∃ (hsum : ∑ i, r i = 2 * Fintype.card σ) (e : Fin (2 * Fintype.card σ) ≃ (σ ⊕ σ)),
      Matrix.IsSimilar ((singularModeBlock A tildeA ht).submatrix e e)
        (Matrix.jordanNormalMatrix r μ hsum) := by
  let _ : DecidableEq K := Classical.decEq K
  intro k p r μ
  have hk_le : k ≤ Fintype.card σ := Matrix.rank_le_card_width (tildeA - A)
  have hr_cases : ∀ j : Fin p, r j = 2 ∨ r j = 1 :=
    Fin.addCases (fun i ↦ Or.inl (Fin.addCases_left i)) (fun i ↦ Or.inr (Fin.addCases_right i))
  have hsum₂ : ∑ i, r i = 2 * Fintype.card σ := by
    dsimp only [r, p]; rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    omega
  set n₀ := 2 * Fintype.card σ
  have hcard : Fintype.card (Fin n₀) = Fintype.card (σ ⊕ σ) := by
    rw [Fintype.card_fin, Fintype.card_sum]; dsimp only [n₀]; omega
  let e : Fin n₀ ≃ (σ ⊕ σ) := Fintype.equivOfCardEq hcard
  let M : Matrix (Fin n₀) (Fin n₀) K := (singularModeBlock A tildeA ht).submatrix e e
  have hM_sq : (M - 1) ^ 2 = 0 := by
    let φ : Matrix (σ ⊕ σ) (σ ⊕ σ) K ≃+* Matrix (Fin n₀) (Fin n₀) K :=
      (Matrix.reindexAlgEquiv K K e.symm).toRingEquiv
    have hφ : M - 1 = φ (singularModeBlock A tildeA ht - 1) := by rw [map_sub, map_one]; rfl
    rw [hφ, ← map_pow, singularModeBlock_sub_one_sq, map_zero]
  have hsplit :
      ⨆ lam : K, Module.End.maxGenEigenspace (M.mulVecLin : Module.End K (Fin n₀ → K)) lam = ⊤ := by
    rw [eq_top_iff]; intro v _
    refine Submodule.mem_iSup_of_mem (1 : K) ((Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨2, ?_⟩)
    have hlin : (M.mulVecLin - (1 : K) • 1) ^ 2 = ((M - 1) ^ 2).mulVecLin := by
      have h1 : M.mulVecLin - (1 : K) • (1 : Module.End K (Fin n₀ → K)) = (M - 1).mulVecLin := by
        ext w i; simp
      rw [h1, ← Matrix.toLin'_apply', ← Matrix.toLin'_pow, Matrix.toLin'_apply']
    rw [hlin, hM_sq, Matrix.mulVecLin_zero, LinearMap.zero_apply]
  obtain ⟨p₁, r₁, μ₁, hsum₁, hr₁, hsim₁⟩ :=
    Matrix.exists_isSimilar_jordanNormalMatrix_of_iSup_maxGenEigenspace_eq_top M hsplit
  have hμ₁ : ∀ i : Fin p₁, μ₁ i = 1 := by
    intro i
    have heigM := (hsim₁.hasEigenvalue_iff (μ₁ i)).mpr
      ((Matrix.hasEigenvalue_jordanNormalMatrix_iff r₁ μ₁ hsum₁ hr₁ (μ₁ i)).mpr ⟨i, rfl⟩)
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Module.End.hasEigenvalue_iff.mp heigM)
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hv_mem
    have h1v : (M - 1) *ᵥ v = (μ₁ i - 1) • v := by
      rw [Matrix.sub_mulVec, hv_mem, Matrix.one_mulVec, sub_smul, one_smul]
    have h2v : ((M - 1) ^ 2) *ᵥ v = (μ₁ i - 1) ^ 2 • v := by
      rw [sq, ← Matrix.mulVec_mulVec, h1v, Matrix.mulVec_smul, h1v, smul_smul, ← sq]
    rw [hM_sq, Matrix.zero_mulVec] at h2v
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h2v.symm).resolve_right hv_ne))
  have hfilt₁ : (Finset.univ.filter fun i : Fin p₁ ↦ μ₁ i = 1) = Finset.univ := by
    ext i; simp [hμ₁ i]
  have hr₁_le : ∀ i : Fin p₁, r₁ i ≤ 2 := by
    have hker2 := hsim₁.finrank_ker_sub_pow_eq 1 2
    rw [Matrix.finrank_ker_jordanNormalMatrix_sub_pow, map_one, hM_sq, Matrix.mulVecLin_zero,
      LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun, hfilt₁] at hker2
    have hall := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ min_le_right 2 (r₁ i))).mp
      (hker2.symm.trans hsum₁.symm)
    exact fun i ↦ min_eq_right_iff.mp (hall i (Finset.mem_univ i))
  have hp₁_eq : p₁ = p := by
    have hker1 := hsim₁.finrank_ker_sub_pow_eq 1 1
    rw [Matrix.finrank_ker_jordanNormalMatrix_sub_pow, pow_one, map_one, hfilt₁] at hker1
    have hones : ∀ i : Fin p₁, min 1 (r₁ i) = 1 := fun i ↦ by have := hr₁ i; omega
    simp only [hones, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hker1
    have hsub_mv : ∀ v : Fin n₀ → K,
        (M - 1) *ᵥ v = ((singularModeBlock A tildeA ht - 1) *ᵥ (v ∘ e.symm)) ∘ e := by
      intro v; ext i
      change ((M - 1) *ᵥ v) i = ((singularModeBlock A tildeA ht - 1) *ᵥ (v ∘ e.symm)) (e i)
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, Pi.sub_apply, Function.comp_apply, Equiv.symm_apply_apply]
      congr 1
      change ∑ j : Fin n₀, (singularModeBlock A tildeA ht).submatrix e e i j * v j =
        ∑ x : σ ⊕ σ, singularModeBlock A tildeA ht (e i) x * v (e.symm x)
      refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.submatrix_apply])
        (Equiv.sum_comp e fun x : σ ⊕ σ ↦
          singularModeBlock A tildeA ht (e i) x * v (e.symm x))
    let eKer :
        LinearMap.ker (M - 1).mulVecLin ≃ₗ[K]
          LinearMap.ker (singularModeBlock A tildeA ht - 1).mulVecLin :=
      { toFun := fun v ↦ ⟨v.1 ∘ e.symm, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          have hv := LinearMap.mem_ker.mp v.2
          rw [Matrix.mulVecLin_apply, hsub_mv] at hv
          ext j
          simpa using congr_fun hv (e.symm j)⟩
        invFun := fun w ↦ ⟨w.1 ∘ e, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hsub_mv]
          have hw := LinearMap.mem_ker.mp w.2
          rw [Matrix.mulVecLin_apply] at hw
          have hcomp : (w.1 ∘ e) ∘ e.symm = w.1 := by ext j; simp
          rw [hcomp, hw]; rfl⟩
        left_inv := fun v ↦ Subtype.ext (by ext i; simp)
        right_inv := fun w ↦ Subtype.ext (by ext j; simp)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [eKer.finrank_eq, finrank_ker_singularModeBlock_sub_one A tildeA hht] at hker1
    dsimp only [p] at hker1 ⊢; omega
  have hcount_lem : ∀ {q : ℕ} (f : Fin q → ℕ), (∀ i, f i = 2 ∨ f i = 1) →
      ∑ i, f i = q + (Finset.univ.filter fun i : Fin q ↦ f i = 2).card := by
    intro q f hf
    have hq : q = ∑ _ : Fin q, 1 := by simp
    rw [Finset.card_filter]
    have hadd : (∑ _ : Fin q, 1) + ∑ i : Fin q, (if f i = 2 then 1 else 0) = ∑ i, f i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hf i with h2 | h1
      · simp [h2]
      · simp [h1]
    omega
  have hcount2_1 : (Finset.univ.filter fun i : Fin p₁ ↦ r₁ i = 2).card = k := by
    have hs := hcount_lem r₁ (fun i ↦ by have := hr₁ i; have := hr₁_le i; omega)
    dsimp only [p, n₀] at hsum₁ hp₁_eq; omega
  have hcount2_2 : (Finset.univ.filter fun j : Fin p ↦ r j = 2).card = k := by
    have hs := hcount_lem r hr_cases
    have hp_val : p = k + (2 * Fintype.card σ - 2 * k) := rfl
    omega
  have hfib : ∀ m : ℕ, Fintype.card {i : Fin p₁ // r₁ i = m} =
      Fintype.card {j : Fin p // r j = m} := by
    intro m; rw [Fintype.card_subtype, Fintype.card_subtype]
    by_cases hm2 : m = 2
    · subst hm2; exact hcount2_1.trans hcount2_2.symm
    · by_cases hm1 : m = 1
      · subst hm1
        have hc1 : (Finset.univ.filter fun i : Fin p₁ ↦ r₁ i = 1) =
            (Finset.univ.filter fun i : Fin p₁ ↦ r₁ i = 2)ᶜ := by
          ext i; have := hr₁ i; have := hr₁_le i; simp; omega
        have hc2 : (Finset.univ.filter fun j : Fin p ↦ r j = 1) =
            (Finset.univ.filter fun j : Fin p ↦ r j = 2)ᶜ := by
          ext j
          simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hr_cases j with h2 | h1
          · simp [h2]
          · simp [h1]
        rw [hc1, hc2, Finset.card_compl, Finset.card_compl, Fintype.card_fin, Fintype.card_fin,
          hcount2_1, hcount2_2, hp₁_eq]
      · have he1 : (Finset.univ.filter fun i : Fin p₁ ↦ r₁ i = m) = ∅ := by
          ext i; have := hr₁ i; have := hr₁_le i; simp; omega
        have he2 : (Finset.univ.filter fun j : Fin p ↦ r j = m) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rcases hr_cases j with h2 | h1
          · rw [h2]; exact Ne.symm hm2
          · rw [h1]; exact Ne.symm hm1
        rw [he1, he2]; rfl
  let e_blk : Fin p₁ ≃ Fin p := Equiv.ofFiberEquiv fun m ↦ Fintype.equivOfCardEq (hfib m)
  refine ⟨hsum₂, e, hsim₁.trans (Matrix.isSimilar_jordanNormalMatrix_equiv hsum₁ hsum₂ e_blk
    (fun i ↦ Equiv.ofFiberEquiv_map (fun m ↦ Fintype.equivOfCardEq (hfib m)) i)
    (fun i ↦ (hμ₁ i).symm))⟩

/-- Concrete $2$-stage Gauss-Legendre witness ($\sigma = \mathrm{Fin}\,2$, $h_t = 1$,
$\tilde{A} = 0$, $\mathrm{rank}(\tilde{A} - A) = 2$) demonstrating that the eigenspace dimension
of `singularModeBlock A tildeA ht` at eigenvalue $1$ is $2$, rather than the printed value
$s + \mathrm{rank}(\tilde{A} - A) = 4$. -/
theorem exists_singularModeBlock_eigenspace_dim_ne_printed :
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![1 / 4, 1 / 4 - ((Real.sqrt 3 : ℝ) : ℂ) / 6],
        ![1 / 4 + ((Real.sqrt 3 : ℝ) : ℂ) / 6, 1 / 4]]
    let tildeA : Matrix (Fin 2) (Fin 2) ℂ := 0
    let ht : ℂ := 1
    ht ≠ 0 ∧
      (tildeA - A).rank = 2 ∧
      Module.finrank ℂ (LinearMap.ker ((singularModeBlock A tildeA ht - 1).mulVecLin)) = 2 ∧
      Module.finrank ℂ (LinearMap.ker ((singularModeBlock A tildeA ht - 1).mulVecLin)) ≠
        2 + (tildeA - A).rank := by
  intro A tildeA ht
  have hht : ht ≠ 0 := one_ne_zero
  have hsq3 : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hdet : (tildeA - A).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [tildeA, A, Matrix.sub_apply, Matrix.zero_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, zero_sub]
    have hval :
        -(1 / 4 : ℂ) * -(1 / 4) -
            -(1 / 4 - ((Real.sqrt 3 : ℝ) : ℂ) / 6) *
              -(1 / 4 + ((Real.sqrt 3 : ℝ) : ℂ) / 6) = 1 / 12 := by
      linear_combination (1 / 36 : ℂ) * hsq3
    rw [hval]; norm_num
  have hrk : (tildeA - A).rank = 2 := by rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  have hker : Module.finrank ℂ
      (LinearMap.ker ((singularModeBlock A tildeA ht - 1).mulVecLin)) = 2 := by
    rw [finrank_ker_singularModeBlock_sub_one A tildeA hht, Fintype.card_fin, hrk]
  refine ⟨hht, hrk, hker, ?_⟩
  rw [hker, hrk]; decide

private lemma isDiagonalizable_blockDiagonal_iff {ι m K : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] [Field K] (M : ι → Matrix m m K) :
    (Matrix.blockDiagonal M).IsDiagonalizable ↔ ∀ k, (M k).IsDiagonalizable := by
  let e : (m × ι) ≃ (Σ _ : ι, m) :=
    { toFun := fun xk ↦ ⟨xk.2, xk.1⟩, invFun := fun kx ↦ (kx.2, kx.1),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hsub : Matrix.blockDiagonal M = (Matrix.blockDiagonal' M).submatrix e e := by
    ext ⟨x, k⟩ ⟨y, k'⟩
    by_cases hk : k = k'
    · subst hk; simp [e]
    · simp [e, Matrix.blockDiagonal_apply, Matrix.blockDiagonal'_apply, hk]
  rw [hsub, PaperLib.Matrix.isDiagonalizable_submatrix_equiv_iff,
    PaperLib.Matrix.isDiagonalizable_blockDiagonal'_iff]

/-- Whenever a diagonalizable spatial pencil $\{M, E\}$ with nonsingular mass modes has at least one
zero stiffness eigenvalue $\lambda_{k_0}^{(E)} = 0$, the preconditioned IRK stage system
$\mathcal{P}^{-1} \mathcal{T}$ is not diagonalizable for any nonzero time step $h_t \neq 0$ and
approximate stage matrix $\tilde{A} \neq A$. -/
theorem not_isDiagonalizable_irkPreconditioner_inv_mul_of_lamE_eq_zero {σ n : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype n] [DecidableEq n]
    {M E U V : Matrix n n ℂ} {lamM lamE : n → ℂ} {ht : ℂ} {A tildeA : Matrix σ σ ℂ}
    (h : IsPencilDiagonalization M E U V lamM lamE) (hM : ∀ k, lamM k ≠ 0)
    (hP : IsUnit (irkPreconditioner M E ht tildeA)) (hht : ht ≠ 0) (hA : tildeA ≠ A)
    (hE0 : ∃ k₀ : n, lamE k₀ = 0) :
    ¬ ((irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A).IsDiagonalizable := by
  intro hdiag
  rw [irkPreconditioner_inv_mul_irkStageMatrix_mixed_eq_conj h hM hP] at hdiag
  set lam := genEigenvalue lamM lamE
  set Q := globalSimilarityMatrix (σ := σ) V lam
  set B := Matrix.blockDiagonal (fun k : n ↦ modePrecondBlock A tildeA ht (lam k))
  have hQdet := (Matrix.isUnit_iff_isUnit_det Q).mp (isUnit_globalSimilarityMatrix h.isUnit_right _)
  let uQinv : (Matrix (σ × (Fin 2 × n)) (σ × (Fin 2 × n)) ℂ)ˣ :=
    ⟨Q⁻¹, Q, Matrix.nonsing_inv_mul Q hQdet, Matrix.mul_nonsing_inv Q hQdet⟩
  have hconj :
      Q * B.submatrix (globalBlockEquiv σ n).symm (globalBlockEquiv σ n).symm * Q⁻¹ =
        (↑uQinv⁻¹ : Matrix _ _ ℂ) *
          B.submatrix (globalBlockEquiv σ n).symm (globalBlockEquiv σ n).symm *
          (uQinv : Matrix _ _ ℂ) := rfl
  rw [hconj, PaperLib.Matrix.isDiagonalizable_conj_iff,
    PaperLib.Matrix.isDiagonalizable_submatrix_equiv_iff,
    isDiagonalizable_blockDiagonal_iff] at hdiag
  obtain ⟨k₀, hk₀⟩ := hE0
  have hlam0 : lam k₀ = 0 := by dsimp only [lam]; rw [genEigenvalue_apply, hk₀, zero_div]
  have hk0_diag := hdiag k₀
  rw [hlam0, modePrecondBlock_zero, isDiagonalizable_singularModeBlock_iff A tildeA hht] at hk0_diag
  exact hA hk0_diag

end Papers.arxiv_2609_34620
