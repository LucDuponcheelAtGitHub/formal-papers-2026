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

public import Papers.arxiv_2609_34620.EigenbasisConditioning
public import Papers.arxiv_2609_34620.GMRESMinimax
public import Papers.arxiv_2609_34620.SingularModeJordan

/-!
# Global Eigenbasis Conditioning and Full / Deflated Preconditioned GMRES Bounds

This module establishes the global eigenvector matrix $\mathcal{S} = \mathcal{Q}
\mathcal{S}_{\mathrm{stage}}$ of the preconditioned IRK wave stage operator
$\mathcal{P}^{-1}\mathcal{T}$, proves the sharp repaired eigenbasis condition-number bound
for Eq. (19), disproves the printed norm-ratio bound across all eigenbases on a concrete
$N = 2, s = 2$ real symmetric positive-definite wave pencil, and combines these conditioning
bounds with the polynomial minimax calculus to bound relative GMRES residuals on both regular
and deflated invariant subspaces:

1. **Global eigenbasis construction and repaired condition-number bound (Section 2, Eq. (19))**:
   constructs `globalStageEigenvectorMatrix` and `globalEigenbasisMatrix`, proves
   $\mathcal{P}^{-1}\mathcal{T} = \mathcal{S}\,\mathrm{diag}(d)\,\mathcal{S}^{-1}$ when all
   spatial modes $\lambda_k \neq 0$ and all parametric blocks $X_{\pm \theta_k}$ are
   diagonalizable, proves the sharp upper bound on $\kappa_2(\mathcal{S})$ (and its
   conjugate-symmetric specialization for real pencils and real IRK schemes), and exhibits a
   concrete $N = 2, s = 2$ real SPD pencil where printed Eq. (19) fails for *every* eigenbasis
   $\mathcal{S}$.
2. **Preconditioned GMRES bounds and Section 3 deflated regular-subspace analysis**: derives
   end-to-end discrete and boundary-reduced relative GMRES residual bounds for
   $\mathcal{P}^{-1}\mathcal{T}$, and formalizes the deflated regular-mode invariant subspace
   when singular spatial modes ($\lambda_k = 0$, such as Neumann boundary conditions) are
   excluded.

## Main declarations

* `Papers.arxiv_2609_34620.globalStageEigenvectorMatrix`,
  `Papers.arxiv_2609_34620.globalEigenbasisMatrix`,
  `Papers.arxiv_2609_34620.isUnit_globalStageEigenvectorMatrix`,
  `Papers.arxiv_2609_34620.isUnit_globalEigenbasisMatrix`,
  `Papers.arxiv_2609_34620.irkPreconditioner_inv_mul_irkStageMatrix_eq_diag`: global
  diagonalization of $\mathcal{P}^{-1}\mathcal{T}$ via $\mathcal{S}$.
* `Papers.arxiv_2609_34620.l2CondNumber_globalSimilarityMatrix_le`,
  `Papers.arxiv_2609_34620.l2CondNumber_globalStageEigenvectorMatrix`,
  `Papers.arxiv_2609_34620.l2CondNumber_globalEigenbasisMatrix_le`,
  `Papers.arxiv_2609_34620.l2CondNumber_globalEigenbasisMatrix_conj_le`,
  `Papers.arxiv_2609_34620.exists_spd_pencil_printed_eigenbasis_bound_false`: sharp repaired
  eigenbasis condition-number bound and all-eigenbasis counterexample to printed Eq. (19).
* `Papers.arxiv_2609_34620.isUnit_irkPreconditioner_inv_mul`,
  `Papers.arxiv_2609_34620.preconditioned_gmres_residual_div_le`,
  `Papers.arxiv_2609_34620.preconditioned_gmres_residual_div_le_frontier`: full discrete and
  boundary-reduced relative GMRES residual bounds for $\mathcal{P}^{-1}\mathcal{T}$.
* `Papers.arxiv_2609_34620.regularModeBlockOperator`,
  `Papers.arxiv_2609_34620.regularModeOperator`,
  `Papers.arxiv_2609_34620.regularModeEigenbasisMatrix`,
  `Papers.arxiv_2609_34620.l2CondNumber_regularModeEigenbasisMatrix_le`,
  `Papers.arxiv_2609_34620.regularModeBlockOperator_eq_diag`,
  `Papers.arxiv_2609_34620.deflated_preconditioned_gmres_residual_div_le`,
  `Papers.arxiv_2609_34620.deflated_preconditioned_gmres_residual_div_le_bound`: Section 3
  deflated regular-mode operator conditioning and GMRES residual bounds (extended to the full
  mixed-spectrum invariant subspace in `DeflatedGMRES.lean`).

## Source correspondence

* Eq. (18), Eq. (19) (`arXiv:2609.34620v1`, Section 2,
  lines 391–401): `globalStageEigenvectorMatrix`, `globalEigenbasisMatrix`,
  `isUnit_globalStageEigenvectorMatrix`, `isUnit_globalEigenbasisMatrix`,
  `irkPreconditioner_inv_mul_irkStageMatrix_eq_diag`, `l2CondNumber_globalSimilarityMatrix_le`,
  `l2CondNumber_globalStageEigenvectorMatrix`, `l2CondNumber_globalEigenbasisMatrix_le`,
  `l2CondNumber_globalEigenbasisMatrix_conj_le`,
  `exists_spd_pencil_printed_eigenbasis_bound_false`.
* Eq. (7), Section 3 (`arXiv:2609.34620v1`, Section 1.2 lines 148–163 and Section 3
  lines 441–465): `isUnit_irkPreconditioner_inv_mul`, `preconditioned_gmres_residual_div_le`,
  `preconditioned_gmres_residual_div_le_frontier`, `regularModeBlockOperator`,
  `regularModeOperator`, `regularModeEigenbasisMatrix`,
  `l2CondNumber_regularModeEigenbasisMatrix_le`, `regularModeBlockOperator_eq_diag`,
  `deflated_preconditioned_gmres_residual_div_le`,
  `deflated_preconditioned_gmres_residual_div_le_bound`.

## Formalization Notes

* In Eq. (19) (`arXiv:2609.34620v1`, Section 2, lines 396–400), the condition number bound for
  the global eigenbasis $\mathcal{S}$ is printed as
  $\kappa(\mathcal{S}) \le \kappa(\mathcal{V}) \cdot (\max_k \Vert F_{\theta_k} \Vert /
  \min_k \Vert F_{\theta_k} \Vert) \cdot (\max_k \Vert S_{\theta_k} \Vert /
  \min_k \Vert S_{\theta_k} \Vert)$, taking ratios $\max / \min$ of forward norms rather than
  products of forward and inverse supremum norms. The sharp bound replaces the two quotients by
  $\mathrm{modalScalingFactor}(\lambda) = (\max_k \Vert F_{\lambda_k}^{-1} \Vert_2)
  (\max_k \Vert F_{\lambda_k} \Vert_2)$ and $(\max_k \Vert S_{\theta_k} \Vert_2)
  (\max_k \Vert S_{\theta_k}^{-1} \Vert_2)$ (`l2CondNumber_globalEigenbasisMatrix_le`,
  `l2CondNumber_globalEigenbasisMatrix_conj_le`), and
  `exists_spd_pencil_printed_eigenbasis_bound_false` proves that the printed inequality fails for
  *every* eigenbasis $\mathcal{S}$ on a concrete $N = 2, s = 2$ real symmetric positive-definite
  wave pencil.
-/

public section

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_34620

/-! ### 1. Global Eigenbasis Construction and Repaired Conditioning Bound (Eq. (19)) -/

/-- Block-diagonal stage eigenvector matrix
$\mathcal{S}_{\mathrm{stage}} = \Pi_{\mathrm{glob}}^\top \,
\mathrm{diag}_{k}(S_{k,+}, S_{k,-}) \, \Pi_{\mathrm{glob}}$ assembling the $s \times s$
eigenvector matrices of $X_{\theta_k}$ and $X_{-\theta_k}$. -/
def globalStageEigenvectorMatrix {σ n : Type*} [DecidableEq n]
    (Spos Sneg : n → Matrix σ σ ℂ) :
    Matrix (σ × (Fin 2 × n)) (σ × (Fin 2 × n)) ℂ :=
  (Matrix.blockDiagonal (fun k : n ↦ Matrix.fromBlocks (Spos k) 0 0 (Sneg k))).submatrix
    (globalBlockEquiv σ n).symm (globalBlockEquiv σ n).symm

theorem globalStageEigenvectorMatrix_def {σ n : Type*} [DecidableEq n]
    (Spos Sneg : n → Matrix σ σ ℂ) :
    globalStageEigenvectorMatrix Spos Sneg =
      (Matrix.blockDiagonal (fun k : n ↦ Matrix.fromBlocks (Spos k) 0 0 (Sneg k))).submatrix
        (globalBlockEquiv σ n).symm (globalBlockEquiv σ n).symm := by rfl

@[simp, grind =]
theorem globalStageEigenvectorMatrix_apply {σ n : Type*}
    [DecidableEq n] (Spos Sneg : n → Matrix σ σ ℂ) (x y : σ × (Fin 2 × n)) :
    globalStageEigenvectorMatrix Spos Sneg x y =
      Matrix.blockDiagonal (fun k : n ↦ Matrix.fromBlocks (Spos k) 0 0 (Sneg k))
        ((globalBlockEquiv σ n).symm x) ((globalBlockEquiv σ n).symm y) := by rfl

/-- The global eigenvector matrix $\mathcal{S} = \mathcal{Q} \, \mathcal{S}_{\mathrm{stage}}$ of
$\mathcal{P}^{-1}\mathcal{T}$ when each $s \times s$ block $X_{\pm \theta_k}$ is diagonalized
by $S_{k,\pm}$. -/
noncomputable def globalEigenbasisMatrix {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] (V : Matrix n n ℂ) (lam : n → ℂ)
    (Spos Sneg : n → Matrix σ σ ℂ) :
    Matrix (σ × (Fin 2 × n)) (σ × (Fin 2 × n)) ℂ :=
  globalSimilarityMatrix V lam * globalStageEigenvectorMatrix Spos Sneg

theorem globalEigenbasisMatrix_def {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] (V : Matrix n n ℂ) (lam : n → ℂ)
    (Spos Sneg : n → Matrix σ σ ℂ) :
    globalEigenbasisMatrix V lam Spos Sneg =
      globalSimilarityMatrix V lam * globalStageEigenvectorMatrix Spos Sneg := by rfl

@[simp, grind =]
theorem globalEigenbasisMatrix_apply {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] (V : Matrix n n ℂ) (lam : n → ℂ)
    (Spos Sneg : n → Matrix σ σ ℂ) (x y : σ × (Fin 2 × n)) :
    globalEigenbasisMatrix V lam Spos Sneg x y =
      (globalSimilarityMatrix (σ := σ) V lam * globalStageEigenvectorMatrix Spos Sneg) x y := by rfl

/-- Invertibility of `globalStageEigenvectorMatrix Spos Sneg` whenever every block $S_{k,+}$ and
$S_{k,-}$ is invertible. -/
theorem isUnit_globalStageEigenvectorMatrix {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] {Spos Sneg : n → Matrix σ σ ℂ}
    (hS : ∀ k, IsUnit (Spos k) ∧ IsUnit (Sneg k)) :
    IsUnit (globalStageEigenvectorMatrix Spos Sneg) := by
  rw [globalStageEigenvectorMatrix_def, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_submatrix_equiv_self, ← Matrix.isUnit_iff_isUnit_det]
  refine isUnit_blockDiagonal_of_isUnit fun k ↦ ?_
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁, IsUnit.mul_iff]
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mp (hS k).1,
    (Matrix.isUnit_iff_isUnit_det _).mp (hS k).2⟩

/-- Invertibility of `globalEigenbasisMatrix V lam Spos Sneg` whenever $V$ and all stage
eigenvector blocks $S_{k,\pm}$ are invertible. -/
theorem isUnit_globalEigenbasisMatrix {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] {V : Matrix n n ℂ} {lam : n → ℂ}
    {Spos Sneg : n → Matrix σ σ ℂ} (hV : IsUnit V)
    (hS : ∀ k, IsUnit (Spos k) ∧ IsUnit (Sneg k)) :
    IsUnit (globalEigenbasisMatrix V lam Spos Sneg) :=
  (isUnit_globalSimilarityMatrix hV lam).mul (isUnit_globalStageEigenvectorMatrix hS)

private lemma submatrix_symm_mul_submatrix_symm {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix α α ℂ) :
    A.submatrix e.symm e.symm * B.submatrix e.symm e.symm = (A * B).submatrix e.symm e.symm := by
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact e.symm.sum_comp fun i ↦ A (e.symm x) i * B i (e.symm y)

private lemma submatrix_symm_inv_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (A : Matrix α α ℂ) :
    (A.submatrix e.symm e.symm)⁻¹ = A⁻¹.submatrix e.symm e.symm := by
  by_cases hA : IsUnit A
  · have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    apply Matrix.inv_eq_right_inv
    rw [submatrix_symm_mul_submatrix_symm, Matrix.mul_nonsing_inv A hdetA]
    ext x y
    simp [Matrix.one_apply]
  · have hnotA : ¬ IsUnit A.det := mt (Matrix.isUnit_iff_isUnit_det A).mpr hA
    have hnotSub : ¬ IsUnit (A.submatrix e.symm e.symm).det := by
      rwa [Matrix.det_submatrix_equiv_self]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hnotSub, Matrix.nonsing_inv_apply_not_isUnit _ hnotA]
    rfl

private lemma fromBlocks_diag_eq_diagonal {σ : Type*} [DecidableEq σ] (d₁ d₂ : σ → ℂ) :
    Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) =
      Matrix.diagonal (Sum.elim d₁ d₂) := by
  ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply]

private lemma submatrix_blockDiagonal_fromBlocks_eq_diag {σ ι : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    {Xpos Xneg Spos Sneg : ι → Matrix σ σ ℂ} {dpos dneg : ι → σ → ℂ}
    (hS : ∀ k, IsUnit (Spos k) ∧ IsUnit (Sneg k))
    (hdiagPos : ∀ k, Xpos k = Spos k * Matrix.diagonal (dpos k) * (Spos k)⁻¹)
    (hdiagNeg : ∀ k, Xneg k = Sneg k * Matrix.diagonal (dneg k) * (Sneg k)⁻¹) :
    let e := globalBlockEquiv σ ι
    let Sstg := globalStageEigenvectorMatrix Spos Sneg
    let d : σ × (Fin 2 × ι) → ℂ := fun y ↦
      Sum.elim (dpos (e.symm y).2) (dneg (e.symm y).2) (e.symm y).1
    (Matrix.blockDiagonal (fun k : ι ↦ Matrix.fromBlocks (Xpos k) 0 0 (Xneg k))).submatrix
      e.symm e.symm = Sstg * Matrix.diagonal d * Sstg⁻¹ := by
  intro e Sstg d
  have hunit_fb : ∀ k : ι, IsUnit (Matrix.fromBlocks (Spos k) 0 0 (Sneg k)) := fun k ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁, IsUnit.mul_iff]
    exact ⟨(Matrix.isUnit_iff_isUnit_det _).mp (hS k).1,
      (Matrix.isUnit_iff_isUnit_det _).mp (hS k).2⟩
  have hblk :
      Matrix.blockDiagonal (fun k : ι ↦ Matrix.fromBlocks (Xpos k) 0 0 (Xneg k)) =
      Matrix.blockDiagonal (fun k : ι ↦ Matrix.fromBlocks (Spos k) 0 0 (Sneg k)) *
        Matrix.blockDiagonal (fun k : ι ↦ Matrix.diagonal (Sum.elim (dpos k) (dneg k))) *
        (Matrix.blockDiagonal (fun k : ι ↦ Matrix.fromBlocks (Spos k) 0 0 (Sneg k)))⁻¹ := by
    rw [inv_blockDiagonal_of_isUnit hunit_fb]
    ext ⟨i, k⟩ ⟨j, k'⟩
    by_cases hk : k = k'
    · subst hk
      have hsum₁ :
          ∑ x : (σ ⊕ σ) × ι,
            (∑ y : (σ ⊕ σ) × ι,
              Matrix.blockDiagonal (fun k ↦ Matrix.fromBlocks (Spos k) 0 0 (Sneg k)) (i, k) y *
                Matrix.blockDiagonal (fun k ↦ Matrix.diagonal (Sum.elim (dpos k) (dneg k))) y x) *
              Matrix.blockDiagonal (fun k ↦ (Matrix.fromBlocks (Spos k) 0 0 (Sneg k))⁻¹) x (j, k) =
          (Matrix.fromBlocks (Spos k) 0 0 (Sneg k) *
            Matrix.diagonal (Sum.elim (dpos k) (dneg k)) *
            (Matrix.fromBlocks (Spos k) 0 0 (Sneg k))⁻¹) i j := by
        simp only [Matrix.mul_apply, Matrix.blockDiagonal_apply]
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single k]
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [↓reduceIte]
          congr 1
          rw [Fintype.sum_prod_type_right, Finset.sum_eq_single k]
          · simp
          · intro b _ hb; simp [hb]
          · intro hk'; exact False.elim (hk' (Finset.mem_univ k))
        · intro b _ hb; simp [hb]
        · intro hk'; exact False.elim (hk' (Finset.mem_univ k))
      rw [Matrix.blockDiagonal_apply_eq]
      simp only [Matrix.mul_apply]
      rw [hsum₁, ← fromBlocks_diag_eq_diagonal,
        inv_fromBlocks_zero (hS k).1 (hS k).2, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [hdiagPos k, hdiagNeg k]
    · rw [Matrix.blockDiagonal_apply_ne _ _ _ hk, Matrix.mul_apply]
      symm
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxk : x.2 = k'
      · have hxk' : k ≠ x.2 := fun h ↦ hk (h.trans hxk)
        have hzero :
            (Matrix.blockDiagonal (fun k ↦ Matrix.fromBlocks (Spos k) 0 0 (Sneg k)) *
              Matrix.blockDiagonal (fun k ↦ Matrix.diagonal (Sum.elim (dpos k) (dneg k))))
              (i, k) x = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          by_cases hyk : k = y.2
          · have hyx : y.2 ≠ x.2 := hyk ▸ hxk'
            rw [Matrix.blockDiagonal_apply_ne _ _ _ hyx, mul_zero]
          · rw [Matrix.blockDiagonal_apply_ne _ _ _ hyk, zero_mul]
        rw [hzero, zero_mul]
      · rw [Matrix.blockDiagonal_apply_ne _ _ _ hxk, mul_zero]
  have hdiag_eq :
      (Matrix.blockDiagonal (fun k : ι ↦
        Matrix.diagonal (Sum.elim (dpos k) (dneg k)))).submatrix e.symm e.symm =
      Matrix.diagonal d := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [d]
    · simp [d, hxy]
  rw [hblk, ← submatrix_symm_mul_submatrix_symm, ← submatrix_symm_mul_submatrix_symm,
    ← submatrix_symm_inv_eq, hdiag_eq]
  rfl

/-- Global diagonalization of $\mathcal{P}^{-1}\mathcal{T} = \mathcal{S} \, \mathrm{diag}(d) \,
\mathcal{S}^{-1}$ via
$\mathcal{S} = \mathrm{globalEigenbasisMatrix}\,V\,\lambda\,S_{\mathrm{pos}}\,S_{\mathrm{neg}}$
when all spatial eigenvalues $\lambda_k \neq 0$ and each parametric block $X_{\pm \theta_k}$ is
diagonalizable. -/
theorem irkPreconditioner_inv_mul_irkStageMatrix_eq_diag {σ n : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype n] [DecidableEq n]
    {M E U V : Matrix n n ℂ} {lamM lamE : n → ℂ} {ht : ℂ} {A tildeA : Matrix σ σ ℂ}
    {Spos Sneg : n → Matrix σ σ ℂ} {dpos dneg : n → σ → ℂ}
    (h : IsPencilDiagonalization M E U V lamM lamE) (hM : ∀ k, lamM k ≠ 0)
    (hlam : ∀ k, genEigenvalue lamM lamE k ≠ 0)
    (hP : IsUnit (irkPreconditioner M E ht tildeA))
    (hS : ∀ k, IsUnit (Spos k) ∧ IsUnit (Sneg k))
    (hdiagPos : ∀ k,
      paramSystemMatrix A tildeA (waveTheta ht (genEigenvalue lamM lamE k)) =
        Spos k * Matrix.diagonal (dpos k) * (Spos k)⁻¹)
    (hdiagNeg : ∀ k,
      paramSystemMatrix A tildeA (-waveTheta ht (genEigenvalue lamM lamE k)) =
        Sneg k * Matrix.diagonal (dneg k) * (Sneg k)⁻¹) :
    let lam := genEigenvalue lamM lamE
    let S := globalEigenbasisMatrix V lam Spos Sneg
    let d : σ × (Fin 2 × n) → ℂ := fun y ↦
      Sum.elim (dpos ((globalBlockEquiv σ n).symm y).2) (dneg ((globalBlockEquiv σ n).symm y).2)
        ((globalBlockEquiv σ n).symm y).1
    (irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A =
      S * Matrix.diagonal d * S⁻¹ := by
  intro lam S d
  let Q := globalSimilarityMatrix (σ := σ) V lam
  let Sstg := globalStageEigenvectorMatrix Spos Sneg
  rw [irkPreconditioner_inv_mul_irkStageMatrix_eq_conj h hM hlam hP,
    submatrix_blockDiagonal_fromBlocks_eq_diag hS hdiagPos hdiagNeg]
  change Q * (Sstg * Matrix.diagonal d * Sstg⁻¹) * Q⁻¹ =
    (Q * Sstg) * Matrix.diagonal d * (Q * Sstg)⁻¹
  rw [Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]

private lemma l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (U : Matrix α β ℂ) (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  set TU := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) U
  refine ContinuousLinearMap.opNorm_le_bound TU zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖TU x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have h1 : ∀ i : α, ‖(TU x).ofLp i‖ ^ 2 =
        Complex.re (star ((TU x).ofLp i) * (TU x).ofLp i) := fun i ↦ by
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]; norm_cast
    have h2 : ∀ j : β, ‖x.ofLp j‖ ^ 2 =
        Complex.re (star (x.ofLp j) * x.ofLp j) := fun j ↦ by
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]; norm_cast
    simp_rw [h1, h2, ← Complex.re_sum]
    congr 1
    have hinner : ∑ i : α, star ((TU x).ofLp i) * (TU x).ofLp i =
        ∑ j : β, star (x.ofLp j) * x.ofLp j := by
      change ∑ i : α, star ((U *ᵥ x.ofLp) i) * (U *ᵥ x.ofLp) i =
        ∑ j : β, star (x.ofLp j) * x.ofLp j
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
      calc
        ∑ i : α, (∑ j : β, star (U i j) * star (x.ofLp j)) * ∑ k : β, U i k * x.ofLp k
          = ∑ k : β, ∑ j : β, star (x.ofLp j) * ((Uᴴ * U) j k) * x.ofLp k := by
            simp only [Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply,
              Matrix.conjTranspose_apply]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ j : β, star (x.ofLp j) * x.ofLp j := by
            simp [hU, Matrix.one_apply]
    exact hinner
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le

private lemma l2_opNorm_mul_le {α β γ : Type*} [Fintype α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (A : Matrix α β ℂ) (B : Matrix β γ ℂ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  have hcomp :
      ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (A * B)) =
      ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A).comp
        ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) B) := by
    ext x i
    change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i
    rw [Matrix.mulVec_mulVec]
  rw [hcomp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Spectral condition-number bound $\kappa_2(\mathcal{Q}) \le \kappa_2(V) \cdot
\mathrm{modalScalingFactor}(\lambda)$ for the global modal-spatial similarity matrix
$\mathcal{Q} = \mathrm{globalSimilarityMatrix}\,V\,\lambda$. -/
theorem l2CondNumber_globalSimilarityMatrix_le {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Nonempty σ] [Fintype n] [DecidableEq n] [Nonempty n] (V : Matrix n n ℂ)
    {lam : n → ℂ} (hlam : ∀ k, lam k ≠ 0) :
    (globalSimilarityMatrix (σ := σ) V lam).l2CondNumber ≤
      V.l2CondNumber * modalScalingFactor lam := by
  rw [globalSimilarityMatrix_def]
  set A₁ : Matrix (σ × (Fin 2 × n)) (σ × (Fin 2 × n)) ℂ := stageWaveBlockLift σ V
  set A₂ : Matrix (σ × (Fin 2 × n)) ((σ × Fin 2) × n) ℂ := modePermMatrix ℂ σ n
  set A₃ : Matrix ((σ × Fin 2) × n) ((σ ⊕ σ) × n) ℂ :=
    Matrix.blockDiagonal (fun k : n ↦ localModeSimilarity (σ := σ) (lam k))
  set A₄ : Matrix ((σ ⊕ σ) × n) (σ × (Fin 2 × n)) ℂ :=
    ((1 : Matrix ((σ ⊕ σ) × n) ((σ ⊕ σ) × n) ℂ).submatrix
      (globalBlockEquiv σ n).symm id)ᵀ
  let D : Matrix ((σ × Fin 2) × n) ((σ × Fin 2) × n) ℂ :=
    Matrix.blockDiagonal (fun k : n ↦ (1 : Matrix σ σ ℂ) ⊗ₖ modeTransformTwo (lam k))
  let P₃ : Matrix ((σ × Fin 2) × n) ((σ ⊕ σ) × n) ℂ :=
    Matrix.blockDiagonal (fun _ : n ↦ redBlackPermMatrix ℂ σ)
  let e₃ : (σ ⊕ σ) × n ≃ (σ × Fin 2) × n :=
    Equiv.prodCongr (redBlackEquiv σ) (Equiv.refl n)
  have hD_unit : ∀ k : n, IsUnit ((1 : Matrix σ σ ℂ) ⊗ₖ modeTransformTwo (lam k)) := fun k ↦ by
    rw [← stageModeTransform_def]
    exact isUnit_stageModeTransform (hlam k)
  have hP₃_entry : ∀ (x : (σ × Fin 2) × n) (y : (σ ⊕ σ) × n),
      P₃ x y = if e₃.symm x = y then 1 else 0 := by
    rintro ⟨i, k⟩ ⟨j, k'⟩
    by_cases hk : k = k'
    · subst hk
      dsimp only [P₃, e₃]
      simp [Matrix.blockDiagonal_apply_eq, redBlackPermMatrix_apply]
    · dsimp only [P₃, e₃]
      simp [Matrix.blockDiagonal_apply_ne _ _ _ hk, hk]
  have hP₃_unitary : P₃ᴴ * P₃ = 1 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hP₃_entry, Matrix.one_apply,
      apply_ite star, star_one, star_zero, Equiv.symm_apply_eq, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (e₃ x)]
    simp [EmbeddingLike.apply_eq_iff_eq]
  have hP₃_right : P₃ * P₃ᴴ = 1 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hP₃_entry, Matrix.one_apply,
      apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ (e₃.symm y)]
    simp [EmbeddingLike.apply_eq_iff_eq]
  have hA₃_eq : A₃ = D⁻¹ * P₃ := by
    dsimp only [A₃, D, P₃]
    rw [inv_blockDiagonal_of_isUnit hD_unit]
    ext ⟨i, k⟩ ⟨j, k'⟩
    by_cases hk : k = k'
    · subst hk
      simp only [Matrix.mul_apply, Matrix.blockDiagonal_apply]
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single k]
      · simp [localModeSimilarity_of_ne_zero (hlam k), stageModeTransform_def, Matrix.mul_apply,
          mul_ite]
      · intro b _ hb; simp [hb]
      · intro hk'; exact False.elim (hk' (Finset.mem_univ k))
    · simp only [Matrix.blockDiagonal_apply_ne _ _ _ hk, Matrix.mul_apply,
        Matrix.blockDiagonal_apply]
      symm
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxk : k = x.2
      · have hxk' : x.2 ≠ k' := fun h ↦ hk (hxk.trans h)
        simp [hxk']
      · simp [hxk]
  have hA₄_eq : A₄ = (1 : Matrix (σ × (Fin 2 × n)) (σ × (Fin 2 × n)) ℂ).submatrix
      (globalBlockEquiv σ n) id := by
    ext x y
    rcases x with ⟨s | s, k⟩ <;> rcases y with ⟨a, c, k'⟩ <;> fin_cases c <;>
      simp [A₄, Matrix.one_apply, eq_comm]
  have hA₄_unitary : A₄ᴴ * A₄ = 1 := by
    ext x y
    rw [hA₄_eq, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
      apply_ite star, star_one, star_zero, ← Equiv.eq_symm_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ ((globalBlockEquiv σ n).symm x)]
    rcases x with ⟨a, c, k⟩
    rcases y with ⟨a', c', k'⟩
    fin_cases c <;> fin_cases c' <;> simp
  have hA₄_right : A₄ * A₄ᴴ = 1 := by
    ext x y
    rw [hA₄_eq, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
      apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ ((globalBlockEquiv σ n) y)]
    simp [EmbeddingLike.apply_eq_iff_eq]
  let M : Matrix (σ × (Fin 2 × n)) (σ × (Fin 2 × n)) ℂ := A₂ * A₃ * A₄
  have hM_inv : M⁻¹ = A₄ᴴ * (P₃ᴴ * D) * A₂ᴴ := by
    apply Matrix.inv_eq_right_inv
    have hD_isUnit : IsUnit D := isUnit_blockDiagonal_of_isUnit hD_unit
    have hdetD : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD_isUnit
    have hA₂_right : A₂ * A₂ᴴ = 1 := modePermMatrix_mul_conjTranspose_self σ n
    calc
      A₂ * A₃ * A₄ * (A₄ᴴ * (P₃ᴴ * D) * A₂ᴴ)
        = A₂ * (D⁻¹ * P₃) * (A₄ * A₄ᴴ) * (P₃ᴴ * D) * A₂ᴴ := by
          rw [hA₃_eq]; simp only [Matrix.mul_assoc]
      _ = A₂ * D⁻¹ * (P₃ * P₃ᴴ) * D * A₂ᴴ := by
          rw [hA₄_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = A₂ * (D⁻¹ * D) * A₂ᴴ := by
          rw [hP₃_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul D hdetD, Matrix.mul_one, hA₂_right]
  have hA₂_norm : ‖A₂‖ ≤ 1 := by
    rw [l2_opNorm_modePermMatrix]
  have hA₂H_norm : ‖A₂ᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]; exact hA₂_norm
  have hP₃_norm : ‖P₃‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one P₃ hP₃_unitary
  have hP₃H_norm : ‖P₃ᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]; exact hP₃_norm
  have hA₄_norm : ‖A₄‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one A₄ hA₄_unitary
  have hA₄H_norm : ‖A₄ᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]; exact hA₄_norm
  have hM_norm : ‖M‖ ≤ ‖D⁻¹‖ := by
    calc
      ‖A₂ * A₃ * A₄‖ ≤ ‖A₂ * A₃‖ * ‖A₄‖ := l2_opNorm_mul_le _ _
      _ ≤ (‖A₂‖ * ‖A₃‖) * ‖A₄‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) (norm_nonneg _)
      _ = (‖A₂‖ * ‖D⁻¹ * P₃‖) * ‖A₄‖ := by rw [hA₃_eq]
      _ ≤ (‖A₂‖ * (‖D⁻¹‖ * ‖P₃‖)) * ‖A₄‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (l2_opNorm_mul_le _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ (1 * (‖D⁻¹‖ * 1)) * 1 :=
          mul_le_mul (mul_le_mul hA₂_norm
            (mul_le_mul_of_nonneg_left hP₃_norm (norm_nonneg _))
            (by positivity) zero_le_one) hA₄_norm (norm_nonneg _) (by positivity)
      _ = ‖D⁻¹‖ := by ring
  have hMinv_norm : ‖M⁻¹‖ ≤ ‖D‖ := by
    rw [hM_inv]
    calc
      ‖A₄ᴴ * (P₃ᴴ * D) * A₂ᴴ‖ ≤ ‖A₄ᴴ * (P₃ᴴ * D)‖ * ‖A₂ᴴ‖ := l2_opNorm_mul_le _ _
      _ ≤ (‖A₄ᴴ‖ * ‖P₃ᴴ * D‖) * ‖A₂ᴴ‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) (norm_nonneg _)
      _ ≤ (‖A₄ᴴ‖ * (‖P₃ᴴ‖ * ‖D‖)) * ‖A₂ᴴ‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (l2_opNorm_mul_le _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ (1 * (1 * ‖D‖)) * 1 :=
          mul_le_mul (mul_le_mul hA₄H_norm
            (mul_le_mul_of_nonneg_right hP₃H_norm (norm_nonneg _))
            (by positivity) zero_le_one) hA₂H_norm (norm_nonneg _) (by positivity)
      _ = ‖D‖ := by ring
  have hM_cond : M.l2CondNumber ≤ modalScalingFactor lam := by
    calc
      M.l2CondNumber = ‖M‖ * ‖M⁻¹‖ := Matrix.l2CondNumber_def M
      _ ≤ ‖D⁻¹‖ * ‖D‖ :=
          mul_le_mul hM_norm hMinv_norm (norm_nonneg _) (norm_nonneg _)
      _ = ‖D‖ * ‖D⁻¹‖ := mul_comm _ _
      _ = D.l2CondNumber := (Matrix.l2CondNumber_def D).symm
      _ = modalScalingFactor lam :=
          l2CondNumber_blockDiagonal_one_kronecker_modeTransformTwo hlam
  have hA₁ : A₁.l2CondNumber = V.l2CondNumber := l2CondNumber_stageWaveBlockLift V
  have hassoc : A₁ * A₂ * A₃ * A₄ = A₁ * M := by
    dsimp only [M]; simp only [Matrix.mul_assoc]
  rw [hassoc]
  calc
    (A₁ * M).l2CondNumber ≤ A₁.l2CondNumber * M.l2CondNumber :=
      Matrix.l2CondNumber_mul_le A₁ M
    _ ≤ V.l2CondNumber * modalScalingFactor lam :=
      (mul_le_mul_of_nonneg_left hM_cond (Matrix.l2CondNumber_nonneg V)).trans_eq' (by rw [hA₁])

/-- Spectral condition number of `globalStageEigenvectorMatrix Spos Sneg`. -/
theorem l2CondNumber_globalStageEigenvectorMatrix {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] [Nonempty n]
    {Spos Sneg : n → Matrix σ σ ℂ} (hS : ∀ k, IsUnit (Spos k) ∧ IsUnit (Sneg k)) :
    (globalStageEigenvectorMatrix Spos Sneg).l2CondNumber =
      sSup (Set.range fun k : n ↦ max ‖Spos k‖ ‖Sneg k‖) *
        sSup (Set.range fun k : n ↦ max ‖(Spos k)⁻¹‖ ‖(Sneg k)⁻¹‖) := by
  have hunit_fb : ∀ k : n, IsUnit (Matrix.fromBlocks (Spos k) 0 0 (Sneg k)) := fun k ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁, IsUnit.mul_iff]
    exact ⟨(Matrix.isUnit_iff_isUnit_det _).mp (hS k).1,
      (Matrix.isUnit_iff_isUnit_det _).mp (hS k).2⟩
  rw [globalStageEigenvectorMatrix_def, l2CondNumber_submatrix_equiv,
    l2CondNumber_blockDiagonal hunit_fb]
  simp_rw [l2_opNorm_fromBlocks_zero, l2_opNorm_fromBlocks_zero_inv (hS _).1 (hS _).2]

/-- **Repaired eigenbasis condition-number bound (Section 2, Eq. (19))**:
for any nonsingular spatial eigenvector matrix $V$, nonzero spatial eigenvalues $\lambda_k \neq 0$,
and invertible stage eigenvector blocks $S_{k,\pm}$,
$$\kappa_2(\mathcal{S}) \le \kappa_2(V) \cdot \mathrm{modalScalingFactor}(\lambda) \cdot
\left(\sup_k \max(\Vert S_{k,+} \Vert_2, \Vert S_{k,-} \Vert_2)\right) \cdot
\left(\sup_k \max(\Vert S_{k,+}^{-1} \Vert_2, \Vert S_{k,-}^{-1} \Vert_2)\right).$$ -/
theorem l2CondNumber_globalEigenbasisMatrix_le {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Nonempty σ] [Fintype n] [DecidableEq n] [Nonempty n]
    (V : Matrix n n ℂ) {lam : n → ℂ} (hlam : ∀ k, lam k ≠ 0)
    {Spos Sneg : n → Matrix σ σ ℂ} (hS : ∀ k, IsUnit (Spos k) ∧ IsUnit (Sneg k)) :
    (globalEigenbasisMatrix V lam Spos Sneg).l2CondNumber ≤
      V.l2CondNumber * modalScalingFactor lam *
        (sSup (Set.range fun k : n ↦ max ‖Spos k‖ ‖Sneg k‖) *
          sSup (Set.range fun k : n ↦ max ‖(Spos k)⁻¹‖ ‖(Sneg k)⁻¹‖)) := by
  calc
    (globalEigenbasisMatrix V lam Spos Sneg).l2CondNumber
      ≤ (globalSimilarityMatrix (σ := σ) V lam).l2CondNumber *
          (globalStageEigenvectorMatrix Spos Sneg).l2CondNumber :=
        Matrix.l2CondNumber_mul_le _ _
    _ ≤ (V.l2CondNumber * modalScalingFactor lam) *
          (globalStageEigenvectorMatrix Spos Sneg).l2CondNumber :=
        mul_le_mul_of_nonneg_right (l2CondNumber_globalSimilarityMatrix_le V hlam)
          (Matrix.l2CondNumber_nonneg _)
    _ = V.l2CondNumber * modalScalingFactor lam *
          (sSup (Set.range fun k : n ↦ max ‖Spos k‖ ‖Sneg k‖) *
            sSup (Set.range fun k : n ↦ max ‖(Spos k)⁻¹‖ ‖(Sneg k)⁻¹‖)) := by
        rw [l2CondNumber_globalStageEigenvectorMatrix hS]

private lemma l2_opNorm_map_star {σ : Type*} [Fintype σ] [DecidableEq σ] (A : Matrix σ σ ℂ) :
    ‖A.map star‖ = ‖A‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  set TA := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A
  set TAstar := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (A.map star)
  have hnorm : ∀ (M₁ M₂ : EuclideanSpace ℂ σ →L[ℂ] EuclideanSpace ℂ σ),
      (∀ x : EuclideanSpace ℂ σ,
        ‖M₁ x‖ = ‖M₂ (WithLp.toLp 2 (fun j ↦ star (x.ofLp j)))‖) → ‖M₁‖ ≤ ‖M₂‖ := by
    intro M₁ M₂ hM
    refine ContinuousLinearMap.opNorm_le_bound M₁ (norm_nonneg M₂) fun x ↦ ?_
    rw [hM x]
    refine (M₂.le_opNorm _).trans_eq ?_
    congr 1
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  refine le_antisymm (hnorm TAstar TA fun x ↦ ?_) (hnorm TA TAstar fun x ↦ ?_)
  · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hentry : (TAstar x).ofLp i =
        star ((TA (WithLp.toLp 2 (fun j ↦ star (x.ofLp j)))).ofLp i) := by
      change ((A.map star) *ᵥ x.ofLp) i = star ((A *ᵥ (fun j ↦ star (x.ofLp j))) i)
      simp [Matrix.mulVec, dotProduct]
    rw [hentry, norm_star]
  · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hentry : (TA x).ofLp i =
        star ((TAstar (WithLp.toLp 2 (fun j ↦ star (x.ofLp j)))).ofLp i) := by
      change (A *ᵥ x.ofLp) i = star (((A.map star) *ᵥ (fun j ↦ star (x.ofLp j))) i)
      simp [Matrix.mulVec, dotProduct]
    rw [hentry, norm_star]

private lemma map_star_inv {σ : Type*} [Fintype σ] [DecidableEq σ] {A : Matrix σ σ ℂ}
    (hA : IsUnit A) : (A.map star)⁻¹ = A⁻¹.map star := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  apply Matrix.inv_eq_right_inv
  have hmul : A.map star * A⁻¹.map star = (A * A⁻¹).map star := by
    ext i j; simp [Matrix.mul_apply]
  rw [hmul, Matrix.mul_nonsing_inv A hdetA]
  ext i j; simp [Matrix.one_apply]

/-- **Conjugate-symmetric eigenbasis condition-number bound (Section 2, Eq. (19))**:
when $S_{k,-} = \overline{S_{k,+}}$ (as for real pencils and real IRK matrices where
$X_{\bar{\theta}_k} = \overline{X_{\theta_k}}$),
$$\kappa_2(\mathcal{S}) \le \kappa_2(V) \cdot \mathrm{modalScalingFactor}(\lambda) \cdot
\left(\sup_k \Vert S_{k,+} \Vert_2\right) \cdot \left(\sup_k \Vert S_{k,+}^{-1} \Vert_2\right).$$ -/
theorem l2CondNumber_globalEigenbasisMatrix_conj_le {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Nonempty σ] [Fintype n] [DecidableEq n] [Nonempty n]
    (V : Matrix n n ℂ) {lam : n → ℂ} (hlam : ∀ k, lam k ≠ 0)
    {Sθ : n → Matrix σ σ ℂ} (hS : ∀ k, IsUnit (Sθ k)) :
    (globalEigenbasisMatrix V lam Sθ (fun k ↦ (Sθ k).map star)).l2CondNumber ≤
      V.l2CondNumber * modalScalingFactor lam *
        (sSup (Set.range fun k : n ↦ ‖Sθ k‖) * sSup (Set.range fun k : n ↦ ‖(Sθ k)⁻¹‖)) := by
  have hS' : ∀ k, IsUnit (Sθ k) ∧ IsUnit ((Sθ k).map star) := fun k ↦ by
    refine ⟨hS k, ?_⟩
    have hdet : IsUnit (Sθ k).det := (Matrix.isUnit_iff_isUnit_det _).mp (hS k)
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet_map : ((Sθ k).map star).det = star (Sθ k).det := by
      simp only [Matrix.det_apply, Matrix.map_apply, star_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Units.smul_def, Units.smul_def, star_zsmul, star_prod]
    rw [hdet_map]
    exact hdet.map (starRingEnd ℂ)
  have hle := l2CondNumber_globalEigenbasisMatrix_le V hlam hS'
  have h1 : (fun k : n ↦ max ‖Sθ k‖ ‖(Sθ k).map star‖) = fun k : n ↦ ‖Sθ k‖ := by
    ext k; rw [l2_opNorm_map_star, max_self]
  have h2 : (fun k : n ↦ max ‖(Sθ k)⁻¹‖ ‖((Sθ k).map star)⁻¹‖) = fun k : n ↦ ‖(Sθ k)⁻¹‖ := by
    ext k; rw [map_star_inv (hS k), l2_opNorm_map_star, max_self]
  rw [h1, h2] at hle
  exact hle

private lemma isNormal_of_conj_diagonal_of_l2CondNumber_le_one {m : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] {C S : Matrix m m ℂ} {d : m → ℂ}
    (hS : IsUnit S) (hC : C = S * Matrix.diagonal d * S⁻¹) (hcond : S.l2CondNumber ≤ 1) :
    Cᴴ * C = C * Cᴴ := by
  have h1le := Matrix.one_le_l2CondNumber (n := m) hS
  have heq1 : S.l2CondNumber = 1 := le_antisymm hcond h1le
  have hS_ne : S ≠ 0 := fun h0 ↦ by simp [h0] at hS
  have hnorm_pos : 0 < ‖S‖ := norm_pos_iff.mpr hS_ne
  let c : ℝ := ‖S‖
  let U : Matrix m m ℂ := ((c⁻¹ : ℝ) : ℂ) • S
  have hU_norm : ‖U‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hSinv_norm : ‖S⁻¹‖ = c⁻¹ := by
    rw [Matrix.l2CondNumber_def] at heq1
    exact eq_inv_of_mul_eq_one_right heq1
  have hU_unit : IsUnit U :=
    ((Ne.isUnit (Complex.ofReal_ne_zero.mpr (inv_ne_zero hnorm_pos.ne'))).unit • hS.unit).isUnit
  have hUinv : U⁻¹ = ((c : ℝ) : ℂ) • S⁻¹ := by
    have hdetS : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_smul_comm, ← Complex.ofReal_mul, inv_mul_cancel₀ hnorm_pos.ne',
      Complex.ofReal_one, one_smul, Matrix.mul_nonsing_inv S hdetS]
  have hUinv_norm : ‖U⁻¹‖ = 1 := by
    rw [hUinv, norm_smul, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le, hSinv_norm,
      mul_inv_cancel₀ hnorm_pos.ne']
  let TU := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) U
  let TUinv := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) U⁻¹
  have hU_iso : ∀ x : EuclideanSpace ℂ m, ‖TU x‖ = ‖x‖ := fun x ↦ by
    refine le_antisymm ?_ ?_
    · calc ‖TU x‖ ≤ ‖TU‖ * ‖x‖ := TU.le_opNorm x
        _ = ‖U‖ * ‖x‖ := by rw [← Matrix.l2_opNorm_def]
        _ = ‖x‖ := by rw [hU_norm, one_mul]
    · have hx : x = TUinv (TU x) := by
        apply WithLp.ofLp_injective 2
        ext i
        have hdetU : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU_unit
        change x.ofLp i = (U⁻¹ *ᵥ (U *ᵥ x.ofLp)) i
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul U hdetU, Matrix.one_mulVec]
      calc ‖x‖ = ‖TUinv (TU x)‖ := by nth_rw 1 [hx]
        _ ≤ ‖TUinv‖ * ‖TU x‖ := TUinv.le_opNorm _
        _ = ‖U⁻¹‖ * ‖TU x‖ := by rw [← Matrix.l2_opNorm_def]
        _ = ‖TU x‖ := by rw [hUinv_norm, one_mul]
  have hU_unitary : Uᴴ * U = 1 := by
    ext i j
    have hinner : ∀ x y : EuclideanSpace ℂ m, inner ℂ (TU x) (TU y) = inner ℂ x y := by
      intro x y
      rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
      simp only [← map_add, ← map_sub, ← map_smul, hU_iso]
    have hi := hinner (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.one_apply] at hi ⊢
    change (∑ k, (U *ᵥ (EuclideanSpace.single j 1).ofLp) k *
      star ((U *ᵥ (EuclideanSpace.single i 1).ofLp) k)) =
      ∑ k, (EuclideanSpace.single j 1).ofLp k * star ((EuclideanSpace.single i 1).ofLp k) at hi
    simpa [Matrix.mulVec, dotProduct, PiLp.single_apply, Pi.single_apply,
      mul_comm, eq_comm] using hi
  have hU_inv_eq : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv hU_unitary
  have hC_U : C = U * Matrix.diagonal d * Uᴴ := by
    rw [hC, ← hU_inv_eq, hUinv, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hnorm_pos.ne', Complex.ofReal_one, one_smul]
  rw [hC_U]
  have hdiagH : (Matrix.diagonal d)ᴴ = Matrix.diagonal (star d) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.conjTranspose_apply, hij, eq_comm]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hdiagH]
  calc
    U * (Matrix.diagonal (star d) * Uᴴ) * (U * Matrix.diagonal d * Uᴴ)
      = U * Matrix.diagonal (star d) * (Uᴴ * U) * Matrix.diagonal d * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (star d) * Matrix.diagonal d) * Uᴴ := by
        rw [hU_unitary, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal (star d)) * Uᴴ := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; congr 1; congr 1; ext i; exact mul_comm _ _
    _ = U * Matrix.diagonal d * Uᴴ * (U * (Matrix.diagonal (star d) * Uᴴ)) := by
        calc
          U * (Matrix.diagonal d * Matrix.diagonal (star d)) * Uᴴ
            = U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal (star d) * Uᴴ := by
              rw [hU_unitary, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal d * Uᴴ * (U * (Matrix.diagonal (star d) * Uᴴ)) := by
              simp only [Matrix.mul_assoc]

/-- **Disproof of printed Eq. (19) across all eigenbases (`arXiv:2609.34620v1`, line 397)**:
for the concrete $N = 2, s = 2$ real symmetric positive-definite wave pencil $M = I_2$,
$E = \mathrm{diag}(1, 4)$ ($U = V = I_2$, $\lambda_1 = 1, \lambda_2 = 4$), $h_t = 1$,
$A = \mathrm{diag}(1, 2)$, and $\tilde{A} = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$:
1. $\{M, E\}$ is a symmetric positive-definite pencil diagonalized by $U = V = I_2$ with
   $\kappa_2(\mathcal{V}) = 1$;
2. $\mathcal{P}$ is invertible and each $X_{\theta_k}$ is diagonalized by a column-normalized
   eigenvector matrix $S_{\theta_k}$ with $\Vert S_{\theta_k} \Vert_2 = 1$, so the printed
   right-hand side $\kappa_2(\mathcal{V}) \cdot (\max_k \Vert F_{\lambda_k} \Vert_2 /
   \min_k \Vert F_{\lambda_k} \Vert_2) \cdot (\max_k \Vert S_{\theta_k} \Vert_2 /
   \min_k \Vert S_{\theta_k} \Vert_2)$ equals $1$;
3. Yet for *every* invertible matrix $\mathcal{S}$ diagonalizing $\mathcal{P}^{-1}\mathcal{T}$,
   $1 < \kappa_2(\mathcal{S})$. -/
theorem exists_spd_pencil_printed_eigenbasis_bound_false :
    let M : Matrix (Fin 2) (Fin 2) ℂ := 1
    let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 4]
    let U : Matrix (Fin 2) (Fin 2) ℂ := 1
    let V : Matrix (Fin 2) (Fin 2) ℂ := 1
    let lamM : Fin 2 → ℂ := ![1, 1]
    let lamE : Fin 2 → ℂ := ![1, 4]
    let ht : ℂ := 1
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
    let tildeA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
    IsPencilDiagonalization M E U V lamM lamE ∧
      IsUnit (irkPreconditioner M E ht tildeA) ∧
      ∃ (Sθ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (dθ : Fin 2 → Fin 2 → ℂ),
        (∀ k, IsUnit (Sθ k)) ∧
        (∀ k, paramSystemMatrix A tildeA (waveTheta ht (genEigenvalue lamM lamE k)) =
          Sθ k * Matrix.diagonal (dθ k) * (Sθ k)⁻¹) ∧
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ V)).l2CondNumber *
            (sSup (Set.range fun k : Fin 2 ↦ ‖modeTransformTwo (genEigenvalue lamM lamE k)‖) /
              sInf (Set.range fun k : Fin 2 ↦ ‖modeTransformTwo (genEigenvalue lamM lamE k)‖)) *
            (sSup (Set.range fun k : Fin 2 ↦ ‖Sθ k‖) /
              sInf (Set.range fun k : Fin 2 ↦ ‖Sθ k‖)) = 1 ∧
        ∀ (S : Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ)
          (d : Fin 2 × (Fin 2 × Fin 2) → ℂ),
          IsUnit S →
          (irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A =
            S * Matrix.diagonal d * S⁻¹ →
          1 < S.l2CondNumber := by
  intro M E U V lamM lamE ht A tildeA
  have hpencil : IsPencilDiagonalization M E U V lamM lamE := by
    refine ⟨isUnit_one, isUnit_one, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [M, U, V, lamM]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [E, U, V, lamE]
  have hM : ∀ k : Fin 2, lamM k ≠ 0 := by intro k; fin_cases k <;> simp [lamM]
  have hlam0 : genEigenvalue lamM lamE 0 = 1 := by simp [genEigenvalue_apply, lamM, lamE]
  have hlam1 : genEigenvalue lamM lamE 1 = 4 := by simp [genEigenvalue_apply, lamM, lamE]
  have hlam_ge1 : ∀ k : Fin 2, 1 ≤ ‖genEigenvalue lamM lamE k‖ := by
    intro k; fin_cases k
    · change 1 ≤ ‖genEigenvalue lamM lamE 0‖; rw [hlam0]; norm_num
    · change 1 ≤ ‖genEigenvalue lamM lamE 1‖; rw [hlam1]; norm_num
  have hP_unit_param : ∀ θ : ℂ, IsUnit (paramPrecondMatrix tildeA θ) := fun θ ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [paramPrecondMatrix_apply, tildeA]
  have hP_inv : ∀ θ : ℂ, (paramPrecondMatrix tildeA θ)⁻¹ = Matrix.of ![![1, θ], ![0, 1]] := by
    intro θ
    apply Matrix.inv_eq_right_inv
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [paramPrecondMatrix_apply, tildeA]
  have hX_formula : ∀ θ : ℂ,
      paramSystemMatrix A tildeA θ =
        Matrix.of ![![1 - θ, θ * (1 - 2 * θ)], ![0, 1 - 2 * θ]] := by
    intro θ
    rw [paramSystemMatrix_def, hP_inv]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [paramStageMatrix_apply, A, Matrix.one_apply, Matrix.diagonal_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero] <;> ring
  have hP : IsUnit (irkPreconditioner M E ht tildeA) :=
    (isUnit_irkPreconditioner_iff ht tildeA hpencil hM).mpr fun k _ ↦
      ⟨hP_unit_param _, hP_unit_param _⟩
  let Sraw : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun θ ↦ Matrix.of ![![1, 2 * θ - 1], ![0, 1]]
  have hSraw_unit : ∀ θ : ℂ, IsUnit (Sraw θ) := fun θ ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; simp [Sraw]
  have hSraw_inv : ∀ θ : ℂ, (Sraw θ)⁻¹ = Matrix.of ![![1, 1 - 2 * θ], ![0, 1]] := fun θ ↦ by
    apply Matrix.inv_eq_right_inv
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Sraw]
  have hSraw_ne : ∀ θ : ℂ, Sraw θ ≠ 0 := fun θ h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [Sraw] at h00
  let Sθ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦
    let θ := waveTheta ht (genEigenvalue lamM lamE k)
    ((‖Sraw θ‖⁻¹ : ℝ) : ℂ) • Sraw θ
  let dθ : Fin 2 → Fin 2 → ℂ := fun k ↦
    let θ := waveTheta ht (genEigenvalue lamM lamE k)
    ![1 - θ, 1 - 2 * θ]
  have hSθ_unit : ∀ k : Fin 2, IsUnit (Sθ k) := fun k ↦ by
    set θ := waveTheta ht (genEigenvalue lamM lamE k)
    have hn : ‖Sraw θ‖ ≠ 0 := norm_ne_zero_iff.mpr (hSraw_ne θ)
    exact ((Ne.isUnit (Complex.ofReal_ne_zero.mpr (inv_ne_zero hn))).unit •
      (hSraw_unit θ).unit).isUnit
  have hSθ_norm : ∀ k : Fin 2, ‖Sθ k‖ = 1 := fun k ↦ by
    set θ := waveTheta ht (genEigenvalue lamM lamE k)
    have hn : ‖Sraw θ‖ ≠ 0 := norm_ne_zero_iff.mpr (hSraw_ne θ)
    change ‖((‖Sraw θ‖⁻¹ : ℝ) : ℂ) • Sraw θ‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hn]
  have hSθ_diag : ∀ k : Fin 2,
      paramSystemMatrix A tildeA (waveTheta ht (genEigenvalue lamM lamE k)) =
        Sθ k * Matrix.diagonal (dθ k) * (Sθ k)⁻¹ := by
    intro k
    set θ := waveTheta ht (genEigenvalue lamM lamE k)
    have hn : ‖Sraw θ‖ ≠ 0 := norm_ne_zero_iff.mpr (hSraw_ne θ)
    have hdetS : IsUnit (Sraw θ).det := (Matrix.isUnit_iff_isUnit_det _).mp (hSraw_unit θ)
    have hinv_Sθ : (Sθ k)⁻¹ = ((‖Sraw θ‖ : ℝ) : ℂ) • (Sraw θ)⁻¹ := by
      apply Matrix.inv_eq_right_inv
      change (((‖Sraw θ‖⁻¹ : ℝ) : ℂ) • Sraw θ) * (((‖Sraw θ‖ : ℝ) : ℂ) • (Sraw θ)⁻¹) = 1
      rw [smul_mul_smul_comm, ← Complex.ofReal_mul, inv_mul_cancel₀ hn, Complex.ofReal_one,
        one_smul, Matrix.mul_nonsing_inv _ hdetS]
    rw [hinv_Sθ]
    change paramSystemMatrix A tildeA θ =
      (((‖Sraw θ‖⁻¹ : ℝ) : ℂ) • Sraw θ) * Matrix.diagonal (dθ k) *
        (((‖Sraw θ‖ : ℝ) : ℂ) • (Sraw θ)⁻¹)
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hn, Complex.ofReal_one, one_smul, hX_formula θ, hSraw_inv θ]
    dsimp only [dθ]
    rw [show waveTheta ht (genEigenvalue lamM lamE k) = θ from rfl]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Sraw]; ring
  refine ⟨hpencil, hP, Sθ, dθ, hSθ_unit, hSθ_diag, ?_, ?_⟩
  · have hV_cond :
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ V)).l2CondNumber = 1 := by
      rw [l2CondNumber_one_kronecker, l2CondNumber_one_kronecker]
      exact Matrix.l2CondNumber_one
    have hF_ratio := div_sup_inf_modeTransformTwo_eq_one_of_one_le_norm hlam_ge1
    have hS_ratio :
        sSup (Set.range fun k : Fin 2 ↦ ‖Sθ k‖) / sInf (Set.range fun k : Fin 2 ↦ ‖Sθ k‖) = 1 := by
      have hconst : (fun k : Fin 2 ↦ ‖Sθ k‖) = fun _ ↦ (1 : ℝ) := funext hSθ_norm
      rw [hconst, Set.range_const, csSup_singleton, csInf_singleton, div_one]
    rw [hV_cond, hF_ratio, hS_ratio, one_mul, one_mul]
  · intro S d hS hC
    by_contra hle
    push Not at hle
    set C := (irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A
    have hnormC : Cᴴ * C = C * Cᴴ := isNormal_of_conj_diagonal_of_l2CondNumber_le_one hS hC hle
    have hM_id : waveMassMatrix M = 1 := by
      dsimp only [M]
      rw [waveMassMatrix_def, Matrix.one_kronecker_one]
    have hPinv : (irkPreconditioner M E ht tildeA)⁻¹ =
        1 + ht • (tildeA ⊗ₖ waveSpatialMatrix M E) := by
      apply Matrix.inv_eq_right_inv
      have htilde2 : tildeA * tildeA = 0 := by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [tildeA]
      rw [irkPreconditioner_def, hM_id, Matrix.one_kronecker_one, Matrix.smul_kronecker,
        Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
        mul_smul_comm, smul_smul, ← Matrix.mul_kronecker_mul, htilde2, zero_kronecker, smul_zero,
        sub_zero]
      abel
    have hC_eq : C = (1 + ht • (tildeA ⊗ₖ waveSpatialMatrix M E)) *
        (1 - ht • (A ⊗ₖ waveSpatialMatrix M E)) := by
      dsimp only [C]
      rw [hPinv, irkStageMatrix_def, hM_id, Matrix.one_kronecker_one, Matrix.smul_kronecker]
    have h00 := congr_fun (congr_fun hnormC (0, (0, 0))) (0, (0, 0))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, hC_eq, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, kroneckerMap_apply, waveSpatialMatrix_apply,
      M, E, A, tildeA, ht, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue,
      ↓reduceIte, zero_ne_one, one_ne_zero] at h00
    norm_num at h00

/-! ### 2. Full Preconditioned GMRES Bounds and Section 3 Deflated Regular Subspace -/

/-- Invertibility of the preconditioned IRK stage system $\mathcal{P}^{-1} \mathcal{T}$ when both
$\mathcal{P}$ and $\mathcal{T}$ are invertible. -/
theorem isUnit_irkPreconditioner_inv_mul {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] {M E : Matrix n n ℂ} {ht : ℂ} {A tildeA : Matrix σ σ ℂ}
    (hP : IsUnit (irkPreconditioner M E ht tildeA))
    (hT : IsUnit (irkStageMatrix M E ht A)) :
    IsUnit ((irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A) := by
  rcases hP with ⟨uP, huP⟩
  have hinv : (irkPreconditioner M E ht tildeA)⁻¹ = ↑uP⁻¹ :=
    Matrix.inv_eq_right_inv (by rw [← huP]; exact uP.mul_inv)
  rw [hinv]
  exact uP⁻¹.isUnit.mul hT

/-- **Full preconditioned GMRES convergence bound (Section 1.2, Eq. (7) & Section 2)**:
when all spatial eigenvalues $\lambda_k \neq 0$, $\mathcal{P}$ and $\mathcal{T}$ are invertible,
and each parametric block $X_{\pm \theta_k}$ is diagonalizable, the relative ideal GMRES residual
for $\mathcal{P}^{-1}\mathcal{T} x = \tilde{b}$ is bounded by $\kappa_2(\mathcal{S})$ times the
discrete minimax polynomial value over $\{d_y\}_{y}$. -/
theorem preconditioned_gmres_residual_div_le {σ n : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype n] [DecidableEq n] [Nonempty n]
    {M E U V : Matrix n n ℂ} {lamM lamE : n → ℂ} {ht : ℂ} {A tildeA : Matrix σ σ ℂ}
    {Spos Sneg : n → Matrix σ σ ℂ} {dpos dneg : n → σ → ℂ}
    (h : IsPencilDiagonalization M E U V lamM lamE) (hM : ∀ k, lamM k ≠ 0)
    (hlam : ∀ k, genEigenvalue lamM lamE k ≠ 0)
    (hP : IsUnit (irkPreconditioner M E ht tildeA))
    (hT : IsUnit (irkStageMatrix M E ht A))
    (hS : ∀ k, IsUnit (Spos k) ∧ IsUnit (Sneg k))
    (hdiagPos : ∀ k,
      paramSystemMatrix A tildeA (waveTheta ht (genEigenvalue lamM lamE k)) =
        Spos k * Matrix.diagonal (dpos k) * (Spos k)⁻¹)
    (hdiagNeg : ∀ k,
      paramSystemMatrix A tildeA (-waveTheta ht (genEigenvalue lamM lamE k)) =
        Sneg k * Matrix.diagonal (dneg k) * (Sneg k)⁻¹)
    (b x₀ : EuclideanSpace ℂ (σ × (Fin 2 × n)))
    (hr₀ : ((irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A).linearResidual b x₀ ≠ 0)
    (ℓ : ℕ) :
    ‖((irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A).linearResidual b
        (((irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A).gmresIterate b x₀ ℓ)‖ /
      ‖((irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A).linearResidual b x₀‖ ≤
      (globalEigenbasisMatrix V (genEigenvalue lamM lamE) Spos Sneg).l2CondNumber *
        discreteMinimaxValue (fun y : σ × (Fin 2 × n) ↦
          Sum.elim (dpos ((globalBlockEquiv σ n).symm y).2)
            (dneg ((globalBlockEquiv σ n).symm y).2)
            ((globalBlockEquiv σ n).symm y).1) ℓ := by
  let C := (irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A
  have hC : IsUnit C := isUnit_irkPreconditioner_inv_mul hP hT
  exact gmres_residual_div_le_l2CondNumber_mul_discreteMinimaxValue hC
    (isUnit_globalEigenbasisMatrix h.isUnit_right hS)
    (irkPreconditioner_inv_mul_irkStageMatrix_eq_diag h hM hlam hP hS hdiagPos hdiagNeg)
    b x₀ hr₀ ℓ

/-- **Boundary-reduced preconditioned GMRES convergence bound (Eq. (8) & Eq. (19))**:
when every eigenvalue $d_y$ lies in a compact spectral enclosure $\sigma^{\mathrm{non-discr}}
\subseteq \mathbb{C}$, the relative GMRES residual of $\mathcal{P}^{-1}\mathcal{T}$ is bounded by
the repaired eigenbasis condition number bound times $\mathrm{setMinimaxValue}(\partial
\sigma^{\mathrm{non-discr}}, \ell)$. -/
theorem preconditioned_gmres_residual_div_le_frontier {σ n : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype n] [DecidableEq n] [Nonempty n]
    {M E U V : Matrix n n ℂ} {lamM lamE : n → ℂ} {ht : ℂ} {A tildeA : Matrix σ σ ℂ}
    {Spos Sneg : n → Matrix σ σ ℂ} {dpos dneg : n → σ → ℂ}
    (h : IsPencilDiagonalization M E U V lamM lamE) (hM : ∀ k, lamM k ≠ 0)
    (hlam : ∀ k, genEigenvalue lamM lamE k ≠ 0)
    (hP : IsUnit (irkPreconditioner M E ht tildeA))
    (hT : IsUnit (irkStageMatrix M E ht A))
    (hS : ∀ k, IsUnit (Spos k) ∧ IsUnit (Sneg k))
    (hdiagPos : ∀ k,
      paramSystemMatrix A tildeA (waveTheta ht (genEigenvalue lamM lamE k)) =
        Spos k * Matrix.diagonal (dpos k) * (Spos k)⁻¹)
    (hdiagNeg : ∀ k,
      paramSystemMatrix A tildeA (-waveTheta ht (genEigenvalue lamM lamE k)) =
        Sneg k * Matrix.diagonal (dneg k) * (Sneg k)⁻¹)
    {K : Set ℂ} (hK_ne : K.Nonempty) (hK : IsCompact K)
    (hdK : ∀ (k : n) (i : σ), dpos k i ∈ K ∧ dneg k i ∈ K)
    (b x₀ : EuclideanSpace ℂ (σ × (Fin 2 × n)))
    (hr₀ : ((irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A).linearResidual b x₀ ≠ 0)
    (ℓ : ℕ) :
    ‖((irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A).linearResidual b
        (((irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A).gmresIterate b x₀ ℓ)‖ /
      ‖((irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A).linearResidual b x₀‖ ≤
      (V.l2CondNumber * modalScalingFactor (genEigenvalue lamM lamE) *
        (sSup (Set.range fun k : n ↦ max ‖Spos k‖ ‖Sneg k‖) *
          sSup (Set.range fun k : n ↦ max ‖(Spos k)⁻¹‖ ‖(Sneg k)⁻¹‖))) *
        setMinimaxValue (frontier K) ℓ := by
  let C := (irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A
  have hC : IsUnit C := isUnit_irkPreconditioner_inv_mul hP hT
  let d : σ × (Fin 2 × n) → ℂ := fun y ↦
    Sum.elim (dpos ((globalBlockEquiv σ n).symm y).2) (dneg ((globalBlockEquiv σ n).symm y).2)
      ((globalBlockEquiv σ n).symm y).1
  have hd_sub : Set.range d ⊆ K := by
    rintro _ ⟨y, rfl⟩
    dsimp only [d]
    rcases ((globalBlockEquiv σ n).symm y).1 with i | i
    · exact (hdK _ i).1
    · exact (hdK _ i).2
  have hgmres := gmres_residual_div_le_setMinimaxValue_frontier hC
    (isUnit_globalEigenbasisMatrix h.isUnit_right hS)
    (irkPreconditioner_inv_mul_irkStageMatrix_eq_diag h hM hlam hP hS hdiagPos hdiagNeg)
    hd_sub hK b x₀ hr₀ ℓ
  have hcond := l2CondNumber_globalEigenbasisMatrix_le V hlam hS
  have hmin_nonneg : 0 ≤ setMinimaxValue (frontier K) ℓ :=
    setMinimaxValue_nonneg (nonempty_frontier_of_isCompact hK_ne hK)
      (isCompact_frontier_of_isCompact hK) ℓ
  exact hgmres.trans (mul_le_mul_of_nonneg_right hcond hmin_nonneg)

/-- Deflated regular-mode block operator (Section 3, Eq. (21), line 458): the restriction of
$\mathcal{Q}^{-1} \mathcal{P}^{-1} \mathcal{T} \mathcal{Q}$ to the invariant subspace of
nonzero spatial eigenvalues $\{k : n \mid \lambda_k \neq 0\}$, excluding singular modes
$\lambda_k = 0$. -/
noncomputable def regularModeBlockOperator {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [DecidableEq n] (A tildeA : Matrix σ σ ℂ) (ht : ℂ) (lam : n → ℂ) :
    Matrix (σ × (Fin 2 × {k : n // lam k ≠ 0})) (σ × (Fin 2 × {k : n // lam k ≠ 0})) ℂ :=
  (Matrix.blockDiagonal (fun k : {k : n // lam k ≠ 0} ↦
    Matrix.fromBlocks (paramSystemMatrix A tildeA (waveTheta ht (lam k.1))) 0 0
      (paramSystemMatrix A tildeA (-waveTheta ht (lam k.1))))).submatrix
    (globalBlockEquiv σ {k : n // lam k ≠ 0}).symm
    (globalBlockEquiv σ {k : n // lam k ≠ 0}).symm

theorem regularModeBlockOperator_def {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [DecidableEq n] (A tildeA : Matrix σ σ ℂ) (ht : ℂ) (lam : n → ℂ) :
    regularModeBlockOperator A tildeA ht lam =
      (Matrix.blockDiagonal (fun k : {k : n // lam k ≠ 0} ↦
        Matrix.fromBlocks (paramSystemMatrix A tildeA (waveTheta ht (lam k.1))) 0 0
          (paramSystemMatrix A tildeA (-waveTheta ht (lam k.1))))).submatrix
        (globalBlockEquiv σ {k : n // lam k ≠ 0}).symm
        (globalBlockEquiv σ {k : n // lam k ≠ 0}).symm := by rfl

@[simp, grind =]
theorem regularModeBlockOperator_apply {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [DecidableEq n] (A tildeA : Matrix σ σ ℂ) (ht : ℂ) (lam : n → ℂ)
    (x y : σ × (Fin 2 × {k : n // lam k ≠ 0})) :
    regularModeBlockOperator A tildeA ht lam x y =
      Matrix.blockDiagonal (fun k : {k : n // lam k ≠ 0} ↦
        Matrix.fromBlocks (paramSystemMatrix A tildeA (waveTheta ht (lam k.1))) 0 0
          (paramSystemMatrix A tildeA (-waveTheta ht (lam k.1))))
        ((globalBlockEquiv σ {k : n // lam k ≠ 0}).symm x)
        ((globalBlockEquiv σ {k : n // lam k ≠ 0}).symm y) := by rfl

/-- Deflated regular-mode preconditioned system operator (Section 3, line 458): the
$\mathcal{Q}_{\mathrm{reg}}$-conjugated system matrix induced by the nonzero spatial modes
$\{k : n \mid \lambda_k \neq 0\}$ with regular spatial eigenvector matrix $V_{\mathrm{reg}}$. -/
noncomputable def regularModeOperator {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] (A tildeA : Matrix σ σ ℂ) (ht : ℂ) (lam : n → ℂ)
    (Vreg : Matrix {k : n // lam k ≠ 0} {k : n // lam k ≠ 0} ℂ) :
    Matrix (σ × (Fin 2 × {k : n // lam k ≠ 0})) (σ × (Fin 2 × {k : n // lam k ≠ 0})) ℂ :=
  let Qreg := globalSimilarityMatrix (σ := σ) Vreg (fun k : {k : n // lam k ≠ 0} ↦ lam k.1)
  Qreg * regularModeBlockOperator A tildeA ht lam * Qreg⁻¹

theorem regularModeOperator_def {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] (A tildeA : Matrix σ σ ℂ) (ht : ℂ) (lam : n → ℂ)
    (Vreg : Matrix {k : n // lam k ≠ 0} {k : n // lam k ≠ 0} ℂ) :
    regularModeOperator A tildeA ht lam Vreg =
      globalSimilarityMatrix (σ := σ) Vreg (fun k : {k : n // lam k ≠ 0} ↦ lam k.1) *
        regularModeBlockOperator A tildeA ht lam *
        (globalSimilarityMatrix (σ := σ) Vreg (fun k : {k : n // lam k ≠ 0} ↦ lam k.1))⁻¹ := by
  rfl

@[simp, grind =]
theorem regularModeOperator_apply {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] (A tildeA : Matrix σ σ ℂ) (ht : ℂ) (lam : n → ℂ)
    (Vreg : Matrix {k : n // lam k ≠ 0} {k : n // lam k ≠ 0} ℂ)
    (x y : σ × (Fin 2 × {k : n // lam k ≠ 0})) :
    regularModeOperator A tildeA ht lam Vreg x y =
      (globalSimilarityMatrix (σ := σ) Vreg (fun k : {k : n // lam k ≠ 0} ↦ lam k.1) *
        regularModeBlockOperator A tildeA ht lam *
        (globalSimilarityMatrix (σ := σ) Vreg (fun k : {k : n // lam k ≠ 0} ↦ lam k.1))⁻¹)
        x y := by
  rfl

/-- Invertibility equivalence for `regularModeOperator` when `Vreg` is invertible. -/
theorem isUnit_regularModeOperator_iff {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] {A tildeA : Matrix σ σ ℂ} {ht : ℂ} {lam : n → ℂ}
    {Vreg : Matrix {k : n // lam k ≠ 0} {k : n // lam k ≠ 0} ℂ} (hVreg : IsUnit Vreg) :
    IsUnit (regularModeOperator A tildeA ht lam Vreg) ↔
      IsUnit (regularModeBlockOperator A tildeA ht lam) := by
  let Qreg := globalSimilarityMatrix (σ := σ) Vreg (fun k : {k : n // lam k ≠ 0} ↦ lam k.1)
  have hQreg : IsUnit Qreg := isUnit_globalSimilarityMatrix hVreg _
  have hQinv : IsUnit Qreg⁻¹ := by
    rcases hQreg with ⟨u, hu⟩
    have hinv : Qreg⁻¹ = ↑u⁻¹ := Matrix.inv_eq_right_inv (by rw [← hu]; exact u.mul_inv)
    rw [hinv]
    exact u⁻¹.isUnit
  rw [regularModeOperator_def]
  refine ⟨fun h ↦ ?_, fun h ↦ (hQreg.mul h).mul hQinv⟩
  have h1 : Qreg⁻¹ * Qreg = 1 :=
    Matrix.nonsing_inv_mul Qreg ((Matrix.isUnit_iff_isUnit_det Qreg).mp hQreg)
  have hmul : Qreg⁻¹ * (Qreg * regularModeBlockOperator A tildeA ht lam * Qreg⁻¹) * Qreg =
      regularModeBlockOperator A tildeA ht lam := by
    calc
      Qreg⁻¹ * (Qreg * regularModeBlockOperator A tildeA ht lam * Qreg⁻¹) * Qreg
        = (Qreg⁻¹ * Qreg) * regularModeBlockOperator A tildeA ht lam * (Qreg⁻¹ * Qreg) := by
          simp only [Matrix.mul_assoc]
      _ = regularModeBlockOperator A tildeA ht lam := by rw [h1, one_mul, mul_one]
  rw [← hmul]
  exact (hQinv.mul h).mul hQreg

/-- Whenever $\{M_{\mathrm{reg}}, E_{\mathrm{reg}}\}$ is a spatial pencil on
$\{k : n \mid \lambda_k \neq 0\}$ diagonalized by $(U_{\mathrm{reg}}, V_{\mathrm{reg}})$ with
generalized eigenvalues matching $\lambda|_{\mathrm{reg}}$, `regularModeOperator` coincides
exactly with the preconditioned stage system $\mathcal{P}_{\mathrm{reg}}^{-1}
\mathcal{T}_{\mathrm{reg}}$ of that regular-mode pencil. -/
theorem regularModeOperator_eq_irkPreconditioner_inv_mul {σ n : Type*} [Fintype σ]
    [DecidableEq σ] [Fintype n] [DecidableEq n] {lam : n → ℂ}
    {Mreg Ereg Ureg Vreg : Matrix {k : n // lam k ≠ 0} {k : n // lam k ≠ 0} ℂ}
    {lamMreg lamEreg : {k : n // lam k ≠ 0} → ℂ} {ht : ℂ} {A tildeA : Matrix σ σ ℂ}
    (h : IsPencilDiagonalization Mreg Ereg Ureg Vreg lamMreg lamEreg)
    (hM : ∀ k, lamMreg k ≠ 0) (hlam : ∀ k, genEigenvalue lamMreg lamEreg k = lam k.1)
    (hP : IsUnit (irkPreconditioner Mreg Ereg ht tildeA)) :
    regularModeOperator A tildeA ht lam Vreg =
      (irkPreconditioner Mreg Ereg ht tildeA)⁻¹ * irkStageMatrix Mreg Ereg ht A := by
  have hlam' : ∀ k, genEigenvalue lamMreg lamEreg k ≠ 0 := fun k ↦ (hlam k).symm ▸ k.2
  rw [irkPreconditioner_inv_mul_irkStageMatrix_eq_conj h hM hlam' hP]
  have hfun : (genEigenvalue lamMreg lamEreg) = fun k : {k : n // lam k ≠ 0} ↦ lam k.1 :=
    funext hlam
  rw [hfun, regularModeOperator_def, regularModeBlockOperator_def]

/-- Deflated eigenbasis matrix on the regular-mode subspace $\{k : n \mid \lambda_k \neq 0\}$
incorporating the regular spatial eigenvector matrix $V_{\mathrm{reg}}$, modal transforms
$F_{\lambda_k}^{-1}\tilde{\Pi}$, and stage eigenvector blocks $S_{k,\pm}$. -/
noncomputable def regularModeEigenbasisMatrix {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] (lam : n → ℂ)
    (Vreg : Matrix {k : n // lam k ≠ 0} {k : n // lam k ≠ 0} ℂ)
    (Spos Sneg : {k : n // lam k ≠ 0} → Matrix σ σ ℂ) :
    Matrix (σ × (Fin 2 × {k : n // lam k ≠ 0})) (σ × (Fin 2 × {k : n // lam k ≠ 0})) ℂ :=
  globalEigenbasisMatrix Vreg (fun k : {k : n // lam k ≠ 0} ↦ lam k.1) Spos Sneg

theorem regularModeEigenbasisMatrix_def {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] (lam : n → ℂ)
    (Vreg : Matrix {k : n // lam k ≠ 0} {k : n // lam k ≠ 0} ℂ)
    (Spos Sneg : {k : n // lam k ≠ 0} → Matrix σ σ ℂ) :
    regularModeEigenbasisMatrix lam Vreg Spos Sneg =
      globalEigenbasisMatrix Vreg (fun k : {k : n // lam k ≠ 0} ↦ lam k.1) Spos Sneg := by rfl

@[simp, grind =]
theorem regularModeEigenbasisMatrix_apply {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] (lam : n → ℂ)
    (Vreg : Matrix {k : n // lam k ≠ 0} {k : n // lam k ≠ 0} ℂ)
    (Spos Sneg : {k : n // lam k ≠ 0} → Matrix σ σ ℂ)
    (x y : σ × (Fin 2 × {k : n // lam k ≠ 0})) :
    regularModeEigenbasisMatrix lam Vreg Spos Sneg x y =
      globalEigenbasisMatrix Vreg (fun k : {k : n // lam k ≠ 0} ↦ lam k.1) Spos Sneg x y := by
  rfl

/-- **Deflated eigenbasis conditioning bound (Section 3, line 458–462)**:
when singular modes ($\lambda_k = 0$) are separated out, the eigenbasis of the regular
system induced by $\{k : n \mid \lambda_k \neq 0\}$ has spectral condition number bounded by
$\kappa_2(V_{\mathrm{reg}}) \cdot \mathrm{modalScalingFactor}(\lambda|_{\mathrm{reg}}) \cdot$
$\left(\sup_{k \in \mathrm{reg}} \max(\Vert S_{k,+} \Vert_2, \Vert S_{k,-} \Vert_2)\right) \cdot$
$\left(\sup_{k \in \mathrm{reg}} \max(\Vert S_{k,+}^{-1} \Vert_2,
\Vert S_{k,-}^{-1} \Vert_2)\right)$,
avoiding the $1/\sqrt{\lambda_{\min}}$ blowup at $\lambda_1 = 0$. -/
theorem l2CondNumber_regularModeEigenbasisMatrix_le {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Nonempty σ] [Fintype n] [DecidableEq n] (lam : n → ℂ)
    [Nonempty {k : n // lam k ≠ 0}]
    (Vreg : Matrix {k : n // lam k ≠ 0} {k : n // lam k ≠ 0} ℂ)
    {Spos Sneg : {k : n // lam k ≠ 0} → Matrix σ σ ℂ}
    (hS : ∀ k, IsUnit (Spos k) ∧ IsUnit (Sneg k)) :
    (regularModeEigenbasisMatrix lam Vreg Spos Sneg).l2CondNumber ≤
      Vreg.l2CondNumber * modalScalingFactor (fun k : {k : n // lam k ≠ 0} ↦ lam k.1) *
        (sSup (Set.range fun k ↦ max ‖Spos k‖ ‖Sneg k‖) *
          sSup (Set.range fun k ↦ max ‖(Spos k)⁻¹‖ ‖(Sneg k)⁻¹‖)) := by
  rw [regularModeEigenbasisMatrix_def]
  exact l2CondNumber_globalEigenbasisMatrix_le Vreg (fun k ↦ k.2) hS

/-- Diagonalization of the regular-mode block operator `regularModeBlockOperator` via
`globalStageEigenvectorMatrix Spos Sneg`. -/
theorem regularModeBlockOperator_eq_diag {σ n : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] {A tildeA : Matrix σ σ ℂ} {ht : ℂ} {lam : n → ℂ}
    {Spos Sneg : {k : n // lam k ≠ 0} → Matrix σ σ ℂ}
    {dpos dneg : {k : n // lam k ≠ 0} → σ → ℂ}
    (hS : ∀ k, IsUnit (Spos k) ∧ IsUnit (Sneg k))
    (hdiagPos : ∀ k : {k : n // lam k ≠ 0},
      paramSystemMatrix A tildeA (waveTheta ht (lam k.1)) =
        Spos k * Matrix.diagonal (dpos k) * (Spos k)⁻¹)
    (hdiagNeg : ∀ k : {k : n // lam k ≠ 0},
      paramSystemMatrix A tildeA (-waveTheta ht (lam k.1)) =
        Sneg k * Matrix.diagonal (dneg k) * (Sneg k)⁻¹) :
    regularModeBlockOperator A tildeA ht lam =
      globalStageEigenvectorMatrix Spos Sneg *
        Matrix.diagonal (fun y : σ × (Fin 2 × {k : n // lam k ≠ 0}) ↦
          Sum.elim (dpos ((globalBlockEquiv σ {k : n // lam k ≠ 0}).symm y).2)
            (dneg ((globalBlockEquiv σ {k : n // lam k ≠ 0}).symm y).2)
            ((globalBlockEquiv σ {k : n // lam k ≠ 0}).symm y).1) *
        (globalStageEigenvectorMatrix Spos Sneg)⁻¹ := by
  rw [regularModeBlockOperator_def]
  exact submatrix_blockDiagonal_fromBlocks_eq_diag hS hdiagPos hdiagNeg

/-- **Section 3 deflated preconditioned GMRES residual bound**:
when singular modes ($\lambda_k = 0$) are deflated out, the regular-mode system operator
`Creg := regularModeOperator A tildeA ht lam Vreg` (in original spatial coordinates via
$\mathcal{Q}_{\mathrm{reg}}$) is diagonalized by
`Sreg := regularModeEigenbasisMatrix lam Vreg Spos Sneg` and satisfies the ideal GMRES minimax
bound with constant $\kappa_2(\mathcal{S}_{\mathrm{reg}})$ incorporating both
$\kappa_2(V_{\mathrm{reg}})$ and $\mathrm{modalScalingFactor}(\lambda|_{\mathrm{reg}})$. -/
theorem deflated_preconditioned_gmres_residual_div_le {σ n : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype n] [DecidableEq n]
    {A tildeA : Matrix σ σ ℂ} {ht : ℂ} {lam : n → ℂ}
    [Nonempty {k : n // lam k ≠ 0}]
    (Vreg : Matrix {k : n // lam k ≠ 0} {k : n // lam k ≠ 0} ℂ)
    {Spos Sneg : {k : n // lam k ≠ 0} → Matrix σ σ ℂ}
    {dpos dneg : {k : n // lam k ≠ 0} → σ → ℂ}
    (hVreg : IsUnit Vreg)
    (hCreg : IsUnit (regularModeOperator A tildeA ht lam Vreg))
    (hS : ∀ k, IsUnit (Spos k) ∧ IsUnit (Sneg k))
    (hdiagPos : ∀ k : {k : n // lam k ≠ 0},
      paramSystemMatrix A tildeA (waveTheta ht (lam k.1)) =
        Spos k * Matrix.diagonal (dpos k) * (Spos k)⁻¹)
    (hdiagNeg : ∀ k : {k : n // lam k ≠ 0},
      paramSystemMatrix A tildeA (-waveTheta ht (lam k.1)) =
        Sneg k * Matrix.diagonal (dneg k) * (Sneg k)⁻¹)
    (b x₀ : EuclideanSpace ℂ (σ × (Fin 2 × {k : n // lam k ≠ 0})))
    (hr₀ : (regularModeOperator A tildeA ht lam Vreg).linearResidual b x₀ ≠ 0) (ℓ : ℕ) :
    ‖(regularModeOperator A tildeA ht lam Vreg).linearResidual b
        ((regularModeOperator A tildeA ht lam Vreg).gmresIterate b x₀ ℓ)‖ /
      ‖(regularModeOperator A tildeA ht lam Vreg).linearResidual b x₀‖ ≤
      (regularModeEigenbasisMatrix lam Vreg Spos Sneg).l2CondNumber *
        discreteMinimaxValue (fun y : σ × (Fin 2 × {k : n // lam k ≠ 0}) ↦
          Sum.elim (dpos ((globalBlockEquiv σ {k : n // lam k ≠ 0}).symm y).2)
            (dneg ((globalBlockEquiv σ {k : n // lam k ≠ 0}).symm y).2)
            ((globalBlockEquiv σ {k : n // lam k ≠ 0}).symm y).1) ℓ := by
  let e := globalBlockEquiv σ {k : n // lam k ≠ 0}
  let Creg := regularModeOperator A tildeA ht lam Vreg
  let Sreg := regularModeEigenbasisMatrix lam Vreg Spos Sneg
  let dreg : σ × (Fin 2 × {k : n // lam k ≠ 0}) → ℂ := fun y ↦
    Sum.elim (dpos (e.symm y).2) (dneg (e.symm y).2) (e.symm y).1
  let Qreg := globalSimilarityMatrix (σ := σ) Vreg (fun k : {k : n // lam k ≠ 0} ↦ lam k.1)
  let Sstg := globalStageEigenvectorMatrix Spos Sneg
  have hdiag : Creg = Sreg * Matrix.diagonal dreg * Sreg⁻¹ := by
    change Qreg * regularModeBlockOperator A tildeA ht lam * Qreg⁻¹ =
      (Qreg * Sstg) * Matrix.diagonal dreg * (Qreg * Sstg)⁻¹
    rw [regularModeBlockOperator_eq_diag hS hdiagPos hdiagNeg, Matrix.mul_inv_rev]
    dsimp only [e, Sstg, dreg]
    simp only [Matrix.mul_assoc]
  exact gmres_residual_div_le_l2CondNumber_mul_discreteMinimaxValue hCreg
    (isUnit_globalEigenbasisMatrix hVreg hS) hdiag b x₀ hr₀ ℓ

/-- **Section 3 deflated preconditioned GMRES residual bound (explicit conditioning form)**:
combines `deflated_preconditioned_gmres_residual_div_le` with
`l2CondNumber_regularModeEigenbasisMatrix_le` to expose the factors
$\kappa_2(V_{\mathrm{reg}}) \cdot \mathrm{modalScalingFactor}(\lambda|_{\mathrm{reg}}) \cdot
(\sup \max \Vert S \Vert_2)(\sup \max \Vert S^{-1} \Vert_2)$. -/
theorem deflated_preconditioned_gmres_residual_div_le_bound {σ n : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype n] [DecidableEq n]
    {A tildeA : Matrix σ σ ℂ} {ht : ℂ} {lam : n → ℂ}
    [Nonempty {k : n // lam k ≠ 0}]
    (Vreg : Matrix {k : n // lam k ≠ 0} {k : n // lam k ≠ 0} ℂ)
    {Spos Sneg : {k : n // lam k ≠ 0} → Matrix σ σ ℂ}
    {dpos dneg : {k : n // lam k ≠ 0} → σ → ℂ}
    (hVreg : IsUnit Vreg)
    (hCreg : IsUnit (regularModeOperator A tildeA ht lam Vreg))
    (hS : ∀ k, IsUnit (Spos k) ∧ IsUnit (Sneg k))
    (hdiagPos : ∀ k : {k : n // lam k ≠ 0},
      paramSystemMatrix A tildeA (waveTheta ht (lam k.1)) =
        Spos k * Matrix.diagonal (dpos k) * (Spos k)⁻¹)
    (hdiagNeg : ∀ k : {k : n // lam k ≠ 0},
      paramSystemMatrix A tildeA (-waveTheta ht (lam k.1)) =
        Sneg k * Matrix.diagonal (dneg k) * (Sneg k)⁻¹)
    (b x₀ : EuclideanSpace ℂ (σ × (Fin 2 × {k : n // lam k ≠ 0})))
    (hr₀ : (regularModeOperator A tildeA ht lam Vreg).linearResidual b x₀ ≠ 0) (ℓ : ℕ) :
    ‖(regularModeOperator A tildeA ht lam Vreg).linearResidual b
        ((regularModeOperator A tildeA ht lam Vreg).gmresIterate b x₀ ℓ)‖ /
      ‖(regularModeOperator A tildeA ht lam Vreg).linearResidual b x₀‖ ≤
      (Vreg.l2CondNumber * modalScalingFactor (fun k : {k : n // lam k ≠ 0} ↦ lam k.1) *
        (sSup (Set.range fun k ↦ max ‖Spos k‖ ‖Sneg k‖) *
          sSup (Set.range fun k ↦ max ‖(Spos k)⁻¹‖ ‖(Sneg k)⁻¹‖))) *
        discreteMinimaxValue (fun y : σ × (Fin 2 × {k : n // lam k ≠ 0}) ↦
          Sum.elim (dpos ((globalBlockEquiv σ {k : n // lam k ≠ 0}).symm y).2)
            (dneg ((globalBlockEquiv σ {k : n // lam k ≠ 0}).symm y).2)
            ((globalBlockEquiv σ {k : n // lam k ≠ 0}).symm y).1) ℓ := by
  let e := globalBlockEquiv σ {k : n // lam k ≠ 0}
  let dreg : σ × (Fin 2 × {k : n // lam k ≠ 0}) → ℂ := fun y ↦
    Sum.elim (dpos (e.symm y).2) (dneg (e.symm y).2) (e.symm y).1
  have hgmres := deflated_preconditioned_gmres_residual_div_le Vreg hVreg hCreg hS hdiagPos
    hdiagNeg b x₀ hr₀ ℓ
  have hcond := l2CondNumber_regularModeEigenbasisMatrix_le lam Vreg hS
  have hmin_nonneg : 0 ≤ discreteMinimaxValue dreg ℓ := discreteMinimaxValue_nonneg dreg ℓ
  exact hgmres.trans (mul_le_mul_of_nonneg_right hcond hmin_nonneg)

end Papers.arxiv_2609_34620
