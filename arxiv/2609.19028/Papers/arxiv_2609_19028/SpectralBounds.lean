module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Archakov, Peter Reinhard Hansen, "Fast
   inversion of the generalized Fisher transformation of correlation matrices", arXiv:2609.19028
   (v2), https://arxiv.org/abs/2609.19028v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19028.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Global Spectral Bounds on the Integral Hessian

Extreme eigenvalue bounds, Loewner order comparisons, diagonal scaling, and fixed-point Jacobian
spectral radius bounds for the integral Hessian
$H(x) = \int_0^1 e^{s A[x; z]} \circ e^{(1-s) A[x; z]} \, ds$.

## Main declarations

- `symmMinEig`, `symmMaxEig`, `symmCond`: minimum eigenvalue, maximum eigenvalue, and spectral
  condition number of real symmetric $n \times n$ matrices ($n \ge 1$), with Rayleigh quotient
  and Loewner order characterizations.
- `hessianMat_mulVec_one`: row-sum identity $H(x)\mathbf{1} = \mathrm{diag}(e^{A[x; z]})$.
- `hessianMat_dotProduct_mulVec_bounds`, `hessianMat_loewner_bounds`: global quadratic form and
  Loewner order bounds
  $\lambda_{\min}(E) I \preceq H(x) \preceq D \preceq \lambda_{\max}(E) I$ for $E = e^{A[x; z]}$
  and $D = \mathrm{diag}(\mathrm{diag}(E))$.
- `scaledHessian_le_one`, `scaledHessian_mulVec_sqrt_diag`, `symmMaxEig_scaledHessian_eq_one`,
  `symmCond_hessianMat_le`, `symmCond_scaledHessian_le`: upper bound
  $D^{-1/2} H(x) D^{-1/2} \preceq I$, attained largest eigenvalue $1$ with eigenvector
  $D^{1/2}\mathbf{1}$, and condition number bounds $\mathrm{cond}(H(x)) \le \mathrm{cond}(E)$ and
  $\mathrm{cond}(D^{-1/2} H(x) D^{-1/2}) \le \mathrm{cond}(E)$.
- `hessianMat_at_solution_spec`, `fixedPointJacobian_at_solution_bound`: specialization at a
  solution $x^{\ast}$ with $\mathrm{diag}(e^{A[x^{\ast}; z]}) = \mathbf{1}$, establishing
  $0 \preceq I - H^{\ast}$ and
  $\lambda_{\max}(I - H^{\ast}) = 1 - \lambda_{\min}(H^{\ast}) \le 1 - \lambda_{\min}(C) < 1$.

## Source correspondence

- `arXiv:2609.19028v2`, Section 3 (lines 141–252):
  - Theorem 2: `hessianMat_mulVec_one` (part (i)),
    `hessianMat_dotProduct_mulVec_bounds` and `hessianMat_loewner_bounds` (part (ii)),
    `scaledHessian_le_one`, `scaledHessian_mulVec_sqrt_diag`, `symmMaxEig_scaledHessian_eq_one`,
    `symmCond_hessianMat_le`, and `symmCond_scaledHessian_le` (part (iii)), and
    `hessianMat_at_solution_spec` (solution specialization).
  - Equation (5) (lines 223–226): `fixedPointJacobian_at_solution_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_19028

open scoped Matrix MatrixOrder

attribute [local simp] CorrMat.diag_eq_one
/-! ### Extreme Eigenvalues and Spectral Condition Number of Real Symmetric Matrices -/

/-- Minimum eigenvalue $\lambda_{\min}(M)$ of an $n \times n$ real symmetric matrix
($n \ge 1$). -/
@[expose] def symmMinEig {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) :
    ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues

/-- Definitional expansion of `symmMinEig`. -/
theorem symmMinEig_def {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) :
    symmMinEig M hM =
      Finset.univ.inf' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues :=
  rfl

/-- Maximum eigenvalue $\lambda_{\max}(M)$ of an $n \times n$ real symmetric matrix
($n \ge 1$). -/
@[expose] def symmMaxEig {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) :
    ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues

/-- Definitional expansion of `symmMaxEig`. -/
theorem symmMaxEig_def {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) :
    symmMaxEig M hM =
      Finset.univ.sup' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues :=
  rfl

/-- Spectral condition number $\mathrm{cond}(M) = \lambda_{\max}(M) / \lambda_{\min}(M)$ of an
$n \times n$ real symmetric matrix ($n \ge 1$). -/
@[expose] def symmCond {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) : ℝ :=
  symmMaxEig M hM / symmMinEig M hM

/-- Definitional expansion of `symmCond`. -/
theorem symmCond_def {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) :
    symmCond M hM = symmMaxEig M hM / symmMinEig M hM :=
  rfl

/-- Every eigenvalue of a real symmetric matrix is at least `symmMinEig`. -/
theorem symmMinEig_le_eigenvalue {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
    (i : Fin n) :
    symmMinEig M hM ≤ (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- Every eigenvalue of a real symmetric matrix is at most `symmMaxEig`. -/
theorem eigenvalue_le_symmMaxEig {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
    (i : Fin n) :
    (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues i ≤ symmMaxEig M hM :=
  Finset.le_sup' _ (Finset.mem_univ i)

/-- $\lambda_{\min}(M) \le \lambda_{\max}(M)$ for every real symmetric matrix ($n \ge 1$). -/
theorem symmMinEig_le_symmMaxEig {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsSymm) :
    symmMinEig M hM ≤ symmMaxEig M hM :=
  (symmMinEig_le_eigenvalue M hM 0).trans (eigenvalue_le_symmMaxEig M hM 0)

/-- Some index attains `symmMinEig`. -/
theorem exists_eigenvalue_eq_symmMinEig {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsSymm) :
    ∃ i : Fin n, (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues i = symmMinEig M hM := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues
  exact ⟨i, hi.symm⟩

/-- Some index attains `symmMaxEig`. -/
theorem exists_eigenvalue_eq_symmMaxEig {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsSymm) :
    ∃ i : Fin n, (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues i = symmMaxEig M hM := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues
  exact ⟨i, hi.symm⟩

/-- The minimum eigenvalue of a positive definite real matrix is strictly positive. -/
theorem symmMinEig_pos_of_posDef {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    0 < symmMinEig M (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian) :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ hM.eigenvalues_pos i

/-- The maximum eigenvalue of a positive definite real matrix is strictly positive. -/
theorem symmMaxEig_pos_of_posDef {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    0 < symmMaxEig M (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian) :=
  lt_of_lt_of_le (symmMinEig_pos_of_posDef hM)
    (symmMinEig_le_symmMaxEig M (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian))

/-- The minimum eigenvalue of a positive semidefinite real matrix is nonnegative. -/
theorem symmMinEig_nonneg_of_posSemidef {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) :
    0 ≤ symmMinEig M (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian) :=
  (Finset.le_inf'_iff _ _).mpr fun i _ ↦ hM.eigenvalues_nonneg i

/-- The spectral condition number of a positive definite real matrix is at least $1$. -/
theorem one_le_symmCond_of_posDef {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    1 ≤ symmCond M (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian) := by
  let hS := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  change 1 ≤ symmCond M hS
  rw [symmCond_def M hS, one_le_div (symmMinEig_pos_of_posDef hM)]
  exact symmMinEig_le_symmMaxEig M hS

private lemma spectral_decomp_real {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    let hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
    let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    M = U * Matrix.diagonal hH.eigenvalues * Uᵀ ∧ U * Uᵀ = 1 ∧ Uᵀ * U = 1 := by
  intro hH U
  refine ⟨?_, ?_, ?_⟩
  · have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hspec
    simpa [U, Function.comp_def] using hspec
  · have hmul := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hmul
    exact hmul
  · have hmul := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hmul
    exact hmul

private lemma dotProduct_orthogonal_mulVec {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U * Uᵀ = 1) (u : Fin n → ℝ) :
    (Uᵀ *ᵥ u) ⬝ᵥ (Uᵀ *ᵥ u) = u ⬝ᵥ u := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

private lemma dotProduct_spectral_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (u : Fin n → ℝ) :
    let hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
    let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    u ⬝ᵥ (M *ᵥ u) = ∑ i : Fin n, hH.eigenvalues i * ((Uᵀ *ᵥ u) i) ^ 2 := by
  intro hH U
  obtain ⟨hspec, _, _⟩ := spectral_decomp_real hM
  conv_lhs => rw [hspec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Lower Rayleigh quotient bound $\lambda_{\min}(M) \|u\|^2 \le u^{\mathsf{T}} M u$. -/
theorem symmMinEig_mul_dotProduct_le {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsSymm) (u : Fin n → ℝ) :
    symmMinEig M hM * (u ⬝ᵥ u) ≤ u ⬝ᵥ (M *ᵥ u) := by
  let hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  obtain ⟨_, hUU, _⟩ := spectral_decomp_real hM
  rw [dotProduct_spectral_eq hM u, ← dotProduct_orthogonal_mulVec hUU u]
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq : ((Uᵀ *ᵥ u) i) ^ 2 = (Uᵀ *ᵥ u) i * (Uᵀ *ᵥ u) i := sq _
  rw [hsq]
  exact mul_le_mul_of_nonneg_right (symmMinEig_le_eigenvalue M hM i) (mul_self_nonneg _)

/-- Upper Rayleigh quotient bound $u^{\mathsf{T}} M u \le \lambda_{\max}(M) \|u\|^2$. -/
theorem dotProduct_mulVec_le_symmMaxEig {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsSymm) (u : Fin n → ℝ) :
    u ⬝ᵥ (M *ᵥ u) ≤ symmMaxEig M hM * (u ⬝ᵥ u) := by
  let hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  obtain ⟨_, hUU, _⟩ := spectral_decomp_real hM
  rw [dotProduct_spectral_eq hM u, ← dotProduct_orthogonal_mulVec hUU u]
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq : ((Uᵀ *ᵥ u) i) ^ 2 = (Uᵀ *ᵥ u) i * (Uᵀ *ᵥ u) i := sq _
  rw [hsq]
  exact mul_le_mul_of_nonneg_right (eigenvalue_le_symmMaxEig M hM i) (mul_self_nonneg _)

/-- Loewner order $A \preceq B$ between real symmetric matrices is equivalent to the quadratic
form inequality $u^{\mathsf{T}} A u \le u^{\mathsf{T}} B u$ for all $u \in \mathbb{R}^n$. -/
theorem isSymm_le_iff_dotProduct_mulVec {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    A ≤ B ↔ ∀ u : Fin n → ℝ, u ⬝ᵥ (A *ᵥ u) ≤ u ⬝ᵥ (B *ᵥ u) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hBA : (B - A).IsSymm := by
    ext i j
    simp [Matrix.sub_apply, hB.apply i j, hA.apply i j]
  simp only [Matrix.isHermitian_iff_isSymm.mpr hBA, true_and, star_trivial, Matrix.sub_mulVec,
    dotProduct_sub, sub_nonneg]

private lemma isSymm_smul_one {n : ℕ} (c : ℝ) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := by
  ext i j
  simp [Matrix.one_apply, eq_comm]

/-- Subtracting a symmetric matrix from the identity preserves symmetry. -/
theorem isSymm_one_sub {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    (1 - M).IsSymm := by
  ext i j
  simp [Matrix.sub_apply, Matrix.one_apply, eq_comm, hM.apply i j]

/-- Loewner lower bound $\lambda_{\min}(M) I \preceq M$. -/
theorem symmMinEig_smul_one_le {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) :
    symmMinEig M hM • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M := by
  rw [isSymm_le_iff_dotProduct_mulVec (isSymm_smul_one _) hM]
  intro u
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact symmMinEig_mul_dotProduct_le M hM u

/-- Loewner upper bound $M \preceq \lambda_{\max}(M) I$. -/
theorem le_symmMaxEig_smul_one {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) :
    M ≤ symmMaxEig M hM • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [isSymm_le_iff_dotProduct_mulVec hM (isSymm_smul_one _)]
  intro u
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact dotProduct_mulVec_le_symmMaxEig M hM u

private lemma exists_unit_eigenvector_of_eigenvalue {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (i₀ : Fin n) :
    ∃ v : Fin n → ℝ,
      v ⬝ᵥ v = 1 ∧ v ≠ 0 ∧
        M *ᵥ v = (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues i₀ • v := by
  let hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  let v : Fin n → ℝ := ⇑(hH.eigenvectorBasis i₀)
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 := hH.eigenvectorBasis.orthonormal.1 i₀
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h1
    simpa [v, dotProduct, Real.norm_eq_abs, sq_abs, sq] using h1
  have hv_ne : v ≠ 0 := by
    intro hzero
    rw [hzero, dotProduct_zero] at hv_norm
    exact zero_ne_one hv_norm
  exact ⟨v, hv_norm, hv_ne, hH.mulVec_eigenvectorBasis i₀⟩

/-- Any scalar lower bound $c I \preceq M$ implies $c \le \lambda_{\min}(M)$. -/
theorem symmMinEig_le_of_smul_one_le {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) {c : ℝ} (hc : c • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M) :
    c ≤ symmMinEig M hM := by
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_symmMinEig M hM
  obtain ⟨v, hv_norm, _, hv_eig⟩ := exists_unit_eigenvector_of_eigenvalue hM i₀
  rw [hi₀] at hv_eig
  have hquad := (isSymm_le_iff_dotProduct_mulVec (isSymm_smul_one c) hM).mp hc v
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hv_norm, mul_one,
    hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at hquad
  exact hquad

/-- Any scalar upper bound $M \preceq c I$ implies $\lambda_{\max}(M) \le c$. -/
theorem le_symmMaxEig_of_le_smul_one {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) {c : ℝ} (hc : M ≤ c • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    symmMaxEig M hM ≤ c := by
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_symmMaxEig M hM
  obtain ⟨v, hv_norm, _, hv_eig⟩ := exists_unit_eigenvector_of_eigenvalue hM i₀
  rw [hi₀] at hv_eig
  have hquad := (isSymm_le_iff_dotProduct_mulVec hM (isSymm_smul_one c)).mp hc v
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hv_norm, mul_one,
    hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at hquad
  exact hquad

private lemma dotProduct_self_pos_of_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i)) ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Every real eigenvalue of a real symmetric matrix is at least `symmMinEig`. -/
theorem symmMinEig_le_of_mulVec_eq {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) {v : Fin n → ℝ} (hv : v ≠ 0) {μ : ℝ} (hμ : M *ᵥ v = μ • v) :
    symmMinEig M hM ≤ μ := by
  have hbound := symmMinEig_mul_dotProduct_le M hM v
  rw [hμ, dotProduct_smul, smul_eq_mul] at hbound
  exact le_of_mul_le_mul_right hbound (dotProduct_self_pos_of_ne_zero hv)

/-- Every real eigenvalue of a real symmetric matrix is at most `symmMaxEig`. -/
theorem le_symmMaxEig_of_mulVec_eq {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) {v : Fin n → ℝ} (hv : v ≠ 0) {μ : ℝ} (hμ : M *ᵥ v = μ • v) :
    μ ≤ symmMaxEig M hM := by
  have hbound := dotProduct_mulVec_le_symmMaxEig M hM v
  rw [hμ, dotProduct_smul, smul_eq_mul] at hbound
  exact le_of_mul_le_mul_right hbound (dotProduct_self_pos_of_ne_zero hv)

/-- If $M \preceq \mu I$ and $\mu$ is an eigenvalue of $M$, then $\lambda_{\max}(M) = \mu$. -/
theorem symmMaxEig_eq_of_le_smul_one_of_mulVec_eq {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) {μ : ℝ}
    (hub : M ≤ μ • (1 : Matrix (Fin n) (Fin n) ℝ))
    {v : Fin n → ℝ} (hv : v ≠ 0) (hμ : M *ᵥ v = μ • v) :
    symmMaxEig M hM = μ :=
  le_antisymm (le_symmMaxEig_of_le_smul_one hM hub) (le_symmMaxEig_of_mulVec_eq hM hv hμ)

/-- $\lambda_{\max}(I - M) = 1 - \lambda_{\min}(M)$ for any real symmetric matrix $M$. -/
theorem symmMaxEig_one_sub {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
    (h1M : (1 - M).IsSymm := isSymm_one_sub hM) :
    symmMaxEig (1 - M) h1M = 1 - symmMinEig M hM := by
  refine le_antisymm ?_ ?_
  · refine le_symmMaxEig_of_le_smul_one h1M ?_
    rw [isSymm_le_iff_dotProduct_mulVec h1M (isSymm_smul_one _)]
    intro u
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hmin := symmMinEig_mul_dotProduct_le M hM u
    linarith
  · obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_symmMinEig M hM
    obtain ⟨v, _, hv, hv_eig⟩ := exists_unit_eigenvector_of_eigenvalue hM i₀
    rw [hi₀] at hv_eig
    have hv_eig' : (1 - M) *ᵥ v = (1 - symmMinEig M hM) • v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv_eig, sub_smul, one_smul]
    exact le_symmMaxEig_of_mulVec_eq h1M hv hv_eig'

private lemma symmCond_le_of_loewner_bounds {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) {m L : ℝ} (hm_pos : 0 < m)
    (hm : m • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M)
    (hL : M ≤ L • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    symmCond M hM ≤ L / m := by
  have hm_le : m ≤ symmMinEig M hM := symmMinEig_le_of_smul_one_le hM hm
  have hL_le : symmMaxEig M hM ≤ L := le_symmMaxEig_of_le_smul_one hM hL
  have hL_nonneg : 0 ≤ L :=
    le_trans hm_pos.le (le_trans hm_le (le_trans (symmMinEig_le_symmMaxEig M hM) hL_le))
  rw [symmCond_def]
  exact div_le_div₀ hL_nonneg hL_le hm_pos hm_le

/-! ### Theorem 2(i): Row-Sum Identity for the Integral Hessian -/

private lemma matExp_smul_spectral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (s : ℝ) :
    let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    matExp (s • A) = U * Matrix.diagonal (fun k ↦ Real.exp (s * hH.eigenvalues k)) * Uᵀ := by
  intro hH U
  obtain ⟨hspec, hUU, hUU'⟩ := spectral_decomp_real hA
  have hU_unit : IsUnit U := ⟨⟨U, Uᵀ, hUU, hUU'⟩, rfl⟩
  have hU_inv : U⁻¹ = Uᵀ := Matrix.inv_eq_right_inv hUU
  have hsmul : s • A = U * Matrix.diagonal (fun k ↦ s * hH.eigenvalues k) * U⁻¹ := by
    rw [hU_inv]
    conv_lhs => rw [hspec]
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [matExp_def, hsmul, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, Pi.exp_def, hU_inv]
  have hdiag_exp :
      Matrix.diagonal (fun i ↦ NormedSpace.exp (s * hH.eigenvalues i)) =
        Matrix.diagonal (fun k ↦ Real.exp (s * hH.eigenvalues k)) := by
    congr 1
    ext k
    exact congrFun Real.exp_eq_exp_ℝ.symm _
  rw [hdiag_exp]

private lemma matExp_smul_mul_one_sub {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (s : ℝ) :
    matExp (s • A) * matExp ((1 - s) • A) = matExp A := by
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  obtain ⟨_, _, hUU'⟩ := spectral_decomp_real hA
  have h1 : matExp A = U * Matrix.diagonal (fun k ↦ Real.exp (hH.eigenvalues k)) * Uᵀ := by
    simpa [one_mul] using matExp_smul_spectral hA 1
  rw [matExp_smul_spectral hA s, matExp_smul_spectral hA (1 - s), h1]
  let D1 := Matrix.diagonal (fun k ↦ Real.exp (s * hH.eigenvalues k))
  let D2 := Matrix.diagonal (fun k ↦ Real.exp ((1 - s) * hH.eigenvalues k))
  have hassoc : U * D1 * Uᵀ * (U * D2 * Uᵀ) = U * (D1 * (Uᵀ * U) * D2) * Uᵀ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hUU', Matrix.mul_one]
  congr 2
  ext k l
  simp only [D1, D2, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs with hkl
  · subst hkl
    rw [← Real.exp_add, ← add_mul, add_sub_cancel, one_mul]
  · rfl

private lemma intervalIntegrable_matExp_entry_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (i j : Fin n) :
    IntervalIntegrable
      (fun s : ℝ ↦ (matExp (s • A)) i j * (matExp ((1 - s) • A)) i j)
      MeasureTheory.volume 0 1 := by
  refine Continuous.intervalIntegrable ?_ 0 1
  simp_rw [matExp_smul_spectral hA]
  fun_prop

/-- Row-sum identity $H(x)\mathbf{1} = \mathrm{diag}(e^{A[x; z]})$. -/
theorem hessianMat_mulVec_one {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    hessianMat z x *ᵥ 1 = (matExp (symmWithDiag z x)).diag := by
  ext i
  let A := symmWithDiag z x
  have hA : A.IsSymm := isSymm_symmWithDiag z x
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, hessianMat_apply,
    Matrix.diag_apply]
  rw [← intervalIntegral.integral_finsetSum fun j _ ↦ intervalIntegrable_matExp_entry_mul hA i j]
  have hcongr : ∀ s : ℝ,
      (∑ j : Fin n, (matExp (s • A)) i j * (matExp ((1 - s) • A)) i j) = (matExp A) i i := by
    intro s
    have hsym : (matExp ((1 - s) • A)).IsSymm := isSymm_matExp (hA.smul (1 - s))
    have hprod :
        (∑ j : Fin n, (matExp (s • A)) i j * (matExp ((1 - s) • A)) i j) =
          (matExp (s • A) * matExp ((1 - s) • A)) i i := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsym.apply i j]
    rw [hprod, matExp_smul_mul_one_sub hA s]
  simp_rw [hcongr]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  rfl

/-- Coordinate form of `hessianMat_mulVec_one`: $(H(x)\mathbf{1})_i = (e^{A[x; z]})_{ii}$. -/
@[simp] theorem hessianMat_mulVec_one_apply {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    (hessianMat z x *ᵥ 1) i = (matExp (symmWithDiag z x)) i i :=
  congrFun (hessianMat_mulVec_one z x) i

/-! ### Theorem 2(ii): Spectral Expansion and Loewner Sandwich Bounds -/

private lemma hessianMat_quadForm_eq_integral {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x u : Fin n → ℝ) :
    u ⬝ᵥ (hessianMat z x *ᵥ u) =
      ∫ s in (0 : ℝ)..1,
        (Matrix.diagonal u * matExp (s • symmWithDiag z x) * Matrix.diagonal u *
          matExp ((1 - s) • symmWithDiag z x)).trace := by
  have hA : (symmWithDiag z x).IsSymm := isSymm_symmWithDiag z x
  have hinner :
      ∀ (i j : Fin n),
        IntervalIntegrable
          (fun s : ℝ ↦
            u i *
              ((matExp (s • symmWithDiag z x)) i j *
                (matExp ((1 - s) • symmWithDiag z x)) i j * u j))
          MeasureTheory.volume 0 1 := fun i j ↦
    ((intervalIntegrable_matExp_entry_mul hA i j).mul_const (u j)).const_mul (u i)
  simp only [dotProduct, Matrix.mulVec, hessianMat_apply, Finset.mul_sum]
  simp_rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
  have hrow_int :
      ∀ i : Fin n,
        (∑ j : Fin n,
          ∫ s in (0 : ℝ)..1,
            u i *
              ((matExp (s • symmWithDiag z x)) i j *
                (matExp ((1 - s) • symmWithDiag z x)) i j * u j)) =
          ∫ s in (0 : ℝ)..1,
            ∑ j : Fin n,
              u i *
                ((matExp (s • symmWithDiag z x)) i j *
                  (matExp ((1 - s) • symmWithDiag z x)) i j * u j) := fun i ↦
    (intervalIntegral.integral_finsetSum fun j _ ↦ hinner i j).symm
  simp_rw [hrow_int]
  have hrow_int_pi :
      ∀ i : Fin n,
        IntervalIntegrable
          (fun s : ℝ ↦
            ∑ j : Fin n,
              u i *
                ((matExp (s • symmWithDiag z x)) i j *
                  (matExp ((1 - s) • symmWithDiag z x)) i j * u j))
          MeasureTheory.volume 0 1 := by
    intro i
    have hs := IntervalIntegrable.sum Finset.univ fun j _ ↦ hinner i j
    convert hs using 1
    ext s
    simp [Finset.sum_apply]
  rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hrow_int_pi i]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(isSymm_matExp (hA.smul (1 - s))).apply j i]
  ring

private lemma trace_mul_diagonal_mul_mul_diagonal {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (d₁ d₂ : Fin n → ℝ) :
    (B * Matrix.diagonal d₁ * B * Matrix.diagonal d₂).trace =
      ∑ k : Fin n, ∑ l : Fin n, B l k * d₁ k * B k l * d₂ l := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma trace_quadForm_spectral_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (u : Fin n → ℝ) (s : ℝ) :
    let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    let B : Matrix (Fin n) (Fin n) ℝ := Uᵀ * Matrix.diagonal u * U
    (Matrix.diagonal u * matExp (s • A) * Matrix.diagonal u * matExp ((1 - s) • A)).trace =
      ∑ k : Fin n, ∑ l : Fin n,
        (B k l) ^ 2 * Real.exp (s * hH.eigenvalues k + (1 - s) * hH.eigenvalues l) := by
  intro hH U B
  have hB_symm : B.IsSymm := by
    ext k l
    simp [B, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm, mul_left_comm, mul_assoc]
  rw [matExp_smul_spectral hA s, matExp_smul_spectral hA (1 - s)]
  let D1 := Matrix.diagonal (fun k ↦ Real.exp (s * hH.eigenvalues k))
  let D2 := Matrix.diagonal (fun l ↦ Real.exp ((1 - s) * hH.eigenvalues l))
  have hcyc :
      (Matrix.diagonal u * (U * D1 * Uᵀ) * Matrix.diagonal u * (U * D2 * Uᵀ)).trace =
        (B * D1 * B * D2).trace := by
    have h1 :
        Matrix.diagonal u * (U * D1 * Uᵀ) * Matrix.diagonal u * (U * D2 * Uᵀ) =
          (Matrix.diagonal u * U) * (D1 * (Uᵀ * Matrix.diagonal u * U) * D2 * Uᵀ) := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    have h2 :
        D1 * (Uᵀ * Matrix.diagonal u * U) * D2 * Uᵀ * (Matrix.diagonal u * U) =
          D1 * B * D2 * B := by
      simp only [B, Matrix.mul_assoc]
    rw [h2, Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [hcyc, trace_mul_diagonal_mul_mul_diagonal]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hB_symm.apply l k, Real.exp_add]
  ring

private lemma sum_sq_B_eq_dotProduct {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (u : Fin n → ℝ) :
    let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    let B : Matrix (Fin n) (Fin n) ℝ := Uᵀ * Matrix.diagonal u * U
    (∑ k : Fin n, ∑ l : Fin n, (B k l) ^ 2) = u ⬝ᵥ u := by
  intro hH U B
  obtain ⟨_, hUU, _⟩ := spectral_decomp_real hA
  have hB_symm : B.IsSymm := by
    ext k l
    simp [B, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm, mul_left_comm, mul_assoc]
  have htr1 : (∑ k : Fin n, ∑ l : Fin n, (B k l) ^ 2) = (B * B).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hB_symm.apply l k, sq]
  have hBB : (B * B).trace = (Matrix.diagonal u * Matrix.diagonal u).trace := by
    have h1 : B * B = Uᵀ * (Matrix.diagonal u * (U * Uᵀ) * Matrix.diagonal u * U) := by
      simp only [B, Matrix.mul_assoc]
    rw [h1, hUU, Matrix.mul_one, Matrix.trace_mul_comm]
    have h2 : Matrix.diagonal u * Matrix.diagonal u * U * Uᵀ =
        Matrix.diagonal u * Matrix.diagonal u * (U * Uᵀ) := by
      simp only [Matrix.mul_assoc]
    rw [h2, hUU, Matrix.mul_one]
  rw [htr1, hBB]
  simp [Matrix.trace, Matrix.diag_apply, dotProduct]

private lemma symmMinEig_matExp_le_exp_eigenvalue {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (k : Fin n) :
    let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    symmMinEig (matExp A) (isSymm_matExp hA) ≤ Real.exp (hH.eigenvalues k) := by
  intro hH
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  obtain ⟨_, _, hUU'⟩ := spectral_decomp_real hA
  have hExp : matExp A = U * Matrix.diagonal (fun j ↦ Real.exp (hH.eigenvalues j)) * Uᵀ := by
    simpa [one_mul] using matExp_smul_spectral hA 1
  let v : Fin n → ℝ := fun i ↦ U i k
  have hv : v ≠ 0 := by
    intro hzero
    have hcol : (Uᵀ * U) k k = (1 : Matrix (Fin n) (Fin n) ℝ) k k :=
      congrFun (congrFun hUU' k) k
    have hUk : ∀ j, U j k = 0 := congrFun hzero
    simp [Matrix.mul_apply, hUk] at hcol
  have heig : matExp A *ᵥ v = Real.exp (hH.eigenvalues k) • v := by
    rw [hExp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hUv : Uᵀ *ᵥ v = Pi.single k 1 := by
      ext j
      have hcol : (Uᵀ * U) j k = (1 : Matrix (Fin n) (Fin n) ℝ) j k :=
        congrFun (congrFun hUU' j) k
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, v, Pi.single_apply,
        eq_comm] using hcol
    have hdiag_e :
        (Matrix.diagonal fun j ↦ Real.exp (hH.eigenvalues j)) *ᵥ Pi.single k 1 =
          Real.exp (hH.eigenvalues k) • Pi.single k 1 := by
      ext j
      simp only [Matrix.mulVec_diagonal, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      split_ifs with hjk
      · subst hjk; rfl
      · rfl
    rw [hUv, hdiag_e, Matrix.mulVec_smul]
    congr 1
    ext i
    simp [Matrix.mulVec, dotProduct, v, Pi.single_apply]
  exact symmMinEig_le_of_mulVec_eq (isSymm_matExp hA) hv heig

/-- Quadratic form chain for Theorem 2(ii): for every $u \in \mathbb{R}^n$,
$\lambda_{\min}(E) \|u\|^2 \le u^{\mathsf{T}} H(x) u \le u^{\mathsf{T}} D u \le
\lambda_{\max}(E) \|u\|^2$. -/
theorem hessianMat_dotProduct_mulVec_bounds {n : ℕ} [NeZero n]
    (z : Fin (strictLowerDim n) → ℝ) (x u : Fin n → ℝ) :
    let E := matExp (symmWithDiag z x)
    let hE : E.IsSymm := isSymm_matExp (isSymm_symmWithDiag z x)
    let D := Matrix.diagonal E.diag
    symmMinEig E hE * (u ⬝ᵥ u) ≤ u ⬝ᵥ (hessianMat z x *ᵥ u) ∧
      u ⬝ᵥ (hessianMat z x *ᵥ u) ≤ u ⬝ᵥ (D *ᵥ u) ∧
      u ⬝ᵥ (D *ᵥ u) ≤ symmMaxEig E hE * (u ⬝ᵥ u) := by
  intro E hE D
  let A := symmWithDiag z x
  have hA : A.IsSymm := isSymm_symmWithDiag z x
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  let B : Matrix (Fin n) (Fin n) ℝ := Uᵀ * Matrix.diagonal u * U
  have hB_symm : B.IsSymm := by
    ext k l
    simp [B, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm, mul_left_comm, mul_assoc]
  have hint_cont :
      Continuous fun s : ℝ ↦
        (Matrix.diagonal u * matExp (s • A) * Matrix.diagonal u *
          matExp ((1 - s) • A)).trace := by
    simp_rw [trace_quadForm_spectral_eq hA u]
    fun_prop
  have hD_quad : u ⬝ᵥ (D *ᵥ u) = ∑ i : Fin n, E i i * (u i) ^ 2 := by
    simp only [D, dotProduct, Matrix.mulVec_diagonal, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hD_spec :
      u ⬝ᵥ (D *ᵥ u) = ∑ k : Fin n, ∑ l : Fin n, (B k l) ^ 2 * Real.exp (hH.eigenvalues l) := by
    have h0 := trace_quadForm_spectral_eq hA u 0
    simp only [zero_smul, matExp_def, NormedSpace.exp_zero, Matrix.mul_one, sub_zero, one_smul,
      zero_mul, zero_add, one_mul] at h0
    have htr_D :
        (Matrix.diagonal u * Matrix.diagonal u * NormedSpace.exp A).trace = u ⬝ᵥ (D *ᵥ u) := by
      simp only [D, dotProduct, Matrix.mulVec_diagonal, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Matrix.diagonal_apply, E, matExp_def, mul_ite, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [A]
      ring
    exact htr_D.symm.trans h0
  refine ⟨?_, ?_, ?_⟩
  · rw [hessianMat_quadForm_eq_integral z x u]
    have hconst : symmMinEig E hE * (u ⬝ᵥ u) = ∫ _ in (0 : ℝ)..1, symmMinEig E hE * (u ⬝ᵥ u) := by
      simp
    rw [hconst]
    refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hint_cont.intervalIntegrable 0 1) fun s hs ↦ ?_
    rw [trace_quadForm_spectral_eq hA u s, ← sum_sq_B_eq_dotProduct hA u, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hmin_pos : 0 < symmMinEig E hE := symmMinEig_pos_of_posDef (posDef_matExp hA)
    have hlog_k : Real.log (symmMinEig E hE) ≤ hH.eigenvalues k :=
      (Real.log_le_iff_le_exp hmin_pos).mpr (symmMinEig_matExp_le_exp_eigenvalue hA k)
    have hlog_l : Real.log (symmMinEig E hE) ≤ hH.eigenvalues l :=
      (Real.log_le_iff_le_exp hmin_pos).mpr (symmMinEig_matExp_le_exp_eigenvalue hA l)
    have hconv :
        Real.log (symmMinEig E hE) ≤ s * hH.eigenvalues k + (1 - s) * hH.eigenvalues l := by
      nlinarith [hs.1, hs.2]
    have hexp :
        symmMinEig E hE ≤ Real.exp (s * hH.eigenvalues k + (1 - s) * hH.eigenvalues l) := by
      rw [← Real.exp_log hmin_pos]
      exact Real.exp_le_exp.mpr hconv
    calc
      symmMinEig E hE * (B k l) ^ 2 = (B k l) ^ 2 * symmMinEig E hE := mul_comm _ _
      _ ≤ (B k l) ^ 2 * Real.exp (s * hH.eigenvalues k + (1 - s) * hH.eigenvalues l) :=
        mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
  · rw [hessianMat_quadForm_eq_integral z x u]
    have hconst : u ⬝ᵥ (D *ᵥ u) = ∫ _ in (0 : ℝ)..1, u ⬝ᵥ (D *ᵥ u) := by simp
    rw [hconst]
    refine intervalIntegral.integral_mono_on zero_le_one (hint_cont.intervalIntegrable 0 1)
      intervalIntegrable_const fun s hs ↦ ?_
    rw [trace_quadForm_spectral_eq hA u s, hD_spec]
    have hpt :
        (∑ k : Fin n, ∑ l : Fin n,
          (B k l) ^ 2 * Real.exp (s * hH.eigenvalues k + (1 - s) * hH.eigenvalues l)) ≤
        s * (∑ k : Fin n, ∑ l : Fin n, (B k l) ^ 2 * Real.exp (hH.eigenvalues k)) +
          (1 - s) * (∑ k : Fin n, ∑ l : Fin n, (B k l) ^ 2 * Real.exp (hH.eigenvalues l)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
      have hconv := convexOn_exp.2 (Set.mem_univ (hH.eigenvalues k))
        (Set.mem_univ (hH.eigenvalues l)) hs.1 (sub_nonneg.mpr hs.2) (add_sub_cancel s 1)
      simp only [smul_eq_mul] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv (sq_nonneg (B k l))
      linarith
    have hswap :
        (∑ k : Fin n, ∑ l : Fin n, (B k l) ^ 2 * Real.exp (hH.eigenvalues k)) =
          ∑ k : Fin n, ∑ l : Fin n, (B k l) ^ 2 * Real.exp (hH.eigenvalues l) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hB_symm.apply k l]
    rw [hswap] at hpt
    linarith
  · rw [hD_quad]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdi : E i i ≤ symmMaxEig E hE := by
      have hunit : (Pi.single i (1 : ℝ) : Fin n → ℝ) ⬝ᵥ (Pi.single i (1 : ℝ)) = 1 := by
        simp [dotProduct, Pi.single_apply]
      have hquad := dotProduct_mulVec_le_symmMaxEig E hE (Pi.single i 1)
      rw [hunit, mul_one] at hquad
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hquad
    have hsq : (u i) ^ 2 = u i * u i := sq _
    rw [hsq]
    exact mul_le_mul_of_nonneg_right hdi (mul_self_nonneg _)

/-- Theorem 2(ii): Global Loewner sandwich bounds on the integral Hessian,
$\lambda_{\min}(E) I \preceq H(x) \preceq D \preceq \lambda_{\max}(E) I$. -/
theorem hessianMat_loewner_bounds {n : ℕ} [NeZero n]
    (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    let E := matExp (symmWithDiag z x)
    let hE : E.IsSymm := isSymm_matExp (isSymm_symmWithDiag z x)
    let D := Matrix.diagonal E.diag
    symmMinEig E hE • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ hessianMat z x ∧
      hessianMat z x ≤ D ∧
      D ≤ symmMaxEig E hE • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro E hE D
  have hH : (hessianMat z x).IsSymm := isSymm_hessianMat z x
  have hD : D.IsSymm := Matrix.isSymm_diagonal E.diag
  refine ⟨?_, ?_, ?_⟩
  · rw [isSymm_le_iff_dotProduct_mulVec (isSymm_smul_one _) hH]
    intro u
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    exact (hessianMat_dotProduct_mulVec_bounds z x u).1
  · rw [isSymm_le_iff_dotProduct_mulVec hH hD]
    intro u
    exact (hessianMat_dotProduct_mulVec_bounds z x u).2.1
  · rw [isSymm_le_iff_dotProduct_mulVec hD (isSymm_smul_one _)]
    intro u
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    exact (hessianMat_dotProduct_mulVec_bounds z x u).2.2

/-! ### Theorem 2(iii): Diagonal Scaling and Condition Number Bounds -/

private lemma rpow_neg_half_eq_inv_sqrt {a : ℝ} (ha : 0 < a) :
    a ^ (-(1 / 2 : ℝ)) = (Real.sqrt a)⁻¹ := by
  rw [Real.rpow_neg ha.le, Real.sqrt_eq_rpow]

private lemma rpow_neg_half_mul_sqrt {a : ℝ} (ha : 0 < a) :
    a ^ (-(1 / 2 : ℝ)) * Real.sqrt a = 1 := by
  rw [rpow_neg_half_eq_inv_sqrt ha, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr ha)]

private lemma rpow_neg_half_mul_self {a : ℝ} (ha : 0 < a) :
    a ^ (-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ)) = a⁻¹ := by
  rw [rpow_neg_half_eq_inv_sqrt ha, ← mul_inv, Real.mul_self_sqrt ha.le]

private lemma rpow_neg_half_mul_self_mul {a : ℝ} (ha : 0 < a) :
    a ^ (-(1 / 2 : ℝ)) * a * a ^ (-(1 / 2 : ℝ)) = 1 := by
  calc
    a ^ (-(1 / 2 : ℝ)) * a * a ^ (-(1 / 2 : ℝ)) =
        a * (a ^ (-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ))) := by ring
    _ = a * a⁻¹ := by rw [rpow_neg_half_mul_self ha]
    _ = 1 := mul_inv_cancel₀ ha.ne'

private lemma rpow_neg_half_mul_eq_sqrt {a : ℝ} (ha : 0 < a) :
    a ^ (-(1 / 2 : ℝ)) * a = Real.sqrt a := by
  calc
    a ^ (-(1 / 2 : ℝ)) * a = a ^ (-(1 / 2 : ℝ)) * (Real.sqrt a * Real.sqrt a) := by
      rw [Real.mul_self_sqrt ha.le]
    _ = (a ^ (-(1 / 2 : ℝ)) * Real.sqrt a) * Real.sqrt a := by ring
    _ = Real.sqrt a := by rw [rpow_neg_half_mul_sqrt ha, one_mul]

private lemma isSymm_diagonal_mul_mul_diagonal {n : ℕ} (w : Fin n → ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    (Matrix.diagonal w * M * Matrix.diagonal w).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq]
  rw [hM.apply j i]
  ring

/-- The diagonally scaled Hessian $D^{-1/2} H(x) D^{-1/2}$ is symmetric. -/
theorem isSymm_scaledHessian {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    let d := (matExp (symmWithDiag z x)).diag
    let DInvSqrt := Matrix.diagonal (fun i ↦ (d i) ^ (-(1 / 2 : ℝ)))
    (DInvSqrt * hessianMat z x * DInvSqrt).IsSymm :=
  isSymm_diagonal_mul_mul_diagonal _ (isSymm_hessianMat z x)

private lemma isSymm_diagonal_congr {n : ℕ} (w : Fin n → ℝ) {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hAB : A ≤ B) :
    Matrix.diagonal w * A * Matrix.diagonal w ≤ Matrix.diagonal w * B * Matrix.diagonal w := by
  rw [isSymm_le_iff_dotProduct_mulVec (isSymm_diagonal_mul_mul_diagonal w hA)
    (isSymm_diagonal_mul_mul_diagonal w hB)]
  intro u
  simp only [← Matrix.mulVec_mulVec]
  conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.diagonal_transpose]
  conv_rhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.diagonal_transpose]
  exact (isSymm_le_iff_dotProduct_mulVec hA hB).mp hAB (Matrix.diagonal w *ᵥ u)

/-- Theorem 2(iii) upper Loewner bound: $D^{-1/2} H(x) D^{-1/2} \preceq I$. -/
theorem scaledHessian_le_one {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    let d := (matExp (symmWithDiag z x)).diag
    let DInvSqrt := Matrix.diagonal (fun i ↦ (d i) ^ (-(1 / 2 : ℝ)))
    DInvSqrt * hessianMat z x * DInvSqrt ≤ 1 := by
  intro d DInvSqrt
  rcases isEmpty_or_nonempty (Fin n) with hempty | hne
  · rw [isSymm_le_iff_dotProduct_mulVec (isSymm_scaledHessian z x) Matrix.isSymm_one]
    intro u
    simp [dotProduct]
  · have : NeZero n := ⟨(Fin.pos_iff_nonempty.mpr hne).ne'⟩
    have hHD : hessianMat z x ≤ Matrix.diagonal d := (hessianMat_loewner_bounds z x).2.1
    have hcongr := isSymm_diagonal_congr (fun i ↦ (d i) ^ (-(1 / 2 : ℝ)))
      (isSymm_hessianMat z x) (Matrix.isSymm_diagonal d) hHD
    have hid : DInvSqrt * Matrix.diagonal d * DInvSqrt = 1 := by
      ext i j
      simp only [DInvSqrt, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, ite_mul,
        zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      split_ifs with hij
      · subst hij
        exact rpow_neg_half_mul_self_mul (matExp_diag_pos (isSymm_symmWithDiag z x) i)
      · rfl
    rwa [hid] at hcongr

/-- Theorem 2(iii) eigenvector equation: $D^{1/2}\mathbf{1}$ is a nonzero eigenvector of
$D^{-1/2} H(x) D^{-1/2}$ with eigenvalue $1$. -/
theorem scaledHessian_mulVec_sqrt_diag {n : ℕ} [NeZero n]
    (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    let d := (matExp (symmWithDiag z x)).diag
    let DInvSqrt := Matrix.diagonal (fun i ↦ (d i) ^ (-(1 / 2 : ℝ)))
    let v : Fin n → ℝ := fun i ↦ Real.sqrt (d i)
    (DInvSqrt * hessianMat z x * DInvSqrt) *ᵥ v = v ∧ v ≠ 0 := by
  intro d DInvSqrt v
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hv1 : DInvSqrt *ᵥ v = 1 := by
      ext i
      simp only [DInvSqrt, v, Matrix.mulVec_diagonal, Pi.one_apply]
      exact rpow_neg_half_mul_sqrt (matExp_diag_pos (isSymm_symmWithDiag z x) i)
    rw [hv1, hessianMat_mulVec_one]
    ext i
    simp only [DInvSqrt, v, Matrix.mulVec_diagonal]
    exact rpow_neg_half_mul_eq_sqrt (matExp_diag_pos (isSymm_symmWithDiag z x) i)
  · intro hv0
    have h0 : Real.sqrt (d 0) = 0 := congrFun hv0 0
    have hd0 : 0 < d 0 := matExp_diag_pos (isSymm_symmWithDiag z x) 0
    exact (Real.sqrt_ne_zero'.mpr hd0) h0

/-- Theorem 2(iii) largest eigenvalue: $\lambda_{\max}(D^{-1/2} H(x) D^{-1/2}) = 1$. -/
theorem symmMaxEig_scaledHessian_eq_one {n : ℕ} [NeZero n]
    (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    let d := (matExp (symmWithDiag z x)).diag
    let DInvSqrt := Matrix.diagonal (fun i ↦ (d i) ^ (-(1 / 2 : ℝ)))
    symmMaxEig (DInvSqrt * hessianMat z x * DInvSqrt) (isSymm_scaledHessian z x) = 1 := by
  intro d DInvSqrt
  obtain ⟨heig, hv_ne⟩ := scaledHessian_mulVec_sqrt_diag z x
  have hub : DInvSqrt * hessianMat z x * DInvSqrt ≤ (1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [one_smul]
    exact scaledHessian_le_one z x
  have heig' :
      (DInvSqrt * hessianMat z x * DInvSqrt) *ᵥ (fun i ↦ Real.sqrt (d i)) =
        (1 : ℝ) • (fun i ↦ Real.sqrt (d i)) := by
    rw [one_smul]
    exact heig
  exact symmMaxEig_eq_of_le_smul_one_of_mulVec_eq (isSymm_scaledHessian z x) hub hv_ne heig'

/-- Theorem 2(iii) unscaled condition number bound:
$\mathrm{cond}(H(x)) \le \mathrm{cond}(e^{A[x; z]})$. -/
theorem symmCond_hessianMat_le {n : ℕ} [NeZero n]
    (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    symmCond (hessianMat z x) (isSymm_hessianMat z x) ≤
      symmCond (matExp (symmWithDiag z x)) (isSymm_matExp (isSymm_symmWithDiag z x)) := by
  let E := matExp (symmWithDiag z x)
  have hE : E.IsSymm := isSymm_matExp (isSymm_symmWithDiag z x)
  obtain ⟨hlow, hmid, hup⟩ := hessianMat_loewner_bounds z x
  rw [symmCond_def E hE]
  exact symmCond_le_of_loewner_bounds (isSymm_hessianMat z x)
    (symmMinEig_pos_of_posDef (posDef_matExp (isSymm_symmWithDiag z x)))
    hlow (hmid.trans hup)

/-- Theorem 2(iii) diagonally scaled condition number bound:
$\mathrm{cond}(D^{-1/2} H(x) D^{-1/2}) \le \mathrm{cond}(e^{A[x; z]})$. -/
theorem symmCond_scaledHessian_le {n : ℕ} [NeZero n]
    (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    let d := (matExp (symmWithDiag z x)).diag
    let DInvSqrt := Matrix.diagonal (fun i ↦ (d i) ^ (-(1 / 2 : ℝ)))
    symmCond (DInvSqrt * hessianMat z x * DInvSqrt) (isSymm_scaledHessian z x) ≤
      symmCond (matExp (symmWithDiag z x)) (isSymm_matExp (isSymm_symmWithDiag z x)) := by
  intro d DInvSqrt
  let E := matExp (symmWithDiag z x)
  have hE : E.IsSymm := isSymm_matExp (isSymm_symmWithDiag z x)
  have hE_pd : E.PosDef := posDef_matExp (isSymm_symmWithDiag z x)
  have hmin_pos : 0 < symmMinEig E hE := symmMinEig_pos_of_posDef hE_pd
  have hmax_pos : 0 < symmMaxEig E hE := symmMaxEig_pos_of_posDef hE_pd
  have hlow_H : symmMinEig E hE • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ hessianMat z x :=
    (hessianMat_loewner_bounds z x).1
  have hcongr := isSymm_diagonal_congr (fun i ↦ (d i) ^ (-(1 / 2 : ℝ)))
    (isSymm_smul_one _) (isSymm_hessianMat z x) hlow_H
  have hdiag_inv :
      DInvSqrt * (symmMinEig E hE • (1 : Matrix (Fin n) (Fin n) ℝ)) * DInvSqrt =
        symmMinEig E hE • Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    ext i j
    simp only [DInvSqrt, Matrix.mul_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    split_ifs with hij
    · subst hij
      have hd_pos : 0 < d i := matExp_diag_pos (isSymm_symmWithDiag z x) i
      calc
        d i ^ (-(1 / 2 : ℝ)) * symmMinEig E hE * d i ^ (-(1 / 2 : ℝ)) =
            symmMinEig E hE * (d i ^ (-(1 / 2 : ℝ)) * d i ^ (-(1 / 2 : ℝ))) := by ring
        _ = symmMinEig E hE * (d i)⁻¹ := by rw [rpow_neg_half_mul_self hd_pos]
    · simp
  have hratio_le :
      (symmMinEig E hE / symmMaxEig E hE) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
        DInvSqrt * hessianMat z x * DInvSqrt := by
    refine le_trans ?_ hcongr
    rw [hdiag_inv, isSymm_le_iff_dotProduct_mulVec (isSymm_smul_one _)
      ((Matrix.isSymm_diagonal (fun i ↦ (d i)⁻¹)).smul _)]
    intro u
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal, Pi.smul_apply,
      smul_eq_mul, dotProduct]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hd_pos : 0 < d i := matExp_diag_pos (isSymm_symmWithDiag z x) i
    have hd_le : d i ≤ symmMaxEig E hE := by
      have hD_up := (hessianMat_loewner_bounds z x).2.2
      have hq := (isSymm_le_iff_dotProduct_mulVec (Matrix.isSymm_diagonal E.diag)
        (isSymm_smul_one _)).mp hD_up (Pi.single i 1)
      simpa [dotProduct, Matrix.mulVec_diagonal, Matrix.smul_mulVec, Pi.single_apply, d, E] using
        hq
    have hdiv_le : symmMinEig E hE / symmMaxEig E hE ≤ symmMinEig E hE * (d i)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hmin_pos.le hd_pos hd_le
    have hsq1 : u i * (symmMinEig E hE / symmMaxEig E hE * u i) =
        (symmMinEig E hE / symmMaxEig E hE) * (u i) ^ 2 := by ring
    have hsq2 : u i * (symmMinEig E hE * ((d i)⁻¹ * u i)) =
        (symmMinEig E hE * (d i)⁻¹) * (u i) ^ 2 := by ring
    rw [hsq1, hsq2]
    exact mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)
  have hmin_scaled :
      symmMinEig E hE / symmMaxEig E hE ≤
        symmMinEig (DInvSqrt * hessianMat z x * DInvSqrt) (isSymm_scaledHessian z x) :=
    symmMinEig_le_of_smul_one_le (isSymm_scaledHessian z x) hratio_le
  rw [symmCond_def, symmMaxEig_scaledHessian_eq_one z x, symmCond_def E hE]
  have hratio_pos : 0 < symmMinEig E hE / symmMaxEig E hE := div_pos hmin_pos hmax_pos
  calc
    1 / symmMinEig (DInvSqrt * hessianMat z x * DInvSqrt) (isSymm_scaledHessian z x) ≤
        1 / (symmMinEig E hE / symmMaxEig E hE) :=
      one_div_le_one_div_of_le hratio_pos hmin_scaled
    _ = symmMaxEig E hE / symmMinEig E hE := one_div_div _ _

/-! ### Specialization at the Solution and Fixed-Point Local Rate -/

/-- Specialization of Theorem 2 at a solution $x^{\ast}$ where
$\mathrm{diag}(e^{A[x^{\ast}; z]}) = \mathbf{1}$: $H^{\ast}\mathbf{1} = \mathbf{1}$,
$\lambda_{\max}(H^{\ast}) = 1$, and $\lambda_{\min}(H^{\ast}) \ge \lambda_{\min}(C)$. -/
theorem hessianMat_at_solution_spec {n : ℕ} [NeZero n]
    (z : Fin (strictLowerDim n) → ℝ) (xStar : Fin n → ℝ)
    (hdiag : ∀ i, (matExp (symmWithDiag z xStar)) i i = 1) :
    let C := matExp (symmWithDiag z xStar)
    let HStar := hessianMat z xStar
    let hC : C.IsSymm := isSymm_matExp (isSymm_symmWithDiag z xStar)
    let hHStar : HStar.IsSymm := isSymm_hessianMat z xStar
    HStar *ᵥ 1 = 1 ∧ symmMaxEig HStar hHStar = 1 ∧ symmMinEig C hC ≤ symmMinEig HStar hHStar := by
  intro C HStar hC hHStar
  have hdiag_eq : C.diag = 1 := by
    ext i
    exact hdiag i
  have hD_eq : Matrix.diagonal C.diag = 1 := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, hdiag_eq]
  have hH_mul : HStar *ᵥ 1 = 1 := by
    rw [hessianMat_mulVec_one, hdiag_eq]
  obtain ⟨hlow, hmid, _⟩ := hessianMat_loewner_bounds z xStar
  rw [hD_eq] at hmid
  refine ⟨hH_mul, ?_, symmMinEig_le_of_smul_one_le hHStar hlow⟩
  have hone_ne : (1 : Fin n → ℝ) ≠ 0 := by
    intro h0
    have : (1 : ℝ) = 0 := congrFun h0 0
    exact one_ne_zero this
  exact symmMaxEig_eq_of_le_smul_one_of_mulVec_eq hHStar (by simpa [one_smul] using hmid)
    hone_ne (by simpa [one_smul] using hH_mul)

/-- Fixed-point Jacobian bound at the solution $x^{\ast}$: $0 \preceq I - H^{\ast}$ and
$\lambda_{\max}(I - H^{\ast}) = 1 - \lambda_{\min}(H^{\ast}) \le 1 - \lambda_{\min}(C) < 1$. -/
theorem fixedPointJacobian_at_solution_bound {n : ℕ} [NeZero n]
    (z : Fin (strictLowerDim n) → ℝ) (xStar : Fin n → ℝ)
    (hdiag : ∀ i, (matExp (symmWithDiag z xStar)) i i = 1) :
    let C := matExp (symmWithDiag z xStar)
    let HStar := hessianMat z xStar
    let hC : C.IsSymm := isSymm_matExp (isSymm_symmWithDiag z xStar)
    let hHStar : HStar.IsSymm := isSymm_hessianMat z xStar
    let h1HStar : (1 - HStar).IsSymm := isSymm_one_sub hHStar
    0 ≤ 1 - HStar ∧
      symmMaxEig (1 - HStar) h1HStar = 1 - symmMinEig HStar hHStar ∧
      1 - symmMinEig HStar hHStar ≤ 1 - symmMinEig C hC ∧
      1 - symmMinEig C hC < 1 := by
  intro C HStar hC hHStar h1HStar
  have hD_eq : Matrix.diagonal C.diag = 1 := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, C, hdiag]
  have hH_le_one : HStar ≤ 1 := by
    have hmid := (hessianMat_loewner_bounds z xStar).2.1
    rwa [hD_eq] at hmid
  have hmin_le : symmMinEig C hC ≤ symmMinEig HStar hHStar :=
    (hessianMat_at_solution_spec z xStar hdiag).2.2
  have hC_pos : 0 < symmMinEig C hC :=
    symmMinEig_pos_of_posDef (posDef_matExp (isSymm_symmWithDiag z xStar))
  refine ⟨sub_nonneg.mpr hH_le_one, symmMaxEig_one_sub HStar hHStar h1HStar,
    sub_le_sub_left hmin_le 1, by linarith⟩

end Papers.arxiv_2609_19028
