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

public import Papers.arxiv_2606_13864.Basic

/-!
# Asymptotic Covariances, Triangle Dependence, and Plug-In Inference

This module formalizes the general fourth-moment and Pearson–Filon asymptotic covariance formulas
for sample correlation matrices, the asymptotic covariance and correlation matrices of the raw
correlation vector $\hat{\varrho}$ and the element-wise Fisher transformation $\hat{\phi}$, the
triangle dependence operator $B_\Delta$ and the first two local asymptotic expansions of Corollary
1 (`cor:secondorderorthogonality`) around $C = I_n$, and the inferential statistics of Section 5
(`sec:inference`) including standardized statistics, plug-in covariance Stein loss, and Wald tests
from `arXiv:2606.13864v1` (*The Generalized Fisher Transformation: Finite-Sample Properties and
Inference* by Ilya Archakov and Peter Reinhard Hansen).

## Main declarations

* `Papers.«arxiv-2606.13864».asymptoticCovCorrGeneral`,
  `Papers.«arxiv-2606.13864».asymptoticCovCorrGeneral_eq_corrJacobian_mul`: general iid
  fourth-moment asymptotic covariance matrix $V_C$ of $\sqrt{T}\,\mathrm{vec}(\hat{C} - C)$ and its
  delta-method factorization $V_C = P_C K_4 P_C'$ (Appendix B, lines 900–915).
* `Papers.«arxiv-2606.13864».pearsonFilonEntry`,
  `Papers.«arxiv-2606.13864».asymptoticCovCorr_apply`,
  `Papers.«arxiv-2606.13864».asymptoticCovCorr_zero_apply`: Pearson–Filon (1898) covariance formula
  under elliptical and Gaussian sampling (Appendix B, lines 916–923).
* `Papers.«arxiv-2606.13864».avarRho`, `Papers.«arxiv-2606.13864».fisherJacobianDiag`,
  `Papers.«arxiv-2606.13864».avarPhi`, `Papers.«arxiv-2606.13864».avarRho_apply_same`,
  `Papers.«arxiv-2606.13864».avarPhi_apply_same`,
  `Papers.«arxiv-2606.13864».covToCorr_avarPhi_eq_covToCorr_avarRho`: asymptotic covariance
  matrices $V_\varrho(C) = E_l V_C E_l'$ and $V_\phi(C) = D_\varrho E_l V_C E_l' D_\varrho$,
  marginal asymptotic variance $(1 + \kappa)(1 - C_{ij}^2)^2$ of $\hat{\varrho}_{ij}$, exact
  marginal variance stabilization $1 + \kappa$ (and $1$ for $\kappa = 0$) of $\hat{\phi}_{ij}$,
  and equality of asymptotic correlation matrices $R_\phi(C) = R_\varrho(C)$ (Section 3.2.1,
  lines 343–346; Appendix B, lines 925–930; Supplement Section S.3.2, line 1066).
* `Papers.«arxiv-2606.13864».triangleDepMatrix`,
  `Papers.«arxiv-2606.13864».triangleDepMatrix_apply_same`,
  `Papers.«arxiv-2606.13864».triangleDepMatrix_apply_shared_first`,
  `Papers.«arxiv-2606.13864».triangleDepMatrix_apply_chained`,
  `Papers.«arxiv-2606.13864».triangleDepMatrix_apply_shared_second`,
  `Papers.«arxiv-2606.13864».triangleDepMatrix_apply_disjoint`,
  `Papers.«arxiv-2606.13864».triangleDepMatrix_eq_elimMatrix_mul`,
  `Papers.«arxiv-2606.13864».triangleDepMatrix_ne_zero`: the $d \times d$ triangle dependence
  matrix $B_\Delta$, its three overlapping-index triangle configurations, operator representation,
  and non-vanishing for $n \ge 3$ (Section 4.2, lines 638–644).
* `Papers.«arxiv-2606.13864».l2_opNorm_avarRho_one_add_sub_le`,
  `Papers.«arxiv-2606.13864».l2_opNorm_avarPhi_one_add_sub_le`,
  `Papers.«arxiv-2606.13864».isBigO_avarRho_one_add_sub`,
  `Papers.«arxiv-2606.13864».isBigO_avarPhi_one_add_sub`: quantitative spectral-norm bounds and
  $O(\|\Delta\|_2^2)$ asymptotic expansions for $V_\varrho(I_n + \Delta)$ and
  $V_\phi(I_n + \Delta)$ around $C = I_n$ (Corollary 1,
  lines 646–656 and 862–875).
* `Papers.«arxiv-2606.13864».standardizedStat`, `Papers.«arxiv-2606.13864».zStatRho`,
  `Papers.«arxiv-2606.13864».zStatPhi`, `Papers.«arxiv-2606.13864».isWhiteningMatrix_posDefInvSqrt`,
  `Papers.«arxiv-2606.13864».steinLoss`, `Papers.«arxiv-2606.13864».steinLoss_self`,
  `Papers.«arxiv-2606.13864».steinLoss_nonneg`, `Papers.«arxiv-2606.13864».waldStat`,
  `Papers.«arxiv-2606.13864».waldStatRho`, `Papers.«arxiv-2606.13864».waldStatPhi`,
  `Papers.«arxiv-2606.13864».waldStat_eq_mahalanobis`: whitened statistics $Z_{\varrho,T}$ and
  $Z_{\phi,T}$, Stein loss nonnegativity, and Wald test statistics $W_{\varrho,T}$ and
  $W_{\phi,T}$ (Section 5, lines 663–718).

## Source correspondence

* `GFTfinitesample.tex` (`arXiv:2606.13864v1`):
  * Section 3.2.1 (lines 341–346): marginal asymptotic variances of $\hat{\varrho}$ and
    $\hat{\phi}$.
  * Section 4.2 (Corollary 1,
    lines 635–660) and Appendix A (lines 862–875): triangle matrix $B_\Delta$ and local expansions
    of $V_\varrho(I_n + \Delta)$ and $V_\phi(I_n + \Delta)$.
  * Section 5 (Eq. (3), Eq. (4), lines 663–718):
    standardized statistics, plug-in covariance Stein loss, and Wald tests.
  * Appendix B (lines 893–932): general fourth-moment and Pearson–Filon
    asymptotic covariance formulas for $V_C$, $V_\varrho(C)$, and $V_\phi(C)$.
  * Supplementary Material Section S.3.2 (line 1066): equality of asymptotic correlation matrices
    $R_\varrho(C) = R_\phi(C)$.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Filter Topology
open scoped Kronecker MatrixOrder RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_13864

/-! ### 1. Appendix B: General Fourth-Moment and Pearson–Filon Asymptotic Covariances
(`app:additional`, lines 893–932) -/

/-- General fourth-moment asymptotic covariance matrix $V_C$ of
$\sqrt{T}\,\mathrm{vec}(\hat{C} - C)$ under iid sampling with standardized fourth moments
$\kappa_{ijkl} = \mu_{ijkl} / \sqrt{\sigma_{ii}\sigma_{jj}\sigma_{kk}\sigma_{ll}}$.
In Mathlib's column-major `Matrix.vec` indexing, row `(j, i)` corresponds to entry $C_{ij}$ and
column `(l, k)` corresponds to entry $C_{kl}$. -/
@[expose]
def asymptoticCovCorrGeneral {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (κ₄ : Fin n → Fin n → Fin n → Fin n → ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun (j, i) (l, k) ↦
    κ₄ i j k l +
      (1 / 4 : ℝ) * C i j * C k l * (κ₄ i i k k + κ₄ j j k k + κ₄ i i l l + κ₄ j j l l) -
      (1 / 2 : ℝ) * C i j * (κ₄ i i k l + κ₄ j j k l) -
      (1 / 2 : ℝ) * C k l * (κ₄ i j k k + κ₄ i j l l)

theorem asymptoticCovCorrGeneral_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (κ₄ : Fin n → Fin n → Fin n → Fin n → ℝ) :
    asymptoticCovCorrGeneral C κ₄ =
      Matrix.of fun (j, i) (l, k) ↦
        κ₄ i j k l +
          (1 / 4 : ℝ) * C i j * C k l * (κ₄ i i k k + κ₄ j j k k + κ₄ i i l l + κ₄ j j l l) -
          (1 / 2 : ℝ) * C i j * (κ₄ i i k l + κ₄ j j k l) -
          (1 / 2 : ℝ) * C k l * (κ₄ i j k k + κ₄ i j l l) :=
  rfl

@[simp, grind =]
theorem asymptoticCovCorrGeneral_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (κ₄ : Fin n → Fin n → Fin n → Fin n → ℝ) (i j k l : Fin n) :
    asymptoticCovCorrGeneral C κ₄ (j, i) (l, k) =
      κ₄ i j k l +
        (1 / 4 : ℝ) * C i j * C k l * (κ₄ i i k k + κ₄ j j k k + κ₄ i i l l + κ₄ j j l l) -
        (1 / 2 : ℝ) * C i j * (κ₄ i i k l + κ₄ j j k l) -
        (1 / 2 : ℝ) * C k l * (κ₄ i j k k + κ₄ i j l l) :=
  rfl

/-- Entrywise formula for `((1 + commMatrix n) * (1 ⊗ₖ C) * diagSelectMatrix n) (j, i) (b, a)`. -/
private lemma add_commMatrix_mul_one_kronecker_mul_diagSelectMatrix_apply {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (j i b a : Fin n) :
    (((1 + commMatrix n) * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C) * diagSelectMatrix n)
        (j, i) (b, a)) =
      (if (b, a) = (j, j) then C i j else 0) + (if (b, a) = (i, i) then C j i else 0) := by
  rw [diagSelectMatrix_def, Matrix.mul_diagonal]
  have h1 :
      (((1 + commMatrix n) * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C)) (j, i) (b, a)) =
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C) (j, i) (b, a) +
          ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C) (i, j) (b, a) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
    congr 1
    rw [commMatrix_def, Matrix.kroneckerComm_mul]
    rfl
  rw [h1]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hba : b = a
  · subst hba
    simp only [↓reduceIte, mul_one, Prod.mk.injEq, and_self]
    by_cases hbj : j = b <;> by_cases hbi : i = b <;> simp [hbj, hbi, eq_comm]
  · have hne1 : (b, a) ≠ (j, j) := fun h ↦ hba (Prod.mk.inj h |>.1.trans (Prod.mk.inj h |>.2.symm))
    have hne2 : (b, a) ≠ (i, i) := fun h ↦ hba (Prod.mk.inj h |>.1.trans (Prod.mk.inj h |>.2.symm))
    simp [hba, hne1, hne2]

/-- Entrywise formula for left-multiplication by the correlation Jacobian $P_C$ when $C$ is
symmetric. -/
theorem corrJacobian_mul_apply {n : ℕ} {α : Type*} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.IsSymm) (M : Matrix (Fin n × Fin n) α ℝ) (i j : Fin n) (q : α) :
    (corrJacobian C * M) (j, i) q =
      M (j, i) q - (1 / 2 : ℝ) * C i j * (M (i, i) q + M (j, j) q) := by
  have hji : C j i = C i j := by simpa using congrFun (congrFun hC i) j
  rw [corrJacobian_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [Matrix.mul_apply]
  have hsum :
      ∑ r : Fin n × Fin n,
          (((1 + commMatrix n) * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C) * diagSelectMatrix n)
            (j, i) r) * M r q =
        ∑ r : Fin n × Fin n,
          ((if r = (j, j) then C i j * M r q else 0) +
            (if r = (i, i) then C i j * M r q else 0)) := by
    refine Finset.sum_congr rfl fun ⟨b, a⟩ _ ↦ ?_
    rw [add_commMatrix_mul_one_kronecker_mul_diagSelectMatrix_apply, hji]
    split_ifs <;> ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- Entrywise formula for right-multiplication by $P_C'$ when $C$ is symmetric. -/
theorem mul_corrJacobian_transpose_apply {n : ℕ} {α : Type*} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.IsSymm) (M : Matrix α (Fin n × Fin n) ℝ) (p : α) (k l : Fin n) :
    (M * (corrJacobian C)ᵀ) p (l, k) =
      M p (l, k) - (1 / 2 : ℝ) * C k l * (M p (k, k) + M p (l, l)) := by
  have h := corrJacobian_mul_apply hC Mᵀ k l p
  rw [← Matrix.transpose_apply (M * (corrJacobian C)ᵀ), Matrix.transpose_mul,
    Matrix.transpose_transpose]
  exact h

/-- **Delta-method factorization of the general fourth-moment asymptotic covariance matrix $V_C$**:
for any symmetric matrix $C$, the general fourth-moment entry formula for $V_C$ equals
$P_C K_4 P_C'$, where $[K_4]_{(j,i),(l,k)} = \kappa_{ijkl}$. -/
theorem asymptoticCovCorrGeneral_eq_corrJacobian_mul {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.IsSymm) (κ₄ : Fin n → Fin n → Fin n → Fin n → ℝ) :
    asymptoticCovCorrGeneral C κ₄ =
      corrJacobian C * (Matrix.of fun (j, i) (l, k) ↦ κ₄ i j k l) * (corrJacobian C)ᵀ := by
  ext ⟨j, i⟩ ⟨l, k⟩
  rw [mul_corrJacobian_transpose_apply hC, corrJacobian_mul_apply hC,
    corrJacobian_mul_apply hC, corrJacobian_mul_apply hC, asymptoticCovCorrGeneral_apply]
  simp only [Matrix.of_apply]
  ring

/-- **Pearson–Filon (1898) asymptotic covariance entry** for sample correlation matrices under
Gaussian (or unit-factor elliptical) sampling:
$$[V_C]_{ij,kl} = C_{ik}C_{jl} + C_{il}C_{jk}
  + \tfrac{1}{2}C_{ij}C_{kl}(C_{ik}^2 + C_{jk}^2 + C_{il}^2 + C_{jl}^2)
  - C_{ij}(C_{ik}C_{il} + C_{jk}C_{jl})
  - C_{kl}(C_{ik}C_{jk} + C_{il}C_{jl}).$$ -/
@[expose]
def pearsonFilonEntry {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) : ℝ :=
  C i k * C j l + C i l * C j k +
    (1 / 2 : ℝ) * C i j * C k l * (C i k ^ 2 + C j k ^ 2 + C i l ^ 2 + C j l ^ 2) -
    C i j * (C i k * C i l + C j k * C j l) -
    C k l * (C i k * C j k + C i l * C j l)

theorem pearsonFilonEntry_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) :
    pearsonFilonEntry C i j k l =
      C i k * C j l + C i l * C j k +
        (1 / 2 : ℝ) * C i j * C k l * (C i k ^ 2 + C j k ^ 2 + C i l ^ 2 + C j l ^ 2) -
        C i j * (C i k * C i l + C j k * C j l) -
        C k l * (C i k * C j k + C i l * C j l) :=
  rfl

/-- Entrywise formula for `(A ⊗ₖ B) * (1 + commMatrix n)`. -/
theorem kronecker_mul_one_add_commMatrix_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (j i l k : Fin n) :
    ((A ⊗ₖ B) * (1 + commMatrix n)) (j, i) (l, k) =
      A j l * B i k + A j k * B i l := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, commMatrix_def, Matrix.mul_kroneckerComm]
  simp [Matrix.submatrix_apply]

/-- Algebraic specialization of `asymptoticCovCorrGeneral` to the centered covariance tensor
$C_{ik}C_{jl} + C_{il}C_{jk}$. -/
private lemma asymptoticCovCorrGeneral_centered_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (i j k l : Fin n) :
    asymptoticCovCorrGeneral C (fun a b c d ↦ C a c * C b d + C a d * C b c) (j, i) (l, k) =
      pearsonFilonEntry C i j k l := by
  rw [asymptoticCovCorrGeneral_apply, pearsonFilonEntry_def]
  ring

/-- Specializing `asymptoticCovCorrGeneral` to the true Gaussian Isserlis fourth-moment tensor
$\kappa_{ijkl} = C_{ij}C_{kl} + C_{ik}C_{jl} + C_{il}C_{jk}$ (Appendix B,
`GFTfinitesample.tex:906–924`) for any standardized matrix $C$ ($C_{ii} = 1$) yields the
Pearson–Filon entry formula (as the $C_{ij}C_{kl}$ mean-product terms cancel via $C_{ii} = 1$). -/
theorem asymptoticCovCorrGeneral_gaussian_apply {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.IsStandardized) (i j k l : Fin n) :
    asymptoticCovCorrGeneral C
        (fun a b c d ↦ C a b * C c d + C a c * C b d + C a d * C b c) (j, i) (l, k) =
      pearsonFilonEntry C i j k l := by
  rw [asymptoticCovCorrGeneral_apply, pearsonFilonEntry_def,
    hC i, hC j, hC k, hC l]
  ring

/-- **Elliptical Pearson–Filon formula for $V_C$**: for any symmetric matrix $C$, the
$(j, i), (l, k)$ entry of $V_C = (1 + \kappa) P_C (C \otimes C)(I_{n^2} + K_n) P_C'$ equals
$(1 + \kappa)$ times the Pearson–Filon entry `pearsonFilonEntry C i j k l`. -/
theorem asymptoticCovCorr_apply {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm)
    (κ : ℝ) (i j k l : Fin n) :
    asymptoticCovCorr C κ (j, i) (l, k) = (1 + κ) * pearsonFilonEntry C i j k l := by
  have hK :
      (C ⊗ₖ C) * (1 + commMatrix n) =
        Matrix.of fun (j, i) (l, k) ↦ C i k * C j l + C i l * C j k := by
    ext ⟨j', i'⟩ ⟨l', k'⟩
    rw [kronecker_mul_one_add_commMatrix_apply, Matrix.of_apply]
    ring
  have hgen :=
    (asymptoticCovCorrGeneral_eq_corrJacobian_mul hC
      (fun a b c d ↦ C a c * C b d + C a d * C b c)).symm
  rw [asymptoticCovCorr_def,
    Matrix.mul_assoc (corrJacobian C) (C ⊗ₖ C) (1 + commMatrix n), hK, hgen,
    Matrix.smul_apply, smul_eq_mul, asymptoticCovCorrGeneral_centered_apply]

/-- **Gaussian Pearson–Filon formula for $V_C$ ($\kappa = 0$)**: for any symmetric matrix $C$,
`asymptoticCovCorr C 0 (j, i) (l, k) = pearsonFilonEntry C i j k l`. -/
theorem asymptoticCovCorr_zero_apply {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm)
    (i j k l : Fin n) :
    asymptoticCovCorr C 0 (j, i) (l, k) = pearsonFilonEntry C i j k l := by
  rw [asymptoticCovCorr_apply hC 0 i j k l, add_zero, one_mul]

/-- The $d \times d$ asymptotic covariance matrix $V_\varrho(C) = E_l V_C E_l'$ of the raw
correlation vector $\sqrt{T}(\hat{\varrho} - \varrho)$. -/
@[expose]
def avarRho {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ :=
  elimMatrix n * asymptoticCovCorr C κ * (elimMatrix n)ᵀ

theorem avarRho_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    avarRho C κ = elimMatrix n * asymptoticCovCorr C κ * (elimMatrix n)ᵀ :=
  rfl

/-- The $d \times d$ diagonal Jacobian matrix
$D_\varrho = \mathrm{diag}\bigl((1 - \varrho_1^2)^{-1}, \dots, (1 - \varrho_d^2)^{-1}\bigr)$
of the element-wise Fisher transformation $\phi(\varrho)$. -/
@[expose]
def fisherJacobianDiag {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ :=
  Matrix.diagonal fun p ↦ (1 - (rhoVec C p) ^ 2)⁻¹

theorem fisherJacobianDiag_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    fisherJacobianDiag C = Matrix.diagonal fun p ↦ (1 - (rhoVec C p) ^ 2)⁻¹ :=
  rfl

@[simp, grind =]
theorem fisherJacobianDiag_apply_same {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (p : StrictLowerTri n) :
    fisherJacobianDiag C p p = (1 - C p.1.1 p.1.2 ^ 2)⁻¹ := by
  simp [fisherJacobianDiag]

@[simp, grind =]
theorem fisherJacobianDiag_apply_of_ne {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {p q : StrictLowerTri n} (hpq : p ≠ q) :
    fisherJacobianDiag C p q = 0 := by
  simp [fisherJacobianDiag, hpq]

/-- The $d \times d$ asymptotic covariance matrix
$V_\phi(C) = D_\varrho E_l V_C E_l' D_\varrho = D_\varrho V_\varrho(C) D_\varrho$ of the
element-wise Fisher-transformed correlation vector $\sqrt{T}(\hat{\phi} - \phi)$. -/
@[expose]
def avarPhi {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ :=
  fisherJacobianDiag C * avarRho C κ * fisherJacobianDiag C

theorem avarPhi_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    avarPhi C κ = fisherJacobianDiag C * avarRho C κ * fisherJacobianDiag C :=
  rfl

/-- Two-sided compression by the elimination matrix $E_l$ extracts the $(p.1.2, p.1.1),
(q.1.2, q.1.1)$ entry of an $n^2 \times n^2$ matrix $M$. -/
@[simp, grind =]
theorem elimMatrix_mul_mul_transpose_apply {n : ℕ}
    (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (p q : StrictLowerTri n) :
    (elimMatrix n * M * (elimMatrix n)ᵀ) p q = M (p.1.2, p.1.1) (q.1.2, q.1.1) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (q.1.2, q.1.1)]
  · simp only [Matrix.transpose_apply, elimMatrix_apply, ↓reduceIte, mul_one]
    rw [Matrix.mul_apply, Finset.sum_eq_single (p.1.2, p.1.1)]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · intro r _ hr
    simp [Ne.symm hr]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Entrywise formula for $V_\varrho(C)$: when $C$ is symmetric, the $(p, q)$ entry of
`avarRho C κ` equals $(1 + \kappa)$ times the Pearson–Filon entry for pairs $p = (i, j)$ and
$q = (k, l)$. -/
theorem avarRho_apply {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm)
    (κ : ℝ) (p q : StrictLowerTri n) :
    avarRho C κ p q = (1 + κ) * pearsonFilonEntry C p.1.1 p.1.2 q.1.1 q.1.2 := by
  rw [avarRho_def, elimMatrix_mul_mul_transpose_apply, asymptoticCovCorr_apply hC]

/-- Entrywise formula for $V_\phi(C)$: the $(p, q)$ entry of `avarPhi C κ` rescales
`avarRho C κ p q` by $(1 - C_{p_1 p_2}^2)^{-1} (1 - C_{q_1 q_2}^2)^{-1}$. -/
theorem avarPhi_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) (p q : StrictLowerTri n) :
    avarPhi C κ p q =
      (1 - C p.1.1 p.1.2 ^ 2)⁻¹ * avarRho C κ p q * (1 - C q.1.1 q.1.2 ^ 2)⁻¹ := by
  simp [avarPhi_def, fisherJacobianDiag_def]

/-- When $C$ has unit diagonal and is symmetric, the diagonal Pearson–Filon entry for pair $(i, j)$
equals $(1 - C_{ij}^2)^2$. -/
theorem pearsonFilonEntry_same_of_isStandardized {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hCsym : C.IsSymm) (hCstd : C.IsStandardized) (i j : Fin n) :
    pearsonFilonEntry C i j i j = (1 - C i j ^ 2) ^ 2 := by
  have hji : C j i = C i j := by simpa using congrFun (congrFun hCsym i) j
  rw [pearsonFilonEntry_def, hCstd i, hCstd j, hji]
  ring

/-- **Marginal asymptotic variance of raw sample correlations**: for any correlation matrix $C$,
the $p$-th diagonal entry of $V_\varrho(C)$ equals $(1 + \kappa)(1 - C_{p_1 p_2}^2)^2$. -/
theorem avarRho_apply_same {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrelationMatrix C) (κ : ℝ) (p : StrictLowerTri n) :
    avarRho C κ p p = (1 + κ) * (1 - C p.1.1 p.1.2 ^ 2) ^ 2 := by
  rw [avarRho_apply hC.isSymm,
    pearsonFilonEntry_same_of_isStandardized hC.isSymm hC.isStandardized]

/-- Under Gaussian sampling ($\kappa = 0$), the marginal asymptotic variance of $\hat{\varrho}_p$ is
$(1 - C_{p_1 p_2}^2)^2$. -/
theorem avarRho_zero_apply_same {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrelationMatrix C) (p : StrictLowerTri n) :
    avarRho C 0 p p = (1 - C p.1.1 p.1.2 ^ 2) ^ 2 := by
  rw [avarRho_apply_same hC 0 p, add_zero, one_mul]

/-- **Exact marginal variance stabilization of Fisher's $z$-transformation**: for any correlation
matrix $C$, every diagonal entry of $V_\phi(C)$ equals $1 + \kappa$, independent of $C$. -/
theorem avarPhi_apply_same {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrelationMatrix C) (κ : ℝ) (p : StrictLowerTri n) :
    avarPhi C κ p p = 1 + κ := by
  have hpos : 0 < 1 - C p.1.1 p.1.2 ^ 2 := hC.one_sub_sq_vecl_pos p
  have hne : 1 - C p.1.1 p.1.2 ^ 2 ≠ 0 := hpos.ne'
  rw [avarPhi_apply, avarRho_apply_same hC]
  field_simp [hne]

/-- Under Gaussian sampling ($\kappa = 0$), Fisher's $z$-transformation stabilizes every marginal
asymptotic variance to unity: $[V_\phi(C)]_{p,p} = 1$. -/
theorem avarPhi_zero_apply_same {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrelationMatrix C) (p : StrictLowerTri n) :
    avarPhi C 0 p p = 1 := by
  rw [avarPhi_apply_same hC 0 p, add_zero]

/-- Positive diagonal congruence invariance of `Matrix.covToCorr` on any finite index type `ι`. -/
theorem covToCorr_diagonal_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    Matrix.covToCorr (Matrix.diagonal d * S * Matrix.diagonal d) = Matrix.covToCorr S := by
  ext i j
  simp only [Matrix.covToCorr_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hdi : Real.sqrt (d i * S i i * d i) = d i * Real.sqrt (S i i) := by
    rw [show d i * S i i * d i = d i ^ 2 * S i i by ring,
      Real.sqrt_mul (sq_nonneg (d i)), Real.sqrt_sq (hd i).le]
  have hdj : Real.sqrt (d j * S j j * d j) = d j * Real.sqrt (S j j) := by
    rw [show d j * S j j * d j = d j ^ 2 * S j j by ring,
      Real.sqrt_mul (sq_nonneg (d j)), Real.sqrt_sq (hd j).le]
  rw [hdi, hdj]
  have hdi0 : d i ≠ 0 := (hd i).ne'
  have hdj0 : d j ≠ 0 := (hd j).ne'
  field_simp [hdi0, hdj0]

/-- **Equality of asymptotic correlation matrices $R_\phi(C) = R_\varrho(C)$**:
because $\phi$ is an element-wise transformation of $\varrho$ with strictly positive diagonal
Jacobian $D_\varrho$, the asymptotic correlation matrices of $\hat{\phi}$ and $\hat{\varrho}$ are
identical. -/
theorem covToCorr_avarPhi_eq_covToCorr_avarRho {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrelationMatrix C) (κ : ℝ) :
    Matrix.covToCorr (avarPhi C κ) = Matrix.covToCorr (avarRho C κ) := by
  rw [avarPhi_def, fisherJacobianDiag_def]
  exact covToCorr_diagonal_mul_diagonal (avarRho C κ) fun p ↦
    inv_pos.mpr (hC.one_sub_sq_vecl_pos p)

/-! ### 2. Section 4.2: Triangle Dependence Matrix $B_\Delta$ and Corollary 1 Expansions for
$V_\varrho$ and $V_\phi$ (Section 4.2, Corollary 1,
lines 635–660 and 862–875) -/

/-- The $d \times d$ triangle dependence matrix $B_\Delta$ capturing first-order off-diagonal
asymptotic covariances among overlapping correlation pairs around $C = I_n$. -/
@[expose]
def triangleDepMatrix {n : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ :=
  Matrix.of fun p q ↦
    (if p.1.1 = q.1.1 then Δ p.1.2 q.1.2 else 0) +
    (if p.1.2 = q.1.2 then Δ p.1.1 q.1.1 else 0) +
    (if p.1.1 = q.1.2 then Δ p.1.2 q.1.1 else 0) +
    (if p.1.2 = q.1.1 then Δ p.1.1 q.1.2 else 0)

theorem triangleDepMatrix_def {n : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ) :
    triangleDepMatrix Δ =
      Matrix.of fun p q ↦
        (if p.1.1 = q.1.1 then Δ p.1.2 q.1.2 else 0) +
        (if p.1.2 = q.1.2 then Δ p.1.1 q.1.1 else 0) +
        (if p.1.1 = q.1.2 then Δ p.1.2 q.1.1 else 0) +
        (if p.1.2 = q.1.1 then Δ p.1.1 q.1.2 else 0) :=
  rfl

@[simp, grind =]
theorem triangleDepMatrix_apply {n : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ)
    (p q : StrictLowerTri n) :
    triangleDepMatrix Δ p q =
      (if p.1.1 = q.1.1 then Δ p.1.2 q.1.2 else 0) +
      (if p.1.2 = q.1.2 then Δ p.1.1 q.1.1 else 0) +
      (if p.1.1 = q.1.2 then Δ p.1.2 q.1.1 else 0) +
      (if p.1.2 = q.1.1 then Δ p.1.1 q.1.2 else 0) :=
  rfl

@[simp, grind =]
theorem triangleDepMatrix_zero (n : ℕ) :
    triangleDepMatrix (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext p q
  simp [triangleDepMatrix]

/-- For a zero-diagonal matrix $\Delta$, the triangle dependence matrix $B_\Delta$ has zero
diagonal. -/
theorem triangleDepMatrix_apply_same {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔdiag : ∀ i, Δ i i = 0) (p : StrictLowerTri n) :
    triangleDepMatrix Δ p p = 0 := by
  have h12 : p.1.1 ≠ p.1.2 := p.row_ne_col
  have h21 : p.1.2 ≠ p.1.1 := p.col_ne_row
  simp [triangleDepMatrix, hΔdiag, h12, h21]

/-- First triangle configuration: for overlapping pairs $(i, j)$ and $(i, k)$ sharing their first
(row) index $i$ with $j \ne k$, $[B_\Delta]_{(ij),(ik)} = \Delta_{jk}$. -/
theorem triangleDepMatrix_apply_shared_first {n : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ)
    {i j k : Fin n} (hij : j < i) (hik : k < i) (hjk : j ≠ k) :
    triangleDepMatrix Δ ⟨(i, j), hij⟩ ⟨(i, k), hik⟩ = Δ j k := by
  have hik_ne : i ≠ k := ne_of_gt hik
  have hji_ne : j ≠ i := ne_of_lt hij
  simp [triangleDepMatrix, hjk, hik_ne, hji_ne]

/-- Second triangle configuration: for chained pairs $(i, j)$ and $(j, k)$ with $k < j < i$,
$[B_\Delta]_{(ij),(jk)} = \Delta_{ik}$. -/
theorem triangleDepMatrix_apply_chained {n : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ)
    {i j k : Fin n} (hij : j < i) (hjk : k < j) :
    triangleDepMatrix Δ ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ = Δ i k := by
  have hij_ne : i ≠ j := ne_of_gt hij
  have hjk_ne : j ≠ k := ne_of_gt hjk
  have hik_ne : i ≠ k := ne_of_gt (lt_trans hjk hij)
  simp [triangleDepMatrix, hij_ne, hjk_ne, hik_ne]

/-- Third triangle configuration: for overlapping pairs $(i, k)$ and $(j, k)$ sharing their second
(column) index $k$ with $i \ne j$, $[B_\Delta]_{(ik),(jk)} = \Delta_{ij}$. -/
theorem triangleDepMatrix_apply_shared_second {n : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ)
    {i j k : Fin n} (hik : k < i) (hjk : k < j) (hij : i ≠ j) :
    triangleDepMatrix Δ ⟨(i, k), hik⟩ ⟨(j, k), hjk⟩ = Δ i j := by
  have hik_ne : i ≠ k := ne_of_gt hik
  have hkj_ne : k ≠ j := ne_of_lt hjk
  simp [triangleDepMatrix, hij, hik_ne, hkj_ne]

/-- For disjoint index pairs $\{p_1, p_2\} \cap \{q_1, q_2\} = \emptyset$, the entry
$[B_\Delta]_{p,q}$ vanishes. -/
theorem triangleDepMatrix_apply_disjoint {n : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ)
    {p q : StrictLowerTri n} (h11 : p.1.1 ≠ q.1.1) (h22 : p.1.2 ≠ q.1.2)
    (h12 : p.1.1 ≠ q.1.2) (h21 : p.1.2 ≠ q.1.1) :
    triangleDepMatrix Δ p q = 0 := by
  simp [triangleDepMatrix, h11, h22, h12, h21]

/-- When $\Delta$ is symmetric, the triangle dependence matrix $B_\Delta$ is symmetric. -/
theorem isSymm_triangleDepMatrix {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℝ} (hΔ : Δ.IsSymm) :
    (triangleDepMatrix Δ).IsSymm := by
  ext p q
  have hsym (a b : Fin n) : Δ a b = Δ b a := by simpa using congrFun (congrFun hΔ b) a
  simp only [Matrix.transpose_apply, triangleDepMatrix_apply]
  rw [hsym q.1.2 p.1.2, hsym q.1.1 p.1.1, hsym q.1.2 p.1.1, hsym q.1.1 p.1.2]
  simp only [eq_comm]
  ring

/-- Operator representation of the triangle dependence matrix:
$B_\Delta = E_l (\Delta \otimes I_n + I_n \otimes \Delta)(I_{n^2} + K_n) E_l'$. -/
theorem triangleDepMatrix_eq_elimMatrix_mul {n : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ) :
    triangleDepMatrix Δ =
      elimMatrix n *
        (Δ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) + (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Δ) *
        (1 + commMatrix n) * (elimMatrix n)ᵀ := by
  ext p q
  rw [Matrix.mul_assoc (elimMatrix n), elimMatrix_mul_mul_transpose_apply, Matrix.add_mul,
    Matrix.add_apply, kronecker_mul_one_add_commMatrix_apply,
    kronecker_mul_one_add_commMatrix_apply, triangleDepMatrix_apply]
  simp only [Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul]
  ring

/-- For $n \ge 3$, every nonzero symmetric zero-diagonal perturbation $\Delta \ne 0$ induces a
nonzero triangle dependence matrix $B_\Delta \ne 0$. -/
theorem triangleDepMatrix_ne_zero {n : ℕ} (hn : 3 ≤ n) {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔsym : Δ.IsSymm) (hΔdiag : ∀ i, Δ i i = 0) (hΔne : Δ ≠ 0) :
    triangleDepMatrix Δ ≠ 0 := by
  intro hB0
  apply hΔne
  ext a b
  rw [Matrix.zero_apply]
  by_cases hab : a = b
  · subst hab
    exact hΔdiag a
  · have hsym (x y : Fin n) : Δ x y = Δ y x := by simpa using congrFun (congrFun hΔsym y) x
    wlog hba : b < a generalizing a b
    · have hab_lt : a < b := lt_of_le_of_ne (not_lt.mp hba) hab
      rw [hsym a b]
      exact this b a (Ne.symm hab) hab_lt
    · have hc_exists : ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
        let i0 : Fin n := ⟨0, by omega⟩
        let i1 : Fin n := ⟨1, by omega⟩
        let i2 : Fin n := ⟨2, by omega⟩
        by_cases h0 : i0 ≠ a ∧ i0 ≠ b
        · exact ⟨i0, h0⟩
        · by_cases h1 : i1 ≠ a ∧ i1 ≠ b
          · exact ⟨i1, h1⟩
          · refine ⟨i2, ?_⟩
            have hba_val : (b : ℕ) < (a : ℕ) := hba
            simp only [ne_eq, Fin.ext_iff, not_and_or, not_not, i0, i1, i2] at h0 h1 ⊢
            omega
      obtain ⟨c, hca, hcb⟩ := hc_exists
      rcases lt_trichotomy c b with hcb_lt | rfl | hbc_lt
      · have hca_lt : c < a := lt_trans hcb_lt hba
        have h := congrFun (congrFun hB0 ⟨(a, c), hca_lt⟩) ⟨(b, c), hcb_lt⟩
        rw [triangleDepMatrix_apply_shared_second Δ hca_lt hcb_lt (ne_of_gt hba),
          Matrix.zero_apply] at h
        exact h
      · exact False.elim (hcb rfl)
      · rcases lt_trichotomy c a with hca_lt | rfl | hac_lt
        · have h := congrFun (congrFun hB0 ⟨(a, c), hca_lt⟩) ⟨(c, b), hbc_lt⟩
          rw [triangleDepMatrix_apply_chained Δ hca_lt hbc_lt, Matrix.zero_apply] at h
          exact h
        · exact False.elim (hca rfl)
        · have hbc_lt' : b < c := lt_trans hba hac_lt
          have h := congrFun (congrFun hB0 ⟨(c, a), hac_lt⟩) ⟨(c, b), hbc_lt'⟩
          rw [triangleDepMatrix_apply_shared_first Δ hac_lt hbc_lt' (ne_of_gt hba),
            Matrix.zero_apply] at h
          exact h

/-- For strictly lower-triangular pairs $p = (i, j)$ and $q = (k, l)$, the leading two terms of
the Pearson–Filon entry at $C = I_n + \Delta$ decompose exactly into the identity, the triangle
dependence matrix $B_\Delta$, and a quadratic remainder $\Delta_{ik}\Delta_{jl} +
\Delta_{il}\Delta_{jk}$. -/
theorem one_add_mul_one_add_eq_one_add_triangleDepMatrix {n : ℕ}
    (Δ : Matrix (Fin n) (Fin n) ℝ) (p q : StrictLowerTri n) :
    (1 + Δ) p.1.1 q.1.1 * (1 + Δ) p.1.2 q.1.2 +
        (1 + Δ) p.1.1 q.1.2 * (1 + Δ) p.1.2 q.1.1 =
      (1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ) p q +
        triangleDepMatrix Δ p q +
        (Δ p.1.1 q.1.1 * Δ p.1.2 q.1.2 + Δ p.1.1 q.1.2 * Δ p.1.2 q.1.1) := by
  have h1 :
      (if p.1.1 = q.1.1 then (1 : ℝ) else 0) * (if p.1.2 = q.1.2 then 1 else 0) =
        (1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ) p q := by
    rw [Matrix.one_apply]
    by_cases ha : p.1.1 = q.1.1 <;> by_cases hb : p.1.2 = q.1.2
    · have hpq : p = q := Subtype.ext (Prod.ext ha hb)
      simp [hpq]
    · have hpq : p ≠ q := fun h ↦ hb (congrArg (fun x : StrictLowerTri n ↦ x.1.2) h)
      simp [hb, hpq]
    · have hpq : p ≠ q := fun h ↦ ha (congrArg (fun x : StrictLowerTri n ↦ x.1.1) h)
      simp [ha, hpq]
    · have hpq : p ≠ q := fun h ↦ ha (congrArg (fun x : StrictLowerTri n ↦ x.1.1) h)
      simp [ha, hpq]
  have h2 :
      (if p.1.1 = q.1.2 then (1 : ℝ) else 0) * (if p.1.2 = q.1.1 then 1 else 0) = 0 := by
    by_cases ha : p.1.1 = q.1.2 <;> by_cases hb : p.1.2 = q.1.1
    · exfalso
      have hp := p.2
      have hq := q.2
      omega
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  simp only [Matrix.add_apply, Matrix.one_apply, triangleDepMatrix_apply]
  have hcalc :
      ((if p.1.1 = q.1.1 then (1 : ℝ) else 0) + Δ p.1.1 q.1.1) *
          ((if p.1.2 = q.1.2 then 1 else 0) + Δ p.1.2 q.1.2) +
        ((if p.1.1 = q.1.2 then 1 else 0) + Δ p.1.1 q.1.2) *
          ((if p.1.2 = q.1.1 then 1 else 0) + Δ p.1.2 q.1.1) =
        (if p.1.1 = q.1.1 then (1 : ℝ) else 0) * (if p.1.2 = q.1.2 then 1 else 0) +
          (if p.1.1 = q.1.2 then (1 : ℝ) else 0) * (if p.1.2 = q.1.1 then 1 else 0) +
          ((if p.1.2 = q.1.2 then (1 : ℝ) else 0) * Δ p.1.1 q.1.1 +
            (if p.1.1 = q.1.1 then (1 : ℝ) else 0) * Δ p.1.2 q.1.2 +
            (if p.1.2 = q.1.1 then (1 : ℝ) else 0) * Δ p.1.1 q.1.2 +
            (if p.1.1 = q.1.2 then (1 : ℝ) else 0) * Δ p.1.2 q.1.1) +
          (Δ p.1.1 q.1.1 * Δ p.1.2 q.1.2 + Δ p.1.1 q.1.2 * Δ p.1.2 q.1.1) := by
    ring
  rw [hcalc, h1, h2, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul]
  ring

/-- At the identity correlation matrix $C = I_n$, $V_\varrho(I_n) = (1 + \kappa) I_d$. -/
@[simp, grind =]
theorem avarRho_one (n : ℕ) (κ : ℝ) :
    avarRho (1 : Matrix (Fin n) (Fin n) ℝ) κ = (1 + κ) • 1 := by
  ext p q
  have h1 := one_add_mul_one_add_eq_one_add_triangleDepMatrix (0 : Matrix (Fin n) (Fin n) ℝ) p q
  simp only [add_zero, triangleDepMatrix_zero, Matrix.zero_apply, mul_zero] at h1
  rw [avarRho_apply Matrix.isSymm_one, pearsonFilonEntry_def,
    Matrix.one_apply_ne (ne_of_gt p.2), Matrix.one_apply_ne (ne_of_gt q.2), h1,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- At the identity correlation matrix $C = I_n$, the Fisher Jacobian is the identity:
$D_\varrho(I_n) = I_d$. -/
@[simp, grind =]
theorem fisherJacobianDiag_one (n : ℕ) :
    fisherJacobianDiag (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rw [fisherJacobianDiag_def]
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp [Matrix.one_apply_ne (ne_of_gt p.2)]
  · simp [hpq]

/-- At the identity correlation matrix $C = I_n$, $V_\phi(I_n) = (1 + \kappa) I_d$. -/
@[simp, grind =]
theorem avarPhi_one (n : ℕ) (κ : ℝ) :
    avarPhi (1 : Matrix (Fin n) (Fin n) ℝ) κ = (1 + κ) • 1 := by
  rw [avarPhi_def, fisherJacobianDiag_one, avarRho_one, Matrix.one_mul, Matrix.mul_one]

/-- Each standard matrix unit `Matrix.single p q 1` has Euclidean operator norm at most $1$. -/
private lemma l2_opNorm_single_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι) :
    ‖Matrix.single p q (1 : ℝ)‖ ≤ 1 := by
  set E : Matrix ι ι ℝ := Matrix.single p q 1
  have hEE : Eᴴ * E = Matrix.diagonal (Pi.single q (1 : ℝ)) := by
    dsimp [E]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_single,
      Matrix.single_mul_single_same, mul_one, Matrix.diagonal_single]
  have hsq : ‖E‖ ^ 2 ≤ 1 := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hEE, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun r ↦ by
      by_cases hr : r = q <;> simp [hr]
  nlinarith [norm_nonneg E]

/-- If every entry of $M \in \mathbb{R}^{\iota \times \iota}$ is bounded in absolute value by
$B \ge 0$, then $\|M\|_2 \le |\iota|^2 B$. -/
private lemma l2_opNorm_le_card_sq_mul_of_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {B : ℝ} (hB : 0 ≤ B) (hM : ∀ p q, |M p q| ≤ B) :
    ‖M‖ ≤ (Fintype.card ι : ℝ) ^ 2 * B := by
  have hdecomp : M = ∑ p : ι, ∑ q : ι, M p q • Matrix.single p q (1 : ℝ) := by
    ext p q
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [hdecomp]
  calc ‖∑ p : ι, ∑ q : ι, M p q • Matrix.single p q (1 : ℝ)‖
    _ ≤ ∑ p : ι, ‖∑ q : ι, M p q • Matrix.single p q (1 : ℝ)‖ := norm_sum_le _ _
    _ ≤ ∑ p : ι, ∑ q : ι, ‖M p q • Matrix.single p q (1 : ℝ)‖ :=
      Finset.sum_le_sum fun p _ ↦ norm_sum_le _ _
    _ ≤ ∑ _p : ι, ∑ _q : ι, B := by
      refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      calc |M p q| * ‖Matrix.single p q (1 : ℝ)‖
        _ ≤ B * 1 := mul_le_mul (hM p q) (l2_opNorm_single_one_le p q) (norm_nonneg _) hB
        _ = B := mul_one B
    _ = (Fintype.card ι : ℝ) ^ 2 * B := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- For $\|\Delta\|_2 \le 1$, every entry of $I_n + \Delta$ has absolute value at most $2$. -/
private lemma abs_one_add_apply_le_two {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : ‖Δ‖ ≤ 1) (a b : Fin n) :
    |(1 + Δ) a b| ≤ 2 := by
  rw [Matrix.add_apply]
  have h1 : |(1 : Matrix (Fin n) (Fin n) ℝ) a b| ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  have h2 : |Δ a b| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (Matrix.norm_apply_le_l2_opNorm Δ a b).trans hΔ
  linarith [abs_add_le ((1 : Matrix (Fin n) (Fin n) ℝ) a b) (Δ a b)]

/-- For $k \ne l$ and $\|\Delta\|_2 \le 1$, at least one of $(a, k)$ or $(a, l)$ is off-diagonal,
so $|(I_n + \Delta)_{ak} (I_n + \Delta)_{al}| \le 2 \|\Delta\|_2$. -/
private lemma abs_one_add_mul_one_add_right_le {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : ‖Δ‖ ≤ 1) (a : Fin n) {k l : Fin n} (hkl : k ≠ l) :
    |(1 + Δ) a k * (1 + Δ) a l| ≤ 2 * ‖Δ‖ := by
  rw [abs_mul]
  by_cases hak : a = k
  · have hal : a ≠ l := hak ▸ hkl
    have h1 : |(1 + Δ) a l| ≤ ‖Δ‖ := by
      rw [Matrix.add_apply, Matrix.one_apply_ne hal, zero_add]
      simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm Δ a l
    exact (mul_le_mul (abs_one_add_apply_le_two hΔ a k) h1 (abs_nonneg _) zero_le_two)
  · have h1 : |(1 + Δ) a k| ≤ ‖Δ‖ := by
      rw [Matrix.add_apply, Matrix.one_apply_ne hak, zero_add]
      simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm Δ a k
    calc |(1 + Δ) a k| * |(1 + Δ) a l|
      _ ≤ ‖Δ‖ * 2 := mul_le_mul h1 (abs_one_add_apply_le_two hΔ a l) (abs_nonneg _) (norm_nonneg _)
      _ = 2 * ‖Δ‖ := mul_comm _ _

/-- For $i \ne j$ and $\|\Delta\|_2 \le 1$, at least one of $(i, b)$ or $(j, b)$ is off-diagonal,
so $|(I_n + \Delta)_{ib} (I_n + \Delta)_{jb}| \le 2 \|\Delta\|_2$. -/
private lemma abs_one_add_mul_one_add_left_le {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : ‖Δ‖ ≤ 1) {i j : Fin n} (hij : i ≠ j) (b : Fin n) :
    |(1 + Δ) i b * (1 + Δ) j b| ≤ 2 * ‖Δ‖ := by
  rw [abs_mul]
  by_cases hib : i = b
  · have hjb : j ≠ b := fun h ↦ hij (hib.trans h.symm)
    have h1 : |(1 + Δ) j b| ≤ ‖Δ‖ := by
      rw [Matrix.add_apply, Matrix.one_apply_ne hjb, zero_add]
      simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm Δ j b
    exact (mul_le_mul (abs_one_add_apply_le_two hΔ i b) h1 (abs_nonneg _) zero_le_two)
  · have h1 : |(1 + Δ) i b| ≤ ‖Δ‖ := by
      rw [Matrix.add_apply, Matrix.one_apply_ne hib, zero_add]
      simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm Δ i b
    calc |(1 + Δ) i b| * |(1 + Δ) j b|
      _ ≤ ‖Δ‖ * 2 := mul_le_mul h1 (abs_one_add_apply_le_two hΔ j b) (abs_nonneg _) (norm_nonneg _)
      _ = 2 * ‖Δ‖ := mul_comm _ _

/-- Entrywise quadratic remainder bound for the Pearson–Filon entry at $C = I_n + \Delta$:
whenever $\|\Delta\|_2 \le 1$, every entry $(p, q) \in \mathrm{StrictLowerTri}(n)^2$ satisfies
$\bigl|\mathrm{pearsonFilonEntry}(I_n + \Delta, p, q) - [I_d + B_\Delta]_{p,q}\bigr| \le
18 \|\Delta\|_2^2$. -/
theorem abs_pearsonFilonEntry_one_add_sub_le {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : ‖Δ‖ ≤ 1) (p q : StrictLowerTri n) :
    |pearsonFilonEntry (1 + Δ) p.1.1 p.1.2 q.1.1 q.1.2 -
        ((1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ) p q +
          triangleDepMatrix Δ p q)| ≤
      18 * ‖Δ‖ ^ 2 := by
  set i := p.1.1
  set j := p.1.2
  set k := q.1.1
  set l := q.1.2
  have hij : i ≠ j := p.row_ne_col
  have hkl : k ≠ l := q.row_ne_col
  have hCij : |(1 + Δ) i j| ≤ ‖Δ‖ := by
    rw [Matrix.add_apply, Matrix.one_apply_ne hij, zero_add]
    simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm Δ i j
  have hCkl : |(1 + Δ) k l| ≤ ‖Δ‖ := by
    rw [Matrix.add_apply, Matrix.one_apply_ne hkl, zero_add]
    simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm Δ k l
  have hΔik : |Δ i k| ≤ ‖Δ‖ := by
    simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm Δ i k
  have hΔjl : |Δ j l| ≤ ‖Δ‖ := by
    simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm Δ j l
  have hΔil : |Δ i l| ≤ ‖Δ‖ := by
    simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm Δ i l
  have hΔjk : |Δ j k| ≤ ‖Δ‖ := by
    simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm Δ j k
  have hsq (a b : Fin n) : (1 + Δ) a b ^ 2 ≤ 4 := by
    rw [← sq_abs]
    nlinarith [abs_one_add_apply_le_two hΔ a b, abs_nonneg ((1 + Δ) a b)]
  have hsum_sq :
      |(1 + Δ) i k ^ 2 + (1 + Δ) j k ^ 2 + (1 + Δ) i l ^ 2 + (1 + Δ) j l ^ 2| ≤ 16 := by
    rw [abs_of_nonneg (by positivity)]
    linarith [hsq i k, hsq j k, hsq i l, hsq j l]
  have hterm1 : |Δ i k * Δ j l + Δ i l * Δ j k| ≤ 2 * ‖Δ‖ ^ 2 := by
    have h1 : |Δ i k * Δ j l| ≤ ‖Δ‖ ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul hΔik hΔjl (abs_nonneg _) (norm_nonneg _)
    have h2 : |Δ i l * Δ j k| ≤ ‖Δ‖ ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul hΔil hΔjk (abs_nonneg _) (norm_nonneg _)
    linarith [abs_add_le (Δ i k * Δ j l) (Δ i l * Δ j k)]
  have hterm2 :
      |(1 / 2 : ℝ) * (1 + Δ) i j * (1 + Δ) k l *
          ((1 + Δ) i k ^ 2 + (1 + Δ) j k ^ 2 + (1 + Δ) i l ^ 2 + (1 + Δ) j l ^ 2)| ≤
        8 * ‖Δ‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hprod : |(1 + Δ) i j| * |(1 + Δ) k l| ≤ ‖Δ‖ ^ 2 := by
      rw [sq]
      exact mul_le_mul hCij hCkl (abs_nonneg _) (norm_nonneg _)
    nlinarith [mul_le_mul hprod hsum_sq (abs_nonneg _) (sq_nonneg ‖Δ‖)]
  have hterm3 :
      |(1 + Δ) i j * ((1 + Δ) i k * (1 + Δ) i l + (1 + Δ) j k * (1 + Δ) j l)| ≤
        4 * ‖Δ‖ ^ 2 := by
    rw [abs_mul]
    have hsum : |(1 + Δ) i k * (1 + Δ) i l + (1 + Δ) j k * (1 + Δ) j l| ≤ 4 * ‖Δ‖ := by
      linarith [abs_add_le ((1 + Δ) i k * (1 + Δ) i l) ((1 + Δ) j k * (1 + Δ) j l),
        abs_one_add_mul_one_add_right_le hΔ i hkl,
        abs_one_add_mul_one_add_right_le hΔ j hkl]
    nlinarith [mul_le_mul hCij hsum (abs_nonneg _) (norm_nonneg Δ)]
  have hterm4 :
      |(1 + Δ) k l * ((1 + Δ) i k * (1 + Δ) j k + (1 + Δ) i l * (1 + Δ) j l)| ≤
        4 * ‖Δ‖ ^ 2 := by
    rw [abs_mul]
    have hsum : |(1 + Δ) i k * (1 + Δ) j k + (1 + Δ) i l * (1 + Δ) j l| ≤ 4 * ‖Δ‖ := by
      linarith [abs_add_le ((1 + Δ) i k * (1 + Δ) j k) ((1 + Δ) i l * (1 + Δ) j l),
        abs_one_add_mul_one_add_left_le hΔ hij k,
        abs_one_add_mul_one_add_left_le hΔ hij l]
    nlinarith [mul_le_mul hCkl hsum (abs_nonneg _) (norm_nonneg Δ)]
  have hdecomp :
      pearsonFilonEntry (1 + Δ) i j k l -
          ((1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ) p q +
            triangleDepMatrix Δ p q) =
        ((Δ i k * Δ j l + Δ i l * Δ j k) +
          (1 / 2 : ℝ) * (1 + Δ) i j * (1 + Δ) k l *
            ((1 + Δ) i k ^ 2 + (1 + Δ) j k ^ 2 + (1 + Δ) i l ^ 2 + (1 + Δ) j l ^ 2)) -
          ((1 + Δ) i j * ((1 + Δ) i k * (1 + Δ) i l + (1 + Δ) j k * (1 + Δ) j l) +
            (1 + Δ) k l * ((1 + Δ) i k * (1 + Δ) j k + (1 + Δ) i l * (1 + Δ) j l)) := by
    rw [pearsonFilonEntry_def, one_add_mul_one_add_eq_one_add_triangleDepMatrix Δ p q]
    ring
  rw [hdecomp]
  have habs1 := abs_sub ((Δ i k * Δ j l + Δ i l * Δ j k) +
    (1 / 2 : ℝ) * (1 + Δ) i j * (1 + Δ) k l *
      ((1 + Δ) i k ^ 2 + (1 + Δ) j k ^ 2 + (1 + Δ) i l ^ 2 + (1 + Δ) j l ^ 2))
    ((1 + Δ) i j * ((1 + Δ) i k * (1 + Δ) i l + (1 + Δ) j k * (1 + Δ) j l) +
      (1 + Δ) k l * ((1 + Δ) i k * (1 + Δ) j k + (1 + Δ) i l * (1 + Δ) j l))
  have habs2 := abs_add_le (Δ i k * Δ j l + Δ i l * Δ j k)
    ((1 / 2 : ℝ) * (1 + Δ) i j * (1 + Δ) k l *
      ((1 + Δ) i k ^ 2 + (1 + Δ) j k ^ 2 + (1 + Δ) i l ^ 2 + (1 + Δ) j l ^ 2))
  have habs3 := abs_add_le
    ((1 + Δ) i j * ((1 + Δ) i k * (1 + Δ) i l + (1 + Δ) j k * (1 + Δ) j l))
    ((1 + Δ) k l * ((1 + Δ) i k * (1 + Δ) j k + (1 + Δ) i l * (1 + Δ) j l))
  linarith

/-- **Quantitative spectral-norm expansion for $V_\varrho(I_n + \Delta)$**:
for any symmetric perturbation $\Delta$ with $\|\Delta\|_2 \le 1$,
$\bigl\|V_\varrho(I_n + \Delta) - (1 + \kappa)(I_d + B_\Delta)\bigr\|_2 \le
18 d^2 |1 + \kappa| \|\Delta\|_2^2$. -/
theorem l2_opNorm_avarRho_one_add_sub_le {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔsym : Δ.IsSymm) (hΔ : ‖Δ‖ ≤ 1) (κ : ℝ) :
    ‖avarRho (1 + Δ) κ - (1 + κ) • (1 + triangleDepMatrix Δ)‖ ≤
      18 * (Fintype.card (StrictLowerTri n) : ℝ) ^ 2 * |1 + κ| * ‖Δ‖ ^ 2 := by
  have h1Δ : (1 + Δ).IsSymm := Matrix.isSymm_one.add hΔsym
  have hB : 0 ≤ 18 * |1 + κ| * ‖Δ‖ ^ 2 := by positivity
  have hle := l2_opNorm_le_card_sq_mul_of_abs_le
    (avarRho (1 + Δ) κ - (1 + κ) • (1 + triangleDepMatrix Δ)) hB fun p q ↦ by
      rw [Matrix.sub_apply, avarRho_apply h1Δ, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        ← mul_sub, abs_mul]
      calc |1 + κ| *
            |pearsonFilonEntry (1 + Δ) p.1.1 p.1.2 q.1.1 q.1.2 -
              ((1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ) p q +
                triangleDepMatrix Δ p q)|
        _ ≤ |1 + κ| * (18 * ‖Δ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (abs_pearsonFilonEntry_one_add_sub_le hΔ p q) (abs_nonneg _)
        _ = 18 * |1 + κ| * ‖Δ‖ ^ 2 := by ring
  calc ‖avarRho (1 + Δ) κ - (1 + κ) • (1 + triangleDepMatrix Δ)‖
    _ ≤ (Fintype.card (StrictLowerTri n) : ℝ) ^ 2 * (18 * |1 + κ| * ‖Δ‖ ^ 2) := hle
    _ = 18 * (Fintype.card (StrictLowerTri n) : ℝ) ^ 2 * |1 + κ| * ‖Δ‖ ^ 2 := by ring

/-- For $\|\Delta\|_2 \le 1/2$, every diagonal entry of the Fisher Jacobian
$D_\varrho(I_n + \Delta)$ differs from $1$ by at most $\tfrac{4}{3}\|\Delta\|_2^2$. -/
theorem abs_fisherJacobianDiag_one_add_sub_one_le {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : ‖Δ‖ ≤ 1 / 2) (p : StrictLowerTri n) :
    |(1 - (1 + Δ) p.1.1 p.1.2 ^ 2)⁻¹ - 1| ≤ (4 / 3 : ℝ) * ‖Δ‖ ^ 2 := by
  have hp : p.1.1 ≠ p.1.2 := p.row_ne_col
  have hentry : (1 + Δ) p.1.1 p.1.2 = Δ p.1.1 p.1.2 := by
    rw [Matrix.add_apply, Matrix.one_apply_ne hp, zero_add]
  rw [hentry]
  have habs : |Δ p.1.1 p.1.2| ≤ ‖Δ‖ := by
    simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm Δ p.1.1 p.1.2
  have hsq_le : Δ p.1.1 p.1.2 ^ 2 ≤ ‖Δ‖ ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (Δ p.1.1 p.1.2)]
  have hsq_quarter : Δ p.1.1 p.1.2 ^ 2 ≤ 1 / 4 := by
    nlinarith [norm_nonneg Δ]
  have hden_pos : 0 < 1 - Δ p.1.1 p.1.2 ^ 2 := by linarith
  have heq : (1 - Δ p.1.1 p.1.2 ^ 2)⁻¹ - 1 = Δ p.1.1 p.1.2 ^ 2 / (1 - Δ p.1.1 p.1.2 ^ 2) := by
    field_simp [hden_pos.ne']
    ring
  rw [heq, abs_of_nonneg (div_nonneg (sq_nonneg _) hden_pos.le), div_le_iff₀ hden_pos]
  nlinarith [sq_nonneg ‖Δ‖]

/-- For $\|\Delta\|_2 \le 1/2$, the Fisher Jacobian matrix $D_\varrho(I_n + \Delta)$ satisfies
$\|D_\varrho(I_n + \Delta) - I_d\|_2 \le \tfrac{4}{3}\|\Delta\|_2^2$. -/
theorem l2_opNorm_fisherJacobianDiag_one_add_sub_one_le {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : ‖Δ‖ ≤ 1 / 2) :
    ‖fisherJacobianDiag (1 + Δ) - 1‖ ≤ (4 / 3 : ℝ) * ‖Δ‖ ^ 2 := by
  have hdiag :
      fisherJacobianDiag (1 + Δ) - 1 =
        Matrix.diagonal fun p : StrictLowerTri n ↦ (1 - (1 + Δ) p.1.1 p.1.2 ^ 2)⁻¹ - 1 := by
    rw [fisherJacobianDiag_def, ← Matrix.diagonal_one, ← Matrix.diagonal_sub]
    rfl
  rw [hdiag, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p ↦ by
    simpa [Real.norm_eq_abs] using abs_fisherJacobianDiag_one_add_sub_one_le hΔ p

/-- For $\|\Delta\|_2 \le 1/2$, every diagonal entry of $D_\varrho(I_n + \Delta)$ is positive and
at most $4/3$. -/
private lemma abs_fisherJacobianDiag_one_add_apply_le {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : ‖Δ‖ ≤ 1 / 2) (p : StrictLowerTri n) :
    |(1 - (1 + Δ) p.1.1 p.1.2 ^ 2)⁻¹| ≤ 4 / 3 := by
  have h := abs_fisherJacobianDiag_one_add_sub_one_le hΔ p
  have hsq : ‖Δ‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg Δ]
  have h1 := abs_add_le ((1 - (1 + Δ) p.1.1 p.1.2 ^ 2)⁻¹ - 1) 1
  rw [sub_add_cancel] at h1
  have habs1 : |(1 : ℝ)| = 1 := abs_one
  linarith

/-- **Quantitative spectral-norm expansion for $V_\phi(I_n + \Delta)$**:
for any symmetric perturbation $\Delta$ with $\|\Delta\|_2 \le 1/2$,
$\bigl\|V_\phi(I_n + \Delta) - (1 + \kappa)(I_d + B_\Delta)\bigr\|_2 \le
42 d^2 |1 + \kappa| \|\Delta\|_2^2$. -/
theorem l2_opNorm_avarPhi_one_add_sub_le {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔsym : Δ.IsSymm) (hΔ : ‖Δ‖ ≤ 1 / 2) (κ : ℝ) :
    ‖avarPhi (1 + Δ) κ - (1 + κ) • (1 + triangleDepMatrix Δ)‖ ≤
      42 * (Fintype.card (StrictLowerTri n) : ℝ) ^ 2 * |1 + κ| * ‖Δ‖ ^ 2 := by
  have h1Δ : (1 + Δ).IsSymm := Matrix.isSymm_one.add hΔsym
  have hΔ1 : ‖Δ‖ ≤ 1 := hΔ.trans (by norm_num)
  have hB : 0 ≤ 42 * |1 + κ| * ‖Δ‖ ^ 2 := by positivity
  have hle := l2_opNorm_le_card_sq_mul_of_abs_le
    (avarPhi (1 + Δ) κ - (1 + κ) • (1 + triangleDepMatrix Δ)) hB fun p q ↦ by
      rw [Matrix.sub_apply, avarPhi_apply, avarRho_apply h1Δ, Matrix.smul_apply, smul_eq_mul]
      set dp := (1 - (1 + Δ) p.1.1 p.1.2 ^ 2)⁻¹
      set dq := (1 - (1 + Δ) q.1.1 q.1.2 ^ 2)⁻¹
      set Vpq := pearsonFilonEntry (1 + Δ) p.1.1 p.1.2 q.1.1 q.1.2
      set Tpq := (1 + triangleDepMatrix Δ) p q
      have hrewrite :
          dp * ((1 + κ) * Vpq) * dq - (1 + κ) * Tpq =
            (1 + κ) * (dp * dq * (Vpq - Tpq) + ((dp - 1) * dq + (dq - 1)) * Tpq) := by
        ring
      rw [hrewrite, abs_mul]
      have hdp : |dp| ≤ 4 / 3 := abs_fisherJacobianDiag_one_add_apply_le hΔ p
      have hdq : |dq| ≤ 4 / 3 := abs_fisherJacobianDiag_one_add_apply_le hΔ q
      have hdp1 : |dp - 1| ≤ (4 / 3 : ℝ) * ‖Δ‖ ^ 2 :=
        abs_fisherJacobianDiag_one_add_sub_one_le hΔ p
      have hdq1 : |dq - 1| ≤ (4 / 3 : ℝ) * ‖Δ‖ ^ 2 :=
        abs_fisherJacobianDiag_one_add_sub_one_le hΔ q
      have hVT : |Vpq - Tpq| ≤ 18 * ‖Δ‖ ^ 2 :=
        abs_pearsonFilonEntry_one_add_sub_le hΔ1 p q
      have hT : |Tpq| ≤ 3 := by
        change |(1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ) p q +
          triangleDepMatrix Δ p q| ≤ 3
        have h1 : |(1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ) p q| ≤ 1 := by
          rw [Matrix.one_apply]
          split_ifs <;> norm_num
        have h2 : |triangleDepMatrix Δ p q| ≤ 4 * ‖Δ‖ := by
          rw [triangleDepMatrix_apply]
          have ha (a b : Fin n) (c : Prop) [Decidable c] :
              |if c then Δ a b else 0| ≤ ‖Δ‖ := by
            split_ifs
            · simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm Δ a b
            · simp [norm_nonneg]
          have h11 := ha p.1.2 q.1.2 (p.1.1 = q.1.1)
          have h22 := ha p.1.1 q.1.1 (p.1.2 = q.1.2)
          have h12 := ha p.1.2 q.1.1 (p.1.1 = q.1.2)
          have h21 := ha p.1.1 q.1.2 (p.1.2 = q.1.1)
          have habs_a := abs_add_le
            ((if p.1.1 = q.1.1 then Δ p.1.2 q.1.2 else 0) +
              (if p.1.2 = q.1.2 then Δ p.1.1 q.1.1 else 0) +
              (if p.1.1 = q.1.2 then Δ p.1.2 q.1.1 else 0))
            (if p.1.2 = q.1.1 then Δ p.1.1 q.1.2 else 0)
          have habs_b := abs_add_le
            ((if p.1.1 = q.1.1 then Δ p.1.2 q.1.2 else 0) +
              (if p.1.2 = q.1.2 then Δ p.1.1 q.1.1 else 0))
            (if p.1.1 = q.1.2 then Δ p.1.2 q.1.1 else 0)
          have habs_c := abs_add_le
            (if p.1.1 = q.1.1 then Δ p.1.2 q.1.2 else 0)
            (if p.1.2 = q.1.2 then Δ p.1.1 q.1.1 else 0)
          linarith
        linarith [abs_add_le ((1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ) p q)
          (triangleDepMatrix Δ p q)]
      have hpart1 : |dp * dq * (Vpq - Tpq)| ≤ 32 * ‖Δ‖ ^ 2 := by
        rw [abs_mul, abs_mul]
        have hdpdq : |dp| * |dq| ≤ 16 / 9 := by
          nlinarith [abs_nonneg dp, abs_nonneg dq]
        nlinarith [mul_le_mul hdpdq hVT (abs_nonneg _) (by norm_num)]
      have hpart2 : |((dp - 1) * dq + (dq - 1)) * Tpq| ≤ 10 * ‖Δ‖ ^ 2 := by
        rw [abs_mul]
        have hsum : |(dp - 1) * dq + (dq - 1)| ≤ (28 / 9 : ℝ) * ‖Δ‖ ^ 2 := by
          have hprod : |(dp - 1) * dq| ≤ (16 / 9 : ℝ) * ‖Δ‖ ^ 2 := by
            rw [abs_mul]
            nlinarith [mul_le_mul hdp1 hdq (abs_nonneg _) (by positivity)]
          linarith [abs_add_le ((dp - 1) * dq) (dq - 1)]
        have hmul := mul_le_mul hsum hT (abs_nonneg _) (by positivity)
        nlinarith [sq_nonneg ‖Δ‖]
      have htot : |dp * dq * (Vpq - Tpq) + ((dp - 1) * dq + (dq - 1)) * Tpq| ≤ 42 * ‖Δ‖ ^ 2 := by
        linarith [abs_add_le (dp * dq * (Vpq - Tpq)) (((dp - 1) * dq + (dq - 1)) * Tpq)]
      calc |1 + κ| * |dp * dq * (Vpq - Tpq) + ((dp - 1) * dq + (dq - 1)) * Tpq|
        _ ≤ |1 + κ| * (42 * ‖Δ‖ ^ 2) := mul_le_mul_of_nonneg_left htot (abs_nonneg _)
        _ = 42 * |1 + κ| * ‖Δ‖ ^ 2 := by ring
  calc ‖avarPhi (1 + Δ) κ - (1 + κ) • (1 + triangleDepMatrix Δ)‖
    _ ≤ (Fintype.card (StrictLowerTri n) : ℝ) ^ 2 * (42 * |1 + κ| * ‖Δ‖ ^ 2) := hle
    _ = 42 * (Fintype.card (StrictLowerTri n) : ℝ) ^ 2 * |1 + κ| * ‖Δ‖ ^ 2 := by ring

/-- **First asymptotic expansion of Corollary 1 ($V_\varrho$)**:
as $\Delta \to 0$ on the space of symmetric zero-diagonal perturbations,
$V_\varrho(I_n + \Delta) - (1 + \kappa)(I_d + B_\Delta) = O(\|\Delta\|_2^2)$ in spectral norm. -/
theorem isBigO_avarRho_one_add_sub (n : ℕ) (κ : ℝ) :
    (fun Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} ↦
      avarRho (1 + Δ.1) κ - (1 + κ) • (1 + triangleDepMatrix Δ.1))
      =O[𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩]
      (fun Δ ↦ ‖Δ.1‖ ^ 2) := by
  refine Asymptotics.IsBigO.of_bound
    (18 * (Fintype.card (StrictLowerTri n) : ℝ) ^ 2 * |1 + κ|) ?_
  filter_upwards [Metric.ball_mem_nhds (⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩ :
    {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0}) zero_lt_one] with Δ hΔ
  have hnorm : ‖Δ.1‖ ≤ 1 := by
    have hlt : dist Δ ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩ < 1 := Metric.mem_ball.mp hΔ
    rw [Subtype.dist_eq, dist_zero_right] at hlt
    exact hlt.le
  rw [Real.norm_of_nonneg (sq_nonneg ‖Δ.1‖)]
  exact l2_opNorm_avarRho_one_add_sub_le Δ.2.1 hnorm κ

/-- **Second asymptotic expansion of Corollary 1 ($V_\phi$)**:
as $\Delta \to 0$ on the space of symmetric zero-diagonal perturbations,
$V_\phi(I_n + \Delta) - (1 + \kappa)(I_d + B_\Delta) = O(\|\Delta\|_2^2)$ in spectral norm. -/
theorem isBigO_avarPhi_one_add_sub (n : ℕ) (κ : ℝ) :
    (fun Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} ↦
      avarPhi (1 + Δ.1) κ - (1 + κ) • (1 + triangleDepMatrix Δ.1))
      =O[𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩]
      (fun Δ ↦ ‖Δ.1‖ ^ 2) := by
  refine Asymptotics.IsBigO.of_bound
    (42 * (Fintype.card (StrictLowerTri n) : ℝ) ^ 2 * |1 + κ|) ?_
  filter_upwards [Metric.ball_mem_nhds (⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩ :
    {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0})
    (by norm_num : (0 : ℝ) < 1 / 2)] with Δ hΔ
  have hnorm : ‖Δ.1‖ ≤ 1 / 2 := by
    have hlt : dist Δ ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩ < 1 / 2 := Metric.mem_ball.mp hΔ
    rw [Subtype.dist_eq, dist_zero_right] at hlt
    exact hlt.le
  rw [Real.norm_of_nonneg (sq_nonneg ‖Δ.1‖)]
  exact l2_opNorm_avarPhi_one_add_sub_le Δ.2.1 hnorm κ

/-! ### 3. Section 5: Standardized Statistics, Plug-In Covariance Stein Loss, and Wald Tests
(Eq. (3), Eq. (4), lines 663–718) -/

/-- General standardized (whitened) estimation-error vector
$Z_T = \sqrt{T}\,\hat{V}^{-1/2}(\hat{\theta} - \theta)$ using the symmetric inverse square root
$\hat{V}^{-1/2} = \mathrm{posDefInvSqrt}(\hat{V})$. -/
@[expose]
def standardizedStat {d : Type*} [Fintype d] [DecidableEq d] (T : ℕ)
    (V_hat : Matrix d d ℝ) (θ_hat θ : d → ℝ) : d → ℝ :=
  Real.sqrt T • (Matrix.posDefInvSqrt V_hat *ᵥ (θ_hat - θ))

theorem standardizedStat_def {d : Type*} [Fintype d] [DecidableEq d] (T : ℕ)
    (V_hat : Matrix d d ℝ) (θ_hat θ : d → ℝ) :
    standardizedStat T V_hat θ_hat θ =
      Real.sqrt T • (Matrix.posDefInvSqrt V_hat *ᵥ (θ_hat - θ)) :=
  rfl

@[simp, grind =]
theorem standardizedStat_apply {d : Type*} [Fintype d] [DecidableEq d] (T : ℕ)
    (V_hat : Matrix d d ℝ) (θ_hat θ : d → ℝ) (i : d) :
    standardizedStat T V_hat θ_hat θ i =
      Real.sqrt T * (Matrix.posDefInvSqrt V_hat *ᵥ (θ_hat - θ)) i :=
  rfl

@[simp, grind =]
theorem standardizedStat_self {d : Type*} [Fintype d] [DecidableEq d] (T : ℕ)
    (V_hat : Matrix d d ℝ) (θ : d → ℝ) :
    standardizedStat T V_hat θ θ = 0 := by
  simp [standardizedStat]

/-- Standardized raw-correlation statistic
$Z_{\varrho,T} = \sqrt{T}\,[V_\varrho(\hat{C})]^{-1/2}(\hat{\varrho} - \varrho)$. -/
@[expose]
def zStatRho {n : ℕ} (T : ℕ) (C_hat C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    StrictLowerTri n → ℝ :=
  standardizedStat T (avarRho C_hat κ) (rhoVec C_hat) (rhoVec C)

theorem zStatRho_def {n : ℕ} (T : ℕ) (C_hat C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    zStatRho T C_hat C κ =
      standardizedStat T (avarRho C_hat κ) (rhoVec C_hat) (rhoVec C) :=
  rfl

/-- Standardized element-wise Fisher statistic
$Z_{\phi,T} = \sqrt{T}\,[V_\phi(\hat{C})]^{-1/2}(\hat{\phi} - \phi)$. -/
@[expose]
def zStatPhi {n : ℕ} (T : ℕ) (C_hat C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    StrictLowerTri n → ℝ :=
  standardizedStat T (avarPhi C_hat κ) (phiVec C_hat) (phiVec C)

theorem zStatPhi_def {n : ℕ} (T : ℕ) (C_hat C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    zStatPhi T C_hat C κ =
      standardizedStat T (avarPhi C_hat κ) (phiVec C_hat) (phiVec C) :=
  rfl

/-- For any positive-definite covariance matrix $V$, the symmetric inverse square root
$V^{-1/2} = \mathrm{posDefInvSqrt}(V)$ is a whitening matrix:
$V^{-1/2} V (V^{-1/2})' = I_d$. -/
theorem isWhiteningMatrix_posDefInvSqrt {d : Type*} [Fintype d] [DecidableEq d]
    {V : Matrix d d ℝ} (hV : V.PosDef) :
    Matrix.IsWhiteningMatrix V (Matrix.posDefInvSqrt V) :=
  hV.isWhiteningMatrix_iff_transpose_mul_self_eq_inv.mpr
    (by rw [hV.isSymm_posDefInvSqrt.eq, hV.posDefInvSqrt_mul_self])

/-- Explicit whitening identity $V^{-1/2} V V^{-1/2} = I_d$ for a positive-definite covariance
matrix $V$. -/
theorem posDefInvSqrt_mul_self_mul_posDefInvSqrt {d : Type*} [Fintype d] [DecidableEq d]
    {V : Matrix d d ℝ} (hV : V.PosDef) :
    Matrix.posDefInvSqrt V * V * Matrix.posDefInvSqrt V = 1 := by
  have h := Matrix.isWhiteningMatrix_iff.mp (isWhiteningMatrix_posDefInvSqrt hV)
  rwa [hV.isSymm_posDefInvSqrt.eq] at h

/-- **Stein loss** $L(\hat{V}, V) = \mathrm{tr}(\hat{V} V^{-1}) - \log\det(\hat{V} V^{-1}) - d$
measuring the discrepancy between a plug-in covariance estimator $\hat{V}$ and the true covariance
matrix $V$. -/
@[expose]
def steinLoss {d : Type*} [Fintype d] [DecidableEq d] (V_hat V : Matrix d d ℝ) : ℝ :=
  (V_hat * V⁻¹).trace - Real.log (V_hat * V⁻¹).det - (Fintype.card d : ℝ)

theorem steinLoss_def {d : Type*} [Fintype d] [DecidableEq d] (V_hat V : Matrix d d ℝ) :
    steinLoss V_hat V =
      (V_hat * V⁻¹).trace - Real.log (V_hat * V⁻¹).det - (Fintype.card d : ℝ) :=
  rfl

/-- The Stein loss vanishes when the estimated covariance equals the true positive-definite
covariance: $L(V, V) = 0$. -/
@[simp, grind =]
theorem steinLoss_self {d : Type*} [Fintype d] [DecidableEq d] {V : Matrix d d ℝ}
    (hV : V.PosDef) :
    steinLoss V V = 0 := by
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.mpr hV.det_pos.ne'
  rw [steinLoss_def, Matrix.mul_nonsing_inv V hdet, Matrix.trace_one, Matrix.det_one,
    Real.log_one, sub_zero, sub_self]

/-- **Nonnegativity of the Stein loss**: for any positive-definite covariance matrices
$\hat{V}, V \in \mathbb{R}^{d \times d}$, $L(\hat{V}, V) \ge 0$. -/
theorem steinLoss_nonneg {d : Type*} [Fintype d] [DecidableEq d]
    {V_hat V : Matrix d d ℝ} (hV_hat : V_hat.PosDef) (hV : V.PosDef) :
    0 ≤ steinLoss V_hat V := by
  set W : Matrix d d ℝ := Matrix.posDefInvSqrt V
  set S : Matrix d d ℝ := W * V_hat * W
  have hW_pos : W.PosDef := hV.posDef_posDefInvSqrt
  have hW_symm : Wᵀ = W := hV.isSymm_posDefInvSqrt.eq
  have hW_sq : W * W = V⁻¹ := hV.posDefInvSqrt_mul_self
  have hS_pos : S.PosDef := by
    have hform : S = W * V_hat * star W := by
      dsimp [S]
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hW_symm]
    rw [hform]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hW_pos.isUnit).mpr hV_hat
  have hS_trace : S.trace = (V_hat * V⁻¹).trace := by
    dsimp [S]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW_sq, Matrix.trace_mul_comm]
  have hS_det : S.det = (V_hat * V⁻¹).det := by
    dsimp [S]
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hW_sq,
      mul_comm, Matrix.det_mul]
  have hSH : S.IsHermitian := hS_pos.isHermitian
  have htrace_eig : S.trace = ∑ i : d, hSH.eigenvalues i := by
    simpa using hSH.trace_eq_sum_eigenvalues
  have hdet_eig : S.det = ∏ i : d, hSH.eigenvalues i := by
    simpa using hSH.det_eq_prod_eigenvalues
  have hlog_det : Real.log S.det = ∑ i : d, Real.log (hSH.eigenvalues i) := by
    rw [hdet_eig, Real.log_prod fun i _ ↦ (hS_pos.eigenvalues_pos i).ne']
  have hcard : (Fintype.card d : ℝ) = ∑ _i : d, (1 : ℝ) := by
    simp
  rw [steinLoss_def, ← hS_trace, ← hS_det, htrace_eig, hlog_det, hcard,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hle := Real.log_le_sub_one_of_pos (hS_pos.eigenvalues_pos i)
  linarith

/-- General Wald test statistic $W_T = Z_T' Z_T$ for testing $H_0 : \theta = \theta_0$. -/
@[expose]
def waldStat {d : Type*} [Fintype d] [DecidableEq d] (T : ℕ)
    (V_hat : Matrix d d ℝ) (θ_hat θ₀ : d → ℝ) : ℝ :=
  standardizedStat T V_hat θ_hat θ₀ ⬝ᵥ standardizedStat T V_hat θ_hat θ₀

theorem waldStat_def {d : Type*} [Fintype d] [DecidableEq d] (T : ℕ)
    (V_hat : Matrix d d ℝ) (θ_hat θ₀ : d → ℝ) :
    waldStat T V_hat θ_hat θ₀ =
      standardizedStat T V_hat θ_hat θ₀ ⬝ᵥ standardizedStat T V_hat θ_hat θ₀ :=
  rfl

/-- Wald test statistic $W_{\varrho,T} = Z_{\varrho,T}' Z_{\varrho,T}$ for testing
$H_0 : C = C_0$ in raw correlation coordinates $\varrho$. -/
@[expose]
def waldStatRho {n : ℕ} (T : ℕ) (C_hat C₀ : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) : ℝ :=
  waldStat T (avarRho C_hat κ) (rhoVec C_hat) (rhoVec C₀)

theorem waldStatRho_def {n : ℕ} (T : ℕ) (C_hat C₀ : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    waldStatRho T C_hat C₀ κ =
      waldStat T (avarRho C_hat κ) (rhoVec C_hat) (rhoVec C₀) :=
  rfl

theorem waldStatRho_eq_dotProduct_zStatRho {n : ℕ} (T : ℕ)
    (C_hat C₀ : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    waldStatRho T C_hat C₀ κ = zStatRho T C_hat C₀ κ ⬝ᵥ zStatRho T C_hat C₀ κ :=
  rfl

/-- Wald test statistic $W_{\phi,T} = Z_{\phi,T}' Z_{\phi,T}$ for testing $H_0 : C = C_0$ in
element-wise Fisher coordinates $\phi$. -/
@[expose]
def waldStatPhi {n : ℕ} (T : ℕ) (C_hat C₀ : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) : ℝ :=
  waldStat T (avarPhi C_hat κ) (phiVec C_hat) (phiVec C₀)

theorem waldStatPhi_def {n : ℕ} (T : ℕ) (C_hat C₀ : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    waldStatPhi T C_hat C₀ κ =
      waldStat T (avarPhi C_hat κ) (phiVec C_hat) (phiVec C₀) :=
  rfl

theorem waldStatPhi_eq_dotProduct_zStatPhi {n : ℕ} (T : ℕ)
    (C_hat C₀ : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    waldStatPhi T C_hat C₀ κ = zStatPhi T C_hat C₀ κ ⬝ᵥ zStatPhi T C_hat C₀ κ :=
  rfl

/-- The Wald test statistic $W_T = Z_T' Z_T$ is always nonnegative. -/
theorem waldStat_nonneg {d : Type*} [Fintype d] [DecidableEq d] (T : ℕ)
    (V_hat : Matrix d d ℝ) (θ_hat θ₀ : d → ℝ) :
    0 ≤ waldStat T V_hat θ_hat θ₀ :=
   Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (standardizedStat T V_hat θ_hat θ₀ i)

/-- The Wald test statistic vanishes when $\hat{\theta} = \theta_0$. -/
@[simp, grind =]
theorem waldStat_self {d : Type*} [Fintype d] [DecidableEq d] (T : ℕ)
    (V_hat : Matrix d d ℝ) (θ : d → ℝ) :
    waldStat T V_hat θ θ = 0 := by
  simp [waldStat]

/-- **Mahalanobis quadratic-form representation of the Wald test statistic**:
when $\hat{V}$ is positive definite,
$W_T = Z_T' Z_T = T (\hat{\theta} - \theta_0)' \hat{V}^{-1} (\hat{\theta} - \theta_0)$. -/
theorem waldStat_eq_mahalanobis {d : Type*} [Fintype d] [DecidableEq d] (T : ℕ)
    {V_hat : Matrix d d ℝ} (hV : V_hat.PosDef) (θ_hat θ₀ : d → ℝ) :
    waldStat T V_hat θ_hat θ₀ =
      (T : ℝ) * ((θ_hat - θ₀) ⬝ᵥ (V_hat⁻¹ *ᵥ (θ_hat - θ₀))) := by
  rw [waldStat_def, standardizedStat_def, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg T),
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hV.isSymm_posDefInvSqrt.eq,
    Matrix.mulVec_mulVec, hV.posDefInvSqrt_mul_self, dotProduct_comm]

/-- Mahalanobis quadratic-form representation of $W_{\varrho,T}$ when $V_\varrho(\hat{C})$ is
positive definite. -/
theorem waldStatRho_eq_mahalanobis {n : ℕ} (T : ℕ) {C_hat : Matrix (Fin n) (Fin n) ℝ}
    (C₀ : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) (hV : (avarRho C_hat κ).PosDef) :
    waldStatRho T C_hat C₀ κ =
      (T : ℝ) * ((rhoVec C_hat - rhoVec C₀) ⬝ᵥ
        ((avarRho C_hat κ)⁻¹ *ᵥ (rhoVec C_hat - rhoVec C₀))) :=
  waldStat_eq_mahalanobis T hV (rhoVec C_hat) (rhoVec C₀)

/-- Mahalanobis quadratic-form representation of $W_{\phi,T}$ when $V_\phi(\hat{C})$ is positive
definite. -/
theorem waldStatPhi_eq_mahalanobis {n : ℕ} (T : ℕ) {C_hat : Matrix (Fin n) (Fin n) ℝ}
    (C₀ : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) (hV : (avarPhi C_hat κ).PosDef) :
    waldStatPhi T C_hat C₀ κ =
      (T : ℝ) * ((phiVec C_hat - phiVec C₀) ⬝ᵥ
        ((avarPhi C_hat κ)⁻¹ *ᵥ (phiVec C_hat - phiVec C₀))) :=
  waldStat_eq_mahalanobis T hV (phiVec C_hat) (phiVec C₀)

end Papers.arxiv_2606_13864
