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

public import Papers.arxiv_2606_13864.LogMeanContraction
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Spectral Bound for the GFT Asymptotic Covariance Matrix

This module formalizes the covariance-to-correlation Jacobian $P_C$, its directional derivative and
radial annihilation $P_C\,\mathrm{vec}(C) = 0$, the elliptical sample-covariance covariance matrix
and radial kurtosis cancellation (`eq:VC`), symmetric-subspace invariance (`eq:symrange`), the
GFT asymptotic covariance matrix $V_\gamma(C) = E_l A_C^{-1} V_C A_C^{-1} E_l'$, and Theorem 1
(`thm:spectral`), $\lambda_{\max}(V_\gamma(C)) \le (1 + \kappa)\|\Pi_C\|_2^2$ together with its
sharpness at $C = I_n$, from `arXiv:2606.13864v1` (*The Generalized Fisher Transformation:
Finite-Sample Properties and Inference* by Ilya Archakov and Peter Reinhard Hansen).

## Main declarations

* `Papers.«arxiv-2606.13864».hasDerivAt_covToCorr_vec`,
  `Papers.«arxiv-2606.13864».corrJacobian_mulVec_vec_self`,
  `Papers.«arxiv-2606.13864».ellipticalCovSampleCov`,
  `Papers.«arxiv-2606.13864».corrJacobian_mul_ellipticalCovSampleCov_mul_transpose`: directional
  derivative of `Matrix.covToCorr`, radial annihilation $P_C\,\mathrm{vec}(C) = 0$, and elliptical
  kurtosis cancellation (`eq:VC`).
* `Papers.«arxiv-2606.13864».avarGft`, `Papers.«arxiv-2606.13864».piMatrix`,
  `Papers.«arxiv-2606.13864».halfFactor`, `Papers.«arxiv-2606.13864».l2_opNorm_avarGft_le`,
  `Papers.«arxiv-2606.13864».eigenvalues_avarGft_le`,
  `Papers.«arxiv-2606.13864».avarGft_le_smul_one`,
  `Papers.«arxiv-2606.13864».l2_opNorm_avarGft_one_eq_bound`: Theorem 1 (`thm:spectral`), the
  spectral bound $\lambda_{\max}(V_\gamma(C)) \le (1 + \kappa)\|\Pi_C\|_2^2$ and its sharpness at
  $C = I_n$.

## Source correspondence

* `GFTfinitesample.tex` (`arXiv:2606.13864v1`):
  * Section 4.1 (Theorem 1, lines 607–633) and Appendix A (lines 825–859): spectral
    bound for $V_\gamma(C)$, radial kurtosis cancellation (Eq. (6)), symmetric-subspace
    invariance (Eq. (8)), and sharpness at $C = I_n$.
  * Appendix B (lines 925–932): asymptotic covariance formula
    $V_\gamma(C) = E_l A_C^{-1} V_C A_C^{-1} E_l'$.

## Formalization notes

* `GFTfinitesample.tex:628,854–859` (`thm:spectral`, `arXiv:2606.13864v1`): for $n < 2$,
  `StrictLowerTri n` is empty ($d = 0$), so $\Pi_{I_n} = 0$ and $V_\gamma(I_n) = 0$
  (`l2_opNorm_piMatrix_one_of_lt_two`). Hence `l2_opNorm_piMatrix_one` ($\|\Pi_{I_n}\|_2 = 1$) and
  `l2_opNorm_avarGft_one_eq` ($\|V_\gamma(I_n)\|_2 = 1 + \kappa$) require `2 ≤ n`, whereas
  `l2_opNorm_avarGft_one_eq_bound` ($\|V_\gamma(I_n)\|_2 = (1 + \kappa)\|\Pi_{I_n}\|_2^2$) holds
  for all $n \in \mathbb{N}$ (both sides vanish for $n < 2$).
-/

public section

noncomputable section

open Matrix Filter Topology
open scoped Kronecker MatrixOrder RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_13864

/-! ### 1. Covariance-to-correlation Jacobian $P_C$ and radial kurtosis cancellation (`eq:VC`) -/

/-- Algebraic Kronecker identity $(C \otimes I_n) M_d = K_n (I_n \otimes C) M_d$ from the proof of
Theorem 1 (line 827). -/
theorem kronecker_one_mul_diagSelectMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) * diagSelectMatrix n =
      commMatrix n * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C) * diagSelectMatrix n := by
  rw [commMatrix_mul_kronecker, Matrix.mul_assoc, commMatrix_mul_diagSelectMatrix]

/-- Representation $P_C = I_{n^2} - \tfrac{1}{2}(C \otimes I_n + I_n \otimes C) M_d$ of the
covariance-to-correlation Jacobian (Proof of Theorem 1, line 825). -/
theorem corrJacobian_eq_sub_kronecker_add {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    corrJacobian C =
      1 - (1 / 2 : ℝ) •
        ((C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) + (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C) *
          diagSelectMatrix n) := by
  rw [corrJacobian_def, Matrix.add_mul, Matrix.one_mul, Matrix.add_mul,
    ← kronecker_one_mul_diagSelectMatrix, add_comm, ← Matrix.add_mul]

/-- Representation $P_C = I_{n^2} - N_n (I_n \otimes C) M_d$ in terms of the symmetrizer $N_n$. -/
theorem corrJacobian_eq_one_sub_symmMatrix_mul {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    corrJacobian C =
      1 - symmMatrix n * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C) * diagSelectMatrix n := by
  rw [corrJacobian_def, symmMatrix_def, Matrix.smul_mul, Matrix.smul_mul]

/-- Matrix-form action of $P_C$ on $\mathrm{vec}(S)$ for a symmetric matrix $C$ (Proof of
Theorem 1, lines 825 and 848):
$P_C\,\mathrm{vec}(S) = \mathrm{vec}\bigl(S - \tfrac{1}{2}(\mathrm{diag}(S) C +
C\,\mathrm{diag}(S))\bigr)$. -/
theorem corrJacobian_mulVec_vec {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    corrJacobian C *ᵥ S.vec =
      (S - (1 / 2 : ℝ) • (Matrix.diagonal S.diag * C + C * Matrix.diagonal S.diag)).vec := by
  rw [corrJacobian_eq_sub_kronecker_add, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, diagSelectMatrix_mulVec_vec, Matrix.add_mulVec,
    Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec, Matrix.one_mul,
    Matrix.transpose_one, Matrix.mul_one, hC.eq, ← Matrix.vec_add, ← Matrix.vec_smul,
    ← Matrix.vec_sub]

/-- Entrywise formula for $P_C\,\mathrm{vec}(S)$ when $C$ is symmetric. -/
theorem corrJacobian_mulVec_vec_apply {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm)
    (S : Matrix (Fin n) (Fin n) ℝ) (ij : Fin n × Fin n) :
    (corrJacobian C *ᵥ S.vec) ij =
      S ij.2 ij.1 - (1 / 2 : ℝ) * (S ij.2 ij.2 * C ij.2 ij.1 + C ij.2 ij.1 * S ij.1 ij.1) := by
  rw [corrJacobian_mulVec_vec hC]
  simp only [Matrix.vec, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diag_apply, smul_eq_mul]

/-- Directional derivative of the vectorized covariance-to-correlation transformation
$\Sigma \mapsto \mathrm{vec}(\mathrm{covToCorr}(\Sigma))$ at a positive-definite correlation matrix
$\Sigma = C$ along any perturbation $S$ (Proof of Theorem 1, line 825). -/
theorem hasDerivAt_covToCorr_vec {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrelationMatrix C) (S : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Matrix.covToCorr (C + t • S)).vec) (corrJacobian C *ᵥ S.vec) 0 := by
  have hcoord : ∀ ij : Fin n × Fin n,
      HasDerivAt (fun t : ℝ ↦ (Matrix.covToCorr (C + t • S)).vec ij)
        ((corrJacobian C *ᵥ S.vec) ij) 0 := by
    intro ⟨j, i⟩
    rw [corrJacobian_mulVec_vec_apply hC.isSymm S (j, i)]
    have hCii : C i i = 1 := hC.isStandardized i
    have hCjj : C j j = 1 := hC.isStandardized j
    have hlin : ∀ a b : ℝ, HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := fun a b ↦ by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
    have hsqrt_inv : ∀ b : ℝ,
        HasDerivAt (fun t : ℝ ↦ (Real.sqrt (1 + t * b))⁻¹) (-(1 / 2 : ℝ) * b) 0 := by
      intro b
      have h1 : (1 : ℝ) + 0 * b ≠ 0 := by norm_num
      have hsq :
          HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t * b)) (b / (2 * Real.sqrt (1 + 0 * b))) 0 :=
        (hlin 1 b).sqrt h1
      have hsq1 : Real.sqrt ((1 : ℝ) + 0 * b) = 1 := by simp
      have hinv := hsq.inv (by rw [hsq1]; exact one_ne_zero)
      convert hinv using 1
      rw [hsq1]
      ring
    have hi :
        HasDerivAt (fun t : ℝ ↦ (Real.sqrt (C i i + t * S i i))⁻¹) (-(1 / 2 : ℝ) * S i i) 0 := by
      simpa [hCii] using hsqrt_inv (S i i)
    have hj :
        HasDerivAt (fun t : ℝ ↦ (Real.sqrt (C j j + t * S j j))⁻¹) (-(1 / 2 : ℝ) * S j j) 0 := by
      simpa [hCjj] using hsqrt_inv (S j j)
    have hij : HasDerivAt (fun t : ℝ ↦ C i j + t * S i j) (S i j) 0 := hlin (C i j) (S i j)
    have hprod := (hi.mul hij).mul hj
    convert hprod using 1
    · ext t
      simp [Matrix.vec, Matrix.covToCorr_apply]
    · rw [hCii, hCjj]
      simp only [Pi.mul_apply, zero_mul, add_zero, Real.sqrt_one, inv_one]
      ring
  have hpi :
      HasFDerivAt (fun t : ℝ ↦ (Matrix.covToCorr (C + t • S)).vec)
        (ContinuousLinearMap.pi fun ij ↦
          ContinuousLinearMap.toSpanSingleton ℝ ((corrJacobian C *ᵥ S.vec) ij)) 0 :=
    hasFDerivAt_pi.mpr fun ij ↦ (hcoord ij).hasFDerivAt
  rw [hasDerivAt_iff_hasFDerivAt]
  convert hpi using 1
  ext t
  simp

/-- Radial annihilation property of the correlation Jacobian $P_C$ (Proof of Theorem 1,
lines 830–833): for any correlation matrix $C$, $P_C\,\mathrm{vec}(C) = 0$. -/
theorem corrJacobian_mulVec_vec_self {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrelationMatrix C) :
    corrJacobian C *ᵥ C.vec = 0 := by
  rw [corrJacobian_mulVec_vec hC.isSymm]
  have hdiag : Matrix.diagonal C.diag = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    ext i
    exact hC.isStandardized i
  rw [hdiag, Matrix.one_mul, Matrix.mul_one, ← two_smul ℝ C, smul_smul]
  norm_num

/-- The $n^2 \times n^2$ asymptotic covariance matrix
$(1 + \kappa)(I_{n^2} + K_n)(\Sigma \otimes \Sigma) +
\kappa\,\mathrm{vec}(\Sigma)\mathrm{vec}(\Sigma)'$ of the vectorized sample covariance matrix
$\sqrt{T}\,\mathrm{vec}(\hat{\Sigma} - \Sigma)$ under iid elliptical sampling $E(0, \Sigma, \kappa)$
(Proof of Theorem 1, line 829, Browne and Shapiro 1986). -/
@[expose]
def ellipticalCovSampleCov {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  (1 + κ) • ((1 + commMatrix n) * (C ⊗ₖ C)) + κ • Matrix.vecMulVec C.vec C.vec

theorem ellipticalCovSampleCov_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    ellipticalCovSampleCov C κ =
      (1 + κ) • ((1 + commMatrix n) * (C ⊗ₖ C)) + κ • Matrix.vecMulVec C.vec C.vec :=
  rfl

/-- Radial kurtosis cancellation identity (`eq:VC`, lines 830–836): for any positive-definite
correlation matrix $C$, the delta-method covariance
$P_C\,\mathrm{ellipticalCovSampleCov}(C, \kappa)\,P_C'$ collapses to
$V_C = (1 + \kappa) P_C (C \otimes C)(I_{n^2} + K_n) P_C'$, eliminating the radial rank-one
kurtosis term $\kappa\,\mathrm{vec}(C)\mathrm{vec}(C)'$. -/
theorem corrJacobian_mul_ellipticalCovSampleCov_mul_transpose {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCorrelationMatrix C) (κ : ℝ) :
    corrJacobian C * ellipticalCovSampleCov C κ * (corrJacobian C)ᵀ =
      asymptoticCovCorr C κ := by
  have hvec0 :
      corrJacobian C * Matrix.vecMulVec C.vec C.vec * (corrJacobian C)ᵀ = 0 := by
    have hmul :
        corrJacobian C * Matrix.vecMulVec C.vec C.vec * (corrJacobian C)ᵀ =
          Matrix.vecMulVec (corrJacobian C *ᵥ C.vec) (corrJacobian C *ᵥ C.vec) := by
      ext p q
      simp [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
        mul_assoc, mul_left_comm, mul_comm]
    rw [hmul, corrJacobian_mulVec_vec_self hC]
    ext p q
    simp [Matrix.vecMulVec_apply]
  have hcomm : (1 + commMatrix n) * (C ⊗ₖ C) = (C ⊗ₖ C) * (1 + commMatrix n) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      commMatrix_mul_kronecker_self]
  rw [ellipticalCovSampleCov_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, hvec0, smul_zero, add_zero, hcomm, asymptoticCovCorr_def]
  simp [Matrix.mul_assoc]

/-! ### 2. Symmetric-subspace invariance (`eq:symrange`) and Theorem 1 (`thm:spectral`) -/

/-- The symmetrizer $N_n$ commutes with the correlation Jacobian $P_C$:
$N_n P_C = P_C N_n$. -/
theorem symmMatrix_mul_corrJacobian {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    symmMatrix n * corrJacobian C = corrJacobian C * symmMatrix n := by
  rw [corrJacobian_eq_one_sub_symmMatrix_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul]
  congr 1
  calc symmMatrix n * (symmMatrix n * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C) * diagSelectMatrix n)
    _ = (symmMatrix n * symmMatrix n) * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C) *
          diagSelectMatrix n := by
      simp only [Matrix.mul_assoc]
    _ = symmMatrix n * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C) *
          (diagSelectMatrix n * symmMatrix n) := by
      rw [symmMatrix_mul_self, diagSelectMatrix_mul_symmMatrix]
    _ = symmMatrix n * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C) * diagSelectMatrix n *
          symmMatrix n := by
      simp only [Matrix.mul_assoc]

/-- Symmetric-subspace invariance of $P_C$ (Proof of Theorem 1, line 848):
$N_n P_C N_n = P_C N_n$. -/
theorem symmMatrix_mul_corrJacobian_mul_symmMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    symmMatrix n * corrJacobian C * symmMatrix n = corrJacobian C * symmMatrix n := by
  rw [symmMatrix_mul_corrJacobian, Matrix.mul_assoc, symmMatrix_mul_self]

/-- Symmetric-subspace invariance of $A_C^{-1} P_C N_n$ (`eq:symrange`, lines 845–848):
$N_n A_C^{-1} P_C N_n = A_C^{-1} P_C N_n$. -/
theorem symmMatrix_mul_expJacobian_inv_mul_corrJacobian_mul_symmMatrix {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) :
    symmMatrix n * (expJacobian C)⁻¹ * corrJacobian C * symmMatrix n =
      (expJacobian C)⁻¹ * corrJacobian C * symmMatrix n := by
  calc symmMatrix n * (expJacobian C)⁻¹ * corrJacobian C * symmMatrix n
    _ = (symmMatrix n * (expJacobian C)⁻¹) * corrJacobian C * symmMatrix n := rfl
    _ = (expJacobian C)⁻¹ * (symmMatrix n * corrJacobian C * symmMatrix n) := by
      rw [symmMatrix_mul_expJacobian_inv]
      simp only [Matrix.mul_assoc]
    _ = (expJacobian C)⁻¹ * (corrJacobian C * symmMatrix n) := by
      rw [symmMatrix_mul_corrJacobian_mul_symmMatrix]
    _ = (expJacobian C)⁻¹ * corrJacobian C * symmMatrix n := by
      simp only [Matrix.mul_assoc]

/-- The $d \times d$ asymptotic covariance matrix
$V_\gamma(C) = E_l A_C^{-1} V_C A_C^{-1} E_l'$ of the GFT estimator
$\sqrt{T}(\hat{\gamma} - \gamma)$ under iid elliptical sampling $E(0, \Sigma, \kappa)$
(Theorem 1, line 840 and Appendix B, line 931). -/
@[expose]
def avarGft {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ :=
  elimMatrix n * (expJacobian C)⁻¹ * asymptoticCovCorr C κ * (expJacobian C)⁻¹ * (elimMatrix n)ᵀ

theorem avarGft_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    avarGft C κ =
      elimMatrix n * (expJacobian C)⁻¹ * asymptoticCovCorr C κ *
        (expJacobian C)⁻¹ * (elimMatrix n)ᵀ :=
  rfl

/-- The $n^2 \times n^2$ conjugated correlation Jacobian $\Pi_C = A_C^{-1} P_C A_C$ from Theorem 1
(`thm:spectral`, line 620). -/
@[expose]
def piMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  (expJacobian C)⁻¹ * corrJacobian C * expJacobian C

theorem piMatrix_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    piMatrix C = (expJacobian C)⁻¹ * corrJacobian C * expJacobian C :=
  rfl

/-- The $n^2 \times n^2$ half-factor matrix $H_C = P_C N_n (C^{1/2} \otimes C^{1/2})$ from the
proof of Theorem 1 (line 840). -/
@[expose]
def halfFactor {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  corrJacobian C * symmMatrix n * (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C)

theorem halfFactor_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    halfFactor C = corrJacobian C * symmMatrix n * (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C) :=
  rfl

/-- Square factorization $P_C (C \otimes C) N_n P_C' = H_C H_C'$ from the proof of Theorem 1
(line 840). -/
theorem halfFactor_mul_transpose {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) :
    halfFactor C * (halfFactor C)ᵀ =
      corrJacobian C * (C ⊗ₖ C) * symmMatrix n * (corrJacobian C)ᵀ := by
  have hsym_sqrt : (Matrix.covSqrt C)ᵀ = Matrix.covSqrt C := (Matrix.isSymm_covSqrt C).eq
  have hsq_sqrt :
      (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C) * (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C) = C ⊗ₖ C := by
    rw [← Matrix.mul_kronecker_mul, hC.covSqrt_mul_self]
  rw [halfFactor_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_kronecker,
    hsym_sqrt, symmMatrix_transpose]
  calc corrJacobian C * symmMatrix n * (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C) *
        ((Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C) * (symmMatrix n * (corrJacobian C)ᵀ))
    _ = corrJacobian C * symmMatrix n *
          ((Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C) * (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C)) *
          symmMatrix n * (corrJacobian C)ᵀ := by
      simp only [Matrix.mul_assoc]
    _ = corrJacobian C * (symmMatrix n * (C ⊗ₖ C)) * symmMatrix n * (corrJacobian C)ᵀ := by
      rw [hsq_sqrt]; simp only [Matrix.mul_assoc]
    _ = corrJacobian C * (C ⊗ₖ C) * (symmMatrix n * symmMatrix n) * (corrJacobian C)ᵀ := by
      rw [symmMatrix_mul_kronecker_self]; simp only [Matrix.mul_assoc]
    _ = corrJacobian C * (C ⊗ₖ C) * symmMatrix n * (corrJacobian C)ᵀ := by
      rw [symmMatrix_mul_self]

/-- Factorization $V_C = 2(1 + \kappa) H_C H_C'$ of the asymptotic correlation covariance matrix
(Proof of Theorem 1, line 840). -/
theorem asymptoticCovCorr_eq_two_smul_halfFactor_mul_transpose {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) (κ : ℝ) :
    asymptoticCovCorr C κ = (2 * (1 + κ)) • (halfFactor C * (halfFactor C)ᵀ) := by
  rw [asymptoticCovCorr_def, ← two_smul_symmMatrix, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    mul_comm (1 + κ) 2, halfFactor_mul_transpose hC]

/-- Gram factorization $V_\gamma(C) = 2(1 + \kappa)(E_l A_C^{-1} H_C)(E_l A_C^{-1} H_C)'$ of the
GFT asymptotic covariance matrix (Proof of Theorem 1, line 840). -/
theorem avarGft_eq_two_smul_mul_transpose {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosSemidef) (κ : ℝ) :
    avarGft C κ =
      (2 * (1 + κ)) •
        ((elimMatrix n * (expJacobian C)⁻¹ * halfFactor C) *
          (elimMatrix n * (expJacobian C)⁻¹ * halfFactor C)ᵀ) := by
  rw [avarGft_def, asymptoticCovCorr_eq_two_smul_halfFactor_mul_transpose hC,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, expJacobian_inv_transpose]
  simp only [Matrix.mul_assoc]

/-- For a symmetric matrix $C$, the GFT asymptotic covariance matrix $V_\gamma(C)$ is symmetric. -/
theorem isSymm_avarGft {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm) (κ : ℝ) :
    (avarGft C κ).IsSymm := by
  have hcomm :
      (1 + commMatrix n) * (Cᵀ ⊗ₖ Cᵀ) = (C ⊗ₖ C) * (1 + commMatrix n) := by
    rw [hC.eq, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      commMatrix_mul_kronecker_self]
  rw [Matrix.IsSymm, avarGft_def, asymptoticCovCorr_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_transpose,
    expJacobian_inv_transpose, Matrix.transpose_add, Matrix.transpose_one, commMatrix_transpose,
    Matrix.transpose_kronecker, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc elimMatrix n *
        ((expJacobian C)⁻¹ *
          (corrJacobian C * ((1 + commMatrix n) * ((Cᵀ ⊗ₖ Cᵀ) * (corrJacobian C)ᵀ)) *
            ((expJacobian C)⁻¹ * (elimMatrix n)ᵀ)))
    _ = elimMatrix n * (expJacobian C)⁻¹ * corrJacobian C *
          ((1 + commMatrix n) * (Cᵀ ⊗ₖ Cᵀ)) *
          (corrJacobian C)ᵀ * (expJacobian C)⁻¹ * (elimMatrix n)ᵀ := by
      simp only [Matrix.mul_assoc]
    _ = elimMatrix n * (expJacobian C)⁻¹ *
          (corrJacobian C * (C ⊗ₖ C) * (1 + commMatrix n) * (corrJacobian C)ᵀ) *
          (expJacobian C)⁻¹ * (elimMatrix n)ᵀ := by
      rw [hcomm]
      simp only [Matrix.mul_assoc]

/-- For a symmetric matrix $C$, $V_\gamma(C)$ is Hermitian. -/
theorem isHermitian_avarGft {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm) (κ : ℝ) :
    (avarGft C κ).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, (isSymm_avarGft hC κ).eq]

/-- For a positive-semidefinite matrix $C$ and $0 \le 1 + \kappa$, $V_\gamma(C)$ is positive
semidefinite. -/
theorem posSemidef_avarGft {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef)
    {κ : ℝ} (hκ : 0 ≤ 1 + κ) :
    (avarGft C κ).PosSemidef := by
  rw [avarGft_eq_two_smul_mul_transpose hC]
  have hgram :
      ((elimMatrix n * (expJacobian C)⁻¹ * halfFactor C) *
        (elimMatrix n * (expJacobian C)⁻¹ * halfFactor C)ᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (elimMatrix n * (expJacobian C)⁻¹ * halfFactor C)
  exact hgram.smul (by positivity)

/-- Spectral norm identity for $V_\gamma(C)$ (`eq:lamM`, line 842): for a positive-semidefinite
matrix $C$ and $0 \le 1 + \kappa$,
$\|V_\gamma(C)\|_2 = 2(1 + \kappa)\|E_l A_C^{-1} H_C\|_2^2$. -/
theorem l2_opNorm_avarGft_eq {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef)
    {κ : ℝ} (hκ : 0 ≤ 1 + κ) :
    ‖avarGft C κ‖ =
      2 * (1 + κ) * ‖elimMatrix n * (expJacobian C)⁻¹ * halfFactor C‖ ^ 2 := by
  have h2κ : 0 ≤ 2 * (1 + κ) := by positivity
  set M := elimMatrix n * (expJacobian C)⁻¹ * halfFactor C
  rw [avarGft_eq_two_smul_mul_transpose hC, norm_smul, Real.norm_of_nonneg h2κ]
  congr 1
  calc ‖M * Mᵀ‖
    _ = ‖M * Mᴴ‖ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    _ = ‖(Mᴴ)ᴴ * Mᴴ‖ := by rw [Matrix.conjTranspose_conjTranspose]
    _ = ‖Mᴴ‖ * ‖Mᴴ‖ := Matrix.l2_opNorm_conjTranspose_mul_self Mᴴ
    _ = ‖M‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose, sq]

/-- Algebraic factorization of $E_l A_C^{-1} H_C$ in terms of the de-duplication isometry $J'$,
the conjugated Jacobian $\Pi_C = A_C^{-1} P_C A_C$, the symmetrizer $N_n$, and
$A_C^{-1}(C^{1/2} \otimes C^{1/2})$ (Proof of Theorem 1, lines 848–849):
$E_l A_C^{-1} H_C = \tfrac{1}{\sqrt{2}}\,J' \Pi_C N_n A_C^{-1}(C^{1/2} \otimes C^{1/2})$. -/
theorem elimMatrix_mul_expJacobian_inv_mul_halfFactor_eq {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    elimMatrix n * (expJacobian C)⁻¹ * halfFactor C =
      (Real.sqrt 2)⁻¹ •
        ((dedupIsometry n)ᵀ * piMatrix C * symmMatrix n *
          ((expJacobian C)⁻¹ * (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C))) := by
  have hpi :
      piMatrix C * symmMatrix n * (expJacobian C)⁻¹ =
        (expJacobian C)⁻¹ * corrJacobian C * symmMatrix n := by
    calc piMatrix C * symmMatrix n * (expJacobian C)⁻¹
      _ = (expJacobian C)⁻¹ * corrJacobian C * expJacobian C *
            (symmMatrix n * (expJacobian C)⁻¹) := by
        simp only [piMatrix_def, Matrix.mul_assoc]
      _ = (expJacobian C)⁻¹ * corrJacobian C *
            (expJacobian C * (expJacobian C)⁻¹) * symmMatrix n := by
        rw [symmMatrix_mul_expJacobian_inv]
        simp only [Matrix.mul_assoc]
      _ = (expJacobian C)⁻¹ * corrJacobian C * symmMatrix n := by
        rw [expJacobian_mul_inv hC, Matrix.mul_one]
  calc elimMatrix n * (expJacobian C)⁻¹ * halfFactor C
    _ = elimMatrix n * ((expJacobian C)⁻¹ * corrJacobian C * symmMatrix n) *
          (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C) := by
      simp only [halfFactor_def, Matrix.mul_assoc]
    _ = (elimMatrix n * symmMatrix n) *
          ((expJacobian C)⁻¹ * corrJacobian C * symmMatrix n) *
          (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C) := by
      rw [← symmMatrix_mul_expJacobian_inv_mul_corrJacobian_mul_symmMatrix C]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (symmMatrix n) (symmMatrix n), symmMatrix_mul_self]
    _ = (Real.sqrt 2)⁻¹ •
          ((dedupIsometry n)ᵀ *
            (piMatrix C * symmMatrix n * (expJacobian C)⁻¹) *
            (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C)) := by
      rw [elimMatrix_mul_symmMatrix_eq, hpi]
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = (Real.sqrt 2)⁻¹ •
          ((dedupIsometry n)ᵀ * piMatrix C * symmMatrix n *
            ((expJacobian C)⁻¹ * (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C))) := by
      simp only [Matrix.mul_assoc]

/-- Two-step operator norm bound on $E_l A_C^{-1} H_C$ (Proof of Theorem 1, lines 848–850):
for any positive-definite matrix $C$,
$\|E_l A_C^{-1} H_C\|_2 \le \tfrac{1}{\sqrt{2}}\|\Pi_C\|_2$. -/
theorem l2_opNorm_elimMatrix_mul_expJacobian_inv_mul_halfFactor_le {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    ‖elimMatrix n * (expJacobian C)⁻¹ * halfFactor C‖ ≤
      (Real.sqrt 2)⁻¹ * ‖piMatrix C‖ := by
  rw [elimMatrix_mul_expJacobian_inv_mul_halfFactor_eq hC, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg 2))
  have hJ : ‖(dedupIsometry n)ᵀ‖ ≤ 1 := l2_opNorm_dedupIsometry_transpose_le_one n
  have hN : ‖symmMatrix n‖ ≤ 1 := l2_opNorm_symmMatrix_le_one n
  have hA : ‖(expJacobian C)⁻¹ * (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C)‖ ≤ 1 :=
    l2_opNorm_expJacobian_inv_mul_covSqrt_kronecker_le_one hC
  calc ‖(dedupIsometry n)ᵀ * piMatrix C * symmMatrix n *
          ((expJacobian C)⁻¹ * (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C))‖
    _ ≤ ‖(dedupIsometry n)ᵀ * piMatrix C * symmMatrix n‖ *
          ‖(expJacobian C)⁻¹ * (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C)‖ :=
      Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(dedupIsometry n)ᵀ * piMatrix C‖ * ‖symmMatrix n‖) *
          ‖(expJacobian C)⁻¹ * (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C)‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ((‖(dedupIsometry n)ᵀ‖ * ‖piMatrix C‖) * ‖symmMatrix n‖) *
          ‖(expJacobian C)⁻¹ * (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C)‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        (norm_nonneg _)
    _ ≤ ((1 * ‖piMatrix C‖) * 1) * 1 := by
      gcongr
    _ = ‖piMatrix C‖ := by ring

/-- Squared operator norm bound $\|E_l A_C^{-1} H_C\|_2^2 \le \tfrac{1}{2}\|\Pi_C\|_2^2$
(Proof of Theorem 1, line 851). -/
theorem l2_opNorm_elimMatrix_mul_expJacobian_inv_mul_halfFactor_sq_le {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    ‖elimMatrix n * (expJacobian C)⁻¹ * halfFactor C‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖piMatrix C‖ ^ 2 := by
  have hle := l2_opNorm_elimMatrix_mul_expJacobian_inv_mul_halfFactor_le hC
  have hsq :
      ‖elimMatrix n * (expJacobian C)⁻¹ * halfFactor C‖ ^ 2 ≤
        ((Real.sqrt 2)⁻¹ * ‖piMatrix C‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hrhs : ((Real.sqrt 2)⁻¹ * ‖piMatrix C‖) ^ 2 = (1 / 2 : ℝ) * ‖piMatrix C‖ ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt zero_le_two]
    ring
  rwa [hrhs] at hsq

/-- **Theorem 1 (`thm:spectral`, Spectral norm bound)**: for any positive-definite matrix $C$ and
kurtosis parameter $\kappa$ with $0 \le 1 + \kappa$,
$\|V_\gamma(C)\|_2 \le (1 + \kappa)\|\Pi_C\|_2^2$, where $\Pi_C = A_C^{-1} P_C A_C$. -/
theorem l2_opNorm_avarGft_le {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    {κ : ℝ} (hκ : 0 ≤ 1 + κ) :
    ‖avarGft C κ‖ ≤ (1 + κ) * ‖piMatrix C‖ ^ 2 := by
  rw [l2_opNorm_avarGft_eq hC.posSemidef hκ]
  have hsq := l2_opNorm_elimMatrix_mul_expJacobian_inv_mul_halfFactor_sq_le hC
  have h2κ : 0 ≤ 2 * (1 + κ) := by positivity
  calc 2 * (1 + κ) * ‖elimMatrix n * (expJacobian C)⁻¹ * halfFactor C‖ ^ 2
    _ ≤ 2 * (1 + κ) * ((1 / 2 : ℝ) * ‖piMatrix C‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsq h2κ
    _ = (1 + κ) * ‖piMatrix C‖ ^ 2 := by ring

/-- **Theorem 1 (`thm:spectral`, Eigenvalue form)**: for any positive-definite matrix $C$ and
$0 \le 1 + \kappa$, every eigenvalue of $V_\gamma(C)$ is at most $(1 + \kappa)\|\Pi_C\|_2^2$. -/
theorem eigenvalues_avarGft_le {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    {κ : ℝ} (hκ : 0 ≤ 1 + κ) (p : StrictLowerTri n) :
    (isHermitian_avarGft hC.isHermitian κ).eigenvalues p ≤ (1 + κ) * ‖piMatrix C‖ ^ 2 := by
  let hH := isHermitian_avarGft hC.isHermitian κ
  have hle_norm : hH.eigenvalues p ≤ ‖hH.eigenvalues‖ :=
    (le_abs_self _).trans (norm_le_pi_norm hH.eigenvalues p)
  rw [← hH.l2_opNorm_eq_norm_eigenvalues] at hle_norm
  exact hle_norm.trans (l2_opNorm_avarGft_le hC hκ)

/-- For any positive-definite matrix $C$ and $0 \le 1 + \kappa$, the matrix
$((1 + \kappa)\|\Pi_C\|_2^2) I_d - V_\gamma(C)$ is positive semidefinite. -/
theorem posSemidef_smul_one_sub_avarGft {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    {κ : ℝ} (hκ : 0 ≤ 1 + κ) :
    (((1 + κ) * ‖piMatrix C‖ ^ 2) • (1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ) -
      avarGft C κ).PosSemidef := by
  let hH := isHermitian_avarGft hC.isHermitian κ
  set c : ℝ := (1 + κ) * ‖piMatrix C‖ ^ 2
  set U : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ :=
    (hH.eigenvectorUnitary : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ)
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : avarGft C κ = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  have hdiag_smul : c • (1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ) =
      Matrix.diagonal (fun _ ↦ c) := by
    ext p q
    simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  have hrew :
      c • (1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ) - avarGft C κ =
        U * Matrix.diagonal (fun p ↦ c - hH.eigenvalues p) * Uᵀ := by
    rw [hspec, ← Matrix.diagonal_sub, hdiag_smul]
    calc Matrix.diagonal (fun _ ↦ c) - U * Matrix.diagonal hH.eigenvalues * Uᵀ
      _ = U * Matrix.diagonal (fun _ ↦ c) * Uᵀ - U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
        rw [← hdiag_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUt]
      _ = U * (Matrix.diagonal (fun _ ↦ c) - Matrix.diagonal hH.eigenvalues) * Uᵀ := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hrew]
  have hdiag : (Matrix.diagonal (fun p ↦ c - hH.eigenvalues p)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun p ↦ sub_nonneg.mpr (eigenvalues_avarGft_le hC hκ p)
  simpa [conjTranspose_eq_transpose_of_trivial] using hdiag.mul_mul_conjTranspose_same U

/-- Loewner partial order form of the GFT spectral bound: for any positive-definite matrix $C$ and
$0 \le 1 + \kappa$, $V_\gamma(C) \preceq (1 + \kappa)\|\Pi_C\|_2^2 I_d$. -/
theorem avarGft_le_smul_one {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    {κ : ℝ} (hκ : 0 ≤ 1 + κ) :
    avarGft C κ ≤ ((1 + κ) * ‖piMatrix C‖ ^ 2) • 1 := by
  rw [Matrix.le_iff]
  exact posSemidef_smul_one_sub_avarGft hC hκ

/-- At $C = I_n$, the correlation Jacobian equals the off-diagonal projector $I_{n^2} - M_d$. -/
@[simp, grind =]
theorem corrJacobian_one (n : ℕ) :
    corrJacobian (1 : Matrix (Fin n) (Fin n) ℝ) = 1 - diagSelectMatrix n := by
  rw [corrJacobian_eq_one_sub_symmMatrix_mul, Matrix.one_kronecker_one, Matrix.mul_one,
    symmMatrix_mul_diagSelectMatrix]

/-- At $C = I_n$, the conjugated correlation Jacobian $\Pi_{I_n}$ equals $I_{n^2} - M_d$
(Proof of Theorem 1, line 855). -/
@[simp, grind =]
theorem piMatrix_one (n : ℕ) :
    piMatrix (1 : Matrix (Fin n) (Fin n) ℝ) = 1 - diagSelectMatrix n := by
  rw [piMatrix_def, expJacobian_one, inv_one, Matrix.one_mul, Matrix.mul_one, corrJacobian_one]

/-- The Euclidean spectral norm of $M_d$ is at most $1$. -/
theorem l2_opNorm_diagSelectMatrix_le_one (n : ℕ) :
    ‖diagSelectMatrix n‖ ≤ 1 := by
  rw [diagSelectMatrix_def, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun pq ↦ ?_
  split_ifs <;> norm_num

/-- The Euclidean spectral norm of $\Pi_{I_n} = I_{n^2} - M_d$ is at most $1$. -/
theorem l2_opNorm_piMatrix_one_le_one (n : ℕ) :
    ‖piMatrix (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  have hdiag :
      (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) - diagSelectMatrix n =
        Matrix.diagonal fun pq : Fin n × Fin n ↦ if pq.1 = pq.2 then (0 : ℝ) else 1 := by
    rw [← Matrix.diagonal_one, diagSelectMatrix_def, Matrix.diagonal_sub]
    congr 1
    ext pq
    split_ifs <;> ring
  rw [piMatrix_one, hdiag, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun pq ↦ ?_
  split_ifs <;> norm_num

/-- Sharpness of $\|\Pi_{I_n}\|_2 = 1$ for $n \ge 2$ (Proof of Theorem 1, line 855). -/
theorem l2_opNorm_piMatrix_one {n : ℕ} (hn : 2 ≤ n) :
    ‖piMatrix (1 : Matrix (Fin n) (Fin n) ℝ)‖ = 1 := by
  refine le_antisymm (l2_opNorm_piMatrix_one_le_one n) ?_
  let p₀ : Fin n × Fin n := (⟨1, by omega⟩, ⟨0, by omega⟩)
  have hp₀ : piMatrix (1 : Matrix (Fin n) (Fin n) ℝ) p₀ p₀ = 1 := by
    simp [p₀, piMatrix_one, diagSelectMatrix_apply]
  have hle := Matrix.norm_apply_le_l2_opNorm (piMatrix (1 : Matrix (Fin n) (Fin n) ℝ)) p₀ p₀
  simpa [hp₀] using hle

/-- At $C = I_n$, the asymptotic correlation covariance matrix equals
$V_{I_n} = 2(1 + \kappa)(N_n - M_d)$. -/
theorem asymptoticCovCorr_one (n : ℕ) (κ : ℝ) :
    asymptoticCovCorr (1 : Matrix (Fin n) (Fin n) ℝ) κ =
      (2 * (1 + κ)) • (symmMatrix n - diagSelectMatrix n) := by
  rw [asymptoticCovCorr_def, corrJacobian_one, Matrix.one_kronecker_one, Matrix.mul_one,
    ← two_smul_symmMatrix, Matrix.transpose_sub, Matrix.transpose_one, diagSelectMatrix_transpose,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (1 + κ) 2]
  congr 1
  rw [Matrix.sub_mul, Matrix.one_mul, diagSelectMatrix_mul_symmMatrix, Matrix.mul_sub,
    Matrix.mul_one, Matrix.sub_mul, symmMatrix_mul_diagSelectMatrix, diagSelectMatrix_mul_self,
    sub_self, sub_zero]

/-- At $C = I_n$, the GFT asymptotic covariance matrix equals $V_\gamma(I_n) = (1 + \kappa) I_d$
(Proof of Theorem 1, line 856 and Corollary 1, line 653). -/
@[simp, grind =]
theorem avarGft_one (n : ℕ) (κ : ℝ) :
    avarGft (1 : Matrix (Fin n) (Fin n) ℝ) κ = (1 + κ) • 1 := by
  rw [avarGft_def, expJacobian_one, inv_one, Matrix.mul_one, Matrix.mul_one, asymptoticCovCorr_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    elimMatrix_mul_symmMatrix_mul_transpose, elimMatrix_mul_diagSelectMatrix, Matrix.zero_mul,
    sub_zero, smul_smul]
  congr 1
  ring

/-- For $n < 2$, $\Pi_{I_n} = 0$ and $\|\Pi_{I_n}\|_2 = 0$. -/
theorem l2_opNorm_piMatrix_one_of_lt_two {n : ℕ} (hn : n < 2) :
    ‖piMatrix (1 : Matrix (Fin n) (Fin n) ℝ)‖ = 0 := by
  have hPi : piMatrix (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
    ext p q
    have hp : p.1 = p.2 := Fin.ext (by omega)
    simp only [piMatrix_one, Matrix.sub_apply, Matrix.one_apply, diagSelectMatrix_apply, hp,
      and_true, Matrix.zero_apply]
    split_ifs <;> norm_num
  rw [hPi, norm_zero]

/-- Sharpness of the spectral bound of Theorem 1 at $C = I_n$ (lines 628, 854–859):
for all $n \in \mathbb{N}$ and $0 \le 1 + \kappa$,
$\|V_\gamma(I_n)\|_2 = (1 + \kappa)\|\Pi_{I_n}\|_2^2$. -/
theorem l2_opNorm_avarGft_one_eq_bound (n : ℕ) {κ : ℝ} (hκ : 0 ≤ 1 + κ) :
    ‖avarGft (1 : Matrix (Fin n) (Fin n) ℝ) κ‖ =
      (1 + κ) * ‖piMatrix (1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 := by
  by_cases hn : 2 ≤ n
  · have hne : Nonempty (StrictLowerTri n) := nonempty_strictLowerTri_iff.mpr hn
    obtain ⟨p₀⟩ := hne
    have h1 : ‖(1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ)‖ = 1 := by
      refine le_antisymm Matrix.l2_opNorm_one_le ?_
      simpa using
        Matrix.norm_apply_le_l2_opNorm (1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ) p₀ p₀
    rw [avarGft_one, norm_smul, Real.norm_of_nonneg hκ, h1, l2_opNorm_piMatrix_one hn, one_pow]
  · have hlt : n < 2 := by omega
    have hempty : IsEmpty (StrictLowerTri n) := by
      rw [← not_nonempty_iff, nonempty_strictLowerTri_iff]
      exact hn
    have hAvar : avarGft (1 : Matrix (Fin n) (Fin n) ℝ) κ = 0 := Subsingleton.elim _ _
    rw [hAvar, norm_zero, l2_opNorm_piMatrix_one_of_lt_two hlt, zero_pow two_ne_zero, mul_zero]

/-- Exact value $\|V_\gamma(I_n)\|_2 = 1 + \kappa$ for $n \ge 2$ and $0 \le 1 + \kappa$
(Theorem 1, lines 854–859). -/
theorem l2_opNorm_avarGft_one_eq {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 ≤ 1 + κ) :
    ‖avarGft (1 : Matrix (Fin n) (Fin n) ℝ) κ‖ = 1 + κ := by
  rw [l2_opNorm_avarGft_one_eq_bound n hκ, l2_opNorm_piMatrix_one hn, one_pow, mul_one]

end Papers.arxiv_2606_13864
