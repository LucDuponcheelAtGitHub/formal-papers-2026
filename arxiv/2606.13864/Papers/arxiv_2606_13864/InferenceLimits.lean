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

public import Papers.arxiv_2606_13864.AsymptoticNormality
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Papers.arxiv_2606_13864.GaussianSlutsky
import PaperLib.Probability.Distributions.GaussianQuadraticForm
import TauCeti.Probability.Distributions.Gaussian.Affine
import Mathlib.Probability.Independence.InfinitePi

/-!
# Positive Definiteness, Combined Theorem 1, Standardized/Wald Limits, and Witnesses

This module completes the probabilistic and inferential formalization of `arXiv:2606.13864v1`
(*The Generalized Fisher Transformation: Finite-Sample Properties and Inference* by Ilya Archakov
and Peter Reinhard Hansen) under standard Lean axioms:

1. **Rank bound and positive definiteness**: `diagSelectMatrix_mul_corrJacobian_of_isStandardized`,
   the Appendix B rank bound $\mathrm{rank}(V_C) \le n(n - 1)/2$ for both general fourth-moment
   and elliptical correlation covariances, and positive definiteness of $V_\varrho(C)$,
   $V_\phi(C)$, and $V_\gamma(C)$ for positive-definite correlation matrices when $1 + \kappa > 0$.
2. **Full combined Theorem 1 and elliptical Corollary 1**: `theorem_spectral_bound` combining the
   elliptical GFT CLT, spectral/eigenvalue/Loewner bounds, Fréchet Jacobian characterizations of
   $A_C$, $P_C$, and $M_d$, and sharpness at and near $I_n$, together with
   `corollary_secondOrderOrthogonality_elliptical`.
3. **Section 5.1 standardized Slutsky and Section 5.4 Wald $\chi^2_d$ limits**: consistency in
   probability of `sampleCorrSeq`, a general continuous-plug-in Slutsky and Wald $\chi^2_d$ limit
   theorem (`tendstoInDistribution_standardizedStat_of_continuousAt`), and specializations to
   $Z_{\varrho,T}, Z_{\phi,T}, Z_{\gamma,T}$ and $W_{\varrho,T}, W_{\phi,T}, W_{\gamma,T}$ under
   elliptical sampling.
4. **Positivity necessity counterexample and end-to-end non-vacuity witnesses**: an explicit
   sign-flipping diagonal counterexample showing that positivity of diagonal entries is required
   for sample-correlation affine invariance, and a joint Toeplitz witness for $\kappa = 0$ and
   $\kappa = 1/4$ inhabiting all hypotheses of Theorem 1 and the GFT Slutsky/Wald limit theorems.

## Main declarations

* `Papers.«arxiv-2606.13864».diagSelectMatrix_mul_corrJacobian_of_isStandardized`,
  `Papers.«arxiv-2606.13864».rank_asymptoticCovCorrGeneral_le`,
  `Papers.«arxiv-2606.13864».rank_asymptoticCovCorr_le`,
  `Papers.«arxiv-2606.13864».posDef_avarRho`,
  `Papers.«arxiv-2606.13864».posDef_avarPhi`,
  `Papers.«arxiv-2606.13864».posDef_avarGft`: rank bound of $V_C$ and positive definiteness of
  $V_\varrho(C)$, $V_\phi(C)$, and $V_\gamma(C)$.
* `Papers.«arxiv-2606.13864».theorem_spectral_bound`,
  `Papers.«arxiv-2606.13864».corollary_secondOrderOrthogonality_elliptical`: combined Theorem 1
  (`thm:spectral`) and elliptical Corollary 1 (`cor:secondorderorthogonality`).
* `Papers.«arxiv-2606.13864».tendsto_measureReal_norm_sub_ge_sampleCorr_general`,
  `Papers.«arxiv-2606.13864».tendsto_measureReal_norm_sub_ge_sampleCorr_elliptical`,
  `Papers.«arxiv-2606.13864».tendstoInDistribution_standardizedStat_of_continuousAt`,
  `Papers.«arxiv-2606.13864».tendstoInDistribution_zStatRho_elliptical`,
  `Papers.«arxiv-2606.13864».tendstoInDistribution_waldStatRho_elliptical`,
  `Papers.«arxiv-2606.13864».tendstoInDistribution_zStatPhi_elliptical`,
  `Papers.«arxiv-2606.13864».tendstoInDistribution_waldStatPhi_elliptical`,
  `Papers.«arxiv-2606.13864».tendstoInDistribution_zStatGft_elliptical`,
  `Papers.«arxiv-2606.13864».tendstoInDistribution_waldStatGft_elliptical`: consistency, Section 5.1
  standardized limits, and Section 5.4 $\chi^2_d$ Wald limits.
* `Papers.«arxiv-2606.13864».sampleCorr_affine_diag_counterexample`,
  `Papers.«arxiv-2606.13864».exists_theorem_spectral_bound_toeplitz_witness`: diagonal sign-flip
  counterexample and joint Gaussian/non-Gaussian Toeplitz non-vacuity witnesses.

## Source correspondence

* `GFTfinitesample.tex` (`arXiv:2606.13864v1`):
  * Section 2 (line 132): diagonal scale-invariance sign condition.
  * Section 4.1 (Theorem 1, lines 613–629) and Appendix A (lines 854–859): Theorem 1.
  * Section 4.2 (Corollary 1, lines 646–656): Corollary 1.
  * Section 5.1 (Eq. (3), lines 669–678) and Section 5.4 (lines 708–714): standardized
    normal and Wald $\chi^2_d$ asymptotic distributions.
  * Appendix B (line 898): rank bound $\mathrm{rank}(V_C) \le n(n - 1) / 2$.

## Formalization notes

* `GFTfinitesample.tex:132` (`arXiv:2606.13864v1`) states that $Y = D X + b$ preserves the
  correlation matrix and sample correlation matrix for any nonsingular diagonal matrix $D$.
  `sampleCorr_affine_diag_counterexample` and `popCorr_affine_diag_counterexample` prove that
  opposite-sign diagonal entries ($D = \mathrm{diag}(-1, 1)$) flip off-diagonal correlations even
  when $\Sigma$ and $\hat{\Sigma}$ are positive definite, while `sampleCorr_affine_diag`,
  `sampleCorrSeq_affine_diag`, `popCorr_affine_diag`, `sampleCorr_affine_diag_of_mul_pos`, and
  `popCorr_affine_diag_of_mul_pos` prove the sharp invariance under positive (and more generally
  same-sign nonzero, $d_i d_j > 0$) diagonal scalings.
* `GFTfinitesample.tex:628,854–856` (`thm:spectral`, `arXiv:2606.13864v1`): in
  `theorem_spectral_bound`, the bound sharpness identities
  $\|V_\gamma(I_n)\|_2 = (1 + \kappa)\|\Pi_{I_n}\|_2^2$ and
  $\|V_\gamma(I_n + \Delta)\|_2 \to (1 + \kappa)\|\Pi_{I_n}\|_2^2$ hold for all $n \in \mathbb{N}$,
  whereas $\|\Pi_{I_n + \Delta}\|_2 \to 1$ carries the sharp dimension guard `2 ≤ n` (since
  $d = n(n - 1)/2 = 0$ and $\Pi_{I_n} = 0$ for $n < 2$).
-/

public section

noncomputable section

open Matrix Filter Topology Asymptotics MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Kronecker ENNReal MatrixOrder RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_13864

/-! ### 1. Rank Bound of $V_C$ and Positive Definiteness of $V_\varrho, V_\phi, V_\gamma$ -/

/-- For any standardized matrix $C$ ($C_{ii} = 1$), $M_d P_C = 0$. -/
theorem diagSelectMatrix_mul_corrJacobian_of_isStandardized {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsStandardized) :
    diagSelectMatrix n * corrJacobian C = 0 := by
  ext ⟨j, i⟩ ⟨b, a⟩
  rw [diagSelectMatrix_def, Matrix.diagonal_mul, Matrix.zero_apply]
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, one_mul, corrJacobian_def, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, diagSelectMatrix_def, Matrix.mul_diagonal]
    have hmul :
        (((1 + commMatrix n) * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C)) (j, j) (b, a)) =
          2 * (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C) (j, j) (b, a)) := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
      have hcomm :
          (commMatrix n * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C)) (j, j) (b, a) =
            ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C) (j, j) (b, a) := by
        rw [commMatrix_def, Matrix.kroneckerComm_mul]; rfl
      rw [hcomm]; ring
    rw [hmul]
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte, mul_one, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq,
        and_self]
      by_cases hjb : j = b
      · subst hjb; simp [hC j]
      · simp [hjb]
    · have hne : (j, j) ≠ (b, a) := fun h ↦
        hba ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
      simp [hba, hne]
  · simp [hji]

/-- Reconstruction of any matrix whose columns represent symmetric zero-diagonal matrices from its
lower-triangular elimination. -/
private lemma two_smul_symmMatrix_mul_elimMatrix_transpose_mul {n : ℕ} {α : Type*}
    {M : Matrix (Fin n × Fin n) α ℝ} (hcomm : commMatrix n * M = M)
    (hdiag : diagSelectMatrix n * M = 0) :
    ((2 : ℝ) • (symmMatrix n * (elimMatrix n)ᵀ)) * (elimMatrix n * M) = M := by
  have hM_sym : ∀ i j q, M (i, j) q = M (j, i) q := fun i j q ↦ by
    have h := congrFun (congrFun hcomm (i, j)) q
    rw [commMatrix_def, Matrix.kroneckerComm_mul] at h
    simpa using h.symm
  have hM_diag : ∀ i q, M (i, i) q = 0 := fun i q ↦ by
    have h := congrFun (congrFun hdiag (i, i)) q
    simpa [diagSelectMatrix_def, Matrix.diagonal_mul] using h
  have helim_mul : ∀ (b a : Fin n) (q : α),
      (((elimMatrix n)ᵀ * (elimMatrix n * M)) (b, a) q) = if b < a then M (b, a) q else 0 := by
    intro b a q
    rw [Matrix.mul_apply]
    by_cases hba : b < a
    · let p₀ : StrictLowerTri n := ⟨(a, b), hba⟩
      rw [Finset.sum_eq_single p₀]
      · simp only [Matrix.transpose_apply, elimMatrix_apply]
        have hp₀_eq : (p₀.1.2, p₀.1.1) = (b, a) := rfl
        simp only [hp₀_eq, ↓reduceIte, one_mul]
        rw [Matrix.mul_apply, Finset.sum_eq_single (b, a)]
        · simp [elimMatrix_apply, hp₀_eq, hba]
        · intro r _ hr
          have hne' : (p₀.1.2, p₀.1.1) ≠ r := hp₀_eq ▸ hr.symm
          simp [elimMatrix_apply, hne']
        · simp
      · intro p _ hp
        have hne : (b, a) ≠ (p.1.2, p.1.1) := by
          intro h
          apply hp
          exact Subtype.ext (Prod.ext (Prod.mk.inj h).2.symm (Prod.mk.inj h).1.symm)
        simp [Matrix.transpose_apply, elimMatrix_apply, hne.symm]
      · simp
    · simp only [hba, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hne : (b, a) ≠ (p.1.2, p.1.1) := by
        intro h
        have h1 : b = p.1.2 := (Prod.mk.inj h).1
        have h2 : a = p.1.1 := (Prod.mk.inj h).2
        exact hba (h1 ▸ h2 ▸ p.2)
      simp [Matrix.transpose_apply, elimMatrix_apply, hne.symm]
  have hrew : ((2 : ℝ) • (symmMatrix n * (elimMatrix n)ᵀ)) * (elimMatrix n * M) =
      (1 + commMatrix n) * ((elimMatrix n)ᵀ * (elimMatrix n * M)) := by
    rw [← Matrix.smul_mul, two_smul_symmMatrix, Matrix.mul_assoc]
  rw [hrew]
  ext ⟨j, i⟩ q
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, commMatrix_def, Matrix.kroneckerComm_mul]
  change ((elimMatrix n)ᵀ * (elimMatrix n * M)) (j, i) q +
      ((elimMatrix n)ᵀ * (elimMatrix n * M)) (i, j) q = M (j, i) q
  rw [helim_mul j i q, helim_mul i j q]
  rcases lt_trichotomy j i with hlt | heq | hgt
  · have hngt : ¬i < j := not_lt_of_gt hlt
    simp [hlt, hngt]
  · subst heq; simp [hM_diag]
  · have hnlt : ¬j < i := not_lt_of_gt hgt
    simp [hnlt, hgt, hM_sym]

/-- Helper rank bound for any $n^2 \times n^2$ matrix whose columns are vectorized symmetric
zero-diagonal matrices. -/
private lemma rank_le_of_commMatrix_of_diagSelectMatrix {n : ℕ}
    {M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    (hcomm : commMatrix n * M = M) (hdiag : diagSelectMatrix n * M = 0) :
    M.rank ≤ n * (n - 1) / 2 := by
  rw [← two_smul_symmMatrix_mul_elimMatrix_transpose_mul hcomm hdiag]
  calc (((2 : ℝ) • (symmMatrix n * (elimMatrix n)ᵀ)) * (elimMatrix n * M)).rank
    _ ≤ (elimMatrix n * M).rank := Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card (StrictLowerTri n) := Matrix.rank_le_card_height _
    _ = n * (n - 1) / 2 := card_strictLowerTri n

/-- **Appendix B rank bound (general fourth moments, line 898)**: for a correlation matrix $C$
and any fourth-moment tensor $\kappa_4$ symmetric in its first two indices,
$\mathrm{rank}(V_C) \le n(n - 1) / 2$. -/
theorem rank_asymptoticCovCorrGeneral_le {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrelationMatrix C) {κ₄ : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hκ : ∀ i j k l, κ₄ j i k l = κ₄ i j k l) :
    (asymptoticCovCorrGeneral C κ₄).rank ≤ n * (n - 1) / 2 := by
  refine rank_le_of_commMatrix_of_diagSelectMatrix ?_ ?_
  · ext ⟨j, i⟩ ⟨l, k⟩
    rw [commMatrix_def, Matrix.kroneckerComm_mul]
    change asymptoticCovCorrGeneral C κ₄ (i, j) (l, k) =
      asymptoticCovCorrGeneral C κ₄ (j, i) (l, k)
    simp only [asymptoticCovCorrGeneral_apply]
    have hCji : C j i = C i j := by simpa using congrFun (congrFun hC.isSymm i) j
    rw [hκ i j k l, hκ i j k k, hκ i j l l, hCji]
    ring
  · rw [asymptoticCovCorrGeneral_eq_corrJacobian_mul hC.isSymm κ₄, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, diagSelectMatrix_mul_corrJacobian_of_isStandardized hC.isStandardized,
      Matrix.zero_mul, Matrix.zero_mul]

/-- **Appendix B rank bound (elliptical case, line 898)**: for any correlation matrix $C$ and
kurtosis parameter $\kappa$, $\mathrm{rank}(V_C) \le n(n - 1) / 2$. -/
theorem rank_asymptoticCovCorr_le {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrelationMatrix C) (κ : ℝ) :
    (asymptoticCovCorr C κ).rank ≤ n * (n - 1) / 2 := by
  refine rank_le_of_commMatrix_of_diagSelectMatrix ?_ ?_
  · have hsym : symmMatrix n * asymptoticCovCorr C κ = asymptoticCovCorr C κ := by
      have h1 : symmMatrix n * (1 + commMatrix n) = 1 + commMatrix n := by
        rw [← two_smul_symmMatrix, Matrix.mul_smul, symmMatrix_mul_self]
      have h2 : symmMatrix n * (C ⊗ₖ C) = (C ⊗ₖ C) * symmMatrix n := by
        rw [symmMatrix_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
          Matrix.one_mul, Matrix.mul_one, commMatrix_mul_kronecker_self]
      rw [asymptoticCovCorr_def, Matrix.mul_smul]
      congr 1
      calc symmMatrix n * (corrJacobian C * (C ⊗ₖ C) * (1 + commMatrix n) * (corrJacobian C)ᵀ)
        _ = corrJacobian C * (C ⊗ₖ C) * (symmMatrix n * (1 + commMatrix n)) *
              (corrJacobian C)ᵀ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (symmMatrix n) (corrJacobian C), symmMatrix_mul_corrJacobian,
            Matrix.mul_assoc (corrJacobian C), ← Matrix.mul_assoc (symmMatrix n) (C ⊗ₖ C), h2,
            Matrix.mul_assoc (C ⊗ₖ C)]
        _ = corrJacobian C * (C ⊗ₖ C) * (1 + commMatrix n) * (corrJacobian C)ᵀ := by rw [h1]
    rw [← hsym, ← Matrix.mul_assoc, commMatrix_mul_symmMatrix]
  · rw [asymptoticCovCorr_def, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, diagSelectMatrix_mul_corrJacobian_of_isStandardized hC.isStandardized,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, smul_zero]

/-- Symmetry of `avarRho C κ` for any symmetric matrix $C$. -/
private lemma isSymm_avarRho {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm) (κ : ℝ) :
    (avarRho C κ).IsSymm := by
  have hcomm : (1 + commMatrix n) * (Cᵀ ⊗ₖ Cᵀ) = (C ⊗ₖ C) * (1 + commMatrix n) := by
    rw [hC.eq, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      commMatrix_mul_kronecker_self]
  rw [Matrix.IsSymm, avarRho_def, asymptoticCovCorr_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_transpose,
    Matrix.transpose_add, Matrix.transpose_one, commMatrix_transpose, Matrix.transpose_kronecker,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc elimMatrix n *
        (corrJacobian C * ((1 + commMatrix n) * ((Cᵀ ⊗ₖ Cᵀ) * (corrJacobian C)ᵀ)) *
          (elimMatrix n)ᵀ)
    _ = elimMatrix n * corrJacobian C * ((1 + commMatrix n) * (Cᵀ ⊗ₖ Cᵀ)) *
          (corrJacobian C)ᵀ * (elimMatrix n)ᵀ := by simp only [Matrix.mul_assoc]
    _ = elimMatrix n * (corrJacobian C * (C ⊗ₖ C) * (1 + commMatrix n) * (corrJacobian C)ᵀ) *
          (elimMatrix n)ᵀ := by rw [hcomm]; simp only [Matrix.mul_assoc]

/-- Symmetry of `avarPhi C κ` for any symmetric matrix $C$. -/
private lemma isSymm_avarPhi {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm) (κ : ℝ) :
    (avarPhi C κ).IsSymm := by
  rw [Matrix.IsSymm, avarPhi_def, Matrix.transpose_mul, Matrix.transpose_mul,
    fisherJacobianDiag_def, Matrix.diagonal_transpose, ← fisherJacobianDiag_def,
    (isSymm_avarRho hC κ).eq, Matrix.mul_assoc]

/-- Positive-definiteness criterion for scaled Gram matrices $c \, A A'$. -/
private lemma posDef_smul_mul_transpose_of_ker {d m : Type*} [Fintype d]
    [Fintype m] {A : Matrix d m ℝ} {c : ℝ} (hc : 0 < c)
    (hker : ∀ v : d → ℝ, Aᵀ *ᵥ v = 0 → v = 0) :
    (c • (A * Aᵀ)).PosDef := by
  classical
  have hH : (c • (A * Aᵀ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hH, fun v hv ↦ ?_⟩
  have hquad : star v ⬝ᵥ (c • (A * Aᵀ)) *ᵥ v = c * ((Aᵀ *ᵥ v) ⬝ᵥ (Aᵀ *ᵥ v)) := by
    rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hquad]
  have hu : Aᵀ *ᵥ v ≠ 0 := fun h ↦ hv (hker v h)
  have hpos : 0 < (Aᵀ *ᵥ v) ⬝ᵥ (Aᵀ *ᵥ v) := by
    obtain ⟨i, hi⟩ : ∃ i, (Aᵀ *ᵥ v) i ≠ 0 := Function.ne_iff.mp hu
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _)
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  exact mul_pos hc hpos

/-- Left-cancellation of $C^{1/2} \otimes C^{1/2}$ from $(H_C)' u = 0$ when $C \succ 0$. -/
private lemma symmMatrix_mulVec_corrJacobian_transpose_eq_zero_of_halfFactor_transpose
    {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) {u : Fin n × Fin n → ℝ}
    (hu : (halfFactor C)ᵀ *ᵥ u = 0) :
    symmMatrix n *ᵥ ((corrJacobian C)ᵀ *ᵥ u) = 0 := by
  have hsym_sqrt : (Matrix.covSqrt C)ᵀ = Matrix.covSqrt C := (Matrix.isSymm_covSqrt C).eq
  rw [halfFactor_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_kronecker,
    hsym_sqrt, symmMatrix_transpose] at hu
  have hu' :
      (Matrix.covSqrt C ⊗ₖ Matrix.covSqrt C) *ᵥ (symmMatrix n *ᵥ ((corrJacobian C)ᵀ *ᵥ u)) = 0 := by
    simpa only [Matrix.mulVec_mulVec] using hu
  have hinv := congrArg ((Matrix.posDefInvSqrt C ⊗ₖ Matrix.posDefInvSqrt C) *ᵥ ·) hu'
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
    hC.posDefInvSqrt_mul_covSqrt, Matrix.one_kronecker_one, Matrix.one_mulVec] at hinv
  exact hinv

/-- **Positive definiteness of $V_\varrho(C)$**: for any positive-definite correlation matrix $C$
and kurtosis parameter $\kappa$ with $1 + \kappa > 0$, $V_\varrho(C) \succ 0$. -/
theorem posDef_avarRho {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCorrelationMatrix C)
    {κ : ℝ} (hκ : 0 < 1 + κ) :
    (avarRho C κ).PosDef := by
  have hgram :
      avarRho C κ =
        (2 * (1 + κ)) • ((elimMatrix n * halfFactor C) * (elimMatrix n * halfFactor C)ᵀ) := by
    rw [avarRho_def, asymptoticCovCorr_eq_two_smul_halfFactor_mul_transpose hC.posSemidef κ,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hgram]
  refine posDef_smul_mul_transpose_of_ker (by positivity) fun v hv ↦ ?_
  rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec] at hv
  have hker := symmMatrix_mulVec_corrJacobian_transpose_eq_zero_of_halfFactor_transpose
    hC.posDef hv
  let w : Fin n × Fin n → ℝ := (2 : ℝ) • (symmMatrix n *ᵥ ((elimMatrix n)ᵀ *ᵥ v))
  have hw_sym : symmMatrix n *ᵥ w = w := by
    dsimp [w]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, symmMatrix_mul_self]
  have hw_diag : diagSelectMatrix n *ᵥ w = 0 := by
    dsimp [w]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      diagSelectMatrix_mul_symmMatrix, diagSelectMatrix_mul_elimMatrix_transpose,
      Matrix.zero_mulVec, smul_zero]
  have hw_corr : corrJacobian C *ᵥ w = w := by
    rw [corrJacobian_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, hw_diag, Matrix.mulVec_zero, smul_zero, sub_zero]
  have hw_elim : elimMatrix n *ᵥ w = v := by
    dsimp [w]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      elimMatrix_mul_symmMatrix_mul_transpose, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
    norm_num
  have hdot : v ⬝ᵥ v = 0 := by
    calc v ⬝ᵥ v
      _ = (elimMatrix n *ᵥ (corrJacobian C *ᵥ (symmMatrix n *ᵥ w))) ⬝ᵥ v := by
        rw [hw_sym, hw_corr, hw_elim]
      _ = w ⬝ᵥ (symmMatrix n *ᵥ ((corrJacobian C)ᵀ *ᵥ ((elimMatrix n)ᵀ *ᵥ v))) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, symmMatrix_transpose]
        rfl
      _ = 0 := by rw [hker, dotProduct_zero]
  exact dotProduct_self_eq_zero.mp hdot

/-- **Positive definiteness of $V_\phi(C)$**: for any positive-definite correlation matrix $C$
and kurtosis parameter $\kappa$ with $1 + \kappa > 0$, $V_\phi(C) \succ 0$. -/
theorem posDef_avarPhi {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCorrelationMatrix C)
    {κ : ℝ} (hκ : 0 < 1 + κ) :
    (avarPhi C κ).PosDef := by
  have hdet : IsUnit (fisherJacobianDiag C).det := by
    rw [fisherJacobianDiag_def, Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro p _
    exact inv_ne_zero (hC.one_sub_sq_vecl_pos p).ne'
  have hu : IsUnit (fisherJacobianDiag C) := Matrix.isUnit_iff_isUnit_det _ |>.mpr hdet
  have hform :
      avarPhi C κ = fisherJacobianDiag C * avarRho C κ * star (fisherJacobianDiag C) := by
    rw [avarPhi_def, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      fisherJacobianDiag_def, Matrix.diagonal_transpose]
  rw [hform]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hu).mpr (posDef_avarRho hC hκ)

/-- **Positive definiteness of $V_\gamma(C)$**: for any positive-definite correlation matrix $C$
and kurtosis parameter $\kappa$ with $1 + \kappa > 0$, $V_\gamma(C) \succ 0$. -/
theorem posDef_avarGft {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCorrelationMatrix C)
    {κ : ℝ} (hκ : 0 < 1 + κ) :
    (avarGft C κ).PosDef := by
  rw [avarGft_eq_two_smul_mul_transpose hC.posSemidef κ]
  refine posDef_smul_mul_transpose_of_ker (by positivity) fun v hv ↦ ?_
  rw [Matrix.transpose_mul, Matrix.transpose_mul, expJacobian_inv_transpose,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hv
  have hker := symmMatrix_mulVec_corrJacobian_transpose_eq_zero_of_halfFactor_transpose
    hC.posDef hv
  let B : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun d i ↦ (expJacobian C *ᵥ (Matrix.diagonal d).vec) (i, i)
      map_add' := fun d₁ d₂ ↦ by
        ext i
        have hdiag : (Matrix.diagonal (d₁ + d₂)).vec =
            (Matrix.diagonal d₁).vec + (Matrix.diagonal d₂).vec := by
          ext ⟨a, b⟩; by_cases hba : b = a <;> simp [Matrix.vec, hba]
        rw [hdiag, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply]
      map_smul' := fun c d ↦ by
        ext i
        have hdiag : (Matrix.diagonal (c • d)).vec = c • (Matrix.diagonal d).vec := by
          ext ⟨a, b⟩; by_cases hba : b = a <;> simp [Matrix.vec, hba]
        rw [hdiag, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, smul_eq_mul] }
  have hB_inj : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).mpr fun d hd ↦ ?_
    have hdot_diag :
        (Matrix.diagonal d).vec ⬝ᵥ (expJacobian C *ᵥ (Matrix.diagonal d).vec) = d ⬝ᵥ B d := by
      simp only [dotProduct, Matrix.vec, B, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · simp
    have hzero : (Matrix.diagonal d).vec ⬝ᵥ (expJacobian C *ᵥ (Matrix.diagonal d).vec) = 0 := by
      rw [hdot_diag, hd, dotProduct_zero]
    have hvec0 : (Matrix.diagonal d).vec = 0 := by
      by_contra hne
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp (posDef_expJacobian hC.posDef)).2 hne
      rw [star_trivial] at hpos
      linarith
    ext i
    have hi := congrFun hvec0 (i, i)
    simpa [Matrix.vec, Matrix.diagonal_apply] using hi
  have hB_surj : Function.Surjective B := LinearMap.injective_iff_surjective.mp hB_inj
  let w₀ : Fin n × Fin n → ℝ := (2 : ℝ) • (symmMatrix n *ᵥ ((elimMatrix n)ᵀ *ᵥ v))
  obtain ⟨d, hd⟩ := hB_surj (fun i ↦ -(expJacobian C *ᵥ w₀) (i, i))
  let x : Fin n × Fin n → ℝ := expJacobian C *ᵥ (w₀ + (Matrix.diagonal d).vec)
  have hx_diag : diagSelectMatrix n *ᵥ x = 0 := by
    ext ⟨j, i⟩
    rw [diagSelectMatrix_def, Matrix.mulVec_diagonal, Pi.zero_apply]
    by_cases hji : j = i
    · subst hji
      have hdi := congrFun hd j
      simp only [B, LinearMap.coe_mk, AddHom.coe_mk] at hdi
      simp only [x, ↓reduceIte, one_mul, Matrix.mulVec_add, Pi.add_apply, hdi, add_neg_cancel]
    · simp [hji]
  have hx_corr : corrJacobian C *ᵥ x = x := by
    rw [corrJacobian_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, hx_diag, Matrix.mulVec_zero, smul_zero, sub_zero]
  have hx_sym : symmMatrix n *ᵥ x = x := by
    have hw₀_sym : symmMatrix n *ᵥ w₀ = w₀ := by
      dsimp [w₀]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, symmMatrix_mul_self]
    have hd_sym : symmMatrix n *ᵥ (Matrix.diagonal d).vec = (Matrix.diagonal d).vec :=
      symmMatrix_mulVec_vec_of_isSymm (Matrix.diagonal_transpose d)
    dsimp [x]
    rw [Matrix.mulVec_mulVec, symmMatrix_mul_expJacobian, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_add, hw₀_sym, hd_sym]
  have hx_elim : elimMatrix n *ᵥ ((expJacobian C)⁻¹ *ᵥ x) = v := by
    have hinvx : (expJacobian C)⁻¹ *ᵥ x = w₀ + (Matrix.diagonal d).vec := by
      dsimp [x]
      rw [Matrix.mulVec_mulVec, expJacobian_inv_mul hC.posDef, Matrix.one_mulVec]
    have hw₀_elim : elimMatrix n *ᵥ w₀ = v := by
      dsimp [w₀]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        elimMatrix_mul_symmMatrix_mul_transpose, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
      norm_num
    rw [hinvx, Matrix.mulVec_add, hw₀_elim, elimMatrix_mulVec_vec, vecl_diagonal, add_zero]
  have hdot : v ⬝ᵥ v = 0 := by
    calc v ⬝ᵥ v
      _ = (elimMatrix n *ᵥ ((expJacobian C)⁻¹ *ᵥ (corrJacobian C *ᵥ (symmMatrix n *ᵥ x)))) ⬝ᵥ v :=
        by rw [hx_sym, hx_corr, hx_elim]
      _ = x ⬝ᵥ (symmMatrix n *ᵥ ((corrJacobian C)ᵀ *ᵥ
            ((expJacobian C)⁻¹ *ᵥ ((elimMatrix n)ᵀ *ᵥ v)))) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          expJacobian_inv_transpose, symmMatrix_transpose]
        rfl
      _ = 0 := by rw [hker, dotProduct_zero]
  exact dotProduct_self_eq_zero.mp hdot

/-! ### 2. Combined Theorem 1 (`thm:spectral`) and Elliptical Corollary 1 -/

/-- **Theorem 1 (`thm:spectral`, full combined statement)**: for iid elliptical observations
$X_t \sim E(0, \Sigma, \kappa)$ with $\Sigma \succ 0$ and implied correlation matrix
$C = \mathrm{covToCorr}(\Sigma)$:
1. $\sqrt{T}(\hat{\gamma}_T - \gamma) \xrightarrow{d} \mathcal{N}(0, V_\gamma(C))$,
2. $\|V_\gamma(C)\|_2 \le (1 + \kappa)\|\Pi_C\|_2^2$, $\lambda_p(V_\gamma(C)) \le
   (1 + \kappa)\|\Pi_C\|_2^2$, and $V_\gamma(C) \preceq (1 + \kappa)\|\Pi_C\|_2^2 I_d$,
3. $A_C$, $P_C$, and $M_d$ are the Fréchet Jacobians of $\mathrm{vec}(\exp(\mathrm{mat}(\cdot)))$
   at $\mathrm{vec}(\log C)$, $\mathrm{vec}(\mathrm{covToCorr}(\mathrm{mat}(\cdot)))$ at
   $\mathrm{vec}(C)$, and diagonal extraction $\mathrm{vec}(M) \mapsto \mathrm{vec}(\mathrm{diag}
   M)$,
4. Sharpness at and near $I_n$:
   $\|V_\gamma(I_n)\|_2 = (1 + \kappa)\|\Pi_{I_n}\|_2^2$,
   $\|V_\gamma(I_n + \Delta)\|_2 \to (1 + \kappa)\|\Pi_{I_n}\|_2^2$,
   $A_{I_n + \Delta} \to I_{n^2}$, and for $n \ge 2$, $\|\Pi_{I_n + \Delta}\|_2 \to 1$ as
   $\Delta \to 0$. -/
theorem theorem_spectral_bound {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    {Z : Ω' → EuclideanSpace ℝ (StrictLowerTri n)}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hEll : IsEllipticalZeroMean S κ (P.map (X 0))) (hS : S.PosDef)
    (hZ : HasLaw Z (multivariateGaussian 0 (avarGft (Matrix.covToCorr S) κ)) P') :
    let C := Matrix.covToCorr S
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) •
        WithLp.toLp 2 (gftVec (sampleCorrSeq X T ω) - gftVec C))
      atTop Z (fun _ ↦ P) P' ∧
    ‖avarGft C κ‖ ≤ (1 + κ) * ‖piMatrix C‖ ^ 2 ∧
    (∀ p : StrictLowerTri n,
      (isHermitian_avarGft (isCorrelationMatrix_covToCorr hS).isSymm κ).eigenvalues p ≤
        (1 + κ) * ‖piMatrix C‖ ^ 2) ∧
    avarGft C κ ≤ ((1 + κ) * ‖piMatrix C‖ ^ 2) • 1 ∧
    HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦ vecToEuclid (NormedSpace.exp (euclidToMat v)))
      (LinearMap.toContinuousLinearMap (expJacobian C).toEuclideanLin)
      (vecToEuclid (matrixLog C)) ∧
    HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦ vecToEuclid (Matrix.covToCorr (euclidToMat v)))
      (LinearMap.toContinuousLinearMap (corrJacobian C).toEuclideanLin)
      (vecToEuclid C) ∧
    (∀ M : Matrix (Fin n) (Fin n) ℝ, diagSelectMatrix n *ᵥ M.vec = (Matrix.diagonal M.diag).vec) ∧
    ‖avarGft (1 : Matrix (Fin n) (Fin n) ℝ) κ‖ =
      (1 + κ) * ‖piMatrix (1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ∧
    Tendsto
      (fun Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} ↦
        ‖avarGft (1 + Δ.1) κ‖)
      (𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩)
      (𝓝 ((1 + κ) * ‖piMatrix (1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2)) ∧
    Tendsto
      (fun Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} ↦
        expJacobian (1 + Δ.1))
      (𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩)
      (𝓝 1) ∧
    (2 ≤ n →
      Tendsto
        (fun Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} ↦
          ‖piMatrix (1 + Δ.1)‖)
        (𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩)
        (𝓝 1)) := by
  dsimp only
  set C := Matrix.covToCorr S
  have hC : IsCorrelationMatrix C := isCorrelationMatrix_covToCorr hS
  have hκ_of_pos : 1 ≤ n → 0 ≤ 1 + κ := fun hn ↦ by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact hEll.one_add_kurtosis_nonneg
  refine ⟨tendstoInDistribution_gftVec_elliptical hindep hident hEll hS hZ, ?_, ?_, ?_,
    hasFDerivAt_vecToEuclid_exp_matrixLog hC.posDef, hasFDerivAt_covToCorr_vecToEuclid hC,
    diagSelectMatrix_mulVec_vec, ?_, ?_,
    tendsto_expJacobian_one n, fun hn ↦ tendsto_l2_opNorm_piMatrix_one hn⟩
  · cases n with
    | zero =>
      have h1 : avarGft C κ = 0 := Subsingleton.elim _ _
      have h2 : piMatrix C = 0 := Subsingleton.elim _ _
      change ‖avarGft C κ‖ ≤ (1 + κ) * ‖piMatrix C‖ ^ 2
      rw [h1, h2]
      simp
    | succ m =>
      exact l2_opNorm_avarGft_le hC.posDef (hκ_of_pos (Nat.succ_pos m))
  · intro p
    cases n with
    | zero => exact Fin.elim0 p.1.1
    | succ m => exact eigenvalues_avarGft_le hC.posDef (hκ_of_pos (Nat.succ_pos m)) p
  · cases n with
    | zero =>
      rw [Matrix.le_iff]
      refine ⟨?_, fun x ↦ ?_⟩
      · exact Subsingleton.elim _ _
      · have hx : x = 0 := Subsingleton.elim _ _
        simp [hx]
    | succ m =>
      exact avarGft_le_smul_one hC.posDef (hκ_of_pos (Nat.succ_pos m))
  · cases n with
    | zero =>
      have h1 : avarGft (1 : Matrix (Fin 0) (Fin 0) ℝ) κ = 0 := Subsingleton.elim _ _
      have h2 : piMatrix (1 : Matrix (Fin 0) (Fin 0) ℝ) = 0 := Subsingleton.elim _ _
      simp [h1, h2]
    | succ m =>
      exact l2_opNorm_avarGft_one_eq_bound (Nat.succ m) (hκ_of_pos (Nat.succ_pos m))
  · cases n with
    | zero =>
      have h0 :
          (fun Δ : {M : Matrix (Fin 0) (Fin 0) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} ↦
            ‖avarGft (1 + Δ.1) κ‖) = fun _ ↦ 0 := by
        funext Δ
        have h1 : avarGft (1 + Δ.1) κ = 0 := Subsingleton.elim _ _
        rw [h1, norm_zero]
      have h2 : piMatrix (1 : Matrix (Fin 0) (Fin 0) ℝ) = 0 := Subsingleton.elim _ _
      simp [h0, h2]
    | succ m =>
      exact tendsto_l2_opNorm_avarGft_one (Nat.succ m) (hκ_of_pos (Nat.succ_pos m))

/-- **Elliptical Corollary 1 (`cor:secondorderorthogonality`)**: links the Theorem 1 elliptical
sampling hypotheses directly to the three coordinate CLTs ($\hat{\varrho}, \hat{\phi},
\hat{\gamma}$) and the three second-order local expansions around $I_n$ of
`corollary_secondOrderOrthogonality`. -/
theorem corollary_secondOrderOrthogonality_elliptical {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    {Zρ Zφ Zγ : Ω' → EuclideanSpace ℝ (StrictLowerTri n)}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hEll : IsEllipticalZeroMean S κ (P.map (X 0))) (hS : S.PosDef)
    (hZρ : HasLaw Zρ (multivariateGaussian 0 (avarRho (Matrix.covToCorr S) κ)) P')
    (hZφ : HasLaw Zφ (multivariateGaussian 0 (avarPhi (Matrix.covToCorr S) κ)) P')
    (hZγ : HasLaw Zγ (multivariateGaussian 0 (avarGft (Matrix.covToCorr S) κ)) P') :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) •
        WithLp.toLp 2 (rhoVec (sampleCorrSeq X T ω) - rhoVec (Matrix.covToCorr S)))
      atTop Zρ (fun _ ↦ P) P' ∧
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) •
        WithLp.toLp 2 (phiVec (sampleCorrSeq X T ω) - phiVec (Matrix.covToCorr S)))
      atTop Zφ (fun _ ↦ P) P' ∧
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) •
        WithLp.toLp 2 (gftVec (sampleCorrSeq X T ω) - gftVec (Matrix.covToCorr S)))
      atTop Zγ (fun _ ↦ P) P' ∧
    ((fun Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} ↦
        avarRho (1 + Δ.1) κ - (1 + κ) • (1 + triangleDepMatrix Δ.1))
      =O[𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩] (fun Δ ↦ ‖Δ.1‖ ^ 2)) ∧
    ((fun Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} ↦
        avarPhi (1 + Δ.1) κ - (1 + κ) • (1 + triangleDepMatrix Δ.1))
      =O[𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩] (fun Δ ↦ ‖Δ.1‖ ^ 2)) ∧
    ((fun Δ : {M : Matrix (Fin n) (Fin n) ℝ // M.IsSymm ∧ ∀ i, M i i = 0} ↦
        avarGft (1 + Δ.1) κ -
          (1 + κ) • (1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ))
      =O[𝓝 ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩] (fun Δ ↦ ‖Δ.1‖ ^ 2)) :=
  ⟨tendstoInDistribution_rhoVec_elliptical hindep hident hEll hS hZρ,
   tendstoInDistribution_phiVec_elliptical hindep hident hEll hS hZφ,
   tendstoInDistribution_gftVec_elliptical hindep hident hEll hS hZγ,
   (corollary_secondOrderOrthogonality n κ).1,
   (corollary_secondOrderOrthogonality n κ).2.1,
   (corollary_secondOrderOrthogonality n κ).2.2⟩

/-! ### 3. Section 5.1 Standardized Statistics Slutsky and Section 5.4 Wald $\chi^2_d$ Limits -/

/-- The L2 operator norm of a real matrix is bounded above by its Frobenius norm
`‖vecToEuclid M‖`. -/
private lemma l2_opNorm_le_norm_vecToEuclid {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M‖ ≤ ‖vecToEuclid M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hsq : ‖M.toEuclideanLin x‖ ^ 2 ≤ (‖vecToEuclid M‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖(M.toEuclideanLin x) i‖ ^ 2
      _ = ∑ i : Fin n, (∑ j : Fin n, M i j * x j) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      _ ≤ ∑ i : Fin n, (∑ j : Fin n, M i j ^ 2) * (∑ j : Fin n, x j ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ x j)
      _ = (∑ i : Fin n, ∑ j : Fin n, M i j ^ 2) * (∑ j : Fin n, x j ^ 2) := by
        rw [← Finset.sum_mul]
      _ = (∑ p : Fin n × Fin n, ‖vecToEuclid M p‖ ^ 2) * (∑ j : Fin n, ‖x j‖ ^ 2) := by
        congr 1
        · rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp [vecToEuclid_apply]
        · refine Finset.sum_congr rfl fun j _ ↦ by simp
  have hnorm_eq :
      ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M) x‖ = ‖M.toEuclideanLin x‖ :=
    rfl
  rw [hnorm_eq]
  nlinarith [norm_nonneg (M.toEuclideanLin x), mul_nonneg (norm_nonneg (vecToEuclid M))
    (norm_nonneg x)]

/-- Consistency in probability of `sampleCorrSeq` under general iid finite fourth moments. -/
theorem tendsto_measureReal_norm_sub_ge_sampleCorr_general {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hLp : MemLp (X 0) 4 P) (hS : (TauCeti.covMatrix (P.map (X 0))).PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun T ↦ P.real {ω | ε ≤ ‖sampleCorrSeq X T ω -
        Matrix.covToCorr (TauCeti.covMatrix (P.map (X 0)))‖})
      atTop (𝓝 0) := by
  set C := Matrix.covToCorr (TauCeti.covMatrix (P.map (X 0)))
  let κ₄ : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l ↦
    (∫ ω, (X 0 ω i - (∫ ω', X 0 ω' ∂P) i) * (X 0 ω j - (∫ ω', X 0 ω' ∂P) j) *
      (X 0 ω k - (∫ ω', X 0 ω' ∂P) k) * (X 0 ω l - (∫ ω', X 0 ω' ∂P) l) ∂P) /
    Real.sqrt (TauCeti.covMatrix (P.map (X 0)) i i * TauCeti.covMatrix (P.map (X 0)) j j *
      TauCeti.covMatrix (P.map (X 0)) k k * TauCeti.covMatrix (P.map (X 0)) l l)
  have hclt := tendstoInDistribution_sampleCorr_general hindep hident hLp hS
    (⟨aemeasurable_id, Measure.map_id⟩ :
      HasLaw id (multivariateGaussian 0 (asymptoticCovCorrGeneral C κ₄))
        (multivariateGaussian 0 (asymptoticCovCorrGeneral C κ₄)))
  have hclt' :
      TendstoInDistribution
        (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) • (vecToEuclid (sampleCorrSeq X T ω) - vecToEuclid C))
        atTop id (fun _ ↦ P) (multivariateGaussian 0 (asymptoticCovCorrGeneral C κ₄)) := by
    have hfun :
        (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) •
          (vecToEuclid (sampleCorrSeq X T ω) - vecToEuclid C)) =
          fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) •
            vecToEuclid (sampleCorrSeq X T ω -
              Matrix.covToCorr (TauCeti.covMatrix (P.map (X 0)))) := by
      funext T ω; simp [C, vecToEuclid_sub]
    rwa [hfun]
  have hprob := tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hclt' hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ measureReal_mono fun ω hω ↦ ?_) hprob
  change ε ≤ ‖vecToEuclid (sampleCorrSeq X T ω) - vecToEuclid C‖
  rw [← vecToEuclid_sub]
  exact le_trans hω (l2_opNorm_le_norm_vecToEuclid _)

/-- Consistency in probability of `sampleCorrSeq` under iid zero-mean elliptical sampling. -/
theorem tendsto_measureReal_norm_sub_ge_sampleCorr_elliptical {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hEll : IsEllipticalZeroMean S κ (P.map (X 0))) (hS : S.PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun T ↦ P.real {ω | ε ≤ ‖sampleCorrSeq X T ω - Matrix.covToCorr S‖})
      atTop (𝓝 0) := by
  set C := Matrix.covToCorr S
  have hclt := tendstoInDistribution_sampleCorr_elliptical hindep hident hEll hS
    (⟨aemeasurable_id, Measure.map_id⟩ :
      HasLaw id (multivariateGaussian 0 (asymptoticCovCorr C κ))
        (multivariateGaussian 0 (asymptoticCovCorr C κ)))
  have hclt' :
      TendstoInDistribution
        (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) • (vecToEuclid (sampleCorrSeq X T ω) - vecToEuclid C))
        atTop id (fun _ ↦ P) (multivariateGaussian 0 (asymptoticCovCorr C κ)) := by
    have hfun :
        (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) •
          (vecToEuclid (sampleCorrSeq X T ω) - vecToEuclid C)) =
          fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) •
            vecToEuclid (sampleCorrSeq X T ω - Matrix.covToCorr S) := by
      funext T ω; simp [C, vecToEuclid_sub]
    rwa [hfun]
  have hprob := tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hclt' hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ measureReal_mono fun ω hω ↦ ?_) hprob
  change ε ≤ ‖vecToEuclid (sampleCorrSeq X T ω) - vecToEuclid C‖
  rw [← vecToEuclid_sub]
  exact le_trans hω (l2_opNorm_le_norm_vecToEuclid _)

/-- Continuity of `Matrix.posDefInvSqrt` within the subspace of Hermitian matrices at any
positive-definite matrix $V_0$. -/
private lemma tendstoWithin_posDefInvSqrt_isHermitian {d : Type*} [Fintype d] [DecidableEq d]
    {V₀ : Matrix d d ℝ} (hV₀ : V₀.PosDef) :
    Tendsto (Matrix.posDefInvSqrt (ι := d))
      (𝓝 V₀ ⊓ Filter.principal {M : Matrix d d ℝ | M.IsHermitian})
      (𝓝 (Matrix.posDefInvSqrt V₀)) := by
  have heq : (Matrix.posDefInvSqrt (ι := d)) = fun M ↦ (CFC.sqrt M)⁻¹ := by
    funext M; rw [Matrix.posDefInvSqrt_def, Matrix.covSqrt_def]
  rw [heq]
  exact posDef_tendsto_inv_cfc_sqrt_of_isHermitian hV₀ (tendsto_inf_left tendsto_id)
    (eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h))

/-- Under `multivariateGaussian 0 1`, the squared Euclidean norm `x ↦ ⟪x, 1.toEuclideanLin x⟫`
has the chi-squared law with `Fintype.card d` degrees of freedom. -/
private lemma map_inner_one_multivariateGaussian_zero_one {d : Type*} [Fintype d] [DecidableEq d] :
    (multivariateGaussian 0 (1 : Matrix d d ℝ)).map
        (fun x : EuclideanSpace ℝ d ↦ ⟪x, (1 : Matrix d d ℝ).toEuclideanLin x⟫) =
      chiSquaredMeasure (Fintype.card d) := by
  rw [multivariateGaussian_zero_one, map_inner_toEuclideanLin_stdGaussian Matrix.isHermitian_one]
  have heig : (Matrix.isHermitian_one (n := d) (α := ℝ)).eigenvalues = fun _ ↦ (1 : ℝ) := by
    ext i
    have hmul := (Matrix.isHermitian_one (n := d) (α := ℝ)).mulVec_eigenvectorBasis i
    have hne : (Matrix.isHermitian_one (n := d) (α := ℝ)).eigenvectorBasis i ≠ 0 :=
      (Matrix.isHermitian_one (n := d) (α := ℝ)).eigenvectorBasis.orthonormal.ne_zero i
    have h1 : ((Matrix.isHermitian_one (n := d) (α := ℝ)).eigenvalues i) •
        (Matrix.isHermitian_one (n := d) (α := ℝ)).eigenvectorBasis i =
        (1 : ℝ) • (Matrix.isHermitian_one (n := d) (α := ℝ)).eigenvectorBasis i := by
      ext j
      have hj := congrFun hmul j
      simpa using hj.symm
    exact smul_left_injective ℝ hne h1
  rw [heig, weightedChiSquaredLaw_const (1 : ℝ)]
  simp

/-- **Section 5.1 Standardized Statistics Slutsky & Section 5.4 Wald $\chi^2_d$ Limit Theorem**:
given an a.e.-measurable consistent estimator $\hat{C}_T \xrightarrow{p} C$, a measurable plug-in
covariance map $V$ continuous at $C$ with Hermitian values $V(\hat{C}_T)$ and $V(C) \succ 0$, and
an asymptotically normal estimator $\sqrt{T}(\hat{\theta}_T - \theta) \xrightarrow{d}
\mathcal{N}_d(0, V(C))$, the standardized vector $Z_T = \sqrt{T}\,[V(\hat{C}_T)]^{-1/2}
(\hat{\theta}_T - \theta)$ converges in distribution to $\mathcal{N}_d(0, I_d)$ and the Wald
statistic $W_T = Z_T' Z_T$ converges in distribution to $\chi^2_d$. -/
theorem tendstoInDistribution_standardizedStat_of_continuousAt {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    {C_hat : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ → Matrix d d ℝ}
    {θ_hat : ℕ → Ω → d → ℝ} {θ : d → ℝ} {Z_std : Ω' → EuclideanSpace ℝ d}
    (hC_meas : ∀ T, AEMeasurable (C_hat T) P)
    (hC_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T ↦ P.real {ω | ε ≤ ‖C_hat T ω - C‖}) atTop (𝓝 0))
    (hV_meas : Measurable V) (hV_cont : ContinuousAt V C)
    (hV_herm : ∀ T ω, (V (C_hat T ω)).IsHermitian) (hVC : (V C).PosDef)
    (hθ : TendstoInDistribution
      (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) • WithLp.toLp 2 (θ_hat T ω - θ))
      atTop id (fun _ ↦ P) (multivariateGaussian 0 (V C)))
    (hZ_std : HasLaw Z_std (multivariateGaussian 0 1) P') :
    let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card d)) :=
      isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ WithLp.toLp 2 (standardizedStat T (V (C_hat T ω)) (θ_hat T ω) θ))
      atTop Z_std (fun _ ↦ P) P' ∧
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ waldStat T (V (C_hat T ω)) (θ_hat T ω) θ)
      atTop id (fun _ ↦ P) (chiSquaredMeasure (Fintype.card d)) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card d)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  let A : ℕ → Ω → Matrix d d ℝ := fun T ω ↦ Matrix.posDefInvSqrt (V (C_hat T ω))
  let A₀ : Matrix d d ℝ := Matrix.posDefInvSqrt (V C)
  have hA_meas : ∀ T, AEMeasurable (A T) P := fun T ↦
    (measurable_posDefInvSqrt.comp hV_meas).comp_aemeasurable (hC_meas T)
  have hA_prob : ∀ r c : d, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T ↦ P.real {ω | ε ≤ |A T ω r c - A₀ r c|}) atTop (𝓝 0) := by
    intro r c ε hε
    have hcont_entry : Continuous (fun W : Matrix d d ℝ ↦ W r c) :=
      (continuous_apply c).comp (continuous_apply r)
    have hU_nhds : {W : Matrix d d ℝ | |W r c - A₀ r c| < ε} ∈ 𝓝 A₀ := by
      have hball : Metric.ball (A₀ r c) ε ∈ 𝓝 (A₀ r c) := Metric.ball_mem_nhds _ hε
      have hpre := hcont_entry.continuousAt.preimage_mem_nhds hball
      refine Filter.mem_of_superset hpre fun W hW ↦ ?_
      simpa [Metric.mem_ball, Real.dist_eq] using hW
    have hV_mem := (tendstoWithin_posDefInvSqrt_isHermitian hVC) hU_nhds
    change {W : Matrix d d ℝ | |W r c - A₀ r c| < ε} ∈
      Filter.map Matrix.posDefInvSqrt
        (𝓝 (V C) ⊓ Filter.principal {M : Matrix d d ℝ | M.IsHermitian}) at hV_mem
    rw [Filter.mem_map, Filter.mem_inf_principal] at hV_mem
    have hC_mem : V ⁻¹' {W : Matrix d d ℝ | W.IsHermitian →
        |Matrix.posDefInvSqrt W r c - A₀ r c| < ε} ∈ 𝓝 C :=
      hV_cont.preimage_mem_nhds hV_mem
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hC_mem
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ measureReal_mono fun ω hω ↦ ?_)
      (hC_prob δ hδ)
    change δ ≤ ‖C_hat T ω - C‖
    by_contra! hlt
    have hmem : C_hat T ω ∈ Metric.ball C δ := by rwa [Metric.mem_ball, dist_eq_norm]
    have hlt' : |A T ω r c - A₀ r c| < ε := hball hmem (hV_herm T ω)
    exact not_lt_of_ge hω hlt'
  have hslutsky :=
    tendstoInDistribution_matrix_toEuclideanLin_of_tendsto_measure_entrywise hθ hA_meas hA_prob
  have hA₀_law : HasLaw (fun x : EuclideanSpace ℝ d ↦ A₀.toEuclideanLin x)
      (multivariateGaussian 0 1) (multivariateGaussian 0 (V C)) := by
    have hmap :
        (multivariateGaussian (0 : EuclideanSpace ℝ d) (V C)).map
            (fun x : EuclideanSpace ℝ d ↦ A₀.toEuclideanLin x + (0 : EuclideanSpace ℝ d)) =
          multivariateGaussian (A₀.toEuclideanLin 0 + 0) (A₀ * V C * A₀ᵀ) :=
      TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ d)
        hVC.posSemidef A₀ 0
    refine ⟨A₀.toEuclideanLin.toContinuousLinearMap.continuous.measurable.aemeasurable, ?_⟩
    have h1 :
        multivariateGaussian (0 : EuclideanSpace ℝ d) (1 : Matrix d d ℝ) =
          stdGaussian (EuclideanSpace ℝ d) :=
      multivariateGaussian_zero_one
    have hcov : A₀ * V C * A₀ᵀ = 1 := by
      rw [hVC.isSymm_posDefInvSqrt.eq]
      exact posDefInvSqrt_mul_self_mul_posDefInvSqrt hVC
    simpa only [map_zero, add_zero, hcov, h1] using hmap
  have hz_lim :
      TendstoInDistribution
        (fun (T : ℕ) ω ↦ WithLp.toLp 2 (standardizedStat T (V (C_hat T ω)) (θ_hat T ω) θ))
        atTop Z_std (fun _ ↦ P) P' := by
    have hrew :
        (fun (T : ℕ) ω ↦ A T ω |>.toEuclideanLin
            (Real.sqrt (T : ℝ) • WithLp.toLp 2 (θ_hat T ω - θ))) =
          fun (T : ℕ) ω ↦ WithLp.toLp 2 (standardizedStat T (V (C_hat T ω)) (θ_hat T ω) θ) := by
      funext T ω; ext i
      simp [A, standardizedStat_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hrew] at hslutsky
    have hid := hA₀_law.identDistrib hZ_std
    refine ⟨hslutsky.forall_aemeasurable, hid.aemeasurable_snd, ?_⟩
    have htend := hslutsky.tendsto
    have hmap : Measure.map (fun ω' ↦ (toEuclideanLin A₀) (id ω')) (multivariateGaussian 0 (V C)) =
        Measure.map Z_std P' := hid.map_eq
    simpa only [hmap] using htend
  refine ⟨hz_lim, ?_⟩
  let q : EuclideanSpace ℝ d → ℝ := fun v ↦ ⟪v, (1 : Matrix d d ℝ).toEuclideanLin v⟫
  have hq_cont : Continuous q :=
    continuous_id.inner
      (LinearMap.toContinuousLinearMap (1 : Matrix d d ℝ).toEuclideanLin).continuous
  have hwald_comp := hz_lim.continuous_comp hq_cont
  have hq_eq : ∀ T ω,
      q (WithLp.toLp 2 (standardizedStat T (V (C_hat T ω)) (θ_hat T ω) θ)) =
        waldStat T (V (C_hat T ω)) (θ_hat T ω) θ := fun T ω ↦ by
    simp only [q, waldStat_def, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hq_law : HasLaw (fun ω' ↦ q (Z_std ω')) (chiSquaredMeasure (Fintype.card d)) P' := by
    have hq_gauss : HasLaw q (chiSquaredMeasure (Fintype.card d)) (multivariateGaussian 0 1) :=
      ⟨hq_cont.measurable.aemeasurable, map_inner_one_multivariateGaussian_zero_one⟩
    simpa [Function.comp_def] using hq_gauss.comp hZ_std
  have hwald_eq : ∀ T,
      (q ∘ fun ω ↦ WithLp.toLp 2 (standardizedStat T (V (C_hat T ω)) (θ_hat T ω) θ)) =
        fun ω ↦ waldStat T (V (C_hat T ω)) (θ_hat T ω) θ := fun T ↦ by
    funext ω
    exact hq_eq T ω
  have hid_w : IdentDistrib (q ∘ Z_std) id P' (chiSquaredMeasure (Fintype.card d)) :=
    hq_law.identDistrib ⟨aemeasurable_id, Measure.map_id⟩
  have hwald_lim :
      TendstoInDistribution (fun (T : ℕ) ω ↦ waldStat T (V (C_hat T ω)) (θ_hat T ω) θ)
        atTop id (fun _ ↦ P) (chiSquaredMeasure (Fintype.card d)) := by
    have hae : ∀ T, AEMeasurable (fun ω ↦ waldStat T (V (C_hat T ω)) (θ_hat T ω) θ) P :=
      fun T ↦ by rw [← hwald_eq T]; exact hwald_comp.forall_aemeasurable T
    refine ⟨hae, hid_w.aemeasurable_snd, ?_⟩
    have htend := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hwald_comp.tendsto
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_
    have hf := htend f
    have hmap : Measure.map (q ∘ Z_std) P' =
        Measure.map id (chiSquaredMeasure (Fintype.card d)) := hid_w.map_eq
    simpa only [hwald_eq, hmap] using hf
  exact hwald_lim

/-- Helper establishing `(avarRho C κ).PosDef` under elliptical sampling for every `n : ℕ`. -/
private lemma posDef_avarRho_of_elliptical {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hEll : IsEllipticalZeroMean S κ μ) (hS : S.PosDef) :
    (avarRho (Matrix.covToCorr S) κ).PosDef := by
  cases n with
  | zero =>
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Subsingleton.elim _ _, fun v hv ↦ ?_⟩
    exact absurd (Subsingleton.elim v 0) hv
  | succ m =>
    have : Nonempty (Fin (m + 1)) := ⟨0⟩
    exact posDef_avarRho (isCorrelationMatrix_covToCorr hS) hEll.one_add_kurtosis_pos

/-- Helper establishing `(avarPhi C κ).PosDef` under elliptical sampling for every `n : ℕ`. -/
private lemma posDef_avarPhi_of_elliptical {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hEll : IsEllipticalZeroMean S κ μ) (hS : S.PosDef) :
    (avarPhi (Matrix.covToCorr S) κ).PosDef := by
  cases n with
  | zero =>
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Subsingleton.elim _ _, fun v hv ↦ ?_⟩
    exact absurd (Subsingleton.elim v 0) hv
  | succ m =>
    have : Nonempty (Fin (m + 1)) := ⟨0⟩
    exact posDef_avarPhi (isCorrelationMatrix_covToCorr hS) hEll.one_add_kurtosis_pos

/-- Helper establishing `(avarGft C κ).PosDef` under elliptical sampling for every `n : ℕ`. -/
private lemma posDef_avarGft_of_elliptical {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hEll : IsEllipticalZeroMean S κ μ) (hS : S.PosDef) :
    (avarGft (Matrix.covToCorr S) κ).PosDef := by
  cases n with
  | zero =>
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Subsingleton.elim _ _, fun v hv ↦ ?_⟩
    exact absurd (Subsingleton.elim v 0) hv
  | succ m =>
    have : Nonempty (Fin (m + 1)) := ⟨0⟩
    exact posDef_avarGft (isCorrelationMatrix_covToCorr hS) hEll.one_add_kurtosis_pos

/-- **Section 5.1 Slutsky limit for $Z_{\varrho,T}$**: under iid elliptical sampling
$X_t \sim E(0, \Sigma, \kappa)$ with $\Sigma \succ 0$, $Z_{\varrho,T} \xrightarrow{d}
\mathcal{N}_d(0, I_d)$. -/
theorem tendstoInDistribution_zStatRho_elliptical {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ} {Z_std : Ω' → EuclideanSpace ℝ (StrictLowerTri n)}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hEll : IsEllipticalZeroMean S κ (P.map (X 0))) (hS : S.PosDef)
    (hZ_std : HasLaw Z_std (multivariateGaussian 0 1) P') :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ WithLp.toLp 2 (zStatRho T (sampleCorrSeq X T ω) (Matrix.covToCorr S) κ))
      atTop Z_std (fun _ ↦ P) P' := by
  have h := tendstoInDistribution_standardizedStat_of_continuousAt
    (V := fun M ↦ avarRho M κ)
    (fun T ↦ aemeasurable_sampleCorrSeq (fun t ↦ (hident t).aemeasurable_fst) T)
    (fun _ hε ↦ tendsto_measureReal_norm_sub_ge_sampleCorr_elliptical hindep hident hEll hS hε)
    (measurable_avarRho κ) (continuousAt_avarRho (Matrix.covToCorr S) κ)
    (fun T ω ↦ by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (isSymm_avarRho (isHermitian_sampleCorrSeq X T ω) κ).eq)
    (posDef_avarRho_of_elliptical hEll hS)
    (tendstoInDistribution_rhoVec_elliptical hindep hident hEll hS
      ⟨aemeasurable_id, Measure.map_id⟩)
    hZ_std
  simpa only [zStatRho_def] using h.1

/-- **Section 5.4 Wald limit for $W_{\varrho,T}$**: under iid elliptical sampling
$X_t \sim E(0, \Sigma, \kappa)$ with $\Sigma \succ 0$, $W_{\varrho,T} \xrightarrow{d} \chi^2_d$. -/
theorem tendstoInDistribution_waldStatRho_elliptical {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hEll : IsEllipticalZeroMean S κ (P.map (X 0))) (hS : S.PosDef) :
    let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card (StrictLowerTri n))) :=
      isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ waldStatRho T (sampleCorrSeq X T ω) (Matrix.covToCorr S) κ)
      atTop id (fun _ ↦ P) (chiSquaredMeasure (Fintype.card (StrictLowerTri n))) := by
  have h := tendstoInDistribution_standardizedStat_of_continuousAt
    (V := fun M ↦ avarRho M κ)
    (fun T ↦ aemeasurable_sampleCorrSeq (fun t ↦ (hident t).aemeasurable_fst) T)
    (fun _ hε ↦ tendsto_measureReal_norm_sub_ge_sampleCorr_elliptical hindep hident hEll hS hε)
    (measurable_avarRho κ) (continuousAt_avarRho (Matrix.covToCorr S) κ)
    (fun T ω ↦ by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (isSymm_avarRho (isHermitian_sampleCorrSeq X T ω) κ).eq)
    (posDef_avarRho_of_elliptical hEll hS)
    (tendstoInDistribution_rhoVec_elliptical hindep hident hEll hS
      ⟨aemeasurable_id, Measure.map_id⟩)
    (⟨aemeasurable_id, Measure.map_id⟩ :
      HasLaw id (multivariateGaussian 0 (1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ))
        (multivariateGaussian 0 1))
  simpa only [waldStatRho_def] using h.2

/-- **Section 5.1 Slutsky limit for $Z_{\phi,T}$**: under iid elliptical sampling
$X_t \sim E(0, \Sigma, \kappa)$ with $\Sigma \succ 0$, $Z_{\phi,T} \xrightarrow{d}
\mathcal{N}_d(0, I_d)$. -/
theorem tendstoInDistribution_zStatPhi_elliptical {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ} {Z_std : Ω' → EuclideanSpace ℝ (StrictLowerTri n)}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hEll : IsEllipticalZeroMean S κ (P.map (X 0))) (hS : S.PosDef)
    (hZ_std : HasLaw Z_std (multivariateGaussian 0 1) P') :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ WithLp.toLp 2 (zStatPhi T (sampleCorrSeq X T ω) (Matrix.covToCorr S) κ))
      atTop Z_std (fun _ ↦ P) P' := by
  have h := tendstoInDistribution_standardizedStat_of_continuousAt
    (V := fun M ↦ avarPhi M κ)
    (fun T ↦ aemeasurable_sampleCorrSeq (fun t ↦ (hident t).aemeasurable_fst) T)
    (fun _ hε ↦ tendsto_measureReal_norm_sub_ge_sampleCorr_elliptical hindep hident hEll hS hε)
    (measurable_avarPhi κ) (continuousAt_avarPhi (isCorrelationMatrix_covToCorr hS) κ)
    (fun T ω ↦ by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (isSymm_avarPhi (isHermitian_sampleCorrSeq X T ω) κ).eq)
    (posDef_avarPhi_of_elliptical hEll hS)
    (tendstoInDistribution_phiVec_elliptical hindep hident hEll hS
      ⟨aemeasurable_id, Measure.map_id⟩)
    hZ_std
  simpa only [zStatPhi_def] using h.1

/-- **Section 5.4 Wald limit for $W_{\phi,T}$**: under iid elliptical sampling
$X_t \sim E(0, \Sigma, \kappa)$ with $\Sigma \succ 0$, $W_{\phi,T} \xrightarrow{d} \chi^2_d$. -/
theorem tendstoInDistribution_waldStatPhi_elliptical {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hEll : IsEllipticalZeroMean S κ (P.map (X 0))) (hS : S.PosDef) :
    let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card (StrictLowerTri n))) :=
      isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ waldStatPhi T (sampleCorrSeq X T ω) (Matrix.covToCorr S) κ)
      atTop id (fun _ ↦ P) (chiSquaredMeasure (Fintype.card (StrictLowerTri n))) := by
  have h := tendstoInDistribution_standardizedStat_of_continuousAt
    (V := fun M ↦ avarPhi M κ)
    (fun T ↦ aemeasurable_sampleCorrSeq (fun t ↦ (hident t).aemeasurable_fst) T)
    (fun _ hε ↦ tendsto_measureReal_norm_sub_ge_sampleCorr_elliptical hindep hident hEll hS hε)
    (measurable_avarPhi κ) (continuousAt_avarPhi (isCorrelationMatrix_covToCorr hS) κ)
    (fun T ω ↦ by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (isSymm_avarPhi (isHermitian_sampleCorrSeq X T ω) κ).eq)
    (posDef_avarPhi_of_elliptical hEll hS)
    (tendstoInDistribution_phiVec_elliptical hindep hident hEll hS
      ⟨aemeasurable_id, Measure.map_id⟩)
    (⟨aemeasurable_id, Measure.map_id⟩ :
      HasLaw id (multivariateGaussian 0 (1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ))
        (multivariateGaussian 0 1))
  simpa only [waldStatPhi_def] using h.2

/-- **Section 5.1 Slutsky limit for $Z_{\gamma,T}$**: under iid elliptical sampling
$X_t \sim E(0, \Sigma, \kappa)$ with $\Sigma \succ 0$, $Z_{\gamma,T} \xrightarrow{d}
\mathcal{N}_d(0, I_d)$. -/
theorem tendstoInDistribution_zStatGft_elliptical {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ} {Z_std : Ω' → EuclideanSpace ℝ (StrictLowerTri n)}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hEll : IsEllipticalZeroMean S κ (P.map (X 0))) (hS : S.PosDef)
    (hZ_std : HasLaw Z_std (multivariateGaussian 0 1) P') :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ WithLp.toLp 2 (zStatGft T (sampleCorrSeq X T ω) (Matrix.covToCorr S) κ))
      atTop Z_std (fun _ ↦ P) P' := by
  have hC : IsCorrelationMatrix (Matrix.covToCorr S) := isCorrelationMatrix_covToCorr hS
  have hsymC : symmPart (Matrix.covToCorr S) = Matrix.covToCorr S :=
    symmPart_eq_self_of_isHermitian hC.isHermitian
  have h := tendstoInDistribution_standardizedStat_of_continuousAt
    (V := fun M ↦ avarGft (symmPart M) κ)
    (fun T ↦ aemeasurable_sampleCorrSeq (fun t ↦ (hident t).aemeasurable_fst) T)
    (fun _ hε ↦ tendsto_measureReal_norm_sub_ge_sampleCorr_elliptical hindep hident hEll hS hε)
    ((measurable_avarGft κ).comp (continuous_symmPart n).measurable)
    (continuousAt_avarGft_symmPart hC.posDef κ)
    (fun T ω ↦ isHermitian_avarGft (symmPart_isSymm (sampleCorrSeq X T ω)) κ)
    (by rw [hsymC]; exact posDef_avarGft_of_elliptical hEll hS)
    (by
      rw [hsymC]
      exact tendstoInDistribution_gftVec_elliptical hindep hident hEll hS
        ⟨aemeasurable_id, Measure.map_id⟩)
    hZ_std
  convert h.1 using 1
  funext T ω; simp [zStatGft_def, symmPart_sampleCorrSeq]

/-- **Section 5.4 Wald limit for $W_{\gamma,T}$**: under iid elliptical sampling
$X_t \sim E(0, \Sigma, \kappa)$ with $\Sigma \succ 0$, $W_{\gamma,T} \xrightarrow{d} \chi^2_d$. -/
theorem tendstoInDistribution_waldStatGft_elliptical {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hEll : IsEllipticalZeroMean S κ (P.map (X 0))) (hS : S.PosDef) :
    let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card (StrictLowerTri n))) :=
      isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ waldStatGft T (sampleCorrSeq X T ω) (Matrix.covToCorr S) κ)
      atTop id (fun _ ↦ P) (chiSquaredMeasure (Fintype.card (StrictLowerTri n))) := by
  have hC : IsCorrelationMatrix (Matrix.covToCorr S) := isCorrelationMatrix_covToCorr hS
  have hsymC : symmPart (Matrix.covToCorr S) = Matrix.covToCorr S :=
    symmPart_eq_self_of_isHermitian hC.isHermitian
  have h := tendstoInDistribution_standardizedStat_of_continuousAt
    (V := fun M ↦ avarGft (symmPart M) κ)
    (fun T ↦ aemeasurable_sampleCorrSeq (fun t ↦ (hident t).aemeasurable_fst) T)
    (fun _ hε ↦ tendsto_measureReal_norm_sub_ge_sampleCorr_elliptical hindep hident hEll hS hε)
    ((measurable_avarGft κ).comp (continuous_symmPart n).measurable)
    (continuousAt_avarGft_symmPart hC.posDef κ)
    (fun T ω ↦ isHermitian_avarGft (symmPart_isSymm (sampleCorrSeq X T ω)) κ)
    (by rw [hsymC]; exact posDef_avarGft_of_elliptical hEll hS)
    (by
      rw [hsymC]
      exact tendstoInDistribution_gftVec_elliptical hindep hident hEll hS
        ⟨aemeasurable_id, Measure.map_id⟩)
    (⟨aemeasurable_id, Measure.map_id⟩ :
      HasLaw id (multivariateGaussian 0 (1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ))
        (multivariateGaussian 0 1))
  convert h.2 using 1
  funext T ω; simp [waldStatGft_def, symmPart_sampleCorrSeq]

/-! ### 4. Section 2 Sign-Condition Counterexample and End-to-End Non-Vacuity Witnesses -/

private lemma covMatrix_map_diagonal_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P)
    (d : Fin n → ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    TauCeti.covMatrix (P.map (fun ω ↦ (Matrix.diagonal d).toEuclideanLin (X ω) + b)) =
      Matrix.diagonal d * TauCeti.covMatrix (P.map X) * Matrix.diagonal d := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap (Matrix.diagonal d).toEuclideanLin
  have hY : MemLp (fun ω ↦ (Matrix.diagonal d).toEuclideanLin (X ω) + b) 2 P :=
    (L.comp_memLp' hX).add (memLp_const b)
  ext i j
  rw [covMatrix_map_apply hY i j]
  have happly : ∀ k, (fun ω ↦ ((Matrix.diagonal d).toEuclideanLin (X ω) + b) k) =
      fun ω ↦ d k * X ω k - (-b k) := fun k ↦ by
    funext ω
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, sub_neg_eq_add]
  have hdk_int : ∀ k, Integrable (fun ω ↦ d k * X ω k) P := fun k ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) k).integrable_comp
      (hX.integrable one_le_two)).const_mul (d k)
  rw [happly i, happly j, covariance_sub_const_right (hdk_int j),
    covariance_sub_const_left (hdk_int i), covariance_const_mul_left,
    covariance_const_mul_right, ← covMatrix_map_apply hX i j]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- **Population correlation scale-location invariance (same-sign diagonal)**: for any
square-integrable random vector $X : \Omega \to \mathbb{R}^n$, any diagonal matrix
$D = \mathrm{diag}(d_1, \dots, d_n)$ whose entries share a nonzero sign ($d_i d_j > 0$), and any
location vector $b \in \mathbb{R}^n$, $Y = D X + b$ has the same population correlation matrix as
$X$. -/
theorem popCorr_affine_diag_of_mul_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P)
    {d : Fin n → ℝ} (hd : ∀ i j, 0 < d i * d j) (b : EuclideanSpace ℝ (Fin n)) :
    Matrix.covToCorr
        (TauCeti.covMatrix (P.map (fun ω ↦ (Matrix.diagonal d).toEuclideanLin (X ω) + b))) =
      Matrix.covToCorr (TauCeti.covMatrix (P.map X)) := by
  rw [covMatrix_map_diagonal_add hX d b, covToCorr_conj_diagonal_of_mul_pos _ hd]

/-- **Population correlation scale-location invariance (positive diagonal)**: for any
square-integrable random vector $X : \Omega \to \mathbb{R}^n$, any positive diagonal matrix
$D = \mathrm{diag}(d_1, \dots, d_n)$ ($d_i > 0$), and any location vector $b \in \mathbb{R}^n$,
$Y = D X + b$ has the same population correlation matrix as $X$. -/
theorem popCorr_affine_diag {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) (b : EuclideanSpace ℝ (Fin n)) :
    Matrix.covToCorr
        (TauCeti.covMatrix (P.map (fun ω ↦ (Matrix.diagonal d).toEuclideanLin (X ω) + b))) =
      Matrix.covToCorr (TauCeti.covMatrix (P.map X)) :=
  popCorr_affine_diag_of_mul_pos hX (fun i j ↦ mul_pos (hd i) (hd j)) b

/-- **Counterexample to unsigned diagonal population correlation invariance
(`GFTfinitesample.tex:132`)**: for $X \sim \mathcal{N}_2(0, C_0)$ with
$C_0 = \mathrm{toeplitzCorrMatrix}\,2\,(1/2)$ ($C_0 \succ 0$) and $D = \mathrm{diag}(-1, 1)$,
$\mathrm{corr}(D X) \ne \mathrm{corr}(X)$ (the $(0, 1)$ population correlation flips from $1/2$ to
$-1/2$). -/
theorem popCorr_affine_diag_counterexample :
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := toeplitzCorrMatrix 2 (1 / 2)
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 S₀
    let d : Fin 2 → ℝ := ![-1, 1]
    (∀ i : Fin 2, d i ≠ 0) ∧ S₀.PosDef ∧
      Matrix.covToCorr (TauCeti.covMatrix (μ.map (Matrix.diagonal d).toEuclideanLin)) ≠
        Matrix.covToCorr (TauCeti.covMatrix μ) := by
  dsimp only
  set S₀ : Matrix (Fin 2) (Fin 2) ℝ := toeplitzCorrMatrix 2 (1 / 2)
  set μ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 S₀
  set d : Fin 2 → ℝ := ![-1, 1]
  have hS₀ : IsCorrelationMatrix S₀ := isCorrelationMatrix_toeplitzCorrMatrix 2 (by norm_num)
  have hEll : IsEllipticalZeroMean S₀ 0 μ :=
    isEllipticalZeroMean_multivariateGaussian hS₀.posSemidef
  have _ : IsProbabilityMeasure μ := hEll.isProbabilityMeasure
  have hcov : TauCeti.covMatrix μ = S₀ := hEll.covMatrix_eq
  have hmap_cov :
      TauCeti.covMatrix (μ.map (Matrix.diagonal d).toEuclideanLin) =
        Matrix.diagonal d * S₀ * Matrix.diagonal d := by
    simpa [hcov] using covMatrix_map_diagonal_add (X := id) hEll.memLp_two d 0
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [d], hS₀.posDef, fun heq ↦ ?_⟩
  rw [hmap_cov, hcov] at heq
  have h01 := congrFun (congrFun heq 0) 1
  have hS00 : S₀ 0 0 = 1 := hS₀.isStandardized 0
  have hS11 : S₀ 1 1 = 1 := hS₀.isStandardized 1
  have hS01 : S₀ 0 1 = 1 / 2 := by simp [S₀]
  simp only [Matrix.covToCorr_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, d, hS00, hS11,
    hS01] at h01
  norm_num at h01

/-- **Counterexample to unsigned diagonal affine invariance (`GFTfinitesample.tex:132`)**:
for $n = 2$, $T = 4$, $X = ((1, 1), (-1, -1), (1, 0), (-1, 0))$ (which has positive-definite sample
covariance $\hat{\Sigma} = \bigl[\begin{smallmatrix} 1 & 1/2 \\ 1/2 & 1/2 \end{smallmatrix}\bigr]$),
and the nonsingular diagonal scaling $D = \mathrm{diag}(-1, 1)$, $\hat{C}(D X) \ne \hat{C}(X)$ (the
$(0, 1)$ sample correlation flips sign from $1/\sqrt{2}$ to $-1/\sqrt{2}$). Same-sign nonzero
diagonal scaling ($d_i d_j > 0$ in `sampleCorr_affine_diag_of_mul_pos`) is therefore sharp. -/
theorem sampleCorr_affine_diag_counterexample :
    let X : Fin 4 → Fin 2 → ℝ := ![ ![1, 1], ![-1, -1], ![1, 0], ![-1, 0] ]
    let d : Fin 2 → ℝ := ![-1, 1]
    (∀ i : Fin 2, d i ≠ 0) ∧
      (sampleCov X).PosDef ∧
      sampleCorr (fun t ↦ Matrix.diagonal d *ᵥ X t + 0) ≠ sampleCorr X := by
  dsimp only
  set X : Fin 4 → Fin 2 → ℝ := ![ ![1, 1], ![-1, -1], ![1, 0], ![-1, 0] ]
  set d : Fin 2 → ℝ := ![-1, 1]
  have hcov_entry :
      sampleCov X 0 0 = 1 ∧ sampleCov X 0 1 = 1 / 2 ∧
      sampleCov X 1 0 = 1 / 2 ∧ sampleCov X 1 1 = 1 / 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp [sampleCov_def, sampleMean_def, Fin.sum_univ_four, X]
      norm_num
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [d], ?_, fun heq ↦ ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hcov_entry]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hcov_entry]
      by_cases h1 : v 1 = 0
      · have h0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i <;> [exact h0; exact h1])
        have hsq : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
        rw [h1]; nlinarith
      · have hsq : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (v 0 + v 1 / 2)]
  · have h01 := congrFun (congrFun heq 0) 1
    set Y : Fin 4 → Fin 2 → ℝ := fun t ↦ Matrix.diagonal d *ᵥ X t + 0
    have hY_vals :
        Y 0 = ![-1, 1] ∧ Y 1 = ![1, -1] ∧ Y 2 = ![-1, 0] ∧ Y 3 = ![1, 0] := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · ext i; fin_cases i <;> simp [Y, X, d, Matrix.mulVec_diagonal]
    have hmean_Y : sampleMean Y = 0 := by
      ext i
      rw [sampleMean_def, Fin.sum_univ_four, hY_vals.1, hY_vals.2.1, hY_vals.2.2.1,
        hY_vals.2.2.2]
      fin_cases i <;> simp
    have hcov_scaled :
        sampleCov Y 0 0 = 1 ∧ sampleCov Y 0 1 = -(1 / 2) ∧ sampleCov Y 1 1 = 1 / 2 := by
      refine ⟨?_, ?_, ?_⟩ <;>
      · rw [sampleCov_def, hmean_Y, Fin.sum_univ_four, hY_vals.1, hY_vals.2.1,
          hY_vals.2.2.1, hY_vals.2.2.2]
        simp
        norm_num
    have h01' : sampleCorr Y 0 1 = sampleCorr X 0 1 := h01
    simp only [sampleCorr_def, Matrix.covToCorr_apply, hcov_entry, hcov_scaled,
      Real.sqrt_one, inv_one, one_mul] at h01'
    have hinv_pos : (0 : ℝ) < (Real.sqrt (1 / 2))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    nlinarith

/-- Helper building an iid infinite product sample from any zero-mean elliptical law. -/
private lemma exists_iid_elliptical_of_law {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hEll : IsEllipticalZeroMean S κ μ) :
    ∃ (P : Measure (ℕ → EuclideanSpace ℝ (Fin n))),
      IsProbabilityMeasure P ∧
      iIndepFun (fun (t : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin n)) ↦ ω t) P ∧
      (∀ t : ℕ, IdentDistrib (fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦ ω t)
        (fun ω ↦ ω 0) P P) ∧
      IsEllipticalZeroMean S κ (P.map fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦ ω 0) := by
  let _ : IsProbabilityMeasure μ := hEll.isProbabilityMeasure
  let P : Measure (ℕ → EuclideanSpace ℝ (Fin n)) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hmap : ∀ t : ℕ, P.map (fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦ ω t) = μ := fun t ↦
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ) t
  refine ⟨P, inferInstance, ?_, fun t ↦ ?_, by rwa [hmap 0]⟩
  · simpa using ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ μ) (X := fun _ ↦ (id : EuclideanSpace ℝ (Fin n) → _))
      (fun _ ↦ measurable_id)
  · exact ⟨(measurable_pi_apply t).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmap t).trans (hmap 0).symm⟩

/-- **End-to-end non-vacuity witness on a $3 \times 3$ non-identity Toeplitz correlation matrix**:
for $C_0 = \mathrm{toeplitzCorrMatrix}\,3\,(1/2)$ ($C_0 \ne I_3$, $C_0$ positive-definite
correlation matrix) and BOTH $\kappa = 0$ (Gaussian) and $\kappa = 1/4$ (non-Gaussian scale
mixture), there exist probability spaces and iid processes simultaneously satisfying all hypotheses
and conclusions of `theorem_spectral_bound`, `tendstoInDistribution_zStatGft_elliptical`, and
`tendstoInDistribution_waldStatGft_elliptical`. -/
theorem exists_theorem_spectral_bound_toeplitz_witness :
    let C₀ : Matrix (Fin 3) (Fin 3) ℝ := toeplitzCorrMatrix 3 (1 / 2)
    IsCorrelationMatrix C₀ ∧ C₀ ≠ 1 ∧
      ∀ κ ∈ ({(0 : ℝ), (1 / 4 : ℝ)} : Set ℝ),
        ∃ (P : Measure (ℕ → EuclideanSpace ℝ (Fin 3)))
          (_ : IsProbabilityMeasure P),
          let X : ℕ → (ℕ → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) := fun t ω ↦ ω t
          let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card (StrictLowerTri 3))) :=
            isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
          iIndepFun X P ∧
          (∀ t, IdentDistrib (X t) (X 0) P P) ∧
          IsEllipticalZeroMean C₀ κ (P.map (X 0)) ∧
          C₀.PosDef ∧
          TendstoInDistribution
            (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) •
              WithLp.toLp 2 (gftVec (sampleCorrSeq X T ω) - gftVec (Matrix.covToCorr C₀)))
            atTop id (fun _ ↦ P) (multivariateGaussian 0 (avarGft (Matrix.covToCorr C₀) κ)) ∧
          ‖avarGft (Matrix.covToCorr C₀) κ‖ ≤ (1 + κ) * ‖piMatrix (Matrix.covToCorr C₀)‖ ^ 2 ∧
          TendstoInDistribution
            (fun (T : ℕ) ω ↦ WithLp.toLp 2
              (zStatGft T (sampleCorrSeq X T ω) (Matrix.covToCorr C₀) κ))
            atTop id (fun _ ↦ P) (multivariateGaussian 0 1) ∧
          TendstoInDistribution
            (fun (T : ℕ) ω ↦ waldStatGft T (sampleCorrSeq X T ω) (Matrix.covToCorr C₀) κ)
            atTop id (fun _ ↦ P) (chiSquaredMeasure (Fintype.card (StrictLowerTri 3))) := by
  dsimp only
  set C₀ : Matrix (Fin 3) (Fin 3) ℝ := toeplitzCorrMatrix 3 (1 / 2)
  have hC₀ : IsCorrelationMatrix C₀ :=
    isCorrelationMatrix_toeplitzCorrMatrix 3 (by norm_num)
  have hne : C₀ ≠ 1 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [C₀] at h01
  refine ⟨hC₀, hne, fun κ hκ ↦ ?_⟩
  have hlaw : ∃ μ : Measure (EuclideanSpace ℝ (Fin 3)), IsEllipticalZeroMean C₀ κ μ := by
    rcases hκ with rfl | rfl
    · exact ⟨multivariateGaussian 0 C₀, isEllipticalZeroMean_multivariateGaussian hC₀.posSemidef⟩
    · exact exists_isEllipticalZeroMean_pos_kurtosis hC₀.posSemidef
  obtain ⟨μ, hμ⟩ := hlaw
  obtain ⟨P, hP, hindep, hident, hEll⟩ := exists_iid_elliptical_of_law hμ
  let _ : IsProbabilityMeasure P := hP
  let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card (StrictLowerTri 3))) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  have hthm := theorem_spectral_bound hindep hident hEll hC₀.posDef
    (⟨aemeasurable_id, Measure.map_id⟩ :
      HasLaw id (multivariateGaussian 0 (avarGft (Matrix.covToCorr C₀) κ))
        (multivariateGaussian 0 (avarGft (Matrix.covToCorr C₀) κ)))
  have hz := tendstoInDistribution_zStatGft_elliptical hindep hident hEll hC₀.posDef
    (⟨aemeasurable_id, Measure.map_id⟩ :
      HasLaw id (multivariateGaussian 0 (1 : Matrix (StrictLowerTri 3) (StrictLowerTri 3) ℝ))
        (multivariateGaussian 0 1))
  have hw := tendstoInDistribution_waldStatGft_elliptical hindep hident hEll hC₀.posDef
  exact ⟨P, hP, hindep, hident, hEll, hC₀.posDef, hthm.1, hthm.2.1, hz, hw⟩

end Papers.arxiv_2606_13864
