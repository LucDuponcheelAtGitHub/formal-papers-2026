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

public import Papers.arxiv_2606_13864.SampleMeasurability
public import Papers.arxiv_2606_13864.EllipticalMoments
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Papers.arxiv_2606_13864.GaussianSlutsky

/-!
# Asymptotic Normality for Sample Covariance and Correlation Estimators

This module establishes the probabilistic asymptotic normality results of `arXiv:2606.13864v1`
(*The Generalized Fisher Transformation: Finite-Sample Properties and Inference* by Ilya Archakov
and Peter Reinhard Hansen) under standard Lean axioms:

1. General iid finite-fourth-moment sample covariance CLT and the Appendix B general fourth-moment
   sample correlation CLT (`asymptoticCovCorrGeneral`), together with the induced Appendix B
   coordinate asymptotic covariance matrices (`avarRhoGeneral`, `avarPhiGeneral`,
   `avarGftGeneral`) and joint limit distributions for $\hat{\varrho}$, $\hat{\phi}$, and
   $\hat{\gamma}$.
2. Browne–Shapiro (1986) elliptical sample covariance CLT, elliptical sample correlation CLT
   (`eq:VC`), and the three limit distributions (`eq:LimitDistributions`) for $\hat{\varrho}$,
   $\hat{\phi}$, and $\hat{\gamma}$.

## Main declarations

* `Papers.«arxiv-2606.13864».avarRhoGeneral`, `Papers.«arxiv-2606.13864».avarPhiGeneral`,
  `Papers.«arxiv-2606.13864».avarGftGeneral`: Appendix B general fourth-moment asymptotic
  covariance matrices for $\hat{\varrho}$, $\hat{\phi}$, and $\hat{\gamma}$.
* `Papers.«arxiv-2606.13864».tendstoInDistribution_sampleCov`,
  `Papers.«arxiv-2606.13864».tendstoInDistribution_sampleCorr_general`,
  `Papers.«arxiv-2606.13864».tendstoInDistribution_rhoVec_general`,
  `Papers.«arxiv-2606.13864».tendstoInDistribution_phiVec_general`,
  `Papers.«arxiv-2606.13864».tendstoInDistribution_gftVec_general`: general iid finite-fourth-moment
  sample covariance, sample correlation, and coordinate CLTs.
* `Papers.«arxiv-2606.13864».tendstoInDistribution_sampleCov_elliptical`,
  `Papers.«arxiv-2606.13864».tendstoInDistribution_sampleCorr_elliptical`,
  `Papers.«arxiv-2606.13864».tendstoInDistribution_rhoVec_elliptical`,
  `Papers.«arxiv-2606.13864».tendstoInDistribution_phiVec_elliptical`,
  `Papers.«arxiv-2606.13864».tendstoInDistribution_gftVec_elliptical`: elliptical CLTs (`eq:VC`,
  `eq:LimitDistributions`).

## Source correspondence

* `GFTfinitesample.tex` (`arXiv:2606.13864v1`):
  * Section 2 (Eq. (1), lines 148–152): joint asymptotic normality of
    $\hat{\varrho}$, $\hat{\phi}$, and $\hat{\gamma}$.
  * Appendix A (Eq. (6), lines 825–836): Browne–Shapiro elliptical sample covariance and
    correlation CLTs.
  * Appendix B (lines 895–932): general fourth-moment sample correlation
    CLT and coordinate asymptotic covariance formulas $V_\varrho$, $V_\phi$, $V_\gamma$.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Filter Topology MeasureTheory ProbabilityTheory
open scoped Kronecker ENNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2606_13864

/-! ### 1. Shared Measurability, Symmetry, and Appendix B Covariance Definitions -/

/-- The Hölder triple $(4, 4, 2)$ in `ℝ≥0∞`. -/
private lemma holderTriple_4_4_2 : ENNReal.HolderTriple 4 4 2 := by
  constructor
  rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Identity random variable `id` has law `μ` under `μ`. -/
private lemma hasLaw_id_measure {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    HasLaw id μ μ :=
  ⟨aemeasurable_id, Measure.map_id⟩

/-- Borel measurability of the raw correlation vectorization
`v ↦ WithLp.toLp 2 (rhoVec (mat v))`. -/
private lemma measurable_toLp_rhoVec {n : ℕ} :
    Measurable (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦
      WithLp.toLp 2 (rhoVec (euclidToMat v))) := by
  refine (PiLp.continuous_toLp 2 (fun _ : StrictLowerTri n ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun p ↦ ?_)
  have heq : (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦ rhoVec (euclidToMat v) p) =
      fun v ↦ v (p.1.2, p.1.1) := by
    funext v; simp [rhoVec_apply, euclidToMat_apply]
  rw [heq]
  exact (PiLp.continuous_apply 2 (fun _ : Fin n × Fin n ↦ ℝ) (p.1.2, p.1.1)).measurable

/-- Borel measurability of the Fisher-transformed vectorization
`v ↦ WithLp.toLp 2 (phiVec (mat v))`. -/
private lemma measurable_toLp_phiVec {n : ℕ} :
    Measurable (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦
      WithLp.toLp 2 (phiVec (euclidToMat v))) := by
  have hmeas_fisher : Measurable fisherScalar := by
    have heq : fisherScalar = fun r ↦ (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) := rfl
    rw [heq]
    exact (Real.measurable_log.comp
      ((measurable_const.add measurable_id).div (measurable_const.sub measurable_id))).const_mul _
  refine (PiLp.continuous_toLp 2 (fun _ : StrictLowerTri n ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun p ↦ ?_)
  have heq : (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦ phiVec (euclidToMat v) p) =
      fun v ↦ fisherScalar (v (p.1.2, p.1.1)) := by
    funext v; simp [phiVec_apply, euclidToMat_apply]
  rw [heq]
  exact hmeas_fisher.comp
    (PiLp.continuous_apply 2 (fun _ : Fin n × Fin n ↦ ℝ) (p.1.2, p.1.1)).measurable

/-- Borel measurability of the symmetrized GFT map
`v ↦ WithLp.toLp 2 (gftVec (symmPart (mat v)))`. -/
private lemma measurable_toLp_gftVec_symmPart {n : ℕ} :
    Measurable (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦
      WithLp.toLp 2 (gftVec (symmPart (euclidToMat v)))) := by
  have hvecl : Measurable (vecl (n := n)) :=
    measurable_pi_iff.mpr fun p ↦ Matrix.measurable_apply (i := p.1.1) (j := p.1.2)
  exact (PiLp.continuous_toLp 2 (fun _ : StrictLowerTri n ↦ ℝ)).measurable.comp
    (hvecl.comp (measurable_matrixLog.comp
      ((continuous_symmPart n).measurable.comp (measurable_euclidToMat n))))

/-- General fourth-moment asymptotic covariance matrix $V_\varrho(C) = E_l V_C E_l'$ of the raw
sample correlation vector $\sqrt{T}(\hat{\varrho}_T - \varrho)$. -/
def avarRhoGeneral {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (κ₄ : Fin n → Fin n → Fin n → Fin n → ℝ) :
    Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ :=
  elimMatrix n * asymptoticCovCorrGeneral C κ₄ * (elimMatrix n)ᵀ

theorem avarRhoGeneral_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (κ₄ : Fin n → Fin n → Fin n → Fin n → ℝ) :
    avarRhoGeneral C κ₄ =
      elimMatrix n * asymptoticCovCorrGeneral C κ₄ * (elimMatrix n)ᵀ := by
  rfl

/-- General fourth-moment asymptotic covariance matrix
$V_\phi(C) = D_\varrho E_l V_C E_l' D_\varrho$ of the element-wise Fisher-transformed correlation
vector $\sqrt{T}(\hat{\phi}_T - \phi)$. -/
def avarPhiGeneral {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (κ₄ : Fin n → Fin n → Fin n → Fin n → ℝ) :
    Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ :=
  fisherJacobianDiag C * elimMatrix n * asymptoticCovCorrGeneral C κ₄ *
    (elimMatrix n)ᵀ * fisherJacobianDiag C

theorem avarPhiGeneral_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (κ₄ : Fin n → Fin n → Fin n → Fin n → ℝ) :
    avarPhiGeneral C κ₄ =
      fisherJacobianDiag C * elimMatrix n * asymptoticCovCorrGeneral C κ₄ *
        (elimMatrix n)ᵀ * fisherJacobianDiag C := by
  rfl

/-- General fourth-moment asymptotic covariance matrix
$V_\gamma(C) = E_l A_C^{-1} V_C A_C^{-1} E_l'$ of the GFT coordinate vector
$\sqrt{T}(\hat{\gamma}_T - \gamma)$. -/
def avarGftGeneral {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (κ₄ : Fin n → Fin n → Fin n → Fin n → ℝ) :
    Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ :=
  elimMatrix n * (expJacobian C)⁻¹ * asymptoticCovCorrGeneral C κ₄ *
    (expJacobian C)⁻¹ * (elimMatrix n)ᵀ

theorem avarGftGeneral_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (κ₄ : Fin n → Fin n → Fin n → Fin n → ℝ) :
    avarGftGeneral C κ₄ =
      elimMatrix n * (expJacobian C)⁻¹ * asymptoticCovCorrGeneral C κ₄ *
        (expJacobian C)⁻¹ * (elimMatrix n)ᵀ := by
  rfl

/-- Symmetric-subspace invariance of `asymptoticCovCorrGeneral`: $N_n V_C N_n' = V_C$ whenever $C$
is symmetric and the fourth-moment tensor $\kappa_4$ is symmetric within each index pair. -/
private lemma symmMatrix_mul_asymptoticCovCorrGeneral_mul_transpose {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm)
    {κ₄ : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hκL : ∀ i j k l, κ₄ j i k l = κ₄ i j k l)
    (hκR : ∀ i j k l, κ₄ i j l k = κ₄ i j k l) :
    symmMatrix n * asymptoticCovCorrGeneral C κ₄ * (symmMatrix n)ᵀ =
      asymptoticCovCorrGeneral C κ₄ := by
  have hCsym (a b : Fin n) : C b a = C a b := by simpa using congrFun (congrFun hC a) b
  have hcommL : commMatrix n * asymptoticCovCorrGeneral C κ₄ = asymptoticCovCorrGeneral C κ₄ := by
    ext ⟨j, i⟩ ⟨l, k⟩
    rw [commMatrix_def, Matrix.kroneckerComm_mul]
    change asymptoticCovCorrGeneral C κ₄ (i, j) (l, k) =
      asymptoticCovCorrGeneral C κ₄ (j, i) (l, k)
    simp only [asymptoticCovCorrGeneral_apply, hκL, hCsym j i]
    ring
  have hcommR : asymptoticCovCorrGeneral C κ₄ * commMatrix n = asymptoticCovCorrGeneral C κ₄ := by
    ext ⟨j, i⟩ ⟨l, k⟩
    rw [commMatrix_def, Matrix.mul_kroneckerComm]
    change asymptoticCovCorrGeneral C κ₄ (j, i) (k, l) =
      asymptoticCovCorrGeneral C κ₄ (j, i) (l, k)
    simp only [asymptoticCovCorrGeneral_apply, hκR, hCsym l k]
    ring
  have hsymL : symmMatrix n * asymptoticCovCorrGeneral C κ₄ = asymptoticCovCorrGeneral C κ₄ := by
    rw [symmMatrix_def, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hcommL]
    ext p q
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hsymR : asymptoticCovCorrGeneral C κ₄ * symmMatrix n = asymptoticCovCorrGeneral C κ₄ := by
    rw [symmMatrix_def, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hcommR]
    ext p q
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [symmMatrix_transpose, hsymL, hsymR]

/-! ### 2. General Sample Covariance CLT and Appendix B Sample Correlation CLTs -/

/-- **General iid finite-fourth-moment sample covariance CLT**: for iid $X_t \in \mathbb{R}^n$
with finite fourth moments, mean $\mu = \mathbb{E}[X_0]$, covariance
$\Sigma = \mathrm{Cov}(X_0)$, and outer-product covariance
$\Gamma = \mathrm{Cov}(\mathrm{vec}((X_0 - \mu)(X_0 - \mu)'))$, the normalized sample covariance
matrix $\sqrt{T}\,\mathrm{vec}(\hat{\Sigma}_T - \Sigma)$ converges in distribution to
$\mathcal{N}(0, \Gamma)$. -/
theorem tendstoInDistribution_sampleCov {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {Z : Ω' → EuclideanSpace ℝ (Fin n × Fin n)}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hLp : MemLp (X 0) 4 P)
    (hZ : HasLaw Z
      (multivariateGaussian 0
        (TauCeti.covMatrix (P.map fun ω ↦
          vecToEuclid (Matrix.vecMulVec
            (X 0 ω - ∫ ω', X 0 ω' ∂P).ofLp (X 0 ω - ∫ ω', X 0 ω' ∂P).ofLp)))) P') :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) •
        vecToEuclid (sampleCovSeq X T ω - TauCeti.covMatrix (P.map (X 0))))
      atTop Z (fun _ ↦ P) P' := by
  set μ : EuclideanSpace ℝ (Fin n) := ∫ ω', X 0 ω' ∂P
  set S : Matrix (Fin n) (Fin n) ℝ := TauCeti.covMatrix (P.map (X 0))
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n × Fin n) :=
    fun v ↦ vecToEuclid (Matrix.vecMulVec (v - μ).ofLp (v - μ).ofLp)
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin n × Fin n) := fun t ω ↦ φ (X t ω)
  have hφ_cont : Continuous φ := by
    have hφ_eq : φ = fun v ↦ WithLp.toLp 2 (Matrix.vecMulVec (v - μ).ofLp (v - μ).ofLp).vec := by
      funext v; exact vecToEuclid_def _
    rw [hφ_eq]
    exact continuous_toLp_vecMulVec.comp (continuous_id.sub continuous_const)
  have hY_indep : iIndepFun Y P := hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ_cont.measurable)
  have hY_ident : ∀ t, IdentDistrib (Y t) (Y 0) P P := fun t ↦
    (hident t).comp hφ_cont.measurable
  have hLp2 : MemLp (X 0) 2 P := hLp.mono_exponent (by norm_num)
  have hY_Lp2 : MemLp (Y 0) 2 P := by
    have hsub4 : MemLp (fun ω ↦ X 0 ω - μ) 4 P := hLp.sub (memLp_const μ)
    have hnorm4 : MemLp (fun ω ↦ ‖X 0 ω - μ‖) 4 P := hsub4.norm
    have _ : ENNReal.HolderTriple 4 4 2 := holderTriple_4_4_2
    have hnorm2 : MemLp (fun ω ↦ ‖X 0 ω - μ‖ ^ 2) 2 P := by
      simpa [sq] using hnorm4.fun_mul hnorm4
    refine hnorm2.mono' (hφ_cont.measurable.comp_aemeasurable
      (hident 0).aemeasurable_fst).aestronglyMeasurable ?_
    filter_upwards with ω
    exact (norm_vecToEuclid_vecMulVec (X 0 ω - μ)).le
  have hY_mean : ∫ ω', Y 0 ω' ∂P = vecToEuclid S := by
    ext ⟨j, i⟩
    let hproj : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] ℝ :=
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n × Fin n ↦ ℝ) (j, i)
    rw [show (∫ ω', Y 0 ω' ∂P) (j, i) = hproj (∫ ω', Y 0 ω' ∂P) from rfl,
      ← hproj.integral_comp_comm (hY_Lp2.integrable one_le_two)]
    have hproj_Y : (fun ω' ↦ hproj (Y 0 ω')) =
        fun ω' ↦ (X 0 ω' i - μ i) * (X 0 ω' j - μ j) := by
      funext ω'
      simp [hproj, Y, φ, vecToEuclid_apply, Matrix.vecMulVec_apply]
    rw [hproj_Y, vecToEuclid_apply]
    rw [show S i j = cov[fun ω' ↦ X 0 ω' i, fun ω' ↦ X 0 ω' j; P] from
      covMatrix_map_apply hLp2 i j, ProbabilityTheory.covariance]
    have hμ_coord (k : Fin n) : μ k = ∫ ω', X 0 ω' k ∂P :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) k).integral_comp_comm
        (hLp2.integrable one_le_two)).symm
    simp_rw [hμ_coord]
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hY_indep hY_ident hY_Lp2 hZ
  rw [hY_mean] at hclt
  have hAEM_target : ∀ (T : ℕ), AEMeasurable (fun ω ↦ Real.sqrt (T : ℝ) •
      vecToEuclid (sampleCovSeq X T ω - S)) P := fun T ↦ by
    have hcov := aemeasurable_sampleCovSeq (fun t ↦ (hident t).aemeasurable_fst) T
    have hsub : AEMeasurable (fun ω ↦ sampleCovSeq X T ω - S) P := hcov.sub_const S
    exact (measurable_const_smul (Real.sqrt (T : ℝ))).comp_aemeasurable
      ((measurable_vecToEuclid n).comp_aemeasurable hsub)
  exact tendstoInDistribution_of_tendsto_measure_dist_ge hclt hAEM_target fun _ hε ↦
    tendsto_measure_dist_sampleCovSeq_sub_sum hindep hident hLp2 S hε

/-- Diagonal entries of a positive-definite real matrix are strictly positive. -/
private lemma posDef_diag_pos {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (i : Fin n) : 0 < S i i := by
  have hne : Pi.single i (1 : ℝ) ≠ 0 := ne_of_apply_ne (fun f : Fin n → ℝ ↦ f i) (by simp)
  have hpos := hS.dotProduct_mulVec_pos hne
  rwa [star_trivial, Matrix.mulVec_single_one, single_dotProduct, one_mul] at hpos

/-- Standardization and delta-method covariance identity for a single finite-fourth-moment
$\mathbb{R}^n$-valued random vector $X$ with positive-definite covariance $\Sigma$. -/
private lemma standardized_outer_covMatrix_conj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hLp : MemLp X 4 P) (hS : (TauCeti.covMatrix (P.map X)).PosDef) :
    let μ := ∫ ω', X ω' ∂P
    let S := TauCeti.covMatrix (P.map X)
    let C := Matrix.covToCorr S
    let d : Fin n → ℝ := fun i ↦ (Real.sqrt (S i i))⁻¹
    let U : Ω → EuclideanSpace ℝ (Fin n) :=
      fun ω ↦ (Matrix.diagonal d).toEuclideanLin (X ω - μ)
    let ΓU := TauCeti.covMatrix (P.map fun ω ↦
      vecToEuclid (Matrix.vecMulVec (U ω - ∫ ω', U ω' ∂P).ofLp (U ω - ∫ ω', U ω' ∂P).ofLp))
    let κ₄ : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l ↦
      (∫ ω, (X ω i - μ i) * (X ω j - μ j) * (X ω k - μ k) * (X ω l - μ l) ∂P) /
        Real.sqrt (S i i * S j j * S k k * S l l)
    TauCeti.covMatrix (P.map U) = C ∧
      ΓU.PosSemidef ∧
      corrJacobian C * ΓU * (corrJacobian C)ᵀ = asymptoticCovCorrGeneral C κ₄ := by
  intro μ S C d U ΓU κ₄
  have hC : IsCorrelationMatrix C := isCorrelationMatrix_covToCorr hS
  have hS_diag_pos : ∀ i : Fin n, 0 < S i i := posDef_diag_pos hS
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap (Matrix.diagonal d).toEuclideanLin
  have hU_apply : ∀ ω i, U ω i = d i * (X ω i - μ i) := fun ω i ↦ by
    simp [U, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hU_Lp4 : MemLp U 4 P := L.comp_memLp' (hLp.sub (memLp_const μ))
  have hU_Lp2 : MemLp U 2 P := hU_Lp4.mono_exponent (by norm_num)
  have hX_Lp2 : MemLp X 2 P := hLp.mono_exponent (by norm_num)
  have hU_mean : ∫ ω', U ω' ∂P = 0 := by
    have h1 : ∫ ω', U ω' ∂P = L (∫ ω', (X ω' - μ) ∂P) :=
      L.integral_comp_comm ((hLp.sub (memLp_const μ)).integrable (by norm_num))
    rw [h1, integral_sub (hLp.integrable (by norm_num)) (integrable_const μ),
      integral_const, probReal_univ, one_smul, sub_self, map_zero]
  have hU_cov : TauCeti.covMatrix (P.map U) = C := by
    ext i j
    rw [covMatrix_map_apply hU_Lp2 i j, show C i j = d i * S i j * d j from
      Matrix.covToCorr_apply S i j]
    have hUi : (fun ω ↦ U ω i) = fun ω ↦ d i * (X ω i - μ i) := funext fun ω ↦ hU_apply ω i
    have hUj : (fun ω ↦ U ω j) = fun ω ↦ d j * (X ω j - μ j) := funext fun ω ↦ hU_apply ω j
    have hXi_int : Integrable (fun ω ↦ X ω i) P :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).integrable_comp (hX_Lp2.integrable one_le_two)
    have hXj_int : Integrable (fun ω ↦ X ω j) P :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) j).integrable_comp (hX_Lp2.integrable one_le_two)
    rw [hUi, hUj, covariance_const_mul_left, covariance_const_mul_right,
      covariance_sub_const_right hXj_int, covariance_sub_const_left hXi_int,
      ← covMatrix_map_apply hX_Lp2 i j]
    ring
  have _ : ENNReal.HolderTriple 4 4 2 := holderTriple_4_4_2
  have hY0_Lp2 : MemLp (fun ω ↦ vecToEuclid (Matrix.vecMulVec (U ω).ofLp (U ω).ofLp)) 2 P := by
    have hnorm2 : MemLp (fun ω ↦ ‖U ω‖ ^ 2) 2 P := by
      simpa [sq] using hU_Lp4.norm.fun_mul hU_Lp4.norm
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦
        vecToEuclid (Matrix.vecMulVec v.ofLp v.ofLp)) := by
      have heq : (fun v : EuclideanSpace ℝ (Fin n) ↦
          vecToEuclid (Matrix.vecMulVec v.ofLp v.ofLp)) =
          fun v ↦ WithLp.toLp 2 (Matrix.vecMulVec v.ofLp v.ofLp).vec := by
        funext v; exact vecToEuclid_def _
      rw [heq]
      exact continuous_toLp_vecMulVec
    refine hnorm2.mono' (hcont.measurable.comp_aemeasurable
      hU_Lp4.aestronglyMeasurable.aemeasurable).aestronglyMeasurable ?_
    filter_upwards with ω
    exact (norm_vecToEuclid_vecMulVec _).le
  have hΓU_psd : ΓU.PosSemidef := by
    have hrew : ΓU = TauCeti.covMatrix (P.map fun ω ↦
        vecToEuclid (Matrix.vecMulVec (U ω).ofLp (U ω).ofLp)) := by
      simp only [ΓU, hU_mean, sub_zero]
    rw [hrew]
    exact posSemidef_covMatrix_map hY0_Lp2
  have hU_coord4 (i : Fin n) : MemLp (fun ω ↦ U ω i) 4 P :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).comp_memLp' hU_Lp4
  have hU_prod2 (i j : Fin n) : MemLp (fun ω ↦ U ω i * U ω j) 2 P :=
    (hU_coord4 i).fun_mul (hU_coord4 j)
  have hΓU_eq : ΓU = (Matrix.of fun (j, i) (l, k) ↦ κ₄ i j k l) - Matrix.vecMulVec C.vec C.vec := by
    ext ⟨j, i⟩ ⟨l, k⟩
    simp only [ΓU, hU_mean, sub_zero]
    rw [covMatrix_map_apply hY0_Lp2 (j, i) (l, k), Matrix.sub_apply, Matrix.of_apply,
      Matrix.vecMulVec_apply]
    have h1 : (fun ω ↦ vecToEuclid (Matrix.vecMulVec (U ω).ofLp (U ω).ofLp) (j, i)) =
        fun ω ↦ U ω i * U ω j := by
      funext ω; simp [vecToEuclid_apply, Matrix.vecMulVec_apply]
    have h2 : (fun ω ↦ vecToEuclid (Matrix.vecMulVec (U ω).ofLp (U ω).ofLp) (l, k)) =
        fun ω ↦ U ω k * U ω l := by
      funext ω; simp [vecToEuclid_apply, Matrix.vecMulVec_apply]
    rw [h1, h2, covariance_eq_sub (hU_prod2 i j) (hU_prod2 k l)]
    have hmean_prod (a b : Fin n) : ∫ ω, U ω a * U ω b ∂P = C a b := by
      have hma : ∫ ω, U ω a ∂P = 0 := by
        rw [show (fun ω ↦ U ω a) =
            fun ω ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) a (U ω) from rfl,
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) a).integral_comp_comm
            (hU_Lp2.integrable one_le_two), hU_mean]
        rfl
      have hcov_ab : cov[fun ω ↦ U ω a, fun ω ↦ U ω b; P] = C a b := by
        rw [← covMatrix_map_apply hU_Lp2 a b, hU_cov]
      rw [covariance_eq_sub ((hU_coord4 a).mono_exponent (by norm_num))
        ((hU_coord4 b).mono_exponent (by norm_num)), hma, zero_mul, sub_zero] at hcov_ab
      exact hcov_ab
    have h4 :
        ∫ ω, ((fun ω' ↦ U ω' i * U ω' j) * (fun ω' ↦ U ω' k * U ω' l)) ω ∂P = κ₄ i j k l := by
      have hrew :
          (fun ω ↦ ((fun ω' ↦ U ω' i * U ω' j) * (fun ω' ↦ U ω' k * U ω' l)) ω) =
            fun ω ↦ (d i * d j * d k * d l) *
              ((X ω i - μ i) * (X ω j - μ j) * (X ω k - μ k) * (X ω l - μ l)) := by
        funext ω
        simp only [Pi.mul_apply, hU_apply]
        ring
      rw [hrew, integral_const_mul]
      have hsqrt_prod :
          d i * d j * d k * d l = (Real.sqrt (S i i * S j j * S k k * S l l))⁻¹ := by
        dsimp only [d]
        rw [Real.sqrt_mul (mul_pos (mul_pos (hS_diag_pos i) (hS_diag_pos j)) (hS_diag_pos k)).le,
          Real.sqrt_mul (mul_pos (hS_diag_pos i) (hS_diag_pos j)).le,
          Real.sqrt_mul (hS_diag_pos i).le]
        ring
      rw [hsqrt_prod]
      dsimp only [κ₄]
      rw [div_eq_inv_mul]
    rw [h4, hmean_prod i j, hmean_prod k l]
    rfl
  have hcov_conj :
      corrJacobian C * ΓU * (corrJacobian C)ᵀ = asymptoticCovCorrGeneral C κ₄ := by
    have hvec0 :
        corrJacobian C * Matrix.vecMulVec C.vec C.vec * (corrJacobian C)ᵀ = 0 := by
      have hmul :
          corrJacobian C * Matrix.vecMulVec C.vec C.vec * (corrJacobian C)ᵀ =
            Matrix.vecMulVec (corrJacobian C *ᵥ C.vec) (corrJacobian C *ᵥ C.vec) := by
        ext p q
        simp [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
          mul_assoc, mul_left_comm, mul_comm]
      rw [hmul, corrJacobian_mulVec_vec_self hC]
      ext p q; simp [Matrix.vecMulVec_apply]
    rw [hΓU_eq, Matrix.mul_sub, Matrix.sub_mul, hvec0, sub_zero,
      asymptoticCovCorrGeneral_eq_corrJacobian_mul hC.isSymm]
  exact ⟨hU_cov, hΓU_psd, hcov_conj⟩

/-- Positive semidefiniteness of the general fourth-moment sample correlation asymptotic covariance
matrix for any finite-fourth-moment random vector with positive-definite covariance. -/
private lemma posSemidef_asymptoticCovCorrGeneral_of_memLp_four {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hLp : MemLp X 4 P) (hS : (TauCeti.covMatrix (P.map X)).PosDef) :
    (asymptoticCovCorrGeneral (Matrix.covToCorr (TauCeti.covMatrix (P.map X)))
      (fun i j k l ↦
        (∫ ω, (X ω i - (∫ ω', X ω' ∂P) i) * (X ω j - (∫ ω', X ω' ∂P) j) *
          (X ω k - (∫ ω', X ω' ∂P) k) * (X ω l - (∫ ω', X ω' ∂P) l) ∂P) /
        Real.sqrt (TauCeti.covMatrix (P.map X) i i * TauCeti.covMatrix (P.map X) j j *
          TauCeti.covMatrix (P.map X) k k * TauCeti.covMatrix (P.map X) l l))).PosSemidef := by
  have ⟨_, hΓU_psd, hcov_conj⟩ := standardized_outer_covMatrix_conj hLp hS
  rw [← hcov_conj]
  exact posSemidef_mul_mul_transpose hΓU_psd _

/-- **Appendix B general fourth-moment sample correlation CLT**: for iid $X_t \in \mathbb{R}^n$
with finite fourth moments, mean $\mu = \mathbb{E}[X_0]$, positive-definite covariance
$\Sigma = \mathrm{Cov}(X_0)$, correlation matrix $C = \mathrm{covToCorr}(\Sigma)$, and
standardized fourth-moment tensor
$\kappa_{ijkl} = \mathbb{E}[(X_{0,i}-\mu_i)(X_{0,j}-\mu_j)(X_{0,k}-\mu_k)(X_{0,l}-\mu_l)] /
\sqrt{\Sigma_{ii}\Sigma_{jj}\Sigma_{kk}\Sigma_{ll}}$, the normalized sample correlation matrix
$\sqrt{T}\,\mathrm{vec}(\hat{C}_T - C)$ converges in distribution to
$\mathcal{N}(0, \mathrm{asymptoticCovCorrGeneral}(C, \kappa_4))$. -/
theorem tendstoInDistribution_sampleCorr_general {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {Z : Ω' → EuclideanSpace ℝ (Fin n × Fin n)}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hLp : MemLp (X 0) 4 P)
    (hS : (TauCeti.covMatrix (P.map (X 0))).PosDef)
    (hZ : HasLaw Z
      (multivariateGaussian 0
        (asymptoticCovCorrGeneral (Matrix.covToCorr (TauCeti.covMatrix (P.map (X 0))))
          (fun i j k l ↦
            (∫ ω, (X 0 ω i - (∫ ω', X 0 ω' ∂P) i) * (X 0 ω j - (∫ ω', X 0 ω' ∂P) j) *
              (X 0 ω k - (∫ ω', X 0 ω' ∂P) k) * (X 0 ω l - (∫ ω', X 0 ω' ∂P) l) ∂P) /
            Real.sqrt (TauCeti.covMatrix (P.map (X 0)) i i *
              TauCeti.covMatrix (P.map (X 0)) j j *
              TauCeti.covMatrix (P.map (X 0)) k k *
              TauCeti.covMatrix (P.map (X 0)) l l)))) P') :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) •
        vecToEuclid (sampleCorrSeq X T ω - Matrix.covToCorr (TauCeti.covMatrix (P.map (X 0)))))
      atTop Z (fun _ ↦ P) P' := by
  set μ : EuclideanSpace ℝ (Fin n) := ∫ ω', X 0 ω' ∂P
  set S : Matrix (Fin n) (Fin n) ℝ := TauCeti.covMatrix (P.map (X 0))
  set C : Matrix (Fin n) (Fin n) ℝ := Matrix.covToCorr S
  have hC : IsCorrelationMatrix C := isCorrelationMatrix_covToCorr hS
  have hS_diag_pos : ∀ i : Fin n, 0 < S i i := posDef_diag_pos hS
  let d : Fin n → ℝ := fun i ↦ (Real.sqrt (S i i))⁻¹
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hS_diag_pos i))
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap (Matrix.diagonal d).toEuclideanLin
  let U : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦ L (X t ω - μ)
  have hU_indep : iIndepFun U P :=
    hindep.comp (fun _ v ↦ L (v - μ))
      (fun _ ↦ (L.continuous.comp (continuous_id.sub continuous_const)).measurable)
  have hU_ident : ∀ t, IdentDistrib (U t) (U 0) P P := fun t ↦
    (hident t).comp (L.continuous.comp (continuous_id.sub continuous_const)).measurable
  have hU_Lp4 : MemLp (U 0) 4 P := L.comp_memLp' (hLp.sub (memLp_const μ))
  have ⟨hU_cov, hΓU_psd, hcov_conj⟩ := standardized_outer_covMatrix_conj hLp hS
  let ΓU : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
    TauCeti.covMatrix (P.map fun ω ↦
      vecToEuclid (Matrix.vecMulVec (U 0 ω - ∫ ω', U 0 ω' ∂P).ofLp
        (U 0 ω - ∫ ω', U 0 ω' ∂P).ofLp))
  have hclt_U := tendstoInDistribution_sampleCov hU_indep hU_ident hU_Lp4
    (hasLaw_id_measure (multivariateGaussian 0 ΓU))
  have hU_cov' : TauCeti.covMatrix (P.map (U 0)) = C := by
    have hU0 : U 0 = fun ω ↦ (Matrix.diagonal d).toEuclideanLin (X 0 ω - μ) := rfl
    rw [hU0]
    exact hU_cov
  rw [hU_cov'] at hclt_U
  have hmeas_g : Measurable (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦
      vecToEuclid (Matrix.covToCorr (euclidToMat v))) :=
    (measurable_vecToEuclid n).comp (measurable_covToCorr.comp (measurable_euclidToMat n))
  have hclt_U' :
      TendstoInDistribution
        (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) • (vecToEuclid (sampleCovSeq U T ω) - vecToEuclid C))
        atTop id (fun _ ↦ P) (multivariateGaussian 0 ΓU) := by
    convert hclt_U using 1
    funext T ω; simp [vecToEuclid_sub]
  have hdelta := tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin
    hΓU_psd (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hclt_U'
    (hasLaw_id_measure (multivariateGaussian 0 ΓU))
    (fun T ↦ hmeas_g.comp_aemeasurable ((measurable_vecToEuclid n).comp_aemeasurable
      (aemeasurable_sampleCovSeq (fun t ↦ (hU_ident t).aemeasurable_fst) T)))
    (hasFDerivAt_covToCorr_vecToEuclid hC)
    (by rw [hcov_conj]; exact hZ)
  have hcovToCorr_C : Matrix.covToCorr C = C := by
    ext i j
    simp [Matrix.covToCorr_apply, hC.isStandardized i, hC.isStandardized j]
  have hsampleCorr_eq : ∀ T ω, sampleCorrSeq U T ω = sampleCorrSeq X T ω := fun T ω ↦ by
    have hU_form : U = fun t ω' ↦ (Matrix.diagonal d).toEuclideanLin (X t ω') + L (-μ) := by
      funext t ω'; simp [U, L, sub_eq_add_neg, map_add]
    rw [hU_form]
    exact sampleCorrSeq_affine_diag hd_pos (L (-μ)) X T ω
  convert hdelta using 1
  funext T ω
  change Real.sqrt (T : ℝ) • vecToEuclid (sampleCorrSeq X T ω - C) =
    Real.sqrt (T : ℝ) •
      (vecToEuclid (Matrix.covToCorr (euclidToMat (vecToEuclid (sampleCovSeq U T ω)))) -
        vecToEuclid (Matrix.covToCorr (euclidToMat (vecToEuclid C))))
  have hcovToCorr_U : Matrix.covToCorr (sampleCovSeq U T ω) = sampleCorrSeq U T ω := by
    rw [sampleCorrSeq_def, sampleCorr_def, sampleCovSeq_def]
  rw [euclidToMat_vecToEuclid, euclidToMat_vecToEuclid, hcovToCorr_C, vecToEuclid_sub,
    hcovToCorr_U, hsampleCorr_eq T ω]

/-- Delta-method specialization for smooth vector-valued functions of `sampleCorrSeq` under
general iid finite-fourth-moment sampling. -/
private lemma tendstoInDistribution_sampleCorr_general_delta {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {Z : Ω' → EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ (Fin n × Fin n) → EuclideanSpace ℝ ι}
    {A : Matrix ι (Fin n × Fin n) ℝ}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hLp : MemLp (X 0) 4 P) (hS : (TauCeti.covMatrix (P.map (X 0))).PosDef)
    (hg_meas : Measurable g)
    (hg_deriv : HasFDerivAt g (LinearMap.toContinuousLinearMap A.toEuclideanLin)
      (vecToEuclid (Matrix.covToCorr (TauCeti.covMatrix (P.map (X 0))))))
    (hZ : HasLaw Z
      (multivariateGaussian 0
        (A * asymptoticCovCorrGeneral (Matrix.covToCorr (TauCeti.covMatrix (P.map (X 0))))
          (fun i j k l ↦
            (∫ ω, (X 0 ω i - (∫ ω', X 0 ω' ∂P) i) * (X 0 ω j - (∫ ω', X 0 ω' ∂P) j) *
              (X 0 ω k - (∫ ω', X 0 ω' ∂P) k) * (X 0 ω l - (∫ ω', X 0 ω' ∂P) l) ∂P) /
            Real.sqrt (TauCeti.covMatrix (P.map (X 0)) i i *
              TauCeti.covMatrix (P.map (X 0)) j j *
              TauCeti.covMatrix (P.map (X 0)) k k *
              TauCeti.covMatrix (P.map (X 0)) l l)) * Aᵀ)) P') :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) •
        (g (vecToEuclid (sampleCorrSeq X T ω)) -
          g (vecToEuclid (Matrix.covToCorr (TauCeti.covMatrix (P.map (X 0)))))))
      atTop Z (fun _ ↦ P) P' := by
  set S := TauCeti.covMatrix (P.map (X 0))
  set C := Matrix.covToCorr S
  let κ₄ : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l ↦
    (∫ ω, (X 0 ω i - (∫ ω', X 0 ω' ∂P) i) * (X 0 ω j - (∫ ω', X 0 ω' ∂P) j) *
      (X 0 ω k - (∫ ω', X 0 ω' ∂P) k) * (X 0 ω l - (∫ ω', X 0 ω' ∂P) l) ∂P) /
    Real.sqrt (S i i * S j j * S k k * S l l)
  have hVC_psd : (asymptoticCovCorrGeneral C κ₄).PosSemidef :=
    posSemidef_asymptoticCovCorrGeneral_of_memLp_four hLp hS
  have hclt_C := tendstoInDistribution_sampleCorr_general hindep hident hLp hS
    (hasLaw_id_measure (multivariateGaussian 0 (asymptoticCovCorrGeneral C κ₄)))
  have hclt_C' :
      TendstoInDistribution
        (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) • (vecToEuclid (sampleCorrSeq X T ω) - vecToEuclid C))
        atTop id (fun _ ↦ P) (multivariateGaussian 0 (asymptoticCovCorrGeneral C κ₄)) := by
    convert hclt_C using 1
    funext T ω; simp [C, S, vecToEuclid_sub]
  exact tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin
    hVC_psd (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hclt_C'
    (hasLaw_id_measure (multivariateGaussian 0 (asymptoticCovCorrGeneral C κ₄)))
    (fun T ↦ hg_meas.comp_aemeasurable ((measurable_vecToEuclid n).comp_aemeasurable
      (aemeasurable_sampleCorrSeq (fun t ↦ (hident t).aemeasurable_fst) T)))
    hg_deriv hZ

/-- **Appendix B general fourth-moment CLT for raw correlations $\hat{\varrho}$**: under iid
finite-fourth-moment sampling with positive-definite covariance $\Sigma = \mathrm{Cov}(X_0)$ and
correlation matrix $C = \mathrm{covToCorr}(\Sigma)$,
$\sqrt{T}(\hat{\varrho}_T - \varrho) \xrightarrow{d} \mathcal{N}(0, E_l V_C E_l')$. -/
theorem tendstoInDistribution_rhoVec_general {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {Z : Ω' → EuclideanSpace ℝ (StrictLowerTri n)}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hLp : MemLp (X 0) 4 P) (hS : (TauCeti.covMatrix (P.map (X 0))).PosDef)
    (hZ : HasLaw Z
      (multivariateGaussian 0
        (avarRhoGeneral (Matrix.covToCorr (TauCeti.covMatrix (P.map (X 0))))
          (fun i j k l ↦
            (∫ ω, (X 0 ω i - (∫ ω', X 0 ω' ∂P) i) * (X 0 ω j - (∫ ω', X 0 ω' ∂P) j) *
              (X 0 ω k - (∫ ω', X 0 ω' ∂P) k) * (X 0 ω l - (∫ ω', X 0 ω' ∂P) l) ∂P) /
            Real.sqrt (TauCeti.covMatrix (P.map (X 0)) i i *
              TauCeti.covMatrix (P.map (X 0)) j j *
              TauCeti.covMatrix (P.map (X 0)) k k *
              TauCeti.covMatrix (P.map (X 0)) l l)))) P') :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) •
        WithLp.toLp 2 (rhoVec (sampleCorrSeq X T ω) -
          rhoVec (Matrix.covToCorr (TauCeti.covMatrix (P.map (X 0))))))
      atTop Z (fun _ ↦ P) P' := by
  set S := TauCeti.covMatrix (P.map (X 0))
  set C := Matrix.covToCorr S
  have hdelta := tendstoInDistribution_sampleCorr_general_delta hindep hident hLp hS
    measurable_toLp_rhoVec (hasFDerivAt_rhoVec_euclid C) (by rw [← avarRhoGeneral_def]; exact hZ)
  convert hdelta using 1
  funext T ω
  congr 1
  ext p
  simp [C, S, euclidToMat_vecToEuclid]

/-- **Appendix B general fourth-moment CLT for element-wise Fisher correlations $\hat{\phi}$**:
under iid finite-fourth-moment sampling with positive-definite covariance
$\Sigma = \mathrm{Cov}(X_0)$ and correlation matrix $C = \mathrm{covToCorr}(\Sigma)$,
$\sqrt{T}(\hat{\phi}_T - \phi) \xrightarrow{d} \mathcal{N}(0, D_\varrho E_l V_C E_l' D_\varrho)$. -/
theorem tendstoInDistribution_phiVec_general {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {Z : Ω' → EuclideanSpace ℝ (StrictLowerTri n)}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hLp : MemLp (X 0) 4 P) (hS : (TauCeti.covMatrix (P.map (X 0))).PosDef)
    (hZ : HasLaw Z
      (multivariateGaussian 0
        (avarPhiGeneral (Matrix.covToCorr (TauCeti.covMatrix (P.map (X 0))))
          (fun i j k l ↦
            (∫ ω, (X 0 ω i - (∫ ω', X 0 ω' ∂P) i) * (X 0 ω j - (∫ ω', X 0 ω' ∂P) j) *
              (X 0 ω k - (∫ ω', X 0 ω' ∂P) k) * (X 0 ω l - (∫ ω', X 0 ω' ∂P) l) ∂P) /
            Real.sqrt (TauCeti.covMatrix (P.map (X 0)) i i *
              TauCeti.covMatrix (P.map (X 0)) j j *
              TauCeti.covMatrix (P.map (X 0)) k k *
              TauCeti.covMatrix (P.map (X 0)) l l)))) P') :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) •
        WithLp.toLp 2 (phiVec (sampleCorrSeq X T ω) -
          phiVec (Matrix.covToCorr (TauCeti.covMatrix (P.map (X 0))))))
      atTop Z (fun _ ↦ P) P' := by
  set S := TauCeti.covMatrix (P.map (X 0))
  set C := Matrix.covToCorr S
  have hC : IsCorrelationMatrix C := isCorrelationMatrix_covToCorr hS
  let κ₄ : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l ↦
    (∫ ω, (X 0 ω i - (∫ ω', X 0 ω' ∂P) i) * (X 0 ω j - (∫ ω', X 0 ω' ∂P) j) *
      (X 0 ω k - (∫ ω', X 0 ω' ∂P) k) * (X 0 ω l - (∫ ω', X 0 ω' ∂P) l) ∂P) /
    Real.sqrt (S i i * S j j * S k k * S l l)
  have hcov_eq :
      (fisherJacobianDiag C * elimMatrix n) * asymptoticCovCorrGeneral C κ₄ *
        (fisherJacobianDiag C * elimMatrix n)ᵀ = avarPhiGeneral C κ₄ := by
    rw [Matrix.transpose_mul, fisherJacobianDiag_def, Matrix.diagonal_transpose,
      ← fisherJacobianDiag_def, avarPhiGeneral_def]
    simp only [Matrix.mul_assoc]
  have hdelta := tendstoInDistribution_sampleCorr_general_delta hindep hident hLp hS
    measurable_toLp_phiVec (hasFDerivAt_phiVec_euclid hC) (by rw [hcov_eq]; exact hZ)
  convert hdelta using 1
  funext T ω
  congr 1
  ext p
  simp [C, S, euclidToMat_vecToEuclid]

/-- **Appendix B general fourth-moment CLT for GFT coordinates $\hat{\gamma}$**: under iid
finite-fourth-moment sampling with positive-definite covariance $\Sigma = \mathrm{Cov}(X_0)$ and
correlation matrix $C = \mathrm{covToCorr}(\Sigma)$,
$\sqrt{T}(\hat{\gamma}_T - \gamma) \xrightarrow{d} \mathcal{N}(0, E_l A_C^{-1} V_C A_C^{-1} E_l')$.
-/
theorem tendstoInDistribution_gftVec_general {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {Z : Ω' → EuclideanSpace ℝ (StrictLowerTri n)}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hLp : MemLp (X 0) 4 P) (hS : (TauCeti.covMatrix (P.map (X 0))).PosDef)
    (hZ : HasLaw Z
      (multivariateGaussian 0
        (avarGftGeneral (Matrix.covToCorr (TauCeti.covMatrix (P.map (X 0))))
          (fun i j k l ↦
            (∫ ω, (X 0 ω i - (∫ ω', X 0 ω' ∂P) i) * (X 0 ω j - (∫ ω', X 0 ω' ∂P) j) *
              (X 0 ω k - (∫ ω', X 0 ω' ∂P) k) * (X 0 ω l - (∫ ω', X 0 ω' ∂P) l) ∂P) /
            Real.sqrt (TauCeti.covMatrix (P.map (X 0)) i i *
              TauCeti.covMatrix (P.map (X 0)) j j *
              TauCeti.covMatrix (P.map (X 0)) k k *
              TauCeti.covMatrix (P.map (X 0)) l l)))) P') :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) •
        WithLp.toLp 2 (gftVec (sampleCorrSeq X T ω) -
          gftVec (Matrix.covToCorr (TauCeti.covMatrix (P.map (X 0))))))
      atTop Z (fun _ ↦ P) P' := by
  set S := TauCeti.covMatrix (P.map (X 0))
  set C := Matrix.covToCorr S
  have hC : IsCorrelationMatrix C := isCorrelationMatrix_covToCorr hS
  let κ₄ : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l ↦
    (∫ ω, (X 0 ω i - (∫ ω', X 0 ω' ∂P) i) * (X 0 ω j - (∫ ω', X 0 ω' ∂P) j) *
      (X 0 ω k - (∫ ω', X 0 ω' ∂P) k) * (X 0 ω l - (∫ ω', X 0 ω' ∂P) l) ∂P) /
    Real.sqrt (S i i * S j j * S k k * S l l)
  have hκL : ∀ i j k l, κ₄ j i k l = κ₄ i j k l := fun i j k l ↦ by
    dsimp only [κ₄]
    congr 1
    · exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
    · congr 1; ring
  have hκR : ∀ i j k l, κ₄ i j l k = κ₄ i j k l := fun i j k l ↦ by
    dsimp only [κ₄]
    congr 1
    · exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
    · congr 1; ring
  have hAinv_sym : ((expJacobian C)⁻¹)ᵀ = (expJacobian C)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, expJacobian_transpose]
  have hcov_eq :
      (elimMatrix n * (expJacobian C)⁻¹ * symmMatrix n) * asymptoticCovCorrGeneral C κ₄ *
        (elimMatrix n * (expJacobian C)⁻¹ * symmMatrix n)ᵀ = avarGftGeneral C κ₄ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hAinv_sym, avarGftGeneral_def]
    calc elimMatrix n * (expJacobian C)⁻¹ * symmMatrix n * asymptoticCovCorrGeneral C κ₄ *
          ((symmMatrix n)ᵀ * ((expJacobian C)⁻¹ * (elimMatrix n)ᵀ))
      _ = elimMatrix n * (expJacobian C)⁻¹ *
            (symmMatrix n * asymptoticCovCorrGeneral C κ₄ * (symmMatrix n)ᵀ) *
            (expJacobian C)⁻¹ * (elimMatrix n)ᵀ := by
        simp only [Matrix.mul_assoc]
      _ = elimMatrix n * (expJacobian C)⁻¹ * asymptoticCovCorrGeneral C κ₄ *
            (expJacobian C)⁻¹ * (elimMatrix n)ᵀ := by
        rw [symmMatrix_mul_asymptoticCovCorrGeneral_mul_transpose hC.isSymm hκL hκR]
  have hdelta := tendstoInDistribution_sampleCorr_general_delta hindep hident hLp hS
    measurable_toLp_gftVec_symmPart (hasFDerivAt_gftVec_symmPart hC.posDef)
    (by rw [hcov_eq]; exact hZ)
  convert hdelta using 1
  funext T ω
  congr 1
  ext p
  simp [C, S, euclidToMat_vecToEuclid, symmPart_sampleCorrSeq,
    symmPart_eq_self_of_isHermitian hC.isHermitian]

/-! ### 3. Browne–Shapiro Elliptical CLT, `eq:VC`, and `eq:LimitDistributions` -/

/-- **Browne–Shapiro (1986) elliptical sample covariance CLT**: for iid
$X_t \sim E(0, \Sigma, \kappa)$,
$\sqrt{T}\,\mathrm{vec}(\hat{\Sigma}_T - \Sigma) \xrightarrow{d}
\mathcal{N}(0, (1 + \kappa)(I_{n^2} + K_n)(\Sigma \otimes \Sigma) +
\kappa\,\mathrm{vec}(\Sigma)\mathrm{vec}(\Sigma)')$. -/
theorem tendstoInDistribution_sampleCov_elliptical {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin n × Fin n)}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hEll : IsEllipticalZeroMean S κ (P.map (X 0)))
    (hZ : HasLaw Z (multivariateGaussian 0 (ellipticalSampleCovAvar S κ)) P') :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) • vecToEuclid (sampleCovSeq X T ω - S))
      atTop Z (fun _ ↦ P) P' := by
  have hX0_meas : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hLp4 : MemLp (X 0) 4 P :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable hX0_meas).mp hEll.memLp_four
  have hmean : ∫ ω', X 0 ω' ∂P = 0 := by
    have h1 := integral_map hX0_meas measurable_id.aestronglyMeasurable
    dsimp only [id] at h1
    rw [hEll.integral_eq_zero] at h1
    exact h1.symm
  have hcov : TauCeti.covMatrix (P.map (X 0)) = S := hEll.covMatrix_eq
  have houter :
      TauCeti.covMatrix (P.map fun ω ↦
        vecToEuclid (Matrix.vecMulVec
          (X 0 ω - ∫ ω', X 0 ω' ∂P).ofLp (X 0 ω - ∫ ω', X 0 ω' ∂P).ofLp)) =
      ellipticalSampleCovAvar S κ := by
    rw [hmean]
    have hmap :
        (P.map fun ω ↦
            vecToEuclid (Matrix.vecMulVec (X 0 ω - 0).ofLp (X 0 ω - 0).ofLp)) =
          (P.map (X 0)).map fun x : EuclideanSpace ℝ (Fin n) ↦
            WithLp.toLp 2 (Matrix.vecMulVec x.ofLp x.ofLp).vec := by
      rw [AEMeasurable.map_map_of_aemeasurable continuous_toLp_vecMulVec.measurable.aemeasurable
        hX0_meas]
      congr 1; funext ω; simp [vecToEuclid_def]
    rw [hmap]
    exact hEll.covMatrix_vec_outer_eq
  have hres := tendstoInDistribution_sampleCov hindep hident hLp4 (houter.symm ▸ hZ)
  rwa [hcov] at hres

/-- Positive semidefiniteness of `ellipticalSampleCovAvar C κ` for any elliptical distribution
with covariance $C$ and excess kurtosis $\kappa$. -/
private lemma posSemidef_ellipticalSampleCovAvar_of_elliptical {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hEll : IsEllipticalZeroMean C κ μ) :
    (ellipticalSampleCovAvar C κ).PosSemidef := by
  have : IsProbabilityMeasure μ := hEll.isProbabilityMeasure
  rw [← hEll.covMatrix_vec_outer_eq]
  have _ : ENNReal.HolderTriple 4 4 2 := holderTriple_4_4_2
  have hnorm2 : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) 2 μ := by
    simpa [sq] using hEll.memLp_four.norm.fun_mul hEll.memLp_four.norm
  have hY2 : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (Matrix.vecMulVec x.ofLp x.ofLp).vec) 2 μ := by
    refine hnorm2.mono' continuous_toLp_vecMulVec.aestronglyMeasurable ?_
    filter_upwards with x
    rw [← vecToEuclid_def]
    exact (norm_vecToEuclid_vecMulVec x).le
  exact posSemidef_covMatrix_map hY2

/-- **Elliptical sample correlation CLT**: for iid $X_t \sim E(0, \Sigma, \kappa)$ with
$\Sigma \succ 0$ and implied correlation matrix $C = \mathrm{covToCorr}(\Sigma)$,
$\sqrt{T}\,\mathrm{vec}(\hat{C}_T - C) \xrightarrow{d} \mathcal{N}(0, V_C)$ with
$V_C = (1 + \kappa) P_C (C \otimes C)(I_{n^2} + K_n) P_C'$. -/
theorem tendstoInDistribution_sampleCorr_elliptical {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin n × Fin n)}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hEll : IsEllipticalZeroMean S κ (P.map (X 0))) (hS : S.PosDef)
    (hZ : HasLaw Z (multivariateGaussian 0 (asymptoticCovCorr (Matrix.covToCorr S) κ)) P') :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) •
        vecToEuclid (sampleCorrSeq X T ω - Matrix.covToCorr S))
      atTop Z (fun _ ↦ P) P' := by
  set C : Matrix (Fin n) (Fin n) ℝ := Matrix.covToCorr S
  have hC : IsCorrelationMatrix C := isCorrelationMatrix_covToCorr hS
  have hS_diag_pos : ∀ i : Fin n, 0 < S i i := posDef_diag_pos hS
  let d : Fin n → ℝ := fun i ↦ (Real.sqrt (S i i))⁻¹
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hS_diag_pos i))
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap (Matrix.diagonal d).toEuclideanLin
  let U : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦ L (X t ω)
  have hU_indep : iIndepFun U P := hindep.comp (fun _ ↦ L) (fun _ ↦ L.continuous.measurable)
  have hU_ident : ∀ t, IdentDistrib (U t) (U 0) P P := fun t ↦
    (hident t).comp L.continuous.measurable
  have hU_ell : IsEllipticalZeroMean C κ (P.map (U 0)) := by
    have hmap : P.map (U 0) = (P.map (X 0)).map (Matrix.diagonal d).toEuclideanLin :=
      (AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable
        (hident 0).aemeasurable_fst).symm
    rw [hmap]
    exact hEll.map_stdDiag_eq_covToCorr
  have hΓ_psd : (ellipticalSampleCovAvar C κ).PosSemidef :=
    posSemidef_ellipticalSampleCovAvar_of_elliptical hU_ell
  have hclt_U := tendstoInDistribution_sampleCov_elliptical hU_indep hU_ident hU_ell
    (hasLaw_id_measure (multivariateGaussian 0 (ellipticalSampleCovAvar C κ)))
  have hclt_U' :
      TendstoInDistribution
        (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) • (vecToEuclid (sampleCovSeq U T ω) - vecToEuclid C))
        atTop id (fun _ ↦ P) (multivariateGaussian 0 (ellipticalSampleCovAvar C κ)) := by
    convert hclt_U using 1
    funext T ω; simp [vecToEuclid_sub]
  have hmeas_g : Measurable (fun v : EuclideanSpace ℝ (Fin n × Fin n) ↦
      vecToEuclid (Matrix.covToCorr (euclidToMat v))) :=
    (measurable_vecToEuclid n).comp (measurable_covToCorr.comp (measurable_euclidToMat n))
  have hdelta := tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin
    hΓ_psd (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hclt_U'
    (hasLaw_id_measure (multivariateGaussian 0 (ellipticalSampleCovAvar C κ)))
    (fun T ↦ hmeas_g.comp_aemeasurable ((measurable_vecToEuclid n).comp_aemeasurable
      (aemeasurable_sampleCovSeq (fun t ↦ (hU_ident t).aemeasurable_fst) T)))
    (hasFDerivAt_covToCorr_vecToEuclid hC)
    (by rw [corrJacobian_mul_ellipticalSampleCovAvar_mul_transpose hC κ]; exact hZ)
  have hcovToCorr_C : Matrix.covToCorr C = C := by
    ext i j
    simp [Matrix.covToCorr_apply, hC.isStandardized i, hC.isStandardized j]
  have hsampleCorr_eq : ∀ T ω, sampleCorrSeq U T ω = sampleCorrSeq X T ω := fun T ω ↦ by
    have hU_form : U = fun t ω' ↦ (Matrix.diagonal d).toEuclideanLin (X t ω') + 0 := by
      funext t ω'; simp [U, L]
    rw [hU_form]
    exact sampleCorrSeq_affine_diag hd_pos 0 X T ω
  convert hdelta using 1
  funext T ω
  change Real.sqrt (T : ℝ) • vecToEuclid (sampleCorrSeq X T ω - C) =
    Real.sqrt (T : ℝ) •
      (vecToEuclid (Matrix.covToCorr (euclidToMat (vecToEuclid (sampleCovSeq U T ω)))) -
        vecToEuclid (Matrix.covToCorr (euclidToMat (vecToEuclid C))))
  have hcovToCorr_U : Matrix.covToCorr (sampleCovSeq U T ω) = sampleCorrSeq U T ω := by
    rw [sampleCorrSeq_def, sampleCorr_def, sampleCovSeq_def]
  rw [euclidToMat_vecToEuclid, euclidToMat_vecToEuclid, hcovToCorr_C, vecToEuclid_sub,
    hcovToCorr_U, hsampleCorr_eq T ω]

/-- Positive semidefiniteness of `asymptoticCovCorr C κ` under elliptical sampling. -/
private lemma posSemidef_asymptoticCovCorr_of_elliptical {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hEll : IsEllipticalZeroMean S κ μ) (hS : S.PosDef) :
    (asymptoticCovCorr (Matrix.covToCorr S) κ).PosSemidef := by
  set C := Matrix.covToCorr S
  have hC : IsCorrelationMatrix C := isCorrelationMatrix_covToCorr hS
  have hΓ_psd : (ellipticalSampleCovAvar C κ).PosSemidef :=
    posSemidef_ellipticalSampleCovAvar_of_elliptical hEll.map_stdDiag_eq_covToCorr
  rw [← corrJacobian_mul_ellipticalSampleCovAvar_mul_transpose hC κ]
  exact posSemidef_mul_mul_transpose hΓ_psd (corrJacobian C)

/-- Delta-method specialization for smooth vector-valued functions of `sampleCorrSeq` under
elliptical sampling. -/
private lemma tendstoInDistribution_sampleCorr_elliptical_delta {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    {Z : Ω' → EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ (Fin n × Fin n) → EuclideanSpace ℝ ι}
    {A : Matrix ι (Fin n × Fin n) ℝ}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hEll : IsEllipticalZeroMean S κ (P.map (X 0))) (hS : S.PosDef)
    (hg_meas : Measurable g)
    (hg_deriv : HasFDerivAt g (LinearMap.toContinuousLinearMap A.toEuclideanLin)
      (vecToEuclid (Matrix.covToCorr S)))
    (hZ : HasLaw Z
      (multivariateGaussian 0 (A * asymptoticCovCorr (Matrix.covToCorr S) κ * Aᵀ)) P') :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) •
        (g (vecToEuclid (sampleCorrSeq X T ω)) - g (vecToEuclid (Matrix.covToCorr S))))
      atTop Z (fun _ ↦ P) P' := by
  set C := Matrix.covToCorr S
  have hVC_psd := posSemidef_asymptoticCovCorr_of_elliptical hEll hS
  have hclt_C := tendstoInDistribution_sampleCorr_elliptical hindep hident hEll hS
    (hasLaw_id_measure (multivariateGaussian 0 (asymptoticCovCorr C κ)))
  have hclt_C' :
      TendstoInDistribution
        (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) • (vecToEuclid (sampleCorrSeq X T ω) - vecToEuclid C))
        atTop id (fun _ ↦ P) (multivariateGaussian 0 (asymptoticCovCorr C κ)) := by
    convert hclt_C using 1
    funext T ω; simp [C, vecToEuclid_sub]
  exact tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin
    hVC_psd (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hclt_C'
    (hasLaw_id_measure (multivariateGaussian 0 (asymptoticCovCorr C κ)))
    (fun T ↦ hg_meas.comp_aemeasurable ((measurable_vecToEuclid n).comp_aemeasurable
      (aemeasurable_sampleCorrSeq (fun t ↦ (hident t).aemeasurable_fst) T)))
    hg_deriv hZ

/-- **Limit distribution for raw correlations $\hat{\varrho}$**: under iid elliptical sampling
$X_t \sim E(0, \Sigma, \kappa)$ with $\Sigma \succ 0$ and $C = \mathrm{covToCorr}(\Sigma)$,
$\sqrt{T}(\hat{\varrho}_T - \varrho) \xrightarrow{d} \mathcal{N}(0, V_\varrho(C))$. -/
theorem tendstoInDistribution_rhoVec_elliptical {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ} {Z : Ω' → EuclideanSpace ℝ (StrictLowerTri n)}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hEll : IsEllipticalZeroMean S κ (P.map (X 0))) (hS : S.PosDef)
    (hZ : HasLaw Z (multivariateGaussian 0 (avarRho (Matrix.covToCorr S) κ)) P') :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) •
        WithLp.toLp 2 (rhoVec (sampleCorrSeq X T ω) - rhoVec (Matrix.covToCorr S)))
      atTop Z (fun _ ↦ P) P' := by
  set C := Matrix.covToCorr S
  have hdelta := tendstoInDistribution_sampleCorr_elliptical_delta hindep hident hEll hS
    measurable_toLp_rhoVec (hasFDerivAt_rhoVec_euclid C) (by rw [← avarRho_def]; exact hZ)
  convert hdelta using 1
  funext T ω
  congr 1
  ext p
  simp [C, euclidToMat_vecToEuclid]

/-- **Limit distribution for element-wise Fisher correlations $\hat{\phi}$**: under iid elliptical
sampling $X_t \sim E(0, \Sigma, \kappa)$ with $\Sigma \succ 0$ and
$C = \mathrm{covToCorr}(\Sigma)$,
$\sqrt{T}(\hat{\phi}_T - \phi) \xrightarrow{d} \mathcal{N}(0, V_\phi(C))$. -/
theorem tendstoInDistribution_phiVec_elliptical {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ} {Z : Ω' → EuclideanSpace ℝ (StrictLowerTri n)}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hEll : IsEllipticalZeroMean S κ (P.map (X 0))) (hS : S.PosDef)
    (hZ : HasLaw Z (multivariateGaussian 0 (avarPhi (Matrix.covToCorr S) κ)) P') :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) •
        WithLp.toLp 2 (phiVec (sampleCorrSeq X T ω) - phiVec (Matrix.covToCorr S)))
      atTop Z (fun _ ↦ P) P' := by
  set C := Matrix.covToCorr S
  have hC : IsCorrelationMatrix C := isCorrelationMatrix_covToCorr hS
  have hcov_eq :
      (fisherJacobianDiag C * elimMatrix n) * asymptoticCovCorr C κ *
        (fisherJacobianDiag C * elimMatrix n)ᵀ = avarPhi C κ := by
    rw [Matrix.transpose_mul, fisherJacobianDiag_def, Matrix.diagonal_transpose,
      ← fisherJacobianDiag_def, avarPhi_def, avarRho_def]
    simp only [Matrix.mul_assoc]
  have hdelta := tendstoInDistribution_sampleCorr_elliptical_delta hindep hident hEll hS
    measurable_toLp_phiVec (hasFDerivAt_phiVec_euclid hC) (by rw [hcov_eq]; exact hZ)
  convert hdelta using 1
  funext T ω
  congr 1
  ext p
  simp [C, euclidToMat_vecToEuclid]

/-- Symmetric-subspace invariance of `asymptoticCovCorr`: $N_n V_C N_n' = V_C$. -/
private lemma symmMatrix_mul_asymptoticCovCorr_mul_transpose {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    symmMatrix n * asymptoticCovCorr C κ * (symmMatrix n)ᵀ = asymptoticCovCorr C κ := by
  have h1 : symmMatrix n * (1 + commMatrix n) = 1 + commMatrix n := by
    rw [← two_smul_symmMatrix, Matrix.mul_smul, symmMatrix_mul_self]
  have h2 : (1 + commMatrix n) * symmMatrix n = 1 + commMatrix n := by
    rw [← two_smul_symmMatrix, Matrix.smul_mul, symmMatrix_mul_self]
  have h3 : symmMatrix n * (C ⊗ₖ C) = (C ⊗ₖ C) * symmMatrix n := by
    rw [symmMatrix_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, commMatrix_mul_kronecker_self]
  have h4 : (corrJacobian C)ᵀ * symmMatrix n = symmMatrix n * (corrJacobian C)ᵀ := by
    have h := congrArg Matrix.transpose (symmMatrix_mul_corrJacobian C)
    simpa [Matrix.transpose_mul, symmMatrix_transpose] using h
  rw [symmMatrix_transpose, asymptoticCovCorr_def, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc symmMatrix n * (corrJacobian C * (C ⊗ₖ C) * (1 + commMatrix n) * (corrJacobian C)ᵀ) *
        symmMatrix n
    _ = corrJacobian C * (C ⊗ₖ C) * (symmMatrix n * (1 + commMatrix n) * symmMatrix n) *
          (corrJacobian C)ᵀ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (symmMatrix n) (corrJacobian C), symmMatrix_mul_corrJacobian,
        Matrix.mul_assoc (corrJacobian C), ← Matrix.mul_assoc (symmMatrix n) (C ⊗ₖ C), h3,
        Matrix.mul_assoc (C ⊗ₖ C), h4]
    _ = corrJacobian C * (C ⊗ₖ C) * (1 + commMatrix n) * (corrJacobian C)ᵀ := by
      rw [h1, h2]

/-- **Limit distribution for GFT coordinates $\hat{\gamma}$**: under iid elliptical sampling
$X_t \sim E(0, \Sigma, \kappa)$ with $\Sigma \succ 0$ and $C = \mathrm{covToCorr}(\Sigma)$,
$\sqrt{T}(\hat{\gamma}_T - \gamma) \xrightarrow{d} \mathcal{N}(0, V_\gamma(C))$. -/
theorem tendstoInDistribution_gftVec_elliptical {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ} {Z : Ω' → EuclideanSpace ℝ (StrictLowerTri n)}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hEll : IsEllipticalZeroMean S κ (P.map (X 0))) (hS : S.PosDef)
    (hZ : HasLaw Z (multivariateGaussian 0 (avarGft (Matrix.covToCorr S) κ)) P') :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ Real.sqrt (T : ℝ) •
        WithLp.toLp 2 (gftVec (sampleCorrSeq X T ω) - gftVec (Matrix.covToCorr S)))
      atTop Z (fun _ ↦ P) P' := by
  set C := Matrix.covToCorr S
  have hC : IsCorrelationMatrix C := isCorrelationMatrix_covToCorr hS
  have hAinv_sym : ((expJacobian C)⁻¹)ᵀ = (expJacobian C)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, expJacobian_transpose]
  have hcov_eq :
      (elimMatrix n * (expJacobian C)⁻¹ * symmMatrix n) * asymptoticCovCorr C κ *
        (elimMatrix n * (expJacobian C)⁻¹ * symmMatrix n)ᵀ = avarGft C κ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hAinv_sym, avarGft_def]
    calc elimMatrix n * (expJacobian C)⁻¹ * symmMatrix n * asymptoticCovCorr C κ *
          ((symmMatrix n)ᵀ * ((expJacobian C)⁻¹ * (elimMatrix n)ᵀ))
      _ = elimMatrix n * (expJacobian C)⁻¹ *
            (symmMatrix n * asymptoticCovCorr C κ * (symmMatrix n)ᵀ) *
            (expJacobian C)⁻¹ * (elimMatrix n)ᵀ := by
        simp only [Matrix.mul_assoc]
      _ = elimMatrix n * (expJacobian C)⁻¹ * asymptoticCovCorr C κ *
            (expJacobian C)⁻¹ * (elimMatrix n)ᵀ := by
        rw [symmMatrix_mul_asymptoticCovCorr_mul_transpose]
  have hdelta := tendstoInDistribution_sampleCorr_elliptical_delta hindep hident hEll hS
    measurable_toLp_gftVec_symmPart (hasFDerivAt_gftVec_symmPart hC.posDef)
    (by rw [hcov_eq]; exact hZ)
  convert hdelta using 1
  funext T ω
  congr 1
  ext p
  simp [C, euclidToMat_vecToEuclid, symmPart_sampleCorrSeq,
    symmPart_eq_self_of_isHermitian hC.isHermitian]

end Papers.arxiv_2606_13864
