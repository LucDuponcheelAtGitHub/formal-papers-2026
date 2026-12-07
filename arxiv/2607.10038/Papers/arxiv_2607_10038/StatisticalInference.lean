module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Kułakowski, Kamil Pustelnik, Jacek
   Szybowski, "Geometric mean-based pairwise comparison method with the reference values --
   statistical approach", arXiv:2607.10038 (v3), https://arxiv.org/abs/2607.10038v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10038.GeometricHRE
public import TauCeti.Probability.Distributions.StudentT.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Moments.Covariance
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Statistical Inference, Confidence Intervals, and Order Probabilities

Formalizes Section 4 (`sec:A-statistical-perspective`) of Kułakowski, Pustelnik, and Szybowski
(`arXiv:2607.10038v3`): residual sum of squares $S_{\mathrm{SRes}}$, degrees of freedom $r - k$,
regression variance estimator $\hat{\sigma}^2$, unbiasedness and covariance $\sigma^2 L_U^{-1}$
of $\hat{\theta}_U$, idempotence and trace of the hat and residual projection matrices yielding
unbiasedness of $\hat{\sigma}^2$, Student's $t$ CDF and confidence intervals on log,
unnormalized, and $\ell_1$-normalized scales, and pairwise/triple order probabilities via
univariate and bivariate Student-$t$ distributions.

## Main declarations

- `Papers.arxiv_2607_10038.HREInstance.residualVec`, `ssRes`, `degreesOfFreedom`, `sigmaHatSq`,
  `estCovMatrix`: residuals, $S_{\mathrm{SRes}}$, $r - k$, $\hat{\sigma}^2$, and
  $\hat{\sigma}^2 L_U^{-1}$.
- `Papers.arxiv_2607_10038.HREInstance.thetaHat_unbiased`, `thetaHat_covariance`,
  `sigmaHatSq_unbiased`: finite-sample expectation and covariance identities on $(\Omega, P)$.
- `Papers.arxiv_2607_10038.studentTCDF`, `logWeightCI`, `unnormWeightCI`, `normWeightCI`:
  Student-$t$ CDF, symmetry, and confidence intervals on log, unnormalized, and normalized scales.
- `Papers.arxiv_2607_10038.HREInstance.pairOrderProb`, `bivariateStudentTCDF`,
  `tripleSigmaDelta`, `tripleOrderProb`: pairwise and triple order probabilities across reference
  and non-reference regimes, complementarity, and $|\rho| < 1$.

## Source correspondence

- Section 4.1 (`sec:A-statistical-perspective`, eqs. (11)–(14), lines 744–802).
- Section 4.2 (`subsec:Quantitative-interpretation-and`, lines 804–886).
- Section 4.3 (`subsec:Qualitative-interpretation-and`, eqs. (15)–(22), lines 888–1108).
-/

@[expose] public section

namespace Papers.arxiv_2607_10038

open Finset BigOperators Matrix MeasureTheory ProbabilityTheory

namespace HREInstance

variable {n : ℕ} (H : HREInstance n)

/-! ### Section 4.1: Residuals, Variance Estimation, and Exact Moments -/

/-- Logarithmic residual vector $\hat{\varepsilon} = \tilde{y} - X_U \hat{\theta}_U$. -/
noncomputable def residualVec : Obs H → ℝ :=
  H.adjustedResponse - H.unknownDesign *ᵥ H.ghreEstimator

/-- Sum of squared logarithmic residuals $S_{\mathrm{SRes}}$ (eq. (12), line 759). -/
noncomputable def ssRes : ℝ := ∑ e : Obs H, H.residualVec e ^ 2

/-- Residual degrees of freedom $r - k = |O_<(C)| - |I_U|$ (lines 761–764). -/
def degreesOfFreedom : ℕ :=
  H.upperObsPairs.card - (Finset.univ.filter fun i : Fin n ↦ i ∉ H.isRef).card

/-- Regression variance estimator $\hat{\sigma}^2 = S_{\mathrm{SRes}} / (r - k)$ (eq. (13)). -/
noncomputable def sigmaHatSq : ℝ := H.ssRes / (H.degreesOfFreedom : ℝ)

/-- Estimated covariance matrix $\widehat{\mathrm{Cov}}(\hat{\theta}_U) = \hat{\sigma}^2 L_U^{-1}$
(eq. (14), line 797). -/
noncomputable def estCovMatrix : Matrix (NonRef H) (NonRef H) ℝ :=
  H.sigmaHatSq • H.reducedLaplacian⁻¹

/-- Orthogonal projection ("hat") matrix $P = X_U L_U^{-1} X_U^\top$. -/
noncomputable def hatMatrix : Matrix (Obs H) (Obs H) ℝ :=
  H.unknownDesign * H.reducedLaplacian⁻¹ * H.unknownDesignᵀ

/-- Residual projection matrix $M = I - P = I - X_U L_U^{-1} X_U^\top$. -/
noncomputable def residProjMatrix : Matrix (Obs H) (Obs H) ℝ := 1 - H.hatMatrix

theorem ssRes_nonneg : 0 ≤ H.ssRes := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem sigmaHatSq_nonneg : 0 ≤ H.sigmaHatSq := div_nonneg H.ssRes_nonneg (Nat.cast_nonneg _)

theorem residualVec_eq_residProj_mulVec :
    H.residualVec = H.residProjMatrix *ᵥ H.adjustedResponse := by
  unfold residualVec residProjMatrix hatMatrix
  change H.adjustedResponse -
    H.unknownDesign *ᵥ (H.reducedLaplacian⁻¹ *ᵥ (H.unknownDesignᵀ *ᵥ H.adjustedResponse)) = _
  rw [sub_mulVec, one_mulVec, mulVec_mulVec, mulVec_mulVec]

/-- Estimation error decomposition $\hat{\theta}_U - \theta_U = L_U^{-1} X_U^\top \varepsilon$
under $\tilde{y}(\omega) = X_U \theta_U + \varepsilon(\omega)$ (line 778). -/
theorem thetaHat_sub_theta {Ω : Type*} (θU : NonRef H → ℝ) (ε : Ω → Obs H → ℝ)
    (hpos : H.reducedLaplacian.PosDef) (ω : Ω) :
    let yTilde := H.unknownDesign *ᵥ θU + ε ω
    let thetaHat := H.reducedLaplacian⁻¹ *ᵥ (H.unknownDesignᵀ *ᵥ yTilde)
    thetaHat - θU = H.reducedLaplacian⁻¹ *ᵥ (H.unknownDesignᵀ *ᵥ ε ω) := by
  dsimp only
  have h1 : H.unknownDesignᵀ *ᵥ (H.unknownDesign *ᵥ θU) = H.reducedLaplacian *ᵥ θU := by
    rw [mulVec_mulVec]; rfl
  rw [mulVec_add, mulVec_add, h1, mulVec_mulVec,
    nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit), one_mulVec,
    add_sub_cancel_left]

private lemma integrable_sum_const_mul {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} (c : ι → ℝ) {ε : Ω → ι → ℝ} (hε : ∀ e, Integrable (fun ω ↦ ε ω e) P) :
    Integrable (fun ω ↦ ∑ e : ι, c e * ε ω e) P :=
  integrable_finsetSum Finset.univ fun e _ ↦ (hε e).const_mul (c e)

private lemma memLp_sum_const_mul {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} (c : ι → ℝ) {ε : Ω → ι → ℝ} (hε : ∀ e, MemLp (fun ω ↦ ε ω e) 2 P) :
    MemLp (fun ω ↦ ∑ e : ι, c e * ε ω e) 2 P :=
  memLp_finsetSum Finset.univ fun e _ ↦ (hε e).const_mul (c e)

private lemma inv_reducedLaplacian_isSymm (hpos : H.reducedLaplacian.PosDef) :
    H.reducedLaplacian⁻¹.IsSymm := by
  have hsymm : H.reducedLaplacianᵀ = H.reducedLaplacian := by
    simpa [IsHermitian] using hpos.isHermitian
  rw [IsSymm, transpose_nonsing_inv, hsymm]

/-- Unbiasedness $\mathbb{E}[\hat{\theta}_U] = \theta_U$ under zero-mean comparison errors
(Section 4.1, line 781). -/
theorem thetaHat_unbiased {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (θU : NonRef H → ℝ) (ε : Ω → Obs H → ℝ)
    (hpos : H.reducedLaplacian.PosDef) (hInt : ∀ e : Obs H, Integrable (fun ω ↦ ε ω e) P)
    (hMean : ∀ e : Obs H, ∫ ω, ε ω e ∂P = 0) (i : NonRef H) :
    let thetaHat := fun ω ↦
      H.reducedLaplacian⁻¹ *ᵥ (H.unknownDesignᵀ *ᵥ (H.unknownDesign *ᵥ θU + ε ω))
    ∫ ω, thetaHat ω i ∂P = θU i := by
  dsimp only
  let A : Matrix (NonRef H) (Obs H) ℝ := H.reducedLaplacian⁻¹ * H.unknownDesignᵀ
  have hdecomp : ∀ ω,
      (H.reducedLaplacian⁻¹ *ᵥ (H.unknownDesignᵀ *ᵥ (H.unknownDesign *ᵥ θU + ε ω))) i =
      θU i + ∑ e : Obs H, A i e * ε ω e := fun ω ↦ by
    have hsub : (H.reducedLaplacian⁻¹ *ᵥ (H.unknownDesignᵀ *ᵥ (H.unknownDesign *ᵥ θU + ε ω))) i -
        θU i = (H.reducedLaplacian⁻¹ *ᵥ (H.unknownDesignᵀ *ᵥ ε ω)) i :=
      congr_fun (H.thetaHat_sub_theta θU ε hpos ω) i
    have hmul : (H.reducedLaplacian⁻¹ *ᵥ (H.unknownDesignᵀ *ᵥ ε ω)) i =
        ∑ e : Obs H, A i e * ε ω e := by rw [mulVec_mulVec]; rfl
    linarith
  simp_rw [hdecomp]
  rw [integral_add (integrable_const (θU i)) (integrable_sum_const_mul (A i) hInt),
    integral_const, probReal_univ, one_smul,
    integral_finsetSum Finset.univ (fun e _ ↦ (hInt e).const_mul (A i e))]
  have hzero : ∑ e : Obs H, ∫ ω, A i e * ε ω e ∂P = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by rw [integral_const_mul, hMean e, mul_zero]
  rw [hzero, add_zero]

/-- Exact covariance identity $\mathrm{Cov}(\hat{\theta}_i, \hat{\theta}_j) =
\sigma^2 [L_U^{-1}]_{ij}$ under uncorrelated homoscedastic errors (eq. (14), lines 780–802). -/
theorem thetaHat_covariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (θU : NonRef H → ℝ) (ε : Ω → Obs H → ℝ) (σ : ℝ)
    (hpos : H.reducedLaplacian.PosDef) (hLp : ∀ e : Obs H, MemLp (fun ω ↦ ε ω e) 2 P)
    (hCov : ∀ e₁ e₂ : Obs H,
      covariance (fun ω ↦ ε ω e₁) (fun ω ↦ ε ω e₂) P = if e₁ = e₂ then σ ^ 2 else 0)
    (i j : NonRef H) :
    let thetaHat := fun ω ↦
      H.reducedLaplacian⁻¹ *ᵥ (H.unknownDesignᵀ *ᵥ (H.unknownDesign *ᵥ θU + ε ω))
    covariance (fun ω ↦ thetaHat ω i) (fun ω ↦ thetaHat ω j) P =
      σ ^ 2 * H.reducedLaplacian⁻¹ i j := by
  dsimp only
  let A : Matrix (NonRef H) (Obs H) ℝ := H.reducedLaplacian⁻¹ * H.unknownDesignᵀ
  have hdecomp : ∀ (k : NonRef H) (ω : Ω),
      (H.reducedLaplacian⁻¹ *ᵥ (H.unknownDesignᵀ *ᵥ (H.unknownDesign *ᵥ θU + ε ω))) k =
      (∑ e : Obs H, A k e * ε ω e) + θU k := fun k ω ↦ by
    have hsub : (H.reducedLaplacian⁻¹ *ᵥ (H.unknownDesignᵀ *ᵥ (H.unknownDesign *ᵥ θU + ε ω))) k -
        θU k = (H.reducedLaplacian⁻¹ *ᵥ (H.unknownDesignᵀ *ᵥ ε ω)) k :=
      congr_fun (H.thetaHat_sub_theta θU ε hpos ω) k
    have hmul : (H.reducedLaplacian⁻¹ *ᵥ (H.unknownDesignᵀ *ᵥ ε ω)) k =
        ∑ e : Obs H, A k e * ε ω e := by rw [mulVec_mulVec]; rfl
    linarith
  simp_rw [hdecomp]
  have hIntA : ∀ k : NonRef H, Integrable (fun ω ↦ ∑ e : Obs H, A k e * ε ω e) P :=
    fun k ↦ (memLp_sum_const_mul (A k) hLp).integrable one_le_two
  rw [covariance_add_const_left (hIntA i) (θU i), covariance_add_const_right (hIntA j) (θU j),
    covariance_fun_sum_fun_sum (fun e ↦ (hLp e).const_mul (A i e))
      (fun e ↦ (hLp e).const_mul (A j e))]
  have hinner : ∀ e₁ : Obs H,
      (∑ e₂ : Obs H, covariance (fun ω ↦ A i e₁ * ε ω e₁) (fun ω ↦ A j e₂ * ε ω e₂) P) =
      σ ^ 2 * (A i e₁ * Aᵀ e₁ j) := fun e₁ ↦ by
    have hterm : ∀ e₂ : Obs H,
        covariance (fun ω ↦ A i e₁ * ε ω e₁) (fun ω ↦ A j e₂ * ε ω e₂) P =
        if e₁ = e₂ then A i e₁ * (A j e₂ * σ ^ 2) else 0 := fun e₂ ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right, hCov e₁ e₂]; split_ifs <;> ring
    simp_rw [hterm]
    rw [Finset.sum_ite_eq Finset.univ e₁]
    simp only [Finset.mem_univ, ↓reduceIte, transpose_apply]; ring
  simp_rw [hinner, ← Finset.mul_sum]; congr 1
  change (A * Aᵀ) i j = H.reducedLaplacian⁻¹ i j
  have hAA : A * Aᵀ = H.reducedLaplacian⁻¹ := by
    dsimp only [A]
    rw [transpose_mul, transpose_transpose, (H.inv_reducedLaplacian_isSymm hpos).eq]
    have hmid : H.reducedLaplacian⁻¹ * (H.unknownDesignᵀ * H.unknownDesign) = 1 :=
      nonsing_inv_mul H.reducedLaplacian ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit)
    calc
      H.reducedLaplacian⁻¹ * H.unknownDesignᵀ * (H.unknownDesign * H.reducedLaplacian⁻¹)
        = (H.reducedLaplacian⁻¹ * (H.unknownDesignᵀ * H.unknownDesign)) *
            H.reducedLaplacian⁻¹ := by simp only [Matrix.mul_assoc]
      _ = H.reducedLaplacian⁻¹ := by rw [hmid, Matrix.one_mul]
  rw [hAA]

/-- Symmetry and idempotence of the hat matrix $P = X_U L_U^{-1} X_U^\top$. -/
theorem hatMatrix_idempotent (hpos : H.reducedLaplacian.PosDef) :
    H.hatMatrixᵀ = H.hatMatrix ∧ H.hatMatrix * H.hatMatrix = H.hatMatrix := by
  unfold hatMatrix
  refine ⟨by rw [transpose_mul, transpose_mul, transpose_transpose,
    (H.inv_reducedLaplacian_isSymm hpos).eq, Matrix.mul_assoc], ?_⟩
  have hmid : H.reducedLaplacian⁻¹ * (H.unknownDesignᵀ * H.unknownDesign) = 1 :=
    nonsing_inv_mul H.reducedLaplacian ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit)
  calc
    H.unknownDesign * H.reducedLaplacian⁻¹ * H.unknownDesignᵀ *
        (H.unknownDesign * H.reducedLaplacian⁻¹ * H.unknownDesignᵀ)
      = H.unknownDesign * (H.reducedLaplacian⁻¹ * (H.unknownDesignᵀ * H.unknownDesign)) *
          H.reducedLaplacian⁻¹ * H.unknownDesignᵀ := by simp only [Matrix.mul_assoc]
    _ = H.unknownDesign * H.reducedLaplacian⁻¹ * H.unknownDesignᵀ := by rw [hmid, Matrix.mul_one]

/-- Symmetry and idempotence of the residual projection matrix $M = I - P$. -/
theorem residProj_idempotent (hpos : H.reducedLaplacian.PosDef) :
    H.residProjMatrixᵀ = H.residProjMatrix ∧
      H.residProjMatrix * H.residProjMatrix = H.residProjMatrix := by
  obtain ⟨hPsym, hPid⟩ := H.hatMatrix_idempotent hpos
  unfold residProjMatrix
  refine ⟨by rw [transpose_sub, transpose_one, hPsym], ?_⟩
  rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hPid,
    sub_self, sub_zero]

/-- Trace of the hat matrix equals the number of non-reference parameters $|I_U|$. -/
theorem trace_hatMatrix (hpos : H.reducedLaplacian.PosDef) :
    Matrix.trace H.hatMatrix = (Fintype.card (NonRef H) : ℝ) := by
  unfold hatMatrix
  rw [Matrix.trace_mul_comm (H.unknownDesign * H.reducedLaplacian⁻¹) H.unknownDesignᵀ,
    ← Matrix.mul_assoc]
  change Matrix.trace (H.reducedLaplacian * H.reducedLaplacian⁻¹) = _
  rw [mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit), Matrix.trace_one]

private lemma card_obs_eq : Fintype.card (Obs H) = H.upperObsPairs.card :=
  Fintype.card_coe H.upperObsPairs

private lemma card_nonRef_eq :
    Fintype.card (NonRef H) = (Finset.univ.filter fun i : Fin n ↦ i ∉ H.isRef).card := by
  simpa only [Finset.mem_univ, true_and] using Fintype.card_subtype (fun i : Fin n ↦ i ∉ H.isRef)

/-- Trace of the residual projection matrix $M = I - P$ equals the degrees of freedom $r - k$. -/
theorem trace_residProjMatrix (hpos : H.reducedLaplacian.PosDef)
    (hcard : Fintype.card (NonRef H) ≤ Fintype.card (Obs H)) :
    Matrix.trace H.residProjMatrix = (H.degreesOfFreedom : ℝ) := by
  unfold residProjMatrix degreesOfFreedom
  rw [Matrix.trace_sub, Matrix.trace_one, H.trace_hatMatrix hpos]
  have hle : (Finset.univ.filter fun i : Fin n ↦ i ∉ H.isRef).card ≤ H.upperObsPairs.card := by
    rwa [← H.card_nonRef_eq, ← H.card_obs_eq]
  rw [H.card_obs_eq, H.card_nonRef_eq, Nat.cast_sub hle]

/-- Residual invariance $M(X_U \theta_U + \varepsilon) = M \varepsilon$ when $L_U \succ 0$. -/
theorem residProj_mulVec_model (hpos : H.reducedLaplacian.PosDef)
    (θU : NonRef H → ℝ) (ε : Obs H → ℝ) :
    H.residProjMatrix *ᵥ (H.unknownDesign *ᵥ θU + ε) = H.residProjMatrix *ᵥ ε := by
  have hmid : H.reducedLaplacian⁻¹ * (H.unknownDesignᵀ * H.unknownDesign) = 1 :=
    nonsing_inv_mul H.reducedLaplacian ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit)
  have hprod : H.unknownDesign * H.reducedLaplacian⁻¹ * H.unknownDesignᵀ * H.unknownDesign =
      H.unknownDesign := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hmid, Matrix.mul_one]
  unfold residProjMatrix hatMatrix
  rw [mulVec_add, sub_mulVec, one_mulVec, mulVec_mulVec, hprod, sub_self, zero_add]

/-- Exact expected residual sum of squares $\mathbb{E}[\|M \varepsilon\|_2^2] = (r - k)\sigma^2$
(Section 4.1, lines 758–769). -/
theorem ssRes_expectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ε : Ω → Obs H → ℝ) (σ : ℝ) (hpos : H.reducedLaplacian.PosDef)
    (hcard : Fintype.card (NonRef H) ≤ Fintype.card (Obs H))
    (hMean : ∀ e : Obs H, ∫ ω, ε ω e ∂P = 0) (hLp : ∀ e : Obs H, MemLp (fun ω ↦ ε ω e) 2 P)
    (hCov : ∀ e₁ e₂ : Obs H,
      covariance (fun ω ↦ ε ω e₁) (fun ω ↦ ε ω e₂) P = if e₁ = e₂ then σ ^ 2 else 0) :
    ∫ ω, (∑ e : Obs H, (H.residProjMatrix *ᵥ ε ω) e ^ 2) ∂P =
      (H.degreesOfFreedom : ℝ) * σ ^ 2 := by
  obtain ⟨hMsym, hMid⟩ := H.residProj_idempotent hpos
  let M := H.residProjMatrix
  have hprod_int : ∀ a b : Obs H, Integrable (fun ω ↦ ε ω a * ε ω b) P :=
    fun a b ↦ (hLp a).integrable_mul (hLp b)
  have hprod_exp : ∀ a b : Obs H, ∫ ω, ε ω a * ε ω b ∂P = if a = b then σ ^ 2 else 0 :=
    fun a b ↦ by
      have hcov := covariance_eq_sub (hLp a) (hLp b)
      change covariance (fun ω ↦ ε ω a) (fun ω ↦ ε ω b) P =
        (∫ ω, ε ω a * ε ω b ∂P) - (∫ ω, ε ω a ∂P) * (∫ ω, ε ω b ∂P) at hcov
      rw [hCov a b, hMean a, hMean b, zero_mul, sub_zero] at hcov; exact hcov.symm
  have hsq_int : ∀ e : Obs H, Integrable (fun ω ↦ (M *ᵥ ε ω) e ^ 2) P :=
    fun e ↦ (memLp_sum_const_mul (M e) hLp).integrable_sq
  rw [integral_finsetSum Finset.univ (fun e _ ↦ hsq_int e)]
  have hterm : ∀ e : Obs H, ∫ ω, (M *ᵥ ε ω) e ^ 2 ∂P = M e e * σ ^ 2 := fun e ↦ by
    have hexp : ∀ ω, (M *ᵥ ε ω) e ^ 2 =
        ∑ a : Obs H, ∑ b : Obs H, (M e a * M e b) * (ε ω a * ε ω b) := fun ω ↦ by
      simp only [sq, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hexp]
    rw [integral_finsetSum Finset.univ (fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hprod_int a b).const_mul _)]
    have hsum_a : ∀ a : Obs H,
        (∫ ω, (∑ b : Obs H, (M e a * M e b) * (ε ω a * ε ω b)) ∂P) = M e a ^ 2 * σ ^ 2 :=
      fun a ↦ by
        rw [integral_finsetSum Finset.univ (fun b _ ↦ (hprod_int a b).const_mul _)]
        have hsum_b : ∀ b : Obs H,
            (∫ ω, (M e a * M e b) * (ε ω a * ε ω b) ∂P) =
            if a = b then M e a * M e b * σ ^ 2 else 0 := fun b ↦ by
          rw [integral_const_mul, hprod_exp a b]; split_ifs <;> ring
        simp_rw [hsum_b]
        rw [Finset.sum_ite_eq Finset.univ a]; simp only [Finset.mem_univ, ↓reduceIte, sq]
    simp_rw [hsum_a, ← Finset.sum_mul]; congr 1
    calc
      ∑ a : Obs H, M e a ^ 2 = ∑ a : Obs H, M e a * Mᵀ a e :=
        Finset.sum_congr rfl fun a _ ↦ by rw [transpose_apply, sq]
      _ = (M * Mᵀ) e e := rfl
      _ = M e e := by rw [hMsym, hMid]
  simp_rw [hterm, ← Finset.sum_mul]
  change Matrix.trace H.residProjMatrix * σ ^ 2 = _
  rw [H.trace_residProjMatrix hpos hcard]

/-- Unbiasedness of $\hat{\sigma}^2 = S_{\mathrm{SRes}} / (r - k)$ when $r - k > 0$
(eq. (13), lines 764–769). -/
theorem sigmaHatSq_unbiased {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ε : Ω → Obs H → ℝ) (σ : ℝ) (hpos : H.reducedLaplacian.PosDef)
    (hdof : 0 < H.degreesOfFreedom) (hMean : ∀ e : Obs H, ∫ ω, ε ω e ∂P = 0)
    (hLp : ∀ e : Obs H, MemLp (fun ω ↦ ε ω e) 2 P)
    (hCov : ∀ e₁ e₂ : Obs H,
      covariance (fun ω ↦ ε ω e₁) (fun ω ↦ ε ω e₂) P = if e₁ = e₂ then σ ^ 2 else 0) :
    ∫ ω, (∑ e : Obs H, (H.residProjMatrix *ᵥ ε ω) e ^ 2) / (H.degreesOfFreedom : ℝ) ∂P =
      σ ^ 2 := by
  have hcard : Fintype.card (NonRef H) ≤ Fintype.card (Obs H) := by
    rw [H.card_nonRef_eq, H.card_obs_eq]; unfold degreesOfFreedom at hdof; omega
  rw [integral_div, H.ssRes_expectation P ε σ hpos hcard hMean hLp hCov]
  exact mul_div_cancel_left₀ (σ ^ 2) (Nat.cast_ne_zero.mpr hdof.ne')

end HREInstance

/-! ### Section 4.2: Student's $t$ CDF and Confidence Intervals -/

/-- Cumulative distribution function $F_{t_\nu}(x)$ of Student's $t$-distribution with $\nu$
degrees of freedom (footnote 3, line 834). -/
noncomputable def studentTCDF (ν x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (TauCeti.Probability.studentTMeasure ν) x

theorem studentTCDF_nonneg (ν x : ℝ) : 0 ≤ studentTCDF ν x := ProbabilityTheory.cdf_nonneg _ _

theorem studentTCDF_le_one (ν x : ℝ) : studentTCDF ν x ≤ 1 := ProbabilityTheory.cdf_le_one _ _

theorem studentTCDF_monotone (ν : ℝ) : Monotone (studentTCDF ν) :=
  ProbabilityTheory.monotone_cdf _

/-- Reflection symmetry $F_{t_\nu}(-x) = 1 - F_{t_\nu}(x)$ of Student's $t$ CDF for $\nu > 0$
(line 1056). -/
theorem studentTCDF_neg {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    studentTCDF ν (-x) = 1 - studentTCDF ν x := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure ν) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure hν
  unfold studentTCDF
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
  have hmap := TauCeti.Probability.studentTMeasure_map_neg ν
  have hpre : (fun y : ℝ ↦ -y) ⁻¹' Set.Iic (-x) = Set.Ici x := by ext y; simp
  have hmeas : (TauCeti.Probability.studentTMeasure ν).real (Set.Iic (-x)) =
      (TauCeti.Probability.studentTMeasure ν).real (Set.Ici x) := by
    conv_lhs => rw [← hmap]
    rw [MeasureTheory.map_measureReal_apply measurable_neg measurableSet_Iic, hpre]
  have hsing : TauCeti.Probability.studentTMeasure ν {x} = 0 :=
    TauCeti.Probability.studentTMeasure_absolutelyContinuous ν Real.volume_singleton
  rw [hmeas, measureReal_congr (Ioi_ae_eq_Ici' hsing).symm, ← Set.compl_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic]

/-- Median identity $F_{t_\nu}(0) = 1 / 2$ for $\nu > 0$. -/
theorem studentTCDF_zero {ν : ℝ} (hν : 0 < ν) : studentTCDF ν 0 = 1 / 2 := by
  have h := studentTCDF_neg hν 0; rw [neg_zero] at h; linarith

namespace HREInstance

variable {n : ℕ} (H : HREInstance n)

/-- Standard error $\mathrm{SE}(\hat{\theta}_i) = \sqrt{\hat{\sigma}^2 [L_U^{-1}]_{ii}}$
(Section 4.2, line 821). -/
noncomputable def stdError (i : NonRef H) : ℝ :=
  Real.sqrt (H.sigmaHatSq * H.reducedLaplacian⁻¹ i i)

theorem stdError_nonneg (i : NonRef H) : 0 ≤ H.stdError i := Real.sqrt_nonneg _

/-- Two-sided confidence interval $[\hat{\theta}_i - t \cdot \mathrm{SE}(\hat{\theta}_i),\;
\hat{\theta}_i + t \cdot \mathrm{SE}(\hat{\theta}_i)]$ on the logarithmic scale (line 826). -/
noncomputable def logWeightCI (tQuant : ℝ) (i : NonRef H) : ℝ × ℝ :=
  (H.ghreEstimator i - tQuant * H.stdError i, H.ghreEstimator i + tQuant * H.stdError i)

/-- Confidence interval $[\exp(\underline{\theta}_i), \exp(\overline{\theta}_i)]$ for unnormalized
weights $\tilde{w}_i$ (line 841). -/
noncomputable def unnormWeightCI (tQuant : ℝ) (i : NonRef H) : ℝ × ℝ :=
  (Real.exp (H.logWeightCI tQuant i).1, Real.exp (H.logWeightCI tQuant i).2)

/-- Confidence interval for $\ell_1$-normalized weights $w_i = \tilde{w}_i / \|\tilde{w}\|_1$
obtained by dividing `unnormWeightCI` by `1^T \tilde{w}` (lines 877–883). -/
noncomputable def normWeightCI (tQuant : ℝ) (i : NonRef H) : ℝ × ℝ :=
  let denom := l1Norm (H.fullUnnormWeights H.ghreEstimator)
  ((H.unnormWeightCI tQuant i).1 / denom, (H.unnormWeightCI tQuant i).2 / denom)

theorem logWeightCI_contains {tQuant : ℝ} (ht : 0 ≤ tQuant) (i : NonRef H) :
    (H.logWeightCI tQuant i).1 ≤ H.ghreEstimator i ∧
      H.ghreEstimator i ≤ (H.logWeightCI tQuant i).2 := by
  have hse : 0 ≤ tQuant * H.stdError i := mul_nonneg ht (H.stdError_nonneg i)
  unfold logWeightCI; exact ⟨by linarith, by linarith⟩

theorem unnormWeightCI_contains {tQuant : ℝ} (ht : 0 ≤ tQuant) (i : NonRef H) :
    (H.unnormWeightCI tQuant i).1 ≤ H.fullUnnormWeights H.ghreEstimator i.1 ∧
      H.fullUnnormWeights H.ghreEstimator i.1 ≤ (H.unnormWeightCI tQuant i).2 := by
  obtain ⟨h1, h2⟩ := H.logWeightCI_contains ht i
  have hw : H.fullUnnormWeights H.ghreEstimator i.1 = Real.exp (H.ghreEstimator i) := by
    change (if h : i.1 ∈ H.isRef then _ else Real.exp (H.ghreEstimator ⟨i.1, h⟩)) = _
    simp only [i.2, ↓reduceDIte]
  rw [hw]; unfold unnormWeightCI
  exact ⟨Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2⟩

theorem normWeightCI_contains [NeZero n] {tQuant : ℝ} (ht : 0 ≤ tQuant) (i : NonRef H) :
    (H.normWeightCI tQuant i).1 ≤ H.fullNormWeights H.ghreEstimator i.1 ∧
      H.fullNormWeights H.ghreEstimator i.1 ≤ (H.normWeightCI tQuant i).2 := by
  obtain ⟨h1, h2⟩ := H.unnormWeightCI_contains ht i
  have hpos := l1Norm_pos_of_pos (H.fullUnnormWeights_pos H.ghreEstimator)
  unfold normWeightCI
  exact ⟨div_le_div_of_nonneg_right h1 hpos.le, div_le_div_of_nonneg_right h2 hpos.le⟩

/-- Width of the logarithmic confidence interval is monotone in $t$ (lines 884–885). -/
theorem logWeightCI_width_mono {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (i : NonRef H) :
    (H.logWeightCI t₁ i).2 - (H.logWeightCI t₁ i).1 ≤
      (H.logWeightCI t₂ i).2 - (H.logWeightCI t₂ i).1 := by
  unfold logWeightCI; have hse := H.stdError_nonneg i; nlinarith

theorem unnormWeightCI_width_mono {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (i : NonRef H) :
    (H.unnormWeightCI t₁ i).2 - (H.unnormWeightCI t₁ i).1 ≤
      (H.unnormWeightCI t₂ i).2 - (H.unnormWeightCI t₂ i).1 := by
  have hse := H.stdError_nonneg i
  have hhi : Real.exp (H.logWeightCI t₁ i).2 ≤ Real.exp (H.logWeightCI t₂ i).2 :=
    Real.exp_le_exp.mpr (by unfold logWeightCI; nlinarith)
  have hlo : Real.exp (H.logWeightCI t₂ i).1 ≤ Real.exp (H.logWeightCI t₁ i).1 :=
    Real.exp_le_exp.mpr (by unfold logWeightCI; nlinarith)
  unfold unnormWeightCI; linarith

/-! ### Section 4.3: Pairwise and Triple Order Probabilities -/

/-- Estimated pairwise order probability $P(a_i \prec a_j \mid \text{data})$ across all four
combinations of non-reference ($I_U$) and reference ($I_K$) alternatives (eqs. (15)–(18),
lines 953–984), returning `0` when `i = j`. -/
noncomputable def pairOrderProb (i j : Fin n) : ℝ :=
  if i = j then 0
  else
    let ν : ℝ := (H.degreesOfFreedom : ℝ)
    let σHat : ℝ := Real.sqrt H.sigmaHatSq
    if hi : i ∈ H.isRef then
      if hj : j ∈ H.isRef then
        if H.refLogVec ⟨i, hi⟩ < H.refLogVec ⟨j, hj⟩ then 1 else 0
      else
        let uj : NonRef H := ⟨j, hj⟩
        studentTCDF ν ((H.ghreEstimator uj - H.refLogVec ⟨i, hi⟩) /
          (σHat * Real.sqrt (H.reducedLaplacian⁻¹ uj uj)))
    else
      let ui : NonRef H := ⟨i, hi⟩
      if hj : j ∈ H.isRef then
        studentTCDF ν ((H.refLogVec ⟨j, hj⟩ - H.ghreEstimator ui) /
          (σHat * Real.sqrt (H.reducedLaplacian⁻¹ ui ui)))
      else
        let uj : NonRef H := ⟨j, hj⟩
        let vDiff := H.reducedLaplacian⁻¹ ui ui + H.reducedLaplacian⁻¹ uj uj -
          2 * H.reducedLaplacian⁻¹ ui uj
        studentTCDF ν ((H.ghreEstimator uj - H.ghreEstimator ui) / (σHat * Real.sqrt vDiff))

theorem pairOrderProb_nonneg (i j : Fin n) : 0 ≤ H.pairOrderProb i j := by
  unfold pairOrderProb
  split_ifs <;> [exact le_rfl; norm_num; exact le_rfl; exact studentTCDF_nonneg _ _;
    exact studentTCDF_nonneg _ _; exact studentTCDF_nonneg _ _]

theorem pairOrderProb_le_one (i j : Fin n) : H.pairOrderProb i j ≤ 1 := by
  unfold pairOrderProb
  split_ifs <;> [norm_num; exact le_rfl; norm_num; exact studentTCDF_le_one _ _;
    exact studentTCDF_le_one _ _; exact studentTCDF_le_one _ _]

private lemma diff_vec_bilinear (M : Matrix (NonRef H) (NonRef H) ℝ) (a₁ a₂ b₁ b₂ : NonRef H) :
    (∑ r : NonRef H, ((if r = a₁ then (1 : ℝ) else 0) - (if r = a₂ then 1 else 0)) *
      (∑ c : NonRef H, M r c * ((if c = b₁ then 1 else 0) - (if c = b₂ then 1 else 0)))) =
    M a₁ b₁ - M a₁ b₂ - M a₂ b₁ + M a₂ b₂ := by
  classical
  have hinner : ∀ r : NonRef H,
      (∑ c : NonRef H, M r c * ((if c = b₁ then (1 : ℝ) else 0) - (if c = b₂ then 1 else 0))) =
      M r b₁ - M r b₂ := fun r ↦ by simp [mul_sub]
  simp_rw [hinner]; simp [sub_mul]; ring

/-- Complementarity $P(a_i \prec a_j \mid \text{data}) + P(a_j \prec a_i \mid \text{data}) = 1$
for distinct alternatives (assuming distinct reference weights when both lie in $I_K$). -/
theorem pairOrderProb_add_symm (hdof : 0 < H.degreesOfFreedom)
    (hpos : H.reducedLaplacian.PosDef) {i j : Fin n} (hij : i ≠ j)
    (href_ne : ∀ (hi : i ∈ H.isRef) (hj : j ∈ H.isRef),
      H.refWeight ⟨i, hi⟩ ≠ H.refWeight ⟨j, hj⟩) :
    H.pairOrderProb i j + H.pairOrderProb j i = 1 := by
  have hν : 0 < (H.degreesOfFreedom : ℝ) := Nat.cast_pos.mpr hdof
  have hsymm : H.reducedLaplacian⁻¹.IsSymm := H.inv_reducedLaplacian_isSymm hpos
  unfold pairOrderProb; simp only [hij, hij.symm, ↓reduceIte]
  by_cases hi : i ∈ H.isRef <;> by_cases hj : j ∈ H.isRef
  · simp only [hi, hj, ↓reduceDIte]
    have hlog_ne : H.refLogVec ⟨i, hi⟩ ≠ H.refLogVec ⟨j, hj⟩ := fun heq ↦ href_ne hi hj (by
      have hexp : Real.exp (Real.log (H.refWeight ⟨i, hi⟩)) =
          Real.exp (Real.log (H.refWeight ⟨j, hj⟩)) := congr_arg Real.exp heq
      rwa [Real.exp_log (H.refWeight_pos _), Real.exp_log (H.refWeight_pos _)] at hexp)
    rcases lt_or_gt_of_ne hlog_ne with hlt | hgt
    · simp [hlt, not_lt.mpr hlt.le]
    · simp [hgt, not_lt.mpr hgt.le]
  · simp only [hi, hj, ↓reduceDIte]
    set d := Real.sqrt H.sigmaHatSq * Real.sqrt (H.reducedLaplacian⁻¹ ⟨j, hj⟩ ⟨j, hj⟩)
    have hneg : (H.refLogVec ⟨i, hi⟩ - H.ghreEstimator ⟨j, hj⟩) / d =
        -((H.ghreEstimator ⟨j, hj⟩ - H.refLogVec ⟨i, hi⟩) / d) := by ring
    rw [hneg, studentTCDF_neg hν]; ring
  · simp only [hi, hj, ↓reduceDIte]
    set d := Real.sqrt H.sigmaHatSq * Real.sqrt (H.reducedLaplacian⁻¹ ⟨i, hi⟩ ⟨i, hi⟩)
    have hneg : (H.ghreEstimator ⟨i, hi⟩ - H.refLogVec ⟨j, hj⟩) / d =
        -((H.refLogVec ⟨j, hj⟩ - H.ghreEstimator ⟨i, hi⟩) / d) := by ring
    rw [hneg, studentTCDF_neg hν]; ring
  · simp only [hi, hj, ↓reduceDIte]
    let ui : NonRef H := ⟨i, hi⟩
    let uj : NonRef H := ⟨j, hj⟩
    have hv : H.reducedLaplacian⁻¹ uj uj + H.reducedLaplacian⁻¹ ui ui -
        2 * H.reducedLaplacian⁻¹ uj ui =
        H.reducedLaplacian⁻¹ ui ui + H.reducedLaplacian⁻¹ uj uj -
        2 * H.reducedLaplacian⁻¹ ui uj := by rw [hsymm.apply ui uj]; ring
    rw [hv]
    set d := Real.sqrt H.sigmaHatSq * Real.sqrt
      (H.reducedLaplacian⁻¹ ui ui + H.reducedLaplacian⁻¹ uj uj - 2 * H.reducedLaplacian⁻¹ ui uj)
    have hneg : (H.ghreEstimator ui - H.ghreEstimator uj) / d =
        -((H.ghreEstimator uj - H.ghreEstimator ui) / d) := by ring
    rw [hneg, studentTCDF_neg hν]; ring

private lemma log_fullUnnormWeights_of_mem {i : Fin n} (hi : i ∈ H.isRef) :
    Real.log (H.fullUnnormWeights H.ghreEstimator i) = H.refLogVec ⟨i, hi⟩ := by
  have hw : H.fullUnnormWeights H.ghreEstimator i = H.refWeight ⟨i, hi⟩ := by
    change (if h : i ∈ H.isRef then H.refWeight ⟨i, h⟩ else _) = _; simp only [hi, ↓reduceDIte]
  rw [hw]; rfl

private lemma log_fullUnnormWeights_of_not_mem {i : Fin n} (hi : i ∉ H.isRef) :
    Real.log (H.fullUnnormWeights H.ghreEstimator i) = H.ghreEstimator ⟨i, hi⟩ := by
  have hw : H.fullUnnormWeights H.ghreEstimator i = Real.exp (H.ghreEstimator ⟨i, hi⟩) := by
    change (if h : i ∈ H.isRef then _ else Real.exp (H.ghreEstimator ⟨i, h⟩)) = _
    simp only [hi, ↓reduceDIte]
  rw [hw, Real.log_exp]

/-- Monotonicity with estimated weights: when $\tilde{w}_i \le \tilde{w}_j$ for $i \neq j$ (and
strictly when both are reference alternatives), $P(a_i \prec a_j \mid \text{data}) \ge 1 / 2$. -/
theorem half_le_pairOrderProb_of_le (hdof : 0 < H.degreesOfFreedom) {i j : Fin n} (hij : i ≠ j)
    (hle : H.fullUnnormWeights H.ghreEstimator i ≤ H.fullUnnormWeights H.ghreEstimator j)
    (href_lt : ∀ (hi : i ∈ H.isRef) (hj : j ∈ H.isRef),
      H.refWeight ⟨i, hi⟩ < H.refWeight ⟨j, hj⟩) :
    1 / 2 ≤ H.pairOrderProb i j := by
  have hν : 0 < (H.degreesOfFreedom : ℝ) := Nat.cast_pos.mpr hdof
  have hlog := Real.log_le_log (H.fullUnnormWeights_pos _ i) hle
  have hstep : ∀ {a b : ℝ} (s : ℝ), a ≤ b → 1 / 2 ≤ studentTCDF (H.degreesOfFreedom : ℝ)
      ((b - a) / (Real.sqrt H.sigmaHatSq * Real.sqrt s)) := fun s hab ↦ by
    rw [← studentTCDF_zero hν]
    exact studentTCDF_monotone _ (div_nonneg (sub_nonneg.mpr hab)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  unfold pairOrderProb; simp only [hij, ↓reduceIte]
  by_cases hi : i ∈ H.isRef <;> by_cases hj : j ∈ H.isRef
  · simp only [hi, hj, ↓reduceDIte]
    have hlt : H.refLogVec ⟨i, hi⟩ < H.refLogVec ⟨j, hj⟩ :=
      Real.log_lt_log (H.refWeight_pos _) (href_lt hi hj)
    simp only [hlt, ↓reduceIte]; norm_num
  · simp only [hi, hj, ↓reduceDIte]
    rw [H.log_fullUnnormWeights_of_mem hi, H.log_fullUnnormWeights_of_not_mem hj] at hlog
    exact hstep _ hlog
  · simp only [hi, hj, ↓reduceDIte]
    rw [H.log_fullUnnormWeights_of_not_mem hi, H.log_fullUnnormWeights_of_mem hj] at hlog
    exact hstep _ hlog
  · simp only [hi, hj, ↓reduceDIte]
    rw [H.log_fullUnnormWeights_of_not_mem hi, H.log_fullUnnormWeights_of_not_mem hj] at hlog
    exact hstep _ hlog

end HREInstance

/-- Standard bivariate Student-$t$ probability density function on $\mathbb{R}^2$ with $\nu > 0$
degrees of freedom and correlation $|\rho| < 1$, returning `0` outside the valid domain. -/
noncomputable def bivariateStudentTPDF (ν ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < ν ∧ |ρ| < 1 then
    let oneSub := 1 - ρ ^ 2
    let q := p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2
    (1 / (2 * Real.pi * Real.sqrt oneSub)) * (1 + q / (ν * oneSub)) ^ (-((ν + 2) / 2))
  else 0

theorem bivariateStudentTPDF_nonneg (ν ρ : ℝ) (p : ℝ × ℝ) :
    0 ≤ bivariateStudentTPDF ν ρ p := by
  unfold bivariateStudentTPDF; split_ifs with h
  · obtain ⟨hν, hρ⟩ := h
    have h1 : 0 < 1 - ρ ^ 2 := by
      have hsq : ρ ^ 2 < 1 := by simpa [sq_lt_one_iff_abs_lt_one] using hρ
      linarith
    have hq : 0 ≤ p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2 := by
      have hsq1 := sq_nonneg (p.1 - ρ * p.2)
      have hsq2 := mul_nonneg h1.le (sq_nonneg p.2)
      nlinarith
    have hbase : 0 ≤ 1 + (p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2) / (ν * (1 - ρ ^ 2)) :=
      add_nonneg zero_le_one (div_nonneg hq (mul_nonneg hν.le h1.le))
    exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
      (Real.rpow_nonneg hbase _)
  · exact le_rfl

/-- Bivariate Student-$t$ cumulative distribution function $F_{t_\nu}^{(2)}(z_1, z_2, \rho)$
defined via the 2D Lebesgue integral over $(-\infty, z_1] \times (-\infty, z_2]$ for $\nu > 0$
and $|\rho| < 1$ (Section 4.3.2, line 1066). -/
noncomputable def bivariateStudentTCDF (ν z₁ z₂ ρ : ℝ) : ℝ :=
  if 0 < ν ∧ |ρ| < 1 then
    ∫ p in Set.Iic z₁ ×ˢ Set.Iic z₂, bivariateStudentTPDF ν ρ p
  else 0

theorem bivariateStudentTCDF_nonneg (ν z₁ z₂ ρ : ℝ) :
    0 ≤ bivariateStudentTCDF ν z₁ z₂ ρ := by
  unfold bivariateStudentTCDF; split_ifs
  · exact setIntegral_nonneg (measurableSet_Iic.prod measurableSet_Iic)
      fun p _ ↦ bivariateStudentTPDF_nonneg ν ρ p
  · exact le_rfl

namespace HREInstance

variable {n : ℕ} (H : HREInstance n)

/-- Difference design matrix $A$ with rows $(e_k - e_i)^\top$ and $(e_j - e_k)^\top$ for three
non-reference alternatives $(i, k, j)$ (lines 1006–1009). -/
def tripleDiffMatrix (i k j : NonRef H) : Matrix (Fin 2) (NonRef H) ℝ :=
  fun r a ↦
    if r = 0 then (if a = k then 1 else 0) - (if a = i then 1 else 0)
    else (if a = j then 1 else 0) - (if a = k then 1 else 0)

/-- Scaled difference covariance matrix $\Sigma_\delta = A L_U^{-1} A^\top$ (eq. (19)). -/
noncomputable def tripleSigmaDelta (i k j : NonRef H) : Matrix (Fin 2) (Fin 2) ℝ :=
  H.tripleDiffMatrix i k j * H.reducedLaplacian⁻¹ * (H.tripleDiffMatrix i k j)ᵀ

theorem tripleSigmaDelta_def (i k j : NonRef H) :
    H.tripleSigmaDelta i k j =
      H.tripleDiffMatrix i k j * H.reducedLaplacian⁻¹ * (H.tripleDiffMatrix i k j)ᵀ := rfl

theorem tripleSigmaDelta_entries (hpos : H.reducedLaplacian.PosDef) (i k j : NonRef H) :
    let V := H.reducedLaplacian⁻¹
    H.tripleSigmaDelta i k j 0 0 = V k k + V i i - 2 * V i k ∧
    H.tripleSigmaDelta i k j 1 1 = V j j + V k k - 2 * V j k ∧
    H.tripleSigmaDelta i k j 0 1 = V k j - V k k - V i j + V i k := by
  classical
  have hsymm : H.reducedLaplacian⁻¹.IsSymm := H.inv_reducedLaplacian_isSymm hpos
  have hentry : ∀ r s : Fin 2, H.tripleSigmaDelta i k j r s =
      ∑ a : NonRef H, H.tripleDiffMatrix i k j r a *
        (∑ b : NonRef H, H.reducedLaplacian⁻¹ a b * H.tripleDiffMatrix i k j s b) := fun r s ↦ by
    simp only [tripleSigmaDelta, Matrix.mul_apply, transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [hentry 0 0]; simp only [tripleDiffMatrix, ↓reduceIte]
    rw [H.diff_vec_bilinear H.reducedLaplacian⁻¹ k i k i, hsymm.apply k i]; ring
  · rw [hentry 1 1]; simp only [tripleDiffMatrix, h10, ↓reduceIte]
    rw [H.diff_vec_bilinear H.reducedLaplacian⁻¹ j k j k, hsymm.apply k j]; ring
  · rw [hentry 0 1]; simp only [tripleDiffMatrix, h10, ↓reduceIte]
    exact H.diff_vec_bilinear H.reducedLaplacian⁻¹ k i j k

/-- Correlation parameter $\rho = \Sigma_{\delta, 01} / \sqrt{\Sigma_{\delta, 00}
\Sigma_{\delta, 11}}$ for three non-reference alternatives $(i, k, j)$ (line 1065). -/
noncomputable def tripleCorrelation (i k j : NonRef H) : ℝ :=
  let S := H.tripleSigmaDelta i k j
  S 0 1 / Real.sqrt (S 0 0 * S 1 1)

theorem tripleCorrelation_def (i k j : NonRef H) :
    H.tripleCorrelation i k j =
      H.tripleSigmaDelta i k j 0 1 /
        Real.sqrt (H.tripleSigmaDelta i k j 0 0 * H.tripleSigmaDelta i k j 1 1) := rfl

/-- Strict Cauchy–Schwarz correlation bound $|\rho| < 1$ for pairwise distinct non-reference
alternatives $(i, k, j)$ when $L_U \succ 0$ (non-degeneracy of eq. (20)). -/
theorem abs_tripleCorrelation_lt_one (hpos : H.reducedLaplacian.PosDef)
    {i k j : NonRef H} (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) :
    |H.tripleCorrelation i k j| < 1 := by
  have hvec_inj : Function.Injective (H.tripleDiffMatrix i k j).vecMul := by
    intro u v huv
    have hcoord : ∀ a : NonRef H,
        (u 0 - v 0) * H.tripleDiffMatrix i k j 0 a +
        (u 1 - v 1) * H.tripleDiffMatrix i k j 1 a = 0 := fun a ↦ by
      have ha : (u ᵥ* H.tripleDiffMatrix i k j) a = (v ᵥ* H.tripleDiffMatrix i k j) a :=
        congr_fun huv a
      simp only [vecMul, dotProduct, Fin.sum_univ_two] at ha; linarith
    have hi0 := hcoord i; have hj0 := hcoord j
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [tripleDiffMatrix, h10, ↓reduceIte, hik, hij, sub_zero, zero_sub,
      mul_neg, mul_one, mul_zero, add_zero] at hi0
    simp only [tripleDiffMatrix, h10, ↓reduceIte, hkj.symm, hij.symm, sub_zero,
      mul_one, mul_zero, zero_add] at hj0
    ext r; fin_cases r <;> [change u 0 = v 0; change u 1 = v 1] <;> linarith
  have hSpos : (H.tripleSigmaDelta i k j).PosDef := by
    have h := hpos.inv.mul_mul_conjTranspose_same hvec_inj
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hprod : 0 < H.tripleSigmaDelta i k j 0 0 * H.tripleSigmaDelta i k j 1 1 :=
    mul_pos hSpos.diag_pos hSpos.diag_pos
  have hdet : 0 < H.tripleSigmaDelta i k j 0 0 * H.tripleSigmaDelta i k j 1 1 -
      H.tripleSigmaDelta i k j 0 1 ^ 2 := by
    have hd := hSpos.det_pos
    have hsymm : H.tripleSigmaDelta i k j 0 1 = H.tripleSigmaDelta i k j 1 0 := by
      simpa [star_trivial] using hSpos.isHermitian.apply 1 0
    rw [Matrix.det_fin_two, ← hsymm] at hd; nlinarith
  have hsqrt_pos := Real.sqrt_pos.mpr hprod
  unfold tripleCorrelation; dsimp only
  rw [abs_div, abs_of_pos hsqrt_pos, div_lt_one hsqrt_pos]
  refine lt_of_pow_lt_pow_left₀ 2 hsqrt_pos.le ?_
  rw [sq_abs, Real.sq_sqrt hprod.le]; linarith

/-- Estimated triple order probability $P(a_i \prec a_k \prec a_j \mid \text{data})$ covering the
regimes derived in Section 4.3.2 (lines 1062–1104): three non-references via $F_{t_{r-k}}^{(2)}$
and $\Sigma_\delta$ (line 1063), middle reference $a_k \in I_K$ with correlation
$\rho = -v_{ij} / \sqrt{v_{ii} v_{jj}}$ (line 1084), non-reference $a_k \in I_U$ caught between
two references $a_i, a_j \in I_K$ via univariate $t$-CDF difference (line 1102), and remaining
mixed/reference cases. -/
noncomputable def tripleOrderProb (i k j : Fin n) : ℝ :=
  if i = k ∨ k = j ∨ i = j then 0
  else
    let ν : ℝ := (H.degreesOfFreedom : ℝ)
    let σHat : ℝ := Real.sqrt H.sigmaHatSq
    let V := H.reducedLaplacian⁻¹
    if hi : i ∈ H.isRef then
      if hk : k ∈ H.isRef then
        if hj : j ∈ H.isRef then
          if H.refLogVec ⟨i, hi⟩ < H.refLogVec ⟨k, hk⟩ ∧
              H.refLogVec ⟨k, hk⟩ < H.refLogVec ⟨j, hj⟩ then 1 else 0
        else if H.refLogVec ⟨i, hi⟩ < H.refLogVec ⟨k, hk⟩ then H.pairOrderProb k j else 0
      else
        let uk : NonRef H := ⟨k, hk⟩
        if hj : j ∈ H.isRef then
          max 0 (studentTCDF ν ((H.refLogVec ⟨j, hj⟩ - H.ghreEstimator uk) /
              (σHat * Real.sqrt (V uk uk))) -
            studentTCDF ν ((H.refLogVec ⟨i, hi⟩ - H.ghreEstimator uk) /
              (σHat * Real.sqrt (V uk uk))))
        else
          let uj : NonRef H := ⟨j, hj⟩
          let s₁₁ := V uk uk; let s₂₂ := V uj uj + V uk uk - 2 * V uk uj
          bivariateStudentTCDF ν ((H.ghreEstimator uk - H.refLogVec ⟨i, hi⟩) /
              (σHat * Real.sqrt s₁₁))
            ((H.ghreEstimator uj - H.ghreEstimator uk) / (σHat * Real.sqrt s₂₂))
            ((V uk uj - V uk uk) / Real.sqrt (s₁₁ * s₂₂))
    else
      let ui : NonRef H := ⟨i, hi⟩
      if hk : k ∈ H.isRef then
        if hj : j ∈ H.isRef then
          if H.refLogVec ⟨k, hk⟩ < H.refLogVec ⟨j, hj⟩ then H.pairOrderProb i k else 0
        else
          let uj : NonRef H := ⟨j, hj⟩
          bivariateStudentTCDF ν ((H.refLogVec ⟨k, hk⟩ - H.ghreEstimator ui) /
              (σHat * Real.sqrt (V ui ui)))
            ((H.ghreEstimator uj - H.refLogVec ⟨k, hk⟩) / (σHat * Real.sqrt (V uj uj)))
            (-V ui uj / Real.sqrt (V ui ui * V uj uj))
      else
        let uk : NonRef H := ⟨k, hk⟩
        if hj : j ∈ H.isRef then
          let s₁₁ := V uk uk + V ui ui - 2 * V ui uk; let s₂₂ := V uk uk
          bivariateStudentTCDF ν ((H.ghreEstimator uk - H.ghreEstimator ui) /
              (σHat * Real.sqrt s₁₁))
            ((H.refLogVec ⟨j, hj⟩ - H.ghreEstimator uk) / (σHat * Real.sqrt s₂₂))
            ((V ui uk - V uk uk) / Real.sqrt (s₁₁ * s₂₂))
        else
          let uj : NonRef H := ⟨j, hj⟩; let S := H.tripleSigmaDelta ui uk uj
          bivariateStudentTCDF ν ((H.ghreEstimator uk - H.ghreEstimator ui) /
              (σHat * Real.sqrt (S 0 0)))
            ((H.ghreEstimator uj - H.ghreEstimator uk) / (σHat * Real.sqrt (S 1 1)))
            (H.tripleCorrelation ui uk uj)

theorem tripleOrderProb_nonneg (i k j : Fin n) : 0 ≤ H.tripleOrderProb i k j := by
  unfold tripleOrderProb
  split_ifs <;> [exact le_rfl; norm_num; exact le_rfl; exact H.pairOrderProb_nonneg _ _;
    exact le_rfl; exact le_max_left _ _; exact bivariateStudentTCDF_nonneg _ _ _ _;
    exact H.pairOrderProb_nonneg _ _; exact le_rfl; exact bivariateStudentTCDF_nonneg _ _ _ _;
    exact bivariateStudentTCDF_nonneg _ _ _ _; exact bivariateStudentTCDF_nonneg _ _ _ _]

/-- In the "caught between two references" case ($a_i, a_j \in I_K$, $a_k \in I_U$, with
$\theta_i \le \theta_j$), `tripleOrderProb` equals the exact univariate CDF difference
(eq. at line 1102). -/
theorem tripleOrderProb_ref_nonRef_ref {i k j : Fin n}
    (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j)
    (hi : i ∈ H.isRef) (hk : k ∉ H.isRef) (hj : j ∈ H.isRef)
    (href_le : H.refLogVec ⟨i, hi⟩ ≤ H.refLogVec ⟨j, hj⟩) :
    H.tripleOrderProb i k j =
      studentTCDF (H.degreesOfFreedom : ℝ)
        ((H.refLogVec ⟨j, hj⟩ - H.ghreEstimator ⟨k, hk⟩) /
          (Real.sqrt H.sigmaHatSq * Real.sqrt (H.reducedLaplacian⁻¹ ⟨k, hk⟩ ⟨k, hk⟩))) -
      studentTCDF (H.degreesOfFreedom : ℝ)
        ((H.refLogVec ⟨i, hi⟩ - H.ghreEstimator ⟨k, hk⟩) /
          (Real.sqrt H.sigmaHatSq * Real.sqrt (H.reducedLaplacian⁻¹ ⟨k, hk⟩ ⟨k, hk⟩))) := by
  have hnot : ¬ (i = k ∨ k = j ∨ i = j) := by tauto
  unfold tripleOrderProb
  simp only [hnot, ↓reduceIte, hi, hk, hj, ↓reduceDIte]
  refine max_eq_right (sub_nonneg.mpr (studentTCDF_monotone _ ?_))
  exact div_le_div_of_nonneg_right (by linarith)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end HREInstance

end Papers.arxiv_2607_10038
