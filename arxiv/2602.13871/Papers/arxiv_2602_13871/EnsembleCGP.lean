module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Ravela, Jae Deok Kim, Kenneth Gee,
   Xingjian Yan, Samson Mercier, Lubna Albarghouty, and Anamitra Saha, "Ensemble-Conditional
   Gaussian Processes (Ens-CGP): Representation, Geometry, and Inference", arXiv:2602.13871,
   https://arxiv.org/abs/2602.13871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.EnsembleFilter
public import Papers.arxiv_2602_13871.DiscreteEquivalence

/-!
# Ensemble-Conditional Gaussian Processes, EnKF Equivalence, and Posterior Collapse

This module formalizes the ensemble prior, Ensemble-Conditional Gaussian Process (Ens-CGP)
conditioning, Kalman/EnKF equivalence, and repeated-observation posterior collapse developed in
Sections 2, 10, 11, and 12 of *"Ensemble-Conditional Gaussian Processes (Ens-CGP): Representation,
Geometry, and Inference"* (`arXiv:2602.13871`):

1. **Section 10 — Empirical Mean, Covariance, and Anomaly Geometry**:
   - Ensemble empirical mean `ensMean`, Bessel-corrected empirical covariance `ensCov`, scaled
     anomaly matrix `ensAnomaly`, feature matrix `ensFeature`, Gram factorization
     `ensCov = ensAnomaly * ensAnomalyᵀ = ensFeatureᵀ * ensFeature`, centering null-vector
     `ensAnomaly *ᵥ 1 = 0`, rank bound `(ensCov f_ens).rank ≤ E - 1`, and range identity
     `Range(ensCov) = Range(ensAnomaly) = span{f^(e) - f̄}`.
2. **Section 11 and
   Corollary 1 — Ens-CGP and EnKF Coincidence**:
   - Well-posedness of the innovation covariance `H K Hᵀ + R ≻ 0` and gain `ensCGPGain` even for
     low-rank ensemble covariances, Ens-CGP posterior Gaussian law `ensCGPLaw` and regular
     conditional distribution `ensCGP_condDistrib`, subspace attribution and `Null(K)`
     undetectability `ensCGP_attribution_and_null_undetectable`, and exact coincidence with both
     the deterministic Kalman/EnKF analysis mean (`ensCGP_coincides_with_enkf_mean`) and Monte Carlo
     perturbed-observation EnKF sample means (`enkf_sample_mean_eq_ensCGPMean_add_sampling_error`).
3. **Section 12.4 — Posterior Collapse Under Repeated Identical Observations**:
   - Closed-form precision and mean updates `repeated_obs_precision_and_mean` for `k`-fold reuse of
     a fixed observation `y`, posterior collapse `K_k → 0` and `m_k → y` as `k → ∞` for `H = I`
     (`repeated_obs_posterior_collapse`), and strict departure from single-step Bayesian
     conditioning (`repeated_obs_ne_single_bayesian_update`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Topology WithLp
open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2602_13871

/-! ### Section 10: Ensemble Approximation -/

section EnsembleApproximation

variable {ι : Type*} {E : ℕ}

/-- **Section 10.1 — Empirical ensemble mean** `f̄ := (1 / E) ∑_{e=1}^E f^(e) ∈ ℝ^ι`. -/
def ensMean (f_ens : Fin E → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (E : ℝ)⁻¹ • ∑ e : Fin E, f_ens e

/-- Coordinate agreement between `ensMean` and `ProbabilityTheory.ensembleMean`. -/
@[simp]
theorem ensMean_apply (f_ens : Fin E → EuclideanSpace ℝ ι) (i : ι) :
    ensMean f_ens i = ensembleMean (fun e j ↦ f_ens e j) i := by
  have h := map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) f_ens Finset.univ
  change (∑ e : Fin E, f_ens e).ofLp i = ∑ e : Fin E, (f_ens e).ofLp i at h
  simp [ensMean, ensembleMean_apply, h]

/-- **Section 10.1 — Bessel-corrected empirical covariance**
`K := (1 / (E - 1)) ∑_{e=1}^E (f^(e) - f̄)(f^(e) - f̄)ᵀ`. -/
def ensCov (f_ens : Fin E → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  ensembleCovarianceMatrix (fun e i ↦ f_ens e i)

/-- Entrywise expansion of `ensCov`. -/
@[simp]
theorem ensCov_apply (f_ens : Fin E → EuclideanSpace ℝ ι) (i j : ι) :
    ensCov f_ens i j =
      ((E : ℝ) - 1)⁻¹ * ∑ e : Fin E, (f_ens e i - ensMean f_ens i) *
        (f_ens e j - ensMean f_ens j) := by
  simp [ensCov, ensembleCovarianceMatrix_apply]

/-- **Section 10.1 — Scaled ensemble anomaly matrix**
`A := (1 / √(E - 1)) [f^(1) - f̄, ..., f^(E) - f̄] ∈ ℝ^{ι × E}`. -/
def ensAnomaly (f_ens : Fin E → EuclideanSpace ℝ ι) : Matrix ι (Fin E) ℝ :=
  (√((E : ℝ) - 1))⁻¹ • ensembleAnomalyMatrix (fun e i ↦ f_ens e i)

/-- Entrywise expansion of `ensAnomaly`. -/
@[simp]
theorem ensAnomaly_apply (f_ens : Fin E → EuclideanSpace ℝ ι) (i : ι) (e : Fin E) :
    ensAnomaly f_ens i e = (√((E : ℝ) - 1))⁻¹ * (f_ens e i - ensMean f_ens i) := by
  simp [ensAnomaly, ensembleAnomalyMatrix_apply]

/-- **Section 10.1 — Induced ensemble feature matrix** `φ := Aᵀ ∈ ℝ^{E × ι}`. -/
def ensFeature (f_ens : Fin E → EuclideanSpace ℝ ι) : Matrix (Fin E) ι ℝ :=
  (ensAnomaly f_ens)ᵀ

/-- **Section 10.1 — Square-root and Gram factorizations** `K = A * Aᵀ = φᵀ * φ` for `E ≥ 2`. -/
theorem ensCov_eq_ensAnomaly_mul_transpose (hE : 2 ≤ E) (f_ens : Fin E → EuclideanSpace ℝ ι) :
    ensCov f_ens = ensAnomaly f_ens * (ensAnomaly f_ens)ᵀ ∧
      ensCov f_ens = (ensFeature f_ens)ᵀ * ensFeature f_ens := by
  have hsub_pos : 0 < (E : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ E := Nat.ofNat_le_cast.mpr hE
    linarith
  have hAA : ensAnomaly f_ens * (ensAnomaly f_ens)ᵀ = ensCov f_ens := by
    rw [ensAnomaly, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← mul_inv, Real.mul_self_sqrt hsub_pos.le, ← ensembleCovarianceMatrix_def, ← ensCov]
  exact ⟨hAA.symm, by rw [ensFeature, Matrix.transpose_transpose, hAA]⟩

/-- Positive semidefiniteness of `ensCov f_ens` for `E ≥ 2`. -/
theorem ensCov_posSemidef [Finite ι] (hE : 2 ≤ E) (f_ens : Fin E → EuclideanSpace ℝ ι) :
    (ensCov f_ens).PosSemidef :=
  posSemidef_ensembleCovarianceMatrix hE (fun e i ↦ f_ens e i)

/-- Centering null-vector identity `A *ᵥ 1 = 0` for `E ≥ 1`. -/
theorem ensAnomaly_mulVec_ones (hE : 0 < E) (f_ens : Fin E → EuclideanSpace ℝ ι) :
    (ensAnomaly f_ens) *ᵥ (fun _ : Fin E ↦ (1 : ℝ)) = 0 := by
  rw [ensAnomaly, Matrix.smul_mulVec, ensembleAnomalyMatrix_mulVec_ones hE, smul_zero]

/-- **Section 10.1 — Ensemble covariance rank bound and range identity**: for `E ≥ 2`,
`rank(K) ≤ E - 1` and `Range(K) = Range(A) = span{f^(e) - f̄ : e ∈ Fin E}`. -/
theorem ensCov_rank_and_range [Fintype ι] [DecidableEq ι] (hE : 2 ≤ E)
    (f_ens : Fin E → EuclideanSpace ℝ ι) :
    (ensCov f_ens).rank ≤ E - 1 ∧
      LinearMap.range (ensCov f_ens).toEuclideanLin =
        LinearMap.range (ensAnomaly f_ens).toEuclideanLin ∧
      LinearMap.range (ensAnomaly f_ens).toEuclideanLin =
        Submodule.span ℝ (Set.range fun e : Fin E ↦ f_ens e - ensMean f_ens) := by
  have hKA := (ensCov_eq_ensAnomaly_mul_transpose hE f_ens).1
  have hrange_KA : LinearMap.range (ensCov f_ens).toEuclideanLin =
      LinearMap.range (ensAnomaly f_ens).toEuclideanLin :=
    range_eq_of_mul_transpose_eq hKA
  have hrank : (ensCov f_ens).rank ≤ E - 1 := by
    have hmul : (ensCov f_ens).rank ≤ (ensAnomaly f_ens).rank := by
      rw [hKA]
      exact Matrix.rank_mul_le_left _ _
    have hrn := LinearMap.finrank_range_add_finrank_ker (ensAnomaly f_ens).mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    let ones : Fin E → ℝ := fun _ ↦ 1
    have hones_ne : ones ≠ 0 := fun h0 ↦ by
      have h1 : ones ⟨0, by omega⟩ = 0 := congrFun h0 ⟨0, by omega⟩
      norm_num [ones] at h1
    have hones_ker : ones ∈ LinearMap.ker (ensAnomaly f_ens).mulVecLin :=
      ensAnomaly_mulVec_ones (by omega) f_ens
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (ensAnomaly f_ens).mulVecLin) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨ones, hones_ker⟩, Subtype.coe_ne_coe.mp hones_ne⟩
    change Module.finrank ℝ (LinearMap.range (ensAnomaly f_ens).mulVecLin) + _ = E at hrn
    change (ensCov f_ens).rank ≤ E - 1
    have hA_le : (ensAnomaly f_ens).rank ≤ E - 1 := by
      change Module.finrank ℝ (LinearMap.range (ensAnomaly f_ens).mulVecLin) ≤ E - 1
      omega
    exact hmul.trans hA_le
  refine ⟨hrank, hrange_KA, ?_⟩
  have hsub_pos : 0 < √((E : ℝ) - 1) := by
    apply Real.sqrt_pos.mpr
    have h2 : (2 : ℝ) ≤ E := Nat.ofNat_le_cast.mpr hE
    linarith
  have hc_ne : (√((E : ℝ) - 1))⁻¹ ≠ 0 := inv_ne_zero hsub_pos.ne'
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    have hw_sum : (ensAnomaly f_ens).toEuclideanLin w =
        ∑ e : Fin E, (w e * (√((E : ℝ) - 1))⁻¹) • (f_ens e - ensMean f_ens) := by
      ext i
      have hsum := map_sum (EuclideanSpace.proj (𝕜 := ℝ) i)
        (fun e : Fin E ↦ (w e * (√((E : ℝ) - 1))⁻¹) • (f_ens e - ensMean f_ens)) Finset.univ
      change (∑ e : Fin E, (w e * (√((E : ℝ) - 1))⁻¹) • (f_ens e - ensMean f_ens)).ofLp i =
        ∑ e : Fin E, ((w e * (√((E : ℝ) - 1))⁻¹) • (f_ens e - ensMean f_ens)).ofLp i at hsum
      rw [hsum]
      change ((ensAnomaly f_ens) *ᵥ w.ofLp) i = _
      simp only [Matrix.mulVec, dotProduct, ensAnomaly_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hw_sum]
    exact Submodule.sum_mem _ fun e _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    refine ⟨√((E : ℝ) - 1) • EuclideanSpace.single e 1, ?_⟩
    ext i
    change ((ensAnomaly f_ens) *ᵥ (√((E : ℝ) - 1) • EuclideanSpace.single e (1 : ℝ)).ofLp) i =
      f_ens e i - ensMean f_ens i
    simp only [Matrix.mulVec, dotProduct, ensAnomaly_apply]
    rw [Finset.sum_eq_single e
      (fun e' _ he' ↦ by simp [EuclideanSpace.single, he'])
      (fun habs ↦ (habs (Finset.mem_univ e)).elim)]
    simp only [ensMean_apply, ensembleMean_apply, PiLp.smul_apply, PiLp.single_eq_same,
      smul_eq_mul, mul_one]
    have hcancel (x : ℝ) : (√((E : ℝ) - 1))⁻¹ * x * √((E : ℝ) - 1) = x := by
      calc
        (√((E : ℝ) - 1))⁻¹ * x * √((E : ℝ) - 1)
            = ((√((E : ℝ) - 1))⁻¹ * √((E : ℝ) - 1)) * x := by ring
        _ = x := by rw [inv_mul_cancel₀ hsub_pos.ne', one_mul]
    exact hcancel _

end EnsembleApproximation

/-! ### Section 11 & Corollary 1: Ens-CGP and EnKF Equivalence -/

section EnsembleConditionalGP

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {E : ℕ}

/-- **Definition 2 — Ens-CGP Gain** `G := K Hᵀ (H K Hᵀ + R)⁻¹` with
empirical ensemble covariance `K = ensCov f_ens`. -/
def ensCGPGain (f_ens : Fin E → EuclideanSpace ℝ ι) (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) :
    Matrix ι κ ℝ :=
  cgpGain (ensCov f_ens) H R

/-- **Definition 2 — Ens-CGP Posterior Mean**
`m_post := f̄ + G (y - H f̄)`. -/
def ensCGPMean (f_ens : Fin E → EuclideanSpace ℝ ι) (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ)
    (y : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  cgpPosteriorMean (ensMean f_ens) (ensCov f_ens) H R y

/-- **Definition 2 — Ens-CGP Posterior Covariance**
`K_post := K - G H K`. -/
def ensCGPCov (f_ens : Fin E → EuclideanSpace ℝ ι) (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) :
    Matrix ι ι ℝ :=
  cgpPosteriorCov (ensCov f_ens) H R

/-- **Definition 2 — Ens-CGP Conditional Gaussian Distribution**
`𝒩(m_post, K_post)`. -/
def ensCGPLaw (f_ens : Fin E → EuclideanSpace ℝ ι) (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ)
    (y : EuclideanSpace ℝ κ) : Measure (EuclideanSpace ℝ ι) :=
  cgpPosteriorLaw (ensMean f_ens) (ensCov f_ens) H R y

omit [DecidableEq ι] in
/-- **Section 11 — Well-posedness of the Ens-CGP innovation covariance and gain**: even when the
ensemble covariance `K = ensCov f_ens` is rank-deficient (`E - 1 < |ι|`), `H K Hᵀ + R` is strictly
positive definite and invertible whenever `R ≻ 0` and `E ≥ 2`. -/
theorem ensCGP_innovCov_posDef_and_isUnit (hE : 2 ≤ E) (f_ens : Fin E → EuclideanSpace ℝ ι)
    (H : Matrix κ ι ℝ) {R : Matrix κ κ ℝ} (hR : R.PosDef) :
    (H * ensCov f_ens * Hᵀ + R).PosDef ∧ IsUnit (H * ensCov f_ens * Hᵀ + R) := by
  have hpd : (H * ensCov f_ens * Hᵀ + R).PosDef :=
    posDef_kalmanInnovCov H (ensCov_posSemidef hE f_ens) hR
  exact ⟨hpd, hpd.isUnit⟩

/-- **Definition 2 — Regular Conditional Distribution of Ens-CGP**: under
the ensemble-defined Gaussian prior `f ~ 𝒩(f̄, K)` (`2 ≤ E`) and independent Gaussian observation
noise `ε ~ 𝒩(0, R)` (`R ≻ 0`), `condDistrib f (H f + ε) P` equals `ensCGPLaw f_ens H R` a.e. -/
theorem ensCGP_condDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hE : 2 ≤ E) (f_ens : Fin E → EuclideanSpace ℝ ι) (H : Matrix κ ι ℝ) {R : Matrix κ κ ℝ}
    (hR : R.PosDef) {f : Ω → EuclideanSpace ℝ ι} {ε : Ω → EuclideanSpace ℝ κ}
    (hf : HasLaw f (multivariateGaussian (ensMean f_ens) (ensCov f_ens)) P)
    (hε : HasLaw ε (multivariateGaussian 0 R) P)
    (hind : IndepFun f ε P) :
    condDistrib f (fun ω ↦ H.toEuclideanLin (f ω) + ε ω) P =ᵐ[
        P.map (fun ω ↦ H.toEuclideanLin (f ω) + ε ω)]
      ensCGPLaw f_ens H R :=
  cgp_condDistrib_eq_posteriorLaw H (ensMean f_ens) (ensCov_posSemidef hE f_ens) hR hf hε hind

/-- **Section 11.1 — Attribution and Ensemble Subspace Geometry**: for `E ≥ 2` and `R ≻ 0`, the
posterior mean shift `m_post - f̄` lies in `Range(K) = Range(A) = span{f^(e) - f̄}`, and every
vector `z ∈ Null(K)` is orthogonal to `m_post - f̄` and annihilated by `K_post`. -/
theorem ensCGP_attribution_and_null_undetectable (hE : 2 ≤ E)
    (f_ens : Fin E → EuclideanSpace ℝ ι) (H : Matrix κ ι ℝ) {R : Matrix κ κ ℝ} (hR : R.PosDef)
    (y : EuclideanSpace ℝ κ) :
    let shift := ensCGPMean f_ens H R y - ensMean f_ens
    shift ∈ LinearMap.range (ensCov f_ens).toEuclideanLin ∧
      shift ∈ LinearMap.range (ensAnomaly f_ens).toEuclideanLin ∧
      shift ∈ Submodule.span ℝ (Set.range fun e : Fin E ↦ f_ens e - ensMean f_ens) ∧
      ∀ z ∈ LinearMap.ker (ensCov f_ens).toEuclideanLin,
        ⟪z, shift⟫_ℝ = 0 ∧ (ensCGPCov f_ens H R).toEuclideanLin z = 0 := by
  intro shift
  have hK := ensCov_posSemidef hE f_ens
  obtain ⟨hmem_K, _, _, _, _, _⟩ := cgp_eq_qp_classical H hK hR (ensMean f_ens) y
  obtain ⟨_, hrange_KA, hrange_span⟩ := ensCov_rank_and_range hE f_ens
  have hmem_A : shift ∈ LinearMap.range (ensAnomaly f_ens).toEuclideanLin :=
    hrange_KA ▸ hmem_K
  refine ⟨hmem_K, hmem_A, hrange_span ▸ hmem_A, fun z hz ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw⟩ := hmem_K
    dsimp only [shift, ensCGPMean]
    rw [← hw, inner_toEuclideanLin_symm hK.isHermitian.isSymm z w, hz, inner_zero_left]
  · rw [ensCGPCov, cgpPosteriorCov_def, map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, hz,
      zero_sub, neg_eq_zero, toEuclideanLin_mul_apply, hz, map_zero]

/-- **Corollary 1 and Section 11.2 — Ens-CGP and
EnKF Analysis Mean Coincide**: the Kalman / EnKF analysis mean update `f̄ + G (y - H f̄)` using
empirical moments `(f̄, K)` equals `ensCGPMean f_ens H R y` and equals the conditional expectation
of `ensCGPLaw f_ens H R y`, while `ensCGPCov f_ens H R` equals `kalmanMeasUpdateCov H R K`. -/
theorem ensCGP_coincides_with_enkf_mean (f_ens : Fin E → EuclideanSpace ℝ ι) (H : Matrix κ ι ℝ)
    (R : Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ) :
    ensCGPMean f_ens H R y =
        ensMean f_ens +
          (kalmanFilterGain H R (ensCov f_ens)).toEuclideanLin
            (y - H.toEuclideanLin (ensMean f_ens)) ∧
      ensCGPCov f_ens H R = kalmanMeasUpdateCov H R (ensCov f_ens) ∧
      ∫ z, z ∂ensCGPLaw f_ens H R y = ensCGPMean f_ens H R y :=
  ⟨by rw [ensCGPMean, cgpPosteriorMean_def, cgpGain_eq_kalmanFilterGain],
    cgpPosteriorCov_eq_kalmanMeasUpdateCov _ _ _, cgp_condMean_eq_posteriorMean _ _ _ _ _⟩

/-- Memberwise perturbed-observation EnKF update
`f^(e,a) := f^(e) + G (y + ε^(e) - H f^(e))`. -/
def enkfMemberUpdate (f_ens : Fin E → EuclideanSpace ℝ ι) (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ)
    (y : EuclideanSpace ℝ κ) (ε_ens : Fin E → EuclideanSpace ℝ κ) (e : Fin E) :
    EuclideanSpace ℝ ι :=
  f_ens e + (ensCGPGain f_ens H R).toEuclideanLin (y + ε_ens e - H.toEuclideanLin (f_ens e))

/-- **Corollary 1 — Monte Carlo Sample Mean of Standard EnKF Updates**: for
`E ≥ 1`, the sample mean of the memberwise EnKF updates equals `ensCGPMean f_ens H R y + G ε̄`
(isolating the Monte Carlo sampling error `G ε̄`, which vanishes identically when `ε̄ = 0`). -/
theorem enkf_sample_mean_eq_ensCGPMean_add_sampling_error (hE : 0 < E)
    (f_ens : Fin E → EuclideanSpace ℝ ι) (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ)
    (y : EuclideanSpace ℝ κ) (ε_ens : Fin E → EuclideanSpace ℝ κ) :
    ensMean (enkfMemberUpdate f_ens H R y ε_ens) =
      ensCGPMean f_ens H R y + (ensCGPGain f_ens H R).toEuclideanLin (ensMean ε_ens) := by
  have hE_ne : (E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.ne'
  simp only [ensMean, enkfMemberUpdate, ensCGPMean, cgpPosteriorMean_def, ensCGPGain]
  rw [Finset.sum_add_distrib, smul_add, ← map_sum, ← map_smul]
  have hsum : (E : ℝ)⁻¹ • (∑ e : Fin E, (y + ε_ens e - H.toEuclideanLin (f_ens e))) =
      (y - H.toEuclideanLin ((E : ℝ)⁻¹ • ∑ e : Fin E, f_ens e)) +
        (E : ℝ)⁻¹ • ∑ e : Fin E, ε_ens e := by
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Finset.sum_neg_distrib, ← map_sum]
    rw [smul_add, smul_add, ← Nat.cast_smul_eq_nsmul ℝ E y, smul_smul, inv_mul_cancel₀ hE_ne,
      one_smul, smul_neg, LinearMap.map_smul]
    abel
  rw [hsum, map_add, add_assoc]

end EnsembleConditionalGP

/-! ### Section 12.4: Repeated Observation Reuse and Collapse -/

section RepeatedObservationCollapse

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Recursive `k`-step covariance sequence produced by repeatedly conditioning with the same
`(H, R)` starting from prior covariance `K₀`. -/
def repeatedObsCov (K₀ : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => K₀
  | k + 1 => cgpPosteriorCov (repeatedObsCov K₀ H R k) H R

/-- Recursive `k`-step mean sequence produced by repeatedly conditioning on the same realized
observation `y` with `(H, R)` starting from `(m₀, K₀)`. -/
def repeatedObsMean (m₀ : EuclideanSpace ℝ ι) (K₀ : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    (R : Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ) : ℕ → EuclideanSpace ℝ ι
  | 0 => m₀
  | k + 1 =>
      cgpPosteriorMean (repeatedObsMean m₀ K₀ H R y k) (repeatedObsCov K₀ H R k) H R y

/-- **Proposition 1 — Exact
`k`-Fold Precision and Mean Formulas**: for `K₀ ≻ 0` and `R ≻ 0`, treating the same realized `y` as
`k` independent observations yields
`K_k = (K₀⁻¹ + k Hᵀ R⁻¹ H)⁻¹ ≻ 0` and `m_k = K_k (K₀⁻¹ m₀ + k Hᵀ R⁻¹ y)` for all `k ∈ ℕ`. -/
theorem repeated_obs_precision_and_mean (m₀ : EuclideanSpace ℝ ι) {K₀ : Matrix ι ι ℝ}
    (H : Matrix κ ι ℝ) {R : Matrix κ κ ℝ} (hK₀ : K₀.PosDef) (hR : R.PosDef)
    (y : EuclideanSpace ℝ κ) (k : ℕ) :
    (K₀⁻¹ + (k : ℝ) • (Hᵀ * R⁻¹ * H)).PosDef ∧
      (repeatedObsCov K₀ H R k).PosDef ∧
      repeatedObsCov K₀ H R k = (K₀⁻¹ + (k : ℝ) • (Hᵀ * R⁻¹ * H))⁻¹ ∧
      repeatedObsMean m₀ K₀ H R y k =
        (repeatedObsCov K₀ H R k).toEuclideanLin
          (K₀⁻¹.toEuclideanLin m₀ + (k : ℝ) • (Hᵀ * R⁻¹).toEuclideanLin y) := by
  have hHRH : (Hᵀ * R⁻¹ * H).PosSemidef := hR.inv.posSemidef.conjTranspose_mul_mul_same H
  induction k with
  | zero =>
    have hK₀det : IsUnit K₀.det := (K₀.isUnit_iff_isUnit_det).mp hK₀.isUnit
    have hK₀ii : K₀⁻¹⁻¹ = K₀ := Matrix.nonsing_inv_nonsing_inv K₀ hK₀det
    refine ⟨by simpa using hK₀.inv, hK₀, by simp [repeatedObsCov, hK₀ii], ?_⟩
    simp only [repeatedObsMean, repeatedObsCov, Nat.cast_zero, zero_smul, add_zero,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv K₀ hK₀det,
      Matrix.toLpLin_one, LinearMap.id_apply]
  | succ k ih =>
    obtain ⟨hPrec_k, hKk_pd, hKk_eq, hmk_eq⟩ := ih
    have hPrec_succ : (K₀⁻¹ + ((k + 1 : ℕ) : ℝ) • (Hᵀ * R⁻¹ * H)).PosDef :=
      hK₀.inv.add_posSemidef (hHRH.smul (Nat.cast_nonneg (k + 1)))
    have hKk_inv : (repeatedObsCov K₀ H R k)⁻¹ = K₀⁻¹ + (k : ℝ) • (Hᵀ * R⁻¹ * H) := by
      rw [hKk_eq]
      exact Matrix.nonsing_inv_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp hPrec_k.isUnit)
    have hKsucc_eq : repeatedObsCov K₀ H R (k + 1) =
        (K₀⁻¹ + ((k + 1 : ℕ) : ℝ) • (Hᵀ * R⁻¹ * H))⁻¹ := by
      rw [repeatedObsCov, cgpPosteriorCov_eq_kalmanMeasUpdateCov,
        kalmanMeasUpdateCov_eq_inv_precision H hKk_pd hR, hKk_inv, Nat.cast_add, Nat.cast_one,
        add_smul, one_smul, add_assoc]
    have hKsucc_pd : (repeatedObsCov K₀ H R (k + 1)).PosDef := by
      rw [hKsucc_eq]
      exact hPrec_succ.inv
    refine ⟨hPrec_succ, hKsucc_pd, hKsucc_eq, ?_⟩
    set K_k := repeatedObsCov K₀ H R k
    set K_next := repeatedObsCov K₀ H R (k + 1)
    set G_k := kalmanFilterGain H R K_k
    have h1_sub : (1 - G_k * H) * K_k = K_next := by
      rw [← kalmanMeasUpdateCov_def, ← cgpPosteriorCov_eq_kalmanMeasUpdateCov]
      rfl
    have hGk_info : G_k = K_next * Hᵀ * R⁻¹ := by
      dsimp only [G_k, K_next, repeatedObsCov]
      rw [kalmanFilterGain_eq_mul_inv H hKk_pd.posSemidef hR,
        cgpPosteriorCov_eq_kalmanMeasUpdateCov]
    rw [repeatedObsMean, cgpPosteriorMean_def, cgpGain_eq_kalmanFilterGain]
    change repeatedObsMean m₀ K₀ H R y k +
        G_k.toEuclideanLin (y - H.toEuclideanLin (repeatedObsMean m₀ K₀ H R y k)) = _
    have hrearr : repeatedObsMean m₀ K₀ H R y k +
        G_k.toEuclideanLin (y - H.toEuclideanLin (repeatedObsMean m₀ K₀ H R y k)) =
        (1 - G_k * H).toEuclideanLin (repeatedObsMean m₀ K₀ H R y k) + G_k.toEuclideanLin y := by
      rw [map_sub, map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, Matrix.toLpLin_one,
        LinearMap.id_apply, toEuclideanLin_mul_apply]
      abel
    rw [hrearr, hmk_eq, ← toEuclideanLin_mul_apply, h1_sub, hGk_info,
      Matrix.mul_assoc K_next Hᵀ R⁻¹, toEuclideanLin_mul_apply K_next (Hᵀ * R⁻¹) y,
      ← map_add K_next.toEuclideanLin, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]

/-- **Proposition 1 — Posterior Collapse as `k → ∞` for
`H = I`**: when `H = 1`, `K₀ ≻ 0`, and `R ≻ 0`, one has `K_k = (K₀⁻¹ + k R⁻¹)⁻¹ → 0` and
`m_k → y` as `k → ∞`. -/
theorem repeated_obs_posterior_collapse (m₀ : EuclideanSpace ℝ ι) {K₀ R : Matrix ι ι ℝ}
    (hK₀ : K₀.PosDef) (hR : R.PosDef) (y : EuclideanSpace ℝ ι) :
    (∀ k : ℕ, repeatedObsCov K₀ (1 : Matrix ι ι ℝ) R k = (K₀⁻¹ + (k : ℝ) • R⁻¹)⁻¹) ∧
      Tendsto (fun k : ℕ ↦ repeatedObsCov K₀ (1 : Matrix ι ι ℝ) R k) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ repeatedObsMean m₀ K₀ (1 : Matrix ι ι ℝ) R y k) atTop (𝓝 y) := by
  have hcov_id (k : ℕ) :
      repeatedObsCov K₀ (1 : Matrix ι ι ℝ) R k = (K₀⁻¹ + (k : ℝ) • R⁻¹)⁻¹ := by
    have h := (repeated_obs_precision_and_mean m₀ (1 : Matrix ι ι ℝ) hK₀ hR y k).2.2.1
    simpa using h
  by_cases hne_ι : Nonempty ι
  · obtain ⟨c, hc_pos, hc_le⟩ : ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ ι,
        c * ‖v‖ ^ 2 ≤ weightedNormSq R⁻¹ v := by
      let S_sph : Set (EuclideanSpace ℝ ι) := Metric.sphere 0 1
      have hs_ne : S_sph.Nonempty := by
        let i₀ : ι := Classical.choice hne_ι
        exact ⟨EuclideanSpace.single i₀ 1, by simp [S_sph]⟩
      have hf_cont : Continuous (weightedNormSq R⁻¹) := by
        have h_eq : weightedNormSq R⁻¹ =
            fun u : EuclideanSpace ℝ ι ↦ ⟪u, R⁻¹.toEuclideanLin u⟫_ℝ :=
          funext (weightedNormSq_eq_inner R⁻¹)
        rw [h_eq]
        exact continuous_id.inner R⁻¹.toEuclideanLin.toContinuousLinearMap.continuous
      obtain ⟨u_min, hu_mem, hu_min⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMinOn hs_ne hf_cont.continuousOn
      have hc_pos : 0 < weightedNormSq R⁻¹ u_min := by
        apply weightedNormSq_pos hR.inv
        intro h0
        have hn : ‖u_min‖ = 1 := mem_sphere_zero_iff_norm.mp hu_mem
        rw [h0, norm_zero] at hn
        norm_num at hn
      refine ⟨weightedNormSq R⁻¹ u_min, hc_pos, fun v ↦ ?_⟩
      by_cases hv : v = 0
      · subst hv
        simp
      · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hu_sph : ‖v‖⁻¹ • v ∈ S_sph := by
          simp [S_sph, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
        have hle : weightedNormSq R⁻¹ u_min ≤ weightedNormSq R⁻¹ (‖v‖⁻¹ • v) :=
          isMinOn_iff.mp hu_min _ hu_sph
        have hscale : weightedNormSq R⁻¹ (‖v‖⁻¹ • v) = ‖v‖⁻¹ ^ 2 * weightedNormSq R⁻¹ v := by
          rw [weightedNormSq_eq_inner, weightedNormSq_eq_inner, map_smul,
            real_inner_smul_left, real_inner_smul_right]
          ring
        rw [hscale] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖v‖)
        have h1 : ‖v‖ ^ 2 * (‖v‖⁻¹ ^ 2 * weightedNormSq R⁻¹ v) = weightedNormSq R⁻¹ v := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hnorm_pos.ne', one_pow, one_mul]
        rw [h1, mul_comm] at hmul
        exact hmul
    have hK_vec_tendsto (w : EuclideanSpace ℝ ι) :
        Tendsto (fun k : ℕ ↦ (repeatedObsCov K₀ (1 : Matrix ι ι ℝ) R k).toEuclideanLin w)
          atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        ((tendsto_const_nhds (x := ‖w‖ / c)).div_atTop tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop 1] with k hk
      set A_k := K₀⁻¹ + (k : ℝ) • R⁻¹
      have hAk_pd : A_k.PosDef := by
        simpa using (repeated_obs_precision_and_mean m₀ (1 : Matrix ι ι ℝ) hK₀ hR y k).1
      set v := (repeatedObsCov K₀ (1 : Matrix ι ι ℝ) R k).toEuclideanLin w
      have hAv : A_k.toEuclideanLin v = w := by
        dsimp only [v]
        rw [hcov_id k, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
          Matrix.mul_nonsing_inv A_k ((Matrix.isUnit_iff_isUnit_det A_k).mp hAk_pd.isUnit),
          Matrix.toLpLin_one, LinearMap.id_apply]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hcoerc : (k : ℝ) * c * ‖v‖ ^ 2 ≤ ‖v‖ * ‖w‖ := by
        have h0 : 0 ≤ weightedNormSq K₀⁻¹ v := weightedNormSq_nonneg hK₀.inv.posSemidef v
        have hR_v := hc_le v
        have hsplit : weightedNormSq A_k v =
            weightedNormSq K₀⁻¹ v + (k : ℝ) * weightedNormSq R⁻¹ v := by
          simp only [weightedNormSq_eq_inner, A_k, map_add Matrix.toEuclideanLin,
            LinearMap.add_apply, map_smul Matrix.toEuclideanLin, LinearMap.smul_apply,
            inner_add_right, real_inner_smul_right]
        calc
          (k : ℝ) * c * ‖v‖ ^ 2 ≤ weightedNormSq K₀⁻¹ v + (k : ℝ) * (c * ‖v‖ ^ 2) := by linarith
          _ ≤ weightedNormSq K₀⁻¹ v + (k : ℝ) * weightedNormSq R⁻¹ v :=
            add_le_add_right (mul_le_mul_of_nonneg_left hR_v hk_pos.le) _
          _ = ⟪v, w⟫_ℝ := by rw [← hsplit, weightedNormSq_eq_inner, hAv]
          _ ≤ ‖v‖ * ‖w‖ := real_inner_le_norm v w
      by_cases hv0 : ‖v‖ = 0
      · rw [hv0]
        positivity
      · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
        have hkc_pos : 0 < (k : ℝ) * c := mul_pos hk_pos hc_pos
        have hle1 : (k : ℝ) * c * ‖v‖ ≤ ‖w‖ := by
          nlinarith
        rw [div_div, mul_comm c (k : ℝ), le_div_iff₀ hkc_pos]
        linarith
    have hcov_tendsto :
        Tendsto (fun k : ℕ ↦ repeatedObsCov K₀ (1 : Matrix ι ι ℝ) R k) atTop (𝓝 0) := by
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      have hcol := hK_vec_tendsto (EuclideanSpace.single j 1)
      have hcoord : Tendsto
          (fun k : ℕ ↦ ((repeatedObsCov K₀ (1 : Matrix ι ι ℝ) R k).toEuclideanLin
            (EuclideanSpace.single j 1)) i) atTop (𝓝 0) :=
        ((EuclideanSpace.proj i).continuous.tendsto 0).comp hcol
      refine hcoord.congr fun k ↦ ?_
      change ((repeatedObsCov K₀ (1 : Matrix ι ι ℝ) R k) *ᵥ
        (EuclideanSpace.single j (1 : ℝ)).ofLp) i =
        repeatedObsCov K₀ (1 : Matrix ι ι ℝ) R k i j
      simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
    have hmean_tendsto :
        Tendsto (fun k : ℕ ↦ repeatedObsMean m₀ K₀ (1 : Matrix ι ι ℝ) R y k) atTop (𝓝 y) := by
      have hdiff_eq (k : ℕ) :
          repeatedObsMean m₀ K₀ (1 : Matrix ι ι ℝ) R y k - y =
            (repeatedObsCov K₀ (1 : Matrix ι ι ℝ) R k).toEuclideanLin
              (K₀⁻¹.toEuclideanLin (m₀ - y)) := by
        obtain ⟨hAk_pd, _, hKk_eq, hmk_eq⟩ :=
          repeated_obs_precision_and_mean m₀ (1 : Matrix ι ι ℝ) hK₀ hR y k
        set A_k := K₀⁻¹ + (k : ℝ) • R⁻¹
        have hKkA : (repeatedObsCov K₀ (1 : Matrix ι ι ℝ) R k).toEuclideanLin
            (A_k.toEuclideanLin y) = y := by
          rw [hcov_id k, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
          have hdet : IsUnit A_k.det := (Matrix.isUnit_iff_isUnit_det A_k).mp
            (by simpa [A_k] using hAk_pd.isUnit)
          rw [Matrix.nonsing_inv_mul A_k hdet, Matrix.toLpLin_one, LinearMap.id_apply]
        calc
          repeatedObsMean m₀ K₀ (1 : Matrix ι ι ℝ) R y k - y
              = (repeatedObsCov K₀ (1 : Matrix ι ι ℝ) R k).toEuclideanLin
                  (K₀⁻¹.toEuclideanLin m₀ + (k : ℝ) • R⁻¹.toEuclideanLin y) -
                (repeatedObsCov K₀ (1 : Matrix ι ι ℝ) R k).toEuclideanLin
                  (A_k.toEuclideanLin y) := by
                rw [hmk_eq, hKkA]
                simp
          _ = (repeatedObsCov K₀ (1 : Matrix ι ι ℝ) R k).toEuclideanLin
                (K₀⁻¹.toEuclideanLin (m₀ - y)) := by
                rw [← map_sub]
                congr 1
                simp only [A_k, map_add Matrix.toEuclideanLin, LinearMap.add_apply,
                  map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, map_sub]
                abel
      have ht0 := hK_vec_tendsto (K₀⁻¹.toEuclideanLin (m₀ - y))
      simp_rw [← hdiff_eq] at ht0
      simpa using ht0.add_const y
    exact ⟨hcov_id, hcov_tendsto, hmean_tendsto⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne_ι
    refine ⟨hcov_id, ?_, ?_⟩
    · convert tendsto_const_nhds (x := (0 : Matrix ι ι ℝ)) with k
      ext i
      exact IsEmpty.elim inferInstance i
    · convert tendsto_const_nhds (x := y) with k
      ext i
      exact IsEmpty.elim inferInstance i

/-- **Remark — Repeated Reuse Strictly Shrinks Posterior Covariance**:
on any nonempty state space, for `K₀ ≻ 0`, `R ≻ 0`, and `k ≥ 2`, `K_k ≠ K_1` under `H = I`. -/
theorem repeated_obs_ne_single_bayesian_update [Nonempty ι] {K₀ R : Matrix ι ι ℝ}
    (hK₀ : K₀.PosDef) (hR : R.PosDef) {k : ℕ} (hk : 2 ≤ k) :
    repeatedObsCov K₀ (1 : Matrix ι ι ℝ) R k ≠ repeatedObsCov K₀ (1 : Matrix ι ι ℝ) R 1 := by
  intro heq
  let m₀ : EuclideanSpace ℝ ι := 0
  obtain ⟨hPk, _, hKk, _⟩ := repeated_obs_precision_and_mean m₀ (1 : Matrix ι ι ℝ) hK₀ hR 0 k
  obtain ⟨hP1, _, hK1, _⟩ := repeated_obs_precision_and_mean m₀ (1 : Matrix ι ι ℝ) hK₀ hR 0 1
  rw [hKk, hK1] at heq
  have hinv := congrArg Inv.inv heq
  rw [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPk.isUnit),
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP1.isUnit)] at hinv
  simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Nat.cast_one, one_smul] at hinv
  have hdiff : ((k : ℝ) - 1) • R⁻¹ = 0 := by
    calc
      ((k : ℝ) - 1) • R⁻¹ = (K₀⁻¹ + (k : ℝ) • R⁻¹) - (K₀⁻¹ + R⁻¹) := by
        rw [sub_smul, one_smul]
        abel
      _ = 0 := by rw [hinv, sub_self]
  have hk_ne : (k : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    linarith
  have hR0 : R⁻¹ = 0 := (smul_eq_zero.mp hdiff).resolve_left hk_ne
  let i₀ : ι := Classical.choice ‹Nonempty ι›
  have hpos := weightedNormSq_pos hR.inv (v := EuclideanSpace.single i₀ 1)
    (by
      intro h0
      have h1 : (EuclideanSpace.single i₀ (1 : ℝ)) i₀ = 0 := congrArg (fun v ↦ v i₀) h0
      simp only [PiLp.single_eq_same, one_ne_zero] at h1)
  rw [hR0] at hpos
  simp only [weightedNormSq_zero_matrix, lt_self_iff_false] at hpos

end RepeatedObservationCollapse

end Papers.arxiv_2602_13871
