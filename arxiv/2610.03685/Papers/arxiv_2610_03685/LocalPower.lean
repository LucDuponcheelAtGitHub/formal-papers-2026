module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvio C. Patricio, "Boundary inference for
   the Makeham term in mortality models", arXiv:2610.03685 (v2),
   https://arxiv.org/abs/2610.03685v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03685.MainTheorem
public import PaperLib.Statistics.Asymptotic.LocalAsymptoticNormality
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.Contiguity.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Local Asymptotic Normality, Local Power, Detection Threshold, and Conventional Cutoff

Formalization of the local asymptotic normality (LAN) embedding, mutual contiguity of contiguous
Poisson mortality experiments, Le Cam's third lemma for the efficient score `W_n` and likelihood
ratio statistic `T`, local power `Φ(u √j_eff - z_{1-α})`, detection threshold
`κ_min = (z_{1-α} + z_π) / √(n j_eff)`, and strict power and null-size loss from using the
conventional `χ²_{1, 1-α} = z_{1-α/2}^2` cutoff.

## Main declarations

* `Papers.arxiv_2610_03685.poissonExperimentVec`,
  `Papers.arxiv_2610_03685.poissonLogLikRatio`,
  `Papers.arxiv_2610_03685.poissonExperiment_hasLAN`: LAN formulation of the Poisson Makeham
  experiment family at `(0, θ_0)` with rate `√n`, central score `normScore M`, and Fisher
  information matrix `fisherInfoMatrix M`.
* `Papers.arxiv_2610_03685.poissonExperiment_isMutuallyContiguous_local`,
  `Papers.arxiv_2610_03685.poissonExperiment_isMutuallyContiguous_kappa`: mutual contiguity
  under local `n^{-1/2}` perturbations.
* `Papers.arxiv_2610_03685.efficientScore_tendstoInDistribution_local`,
  `Papers.arxiv_2610_03685.lrtStat_tendstoInDistribution_local`: Le Cam third-lemma limits
  `W_n →_d N(u j_eff, j_eff)` and `T →_d [Z + u √j_eff]_+^2` under `κ_n = u / √n`.
* `Papers.arxiv_2610_03685.lrtStat_local_power_tendsto`,
  `Papers.arxiv_2610_03685.detectionThreshold`,
  `Papers.arxiv_2610_03685.lrtStat_detectionThreshold_power_tendsto`: local power formula
  `Φ(u √j_eff - z_{1-α})` and target-power convergence at `κ_min`.
* `Papers.arxiv_2610_03685.lrtStat_conventional_null_size_tendsto`,
  `Papers.arxiv_2610_03685.lrtStat_conventional_local_power_tendsto`,
  `Papers.arxiv_2610_03685.conventional_local_power_lt_boundary`: conservative null size `α / 2`
  and strict local power loss under the conventional `χ²_{1, 1-α}` cutoff.

## Source correspondence

* Section 1, Section 2.6, and Appendix B.3 in
  `main.tex` (`arXiv:2610.03685v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_03685

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Local Asymptotic Normality and Mutual Contiguity -/

section LocalContiguity

variable {m p : ℕ}

/-- Vectorized Poisson Makeham experiment indexed by the joint parameter displacement
`w = (κ, θ - θ_0)^⊤ ∈ ℝ^{p+1}` around `(0, θ_0)`. -/
def poissonExperimentVec (M : MakehamModel m p) (n : ℕ)
    (w : EuclideanSpace ℝ (Fin (p + 1))) : Measure (Fin m → ℕ) :=
  poissonExperiment M n (w 0) (M.theta0 + tailVec w)

theorem poissonExperimentVec_def (M : MakehamModel m p) (n : ℕ)
    (w : EuclideanSpace ℝ (Fin (p + 1))) :
    poissonExperimentVec M n w = poissonExperiment M n (w 0) (M.theta0 + tailVec w) := by
  rfl

/-- Every vectorized Poisson Makeham experiment is a probability measure. -/
instance instIsProbabilityMeasurePoissonExperimentVec (M : MakehamModel m p) (n : ℕ)
    (w : EuclideanSpace ℝ (Fin (p + 1))) :
    IsProbabilityMeasure (poissonExperimentVec M n w) := by
  rw [poissonExperimentVec_def]
  infer_instance

/-- Local log-likelihood ratio `ℓ_n(w_0 / √n, θ_0 + w_θ / √n) - ℓ_n(0, θ_0)` at displacement
`w ∈ ℝ^{p+1}`. -/
def poissonLogLikRatio (M : MakehamModel m p) (n : ℕ)
    (w : EuclideanSpace ℝ (Fin (p + 1))) (d : Fin m → ℕ) : ℝ :=
  logLik M n (w 0 / Real.sqrt (n : ℝ)) (M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • tailVec w) d -
    logLik M n 0 M.theta0 d

theorem poissonLogLikRatio_def (M : MakehamModel m p) (n : ℕ)
    (w : EuclideanSpace ℝ (Fin (p + 1))) (d : Fin m → ℕ) :
    poissonLogLikRatio M n w d =
      logLik M n (w 0 / Real.sqrt (n : ℝ)) (M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • tailVec w) d -
        logLik M n 0 M.theta0 d := by
  rfl

private lemma poissonExperimentVec_zero (M : MakehamModel m p) (n : ℕ) :
    poissonExperimentVec M n 0 = poissonExperiment M n 0 M.theta0 := by
  rw [poissonExperimentVec_def]
  have htail : tailVec (0 : EuclideanSpace ℝ (Fin (p + 1))) = 0 := by ext j; simp
  simp [htail]

private lemma poissonExperimentVec_add_inv_sqrt_smul (M : MakehamModel m p) (n : ℕ)
    (w : EuclideanSpace ℝ (Fin (p + 1))) :
    poissonExperimentVec M n (0 + (Real.sqrt (n : ℝ))⁻¹ • w) =
      poissonExperiment M n (w 0 / Real.sqrt (n : ℝ))
        (M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • tailVec w) := by
  rw [poissonExperimentVec_def, zero_add]
  have h0 : ((Real.sqrt (n : ℝ))⁻¹ • w) 0 = w 0 / Real.sqrt (n : ℝ) := by
    simp [smul_eq_mul, div_eq_inv_mul]
  have htail : tailVec ((Real.sqrt (n : ℝ))⁻¹ • w) = (Real.sqrt (n : ℝ))⁻¹ • tailVec w := by
    ext j; simp
  rw [h0, htail]

private lemma eventually_totalHazard_pos_local (M : MakehamModel m p)
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0)
    (hcont : ∃ U ∈ 𝓝 M.theta0, ∀ i : Fin m, ContDiffOn ℝ 3 (M.h i) U)
    (w : EuclideanSpace ℝ (Fin (p + 1))) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧
      ∀ i : Fin m, 0 < totalHazard M (w 0 / Real.sqrt (n : ℝ))
        (M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • tailVec w) i := by
  obtain ⟨r₀, _, _, _, hr₀_pos, _, _, _, hμ_pos, _⟩ :=
    exists_local_taylor_bounds M hh_pos hcont
  have hsqrt_tend : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_tend : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹ * ‖w‖) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hsqrt_tend).mul_const ‖w‖
  filter_upwards [eventually_ge_atTop 1, hinv_tend.eventually (gt_mem_nhds hr₀_pos)] with n hn hlt
  refine ⟨hn, fun i ↦ ?_⟩
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let v : EuclideanSpace ℝ (Fin (p + 1)) := (Real.sqrt (n : ℝ))⁻¹ • w
  have hv_norm : ‖v‖ ≤ r₀ := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
    exact hlt.le
  have hv0 : v 0 = w 0 / Real.sqrt (n : ℝ) := by simp [v, smul_eq_mul, div_eq_inv_mul]
  have hvtail : tailVec v = (Real.sqrt (n : ℝ))⁻¹ • tailVec w := by ext j; simp [v]
  simpa only [hv0, hvtail] using hμ_pos i v hv_norm

/-- **Local asymptotic normality (`HasLAN`)** of the Poisson Makeham experiment family at
`(0, θ_0)` with scaling rate `√n`, normalized score `normScore M`, log-likelihood ratio
`poissonLogLikRatio M`, and Fisher information matrix `fisherInfoMatrix M`. -/
theorem poissonExperiment_hasLAN (M : MakehamModel m p)
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0)
    (hcont : ∃ U ∈ 𝓝 M.theta0, ∀ i : Fin m, ContDiffOn ℝ 3 (M.h i) U) :
    HasLAN atTop (poissonExperimentVec M) 0 (fun n : ℕ ↦ Real.sqrt (n : ℝ))
      (normScore M) (poissonLogLikRatio M) (fisherInfoMatrix M) := by
  rw [hasLAN_iff]
  refine ⟨fisherInfoMatrix_posSemidef M hh_pos, ?_, ?_, ?_,
    fun _ _ ↦ Measurable.of_discrete.aemeasurable,
    fun _ _ ↦ Measurable.of_discrete.aemeasurable, ?_, ?_, ?_⟩
  · exact (eventually_ge_atTop 1).mono fun n hn ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  · exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  · simpa only [poissonExperimentVec_zero] using normScore_tendstoInDistribution M hh_pos
  · intro h
    filter_upwards [eventually_totalHazard_pos_local M hh_pos hcont h] with n ⟨hn, hμ⟩
    rw [poissonExperimentVec_add_inv_sqrt_smul, poissonExperimentVec_zero]
    exact poissonExperiment_ac M hn hh_pos hμ
  · intro h
    filter_upwards [eventually_totalHazard_pos_local M hh_pos hcont h] with n ⟨hn, hμ⟩
    rw [poissonExperimentVec_add_inv_sqrt_smul, poissonExperimentVec_zero]
    simpa only [poissonLogLikRatio_def] using
      poissonExperiment_rnDeriv_eq_exp_logLik_sub M hn hh_pos hμ
  · intro h ε hε
    have hunif := tendsto_uniform_lan_remainder M hh_pos hcont (show 0 < ‖h‖ + 1 by positivity) hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hunif
    rw [poissonExperimentVec_zero]
    refine measureReal_mono fun d hd ↦ ?_
    simp only [Set.mem_ofPred_eq] at hd ⊢
    refine ⟨h, by linarith, ?_⟩
    simpa only [poissonLogLikRatio_def, lanQuad_def, Matrix.toEuclideanCLM_apply] using hd

/-- Mutual contiguity of any local `n^{-1/2}` perturbation
`poissonExperiment M n (w_0 / √n) (θ_0 + w_θ / √n)` and the null experiment
`poissonExperiment M n 0 θ_0`. -/
theorem poissonExperiment_isMutuallyContiguous_local (M : MakehamModel m p)
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0)
    (hcont : ∃ U ∈ 𝓝 M.theta0, ∀ i : Fin m, ContDiffOn ℝ 3 (M.h i) U)
    (w : EuclideanSpace ℝ (Fin (p + 1))) :
    IsMutuallyContiguous atTop
      (fun n : ℕ ↦ poissonExperiment M n (w 0 / Real.sqrt (n : ℝ))
        (M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • tailVec w))
      (fun n : ℕ ↦ poissonExperiment M n 0 M.theta0) := by
  have hmc := ((poissonExperiment_hasLAN M hh_pos hcont).isMutuallyContiguous_base w).symm
  simpa only [poissonExperimentVec_add_inv_sqrt_smul, poissonExperimentVec_zero] using hmc

/-- Mutual contiguity of the one-parameter local Makeham alternative
`poissonExperiment M n (u / √n) θ_0` and the null experiment `poissonExperiment M n 0 θ_0`. -/
theorem poissonExperiment_isMutuallyContiguous_kappa (M : MakehamModel m p)
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0)
    (hcont : ∃ U ∈ 𝓝 M.theta0, ∀ i : Fin m, ContDiffOn ℝ 3 (M.h i) U) (u : ℝ) :
    IsMutuallyContiguous atTop
      (fun n : ℕ ↦ poissonExperiment M n (u / Real.sqrt (n : ℝ)) M.theta0)
      (fun n : ℕ ↦ poissonExperiment M n 0 M.theta0) := by
  simpa only [consVec_zero, tailVec_consVec, smul_zero, add_zero] using
    poissonExperiment_isMutuallyContiguous_local M hh_pos hcont (consVec u 0)

end LocalContiguity

/-! ### 2. Shifted Efficient Score and LRT Distribution Under Local Alternatives -/

section LocalDistributions

variable {m p : ℕ}

private lemma inner_fisherInfoMatrix_symm (M : MakehamModel m p)
    (a b : EuclideanSpace ℝ (Fin (p + 1))) :
    ⟪a, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) b⟫ =
      ⟪b, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) a⟫ := by
  simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show fisherInfoMatrix M k j = fisherInfoMatrix M j k from
    congrFun (congrFun (fisherInfoMatrix_isSymm M).eq j) k]
  ring

private lemma inner_fisherInfoMatrix_consVec_zero_efficientScoreDir (M : MakehamModel m p)
    (u : ℝ) :
    ⟪efficientScoreDir M, (fisherInfoMatrix M).toEuclideanLin (consVec u 0)⟫ =
      u * efficientInfo M := by
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), inner_fisherInfoMatrix_symm]
  have hinner : ⟪consVec u 0,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) (efficientScoreDir M)⟫ =
      u * (Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) (efficientScoreDir M)) 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      consVec_zero, consVec_succ, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
      mul_comm u]
  rw [hinner, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_succ, efficientScoreDir_def]
  simp only [consVec_zero, mul_one, consVec_succ, PiLp.neg_apply]
  have hrow0 : ∀ j : Fin p, fisherInfoMatrix M 0 j.succ = infoThetaKappa M j := fun j ↦ by
    rw [infoThetaKappa_apply]
    exact congrFun (congrFun (fisherInfoMatrix_isSymm M).eq j.succ) 0
  simp_rw [hrow0, mul_neg, Finset.sum_neg_distrib, ← infoKappaKappa_def M]
  rw [efficientInfo_def]
  have hdot : ∑ j : Fin p, infoThetaKappa M j *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹ (infoThetaKappa M)) j =
      ⟪infoThetaKappa M,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹ (infoThetaKappa M)⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [← sub_eq_add_neg, hdot]

private lemma inner_fisherInfoMatrix_efficientScoreDir (M : MakehamModel m p)
    (hI : (fisherInfoMatrix M).PosDef) :
    ⟪efficientScoreDir M, (fisherInfoMatrix M).toEuclideanLin (efficientScoreDir M)⟫ =
      efficientInfo M := by
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), efficientScoreDir_def,
    fisherInfoMatrix_quadraticForm_block]
  have hIθ := infoThetaTheta_posDef M hI
  have hwls := wlsProjectionObj_eq_quadratic M
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹ (infoThetaKappa M))
  have hmin := wlsProjectionObj_eq_efficientInfo_add M hIθ
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹ (infoThetaKappa M))
  simp only [sub_self, map_zero, inner_zero_left, add_zero] at hmin
  rw [inner_neg_right, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  linarith [hwls, hmin]

/-- **Le Cam's third lemma for the efficient score**: under `κ_n = u / √n`, the normalized
efficient score `W_n` converges in distribution to `N(u j_eff, j_eff)`. -/
theorem efficientScore_tendstoInDistribution_local (M : MakehamModel m p)
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0)
    (hcont : ∃ U ∈ 𝓝 M.theta0, ∀ i : Fin m, ContDiffOn ℝ 3 (M.h i) U)
    (hI : (fisherInfoMatrix M).PosDef) (u : ℝ) :
    TendstoInDistribution (efficientScore M) atTop (id : ℝ → ℝ)
      (fun n : ℕ ↦ poissonExperiment M n (u / Real.sqrt (n : ℝ)) M.theta0)
      (gaussianReal (u * efficientInfo M)
        (NNReal.mk (efficientInfo M) (efficientInfo_pos M hI).le)) := by
  have hLAN := poissonExperiment_hasLAN M hh_pos hcont
  have hI_psd := fisherInfoMatrix_posSemidef M hh_pos
  have hshift := (hLAN.tendstoInDistribution_score_shift (consVec u 0)).continuous_comp
    (g := fun v : EuclideanSpace ℝ (Fin (p + 1)) ↦ ⟪efficientScoreDir M, v⟫)
    (continuous_const.inner continuous_id)
  let jNN : ℝ≥0 := NNReal.mk (efficientInfo M) (efficientInfo_pos M hI).le
  have hmap : (multivariateGaussian ((fisherInfoMatrix M).toEuclideanLin (consVec u 0))
        (fisherInfoMatrix M)).map
        ((fun v : EuclideanSpace ℝ (Fin (p + 1)) ↦ ⟪efficientScoreDir M, v⟫) ∘ id) =
      (gaussianReal (u * efficientInfo M) jNN).map id := by
    rw [Function.comp_id, Measure.map_id,
      map_inner_multivariateGaussian _ (efficientScoreDir M) hI_psd,
      inner_fisherInfoMatrix_consVec_zero_efficientScoreDir,
      inner_fisherInfoMatrix_efficientScoreDir M hI]
    congr 1
    exact NNReal.coe_injective (Real.coe_toNNReal _ (efficientInfo_pos M hI).le)
  have hfun (n : ℕ) :
      (poissonExperiment M n (u / Real.sqrt (n : ℝ)) M.theta0).map (efficientScore M n) =
      (poissonExperimentVec M n (0 + (Real.sqrt (n : ℝ))⁻¹ • consVec u 0)).map
        ((fun v : EuclideanSpace ℝ (Fin (p + 1)) ↦ ⟪efficientScoreDir M, v⟫) ∘
          normScore M n) := by
    rw [poissonExperimentVec_add_inv_sqrt_smul, consVec_zero, tailVec_consVec, smul_zero,
      add_zero]
    congr 1
    ext d
    simp only [Function.comp_apply]
    rw [efficientScore_eq_inner, real_inner_comm]
  have hpm_lhs :
      (fun n : ℕ ↦ (⟨(poissonExperiment M n (u / Real.sqrt (n : ℝ)) M.theta0).map
        (efficientScore M n), inferInstance⟩ : ProbabilityMeasure ℝ)) =
      fun n : ℕ ↦ ⟨(poissonExperimentVec M n (0 + (Real.sqrt (n : ℝ))⁻¹ • consVec u 0)).map
        ((fun v : EuclideanSpace ℝ (Fin (p + 1)) ↦ ⟪efficientScoreDir M, v⟫) ∘ normScore M n),
        inferInstance⟩ := by
    ext n s
    exact congrFun (congrArg (fun μ : Measure ℝ ↦ (μ : Set ℝ → ℝ≥0∞)) (hfun n)) s
  have hpm_rhs :
      (⟨(multivariateGaussian ((fisherInfoMatrix M).toEuclideanLin (consVec u 0))
        (fisherInfoMatrix M)).map
        ((fun v : EuclideanSpace ℝ (Fin (p + 1)) ↦ ⟪efficientScoreDir M, v⟫) ∘ id),
        inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal (u * efficientInfo M) jNN).map id, inferInstance⟩ := by
    ext s
    exact congrFun (congrArg (fun μ : Measure ℝ ↦ (μ : Set ℝ → ℝ≥0∞)) hmap) s
  have htend : Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦ ⟨(poissonExperimentVec M n (0 + (Real.sqrt (n : ℝ))⁻¹ • consVec u 0)).map
        ((fun v : EuclideanSpace ℝ (Fin (p + 1)) ↦ ⟪efficientScoreDir M, v⟫) ∘ normScore M n),
        inferInstance⟩)
      atTop (𝓝 ⟨(multivariateGaussian ((fisherInfoMatrix M).toEuclideanLin (consVec u 0))
        (fisherInfoMatrix M)).map
        ((fun v : EuclideanSpace ℝ (Fin (p + 1)) ↦ ⟪efficientScoreDir M, v⟫) ∘ id),
        inferInstance⟩) := hshift.tendsto
  rw [← hpm_lhs, hpm_rhs] at htend
  exact ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, aemeasurable_id, htend⟩

/-- **Local asymptotic distribution of the Makeham LRT statistic**: under local alternatives
`κ_n = u / √n`, `T →_d [Z + u √j_eff]_+^2` for `Z ~ N(0, 1)`. -/
theorem lrtStat_tendstoInDistribution_local (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) (u : ℝ) :
    TendstoInDistribution
      (fun n d ↦ lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d)
      atTop (fun z : ℝ ↦ (max (z + u * Real.sqrt (efficientInfo M)) 0) ^ 2)
      (fun n : ℕ ↦ poissonExperiment M n (u / Real.sqrt (n : ℝ)) M.theta0)
      (gaussianReal 0 1) := by
  have hh_pos := hA.h_theta0_pos
  have hcont := hA.h_contDiff
  have hI := hA.fisherInfo_posDef
  have hj := efficientInfo_pos M hI
  let jNN : ℝ≥0 := NNReal.mk (efficientInfo M) hj.le
  let g : ℝ → ℝ := fun w ↦ (max w 0) ^ 2 / efficientInfo M
  have hcomp := (efficientScore_tendstoInDistribution_local M hh_pos hcont hI u).continuous_comp
    (by fun_prop : Continuous g)
  have hmap : (gaussianReal (u * efficientInfo M) jNN).map (g ∘ id) =
      (gaussianReal 0 1).map (fun z : ℝ ↦ (max (z + u * Real.sqrt (efficientInfo M)) 0) ^ 2) := by
    have hmul : (gaussianReal 0 1).map (fun z : ℝ ↦ Real.sqrt (efficientInfo M) * z) =
        gaussianReal 0 jNN := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      exact congrArg (gaussianReal 0) (NNReal.coe_injective (Real.sq_sqrt hj.le))
    have hshift : (gaussianReal 0 1).map
        (fun z : ℝ ↦ Real.sqrt (efficientInfo M) * z + u * efficientInfo M) =
        gaussianReal (u * efficientInfo M) jNN := by
      rw [show (fun z : ℝ ↦ Real.sqrt (efficientInfo M) * z + u * efficientInfo M) =
          (fun y : ℝ ↦ y + u * efficientInfo M) ∘
            (fun z : ℝ ↦ Real.sqrt (efficientInfo M) * z) by rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop), hmul, gaussianReal_map_add_const, zero_add]
    rw [← hshift, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext z
    simp only [Function.comp_apply, g, id_eq]
    have hfac : Real.sqrt (efficientInfo M) * z + u * efficientInfo M =
        Real.sqrt (efficientInfo M) * (z + u * Real.sqrt (efficientInfo M)) := by
      calc Real.sqrt (efficientInfo M) * z + u * efficientInfo M
          = Real.sqrt (efficientInfo M) * z +
              u * (Real.sqrt (efficientInfo M) * Real.sqrt (efficientInfo M)) := by
            rw [Real.mul_self_sqrt hj.le]
        _ = Real.sqrt (efficientInfo M) * (z + u * Real.sqrt (efficientInfo M)) := by ring
    rw [hfac, ← mul_zero (Real.sqrt (efficientInfo M)),
      ← mul_max_of_nonneg (z + u * Real.sqrt (efficientInfo M)) 0 (Real.sqrt_nonneg _),
      mul_zero, mul_pow, Real.sq_sqrt hj.le]
    field_simp [hj.ne']
  have hc := (poissonExperiment_isMutuallyContiguous_kappa M hh_pos hcont u).2
  refine tendstoInDistribution_of_tendsto_measure_dist_ge
    ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, by fun_prop, ?_⟩
    (fun _ ↦ Measurable.of_discrete.aemeasurable) fun ε hε ↦ hc.tendsto_measureReal_dist_ge
      (fun _ ↦ MeasurableSet.of_discrete)
      (by simpa only [Real.dist_eq] using lrtStat_sub_boundaryQuadMax_tendstoInMeasure M hA hε)
  rw [show (fun n ↦ (⟨(poissonExperiment M n (u / Real.sqrt (n : ℝ)) M.theta0).map
        (boundaryQuadMax M n), inferInstance⟩ : ProbabilityMeasure ℝ)) =
      fun n ↦ ⟨(poissonExperiment M n (u / Real.sqrt (n : ℝ)) M.theta0).map
        (g ∘ efficientScore M n), inferInstance⟩ from funext fun n ↦
      ProbabilityMeasure.toMeasure_injective
        (congrArg ((poissonExperiment M n (u / Real.sqrt (n : ℝ)) M.theta0).map)
          (funext fun d ↦ boundaryQuadMax_def M n d)),
    show (⟨(gaussianReal 0 1).map
        (fun z : ℝ ↦ (max (z + u * Real.sqrt (efficientInfo M)) 0) ^ 2),
        inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal (u * efficientInfo M) jNN).map (g ∘ id), inferInstance⟩ from
      ProbabilityMeasure.toMeasure_injective hmap.symm]
  exact hcomp.tendsto

end LocalDistributions

/-! ### 3. Local Power, Detection Threshold, and Conventional Cutoff Comparison -/

section PowerAndCutoff

variable {m p : ℕ}

private lemma lrtStat_local_tail_tendsto (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) (u : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n (u / Real.sqrt (n : ℝ)) M.theta0).real
      {d : Fin m → ℕ | b ^ 2 < lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d})
      atTop (𝓝 (cdf (gaussianReal 0 1) (u * Real.sqrt (efficientInfo M) - b))) := by
  let δ := u * Real.sqrt (efficientInfo M)
  let f : ℝ → ℝ := fun z ↦ (max (z + δ) 0) ^ 2
  let μ_lim : Measure ℝ := (gaussianReal 0 1).map f
  have hf_meas : Measurable f :=
    (((continuous_id.add continuous_const).max continuous_const).pow 2).measurable
  have _ : IsProbabilityMeasure μ_lim :=
    (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr inferInstance
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hsing : μ_lim {b ^ 2} = 0 := by
    rw [Measure.map_apply hf_meas (measurableSet_singleton (b ^ 2))]
    refine measure_mono_null (t := {b - δ}) (fun z hz ↦ ?_) (measure_singleton _)
    simp only [Set.mem_preimage, Set.mem_singleton_iff, f] at hz ⊢
    have hmax_nonneg : 0 ≤ max (z + δ) 0 := le_max_right _ _
    have hmax_eq : max (z + δ) 0 = b := by nlinarith [sq_eq_sq₀ hmax_nonneg hb.le |>.mp hz]
    have hzδ : z + δ = b := by
      rcases le_or_gt (z + δ) 0 with hle | hgt
      · rw [max_eq_right hle] at hmax_eq; linarith
      · rwa [max_eq_left hgt.le] at hmax_eq
    linarith
  have hlim_val : cdf (gaussianReal 0 1) (δ - b) = 1 - cdf μ_lim (b ^ 2) := by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf,
      map_measureReal_apply hf_meas measurableSet_Ioi]
    have hpre : f ⁻¹' Set.Ioi (b ^ 2) = Set.Ioi (b - δ) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Ioi, f]
      have hsq : b ^ 2 < (max (z + δ) 0) ^ 2 ↔ b < max (z + δ) 0 := by
        constructor <;> intro h
        · nlinarith [le_max_right (z + δ) 0]
        · exact pow_lt_pow_left₀ h hb.le two_ne_zero
      rw [hsq, lt_max_iff]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ absurd h2 hb.not_gt),
        fun h ↦ Or.inl (by linarith)⟩
    rw [hpre, measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero (b - δ)]
    simp
  have htend := (lrtStat_tendstoInDistribution_local M hA u).tendsto
  have hcdf := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt htend
    ((Measure.continuousAt_cdf_iff μ_lim (b ^ 2)).mpr hsing)
  have heq (n : ℕ) : (poissonExperiment M n (u / Real.sqrt (n : ℝ)) M.theta0).real
        {d | b ^ 2 < lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d} =
      1 - cdf ((poissonExperiment M n (u / Real.sqrt (n : ℝ)) M.theta0).map
        (fun d ↦ lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d)) (b ^ 2) := by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.real_def, Measure.real_def,
      Measure.map_apply Measurable.of_discrete measurableSet_Ioi]
    rfl
  rw [funext heq, hlim_val]
  exact tendsto_const_nhds.sub hcdf

/-- **Local asymptotic power**: for `0 < α < 1 / 2` and any local Makeham drift `κ_n = u / √n`,
the boundary-corrected rejection probability converges to `Φ(u √j_eff - z_{1-α})`. -/
theorem lrtStat_local_power_tendsto (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) (u : ℝ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n (u / Real.sqrt (n : ℝ)) M.theta0).real
      {d : Fin m → ℕ | stdNormalUpperQuantile α ^ 2 <
        lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d}) atTop
      (𝓝 (cdf (gaussianReal 0 1) (u * Real.sqrt (efficientInfo M) - stdNormalUpperQuantile α))) :=
  lrtStat_local_tail_tendsto M hA u (stdNormalUpperQuantile_pos hα0 hα1)

/-- Local detection threshold `κ_min = (z_{1-α} + z_π) / √(n j_eff)` at significance level `α`
and target power `targetPower`. -/
def detectionThreshold (j_eff : ℝ) (n : ℕ) (α targetPower : ℝ) : ℝ :=
  (stdNormalUpperQuantile α + stdNormalQuantile targetPower) / Real.sqrt ((n : ℝ) * j_eff)

theorem detectionThreshold_def (j_eff : ℝ) (n : ℕ) (α targetPower : ℝ) :
    detectionThreshold j_eff n α targetPower =
      (stdNormalUpperQuantile α + stdNormalQuantile targetPower) /
        Real.sqrt ((n : ℝ) * j_eff) := by
  rfl

/-- Strict positivity of the standardized shift `z_{1-α} + z_π` for `0 < α < targetPower < 1`.
-/
theorem stdNormalUpperQuantile_add_stdNormalQuantile_pos {α targetPower : ℝ}
    (hα0 : 0 < α) (hαπ : α < targetPower) (hπ1 : targetPower < 1) :
    0 < stdNormalUpperQuantile α + stdNormalQuantile targetPower := by
  rw [stdNormalUpperQuantile_apply, stdNormalQuantile_one_sub hα0 (hαπ.trans hπ1)]
  have hlt := strictMonoOn_stdNormalQuantile ⟨hα0, hαπ.trans hπ1⟩ ⟨hα0.trans hαπ, hπ1⟩ hαπ
  linarith

/-- Strict positivity of the detection threshold `κ_min > 0` for `n ≥ 1`, `j_eff > 0`, and
`0 < α < targetPower < 1`. -/
theorem detectionThreshold_pos {j_eff : ℝ} (hj : 0 < j_eff) {n : ℕ} (hn : 1 ≤ n)
    {α targetPower : ℝ} (hα0 : 0 < α) (hαπ : α < targetPower) (hπ1 : targetPower < 1) :
    0 < detectionThreshold j_eff n α targetPower := by
  rw [detectionThreshold_def]
  exact div_pos (stdNormalUpperQuantile_add_stdNormalQuantile_pos hα0 hαπ hπ1)
    (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hj))

/-- **Target power at the detection threshold**: for `0 < α < 1 / 2` and `α < targetPower < 1`,
under `κ_n = detectionThreshold (efficientInfo M) n α targetPower = u / √n` with `u > 0`, the
boundary-corrected rejection probability converges to `targetPower`. -/
theorem lrtStat_detectionThreshold_power_tendsto (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat)
    {α targetPower : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hαπ : α < targetPower) (hπ1 : targetPower < 1) :
    let u := (stdNormalUpperQuantile α + stdNormalQuantile targetPower) /
      Real.sqrt (efficientInfo M)
    0 < u ∧
      Tendsto (fun n : ℕ ↦ (poissonExperiment M n
          (detectionThreshold (efficientInfo M) n α targetPower) M.theta0).real
        {d : Fin m → ℕ | stdNormalUpperQuantile α ^ 2 <
          lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d})
        atTop (𝓝 targetPower) := by
  have hj := efficientInfo_pos M hA.fisherInfo_posDef
  have hsqrt_pos : 0 < Real.sqrt (efficientInfo M) := Real.sqrt_pos.mpr hj
  let u := (stdNormalUpperQuantile α + stdNormalQuantile targetPower) /
    Real.sqrt (efficientInfo M)
  have hu_pos : 0 < u :=
    div_pos (stdNormalUpperQuantile_add_stdNormalQuantile_pos hα0 hαπ hπ1) hsqrt_pos
  have hκ (n : ℕ) :
      detectionThreshold (efficientInfo M) n α targetPower = u / Real.sqrt (n : ℝ) := by
    rw [detectionThreshold_def, Real.sqrt_mul (Nat.cast_nonneg n), mul_comm, ← div_div]
  have hu_eq : u * Real.sqrt (efficientInfo M) - stdNormalUpperQuantile α =
      stdNormalQuantile targetPower := by
    dsimp only [u]
    rw [div_mul_cancel₀ _ hsqrt_pos.ne']
    ring
  refine ⟨hu_pos, ?_⟩
  simpa only [hκ, hu_eq, cdf_gaussianReal_stdNormalQuantile (hα0.trans hαπ) hπ1] using
    lrtStat_local_power_tendsto M hA u hα0 hα1

/-- Exact `χ²_1` upper-tail calibration `P(χ²_1 > z_{1 - α/2}^2) = α` for `α ∈ (0, 1)`, showing
that `z_{1 - α/2}^2` is the conventional `(1 - α)` quantile of `χ²_1`. -/
theorem chiSquaredMeasure_one_real_Ioi_stdNormalUpperQuantile_half_sq {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    (chiSquaredMeasure 1).real (Set.Ioi (stdNormalUpperQuantile (α / 2) ^ 2)) = α := by
  have hz := stdNormalUpperQuantile_pos (half_pos hα0) (by linarith)
  have h := half_chiSquared_Ioi_eq_gaussianReal_Ioi_sqrt (sq_pos_of_pos hz)
  rw [Real.sqrt_sq hz.le, Measure.measureReal_Ioi_eq_one_sub_cdf (gaussianReal 0 1),
    cdf_gaussianReal_stdNormalUpperQuantile (half_pos hα0) (by linarith)] at h
  linarith

/-- Ordering `z_{1-α} < z_{1 - α/2}` of the boundary and conventional critical roots for
`α ∈ (0, 1 / 2)`. -/
theorem stdNormalUpperQuantile_lt_half {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    stdNormalUpperQuantile α < stdNormalUpperQuantile (α / 2) := by
  rw [stdNormalUpperQuantile_apply, stdNormalUpperQuantile_apply]
  exact strictMonoOn_stdNormalQuantile ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by linarith)

/-- Strict cutoff gap `z_{1-α}^2 < z_{1 - α/2}^2` for `α ∈ (0, 1 / 2)`: every rejection under
the conventional `χ²_{1, 1-α}` cutoff survives the boundary correction. -/
theorem stdNormalUpperQuantile_sq_lt_half_sq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    stdNormalUpperQuantile α ^ 2 < stdNormalUpperQuantile (α / 2) ^ 2 :=
  pow_lt_pow_left₀ (stdNormalUpperQuantile_lt_half hα0 hα1)
    (stdNormalUpperQuantile_pos hα0 hα1).le two_ne_zero

/-- **Conventional cutoff null size**: for `α ∈ (0, 1)`, rejecting when `T > z_{1 - α/2}^2`
(the conventional `χ²_{1, 1-α}` critical value) gives asymptotic null rejection probability
`α / 2`. -/
theorem lrtStat_conventional_null_size_tendsto (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | stdNormalUpperQuantile (α / 2) ^ 2 <
        lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d}) atTop (𝓝 (α / 2)) :=
  lrtStat_rejection_prob_tendsto M hA (half_pos hα0) (by linarith)

/-- **Conventional cutoff local power**: for `α ∈ (0, 1)` and local drift `κ_n = u / √n`, the
conventional `χ²_{1, 1-α} = z_{1 - α/2}^2` cutoff rejects with probability converging to
`Φ(u √j_eff - z_{1 - α/2})`. -/
theorem lrtStat_conventional_local_power_tendsto (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) (u : ℝ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n (u / Real.sqrt (n : ℝ)) M.theta0).real
      {d : Fin m → ℕ | stdNormalUpperQuantile (α / 2) ^ 2 <
        lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d}) atTop
      (𝓝 (cdf (gaussianReal 0 1)
        (u * Real.sqrt (efficientInfo M) - stdNormalUpperQuantile (α / 2)))) :=
  lrtStat_local_tail_tendsto M hA u (stdNormalUpperQuantile_pos (half_pos hα0) (by linarith))

/-- **Strict local power loss under the conventional cutoff**: for every standardized shift
`δ : ℝ` and `α ∈ (0, 1 / 2)`, the limiting local power `Φ(δ - z_{1 - α/2})` of the conventional
`χ²_{1, 1-α}` test is strictly smaller than the boundary-corrected power `Φ(δ - z_{1-α})`. -/
theorem conventional_local_power_lt_boundary (δ : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    cdf (gaussianReal 0 1) (δ - stdNormalUpperQuantile (α / 2)) <
      cdf (gaussianReal 0 1) (δ - stdNormalUpperQuantile α) :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
    (sub_lt_sub_left (stdNormalUpperQuantile_lt_half hα0 hα1) δ)

end PowerAndCutoff

end Papers.arxiv_2610_03685

end
