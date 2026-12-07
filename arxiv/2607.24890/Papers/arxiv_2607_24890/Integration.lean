module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul W. Vos, "A New Look at the Classical
   Estimation Problem", arXiv:2607.24890v1, https://arxiv.org/abs/2607.24890. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24890.AttainmentHeuristicsHilbert
public import Papers.arxiv_2607_24890.BernoulliSampling
public import Papers.arxiv_2607_24890.ExponentialFamily
public import Papers.arxiv_2607_24890.LambdaOptimality
public import Papers.arxiv_2607_24890.OrderKScoreBounds
public import Papers.arxiv_2607_24890.PointwiseRisk
public import Papers.arxiv_2607_24890.ScoreBounds
public import Papers.arxiv_2607_24890.SufficiencyCurvature
public import Papers.arxiv_2607_24890.TwoPointGaussian
public import Papers.arxiv_2607_24890.UnbiasedHilbert

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# End-to-End Integration and Intended-Domain Synthesis

Cross-module synthesis and intended-domain non-vacuity theorems connecting every section of
Paul W. Vos, *A New Look at the Classical Estimation Problem* (`arXiv:2607.24890v2`),
formalized in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2607_24890.binomial_joint_domain_witness`: joint intended-domain synthesis on
  Binomial $(n, \theta)$ sampling ($n \ge 2$, $\theta \in (0, 1)$), simultaneously verifying
  one-parameter exponential-family structure, positive Fisher information, statistical
  sufficiency of $T$, higher-score subspace inclusions $W_\theta^{(k)} \subseteq W_\theta$,
  Rao--Blackwell LMVUE projection, score generalized-estimator optimality, pointwise risk
  impossibility, exact UMVUE attainment for $\theta^2$, unit generalized $\Lambda$-efficiency of
  the sufficient statistic, nonexistence of any unbiased estimator for the odds ratio
  $\theta/(1 - \theta)$, and boundary score confidence intervals at $T = 0$.
- `Papers.arxiv_2607_24890.twoPointGaussian_and_commonHilbert_synthesis`: joint intended-domain
  synthesis on the two-point Gaussian model $N(\theta, 1)^{\otimes n}$ over $\Theta = \{1, 2\}$,
  connecting Bahadur's common space $H = \bigcap_\theta V_\theta$, mutual absolute continuity,
  distinct local MVUEs, the corrected range $(a_1, \infty)$ of $t_1$, and nonexistence of a
  UMVUE.

## Source correspondence

Integrates the results across Sections 2--7 of
`NewLookAtClassicalEstimation.tex`:
`\label{lem:pointwise}`, and `\label{sec:hilbert}`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2607_24890

private lemma binomial_contDiffOn_A (n : ℕ) (k : ℕ) :
    ContDiffOn ℝ k (fun θ : ℝ ↦ (n : ℝ) * Real.log (1 - θ)) (Set.Ioo (0 : ℝ) 1) :=
  (contDiffOn_const (c := (n : ℝ))).mul
    ((contDiffOn_const.sub contDiffOn_id).log fun _ hθ ↦ (sub_pos.mpr hθ.2).ne')

private lemma binomial_contDiffOn_B (k : ℕ) :
    ContDiffOn ℝ k (fun θ : ℝ ↦ Real.log (θ / (1 - θ))) (Set.Ioo (0 : ℝ) 1) := by
  have hdiv : ContDiffOn ℝ k (fun θ : ℝ ↦ θ / (1 - θ)) (Set.Ioo (0 : ℝ) 1) :=
    contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id) fun _ hθ ↦ (sub_pos.mpr hθ.2).ne'
  exact hdiv.log fun _ hθ ↦ (div_pos hθ.1 (sub_pos.mpr hθ.2)).ne'

private lemma hasOrderKScoreRegularity_binomialMeasure {n : ℕ} (hn : 1 ≤ n) :
    HasOrderKScoreRegularity (binomialMeasure n) Measure.count (Set.Ioo (0 : ℝ) 1)
      (expFamilyDensity (fun y : Fin (n + 1) ↦ (n.choose y.1 : ℝ))
        (fun θ ↦ (n : ℝ) * Real.log (1 - θ))
        (fun θ ↦ Real.log (θ / (1 - θ)))
        (fun y : Fin (n + 1) ↦ (y.1 : ℝ))) 2 := by
  let Θ : Set ℝ := Set.Ioo (0 : ℝ) 1
  let P : ℝ → Measure (Fin (n + 1)) := binomialMeasure n
  let C : Fin (n + 1) → ℝ := fun y ↦ (n.choose y.1 : ℝ)
  let A : ℝ → ℝ := fun θ ↦ (n : ℝ) * Real.log (1 - θ)
  let B : ℝ → ℝ := fun θ ↦ Real.log (θ / (1 - θ))
  let T : Fin (n + 1) → ℝ := fun y ↦ (y.1 : ℝ)
  let ℓ := expFamilyDensity C A B T
  have hF := isOneParamExpFamily_binomialMeasure n
  have hF_u := isOneParamExpFamily_iff.mp hF
  have hc2 : ∀ y, ContDiffOn ℝ 2 (fun δ ↦ ℓ δ y) Θ := fun y ↦
    ((contDiffOn_const (c := C y)).mul (Real.contDiff_exp.comp_contDiffOn
      ((binomial_contDiffOn_A n 2).add ((binomial_contDiffOn_B 2).mul
        (contDiffOn_const (c := T y)))))).congr fun δ _ ↦
      expFamilyDensity_apply C A B T δ y
  have hsm : HasSmoothDensityFamily P Measure.count Θ ℓ :=
    ⟨isOpen_Ioo, inferInstance, hF_u.2.2.2.2.2.1, hF_u.2.2.2.2.2.2.1,
      fun _ _ ↦ measurable_of_countable _,
      fun θ _ y ↦ by
        dsimp only [ℓ]
        rw [expFamilyDensity_apply]
        exact mul_pos (hF_u.2.1 y) (Real.exp_pos _),
      fun y ↦ (hc2 y).of_le one_le_two⟩
  refine ⟨hsm, hc2, fun θ hθ ↦ ?_, fun θ hθ ↦ ?_⟩
  · let ε : ℝ := min θ (1 - θ) / 2
    have hθ0 : 0 < θ := hθ.1
    have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ.2
    have hε : 0 < ε := by positivity
    have hball : Metric.closedBall θ ε ⊆ Θ := fun δ hδ ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hδ
      have hε1 : ε ≤ θ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have hε2 : ε ≤ (1 - θ) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      exact ⟨by linarith, by linarith⟩
    have hbd : ∀ (j : ℕ) (_ : j ∈ Finset.Icc 1 2) (y : Fin (n + 1)),
        ∃ K : ℝ, 0 ≤ K ∧ ∀ δ ∈ Metric.closedBall θ ε,
          |iteratedDeriv j (fun u ↦ ℓ u y) δ| ≤ K := by
      intro j hj y
      have hj2 : j ≤ 2 := (Finset.mem_Icc.mp hj).2
      have hcont_within : ContinuousOn (iteratedDerivWithin j (fun u ↦ ℓ u y) Θ) Θ :=
        (hc2 y).continuousOn_iteratedDerivWithin (by exact_mod_cast hj2) isOpen_Ioo.uniqueDiffOn
      have hcont_cb : ContinuousOn (fun δ ↦ |iteratedDeriv j (fun u ↦ ℓ u y) δ|)
          (Metric.closedBall θ ε) := by
        refine ((hcont_within.mono hball).congr fun δ hδ ↦ ?_).abs
        exact (iteratedDerivWithin_of_isOpen isOpen_Ioo (hball hδ)).symm
      obtain ⟨x, _, hx_max⟩ := (isCompact_closedBall θ ε).exists_isMaxOn
        ⟨θ, Metric.mem_closedBall_self hε.le⟩ hcont_cb
      refine ⟨|iteratedDeriv j (fun u ↦ ℓ u y) x|, abs_nonneg _, fun δ hδ ↦ hx_max hδ⟩
    let M : Fin (n + 1) → ℝ := fun y ↦
      (Classical.choose (hbd 1 (Finset.mem_Icc.mpr ⟨le_rfl, one_le_two⟩) y) +
        Classical.choose (hbd 2 (Finset.mem_Icc.mpr ⟨one_le_two, le_rfl⟩) y)) / ℓ θ y
    refine ⟨ε, hε, hball, M, measurable_of_countable _, MemLp.of_discrete, fun j hj δ hδ y ↦ ?_⟩
    have hK1 := Classical.choose_spec (hbd 1 (Finset.mem_Icc.mpr ⟨le_rfl, one_le_two⟩) y)
    have hK2 := Classical.choose_spec (hbd 2 (Finset.mem_Icc.mpr ⟨one_le_two, le_rfl⟩) y)
    have hℓ_pos : 0 < ℓ θ y := hsm.2.2.2.2.2.1 θ hθ y
    have hMy : M y * ℓ θ y =
        Classical.choose (hbd 1 (Finset.mem_Icc.mpr ⟨le_rfl, one_le_two⟩) y) +
          Classical.choose (hbd 2 (Finset.mem_Icc.mpr ⟨one_le_two, le_rfl⟩) y) :=
      div_mul_cancel₀ _ hℓ_pos.ne'
    rw [hMy]
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    have hj_cases : j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl
    · exact (hK1.2 δ hδ).trans (le_add_of_nonneg_right hK2.1)
    · exact (hK2.2 δ hδ).trans (le_add_of_nonneg_left hK1.1)
  · obtain ⟨-, -, hI⟩ := binomialMeasure_mean_variance_fisherInfo hn hθ
    rw [hI]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
    exact div_pos hn_pos (mul_pos hθ.1 h1θ)

/-- Joint intended-domain witness on Binomial $(n, \theta)$ sampling
($n \ge 2$, $\theta \in (0, 1)$) synthesizing exponential-family structure, sufficiency,
higher-score subspace inclusions, Rao--Blackwell LMVUE projection, score optimality, pointwise risk
impossibility, exact UMVUE attainment for $\theta^2$, unit generalized $\Lambda$-efficiency of the
sufficient statistic $T$, nonexistence of any unbiased estimator for the odds ratio
$\theta/(1 - \theta)$, and boundary score inference at $T = 0$. -/
theorem binomial_joint_domain_witness {n : ℕ} (hn : 2 ≤ n) :
    let Θ : Set ℝ := Set.Ioo (0 : ℝ) 1
    let P : ℝ → Measure (Fin (n + 1)) := binomialMeasure n
    let C : Fin (n + 1) → ℝ := fun y ↦ (n.choose y.1 : ℝ)
    let A : ℝ → ℝ := fun θ ↦ (n : ℝ) * Real.log (1 - θ)
    let B : ℝ → ℝ := fun θ ↦ Real.log (θ / (1 - θ))
    let T : Fin (n + 1) → ℝ := fun y ↦ (y.1 : ℝ)
    let ℓ := expFamilyDensity C A B T
    IsOneParamExpFamily Θ P Measure.count C A B T ∧
    (∀ θ ∈ Θ, 0 < (fisherInfo P θ).toReal) ∧
    IsSufficientStatistic P Θ T ∧
    (∀ θ ∈ Θ, ∀ k : ℕ, scoreSpan P θ (higherScoreSeq P ℓ θ) k ≤ likelihoodRatioSpan P Θ θ) ∧
    (∀ θ ∈ Θ,
      ((lmvueProj P Θ θ ((MemLp.of_discrete : MemLp T 2 (P θ)).toLp T) :
          Lp ℝ 2 (P θ)) : Fin (n + 1) → ℝ) =ᵐ[P θ]
        (P θ)[T | MeasurableSpace.comap T inferInstance]) ∧
    (IsGeneralizedEstimator P Θ (fun y θ ↦ higherScore ℓ 1 θ y) ∧
      ∀ θ ∈ Θ, lambdaInfo P (fun y θ ↦ higherScore ℓ 1 θ y) θ = (fisherInfo P θ).toReal ∧
        efficiency P (fun y θ ↦ higherScore ℓ 1 θ y) θ = 1) ∧
    (¬ ∃ tStar, IsBahadurEstimate P Θ tStar ∧
      ∀ t, IsBahadurEstimate P Θ t → ∀ θ ∈ Θ,
        sqErrorRisk P (fun u ↦ u ^ 2) tStar θ ≤ sqErrorRisk P (fun u ↦ u ^ 2) t θ) ∧
    IsUmvue P Θ (fun u ↦ u ^ 2) (binomialThetaSqEst n) ∧
    (∀ θ ∈ Θ, pointEstimatorLambdaEff P T θ = 1) ∧
    unbiasedEstimates P Θ (fun u ↦ u / (1 - u)) = ∅ ∧
    ∀ z : ℝ, 0 < z →
      {ξ ∈ Set.Ioi (0 : ℝ) |
        |standardizedGenEstimator P
          (fun y u ↦ bernoulliPlanScore (fun _ ↦ n) (fun y : Fin (n + 1) ↦ y.1) u y)
          ⟨0, Nat.succ_pos n⟩ (oddsToProb ξ)| ≤ z} =
        Set.Ioc 0 (z ^ 2 / (n : ℝ)) := by
  intro Θ P C A B T ℓ
  have hn1 : 1 ≤ n := by omega
  have hF := isOneParamExpFamily_binomialMeasure n
  have hF_unfold := isOneParamExpFamily_iff.mp hF
  have hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ) := fun θ hθ ↦ hF_unfold.2.2.2.2.2.2.1 θ hθ
  have hac : ∀ θ₀ ∈ Θ, ∀ θ₁ ∈ Θ, P θ₀ ≪ P θ₁ :=
    fun θ₀ hθ₀ θ₁ hθ₁ ↦ hF.absolutelyContinuous hθ₁ hθ₀
  have hnonconst : ∃ θ₀ ∈ Θ, ∃ θ₁ ∈ Θ, (θ₀ ^ 2 : ℝ) ≠ θ₁ ^ 2 := by
    refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, 3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num
  have hreg2 := hasOrderKScoreRegularity_binomialMeasure hn1
  refine ⟨hF, fun θ hθ ↦ hreg2.2.2.2 θ hθ, hF.isSufficientStatistic,
    fun θ hθ k ↦ ?_, fun θ hθ ↦ ?_, score_attains_thm_optimality hreg2,
    sqErrorRisk_no_uniform_optimal hprob hac hnonconst,
    binomialThetaSqEst_isUmvue hn, fun θ hθ ↦ ?_, no_unbiased_oddsRatio_binomial n,
    fun z hz ↦ binomial_odds_standardizedScore_zero_levelSet hn1 hz⟩
  · have hA_cd : ContDiffAt ℝ k A θ :=
      (binomial_contDiffOn_A n k).contDiffAt (isOpen_Ioo.mem_nhds hθ)
    have hB_cd : ContDiffAt ℝ k B θ :=
      (binomial_contDiffOn_B k).contDiffAt (isOpen_Ioo.mem_nhds hθ)
    exact scoreSpan_expFamily_le_likelihoodRatioSpan hF hθ hA_cd hB_cd
  · have : IsProbabilityMeasure (P θ) := hprob θ hθ
    exact lmvueProj_expFamily_ae_eq_condExp hF hθ MemLp.of_discrete
  · obtain ⟨-, hvar, _⟩ := binomialMeasure_mean_variance_fisherInfo hn1 hθ
    have hθ0 : 0 < θ := hθ.1
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
    have hd_sub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) θ :=
      ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    have hd_B : HasDerivAt (fun u : ℝ ↦ Real.log (u / (1 - u)))
        ((θ / (1 - θ))⁻¹ * ((1 * (1 - θ) - θ * (-1)) / (1 - θ) ^ 2)) θ :=
      ((Real.hasDerivAt_log (div_pos hθ0 h1θ).ne').comp θ
        ((hasDerivAt_id θ).div hd_sub h1θ.ne')).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hB_deriv : deriv (fun u : ℝ ↦ Real.log (u / (1 - u))) θ = 1 / (θ * (1 - θ)) := by
      rw [hd_B.deriv]; field_simp [hθ0.ne', h1θ.ne']; ring
    have hB' : deriv (fun u : ℝ ↦ Real.log (u / (1 - u))) θ ≠ 0 := by rw [hB_deriv]; positivity
    exact (hF.fisherInfo_and_attainment hθ (isOpen_Ioo.mem_nhds hθ) hd_B.differentiableAt hB'
      (by rw [hvar]; positivity)).2.2.1

/-- Joint intended-domain synthesis on the two-point Gaussian model $N(\theta, 1)^{\otimes n}$
($n \ge 1$) over $\Theta = \{1, 2\}$, connecting Bahadur's common space
$H = \bigcap_\theta V_\theta$, equivalence-class invariance under mutual absolute continuity,
distinct local MVUEs at $\theta = 1$ and $\theta = 2$, the exact range $(a_1, \infty)$ of $t_1$,
and nonexistence of any UMVUE. -/
theorem twoPointGaussian_and_commonHilbert_synthesis {n : ℕ} (hn : 1 ≤ n) :
    let Θ : Set ℝ := ({1, 2} : Set ℝ)
    let P : ℝ → Measure (Fin n → ℝ) := twoPointGaussian n
    twoPointLmvueOne n ∈ commonL2Submodule P Θ ∧
    twoPointLmvueTwo n ∈ commonL2Submodule P Θ ∧
    (∀ f h : (Fin n → ℝ) → ℝ, (f =ᵐ[P 1] h ↔ f =ᵐ[P 2] h)) ∧
    IsLmvueAt P Θ id 1 (twoPointLmvueOne n) ∧
    IsLmvueAt P Θ id 2 (twoPointLmvueTwo n) ∧
    Set.range (twoPointLmvueOne n) = Set.Ioi (twoPointLmvueOneA n) ∧
    ¬ ∃ t, IsUmvue P Θ id t := by
  intro Θ P
  refine ⟨mem_commonL2Submodule_iff.mpr (twoPointLmvueOne_mem_unbiasedEstimates hn).1,
    mem_commonL2Submodule_iff.mpr (twoPointLmvueTwo_mem_unbiasedEstimates hn).1,
    fun f h ↦ ae_eq_iff_of_mutuallyAC (Θ_sub := Θ)
      (fun δ _ θ _ ↦ twoPointGaussian_absolutelyContinuous n δ θ)
      (Or.inl rfl) (Or.inr rfl) f h,
    isLmvueAt_twoPointLmvueOne hn,
    isLmvueAt_twoPointLmvueTwo hn,
    range_twoPointLmvueOne hn,
    (no_umvue_twoPointGaussian hn).1⟩

end Papers.arxiv_2607_24890
