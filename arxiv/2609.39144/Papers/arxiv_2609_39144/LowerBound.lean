module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghoon Seo, "Sharp Stationary Gaussian
   Approximation for Constant-Stepsize SGD", arXiv:2609.39144 (v2),
   https://arxiv.org/abs/2609.39144v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39144.InvariantMeasure
public import Papers.arxiv_2609_39144.LowerBoundCF
public import Papers.arxiv_2609_39144.LowerBoundModel
public import Papers.arxiv_2609_39144.Metrics
public import Papers.arxiv_2609_39144.Setup

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.InfinitePi

/-!
# Matching Wasserstein-1 Lower Bound (`arxiv-2609.39144`)

Formalization of Theorem `thm:lower` (`\eqref{eq:lower-main}`) and Appendix G.4 of Junghoon Seo,
*Sharp Stationary Gaussian Approximation for Constant-Stepsize SGD* (`arXiv:2609.39144v2`):

- Identification of the explicit stationary law `lowerJointLaw α` with the unique invariant
  probability measures `pullbackJointLaw` and `unscaledInvariantLaw` of the 4-state Markovian
  Rademacher SGD model.
- Kantorovich–Rubinstein lower bound via the `1`-Lipschitz test function `x ↦ sin (x 0)` and
  asymptotic `Ω(√α)` separation from `𝒩(0, 5 / 4)` for both `EuclideanSpace ℝ (Fin 1)` and
  scalar `ℝ` formulations.
- Full Theorem `thm_lower` (`thm:lower`) combining the lower bound, noise symmetry, vanishing
  nonzero-lag autocovariance, mixed third-order moment `-9 / 4`, and independent-sampling
  comparison.

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_39144

/-! ### 1. Stationary Law Identification and Marginal Projections -/

section StationaryIdentification

/-- Positivity of the contraction threshold `blockContractAlpha 1 1 1 (1 / 2)` for the
four-state Rademacher model (`m = L = C_Z = 1`, `ρ = 1 / 2`). -/
theorem blockContractAlpha_rademacher_pos :
    0 < blockContractAlpha 1 1 1 (1 / 2) :=
  blockContractAlpha_pos zero_lt_one zero_lt_one 1 (1 / 2)

/-- Strict upper bound `blockContractAlpha 1 1 1 (1 / 2) < 1`. -/
theorem blockContractAlpha_rademacher_lt_one :
    blockContractAlpha 1 1 1 (1 / 2) < 1 := by
  have hρc : couplingRate 1 (1 / 2) ∈ Set.Ioo (0 : ℝ) 1 := couplingRate_mem_Ioo 1 (1 / 2)
  have hle : blockContractAlpha 1 1 1 (1 / 2) ≤ (1 - couplingRate 1 (1 / 2)) / (2 * 1) := by
    rw [blockContractAlpha_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  linarith [hρc.1]

/-- For `0 < α ≤ blockContractAlpha 1 1 1 (1 / 2)`, the explicit stationary law `lowerJointLaw α`
coincides with the unique pullback invariant law `pullbackJointLaw` of `quadObj` and the 4-state
Rademacher Markov noise. -/
theorem lowerJointLaw_eq_pullbackJointLaw {α : ℝ}
    (hα : α ∈ Set.Ioc 0 (blockContractAlpha 1 1 1 (1 / 2))) :
    lowerJointLaw α =
      pullbackJointLaw quadObj rademacherPairKernel rademacherPairPi rademacherXi α
        invariant_rademacherPairPi := by
  have hα_oo : α ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hα.1, hα.2.trans_lt blockContractAlpha_rademacher_lt_one⟩
  exact eq_pullbackJointLaw_of_invariant objectiveAssumptions_quadObj
    markovNoiseAssumptions_rademacher hα.1 hα.2 (invariant_lowerJointLaw hα_oo)

/-- Pushing forward `lowerJointLaw α` under `scaleMap quadObj α` yields `unscaledInvariantLaw`
for `0 < α ≤ blockContractAlpha 1 1 1 (1 / 2)`. -/
theorem map_scaleMap_lowerJointLaw {α : ℝ}
    (hα : α ∈ Set.Ioc 0 (blockContractAlpha 1 1 1 (1 / 2))) :
    (lowerJointLaw α).map (scaleMap quadObj α) =
      unscaledInvariantLaw quadObj rademacherPairKernel rademacherPairPi rademacherXi α
        invariant_rademacherPairPi := by
  rw [unscaledInvariantLaw_def, lowerJointLaw_eq_pullbackJointLaw hα]

/-- Unscaling the `Y`-coordinate of `unscaledInvariantLaw` recovers the first marginal
`(lowerJointLaw α).map Prod.fst` for `0 < α ≤ blockContractAlpha 1 1 1 (1 / 2)`. -/
theorem map_unscale_fst_unscaledInvariantLaw {α : ℝ}
    (hα : α ∈ Set.Ioc 0 (blockContractAlpha 1 1 1 (1 / 2))) :
    (unscaledInvariantLaw quadObj rademacherPairKernel rademacherPairPi rademacherXi α
        invariant_rademacherPairPi).map
        (fun p ↦ (Real.sqrt α)⁻¹ • (p.1 - minimizer quadObj)) =
      (lowerJointLaw α).map Prod.fst := by
  have hcomp :
      (fun p : EuclideanSpace ℝ (Fin 1) × (Bool × Bool) ↦
          (Real.sqrt α)⁻¹ • (p.1 - minimizer quadObj)) =
        Prod.fst ∘ unscaleMap quadObj α := by
    funext p
    simp [unscaleMap_def]
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_unscaleMap quadObj α),
    map_unscaleMap_unscaledInvariantLaw _ _ _ _ hα.1, ← lowerJointLaw_eq_pullbackJointLaw hα]

/-- Unscaling coordinate `0` of `unscaledInvariantLaw` gives the backward series law
`radSeqLaw.map (lowerScaledVar α)` for `0 < α ≤ blockContractAlpha 1 1 1 (1 / 2)`. -/
theorem map_unscale_eval_zero_unscaledInvariantLaw {α : ℝ}
    (hα : α ∈ Set.Ioc 0 (blockContractAlpha 1 1 1 (1 / 2))) :
    (unscaledInvariantLaw quadObj rademacherPairKernel rademacherPairPi rademacherXi α
        invariant_rademacherPairPi).map
        (fun p ↦ (p.1 0 - minimizer quadObj 0) / Real.sqrt α) =
      radSeqLaw.map (lowerScaledVar α) := by
  have hp : Measurable (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
  have hun :
      Measurable (fun p : EuclideanSpace ℝ (Fin 1) × (Bool × Bool) ↦
        (Real.sqrt α)⁻¹ • (p.1 - minimizer quadObj)) :=
    (measurable_fst.sub measurable_const).const_smul (Real.sqrt α)⁻¹
  have hcomp :
      (fun p : EuclideanSpace ℝ (Fin 1) × (Bool × Bool) ↦
          (p.1 0 - minimizer quadObj 0) / Real.sqrt α) =
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) ∘
          (fun p ↦ (Real.sqrt α)⁻¹ • (p.1 - minimizer quadObj)) := by
    funext p
    simp only [Function.comp_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  rw [hcomp, ← Measure.map_map hp hun, map_unscale_fst_unscaledInvariantLaw hα,
    Measure.map_map hp measurable_fst]
  exact map_eval_zero_fst_lowerJointLaw α

/-- The target Gaussian measure for `quadObj` and the Rademacher Markov chain is a probability
measure. -/
theorem isProbabilityMeasure_targetGaussian_rademacher :
    IsProbabilityMeasure
      (targetGaussian quadObj rademacherPairKernel rademacherPairPi rademacherXi) := by
  rw [targetGaussian_def]
  infer_instance

/-- The centered scalar Gaussian `𝒩(0, 5 / 4)` has vanishing sine expectation. -/
theorem integral_sin_gaussianReal_rademacher :
    ∫ x : ℝ, Real.sin x ∂(ProbabilityTheory.gaussianReal 0 (5 / 4 : NNReal)) = 0 := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
  rw [← targetGaussian_quadObj_rademacher_map_zero,
    integral_map hm.aemeasurable Real.continuous_sin.aestronglyMeasurable]
  exact integral_sin_targetGaussian_quadObj_rademacher

/-- Symmetry of the scalar stationary noise marginal `rademacherPairPi.map rademacherScalarXi`. -/
theorem map_neg_map_rademacherScalarXi :
    (rademacherPairPi.map rademacherScalarXi).map Neg.neg =
      rademacherPairPi.map rademacherScalarXi := by
  have hmeas_flip : Measurable (fun z : Bool × Bool ↦ (z.1, !z.2)) :=
    measurable_of_countable _
  have hmeas_xi : Measurable rademacherScalarXi := measurable_of_countable _
  have hcomp : Neg.neg ∘ rademacherScalarXi =
      rademacherScalarXi ∘ (fun z : Bool × Bool ↦ (z.1, !z.2)) := by
    funext ⟨a, b⟩
    simp [rademacherScalarXi_flipSnd]
  rw [Measure.map_map measurable_neg hmeas_xi, hcomp, ← Measure.map_map hmeas_xi hmeas_flip,
    rademacherPairPi_map_flipSnd]

/-- Symmetry of the vector stationary noise marginal `rademacherPairPi.map rademacherXi`. -/
theorem map_neg_map_rademacherXi :
    (rademacherPairPi.map rademacherXi).map Neg.neg = rademacherPairPi.map rademacherXi := by
  have hmeas_flip : Measurable (fun z : Bool × Bool ↦ (z.1, !z.2)) :=
    measurable_of_countable _
  have hcomp : Neg.neg ∘ rademacherXi = rademacherXi ∘ (fun z : Bool × Bool ↦ (z.1, !z.2)) := by
    funext ⟨a, b⟩
    simp [rademacherXi_def, rademacherScalarXi_flipSnd]
  rw [Measure.map_map measurable_neg measurable_rademacherXi, hcomp,
    ← Measure.map_map measurable_rademacherXi hmeas_flip, rademacherPairPi_map_flipSnd]

end StationaryIdentification

/-! ### 2. Wasserstein-1 Test Function `sin` and Asymptotic Lower Bound -/

section WassersteinLowerBound

private lemma hasFiniteMoment_one_of_isGaussian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ : Measure E) [IsGaussian μ] :
    TauCeti.HasFiniteMoment 1 μ := by
  rw [TauCeti.hasFiniteMoment_def]
  refine ⟨0, ?_⟩
  refine (memLp_congr_eNorm (by fun_prop) (by fun_prop) (.of_forall fun y ↦ ?_)).2
    (IsGaussian.memLp_id μ 1 (by simp))
  simp [eDist_eq_eNorm_sub]

private lemma hasFiniteMoment_one_map_lowerScaledVar {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    TauCeti.HasFiniteMoment 1 (radSeqLaw.map (lowerScaledVar α)) := by
  rw [TauCeti.hasFiniteMoment_def]
  refine ⟨0, ?_⟩
  rw [memLp_map_measure_iff measurable_edist_right.aestronglyMeasurable
    (measurable_lowerScaledVar α).aemeasurable]
  refine (memLp_congr_eNorm (measurable_edist_right.comp
      (measurable_lowerScaledVar α)).aestronglyMeasurable
    (measurable_lowerScaledVar α).aestronglyMeasurable (.of_forall fun ω ↦ ?_)).2
    (memLp_lowerScaledVar hα 1)
  simp [eDist_eq_eNorm_sub]

/-- The bounded test function `x ↦ sin (x 0)` on `EuclideanSpace ℝ (Fin 1)` is `1`-Lipschitz. -/
theorem lipschitzWith_sin_eval_zero :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (x 0)) := by
  have hcoord : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  simpa only [mul_one, Function.comp_def] using Real.lipschitzWith_sin.comp hcoord

/-- Kantorovich–Rubinstein duality lowers `W_1((lowerJointLaw α).map Prod.fst, targetGaussian)`
by `|𝔼[sin(Y_α)]|`. -/
theorem abs_integral_sin_le_wOne_lowerJointLaw {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    |∫ ω, Real.sin (lowerScaledVar α ω) ∂radSeqLaw| ≤
      wOne ((lowerJointLaw α).map Prod.fst)
        (targetGaussian quadObj rademacherPairKernel rademacherPairPi rademacherXi) := by
  have : IsProbabilityMeasure ((lowerJointLaw α).map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure
      (targetGaussian quadObj rademacherPairKernel rademacherPairPi rademacherXi) :=
    isProbabilityMeasure_targetGaussian_rademacher
  have hmom_y : TauCeti.HasFiniteMoment 1 ((lowerJointLaw α).map Prod.fst) :=
    hasFiniteMoment_map_fst_of_hasFiniteFirstYMoment (hasFiniteFirstYMoment_lowerJointLaw hα)
  have hmom_g :
      TauCeti.HasFiniteMoment 1
        (targetGaussian quadObj rademacherPairKernel rademacherPairPi rademacherXi) := by
    rw [targetGaussian_def]
    exact hasFiniteMoment_one_of_isGaussian _
  have hkr := abs_integral_sub_le_wOne hmom_y hmom_g lipschitzWith_sin_eval_zero
  have hint_y :
      ∫ x : EuclideanSpace ℝ (Fin 1), Real.sin (x 0) ∂((lowerJointLaw α).map Prod.fst) =
        ∫ ω, Real.sin (lowerScaledVar α ω) ∂radSeqLaw := by
    have hm :
        Measurable (fun ω : ℕ → Bool ↦
          lowerScaledVar α ω • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
      (measurable_lowerScaledVar α).smul_const _
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (x 0)) :=
      Real.continuous_sin.comp (EuclideanSpace.proj (0 : Fin 1)).continuous
    rw [map_fst_lowerJointLaw, integral_map hm.aemeasurable hc.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp
  rwa [hint_y, integral_sin_targetGaussian_quadObj_rademacher, sub_zero] at hkr

/-- Scalar Kantorovich–Rubinstein lower bound:
`|𝔼[sin(Y_α)]| ≤ W_1((lowerJointLaw α).map (·.1 0), 𝒩(0, 5 / 4))`. -/
theorem abs_integral_sin_le_wOne_eval_zero_lowerJointLaw {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    |∫ ω, Real.sin (lowerScaledVar α ω) ∂radSeqLaw| ≤
      wOne ((lowerJointLaw α).map (fun p ↦ p.1 0))
        (ProbabilityTheory.gaussianReal 0 (5 / 4 : NNReal)) := by
  have : IsProbabilityMeasure (radSeqLaw.map (lowerScaledVar α)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_lowerScaledVar α).aemeasurable).mpr
      inferInstance
  have hmom_y := hasFiniteMoment_one_map_lowerScaledVar hα
  have hmom_g :
      TauCeti.HasFiniteMoment 1 (ProbabilityTheory.gaussianReal 0 (5 / 4 : NNReal)) :=
    hasFiniteMoment_one_of_isGaussian _
  have hkr := abs_integral_sub_le_wOne hmom_y hmom_g Real.lipschitzWith_sin
  have hint_y :
      ∫ x : ℝ, Real.sin x ∂(radSeqLaw.map (lowerScaledVar α)) =
        ∫ ω, Real.sin (lowerScaledVar α ω) ∂radSeqLaw :=
    integral_map (measurable_lowerScaledVar α).aemeasurable
      Real.continuous_sin.aestronglyMeasurable
  rw [hint_y, integral_sin_gaussianReal_rademacher, sub_zero] at hkr
  rwa [map_eval_zero_fst_lowerJointLaw]

/-- Explicit lower-bound prefactor `c₀ = (3 / 16) * exp(-5 / 8)`. -/
def lowerBoundConst : ℝ := (3 / 16 : ℝ) * Real.exp (-(5 / 8 : ℝ))

/-- Unfolding formula for `lowerBoundConst`. -/
theorem lowerBoundConst_def :
    lowerBoundConst = (3 / 16 : ℝ) * Real.exp (-(5 / 8 : ℝ)) := by rfl

/-- Positivity of `lowerBoundConst`. -/
theorem lowerBoundConst_pos : 0 < lowerBoundConst := by
  rw [lowerBoundConst_def]
  positivity

/-- Matching `Ω(√α)` Wasserstein-1 lower bound for `lowerJointLaw α` on a nondegenerate interval
`(0, α₀]` inside `(0, blockContractAlpha 1 1 1 (1 / 2)]`. -/
theorem wOne_lowerJointLaw_ge :
    ∃ α₀ > 0, α₀ ≤ blockContractAlpha 1 1 1 (1 / 2) ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
        lowerBoundConst * Real.sqrt α ≤
          wOne ((lowerJointLaw α).map Prod.fst)
            (targetGaussian quadObj rademacherPairKernel rademacherPairPi rademacherXi) ∧
        lowerBoundConst * Real.sqrt α ≤
          wOne ((lowerJointLaw α).map (fun p ↦ p.1 0))
            (ProbabilityTheory.gaussianReal 0 (5 / 4 : NNReal)) := by
  obtain ⟨α₁, hα₁, C, hC, hsin⟩ := integral_sin_lowerScaledVar_sub_le
  let αc : ℝ := blockContractAlpha 1 1 1 (1 / 2)
  have hαc_pos : 0 < αc := blockContractAlpha_rademacher_pos
  let c₀ : ℝ := lowerBoundConst
  have hc₀_pos : 0 < c₀ := lowerBoundConst_pos
  let α₀ : ℝ := min αc (min α₁ ((c₀ / C) ^ 2))
  have hα₀_pos : 0 < α₀ := by positivity
  refine ⟨α₀, hα₀_pos, min_le_left _ _, fun α hα ↦ ?_⟩
  have hα_c : α ≤ αc := hα.2.trans (min_le_left _ _)
  have hα_1 : α ≤ α₁ := hα.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα_sq : α ≤ (c₀ / C) ^ 2 :=
    hα.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hα_oo : α ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hα.1, hα_c.trans_lt blockContractAlpha_rademacher_lt_one⟩
  have hsqrt_le : Real.sqrt α ≤ c₀ / C := by
    rw [show c₀ / C = Real.sqrt ((c₀ / C) ^ 2) from
      (Real.sqrt_sq (div_nonneg hc₀_pos.le hC.le)).symm]
    exact Real.sqrt_le_sqrt hα_sq
  have hC_sqrt : C * Real.sqrt α ≤ c₀ := by
    have h1 := mul_le_mul_of_nonneg_left hsqrt_le hC.le
    rwa [mul_div_cancel₀ _ hC.ne'] at h1
  have hC_alpha : C * α ≤ c₀ * Real.sqrt α := by
    have hmul := mul_le_mul_of_nonneg_right hC_sqrt (Real.sqrt_nonneg α)
    rwa [mul_assoc, Real.mul_self_sqrt hα.1.le] at hmul
  have hsin_err := hsin α ⟨hα.1, hα_1⟩
  have hsin_ge : c₀ * Real.sqrt α ≤ |∫ ω, Real.sin (lowerScaledVar α ω) ∂radSeqLaw| := by
    have hlo : (3 / 8 : ℝ) * Real.exp (-(5 / 8 : ℝ)) * Real.sqrt α - C * α ≤
        ∫ ω, Real.sin (lowerScaledVar α ω) ∂radSeqLaw := by
      linarith [(abs_sub_le_iff.mp hsin_err).2]
    have hmain : (3 / 8 : ℝ) * Real.exp (-(5 / 8 : ℝ)) * Real.sqrt α = 2 * (c₀ * Real.sqrt α) := by
      dsimp only [c₀]; rw [lowerBoundConst_def]; ring
    rw [hmain] at hlo
    exact (by linarith : c₀ * Real.sqrt α ≤ ∫ ω, Real.sin (lowerScaledVar α ω) ∂radSeqLaw).trans
      (le_abs_self _)
  exact ⟨hsin_ge.trans (abs_integral_sin_le_wOne_lowerJointLaw hα_oo),
    hsin_ge.trans (abs_integral_sin_le_wOne_eval_zero_lowerJointLaw hα_oo)⟩

/-- Matching `Ω(√α)` Wasserstein-1 lower bound stated directly on the unique stationary law
`Pi_α = unscaledInvariantLaw quadObj rademacherPairKernel rademacherPairPi rademacherXi α ...`. -/
theorem wOne_unscaledInvariantLaw_ge :
    ∃ α₀ > 0, α₀ ≤ blockContractAlpha 1 1 1 (1 / 2) ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
        let Pi_α :=
          unscaledInvariantLaw quadObj rademacherPairKernel rademacherPairPi rademacherXi α
            invariant_rademacherPairPi
        lowerBoundConst * Real.sqrt α ≤
          wOne (Pi_α.map (fun p ↦ (Real.sqrt α)⁻¹ • (p.1 - minimizer quadObj)))
            (targetGaussian quadObj rademacherPairKernel rademacherPairPi rademacherXi) ∧
        lowerBoundConst * Real.sqrt α ≤
          wOne (Pi_α.map (fun p ↦ (p.1 0 - minimizer quadObj 0) / Real.sqrt α))
            (ProbabilityTheory.gaussianReal 0 (5 / 4 : NNReal)) := by
  obtain ⟨α₀, hα₀_pos, hα₀_le, hbd⟩ := wOne_lowerJointLaw_ge
  refine ⟨α₀, hα₀_pos, hα₀_le, fun α hα ↦ ?_⟩
  have hα_c : α ∈ Set.Ioc 0 (blockContractAlpha 1 1 1 (1 / 2)) :=
    ⟨hα.1, hα.2.trans hα₀_le⟩
  obtain ⟨hvec, hreal⟩ := hbd α hα
  rw [← map_unscale_fst_unscaledInvariantLaw hα_c] at hvec
  rw [map_eval_zero_fst_lowerJointLaw, ← map_unscale_eval_zero_unscaledInvariantLaw hα_c] at hreal
  exact ⟨hvec, hreal⟩

end WassersteinLowerBound

/-! ### 3. Main Lower-Bound Theorem -/

section MainLowerTheorem

/-- Matching Wasserstein-1 lower bound for the 4-state Rademacher Markovian SGD model:
with `quadObj(x) = x^2 / 2`, `rademacherPairKernel`, `rademacherPairPi`, and `rademacherXi`,
all standing assumptions hold with long-run variance `Σ_M = 5 / 2` and target variance
`Σ = 5 / 4`, the unique stationary law `Π_α` has `√α`-normalized `Y`-marginal at distance
`≥ c₀ √α` from `𝒩(0, 5 / 4)` in `W_1`, the noise marginal is symmetric with vanishing
nonzero-lag autocovariance and mixed moment `𝔼[ξ(Z_0) ξ(Z_1)^2] = -9 / 4`, and an
independent sign-symmetric comparator with identical marginal and second-moment structure has
vanishing `sin` expectation. -/
theorem thm_lower :
    ∃ c₀ > 0, ∃ α₀ > 0,
      ObjectiveAssumptions quadObj 1 1 0 ∧
      MarkovNoiseAssumptions rademacherPairKernel rademacherPairPi rademacherXi 1 (1 / 2) 2 ∧
      (sigmaM rademacherPairKernel rademacherPairPi rademacherXi).PosDef ∧
      sigmaM rademacherPairKernel rademacherPairPi rademacherXi =
        Matrix.of (fun _ _ ↦ (5 / 2 : ℝ)) ∧
      targetSigma quadObj rademacherPairKernel rademacherPairPi rademacherXi =
        Matrix.of (fun _ _ ↦ (5 / 4 : ℝ)) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) α₀,
        let Pi_α :=
          unscaledInvariantLaw quadObj rademacherPairKernel rademacherPairPi rademacherXi α
            invariant_rademacherPairPi
        (∃! ν : Measure (EuclideanSpace ℝ (Fin 1) × (Bool × Bool)),
          IsProbabilityMeasure ν ∧
          ProbabilityTheory.Kernel.Invariant
            (unscaledSgdKernel quadObj rademacherPairKernel rademacherXi α
              measurable_rademacherXi) ν) ∧
        IsProbabilityMeasure Pi_α ∧
        ProbabilityTheory.Kernel.Invariant
          (unscaledSgdKernel quadObj rademacherPairKernel rademacherXi α measurable_rademacherXi)
          Pi_α ∧
        c₀ * Real.sqrt α ≤
          wOne (Pi_α.map (fun p ↦ (Real.sqrt α)⁻¹ • (p.1 - minimizer quadObj)))
            (targetGaussian quadObj rademacherPairKernel rademacherPairPi rademacherXi) ∧
        c₀ * Real.sqrt α ≤
          wOne (Pi_α.map (fun p ↦ (p.1 0 - minimizer quadObj 0) / Real.sqrt α))
            (ProbabilityTheory.gaussianReal 0 (5 / 4 : NNReal))) ∧
      (rademacherPairPi.map (fun z : Bool × Bool ↦ (z.1, !z.2)) = rademacherPairPi ∧
        (rademacherPairPi.map rademacherScalarXi).map Neg.neg =
          rademacherPairPi.map rademacherScalarXi ∧
        ∫ z, rademacherScalarXi z ^ 3 ∂rademacherPairPi = 0 ∧
        (∀ ℓ : ℤ, ℓ ≠ 0 → GammaLag rademacherPairKernel rademacherPairPi rademacherXi ℓ = 0) ∧
        ∫ ω : ℕ → Bool × Bool, rademacherScalarXi (ω 0) * rademacherScalarXi (ω 1) ^ 2
          ∂(TauCeti.Probability.markovChainLaw rademacherPairPi rademacherPairKernel) =
          -(9 / 4 : ℝ)) ∧
      ((∀ j k : ℕ,
          indepLaw.map (fun ω ↦ zetaIndep ω j) = radSeqLaw.map (fun ω ↦ zetaBackward ω k)) ∧
        ProbabilityTheory.iIndepFun (fun j ω ↦ zetaIndep ω j) indepLaw ∧
        (∀ α ∈ Set.Ioo (0 : ℝ) 1,
          ∫ ω, indepScaledVar α ω ^ 2 ∂indepLaw = ∫ ω, lowerScaledVar α ω ^ 2 ∂radSeqLaw) ∧
        (∀ α : ℝ, ∫ ω, Real.sin (indepScaledVar α ω) ∂indepLaw = 0)) := by
  obtain ⟨α₀, hα₀_pos, hα₀_le, hbd⟩ := wOne_unscaledInvariantLaw_ge
  refine ⟨lowerBoundConst, lowerBoundConst_pos, α₀, hα₀_pos,
    objectiveAssumptions_quadObj, markovNoiseAssumptions_rademacher,
    posDef_sigmaM_rademacher, sigmaM_rademacher, targetSigma_quadObj_rademacher,
    ?_, ?_, ?_⟩
  · intro α hα
    have hα_c : α ≤ blockContractAlpha 1 1 1 (1 / 2) := hα.2.trans hα₀_le
    have hα_L : α ≤ (1 : ℝ)⁻¹ := hα_c.trans (blockContractAlpha_le_inv 1 1 1 (1 / 2))
    obtain ⟨hvec, hreal⟩ := hbd α hα
    refine ⟨existsUnique_invariant_unscaledSgdKernel objectiveAssumptions_quadObj
        markovNoiseAssumptions_rademacher hα.1 hα_c,
      isProbabilityMeasure_unscaledInvariantLaw objectiveAssumptions_quadObj
        measurable_rademacherXi norm_rademacherXi_le hα.1 hα_L invariant_rademacherPairPi,
      invariant_unscaledInvariantLaw objectiveAssumptions_quadObj
        measurable_rademacherXi norm_rademacherXi_le hα.1 hα_L invariant_rademacherPairPi,
      hvec, hreal⟩
  · exact ⟨rademacherPairPi_map_flipSnd, map_neg_map_rademacherScalarXi,
      integral_cube_rademacherScalarXi, fun _ hℓ ↦ GammaLag_ne_zero_rademacher hℓ,
      integral_mixed_rademacherScalarXi⟩
  · exact ⟨map_zetaIndep_eq_map_zetaBackward, iIndepFun_zetaIndep,
      fun α hα ↦ (integral_sq_indepScaledVar hα).trans (integral_sq_lowerScaledVar hα).symm,
      integral_sin_indepScaledVar⟩

/-- Existential formulation of the matching Wasserstein-1 lower bound: there exist
`c₀, α₀ > 0` and a scalar instance `(Z, f, P, π, ξ)` satisfying the standing assumptions with
`Σ_M = 5 / 2`, `Σ = 5 / 4`, matching `c₀ √α` lower bound on the unique stationary law `Π_α`,
symmetric marginal, vanishing nonzero-lag autocovariance, mixed moment `-9 / 4`, and
independent sign-symmetric comparator. -/
theorem thm_lower_exists :
    ∃ (c₀ α₀ : ℝ) (_ : 0 < c₀) (_ : 0 < α₀)
      (Z : Type) (_ : TopologicalSpace Z) (_ : PolishSpace Z)
      (_ : MeasurableSpace Z) (_ : BorelSpace Z)
      (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (P : Kernel Z Z) (_ : IsMarkovKernel P)
      (π : Measure Z) (_ : IsProbabilityMeasure π)
      (ξ : Z → EuclideanSpace ℝ (Fin 1))
      (m L M C_Z ρ b : ℝ)
      (_ : ObjectiveAssumptions f m L M)
      (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b),
      (sigmaM P π ξ).PosDef ∧
      sigmaM P π ξ = Matrix.of (fun _ _ ↦ (5 / 2 : ℝ)) ∧
      targetSigma f P π ξ = Matrix.of (fun _ _ ↦ (5 / 4 : ℝ)) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∃ Pi_α : Measure (EuclideanSpace ℝ (Fin 1) × Z),
        IsProbabilityMeasure Pi_α ∧
        ProbabilityTheory.Kernel.Invariant
          (unscaledSgdKernel f P ξ α hnoise.hξ_meas) Pi_α ∧
        (∃! ν : Measure (EuclideanSpace ℝ (Fin 1) × Z),
          IsProbabilityMeasure ν ∧
          ProbabilityTheory.Kernel.Invariant
            (unscaledSgdKernel f P ξ α hnoise.hξ_meas) ν) ∧
        c₀ * Real.sqrt α ≤
          wOne (Pi_α.map (fun p ↦ (Real.sqrt α)⁻¹ • (p.1 - minimizer f)))
            (targetGaussian f P π ξ) ∧
        c₀ * Real.sqrt α ≤
          wOne (Pi_α.map (fun p ↦ (p.1 0 - minimizer f 0) / Real.sqrt α))
            (ProbabilityTheory.gaussianReal 0 (5 / 4 : NNReal))) ∧
      ((π.map (fun z ↦ ξ z 0)).map Neg.neg = π.map (fun z ↦ ξ z 0)) ∧
      (∫ z, ξ z 0 ^ 3 ∂π = 0) ∧
      (∀ ℓ : ℤ, ℓ ≠ 0 → GammaLag P π ξ ℓ = 0) ∧
      (∫ ω : ℕ → Z, ξ (ω 0) 0 * ξ (ω 1) 0 ^ 2
        ∂(TauCeti.Probability.markovChainLaw π P) = -(9 / 4 : ℝ)) ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
          (ζ : Ω → ℕ → ℝ),
        ProbabilityTheory.iIndepFun (fun j ω ↦ ζ ω j) μ ∧
        (∀ j, μ.map (fun ω ↦ ζ ω j) = π.map (fun z ↦ ξ z 0)) ∧
        (∀ α ∈ Set.Ioo (0 : ℝ) 1,
          ∫ ω, (Real.sqrt α * ∑' j : ℕ, (1 - α) ^ j * ζ ω j) ^ 2 ∂μ = 5 / (2 * (2 - α))) ∧
        (∀ α : ℝ, ∫ ω, Real.sin (Real.sqrt α * ∑' j : ℕ, (1 - α) ^ j * ζ ω j) ∂μ = 0)) := by
  obtain ⟨c₀, hc₀, α₀, hα₀, hf, hnoise, hsig, hsm, htsig, hinv,
    ⟨_, hsym, hcube, hgamma, hmix⟩, ⟨hmarg, hindep, _, hsin⟩⟩ := thm_lower
  refine ⟨c₀, α₀, hc₀, hα₀, Bool × Bool, inferInstance, inferInstance, inferInstance,
    inferInstance, quadObj, rademacherPairKernel, inferInstance, rademacherPairPi, inferInstance,
    rademacherXi, 1, 1, 0, 1, 1 / 2, 2, hf, hnoise, hsig, hsm, htsig,
    ?_, ?_, ?_, hgamma, ?_, ?_⟩
  · intro α hα
    obtain ⟨huniq, hprob, hinv_pi, hvec, hreal⟩ := hinv α hα
    exact ⟨unscaledInvariantLaw quadObj rademacherPairKernel rademacherPairPi rademacherXi α
      invariant_rademacherPairPi, hprob, hinv_pi, huniq, hvec, hreal⟩
  · simpa [rademacherXi_apply_zero] using hsym
  · simpa [rademacherXi_apply_zero] using hcube
  · simpa [rademacherXi_apply_zero] using hmix
  · refine ⟨ℕ → Bool × Bool, inferInstance, indepLaw, inferInstance, zetaIndep, hindep,
      fun j ↦ ?_, fun α hα ↦ ?_, fun α ↦ ?_⟩
    · rw [hmarg j 0]
      simp_rw [zetaBackward_eq_rademacherScalarXi, rademacherXi_apply_zero]
      have h1 : (fun ω : ℕ → Bool ↦ rademacherScalarXi (ω 1, ω 0)) =
          rademacherScalarXi ∘ (fun ω : ℕ → Bool ↦ (ω 1, ω 0)) := rfl
      rw [h1, ← Measure.map_map (measurable_of_countable rademacherScalarXi)
          ((measurable_pi_apply 1).prodMk (measurable_pi_apply 0)),
        radSeqLaw_def, Measure.infinitePi_map_eval_prod (by omega : (1 : ℕ) ≠ 0),
        rademacherPairPi_def]
    · simpa only [← indepScaledVar_def] using integral_sq_indepScaledVar hα
    · simpa only [← indepScaledVar_def] using integral_sin_indepScaledVar α

end MainLowerTheorem

end Papers.arxiv_2609_39144
