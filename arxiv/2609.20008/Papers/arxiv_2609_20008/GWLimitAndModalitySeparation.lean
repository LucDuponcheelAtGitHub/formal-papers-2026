module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Ying, Zhiwei Zeng, Peijie Zhou, Lei
   Zhang, "Dynamic Generalized Gromov-Wasserstein Optimal Transport", arXiv:2609.20008 (v2),
   https://arxiv.org/abs/2609.20008. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import «Papers».arxiv_2609_20008.ParticleFlowMatching
public import «Papers».arxiv_2609_20008.RKPathOptimality
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.PiSystem
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Gromov–Wasserstein Limit, Modality Separation, and OT-CFM Reduction

Formalizes the $\lambda = 0$ OT reduction and $\lambda \to +\infty$ GW-OT limit (Section 4.2
`\label{thm:GW-OT}`, Appendix D.1.1, Eqs. (95)–(97)), modality separation (Section 4.2, Eq. (14)
`\label{eq:modality separation}`), global scaling and the spatial–gene Lagrangian (Appendix B.3
`\label{app:Lagrangian choice}`, Eqs. (75)–(76)), FGW-OT rotational comparison (Appendix D.1.3
`\label{app:GW and FGW}`, Eqs. (101)–(104)), and the OT-CFM reduction (Appendix D.3,
`\ref{eq:ot-cfm action}`, Eqs. (115)–(116)) of Junda Ying, Zhiwei Zeng, Peijie Zhou, and Lei Zhang,
*Dynamic Generalized Gromov-Wasserstein Optimal Transport* (`arXiv:2609.20008v2`), under standard
Lean axioms.

## Main declarations

* `rkLagrangian_zero`, `ennrealRKLagrangian_zero`, `rkAnalyticPathAction_zero`,
  `realPathAction_rkLagrangian_zero`, `pathAction_ennrealRKLagrangian_zero`,
  `qotStatic_ennrealRKLagrangian_zero`,
  `qotStatic_ennrealRKLagrangian_zero_eq_wassersteinEDist_sq`,
  `qotStatic_ennrealRKLagrangian_zero_eq_two_mul_dynamicOT`, `realQOTStatic_rkLagrangian_zero`
* `one_sub_cos_le_sq_div_two`, `rkAnalyticPathAction_div_lam_bounds`,
  `realQOTStatic_rkLagrangian_div_lam_bounds`, `tendsto_inv_mul_realQOTStatic_rkLagrangian`,
  `qotStatic_ennrealRKLagrangian_eq_toENNReal`, `tendsto_inv_mul_qotStatic_ennrealRKLagrangian`,
  `tendsto_inv_mul_qotStatic_ennrealRKLagrangian_gwEDist`
* `realSeparableLagrangian`, `separableLagrangian`, `isTravellingPairCurve_prodMk_iff`,
  `deriv_prodMk_of_contDiff`, `pairCurveAction_separableLagrangian`,
  `pathAction_separableLagrangian`, `optimalTravellingPairCurve_separableLagrangian`,
  `isTravellingPairFamily_prodMk`, `hasOptimalTravellingPair_separableLagrangian`,
  `isVelocityConvexLagrangian_separableLagrangian`,
  `isVelocityCoerciveLagrangian_separableLagrangian`, `pairCurveAction_const_mul`,
  `pathAction_const_mul`, `qotStatic_const_mul`, `qotDynamic_const_mul`, `qotBB_const_mul`,
  `spatialGeneLagrangian`, `ennrealSpatialGeneLagrangian`,
  `qotStatic_eq_qotDynamic_and_ge_qotBB_ennrealSpatialGene`
* `fgwStaticCost`, `fgwECost`, `gwCost_rotation_zero_lt_rkAnalyticPathAction`,
  `rotationWitnessFst`, `rotationWitnessSnd`
* `dynamicOT_eq_half_qotStatic_rkLagrangian_zero`,
  `otCFM_minimizer_eq_displacementMarginalVelocity`, `otCFM_attains_dynamicOT_of_isOptimalCoupling`

## Source correspondence

* Section 4.2 & Appendix D.1.1, D.1.3 (`\label{thm:GW-OT}`, `\label{app:GW and FGW}`,
  Eqs. (95)–(97), (101)–(104)) ↔ `rkLagrangian_zero`, `qotStatic_ennrealRKLagrangian_zero`,
  `realQOTStatic_rkLagrangian_zero`, `rkAnalyticPathAction_div_lam_bounds`,
  `tendsto_inv_mul_realQOTStatic_rkLagrangian`, `tendsto_inv_mul_qotStatic_ennrealRKLagrangian`,
  `fgwStaticCost`, `fgwECost`, `gwCost_rotation_zero_lt_rkAnalyticPathAction`,
  `rotationWitnessFst`, `rotationWitnessSnd`.
* Section 4.2 & Appendix B.3 (`\label{eq:modality separation}`, `\label{app:Lagrangian choice}`,
  Eq. (14), Eqs. (75)–(76)) ↔ `separableLagrangian`, `deriv_prodMk_of_contDiff`,
  `pathAction_separableLagrangian`, `optimalTravellingPairCurve_separableLagrangian`,
  `hasOptimalTravellingPair_separableLagrangian`, `qotStatic_const_mul`, `spatialGeneLagrangian`,
  `ennrealSpatialGeneLagrangian`, `qotStatic_eq_qotDynamic_and_ge_qotBB_ennrealSpatialGene`.
* Appendix D.3 (`\ref{eq:ot-cfm action}`, Eqs. (115)–(116)) ↔
  `dynamicOT_eq_half_qotStatic_rkLagrangian_zero`,
  `otCFM_minimizer_eq_displacementMarginalVelocity`, `otCFM_attains_dynamicOT_of_isOptimalCoupling`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction

namespace Papers.arxiv_2609_20008

private lemma norm_sub_sq_le {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := norm_sub_le a b; nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a - b)]

/-! ### $\lambda = 0$: Reduction to Standard Optimal Transport -/

section LambdaZeroOT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At $\lambda = 0$, `rkLagrangian` reduces to the decoupled two-particle kinetic energy. -/
@[simp] theorem rkLagrangian_zero (t : ℝ) (x y vx vy : E) :
    rkLagrangian 0 t x y vx vy = (1 / 2 : ℝ) * ‖vx‖ ^ 2 + (1 / 2 : ℝ) * ‖vy‖ ^ 2 := by
  rw [rkLagrangian_def, interactionLagrangian_def, zero_mul, add_zero]

/-- At $\lambda = 0$, `ennrealRKLagrangian` reduces to `ENNReal.ofReal` of kinetic energy. -/
@[simp] theorem ennrealRKLagrangian_zero (t : ℝ) (x y vx vy : E) :
    ennrealRKLagrangian 0 t x y vx vy =
      ENNReal.ofReal ((1 / 2 : ℝ) * ‖vx‖ ^ 2 + (1 / 2 : ℝ) * ‖vy‖ ^ 2) := by
  rw [ennrealRKLagrangian_def, rkLagrangian_zero]

/-- At $\lambda = 0$, `rkAnalyticPathAction` equals
$\frac{1}{2}\|x_1 - x_0\|^2 + \frac{1}{2}\|y_1 - y_0\|^2$. -/
theorem rkAnalyticPathAction_zero (z z' : E × E) : rkAnalyticPathAction 0 z z' =
    (1 / 2 : ℝ) * ‖z.2 - z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z'.2 - z'.1‖ ^ 2 := by
  rw [rkAnalyticPathAction_def, add_zero, rkParamK_zero, one_mul, mul_assoc (2 : ℝ),
    mul_assoc (2 : ℝ), mul_norm_mul_cos_pairRelAngle,
    show ‖pairRelDisp z.1 z'.1‖ ^ 2 + ‖pairRelDisp z.2 z'.2‖ ^ 2 -
        2 * ⟪pairRelDisp z.1 z'.1, pairRelDisp z.2 z'.2⟫ =
      ‖pairRelDisp z.2 z'.2 - pairRelDisp z.1 z'.1‖ ^ 2 from by
        rw [norm_sub_sq_real, real_inner_comm (pairRelDisp z.2 z'.2) (pairRelDisp z.1 z'.1)]; ring,
    pairBarycenter_sub, pairRelDisp_sub,
    kinetic_eq_barycenter_add_relDisp_sq (z.2 - z.1) (z'.2 - z'.1)]

private lemma realPairCurveAction_rkLagrangian_zero_spec {z z' : E × E} {x y : ℝ → E}
    (h : IsTravellingPairCurve z z' x y) :
    realPairCurveAction (rkLagrangian 0) x y =
        (1 / 2 : ℝ) * ‖z.2 - z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z'.2 - z'.1‖ ^ 2 +
          (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ‖deriv x t - (z.2 - z.1)‖ ^ 2) +
          (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ‖deriv y t - (z'.2 - z'.1)‖ ^ 2) ∧
      (1 / 2 : ℝ) * ‖z.2 - z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z'.2 - z'.1‖ ^ 2 ≤
        realPairCurveAction (rkLagrangian 0) x y := by
  have hi {f : ℝ → E} (hf : ContDiff ℝ 1 f) :
      IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ‖deriv f t‖ ^ 2) volume 0 1 :=
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2 |>.const_mul
      (1 / 2 : ℝ)).intervalIntegrable 0 1
  have heq : realPairCurveAction (rkLagrangian 0) x y =
      (1 / 2 : ℝ) * ‖z.2 - z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z'.2 - z'.1‖ ^ 2 +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ‖deriv x t - (z.2 - z.1)‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ‖deriv y t - (z'.2 - z'.1)‖ ^ 2) := by
    rw [realPairCurveAction_def]; simp_rw [rkLagrangian_zero]
    rw [intervalIntegral.integral_add (hi h.1) (hi h.2.1), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      kineticAction_eq_travellingDirac_add_sq_sub h.1 h.2.2.1 h.2.2.2.1,
      kineticAction_eq_travellingDirac_add_sq_sub h.2.1 h.2.2.2.2.1 h.2.2.2.2.2]; ring
  exact ⟨heq, by
    linarith [intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun t _ ↦
        sq_nonneg (‖deriv x t - (z.2 - z.1)‖),
      intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun t _ ↦
        sq_nonneg (‖deriv y t - (z'.2 - z'.1)‖)]⟩

/-- Real path action at $\lambda = 0$ without any dimension restriction. -/
theorem realPathAction_rkLagrangian_zero (z z' : E × E) : realPathAction (rkLagrangian 0) z z' =
    (1 / 2 : ℝ) * ‖z.2 - z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z'.2 - z'.1‖ ^ 2 := by
  have htd := isTravellingPairCurve_travellingDirac z z'
  have hge : ∀ r ∈ (fun p : (ℝ → E) × (ℝ → E) ↦ realPairCurveAction (rkLagrangian 0) p.1 p.2) ''
      {p | IsTravellingPairCurve z z' p.1 p.2},
      (1 / 2 : ℝ) * ‖z.2 - z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z'.2 - z'.1‖ ^ 2 ≤ r := by
    rintro _ ⟨_, h, rfl⟩; exact (realPairCurveAction_rkLagrangian_zero_spec h).2
  refine le_antisymm ((realPathAction_le_of_isTravellingPairCurve htd ⟨_, hge⟩).trans_eq ?_)
    (le_csInf ⟨_, ⟨(_, _), htd, rfl⟩⟩ hge)
  rw [(realPairCurveAction_rkLagrangian_zero_spec htd).1]; simp [deriv_travellingDirac]

/-- `ℝ≥0∞` path action at $\lambda = 0$ without any dimension restriction. -/
theorem pathAction_ennrealRKLagrangian_zero (z z' : E × E) :
    pathAction (ennrealRKLagrangian 0) z z' =
      ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.2 - z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z'.2 - z'.1‖ ^ 2) := by
  refine le_antisymm ?_ (le_pathAction fun _ _ h ↦ (ofReal_realPairCurveAction_rkLagrangian le_rfl h
    ▸ ENNReal.ofReal_le_ofReal (realPairCurveAction_rkLagrangian_zero_spec h).2))
  have htd := isTravellingPairCurve_travellingDirac z z'
  exact (pathAction_le_pairCurveAction htd).trans_eq (by
    rw [← ofReal_realPairCurveAction_rkLagrangian le_rfl htd,
      (realPairCurveAction_rkLagrangian_zero_spec htd).1]; simp [deriv_travellingDirac])

/-- Expressing `pathAction (ennrealRKLagrangian 0) z z'` in terms of `edist ^ (2 : ℝ)`. -/
theorem pathAction_ennrealRKLagrangian_zero_eq_edist (z z' : E × E) :
    pathAction (ennrealRKLagrangian 0) z z' =
      (1 / 2 : ℝ≥0∞) * edist z.1 z.2 ^ (2 : ℝ) + (1 / 2 : ℝ≥0∞) * edist z'.1 z'.2 ^ (2 : ℝ) := by
  have hed (a b : E) : (1 / 2 : ℝ≥0∞) * edist a b ^ (2 : ℝ) =
      ENNReal.ofReal ((1 / 2 : ℝ) * ‖b - a‖ ^ 2) := by
    rw [one_div, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos zero_lt_two, edist_dist,
      dist_eq_norm, norm_sub_rev, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      Real.rpow_two, ← ENNReal.ofReal_mul (by norm_num), one_div]
  rw [pathAction_ennrealRKLagrangian_zero, hed, hed,
    ENNReal.ofReal_add (by positivity) (by positivity)]

/-- At $\lambda = 0$, `travellingDirac` witnesses `HasOptimalTravellingPair` in any dimension. -/
theorem hasOptimalTravellingPair_ennrealRKLagrangian_zero [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] :
    HasOptimalTravellingPair (E := E) (ennrealRKLagrangian (E := E) 0) := by
  refine ⟨fun q ↦ travellingDirac q.1.1 q.1.2, fun q ↦ travellingDirac q.2.1 q.2.2,
    isTravellingPairFamily_travellingDirac, fun q ↦ ?_⟩
  have htd := isTravellingPairCurve_travellingDirac q.1 q.2
  rw [← ofReal_realPairCurveAction_rkLagrangian le_rfl htd,
    (realPairCurveAction_rkLagrangian_zero_spec htd).1, pathAction_ennrealRKLagrangian_zero]
  simp [deriv_travellingDirac]

/-- At $\lambda = 0$, `qotStatic (ennrealRKLagrangian 0) μ₀ μ₁` reduces to quadratic `staticOT`. -/
theorem qotStatic_ennrealRKLagrangian_zero [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] :
    qotStatic (ennrealRKLagrangian 0) μ₀ μ₁ =
      staticOT (fun x₀ x₁ : E ↦ edist x₀ x₁ ^ (2 : ℝ)) μ₀ μ₁ := by
  rw [qotStatic_eq_generalStaticQOT]; simp_rw [pathAction_ennrealRKLagrangian_zero_eq_edist]
  rw [generalStaticQOT_add_split μ₀ μ₁ (measurable_const.mul (measurable_edist.pow_const 2))
    (measurable_const.mul (measurable_edist.pow_const 2))]
  congr 1 with x₀ x₁; rw [← add_mul, ENNReal.add_halves 1, one_mul]

/-- At $\lambda = 0$, `qotStatic (ennrealRKLagrangian 0) μ₀ μ₁` equals
`TauCeti.wassersteinEDist 2 μ₀ μ₁ ^ (2 : ℝ)`. -/
theorem qotStatic_ennrealRKLagrangian_zero_eq_wassersteinEDist_sq [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] :
    qotStatic (ennrealRKLagrangian 0) μ₀ μ₁ = TauCeti.wassersteinEDist 2 μ₀ μ₁ ^ (2 : ℝ) := by
  rw [qotStatic_ennrealRKLagrangian_zero, staticOT_edist_sq_eq_wassersteinEDist_sq measurable_edist]

/-- At $\lambda = 0$, `qotStatic (ennrealRKLagrangian 0) μ₀ μ₁` equals `2 * dynamicOT μ₀ μ₁`. -/
theorem qotStatic_ennrealRKLagrangian_zero_eq_two_mul_dynamicOT [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ₀ μ₁ : Measure E)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] :
    qotStatic (ennrealRKLagrangian 0) μ₀ μ₁ = 2 * dynamicOT μ₀ μ₁ := by
  rw [qotStatic_ennrealRKLagrangian_zero_eq_wassersteinEDist_sq,
    dynamicOT_eq_half_wassersteinEDist_sq, one_div, ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

omit [InnerProductSpace ℝ E] in
private lemma integrable_half_norm_sub_sq [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ₀ μ₁ : Measure E} {γ : Measure (E × E)}
    (hγ : TauCeti.IsCoupling γ μ₀ μ₁) (hμ₀ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ₀)
    (hμ₁ : Integrable (fun y : E ↦ ‖y‖ ^ 2) μ₁) :
    Integrable (fun p : E × E ↦ (1 / 2 : ℝ) * ‖p.2 - p.1‖ ^ 2) γ := by
  refine (hγ.integrable_add_split hμ₀ hμ₁).mono'
    (by fun_prop : Continuous fun p : E × E ↦ (1 / 2 : ℝ) * ‖p.2 - p.1‖ ^ 2).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]; linarith [norm_sub_sq_le p.2 p.1]

/-- At $\lambda = 0$, `realQOTStatic (realPathAction (rkLagrangian 0)) μ₀ μ₁` reduces to
quadratic `realStaticOT`. -/
theorem realQOTStatic_rkLagrangian_zero [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀]
    (hμ₀ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ₀)
    (hμ₁ : Integrable (fun y : E ↦ ‖y‖ ^ 2) μ₁) :
    realQOTStatic (realPathAction (rkLagrangian 0)) μ₀ μ₁ =
      realStaticOT (fun x₀ x₁ : E ↦ ‖x₁ - x₀‖ ^ 2) μ₀ μ₁ := by
  rw [realQOTStatic_def, realGeneralStaticQOT_def, realStaticOT_def]
  refine iInf_congr fun γ ↦ iInf_congr fun hγ ↦ ?_
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hint := integrable_half_norm_sub_sq hγ hμ₀ hμ₁
  have hint_lhs : Integrable (fun q : (E × E) × (E × E) ↦
      realPathAction (rkLagrangian 0) (q.1.1, q.1.2) (q.2.1, q.2.2)) (γ.prod γ) := by
    simp_rw [realPathAction_rkLagrangian_zero]
    exact (TauCeti.isCoupling_prod γ γ).integrable_add_split hint hint
  rw [iInf_pos (inferInstance : SFinite γ), iInf_pos hint_lhs,
    iInf_pos (by simpa [mul_assoc] using hint.const_mul 2 :
      Integrable (fun p : E × E ↦ ‖p.2 - p.1‖ ^ 2) γ)]
  congr 1; simp_rw [realPathAction_rkLagrangian_zero]
  rw [realGeneralStaticQOTCost_add_split γ hint hint, realStaticOTCost_def, realStaticOTCost_def]
  congr 1 with p; ring

end LambdaZeroOT

/-! ### $\lambda \to +\infty$: Limit to Gromov–Wasserstein Optimal Transport -/

section LambdaInftyGWOT

/-- Elementary trigonometric bound $1 - \cos\theta \le \frac{\theta^2}{2}$. -/
theorem one_sub_cos_le_sq_div_two (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have h := Real.cos_two_mul' (θ / 2); have hcs := Real.cos_sq_add_sin_sq (θ / 2)
  have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (@Real.abs_sin_le_abs (θ / 2)) 2
  rw [show 2 * (θ / 2) = θ by ring] at h; linarith

private lemma iInf_coupling_toENNReal_eq {E : Type*} [MeasurableSpace E]
    (ec : Measure (E × E) → ℝ≥0∞) (rc : Measure (E × E) → ℝ)
    (fc : Measure (E × E) → EReal) (μ₀ μ₁ : Measure E)
    (hnn : ∀ γ, TauCeti.IsCoupling γ μ₀ μ₁ → 0 ≤ rc γ)
    (hfc : ∀ γ, TauCeti.IsCoupling γ μ₀ μ₁ → fc γ = (rc γ : EReal))
    (hcost : ∀ γ, TauCeti.IsCoupling γ μ₀ μ₁ → ec γ = ENNReal.ofReal (rc γ)) :
    (⨅ γ, ⨅ (_ : TauCeti.IsCoupling γ μ₀ μ₁), ec γ) =
      (⨅ γ, ⨅ (_ : TauCeti.IsCoupling γ μ₀ μ₁), fc γ).toENNReal := by
  have h0 : 0 ≤ ⨅ γ, ⨅ (_ : TauCeti.IsCoupling γ μ₀ μ₁), fc γ :=
    le_iInf₂ fun γ hγ ↦ (hfc γ hγ).symm ▸ EReal.coe_nonneg.mpr (hnn γ hγ)
  refine le_antisymm ?_ (le_iInf₂ fun γ hγ ↦ ?_)
  · refine EReal.coe_ennreal_le_coe_ennreal_iff.mp ((le_iInf₂ fun γ hγ ↦ ?_).trans_eq
      (EReal.coe_toENNReal h0).symm)
    refine (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      ((iInf₂_le γ hγ).trans_eq (hcost γ hγ))).trans_eq ?_
    rw [EReal.coe_ennreal_ofReal, max_eq_left (hnn γ hγ), hfc γ hγ]
  · exact (EReal.toENNReal_le_toENNReal ((iInf₂_le γ hγ).trans_eq (hfc γ hγ))).trans_eq
      (by rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe, hcost γ hγ])

private lemma realGWOT_nonneg {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) : 0 ≤ realGWOT μ₀ μ₁ :=
  (realGWOT_def μ₀ μ₁).symm ▸ le_realGeneralStaticQOT fun _ _ _ _ ↦
    EReal.coe_nonneg.mpr (integral_nonneg fun q ↦ by dsimp only; rw [gwCost_def]; positivity)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Pointwise quantitative bounds for $\lambda^{-1}\mathcal{A}_\lambda(z, z')$** against
`gwCost z.1 z.2 z'.1 z'.2` for $\lambda > 0$. -/
theorem rkAnalyticPathAction_div_lam_bounds {lam : ℝ} (hlam : 0 < lam) (z z' : E × E) :
    gwCost z.1 z.2 z'.1 z'.2 ≤ lam⁻¹ * rkAnalyticPathAction lam z z' ∧
      lam⁻¹ * rkAnalyticPathAction lam z z' ≤ gwCost z.1 z.2 z'.1 z'.2 +
        lam⁻¹ * (2 + Real.pi ^ 2 / 4) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 + ‖z'.1‖ ^ 2 + ‖z'.2‖ ^ 2) := by
  refine ⟨(le_inv_mul_iff₀ hlam).mpr (by
    have hgw0 : 0 ≤ gwCost z.1 z.2 z'.1 z'.2 := by rw [gwCost_def]; positivity
    linarith [gwCost_mul_le_rkAnalyticPathAction hlam.le z z']), ?_⟩
  set c₀ := pairBarycenter z.1 z'.1; set c₁ := pairBarycenter z.2 z'.2
  set q₀ := pairRelDisp z.1 z'.1; set q₁ := pairRelDisp z.2 z'.2
  set α := pairRelAngle q₀ q₁; set S := ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 + ‖z'.1‖ ^ 2 + ‖z'.2‖ ^ 2
  have hS : 0 ≤ S := by positivity
  have hqn : (‖q₁‖ - ‖q₀‖) ^ 2 ≤ ‖q₁ - q₀‖ ^ 2 :=
    (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le q₁ q₀) 2)
  have hcq : ‖c₁ - c₀‖ ^ 2 + (1 / 4 : ℝ) * ‖q₁ - q₀‖ ^ 2 =
      (1 / 2 : ℝ) * ‖z.2 - z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z'.2 - z'.1‖ ^ 2 := by
    dsimp only [c₀, c₁, q₀, q₁]; rw [pairBarycenter_sub, pairRelDisp_sub,
      ← kinetic_eq_barycenter_add_relDisp_sq (z.2 - z.1) (z'.2 - z'.1)]
  have hkin : ‖c₁ - c₀‖ ^ 2 + (1 / 4 : ℝ) * (‖q₁‖ - ‖q₀‖) ^ 2 ≤ S := by
    linarith [mul_le_mul_of_nonneg_left hqn (by norm_num : (0 : ℝ) ≤ 1 / 4),
      norm_sub_sq_le z.2 z.1, norm_sub_sq_le z'.2 z'.1]
  have hlam_cos : (1 / 4 + lam) * (1 - Real.cos (rkParamK lam * α)) ≤ Real.pi ^ 2 / 8 := by
    have hα : α ^ 2 ≤ Real.pi ^ 2 :=
      pow_le_pow_left₀ (pairRelAngle_nonneg q₀ q₁) (pairRelAngle_le_pi q₀ q₁) 2
    have hAK : (1 / 4 + lam) * (rkParamK lam) ^ 2 = 1 / 4 := by
      simpa [rkParamA_def] using rkParamA_mul_rkParamK_sq hlam.le
    have h1 := one_sub_cos_le_sq_div_two (rkParamK lam * α); rw [mul_pow] at h1
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [show (1 / 4 + lam) * (rkParamK lam ^ 2 * α ^ 2 / 2) =
      ((1 / 4 + lam) * rkParamK lam ^ 2) * α ^ 2 / 2 by ring, hAK]; linarith
  have hq_prod : 2 * ‖q₀‖ * ‖q₁‖ ≤ 2 * S := by
    have hq0 : ‖q₀‖ ^ 2 ≤ 2 * (‖z.1‖ ^ 2 + ‖z'.1‖ ^ 2) := by
      dsimp only [q₀]; rw [pairRelDisp_def]; exact norm_sub_sq_le z.1 z'.1
    have hq1 : ‖q₁‖ ^ 2 ≤ 2 * (‖z.2‖ ^ 2 + ‖z'.2‖ ^ 2) := by
      dsimp only [q₁]; rw [pairRelDisp_def]; exact norm_sub_sq_le z.2 z'.2
    nlinarith [sq_nonneg (‖q₀‖ - ‖q₁‖)]
  have hcos : (1 / 4 + lam) * (2 * ‖q₀‖ * ‖q₁‖ * (1 - Real.cos (rkParamK lam * α))) ≤
      (Real.pi ^ 2 / 4) * S := by
    linarith [mul_le_mul hq_prod hlam_cos
      (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))) (by positivity)]
  have heq_act : rkAnalyticPathAction lam z z' =
      (‖c₁ - c₀‖ ^ 2 + (1 / 4 : ℝ) * (‖q₁‖ - ‖q₀‖) ^ 2) + lam * gwCost z.1 z.2 z'.1 z'.2 +
        (1 / 4 + lam) * (2 * ‖q₀‖ * ‖q₁‖ * (1 - Real.cos (rkParamK lam * α))) := by
    rw [rkAnalyticPathAction_def, gwCost_eq_relDisp_norm_sub_sq]
    change ‖c₁ - c₀‖ ^ 2 + (1 / 4 + lam) *
        (‖q₀‖ ^ 2 + ‖q₁‖ ^ 2 - 2 * ‖q₀‖ * ‖q₁‖ * Real.cos (rkParamK lam * α)) = _; ring
  rw [inv_mul_le_iff₀ hlam]
  exact (by rw [heq_act]; linarith : rkAnalyticPathAction lam z z' ≤
    lam * gwCost z.1 z.2 z'.1 z'.2 + (2 + Real.pi ^ 2 / 4) * S).trans_eq (by field_simp [hlam.ne'])

private lemma measurable_rkAnalyticPathAction [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (lam : ℝ) :
    Measurable fun q : (E × E) × (E × E) ↦ rkAnalyticPathAction lam q.1 q.2 := by
  let Ω := (E × E) × (E × E)
  have hq0 : Measurable fun q : Ω ↦ pairRelDisp q.1.1 q.2.1 :=
    measurable_fst.fst.sub measurable_snd.fst
  have hq1 : Measurable fun q : Ω ↦ pairRelDisp q.1.2 q.2.2 :=
    measurable_fst.snd.sub measurable_snd.snd
  exact (by fun_prop : Continuous fun q : Ω ↦
      ‖(1 / 2 : ℝ) • (q.1.2 + q.2.2) - (1 / 2 : ℝ) • (q.1.1 + q.2.1)‖ ^ 2).measurable.add
    (measurable_const.mul (((hq0.norm.pow_const 2).add (hq1.norm.pow_const 2)).sub
      (((measurable_const.mul hq0.norm).mul hq1.norm).mul (Real.continuous_cos.measurable.comp
        (measurable_const.mul (Real.continuous_arccos.measurable.comp
          (((continuous_fst.inner continuous_snd).measurable.comp (hq0.prodMk hq1)).div
            (hq0.norm.mul hq1.norm))))))))

omit [InnerProductSpace ℝ E] in
private lemma integral_prod_norm_sq_eq [MeasurableSpace E] {μ₀ μ₁ : Measure E}
    [IsProbabilityMeasure μ₀] {γ : Measure (E × E)} (hγ : TauCeti.IsCoupling γ μ₀ μ₁)
    (hμ₀ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ₀) (hμ₁ : Integrable (fun y : E ↦ ‖y‖ ^ 2) μ₁) :
    Integrable (fun q : (E × E) × (E × E) ↦
        ‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2 + ‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2) (γ.prod γ) ∧
      (∫ q : (E × E) × (E × E),
          (‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2 + ‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2) ∂(γ.prod γ)) =
        2 * ((∫ x : E, ‖x‖ ^ 2 ∂μ₀) + ∫ y : E, ‖y‖ ^ 2 ∂μ₁) := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hprod := TauCeti.isCoupling_prod γ γ; have hsplit := hγ.integrable_add_split hμ₀ hμ₁
  refine ⟨by simpa only [add_assoc] using hprod.integrable_add_split hsplit hsplit, ?_⟩
  simp_rw [add_assoc (‖_‖ ^ 2 + ‖_‖ ^ 2)]
  rw [integral_add (hprod.integrable_comp_fst hsplit) (hprod.integrable_comp_snd hsplit),
    hprod.integral_comp_fst hsplit.1, hprod.integral_comp_snd hsplit.1,
    integral_add (hγ.integrable_comp_fst hμ₀) (hγ.integrable_comp_snd hμ₁),
    hγ.integral_comp_fst hμ₀.1, hγ.integral_comp_snd hμ₁.1]; ring

omit [InnerProductSpace ℝ E] in
private lemma integrable_gwCost_prod [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ₀ μ₁ : Measure E} [IsProbabilityMeasure μ₀] {γ : Measure (E × E)}
    (hγ : TauCeti.IsCoupling γ μ₀ μ₁) (hμ₀ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ₀)
    (hμ₁ : Integrable (fun y : E ↦ ‖y‖ ^ 2) μ₁) :
    Integrable (fun q : (E × E) × (E × E) ↦ gwCost q.1.1 q.1.2 q.2.1 q.2.2) (γ.prod γ) := by
  refine ((integral_prod_norm_sq_eq hγ hμ₀ hμ₁).1.const_mul 4).mono'
    (by simp_rw [gwCost_def]; fun_prop :
      Continuous fun q : (E × E) × (E × E) ↦ gwCost q.1.1 q.1.2 q.2.1 q.2.2).aestronglyMeasurable
    (.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (by rw [gwCost_def]; positivity), gwCost_def, dist_eq_norm, dist_eq_norm]
  nlinarith [norm_sub_sq_le q.1.1 q.2.1, norm_sub_sq_le q.1.2 q.2.2,
    sq_nonneg (‖q.1.1 - q.2.1‖ + ‖q.1.2 - q.2.2‖)]

private lemma integrable_rkAnalyticPathAction_prod [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ₀ μ₁ : Measure E} [IsProbabilityMeasure μ₀]
    {γ : Measure (E × E)} (hγ : TauCeti.IsCoupling γ μ₀ μ₁) {lam : ℝ} (hlam : 0 ≤ lam)
    (hμ₀ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ₀) (hμ₁ : Integrable (fun y : E ↦ ‖y‖ ^ 2) μ₁) :
    Integrable (fun q : (E × E) × (E × E) ↦ rkAnalyticPathAction lam q.1 q.2) (γ.prod γ) := by
  refine ((integral_prod_norm_sq_eq hγ hμ₀ hμ₁).1.const_mul (1 + 8 * (1 / 4 + lam))).mono'
    (measurable_rkAnalyticPathAction lam).aestronglyMeasurable (.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (rkAnalyticPathAction_nonneg hlam q.1 q.2), rkAnalyticPathAction_def]
  have hc : ‖pairBarycenter q.1.2 q.2.2 - pairBarycenter q.1.1 q.2.1‖ ^ 2 ≤
      ‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2 + ‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2 := by
    rw [pairBarycenter_sub, pairBarycenter_def]
    have htri : ‖(1 / 2 : ℝ) • ((q.1.2 - q.1.1) + (q.2.2 - q.2.1))‖ ≤
        (1 / 2 : ℝ) * (‖q.1.1‖ + ‖q.1.2‖ + ‖q.2.1‖ + ‖q.2.2‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by
        linarith [norm_sub_le q.1.2 q.1.1, norm_sub_le q.2.2 q.2.1])) (by positivity)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖q.1.1‖ - ‖q.1.2‖), sq_nonneg (‖q.2.1‖ - ‖q.2.2‖),
      sq_nonneg ((‖q.1.1‖ + ‖q.1.2‖) - (‖q.2.1‖ + ‖q.2.2‖))]
  have hq0 : ‖pairRelDisp q.1.1 q.2.1‖ ^ 2 ≤ 2 * (‖q.1.1‖ ^ 2 + ‖q.2.1‖ ^ 2) := by
    rw [pairRelDisp_def]; exact norm_sub_sq_le q.1.1 q.2.1
  have hq1 : ‖pairRelDisp q.1.2 q.2.2‖ ^ 2 ≤ 2 * (‖q.1.2‖ ^ 2 + ‖q.2.2‖ ^ 2) := by
    rw [pairRelDisp_def]; exact norm_sub_sq_le q.1.2 q.2.2
  have hcos := Real.neg_one_le_cos
    (rkParamK lam * pairRelAngle (pairRelDisp q.1.1 q.2.1) (pairRelDisp q.1.2 q.2.2))
  have hq_quad : ‖pairRelDisp q.1.1 q.2.1‖ ^ 2 + ‖pairRelDisp q.1.2 q.2.2‖ ^ 2 -
      2 * ‖pairRelDisp q.1.1 q.2.1‖ * ‖pairRelDisp q.1.2 q.2.2‖ * Real.cos (rkParamK lam *
        pairRelAngle (pairRelDisp q.1.1 q.2.1) (pairRelDisp q.1.2 q.2.2)) ≤
      8 * (‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2 + ‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2) :=
    by nlinarith [sq_nonneg (‖pairRelDisp q.1.1 q.2.1‖ - ‖pairRelDisp q.1.2 q.2.2‖),
      (by positivity : 0 ≤ 2 * ‖pairRelDisp q.1.1 q.2.1‖ * ‖pairRelDisp q.1.2 q.2.2‖)]
  nlinarith [mul_le_mul_of_nonneg_left hq_quad (by positivity : 0 ≤ 1 / 4 + lam)]

/-- Quantitative $\mathcal{O}(\lambda^{-1})$ bounds on `realQOTStatic` against `realGWOT` in
dimension $\ge 2$. -/
theorem realQOTStatic_rkLagrangian_div_lam_bounds [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hdim : 2 ≤ Module.finrank ℝ E) {lam : ℝ} (hlam : 0 < lam)
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀]
    (hμ₀ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ₀)
    (hμ₁ : Integrable (fun y : E ↦ ‖y‖ ^ 2) μ₁) :
    realGWOT μ₀ μ₁ ≤
        ((lam⁻¹ : ℝ) : EReal) * realQOTStatic (realPathAction (rkLagrangian lam)) μ₀ μ₁ ∧
      ((lam⁻¹ : ℝ) : EReal) * realQOTStatic (realPathAction (rkLagrangian lam)) μ₀ μ₁ ≤
        realGWOT μ₀ μ₁ + ((lam⁻¹ * (2 + Real.pi ^ 2 / 4) *
          (2 * ((∫ x : E, ‖x‖ ^ 2 ∂μ₀) + ∫ y : E, ‖y‖ ^ 2 ∂μ₁)) : ℝ) : EReal) := by
  let Cμ : ℝ := 2 * ((∫ x : E, ‖x‖ ^ 2 ∂μ₀) + ∫ y : E, ‖y‖ ^ 2 ∂μ₁)
  let c_rk : E → E → E → E → ℝ := fun x₀ x₁ y₀ y₁ ↦
    realPathAction (rkLagrangian lam) (x₀, x₁) (y₀, y₁)
  have hγ_bounds (γ : Measure (E × E)) (hγ : TauCeti.IsCoupling γ μ₀ μ₁) :
      realGeneralStaticQOTCost gwCost γ ≤ lam⁻¹ * realGeneralStaticQOTCost c_rk γ ∧
        lam⁻¹ * realGeneralStaticQOTCost c_rk γ ≤
          realGeneralStaticQOTCost gwCost γ + lam⁻¹ * (2 + Real.pi ^ 2 / 4) * Cμ := by
    have hgw := integrable_gwCost_prod hγ hμ₀ hμ₁
    have hrk := integrable_rkAnalyticPathAction_prod hγ hlam.le hμ₀ hμ₁
    have ⟨hS_int, hS_eq⟩ := integral_prod_norm_sq_eq hγ hμ₀ hμ₁
    rw [realGeneralStaticQOTCost_def, realGeneralStaticQOTCost_def, ← integral_const_mul lam⁻¹]
    simp_rw [c_rk, realPathAction_rkLagrangian hdim hlam.le]
    refine ⟨integral_mono hgw (hrk.const_mul lam⁻¹) fun q ↦
        (rkAnalyticPathAction_div_lam_bounds hlam q.1 q.2).1, ?_⟩
    dsimp only [Cμ]; rw [← hS_eq, ← integral_const_mul, ← integral_add hgw (hS_int.const_mul _)]
    exact integral_mono (hrk.const_mul lam⁻¹) (hgw.add (hS_int.const_mul _)) fun q ↦
      (rkAnalyticPathAction_div_lam_bounds hlam q.1 q.2).2
  refine ⟨?_, ?_⟩
  · have hmul : ((lam : ℝ) : EReal) * realGWOT μ₀ μ₁ ≤
        realQOTStatic (realPathAction (rkLagrangian lam)) μ₀ μ₁ :=
      le_realQOTStatic fun γ hγ _ _ ↦ by
        have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
        exact ((mul_le_mul_of_nonneg_left ((realGWOT_def μ₀ μ₁).symm ▸
          realGeneralStaticQOT_le_of_isCoupling hγ (integrable_gwCost_prod hγ hμ₀ hμ₁))
          (EReal.coe_nonneg.mpr hlam.le)).trans_eq (EReal.coe_mul _ _).symm).trans
          (EReal.coe_le_coe_iff.mpr ((le_inv_mul_iff₀ hlam).mp (hγ_bounds γ hγ).1))
    exact (mul_le_mul_of_nonneg_left hmul
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr hlam.le))).trans_eq' (by
      rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hlam.ne', EReal.coe_one, one_mul])
  · let err : ℝ := lam⁻¹ * (2 + Real.pi ^ 2 / 4) * Cμ
    refine (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot err))
      (Or.inl (EReal.coe_ne_top err))).mp (realGWOT_def μ₀ μ₁ ▸ le_realGeneralStaticQOT
        fun γ hγ _ _ ↦ (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot err))
          (Or.inl (EReal.coe_ne_top err))).mpr ?_)
    have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
    exact ((mul_le_mul_of_nonneg_left (realQOTStatic_le_of_isCoupling hγ (by
        simp_rw [realPathAction_rkLagrangian hdim hlam.le]
        exact integrable_rkAnalyticPathAction_prod hγ hlam.le hμ₀ hμ₁))
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr hlam.le))).trans_eq
      (EReal.coe_mul _ _).symm).trans ((EReal.coe_le_coe_iff.mpr (hγ_bounds γ hγ).2).trans_eq
      (EReal.coe_add _ _))

/-- Convergence $\lim_{\lambda \to +\infty} \lambda^{-1}\mathrm{QOT}_S(\mu_0, \mu_1) =
\mathrm{GW\text{-}OT}(\mu_0, \mu_1)$ in dimension $\ge 2$. -/
theorem tendsto_inv_mul_realQOTStatic_rkLagrangian [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hdim : 2 ≤ Module.finrank ℝ E) (μ₀ μ₁ : Measure E)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hμ₀ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ₀)
    (hμ₁ : Integrable (fun y : E ↦ ‖y‖ ^ 2) μ₁) :
    Tendsto (fun lam : ℝ ↦
        ((lam⁻¹ : ℝ) : EReal) * realQOTStatic (realPathAction (rkLagrangian lam)) μ₀ μ₁)
      atTop (𝓝 (realGWOT μ₀ μ₁)) := by
  let C : ℝ := (2 + Real.pi ^ 2 / 4) * (2 * ((∫ x : E, ‖x‖ ^ 2 ∂μ₀) + ∫ y : E, ‖y‖ ^ 2 ∂μ₁))
  have hgw_ne_top : realGWOT μ₀ μ₁ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) <|
    (realGWOT_def μ₀ μ₁).symm ▸ realGeneralStaticQOT_le_of_isCoupling
      (TauCeti.isCoupling_prod μ₀ μ₁)
      (integrable_gwCost_prod (TauCeti.isCoupling_prod μ₀ μ₁) hμ₀ hμ₁)
  have h_err : Tendsto (fun lam : ℝ ↦ ((lam⁻¹ * C : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) :=
    (continuous_coe_real_ereal.tendsto 0).comp
      (by simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const C)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by
      simpa only [Function.comp_def, add_zero] using (EReal.continuousAt_add
        (p := (realGWOT μ₀ μ₁, (0 : EReal))) (Or.inl hgw_ne_top)
        (Or.inl (ne_of_gt (EReal.bot_lt_zero.trans_le (realGWOT_nonneg μ₀ μ₁))))).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds h_err))
    ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦
      (realQOTStatic_rkLagrangian_div_lam_bounds hdim hlam μ₀ μ₁ hμ₀ hμ₁).1)
    ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ by
      simpa only [mul_assoc] using
        (realQOTStatic_rkLagrangian_div_lam_bounds hdim hlam μ₀ μ₁ hμ₀ hμ₁).2)

/-- Identification of `qotStatic (ennrealRKLagrangian lam) μ₀ μ₁` with `.toENNReal`. -/
theorem qotStatic_ennrealRKLagrangian_eq_toENNReal [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hdim : 2 ≤ Module.finrank ℝ E) {lam : ℝ} (hlam : 0 ≤ lam)
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀]
    (hμ₀ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ₀)
    (hμ₁ : Integrable (fun y : E ↦ ‖y‖ ^ 2) μ₁) :
    qotStatic (ennrealRKLagrangian lam) μ₀ μ₁ =
      (realQOTStatic (realPathAction (rkLagrangian lam)) μ₀ μ₁).toENNReal := by
  rw [qotStatic_eq_generalStaticQOT, generalStaticQOT_def, realQOTStatic_def,
    realGeneralStaticQOT_def]
  refine iInf_coupling_toENNReal_eq _ (realGeneralStaticQOTCost
      fun x₀ x₁ y₀ y₁ ↦ realPathAction (rkLagrangian lam) (x₀, x₁) (y₀, y₁)) _ μ₀ μ₁
    (fun γ _ ↦ integral_nonneg fun q ↦ by
      dsimp only; rw [realPathAction_rkLagrangian hdim hlam]
      exact rkAnalyticPathAction_nonneg hlam _ _)
    (fun γ hγ ↦ by
      have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
      rw [iInf_pos (inferInstance : SFinite γ), iInf_pos (by
        simp_rw [realPathAction_rkLagrangian hdim hlam]
        exact integrable_rkAnalyticPathAction_prod hγ hlam hμ₀ hμ₁)])
    fun γ hγ ↦ ?_
  rw [generalStaticQOTCost_def, realGeneralStaticQOTCost_def]
  simp_rw [realPathAction_rkLagrangian hdim hlam, pathAction_ennrealRKLagrangian hdim hlam]
  exact (ofReal_integral_eq_lintegral_ofReal
    (integrable_rkAnalyticPathAction_prod hγ hlam hμ₀ hμ₁)
    (.of_forall fun q ↦ rkAnalyticPathAction_nonneg hlam q.1 q.2)).symm

omit [InnerProductSpace ℝ E] in
/-- Identification of `generalStaticQOT gwECost μ₀ μ₁` with `(realGWOT μ₀ μ₁).toENNReal`. -/
theorem generalStaticQOT_gwECost_eq_toENNReal [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀]
    (hμ₀ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ₀)
    (hμ₁ : Integrable (fun y : E ↦ ‖y‖ ^ 2) μ₁) :
    generalStaticQOT gwECost μ₀ μ₁ = (realGWOT μ₀ μ₁).toENNReal := by
  rw [generalStaticQOT_def, realGWOT_def, realGeneralStaticQOT_def]
  refine iInf_coupling_toENNReal_eq _ (realGeneralStaticQOTCost gwCost) _ μ₀ μ₁
    (fun γ _ ↦ integral_nonneg fun q ↦ by dsimp only; rw [gwCost_def]; positivity)
    (fun γ hγ ↦ by
      have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
      rw [iInf_pos (inferInstance : SFinite γ), iInf_pos (integrable_gwCost_prod hγ hμ₀ hμ₁)])
    fun γ hγ ↦ ?_
  rw [generalStaticQOTCost_def, realGeneralStaticQOTCost_def,
    ofReal_integral_eq_lintegral_ofReal (integrable_gwCost_prod hγ hμ₀ hμ₁)
      (.of_forall fun q ↦ by dsimp only; rw [gwCost_def]; positivity)]
  exact lintegral_congr_ae (.of_forall fun q ↦ gwECost_eq_ofReal_gwCost q.1.1 q.1.2 q.2.1 q.2.2)

/-- Convergence of `(ENNReal.ofReal lam)⁻¹ * qotStatic (ennrealRKLagrangian lam) μ₀ μ₁` to
`generalStaticQOT gwECost μ₀ μ₁` as $\lambda \to +\infty$ in dimension $\ge 2$. -/
theorem tendsto_inv_mul_qotStatic_ennrealRKLagrangian [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hdim : 2 ≤ Module.finrank ℝ E) (μ₀ μ₁ : Measure E)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hμ₀ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ₀)
    (hμ₁ : Integrable (fun y : E ↦ ‖y‖ ^ 2) μ₁) :
    Tendsto (fun lam : ℝ ↦ (ENNReal.ofReal lam)⁻¹ * qotStatic (ennrealRKLagrangian lam) μ₀ μ₁)
      atTop (𝓝 (generalStaticQOT gwECost μ₀ μ₁)) := by
  have ht := (EReal.continuous_toENNReal.tendsto (realGWOT μ₀ μ₁)).comp
    (tendsto_inv_mul_realQOTStatic_rkLagrangian hdim μ₀ μ₁ hμ₀ hμ₁)
  rw [← generalStaticQOT_gwECost_eq_toENNReal μ₀ μ₁ hμ₀ hμ₁] at ht
  refine ht.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [qotStatic_ennrealRKLagrangian_eq_toENNReal hdim hlam.le μ₀ μ₁ hμ₀ hμ₁,
    EReal.toENNReal_mul (EReal.coe_nonneg.mpr (inv_nonneg.mpr hlam.le)),
    EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
    ← ENNReal.ofReal_inv_of_pos hlam]

/-- Convergence of `(ENNReal.ofReal lam)⁻¹ * qotStatic (ennrealRKLagrangian lam) μ₀ μ₁` to
`TauCeti.gromovWassersteinEDist 2 μ₀ ... ^ (2 : ℝ)` as $\lambda \to +\infty$ in dimension
$\ge 2$. -/
theorem tendsto_inv_mul_qotStatic_ennrealRKLagrangian_gwEDist [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 2 ≤ Module.finrank ℝ E) (μ₀ μ₁ : Measure E)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hμ₀ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ₀)
    (hμ₁ : Integrable (fun y : E ↦ ‖y‖ ^ 2) μ₁) :
    Tendsto (fun lam : ℝ ↦ (ENNReal.ofReal lam)⁻¹ * qotStatic (ennrealRKLagrangian lam) μ₀ μ₁)
      atTop (𝓝 (TauCeti.gromovWassersteinEDist 2 μ₀ (fun p : E × E ↦ dist p.1 p.2)
        μ₁ (fun p : E × E ↦ dist p.1 p.2) ^ (2 : ℝ))) := by
  rw [← generalStaticQOT_gwECost μ₀ μ₁ continuous_dist.aestronglyMeasurable
    continuous_dist.aestronglyMeasurable]
  exact tendsto_inv_mul_qotStatic_ennrealRKLagrangian hdim μ₀ μ₁ hμ₀ hμ₁

end LambdaInftyGWOT

/-! ### Modality Separation (Section 4.2, Eq. (14)) -/

section ModalitySeparation

variable {E₁ E₂ : Type*}

/-- Real-valued modality-separated Lagrangian on `E₁ × E₂`. -/
def realSeparableLagrangian (L₁ : ℝ → E₁ → E₁ → E₁ → E₁ → ℝ)
    (L₂ : ℝ → E₂ → E₂ → E₂ → E₂ → ℝ) (t : ℝ) (x y vx vy : E₁ × E₂) : ℝ :=
  L₁ t x.1 y.1 vx.1 vy.1 + L₂ t x.2 y.2 vx.2 vy.2

@[grind =] theorem realSeparableLagrangian_def (L₁ : ℝ → E₁ → E₁ → E₁ → E₁ → ℝ)
    (L₂ : ℝ → E₂ → E₂ → E₂ → E₂ → ℝ) (t : ℝ) (x y vx vy : E₁ × E₂) :
    realSeparableLagrangian L₁ L₂ t x y vx vy =
      L₁ t x.1 y.1 vx.1 vy.1 + L₂ t x.2 y.2 vx.2 vy.2 := (rfl)

/-- `ℝ≥0∞`-valued modality-separated Lagrangian on `E₁ × E₂`. -/
def separableLagrangian (L₁ : ℝ → E₁ → E₁ → E₁ → E₁ → ℝ≥0∞)
    (L₂ : ℝ → E₂ → E₂ → E₂ → E₂ → ℝ≥0∞) (t : ℝ) (x y vx vy : E₁ × E₂) : ℝ≥0∞ :=
  L₁ t x.1 y.1 vx.1 vy.1 + L₂ t x.2 y.2 vx.2 vy.2

@[grind =] theorem separableLagrangian_def (L₁ : ℝ → E₁ → E₁ → E₁ → E₁ → ℝ≥0∞)
    (L₂ : ℝ → E₂ → E₂ → E₂ → E₂ → ℝ≥0∞) (t : ℝ) (x y vx vy : E₁ × E₂) :
    separableLagrangian L₁ L₂ t x y vx vy =
      L₁ t x.1 y.1 vx.1 vy.1 + L₂ t x.2 y.2 vx.2 vy.2 := (rfl)

variable [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Splitting of `IsTravellingPairCurve` across product modalities `E₁ × E₂`. -/
theorem isTravellingPairCurve_prodMk_iff (z z' : (E₁ × E₂) × (E₁ × E₂))
    (x₁ y₁ : ℝ → E₁) (x₂ y₂ : ℝ → E₂) :
    IsTravellingPairCurve z z' (fun t ↦ (x₁ t, x₂ t)) (fun t ↦ (y₁ t, y₂ t)) ↔
      IsTravellingPairCurve (z.1.1, z.2.1) (z'.1.1, z'.2.1) x₁ y₁ ∧
        IsTravellingPairCurve (z.1.2, z.2.2) (z'.1.2, z'.2.2) x₂ y₂ := by
  simp only [isTravellingPairCurve_iff]
  exact ⟨fun ⟨hx, hy, hx0, hx1, hy0, hy1⟩ ↦
    ⟨⟨contDiff_fst.comp hx, contDiff_fst.comp hy, congrArg Prod.fst hx0, congrArg Prod.fst hx1,
        congrArg Prod.fst hy0, congrArg Prod.fst hy1⟩,
      ⟨contDiff_snd.comp hx, contDiff_snd.comp hy, congrArg Prod.snd hx0, congrArg Prod.snd hx1,
        congrArg Prod.snd hy0, congrArg Prod.snd hy1⟩⟩,
    fun ⟨⟨hx₁, hy₁, hx₁0, hx₁1, hy₁0, hy₁1⟩, ⟨hx₂, hy₂, hx₂0, hx₂1, hy₂0, hy₂1⟩⟩ ↦
      ⟨hx₁.prodMk hx₂, hy₁.prodMk hy₂, Prod.ext hx₁0 hx₂0, Prod.ext hx₁1 hx₂1,
        Prod.ext hy₁0 hy₂0, Prod.ext hy₁1 hy₂1⟩⟩

/-- Time derivative of a product curve `s ↦ (a s, b s)` formed from two `C¹` trajectories. -/
theorem deriv_prodMk_of_contDiff {a : ℝ → E₁} {b : ℝ → E₂} (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) (t : ℝ) : deriv (fun s ↦ (a s, b s)) t = (deriv a t, deriv b t) :=
  ((ha.differentiable one_ne_zero t).hasDerivAt.prodMk
    (hb.differentiable one_ne_zero t).hasDerivAt).deriv

/-- Pair curve action of `separableLagrangian L₁ L₂` splits additively across modalities. -/
theorem pairCurveAction_separableLagrangian [MeasurableSpace E₁] [BorelSpace E₁]
    {L₁ : ℝ → E₁ → E₁ → E₁ → E₁ → ℝ≥0∞} (hL₁ : IsMeasurableLagrangian L₁)
    (L₂ : ℝ → E₂ → E₂ → E₂ → E₂ → ℝ≥0∞) {x₁ y₁ : ℝ → E₁} {x₂ y₂ : ℝ → E₂}
    (hx₁ : ContDiff ℝ 1 x₁) (hx₂ : ContDiff ℝ 1 x₂)
    (hy₁ : ContDiff ℝ 1 y₁) (hy₂ : ContDiff ℝ 1 y₂) :
    pairCurveAction (separableLagrangian L₁ L₂) (fun t ↦ (x₁ t, x₂ t)) (fun t ↦ (y₁ t, y₂ t)) =
      pairCurveAction L₁ x₁ y₁ + pairCurveAction L₂ x₂ y₂ := by
  rw [pairCurveAction_def, pairCurveAction_def, pairCurveAction_def]
  simp_rw [separableLagrangian_def, deriv_prodMk_of_contDiff hx₁ hx₂,
    deriv_prodMk_of_contDiff hy₁ hy₂]
  exact lintegral_add_left (hL₁.comp (measurable_id.prodMk (hx₁.continuous.measurable.prodMk
    (hy₁.continuous.measurable.prodMk
      (((hx₁.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable.prodMk
        ((hy₁.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable))))) _

/-- Modality separation of path actions across `E₁ × E₂`. -/
theorem pathAction_separableLagrangian [MeasurableSpace E₁] [BorelSpace E₁]
    {L₁ : ℝ → E₁ → E₁ → E₁ → E₁ → ℝ≥0∞} (hL₁ : IsMeasurableLagrangian L₁)
    (L₂ : ℝ → E₂ → E₂ → E₂ → E₂ → ℝ≥0∞) (z z' : (E₁ × E₂) × (E₁ × E₂)) :
    pathAction (separableLagrangian L₁ L₂) z z' =
      pathAction L₁ (z.1.1, z.2.1) (z'.1.1, z'.2.1) +
        pathAction L₂ (z.1.2, z.2.2) (z'.1.2, z'.2.2) := by
  refine le_antisymm ?_ (le_pathAction fun x y hxy ↦ ?_)
  · simp only [pathAction_def, ENNReal.iInf_add, ENNReal.add_iInf]
    refine le_iInf₂ fun x₂ y₂ ↦ le_iInf fun h₂ ↦ le_iInf₂ fun x₁ y₁ ↦ le_iInf fun h₁ ↦ ?_
    exact (pathAction_le_pairCurveAction ((isTravellingPairCurve_prodMk_iff z z' x₁ y₁ x₂ y₂).2
      ⟨h₁, h₂⟩)).trans_eq (pairCurveAction_separableLagrangian hL₁ L₂ h₁.1 h₂.1 h₁.2.1 h₂.2.1)
  · have hsplit := (isTravellingPairCurve_prodMk_iff z z' (fun t ↦ (x t).1) (fun t ↦ (y t).1)
      (fun t ↦ (x t).2) (fun t ↦ (y t).2)).1 hxy
    exact (add_le_add (pathAction_le_pairCurveAction (L := L₁) hsplit.1)
      (pathAction_le_pairCurveAction (L := L₂) hsplit.2)).trans_eq
      (pairCurveAction_separableLagrangian hL₁ L₂
        hsplit.1.1 hsplit.2.1 hsplit.1.2.1 hsplit.2.2.1).symm

/-- Concatenation of optimal travelling pair curves `(x₁, y₁)` on `E₁` and `(x₂, y₂)` on `E₂`
yields an optimal travelling pair curve for `separableLagrangian L₁ L₂` whose velocity pair
equals the concatenated component velocities at every `t : ℝ`. -/
theorem optimalTravellingPairCurve_separableLagrangian [MeasurableSpace E₁] [BorelSpace E₁]
    {L₁ : ℝ → E₁ → E₁ → E₁ → E₁ → ℝ≥0∞} (hL₁ : IsMeasurableLagrangian L₁)
    (L₂ : ℝ → E₂ → E₂ → E₂ → E₂ → ℝ≥0∞) {z z' : (E₁ × E₂) × (E₁ × E₂)}
    {x₁ y₁ : ℝ → E₁} {x₂ y₂ : ℝ → E₂}
    (h₁ : IsTravellingPairCurve (z.1.1, z.2.1) (z'.1.1, z'.2.1) x₁ y₁)
    (h₂ : IsTravellingPairCurve (z.1.2, z.2.2) (z'.1.2, z'.2.2) x₂ y₂)
    (hopt₁ : pairCurveAction L₁ x₁ y₁ = pathAction L₁ (z.1.1, z.2.1) (z'.1.1, z'.2.1))
    (hopt₂ : pairCurveAction L₂ x₂ y₂ = pathAction L₂ (z.1.2, z.2.2) (z'.1.2, z'.2.2)) :
    IsTravellingPairCurve z z' (fun t ↦ (x₁ t, x₂ t)) (fun t ↦ (y₁ t, y₂ t)) ∧
      pairCurveAction (separableLagrangian L₁ L₂)
          (fun t ↦ (x₁ t, x₂ t)) (fun t ↦ (y₁ t, y₂ t)) =
        pathAction (separableLagrangian L₁ L₂) z z' ∧
      ∀ t : ℝ, (deriv (fun s ↦ (x₁ s, x₂ s)) t, deriv (fun s ↦ (y₁ s, y₂ s)) t) =
        ((deriv x₁ t, deriv x₂ t), (deriv y₁ t, deriv y₂ t)) := by
  refine ⟨(isTravellingPairCurve_prodMk_iff z z' x₁ y₁ x₂ y₂).2 ⟨h₁, h₂⟩, ?_, fun t ↦ ?_⟩
  · rw [pairCurveAction_separableLagrangian hL₁ L₂ h₁.1 h₂.1 h₁.2.1 h₂.2.1,
      pathAction_separableLagrangian hL₁ L₂ z z', hopt₁, hopt₂]
  · rw [deriv_prodMk_of_contDiff h₁.1 h₂.1 t, deriv_prodMk_of_contDiff h₁.2.1 h₂.2.1 t]

/-- Concatenation of two `IsTravellingPairFamily` witnesses on `E₁` and `E₂`. -/
theorem isTravellingPairFamily_prodMk [MeasurableSpace E₁] [MeasurableSpace E₂]
    {x₁ y₁ : (E₁ × E₁) × (E₁ × E₁) → ℝ → E₁} {x₂ y₂ : (E₂ × E₂) × (E₂ × E₂) → ℝ → E₂}
    (h₁ : IsTravellingPairFamily x₁ y₁) (h₂ : IsTravellingPairFamily x₂ y₂) :
    IsTravellingPairFamily
      (fun q : ((E₁ × E₂) × (E₁ × E₂)) × ((E₁ × E₂) × (E₁ × E₂)) ↦ fun t ↦
        (x₁ ((q.1.1.1, q.1.2.1), (q.2.1.1, q.2.2.1)) t,
          x₂ ((q.1.1.2, q.1.2.2), (q.2.1.2, q.2.2.2)) t))
      (fun q : ((E₁ × E₂) × (E₁ × E₂)) × ((E₁ × E₂) × (E₁ × E₂)) ↦ fun t ↦
        (y₁ ((q.1.1.1, q.1.2.1), (q.2.1.1, q.2.2.1)) t,
          y₂ ((q.1.1.2, q.1.2.2), (q.2.1.2, q.2.2.2)) t)) := by
  let Ω := (((E₁ × E₂) × (E₁ × E₂)) × ((E₁ × E₂) × (E₁ × E₂))) × ℝ
  have hp₁ : Measurable fun r : Ω ↦ (((r.1.1.1.1, r.1.1.2.1), (r.1.2.1.1, r.1.2.2.1)), r.2) :=
    (((measurable_fst.fst.fst.fst.prodMk measurable_fst.fst.snd.fst).prodMk
      (measurable_fst.snd.fst.fst.prodMk measurable_fst.snd.snd.fst))).prodMk measurable_snd
  have hp₂ : Measurable fun r : Ω ↦ (((r.1.1.1.2, r.1.1.2.2), (r.1.2.1.2, r.1.2.2.2)), r.2) :=
    (((measurable_fst.fst.fst.snd.prodMk measurable_fst.fst.snd.snd).prodMk
      (measurable_fst.snd.fst.snd.prodMk measurable_fst.snd.snd.snd))).prodMk measurable_snd
  exact ⟨(h₁.1.comp hp₁).prodMk (h₂.1.comp hp₂), (h₁.2.1.comp hp₁).prodMk (h₂.2.1.comp hp₂),
    fun q ↦ (isTravellingPairCurve_prodMk_iff q.1 q.2 _ _ _ _).2 ⟨h₁.2.2 _, h₂.2.2 _⟩⟩

/-- Optimal trajectory concatenation for modality-separated Lagrangians. -/
theorem hasOptimalTravellingPair_separableLagrangian [MeasurableSpace E₁] [BorelSpace E₁]
    [MeasurableSpace E₂] {L₁ : ℝ → E₁ → E₁ → E₁ → E₁ → ℝ≥0∞} (hL₁ : IsMeasurableLagrangian L₁)
    {L₂ : ℝ → E₂ → E₂ → E₂ → E₂ → ℝ≥0∞} (hopt₁ : HasOptimalTravellingPair L₁)
    (hopt₂ : HasOptimalTravellingPair L₂) :
    HasOptimalTravellingPair (separableLagrangian L₁ L₂) := by
  obtain ⟨x₁, y₁, hfam₁, hact₁⟩ := hopt₁; obtain ⟨x₂, y₂, hfam₂, hact₂⟩ := hopt₂
  refine ⟨_, _, isTravellingPairFamily_prodMk hfam₁ hfam₂, fun q ↦ ?_⟩
  have hc₁ := hfam₁.2.2 ((q.1.1.1, q.1.2.1), (q.2.1.1, q.2.2.1))
  have hc₂ := hfam₂.2.2 ((q.1.1.2, q.1.2.2), (q.2.1.2, q.2.2.2))
  rw [pairCurveAction_separableLagrangian hL₁ L₂ hc₁.1 hc₂.1 hc₁.2.1 hc₂.2.1,
    pathAction_separableLagrangian hL₁ L₂ q.1 q.2, hact₁, hact₂]

/-- Modality separation preserves `IsVelocityConvexLagrangian`. -/
theorem isVelocityConvexLagrangian_separableLagrangian [MeasurableSpace E₁] [MeasurableSpace E₂]
    {L₁ : ℝ → E₁ → E₁ → E₁ → E₁ → ℝ≥0∞} {L₂ : ℝ → E₂ → E₂ → E₂ → E₂ → ℝ≥0∞}
    (h₁ : IsVelocityConvexLagrangian L₁) (h₂ : IsVelocityConvexLagrangian L₂) :
    IsVelocityConvexLagrangian (separableLagrangian L₁ L₂) := by
  obtain ⟨L₀₁, hL₁, hm₁, hc₁, hcvx₁, hpos₁⟩ := h₁
  obtain ⟨L₀₂, hL₂, hm₂, hc₂, hcvx₂, hpos₂⟩ := h₂
  refine ⟨realSeparableLagrangian L₀₁ L₀₂, fun t x y v₁ v₂ ↦ ?_, ?_, fun t x y ↦ ?_,
    fun t x y ↦ ⟨convex_univ, fun u _ w _ a b ha hb hab ↦ ?_⟩,
    fun t x y v₁ v₂ ↦ add_nonneg (hpos₁ t x.1 y.1 v₁.1 v₂.1) (hpos₂ t x.2 y.2 v₁.2 v₂.2)⟩
  · rw [separableLagrangian_def, realSeparableLagrangian_def, hL₁, hL₂,
      ENNReal.ofReal_add (hpos₁ _ _ _ _ _) (hpos₂ _ _ _ _ _)]
  · exact (hm₁.comp (measurable_fst.prodMk (measurable_snd.fst.fst.prodMk
        (measurable_snd.snd.fst.fst.prodMk (measurable_snd.snd.snd.fst.fst.prodMk
          measurable_snd.snd.snd.snd.fst))))).add
      (hm₂.comp (measurable_fst.prodMk (measurable_snd.fst.snd.prodMk
        (measurable_snd.snd.fst.snd.prodMk (measurable_snd.snd.snd.fst.snd.prodMk
          measurable_snd.snd.snd.snd.snd)))))
  · exact ((hc₁ t x.1 y.1).comp (continuous_fst.fst.prodMk continuous_snd.fst)).add
      ((hc₂ t x.2 y.2).comp (continuous_fst.snd.prodMk continuous_snd.snd))
  · have hcv1 := (hcvx₁ t x.1 y.1).2 (mem_univ (u.1.1, u.2.1)) (mem_univ (w.1.1, w.2.1)) ha hb hab
    have hcv2 := (hcvx₂ t x.2 y.2).2 (mem_univ (u.1.2, u.2.2)) (mem_univ (w.1.2, w.2.2)) ha hb hab
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hcv1 hcv2
    change L₀₁ t x.1 y.1 (a • u.1.1 + b • w.1.1) (a • u.2.1 + b • w.2.1) +
        L₀₂ t x.2 y.2 (a • u.1.2 + b • w.1.2) (a • u.2.2 + b • w.2.2) ≤
      a * (L₀₁ t x.1 y.1 u.1.1 u.2.1 + L₀₂ t x.2 y.2 u.1.2 u.2.2) +
        b * (L₀₁ t x.1 y.1 w.1.1 w.2.1 + L₀₂ t x.2 y.2 w.1.2 w.2.2)
    linarith

omit [NormedSpace ℝ E₁] [NormedSpace ℝ E₂] in
/-- Modality separation preserves `IsVelocityCoerciveLagrangian`. -/
theorem isVelocityCoerciveLagrangian_separableLagrangian
    {L₁ : ℝ → E₁ → E₁ → E₁ → E₁ → ℝ≥0∞} {L₂ : ℝ → E₂ → E₂ → E₂ → E₂ → ℝ≥0∞}
    (h₁ : IsVelocityCoerciveLagrangian L₁) (h₂ : IsVelocityCoerciveLagrangian L₂) :
    IsVelocityCoerciveLagrangian (separableLagrangian L₁ L₂) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hle₁⟩ := h₁; obtain ⟨c₂, C₂, hc₂, hC₂, hle₂⟩ := h₂
  refine ⟨max c₁ c₂, max C₁ C₂, (max_lt hc₁.lt_top hc₂.lt_top).ne,
    (max_lt hC₁.lt_top hC₂.lt_top).ne, fun t x y v₁ v₂ ↦ ?_⟩
  rw [show ‖(v₁, v₂)‖ₑ = max ‖(v₁.1, v₂.1)‖ₑ ‖(v₁.2, v₂.2)‖ₑ from by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_max]
    congr 1; simp only [Prod.norm_def]; ac_rfl, separableLagrangian_def]
  exact max_le
    ((hle₁ t x.1 y.1 v₁.1 v₂.1).trans
      (add_le_add (mul_le_mul' (le_max_left c₁ c₂) le_self_add) (le_max_left C₁ C₂)))
    ((hle₂ t x.2 y.2 v₁.2 v₂.2).trans
      (add_le_add (mul_le_mul' (le_max_right c₁ c₂) le_add_self) (le_max_right C₁ C₂)))

end ModalitySeparation

/-! ### Global Scaling Laws and the Spatial–Gene Lagrangian (Appendix B.3) -/

section GlobalScaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scaling a Lagrangian by `c ≠ ⊤` scales `pairCurveAction` by `c`. -/
theorem pairCurveAction_const_mul {c : ℝ≥0∞} (hc_top : c ≠ ⊤)
    (L : ℝ → E → E → E → E → ℝ≥0∞) (x y : ℝ → E) :
    pairCurveAction (fun t x y vx vy ↦ c * L t x y vx vy) x y = c * pairCurveAction L x y := by
  rw [pairCurveAction_def, pairCurveAction_def, lintegral_const_mul' c _ hc_top]

/-- Scaling a Lagrangian by `0 < c < ⊤` scales `pathAction` by `c`. -/
theorem pathAction_const_mul {c : ℝ≥0∞} (hc0 : 0 < c) (hc_top : c ≠ ⊤)
    (L : ℝ → E → E → E → E → ℝ≥0∞) (z z' : E × E) :
    pathAction (fun t x y vx vy ↦ c * L t x y vx vy) z z' = c * pathAction L z z' := by
  simp only [pathAction_def, pairCurveAction_const_mul hc_top,
    ← ENNReal.mul_iInf_of_ne hc0.ne' hc_top]

/-- Scaling a Lagrangian by `0 < c < ⊤` scales `qotStatic` by `c`. -/
theorem qotStatic_const_mul [MeasurableSpace E] {c : ℝ≥0∞} (hc0 : 0 < c) (hc_top : c ≠ ⊤)
    (L : ℝ → E → E → E → E → ℝ≥0∞) (μ₀ μ₁ : Measure E) :
    qotStatic (fun t x y vx vy ↦ c * L t x y vx vy) μ₀ μ₁ = c * qotStatic L μ₀ μ₁ := by
  simp only [qotStatic_def, pathAction_const_mul hc0 hc_top]
  simp_rw [lintegral_const_mul' c _ hc_top, ← ENNReal.mul_iInf_of_ne hc0.ne' hc_top]

/-- Scaling a Lagrangian by `0 < c < ⊤` scales `qotDynamic` by `c`. -/
theorem qotDynamic_const_mul [MeasurableSpace E] {c : ℝ≥0∞} (hc0 : 0 < c) (hc_top : c ≠ ⊤)
    (L : ℝ → E → E → E → E → ℝ≥0∞) (μ₀ μ₁ : Measure E) :
    qotDynamic (fun t x y vx vy ↦ c * L t x y vx vy) μ₀ μ₁ = c * qotDynamic L μ₀ μ₁ := by
  simp only [qotDynamic_def]
  simp_rw [lintegral_const_mul' c _ hc_top, ← ENNReal.mul_iInf_of_ne hc0.ne' hc_top]

/-- Scaling a Lagrangian by `0 < c < ⊤` scales `qotBB` by `c`. -/
theorem qotBB_const_mul [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {c : ℝ≥0∞} (hc0 : 0 < c) (hc_top : c ≠ ⊤)
    (L : ℝ → E → E → E → E → ℝ≥0∞) (μ₀ μ₁ : Measure E) :
    qotBB (fun t x y vx vy ↦ c * L t x y vx vy) μ₀ μ₁ = c * qotBB L μ₀ μ₁ := by
  simp only [qotBB_def]
  simp_rw [lintegral_const_mul' c _ hc_top, ← ENNReal.mul_iInf_of_ne hc0.ne' hc_top]

/-- Scaling by `0 < c < ⊤` preserves `HasOptimalTravellingPair`. -/
theorem hasOptimalTravellingPair_const_mul [MeasurableSpace E] {c : ℝ≥0∞} (hc0 : 0 < c)
    (hc_top : c ≠ ⊤) {L : ℝ → E → E → E → E → ℝ≥0∞} (hopt : HasOptimalTravellingPair L) :
    HasOptimalTravellingPair (fun t x y vx vy ↦ c * L t x y vx vy) := by
  obtain ⟨x, y, hfam, hact⟩ := hopt
  exact ⟨x, y, hfam, fun q ↦ by rw [pairCurveAction_const_mul hc_top,
    pathAction_const_mul hc0 hc_top, hact q]⟩

/-- Scaling by `c ≠ ⊤` preserves `IsVelocityConvexLagrangian`. -/
theorem isVelocityConvexLagrangian_const_mul [MeasurableSpace E] {c : ℝ≥0∞} (hc_top : c ≠ ⊤)
    {L : ℝ → E → E → E → E → ℝ≥0∞} (h : IsVelocityConvexLagrangian L) :
    IsVelocityConvexLagrangian (fun t x y vx vy ↦ c * L t x y vx vy) := by
  obtain ⟨L₀, hL, hm, hcont, hcvx, hpos⟩ := h
  refine ⟨fun t x y vx vy ↦ c.toReal * L₀ t x y vx vy, fun t x y v₁ v₂ ↦ ?_,
    hm.const_mul c.toReal, fun t x y ↦ continuous_const.mul (hcont t x y), fun t x y ↦ ?_,
    fun t x y v₁ v₂ ↦ mul_nonneg ENNReal.toReal_nonneg (hpos t x y v₁ v₂)⟩
  · dsimp only; rw [hL]; nth_rw 1 [← ENNReal.ofReal_toReal hc_top]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  · refine ⟨convex_univ, fun u _ w _ a b ha hb hab ↦ ?_⟩
    have hcv := (hcvx t x y).2 (mem_univ u) (mem_univ w) ha hb hab
    simp only [smul_eq_mul] at hcv ⊢; nlinarith [ENNReal.toReal_nonneg (a := c)]

omit [NormedSpace ℝ E] in
/-- Scaling by `0 < c < ⊤` preserves `IsVelocityCoerciveLagrangian`. -/
theorem isVelocityCoerciveLagrangian_const_mul {c : ℝ≥0∞} (hc0 : 0 < c) (hc_top : c ≠ ⊤)
    {L : ℝ → E → E → E → E → ℝ≥0∞} (h : IsVelocityCoerciveLagrangian L) :
    IsVelocityCoerciveLagrangian (fun t x y vx vy ↦ c * L t x y vx vy) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hle⟩ := h
  refine ⟨c₀ * c⁻¹, C₀, ENNReal.mul_ne_top hc₀ (ENNReal.inv_ne_top.mpr hc0.ne'), hC₀,
    fun t x y v₁ v₂ ↦ (hle t x y v₁ v₂).trans_eq ?_⟩
  rw [mul_assoc, ← mul_assoc c⁻¹ c, ENNReal.inv_mul_cancel hc0.ne' hc_top, one_mul]

end GlobalScaling

section SpatialGeneLagrangian

variable {E_gene E_spatial : Type*}
  [NormedAddCommGroup E_gene] [InnerProductSpace ℝ E_gene]
  [NormedAddCommGroup E_spatial] [InnerProductSpace ℝ E_spatial]

/-- **Spatial–gene modality-separated Lagrangian** pairing gene-expression kinetic energy and
spatial radial-speed interaction. -/
def spatialGeneLagrangian (η_gene lam_gene η_spatial lam_spatial : ℝ) (_ : ℝ)
    (x y vx vy : E_gene × E_spatial) : ℝ :=
  (η_gene * ((1 / 2 : ℝ) * ‖vx.1‖ ^ 2 + (1 / 2 : ℝ) * ‖vy.1‖ ^ 2) +
      lam_gene * radialSpeedSq (x.1 - y.1) (vx.1 - vy.1)) +
    (η_spatial * ((1 / 2 : ℝ) * ‖vx.2‖ ^ 2 + (1 / 2 : ℝ) * ‖vy.2‖ ^ 2) +
      lam_spatial * radialSpeedSq (x.2 - y.2) (vx.2 - vy.2))

@[grind =] theorem spatialGeneLagrangian_def (η_gene lam_gene η_spatial lam_spatial t : ℝ)
    (x y vx vy : E_gene × E_spatial) :
    spatialGeneLagrangian η_gene lam_gene η_spatial lam_spatial t x y vx vy =
      (η_gene * ((1 / 2 : ℝ) * ‖vx.1‖ ^ 2 + (1 / 2 : ℝ) * ‖vy.1‖ ^ 2) +
          lam_gene * radialSpeedSq (x.1 - y.1) (vx.1 - vy.1)) +
        (η_spatial * ((1 / 2 : ℝ) * ‖vx.2‖ ^ 2 + (1 / 2 : ℝ) * ‖vy.2‖ ^ 2) +
          lam_spatial * radialSpeedSq (x.2 - y.2) (vx.2 - vy.2)) := (rfl)

/-- `ℝ≥0∞`-valued spatial–gene modality-separated Lagrangian. -/
def ennrealSpatialGeneLagrangian (η_gene lam_gene η_spatial lam_spatial t : ℝ)
    (x y vx vy : E_gene × E_spatial) : ℝ≥0∞ :=
  ENNReal.ofReal (spatialGeneLagrangian η_gene lam_gene η_spatial lam_spatial t x y vx vy)

@[grind =] theorem ennrealSpatialGeneLagrangian_def (η_gene lam_gene η_spatial lam_spatial t : ℝ)
    (x y vx vy : E_gene × E_spatial) :
    ennrealSpatialGeneLagrangian η_gene lam_gene η_spatial lam_spatial t x y vx vy =
      ENNReal.ofReal (spatialGeneLagrangian η_gene lam_gene η_spatial lam_spatial t x y vx vy) :=
        (rfl)

/-- Specialization of `spatialGeneLagrangian` at `(1, 0, η_spatial, lam_spatial)`. -/
theorem spatialGeneLagrangian_one_zero (η_spatial lam_spatial t : ℝ)
    (x y vx vy : E_gene × E_spatial) :
    spatialGeneLagrangian 1 0 η_spatial lam_spatial t x y vx vy =
      ((1 / 2 : ℝ) * ‖vx.1‖ ^ 2 + (1 / 2 : ℝ) * ‖vy.1‖ ^ 2) +
        (η_spatial * ((1 / 2 : ℝ) * ‖vx.2‖ ^ 2 + (1 / 2 : ℝ) * ‖vy.2‖ ^ 2) +
          lam_spatial * radialSpeedSq (x.2 - y.2) (vx.2 - vy.2)) := by
  rw [spatialGeneLagrangian_def, one_mul, zero_mul, add_zero]

/-- Decomposition of `ennrealSpatialGeneLagrangian η_gene 0 η_spatial lam_spatial` as a
`separableLagrangian` of scaled radial-kinetic Lagrangians. -/
theorem ennrealSpatialGeneLagrangian_eq_separable {η_gene η_spatial lam_spatial : ℝ}
    (hη_gene : 0 < η_gene) (hη_spatial : 0 < η_spatial) (hlam_spatial : 0 ≤ lam_spatial) :
    ennrealSpatialGeneLagrangian (E_gene := E_gene) (E_spatial := E_spatial)
        η_gene 0 η_spatial lam_spatial =
      separableLagrangian
        (fun t x y vx vy ↦ ENNReal.ofReal η_gene * ennrealRKLagrangian 0 t x y vx vy)
        (fun t x y vx vy ↦ ENNReal.ofReal η_spatial *
          ennrealRKLagrangian (lam_spatial / η_spatial) t x y vx vy) := by
  ext t x y vx vy
  rw [ennrealSpatialGeneLagrangian_def, spatialGeneLagrangian_def, zero_mul, add_zero,
    separableLagrangian_def, ennrealRKLagrangian_zero, ennrealRKLagrangian_def, rkLagrangian_def,
    interactionLagrangian_def, ← ENNReal.ofReal_mul hη_gene.le, ← ENNReal.ofReal_mul hη_spatial.le,
    ENNReal.ofReal_add (mul_nonneg hη_gene.le (by positivity))
      (add_nonneg (mul_nonneg hη_spatial.le (by positivity))
        (mul_nonneg hlam_spatial (radialSpeedSq_nonneg _ _)))]
  congr 2; field_simp [hη_spatial.ne']

/-- Specialization of `ennrealSpatialGeneLagrangian` at `(1, 0, η_spatial, lam_spatial)`. -/
theorem ennrealSpatialGeneLagrangian_one_zero {η_spatial lam_spatial : ℝ} (hη : 0 < η_spatial)
    (hlam : 0 ≤ lam_spatial) :
    ennrealSpatialGeneLagrangian (E_gene := E_gene) (E_spatial := E_spatial)
        1 0 η_spatial lam_spatial =
      separableLagrangian (ennrealRKLagrangian 0) (fun t x y vx vy ↦
        ENNReal.ofReal η_spatial * ennrealRKLagrangian (lam_spatial / η_spatial) t x y vx vy) := by
  simpa only [ENNReal.ofReal_one, one_mul] using
    ennrealSpatialGeneLagrangian_eq_separable one_pos hη hlam

/-- Static–dynamic QOT equivalence and BB lower bound for the spatial–gene Lagrangian,
requiring `2 ≤ Module.finrank ℝ E_spatial` and no dimension bound on `E_gene`. -/
theorem qotStatic_eq_qotDynamic_and_ge_qotBB_ennrealSpatialGene
    [FiniteDimensional ℝ E_gene] [FiniteDimensional ℝ E_spatial]
    [MeasurableSpace E_gene] [BorelSpace E_gene]
    [MeasurableSpace E_spatial] [BorelSpace E_spatial]
    (hdim : 2 ≤ Module.finrank ℝ E_spatial)
    {η_gene η_spatial lam_spatial : ℝ} (hη_gene : 0 < η_gene) (hη_spatial : 0 < η_spatial)
    (hlam_spatial : 0 ≤ lam_spatial) (μ₀ : Measure (E_gene × E_spatial)) [IsFiniteMeasure μ₀]
    (μ₁ : Measure (E_gene × E_spatial)) :
    qotStatic (ennrealSpatialGeneLagrangian η_gene 0 η_spatial lam_spatial) μ₀ μ₁ =
        qotDynamic (ennrealSpatialGeneLagrangian η_gene 0 η_spatial lam_spatial) μ₀ μ₁ ∧
      qotBB (ennrealSpatialGeneLagrangian η_gene 0 η_spatial lam_spatial) μ₀ μ₁ ≤
        qotStatic (ennrealSpatialGeneLagrangian η_gene 0 η_spatial lam_spatial) μ₀ μ₁ := by
  rw [ennrealSpatialGeneLagrangian_eq_separable hη_gene hη_spatial hlam_spatial]
  have hc1 := ENNReal.ofReal_pos.mpr hη_gene; have hc2 := ENNReal.ofReal_pos.mpr hη_spatial
  have hlam_div : 0 ≤ lam_spatial / η_spatial := div_nonneg hlam_spatial hη_spatial.le
  have hconv₁ := isVelocityConvexLagrangian_const_mul (c := ENNReal.ofReal η_gene)
    ENNReal.ofReal_ne_top (isVelocityConvexLagrangian_ennrealRKLagrangian (E := E_gene) le_rfl)
  have hconv₂ := isVelocityConvexLagrangian_const_mul (c := ENNReal.ofReal η_spatial)
    ENNReal.ofReal_ne_top (isVelocityConvexLagrangian_ennrealRKLagrangian (E := E_spatial) hlam_div)
  exact qotStatic_eq_qotDynamic_and_ge_qotBB
    (isVelocityConvexLagrangian_separableLagrangian hconv₁ hconv₂)
    (isVelocityCoerciveLagrangian_separableLagrangian
      (isVelocityCoerciveLagrangian_const_mul hc1 ENNReal.ofReal_ne_top
        (isVelocityCoerciveLagrangian_ennrealRKLagrangian (E := E_gene) le_rfl))
      (isVelocityCoerciveLagrangian_const_mul hc2 ENNReal.ofReal_ne_top
        (isVelocityCoerciveLagrangian_ennrealRKLagrangian (E := E_spatial) hlam_div)))
    (hasOptimalTravellingPair_separableLagrangian hconv₁.isMeasurableLagrangian
      (hasOptimalTravellingPair_const_mul hc1 ENNReal.ofReal_ne_top
        (hasOptimalTravellingPair_ennrealRKLagrangian_zero (E := E_gene)))
      (hasOptimalTravellingPair_const_mul hc2 ENNReal.ofReal_ne_top
        (hasOptimalTravellingPair_ennrealRKLagrangian hdim hlam_div))) μ₀ μ₁

/-- Global rescaling equivalence normalizing $\eta_{\mathrm{gene}} = 1$. -/
theorem qotStatic_ennrealSpatialGene_rescaled [MeasurableSpace E_gene] [MeasurableSpace E_spatial]
    {η_gene : ℝ} (hη_gene : 0 < η_gene) (lam_gene η_spatial lam_spatial : ℝ)
    (μ₀ μ₁ : Measure (E_gene × E_spatial)) :
    qotStatic (ennrealSpatialGeneLagrangian η_gene lam_gene η_spatial lam_spatial) μ₀ μ₁ =
      ENNReal.ofReal η_gene *
        qotStatic (ennrealSpatialGeneLagrangian 1 (lam_gene / η_gene)
          (η_spatial / η_gene) (lam_spatial / η_gene)) μ₀ μ₁ := by
  have heq : ennrealSpatialGeneLagrangian (E_gene := E_gene) (E_spatial := E_spatial)
      η_gene lam_gene η_spatial lam_spatial =
      fun t x y vx vy ↦ ENNReal.ofReal η_gene * ennrealSpatialGeneLagrangian 1
        (lam_gene / η_gene) (η_spatial / η_gene) (lam_spatial / η_gene) t x y vx vy := by
    ext t x y vx vy; simp only [ennrealSpatialGeneLagrangian_def, ← ENNReal.ofReal_mul hη_gene.le]
    congr 1; simp only [spatialGeneLagrangian_def, one_mul]; field_simp [hη_gene.ne']
  rw [heq]; exact qotStatic_const_mul (ENNReal.ofReal_pos.mpr hη_gene) ENNReal.ofReal_ne_top _ μ₀ μ₁

end SpatialGeneLagrangian

/-! ### Appendix D.1.3: FGW-OT Comparison and Dynamic Penalization of Pure Rotation -/

section FGWComparison

variable {E : Type*} [NormedAddCommGroup E]

/-- `EReal`-valued static Fused Gromov–Wasserstein (FGW-OT) objective. -/
def fgwStaticCost [MeasurableSpace E] (alpha : ℝ) (μ₀ μ₁ : Measure E) : EReal :=
  ((alpha : ℝ) : EReal) * realGWOT μ₀ μ₁ +
    ((1 - alpha : ℝ) : EReal) * realStaticOT (fun x₀ x₁ : E ↦ ‖x₁ - x₀‖ ^ 2) μ₀ μ₁

@[grind =] theorem fgwStaticCost_def [MeasurableSpace E] (alpha : ℝ) (μ₀ μ₁ : Measure E) :
    fgwStaticCost alpha μ₀ μ₁ = ((alpha : ℝ) : EReal) * realGWOT μ₀ μ₁ +
      ((1 - alpha : ℝ) : EReal) * realStaticOT (fun x₀ x₁ : E ↦ ‖x₁ - x₀‖ ^ 2) μ₀ μ₁ := (rfl)

/-- `ℝ≥0∞`-valued static Fused Gromov–Wasserstein (FGW-OT) objective. -/
def fgwECost [MeasurableSpace E] (alpha : ℝ≥0∞) (μ₀ μ₁ : Measure E) : ℝ≥0∞ :=
  alpha * generalStaticQOT gwECost μ₀ μ₁ +
    (1 - alpha) * staticOT (fun x₀ x₁ : E ↦ edist x₀ x₁ ^ (2 : ℝ)) μ₀ μ₁

@[grind =] theorem fgwECost_def [MeasurableSpace E] (alpha : ℝ≥0∞) (μ₀ μ₁ : Measure E) :
    fgwECost alpha μ₀ μ₁ = alpha * generalStaticQOT gwECost μ₀ μ₁ +
      (1 - alpha) * staticOT (fun x₀ x₁ : E ↦ edist x₀ x₁ ^ (2 : ℝ)) μ₀ μ₁ := (rfl)

/-- For $\alpha \in [0, 1]$ and probability measures with finite second moments, `fgwECost` agrees
with `(fgwStaticCost alpha μ₀ μ₁).toENNReal`. -/
theorem fgwECost_eq_toENNReal_fgwStaticCost [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {alpha : ℝ} (hα0 : 0 ≤ alpha) (hα1 : alpha ≤ 1)
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀]
    (hμ₀ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ₀)
    (hμ₁ : Integrable (fun y : E ↦ ‖y‖ ^ 2) μ₁) :
    fgwECost (ENNReal.ofReal alpha) μ₀ μ₁ = (fgwStaticCost alpha μ₀ μ₁).toENNReal := by
  have hint_sq {γ : Measure (E × E)} (hγ : TauCeti.IsCoupling γ μ₀ μ₁) :
      Integrable (fun p : E × E ↦ ‖p.2 - p.1‖ ^ 2) γ := by
    simpa [mul_assoc] using (integrable_half_norm_sub_sq hγ hμ₀ hμ₁).const_mul 2
  have hot : staticOT (fun x₀ x₁ : E ↦ edist x₀ x₁ ^ (2 : ℝ)) μ₀ μ₁ =
      (realStaticOT (fun x₀ x₁ : E ↦ ‖x₁ - x₀‖ ^ 2) μ₀ μ₁).toENNReal := by
    rw [staticOT_def, realStaticOT_def]
    refine iInf_coupling_toENNReal_eq _ (realStaticOTCost fun x₀ x₁ : E ↦ ‖x₁ - x₀‖ ^ 2)
      _ μ₀ μ₁ (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun γ hγ ↦ by have := hγ.isProbabilityMeasure; rw [iInf_pos (hint_sq hγ)]) fun γ hγ ↦ ?_
    rw [staticOTCost_def, realStaticOTCost_def,
      ofReal_integral_eq_lintegral_ofReal (hint_sq hγ) (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr_ae (.of_forall fun p ↦ by
      dsimp only; rw [edist_dist, dist_eq_norm, norm_sub_rev,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two])
  have hα_nn : (0 : EReal) ≤ ((alpha : ℝ) : EReal) := EReal.coe_nonneg.mpr hα0
  have h1α_nn : (0 : EReal) ≤ ((1 - alpha : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (sub_nonneg.mpr hα1)
  have hot_nn : 0 ≤ realStaticOT (fun x₀ x₁ : E ↦ ‖x₁ - x₀‖ ^ 2) μ₀ μ₁ :=
    le_realStaticOT fun _ _ _ ↦ EReal.coe_nonneg.mpr (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [fgwECost_def, fgwStaticCost_def, generalStaticQOT_gwECost_eq_toENNReal μ₀ μ₁ hμ₀ hμ₁, hot,
    EReal.toENNReal_add (EReal.mul_nonneg hα_nn (realGWOT_nonneg μ₀ μ₁))
      (EReal.mul_nonneg h1α_nn hot_nn),
    EReal.toENNReal_mul hα_nn, EReal.toENNReal_mul h1α_nn,
    EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
    EReal.toReal_coe, EReal.toReal_coe, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hα0]

variable [InnerProductSpace ℝ E]

/-- Closed-form action for pure relative-displacement rotation (`c₁ = c₀`, `‖q₀‖ = ‖q₁‖`). -/
theorem rkAnalyticPathAction_pure_rotation (lam : ℝ) {z z' : E × E}
    (hc : pairBarycenter z.2 z'.2 = pairBarycenter z.1 z'.1)
    (hr : ‖pairRelDisp z.1 z'.1‖ = ‖pairRelDisp z.2 z'.2‖) :
    rkAnalyticPathAction lam z z' = 2 * (1 / 4 + lam) * ‖pairRelDisp z.1 z'.1‖ ^ 2 *
      (1 - Real.cos (rkParamK lam *
        pairRelAngle (pairRelDisp z.1 z'.1) (pairRelDisp z.2 z'.2))) := by
  rw [rkAnalyticPathAction_def, hc, sub_self, norm_zero, zero_pow two_ne_zero, zero_add, ← hr]
  ring

/-- **Strict dynamic penalization of pure relative-displacement rotation**: whenever
`‖q₀‖ = ‖q₁‖` and `q₀ ≠ q₁`, `gwCost = 0 < rkAnalyticPathAction lam z z'` for `lam ≥ 0`. -/
theorem gwCost_rotation_zero_lt_rkAnalyticPathAction {lam : ℝ} (hlam : 0 ≤ lam) {z z' : E × E}
    (hr : ‖pairRelDisp z.1 z'.1‖ = ‖pairRelDisp z.2 z'.2‖)
    (hne : pairRelDisp z.1 z'.1 ≠ pairRelDisp z.2 z'.2) :
    gwCost z.1 z.2 z'.1 z'.2 = 0 ∧ gwCost z.1 z.2 z'.1 z'.2 < rkAnalyticPathAction lam z z' := by
  set q₀ := pairRelDisp z.1 z'.1; set q₁ := pairRelDisp z.2 z'.2
  have hgw0 : gwCost z.1 z.2 z'.1 z'.2 = 0 := by
    rw [gwCost_eq_relDisp_norm_sub_sq]; change (‖q₁‖ - ‖q₀‖) ^ 2 = 0
    rw [hr, sub_self, sq, mul_zero]
  refine ⟨hgw0, ?_⟩; rw [hgw0]
  have hq0_ne : q₀ ≠ 0 := fun h0 ↦
    hne (by rw [h0, norm_eq_zero.mp (by rw [← hr, h0, norm_zero] : ‖q₁‖ = 0)])
  have hq0_pos : 0 < ‖q₀‖ := norm_pos_iff.mpr hq0_ne
  have hq1_ne : q₁ ≠ 0 := by rw [← norm_ne_zero_iff, ← hr]; exact hq0_pos.ne'
  have hdiff_pos : 0 < ‖q₁ - q₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  have hcos_lt : Real.cos (pairRelAngle q₀ q₁) < 1 := by
    rw [cos_pairRelAngle hq0_ne hq1_ne, div_lt_one (by rw [← hr]; positivity)]
    have hq_sq : ‖q₁ - q₀‖ ^ 2 = ‖q₁‖ ^ 2 - 2 * ⟪q₀, q₁⟫ + ‖q₀‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm q₁ q₀]
    nlinarith [hr]
  have hα_pos : 0 < pairRelAngle q₀ q₁ := by
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) (pairRelAngle_nonneg q₀ q₁), Real.cos_zero] at hcos_lt
    exact lt_irrefl 1 hcos_lt
  have hcos_theta_lt : Real.cos (rkParamK lam * pairRelAngle q₀ q₁) < 1 := by
    rw [← Real.cos_zero]; exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨(mul_pos (rkParamK_pos hlam) hα_pos).le, (mul_le_mul (rkParamK_le_one hlam)
        (pairRelAngle_le_pi q₀ q₁) (pairRelAngle_nonneg q₀ q₁) zero_le_one).trans_eq (one_mul _)⟩
      (mul_pos (rkParamK_pos hlam) hα_pos)
  have hlb_rk : 2 * (1 / 4 + lam) * ‖q₀‖ ^ 2 *
      (1 - Real.cos (rkParamK lam * pairRelAngle q₀ q₁)) ≤ rkAnalyticPathAction lam z z' := by
    rw [rkAnalyticPathAction_def]
    change _ ≤ ‖pairBarycenter z.2 z'.2 - pairBarycenter z.1 z'.1‖ ^ 2 +
      (1 / 4 + lam) * (‖q₀‖ ^ 2 + ‖q₁‖ ^ 2 - 2 * ‖q₀‖ * ‖q₁‖ *
        Real.cos (rkParamK lam * pairRelAngle q₀ q₁))
    rw [show ‖q₀‖ ^ 2 + ‖q₁‖ ^ 2 - 2 * ‖q₀‖ * ‖q₁‖ *
        Real.cos (rkParamK lam * pairRelAngle q₀ q₁) =
      2 * ‖q₀‖ ^ 2 * (1 - Real.cos (rkParamK lam * pairRelAngle q₀ q₁)) from by rw [← hr]; ring]
    nlinarith [sq_nonneg ‖pairBarycenter z.2 z'.2 - pairBarycenter z.1 z'.1‖]
  linarith [mul_pos (mul_pos (by positivity : 0 < 2 * (1 / 4 + lam)) (sq_pos_of_pos hq0_pos))
    (sub_pos.mpr hcos_theta_lt)]

/-- First endpoint pair of the explicit 2D pure-rotation witness: $((1, 0), (0, 1))$. -/
def rotationWitnessFst : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (!₂[1, 0], !₂[0, 1])

/-- Second endpoint pair of the explicit 2D pure-rotation witness: $((-1, 0), (0, -1))$. -/
def rotationWitnessSnd : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (!₂[-1, 0], !₂[0, -1])

/-- Explicit 2D witness verifying `gwCost = 0 < rkAnalyticPathAction lam` for all `lam ≥ 0`. -/
theorem rotationWitness_spec {lam : ℝ} (hlam : 0 ≤ lam) :
    pairBarycenter rotationWitnessFst.1 rotationWitnessSnd.1 = 0 ∧
      pairBarycenter rotationWitnessFst.2 rotationWitnessSnd.2 = 0 ∧
      gwCost rotationWitnessFst.1 rotationWitnessFst.2
        rotationWitnessSnd.1 rotationWitnessSnd.2 = 0 ∧
      rkAnalyticPathAction lam rotationWitnessFst rotationWitnessSnd =
        8 * (1 / 4 + lam) * (1 - Real.cos (rkParamK lam * (Real.pi / 2))) ∧
      0 < rkAnalyticPathAction lam rotationWitnessFst rotationWitnessSnd := by
  have hc0 : pairBarycenter rotationWitnessFst.1 rotationWitnessSnd.1 = 0 := by
    ext i; fin_cases i <;> simp [rotationWitnessFst, rotationWitnessSnd, pairBarycenter_def]
  have hc1 : pairBarycenter rotationWitnessFst.2 rotationWitnessSnd.2 = 0 := by
    ext i; fin_cases i <;> simp [rotationWitnessFst, rotationWitnessSnd, pairBarycenter_def]
  have hq0_eq : pairRelDisp rotationWitnessFst.1 rotationWitnessSnd.1 = !₂[2, 0] := by
    ext i; fin_cases i <;> simp [rotationWitnessFst, rotationWitnessSnd, pairRelDisp_def]; norm_num
  have hq1_eq : pairRelDisp rotationWitnessFst.2 rotationWitnessSnd.2 = !₂[0, 2] := by
    ext i; fin_cases i <;> simp [rotationWitnessFst, rotationWitnessSnd, pairRelDisp_def]; norm_num
  have hnq0 : ‖!₂[(2 : ℝ), 0]‖ = 2 := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have hnq1 : ‖!₂[(0 : ℝ), 2]‖ = 2 := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have hr : ‖pairRelDisp rotationWitnessFst.1 rotationWitnessSnd.1‖ =
      ‖pairRelDisp rotationWitnessFst.2 rotationWitnessSnd.2‖ := by rw [hq0_eq, hq1_eq, hnq0, hnq1]
  have hgw := gwCost_rotation_zero_lt_rkAnalyticPathAction hlam hr (by
    rw [hq0_eq, hq1_eq]; intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at this)
  have hα : pairRelAngle (!₂[(2 : ℝ), 0]) (!₂[0, 2]) = Real.pi / 2 := by
    have hin : ⟪!₂[(2 : ℝ), 0], !₂[0, 2]⟫ = 0 := by rw [PiLp.inner_apply]; simp [Fin.sum_univ_two]
    rw [pairRelAngle_def, hin, zero_div, Real.arccos_zero]
  exact ⟨hc0, hc1, hgw.1, by rw [rkAnalyticPathAction_pure_rotation lam (hc1.trans hc0.symm) hr,
    hq0_eq, hq1_eq, hnq0, hα]; ring, hgw.1 ▸ hgw.2⟩

end FGWComparison

/-! ### Appendix D.3: Reduction of TP-DATE at $\lambda = 0$ to OT-CFM -/

section OTCFMReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Dynamic OT reduction**:
`dynamicOT μ₀ μ₁ = (1 / 2) * qotStatic (ennrealRKLagrangian 0) μ₀ μ₁`. -/
theorem dynamicOT_eq_half_qotStatic_rkLagrangian_zero (μ₀ μ₁ : Measure E)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] :
    dynamicOT μ₀ μ₁ = (1 / 2 : ℝ≥0∞) * qotStatic (ennrealRKLagrangian 0) μ₀ μ₁ := by
  rw [qotStatic_ennrealRKLagrangian_zero_eq_two_mul_dynamicOT, one_div, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

private lemma measurable_uncurry_travellingDirac :
    Measurable (Function.uncurry fun p : E × E ↦ travellingDirac p.1 p.2) :=
  (by change Continuous fun r : (E × E) × ℝ ↦ (1 - r.2) • r.1.1 + r.2 • r.1.2; fun_prop :
    Continuous fun r : (E × E) × ℝ ↦ travellingDirac r.1.1 r.1.2 r.2).measurable

private lemma integrable_sub_prod_Ioo (γ : Measure (E × E)) [IsFiniteMeasure γ]
    (hdiff_sq : Integrable (fun p : E × E ↦ ‖p.2 - p.1‖ ^ 2) γ) :
    Integrable (fun r : ℝ × (E × E) ↦ r.2.2 - r.2.1)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod γ) :=
  integrable_of_norm_sq_integrable
    (by fun_prop : Continuous fun r : ℝ × (E × E) ↦ r.2.2 - r.2.1).aestronglyMeasurable
    (hdiff_sq.comp_snd (μ := volume.restrict (Ioo (0 : ℝ) 1)))

private lemma particleMarginalFlow_travellingDirac_prod (γ : Measure (E × E))
    [IsProbabilityMeasure γ] (t : ℝ) :
    particleMarginalFlow (pairMarginalFlow (γ.prod γ) (fun ω ↦ travellingDirac ω.1.1 ω.1.2)
      (fun ω ↦ travellingDirac ω.2.1 ω.2.2)) t = displacementMarginalFlow γ t := by
  have hfst : (γ.prod γ).fst = γ := Measure.fst_prod
  rw [particleMarginalFlow_pairMarginalFlow _ isTravellingPairFamily_travellingDirac t]
  conv_rhs => rw [displacementMarginalFlow_def, ← hfst, Measure.fst]
  exact (Measure.map_map
    ((measurable_uncurry_travellingDirac (E := E)).comp measurable_prodMk_right)
    measurable_fst).symm

private lemma stronglyMeasurable_displacementMarginalVelocity' (γ : Measure (E × E))
    [IsFiniteMeasure γ] : StronglyMeasurable (Function.uncurry (displacementMarginalVelocity γ)) :=
  (measurable_snd (α := ℝ × E)).stronglyMeasurable.integral_condDistrib

private lemma displacementMarginalVelocity_ae_eq_condExp' (γ : Measure (E × E))
    [IsFiniteMeasure γ] (hdiff_int : Integrable (fun r : ℝ × (E × E) ↦ r.2.2 - r.2.1)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod γ)) :
    (fun r : ℝ × (E × E) ↦ displacementMarginalVelocity γ r.1 (travellingDirac r.2.1 r.2.2 r.1))
      =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).prod γ]
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod γ)[fun r : ℝ × (E × E) ↦ r.2.2 - r.2.1 |
        MeasurableSpace.comap (fun r : ℝ × (E × E) ↦ (r.1, travellingDirac r.2.1 r.2.2 r.1))
          inferInstance] :=
  (ProbabilityTheory.condExp_ae_eq_integral_condDistrib'
    (measurable_fst.prodMk
      ((measurable_uncurry_travellingDirac (E := E)).comp measurable_swap)) hdiff_int).symm

private lemma ae_particleMarginalVelocity_eq_displacement {μ₀ μ₁ : Measure E}
    [IsProbabilityMeasure μ₀] {γ : Measure (E × E)} (hγ : TauCeti.IsCoupling γ μ₀ μ₁)
    (hdiff_sq : Integrable (fun p : E × E ↦ ‖p.2 - p.1‖ ^ 2) γ) :
    have : IsFiniteMeasure γ := hγ.isFiniteMeasure; let q := γ.prod γ
    let x : (E × E) × (E × E) → ℝ → E := fun ω ↦ travellingDirac ω.1.1 ω.1.2
    let y : (E × E) × (E × E) → ℝ → E := fun ω ↦ travellingDirac ω.2.1 ω.2.2
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      particleMarginalVelocity (pairMarginalFlow q x y) (pairMarginalVelocity₁ q x y) t
        =ᵐ[displacementMarginalFlow γ t] displacementMarginalVelocity γ t := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  let Ω := (E × E) × (E × E); let q := γ.prod γ
  let x : Ω → ℝ → E := fun ω ↦ travellingDirac ω.1.1 ω.1.2
  let y : Ω → ℝ → E := fun ω ↦ travellingDirac ω.2.1 ω.2.2
  have hxy : IsTravellingPairFamily x y := isTravellingPairFamily_travellingDirac
  have hdisp_t (t : ℝ) : Measurable fun p : E × E ↦ travellingDirac p.1 p.2 t :=
    (measurable_uncurry_travellingDirac (E := E)).comp measurable_prodMk_right
  let μT : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1); let ν := μT.prod q; let ν_γ := μT.prod γ
  have hdiff_cont : Continuous fun r : ℝ × (E × E) ↦ r.2.2 - r.2.1 := by fun_prop
  have hdiff_int := integrable_sub_prod_Ioo γ hdiff_sq
  have hmp_fst : MeasurePreserving (Prod.map id (Prod.fst : Ω → E × E)) ν ν_γ :=
    (MeasurePreserving.id μT).prod ⟨measurable_fst, Measure.fst_prod⟩
  have hx_int : Integrable (fun r : ℝ × Ω ↦ deriv (x r.2) r.1) ν := by
    rw [show (fun r : ℝ × Ω ↦ deriv (x r.2) r.1) = (fun r : ℝ × (E × E) ↦ r.2.2 - r.2.1) ∘
      Prod.map id Prod.fst from funext fun r ↦ by simp [x, deriv_travellingDirac]]
    exact hmp_fst.integrable_comp_of_integrable hdiff_int
  have hy_int : Integrable (fun r : ℝ × Ω ↦ deriv (y r.2) r.1) ν := by
    rw [show (fun r : ℝ × Ω ↦ deriv (y r.2) r.1) = (fun r : ℝ × (E × E) ↦ r.2.2 - r.2.1) ∘
      Prod.map id Prod.snd from funext fun r ↦ by simp [y, deriv_travellingDirac]]
    exact ((MeasurePreserving.id μT).prod
      ⟨measurable_snd, Measure.snd_prod⟩).integrable_comp_of_integrable hdiff_int
  let G₁ : ℝ × Ω → ℝ × E := fun r ↦ (r.1, x r.2 r.1)
  let G₂ : ℝ × Ω → ℝ × (E × E) := fun r ↦ (r.1, (x r.2 r.1, y r.2 r.1))
  let G₀ : ℝ × (E × E) → ℝ × E := fun r ↦ (r.1, travellingDirac r.2.1 r.2.2 r.1)
  have hG₁ : Measurable G₁ := measurable_fst.prodMk (hxy.1.comp measurable_swap)
  have hG₂ : Measurable G₂ := measurable_fst.prodMk ((hxy.1.prodMk hxy.2.1).comp measurable_swap)
  have hG₀ : Measurable G₀ :=
    measurable_fst.prodMk ((measurable_uncurry_travellingDirac (E := E)).comp measurable_swap)
  have hm₁₂ : MeasurableSpace.comap G₁ inferInstance ≤ MeasurableSpace.comap G₂ inferInstance := by
    change MeasurableSpace.comap ((fun z : ℝ × (E × E) ↦ (z.1, z.2.1)) ∘ G₂) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_fst.prodMk measurable_snd.fst).comap_le
  have hu₁_cond := (ae_eq_condExp_pairMarginalVelocity q hxy hx_int hy_int).1
  have hvd_cond := displacementMarginalVelocity_ae_eq_condExp' γ hdiff_int
  have hu₁_sm := stronglyMeasurable_pairMarginalVelocity₁ q x y
  have hvd_sm := stronglyMeasurable_displacementMarginalVelocity' γ
  have hu₁_int : Integrable (fun r ↦ pairMarginalVelocity₁ q x y r.1 (x r.2 r.1, y r.2 r.1)) ν :=
    integrable_condExp.congr hu₁_cond.symm
  have hvd_int : Integrable (fun r : ℝ × (E × E) ↦
      displacementMarginalVelocity γ r.1 (travellingDirac r.2.1 r.2.2 r.1)) ν_γ :=
    integrable_condExp.congr hvd_cond.symm
  have hu₁_slice : ∀ᵐ t ∂μT, Integrable (pairMarginalVelocity₁ q x y t)
      (pairMarginalFlow q x y t) := by
    filter_upwards [hu₁_int.prod_right_ae] with t ht; rw [pairMarginalFlow_def]
    exact (integrable_map_measure
      (hu₁_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
      ((hxy.1.prodMk hxy.2.1).comp measurable_prodMk_right).aemeasurable).2 ht
  have hvd_slice : ∀ᵐ t ∂μT,
      Integrable (displacementMarginalVelocity γ t) (displacementMarginalFlow γ t) := by
    filter_upwards [hvd_int.prod_right_ae] with t ht; rw [displacementMarginalFlow_def]
    exact (integrable_map_measure
      (hvd_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
      (hdisp_t t).aemeasurable).2 ht
  let ρ := displacementMarginalFlow γ
  let vm := particleMarginalVelocity (pairMarginalFlow q x y) (pairMarginalVelocity₁ q x y)
  let vd := displacementMarginalVelocity γ
  have hflow (t : ℝ) : particleMarginalFlow (pairMarginalFlow q x y) t = ρ t :=
    particleMarginalFlow_travellingDirac_prod γ t
  have hvm (t : ℝ) : StronglyMeasurable (vm t) :=
    (measurable_snd (α := E)).stronglyMeasurable.integral_condDistrib
  have hvm_slice : ∀ᵐ t ∂μT, Integrable (vm t) (ρ t) := by
    filter_upwards [hu₁_slice] with t ht; rw [← hflow t]
    exact ⟨(hvm t).aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2
      ((lintegral_enorm_particleMarginalVelocity_le _ t ht).trans_lt ht.2)⟩
  have h_set_eq : ∀ A : Set E, MeasurableSet A → ∀ᵐ t ∂μT,
      (∫ a in A, vm t a ∂(ρ t)) = ∫ a in A, vd t a ∂(ρ t) := by
    intro A hA; let S_A := G₁ ⁻¹' (univ ×ˢ A); let S_A0 := G₀ ⁻¹' (univ ×ˢ A)
    have hSA := hG₁ (MeasurableSet.univ.prod hA); have hSA0 := hG₀ (MeasurableSet.univ.prod hA)
    let f_u := S_A.indicator fun r ↦ pairMarginalVelocity₁ q x y r.1 (x r.2 r.1, y r.2 r.1)
    let f_d := S_A0.indicator fun r ↦ vd r.1 (travellingDirac r.2.1 r.2.2 r.1)
    have h_ae_Fu_Fd : (fun t ↦ ∫ ω, f_u (t, ω) ∂q) =ᵐ[μT] fun t ↦ ∫ p, f_d (t, p) ∂γ := by
      refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
        (hu₁_int.indicator hSA).integral_prod_left (hvd_int.indicator hSA0).integral_prod_left
        fun B hB _ ↦ ?_
      have hcomp_int : (∫ r in G₁ ⁻¹' (B ×ˢ A), deriv (x r.2) r.1 ∂ν) =
          ∫ r in G₀ ⁻¹' (B ×ˢ A), (r.2.2 - r.2.1) ∂ν_γ := by
        rw [show G₁ ⁻¹' (B ×ˢ A) = (Prod.map id Prod.fst) ⁻¹' (G₀ ⁻¹' (B ×ˢ A)) from by
            ext r; simp [G₁, G₀, x],
          show (fun r : ℝ × Ω ↦ deriv (x r.2) r.1) = (fun r : ℝ × (E × E) ↦ r.2.2 - r.2.1) ∘
            Prod.map id Prod.fst from funext fun r ↦ by simp [x, deriv_travellingDirac]]
        exact (setIntegral_map (hG₀ (hB.prod hA)) hdiff_cont.aestronglyMeasurable
          hmp_fst.measurable.aemeasurable).symm.trans (by rw [hmp_fst.map_eq])
      rw [show ∫ t in B, (∫ ω, f_u (t, ω) ∂q) ∂μT = ∫ r in B ×ˢ univ, f_u r ∂ν from by
          simpa using (setIntegral_prod f_u ((hu₁_int.indicator hSA).integrableOn
            (s := B ×ˢ univ))).symm,
        show ∫ t in B, (∫ p, f_d (t, p) ∂γ) ∂μT = ∫ r in B ×ˢ univ, f_d r ∂ν_γ from by
          simpa using (setIntegral_prod f_d ((hvd_int.indicator hSA0).integrableOn
            (s := B ×ˢ univ))).symm,
        setIntegral_indicator hSA, setIntegral_indicator hSA0,
        show (B ×ˢ univ) ∩ S_A = G₁ ⁻¹' (B ×ˢ A) from by ext r; simp [S_A, G₁],
        show (B ×ˢ univ) ∩ S_A0 = G₀ ⁻¹' (B ×ˢ A) from by ext r; simp [S_A0, G₀],
        setIntegral_congr_ae ((hm₁₂.trans hG₂.comap_le) _ ⟨B ×ˢ A, hB.prod hA, rfl⟩)
          (hu₁_cond.mono fun r hr _ ↦ hr),
        setIntegral_condExp hG₂.comap_le hx_int (hm₁₂ _ ⟨B ×ˢ A, hB.prod hA, rfl⟩), hcomp_int,
        setIntegral_congr_ae (hG₀.comap_le _ ⟨B ×ˢ A, hB.prod hA, rfl⟩)
          (hvd_cond.mono fun r hr _ ↦ hr),
        setIntegral_condExp hG₀.comap_le hdiff_int ⟨B ×ˢ A, hB.prod hA, rfl⟩]
    filter_upwards [hu₁_slice, h_ae_Fu_Fd] with t hu₁t hFuFd
    have hFu_eq : ∫ ω, f_u (t, ω) ∂q = ∫ a in A, vm t a ∂(ρ t) := by
      have hmA : MeasurableSet ((fun ω : Ω ↦ x ω t) ⁻¹' A) := measurable_fst ((hdisp_t t) hA)
      rw [show (fun ω ↦ f_u (t, ω)) = ((fun ω ↦ x ω t) ⁻¹' A).indicator
          (fun ω ↦ pairMarginalVelocity₁ q x y t (x ω t, y ω t)) from by
            ext ω; by_cases h : x ω t ∈ A <;> simp [f_u, S_A, G₁, h], integral_indicator hmA,
        show (∫ ω in (fun ω ↦ x ω t) ⁻¹' A, pairMarginalVelocity₁ q x y t (x ω t, y ω t) ∂q) =
          ∫ p in Prod.fst ⁻¹' A, pairMarginalVelocity₁ q x y t p ∂(pairMarginalFlow q x y t) from by
            rw [pairMarginalFlow_def]; exact (setIntegral_map (measurable_fst hA)
              (hu₁_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
              ((hxy.1.prodMk hxy.2.1).comp measurable_prodMk_right).aemeasurable).symm,
        ← setIntegral_condExp measurable_fst.comap_le hu₁t ⟨A, hA, rfl⟩]
      have hcond_eq : (∫ p in Prod.fst ⁻¹' A,
            (pairMarginalFlow q x y t)[pairMarginalVelocity₁ q x y t |
              MeasurableSpace.comap Prod.fst inferInstance] p ∂(pairMarginalFlow q x y t)) =
          ∫ p in Prod.fst ⁻¹' A, vm t p.1 ∂(pairMarginalFlow q x y t) :=
        setIntegral_congr_ae (measurable_fst hA)
          ((particleMarginalVelocity_comp_fst_ae_eq_condExp _ t hu₁t).symm.mono fun _ h _ ↦ h)
      rw [hcond_eq, ← hflow t, particleMarginalFlow_def, Measure.fst]
      exact (setIntegral_map hA (hvm t).aestronglyMeasurable measurable_fst.aemeasurable).symm
    have hFd_eq : ∫ p, f_d (t, p) ∂γ = ∫ a in A, vd t a ∂(ρ t) := by
      dsimp only [ρ]; rw [show (fun p ↦ f_d (t, p)) =
          ((fun p : E × E ↦ travellingDirac p.1 p.2 t) ⁻¹' A).indicator
            (fun p ↦ vd t (travellingDirac p.1 p.2 t)) from by
              ext p; by_cases h : travellingDirac p.1 p.2 t ∈ A <;> simp [f_d, S_A0, G₀, h],
        integral_indicator ((hdisp_t t) hA), displacementMarginalFlow_def]
      exact (setIntegral_map hA (hvd_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
        (hdisp_t t).aemeasurable).symm
    rw [← hFu_eq, ← hFd_eq, hFuFd]
  let ℬ := TopologicalSpace.countableBasis E
  let 𝒜 : Set (Set E) := sInter '' {F : Set (Set E) | F.Finite ∧ F ⊆ ℬ}
  have h𝒜_meas : ∀ A ∈ 𝒜, MeasurableSet A := fun _ ⟨_, ⟨hFf, hFB⟩, he⟩ ↦ he ▸
    (hFf.isOpen_sInter fun _ hU ↦
      TopologicalSpace.isOpen_of_mem_countableBasis (hFB hU)).measurableSet
  have h𝒜_gen : (inferInstance : MeasurableSpace E) = MeasurableSpace.generateFrom 𝒜 := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le h𝒜_meas)
    rw [BorelSpace.measurable_eq (α := E),
      borel_eq_generateFrom_of_subbasis (TopologicalSpace.eq_generateFrom_countableBasis E)]
    exact MeasurableSpace.generateFrom_mono fun U hU ↦
      ⟨{U}, ⟨finite_singleton U, singleton_subset_iff.2 hU⟩, sInter_singleton U⟩
  have h_ae_𝒜 : ∀ᵐ t ∂μT, ∀ A ∈ 𝒜, (∫ a in A, vm t a ∂(ρ t)) = ∫ a in A, vd t a ∂(ρ t) :=
    (ae_ball_iff ((countable_ofPred_finite_subset
      (TopologicalSpace.countable_countableBasis E)).image _)).2 fun A hA ↦
      h_set_eq A (h𝒜_meas A hA)
  filter_upwards [hvm_slice, hvd_slice, h_ae_𝒜] with t hvm_t hvd_t h_eq_𝒜
  have : IsFiniteMeasure (ρ t) := Measure.isFiniteMeasure_map _ _
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hvm_t hvd_t fun s hs _ ↦ ?_
  induction s, hs using MeasurableSpace.induction_on_inter h𝒜_gen
    (by rintro _ ⟨F₁, ⟨hF₁f, hF₁B⟩, rfl⟩ _ ⟨F₂, ⟨hF₂f, hF₂B⟩, rfl⟩ _
        exact ⟨F₁ ∪ F₂, ⟨hF₁f.union hF₂f, union_subset hF₁B hF₂B⟩, sInter_union F₁ F₂⟩) with
  | empty => simp
  | basic A hA => exact h_eq_𝒜 A hA
  | compl s hs ih =>
    rw [setIntegral_compl hs hvm_t, setIntegral_compl hs hvd_t,
      show (∫ a, vm t a ∂(ρ t)) = ∫ a, vd t a ∂(ρ t) by
        simpa using h_eq_𝒜 univ ⟨∅, ⟨finite_empty, empty_subset _⟩, sInter_empty⟩,
      ih (measure_lt_top _ _)]
  | iUnion f hdisj hf ih =>
    rw [integral_iUnion hf hdisj hvm_t.integrableOn, integral_iUnion hf hdisj hvd_t.integrableOn]
    exact tsum_congr fun i ↦ ih i (measure_lt_top _ _)

/-- **OT-CFM equivalence at $\lambda = 0$**: marginal flow, loss equivalence, shared minimizer
`displacementMarginalVelocity`, and a.e. equality with `particleMarginalVelocity`. -/
theorem otCFM_minimizer_eq_displacementMarginalVelocity {μ₀ μ₁ : Measure E}
    [IsProbabilityMeasure μ₀] {γ : Measure (E × E)} (hγ : TauCeti.IsCoupling γ μ₀ μ₁)
    (hdiff_sq : Integrable (fun p : E × E ↦ ‖p.2 - p.1‖ ^ 2) γ) :
    have : IsFiniteMeasure γ := hγ.isFiniteMeasure; let q := γ.prod γ
    let x : (E × E) × (E × E) → ℝ → E := fun ω ↦ travellingDirac ω.1.1 ω.1.2
    let y : (E × E) × (E × E) → ℝ → E := fun ω ↦ travellingDirac ω.2.1 ω.2.2
    (∀ t, particleMarginalFlow (pairMarginalFlow q x y) t = displacementMarginalFlow γ t) ∧
      (∀ v_θ : ℝ → E → E,
        (∀ t ∈ Ioo (0 : ℝ) 1, AEStronglyMeasurable
          (fun p : E × E ↦ ‖v_θ t (travellingDirac p.1 p.2 t) - (p.2 - p.1)‖ ^ 2) γ) →
        displacementCFMLoss γ v_θ = particleCFMLoss q x v_θ) ∧
      (∀ v_θ : ℝ → E → E, Measurable (Function.uncurry v_θ) →
        Integrable (fun r : ℝ × (E × E) ↦
          ‖v_θ r.1 (travellingDirac r.2.1 r.2.2 r.1)‖ ^ 2)
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod γ) →
        displacementCFMLoss γ (displacementMarginalVelocity γ) ≤ displacementCFMLoss γ v_θ ∧
          particleCFMLoss q x (displacementMarginalVelocity γ) ≤ particleCFMLoss q x v_θ) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        particleMarginalVelocity (pairMarginalFlow q x y) (pairMarginalVelocity₁ q x y) t
          =ᵐ[displacementMarginalFlow γ t] displacementMarginalVelocity γ t) := by
  intro _ q x y; have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hloss : ∀ v_θ : ℝ → E → E, (∀ t ∈ Ioo (0 : ℝ) 1, AEStronglyMeasurable
        (fun p : E × E ↦ ‖v_θ t (travellingDirac p.1 p.2 t) - (p.2 - p.1)‖ ^ 2) γ) →
      displacementCFMLoss γ v_θ = particleCFMLoss q x v_θ :=
    fun v_θ hint ↦ displacementCFMLoss_eq_particleCFMLoss_of_fst q γ Measure.fst_prod v_θ hint
  refine ⟨particleMarginalFlow_travellingDirac_prod γ, hloss, fun v_θ hv_m hv_sq ↦ ?_,
    ae_particleMarginalVelocity_eq_displacement hγ hdiff_sq⟩
  have hsub (v : ℝ → E → E) (hv : Measurable (Function.uncurry v)) (t : ℝ) : AEStronglyMeasurable
      (fun p : E × E ↦ ‖v t (travellingDirac p.1 p.2 t) - (p.2 - p.1)‖ ^ 2) γ :=
    ((((hv.comp measurable_prodMk_left).comp
      ((measurable_uncurry_travellingDirac (E := E)).comp measurable_prodMk_right)).sub
      (continuous_snd.sub continuous_fst).measurable).norm.pow_const 2).aestronglyMeasurable
  have hmin := (isMinOn_displacementCFMLoss γ v_θ hv_m hdiff_sq hv_sq).1
  refine ⟨hmin, ?_⟩
  rw [← hloss _ (fun t _ ↦
        hsub _ (stronglyMeasurable_displacementMarginalVelocity' γ).measurable t),
    ← hloss v_θ (fun t _ ↦ hsub _ hv_m t)]
  exact hmin

/-- **OT-CFM optimality**: the displacement flow solves Benamou–Brenier dynamic OT when
`γ ∈ Π(μ₀, μ₁)` is an optimal quadratic OT coupling with finite second displacement moment. -/
theorem otCFM_attains_dynamicOT_of_isOptimalCoupling {μ₀ μ₁ : Measure E}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {γ : Measure (E × E)} (hγ : TauCeti.IsCoupling γ μ₀ μ₁)
    (hopt : staticOTCost (fun x₀ x₁ : E ↦ edist x₀ x₁ ^ (2 : ℝ)) γ =
      staticOT (fun x₀ x₁ : E ↦ edist x₀ x₁ ^ (2 : ℝ)) μ₀ μ₁)
    (hdiff_sq : Integrable (fun p : E × E ↦ ‖p.2 - p.1‖ ^ 2) γ) :
    have : IsFiniteMeasure γ := hγ.isFiniteMeasure
    TauCeti.IsContinuityEquation (displacementMarginalFlow γ) (displacementMarginalVelocity γ) 0 1 ∧
      displacementMarginalFlow γ 0 = μ₀ ∧ displacementMarginalFlow γ 1 = μ₁ ∧
      (1 / 2 : ℝ≥0∞) * ∫⁻ t in Ioo (0 : ℝ) 1,
          ∫⁻ x, ‖displacementMarginalVelocity γ t x‖ₑ ^ (2 : ℝ) ∂(displacementMarginalFlow γ t) =
        dynamicOT μ₀ μ₁ := by
  intro _; have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  let μT : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1); let ν_γ := μT.prod γ
  have hdisp_m := measurable_uncurry_travellingDirac (E := E)
  have hint_len : ∫⁻ p : E × E, (∫⁻ _ in Ioo (0 : ℝ) 1, ‖p.2 - p.1‖ₑ) ∂γ < ⊤ := by
    simp_rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
    exact (integrable_of_norm_sq_integrable
      (continuous_snd.sub continuous_fst).aestronglyMeasurable hdiff_sq).2
  obtain ⟨v, hce, hv, -⟩ := TauCeti.exists_isContinuityEquation_map γ
    (γ := fun p : E × E ↦ travellingDirac p.1 p.2) (V := fun p : E × E ↦ fun _ : ℝ ↦ p.2 - p.1)
    (a := 0) (b := 1) hdisp_m
    (by fun_prop : Continuous fun r : (E × E) × ℝ ↦ r.1.2 - r.1.1).measurable
    (.of_forall fun p ↦
      (contDiff_travellingDirac p.1 p.2).contDiffOn.absolutelyContinuousOnInterval)
    (.of_forall fun p ↦ .of_forall fun t _ ↦ hasDerivAt_travellingDirac p.1 p.2 t) hint_len
  let G₀ : ℝ × (E × E) → ℝ × E := fun r ↦ (r.1, travellingDirac r.2.1 r.2.2 r.1)
  have hG₀ : Measurable G₀ := measurable_fst.prodMk (hdisp_m.comp measurable_swap)
  have hvd_sm := stronglyMeasurable_displacementMarginalVelocity' γ
  have hvd_comp :=
    displacementMarginalVelocity_ae_eq_condExp' γ (integrable_sub_prod_Ioo γ hdiff_sq)
  have hce_d : TauCeti.IsContinuityEquation (displacementMarginalFlow γ)
      (displacementMarginalVelocity γ) 0 1 := by
    have hcongr := hce.congr hvd_sm.measurable (by
      rw [← ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [Measure.ae_ae_of_ae_prod (hv ▸ hvd_comp.symm)] with t ht
      exact (ae_map_iff (hdisp_m.comp measurable_prodMk_right).aemeasurable
        (measurableSet_eq_fun (hce.measurable_velocity.comp measurable_prodMk_left)
          (hvd_sm.measurable.comp measurable_prodMk_left))).2 ht)
    rwa [show (fun t ↦ γ.map (fun p : E × E ↦ travellingDirac p.1 p.2 t)) =
      displacementMarginalFlow γ from funext fun t ↦ (displacementMarginalFlow_def γ t).symm] at
      hcongr
  have h0 : displacementMarginalFlow γ 0 = μ₀ := by
    rw [displacementMarginalFlow_def, show (fun p : E × E ↦ travellingDirac p.1 p.2 0) = Prod.fst
      from funext fun p ↦ travellingDirac_zero p.1 p.2, ← Measure.fst]; exact hγ.fst_eq
  have h1 : displacementMarginalFlow γ 1 = μ₁ := by
    rw [displacementMarginalFlow_def, show (fun p : E × E ↦ travellingDirac p.1 p.2 1) = Prod.snd
      from funext fun p ↦ travellingDirac_one p.1 p.2, ← Measure.snd]; exact hγ.snd_eq
  let ν : ℝ → FiniteMeasure E := fun t ↦ ⟨displacementMarginalFlow γ t, by
    rw [displacementMarginalFlow_def]; infer_instance⟩
  have hν_cont : Continuous ν := by
    rw [FiniteMeasure.continuous_iff_forall_continuous_integral]; intro f
    simp_rw [show ∀ t, (∫ x, f x ∂((ν t : FiniteMeasure E) : Measure E)) =
        ∫ p, f (travellingDirac p.1 p.2 t) ∂γ from fun t ↦ by
      change (∫ x, f x ∂(displacementMarginalFlow γ t)) = _; rw [displacementMarginalFlow_def]
      exact integral_map (hdisp_m.comp measurable_prodMk_right).aemeasurable
        f.continuous.aestronglyMeasurable]
    exact continuous_of_dominated (bound := fun _ ↦ ‖f‖)
      (fun t ↦ f.continuous.comp_aestronglyMeasurable
        (hdisp_m.comp measurable_prodMk_right).aestronglyMeasurable)
      (fun _ ↦ .of_forall fun p ↦ f.norm_coe_le_norm _) (integrable_const _)
      (.of_forall fun p ↦ f.continuous.comp (contDiff_travellingDirac p.1 p.2 (n := 1)).continuous)
  refine ⟨hce_d, h0, h1, le_antisymm ?_ (by
    rw [dynamicOT_def]
    exact sInf_le ⟨ν, displacementMarginalVelocity γ, hce_d, hν_cont.continuousOn, h0, h1, rfl⟩)⟩
  calc (1 / 2 : ℝ≥0∞) * ∫⁻ t in Ioo (0 : ℝ) 1,
        ∫⁻ x, ‖displacementMarginalVelocity γ t x‖ₑ ^ (2 : ℝ) ∂(displacementMarginalFlow γ t)
      = (1 / 2 : ℝ≥0∞) * ∫⁻ r : ℝ × (E × E),
          ‖displacementMarginalVelocity γ r.1 (travellingDirac r.2.1 r.2.2 r.1)‖ₑ ^ (2 : ℝ)
            ∂ν_γ := by
        congr 1
        have hslice (t : ℝ) : (∫⁻ x, ‖displacementMarginalVelocity γ t x‖ₑ ^ (2 : ℝ)
            ∂(displacementMarginalFlow γ t)) = ∫⁻ p : E × E,
            ‖displacementMarginalVelocity γ t (travellingDirac p.1 p.2 t)‖ₑ ^ (2 : ℝ) ∂γ := by
          rw [displacementMarginalFlow_def]
          exact lintegral_map ((hvd_sm.measurable.comp measurable_prodMk_left).eNorm.pow_const 2)
            (hdisp_m.comp measurable_prodMk_right)
        simp_rw [hslice]
        exact (lintegral_prod _ ((hvd_sm.measurable.comp hG₀).eNorm.pow_const 2).aemeasurable).symm
    _ ≤ (1 / 2 : ℝ≥0∞) * ∫⁻ r : ℝ × (E × E), ‖r.2.2 - r.2.1‖ₑ ^ (2 : ℝ) ∂ν_γ := mul_le_mul_right
        ((lintegral_congr_ae (hvd_comp.mono fun r hr ↦ congrArg (‖·‖ₑ ^ (2 : ℝ)) hr)).trans_le
          (TauCeti.MeasureTheory.lintegral_enorm_condExp_rpow_le (μ := ν_γ)
            (m := MeasurableSpace.comap G₀ inferInstance) _ (by norm_num : (1 : ℝ) ≤ 2))) _
    _ = (1 / 2 : ℝ≥0∞) * staticOTCost (fun x₀ x₁ : E ↦ edist x₀ x₁ ^ (2 : ℝ)) γ := by
        congr 1
        rw [lintegral_prod _ ((by fun_prop : Continuous fun r : ℝ × (E × E) ↦
              r.2.2 - r.2.1).measurable.eNorm.pow_const 2).aemeasurable,
          show (fun _ : ℝ ↦ ∫⁻ p : E × E, ‖p.2 - p.1‖ₑ ^ (2 : ℝ) ∂γ) =
            fun _ ↦ staticOTCost (fun x₀ x₁ : E ↦ edist x₀ x₁ ^ (2 : ℝ)) γ from funext fun _ ↦ by
              rw [staticOTCost_def]; exact lintegral_congr_ae (.of_forall fun p ↦ by
                dsimp only; rw [← eNorm_sub_rev p.1 p.2, ← eDist_eq_eNorm_sub]),
          setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
    _ = dynamicOT μ₀ μ₁ := by rw [hopt,
        staticOT_edist_sq_eq_wassersteinEDist_sq measurable_edist,
        dynamicOT_eq_half_wassersteinEDist_sq]

end OTCFMReduction

end Papers.arxiv_2609_20008
