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
public import «Papers».arxiv_2609_20008.RKPathOptimality
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
/-!
# Pure-Distortion GW-OT and 1D Reductions (Appendix D.1.2 & D.1.4)

Formalization of Appendix D.1.2 (pure-distortion standard GW-OT in dimension $d \ge 2$ and
rotational non-uniqueness, Eqs. (98)–(100)) and Appendix D.1.4 (1D GW-OT and radial-kinetic
reductions on `E = ℝ`, Eqs. (105)–(106)) of Junda Ying, Zhiwei Zeng, Peijie Zhou, and Lei Zhang,
*Dynamic Generalized Gromov-Wasserstein Optimal Transport* (`arXiv:2609.20008v2`), under standard
Lean axioms.

## Main declarations

* **Appendix D.1.2:** `pureRadialLagrangian`, `ennrealPureRadialLagrangian`,
  `convexOn_pureRadialLagrangian`, `isVelocityConvexLagrangian_ennrealPureRadialLagrangian`,
  `gwCost_le_realPairCurveAction_pureRadialLagrangian`, `pureRadialRotRelCurve`,
  `pureRadialRotPairFst`, `pureRadialRotPairSnd`, `realPathAction_pureRadialLagrangian`,
  `realPathAction_pureRadialLagrangian_eq_norm_sub_sq`, `pathAction_ennrealPureRadialLagrangian`,
  `hasOptimalTravellingPair_ennrealPureRadialLagrangian`,
  `qotStatic_ennrealPureRadialLagrangian_eq_gwOT`,
  `qotStatic_ennrealPureRadialLagrangian_eq_gromovWassersteinEDist`,
  `realQOTStatic_pureRadialLagrangian`, `qotStatic_ennrealPureRadialLagrangian_eq_qotDynamic`,
  `pureRadialLagrangian_rotation_nonunique`.
* **Appendix D.1.4:** `countable_isolated_zero_set`, `radialSpeedSq_deriv_ae_eq_sq_real`,
  `realPairCurveAction_radialSpeedSq_real`, `realPathAction_radialSpeedSq_real`,
  `oneDim_radialSpeed_eq_gwCost_iff`, `realPathAction_rkLagrangian_real`,
  `rkAnalyticPathAction_lt_realPathAction_rkLagrangian_real`.
-/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace Papers.arxiv_2609_20008
section ActionHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma cont_deriv {f : ℝ → E} (hf : ContDiff ℝ 1 f) : Continuous (deriv f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
private lemma intervalIntegral_eq_of_eqOn_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfg : Set.EqOn f g (Set.Ioo a b)) : ∫ t in a..b, f t = ∫ t in a..b, g t := by
  simp_rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo hfg
private theorem realPathAction_eq_of_attained {L : ℝ → E → E → E → E → ℝ} {z z' : E × E} {a : ℝ}
    (hlb : ∀ x y, IsTravellingPairCurve z z' x y → a ≤ realPairCurveAction L x y) {x₀ y₀ : ℝ → E}
    (h0 : IsTravellingPairCurve z z' x₀ y₀) (heq : realPairCurveAction L x₀ y₀ = a) :
    realPathAction L z z' = a :=
  le_antisymm ((realPathAction_le_of_isTravellingPairCurve h0
    ⟨a, fun _ ⟨p, h, hp⟩ ↦ hp ▸ hlb p.1 p.2 h⟩).trans_eq heq)
    (le_csInf ⟨_, ⟨(x₀, y₀), h0, rfl⟩⟩ fun _ ⟨p, h, hp⟩ ↦ hp ▸ hlb p.1 p.2 h)
private theorem pathAction_ofReal_eq_ofReal_realPathAction {L₀ : ℝ → E → E → E → E → ℝ}
    (hnn : ∀ t x y vx vy, 0 ≤ L₀ t x y vx vy)
    (hlift : ∀ {z z' : E × E} {x y : ℝ → E}, IsTravellingPairCurve z z' x y →
      ENNReal.ofReal (realPairCurveAction L₀ x y) =
        pairCurveAction (fun t x y vx vy ↦ ENNReal.ofReal (L₀ t x y vx vy)) x y)
    (z z' : E × E) : pathAction (fun t x y vx vy ↦ ENNReal.ofReal (L₀ t x y vx vy)) z z' =
      ENNReal.ofReal (realPathAction L₀ z z') := by
  let S : Set ℝ := (fun p : (ℝ → E) × (ℝ → E) ↦ realPairCurveAction L₀ p.1 p.2) ''
    {p | IsTravellingPairCurve z z' p.1 p.2}
  have hact_nn {x y : ℝ → E} : 0 ≤ realPairCurveAction L₀ x y :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ hnn _ _ _ _ _
  have hne_s : S.Nonempty := ⟨_, ⟨(_, _), isTravellingPairCurve_travellingDirac z z', rfl⟩⟩
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_)
    (le_pathAction fun x y h ↦ (hlift h).symm ▸ ENNReal.ofReal_le_ofReal
      (realPathAction_le_of_isTravellingPairCurve h ⟨0, by rintro _ ⟨_, _, rfl⟩; exact hact_nn⟩))
  obtain ⟨_, ⟨⟨x, y⟩, h, rfl⟩, hxy⟩ :=
    exists_lt_of_csInf_lt hne_s (lt_add_of_pos_right (sInf S) (NNReal.coe_pos.mpr hδ))
  have hnn_s : 0 ≤ realPathAction L₀ z z' := le_csInf hne_s (by rintro _ ⟨_, _, rfl⟩; exact hact_nn)
  refine (pathAction_le_pairCurveAction h).trans ?_
  rw [← hlift h, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hnn_s δ.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal hxy.le
end ActionHelpers
section FallbackOrth
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private theorem rkFallbackOrth_spec' (hdim : 2 ≤ Module.finrank ℝ E) (q₀ : E) :
    ‖rkFallbackOrth hdim q₀‖ = 1 ∧ ⟪q₀, rkFallbackOrth hdim q₀⟫ = 0 := by
  classical
  let b := stdOrthonormalBasis ℝ E; let d := Module.finrank ℝ E
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  let e₁ := ‖q₀‖⁻¹ • q₀; let w₀ := b i₀ - ⟪b i₀, e₁⟫ • e₁; let w₁ := b i₁ - ⟪b i₁, e₁⟫ • e₁
  let w := if w₀ ≠ 0 then w₀ else w₁; have hval : rkFallbackOrth hdim q₀ = ‖w‖⁻¹ • w := rfl
  by_cases hq0 : q₀ = 0
  · subst hq0; have hn := b.orthonormal.1 i₀
    have hw : w = b i₀ := by
      simp [w, w₀, e₁, norm_ne_zero_iff.mp (by rw [hn]; norm_num : ‖b i₀‖ ≠ 0)]
    rw [hval, hw, hn, inv_one, one_smul, inner_zero_left]; exact ⟨hn, rfl⟩
  · have hr0 := norm_pos_iff.mpr hq0
    have he₁ : ‖e₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), inv_mul_cancel₀ hr0.ne']
    have he1_sq : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    have hw_orth : ⟪e₁, w⟫ = 0 := by
      have ho (u : E) : ⟪e₁, u - ⟪u, e₁⟫ • e₁⟫ = 0 := by
        rw [inner_sub_right, inner_smul_right, he1_sq, mul_one, real_inner_comm, sub_self]
      dsimp only [w]; split_ifs <;> exact ho _
    have hw_ne : w ≠ 0 := by
      dsimp only [w]; split_ifs with h0; · exact h0
      intro h1; have h0' := eq_of_sub_eq_zero (not_not.mp h0); have h1' := eq_of_sub_eq_zero h1
      have hn (i) (hi : b i = ⟪b i, e₁⟫ • e₁) : |⟪b i, e₁⟫| = 1 := by
        have h := b.orthonormal.1 i; rwa [hi, norm_smul, he₁, mul_one, Real.norm_eq_abs] at h
      have h01 : ⟪⟪b i₀, e₁⟫ • e₁, ⟪b i₁, e₁⟫ • e₁⟫ = 0 := by
        rw [← h0', ← h1']; exact b.orthonormal.2 (by simp [i₀, i₁])
      rw [inner_smul_left (x := e₁), inner_smul_right (y := e₁), RCLike.conj_to_real,
        he1_sq, mul_one] at h01
      rcases mul_eq_zero.mp h01 with hc | hc
      · exact absurd (hn i₀ h0') (by simp [hc])
      · exact absurd (hn i₁ h1') (by simp [hc])
    refine ⟨by rw [hval, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)], ?_⟩
    rw [hval, show q₀ = ‖q₀‖ • e₁ from by simp [e₁, smul_smul, mul_inv_cancel₀ hr0.ne'],
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, hw_orth, mul_zero, mul_zero]
end FallbackOrth
/-! ### Appendix D.1.2: Pure-Distortion Standard GW-OT in Dimension $d \ge 2$ -/
section PureRadialGW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Pure-distortion radial-speed Lagrangian $|\frac{\mathrm{d}}{\mathrm{d}t}\|x_t - y_t\||^2$. -/
def pureRadialLagrangian (_ : ℝ) (x y vx vy : E) : ℝ := radialSpeedSq (x - y) (vx - vy)
@[grind =] theorem pureRadialLagrangian_def (t : ℝ) (x y vx vy : E) :
    pureRadialLagrangian t x y vx vy = radialSpeedSq (x - y) (vx - vy) := by rfl
/-- `ℝ≥0∞`-valued pure-distortion radial-speed Lagrangian. -/
def ennrealPureRadialLagrangian (t : ℝ) (x y vx vy : E) : ℝ≥0∞ :=
  ENNReal.ofReal (pureRadialLagrangian t x y vx vy)
@[grind =] theorem ennrealPureRadialLagrangian_def (t : ℝ) (x y vx vy : E) :
    ennrealPureRadialLagrangian t x y vx vy = ENNReal.ofReal (radialSpeedSq (x - y) (vx - vy)) := by
  rfl
theorem pureRadialLagrangian_nonneg (t : ℝ) (x y vx vy : E) :
    0 ≤ pureRadialLagrangian t x y vx vy := radialSpeedSq_nonneg _ _
theorem pureRadialLagrangian_zero_vel (t : ℝ) (x y : E) :
    pureRadialLagrangian t x y 0 0 = 0 := by simp [pureRadialLagrangian_def]
/-- Velocity convexity of `pureRadialLagrangian t x y` on `Set.univ`. -/
theorem convexOn_pureRadialLagrangian (t : ℝ) (x y : E) :
    ConvexOn ℝ Set.univ (fun v : E × E ↦ pureRadialLagrangian t x y v.1 v.2) := by
  refine ⟨convex_univ, fun u _ w _ a b ha hb hab ↦ ?_⟩; dsimp only [pureRadialLagrangian]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  rw [show (a • u.1 + b • w.1) - (a • u.2 + b • w.2) =
    a • (u.1 - u.2) + b • (w.1 - w.2) from by module]
  exact (convexOn_radialSpeedSq (x - y)).2 trivial trivial ha hb hab
/-- Velocity convexity (`IsVelocityConvexLagrangian`) of `ennrealPureRadialLagrangian`. -/
theorem isVelocityConvexLagrangian_ennrealPureRadialLagrangian [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] :
    IsVelocityConvexLagrangian (E := E) (ennrealPureRadialLagrangian (E := E)) :=
  ⟨pureRadialLagrangian (E := E), fun _ _ _ _ _ ↦ rfl,
    (((continuous_fst.inner continuous_snd).measurable.div
      continuous_fst.norm.measurable).pow_const 2).comp (Continuous.measurable (by fun_prop :
        Continuous fun w : ℝ × E × E × E × E ↦ (w.2.1 - w.2.2.1, w.2.2.2.1 - w.2.2.2.2))),
    fun _ x y ↦ by change Continuous fun v : E × E ↦ (⟪x - y, v.1 - v.2⟫ / ‖x - y‖) ^ 2; fun_prop,
    convexOn_pureRadialLagrangian, pureRadialLagrangian_nonneg⟩
private lemma intervalIntegrable_pureRadial {x y : ℝ → E} (hx : ContDiff ℝ 1 x)
    (hy : ContDiff ℝ 1 y) : IntervalIntegrable
      (fun t ↦ pureRadialLagrangian t (x t) (y t) (deriv x t) (deriv y t)) volume 0 1 := by
  have hq : Continuous fun t ↦ x t - y t := hx.continuous.sub hy.continuous
  have hdq : Continuous fun t ↦ deriv x t - deriv y t := (cont_deriv hx).sub (cont_deriv hy)
  exact ((hdq.norm.pow 2).intervalIntegrable 0 1).mono_fun'
    ((((hq.inner hdq).measurable).div hq.norm.measurable).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun t ↦ (Real.norm_of_nonneg (pureRadialLagrangian_nonneg t _ _ _ _)).trans_le
      (radialSpeedSq_le_norm_sq _ _))
/-- Unconditional lower bound on `realPairCurveAction pureRadialLagrangian`. -/
theorem gwCost_le_realPairCurveAction_pureRadialLagrangian {z z' : E × E} {x y : ℝ → E}
    (h : IsTravellingPairCurve z z' x y) :
    gwCost z.1 z.2 z'.1 z'.2 ≤ realPairCurveAction pureRadialLagrangian x y := by
  have hkx : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 + (1 / 2 : ℝ) * ‖deriv y t‖ ^ 2) volume 0 1 :=
    ((continuous_const.mul ((cont_deriv h.1).norm.pow 2)).add
      (continuous_const.mul ((cont_deriv h.2.1).norm.pow 2))).intervalIntegrable 0 1
  have hrad := intervalIntegrable_pureRadial h.1 h.2.1
  set K := ∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 + (1 / 2 : ℝ) * ‖deriv y t‖ ^ 2
  refine ge_of_tendsto (by simpa using (tendsto_inv_atTop_zero.mul_const K).add tendsto_const_nhds)
    ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ ?_)
  have hact : realPairCurveAction (rkLagrangian lam) x y =
      K + lam * realPairCurveAction pureRadialLagrangian x y := by
    rw [realPairCurveAction_def, realPairCurveAction_def]
    simp_rw [rkLagrangian_def, interactionLagrangian_def,
      show ∀ t, radialSpeedSq (x t - y t) (deriv x t - deriv y t) =
        pureRadialLagrangian t (x t) (y t) (deriv x t) (deriv y t) from fun _ ↦ rfl]
    rw [intervalIntegral.integral_add hkx (hrad.const_mul lam), intervalIntegral.integral_const_mul]
  have h1 := ((gwCost_mul_le_rkAnalyticPathAction hlam.le z z').trans
    (rkAnalyticPathAction_le_realPairCurveAction hlam.le h)).trans_eq hact
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hlam).le
  have hgw_nn : 0 ≤ gwCost z.1 z.2 z'.1 z'.2 := by rw [gwCost_def]; positivity
  have h3 : gwCost z.1 z.2 z'.1 z'.2 ≤ lam⁻¹ * ((1 / 4 + lam) * gwCost z.1 z.2 z'.1 z'.2) := by
    rw [le_inv_mul_iff₀ hlam]; nlinarith
  exact h3.trans (h2.trans_eq (by
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]))
/-- Unconditional lower bound `gwCost z.1 z.2 z'.1 z'.2 ≤ realPathAction pureRadialLagrangian`. -/
theorem gwCost_le_realPathAction_pureRadialLagrangian (z z' : E × E) :
    gwCost z.1 z.2 z'.1 z'.2 ≤ realPathAction pureRadialLagrangian z z' :=
  le_csInf ⟨_, ⟨(_, _), isTravellingPairCurve_travellingDirac z z', rfl⟩⟩
    fun _ ⟨_, h, hp⟩ ↦ hp ▸ gwCost_le_realPairCurveAction_pureRadialLagrangian h
/-- Exact lift `ENNReal.ofReal (realPairCurveAction pureRadialLagrangian x y) = pairCurveAction`. -/
theorem ofReal_realPairCurveAction_pureRadialLagrangian {z z' : E × E} {x y : ℝ → E}
    (h : IsTravellingPairCurve z z' x y) :
    ENNReal.ofReal (realPairCurveAction pureRadialLagrangian x y) =
      pairCurveAction ennrealPureRadialLagrangian x y := by
  rw [realPairCurveAction_def, pairCurveAction_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_pureRadial h.1 h.2.1).1.mono_set Set.Ioo_subset_Ioc_self)
      (ae_of_all _ fun t ↦ pureRadialLagrangian_nonneg _ _ _ _ _)]; rfl
/-- Unconditional lower bound on `pathAction ennrealPureRadialLagrangian`. -/
theorem gwECost_le_pathAction_ennrealPureRadialLagrangian (z z' : E × E) :
    gwECost z.1 z.2 z'.1 z'.2 ≤ pathAction ennrealPureRadialLagrangian z z' :=
  le_pathAction fun _ _ h ↦ by
    rw [gwECost_eq_ofReal_gwCost, ← ofReal_realPairCurveAction_pureRadialLagrangian h]
    exact ENNReal.ofReal_le_ofReal (gwCost_le_realPairCurveAction_pureRadialLagrangian h)
/-- Exact lift `pathAction ennrealPureRadialLagrangian = ENNReal.ofReal ∘ realPathAction`. -/
theorem pathAction_ennrealPureRadialLagrangian_eq_ofReal_realPathAction (z z' : E × E) :
    pathAction ennrealPureRadialLagrangian z z' =
      ENNReal.ofReal (realPathAction pureRadialLagrangian z z') :=
  pathAction_ofReal_eq_ofReal_realPathAction pureRadialLagrangian_nonneg
    ofReal_realPairCurveAction_pureRadialLagrangian z z'
section FiniteDimPureRadial
variable [FiniteDimensional ℝ E]
private theorem rkPlaneFrame_spec (hdim : 2 ≤ Module.finrank ℝ E) {q₀ q₁ : E}
    (hq0 : q₀ ≠ 0) (hq1 : q₁ ≠ 0) :
    let e₁ := ‖q₀‖⁻¹ • q₀; let e₂ := rkPlaneSecondUnit q₀ q₁ (rkFallbackOrth hdim q₀)
    ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ ‖q₀‖ • e₁ = q₀ ∧
      ‖q₁‖ • (Real.cos (pairRelAngle q₀ q₁) • e₁ + Real.sin (pairRelAngle q₀ q₁) • e₂) = q₁ := by
  classical intro e₁ e₂; have hr0 := norm_pos_iff.mpr hq0; have hr1 := norm_pos_iff.mpr hq1
  have he₁ : ‖e₁‖ = 1 := by
    dsimp only [e₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le),
      inv_mul_cancel₀ hr0.ne']
  have he1_sq : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  let v := q₁ - ⟪q₁, e₁⟫ • e₁
  have hv_orth : ⟪e₁, v⟫ = 0 := by
    dsimp only [v]
    rw [inner_sub_right, inner_smul_right, he1_sq, mul_one, real_inner_comm, sub_self]
  obtain ⟨hu_norm, hu_orth⟩ := rkFallbackOrth_spec' hdim q₀
  have he₂ : ‖e₂‖ = 1 := by
    dsimp only [e₂, rkPlaneSecondUnit]; split_ifs with hv
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    · exact hu_norm
  have horth : ⟪e₁, e₂⟫ = 0 := by
    dsimp only [e₂, rkPlaneSecondUnit]; split_ifs with hv
    · rw [inner_smul_right, hv_orth, mul_zero]
    · dsimp only [e₁]; rw [inner_smul_left, RCLike.conj_to_real, hu_orth, mul_zero]
  have hr1_cos : ‖q₁‖ * Real.cos (pairRelAngle q₀ q₁) = ⟪q₁, e₁⟫ := by
    rw [cos_pairRelAngle hq0 hq1]; dsimp only [e₁]
    rw [inner_smul_right, real_inner_comm q₁ q₀]; field_simp [hr0.ne']
  have hv_sq : ‖v‖ ^ 2 = ‖q₁‖ ^ 2 - ⟪q₁, e₁⟫ ^ 2 := by
    dsimp only [v]; rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he₁, mul_one,
      inner_smul_right, sq_abs]; ring
  have hnorm_v : ‖q₁‖ * Real.sin (pairRelAngle q₀ q₁) = ‖v‖ := by
    rw [← sq_eq_sq₀ (mul_nonneg hr1.le (Real.sin_nonneg_of_nonneg_of_le_pi
        (pairRelAngle_nonneg _ _) (pairRelAngle_le_pi _ _))) (norm_nonneg _),
      hv_sq, ← hr1_cos, mul_pow, Real.sin_sq]; ring
  refine ⟨he₁, he₂, horth,
    by dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul], ?_⟩
  rw [smul_add, smul_smul, smul_smul, hr1_cos,
    show ‖q₁‖ • Real.sin (pairRelAngle q₀ q₁) • e₂ =
      (‖q₁‖ * Real.sin (pairRelAngle q₀ q₁)) • e₂ from by rw [smul_smul], hnorm_v]
  by_cases hv : v ≠ 0
  · have he2_v : e₂ = ‖v‖⁻¹ • v := by
      dsimp only [e₂, rkPlaneSecondUnit]; rw [ite_eq_left_of_eq_true _ _ (eq_true hv)]
    rw [he2_v, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul,
      show (⟪q₁, e₁⟫ * ‖q₀‖⁻¹) • q₀ = ⟪q₁, e₁⟫ • e₁ from by
        dsimp only [e₁]; rw [smul_smul, mul_comm]]; dsimp only [v]; abel
  · push Not at hv; rw [hv, norm_zero, zero_smul, add_zero,
      show (⟪q₁, e₁⟫ * ‖q₀‖⁻¹) • q₀ = ⟪q₁, e₁⟫ • e₁ from by
        dsimp only [e₁]; rw [smul_smul, mul_comm]]; exact (sub_eq_zero.mp hv).symm
/-- Explicit $C^1$ relative-displacement trajectory in dimension `≥ 2` interpolating radius
linearly while rotating at angle $t \theta + \alpha t (1 - t)$. -/
def pureRadialRotRelCurve (hdim : 2 ≤ Module.finrank ℝ E) (α : ℝ) (q₀ q₁ : E) (t : ℝ) : E := by
  classical exact if q₀ ≠ 0 ∧ q₁ ≠ 0 then ((1 - t) * ‖q₀‖ + t * ‖q₁‖) •
    (Real.cos (t * pairRelAngle q₀ q₁ + α * t * (1 - t)) • (‖q₀‖⁻¹ • q₀) +
      Real.sin (t * pairRelAngle q₀ q₁ + α * t * (1 - t)) •
        rkPlaneSecondUnit q₀ q₁ (rkFallbackOrth hdim q₀)) else travellingDirac q₀ q₁ t
/-- First component of the rotational optimal travelling pair trajectory in dimension `≥ 2`. -/
def pureRadialRotPairFst (hdim : 2 ≤ Module.finrank ℝ E) (α : ℝ) (z z' : E × E) (t : ℝ) : E :=
  pairFromCQ_fst (travellingDirac (pairBarycenter z.1 z'.1) (pairBarycenter z.2 z'.2) t)
    (pureRadialRotRelCurve hdim α (pairRelDisp z.1 z'.1) (pairRelDisp z.2 z'.2) t)
/-- Second component of the rotational optimal travelling pair trajectory in dimension `≥ 2`. -/
def pureRadialRotPairSnd (hdim : 2 ≤ Module.finrank ℝ E) (α : ℝ) (z z' : E × E) (t : ℝ) : E :=
  pairFromCQ_snd (travellingDirac (pairBarycenter z.1 z'.1) (pairBarycenter z.2 z'.2) t)
    (pureRadialRotRelCurve hdim α (pairRelDisp z.1 z'.1) (pairRelDisp z.2 z'.2) t)
private theorem pureRadialRotRelCurve_spec (hdim : 2 ≤ Module.finrank ℝ E) (α : ℝ) (q₀ q₁ : E) :
    let q := pureRadialRotRelCurve hdim α q₀ q₁
    ContDiff ℝ 1 q ∧ q 0 = q₀ ∧ q 1 = q₁ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖q t‖ = (1 - t) * ‖q₀‖ + t * ‖q₁‖) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, radialSpeedSq (q t) (deriv q t) = (‖q₁‖ - ‖q₀‖) ^ 2) := by
  classical intro q; by_cases hnez : q₀ ≠ 0 ∧ q₁ ≠ 0
  · obtain ⟨hq0, hq1⟩ := hnez; obtain ⟨he₁, he₂, horth, he1_eq, he2_eq⟩ :=
      rkPlaneFrame_spec hdim hq0 hq1
    let θ := pairRelAngle q₀ q₁
    let e₁ := ‖q₀‖⁻¹ • q₀; let e₂ := rkPlaneSecondUnit q₀ q₁ (rkFallbackOrth hdim q₀)
    let r : ℝ → ℝ := fun t ↦ (1 - t) * ‖q₀‖ + t * ‖q₁‖
    let ψ : ℝ → ℝ := fun t ↦ t * θ + α * t * (1 - t)
    let u : ℝ → E := fun t ↦ Real.cos (ψ t) • e₁ + Real.sin (ψ t) • e₂
    have hq_eq : q = fun t ↦ r t • u t := funext fun t ↦ by
      dsimp only [q, pureRadialRotRelCurve, r, ψ, u, θ, e₁, e₂]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hq0, hq1⟩)]
    have hψ_c1 : ContDiff ℝ 1 ψ := (contDiff_id.mul contDiff_const).add
      ((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id))
    have he₁_sq : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    have he₂_sq : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
    have he₁₂ : ⟪e₁, e₂⟫ = 0 := horth
    have he₂₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact horth
    have hu_sq (t : ℝ) : ⟪u t, u t⟫ = 1 := by
      dsimp only [u]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, he₁_sq, he₂_sq, he₁₂, he₂₁]
      linear_combination Real.cos_sq_add_sin_sq (ψ t)
    have hu_norm (t : ℝ) : ‖u t‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq, hu_sq t]
    have hr_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < r t := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · dsimp only [r]; rw [sub_zero, one_mul, zero_mul, add_zero]; exact norm_pos_iff.mpr hq0
      · dsimp only [r]; linarith [mul_nonneg (sub_nonneg.mpr ht.2) (norm_nonneg q₀),
          mul_pos ht0 (norm_pos_iff.mpr hq1)]
    refine ⟨hq_eq ▸ (((contDiff_const.sub contDiff_id).mul contDiff_const).add
      (contDiff_id.mul contDiff_const)).smul ((hψ_c1.cos.smul contDiff_const).add
      (hψ_c1.sin.smul contDiff_const)), ?_, ?_, fun t ht ↦ by
        rw [hq_eq, norm_smul, Real.norm_of_nonneg (hr_pos t ht).le, hu_norm t, mul_one],
      fun t ht ↦ ?_⟩
    · rw [hq_eq]; dsimp only [r, ψ, u]; simp only [sub_zero, one_mul, zero_mul, mul_zero,
        add_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul]; exact he1_eq
    · rw [hq_eq]; dsimp only [r, ψ, u]
      simp only [sub_self, zero_mul, zero_add, one_mul, mul_zero, add_zero]; exact he2_eq
    · let ψ' := θ + α * (1 - 2 * t)
      let u' := (-Real.sin (ψ t) * ψ') • e₁ + (Real.cos (ψ t) * ψ') • e₂
      have hψ_hd : HasDerivAt ψ ψ' t := (((hasDerivAt_id t).mul_const θ).add
        (((hasDerivAt_id t).const_mul α).mul ((hasDerivAt_id t).const_sub 1))).congr_deriv
        (by simp [ψ']; ring)
      have hr_hd : HasDerivAt r (‖q₁‖ - ‖q₀‖) t :=
        ((((hasDerivAt_id t).const_sub 1).mul_const ‖q₀‖).add
          ((hasDerivAt_id t).mul_const ‖q₁‖)).congr_deriv (by simp; ring)
      have hu_hd : HasDerivAt u u' t := (((Real.hasDerivAt_cos (ψ t)).comp t hψ_hd).smul_const
        e₁).add (((Real.hasDerivAt_sin (ψ t)).comp t hψ_hd).smul_const e₂)
      have hq_hd : HasDerivAt q ((‖q₁‖ - ‖q₀‖) • u t + r t • u') t :=
        hq_eq ▸ (hr_hd.smul hu_hd).congr_deriv (add_comm _ _)
      have hu'_orth : ⟪u t, u'⟫ = 0 := by
        dsimp only [u, u']; simp only [inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real, he₁_sq, he₂_sq, he₁₂, he₂₁]; ring
      have hin : ⟪q t, deriv q t⟫ = r t * (‖q₁‖ - ‖q₀‖) := by
        rw [hq_hd.deriv, hq_eq, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right,
          inner_smul_right, RCLike.conj_to_real, hu_sq t, hu'_orth]; dsimp only [r]; ring
      have hpt := hr_pos t (Set.Ioo_subset_Icc_self ht)
      rw [radialSpeedSq_def, hin, hq_eq, norm_smul, Real.norm_of_nonneg hpt.le, hu_norm t, mul_one,
        mul_div_cancel_left₀ _ hpt.ne']
  · have h0_or : q₀ = 0 ∨ q₁ = 0 := by tauto
    have hq_eq : q = travellingDirac q₀ q₁ := funext fun t ↦ by
      dsimp only [q, pureRadialRotRelCurve]; rw [ite_eq_right_of_eq_false _ _ (eq_false hnez)]
    rw [hq_eq]; refine ⟨contDiff_travellingDirac q₀ q₁, travellingDirac_zero _ _,
      travellingDirac_one _ _, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rcases h0_or with rfl | rfl <;> simp [travellingDirac_def, norm_smul,
        Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    · rw [deriv_travellingDirac]; rcases h0_or with rfl | rfl
      · by_cases hq1 : q₁ = 0; · subst hq1; simp
        simp only [travellingDirac_def, smul_zero, zero_add, sub_zero, norm_zero]
        rw [radialSpeedSq_def, inner_smul_left, norm_smul, RCLike.conj_to_real,
          Real.norm_of_nonneg ht.1.le, real_inner_self_eq_norm_sq,
          show t * ‖q₁‖ ^ 2 / (t * ‖q₁‖) = ‖q₁‖ from by field_simp [ht.1.ne']]
      · by_cases hq0 : q₀ = 0; · subst hq0; simp
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        simp only [travellingDirac_def, smul_zero, add_zero, zero_sub, norm_zero]
        rw [radialSpeedSq_def, inner_smul_left, inner_neg_right, norm_smul, RCLike.conj_to_real,
          Real.norm_of_nonneg h1t.le, real_inner_self_eq_norm_sq, show (1 - t) * -‖q₀‖ ^ 2 /
            ((1 - t) * ‖q₀‖) = -‖q₀‖ from by field_simp [h1t.ne'], neg_sq]
private theorem pureRadialRotPair_spec (hdim : 2 ≤ Module.finrank ℝ E) (α : ℝ) (z z' : E × E) :
    let x := pureRadialRotPairFst hdim α z z'; let y := pureRadialRotPairSnd hdim α z z'
    IsTravellingPairCurve z z' x y ∧
      realPairCurveAction pureRadialLagrangian x y = gwCost z.1 z.2 z'.1 z'.2 := by
  intro x y; set q₀ := pairRelDisp z.1 z'.1; set q₁ := pairRelDisp z.2 z'.2
  have hq := pureRadialRotRelCurve_spec hdim α q₀ q₁
  have hc_c1 : ContDiff ℝ 1
      (travellingDirac (pairBarycenter z.1 z'.1) (pairBarycenter z.2 z'.2)) :=
    contDiff_travellingDirac _ _
  have htrav : IsTravellingPairCurve z z' x y := ⟨hc_c1.add (contDiff_const.smul hq.1),
    hc_c1.sub (contDiff_const.smul hq.1),
    by dsimp only [x, pureRadialRotPairFst]; rw [travellingDirac_zero, hq.2.1]; simp [q₀],
    by dsimp only [x, pureRadialRotPairFst]; rw [travellingDirac_one, hq.2.2.1]; simp [q₁],
    by dsimp only [y, pureRadialRotPairSnd]; rw [travellingDirac_zero, hq.2.1]; simp [q₀],
    by dsimp only [y, pureRadialRotPairSnd]; rw [travellingDirac_one, hq.2.2.1]; simp [q₁]⟩
  have hcq := isTravellingPairCurve_barycenter_relDisp htrav; simp only [pairRelDisp_def] at hcq
  have hq_fun : (fun t ↦ x t - y t) = pureRadialRotRelCurve hdim α q₀ q₁ :=
    funext fun t ↦ pairRelDisp_pairFromCQ _ _
  refine ⟨htrav, ?_⟩; rw [realPairCurveAction_def, intervalIntegral_eq_of_eqOn_Ioo zero_le_one
      (g := fun _ ↦ (‖q₁‖ - ‖q₀‖) ^ 2) fun t ht ↦ by
        have hxyt : x t - y t = pureRadialRotRelCurve hdim α q₀ q₁ t := congrFun hq_fun t
        have hd : deriv x t - deriv y t = deriv (pureRadialRotRelCurve hdim α q₀ q₁) t := by
          rw [← hcq.2.2.2.2.2.2.2 t, hq_fun]
        dsimp only; rw [pureRadialLagrangian_def, hxyt, hd]; exact hq.2.2.2.2 t ht,
    intervalIntegral.integral_const, sub_zero, one_smul, sub_sq_comm, gwCost_def,
    dist_eq_norm, dist_eq_norm]; rfl
private lemma measurable_pureRadialRotRelCurve [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) (α : ℝ) :
    Measurable fun p : (E × E) × ℝ ↦ pureRadialRotRelCurve hdim α p.1.1 p.1.2 p.2 := by
  classical
  have hq0 : Measurable fun p : (E × E) × ℝ ↦ p.1.1 := measurable_fst.fst
  have hq1 : Measurable fun p : (E × E) × ℝ ↦ p.1.2 := measurable_fst.snd
  have hr0 := hq0.norm; have hr1 := hq1.norm; have he1 := hr0.inv.smul hq0
  have hz : Measurable fun _ : (E × E) × ℝ ↦ (0 : E) := measurable_const
  have hin01 : Measurable fun p : (E × E) × ℝ ↦ ⟪p.1.1, p.1.2⟫ :=
    (continuous_fst.inner continuous_snd).measurable.comp (hq0.prodMk hq1)
  have hψ : Measurable fun p : (E × E) × ℝ ↦ p.2 * pairRelAngle p.1.1 p.1.2 + α * p.2 * (1 - p.2) :=
    (measurable_snd.mul (Real.continuous_arccos.measurable.comp (hin01.div (hr0.mul hr1)))).add
      ((measurable_const.mul measurable_snd).mul (measurable_const.sub measurable_snd))
  have hproj (v : E) :
      Measurable fun p : (E × E) × ℝ ↦ v - ⟪v, ‖p.1.1‖⁻¹ • p.1.1⟫ • (‖p.1.1‖⁻¹ • p.1.1) :=
    measurable_const.sub (((continuous_const.inner continuous_id).measurable.comp he1).smul he1)
  have hin_q1 : Measurable fun p : (E × E) × ℝ ↦ ⟪p.1.2, ‖p.1.1‖⁻¹ • p.1.1⟫ :=
    (continuous_fst.inner continuous_snd).measurable.comp (hq1.prodMk he1)
  have hv := hq1.sub (hin_q1.smul he1); let b := stdOrthonormalBasis ℝ E
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℝ E) := ⟨1, by omega⟩
  have hw : Measurable fun p : (E × E) × ℝ ↦
      if (b i₀ - ⟪b i₀, ‖p.1.1‖⁻¹ • p.1.1⟫ • (‖p.1.1‖⁻¹ • p.1.1)) ≠ 0 then
        b i₀ - ⟪b i₀, ‖p.1.1‖⁻¹ • p.1.1⟫ • (‖p.1.1‖⁻¹ • p.1.1)
      else b i₁ - ⟪b i₁, ‖p.1.1‖⁻¹ • p.1.1⟫ • (‖p.1.1‖⁻¹ • p.1.1) :=
    Measurable.ite (measurableSet_eq_fun (hproj (b i₀)) hz).compl (hproj (b i₀)) (hproj (b i₁))
  have he2 : Measurable fun p : (E × E) × ℝ ↦
      rkPlaneSecondUnit p.1.1 p.1.2 (rkFallbackOrth hdim p.1.1) :=
    Measurable.ite (measurableSet_eq_fun hv hz).compl (hv.norm.inv.smul hv) (hw.norm.inv.smul hw)
  exact Measurable.ite
    ((measurableSet_eq_fun hq0 hz).compl.inter (measurableSet_eq_fun hq1 hz).compl)
    ((((measurable_const.sub measurable_snd).mul hr0).add (measurable_snd.mul hr1)).smul
      (((Real.continuous_cos.measurable.comp hψ).smul he1).add
        ((Real.continuous_sin.measurable.comp hψ).smul he2)))
    (((measurable_const.sub measurable_snd).smul hq0).add (measurable_snd.smul hq1))
/-- Dimension `≥ 2` exact evaluation of `realPathAction pureRadialLagrangian`. -/
theorem realPathAction_pureRadialLagrangian (hdim : 2 ≤ Module.finrank ℝ E) (z z' : E × E) :
    realPathAction pureRadialLagrangian z z' = gwCost z.1 z.2 z'.1 z'.2 :=
  let h := pureRadialRotPair_spec hdim 0 z z'
  realPathAction_eq_of_attained
    (fun _ _ hc ↦ gwCost_le_realPairCurveAction_pureRadialLagrangian hc) h.1 h.2
/-- Dimension `≥ 2` closed-form `realPathAction pureRadialLagrangian` as
`(‖x₁ - y₁‖ - ‖x₀ - y₀‖)^2`. -/
theorem realPathAction_pureRadialLagrangian_eq_norm_sub_sq (hdim : 2 ≤ Module.finrank ℝ E)
    (z z' : E × E) :
    realPathAction pureRadialLagrangian z z' = (‖z.2 - z'.2‖ - ‖z.1 - z'.1‖) ^ 2 := by
  rw [realPathAction_pureRadialLagrangian hdim, gwCost_def, dist_eq_norm, dist_eq_norm, sub_sq_comm]
/-- Dimension `≥ 2` exact evaluation of `pathAction ennrealPureRadialLagrangian`. -/
theorem pathAction_ennrealPureRadialLagrangian (hdim : 2 ≤ Module.finrank ℝ E) (z z' : E × E) :
    pathAction ennrealPureRadialLagrangian z z' = gwECost z.1 z.2 z'.1 z'.2 := by
  rw [pathAction_ennrealPureRadialLagrangian_eq_ofReal_realPathAction,
    realPathAction_pureRadialLagrangian hdim, gwECost_eq_ofReal_gwCost]
/-- Jointly measurable optimal travelling pair family for `pureRadialLagrangian` in `dim ≥ 2`. -/
theorem isTravellingPairFamily_pureRadialRotPair [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) :
    IsTravellingPairFamily (fun w : (E × E) × (E × E) ↦ pureRadialRotPairFst hdim 0 w.1 w.2)
        (fun w : (E × E) × (E × E) ↦ pureRadialRotPairSnd hdim 0 w.1 w.2) ∧
      ∀ w : (E × E) × (E × E), realPairCurveAction pureRadialLagrangian
          (pureRadialRotPairFst hdim 0 w.1 w.2) (pureRadialRotPairSnd hdim 0 w.1 w.2) =
        gwCost w.1.1 w.1.2 w.2.1 w.2.2 := by
  have hc : Measurable fun p : ((E × E) × (E × E)) × ℝ ↦
      travellingDirac (pairBarycenter p.1.1.1 p.1.2.1) (pairBarycenter p.1.1.2 p.1.2.2) p.2 :=
    ((measurable_const.sub measurable_snd).smul (measurable_const.smul
      (measurable_fst.fst.fst.add measurable_fst.snd.fst))).add
      (measurable_snd.smul (measurable_const.smul
        (measurable_fst.fst.snd.add measurable_fst.snd.snd)))
  have hq : Measurable fun p : ((E × E) × (E × E)) × ℝ ↦
      pureRadialRotRelCurve hdim 0 (pairRelDisp p.1.1.1 p.1.2.1)
        (pairRelDisp p.1.1.2 p.1.2.2) p.2 :=
    (measurable_pureRadialRotRelCurve hdim 0).comp (((measurable_fst.fst.fst.sub
      measurable_fst.snd.fst).prodMk (measurable_fst.fst.snd.sub measurable_fst.snd.snd)).prodMk
      measurable_snd)
  exact ⟨⟨hc.add (measurable_const.smul hq), hc.sub (measurable_const.smul hq),
    fun w ↦ (pureRadialRotPair_spec hdim 0 w.1 w.2).1⟩,
    fun w ↦ (pureRadialRotPair_spec hdim 0 w.1 w.2).2⟩
/-- Existence of an optimal travelling pair family for `ennrealPureRadialLagrangian` (`dim ≥ 2`). -/
theorem hasOptimalTravellingPair_ennrealPureRadialLagrangian [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) :
    HasOptimalTravellingPair (E := E) (ennrealPureRadialLagrangian (E := E)) := by
  obtain ⟨hfam, hact⟩ := isTravellingPairFamily_pureRadialRotPair hdim
  exact ⟨_, _, hfam, fun w ↦ by
    rw [← ofReal_realPairCurveAction_pureRadialLagrangian (hfam.2.2 w), hact w,
      ← gwECost_eq_ofReal_gwCost, pathAction_ennrealPureRadialLagrangian hdim]⟩
/-- Static QOT equivalence with standard GW-OT (`generalStaticQOT gwECost`) in `dim ≥ 2`. -/
theorem qotStatic_ennrealPureRadialLagrangian_eq_gwOT [MeasurableSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) (μ₀ μ₁ : Measure E) :
    qotStatic ennrealPureRadialLagrangian μ₀ μ₁ = generalStaticQOT gwECost μ₀ μ₁ := by
  simp only [qotStatic_eq_generalStaticQOT, pathAction_ennrealPureRadialLagrangian hdim]
/-- Equivalence of `qotStatic ennrealPureRadialLagrangian` with `TauCeti.gromovWassersteinEDist`. -/
theorem qotStatic_ennrealPureRadialLagrangian_eq_gromovWassersteinEDist [MeasurableSpace E]
    [BorelSpace E] (hdim : 2 ≤ Module.finrank ℝ E) (μ₀ : Measure E) [SigmaFinite μ₀]
    (μ₁ : Measure E) : qotStatic ennrealPureRadialLagrangian μ₀ μ₁ =
      TauCeti.gromovWassersteinEDist 2 μ₀ (fun p : E × E ↦ dist p.1 p.2)
        μ₁ (fun p : E × E ↦ dist p.1 p.2) ^ (2 : ℝ) :=
  (qotStatic_ennrealPureRadialLagrangian_eq_gwOT hdim μ₀ μ₁).trans <| generalStaticQOT_gwECost μ₀ μ₁
    continuous_dist.aestronglyMeasurable continuous_dist.aestronglyMeasurable
/-- `EReal`-valued static QOT equivalence with `realGWOT` in dimension `≥ 2`: because both
infima filter over `SFinite` couplings `γ` with `γ.prod γ`-integrable cost, neither side
collapses to `0` on uncoupled (`μ₀ Set.univ ≠ μ₁ Set.univ`) or heavy-tailed/infinite measures
(both equal `⊤` when no such coupling exists). -/
theorem realQOTStatic_pureRadialLagrangian [MeasurableSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) (μ₀ μ₁ : Measure E) :
    realQOTStatic (realPathAction pureRadialLagrangian) μ₀ μ₁ = realGWOT μ₀ μ₁ := by
  simp only [realQOTStatic_def, realGWOT_def, realPathAction_pureRadialLagrangian hdim]
/-- Static–dynamic QOT equivalence `qotStatic = qotDynamic` for `ennrealPureRadialLagrangian`. -/
theorem qotStatic_ennrealPureRadialLagrangian_eq_qotDynamic [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) (μ₀ : Measure E) [IsFiniteMeasure μ₀] (μ₁ : Measure E) :
    qotStatic ennrealPureRadialLagrangian μ₀ μ₁ = qotDynamic ennrealPureRadialLagrangian μ₀ μ₁ :=
  qotStatic_eq_qotDynamic
    isVelocityConvexLagrangian_ennrealPureRadialLagrangian.isMeasurableLagrangian
    (hasOptimalTravellingPair_ennrealPureRadialLagrangian hdim) μ₀ μ₁
/-- Rotational non-uniqueness of optimal travelling pair curves for `pureRadialLagrangian` in
dimension `≥ 2`: whenever `z.1 ≠ z'.1` and `z.2 ≠ z'.2`, distinct rotation profiles yield
distinct optimal trajectories with identical relative-distance profile `‖x t - y t‖`. -/
theorem pureRadialLagrangian_rotation_nonunique (hdim : 2 ≤ Module.finrank ℝ E) {z z' : E × E}
    (hz0 : z.1 ≠ z'.1) (hz1 : z.2 ≠ z'.2) : ∃ x₀ y₀ x₁ y₁ : ℝ → E,
      IsTravellingPairCurve z z' x₀ y₀ ∧ IsTravellingPairCurve z z' x₁ y₁ ∧
      realPairCurveAction pureRadialLagrangian x₀ y₀ = realPathAction pureRadialLagrangian z z' ∧
      realPairCurveAction pureRadialLagrangian x₁ y₁ = realPathAction pureRadialLagrangian z z' ∧
      pairCurveAction ennrealPureRadialLagrangian x₀ y₀ =
        pathAction ennrealPureRadialLagrangian z z' ∧
      pairCurveAction ennrealPureRadialLagrangian x₁ y₁ =
        pathAction ennrealPureRadialLagrangian z z' ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x₀ t - y₀ t‖ = ‖x₁ t - y₁ t‖) ∧ (x₀, y₀) ≠ (x₁, y₁) := by
  classical let q₀ := pairRelDisp z.1 z'.1; let q₁ := pairRelDisp z.2 z'.2
  have hq0 : q₀ ≠ 0 := sub_ne_zero.mpr hz0; have hq1 : q₁ ≠ 0 := sub_ne_zero.mpr hz1
  have hs0 := pureRadialRotPair_spec hdim 0 z z'; have hs1 := pureRadialRotPair_spec hdim 1 z z'
  have hact_e (α : ℝ) : pairCurveAction ennrealPureRadialLagrangian
      (pureRadialRotPairFst hdim α z z') (pureRadialRotPairSnd hdim α z z') =
      pathAction ennrealPureRadialLagrangian z z' := by
    have hs := pureRadialRotPair_spec hdim α z z'
    rw [← ofReal_realPairCurveAction_pureRadialLagrangian hs.1, hs.2, ← gwECost_eq_ofReal_gwCost,
      pathAction_ennrealPureRadialLagrangian hdim]
  have hrp := (realPathAction_pureRadialLagrangian hdim z z').symm
  refine ⟨_, _, _, _, hs0.1, hs1.1, hs0.2.trans hrp, hs1.2.trans hrp, hact_e 0, hact_e 1,
    fun t ht ↦ ?_, fun heq ↦ ?_⟩
  · change ‖pairRelDisp (pureRadialRotPairFst hdim 0 z z' t)
        (pureRadialRotPairSnd hdim 0 z z' t)‖ =
      ‖pairRelDisp (pureRadialRotPairFst hdim 1 z z' t) (pureRadialRotPairSnd hdim 1 z z' t)‖
    simp only [pureRadialRotPairFst, pureRadialRotPairSnd, pairRelDisp_pairFromCQ]
    exact ((pureRadialRotRelCurve_spec hdim 0 q₀ q₁).2.2.2.1 t ht).trans
      ((pureRadialRotRelCurve_spec hdim 1 q₀ q₁).2.2.2.1 t ht).symm
  · obtain ⟨he₁, -, horth, -, -⟩ := rkPlaneFrame_spec hdim hq0 hq1
    let e₁ := ‖q₀‖⁻¹ • q₀; let e₂ := rkPlaneSecondUnit q₀ q₁ (rkFallbackOrth hdim q₀)
    have he₁_sq : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    have horth' : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact horth
    have hsub : pureRadialRotRelCurve hdim 0 q₀ q₁ (1 / 2) =
        pureRadialRotRelCurve hdim 1 q₀ q₁ (1 / 2) := by
      have hp0 : pairRelDisp (pureRadialRotPairFst hdim 0 z z' (1 / 2))
          (pureRadialRotPairSnd hdim 0 z z' (1 / 2)) =
          pureRadialRotRelCurve hdim 0 q₀ q₁ (1 / 2) := pairRelDisp_pairFromCQ _ _
      have hp1 : pairRelDisp (pureRadialRotPairFst hdim 1 z z' (1 / 2))
          (pureRadialRotPairSnd hdim 1 z z' (1 / 2)) =
          pureRadialRotRelCurve hdim 1 q₀ q₁ (1 / 2) := pairRelDisp_pairFromCQ _ _
      exact hp0.symm.trans ((congrArg₂ pairRelDisp (congrFun (congrArg Prod.fst heq) (1 / 2))
        (congrFun (congrArg Prod.snd heq) (1 / 2))).trans hp1)
    have hval (α : ℝ) : ⟪pureRadialRotRelCurve hdim α q₀ q₁ (1 / 2), e₁⟫ =
        ((1 / 2 : ℝ) * ‖q₀‖ + (1 / 2 : ℝ) * ‖q₁‖) *
          Real.cos ((1 / 2 : ℝ) * pairRelAngle q₀ q₁ + α * (1 / 2) * (1 - 1 / 2)) := by
      dsimp only [pureRadialRotRelCurve]; split_ifs with h
      · rw [inner_smul_left, inner_add_left, inner_smul_left (x := e₁),
          inner_smul_left (x := e₂), RCLike.conj_to_real, RCLike.conj_to_real,
          RCLike.conj_to_real, he₁_sq, horth']; ring
      · exact absurd ⟨hq0, hq1⟩ h
    have hin_eq := congrArg (⟪·, e₁⟫) hsub; rw [hval 0, hval 1] at hin_eq
    have hcos_eq := mul_left_cancel₀ (by positivity :
      (0 : ℝ) < (1 / 2 : ℝ) * ‖q₀‖ + (1 / 2 : ℝ) * ‖q₁‖).ne' hin_eq
    have hθ0 := pairRelAngle_nonneg q₀ q₁; have hθ1 := pairRelAngle_le_pi q₀ q₁
    linarith [Real.strictAntiOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩
      ⟨by linarith, by linarith [Real.two_le_pi]⟩
      (by norm_num : (1 / 2 : ℝ) * pairRelAngle q₀ q₁ + 0 * (1 / 2) * (1 - 1 / 2) <
        (1 / 2 : ℝ) * pairRelAngle q₀ q₁ + 1 * (1 / 2) * (1 - 1 / 2))]
end FiniteDimPureRadial
end PureRadialGW
/-! ### Appendix D.1.4: One-Dimensional GW-OT and Radial-Kinetic Reductions -/
section OneDimGWReduction
/-- The set of isolated points of `{t : ℝ | q t = 0}` embeds into `ℚ × ℚ` and is countable. -/
theorem countable_isolated_zero_set (q : ℝ → ℝ) :
    {t : ℝ | q t = 0 ∧ ∃ δ > 0, ∀ s, |s - t| < δ → q s = 0 → s = t}.Countable := by
  classical
  have hrat : ∀ t : {t : ℝ | q t = 0 ∧ ∃ δ > 0, ∀ s, |s - t| < δ → q s = 0 → s = t},
      ∃ p : ℚ × ℚ, (p.1 : ℝ) < t.1 ∧ (t.1 : ℝ) < p.2 ∧
        ∀ s : ℝ, (p.1 : ℝ) < s → s < p.2 → q s = 0 → s = t.1 := fun ⟨t, _, δ, hδ, huniq⟩ ↦ by
    obtain ⟨a, _, ha⟩ := exists_rat_btwn (sub_lt_self t hδ)
    obtain ⟨b, hb, _⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
    exact ⟨(a, b), ha, hb, fun s hs1 hs2 hqs ↦ huniq s (abs_lt.mpr ⟨by linarith, by linarith⟩) hqs⟩
  choose f hf1 hf2 huniq using hrat
  exact Function.Injective.countable (f := f) fun t₁ t₂ heq ↦
    Subtype.ext (huniq t₁ t₂.1 (heq ▸ hf1 t₂) (heq ▸ hf2 t₂) t₂.2.1).symm
private lemma deriv_eq_zero_of_not_isolated_zero {q : ℝ → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hqt : q t = 0)
    (hnon : ¬ ∃ δ > 0, ∀ s, |s - t| < δ → q s = 0 → s = t) : deriv q t = 0 := by
  push Not at hnon
  choose s hs_abs hqs hne using fun n : ℕ ↦ hnon (1 / ((n : ℝ) + 1)) (by positivity)
  have hlim_s : Tendsto s atTop (𝓝 t) := Metric.tendsto_atTop.mpr fun ε hε ↦
    let ⟨N, hN⟩ := exists_nat_one_div_lt hε
    ⟨N, fun n hn ↦ Real.dist_eq _ _ ▸ (hs_abs n).trans_le
      ((one_div_le_one_div_of_le (by positivity) (by gcongr)).trans hN.le)⟩
  have hdiff_lim : Tendsto (fun n ↦ s n - t) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [sub_self] using hlim_s.sub (tendsto_const_nhds (x := t)))
      (Eventually.of_forall fun n ↦ sub_ne_zero.mpr (hne n))
  have hsl : Tendsto (fun h : ℝ ↦ h⁻¹ • (q (t + h) - q t)) (𝓝[≠] 0) (𝓝 (deriv q t)) := by
    simpa [slope_def_module] using hq.hasDerivAt.tendsto_slope_zero
  exact tendsto_nhds_unique
    ((hsl.comp hdiff_lim).congr fun n ↦ by simp [add_sub_cancel, hqs n, hqt]) tendsto_const_nhds
/-- For differentiable `q : ℝ → ℝ`, `radialSpeedSq (q t) (deriv q t) = (deriv q t) ^ 2` a.e. -/
theorem radialSpeedSq_deriv_ae_eq_sq_real {q : ℝ → ℝ} (hq : Differentiable ℝ q) :
    (fun t ↦ radialSpeedSq (q t) (deriv q t)) =ᵐ[volume] fun t ↦ (deriv q t) ^ 2 := by
  filter_upwards [compl_mem_ae_iff.mpr ((countable_isolated_zero_set q).measure_zero volume)]
    with t ht
  by_cases hqt : q t = 0
  · rw [hqt, deriv_eq_zero_of_not_isolated_zero (hq t) hqt (fun h ↦ ht ⟨hqt, h⟩)]; simp
  · rw [radialSpeedSq_def, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, div_pow, mul_pow,
      sq_abs, mul_div_cancel_right₀ _ (pow_ne_zero 2 hqt)]
private lemma deriv_sub_travellingDirac (a₀ a₁ b₀ b₁ t : ℝ) :
    deriv (fun s ↦ travellingDirac a₀ a₁ s - travellingDirac b₀ b₁ s) t =
      (a₁ - b₁) - (a₀ - b₀) := by
  have hd := (hasDerivAt_travellingDirac a₀ a₁ t).fun_sub (hasDerivAt_travellingDirac b₀ b₁ t)
  rw [hd.deriv]; ring
/-- Exact C-Q / 1D action decomposition for squared radial speed along `(x, y)` in `ℝ`. -/
theorem realPairCurveAction_radialSpeedSq_real {z z' : ℝ × ℝ} {x y : ℝ → ℝ}
    (h : IsTravellingPairCurve z z' x y) :
    realPairCurveAction (fun _ x y vx vy ↦ radialSpeedSq (x - y) (vx - vy)) x y =
      ((z.2 - z'.2) - (z.1 - z'.1)) ^ 2 +
        ∫ t in (0 : ℝ)..1, (deriv (fun s ↦ x s - y s) t - ((z.2 - z'.2) - (z.1 - z'.1))) ^ 2 := by
  have hcq := isTravellingPairCurve_barycenter_relDisp h; simp only [pairRelDisp_def] at hcq
  have hae : (fun t ↦ radialSpeedSq (x t - y t) (deriv x t - deriv y t)) =ᵐ[volume]
      fun t ↦ (deriv (fun s ↦ x s - y s) t) ^ 2 :=
    (radialSpeedSq_deriv_ae_eq_sq_real (hcq.2.1.differentiable one_ne_zero)).mono fun t ht ↦ by
      simpa [hcq.2.2.2.2.2.2.2 t] using ht
  rw [realPairCurveAction_def, intervalIntegral.integral_congr_ae (hae.mono fun _ ht _ ↦ ht)]
  have hkin := kineticAction_eq_travellingDirac_add_sq_sub hcq.2.1
    (show (fun s ↦ x s - y s) 0 = z.1 - z'.1 by simp [h.2.2.1, h.2.2.2.2.1])
    (show (fun s ↦ x s - y s) 1 = z.2 - z'.2 by simp [h.2.2.2.1, h.2.2.2.2.2])
  simp only [Real.norm_eq_abs, sq_abs] at hkin; linarith
/-- 1D squared-radial-speed path action equals `((z.2 - z'.2) - (z.1 - z'.1)) ^ 2`. -/
theorem realPathAction_radialSpeedSq_real (z z' : ℝ × ℝ) :
    realPathAction (fun _ x y vx vy ↦ radialSpeedSq (x - y) (vx - vy)) z z' =
      ((z.2 - z'.2) - (z.1 - z'.1)) ^ 2 :=
  realPathAction_eq_of_attained (fun x y h ↦ by
    rw [realPairCurveAction_radialSpeedSq_real h]
    linarith [intervalIntegral.integral_nonneg (μ := volume) zero_le_one
      fun t _ ↦ sq_nonneg (deriv (fun s ↦ x s - y s) t - ((z.2 - z'.2) - (z.1 - z'.1)))])
    (isTravellingPairCurve_travellingDirac z z') (by
      rw [realPairCurveAction_radialSpeedSq_real (isTravellingPairCurve_travellingDirac z z')]
      simp [deriv_sub_travellingDirac])
/-- In 1D, `((x₁ - y₁) - (x₀ - y₀)) ^ 2 = gwCost x₀ x₁ y₀ y₁ ↔ 0 ≤ (x₁ - y₁) * (x₀ - y₀)`. -/
theorem oneDim_radialSpeed_eq_gwCost_iff (x₀ x₁ y₀ y₁ : ℝ) :
    ((x₁ - y₁) - (x₀ - y₀)) ^ 2 = gwCost x₀ x₁ y₀ y₁ ↔ 0 ≤ (x₁ - y₁) * (x₀ - y₀) := by
  rw [gwCost_def, Real.dist_eq, Real.dist_eq, ← abs_eq_self, abs_mul]
  have h1 : ((x₁ - y₁) - (x₀ - y₀)) ^ 2 =
      (x₁ - y₁) ^ 2 - 2 * ((x₁ - y₁) * (x₀ - y₀)) + (x₀ - y₀) ^ 2 := by ring
  have h2 : (|x₀ - y₀| - |x₁ - y₁|) ^ 2 =
      (x₁ - y₁) ^ 2 - 2 * (|x₁ - y₁| * |x₀ - y₀|) + (x₀ - y₀) ^ 2 := by
    rw [sub_sq, sq_abs, sq_abs]; ring
  rw [h1, h2]; constructor <;> intro h <;> linarith
/-- 1D radial-kinetic path action (`E = ℝ`) for `0 ≤ lam`. -/
theorem realPathAction_rkLagrangian_real {lam : ℝ} (hlam : 0 ≤ lam) (z z' : ℝ × ℝ) :
    realPathAction (rkLagrangian (E := ℝ) lam) z z' =
      ‖pairBarycenter z.2 z'.2 - pairBarycenter z.1 z'.1‖ ^ 2 +
        (1 / 4 + lam) * ((z.2 - z'.2) - (z.1 - z'.1)) ^ 2 := by
  have hcurve {x y : ℝ → ℝ} (h : IsTravellingPairCurve z z' x y) :
      realPairCurveAction (rkLagrangian (E := ℝ) lam) x y =
        (∫ t in (0 : ℝ)..1, ‖deriv (fun s ↦ pairBarycenter (x s) (y s)) t‖ ^ 2) + (1 / 4 + lam) *
          realPairCurveAction pureRadialLagrangian x y := by
    have hcq := isTravellingPairCurve_barycenter_relDisp h; simp only [pairRelDisp_def] at hcq
    have hdq := cont_deriv hcq.2.1; have hrad_int := intervalIntegrable_pureRadial h.1 h.2.1
    have hrad_int' : IntervalIntegrable
        (fun t ↦ radialSpeedSq (x t - y t) (deriv (fun s ↦ x s - y s) t)) volume 0 1 := by
      simpa [pureRadialLagrangian_def, hcq.2.2.2.2.2.2.2] using hrad_int
    have hae : (fun t ↦ radialSpeedSq (x t - y t) (deriv (fun s ↦ x s - y s) t)) =ᵐ[volume]
        fun t ↦ ‖deriv (fun s ↦ x s - y s) t‖ ^ 2 :=
      (radialSpeedSq_deriv_ae_eq_sq_real (hcq.2.1.differentiable one_ne_zero)).mono
        fun _ ht ↦ by simpa [Real.norm_eq_abs, sq_abs] using ht
    have hsplit := realPairCurveAction_interactionLagrangian_eq (Φ := radialSpeedSq) (lam := lam)
      h (by simpa [pairRelDisp_def] using hrad_int'); simp only [pairRelDisp_def] at hsplit
    have hint1 : IntervalIntegrable (fun t ↦ (1 / 4 : ℝ) * ‖deriv (fun s ↦ x s - y s) t‖ ^ 2)
        volume 0 1 := (continuous_const.mul (hdq.norm.pow 2)).intervalIntegrable 0 1
    rw [show rkLagrangian (E := ℝ) lam = fun _ x y vx vy ↦
        interactionLagrangian radialSpeedSq lam x y vx vy from rfl, hsplit,
      show realPairCurveAction pureRadialLagrangian x y =
        ∫ t in (0 : ℝ)..1, ‖deriv (fun s ↦ x s - y s) t‖ ^ 2 from
        intervalIntegral.integral_congr_ae (hae.mono fun t ht _ ↦ by
          simpa [pureRadialLagrangian_def, hcq.2.2.2.2.2.2.2 t] using ht),
      intervalIntegral.integral_add hint1 (hrad_int'.const_mul lam),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr_ae (hae.mono fun _ ht _ ↦ ht)]; ring
  refine realPathAction_eq_of_attained (fun x y h ↦ ?_)
    (isTravellingPairCurve_travellingDirac z z') ?_
  · have hcq := isTravellingPairCurve_barycenter_relDisp h
    have hrad :
        ((z.2 - z'.2) - (z.1 - z'.1)) ^ 2 ≤ realPairCurveAction pureRadialLagrangian x y := by
      rw [show pureRadialLagrangian (E := ℝ) = fun _ x y vx vy ↦ radialSpeedSq (x - y) (vx - vy)
        from rfl, realPairCurveAction_radialSpeedSq_real h]
      linarith [intervalIntegral.integral_nonneg (μ := volume) zero_le_one
        fun t _ ↦ sq_nonneg (deriv (fun s ↦ x s - y s) t - ((z.2 - z'.2) - (z.1 - z'.1)))]
    rw [hcurve h]; nlinarith [norm_sub_sq_le_barycenter_kinetic hcq.1 hcq.2.2.1 hcq.2.2.2.1]
  · rw [hcurve (isTravellingPairCurve_travellingDirac z z'),
      show (fun s ↦ pairBarycenter (travellingDirac z.1 z.2 s) (travellingDirac z'.1 z'.2 s)) =
        travellingDirac (pairBarycenter z.1 z'.1) (pairBarycenter z.2 z'.2) from
        funext fun s ↦ by simp only [pairBarycenter_def, travellingDirac_def]; ring,
      barycenter_kinetic_travellingDirac, show pureRadialLagrangian (E := ℝ) =
        fun _ x y vx vy ↦ radialSpeedSq (x - y) (vx - vy) from rfl,
      realPairCurveAction_radialSpeedSq_real (isTravellingPairCurve_travellingDirac z z')]
    simp [deriv_sub_travellingDirac]
/-- Sharpness of `2 ≤ Module.finrank ℝ E` for the radial-kinetic path action formula on `E = ℝ`
when the relative displacement changes sign across `[0, 1]`. -/
theorem rkAnalyticPathAction_lt_realPathAction_rkLagrangian_real {lam : ℝ} (hlam : 0 < lam)
    {z z' : ℝ × ℝ} (hopp : (z.2 - z'.2) * (z.1 - z'.1) < 0) :
    rkAnalyticPathAction lam z z' < realPathAction (rkLagrangian (E := ℝ) lam) z z' ∧
      (1 / 4 + lam) * gwCost z.1 z.2 z'.1 z'.2 <
        realPathAction (rkLagrangian (E := ℝ) lam) z z' := by
  have h1 := realPathAction_rkLagrangian_real hlam.le z z'
  have hopp' : (z.1 - z'.1) * (z.2 - z'.2) < 0 := by linarith
  have hq0 := left_ne_zero_of_mul hopp'.ne; have hq1 := right_ne_zero_of_mul hopp'.ne
  have hprod : (z.2 - z'.2) * (z.1 - z'.1) = -(|z.1 - z'.1| * |z.2 - z'.2|) := by
    rw [← abs_mul, mul_comm (z.2 - z'.2), abs_of_neg hopp']; ring
  have hα : pairRelAngle (pairRelDisp z.1 z'.1) (pairRelDisp z.2 z'.2) = Real.pi := by
    rw [pairRelAngle_def, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, Real.norm_eq_abs,
      pairRelDisp_def, pairRelDisp_def, hprod, neg_div,
      div_self (mul_ne_zero (abs_ne_zero.mpr hq0) (abs_ne_zero.mpr hq1)), Real.arccos_neg_one]
  have hk_lt : rkParamK lam < 1 := by
    rw [rkParamK_def, Real.sqrt_lt' zero_lt_one, one_pow]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hcos_gt : -1 < Real.cos (rkParamK lam * Real.pi) := by
    simpa [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi
      (mul_pos (rkParamK_pos hlam.le) Real.pi_pos).le le_rfl (by nlinarith [Real.pi_pos])
  have hnorm_prod : 0 < 2 * ‖pairRelDisp z.1 z'.1‖ * ‖pairRelDisp z.2 z'.2‖ := by
    rw [pairRelDisp_def, pairRelDisp_def]; positivity [abs_pos.mpr hq0, abs_pos.mpr hq1]
  have hsum : ‖pairRelDisp z.1 z'.1‖ ^ 2 + ‖pairRelDisp z.2 z'.2‖ ^ 2 +
      2 * ‖pairRelDisp z.1 z'.1‖ * ‖pairRelDisp z.2 z'.2‖ = ((z.2 - z'.2) - (z.1 - z'.1)) ^ 2 := by
    rw [pairRelDisp_def, pairRelDisp_def, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      mul_assoc, ← abs_mul, abs_of_neg hopp']; ring
  have hgw_lt : gwCost z.1 z.2 z'.1 z'.2 < ((z.2 - z'.2) - (z.1 - z'.1)) ^ 2 := by
    rw [gwCost_def, Real.dist_eq, Real.dist_eq, sub_sq, sq_abs, sq_abs]
    nlinarith [hopp.trans_le (by positivity : (0 : ℝ) ≤ |z.1 - z'.1| * |z.2 - z'.2|),
      show ((z.2 - z'.2) - (z.1 - z'.1)) ^ 2 = (z.2 - z'.2) ^ 2 -
        2 * ((z.2 - z'.2) * (z.1 - z'.1)) + (z.1 - z'.1) ^ 2 by ring]
  have hcos_mul := mul_lt_mul_of_pos_left hcos_gt hnorm_prod
  exact ⟨by rw [h1, rkAnalyticPathAction_def, hα]; nlinarith,
    by rw [h1]; nlinarith [sq_nonneg ‖pairBarycenter z.2 z'.2 - pairBarycenter z.1 z'.1‖]⟩
end OneDimGWReduction
end Papers.arxiv_2609_20008
