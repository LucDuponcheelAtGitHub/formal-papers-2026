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
# Inner-Product Gromov–Wasserstein QOT and 1D Reductions (Appendix D.2)

Formalization of Appendix D.2 (`\label{app:IGW-OT}`, inner-product GW-OT, Eqs. (107)–(113)) and
Appendix D.2.1 (1D IGW-OT non-attainment and polarization notes, Eq. (114)) of Junda Ying, Zhiwei
Zeng, Peijie Zhou, and Lei Zhang, *Dynamic Generalized Gromov-Wasserstein Optimal Transport*
(`arXiv:2609.20008v2`), under standard Lean axioms.

## Main declarations

* **Appendix D.2 & D.2.1:** `igwCost`, `igwECost`, `igwStaticQOT`, `realIGWStaticQOT`,
  `igwLagrangian`, `ennrealIGWLagrangian`, `isVelocityConvexLagrangian_ennrealIGWLagrangian`,
  `igwSpliceSigma`, `igwCubicStep`, `realPathAction_igwLagrangian_of_zero_endpoint`,
  `igw_nonattainment_zero_zero`, `realPathAction_igwLagrangian`, `pathAction_ennrealIGWLagrangian`,
  `qotStatic_ennrealIGWLagrangian_eq_igwStaticQOT`, `igw1DCost`,
  `realPathAction_igwLagrangian_real`, `igw_1d_strict_gt_of_opp_signs`,
  `igw_1d_counterexample_opp_signs`, `igw_1d_attained_iff`, `polarization_diff_sq_sqrt_two`,
  `polarization_diff_sq_half`, `igw_polarization_counterexample`.

## Source notes

Two localized discrepancies in Appendix D.2.1 (`arXiv:2609.20008v2`, `preprint_version.tex` lines
1639 and 1653): (1) 1D IGW-OT non-attainment in the opposite-sign regime $x_0 x_1 < 0, y_0 y_1 < 0$
(sharp iff in `igw_1d_attained_iff`); (2) $1/\sqrt{2}$ polarization yields
$2\langle x_t, y_t\rangle$, while $1/2$ yields $\langle x_t, y_t\rangle$
(`polarization_diff_sq_half`). See `Papers/arxiv-2609.20008/README.md` (`Formalization Notes`).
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
private theorem realPathAction_eq_of_tendsto {L : ℝ → E → E → E → E → ℝ} {z z' : E × E} {a : ℝ}
    (hlb : ∀ x y, IsTravellingPairCurve z z' x y → a ≤ realPairCurveAction L x y) {f : ℝ → ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 a)) {δ : ℝ} (hδ : 0 < δ) (hub : ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      ∃ x y, IsTravellingPairCurve z z' x y ∧ realPairCurveAction L x y ≤ f ε) :
    realPathAction L z z' = a :=
  le_antisymm (ge_of_tendsto hf (Eventually.mono (Ioo_mem_nhdsGT hδ) fun ε hε ↦
      let ⟨_, _, hxy, hle⟩ := hub ε hε; (realPathAction_le_of_isTravellingPairCurve hxy
        ⟨a, fun _ ⟨p, h, hp⟩ ↦ hp ▸ hlb p.1 p.2 h⟩).trans hle))
    (le_csInf ⟨_, ⟨(_, _), isTravellingPairCurve_travellingDirac z z', rfl⟩⟩
      fun _ ⟨p, h, hp⟩ ↦ hp ▸ hlb p.1 p.2 h)
private theorem integral_sq_sub_mean_eq {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ s ∈ Set.uIcc a b, HasDerivAt f (f' s) s) (hf' : ContinuousOn f' (Set.uIcc a b)) :
    (∫ s in a..b, (f' s) ^ 2) - (f b - f a) ^ 2 / (b - a) =
      ∫ s in a..b, (f' s - (f b - f a) / (b - a)) ^ 2 := by
  set m : ℝ := (f b - f a) / (b - a); have hba : (b - a) ≠ 0 := (sub_pos.mpr hab).ne'
  have h1 : IntervalIntegrable f' volume a b := hf'.intervalIntegrable
  have h2 : IntervalIntegrable (fun s ↦ (f' s) ^ 2) volume a b := (hf'.pow 2).intervalIntegrable
  rw [show (fun s ↦ (f' s - m) ^ 2) = fun s ↦ ((f' s) ^ 2 - (2 * m) * f' s) + m ^ 2 from
      funext fun _ ↦ by ring,
    intervalIntegral.integral_add (h2.sub (h1.const_mul (2 * m))) intervalIntegrable_const,
    intervalIntegral.integral_sub h2 (h1.const_mul (2 * m)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hf h1]
  have hm : (2 * m) * (f b - f a) - m ^ 2 * (b - a) = (f b - f a) ^ 2 / (b - a) := by
    dsimp only [m]; field_simp; ring
  linarith
private theorem sub_sq_div_le_integral_sq {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ s ∈ Set.uIcc a b, HasDerivAt f (f' s) s) (hf' : ContinuousOn f' (Set.uIcc a b)) :
    (f b - f a) ^ 2 / (b - a) ≤ ∫ s in a..b, (f' s) ^ 2 := by
  linarith [integral_sq_sub_mean_eq hab hf hf', intervalIntegral.integral_nonneg (μ := volume)
    hab.le fun s _ ↦ sq_nonneg (f' s - (f b - f a) / (b - a))]
private theorem sub_sq_div_lt_integral_sq_of_ne {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hf : ∀ s ∈ Set.uIcc a b, HasDerivAt f (f' s) s) (hf' : ContinuousOn f' (Set.uIcc a b))
    (hc : c ∈ Set.Icc a b) (hne : f' c ≠ (f b - f a) / (b - a)) :
    (f b - f a) ^ 2 / (b - a) < ∫ s in a..b, (f' s) ^ 2 := by
  have hcont : ContinuousOn (fun s ↦ (f' s - (f b - f a) / (b - a)) ^ 2) (Set.Icc a b) :=
    Set.uIcc_of_le hab.le ▸ (hf'.sub continuousOn_const).pow 2
  linarith [integral_sq_sub_mean_eq hab hf hf', intervalIntegral.integral_pos hab hcont
    (fun _ _ ↦ sq_nonneg _) ⟨c, hc, sq_pos_iff.mpr (sub_ne_zero.mpr hne)⟩]
private theorem sq_add_div_le_mul_sum {r₀ r₁ t₁ s₂ : ℝ} (ht₁ : 0 < t₁) (hs₂ : 0 < s₂) :
    (r₀ + r₁) ^ 2 ≤ (t₁ + s₂) * (r₀ ^ 2 / t₁ + r₁ ^ 2 / s₂) := by
  have h : (r₀ + r₁) ^ 2 * (t₁ * s₂) ≤ (t₁ + s₂) * (s₂ * r₀ ^ 2 + t₁ * r₁ ^ 2) := by
    nlinarith [sq_nonneg (s₂ * r₀ - t₁ * r₁)]
  exact ((le_div_iff₀ (mul_pos ht₁ hs₂)).mpr h).trans_eq (by field_simp)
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
/-! ### Appendix D.2: Inner-Product Gromov–Wasserstein QOT (IGW-OT) Setup & Convexity -/
section IGWSetup
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Static IGW cost kernel $(\langle x_0, y_0\rangle - \langle x_1, y_1\rangle)^2$. -/
def igwCost (x₀ x₁ y₀ y₁ : E) : ℝ := (⟪x₀, y₀⟫ - ⟪x₁, y₁⟫) ^ 2
theorem igwCost_nonneg (x₀ x₁ y₀ y₁ : E) : 0 ≤ igwCost x₀ x₁ y₀ y₁ := sq_nonneg _
theorem igwCost_swap (x₀ x₁ y₀ y₁ : E) : igwCost y₀ y₁ x₀ x₁ = igwCost x₀ x₁ y₀ y₁ := by
  dsimp only [igwCost]; rw [real_inner_comm y₀ x₀, real_inner_comm y₁ x₁]
theorem igwCost_rev (x₀ x₁ y₀ y₁ : E) : igwCost x₁ x₀ y₁ y₀ = igwCost x₀ x₁ y₀ y₁ := sub_sq_comm _ _
/-- The `ℝ≥0∞`-valued static IGW cost kernel `ENNReal.ofReal (igwCost x₀ x₁ y₀ y₁)`. -/
def igwECost (x₀ x₁ y₀ y₁ : E) : ℝ≥0∞ := ENNReal.ofReal (igwCost x₀ x₁ y₀ y₁)
/-- The `ℝ≥0∞`-valued static IGW-OT objective `generalStaticQOT igwECost μ₀ μ₁`. -/
def igwStaticQOT [MeasurableSpace E] (μ₀ μ₁ : Measure E) : ℝ≥0∞ := generalStaticQOT igwECost μ₀ μ₁
/-- The `EReal`-valued static IGW-OT objective. -/
def realIGWStaticQOT [MeasurableSpace E] (μ₀ μ₁ : Measure E) : EReal :=
  realGeneralStaticQOT igwCost μ₀ μ₁
/-- Dynamic IGW Lagrangian $(\langle v_x, y\rangle + \langle x, v_y\rangle)^2$. -/
def igwLagrangian (_ : ℝ) (x y vx vy : E) : ℝ := (⟪vx, y⟫ + ⟪x, vy⟫) ^ 2
theorem igwLagrangian_nonneg (t : ℝ) (x y vx vy : E) : 0 ≤ igwLagrangian t x y vx vy := sq_nonneg _
@[simp] theorem igwLagrangian_zero_vel (t : ℝ) (x y : E) : igwLagrangian t x y 0 0 = 0 := by
  simp [igwLagrangian]
/-- The `ℝ≥0∞`-valued dynamic IGW Lagrangian. -/
def ennrealIGWLagrangian (t : ℝ) (x y vx vy : E) : ℝ≥0∞ :=
  ENNReal.ofReal (igwLagrangian t x y vx vy)
/-- Outer-product quadratic-form identity for `igwLagrangian`. -/
theorem igwLagrangian_eq_inner_outer (t : ℝ) (x y vx vy : E) : igwLagrangian t x y vx vy =
    ⟪vx, (⟪vx, y⟫ + ⟪x, vy⟫) • y⟫ + ⟪vy, (⟪vx, y⟫ + ⟪x, vy⟫) • x⟫ := by
  dsimp only [igwLagrangian]; rw [inner_smul_right, inner_smul_right, real_inner_comm vy x]; ring
/-- Time derivative of the inner-product trajectory $s \mapsto \langle x_s, y_s\rangle$. -/
theorem hasDerivAt_inner_pair {x y : ℝ → E} {vx vy : E} {t : ℝ} (hx : HasDerivAt x vx t)
    (hy : HasDerivAt y vy t) : HasDerivAt (fun s ↦ ⟪x s, y s⟫) (⟪vx, y t⟫ + ⟪x t, vy⟫) t :=
  (hx.inner ℝ hy).congr_deriv (add_comm _ _)
/-- Time derivative squared of $\langle x_t, y_t\rangle$ equals `igwLagrangian`. -/
theorem igwLagrangian_eq_timeDerivSq {x y : ℝ → E} {t : ℝ} (hx : DifferentiableAt ℝ x t)
    (hy : DifferentiableAt ℝ y t) :
    (deriv (fun s ↦ ⟪x s, y s⟫) t) ^ 2 = igwLagrangian t (x t) (y t) (deriv x t) (deriv y t) := by
  rw [(hasDerivAt_inner_pair hx.hasDerivAt hy.hasDerivAt).deriv]; rfl
/-- Velocity convexity of `igwLagrangian t x y` on `Set.univ`. -/
theorem convexOn_igwLagrangian (t : ℝ) (x y : E) :
    ConvexOn ℝ Set.univ (fun v : E × E ↦ igwLagrangian t x y v.1 v.2) := by
  refine ⟨convex_univ, fun u _ w _ a b ha hb hab ↦ ?_⟩; dsimp only [igwLagrangian]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    inner_add_left, inner_smul_left, inner_add_right, inner_smul_right, RCLike.conj_to_real]
  have hid := show a * (⟪u.1, y⟫ + ⟪x, u.2⟫) ^ 2 + b * (⟪w.1, y⟫ + ⟪x, w.2⟫) ^ 2 =
    (a + b) * (a * (⟪u.1, y⟫ + ⟪x, u.2⟫) ^ 2 + b * (⟪w.1, y⟫ + ⟪x, w.2⟫) ^ 2) by rw [hab, one_mul]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((⟪u.1, y⟫ + ⟪x, u.2⟫) -
    (⟪w.1, y⟫ + ⟪x, w.2⟫))), hid]
/-- Velocity convexity (`IsVelocityConvexLagrangian`) of `ennrealIGWLagrangian`. -/
theorem isVelocityConvexLagrangian_ennrealIGWLagrangian [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] :
    IsVelocityConvexLagrangian (E := E) (ennrealIGWLagrangian (E := E)) :=
  ⟨igwLagrangian (E := E), fun _ _ _ _ _ ↦ rfl, Continuous.measurable (by
      change Continuous fun w : ℝ × E × E × E × E ↦ (⟪w.2.2.2.1, w.2.2.1⟫ + ⟪w.2.1, w.2.2.2.2⟫) ^ 2
      fun_prop),
    fun _ x y ↦ by change Continuous fun v : E × E ↦ (⟪v.1, y⟫ + ⟪x, v.2⟫) ^ 2; fun_prop,
    convexOn_igwLagrangian, igwLagrangian_nonneg⟩
/-- Exact Jensen/inner-product identity for the IGW action along any travelling pair curve. -/
theorem realPairCurveAction_igwLagrangian_eq {z z' : E × E} {x y : ℝ → E}
    (h : IsTravellingPairCurve z z' x y) :
    realPairCurveAction igwLagrangian x y = igwCost z.1 z.2 z'.1 z'.2 +
      ∫ t in (0 : ℝ)..1, (deriv (fun s ↦ ⟪x s, y s⟫) t - (⟪z.2, z'.2⟫ - ⟪z.1, z'.1⟫)) ^ 2 := by
  have h1 : realPairCurveAction igwLagrangian x y =
      ∫ t in (0 : ℝ)..1, (deriv (fun s ↦ ⟪x s, y s⟫) t) ^ 2 :=
    intervalIntegral.integral_congr fun t _ ↦ (igwLagrangian_eq_timeDerivSq
      (h.1.differentiable one_ne_zero t) (h.2.1.differentiable one_ne_zero t)).symm
  have hkin := kineticAction_eq_travellingDirac_add_sq_sub (h.1.inner ℝ h.2.1)
    (show ⟪x 0, y 0⟫ = ⟪z.1, z'.1⟫ by simp [h.2.2.1, h.2.2.2.2.1])
    (show ⟪x 1, y 1⟫ = ⟪z.2, z'.2⟫ by simp [h.2.2.2.1, h.2.2.2.2.2])
  simp only [Real.norm_eq_abs, sq_abs] at hkin; dsimp only [igwCost]
  rw [h1, sub_sq_comm ⟪z.1, z'.1⟫ ⟪z.2, z'.2⟫]; linarith
/-- Unconditional lower bound on `realPairCurveAction igwLagrangian`. -/
theorem igwCost_le_realPairCurveAction_igwLagrangian {z z' : E × E} {x y : ℝ → E}
    (h : IsTravellingPairCurve z z' x y) :
    igwCost z.1 z.2 z'.1 z'.2 ≤ realPairCurveAction igwLagrangian x y := by
  rw [realPairCurveAction_igwLagrangian_eq h]
  linarith [intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    fun t _ ↦ sq_nonneg (deriv (fun s ↦ ⟪x s, y s⟫) t - (⟪z.2, z'.2⟫ - ⟪z.1, z'.1⟫))]
/-- Unconditional lower bound `igwCost z.1 z.2 z'.1 z'.2 ≤ realPathAction igwLagrangian z z'`. -/
theorem igwCost_le_realPathAction_igwLagrangian (z z' : E × E) :
    igwCost z.1 z.2 z'.1 z'.2 ≤ realPathAction igwLagrangian z z' :=
  le_csInf ⟨_, ⟨(_, _), isTravellingPairCurve_travellingDirac z z', rfl⟩⟩
    fun _ ⟨_, h, hp⟩ ↦ hp ▸ igwCost_le_realPairCurveAction_igwLagrangian h
/-- Exact lift `ENNReal.ofReal (realPairCurveAction igwLagrangian x y) = pairCurveAction ...`. -/
theorem ofReal_realPairCurveAction_igwLagrangian {z z' : E × E} {x y : ℝ → E}
    (h : IsTravellingPairCurve z z' x y) : ENNReal.ofReal (realPairCurveAction igwLagrangian x y) =
      pairCurveAction ennrealIGWLagrangian x y := by
  have hcx := h.1.continuous; have hcy := h.2.1.continuous
  have hcvx := cont_deriv h.1; have hcvy := cont_deriv h.2.1
  have hcont : Continuous fun t ↦ igwLagrangian t (x t) (y t) (deriv x t) (deriv y t) := by
    change Continuous fun t ↦ (⟪deriv x t, y t⟫ + ⟪x t, deriv y t⟫) ^ 2; fun_prop
  rw [realPairCurveAction_def, pairCurveAction_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      (ae_of_all _ fun t ↦ igwLagrangian_nonneg t _ _ _ _)]; rfl
/-- Unconditional lower bound on `pathAction ennrealIGWLagrangian`. -/
theorem igwECost_le_pathAction_ennrealIGWLagrangian (z z' : E × E) :
    igwECost z.1 z.2 z'.1 z'.2 ≤ pathAction ennrealIGWLagrangian z z' :=
  le_pathAction fun _ _ h ↦ (ofReal_realPairCurveAction_igwLagrangian h) ▸
    ENNReal.ofReal_le_ofReal (igwCost_le_realPairCurveAction_igwLagrangian h)
/-- Exact lift `pathAction ennrealIGWLagrangian z z' = ENNReal.ofReal (realPathAction ...)`. -/
theorem pathAction_ennrealIGWLagrangian_eq_ofReal_realPathAction (z z' : E × E) :
    pathAction ennrealIGWLagrangian z z' = ENNReal.ofReal (realPathAction igwLagrangian z z') :=
  pathAction_ofReal_eq_ofReal_realPathAction igwLagrangian_nonneg
    ofReal_realPairCurveAction_igwLagrangian z z'
private theorem realPairCurveAction_igwLagrangian_swap (x y : ℝ → E) :
    realPairCurveAction igwLagrangian y x = realPairCurveAction igwLagrangian x y := by
  simp only [realPairCurveAction_def, igwLagrangian]; congr 1; ext t
  rw [real_inner_comm (deriv x t) (y t), real_inner_comm (x t) (deriv y t), add_comm]
private theorem isTravellingPairCurve_swap_iff (z z' : E × E) (x y : ℝ → E) :
    IsTravellingPairCurve z' z y x ↔ IsTravellingPairCurve z z' x y := by
  simp only [isTravellingPairCurve_iff]; tauto
theorem realPathAction_igwLagrangian_swap (z z' : E × E) :
    realPathAction igwLagrangian z' z = realPathAction igwLagrangian z z' := by
  rw [realPathAction_def, realPathAction_def]; congr 1; ext a
  constructor <;> rintro ⟨⟨x, y⟩, h, rfl⟩
  · exact ⟨(y, x), (isTravellingPairCurve_swap_iff z z' y x).mp h,
      realPairCurveAction_igwLagrangian_swap x y⟩
  · exact ⟨(y, x), (isTravellingPairCurve_swap_iff z z' x y).mpr h,
      (realPairCurveAction_igwLagrangian_swap y x).symm⟩
private theorem isTravellingPairCurve_rev_iff (z z' : E × E) (x y : ℝ → E) :
    IsTravellingPairCurve (z.2, z.1) (z'.2, z'.1) (fun t ↦ x (1 - t)) (fun t ↦ y (1 - t)) ↔
      IsTravellingPairCurve z z' x y := by
  have hrev {f : ℝ → E} : ContDiff ℝ 1 (fun t ↦ f (1 - t)) ↔ ContDiff ℝ 1 f :=
    ⟨fun h ↦ (funext fun t ↦ by simp : (fun t ↦ f (1 - (1 - t))) = f) ▸
      h.comp (contDiff_const.sub contDiff_id), fun h ↦ h.comp (contDiff_const.sub contDiff_id)⟩
  simp only [isTravellingPairCurve_iff, hrev, sub_zero, sub_self]; tauto
private theorem realPairCurveAction_igwLagrangian_rev {x y : ℝ → E}
    (hx : Differentiable ℝ x) (hy : Differentiable ℝ y) :
    realPairCurveAction igwLagrangian (fun t ↦ x (1 - t)) (fun t ↦ y (1 - t)) =
      realPairCurveAction igwLagrangian x y := by
  have hd (f : ℝ → E) (hf : Differentiable ℝ f) (t : ℝ) :
      deriv (fun s ↦ f (1 - s)) t = -deriv f (1 - t) :=
    ((hf (1 - t)).hasDerivAt.scomp t ((hasDerivAt_id t).const_sub (1 : ℝ))).deriv.trans (by simp)
  rw [realPairCurveAction_def, realPairCurveAction_def, show (fun t : ℝ ↦
      igwLagrangian t (x (1 - t)) (y (1 - t)) (deriv (fun s ↦ x (1 - s)) t)
        (deriv (fun s ↦ y (1 - s)) t)) = fun t ↦ igwLagrangian (1 - t) (x (1 - t)) (y (1 - t))
        (deriv x (1 - t)) (deriv y (1 - t)) from funext fun t ↦ by
      dsimp only [igwLagrangian]; rw [hd x hx t, hd y hy t, inner_neg_left, inner_neg_right]; ring,
    intervalIntegral.integral_comp_sub_left
      (fun s ↦ igwLagrangian s (x s) (y s) (deriv x s) (deriv y s)) 1, sub_zero, sub_self]
theorem realPathAction_igwLagrangian_rev (z z' : E × E) :
    realPathAction igwLagrangian (z.2, z.1) (z'.2, z'.1) = realPathAction igwLagrangian z z' := by
  rw [realPathAction_def, realPathAction_def]; congr 1; ext a
  constructor <;> rintro ⟨⟨x, y⟩, h, rfl⟩ <;> exact ⟨(fun t ↦ x (1 - t), fun t ↦ y (1 - t)),
    by simpa using (isTravellingPairCurve_rev_iff _ _ x y).mpr h,
    realPairCurveAction_igwLagrangian_rev
      (h.1.differentiable one_ne_zero) (h.2.1.differentiable one_ne_zero)⟩
end IGWSetup
/-! ### Universal `C¹` Boundary-Delay Splice and Zero-Endpoint Evaluation -/
section BoundaryDelaySplice
/-- $C^1$ boundary-delay spline $\sigma_\varepsilon$ (`0` on `(-∞, ε]`, `1` at `1`). -/
def igwSpliceSigma (ε t : ℝ) : ℝ :=
  if t ≤ ε then 0 else if t ≤ 2 * ε then (t - ε) ^ 2 / (2 * ε * (1 - 3 / 2 * ε))
  else (t - 3 / 2 * ε) / (1 - 3 / 2 * ε)
/-- $C^1$ Hermite cubic step $\tau_\varepsilon$ (`0` on `(-∞, 0]`, `1` on `[ε, ∞)`). -/
def igwCubicStep (ε t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ ε then 3 * (t / ε) ^ 2 - 2 * (t / ε) ^ 3 else 1
private lemma hasDerivAt_piecewise_two {c : ℝ} {f₀ f₁ d₀ d₁ : ℝ → ℝ}
    (hf₀ : ∀ t, HasDerivAt f₀ (d₀ t) t) (hf₁ : ∀ t, HasDerivAt f₁ (d₁ t) t)
    (hfc : f₀ c = f₁ c) (hdc : d₀ c = d₁ c) (t : ℝ) :
    HasDerivAt (fun s ↦ if s ≤ c then f₀ s else f₁ s) (if t ≤ c then d₀ t else d₁ t) t := by
  let F : ℝ → ℝ := fun s ↦ if s ≤ c then f₀ s else f₁ s
  rcases lt_trichotomy t c with htc | rfl | htc
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd htc.le h]
    exact (hf₀ t).congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds htc) fun s hs ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hs) h)
  · simp only [le_refl, ↓reduceIte]
    have hl : HasDerivWithinAt F (d₀ t) (Set.Iic t) t :=
      (hf₀ t).hasDerivWithinAt.congr_of_eventuallyEq (eventually_of_mem self_mem_nhdsWithin
        fun s hs ↦ by simp [F, Set.mem_Iic.mp hs]) (by simp [F])
    have hr : HasDerivWithinAt F (d₀ t) (Set.Ici t) t :=
      ((hf₁ t).congr_deriv hdc.symm).hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ by
          rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hlt <;> simp [F, *])
        (by simp [F, hfc])
    have hu := hl.union hr; rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htc.not_ge]
    exact (hf₁ t).congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds htc) fun s hs ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs))
private lemma contDiff_piecewise_three {a b : ℝ} (hab : a < b) {f₀ f₁ f₂ d₀ d₁ d₂ : ℝ → ℝ}
    (hf₀ : ∀ t, HasDerivAt f₀ (d₀ t) t) (hf₁ : ∀ t, HasDerivAt f₁ (d₁ t) t)
    (hf₂ : ∀ t, HasDerivAt f₂ (d₂ t) t) (hfa : f₀ a = f₁ a) (hda : d₀ a = d₁ a)
    (hfb : f₁ b = f₂ b) (hdb : d₁ b = d₂ b)
    (hd₀ : Continuous d₀) (hd₁ : Continuous d₁) (hd₂ : Continuous d₂) :
    (∀ t, HasDerivAt (fun s ↦ if s ≤ a then f₀ s else if s ≤ b then f₁ s else f₂ s)
      (if t ≤ a then d₀ t else if t ≤ b then d₁ t else d₂ t) t) ∧
      ContDiff ℝ 1 (fun s ↦ if s ≤ a then f₀ s else if s ≤ b then f₁ s else f₂ s) := by
  have hd := hasDerivAt_piecewise_two hf₀ (hasDerivAt_piecewise_two hf₁ hf₂ hfb hdb)
    (by split_ifs with h <;> first | exact hfa | exact absurd hab.le h)
    (by split_ifs with h <;> first | exact hda | exact absurd hab.le h)
  refine ⟨hd, contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hd t).differentiableAt, ?_⟩⟩
  rw [show deriv (fun s ↦ if s ≤ a then f₀ s else if s ≤ b then f₁ s else f₂ s) =
      fun t ↦ if t ≤ a then d₀ t else if t ≤ b then d₁ t else d₂ t from funext fun t ↦ (hd t).deriv]
  exact continuous_if_le continuous_id continuous_const hd₀.continuousOn
    (continuous_if_le continuous_id continuous_const hd₁.continuousOn hd₂.continuousOn
      fun x hx ↦ by change x = b at hx; subst hx; exact hdb).continuousOn
    fun x hx ↦ by
      change x = a at hx; subst hx; split_ifs with h' <;> first | exact hda | exact absurd hab.le h'
private lemma igwSpliceSigma_deriv_and_contDiff {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    (∀ t, HasDerivAt (igwSpliceSigma ε)
        (if t ≤ ε then 0 else if t ≤ 2 * ε then (t - ε) / (ε * (1 - 3 / 2 * ε))
          else 1 / (1 - 3 / 2 * ε)) t) ∧ ContDiff ℝ 1 (igwSpliceSigma ε) := by
  have hD : (0 : ℝ) < 1 - 3 / 2 * ε := by linarith
  exact contDiff_piecewise_three (by linarith) (fun t ↦ hasDerivAt_const t (0 : ℝ))
    (fun t ↦ ((((hasDerivAt_id t).sub_const ε).pow 2).div_const
      (2 * ε * (1 - 3 / 2 * ε))).congr_deriv (by simp; norm_num; field_simp))
    (fun t ↦ by simpa using ((hasDerivAt_id t).sub_const (3 / 2 * ε)).div_const (1 - 3 / 2 * ε))
    (by simp) (by simp) (by field_simp; ring) (by field_simp; ring)
    continuous_const (by fun_prop) continuous_const
theorem contDiff_igwSpliceSigma {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ContDiff ℝ 1 (igwSpliceSigma ε) := (igwSpliceSigma_deriv_and_contDiff hε0 hε1).2
theorem deriv_igwSpliceSigma {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (t : ℝ) :
    deriv (igwSpliceSigma ε) t = if t ≤ ε then 0
      else if t ≤ 2 * ε then (t - ε) / (ε * (1 - 3 / 2 * ε)) else 1 / (1 - 3 / 2 * ε) :=
  ((igwSpliceSigma_deriv_and_contDiff hε0 hε1).1 t).deriv
theorem igwSpliceSigma_eq_zero_of_le {ε t : ℝ} (ht : t ≤ ε) : igwSpliceSigma ε t = 0 := by
  simp [igwSpliceSigma, ht]
theorem igwSpliceSigma_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) : igwSpliceSigma ε 1 = 1 := by
  simp [igwSpliceSigma, not_le.mpr (by linarith : ε < 1), not_le.mpr (by linarith : 2 * ε < 1),
    div_self (show (1 - 3 / 2 * ε : ℝ) ≠ 0 by linarith)]
private lemma igwCubicStep_deriv_and_contDiff {ε : ℝ} (hε0 : 0 < ε) :
    (∀ t, HasDerivAt (igwCubicStep ε)
        (if t ≤ 0 then 0 else if t ≤ ε then 6 * t * (ε - t) / ε ^ 3 else 0) t) ∧
      ContDiff ℝ 1 (igwCubicStep ε) :=
  contDiff_piecewise_three hε0 (fun t ↦ hasDerivAt_const t (0 : ℝ))
    (fun t ↦ (((((hasDerivAt_id t).div_const ε).pow 2).const_mul 3).sub
      (((hasDerivAt_id t).div_const ε).pow 3 |>.const_mul 2)).congr_deriv
      (by simp; field_simp; ring))
    (fun t ↦ hasDerivAt_const t (1 : ℝ)) (by simp) (by simp) (by field_simp; ring) (by simp)
    continuous_const (by fun_prop) continuous_const
theorem contDiff_igwCubicStep {ε : ℝ} (hε0 : 0 < ε) : ContDiff ℝ 1 (igwCubicStep ε) :=
  (igwCubicStep_deriv_and_contDiff hε0).2
theorem deriv_igwCubicStep {ε : ℝ} (hε0 : 0 < ε) (t : ℝ) : deriv (igwCubicStep ε) t =
    if t ≤ 0 then 0 else if t ≤ ε then 6 * t * (ε - t) / ε ^ 3 else 0 :=
  ((igwCubicStep_deriv_and_contDiff hε0).1 t).deriv
theorem igwCubicStep_eq_zero_of_le {ε t : ℝ} (ht : t ≤ 0) : igwCubicStep ε t = 0 := by
  simp [igwCubicStep, ht]
theorem igwCubicStep_eq_one_of_le {ε t : ℝ} (hε0 : 0 < ε) (ht : ε ≤ t) : igwCubicStep ε t = 1 := by
  have h0 : ¬ t ≤ 0 := not_le.mpr (lt_of_lt_of_le hε0 ht)
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [igwCubicStep, h0, div_self hε0.ne']; norm_num
  · simp [igwCubicStep, h0, not_le.mpr hlt]
/-- Exact action integral of the `igwSpliceSigma` boundary-delay spline on `[0, 1]`. -/
theorem integral_deriv_igwSpliceSigma_sq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∫ t in (0 : ℝ)..1, (deriv (igwSpliceSigma ε) t) ^ 2 =
      (1 - 5 / 3 * ε) / (1 - 3 / 2 * ε) ^ 2 := by
  have hD : (1 - 3 / 2 * ε : ℝ) ≠ 0 := by linarith
  have hint (a b : ℝ) : IntervalIntegrable (fun t ↦ (deriv (igwSpliceSigma ε) t) ^ 2) volume a b :=
    ((cont_deriv (contDiff_igwSpliceSigma hε0 hε1)).pow 2).intervalIntegrable a b
  have hi1 : ∫ t in (0 : ℝ)..ε, (deriv (igwSpliceSigma ε) t) ^ 2 = 0 := by
    rw [intervalIntegral_eq_of_eqOn_Ioo hε0.le (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
      simp [deriv_igwSpliceSigma hε0 hε1 t, ht.2.le]]; simp
  have hi2 : ∫ t in ε..(2 * ε), (deriv (igwSpliceSigma ε) t) ^ 2 =
      ε / (3 * (1 - 3 / 2 * ε) ^ 2) := by
    have hcont : Continuous fun t ↦ (t - ε) ^ 2 / (ε * (1 - 3 / 2 * ε)) ^ 2 := by fun_prop
    rw [intervalIntegral_eq_of_eqOn_Ioo (by linarith)
        (g := fun t ↦ (t - ε) ^ 2 / (ε * (1 - 3 / 2 * ε)) ^ 2) fun t ht ↦ by
          simp [deriv_igwSpliceSigma hε0 hε1 t, not_le.mpr ht.1, ht.2.le, div_pow],
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ (t - ε) ^ 3 / (3 * (ε * (1 - 3 / 2 * ε)) ^ 2))
        (fun t _ ↦ ((((hasDerivAt_id t).sub_const ε).pow 3).div_const
          (3 * (ε * (1 - 3 / 2 * ε)) ^ 2)).congr_deriv (by simp; norm_num; field_simp))
        (hcont.intervalIntegrable _ _)]; field_simp; ring
  have hi3 : ∫ t in (2 * ε)..1, (deriv (igwSpliceSigma ε) t) ^ 2 =
      (1 - 2 * ε) / (1 - 3 / 2 * ε) ^ 2 := by
    rw [intervalIntegral_eq_of_eqOn_Ioo (by linarith) (g := fun _ ↦ 1 / (1 - 3 / 2 * ε) ^ 2)
        fun t ht ↦ by simp [deriv_igwSpliceSigma hε0 hε1 t,
          not_le.mpr (by linarith [ht.1] : ε < t), not_le.mpr ht.1],
      intervalIntegral.integral_const, smul_eq_mul, mul_one_div]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (2 * ε)) (hint (2 * ε) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 ε) (hint ε (2 * ε)),
    hi1, hi2, hi3, zero_add]; field_simp; ring
theorem tendsto_igwSpliceSigma_factor :
    Tendsto (fun ε : ℝ ↦ (1 - 5 / 3 * ε) / (1 - 3 / 2 * ε) ^ 2) (𝓝[>] 0) (𝓝 1) :=
  (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num) :
    ContinuousAt (fun ε : ℝ ↦ (1 - 5 / 3 * ε) / (1 - 3 / 2 * ε) ^ 2) 0).tendsto.mono_left
      nhdsWithin_le_nhds |>.congr' (Eventually.of_forall fun _ ↦ rfl) |>.trans_eq (by norm_num)
section SplicePairCurves
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private lemma igwLagrangian_eq_deriv_sq_of_eventuallyEq {x y : ℝ → E} (hx : ContDiff ℝ 1 x)
    (hy : ContDiff ℝ 1 y) {g : ℝ → ℝ} {t : ℝ} (hfe : (fun s ↦ ⟪x s, y s⟫) =ᶠ[𝓝 t] g) :
    igwLagrangian t (x t) (y t) (deriv x t) (deriv y t) = (deriv g t) ^ 2 := by
  rw [← igwLagrangian_eq_timeDerivSq (hx.differentiable one_ne_zero t)
    (hy.differentiable one_ne_zero t), hfe.deriv_eq]
/-- First coordinate of the universal `C¹` boundary-delay splice starting from `x 0 = 0`. -/
def igwZeroStartPairFst (ε : ℝ) (x₁ : E) (t : ℝ) : E := igwSpliceSigma ε t • x₁
/-- Second coordinate of the universal `C¹` boundary-delay splice transitioning `y₀ → y₁`. -/
def igwZeroStartPairSnd (ε : ℝ) (y₀ y₁ : E) (t : ℝ) : E :=
  (1 - igwCubicStep ε t) • y₀ + igwCubicStep ε t • y₁
theorem igwZeroStartPair_spec {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (x₁ y₀ y₁ : E) :
    IsTravellingPairCurve (0, x₁) (y₀, y₁)
        (igwZeroStartPairFst ε x₁) (igwZeroStartPairSnd ε y₀ y₁) ∧
      realPairCurveAction igwLagrangian (igwZeroStartPairFst ε x₁) (igwZeroStartPairSnd ε y₀ y₁) =
        ⟪x₁, y₁⟫ ^ 2 * ((1 - 5 / 3 * ε) / (1 - 3 / 2 * ε) ^ 2) := by
  have hσ := contDiff_igwSpliceSigma hε0 hε1; have hτ := contDiff_igwCubicStep hε0
  have hx_c1 : ContDiff ℝ 1 (igwZeroStartPairFst ε x₁) := hσ.smul (contDiff_const (c := x₁))
  have hy_c1 : ContDiff ℝ 1 (igwZeroStartPairSnd ε y₀ y₁) :=
    ((contDiff_const.sub hτ).smul contDiff_const).add (hτ.smul contDiff_const)
  refine ⟨⟨hx_c1, hy_c1, by simp [igwZeroStartPairFst, igwSpliceSigma_eq_zero_of_le hε0.le],
    by simp [igwZeroStartPairFst, igwSpliceSigma_one hε0 hε1],
    by simp [igwZeroStartPairSnd, igwCubicStep_eq_zero_of_le le_rfl],
    by rw [igwZeroStartPairSnd, igwCubicStep_eq_one_of_le hε0 (by linarith)]; simp⟩, ?_⟩
  rw [realPairCurveAction_def, intervalIntegral_eq_of_eqOn_Ioo zero_le_one
      (g := fun t ↦ ⟪x₁, y₁⟫ ^ 2 * (deriv (igwSpliceSigma ε) t) ^ 2) fun t ht ↦ by
        have hr : (fun s ↦ ⟪igwZeroStartPairFst ε x₁ s, igwZeroStartPairSnd ε y₀ y₁ s⟫) =ᶠ[𝓝 t]
            fun s ↦ igwSpliceSigma ε s * ⟪x₁, y₁⟫ :=
          eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s _ ↦ by
            dsimp only [igwZeroStartPairFst, igwZeroStartPairSnd]
            by_cases hse : s ≤ ε; · simp [igwSpliceSigma_eq_zero_of_le hse]
            rw [igwCubicStep_eq_one_of_le hε0 (not_le.mp hse).le]; simp [inner_smul_left]
        dsimp only; rw [igwLagrangian_eq_deriv_sq_of_eventuallyEq hx_c1 hy_c1 hr,
          (((hσ.differentiable one_ne_zero t).hasDerivAt).mul_const ⟪x₁, y₁⟫).deriv]; ring,
    intervalIntegral.integral_const_mul, integral_deriv_igwSpliceSigma_sq hε0 hε1]
/-- Exact action formula when starting at `(0, 0)` with the universal boundary-delay splice. -/
theorem realPairCurveAction_igwZeroStartPair_zero_zero {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (x₁ y₁ : E) :
    realPairCurveAction igwLagrangian (igwZeroStartPairFst ε x₁) (igwZeroStartPairSnd ε 0 y₁) =
      ⟪x₁, y₁⟫ ^ 2 * ((1 - 5 / 3 * ε) / (1 - 3 / 2 * ε) ^ 2) :=
  (igwZeroStartPair_spec hε0 hε1 x₁ 0 y₁).2
private theorem realPathAction_igwLagrangian_of_fst_zero {z z' : E × E} (hz1 : z.1 = 0) :
    realPathAction igwLagrangian z z' = igwCost z.1 z.2 z'.1 z'.2 :=
  realPathAction_eq_of_tendsto (fun _ _ h ↦ igwCost_le_realPairCurveAction_igwLagrangian h)
    (by simpa [igwCost, hz1] using tendsto_const_nhds.mul tendsto_igwSpliceSigma_factor)
    (by norm_num : (0 : ℝ) < 1 / 4) fun ε hε ↦
      let ⟨htrav, hact⟩ := igwZeroStartPair_spec hε.1 hε.2 z.2 z'.1 z'.2
      ⟨_, _, by rwa [show z = (0, z.2) from Prod.ext hz1 rfl], hact.le⟩
/-- Exact `igwLagrangian` path action whenever any endpoint in `E` vanishes. -/
theorem realPathAction_igwLagrangian_of_zero_endpoint {z z' : E × E}
    (hz : z.1 = 0 ∨ z.2 = 0 ∨ z'.1 = 0 ∨ z'.2 = 0) :
    realPathAction igwLagrangian z z' = igwCost z.1 z.2 z'.1 z'.2 := by
  rcases hz with h | h | h | h
  · exact realPathAction_igwLagrangian_of_fst_zero h
  · rw [← realPathAction_igwLagrangian_rev z z', ← igwCost_rev z.1 z.2 z'.1 z'.2]
    exact realPathAction_igwLagrangian_of_fst_zero h
  · rw [← realPathAction_igwLagrangian_swap z z', ← igwCost_swap z.1 z.2 z'.1 z'.2]
    exact realPathAction_igwLagrangian_of_fst_zero h
  · rw [← realPathAction_igwLagrangian_swap z z', ← realPathAction_igwLagrangian_rev z' z,
      ← igwCost_swap z.1 z.2 z'.1 z'.2, ← igwCost_rev z'.1 z'.2 z.1 z.2]
    exact realPathAction_igwLagrangian_of_fst_zero h
private theorem igw_eq_travellingDirac_of_attained {z z' : E × E} {x y : ℝ → E}
    (h : IsTravellingPairCurve z z' x y)
    (heq : realPairCurveAction igwLagrangian x y = igwCost z.1 z.2 z'.1 z'.2) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ⟪x t, y t⟫ = travellingDirac ⟪z.1, z'.1⟫ ⟪z.2, z'.2⟫ t := by
  have hr_c1 : ContDiff ℝ 1 (fun s ↦ ⟪x s, y s⟫) := h.1.inner ℝ h.2.1
  have h0 : ⟪x 0, y 0⟫ = ⟪z.1, z'.1⟫ := by simp [h.2.2.1, h.2.2.2.2.1]
  have h1 : ⟪x 1, y 1⟫ = ⟪z.2, z'.2⟫ := by simp [h.2.2.2.1, h.2.2.2.2.2]
  have hk := kineticAction_eq_travellingDirac_add_sq_sub hr_c1 h0 h1
  simp only [Real.norm_eq_abs, sq_abs] at hk
  exact (barycenter_kinetic_eq_iff_eq_travellingDirac hr_c1 h0 h1).mp
    (by simp only [Real.norm_eq_abs, sq_abs]; linarith [realPairCurveAction_igwLagrangian_eq h])
/-- Non-attainment at `(0, 0)` when `z.1 = 0`, `z'.1 = 0`, and `⟪z.2, z'.2⟫ ≠ 0`. -/
theorem igw_nonattainment_zero_zero {z z' : E × E} (hz : z.1 = 0) (hz' : z'.1 = 0)
    (hne : ⟪z.2, z'.2⟫ ≠ 0) {x y : ℝ → E} (h : IsTravellingPairCurve z z' x y) :
    igwCost z.1 z.2 z'.1 z'.2 < realPairCurveAction igwLagrangian x y := by
  refine lt_of_le_of_ne (igwCost_le_realPairCurveAction_igwLagrangian h) fun heq ↦ ?_
  have hbar := igw_eq_travellingDirac_of_attained h heq.symm
  have hr_c1 : ContDiff ℝ 1 (fun s ↦ ⟪x s, y s⟫) := h.1.inner ℝ h.2.1
  have hdr0 : deriv (fun s ↦ ⟪x s, y s⟫) 0 = 0 := by
    have hd := (hasDerivAt_inner_pair (h.1.differentiable one_ne_zero 0).hasDerivAt
      (h.2.1.differentiable one_ne_zero 0).hasDerivAt).deriv
    rwa [h.2.2.1, h.2.2.2.2.1, hz, hz', inner_zero_right, inner_zero_left, add_zero] at hd
  exact hne (hdr0 ▸ (uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _
    ((hr_c1.differentiable one_ne_zero 0).hasDerivAt.hasDerivWithinAt)
    ((((hasDerivAt_id (0 : ℝ)).mul_const ⟪z.2, z'.2⟫).congr_deriv
      (one_mul _)).hasDerivWithinAt.congr
      (fun s hs ↦ by simpa [travellingDirac_def, hz, hz'] using hbar s hs)
      (by simp [h.2.2.1, hz]))).symm
end SplicePairCurves
end BoundaryDelaySplice
/-! ### Dimension `d ≥ 2` Exact Evaluation of the IGW Path Action and Static Equivalence -/
section HighDimIGW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private theorem igw_gramSchmidt_attains {x : ℝ → E} {x₀ x₁ y₀ y₁ : E} (hx : ContDiff ℝ 1 x)
    (hx0 : x 0 = x₀) (hx1 : x 1 = x₁) (hx_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, x t ≠ 0) :
    ∃ y : ℝ → E, IsTravellingPairCurve (x₀, x₁) (y₀, y₁) x y ∧
      realPairCurveAction igwLagrangian x y = igwCost x₀ x₁ y₀ y₁ := by
  let yLin := travellingDirac y₀ y₁; let r := travellingDirac ⟪x₀, y₀⟫ ⟪x₁, y₁⟫
  let yRaw : ℝ → E := fun t ↦ yLin t + ((r t - ⟪x t, yLin t⟫) / ‖x t‖ ^ 2) • x t
  have hc1_raw : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 yRaw t := fun t ht ↦ by
    have hxx_ne : ⟪x t, x t⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hx_ne t ht))
    have hquot : ContDiffAt ℝ 1 (fun s ↦ (r s - ⟪x s, yLin s⟫) / ‖x s‖ ^ 2) t := by
      simp_rw [← real_inner_self_eq_norm_sq]
      exact (((contDiff_travellingDirac ⟪x₀, y₀⟫ ⟪x₁, y₁⟫).sub
        (hx.inner ℝ (contDiff_travellingDirac y₀ y₁))).contDiffAt).div
        (hx.inner ℝ hx).contDiffAt hxx_ne
    exact (contDiff_travellingDirac y₀ y₁).contDiffAt.add (hquot.smul hx.contDiffAt)
  let y : ℝ → E := extendUnitC1 yRaw (deriv yRaw)
  have hy_c1 := contDiff_extendUnitC1
    (fun t ht ↦ ((hc1_raw t ht).differentiableAt one_ne_zero).hasDerivAt)
    (fun t ht ↦ ((hc1_raw t ht).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const |>.continuousWithinAt)
  refine ⟨y, ⟨hx, hy_c1, hx0, hx1,
    by simp [y, extendUnitC1_eq_of_mem_Icc _ _ ⟨le_rfl, zero_le_one⟩, yRaw, yLin, r, hx0],
    by simp [y, extendUnitC1_eq_of_mem_Icc _ _ ⟨zero_le_one, le_rfl⟩, yRaw, yLin, r, hx1]⟩, ?_⟩
  have h_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, ⟪x t, y t⟫ = r t := fun t ht ↦ by
    simp only [y, extendUnitC1_eq_of_mem_Icc _ _ ht, yRaw, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hx_ne t ht)))]; ring
  rw [realPairCurveAction_def, intervalIntegral_eq_of_eqOn_Ioo zero_le_one
      (g := fun _ ↦ igwCost x₀ x₁ y₀ y₁) fun t ht ↦ by
        have hfe := eventually_of_mem (Ioo_mem_nhds ht.1 ht.2)
          fun s hs ↦ h_in s (Set.Ioo_subset_Icc_self hs)
        dsimp only; rw [igwLagrangian_eq_deriv_sq_of_eventuallyEq hx hy_c1 hfe,
          (hasDerivAt_travellingDirac ⟪x₀, y₀⟫ ⟪x₁, y₁⟫ t).deriv, sub_sq_comm]; rfl,
    intervalIntegral.integral_const, sub_zero, one_smul]
section FiniteDim
variable [FiniteDimensional ℝ E]
private theorem igwNonvanishingFst_spec (hdim : 2 ≤ Module.finrank ℝ E) {x₀ x₁ : E}
    (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0) :
    let x : ℝ → E := if 0 < ‖x₀‖ * ‖x₁‖ + ⟪x₀, x₁⟫ then travellingDirac x₀ x₁
      else fun t ↦ (1 - t) • x₀ + t • x₁ + (t * (1 - t)) • rkFallbackOrth hdim x₀
    ContDiff ℝ 1 x ∧ x 0 = x₀ ∧ x 1 = x₁ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, x t ≠ 0 := by
  intro x; by_cases hpos : 0 < ‖x₀‖ * ‖x₁‖ + ⟪x₀, x₁⟫
  · have hx_def : x = travellingDirac x₀ x₁ := ite_eq_left_iff.mpr fun h ↦ absurd hpos h
    refine ⟨hx_def ▸ contDiff_travellingDirac x₀ x₁, by simp [hx_def], by simp [hx_def],
      fun t ht hxt ↦ ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0; · exact hx₀ (by simpa [hx_def] using hxt)
    rcases eq_or_lt_of_le ht.2 with rfl | ht1; · exact hx₁ (by simpa [hx_def] using hxt)
    have hsq : ‖x t‖ ^ 2 = 0 := by rw [hxt, norm_zero, zero_pow two_ne_zero]
    rw [hx_def, travellingDirac_def, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
      Real.norm_of_nonneg ht.1] at hsq
    nlinarith [sq_nonneg ((1 - t) * ‖x₀‖ - t * ‖x₁‖), mul_pos ht0 (sub_pos.mpr ht1)]
  · have hx_def : x = fun t ↦ (1 - t) • x₀ + t • x₁ +
        (t * (1 - t)) • rkFallbackOrth hdim x₀ := ite_eq_right_iff.mpr fun h ↦ absurd h hpos
    refine ⟨hx_def ▸ (((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)).add
      ((contDiff_id.mul (contDiff_const.sub contDiff_id)).smul contDiff_const),
      by simp [hx_def], by simp [hx_def], fun t ht hxt ↦ ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0; · exact hx₀ (by simpa [hx_def] using hxt)
    rcases eq_or_lt_of_le ht.2 with rfl | ht1; · exact hx₁ (by simpa [hx_def] using hxt)
    obtain ⟨hu_norm, hu_x0⟩ := rkFallbackOrth_spec' hdim x₀
    have hin : ⟪x₀, x₁⟫ = -(‖x₀‖ * ‖x₁‖) :=
      by linarith [(abs_le.mp (abs_real_inner_le_norm x₀ x₁)).1]
    have hcol : ‖‖x₀‖ • x₁ + ‖x₁‖ • x₀‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (norm_nonneg _), real_inner_comm, hin]; ring
    have h0 : ⟪‖x₀‖ • x₁ + ‖x₁‖ • x₀, rkFallbackOrth hdim x₀⟫ = 0 := by
      rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hcol), inner_zero_left]
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hu_x0, mul_zero,
      add_zero] at h0
    have hu_x1 := (mul_eq_zero.mp h0).resolve_left (norm_ne_zero_iff.mpr hx₀)
    have hin_pos : 0 < ⟪x t, rkFallbackOrth hdim x₀⟫ := by
      simp only [hx_def, inner_add_left, inner_smul_left, RCLike.conj_to_real, hu_x0, hu_x1,
        real_inner_self_eq_norm_sq, hu_norm]; nlinarith [mul_pos ht0 (sub_pos.mpr ht1)]
    rw [hxt, inner_zero_left] at hin_pos; exact lt_irrefl 0 hin_pos
/-- Dimension `≥ 2` IGW path action evaluation (`realPathAction`). -/
theorem realPathAction_igwLagrangian (hdim : 2 ≤ Module.finrank ℝ E) (z z' : E × E) :
    realPathAction igwLagrangian z z' = igwCost z.1 z.2 z'.1 z'.2 := by
  by_cases hx0 : z.1 = 0; · exact realPathAction_igwLagrangian_of_zero_endpoint (Or.inl hx0)
  by_cases hx1 : z.2 = 0
  · exact realPathAction_igwLagrangian_of_zero_endpoint (Or.inr (Or.inl hx1))
  obtain ⟨hc1, h0, h1, hne⟩ := igwNonvanishingFst_spec hdim hx0 hx1
  obtain ⟨y, htrav, hact⟩ := igw_gramSchmidt_attains (y₀ := z'.1) (y₁ := z'.2) hc1 h0 h1 hne
  exact realPathAction_eq_of_attained
    (fun _ _ h ↦ igwCost_le_realPairCurveAction_igwLagrangian h) htrav hact
/-- Dimension `≥ 2` IGW path action evaluation (`pathAction`). -/
theorem pathAction_ennrealIGWLagrangian (hdim : 2 ≤ Module.finrank ℝ E) (z z' : E × E) :
    pathAction ennrealIGWLagrangian z z' = igwECost z.1 z.2 z'.1 z'.2 := by
  rw [pathAction_ennrealIGWLagrangian_eq_ofReal_realPathAction,
    realPathAction_igwLagrangian hdim]; rfl
/-- Static IGW-OT equivalence in dimension `≥ 2` (`qotStatic = igwStaticQOT`). -/
theorem qotStatic_ennrealIGWLagrangian_eq_igwStaticQOT [MeasurableSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) (μ₀ μ₁ : Measure E) :
    qotStatic ennrealIGWLagrangian μ₀ μ₁ = igwStaticQOT μ₀ μ₁ := by
  simp only [qotStatic_def, igwStaticQOT, generalStaticQOT_def, generalStaticQOTCost_def,
    pathAction_ennrealIGWLagrangian hdim]
end FiniteDim
end HighDimIGW
/-! ### Appendix D.2.1: One-Dimensional IGW-OT (`E = ℝ`), Non-Attainment, Polarization -/
section OneDimIGWAndErrata
/-- Exact 1D (`E = ℝ`) IGW path action formula. -/
def igw1DCost (x₀ x₁ y₀ y₁ : ℝ) : ℝ :=
  if x₀ * x₁ < 0 ∧ y₀ * y₁ < 0 then (|x₀ * y₀| + |x₁ * y₁|) ^ 2 else (x₁ * y₁ - x₀ * y₀) ^ 2
private lemma igwCost_real (x₀ x₁ y₀ y₁ : ℝ) : igwCost x₀ x₁ y₀ y₁ = (x₁ * y₁ - x₀ * y₀) ^ 2 := by
  dsimp only [igwCost]; simp only [RCLike.inner_apply, conj_trivial]; ring
private lemma exists_zero_of_mul_neg {f : ℝ → ℝ} {a b : ℝ} (hfc : Continuous f)
    (hf0 : f 0 = a) (hf1 : f 1 = b) (hab : a * b < 0) : ∃ t ∈ Set.Icc (0 : ℝ) 1, f t = 0 := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hab.ne) with ha | ha
  · exact intermediate_value_Icc zero_le_one hfc.continuousOn ⟨by linarith, by nlinarith⟩
  · exact intermediate_value_Icc' zero_le_one hfc.continuousOn ⟨by nlinarith, by linarith⟩
private theorem igw_1d_strict_gt_and_le {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ * x₁ < 0) (hy : y₀ * y₁ < 0)
    {x y : ℝ → ℝ} (h : IsTravellingPairCurve (x₀, x₁) (y₀, y₁) x y) :
    (|x₀ * y₀| + |x₁ * y₁|) ^ 2 < realPairCurveAction igwLagrangian x y := by
  let r : ℝ → ℝ := fun t ↦ ⟪x t, y t⟫
  have hr_c1 : ContDiff ℝ 1 r := h.1.inner ℝ h.2.1; have hdr_cont := cont_deriv hr_c1
  have hr_hd (s : ℝ) : HasDerivAt r (deriv r s) s := (hr_c1.differentiable one_ne_zero s).hasDerivAt
  obtain ⟨tx, htx_mem, htx_z⟩ := exists_zero_of_mul_neg h.1.continuous h.2.2.1 h.2.2.2.1 hx
  obtain ⟨ty, hty_mem, hty_z⟩ := exists_zero_of_mul_neg h.2.1.continuous h.2.2.2.2.1 h.2.2.2.2.2 hy
  let Z : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | r t = 0}
  have hZ_cl : IsClosed Z := isClosed_Icc.inter (isClosed_eq hr_c1.continuous continuous_const)
  have hZ_bb : BddBelow Z := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hZ_ba : BddAbove Z := ⟨1, fun _ ht ↦ ht.1.2⟩
  let t₁ := sInf Z; let t₂ := sSup Z
  have ht₁_mem := hZ_cl.csInf_mem ⟨tx, htx_mem, by simp [r, htx_z]⟩ hZ_bb
  have ht₂_mem := hZ_cl.csSup_mem ⟨tx, htx_mem, by simp [r, htx_z]⟩ hZ_ba
  have hr0_eq : r 0 = x₀ * y₀ := by simp [r, h.2.2.1, h.2.2.2.2.1, mul_comm]
  have hr1_eq : r 1 = x₁ * y₁ := by simp [r, h.2.2.2.1, h.2.2.2.2.2, mul_comm]
  have hr0_ne := hr0_eq ▸ mul_ne_zero (left_ne_zero_of_mul hx.ne) (left_ne_zero_of_mul hy.ne)
  have hr1_ne := hr1_eq ▸ mul_ne_zero (right_ne_zero_of_mul hx.ne) (right_ne_zero_of_mul hy.ne)
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ hr0_ne (h0 ▸ ht₁_mem.2)
  have ht₂_lt : t₂ < 1 := lt_of_le_of_ne ht₂_mem.1.2 fun h1 ↦ hr1_ne (h1 ▸ ht₂_mem.2)
  have ht₁_le : t₁ ≤ t₂ := csInf_le hZ_bb ht₂_mem
  have hint (a b : ℝ) : IntervalIntegrable (fun t ↦ (deriv r t) ^ 2) volume a b :=
    (hdr_cont.pow 2).intervalIntegrable a b
  have hact_eq : realPairCurveAction igwLagrangian x y = (∫ t in (0 : ℝ)..t₁, (deriv r t) ^ 2) +
      (∫ t in t₁..t₂, (deriv r t) ^ 2) + (∫ t in t₂..1, (deriv r t) ^ 2) := by
    rw [realPairCurveAction_def, intervalIntegral.integral_congr fun t _ ↦
        (igwLagrangian_eq_timeDerivSq (h.1.differentiable one_ne_zero t)
          (h.2.1.differentiable one_ne_zero t)).symm,
      intervalIntegral.integral_add_adjacent_intervals (hint 0 t₁) (hint t₁ t₂),
      intervalIntegral.integral_add_adjacent_intervals (hint 0 t₂) (hint t₂ 1)]
  have hleft : |x₀ * y₀| ^ 2 / t₁ ≤ ∫ t in (0 : ℝ)..t₁, (deriv r t) ^ 2 := by
    have h1 := sub_sq_div_le_integral_sq ht₁_pos (fun s _ ↦ hr_hd s) hdr_cont.continuousOn
    rw [hr0_eq, ht₁_mem.2, sub_zero, zero_sub, neg_sq] at h1; rwa [sq_abs]
  have hright : |x₁ * y₁| ^ 2 / (1 - t₂) ≤ ∫ t in t₂..1, (deriv r t) ^ 2 := by
    have h1 := sub_sq_div_le_integral_sq ht₂_lt (fun s _ ↦ hr_hd s) hdr_cont.continuousOn
    rw [hr1_eq, ht₂_mem.2, sub_zero] at h1; rwa [sq_abs]
  have hmid : 0 ≤ ∫ t in t₁..t₂, (deriv r t) ^ 2 :=
    intervalIntegral.integral_nonneg (μ := volume) ht₁_le fun _ _ ↦ sq_nonneg (deriv r _)
  have hmul := sq_add_div_le_mul_sum ht₁_pos (sub_pos.mpr ht₂_lt)
    (r₀ := |x₀ * y₀|) (r₁ := |x₁ * y₁|)
  have hsum_pos : 0 < |x₀ * y₀| ^ 2 / t₁ + |x₁ * y₁| ^ 2 / (1 - t₂) := by
    have : 0 < |x₀ * y₀| ^ 2 := sq_pos_iff.mpr (abs_ne_zero.mpr (hr0_eq ▸ hr0_ne)); positivity
  rcases eq_or_lt_of_le ht₁_le with h12 | h12
  · have htz {t : ℝ} (ht : t ∈ Z) : t = t₁ :=
      le_antisymm (h12 ▸ le_csSup hZ_ba ht) (csInf_le hZ_bb ht)
    have hdr_t1 : deriv r t₁ = 0 := by
      have hd := (hasDerivAt_inner_pair (h.1.differentiable one_ne_zero t₁).hasDerivAt
        (h.2.1.differentiable one_ne_zero t₁).hasDerivAt).deriv
      simpa [r, RCLike.inner_apply, conj_trivial, htz ⟨htx_mem, by simp [r, htx_z]⟩ ▸ htx_z,
        htz ⟨hty_mem, by simp [r, hty_z]⟩ ▸ hty_z] using hd
    have hlt_left : |x₀ * y₀| ^ 2 / t₁ < ∫ t in (0 : ℝ)..t₁, (deriv r t) ^ 2 := by
      have h1 := sub_sq_div_lt_integral_sq_of_ne ht₁_pos (fun s _ ↦ hr_hd s)
        hdr_cont.continuousOn ⟨ht₁_pos.le, le_rfl⟩ (by
          rw [hdr_t1, ht₁_mem.2, zero_sub, sub_zero]
          exact Ne.symm (div_ne_zero (neg_ne_zero.mpr hr0_ne) ht₁_pos.ne'))
      rw [hr0_eq, ht₁_mem.2, sub_zero, zero_sub, neg_sq] at h1; rwa [sq_abs]
    have h2 : (|x₀ * y₀| + |x₁ * y₁|) ^ 2 ≤ |x₀ * y₀| ^ 2 / t₁ + |x₁ * y₁| ^ 2 / (1 - t₂) :=
      hmul.trans (by nlinarith [show t₁ + (1 - t₂) ≤ 1 by linarith])
    linarith
  · have h2 : (|x₀ * y₀| + |x₁ * y₁|) ^ 2 < |x₀ * y₀| ^ 2 / t₁ + |x₁ * y₁| ^ 2 / (1 - t₂) :=
      hmul.trans_lt (by nlinarith [show t₁ + (1 - t₂) < 1 by linarith])
    linarith
private theorem igw1D_glue_upper {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ * x₁ < 0) (hy : y₀ * y₁ < 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ x y : ℝ → ℝ, IsTravellingPairCurve (x₀, x₁) (y₀, y₁) x y ∧
      realPairCurveAction igwLagrangian x y =
        (|x₀ * y₀| + |x₁ * y₁|) ^ 2 * ((1 - 5 / 3 * ε) / (1 - 3 / 2 * ε) ^ 2) := by
  let a := |x₀ * y₀|; let b := |x₁ * y₁|
  have ha := abs_pos.mpr (mul_ne_zero (left_ne_zero_of_mul hx.ne) (left_ne_zero_of_mul hy.ne))
  have hb := abs_pos.mpr (mul_ne_zero (right_ne_zero_of_mul hx.ne) (right_ne_zero_of_mul hy.ne))
  let t₀ := a / (a + b); have ht0_pos : 0 < t₀ := div_pos ha (add_pos ha hb)
  have ht0_lt : t₀ < 1 := (div_lt_one (add_pos ha hb)).mpr (lt_add_of_pos_right a hb)
  have h1t0_pos : 0 < 1 - t₀ := sub_pos.mpr ht0_lt
  let φL : ℝ → ℝ := fun t ↦ igwSpliceSigma ε (1 - t / t₀)
  let φR : ℝ → ℝ := fun t ↦ igwSpliceSigma ε ((t - t₀) / (1 - t₀))
  let ψL : ℝ → ℝ := fun t ↦ igwCubicStep ε (1 - t / t₀)
  let ψR : ℝ → ℝ := fun t ↦ igwCubicStep ε ((t - t₀) / (1 - t₀))
  let x : ℝ → ℝ := fun t ↦ x₀ * φL t + x₁ * φR t; let y : ℝ → ℝ := fun t ↦ y₀ * ψL t + y₁ * ψR t
  have hσ := contDiff_igwSpliceSigma hε0 hε1; have hτ := contDiff_igwCubicStep hε0
  have hx_c1 : ContDiff ℝ 1 x :=
    (contDiff_const.mul (hσ.comp (contDiff_const.sub (contDiff_id.div_const t₀)))).add
      (contDiff_const.mul (hσ.comp ((contDiff_id.sub contDiff_const).div_const (1 - t₀))))
  have hy_c1 : ContDiff ℝ 1 y :=
    (contDiff_const.mul (hτ.comp (contDiff_const.sub (contDiff_id.div_const t₀)))).add
      (contDiff_const.mul (hτ.comp ((contDiff_id.sub contDiff_const).div_const (1 - t₀))))
  have hLz {t : ℝ} (ht : t₀ ≤ t) : φL t = 0 ∧ ψL t = 0 := by
    have hle : 1 - t / t₀ ≤ 0 := by rw [sub_nonpos, le_div_iff₀ ht0_pos]; linarith
    exact ⟨igwSpliceSigma_eq_zero_of_le (hle.trans hε0.le), igwCubicStep_eq_zero_of_le hle⟩
  have hRz {t : ℝ} (ht : t ≤ t₀) : φR t = 0 ∧ ψR t = 0 := by
    have hle := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) h1t0_pos.le
    exact ⟨igwSpliceSigma_eq_zero_of_le (hle.trans hε0.le), igwCubicStep_eq_zero_of_le hle⟩
  refine ⟨x, y, ⟨hx_c1, hy_c1,
    by simp [x, φL, (hRz ht0_pos.le).1, igwSpliceSigma_one hε0 hε1],
    by simp [x, φR, (hLz ht0_lt.le).1, div_self h1t0_pos.ne', igwSpliceSigma_one hε0 hε1],
    by simp [y, ψL, (hRz ht0_pos.le).2, igwCubicStep_eq_one_of_le hε0 (by linarith : ε ≤ 1)],
    by simp [y, ψR, (hLz ht0_lt.le).2, div_self h1t0_pos.ne',
      igwCubicStep_eq_one_of_le hε0 (by linarith : ε ≤ 1)]⟩, ?_⟩
  have hseg {p q c s₀ d : ℝ} (hpq : p < q) (hd : d ≠ 0)
      (hinner : ∀ s ∈ Set.Ioo p q, ⟪x s, y s⟫ = c * igwSpliceSigma ε ((s - s₀) / d))
      (hsub : (∫ t in p..q, (deriv (igwSpliceSigma ε) ((t - s₀) / d)) ^ 2) =
        |d| * ∫ u in (0 : ℝ)..1, (deriv (igwSpliceSigma ε) u) ^ 2) :
      ∫ t in p..q, igwLagrangian t (x t) (y t) (deriv x t) (deriv y t) =
        (c ^ 2 / |d|) * ∫ u in (0 : ℝ)..1, (deriv (igwSpliceSigma ε) u) ^ 2 := by
    rw [intervalIntegral_eq_of_eqOn_Ioo hpq.le
        (g := fun t ↦ c ^ 2 * d⁻¹ ^ 2 * (deriv (igwSpliceSigma ε) ((t - s₀) / d)) ^ 2)
        fun t ht ↦ by
          have hd' := (((hσ.differentiable one_ne_zero ((t - s₀) / d)).hasDerivAt.scomp t
            ((((hasDerivAt_id t).sub_const s₀).div_const d).congr_deriv
              (by simp [one_div] : 1 / d = d⁻¹)))).const_mul c
          change HasDerivAt (fun s ↦ c * igwSpliceSigma ε ((s - s₀) / d)) _ t at hd'
          dsimp only; rw [igwLagrangian_eq_deriv_sq_of_eventuallyEq hx_c1 hy_c1
            (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) hinner), hd'.deriv]
          simp only [smul_eq_mul]; ring,
      intervalIntegral.integral_const_mul, hsub, ← mul_assoc]
    congr 1; rw [inv_pow, ← sq_abs d]; field_simp
  have hL_act : ∫ t in (0 : ℝ)..t₀, igwLagrangian t (x t) (y t) (deriv x t) (deriv y t) =
      ((x₀ * y₀) ^ 2 / t₀) * ∫ u in (0 : ℝ)..1, (deriv (igwSpliceSigma ε) u) ^ 2 := by
    have habs : |-t₀| = t₀ := (abs_neg t₀).trans (abs_of_pos ht0_pos)
    simpa [habs] using hseg (c := x₀ * y₀) (s₀ := t₀) (d := -t₀) ht0_pos
      (neg_ne_zero.mpr ht0_pos.ne')
      (fun s hs ↦ by
        have hu : (s - t₀) / (-t₀) = 1 - s / t₀ := by field_simp; ring
        rw [RCLike.inner_apply, conj_trivial, mul_comm, hu]; have hR := hRz hs.2.le
        by_cases hte : 1 - s / t₀ ≤ ε
        · simp [x, y, igwSpliceSigma_eq_zero_of_le hte, hR.1, hR.2, φL]
        · simp [x, y, hR.1, hR.2, ψL, igwCubicStep_eq_one_of_le hε0 (not_le.mp hte).le, φL]; ring)
      (by simp_rw [show ∀ t : ℝ, (t - t₀) / (-t₀) = 1 - t / t₀ from fun _ ↦ by field_simp; ring]
          rw [intervalIntegral.integral_comp_sub_div (f := fun u ↦ (deriv (igwSpliceSigma ε) u) ^ 2)
            ht0_pos.ne' 1, zero_div, div_self ht0_pos.ne', sub_self, sub_zero, habs, smul_eq_mul])
  have hR_act : ∫ t in t₀..1, igwLagrangian t (x t) (y t) (deriv x t) (deriv y t) =
      ((x₁ * y₁) ^ 2 / (1 - t₀)) * ∫ u in (0 : ℝ)..1, (deriv (igwSpliceSigma ε) u) ^ 2 := by
    have habs : |1 - t₀| = 1 - t₀ := abs_of_pos h1t0_pos
    simpa [habs] using hseg (c := x₁ * y₁) (s₀ := t₀) (d := 1 - t₀) ht0_lt h1t0_pos.ne'
      (fun s hs ↦ by
        rw [RCLike.inner_apply, conj_trivial, mul_comm]; have hL := hLz hs.1.le
        by_cases hte : (s - t₀) / (1 - t₀) ≤ ε
        · simp [x, y, igwSpliceSigma_eq_zero_of_le hte, hL.1, hL.2, φR]
        · simp [x, y, hL.1, hL.2, ψR, igwCubicStep_eq_one_of_le hε0 (not_le.mp hte).le, φR]; ring)
      (by simp_rw [show ∀ t : ℝ, (t - t₀) / (1 - t₀) = t / (1 - t₀) - t₀ / (1 - t₀) from
            fun _ ↦ by ring_nf]
          rw [intervalIntegral.integral_comp_div_sub (f := fun u ↦ (deriv (igwSpliceSigma ε) u) ^ 2)
            h1t0_pos.ne' (t₀ / (1 - t₀)), sub_self,
            show 1 / (1 - t₀) - t₀ / (1 - t₀) = 1 by field_simp, habs, smul_eq_mul])
  have hcontL : Continuous fun t ↦ igwLagrangian t (x t) (y t) (deriv x t) (deriv y t) := by
    have hcx := cont_deriv hx_c1; have hcy := cont_deriv hy_c1
    change Continuous fun t ↦ (⟪deriv x t, y t⟫ + ⟪x t, deriv y t⟫) ^ 2; fun_prop
  rw [realPairCurveAction_def, ← intervalIntegral.integral_add_adjacent_intervals
      (hcontL.intervalIntegrable 0 t₀) (hcontL.intervalIntegrable t₀ 1),
    hL_act, hR_act, integral_deriv_igwSpliceSigma_sq hε0 hε1, ← add_mul,
    show (x₀ * y₀) ^ 2 / t₀ + (x₁ * y₁) ^ 2 / (1 - t₀) = (a + b) ^ 2 by
      have h1t0 : 1 - t₀ = b / (a + b) := by
        dsimp only [t₀]; rw [one_sub_div (add_pos ha hb).ne', add_sub_cancel_left]
      rw [h1t0, ← sq_abs (x₀ * y₀), ← sq_abs (x₁ * y₁)]
      change a ^ 2 / (a / (a + b)) + b ^ 2 / (b / (a + b)) = (a + b) ^ 2
      field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']]
private theorem igw_1d_attained_of_mul_pos {a₀ a₁ b₀ b₁ : ℝ} (ha : 0 < a₀ * a₁) :
    ∃ x y : ℝ → ℝ, IsTravellingPairCurve (a₀, a₁) (b₀, b₁) x y ∧
      realPairCurveAction igwLagrangian x y = (a₁ * b₁ - a₀ * b₀) ^ 2 := by
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, travellingDirac a₀ a₁ t ≠ 0 := fun t ht h0 ↦ by
    have hm : travellingDirac a₀ a₁ t * a₀ = (1 - t) * a₀ ^ 2 + t * (a₀ * a₁) := by
      rw [travellingDirac_def, smul_eq_mul]; ring
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [travellingDirac_zero, left_ne_zero_of_mul ha.ne'] at h0
    · rw [h0, zero_mul] at hm
      linarith [mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg a₀), mul_pos ht0 ha]
  obtain ⟨y, htrav, hact⟩ := igw_gramSchmidt_attains (y₀ := b₀) (y₁ := b₁)
    (contDiff_travellingDirac a₀ a₁) (travellingDirac_zero _ _) (travellingDirac_one _ _) hne
  exact ⟨travellingDirac a₀ a₁, y, htrav, hact.trans (igwCost_real a₀ a₁ b₀ b₁)⟩
/-- Exact 1D (`E = ℝ`) IGW path action evaluation. -/
theorem realPathAction_igwLagrangian_real (x₀ x₁ y₀ y₁ : ℝ) :
    realPathAction igwLagrangian (x₀, x₁) (y₀, y₁) = igw1DCost x₀ x₁ y₀ y₁ := by
  by_cases hopp : x₀ * x₁ < 0 ∧ y₀ * y₁ < 0
  · rw [igw1DCost, ite_eq_left_iff.mpr fun h ↦ absurd hopp h]
    refine realPathAction_eq_of_tendsto (fun x y h ↦ (igw_1d_strict_gt_and_le hopp.1 hopp.2 h).le)
      (by simpa only [mul_one] using
        tendsto_igwSpliceSigma_factor.const_mul ((|x₀ * y₀| + |x₁ * y₁|) ^ 2))
      (by norm_num : (0 : ℝ) < 1 / 4) fun ε hε ↦
        let ⟨x, y, hxy, hact⟩ := igw1D_glue_upper hopp.1 hopp.2 hε.1 hε.2; ⟨x, y, hxy, hact.le⟩
  · rw [igw1DCost, ite_eq_right_iff.mpr fun h ↦ absurd h hopp, ← igwCost_real]
    by_cases hz : x₀ = 0 ∨ x₁ = 0 ∨ y₀ = 0 ∨ y₁ = 0
    · exact realPathAction_igwLagrangian_of_zero_endpoint hz
    · push Not at hz
      have hpos : 0 < x₀ * x₁ ∨ 0 < y₀ * y₁ := by
        by_contra hneg; push Not at hneg
        exact hopp ⟨lt_of_le_of_ne hneg.1 (mul_ne_zero hz.1 hz.2.1),
          lt_of_le_of_ne hneg.2 (mul_ne_zero hz.2.2.1 hz.2.2.2)⟩
      rcases hpos with hx | hy
      · obtain ⟨x, y, htrav, hact⟩ := igw_1d_attained_of_mul_pos (b₀ := y₀) (b₁ := y₁) hx
        exact realPathAction_eq_of_attained
          (fun _ _ h ↦ igwCost_le_realPairCurveAction_igwLagrangian h) htrav
          (hact.trans (igwCost_real x₀ x₁ y₀ y₁).symm)
      · obtain ⟨y, x, htrav, hact⟩ := igw_1d_attained_of_mul_pos (b₀ := x₀) (b₁ := x₁) hy
        rw [← realPathAction_igwLagrangian_swap (x₀, x₁) (y₀, y₁), igwCost_swap]
        exact realPathAction_eq_of_attained
          (fun _ _ h ↦ igwCost_le_realPairCurveAction_igwLagrangian h) htrav
          (hact.trans (igwCost_real y₀ y₁ x₀ x₁).symm)
/-- When `x₀ * x₁ < 0` and `y₀ * y₁ < 0`, every `C¹` pair curve strictly exceeds the 1D IGW-OT
infimum. -/
theorem igw_1d_strict_gt_of_opp_signs {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ * x₁ < 0) (hy : y₀ * y₁ < 0)
    {x y : ℝ → ℝ} (h : IsTravellingPairCurve (x₀, x₁) (y₀, y₁) x y) :
    (|x₀ * y₀| + |x₁ * y₁|) ^ 2 < realPairCurveAction igwLagrangian x y :=
  igw_1d_strict_gt_and_le hx hy h
/-- Explicit non-attainment witness in 1D IGW-OT at `(1, -1, -1, 1)` where `x₀ * y₀ * x₁ * y₁ ≠ 0`
yet every `C¹` pair curve has strictly larger action than the infimum `4`. -/
theorem igw_1d_counterexample_opp_signs :
    let x₀ : ℝ := 1; let x₁ : ℝ := -1; let y₀ : ℝ := -1; let y₁ : ℝ := 1
    x₀ * y₀ * x₁ * y₁ ≠ 0 ∧ realPathAction igwLagrangian (x₀, x₁) (y₀, y₁) = 4 ∧
      ∀ x y : ℝ → ℝ, IsTravellingPairCurve (x₀, x₁) (y₀, y₁) x y →
        4 < realPairCurveAction igwLagrangian x y := by
  refine ⟨by norm_num, by rw [realPathAction_igwLagrangian_real, igw1DCost]; norm_num,
    fun _ _ h ↦ ?_⟩
  have hlt := igw_1d_strict_gt_of_opp_signs (x₀ := 1) (x₁ := -1) (y₀ := -1) (y₁ := 1)
    (by norm_num) (by norm_num) h; norm_num at hlt; exact hlt
private theorem igw_1d_zero_cross_attained (a₁ b₀ : ℝ) :
    ∃ x y : ℝ → ℝ, IsTravellingPairCurve (0, a₁) (b₀, 0) x y ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, x t * y t = 0 := by
  have hε0 : (0 : ℝ) < 1 / 8 := by norm_num
  have hε1 : (1 / 8 : ℝ) < 1 / 4 := by norm_num
  refine ⟨fun t ↦ igwSpliceSigma (1 / 8) t * a₁, fun t ↦ (1 - igwCubicStep (1 / 8) t) * b₀,
    ⟨(contDiff_igwSpliceSigma hε0 hε1).mul contDiff_const,
     (contDiff_const.sub (contDiff_igwCubicStep hε0)).mul contDiff_const,
     by dsimp only; rw [igwSpliceSigma_eq_zero_of_le hε0.le, zero_mul],
     by dsimp only; rw [igwSpliceSigma_one hε0 hε1, one_mul],
     by dsimp only; rw [igwCubicStep_eq_zero_of_le le_rfl, sub_zero, one_mul],
     by dsimp only; rw [igwCubicStep_eq_one_of_le hε0 (by norm_num : (1 / 8 : ℝ) ≤ 1),
       sub_self, zero_mul]⟩, fun t _ ↦ ?_⟩
  dsimp only; by_cases hte : t ≤ 1 / 8
  · rw [igwSpliceSigma_eq_zero_of_le hte, zero_mul, zero_mul]
  · rw [igwCubicStep_eq_one_of_le hε0 (not_le.mp hte).le, sub_self, zero_mul, mul_zero]
private theorem igw_1d_not_attained_of_zero_opp {x₀ x₁ y₀ y₁ : ℝ} (hx0 : x₀ = 0)
    (hy : y₀ * y₁ ≤ 0) (hr1 : x₁ * y₁ ≠ 0) {x y : ℝ → ℝ}
    (h : IsTravellingPairCurve (x₀, x₁) (y₀, y₁) x y) :
    realPairCurveAction igwLagrangian x y ≠ (x₁ * y₁ - x₀ * y₀) ^ 2 := fun heq ↦ by
  by_cases hy0 : y₀ = 0
  · exact ((igwCost_real x₀ x₁ y₀ y₁) ▸ igw_nonattainment_zero_zero (z := (x₀, x₁)) (z' := (y₀, y₁))
      hx0 hy0 (by simpa [mul_comm] using hr1) h).ne' heq
  · have hy_neg := lt_of_le_of_ne hy (mul_ne_zero hy0 (right_ne_zero_of_mul hr1))
    obtain ⟨t, ht, hyt⟩ := exists_zero_of_mul_neg h.2.1.continuous h.2.2.2.2.1 h.2.2.2.2.2 hy_neg
    have ht0 := lt_of_le_of_ne ht.1 fun h0 ↦ hy0 (by subst h0; exact h.2.2.2.2.1.symm.trans hyt)
    have hbar :=
      igw_eq_travellingDirac_of_attained h (heq.trans (igwCost_real x₀ x₁ y₀ y₁).symm) t ht
    simp only [RCLike.inner_apply, conj_trivial, hyt, zero_mul, travellingDirac_def, hx0,
      mul_zero, zero_add, smul_eq_mul, mul_comm y₁ x₁] at hbar
    exact (mul_ne_zero ht0.ne' hr1) hbar.symm
/-- Sharp attainment characterization for 1D IGW-OT: the infimum is attained iff both products
vanish (`x₀ * y₀ = 0 ∧ x₁ * y₁ = 0`) or at least one trajectory stays strictly away from zero
(`0 < x₀ * x₁ ∨ 0 < y₀ * y₁`). -/
theorem igw_1d_attained_iff (x₀ x₁ y₀ y₁ : ℝ) :
    (∃ x y : ℝ → ℝ, IsTravellingPairCurve (x₀, x₁) (y₀, y₁) x y ∧
        realPairCurveAction igwLagrangian x y = igw1DCost x₀ x₁ y₀ y₁) ↔
      (x₀ * y₀ = 0 ∧ x₁ * y₁ = 0) ∨ 0 < x₀ * x₁ ∨ 0 < y₀ * y₁ := by
  constructor
  · rintro ⟨x, y, h, heq⟩; by_contra hnot; push Not at hnot; rcases hnot with ⟨h01, hx_le, hy_le⟩
    by_cases hopp : x₀ * x₁ < 0 ∧ y₀ * y₁ < 0
    · rw [igw1DCost, ite_eq_left_iff.mpr fun h ↦ absurd hopp h] at heq
      exact (igw_1d_strict_gt_of_opp_signs hopp.1 hopp.2 h).ne' heq
    · rw [igw1DCost, ite_eq_right_iff.mpr fun h ↦ absurd h hopp] at heq
      have hne_or : x₀ * y₀ ≠ 0 ∨ x₁ * y₁ ≠ 0 := by tauto
      have hzp : x₀ * x₁ = 0 ∨ y₀ * y₁ = 0 := by
        rcases eq_or_lt_of_le hx_le with h | h; · exact Or.inl h
        exact Or.inr (le_antisymm hy_le (not_lt.mp fun hy_lt ↦ hopp ⟨h, hy_lt⟩))
      rcases hzp with hzx | hzy
      · rcases mul_eq_zero.mp hzx with rfl | rfl
        · exact igw_1d_not_attained_of_zero_opp rfl hy_le (by simpa using hne_or) h heq
        · exact igw_1d_not_attained_of_zero_opp rfl (by linarith) (by simpa using hne_or)
            ((isTravellingPairCurve_rev_iff (x₀, 0) (y₀, y₁) x y).mpr h)
            (by rw [realPairCurveAction_igwLagrangian_rev (h.1.differentiable one_ne_zero)
              (h.2.1.differentiable one_ne_zero), heq]; ring)
      · rcases mul_eq_zero.mp hzy with rfl | rfl
        · exact igw_1d_not_attained_of_zero_opp rfl hx_le (by simpa [mul_comm] using hne_or)
            ((isTravellingPairCurve_swap_iff (x₀, x₁) (0, y₁) x y).mpr h)
            (by rw [realPairCurveAction_igwLagrangian_swap, heq]; ring)
        · exact igw_1d_not_attained_of_zero_opp rfl (by linarith) (by simpa [mul_comm] using hne_or)
            ((isTravellingPairCurve_rev_iff (y₀, 0) (x₀, x₁) y x).mpr
              ((isTravellingPairCurve_swap_iff (x₀, x₁) (y₀, 0) x y).mpr h))
            (by rw [realPairCurveAction_igwLagrangian_rev (h.2.1.differentiable one_ne_zero)
              (h.1.differentiable one_ne_zero), realPairCurveAction_igwLagrangian_swap, heq]; ring)
  · rintro (⟨h0, h1⟩ | hx | hy)
    · have hcost : igw1DCost x₀ x₁ y₀ y₁ = 0 := by
        rw [igw1DCost, ite_eq_right_iff.mpr fun ⟨hx, hy⟩ ↦ absurd h0
          (mul_ne_zero (left_ne_zero_of_mul hx.ne) (left_ne_zero_of_mul hy.ne)), h0, h1]; norm_num
      have hza {x y : ℝ → ℝ} (h : IsTravellingPairCurve (x₀, x₁) (y₀, y₁) x y)
          (hxy : ∀ t ∈ Set.Icc (0 : ℝ) 1, x t * y t = 0) :
          realPairCurveAction igwLagrangian x y = igw1DCost x₀ x₁ y₀ y₁ := by
        rw [hcost, realPairCurveAction_def, intervalIntegral_eq_of_eqOn_Ioo zero_le_one
            (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
              have hfe : (fun s ↦ ⟪x s, y s⟫) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
                eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ by
                  simpa [mul_comm] using hxy s (Set.Ioo_subset_Icc_self hs)
              rw [igwLagrangian_eq_deriv_sq_of_eventuallyEq h.1 h.2.1 hfe]; simp]; simp
      rcases mul_eq_zero.mp h0 with rfl | rfl <;> rcases mul_eq_zero.mp h1 with rfl | rfl
      · exact ⟨_, _, isTravellingPairCurve_travellingDirac (0, 0) (y₀, y₁),
          hza (isTravellingPairCurve_travellingDirac _ _) fun _ _ ↦ by simp [travellingDirac_def]⟩
      · obtain ⟨x, y, ht, hz⟩ := igw_1d_zero_cross_attained x₁ y₀; exact ⟨x, y, ht, hza ht hz⟩
      · obtain ⟨y, x, ht, hz⟩ := igw_1d_zero_cross_attained y₁ x₀
        have ht' := (isTravellingPairCurve_swap_iff _ _ _ _).mp ht
        exact ⟨x, y, ht', hza ht' fun t hm ↦ by rw [mul_comm]; exact hz t hm⟩
      · exact ⟨_, _, isTravellingPairCurve_travellingDirac (x₀, x₁) (0, 0),
          hza (isTravellingPairCurve_travellingDirac _ _) fun _ _ ↦ by simp [travellingDirac_def]⟩
    · obtain ⟨x, y, htrav, hact⟩ := igw_1d_attained_of_mul_pos (b₀ := y₀) (b₁ := y₁) hx
      exact ⟨x, y, htrav,
        by rw [hact, igw1DCost, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hx.not_gt]⟩
    · obtain ⟨y, x, htrav, hact⟩ := igw_1d_attained_of_mul_pos (b₀ := x₀) (b₁ := x₁) hy
      exact ⟨x, y, (isTravellingPairCurve_swap_iff _ _ _ _).mp htrav, by
        rw [realPairCurveAction_igwLagrangian_swap, hact, igw1DCost,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 hy.not_gt]; ring⟩
/-- Polarization identity with `1 / √2` scaling evaluates to `2 * ⟪x, y⟫`. -/
theorem polarization_diff_sq_sqrt_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) :
    ‖(1 / Real.sqrt 2) • (x + y)‖ ^ 2 - ‖(1 / Real.sqrt 2) • (x - y)‖ ^ 2 = 2 * ⟪x, y⟫ := by
  have h (u : E) : ‖(1 / Real.sqrt 2) • u‖ ^ 2 = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, one_div_pow, Real.sq_sqrt zero_le_two]
  rw [h, h, norm_add_sq_real, norm_sub_sq_real]; ring
/-- Corrected polarization identity: scaling by `1 / 2` yields `⟪x, y⟫`. -/
theorem polarization_diff_sq_half {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 - ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 = ⟪x, y⟫ := by
  have h (u : E) : ‖(1 / 2 : ℝ) • u‖ ^ 2 = (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs]; norm_num
  rw [h, h, norm_add_sq_real, norm_sub_sq_real]; ring
/-- Counterexample showing `1 / √2` polarization scaling does not equal `⟪x, y⟫` at `x = y = 1`. -/
theorem igw_polarization_counterexample :
    let x : ℝ := 1; let y : ℝ := 1
    ‖(1 / Real.sqrt 2) • (x + y)‖ ^ 2 - ‖(1 / Real.sqrt 2) • (x - y)‖ ^ 2 ≠ ⟪x, y⟫ ∧
      ‖(1 / Real.sqrt 2) • (x + y)‖ ^ 2 - ‖(1 / Real.sqrt 2) • (x - y)‖ ^ 2 = 2 ∧ ⟪x, y⟫ = 1 := by
  intro x y; rw [polarization_diff_sq_sqrt_two]; norm_num [x, y]
end OneDimIGWAndErrata
end Papers.arxiv_2609_20008
