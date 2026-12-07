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

public import «Papers».arxiv_2609_20008.TractableLagrangian
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Variational Lower Bound and Convexity for the Radial-Kinetic Lagrangian

This module formalizes the radial-speed interaction Lagrangian, its velocity convexity and
coercivity, and the unconditional variational lower bound of Proposition 4.3
(`\label{prop:RK path}`) and Appendix A.3 (`\label{pf:RK path}`) of Junda Ying, Zhiwei Zeng,
Peijie Zhou, and Lei Zhang, *Dynamic Generalized Gromov-Wasserstein Optimal Transport*
(`arXiv:2609.20008v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.20008».radialUnitInnerCLM`,
  `Papers.«arxiv-2609.20008».radialSpeedSq`,
  `Papers.«arxiv-2609.20008».rkLagrangian`,
  `Papers.«arxiv-2609.20008».ennrealRKLagrangian`,
  `Papers.«arxiv-2609.20008».deriv_norm_sq_eq_radialSpeedSq`,
  `Papers.«arxiv-2609.20008».convexOn_radialSpeedSq`,
  `Papers.«arxiv-2609.20008».isVelocityConvexLagrangian_ennrealRKLagrangian`,
  `Papers.«arxiv-2609.20008».isVelocityCoerciveLagrangian_ennrealRKLagrangian`:
  the radial-speed interaction Lagrangian
  $\frac{1}{2}(\|\dot{x}\|^2 + \|\dot{y}\|^2) + \lambda |\frac{\mathrm{d}}{\mathrm{d}t}
  \|x - y\||^2$, its velocity convexity, and its velocity coercivity.
* `Papers.«arxiv-2609.20008».extendUnitC1`,
  `Papers.«arxiv-2609.20008».extendUnitC1_eq_of_mem_Icc`,
  `Papers.«arxiv-2609.20008».hasDerivAt_extendUnitC1`,
  `Papers.«arxiv-2609.20008».contDiff_extendUnitC1`:
  global $C^1$ tangent-line extension from `[0, 1]` to `ℝ`.
* `Papers.«arxiv-2609.20008».rkAnalyticPathAction_le_realPairCurveAction`,
  `Papers.«arxiv-2609.20008».ofReal_rkAnalyticPathAction_le_pairCurveAction`,
  `Papers.«arxiv-2609.20008».ofReal_rkAnalyticPathAction_le_pathAction`:
  unconditional variational lower bound $\mathcal{A}_\lambda(z, z') \le J_\lambda(x, y)$ across
  all $C^1$ travelling pair curves in any real inner product space.

## Source correspondence

* Section 4.2 & Appendix A.3 (`\label{prop:RK path}`, `\label{pf:RK path}`, Equations (33)–(48),
  `\ref{eq:RK action}`) ↔ `radialSpeedSq`, `rkLagrangian`, `ennrealRKLagrangian`,
  `convexOn_radialSpeedSq`, `isVelocityConvexLagrangian_ennrealRKLagrangian`,
  `isVelocityCoerciveLagrangian_ennrealRKLagrangian`,
  `rkAnalyticPathAction_le_realPairCurveAction`, `ofReal_rkAnalyticPathAction_le_pathAction`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2609_20008

/-! ### Radial-Speed Interaction Lagrangian: Convexity and Coercivity -/

section RKLagrangianSetup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The continuous linear functional $v \mapsto \langle q / \|q\|, v\rangle$ associated to the
radial direction of $q \in E$ (vanishing at $q = 0$). -/
def radialUnitInnerCLM (q : E) : E →L[ℝ] ℝ := ‖q‖⁻¹ • innerSL ℝ q

@[grind =] theorem radialUnitInnerCLM_apply (q v : E) :
    radialUnitInnerCLM q v = ‖q‖⁻¹ * ⟪q, v⟫ := rfl

/-- The squared radial speed $(\langle q, v_q\rangle / \|q\|)^2$ corresponding to
$\Phi(q, \dot{q}) = |\frac{\mathrm{d}}{\mathrm{d}t}\|q\||^2$ (with $0 / 0 = 0$ at $q = 0$). -/
def radialSpeedSq (q vq : E) : ℝ := (⟪q, vq⟫ / ‖q‖) ^ 2

@[grind =] theorem radialSpeedSq_def (q vq : E) :
    radialSpeedSq q vq = (⟪q, vq⟫ / ‖q‖) ^ 2 := rfl

theorem radialSpeedSq_nonneg (q vq : E) : 0 ≤ radialSpeedSq q vq := sq_nonneg _

@[simp] theorem radialSpeedSq_zero_right (q : E) : radialSpeedSq q 0 = 0 := by
  simp [radialSpeedSq]

@[simp] theorem radialSpeedSq_zero_left (vq : E) : radialSpeedSq (0 : E) vq = 0 := by
  simp [radialSpeedSq]

/-- Expressing `radialSpeedSq` as `timeDerivSqInteraction radialUnitInnerCLM`. -/
theorem radialSpeedSq_eq_timeDerivSqInteraction (q vq : E) :
    radialSpeedSq q vq = timeDerivSqInteraction radialUnitInnerCLM q vq := by
  rw [radialSpeedSq_def, timeDerivSqInteraction_def, radialUnitInnerCLM_apply,
    div_eq_mul_inv, mul_comm]

/-- Velocity convexity of `radialSpeedSq q` on `Set.univ` for every $q \in E$. -/
theorem convexOn_radialSpeedSq (q : E) : ConvexOn ℝ Set.univ (radialSpeedSq q) := by
  have heq : radialSpeedSq q = timeDerivSqInteraction radialUnitInnerCLM q :=
    funext (radialSpeedSq_eq_timeDerivSqInteraction q)
  rw [heq]
  exact convexOn_timeDerivSqInteraction radialUnitInnerCLM q

/-- Pointwise bound `radialSpeedSq q vq ≤ ‖vq‖ ^ 2` by Cauchy–Schwarz. -/
theorem radialSpeedSq_le_norm_sq (q vq : E) : radialSpeedSq q vq ≤ ‖vq‖ ^ 2 := by
  by_cases hq : q = 0
  · subst hq; simp
  · have hnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq
    have hcs := abs_real_inner_le_norm q vq
    have hdiv : |⟪q, vq⟫ / ‖q‖| ≤ ‖vq‖ := by
      rw [abs_div, abs_of_pos hnorm, div_le_iff₀ hnorm]
      linarith [mul_comm ‖vq‖ ‖q‖]
    rw [radialSpeedSq_def, ← sq_abs (⟪q, vq⟫ / ‖q‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiv 2

/-- Along a differentiable trajectory $q : \mathbb{R} \to E$ with $q_t \ne 0$,
$(\frac{\mathrm{d}}{\mathrm{d}t}\|q_t\|)^2 = \mathrm{radialSpeedSq}\;q_t\;\dot{q}_t$. -/
theorem deriv_norm_sq_eq_radialSpeedSq {q : ℝ → E} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hqt : q t ≠ 0) :
    (deriv (fun s ↦ ‖q s‖) t) ^ 2 = radialSpeedSq (q t) (deriv q t) := by
  have hd := ((hasFDerivAt_norm_of_ne_zero hqt).comp_hasDerivAt t hq.hasDerivAt).deriv
  change deriv (fun s ↦ ‖q s‖) t = (‖q t‖⁻¹ • innerSL ℝ (q t)) (deriv q t) at hd
  rw [hd, radialSpeedSq_def]
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, div_eq_inv_mul]

/-- The real-valued dynamic fusion Lagrangian with $\Phi(q, \dot{q}) =
|\frac{\mathrm{d}}{\mathrm{d}t}\|q\||^2$:
$\frac{1}{2}(\|v_x\|^2 + \|v_y\|^2) + \lambda\,\mathrm{radialSpeedSq}(x - y, v_x - v_y)$. -/
def rkLagrangian (lam : ℝ) (_ : ℝ) (x y vx vy : E) : ℝ :=
  interactionLagrangian radialSpeedSq lam x y vx vy

@[grind =] theorem rkLagrangian_def (lam t : ℝ) (x y vx vy : E) :
    rkLagrangian lam t x y vx vy = interactionLagrangian radialSpeedSq lam x y vx vy := rfl

/-- The `ℝ≥0∞`-valued dynamic fusion Lagrangian `ENNReal.ofReal (rkLagrangian lam ...)`. -/
def ennrealRKLagrangian (lam t : ℝ) (x y vx vy : E) : ℝ≥0∞ :=
  ENNReal.ofReal (rkLagrangian lam t x y vx vy)

@[grind =] theorem ennrealRKLagrangian_def (lam t : ℝ) (x y vx vy : E) :
    ennrealRKLagrangian lam t x y vx vy = ENNReal.ofReal (rkLagrangian lam t x y vx vy) := rfl

theorem rkLagrangian_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) (x y vx vy : E) :
    0 ≤ rkLagrangian lam t x y vx vy := by
  rw [rkLagrangian_def, interactionLagrangian_def]
  have h1 : 0 ≤ lam * radialSpeedSq (x - y) (vx - vy) :=
    mul_nonneg hlam (radialSpeedSq_nonneg _ _)
  positivity

@[simp] theorem rkLagrangian_zero_vel (lam t : ℝ) (x y : E) :
    rkLagrangian lam t x y 0 0 = 0 := by
  simp [rkLagrangian, interactionLagrangian, sub_self]

theorem convexOn_rkLagrangian {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) (x y : E) :
    ConvexOn ℝ Set.univ (fun v : E × E ↦ rkLagrangian lam t x y v.1 v.2) :=
  convexOn_interactionLagrangian hlam x y (convexOn_radialSpeedSq (x - y))

/-- Velocity convexity of `ennrealRKLagrangian lam` for every $\lambda \ge 0$ in any
second-countable Borel inner product space `E`. -/
theorem isVelocityConvexLagrangian_ennrealRKLagrangian [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {lam : ℝ} (hlam : 0 ≤ lam) :
    IsVelocityConvexLagrangian (E := E) (ennrealRKLagrangian (E := E) lam) := by
  refine ⟨rkLagrangian (E := E) lam, fun _ _ _ _ _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · have hmeas_xyvxvy :
        Measurable fun w : ℝ × E × E × E × E ↦
          (w.2.1 - w.2.2.1, w.2.2.2.1 - w.2.2.2.2) :=
      Continuous.measurable (by fun_prop)
    have hinner : Continuous fun p : E × E ↦ ⟪p.1, p.2⟫ := continuous_fst.inner continuous_snd
    have hrad : Measurable fun p : E × E ↦ radialSpeedSq p.1 p.2 :=
      ((hinner.measurable.div continuous_fst.norm.measurable).pow_const 2)
    have hrad_comp := hrad.comp hmeas_xyvxvy
    have hkin : Measurable fun w : ℝ × E × E × E × E ↦
        (1 / 2 : ℝ) * ‖w.2.2.2.1‖ ^ 2 + (1 / 2 : ℝ) * ‖w.2.2.2.2‖ ^ 2 :=
      Continuous.measurable (by fun_prop)
    change Measurable
      ((fun w : ℝ × E × E × E × E ↦
          (1 / 2 : ℝ) * ‖w.2.2.2.1‖ ^ 2 + (1 / 2 : ℝ) * ‖w.2.2.2.2‖ ^ 2) +
        fun w : ℝ × E × E × E × E ↦
          lam * radialSpeedSq (w.2.1 - w.2.2.1) (w.2.2.2.1 - w.2.2.2.2))
    exact hkin.add (hrad_comp.const_mul lam)
  · intro t x y
    change Continuous fun v : E × E ↦
      (1 / 2 : ℝ) * ‖v.1‖ ^ 2 + (1 / 2 : ℝ) * ‖v.2‖ ^ 2 +
        lam * (⟪x - y, v.1 - v.2⟫ / ‖x - y‖) ^ 2
    fun_prop
  · exact fun t x y ↦ convexOn_rkLagrangian hlam t x y
  · exact fun t x y v₁ v₂ ↦ rkLagrangian_nonneg hlam t x y v₁ v₂

/-- Velocity coercivity of `ennrealRKLagrangian lam` for every $\lambda \ge 0$. -/
theorem isVelocityCoerciveLagrangian_ennrealRKLagrangian {lam : ℝ}
    (hlam : 0 ≤ lam) :
    IsVelocityCoerciveLagrangian (E := E) (ennrealRKLagrangian (E := E) lam) := by
  refine ⟨2, 1, by norm_num, by norm_num, fun t x y v₁ v₂ ↦ ?_⟩
  have hreal : ‖(v₁, v₂)‖ ≤ 2 * rkLagrangian lam t x y v₁ v₂ + 1 := by
    have h1 : ‖(v₁, v₂)‖ ≤ ‖(v₁, v₂)‖ ^ 2 + 1 := by
      nlinarith [sq_nonneg (‖(v₁, v₂)‖ - 1 / 2)]
    have h2 : ‖(v₁, v₂)‖ ^ 2 ≤ ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
      rw [Prod.norm_def]
      rcases le_total ‖v₁‖ ‖v₂‖ with h | h
      · rw [max_eq_right h]; linarith [sq_nonneg ‖v₁‖]
      · rw [max_eq_left h]; linarith [sq_nonneg ‖v₂‖]
    have h3 : ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 ≤ 2 * rkLagrangian lam t x y v₁ v₂ := by
      rw [rkLagrangian_def, interactionLagrangian_def]
      have hlam_rad : 0 ≤ lam * radialSpeedSq (x - y) (v₁ - v₂) :=
        mul_nonneg hlam (radialSpeedSq_nonneg _ _)
      linarith
    linarith
  have h0 : 0 ≤ rkLagrangian lam t x y v₁ v₂ := rkLagrangian_nonneg hlam t x y v₁ v₂
  calc ‖(v₁, v₂)‖ₑ
      = ENNReal.ofReal ‖(v₁, v₂)‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (2 * rkLagrangian lam t x y v₁ v₂ + 1) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal 2 * ENNReal.ofReal (rkLagrangian lam t x y v₁ v₂) + ENNReal.ofReal 1 := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul zero_le_two]
    _ = 2 * ennrealRKLagrangian lam t x y v₁ v₂ + 1 := by simp [ennrealRKLagrangian_def]

end RKLagrangianSetup

/-! ### Global `C¹` Extension Helper and Unconditional Variational Lower Bound -/

section VariationalLowerBound

/-- Tangent-line extension of a curve `f : ℝ → F` from `[0, 1]` to all of `ℝ`, preserving
value and derivative `f'` across the endpoints `0` and `1`. -/
def extendUnitC1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f f' : ℝ → F) (t : ℝ) : F :=
  if t ≤ 0 then f 0 + t • f' 0
  else if 1 ≤ t then f 1 + (t - 1) • f' 1
  else f t

/-- `extendUnitC1 f f'` agrees with `f` on `[0, 1]`. -/
theorem extendUnitC1_eq_of_mem_Icc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f f' : ℝ → F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    extendUnitC1 f f' t = f t := by
  dsimp only [extendUnitC1]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht0)]
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht1)]

/-- `extendUnitC1 f f'` has derivative `f' (Set.projIcc 0 1 zero_le_one t)` everywhere on `ℝ`. -/
theorem hasDerivAt_extendUnitC1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : ℝ → F} (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t) (t : ℝ) :
    HasDerivAt (extendUnitC1 f f') (f' (Set.projIcc 0 1 zero_le_one t)) t := by
  have hleft : HasDerivWithinAt (fun s : ℝ ↦ f 0 + s • f' 0) (f' 0) (Set.Iic 0) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).smul_const (f' 0)).const_add (f 0)).congr_deriv
      (one_smul _ _)).hasDerivWithinAt
  have hright1 : HasDerivWithinAt (fun s : ℝ ↦ f 1 + (s - 1) • f' 1) (f' 1) (Set.Ici 1) 1 :=
    (((((hasDerivAt_id' (1 : ℝ)).sub_const (1 : ℝ)).smul_const (f' 1)).const_add
      (f 1)).congr_deriv (one_smul _ _)).hasDerivWithinAt
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [Set.projIcc_of_le_left zero_le_one ht0.le]
    have hd : HasDerivAt (fun s : ℝ ↦ f 0 + s • f' 0) (f' 0) t :=
      (((hasDerivAt_id' t).smul_const (f' 0)).const_add (f 0)).congr_deriv (one_smul _ _)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht0] with s hs
    dsimp only [extendUnitC1]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.le h]
  · rw [Set.projIcc_of_le_left zero_le_one le_rfl]
    have hl : HasDerivWithinAt (extendUnitC1 f f') (f' 0) (Set.Iic 0) 0 := by
      refine hleft.congr_of_eventuallyEq ?_ (by simp [extendUnitC1])
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Set.mem_Iic] at hs
      dsimp only [extendUnitC1]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]
    have hr : HasDerivWithinAt (extendUnitC1 f f') (f' 0) (Set.Ici 0) 0 := by
      refine (hf 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt.congr_of_eventuallyEq ?_
        (by simp [extendUnitC1])
      filter_upwards [Icc_mem_nhdsGE zero_lt_one] with s hs
      exact extendUnitC1_eq_of_mem_Icc f f' hs
    have hunion := hl.union hr
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hmem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
      have hproj : Set.projIcc 0 1 zero_le_one t = ⟨t, hmem⟩ :=
        Set.projIcc_of_mem zero_le_one hmem
      rw [hproj]
      refine (hf t hmem).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
      exact extendUnitC1_eq_of_mem_Icc f f' (Set.Ioo_subset_Icc_self hs)
    · rw [Set.projIcc_of_right_le zero_le_one le_rfl]
      have hl : HasDerivWithinAt (extendUnitC1 f f') (f' 1) (Set.Iic 1) 1 := by
        refine (hf 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt.congr_of_eventuallyEq ?_
          (extendUnitC1_eq_of_mem_Icc f f' ⟨zero_le_one, le_rfl⟩)
        filter_upwards [Icc_mem_nhdsLE zero_lt_one] with s hs
        exact extendUnitC1_eq_of_mem_Icc f f' hs
      have hr : HasDerivWithinAt (extendUnitC1 f f') (f' 1) (Set.Ici 1) 1 := by
        refine hright1.congr_of_eventuallyEq ?_ (by
          rw [extendUnitC1_eq_of_mem_Icc f f' ⟨zero_le_one, le_rfl⟩, sub_self, zero_smul,
            add_zero])
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [Set.mem_Ici] at hs
        have hnot : ¬s ≤ 0 := not_le.mpr (lt_of_lt_of_le zero_lt_one hs)
        dsimp only [extendUnitC1]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
      have hunion := hl.union hr
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · rw [Set.projIcc_of_right_le zero_le_one ht1.le]
      have hd : HasDerivAt (fun s : ℝ ↦ f 1 + (s - 1) • f' 1) (f' 1) t :=
        ((((hasDerivAt_id' t).sub_const (1 : ℝ)).smul_const (f' 1)).const_add
          (f 1)).congr_deriv (one_smul _ _)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht1] with s hs
      have hnot : ¬s ≤ 0 := not_le.mpr (lt_trans zero_lt_one hs)
      dsimp only [extendUnitC1]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_left_iff.mpr fun h ↦ absurd hs.le h]

/-- `extendUnitC1 f f'` is globally `C¹` on `ℝ` when `HasDerivAt f (f' t) t` and `f'` is
continuous on `[0, 1]`. -/
theorem contDiff_extendUnitC1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : ℝ → F} (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc (0 : ℝ) 1)) :
    ContDiff ℝ 1 (extendUnitC1 f f') := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_extendUnitC1 hf t).differentiableAt, ?_⟩
  have hderiv : deriv (extendUnitC1 f f') = fun t ↦ f' (Set.projIcc 0 1 zero_le_one t) :=
    funext fun t ↦ (hasDerivAt_extendUnitC1 hf t).deriv
  rw [hderiv]
  exact hf'.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t ↦
    (Set.projIcc 0 1 zero_le_one t).2

/-- Jensen/Cauchy–Schwarz lower bound `(f b - f a) ^ 2 / (b - a) ≤ ∫ s in a..b, (f' s) ^ 2`
for any scalar function `f` with continuous derivative `f'` on `[a, b]` (`a < b`). -/
private theorem sub_sq_div_le_integral_sq {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ s ∈ Set.uIcc a b, HasDerivAt f (f' s) s)
    (hf' : ContinuousOn f' (Set.uIcc a b)) :
    (f b - f a) ^ 2 / (b - a) ≤ ∫ s in a..b, (f' s) ^ 2 := by
  set m : ℝ := (f b - f a) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hf'_int : IntervalIntegrable f' volume a b :=
    hf'.intervalIntegrable
  have hf'sq_int : IntervalIntegrable (fun s ↦ (f' s) ^ 2) volume a b :=
    (hf'.pow 2).intervalIntegrable
  have hFTC : ∫ s in a..b, f' s = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hf hf'_int
  have hnonneg : 0 ≤ ∫ s in a..b, (f' s - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hexp : (fun s ↦ (f' s - m) ^ 2) =
      fun s ↦ ((f' s) ^ 2 - (2 * m) * f' s) + m ^ 2 := by
    ext s; ring
  rw [hexp, intervalIntegral.integral_add (hf'sq_int.sub (hf'_int.const_mul (2 * m)))
      intervalIntegrable_const,
    intervalIntegral.integral_sub hf'sq_int (hf'_int.const_mul (2 * m)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul, hFTC] at hnonneg
  have hm : (2 * m) * (f b - f a) - m ^ 2 * (b - a) = (f b - f a) ^ 2 / (b - a) := by
    dsimp only [m]; field_simp; ring
  linarith

private theorem sq_add_div_le_div_add_div {r₀ r₁ t₁ s₂ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁)
    (ht₁ : 0 ≤ t₁) (hs₂ : 0 ≤ s₂) (hsum : t₁ + s₂ ≤ 1)
    (hz₁ : t₁ = 0 → r₀ = 0) (hz₂ : s₂ = 0 → r₁ = 0) :
    (r₀ + r₁) ^ 2 ≤ r₀ ^ 2 / t₁ + r₁ ^ 2 / s₂ := by
  by_cases ht1_pos : t₁ = 0
  · have hr0' : r₀ = 0 := hz₁ ht1_pos
    subst ht1_pos hr0'
    simp only [zero_add, zero_pow two_ne_zero, zero_div] at hsum ⊢
    by_cases hs2_pos : s₂ = 0
    · have hr1' : r₁ = 0 := hz₂ hs2_pos
      subst hs2_pos hr1'; norm_num
    · have hs2' : 0 < s₂ := lt_of_le_of_ne hs₂ (Ne.symm hs2_pos)
      exact (le_div_iff₀ hs2').mpr (by nlinarith [sq_nonneg r₁])
  · by_cases hs2_pos : s₂ = 0
    · have hr1' : r₁ = 0 := hz₂ hs2_pos
      subst hs2_pos hr1'
      simp only [add_zero, zero_pow two_ne_zero, zero_div] at hsum ⊢
      have ht1' : 0 < t₁ := lt_of_le_of_ne ht₁ (Ne.symm ht1_pos)
      exact (le_div_iff₀ ht1').mpr (by nlinarith [sq_nonneg r₀])
    · have ht1' : 0 < t₁ := lt_of_le_of_ne ht₁ (Ne.symm ht1_pos)
      have hs2' : 0 < s₂ := lt_of_le_of_ne hs₂ (Ne.symm hs2_pos)
      have hprod : 0 < t₁ * s₂ := mul_pos ht1' hs2'
      have h1 : (t₁ + s₂) * (r₀ + r₁) ^ 2 ≤ (r₀ + r₁) ^ 2 := by
        nlinarith [sq_nonneg (r₀ + r₁)]
      have h2 : (r₀ + r₁) ^ 2 * (t₁ * s₂) ≤ (t₁ + s₂) * (s₂ * r₀ ^ 2 + t₁ * r₁ ^ 2) := by
        nlinarith [sq_nonneg (s₂ * r₀ - t₁ * r₁), sq_nonneg (r₀ + r₁)]
      have h3 : (r₀ + r₁) ^ 2 ≤ (t₁ + s₂) * (r₀ ^ 2 / t₁ + r₁ ^ 2 / s₂) := by
        rw [← le_div_iff₀ hprod] at h2
        have hid : ((t₁ + s₂) * (s₂ * r₀ ^ 2 + t₁ * r₁ ^ 2)) / (t₁ * s₂) =
            (t₁ + s₂) * (r₀ ^ 2 / t₁ + r₁ ^ 2 / s₂) := by
          field_simp
        rwa [← hid]
      have hnonneg : 0 ≤ r₀ ^ 2 / t₁ + r₁ ^ 2 / s₂ := by positivity
      calc (r₀ + r₁) ^ 2 ≤ (t₁ + s₂) * (r₀ ^ 2 / t₁ + r₁ ^ 2 / s₂) := h3
        _ ≤ 1 * (r₀ ^ 2 / t₁ + r₁ ^ 2 / s₂) := mul_le_mul_of_nonneg_right hsum hnonneg
        _ = r₀ ^ 2 / t₁ + r₁ ^ 2 / s₂ := one_mul _

section RelDispLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Core relative-displacement lower bound: for every `C¹` curve `q : ℝ → E` and `0 ≤ lam`,
$\mathcal{A}^{\mathrm{rel}}_\lambda(q_0, q_1) \le
\int_0^1 \left(\frac{1}{4}\|\dot{q}_t\|^2 + \lambda\,\mathrm{radialSpeedSq}(q_t, \dot{q}_t)
\right)\,\mathrm{d}t$. -/
private theorem relDisp_action_lower_bound {lam : ℝ} (hlam : 0 ≤ lam) {q : ℝ → E}
    (hq : ContDiff ℝ 1 q) :
    rkParamA lam * (‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 -
        2 * ‖q 0‖ * ‖q 1‖ * Real.cos (rkParamK lam * pairRelAngle (q 0) (q 1))) ≤
      ∫ t in (0 : ℝ)..1,
        ((1 / 4 : ℝ) * ‖deriv q t‖ ^ 2 + lam * radialSpeedSq (q t) (deriv q t)) := by
  have hq_cont : Continuous q := hq.continuous
  have hdq_cont : Continuous (deriv q) :=
    (hq.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hq_diff : Differentiable ℝ q := hq.differentiable one_ne_zero
  have hrad_meas : Measurable fun t ↦ radialSpeedSq (q t) (deriv q t) := by
    have h1 : Continuous fun t ↦ ⟪q t, deriv q t⟫ := hq_cont.inner hdq_cont
    have h2 : Continuous fun t ↦ ‖q t‖ := hq_cont.norm
    exact (h1.measurable.div h2.measurable).pow_const 2
  let integrand : ℝ → ℝ :=
    fun t ↦ (1 / 4 : ℝ) * ‖deriv q t‖ ^ 2 + lam * radialSpeedSq (q t) (deriv q t)
  have hint_nonneg : ∀ t, 0 ≤ integrand t := fun t ↦ by
    have : 0 ≤ lam * radialSpeedSq (q t) (deriv q t) :=
      mul_nonneg hlam (radialSpeedSq_nonneg _ _)
    dsimp only [integrand]; positivity
  have hint_int : ∀ a b, IntervalIntegrable integrand volume a b := fun a b ↦ by
    refine ((continuous_const.mul (hdq_cont.norm.pow 2)).intervalIntegrable a b).add ?_
    refine ((hdq_cont.norm.pow 2).const_mul lam |>.intervalIntegrable a b).mono_fun'
      (hrad_meas.const_mul lam).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (mul_nonneg hlam (radialSpeedSq_nonneg _ _))]
    exact mul_le_mul_of_nonneg_left (radialSpeedSq_le_norm_sq _ _) hlam
  have h_radial_pointwise : ∀ t, q t ≠ 0 →
      HasDerivAt (fun s ↦ ‖q s‖) (⟪q t, deriv q t⟫ / ‖q t‖) t ∧
        rkParamA lam * (⟪q t, deriv q t⟫ / ‖q t‖) ^ 2 ≤ integrand t := fun t hqt ↦ by
    have hdn : HasDerivAt (fun s ↦ ‖q s‖) (⟪q t, deriv q t⟫ / ‖q t‖) t := by
      have hd := (hasFDerivAt_norm_of_ne_zero hqt).comp_hasDerivAt t (hq_diff t).hasDerivAt
      refine hd.congr_deriv ?_
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, div_eq_inv_mul]
    have hcs : (⟪q t, deriv q t⟫ / ‖q t‖) ^ 2 ≤ ‖deriv q t‖ ^ 2 := radialSpeedSq_le_norm_sq _ _
    refine ⟨hdn, ?_⟩
    dsimp only [integrand, rkParamA, radialSpeedSq]
    nlinarith
  by_cases hzero : ∃ t ∈ Set.Icc (0 : ℝ) 1, q t = 0
  · let Z : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | q t = 0}
    have hZ_ne : Z.Nonempty := hzero
    have hZ_closed : IsClosed Z := isClosed_Icc.inter (isClosed_eq hq_cont continuous_const)
    have hZ_bddBelow : BddBelow Z := ⟨0, fun _ ht ↦ ht.1.1⟩
    have hZ_bddAbove : BddAbove Z := ⟨1, fun _ ht ↦ ht.1.2⟩
    let t₁ : ℝ := sInf Z
    let t₂ : ℝ := sSup Z
    have ht₁_mem : t₁ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bddBelow
    have ht₂_mem : t₂ ∈ Z := hZ_closed.csSup_mem hZ_ne hZ_bddAbove
    have ht₁_icc : t₁ ∈ Set.Icc (0 : ℝ) 1 := ht₁_mem.1
    have ht₂_icc : t₂ ∈ Set.Icc (0 : ℝ) 1 := ht₂_mem.1
    have ht₁_le_t₂ : t₁ ≤ t₂ := csInf_le hZ_bddBelow ht₂_mem
    have hleft : rkParamA lam * (‖q 0‖ ^ 2 / t₁) ≤ ∫ t in (0 : ℝ)..t₁, integrand t := by
      by_cases ht₁_pos : t₁ = 0
      · have hq0 : q 0 = 0 := ht₁_pos ▸ ht₁_mem.2
        rw [ht₁_pos, hq0, norm_zero, zero_pow two_ne_zero, zero_div, mul_zero,
          intervalIntegral.integral_same]
      · have ht₁_gt : 0 < t₁ := lt_of_le_of_ne ht₁_icc.1 (Ne.symm ht₁_pos)
        have h_est : ∀ u ∈ Set.Ioo (0 : ℝ) t₁,
            rkParamA lam * ((‖q u‖ - ‖q 0‖) ^ 2 / u) ≤ ∫ t in (0 : ℝ)..t₁, integrand t := by
          intro u hu
          have hne : ∀ s ∈ Set.Icc (0 : ℝ) u, q s ≠ 0 := fun s hs hqs ↦ by
            have hs_Z : s ∈ Z := ⟨⟨hs.1, hs.2.trans (hu.2.le.trans ht₁_icc.2)⟩, hqs⟩
            have hle : t₁ ≤ s := csInf_le hZ_bddBelow hs_Z
            linarith [hs.2, hu.2]
          have hsub_r : (‖q u‖ - ‖q 0‖) ^ 2 / u ≤
              ∫ s in (0 : ℝ)..u, (⟪q s, deriv q s⟫ / ‖q s‖) ^ 2 := by
            have h_aux : (‖q u‖ - ‖q 0‖) ^ 2 / (u - 0) ≤
                ∫ s in (0 : ℝ)..u, (⟪q s, deriv q s⟫ / ‖q s‖) ^ 2 := by
              refine sub_sq_div_le_integral_sq (f := fun s ↦ ‖q s‖)
                (f' := fun s ↦ ⟪q s, deriv q s⟫ / ‖q s‖) hu.1 ?_ ?_
              · intro s hs
                rw [Set.uIcc_of_le hu.1.le] at hs
                exact (h_radial_pointwise s (hne s hs)).1
              · rw [Set.uIcc_of_le hu.1.le]
                exact (hq_cont.inner hdq_cont).continuousOn.div hq_cont.norm.continuousOn
                  fun s hs ↦ norm_ne_zero_iff.mpr (hne s hs)
            simpa only [sub_zero] using h_aux
          have hint_rsq : IntervalIntegrable
              (fun s ↦ rkParamA lam * (⟪q s, deriv q s⟫ / ‖q s‖) ^ 2) volume 0 u := by
            have hcont : ContinuousOn
                (fun s ↦ rkParamA lam * (⟪q s, deriv q s⟫ / ‖q s‖) ^ 2) (Set.uIcc 0 u) := by
              rw [Set.uIcc_of_le hu.1.le]
              exact continuousOn_const.mul
                (((hq_cont.inner hdq_cont).continuousOn.div hq_cont.norm.continuousOn
                  fun s hs ↦ norm_ne_zero_iff.mpr (hne s hs)).pow 2)
            exact hcont.intervalIntegrable
          have h1 : rkParamA lam * ((‖q u‖ - ‖q 0‖) ^ 2 / u) ≤
              ∫ s in (0 : ℝ)..u, integrand s := by
            calc rkParamA lam * ((‖q u‖ - ‖q 0‖) ^ 2 / u)
                ≤ rkParamA lam * ∫ s in (0 : ℝ)..u, (⟪q s, deriv q s⟫ / ‖q s‖) ^ 2 :=
                  mul_le_mul_of_nonneg_left hsub_r (rkParamA_nonneg hlam)
              _ = ∫ s in (0 : ℝ)..u, rkParamA lam * (⟪q s, deriv q s⟫ / ‖q s‖) ^ 2 :=
                  (intervalIntegral.integral_const_mul _ _).symm
              _ ≤ ∫ s in (0 : ℝ)..u, integrand s := by
                  refine intervalIntegral.integral_mono_on hu.1.le hint_rsq (hint_int 0 u) ?_
                  intro s hs; exact (h_radial_pointwise s (hne s hs)).2
          have h2 : ∫ s in (0 : ℝ)..u, integrand s ≤ ∫ s in (0 : ℝ)..t₁, integrand s := by
            refine intervalIntegral.integral_mono_interval le_rfl hu.1.le hu.2.le
              (ae_of_all _ hint_nonneg) (hint_int 0 t₁)
          exact h1.trans h2
        have hlim : Tendsto (fun u : ℝ ↦ rkParamA lam * ((‖q u‖ - ‖q 0‖) ^ 2 / u))
            (𝓝[<] t₁) (𝓝 (rkParamA lam * (‖q 0‖ ^ 2 / t₁))) := by
          have hqu : Tendsto (fun u : ℝ ↦ ‖q u‖) (𝓝[<] t₁) (𝓝 (‖q t₁‖)) :=
            hq_cont.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          rw [ht₁_mem.2, norm_zero] at hqu
          have hnum : Tendsto (fun u : ℝ ↦ (‖q u‖ - ‖q 0‖) ^ 2) (𝓝[<] t₁)
              (𝓝 ((0 - ‖q 0‖) ^ 2)) :=
            (hqu.sub tendsto_const_nhds).pow 2
          have hden : Tendsto (fun u : ℝ ↦ u) (𝓝[<] t₁) (𝓝 t₁) :=
            tendsto_id.mono_left nhdsWithin_le_nhds
          have hdiv := (hnum.div hden ht₁_gt.ne').const_mul (rkParamA lam)
          simpa using hdiv
        exact le_of_tendsto hlim
          (Filter.Eventually.mono (Ioo_mem_nhdsLT ht₁_gt) fun u hu ↦ h_est u hu)
    have hright : rkParamA lam * (‖q 1‖ ^ 2 / (1 - t₂)) ≤ ∫ t in t₂..1, integrand t := by
      by_cases ht₂_one : t₂ = 1
      · have hq1 : q 1 = 0 := ht₂_one ▸ ht₂_mem.2
        rw [ht₂_one, hq1, norm_zero, zero_pow two_ne_zero, sub_self, zero_div, mul_zero,
          intervalIntegral.integral_same]
      · have ht₂_lt : t₂ < 1 := lt_of_le_of_ne ht₂_icc.2 ht₂_one
        have h_est : ∀ v ∈ Set.Ioo t₂ 1,
            rkParamA lam * ((‖q 1‖ - ‖q v‖) ^ 2 / (1 - v)) ≤ ∫ t in t₂..1, integrand t := by
          intro v hv
          have hne : ∀ s ∈ Set.Icc v 1, q s ≠ 0 := fun s hs hqs ↦ by
            have hs_Z : s ∈ Z := ⟨⟨(ht₂_icc.1.trans hv.1.le).trans hs.1, hs.2⟩, hqs⟩
            have hle : s ≤ t₂ := le_csSup hZ_bddAbove hs_Z
            linarith [hs.1, hv.1]
          have hsub_r : (‖q 1‖ - ‖q v‖) ^ 2 / (1 - v) ≤
              ∫ s in v..1, (⟪q s, deriv q s⟫ / ‖q s‖) ^ 2 := by
            refine sub_sq_div_le_integral_sq (f := fun s ↦ ‖q s‖)
              (f' := fun s ↦ ⟪q s, deriv q s⟫ / ‖q s‖) hv.2 ?_ ?_
            · intro s hs
              rw [Set.uIcc_of_le hv.2.le] at hs
              exact (h_radial_pointwise s (hne s hs)).1
            · rw [Set.uIcc_of_le hv.2.le]
              exact (hq_cont.inner hdq_cont).continuousOn.div hq_cont.norm.continuousOn
                fun s hs ↦ norm_ne_zero_iff.mpr (hne s hs)
          have hint_rsq : IntervalIntegrable
              (fun s ↦ rkParamA lam * (⟪q s, deriv q s⟫ / ‖q s‖) ^ 2) volume v 1 := by
            have hcont : ContinuousOn
                (fun s ↦ rkParamA lam * (⟪q s, deriv q s⟫ / ‖q s‖) ^ 2) (Set.uIcc v 1) := by
              rw [Set.uIcc_of_le hv.2.le]
              exact continuousOn_const.mul
                (((hq_cont.inner hdq_cont).continuousOn.div hq_cont.norm.continuousOn
                  fun s hs ↦ norm_ne_zero_iff.mpr (hne s hs)).pow 2)
            exact hcont.intervalIntegrable
          have h1 : rkParamA lam * ((‖q 1‖ - ‖q v‖) ^ 2 / (1 - v)) ≤
              ∫ s in v..1, integrand s := by
            calc rkParamA lam * ((‖q 1‖ - ‖q v‖) ^ 2 / (1 - v))
                ≤ rkParamA lam * ∫ s in v..1, (⟪q s, deriv q s⟫ / ‖q s‖) ^ 2 :=
                  mul_le_mul_of_nonneg_left hsub_r (rkParamA_nonneg hlam)
              _ = ∫ s in v..1, rkParamA lam * (⟪q s, deriv q s⟫ / ‖q s‖) ^ 2 :=
                  (intervalIntegral.integral_const_mul _ _).symm
              _ ≤ ∫ s in v..1, integrand s := by
                  refine intervalIntegral.integral_mono_on hv.2.le hint_rsq (hint_int v 1) ?_
                  intro s hs; exact (h_radial_pointwise s (hne s hs)).2
          have h2 : ∫ s in v..1, integrand s ≤ ∫ s in t₂..1, integrand s :=
            intervalIntegral.integral_mono_interval hv.1.le hv.2.le le_rfl
              (ae_of_all _ hint_nonneg) (hint_int t₂ 1)
          exact h1.trans h2
        have hlim : Tendsto (fun v : ℝ ↦ rkParamA lam * ((‖q 1‖ - ‖q v‖) ^ 2 / (1 - v)))
            (𝓝[>] t₂) (𝓝 (rkParamA lam * (‖q 1‖ ^ 2 / (1 - t₂)))) := by
          have hqv : Tendsto (fun v : ℝ ↦ ‖q v‖) (𝓝[>] t₂) (𝓝 (‖q t₂‖)) :=
            hq_cont.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          rw [ht₂_mem.2, norm_zero] at hqv
          have hnum : Tendsto (fun v : ℝ ↦ (‖q 1‖ - ‖q v‖) ^ 2) (𝓝[>] t₂)
              (𝓝 ((‖q 1‖ - 0) ^ 2)) :=
            (tendsto_const_nhds.sub hqv).pow 2
          have hden : Tendsto (fun v : ℝ ↦ 1 - v) (𝓝[>] t₂) (𝓝 (1 - t₂)) :=
            (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
          have hdiv := (hnum.div hden (sub_pos.mpr ht₂_lt).ne').const_mul (rkParamA lam)
          simpa using hdiv
        exact le_of_tendsto hlim
          (Filter.Eventually.mono (Ioo_mem_nhdsGT ht₂_lt) fun v hv ↦ h_est v hv)
    have hmid : 0 ≤ ∫ t in t₁..t₂, integrand t :=
      intervalIntegral.integral_nonneg ht₁_le_t₂ fun t _ ↦ hint_nonneg t
    have hsplit1 : (∫ t in (0 : ℝ)..t₁, integrand t) + ∫ t in t₁..t₂, integrand t =
        ∫ t in (0 : ℝ)..t₂, integrand t :=
      intervalIntegral.integral_add_adjacent_intervals (hint_int 0 t₁) (hint_int t₁ t₂)
    have hsplit2 : (∫ t in (0 : ℝ)..t₂, integrand t) + ∫ t in t₂..1, integrand t =
        ∫ t in (0 : ℝ)..1, integrand t :=
      intervalIntegral.integral_add_adjacent_intervals (hint_int 0 t₂) (hint_int t₂ 1)
    have hcos_ge : -1 ≤ Real.cos (rkParamK lam * pairRelAngle (q 0) (q 1)) :=
      Real.neg_one_le_cos _
    have hsum_r : ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 -
          2 * ‖q 0‖ * ‖q 1‖ * Real.cos (rkParamK lam * pairRelAngle (q 0) (q 1)) ≤
        (‖q 0‖ + ‖q 1‖) ^ 2 := by
      have hprod : 0 ≤ 2 * ‖q 0‖ * ‖q 1‖ := by positivity
      nlinarith
    have hsq_div : (‖q 0‖ + ‖q 1‖) ^ 2 ≤ ‖q 0‖ ^ 2 / t₁ + ‖q 1‖ ^ 2 / (1 - t₂) :=
      sq_add_div_le_div_add_div (norm_nonneg _) (norm_nonneg _) ht₁_icc.1 (sub_nonneg.mpr ht₂_icc.2)
        (by linarith) (fun ht ↦ by
          have hq0 : q 0 = 0 := ht ▸ ht₁_mem.2
          rw [hq0, norm_zero])
        (fun hs ↦ by
          have ht₂1 : t₂ = 1 := by linarith
          rw [ht₂1] at ht₂_mem; rw [ht₂_mem.2, norm_zero])
    have hA_mul : rkParamA lam * (‖q 0‖ + ‖q 1‖) ^ 2 ≤
        rkParamA lam * (‖q 0‖ ^ 2 / t₁ + ‖q 1‖ ^ 2 / (1 - t₂)) :=
      mul_le_mul_of_nonneg_left hsq_div (rkParamA_nonneg hlam)
    have hA_cos : rkParamA lam * (‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 -
          2 * ‖q 0‖ * ‖q 1‖ * Real.cos (rkParamK lam * pairRelAngle (q 0) (q 1))) ≤
        rkParamA lam * (‖q 0‖ + ‖q 1‖) ^ 2 :=
      mul_le_mul_of_nonneg_left hsum_r (rkParamA_nonneg hlam)
    linarith
  · push Not at hzero
    let r : ℝ → ℝ := fun t ↦ ‖q t‖
    let u : ℝ → E := fun t ↦ (r t)⁻¹ • q t
    let r' : ℝ → ℝ := fun t ↦ ⟪u t, deriv q t⟫
    let u' : ℝ → E := fun t ↦ (r t)⁻¹ • (deriv q t - r' t • u t)
    let f : ℝ → ℝ := fun t ↦ ⟪u 0, u t⟫
    let f' : ℝ → ℝ := fun t ↦ ⟪u 0, u' t⟫
    have hr_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < r t := fun t ht ↦ norm_pos_iff.mpr (hzero t ht)
    have hr_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, r t ≠ 0 := fun t ht ↦ (hr_pos t ht).ne'
    have hu_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖u t‖ = 1 := fun t ht ↦ by
      dsimp only [u, r]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (hr_ne t ht)]
    have hu_norm_sq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ⟪u t, u t⟫ = 1 := fun t ht ↦ by
      rw [real_inner_self_eq_norm_sq, hu_norm t ht, one_pow]
    have hr_hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt r (r' t) t := fun t ht ↦ by
      have hd := (hasFDerivAt_norm_of_ne_zero (hzero t ht)).comp_hasDerivAt t (hq_diff t).hasDerivAt
      refine hd.congr_deriv ?_
      dsimp only [r', u, r]
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
        real_inner_smul_left]
    have hu_hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (u' t) t := fun t ht ↦ by
      have hinv := (hr_hd t ht).inv (hr_ne t ht)
      have hsm := hinv.smul (hq_diff t).hasDerivAt
      refine hsm.congr_deriv ?_
      dsimp only [u', u]
      change (r t)⁻¹ • deriv q t + (-r' t / r t ^ 2) • q t =
        (r t)⁻¹ • (deriv q t - r' t • ((r t)⁻¹ • q t))
      rw [smul_sub, sub_eq_add_neg, smul_smul, smul_smul, ← neg_smul]
      refine congrArg₂ (· + ·) rfl (congrArg (· • q t) ?_)
      have hne : r t ≠ 0 := hr_ne t ht
      field_simp
    have hf_hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t ht ↦ by
      simpa [f, f'] using (hasDerivAt_const t (u 0)).inner ℝ (hu_hd t ht)
    have hf_abs : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ 1 := fun t ht ↦ by
      have h := abs_real_inner_le_norm (u 0) (u t)
      rw [hu_norm 0 ⟨le_rfl, zero_le_one⟩, hu_norm t ht, mul_one] at h
      exact h
    have hu'_orth : ∀ t ∈ Set.Icc (0 : ℝ) 1, ⟪u t, u' t⟫ = 0 := fun t ht ↦ by
      dsimp only [u']
      rw [inner_smul_right, inner_sub_right, inner_smul_right, hu_norm_sq t ht, mul_one,
        sub_self, mul_zero]
    have hdq_decomp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        deriv q t = r' t • u t + r t • u' t := fun t ht ↦ by
      have hcancel : r t • u' t = deriv q t - r' t • u t := by
        change r t • ((r t)⁻¹ • (deriv q t - r' t • u t)) = deriv q t - r' t • u t
        rw [smul_smul, mul_inv_cancel₀ (hr_ne t ht), one_smul]
      rw [hcancel]; abel
    have hnorm_dq_sq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖deriv q t‖ ^ 2 = (r' t) ^ 2 + (r t) ^ 2 * ‖u' t‖ ^ 2 := fun t ht ↦ by
      have h1 : ‖r' t • u t‖ = |r' t| := by
        rw [norm_smul, Real.norm_eq_abs, hu_norm t ht, mul_one]
      have h2 : ‖r t • u' t‖ = |r t| * ‖u' t‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      rw [hdq_decomp t ht, norm_add_sq_real, inner_smul_left, inner_smul_right,
        hu'_orth t ht, mul_zero, mul_zero, mul_zero, add_zero, h1, h2, mul_pow, sq_abs, sq_abs]
    have hf'_sq_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (f' t) ^ 2 ≤ (1 - (f t) ^ 2) * ‖u' t‖ ^ 2 := fun t ht ↦ by
      have h1 : f' t = ⟪u 0 - f t • u t, u' t⟫ := by
        have hsub : ⟪u 0 - f t • u t, u' t⟫ = ⟪u 0, u' t⟫ - f t * ⟪u t, u' t⟫ := by
          rw [inner_sub_left, real_inner_smul_left (u t)]
        rw [hsub, hu'_orth t ht, mul_zero, sub_zero]
      have h2 : ‖u 0 - f t • u t‖ ^ 2 = 1 - (f t) ^ 2 := by
        have hns : ‖f t • u t‖ = |f t| := by
          rw [norm_smul, Real.norm_eq_abs, hu_norm t ht, mul_one]
        rw [norm_sub_sq_real, hu_norm 0 ⟨le_rfl, zero_le_one⟩, one_pow, hns, sq_abs,
          real_inner_smul_right]
        dsimp only [f]; ring
      have hcs := abs_real_inner_le_norm (u 0 - f t • u t) (u' t)
      rw [← h1] at hcs
      calc (f' t) ^ 2 = |f' t| ^ 2 := (sq_abs _).symm
        _ ≤ (‖u 0 - f t • u t‖ * ‖u' t‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = ‖u 0 - f t • u t‖ ^ 2 * ‖u' t‖ ^ 2 := mul_pow _ _ _
        _ = (1 - (f t) ^ 2) * ‖u' t‖ ^ 2 := by rw [h2]
    have hr_cont : ContinuousOn r (Set.Icc (0 : ℝ) 1) := hq_cont.norm.continuousOn
    have hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) 1) :=
      (hr_cont.inv₀ hr_ne).smul hq_cont.continuousOn
    have hr'_cont : ContinuousOn r' (Set.Icc (0 : ℝ) 1) :=
      hu_cont.inner hdq_cont.continuousOn
    have hu'_cont : ContinuousOn u' (Set.Icc (0 : ℝ) 1) :=
      (hr_cont.inv₀ hr_ne).smul (hdq_cont.continuousOn.sub (hr'_cont.smul hu_cont))
    have hf'_cont : ContinuousOn f' (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.inner hu'_cont
    have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.inner hu_cont
    have h_eps : ∀ ε : ℝ, 0 < ε →
        let ψ := fun t ↦ Real.arccos (f t / (1 + ε))
        rkParamA lam * (r 0 ^ 2 + r 1 ^ 2 - 2 * r 0 * r 1 *
            Real.cos (rkParamK lam * (ψ 1 - ψ 0))) ≤
          ∫ t in (0 : ℝ)..1, integrand t := by
      intro ε hε ψ
      let ψ' : ℝ → ℝ := fun t ↦ -(Real.sqrt (1 - (f t / (1 + ε)) ^ 2))⁻¹ * (f' t / (1 + ε))
      have h1ε : (0 : ℝ) < 1 + ε := by linarith
      have hrad_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - (f t / (1 + ε)) ^ 2 := fun t ht ↦ by
        have hft_sq : (f t) ^ 2 ≤ 1 := by
          rw [← sq_abs (f t)]; exact pow_le_one₀ (abs_nonneg _) (hf_abs t ht)
        have hden : (1 : ℝ) < (1 + ε) ^ 2 := by nlinarith
        have hdiv_lt : (f t / (1 + ε)) ^ 2 < 1 := by
          rw [div_pow, div_lt_one (by positivity)]; linarith
        linarith
      have hψ_hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
        have hlt1 : f t / (1 + ε) < 1 := by
          have := (abs_le.mp (hf_abs t ht)).2
          exact (div_lt_one h1ε).mpr (by linarith)
        have hgt1 : -1 < f t / (1 + ε) := by
          have := (abs_le.mp (hf_abs t ht)).1
          exact (lt_div_iff₀ h1ε).mpr (by linarith)
        have harc := Real.hasDerivAt_arccos hgt1.ne' hlt1.ne
        refine (harc.comp t ((hf_hd t ht).div_const (1 + ε))).congr_deriv ?_
        dsimp only [ψ']; rw [one_div]
      have hψ'_cont : ContinuousOn ψ' (Set.Icc (0 : ℝ) 1) := by
        have hsq : ContinuousOn (fun t ↦ Real.sqrt (1 - (f t / (1 + ε)) ^ 2)) (Set.Icc 0 1) :=
          ((continuousOn_const.sub ((hf_cont.div_const (1 + ε)).pow 2)).sqrt)
        have hinv : ContinuousOn (fun t ↦ (Real.sqrt (1 - (f t / (1 + ε)) ^ 2))⁻¹) (Set.Icc 0 1) :=
          hsq.inv₀ fun t ht ↦ (Real.sqrt_pos.mpr (hrad_pos t ht)).ne'
        exact hinv.neg.mul (hf'_cont.div_const (1 + ε))
      have hψ'_sq_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, (ψ' t) ^ 2 ≤ ‖u' t‖ ^ 2 := fun t ht ↦ by
        have hp := hrad_pos t ht
        have hsq_sqrt : Real.sqrt (1 - (f t / (1 + ε)) ^ 2) ^ 2 = 1 - (f t / (1 + ε)) ^ 2 :=
          Real.sq_sqrt hp.le
        have hden_pos : 0 < (1 + ε) ^ 2 - (f t) ^ 2 := by
          have := hp; rw [div_pow] at this
          have h1 : 0 < (1 + ε) ^ 2 := by positivity
          exact (sub_pos.mpr ((div_lt_one h1).mp (by linarith)))
        have hψ'_eq : (ψ' t) ^ 2 = (f' t) ^ 2 / ((1 + ε) ^ 2 - (f t) ^ 2) := by
          dsimp only [ψ']
          rw [mul_pow, neg_sq, inv_pow, hsq_sqrt, div_pow, div_pow, div_eq_mul_inv]
          field_simp
        have hfrac : (1 - (f t) ^ 2) / ((1 + ε) ^ 2 - (f t) ^ 2) ≤ 1 := by
          rw [div_le_one hden_pos]; nlinarith
        calc (ψ' t) ^ 2
            = (f' t) ^ 2 / ((1 + ε) ^ 2 - (f t) ^ 2) := hψ'_eq
          _ ≤ ((1 - (f t) ^ 2) * ‖u' t‖ ^ 2) / ((1 + ε) ^ 2 - (f t) ^ 2) :=
              div_le_div_of_nonneg_right (hf'_sq_le t ht) hden_pos.le
          _ = ((1 - (f t) ^ 2) / ((1 + ε) ^ 2 - (f t) ^ 2)) * ‖u' t‖ ^ 2 := by ring
          _ ≤ 1 * ‖u' t‖ ^ 2 := mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
          _ = ‖u' t‖ ^ 2 := one_mul _
      let r_ext := extendUnitC1 r r'
      let ψ_ext := extendUnitC1 ψ ψ'
      have hr_ext_c1 : ContDiff ℝ 1 r_ext := contDiff_extendUnitC1 hr_hd hr'_cont
      have hψ_ext_c1 : ContDiff ℝ 1 ψ_ext := contDiff_extendUnitC1 hψ_hd hψ'_cont
      let w1 : ℝ → ℝ := fun t ↦ (rkAuxWCurve lam r_ext ψ_ext t).1
      let w2 : ℝ → ℝ := fun t ↦ (rkAuxWCurve lam r_ext ψ_ext t).2
      have hw1_c1 : ContDiff ℝ 1 w1 :=
        (contDiff_const.mul hr_ext_c1).mul ((contDiff_const.mul hψ_ext_c1).cos)
      have hw2_c1 : ContDiff ℝ 1 w2 :=
        (contDiff_const.mul hr_ext_c1).mul ((contDiff_const.mul hψ_ext_c1).sin)
      have hkin1 := kineticAction_eq_travellingDirac_add_sq_sub hw1_c1 rfl rfl
      have hkin2 := kineticAction_eq_travellingDirac_add_sq_sub hw2_c1 rfl rfl
      have hlb1 : (w1 1 - w1 0) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (deriv w1 t) ^ 2 := by
        have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖deriv w1 t - (w1 1 - w1 0)‖ ^ 2 :=
          intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
        simp only [Real.norm_eq_abs, sq_abs] at hkin1 hnn; linarith
      have hlb2 : (w2 1 - w2 0) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (deriv w2 t) ^ 2 := by
        have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖deriv w2 t - (w2 1 - w2 0)‖ ^ 2 :=
          intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
        simp only [Real.norm_eq_abs, sq_abs] at hkin2 hnn; linarith
      have hw_diff_sq : (w1 1 - w1 0) ^ 2 + (w2 1 - w2 0) ^ 2 =
          rkParamA lam * (r 0 ^ 2 + r 1 ^ 2 -
            2 * r 0 * r 1 * Real.cos (rkParamK lam * (ψ 1 - ψ 0))) := by
        have hr0_ext : r_ext 0 = r 0 := extendUnitC1_eq_of_mem_Icc r r' ⟨le_rfl, zero_le_one⟩
        have hr1_ext : r_ext 1 = r 1 := extendUnitC1_eq_of_mem_Icc r r' ⟨zero_le_one, le_rfl⟩
        have hψ0_ext : ψ_ext 0 = ψ 0 := extendUnitC1_eq_of_mem_Icc ψ ψ' ⟨le_rfl, zero_le_one⟩
        have hψ1_ext : ψ_ext 1 = ψ 1 := extendUnitC1_eq_of_mem_Icc ψ ψ' ⟨zero_le_one, le_rfl⟩
        dsimp only [w1, w2, rkAuxWCurve]
        rw [hr0_ext, hr1_ext, hψ0_ext, hψ1_ext]
        have hA := Real.sq_sqrt (rkParamA_nonneg hlam)
        have hcs0 := Real.cos_sq_add_sin_sq (rkParamK lam * ψ 0)
        have hcs1 := Real.cos_sq_add_sin_sq (rkParamK lam * ψ 1)
        have hcos_sub : Real.cos (rkParamK lam * (ψ 1 - ψ 0)) =
            Real.cos (rkParamK lam * ψ 1) * Real.cos (rkParamK lam * ψ 0) +
              Real.sin (rkParamK lam * ψ 1) * Real.sin (rkParamK lam * ψ 0) := by
          rw [mul_sub, Real.cos_sub]
        rw [hcos_sub]
        calc
          (Real.sqrt (rkParamA lam) * r 1 * Real.cos (rkParamK lam * ψ 1) -
              Real.sqrt (rkParamA lam) * r 0 * Real.cos (rkParamK lam * ψ 0)) ^ 2 +
            (Real.sqrt (rkParamA lam) * r 1 * Real.sin (rkParamK lam * ψ 1) -
              Real.sqrt (rkParamA lam) * r 0 * Real.sin (rkParamK lam * ψ 0)) ^ 2
            = Real.sqrt (rkParamA lam) ^ 2 *
                (r 0 ^ 2 * (Real.cos (rkParamK lam * ψ 0) ^ 2 +
                    Real.sin (rkParamK lam * ψ 0) ^ 2) +
                  r 1 ^ 2 * (Real.cos (rkParamK lam * ψ 1) ^ 2 +
                    Real.sin (rkParamK lam * ψ 1) ^ 2) -
                  2 * r 0 * r 1 *
                    (Real.cos (rkParamK lam * ψ 1) * Real.cos (rkParamK lam * ψ 0) +
                      Real.sin (rkParamK lam * ψ 1) * Real.sin (rkParamK lam * ψ 0))) := by ring
          _ = rkParamA lam * (r 0 ^ 2 + r 1 ^ 2 - 2 * r 0 * r 1 *
                (Real.cos (rkParamK lam * ψ 1) * Real.cos (rkParamK lam * ψ 0) +
                  Real.sin (rkParamK lam * ψ 1) * Real.sin (rkParamK lam * ψ 0))) := by
              rw [hA, hcs0, hcs1, mul_one, mul_one]
      have hw1_deriv_cont : Continuous (deriv w1) :=
        (hw1_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hw2_deriv_cont : Continuous (deriv w2) :=
        (hw2_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hi1 : IntervalIntegrable (fun t ↦ (deriv w1 t) ^ 2) volume 0 1 :=
        (hw1_deriv_cont.pow 2).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun t ↦ (deriv w2 t) ^ 2) volume 0 1 :=
        (hw2_deriv_cont.pow 2).intervalIntegrable 0 1
      have hw_sum : (∫ t in (0 : ℝ)..1, (deriv w1 t) ^ 2) +
            (∫ t in (0 : ℝ)..1, (deriv w2 t) ^ 2) =
          ∫ t in (0 : ℝ)..1, ((deriv w1 t) ^ 2 + (deriv w2 t) ^ 2) :=
        (intervalIntegral.integral_add hi1 hi2).symm
      have hw_integrand_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (deriv w1 t) ^ 2 + (deriv w2 t) ^ 2 ≤ integrand t := fun t ht ↦ by
        have hw_pair : deriv (rkAuxWCurve lam r_ext ψ_ext) t = (deriv w1 t, deriv w2 t) := by
          have hd1 := (hw1_c1.differentiable one_ne_zero t).hasDerivAt
          have hd2 := (hw2_c1.differentiable one_ne_zero t).hasDerivAt
          have hpair : rkAuxWCurve lam r_ext ψ_ext = fun s ↦ (w1 s, w2 s) := rfl
          have hp : HasDerivAt (fun s ↦ (w1 s, w2 s)) (deriv w1 t, deriv w2 t) t :=
            hd1.prodMk hd2
          rw [hpair, hp.deriv]
        have hpolar := deriv_rkAuxWCurve_sq_eq_polar_lagrangian hlam
          (hr_ext_c1.differentiable one_ne_zero t) (hψ_ext_c1.differentiable one_ne_zero t)
        rw [hw_pair] at hpolar
        have hr_ext_t : r_ext t = r t := extendUnitC1_eq_of_mem_Icc r r' ht
        have hdr_ext_t : deriv r_ext t = r' t := by
          have h := (hasDerivAt_extendUnitC1 hr_hd t).deriv
          rwa [Set.projIcc_of_mem zero_le_one ht] at h
        have hdψ_ext_t : deriv ψ_ext t = ψ' t := by
          have h := (hasDerivAt_extendUnitC1 hψ_hd t).deriv
          rwa [Set.projIcc_of_mem zero_le_one ht] at h
        rw [hpolar, hr_ext_t, hdr_ext_t, hdψ_ext_t]
        have hψ2 := hψ'_sq_le t ht
        have hr2 : (r t) ^ 2 * (ψ' t) ^ 2 ≤ (r t) ^ 2 * ‖u' t‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hψ2 (sq_nonneg _)
        have hrad_pt : (r' t) ^ 2 = radialSpeedSq (q t) (deriv q t) := by
          dsimp only [r', u, r, radialSpeedSq]
          rw [real_inner_smul_left, inv_mul_eq_div]
        have hdq_norm := hnorm_dq_sq t ht
        dsimp only [integrand]
        nlinarith [sq_nonneg (r' t), hlam]
      have hhi : (∫ t in (0 : ℝ)..1, ((deriv w1 t) ^ 2 + (deriv w2 t) ^ 2)) ≤
          ∫ t in (0 : ℝ)..1, integrand t :=
        intervalIntegral.integral_mono_on zero_le_one (hi1.add hi2) (hint_int 0 1) hw_integrand_le
      linarith
    have hlim_eps : Tendsto
        (fun ε : ℝ ↦ rkParamA lam * (r 0 ^ 2 + r 1 ^ 2 - 2 * r 0 * r 1 *
          Real.cos (rkParamK lam * (Real.arccos (f 1 / (1 + ε)) - Real.arccos (f 0 / (1 + ε))))))
        (𝓝[>] 0)
        (𝓝 (rkParamA lam * (r 0 ^ 2 + r 1 ^ 2 -
          2 * r 0 * r 1 * Real.cos (rkParamK lam * pairRelAngle (q 0) (q 1))))) := by
      have hf0 : f 0 = 1 := hu_norm_sq 0 ⟨le_rfl, zero_le_one⟩
      have hf1 : f 1 = ⟪q 0, q 1⟫ / (‖q 0‖ * ‖q 1‖) := by
        dsimp only [f, u, r]
        rw [real_inner_smul_left, real_inner_smul_right]
        field_simp
      have hdiv_cont : ∀ c : ℝ, ContinuousAt (fun ε : ℝ ↦ c / (1 + ε)) 0 := fun c ↦
        continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
      have harg0 : ContinuousAt (fun ε : ℝ ↦ Real.arccos (f 0 / (1 + ε))) 0 :=
        Real.continuous_arccos.continuousAt.comp (hdiv_cont (f 0))
      have harg1 : ContinuousAt (fun ε : ℝ ↦ Real.arccos (f 1 / (1 + ε))) 0 :=
        Real.continuous_arccos.continuousAt.comp (hdiv_cont (f 1))
      have hcos : ContinuousAt (fun ε : ℝ ↦ Real.cos (rkParamK lam *
          (Real.arccos (f 1 / (1 + ε)) - Real.arccos (f 0 / (1 + ε))))) 0 :=
        Real.continuous_cos.continuousAt.comp (continuousAt_const.mul (harg1.sub harg0))
      have hmain : ContinuousAt (fun ε : ℝ ↦ rkParamA lam * (r 0 ^ 2 + r 1 ^ 2 - 2 * r 0 * r 1 *
          Real.cos (rkParamK lam * (Real.arccos (f 1 / (1 + ε)) - Real.arccos (f 0 / (1 + ε))))))
          0 :=
        continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul hcos))
      have htend := hmain.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have heval : rkParamA lam * (r 0 ^ 2 + r 1 ^ 2 - 2 * r 0 * r 1 *
            Real.cos (rkParamK lam * (Real.arccos (f 1 / (1 + 0)) -
              Real.arccos (f 0 / (1 + 0))))) =
          rkParamA lam * (r 0 ^ 2 + r 1 ^ 2 -
            2 * r 0 * r 1 * Real.cos (rkParamK lam * pairRelAngle (q 0) (q 1))) := by
        rw [add_zero, div_one, div_one, hf0, Real.arccos_one, sub_zero, hf1, ← pairRelAngle_def]
      rwa [heval] at htend
    exact le_of_tendsto hlim_eps (eventually_nhdsWithin_of_forall fun ε hε ↦ h_eps ε hε)

/-- **Unconditional variational lower bound.** For every $\lambda \ge 0$, every
travelling pair curve `(x, y)` connecting `z` to `z'` in a real inner product space `E` satisfies
`rkAnalyticPathAction lam z z' ≤ realPairCurveAction (rkLagrangian lam) x y`. -/
theorem rkAnalyticPathAction_le_realPairCurveAction {lam : ℝ} (hlam : 0 ≤ lam)
    {z z' : E × E} {x y : ℝ → E} (h : IsTravellingPairCurve z z' x y) :
    rkAnalyticPathAction lam z z' ≤ realPairCurveAction (rkLagrangian lam) x y := by
  have hcq := isTravellingPairCurve_barycenter_relDisp h
  let c : ℝ → E := fun t ↦ pairBarycenter (x t) (y t)
  let q : ℝ → E := fun t ↦ pairRelDisp (x t) (y t)
  have hq_cont : Continuous q := hcq.2.1.continuous
  have hdq_cont : Continuous (deriv q) :=
    (hcq.2.1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hrad_int : IntervalIntegrable (fun t ↦ radialSpeedSq (q t) (deriv q t)) volume 0 1 := by
    have hmeas : Measurable fun t ↦ radialSpeedSq (q t) (deriv q t) :=
      (((hq_cont.inner hdq_cont).measurable).div hq_cont.norm.measurable).pow_const 2
    refine ((hdq_cont.norm.pow 2).intervalIntegrable 0 1).mono_fun'
      hmeas.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    change ‖radialSpeedSq (q t) (deriv q t)‖ ≤ ‖deriv q t‖ ^ 2
    rw [Real.norm_of_nonneg (radialSpeedSq_nonneg _ _)]
    exact radialSpeedSq_le_norm_sq _ _
  have hsplit := realPairCurveAction_interactionLagrangian_eq (Φ := radialSpeedSq) (lam := lam)
    h hrad_int
  have hbar := norm_sub_sq_le_barycenter_kinetic hcq.1 hcq.2.2.1 hcq.2.2.2.1
  have hrel := relDisp_action_lower_bound hlam hcq.2.1
  change _ ≤ realPairCurveAction
    (fun _ x y vx vy ↦ interactionLagrangian radialSpeedSq lam x y vx vy)
    x y
  rw [hsplit, rkAnalyticPathAction_def, ← rkParamA_def]
  rw [hcq.2.2.2.2.1, hcq.2.2.2.2.2.1] at hrel
  linarith

/-- Exact lift `ENNReal.ofReal (realPairCurveAction (rkLagrangian lam) x y) =
pairCurveAction (ennrealRKLagrangian lam) x y` for any travelling pair curve and $\lambda \ge 0$. -/
theorem ofReal_realPairCurveAction_rkLagrangian {lam : ℝ} (hlam : 0 ≤ lam)
    {z z' : E × E} {x y : ℝ → E} (h : IsTravellingPairCurve z z' x y) :
    ENNReal.ofReal (realPairCurveAction (rkLagrangian lam) x y) =
      pairCurveAction (ennrealRKLagrangian lam) x y := by
  have hcont_vx : Continuous (deriv x) :=
    (h.1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcont_vy : Continuous (deriv y) :=
    (h.2.1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hq_cont : Continuous (fun t ↦ x t - y t) := h.1.continuous.sub h.2.1.continuous
  have hdq_cont : Continuous (fun t ↦ deriv x t - deriv y t) := hcont_vx.sub hcont_vy
  have hmeas : Measurable fun t ↦ rkLagrangian lam t (x t) (y t) (deriv x t) (deriv y t) := by
    have h1 : Measurable fun t ↦ (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 + (1 / 2 : ℝ) * ‖deriv y t‖ ^ 2 :=
      ((continuous_const.mul (hcont_vx.norm.pow 2)).add
        (continuous_const.mul (hcont_vy.norm.pow 2))).measurable
    have h2 : Measurable fun t ↦ lam * radialSpeedSq (x t - y t) (deriv x t - deriv y t) :=
      ((((hq_cont.inner hdq_cont).measurable.div hq_cont.norm.measurable).pow_const 2).const_mul
        lam)
    change Measurable ((fun t ↦ (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 + (1 / 2 : ℝ) * ‖deriv y t‖ ^ 2) +
      (fun t ↦ lam * radialSpeedSq (x t - y t) (deriv x t - deriv y t)))
    exact h1.add h2
  have hint : IntegrableOn (fun t ↦ rkLagrangian lam t (x t) (y t) (deriv x t) (deriv y t))
      (Set.Ioo (0 : ℝ) 1) := by
    have hdom : Continuous fun t ↦
        (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 + (1 / 2 : ℝ) * ‖deriv y t‖ ^ 2 +
          lam * ‖deriv x t - deriv y t‖ ^ 2 := by fun_prop
    refine (hdom.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (rkLagrangian_nonneg hlam _ _ _ _ _)]
    rw [rkLagrangian_def, interactionLagrangian_def]
    linarith [mul_le_mul_of_nonneg_left
      (radialSpeedSq_le_norm_sq (x t - y t) (deriv x t - deriv y t))
      hlam]
  rw [realPairCurveAction_def, pairCurveAction_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun t ↦ rkLagrangian_nonneg hlam _ _ _ _ _)]
  rfl

/-- `ℝ≥0∞`-valued lower bound `ENNReal.ofReal (rkAnalyticPathAction lam z z') ≤ pairCurveAction`. -/
theorem ofReal_rkAnalyticPathAction_le_pairCurveAction {lam : ℝ} (hlam : 0 ≤ lam)
    {z z' : E × E} {x y : ℝ → E} (h : IsTravellingPairCurve z z' x y) :
    ENNReal.ofReal (rkAnalyticPathAction lam z z') ≤
      pairCurveAction (ennrealRKLagrangian lam) x y := by
  rw [← ofReal_realPairCurveAction_rkLagrangian hlam h]
  exact ENNReal.ofReal_le_ofReal (rkAnalyticPathAction_le_realPairCurveAction hlam h)

/-- `ENNReal.ofReal (rkAnalyticPathAction lam z z') ≤ pathAction (ennrealRKLagrangian lam) z z'`
for every $\lambda \ge 0$ and every endpoint pair `z, z'` in any real inner product space `E`. -/
theorem ofReal_rkAnalyticPathAction_le_pathAction {lam : ℝ} (hlam : 0 ≤ lam) (z z' : E × E) :
    ENNReal.ofReal (rkAnalyticPathAction lam z z') ≤
      pathAction (ennrealRKLagrangian lam) z z' :=
  le_pathAction fun _ _ h ↦ ofReal_rkAnalyticPathAction_le_pairCurveAction hlam h

end RelDispLowerBound

end VariationalLowerBound

end Papers.arxiv_2609_20008
