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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import «Papers».arxiv_2609_20008.DynamicQOT
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dynamic Generalized Gromov–Wasserstein Optimal Transport: Tractable Lagrangians

This module formalizes Section 4.2 (Lagrangian with tractable conditional velocity pair),
Appendix A.2 (barycenter optimality and planar confinement for radial interaction), and the
velocity-convexity and polar-coordinate setup of Appendix A.3 of Junda Ying, Zhiwei Zeng, Peijie
Zhou, and Lei Zhang, *Dynamic Generalized Gromov-Wasserstein Optimal Transport*
(`arXiv:2609.20008v2`), under standard Lean axioms.

## Main declarations

* `pairBarycenter`, `pairRelDisp`, `pairFromCQ_fst`, `pairFromCQ_snd`, `interactionLagrangian`,
  `cqLagrangian`, `interactionLagrangian_eq_cqLagrangian`, `convexOn_interactionLagrangian`:
  C-Q coordinate change, parallelogram decomposition, and preservation of velocity convexity.
* `realPairCurveAction_interactionLagrangian_eq`, `barycenter_kinetic_eq_add_sq_sub`,
  `barycenter_kinetic_travellingDirac`, `barycenter_kinetic_eq_iff_eq_travellingDirac`,
  `eq_travellingDirac_of_eulerLagrange_barycenter`, `hasFDerivAt_radialPotential`,
  `deriv_angularMomentumBilin_eq_zero`, `mem_span_init_deriv_of_central_not_parallel`,
  `mem_span_init_deriv_of_central`, `mem_span_endpoints_of_not_parallel`,
  `mem_span_endpoints_of_radialPotential_not_parallel`,
  `barycenter_eq_travellingDirac_of_isMin_interaction`,
  `eulerLagrange_relDisp_of_isMin_radialInteraction`,
  `barycenter_and_mem_span_of_isMin_radialInteraction`: barycenter optimality, variational
  derivation of the central-force Euler–Lagrange equation from action minimality, conservation of
  angular momentum, and planar confinement.
* `timeDerivSqInteraction`, `gradTimeDerivSqInteraction`, `convexOn_timeDerivSqInteraction`,
  `convexOn_gradTimeDerivSqInteraction`: velocity convexity of
  $|\frac{\mathrm{d}}{\mathrm{d}t}\phi(q_t)|^2$ and its inner-product gradient form.
* `rkParamA`, `rkParamK`, `polarQCurve`, `rkAuxWCurve`, `rkAnalyticW`, `rkAnalyticRadius`,
  `rkAnalyticTheta`, `pairRelAngle`, `rkAnalyticPathAction`, `gwCost_mul_le_rkAnalyticPathAction`,
  `rkAnalyticPathAction_nonneg`: analytic polar coordinates, rescaled auxiliary path $w_t$, and
  closed-form path action $\mathcal{A}_\lambda(z, z')$ (all in `Papers.«arxiv-2609.20008»`).

## Source correspondence

* Section 4.2 (`\label{sec:tractable lagrangian}`, Equations (12)–(13), Proposition 4.2
  `\label{prop:SUDO path}`, Proposition 4.3 `\label{prop:RK path}` first part and polar action) ↔
  `interactionLagrangian_eq_cqLagrangian`, `convexOn_interactionLagrangian`,
  `barycenter_kinetic_eq_iff_eq_travellingDirac`,
  `barycenter_eq_travellingDirac_of_isMin_interaction`,
  `barycenter_and_mem_span_of_isMin_radialInteraction`, `mem_span_endpoints_of_not_parallel`,
  `mem_span_endpoints_of_radialPotential_not_parallel`, `convexOn_timeDerivSqInteraction`,
  `rkAnalyticPathAction`, `gwCost_mul_le_rkAnalyticPathAction`.
* Appendix A.2–A.3 (`\label{pf:SUDO path}`, `\label{pf:RK path}`, Equations (30)–(33), (39)–(46))
  ↔ `eq_travellingDirac_of_eulerLagrange_barycenter`,
  `eulerLagrange_relDisp_of_isMin_radialInteraction`, `hasFDerivAt_radialPotential`,
  `deriv_angularMomentumBilin_eq_zero`, `deriv_rkAuxWCurve_sq_eq`,
  `deriv_rkAnalyticW_sq`, `rkAnalyticW_norm_sq_eq_rkParamA_mul_rkAnalyticRadius_sq`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2609_20008

/-! ### Section 4.2: Barycenter and Relative Displacement (C-Q) Decomposition -/

section CQDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The barycenter $c = \frac{1}{2}(x + y)$ of a particle pair $(x, y)$. -/
@[expose]
def pairBarycenter (x y : E) : E := (1 / 2 : ℝ) • (x + y)

@[grind =] theorem pairBarycenter_def (x y : E) :
    pairBarycenter x y = (1 / 2 : ℝ) • (x + y) := (rfl)

/-- The relative displacement $q = x - y$ of a particle pair $(x, y)$. -/
@[expose]
def pairRelDisp (x y : E) : E := x - y

omit [NormedSpace ℝ E] in
@[grind =] theorem pairRelDisp_def (x y : E) : pairRelDisp x y = x - y := (rfl)

/-- Reconstruction of the first particle $x = c + \frac{1}{2} q$ from $(c, q)$. -/
@[expose]
def pairFromCQ_fst (c q : E) : E := c + (1 / 2 : ℝ) • q

@[grind =] theorem pairFromCQ_fst_def (c q : E) : pairFromCQ_fst c q = c + (1 / 2 : ℝ) • q := (rfl)

/-- Reconstruction of the second particle $y = c - \frac{1}{2} q$ from $(c, q)$. -/
@[expose]
def pairFromCQ_snd (c q : E) : E := c - (1 / 2 : ℝ) • q

@[grind =] theorem pairFromCQ_snd_def (c q : E) : pairFromCQ_snd c q = c - (1 / 2 : ℝ) • q := (rfl)

@[simp] theorem pairFromCQ_fst_barycenter_relDisp (x y : E) :
    pairFromCQ_fst (pairBarycenter x y) (pairRelDisp x y) = x := by
  rw [pairFromCQ_fst_def, pairBarycenter_def, pairRelDisp_def]; module
@[simp] theorem pairFromCQ_snd_barycenter_relDisp (x y : E) :
    pairFromCQ_snd (pairBarycenter x y) (pairRelDisp x y) = y := by
  rw [pairFromCQ_snd_def, pairBarycenter_def, pairRelDisp_def]; module
@[simp] theorem pairBarycenter_pairFromCQ (c q : E) :
    pairBarycenter (pairFromCQ_fst c q) (pairFromCQ_snd c q) = c := by
  rw [pairBarycenter_def, pairFromCQ_fst_def, pairFromCQ_snd_def]; module
@[simp] theorem pairRelDisp_pairFromCQ (c q : E) :
    pairRelDisp (pairFromCQ_fst c q) (pairFromCQ_snd c q) = q := by
  rw [pairRelDisp_def, pairFromCQ_fst_def, pairFromCQ_snd_def]; module

/-- Linearity of `pairBarycenter` with respect to differences. -/
theorem pairBarycenter_sub (x₁ y₁ x₀ y₀ : E) :
    pairBarycenter x₁ y₁ - pairBarycenter x₀ y₀ = pairBarycenter (x₁ - x₀) (y₁ - y₀) := by
  rw [pairBarycenter_def, pairBarycenter_def, pairBarycenter_def]; module

omit [NormedSpace ℝ E] in
/-- Linearity of `pairRelDisp` with respect to differences. -/
theorem pairRelDisp_sub (x₁ y₁ x₀ y₀ : E) :
    pairRelDisp x₁ y₁ - pairRelDisp x₀ y₀ = pairRelDisp (x₁ - x₀) (y₁ - y₀) := by
  rw [pairRelDisp_def, pairRelDisp_def, pairRelDisp_def]; abel

/-- The two-particle interaction Lagrangian
$\frac{1}{2}\|\dot{x}\|^2 + \frac{1}{2}\|\dot{y}\|^2 + \lambda \Phi(x - y, \dot{x} - \dot{y})$. -/
@[expose]
def interactionLagrangian (Φ : E → E → ℝ) (lam : ℝ) (x y vx vy : E) : ℝ :=
  (1 / 2 : ℝ) * ‖vx‖ ^ 2 + (1 / 2 : ℝ) * ‖vy‖ ^ 2 + lam * Φ (x - y) (vx - vy)

omit [NormedSpace ℝ E] in
@[grind =] theorem interactionLagrangian_def (Φ : E → E → ℝ) (lam : ℝ) (x y vx vy : E) :
    interactionLagrangian Φ lam x y vx vy =
      (1 / 2 : ℝ) * ‖vx‖ ^ 2 + (1 / 2 : ℝ) * ‖vy‖ ^ 2 + lam * Φ (x - y) (vx - vy) := (rfl)

/-- The C-Q representation of the interaction Lagrangian
$\|\dot{c}\|^2 + \frac{1}{4}\|\dot{q}\|^2 + \lambda \Phi(q, \dot{q})$. -/
def cqLagrangian (Φ : E → E → ℝ) (lam : ℝ) (q vc vq : E) : ℝ :=
  ‖vc‖ ^ 2 + (1 / 4 : ℝ) * ‖vq‖ ^ 2 + lam * Φ q vq

omit [NormedSpace ℝ E] in
@[grind =] theorem cqLagrangian_def (Φ : E → E → ℝ) (lam : ℝ) (q vc vq : E) :
    cqLagrangian Φ lam q vc vq = ‖vc‖ ^ 2 + (1 / 4 : ℝ) * ‖vq‖ ^ 2 + lam * Φ q vq := (rfl)

private theorem convex_combination_sq_le {r s a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : (a * r + b * s) ^ 2 ≤ a * r ^ 2 + b * s ^ 2 := by
  have hdiff : a * r ^ 2 + b * s ^ 2 - (a * r + b * s) ^ 2 = a * b * (r - s) ^ 2 := by
    linear_combination (a * r ^ 2 + b * s ^ 2) * hab.symm
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (r - s))]

private theorem norm_comb_sq_le (u w : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • u + b • w‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖w‖ ^ 2 := by
  have htri : ‖a • u + b • w‖ ≤ a * ‖u‖ + b * ‖w‖ := (norm_add_le _ _).trans <| le_of_eq <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (convex_combination_sq_le ha hb hab)

/-- The squared norm $x \mapsto \|x\|^2$ is convex on `Set.univ`. -/
theorem convexOn_univ_norm_sq : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) :=
  ⟨convex_univ, fun x _ y _ _ _ ha hb hab ↦ norm_comb_sq_le x y ha hb hab⟩

/-- If $\Phi(x - y, \cdot)$ is convex and $\lambda \ge 0$, then the interaction Lagrangian is
jointly convex with respect to the velocity pair $(v_x, v_y)$. -/
theorem convexOn_interactionLagrangian {Φ : E → E → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (x y : E)
    (hΦ : ConvexOn ℝ Set.univ (Φ (x - y))) :
    ConvexOn ℝ Set.univ (fun v : E × E ↦ interactionLagrangian Φ lam x y v.1 v.2) := by
  refine ⟨convex_univ, fun u _ w _ a b ha hb hab ↦ ?_⟩
  dsimp only [interactionLagrangian, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  have h3 : Φ (x - y) ((a • u.1 + b • w.1) - (a • u.2 + b • w.2)) ≤
      a * Φ (x - y) (u.1 - u.2) + b * Φ (x - y) (w.1 - w.2) := by
    rw [show (a • u.1 + b • w.1) - (a • u.2 + b • w.2) = a • (u.1 - u.2) + b • (w.1 - w.2) by
      module]
    exact hΦ.2 trivial trivial ha hb hab
  linarith [norm_comb_sq_le u.1 w.1 ha hb hab, norm_comb_sq_le u.2 w.2 ha hb hab,
    mul_le_mul_of_nonneg_left h3 hlam]

/-- If $\Phi(q, \cdot)$ is convex and $\lambda \ge 0$, then `cqLagrangian Φ lam q` is jointly convex
in $(v_c, v_q)$. -/
theorem convexOn_cqLagrangian {Φ : E → E → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (q : E)
    (hΦ : ConvexOn ℝ Set.univ (Φ q)) :
    ConvexOn ℝ Set.univ (fun v : E × E ↦ cqLagrangian Φ lam q v.1 v.2) := by
  refine ⟨convex_univ, fun u _ w _ a b ha hb hab ↦ ?_⟩
  dsimp only [cqLagrangian, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have h3 : Φ q (a • u.2 + b • w.2) ≤ a * Φ q u.2 + b * Φ q w.2 :=
    hΦ.2 (Set.mem_univ u.2) (Set.mem_univ w.2) ha hb hab
  linarith [norm_comb_sq_le u.1 w.1 ha hb hab, norm_comb_sq_le u.2 w.2 ha hb hab,
    mul_le_mul_of_nonneg_left h3 hlam]

end CQDecomposition

section CQInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Parallelogram decomposition of the two-particle kinetic energy into barycenter and relative
displacement kinetic energies. -/
theorem kinetic_eq_barycenter_add_relDisp_sq (vx vy : E) :
    (1 / 2 : ℝ) * ‖vx‖ ^ 2 + (1 / 2 : ℝ) * ‖vy‖ ^ 2 =
      ‖pairBarycenter vx vy‖ ^ 2 + (1 / 4 : ℝ) * ‖pairRelDisp vx vy‖ ^ 2 := by
  rw [pairBarycenter_def, pairRelDisp_def, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_pow, norm_add_sq_real, norm_sub_sq_real]; ring

/-- The interaction Lagrangian in particle coordinates $(x, y, v_x, v_y)$ equals `cqLagrangian`
evaluated on $(q, v_c, v_q)$. -/
theorem interactionLagrangian_eq_cqLagrangian (Φ : E → E → ℝ) (lam : ℝ) (x y vx vy : E) :
    interactionLagrangian Φ lam x y vx vy =
      cqLagrangian Φ lam (pairRelDisp x y) (pairBarycenter vx vy) (pairRelDisp vx vy) := by
  rw [interactionLagrangian_def, cqLagrangian_def, ← kinetic_eq_barycenter_add_relDisp_sq,
    pairRelDisp_def, pairRelDisp_def]

end CQInnerProduct

/-! ### Proposition 4.2: Barycenter Optimality and Planar Confinement for Radial Interactions -/

section BarycenterAndPlanarConfinement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Time derivative of the barycenter curve $t \mapsto \frac{1}{2}(x_t + y_t)$. -/
theorem hasDerivAt_pairBarycenter {x y : ℝ → E} {t : ℝ} {vx vy : E}
    (hx : HasDerivAt x vx t) (hy : HasDerivAt y vy t) :
    HasDerivAt (fun s ↦ pairBarycenter (x s) (y s)) (pairBarycenter vx vy) t :=
  (hx.add hy).const_smul (1 / 2 : ℝ)

/-- Time derivative of the relative displacement curve $t \mapsto x_t - y_t$. -/
theorem hasDerivAt_pairRelDisp {x y : ℝ → E} {t : ℝ} {vx vy : E}
    (hx : HasDerivAt x vx t) (hy : HasDerivAt y vy t) :
    HasDerivAt (fun s ↦ pairRelDisp (x s) (y s)) (pairRelDisp vx vy) t :=
  hx.sub hy

/-- `deriv` of the barycenter curve along differentiable trajectories `x` and `y`. -/
theorem deriv_pairBarycenter {x y : ℝ → E} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t) :
    deriv (fun s ↦ pairBarycenter (x s) (y s)) t = pairBarycenter (deriv x t) (deriv y t) :=
  (hasDerivAt_pairBarycenter hx.hasDerivAt hy.hasDerivAt).deriv

/-- `deriv` of the relative displacement curve along differentiable trajectories `x` and `y`. -/
theorem deriv_pairRelDisp {x y : ℝ → E} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t) :
    deriv (fun s ↦ pairRelDisp (x s) (y s)) t = pairRelDisp (deriv x t) (deriv y t) :=
  (hasDerivAt_pairRelDisp hx.hasDerivAt hy.hasDerivAt).deriv

/-- Along any `IsTravellingPairCurve`, the barycenter and relative displacement curves are `C¹` and
satisfy the transformed endpoint conditions and derivative formulas. -/
theorem isTravellingPairCurve_barycenter_relDisp {z z' : E × E} {x y : ℝ → E}
    (h : IsTravellingPairCurve z z' x y) :
    ContDiff ℝ 1 (fun t ↦ pairBarycenter (x t) (y t)) ∧
      ContDiff ℝ 1 (fun t ↦ pairRelDisp (x t) (y t)) ∧
      pairBarycenter (x 0) (y 0) = pairBarycenter z.1 z'.1 ∧
      pairBarycenter (x 1) (y 1) = pairBarycenter z.2 z'.2 ∧
      pairRelDisp (x 0) (y 0) = pairRelDisp z.1 z'.1 ∧
      pairRelDisp (x 1) (y 1) = pairRelDisp z.2 z'.2 ∧
      (∀ t, deriv (fun s ↦ pairBarycenter (x s) (y s)) t =
        pairBarycenter (deriv x t) (deriv y t)) ∧
      (∀ t, deriv (fun s ↦ pairRelDisp (x s) (y s)) t =
        pairRelDisp (deriv x t) (deriv y t)) := by
  rcases h with ⟨hx, hy, hx0, hx1, hy0, hy1⟩
  have hx' := hx.differentiable one_ne_zero
  have hy' := hy.differentiable one_ne_zero
  exact ⟨contDiff_const.smul (hx.add hy), hx.sub hy, by rw [hx0, hy0], by rw [hx1, hy1],
    by rw [hx0, hy0], by rw [hx1, hy1],
    fun t ↦ deriv_pairBarycenter (hx' t) (hy' t), fun t ↦ deriv_pairRelDisp (hx' t) (hy' t)⟩

/-- **C-Q decomposition of the pair curve action.** For any travelling pair curve `(x, y)` and
interaction potential `Φ` integrable along the relative displacement trajectory, the pair curve
action splits into the barycenter kinetic integral and the relative-displacement action integral. -/
theorem realPairCurveAction_interactionLagrangian_eq {Φ : E → E → ℝ} {lam : ℝ}
    {z z' : E × E} {x y : ℝ → E} (h : IsTravellingPairCurve z z' x y)
    (hΦ : IntervalIntegrable
      (fun t ↦ Φ (pairRelDisp (x t) (y t))
        (deriv (fun s ↦ pairRelDisp (x s) (y s)) t)) volume 0 1) :
    realPairCurveAction (fun _ x y vx vy ↦ interactionLagrangian Φ lam x y vx vy) x y =
      (∫ t in (0 : ℝ)..1, ‖deriv (fun s ↦ pairBarycenter (x s) (y s)) t‖ ^ 2) +
        ∫ t in (0 : ℝ)..1,
          ((1 / 4 : ℝ) * ‖deriv (fun s ↦ pairRelDisp (x s) (y s)) t‖ ^ 2 +
            lam * Φ (pairRelDisp (x t) (y t))
              (deriv (fun s ↦ pairRelDisp (x s) (y s)) t)) := by
  have hcq := isTravellingPairCurve_barycenter_relDisp h
  have hint_c : IntervalIntegrable
      (fun t ↦ ‖deriv (fun s ↦ pairBarycenter (x s) (y s)) t‖ ^ 2) volume 0 1 :=
    (((hcq.1.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow
      2).intervalIntegrable 0 1
  have hint_q : IntervalIntegrable
      (fun t ↦ (1 / 4 : ℝ) * ‖deriv (fun s ↦ pairRelDisp (x s) (y s)) t‖ ^ 2 +
        lam * Φ (pairRelDisp (x t) (y t))
          (deriv (fun s ↦ pairRelDisp (x s) (y s)) t)) volume 0 1 :=
    ((continuous_const.mul (((hcq.2.1.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).norm.pow 2)).intervalIntegrable 0 1).add (hΦ.const_mul lam)
  rw [realPairCurveAction_def, ← intervalIntegral.integral_add hint_c hint_q]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [interactionLagrangian_eq_cqLagrangian, cqLagrangian_def, hcq.2.2.2.2.2.2.1 t,
    hcq.2.2.2.2.2.2.2 t, add_assoc]

/-- Exact decomposition of the barycenter kinetic integral for any `C¹` curve `c` connecting `c₀`
to `c₁`. -/
theorem barycenter_kinetic_eq_add_sq_sub {c : ℝ → E} {c₀ c₁ : E}
    (hc : ContDiff ℝ 1 c) (hc0 : c 0 = c₀) (hc1 : c 1 = c₁) :
    (∫ t in (0 : ℝ)..1, ‖deriv c t‖ ^ 2) =
      ‖c₁ - c₀‖ ^ 2 + ∫ t in (0 : ℝ)..1, ‖deriv c t - (c₁ - c₀)‖ ^ 2 := by
  linarith [kineticAction_eq_travellingDirac_add_sq_sub hc hc0 hc1]

/-- Lower bound on the barycenter kinetic integral: $\int_0^1 \|\dot{c}_t\|^2\,\mathrm{d}t \ge
\|c_1 - c_0\|^2$. -/
theorem norm_sub_sq_le_barycenter_kinetic {c : ℝ → E} {c₀ c₁ : E}
    (hc : ContDiff ℝ 1 c) (hc0 : c 0 = c₀) (hc1 : c 1 = c₁) :
    ‖c₁ - c₀‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖deriv c t‖ ^ 2 := by
  rw [barycenter_kinetic_eq_add_sq_sub hc hc0 hc1]
  linarith [intervalIntegral.integral_nonneg (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1) fun s _ ↦
    sq_nonneg ‖deriv c s - (c₁ - c₀)‖]

/-- The linear barycenter trajectory `travellingDirac c₀ c₁` attains the minimum barycenter kinetic
energy `‖c₁ - c₀‖ ^ 2`. -/
theorem barycenter_kinetic_travellingDirac (c₀ c₁ : E) :
    (∫ t in (0 : ℝ)..1, ‖deriv (travellingDirac c₀ c₁) t‖ ^ 2) = ‖c₁ - c₀‖ ^ 2 := by
  simp only [deriv_travellingDirac, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    one_mul]

/-- **Unique optimality of the linear barycenter path.** For a `C¹` curve `c : ℝ → E` with
`c 0 = c₀` and `c 1 = c₁`, the barycenter kinetic action equals the minimal value `‖c₁ - c₀‖ ^ 2`
if and only if `c t = travellingDirac c₀ c₁ t = (1 - t) • c₀ + t • c₁` for all `t ∈ [0, 1]`. -/
theorem barycenter_kinetic_eq_iff_eq_travellingDirac {c : ℝ → E} {c₀ c₁ : E}
    (hc : ContDiff ℝ 1 c) (hc0 : c 0 = c₀) (hc1 : c 1 = c₁) :
    (∫ t in (0 : ℝ)..1, ‖deriv c t‖ ^ 2) = ‖c₁ - c₀‖ ^ 2 ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, c t = travellingDirac c₀ c₁ t := by
  have hderiv_cont : Continuous (deriv c) :=
    (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [barycenter_kinetic_eq_add_sq_sub hc hc0 hc1, add_eq_left]
  constructor
  · intro hint t ht
    have hae := ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl) <|
      (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
        (ae_of_all _ fun _ ↦ sq_nonneg _)
        (((hderiv_cont.sub continuous_const).norm.pow 2).intervalIntegrable 0 1)).mp hint
    set v := c t - travellingDirac c₀ c₁ t
    have hae_inner : (fun s ↦ ⟪deriv c s - (c₁ - c₀), v⟫) =ᵐ[volume.restrict (Ioc 0 t)] 0 := by
      filter_upwards [hae] with s hs
      change ‖deriv c s - (c₁ - c₀)‖ ^ 2 = 0 at hs
      change ⟪deriv c s - (c₁ - c₀), v⟫ = 0
      rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hs), inner_zero_left]
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun u ↦ ⟪c u - travellingDirac c₀ c₁ u, v⟫)
        ⟪deriv c s - (c₁ - c₀), v⟫ s := fun s _ ↦ by
      simpa using ((hc.differentiable one_ne_zero s).hasDerivAt.sub
        (hasDerivAt_travellingDirac c₀ c₁ s)).inner ℝ (hasDerivAt_const s v)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((hderiv_cont.sub continuous_const).inner continuous_const).intervalIntegrable 0 t)
    rw [intervalIntegral.integral_of_le ht.1, integral_eq_zero_of_ae hae_inner, hc0,
      travellingDirac_zero, sub_self, inner_zero_left, sub_zero] at hFTC
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hFTC.symm)
  · intro heq
    have hderiv_Ioo : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ‖deriv c s - (c₁ - c₀)‖ ^ 2 = 0 := fun s hs ↦ by
      have hnhds : c =ᶠ[𝓝 s] travellingDirac c₀ c₁ := Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Ioo 0 1, Ioo_mem_nhds hs.1 hs.2, fun u hu ↦ heq u (Set.Ioo_subset_Icc_self hu)⟩
      rw [hnhds.deriv_eq, deriv_travellingDirac, sub_self, norm_zero, sq, mul_zero]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_eq_zero_of_forall_eq_zero hderiv_Ioo]

/-- **Euler–Lagrange characterization of the optimal barycenter trajectory.** Any `C²` curve
`c : ℝ → E` solving `2 • deriv (deriv c) t = 0` on `[0, 1]` with `c 0 = c₀` and `c 1 = c₁` equals
`travellingDirac c₀ c₁` on `[0, 1]`. -/
theorem eq_travellingDirac_of_eulerLagrange_barycenter {c : ℝ → E} {c₀ c₁ : E}
    (hc : ContDiff ℝ 2 c) (hc0 : c 0 = c₀) (hc1 : c 1 = c₁)
    (hEL : ∀ t ∈ Set.Icc (0 : ℝ) 1, (2 : ℝ) • deriv (deriv c) t = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, c t = travellingDirac c₀ c₁ t := by
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := rfl
  have hc1' : ContDiff ℝ 1 (deriv c) := (contDiff_succ_iff_deriv.mp (h2 ▸ hc)).2.2
  have hc_diff : Differentiable ℝ c := hc.differentiable (by decide)
  have hdc_diff : Differentiable ℝ (deriv c) := hc1'.differentiable one_ne_zero
  have hderiv_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv c t = deriv c 0 := fun t ht ↦ by
    set v := deriv c t - deriv c 0
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun u ↦ ⟪deriv c u, v⟫) 0 s := fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs
      have h0 : deriv (deriv c) s = 0 :=
        (smul_eq_zero.mp (hEL s ⟨hs.1, hs.2.trans ht.2⟩)).resolve_left two_ne_zero
      simpa [h0] using (hdc_diff s).hasDerivAt.inner ℝ (hasDerivAt_const s v)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_zero, ← inner_sub_left] at hFTC
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hFTC.symm)
  have h_aff : ∀ t ∈ Set.Icc (0 : ℝ) 1, c t = c₀ + t • deriv c 0 := fun t ht ↦ by
    set v := c t - (c₀ + t • deriv c 0)
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u ↦ ⟪c u, v⟫) ⟪deriv c 0, v⟫ s := fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs
      simpa [hderiv_const s ⟨hs.1, hs.2.trans ht.2⟩] using
        (hc_diff s).hasDerivAt.inner ℝ (hasDerivAt_const s v)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
    rw [intervalIntegral.integral_const, sub_zero, hc0, smul_eq_mul] at hFTC
    have hv0 : ⟪c t - (c₀ + t • deriv c 0), v⟫ = 0 := by
      rw [inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real]; linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hv0)
  have hdc0 : deriv c 0 = c₁ - c₀ := by
    have h1 := h_aff 1 ⟨zero_le_one, le_rfl⟩
    rw [hc1, one_smul] at h1; rw [h1, add_sub_cancel_left]
  exact fun t ht ↦ by rw [h_aff t ht, hdc0, travellingDirac_eq_add_smul_sub]

/-- The radial gradient vector $\psi'(\|q\|)\frac{q}{\|q\|}$ of a radial potential $q \mapsto
\psi(\|q\|)$. -/
def radialGrad (ψ : ℝ → ℝ) (q : E) : E := deriv ψ ‖q‖ • (‖q‖⁻¹ • q)

@[grind =] theorem radialGrad_def (ψ : ℝ → ℝ) (q : E) :
    radialGrad ψ q = deriv ψ ‖q‖ • (‖q‖⁻¹ • q) := (rfl)

/-- The radial gradient `radialGrad ψ q` always lies in `Submodule.span ℝ {q}`. -/
theorem radialGrad_mem_span (ψ : ℝ → ℝ) (q : E) :
    radialGrad ψ q ∈ Submodule.span ℝ ({q} : Set E) := by
  rw [radialGrad_def, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton q))

/-- Fréchet derivative of the norm $x \mapsto \|x\|$ at $q \neq 0$ in a real inner product space. -/
theorem hasFDerivAt_norm_of_ne_zero {q : E} (hq : q ≠ 0) :
    HasFDerivAt (fun x : E ↦ ‖x‖) (‖q‖⁻¹ • innerSL ℝ q) q := by
  have hsq : HasFDerivAt (fun x : E ↦ ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ q) q := by
    have h_inner : HasFDerivAt (fun x : E ↦ ⟪x, x⟫) (innerSL ℝ q + innerSL ℝ q) q :=
      ((hasFDerivAt_id q).inner ℝ (hasFDerivAt_id q)).congr_fderiv
        (by ext v; simp [real_inner_comm])
    rwa [show (fun x : E ↦ ‖x‖ ^ 2) = fun x : E ↦ ⟪x, x⟫ from
      funext fun x ↦ (real_inner_self_eq_norm_sq x).symm, two_smul]
  have hcomp := (Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq))).comp_hasFDerivAt
    q hsq
  rw [show (Real.sqrt ∘ fun x : E ↦ ‖x‖ ^ 2) = fun x : E ↦ ‖x‖ from
    funext fun x ↦ Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (norm_nonneg q)] at hcomp
  exact hcomp.congr_fderiv (by
    ext v; simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]; ring)

/-- **Radial potential gradient formula.** For a radial potential $q \mapsto \psi(\|q\|)$
differentiable at $\|q\|$ with $q \neq 0$, the Fréchet derivative is inner product with
`radialGrad ψ q = deriv ψ ‖q‖ • (‖q‖⁻¹ • q)`. -/
theorem hasFDerivAt_radialPotential {ψ : ℝ → ℝ} {q : E} (hq : q ≠ 0)
    (hψ : DifferentiableAt ℝ ψ ‖q‖) :
    HasFDerivAt (fun x : E ↦ ψ ‖x‖) (innerSL ℝ (radialGrad ψ q)) q := by
  refine (hψ.hasDerivAt.comp_hasFDerivAt q (hasFDerivAt_norm_of_ne_zero hq)).congr_fderiv ?_
  ext v; simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, radialGrad_def,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul]

/-- The skew-symmetric angular-momentum bilinear form
$L_t(u, v) = \langle q_t, u\rangle\langle \dot{q}_t, v\rangle
- \langle \dot{q}_t, u\rangle\langle q_t, v\rangle$ associated to a relative displacement curve
$q : \mathbb{R} \to E$. -/
def angularMomentumBilin (q : ℝ → E) (t : ℝ) (u v : E) : ℝ :=
  ⟪q t, u⟫ * ⟪deriv q t, v⟫ - ⟪deriv q t, u⟫ * ⟪q t, v⟫

@[grind =] theorem angularMomentumBilin_def (q : ℝ → E) (t : ℝ) (u v : E) :
    angularMomentumBilin q t u v =
      ⟪q t, u⟫ * ⟪deriv q t, v⟫ - ⟪deriv q t, u⟫ * ⟪q t, v⟫ := (rfl)

/-- **Conservation of angular momentum under a central force.** Whenever the relative displacement
satisfies the central-force equation $\frac{1}{2}\ddot{q}_t = \alpha(t) q_t$, the time derivative
of `angularMomentumBilin q t u v` vanishes identically. -/
theorem deriv_angularMomentumBilin_eq_zero {q : ℝ → E} {α : ℝ → ℝ} {t : ℝ}
    (hq1 : DifferentiableAt ℝ q t) (hq2 : DifferentiableAt ℝ (deriv q) t)
    (hcentral : (1 / 2 : ℝ) • deriv (deriv q) t = α t • q t) (u v : E) :
    deriv (fun s ↦ angularMomentumBilin q s u v) t = 0 := by
  have h1 : HasDerivAt (fun s ↦ ⟪q s, u⟫) ⟪deriv q t, u⟫ t := by
    simpa using hq1.hasDerivAt.inner ℝ (hasDerivAt_const t u)
  have h2 : HasDerivAt (fun s ↦ ⟪deriv q s, v⟫) ⟪deriv (deriv q) t, v⟫ t := by
    simpa using hq2.hasDerivAt.inner ℝ (hasDerivAt_const t v)
  have h3 : HasDerivAt (fun s ↦ ⟪deriv q s, u⟫) ⟪deriv (deriv q) t, u⟫ t := by
    simpa using hq2.hasDerivAt.inner ℝ (hasDerivAt_const t u)
  have h4 : HasDerivAt (fun s ↦ ⟪q s, v⟫) ⟪deriv q t, v⟫ t := by
    simpa using hq1.hasDerivAt.inner ℝ (hasDerivAt_const t v)
  have hddq : deriv (deriv q) t = (2 * α t) • q t := by
    calc deriv (deriv q) t = (2 : ℝ) • ((1 / 2 : ℝ) • deriv (deriv q) t) := by
          rw [smul_smul]; norm_num
      _ = (2 * α t) • q t := by rw [hcentral, smul_smul]
  have hd : HasDerivAt (fun s ↦ angularMomentumBilin q s u v)
      (⟪deriv q t, u⟫ * ⟪deriv q t, v⟫ + ⟪q t, u⟫ * ⟪deriv (deriv q) t, v⟫ -
        (⟪deriv (deriv q) t, u⟫ * ⟪q t, v⟫ + ⟪deriv q t, u⟫ * ⟪deriv q t, v⟫)) t :=
    (h1.mul h2).sub (h3.mul h4)
  rw [hd.deriv, hddq, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]; ring

/-- If a curve $q : \mathbb{R} \to E$ satisfies $q_1 \in \mathrm{span}\{q_0, \dot{q}_0\}$ and
$q_0 \nparallel q_1$ ($q_1 \notin \mathrm{span}\{q_0\}$), then the initial velocity plane
$\mathrm{span}\{q_0, \dot{q}_0\}$ equals the endpoint plane $\mathrm{span}\{q_0, q_1\}$. -/
theorem span_init_deriv_eq_span_endpoints {q : ℝ → E}
    (hq1_mem : q 1 ∈ Submodule.span ℝ ({q 0, deriv q 0} : Set E))
    (hnot_par : q 1 ∉ Submodule.span ℝ ({q 0} : Set E)) :
    Submodule.span ℝ ({q 0, deriv q 0} : Set E) = Submodule.span ℝ ({q 0, q 1} : Set E) := by
  rcases Submodule.mem_span_pair.mp hq1_mem with ⟨a, b, hab⟩
  have hb : b ≠ 0 := by
    rintro rfl; apply hnot_par; rw [← hab, zero_smul, add_zero]
    exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton (q 0)))
  have hderiv_mem : deriv q 0 ∈ Submodule.span ℝ ({q 0, q 1} : Set E) := by
    have h_eq : deriv q 0 = (- (b⁻¹ * a)) • q 0 + b⁻¹ • q 1 := by
      rw [← hab, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul]; module
    rw [h_eq]; exact Submodule.mem_span_pair.mpr ⟨-(b⁻¹ * a), b⁻¹, rfl⟩
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro x (rfl | rfl)
  · exact Submodule.subset_span (Set.mem_insert (q 0) {q 1})
  · exact hderiv_mem
  · exact Submodule.subset_span (Set.mem_insert (q 0) {deriv q 0})
  · exact hq1_mem

private theorem angularMomentumBilin_const_of_central {q : ℝ → E} {α : ℝ → ℝ}
    (hq : ContDiff ℝ 2 q)
    (hcentral : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) • deriv (deriv q) t = α t • q t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (u v : E) :
    angularMomentumBilin q t u v = angularMomentumBilin q 0 u v := by
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := rfl
  have hq1' : ContDiff ℝ 1 (deriv q) := (contDiff_succ_iff_deriv.mp (h2 ▸ hq)).2.2
  have hL_c1 : ContDiff ℝ 1 (fun s ↦ angularMomentumBilin q s u v) :=
    ((hq.of_le (by decide)).inner ℝ contDiff_const |>.mul (hq1'.inner ℝ contDiff_const)).sub
      ((hq1'.inner ℝ contDiff_const).mul ((hq.of_le (by decide)).inner ℝ contDiff_const))
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ angularMomentumBilin q r u v) 0 s := fun s hs ↦ by
    rw [Set.uIcc_of_le ht.1] at hs
    have h0 := deriv_angularMomentumBilin_eq_zero (hq.differentiable (by decide) s)
      (hq1'.differentiable one_ne_zero s) (hcentral s ⟨hs.1, hs.2.trans ht.2⟩) u v
    exact h0 ▸ (hL_c1.differentiable one_ne_zero s).hasDerivAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by simp)
  rw [intervalIntegral.integral_zero] at hFTC; linarith

/-- **Angular-momentum planar confinement without a boundedness hypothesis on `α`.** If a `C²` curve
$q : \mathbb{R} \to E$ satisfies $\frac{1}{2}\ddot{q}_t = \alpha(t) q_t$ on $[0, 1]$ with
$q_0 \neq 0$ and $\dot{q}_0 \notin \mathrm{span}\{q_0\}$, then $q_t \in \mathrm{span}\{q_0,
\dot{q}_0\}$ for all $t \in [0, 1]$. -/
theorem mem_span_init_deriv_of_central_not_parallel {q : ℝ → E} {α : ℝ → ℝ}
    (hq : ContDiff ℝ 2 q)
    (hcentral : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) • deriv (deriv q) t = α t • q t)
    (hq0 : q 0 ≠ 0) (hd0 : deriv q 0 ∉ Submodule.span ℝ ({q 0} : Set E)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, q t ∈ Submodule.span ℝ ({q 0, deriv q 0} : Set E) := by
  set w₁ := q 0; set w₂ := deriv q 0; set K := Submodule.span ℝ ({w₁, w₂} : Set E)
  have hfd : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  have hcs : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  have hproj : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  have hL0_pos : 0 < angularMomentumBilin q 0 w₁ w₂ := by
    let v : E := ‖w₁‖ ^ 2 • w₂ - ⟪w₁, w₂⟫ • w₁
    have hv : v ≠ 0 := by
      intro hv0; apply hd0
      have hsub : ‖w₁‖ ^ 2 • w₂ = ⟪w₁, w₂⟫ • w₁ := sub_eq_zero.mp hv0
      have hnorm : ‖w₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq0)
      have hw2 : w₂ = (⟪w₁, w₂⟫ / ‖w₁‖ ^ 2) • w₁ := by
        calc w₂ = ((‖w₁‖ ^ 2)⁻¹ * ‖w₁‖ ^ 2) • w₂ := by rw [inv_mul_cancel₀ hnorm, one_smul]
          _ = (‖w₁‖ ^ 2)⁻¹ • (⟪w₁, w₂⟫ • w₁) := by rw [← smul_smul, hsub]
          _ = (⟪w₁, w₂⟫ / ‖w₁‖ ^ 2) • w₁ := by rw [smul_smul, div_eq_inv_mul, mul_comm]
      change w₂ ∈ Submodule.span ℝ ({w₁} : Set E); rw [hw2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton w₁))
    have hcalc : ‖v‖ ^ 2 = ‖w₁‖ ^ 2 * angularMomentumBilin q 0 w₁ w₂ := by
      dsimp only [v]
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, angularMomentumBilin_def,
        real_inner_comm w₂ w₁]
      simp only [mul_pow, sq_abs]
      rw [real_inner_self_eq_norm_sq w₁, real_inner_self_eq_norm_sq w₂, real_inner_comm w₁ w₂]
      ring
    exact (mul_pos_iff_of_pos_left (sq_pos_of_pos (norm_pos_iff.mpr hq0))).mp
      (hcalc ▸ sq_pos_of_pos (norm_pos_iff.mpr hv))
  intro t ht
  rw [← Submodule.orthogonal_orthogonal (K := K)]
  intro u hu
  have hu1 : ⟪w₁, u⟫ = 0 := hu w₁ (Submodule.subset_span (Set.mem_insert w₁ {w₂}))
  have hu2 : ⟪w₂, u⟫ = 0 := hu w₂ (Submodule.subset_span (Set.mem_insert_of_mem w₁ rfl))
  have hLu1 : angularMomentumBilin q t u w₁ = 0 := by
    rw [angularMomentumBilin_const_of_central hq hcentral ht, angularMomentumBilin_def,
      show ⟪q 0, u⟫ = 0 from hu1, show ⟪deriv q 0, u⟫ = 0 from hu2]; ring
  have hLu2 : angularMomentumBilin q t u w₂ = 0 := by
    rw [angularMomentumBilin_const_of_central hq hcentral ht, angularMomentumBilin_def,
      show ⟪q 0, u⟫ = 0 from hu1, show ⟪deriv q 0, u⟫ = 0 from hu2]; ring
  have hid : ⟪q t, u⟫ * angularMomentumBilin q t w₁ w₂ -
      ⟪q t, w₁⟫ * angularMomentumBilin q t u w₂ +
      ⟪q t, w₂⟫ * angularMomentumBilin q t u w₁ = 0 := by
    simp only [angularMomentumBilin_def]; ring
  rw [hLu1, hLu2, angularMomentumBilin_const_of_central hq hcentral ht] at hid
  have hqu : ⟪q t, u⟫ = 0 :=
    (mul_eq_zero.mp (by linarith : ⟪q t, u⟫ * angularMomentumBilin q 0 w₁ w₂ = 0)).resolve_right
      hL0_pos.ne'
  rwa [real_inner_comm]

/-- **General Grönwall planar confinement.** Any `C²` curve $q : \mathbb{R} \to E$ solving
$\frac{1}{2}\ddot{q}_t = \alpha(t) q_t$ on $[0, 1]$ with bounded coefficient $|\alpha(t)| \le M$
satisfies $q_t \in \mathrm{span}\{q_0, \dot{q}_0\}$ for all $t \in [0, 1]$, without assuming
$q_0 \neq 0$ or $\dot{q}_0 \notin \mathrm{span}\{q_0\}$. -/
theorem mem_span_init_deriv_of_central {q : ℝ → E} {α : ℝ → ℝ}
    (hq : ContDiff ℝ 2 q)
    (hcentral : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) • deriv (deriv q) t = α t • q t)
    (hα : ∃ M, ∀ t ∈ Set.Icc (0 : ℝ) 1, |α t| ≤ M) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, q t ∈ Submodule.span ℝ ({q 0, deriv q 0} : Set E) := by
  set K := Submodule.span ℝ ({q 0, deriv q 0} : Set E)
  have hfd : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  have hcs : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  have hproj : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  rcases hα with ⟨M, hM⟩
  have hM0 : 0 ≤ M := (abs_nonneg (α 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  set C : ℝ := 1 + 2 * M
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := rfl
  have hq1' : ContDiff ℝ 1 (deriv q) := (contDiff_succ_iff_deriv.mp (h2 ▸ hq)).2.2
  have hq_diff : Differentiable ℝ q := hq.differentiable (by decide)
  have hdq_diff : Differentiable ℝ (deriv q) := hq1'.differentiable one_ne_zero
  intro t ht
  rw [← Submodule.orthogonal_orthogonal (K := K)]
  intro u hu
  have hu0 : ⟪q 0, u⟫ = 0 := hu (q 0) (Submodule.subset_span (Set.mem_insert (q 0) {deriv q 0}))
  have hud : ⟪deriv q 0, u⟫ = 0 :=
    hu (deriv q 0) (Submodule.subset_span (Set.mem_insert_of_mem (q 0) rfl))
  let y : ℝ → ℝ := fun s ↦ ⟪q s, u⟫
  let φ : ℝ → ℝ := fun s ↦ y s ^ 2 + deriv y s ^ 2
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (-C * s) * φ s
  have hy_hd : ∀ s, HasDerivAt y ⟪deriv q s, u⟫ s := fun s ↦ by
    simpa using (hq_diff s).hasDerivAt.inner ℝ (hasDerivAt_const s u)
  have hdy_eq : ∀ s, deriv y s = ⟪deriv q s, u⟫ := fun s ↦ (hy_hd s).deriv
  have hdy_hd : ∀ s, HasDerivAt (deriv y) ⟪deriv (deriv q) s, u⟫ s := fun s ↦ by
    rw [show deriv y = fun r ↦ ⟪deriv q r, u⟫ from funext hdy_eq]
    simpa using (hdq_diff s).hasDerivAt.inner ℝ (hasDerivAt_const s u)
  have hφ_hd : ∀ s, HasDerivAt φ (2 * y s * deriv y s +
      2 * deriv y s * ⟪deriv (deriv q) s, u⟫) s := fun s ↦
    ((((hy_hd s).congr_deriv (hdy_eq s).symm).pow 2).congr_deriv (by ring)).add
      (((hdy_hd s).pow 2).congr_deriv (by ring))
  have hψ_hd : ∀ s, HasDerivAt ψ (Real.exp (-C * s) *
      ((2 * y s * deriv y s + 2 * deriv y s * ⟪deriv (deriv q) s, u⟫) - C * φ s)) s := fun s ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (-C * r)) (Real.exp (-C * s) * (-C)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-C)).exp
    exact (hexp.mul (hφ_hd s)).congr_deriv (by ring)
  have hψ_anti : AntitoneOn ψ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s _ ↦ (hψ_hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hψ_hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hs_icc := Set.Ioo_subset_Icc_self hs
    rw [(hψ_hd s).deriv]
    have hddq : deriv (deriv q) s = (2 * α s) • q s := by
      calc deriv (deriv q) s = (2 : ℝ) • ((1 / 2 : ℝ) • deriv (deriv q) s) := by
            rw [smul_smul]; norm_num
        _ = (2 * α s) • q s := by rw [hcentral s hs_icc, smul_smul]
    have hinner : ⟪deriv (deriv q) s, u⟫ = 2 * α s * y s := by
      rw [hddq, inner_smul_left]; simp [y]
    have hbd : |1 + 2 * α s| ≤ C := by
      have ha := abs_le.mp (hM s hs_icc); rw [abs_le]; constructor <;> linarith
    have h2yz : 2 * (1 + 2 * α s) * y s * deriv y s ≤ C * (y s ^ 2 + deriv y s ^ 2) := by
      have h1 : (1 + 2 * α s) * (y s * deriv y s) ≤ C * |y s * deriv y s| :=
        (le_abs_self _).trans <| by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
      have h2' : 2 * |y s * deriv y s| ≤ y s ^ 2 + deriv y s ^ 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|y s| - |deriv y s|), sq_abs (y s), sq_abs (deriv y s)]
      have hC0 : 0 ≤ C := by linarith
      nlinarith
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    rw [hinner]; dsimp only [φ]; linarith
  have hψ0 : ψ 0 = 0 := by simp [ψ, φ, show y 0 = 0 from hu0, hdy_eq 0, hud]
  have hφt : φ t ≤ 0 := nonpos_of_mul_nonpos_right (hψ0 ▸ hψ_anti ⟨le_rfl, zero_le_one⟩ ht ht.1)
    (Real.exp_pos _)
  have hyt : y t = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (deriv y t)]) (sq_nonneg _))
  simpa [y, real_inner_comm] using hyt

/-- **Planar confinement of relative displacement between non-parallel endpoints.** Any `C²`
trajectory solving $\frac{1}{2}\ddot{q}_t = \alpha(t) q_t$ on $[0, 1]$ with bounded coefficient
$|\alpha(t)| \le M$ and non-parallel endpoints $q_1 \notin \mathrm{span}\{q_0\}$ stays in
$\mathrm{span}\{q_0, q_1\}$ for all $t \in [0, 1]$. -/
theorem mem_span_endpoints_of_not_parallel {q : ℝ → E} {α : ℝ → ℝ}
    (hq : ContDiff ℝ 2 q)
    (hcentral : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) • deriv (deriv q) t = α t • q t)
    (hα : ∃ M, ∀ t ∈ Set.Icc (0 : ℝ) 1, |α t| ≤ M)
    (hnot_par : q 1 ∉ Submodule.span ℝ ({q 0} : Set E)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, q t ∈ Submodule.span ℝ ({q 0, q 1} : Set E) := by
  have hplane := mem_span_init_deriv_of_central hq hcentral hα
  have hspan := span_init_deriv_eq_span_endpoints (hplane 1 ⟨zero_le_one, le_rfl⟩) hnot_par
  exact fun t ht ↦ hspan ▸ hplane t ht

/-- **Planar confinement for radial interaction potentials.** Let $\psi : \mathbb{R} \to \mathbb{R}$
be a radial potential with $\psi'$ continuous on $\|q([0, 1])\|$. Any `C²` nonvanishing curve
solving $\frac{1}{2}\ddot{q}_t = \lambda \nabla\psi(\|q_t\|)$ on $[0, 1]$ with
$q_1 \notin \mathrm{span}\{q_0\}$ stays in $\mathrm{span}\{q_0, q_1\}$ for all $t \in [0, 1]$. -/
theorem mem_span_endpoints_of_radialPotential_not_parallel {q : ℝ → E} {ψ : ℝ → ℝ} (lam : ℝ)
    (hq : ContDiff ℝ 2 q)
    (hψ' : ContinuousOn (deriv ψ) ((fun x : E ↦ ‖x‖) '' (q '' Set.Icc (0 : ℝ) 1)))
    (hq_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, q t ≠ 0)
    (hEL : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) • deriv (deriv q) t = lam • radialGrad ψ (q t))
    (hnot_par : q 1 ∉ Submodule.span ℝ ({q 0} : Set E)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, q t ∈ Submodule.span ℝ ({q 0, q 1} : Set E) := by
  let α : ℝ → ℝ := fun t ↦ lam * deriv ψ ‖q t‖ * ‖q t‖⁻¹
  have hcentral : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) • deriv (deriv q) t = α t • q t := by
    intro t ht
    rw [hEL t ht, radialGrad_def, smul_smul, smul_smul]
  have hcont_α : ContinuousOn (fun t ↦ |α t|) (Set.Icc (0 : ℝ) 1) := by
    have hnorm : ContinuousOn (fun t ↦ ‖q t‖) (Set.Icc 0 1) :=
      (hq.continuous.norm).continuousOn
    have hψ_comp : ContinuousOn (fun t ↦ deriv ψ ‖q t‖) (Set.Icc 0 1) :=
      hψ'.comp hnorm fun t ht ↦ ⟨q t, ⟨t, ht, rfl⟩, rfl⟩
    have hinv : ContinuousOn (fun t ↦ ‖q t‖⁻¹) (Set.Icc 0 1) :=
      hnorm.inv₀ fun t ht ↦ norm_ne_zero_iff.mpr (hq_ne t ht)
    exact ((continuousOn_const.mul hψ_comp).mul hinv).abs
  rcases isCompact_Icc.bddAbove_image hcont_α with ⟨M, hM⟩
  exact mem_span_endpoints_of_not_parallel hq hcentral
    ⟨M, fun t ht ↦ hM ⟨t, ht, rfl⟩⟩ hnot_par

/-- **Unique optimality of the linear barycenter trajectory under an interaction Lagrangian.**
For any `C¹` travelling pair `(x, y)` minimizing the two-particle interaction action over all
travelling pairs with fixed endpoints `(z, z')`, the barycenter trajectory coincides with
`travellingDirac (pairBarycenter z.1 z'.1) (pairBarycenter z.2 z'.2)` on `[0, 1]`. -/
theorem barycenter_eq_travellingDirac_of_isMin_interaction {Φ : E → E → ℝ} {lam : ℝ}
    {z z' : E × E} {x y : ℝ → E} (h : IsTravellingPairCurve z z' x y)
    (hΦ : IntervalIntegrable
      (fun t ↦ Φ (pairRelDisp (x t) (y t))
        (deriv (fun s ↦ pairRelDisp (x s) (y s)) t)) volume 0 1)
    (hmin : ∀ x' y', IsTravellingPairCurve z z' x' y' →
      realPairCurveAction (fun _ x y vx vy ↦ interactionLagrangian Φ lam x y vx vy) x y ≤
        realPairCurveAction (fun _ x y vx vy ↦ interactionLagrangian Φ lam x y vx vy) x' y') :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      pairBarycenter (x t) (y t) =
        travellingDirac (pairBarycenter z.1 z'.1) (pairBarycenter z.2 z'.2) t := by
  have hcq := isTravellingPairCurve_barycenter_relDisp h
  let c₀ : E := pairBarycenter z.1 z'.1
  let c₁ : E := pairBarycenter z.2 z'.2
  let x' : ℝ → E := fun t ↦ pairFromCQ_fst (travellingDirac c₀ c₁ t) (pairRelDisp (x t) (y t))
  let y' : ℝ → E := fun t ↦ pairFromCQ_snd (travellingDirac c₀ c₁ t) (pairRelDisp (x t) (y t))
  have h' : IsTravellingPairCurve z z' x' y' :=
    ⟨(contDiff_travellingDirac c₀ c₁).add (contDiff_const.smul hcq.2.1),
      (contDiff_travellingDirac c₀ c₁).sub (contDiff_const.smul hcq.2.1),
      by simp [x', c₀, hcq.2.2.2.2.1], by simp [x', c₁, hcq.2.2.2.2.2.1],
      by simp [y', c₀, hcq.2.2.2.2.1], by simp [y', c₁, hcq.2.2.2.2.2.1]⟩
  have hbar' : (fun t ↦ pairBarycenter (x' t) (y' t)) = travellingDirac c₀ c₁ :=
    funext fun _ ↦ pairBarycenter_pairFromCQ _ _
  have hrel_pt : ∀ t, pairRelDisp (x' t) (y' t) = pairRelDisp (x t) (y t) :=
    fun _ ↦ pairRelDisp_pairFromCQ _ _
  have hΦ' : IntervalIntegrable (fun t ↦ Φ (pairRelDisp (x' t) (y' t))
      (deriv (fun s ↦ pairRelDisp (x' s) (y' s)) t)) volume 0 1 := by
    simpa only [hrel_pt, show (fun t ↦ pairRelDisp (x' t) (y' t)) =
      fun t ↦ pairRelDisp (x t) (y t) from funext hrel_pt] using hΦ
  have hact := realPairCurveAction_interactionLagrangian_eq (lam := lam) h hΦ
  have hact' := realPairCurveAction_interactionLagrangian_eq (lam := lam) h' hΦ'
  simp only [hbar', hrel_pt, barycenter_kinetic_travellingDirac] at hact'
  have hbar_le :
      (∫ t in (0 : ℝ)..1, ‖deriv (fun s ↦ pairBarycenter (x s) (y s)) t‖ ^ 2) ≤ ‖c₁ - c₀‖ ^ 2 :=
    by linarith [hmin x' y' h']
  exact (barycenter_kinetic_eq_iff_eq_travellingDirac hcq.1 hcq.2.2.1 hcq.2.2.2.1).mp
    (le_antisymm hbar_le (norm_sub_sq_le_barycenter_kinetic hcq.1 hcq.2.2.1 hcq.2.2.2.1))

private lemma contDiff_posSq_var : ContDiff ℝ 1 (fun x : ℝ ↦ (max 0 x) ^ 2) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (max 0 y) ^ 2) (2 * max 0 x) x := fun x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [max_eq_left hx.le, mul_zero]
      exact (hasDerivAt_const x 0).congr_of_eventuallyEq <|
        Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ by simp [max_eq_left hy.le]
    · rw [max_self, mul_zero]
      have hl : HasDerivWithinAt (fun y : ℝ ↦ (max 0 y) ^ 2) 0 (Set.Iic (0 : ℝ)) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Set.Iic (0 : ℝ)) (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ by
            simp [max_eq_left (Set.mem_Iic.mp hy)]) (by simp)
      have hr : HasDerivWithinAt (fun y : ℝ ↦ (max 0 y) ^ 2) 0 (Set.Ici (0 : ℝ)) 0 :=
        (((hasDerivWithinAt_id (0 : ℝ) (Set.Ici (0 : ℝ))).pow 2).congr_deriv
          (by simp)).congr_of_eventuallyEq (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦
            by simp [max_eq_right (Set.mem_Ici.mp hy)]) (by simp)
      exact hasDerivWithinAt_univ.mp ((Set.Iic_union_Ici (a := (0 : ℝ))) ▸ hl.union hr)
    · rw [max_eq_right hx.le]
      exact (((hasDerivAt_id x).pow 2).congr_deriv (by simp)).congr_of_eventuallyEq <|
        Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by simp [max_eq_right hy.le]
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
  rw [show deriv (fun y : ℝ ↦ (max 0 y) ^ 2) = fun x ↦ 2 * max 0 x from
    funext fun x ↦ (hd x).deriv]
  fun_prop

private lemma continuousOn_deriv_of_contDiffAt_pos {ψ : ℝ → ℝ}
    (hψ : ∀ r > 0, ContDiffAt ℝ 1 ψ r) : ContinuousOn (deriv ψ) (Set.Ioi 0) := fun r hr ↦
  ((show deriv ψ = fun s ↦ fderiv ℝ ψ s 1 from funext fun _ ↦ rfl) ▸
    ((hψ r hr).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt

private lemma continuousOn_radialGrad_comp {α : Type*} [TopologicalSpace α] {ψ : ℝ → ℝ}
    (hψ : ∀ r > 0, ContDiffAt ℝ 1 ψ r) {f : α → E} {s : Set α}
    (hf : ContinuousOn f s) (hne : ∀ p ∈ s, f p ≠ 0) :
    ContinuousOn (fun p ↦ radialGrad ψ (f p)) s :=
  ((continuousOn_deriv_of_contDiffAt_pos hψ).comp hf.norm fun p hp ↦
    norm_pos_iff.mpr (hne p hp)).smul ((hf.norm.inv₀ fun p hp ↦
    norm_ne_zero_iff.mpr (hne p hp)).smul hf)

private lemma firstVariation_radialInteraction {ψ : ℝ → ℝ} (lam : ℝ) {z z' : E × E}
    {x y : ℝ → E} (htrav : IsTravellingPairCurve z z' x y)
    (hψ : ∀ r > 0, ContDiffAt ℝ 1 ψ r)
    (hq_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, pairRelDisp (x t) (y t) ≠ 0)
    (hmin : ∀ x' y', IsTravellingPairCurve z z' x' y' →
      realPairCurveAction
          (fun _ x y vx vy ↦ interactionLagrangian (fun q _ ↦ ψ ‖q‖) lam x y vx vy) x y ≤
        realPairCurveAction
          (fun _ x y vx vy ↦ interactionLagrangian (fun q _ ↦ ψ ‖q‖) lam x y vx vy) x' y')
    {η : ℝ → E} (hη : ContDiff ℝ 1 η) (hη0 : η 0 = 0) (hη1 : η 1 = 0) :
    (∫ t in (0 : ℝ)..1,
        ⟪(1 / 2 : ℝ) • deriv (fun s ↦ pairRelDisp (x s) (y s)) t, deriv η t⟫) +
      lam * (∫ t in (0 : ℝ)..1, ⟪radialGrad ψ (pairRelDisp (x t) (y t)), η t⟫) = 0 := by
  have hcq := isTravellingPairCurve_barycenter_relDisp htrav
  let q : ℝ → E := fun t ↦ pairRelDisp (x t) (y t)
  have hdq_cont : Continuous (deriv q) :=
    (hcq.2.1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdη_cont : Continuous (deriv η) :=
    (hη.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨t_min, ht_min, hmin_q⟩ := isCompact_Icc.exists_isMinOn
    ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩ hcq.2.1.continuous.norm.continuousOn
  have hm_pos : 0 < ‖q t_min‖ := norm_pos_iff.mpr (hq_ne t_min ht_min)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hη.continuous.norm.continuousOn
  let M : ℝ := max M₀ 1
  let δ₀ : ℝ := ‖q t_min‖ / (2 * M)
  have hδ0 : 0 < δ₀ := by positivity
  have hpert_ne : ∀ e ∈ Set.Icc (-δ₀) δ₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, q t + e • η t ≠ 0 := by
    intro e he t ht
    have hnorm_eη : ‖e • η t‖ ≤ ‖q t_min‖ / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (abs_le.mpr he) ((hM₀ ⟨t, ht, rfl⟩).trans (le_max_left M₀ 1))
        (norm_nonneg _) hδ0.le).trans_eq (by dsimp only [δ₀, M]; field_simp)
    have htri := norm_sub_le (q t + e • η t) (e • η t)
    have hqt : ‖q t_min‖ ≤ ‖q t‖ := hmin_q ht
    simp only [add_sub_cancel_right] at htri
    exact norm_pos_iff.mp (lt_of_lt_of_le (half_pos hm_pos) (by linarith))
  have hsum_cont : Continuous fun p : ℝ × ℝ ↦ q p.2 + p.1 • η p.2 :=
    (hcq.2.1.continuous.comp continuous_snd).add
      (continuous_fst.smul (hη.continuous.comp continuous_snd))
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ψ ‖q p.2 + p.1 • η p.2‖)
      (Set.Icc (-δ₀) δ₀ ×ˢ Set.Icc (0 : ℝ) 1) :=
    ContinuousOn.comp (t := Set.Ioi 0) (fun r hr ↦ (hψ r hr).continuousAt.continuousWithinAt)
      hsum_cont.norm.continuousOn fun p hp ↦ norm_pos_iff.mpr (hpert_ne p.1 hp.1 p.2 hp.2)
  have hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ⟪radialGrad ψ (q p.2 + p.1 • η p.2), η p.2⟫)
      (Set.Icc (-δ₀) δ₀ ×ˢ Set.Icc (0 : ℝ) 1) :=
    (continuousOn_radialGrad_comp hψ
      (hsum_cont.continuousOn (s := Set.Icc (-δ₀) δ₀ ×ˢ Set.Icc (0 : ℝ) 1))
      fun p ⟨hp1, hp2⟩ ↦ hpert_ne p.1 hp1 p.2 hp2).inner
      (hη.continuous.comp continuous_snd).continuousOn
  have hF_t : ∀ r ∈ Set.Icc (-δ₀) δ₀,
      IntervalIntegrable (fun t ↦ ψ ‖q t + r • η t‖) volume 0 1 := fun r hr ↦
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
      hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun t ht ↦ ⟨hr, ht⟩).intervalIntegrable
  let A_kin : ℝ → ℝ := fun e ↦ ∫ t in (0 : ℝ)..1, (1 / 4 : ℝ) * ‖deriv q t + e • deriv η t‖ ^ 2
  let A_pot : ℝ → ℝ := fun e ↦ ∫ t in (0 : ℝ)..1, ψ ‖q t + e • η t‖
  let A : ℝ → ℝ := fun e ↦ A_kin e + lam * A_pot e
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-δ₀) δ₀ := ⟨(neg_lt_zero.mpr hδ0).le, hδ0.le⟩
  have hlocal : IsLocalMin A 0 := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ0) hδ0) fun e he ↦ ?_
    let xe : ℝ → E := fun t ↦ x t + (e / 2) • η t
    let ye : ℝ → E := fun t ↦ y t - (e / 2) • η t
    have htrav_e : IsTravellingPairCurve z z' xe ye :=
      ⟨htrav.1.add (contDiff_const.smul hη), htrav.2.1.sub (contDiff_const.smul hη),
        by simp [xe, htrav.2.2.1, hη0], by simp [xe, htrav.2.2.2.1, hη1],
        by simp [ye, htrav.2.2.2.2.1, hη0], by simp [ye, htrav.2.2.2.2.2, hη1]⟩
    have hbar_e : (fun t ↦ pairBarycenter (xe t) (ye t)) = fun t ↦ pairBarycenter (x t) (y t) :=
      funext fun t ↦ by dsimp only [xe, ye, pairBarycenter]; module
    have hrel_pt_e : ∀ t, pairRelDisp (xe t) (ye t) = q t + e • η t :=
      fun t ↦ by dsimp only [xe, ye, q, pairRelDisp]; module
    have hdrel_e : ∀ t, deriv (fun s ↦ q s + e • η s) t = deriv q t + e • deriv η t := fun t ↦
      ((hcq.2.1.differentiable one_ne_zero t).hasDerivAt.add
        ((hη.differentiable one_ne_zero t).hasDerivAt.const_smul e)).deriv
    have hact_eq : ∀ r ∈ Set.Icc (-δ₀) δ₀, (∫ t in (0 : ℝ)..1,
        ((1 / 4 : ℝ) * ‖deriv q t + r • deriv η t‖ ^ 2 + lam * ψ ‖q t + r • η t‖)) = A r :=
      fun r hr ↦ by
        have hi1 : IntervalIntegrable (fun t ↦ (1 / 4 : ℝ) * ‖deriv q t + r • deriv η t‖ ^ 2)
            volume 0 1 := (continuous_const.mul ((hdq_cont.add
              (continuous_const.smul hdη_cont)).norm.pow 2)).intervalIntegrable 0 1
        rw [intervalIntegral.integral_add hi1 ((hF_t r hr).const_mul lam),
          intervalIntegral.integral_const_mul lam]
    have hJ0 := realPairCurveAction_interactionLagrangian_eq (Φ := fun w _ ↦ ψ ‖w‖) (lam := lam)
      htrav (by simpa using hF_t 0 h0_mem)
    have hJe := realPairCurveAction_interactionLagrangian_eq (Φ := fun w _ ↦ ψ ‖w‖) (lam := lam)
      htrav_e (by simpa only [hrel_pt_e] using hF_t e (Set.Ioo_subset_Icc_self he))
    simp only [hbar_e, hrel_pt_e, hdrel_e] at hJe
    rw [hact_eq e (Set.Ioo_subset_Icc_self he)] at hJe
    rw [show (∫ t in (0 : ℝ)..1, (1 / 4 : ℝ) * ‖deriv (fun s ↦ pairRelDisp (x s) (y s)) t‖ ^ 2 +
        lam * ψ ‖pairRelDisp (x t) (y t)‖) = A 0 from by
      simpa only [q, zero_smul, add_zero] using hact_eq 0 h0_mem] at hJ0
    linarith [hmin xe ye htrav_e]
  have hkin_eq : ∀ e : ℝ, A_kin e = (∫ t in (0 : ℝ)..1, (1 / 4 : ℝ) * ‖deriv q t‖ ^ 2) +
      e * (∫ t in (0 : ℝ)..1, ⟪(1 / 2 : ℝ) • deriv q t, deriv η t⟫) +
      e ^ 2 * (∫ t in (0 : ℝ)..1, (1 / 4 : ℝ) * ‖deriv η t‖ ^ 2) := fun e ↦ by
    have h1 : IntervalIntegrable (fun t ↦ (1 / 4 : ℝ) * ‖deriv q t‖ ^ 2) volume 0 1 :=
      (continuous_const.mul (hdq_cont.norm.pow 2)).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun t ↦ e * ⟪(1 / 2 : ℝ) • deriv q t, deriv η t⟫) volume 0 1 :=
      (continuous_const.mul
        ((continuous_const.smul hdq_cont).inner hdη_cont)).intervalIntegrable 0 1
    have h3 : IntervalIntegrable (fun t ↦ e ^ 2 * ((1 / 4 : ℝ) * ‖deriv η t‖ ^ 2)) volume 0 1 :=
      (continuous_const.mul (continuous_const.mul (hdη_cont.norm.pow 2))).intervalIntegrable 0 1
    have hpt : (fun t ↦ (1 / 4 : ℝ) * ‖deriv q t + e • deriv η t‖ ^ 2) = fun t ↦
        ((1 / 4 : ℝ) * ‖deriv q t‖ ^ 2 + e * ⟪(1 / 2 : ℝ) • deriv q t, deriv η t⟫) +
          e ^ 2 * ((1 / 4 : ℝ) * ‖deriv η t‖ ^ 2) := by
      ext t
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_left, RCLike.conj_to_real]; ring
    dsimp only [A_kin]
    rw [hpt, intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul e, intervalIntegral.integral_const_mul (e ^ 2)]
  have hkin_deriv : HasDerivAt A_kin
      (∫ t in (0 : ℝ)..1, ⟪(1 / 2 : ℝ) • deriv q t, deriv η t⟫) 0 := by
    let I₀ := ∫ t in (0 : ℝ)..1, (1 / 4 : ℝ) * ‖deriv q t‖ ^ 2
    let I₁ := ∫ t in (0 : ℝ)..1, ⟪(1 / 2 : ℝ) • deriv q t, deriv η t⟫
    let I₂ := ∫ t in (0 : ℝ)..1, (1 / 4 : ℝ) * ‖deriv η t‖ ^ 2
    have hd1 : HasDerivAt (fun e : ℝ ↦ I₀ + e * I₁) I₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const I₁).const_add I₀
    have hd2 : HasDerivAt (fun e : ℝ ↦ e ^ 2 * I₂) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const I₂
    exact (hd1.add hd2).congr_deriv (add_zero I₁) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun e ↦ hkin_eq e)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hF'_cont.norm
  have hpot_deriv : HasDerivAt A_pot (∫ t in (0 : ℝ)..1, ⟪radialGrad ψ (q t), η t⟫) 0 := by
    have hF_meas : ∀ᶠ e in 𝓝 (0 : ℝ),
        AEStronglyMeasurable (fun t ↦ ψ ‖q t + e • η t‖) (volume.restrict (Set.uIoc 0 1)) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ0) hδ0] with e he
      rw [Set.uIoc_of_le zero_le_one]
      exact (hF_t e (Set.Ioo_subset_Icc_self he)).1.aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable
        (fun t ↦ ⟪radialGrad ψ (q t + (0 : ℝ) • η t), η t⟫) (volume.restrict (Set.uIoc 0 1)) := by
      have hF'_0 : ContinuousOn (fun t ↦ ⟪radialGrad ψ (q t + (0 : ℝ) • η t), η t⟫)
          (Set.Icc 0 1) :=
        hF'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨h0_mem, ht⟩
      rw [Set.uIoc_of_le zero_le_one]
      exact (hF'_0.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hbound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ e ∈ Set.Ioo (-δ₀) δ₀,
        ‖⟪radialGrad ψ (q t + e • η t), η t⟫‖ ≤ B :=
      Eventually.of_forall fun t ht e he ↦ hB ⟨(e, t), ⟨Set.Ioo_subset_Icc_self he,
        Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Set.uIoc_subset_uIcc ht⟩, rfl⟩
    have hdiff : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ e ∈ Set.Ioo (-δ₀) δ₀,
        HasDerivAt (fun r ↦ ψ ‖q t + r • η t‖) ⟪radialGrad ψ (q t + e • η t), η t⟫ e :=
      Eventually.of_forall fun t ht e he ↦ by
        have hne := hpert_ne e (Set.Ioo_subset_Icc_self he) t
          (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Set.uIoc_subset_uIcc ht)
        have hψ_diff := (hψ ‖q t + e • η t‖ (norm_pos_iff.mpr hne)).differentiableAt one_ne_zero
        have hlin : HasDerivAt (fun r : ℝ ↦ q t + r • η t) (η t) e := by
          simpa using ((hasDerivAt_id e).smul_const (η t)).const_add (q t)
        exact (hasFDerivAt_radialPotential hne hψ_diff).comp_hasDerivAt e hlin
    simpa [A_pot] using (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Ioo_mem_nhds (neg_lt_zero.mpr hδ0) hδ0) hF_meas (hF_t 0 h0_mem) hF'_meas hbound
      intervalIntegrable_const hdiff).2
  exact hlocal.hasDerivAt_eq_zero (hkin_deriv.add (hpot_deriv.const_mul lam))

/-- **Central-force Euler–Lagrange equation from action minimality.** Any `C²` travelling pair
`(x, y)` minimizing the two-particle radial interaction action with `q_t = x_t - y_t ≠ 0` on
`[0, 1]` and `ψ` `C¹` on `(0, ∞)` satisfies
`(1 / 2 : ℝ) • deriv (deriv q) t = lam • radialGrad ψ (q t)` for all `t ∈ [0, 1]`. -/
theorem eulerLagrange_relDisp_of_isMin_radialInteraction {ψ : ℝ → ℝ} (lam : ℝ)
    {z z' : E × E} {x y : ℝ → E} (hx2 : ContDiff ℝ 2 x) (hy2 : ContDiff ℝ 2 y)
    (htrav : IsTravellingPairCurve z z' x y) (hψ : ∀ r > 0, ContDiffAt ℝ 1 ψ r)
    (hq_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, pairRelDisp (x t) (y t) ≠ 0)
    (hmin : ∀ x' y', IsTravellingPairCurve z z' x' y' →
      realPairCurveAction
          (fun _ x y vx vy ↦ interactionLagrangian (fun q _ ↦ ψ ‖q‖) lam x y vx vy) x y ≤
        realPairCurveAction
          (fun _ x y vx vy ↦ interactionLagrangian (fun q _ ↦ ψ ‖q‖) lam x y vx vy) x' y') :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) • deriv (deriv (fun s ↦ pairRelDisp (x s) (y s))) t =
        lam • radialGrad ψ (pairRelDisp (x t) (y t)) := by
  let q : ℝ → E := fun t ↦ pairRelDisp (x t) (y t)
  have hq2 : ContDiff ℝ 2 q := hx2.sub hy2
  have hq1' : ContDiff ℝ 1 (deriv q) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) q from hq2)).2.2
  have hddq_cont : Continuous (deriv (deriv q)) :=
    (hq1'.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hrad_c : ContinuousOn (fun t ↦ radialGrad ψ (q t)) (Set.Icc 0 1) :=
    continuousOn_radialGrad_comp hψ hq2.continuous.continuousOn hq_ne
  let g : ℝ → E := fun t ↦ (1 / 2 : ℝ) • deriv (deriv q) t - lam • radialGrad ψ (q t)
  have hg_zero_test : ∀ {η : ℝ → E}, ContDiff ℝ 1 η → η 0 = 0 → η 1 = 0 →
      ∫ t in (0 : ℝ)..1, ⟪g t, η t⟫ = 0 := by
    intro η hη hη0 hη1
    have hd_prod : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ ⟪(1 / 2 : ℝ) • deriv q s, η s⟫)
          (⟪(1 / 2 : ℝ) • deriv q t, deriv η t⟫ + ⟪(1 / 2 : ℝ) • deriv (deriv q) t, η t⟫) t :=
      fun t _ ↦ (((hq1'.differentiable one_ne_zero t).hasDerivAt.const_smul (1 / 2 : ℝ)).inner ℝ
        (hη.differentiable one_ne_zero t).hasDerivAt)
    have h1_int : IntervalIntegrable (fun t ↦ ⟪(1 / 2 : ℝ) • deriv (deriv q) t, η t⟫)
        volume 0 1 :=
      ((continuous_const.smul hddq_cont).inner hη.continuous).intervalIntegrable 0 1
    have h2_int : IntervalIntegrable (fun t ↦ ⟪(1 / 2 : ℝ) • deriv q t, deriv η t⟫)
        volume 0 1 :=
      ((continuous_const.smul hq1'.continuous).inner
        ((hη.continuous_fderiv one_ne_zero).clm_apply continuous_const)).intervalIntegrable 0 1
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prod (h2_int.add h1_int)
    rw [hη0, hη1, inner_zero_right, inner_zero_right, sub_zero,
      intervalIntegral.integral_add h2_int h1_int] at hFTC
    have hfv := firstVariation_radialInteraction lam htrav hψ hq_ne hmin hη hη0 hη1
    have h3_int : IntervalIntegrable (fun t ↦ ⟪lam • radialGrad ψ (q t), η t⟫) volume 0 1 :=
      ((continuousOn_const.smul (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hrad_c)).inner
        hη.continuous.continuousOn).intervalIntegrable
    rw [show (fun t ↦ ⟪g t, η t⟫) =
        fun t ↦ ⟪(1 / 2 : ℝ) • deriv (deriv q) t, η t⟫ - ⟪lam • radialGrad ψ (q t), η t⟫ from
      funext fun t ↦ inner_sub_left _ _ _, intervalIntegral.integral_sub h1_int h3_int]
    simp_rw [inner_smul_left, RCLike.conj_to_real, intervalIntegral.integral_const_mul]
      at hFTC hfv ⊢
    linarith
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.smul hddq_cont).continuousOn.sub (continuousOn_const.smul hrad_c)
  have hIoo : ∀ t₀ ∈ Set.Ioo (0 : ℝ) 1, g t₀ = 0 := fun t₀ ht₀ ↦ by
    by_contra hne
    let v : E := g t₀
    have hpos : 0 < ⟪g t₀, v⟫ := by
      change 0 < ⟪v, v⟫; rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (Ioo_mem_nhds ht₀.1 ht₀.2)
      (((hg_cont.inner continuousOn_const).continuousAt
        (Icc_mem_nhds ht₀.1 ht₀.2)).eventually (lt_mem_nhds hpos)))
    let δ : ℝ := r / 2
    have hδ0 : 0 ≤ δ := (half_pos hr).le
    let φ : ℝ → ℝ := fun t ↦ (max 0 (δ ^ 2 - (t - t₀) ^ 2)) ^ 2
    have hφ_c1 : ContDiff ℝ 1 φ :=
      contDiff_posSq_var.comp (contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2))
    have hφ_far : ∀ t, r ≤ |t - t₀| → φ t = 0 := fun t ht ↦ by
      have hle : δ ^ 2 - (t - t₀) ^ 2 ≤ 0 := by
        nlinarith [sq_abs (t - t₀), show δ ≤ |t - t₀| from by dsimp only [δ]; linarith]
      simp [φ, max_eq_left hle]
    have hφ_out : ∀ t, t ∉ Set.Ioo (0 : ℝ) 1 → φ t = 0 := fun t ht ↦
      hφ_far t (by simpa [Metric.mem_ball, Real.dist_eq] using fun hb ↦ ht (hball hb).1)
    have hprod_nonneg : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ φ t * ⟪g t, v⟫ := fun t _ ↦ by
      by_cases hb : t ∈ Metric.ball t₀ r
      · exact mul_nonneg (sq_nonneg _) (hball hb).2.le
      · rw [Metric.mem_ball, Real.dist_eq, not_lt] at hb; rw [hφ_far t hb, zero_mul]
    have hprod_pos : 0 < φ t₀ * ⟪g t₀, v⟫ := by
      have hφ0 : φ t₀ = (δ ^ 2) ^ 2 := by simp [φ, max_eq_right (sq_nonneg δ)]
      exact hφ0 ▸ mul_pos (pow_pos (pow_pos (half_pos hr) 2) 2) hpos
    have hint_pos := intervalIntegral.integral_pos zero_lt_one
      (hφ_c1.continuous.continuousOn.mul (hg_cont.inner continuousOn_const)) hprod_nonneg
      ⟨t₀, Set.Ioo_subset_Icc_self ht₀, hprod_pos⟩
    dsimp only [Pi.mul_apply] at hint_pos
    have hint_eq : (∫ t in (0 : ℝ)..1, φ t * ⟪g t, v⟫) = 0 := by
      rw [show (fun t ↦ φ t * ⟪g t, v⟫) = fun t ↦ ⟪g t, φ t • v⟫ from
        funext fun t ↦ (inner_smul_right _ _ _).symm]
      exact hg_zero_test (hφ_c1.smul contDiff_const) (by simp [hφ_out 0 (by simp)])
        (by simp [hφ_out 1 (by simp)])
    linarith
  have hIcc : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = 0 := fun t ht ↦ by
    have : (𝓝[Set.Ioo (0 : ℝ) 1] t).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1) ▸ ht)
    exact tendsto_nhds_unique ((hg_cont t ht).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ h ↦ (hIoo _ h).symm))
  exact fun t ht ↦ sub_eq_zero.mp (hIcc t ht)

/-- **Variational barycenter optimality and planar confinement for radial interactions.** For any
`C²` travelling pair `(x, y)` minimizing the two-particle radial interaction action over all
travelling pairs connecting `z` to `z'` with `q_t = x_t - y_t ≠ 0` on `[0, 1]`, `ψ` `C¹` on
`(0, ∞)`, and non-parallel endpoints `q₁ ∉ span {q₀}`, the barycenter follows the linear
interpolation `travellingDirac` and the relative displacement remains inside `span {q₀, q₁}` on
`[0, 1]`. -/
theorem barycenter_and_mem_span_of_isMin_radialInteraction {ψ : ℝ → ℝ} (lam : ℝ)
    {z z' : E × E} {x y : ℝ → E} (hx2 : ContDiff ℝ 2 x) (hy2 : ContDiff ℝ 2 y)
    (htrav : IsTravellingPairCurve z z' x y) (hψ : ∀ r > 0, ContDiffAt ℝ 1 ψ r)
    (hq_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, pairRelDisp (x t) (y t) ≠ 0)
    (hmin : ∀ x' y', IsTravellingPairCurve z z' x' y' →
      realPairCurveAction
          (fun _ x y vx vy ↦ interactionLagrangian (fun q _ ↦ ψ ‖q‖) lam x y vx vy) x y ≤
        realPairCurveAction
          (fun _ x y vx vy ↦ interactionLagrangian (fun q _ ↦ ψ ‖q‖) lam x y vx vy) x' y')
    (hnot_par : pairRelDisp z.2 z'.2 ∉ Submodule.span ℝ ({pairRelDisp z.1 z'.1} : Set E)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      pairBarycenter (x t) (y t) =
          travellingDirac (pairBarycenter z.1 z'.1) (pairBarycenter z.2 z'.2) t ∧
        pairRelDisp (x t) (y t) ∈
          Submodule.span ℝ ({pairRelDisp z.1 z'.1, pairRelDisp z.2 z'.2} : Set E) := by
  let q : ℝ → E := fun t ↦ pairRelDisp (x t) (y t)
  have hq2 : ContDiff ℝ 2 q := hx2.sub hy2
  have hψ_int : IntervalIntegrable (fun t ↦ ψ ‖q t‖) volume 0 1 :=
    ContinuousOn.intervalIntegrable <| Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
      ContinuousOn.comp (t := Set.Ioi 0) (fun r hr ↦ (hψ r hr).continuousAt.continuousWithinAt)
        hq2.continuous.norm.continuousOn fun t ht ↦ norm_pos_iff.mpr (hq_ne t ht)
  have hbar := barycenter_eq_travellingDirac_of_isMin_interaction (Φ := fun q _ ↦ ψ ‖q‖) htrav
    hψ_int hmin
  have hEL := eulerLagrange_relDisp_of_isMin_radialInteraction lam hx2 hy2 htrav hψ hq_ne hmin
  have hdψ : ContinuousOn (deriv ψ) ((fun w : E ↦ ‖w‖) '' (q '' Set.Icc (0 : ℝ) 1)) :=
    (continuousOn_deriv_of_contDiffAt_pos hψ).mono <| by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact norm_pos_iff.mpr (hq_ne t ht)
  have hq0 : q 0 = pairRelDisp z.1 z'.1 := by
    simp [q, pairRelDisp_def, htrav.2.2.1, htrav.2.2.2.2.1]
  have hq1 : q 1 = pairRelDisp z.2 z'.2 := by
    simp [q, pairRelDisp_def, htrav.2.2.2.1, htrav.2.2.2.2.2]
  have hspan := mem_span_endpoints_of_radialPotential_not_parallel lam hq2 hdψ hq_ne hEL
    (by rwa [hq0, hq1])
  exact fun t ht ↦ ⟨hbar t ht, hq0 ▸ hq1 ▸ hspan t ht⟩

end BarycenterAndPlanarConfinement

/-! ### Proposition 4.3: Velocity Convexity of $|\frac{\mathrm{d}}{\mathrm{d}t}\phi(q_t)|^2$ and
Analytic Polar Solution -/

section PropositionRKPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The squared time-derivative interaction term $\Phi(q, \dot{q}) = (\mathrm{d}\phi(q)(\dot{q}))^2$
associated to a scalar feature map $\phi : E \to \mathbb{R}$ with differential `dφ`. -/
def timeDerivSqInteraction (dφ : E → E →L[ℝ] ℝ) (q vq : E) : ℝ := (dφ q vq) ^ 2

@[grind =] theorem timeDerivSqInteraction_def (dφ : E → E →L[ℝ] ℝ) (q vq : E) :
    timeDerivSqInteraction dφ q vq = (dφ q vq) ^ 2 := (rfl)

/-- Along a differentiable trajectory $q : \mathbb{R} \to E$ and differentiable scalar function
$\phi : E \to \mathbb{R}$, $(\frac{\mathrm{d}}{\mathrm{d}t}\phi(q_t))^2$ equals
`timeDerivSqInteraction (fderiv ℝ φ) (q t) (deriv q t)`. -/
theorem deriv_comp_sq_eq_timeDerivSqInteraction {φ : E → ℝ} {q : ℝ → E} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ (q t)) (hq : DifferentiableAt ℝ q t) :
    (deriv (φ ∘ q) t) ^ 2 = timeDerivSqInteraction (fderiv ℝ φ) (q t) (deriv q t) := by
  rw [(hφ.hasFDerivAt.comp_hasDerivAt t hq.hasDerivAt).deriv, timeDerivSqInteraction_def]

/-- **Velocity convexity of `timeDerivSqInteraction`.** For every state $q \in E$,
$v_q \mapsto \mathrm{timeDerivSqInteraction}\;\mathrm{d}\phi\;q\;v_q$ is convex on `Set.univ`. -/
theorem convexOn_timeDerivSqInteraction (dφ : E → E →L[ℝ] ℝ) (q : E) :
    ConvexOn ℝ Set.univ (timeDerivSqInteraction dφ q) := by
  refine ⟨convex_univ, fun u _ w _ a b ha hb hab ↦ ?_⟩
  simp only [timeDerivSqInteraction, map_add, map_smul, smul_eq_mul]
  exact convex_combination_sq_le ha hb hab

/-- For $\lambda \ge 0$, the full two-particle interaction Lagrangian with
$\Phi = \mathrm{timeDerivSqInteraction}\;\mathrm{d}\phi$ is jointly convex in $(v_x, v_y)$. -/
theorem convexOn_interactionLagrangian_timeDerivSq {lam : ℝ} (hlam : 0 ≤ lam)
    (dφ : E → E →L[ℝ] ℝ) (x y : E) :
    ConvexOn ℝ Set.univ
      (fun v : E × E ↦ interactionLagrangian (timeDerivSqInteraction dφ) lam x y v.1 v.2) :=
  convexOn_interactionLagrangian hlam x y (convexOn_timeDerivSqInteraction dφ (x - y))

end PropositionRKPath

section PropositionRKPathGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The gradient form $\Phi(q, \dot{q}) = \langle \nabla\phi(q), \dot{q}\rangle^2$ in a real inner
product space. -/
def gradTimeDerivSqInteraction (gradφ : E → E) (q vq : E) : ℝ := ⟪gradφ q, vq⟫ ^ 2

@[grind =] theorem gradTimeDerivSqInteraction_def (gradφ : E → E) (q vq : E) :
    gradTimeDerivSqInteraction gradφ q vq = ⟪gradφ q, vq⟫ ^ 2 := (rfl)

/-- Outer-product rank-one quadratic form representation
$\langle \nabla\phi(q), \dot{q}\rangle^2 = \langle \dot{q}, \langle \nabla\phi(q), \dot{q}\rangle
\nabla\phi(q)\rangle$. -/
theorem gradTimeDerivSqInteraction_eq_inner_outer (gradφ : E → E) (q vq : E) :
    gradTimeDerivSqInteraction gradφ q vq = ⟪vq, ⟪gradφ q, vq⟫ • gradφ q⟫ := by
  rw [gradTimeDerivSqInteraction_def, inner_smul_right, real_inner_comm vq (gradφ q), sq]

/-- Velocity convexity of `gradTimeDerivSqInteraction` with respect to $v_q$. -/
theorem convexOn_gradTimeDerivSqInteraction (gradφ : E → E) (q : E) :
    ConvexOn ℝ Set.univ (gradTimeDerivSqInteraction gradφ q) :=
  convexOn_timeDerivSqInteraction (fun x ↦ innerSL ℝ (gradφ x)) q

end PropositionRKPathGrad

/-! ### Analytic Polar Coordinates and Rescaled Auxiliary Path $w_t$ (Appendix A.3) -/

section AnalyticPolarPath

/-- The radial-kinetic weight parameter $a(\lambda) = \frac{1}{4} + \lambda$. -/
@[expose]
def rkParamA (lam : ℝ) : ℝ := 1 / 4 + lam

@[grind =] theorem rkParamA_def (lam : ℝ) : rkParamA lam = 1 / 4 + lam := (rfl)

@[simp] theorem rkParamA_zero : rkParamA 0 = 1 / 4 := by rw [rkParamA_def, add_zero]

/-- The angular frequency rescaling parameter $k(\lambda) = \sqrt{\frac{1}{1 + 4\lambda}}$. -/
def rkParamK (lam : ℝ) : ℝ := Real.sqrt (1 / (1 + 4 * lam))

@[grind =] theorem rkParamK_def (lam : ℝ) : rkParamK lam = Real.sqrt (1 / (1 + 4 * lam)) := (rfl)

@[simp] theorem rkParamK_zero : rkParamK 0 = 1 := by rw [rkParamK_def]; norm_num

theorem rkParamA_pos {lam : ℝ} (hlam : 0 ≤ lam) : 0 < rkParamA lam := by rw [rkParamA_def]; linarith
theorem rkParamA_nonneg {lam : ℝ} (hlam : 0 ≤ lam) : 0 ≤ rkParamA lam := (rkParamA_pos hlam).le
theorem rkParamK_pos {lam : ℝ} (hlam : 0 ≤ lam) : 0 < rkParamK lam := by
  rw [rkParamK_def]; exact Real.sqrt_pos.mpr (by positivity)
theorem rkParamK_nonneg (lam : ℝ) : 0 ≤ rkParamK lam := Real.sqrt_nonneg _
theorem rkParamK_le_one {lam : ℝ} (hlam : 0 ≤ lam) : rkParamK lam ≤ 1 := by
  rw [rkParamK_def]; exact Real.sqrt_le_one.mpr ((div_le_one (by linarith)).mpr (by linarith))
theorem rkParamK_sq {lam : ℝ} (hlam : 0 ≤ lam) : (rkParamK lam) ^ 2 = 1 / (1 + 4 * lam) := by
  rw [rkParamK_def, Real.sq_sqrt (by positivity)]

/-- Fundamental relation $a(\lambda) k(\lambda)^2 = \frac{1}{4}$ for $\lambda \ge 0$. -/
theorem rkParamA_mul_rkParamK_sq {lam : ℝ} (hlam : 0 ≤ lam) :
    rkParamA lam * (rkParamK lam) ^ 2 = 1 / 4 := by
  have h1 : 1 + 4 * lam ≠ 0 := by linarith
  rw [rkParamA_def, rkParamK_sq hlam]; field_simp

/-- The planar relative displacement curve $q_t = (r_t \cos\theta_t, r_t \sin\theta_t)$ in polar
coordinates $(r_t, \theta_t)$. -/
def polarQCurve (r θ : ℝ → ℝ) (t : ℝ) : ℝ × ℝ := (r t * Real.cos (θ t), r t * Real.sin (θ t))

@[grind =] theorem polarQCurve_def (r θ : ℝ → ℝ) (t : ℝ) :
    polarQCurve r θ t = (r t * Real.cos (θ t), r t * Real.sin (θ t)) := (rfl)

/-- Squared Euclidean norm of `polarQCurve r θ t` equals `r t ^ 2`. -/
@[simp] theorem polarQCurve_norm_sq (r θ : ℝ → ℝ) (t : ℝ) :
    (polarQCurve r θ t).1 ^ 2 + (polarQCurve r θ t).2 ^ 2 = (r t) ^ 2 := by
  dsimp only [polarQCurve]
  rw [show (r t * Real.cos (θ t)) ^ 2 + (r t * Real.sin (θ t)) ^ 2 =
    (r t) ^ 2 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) by ring, Real.cos_sq_add_sin_sq, mul_one]

/-- The rescaled auxiliary curve $w_t = \sqrt{a}\,r_t (\cos(k\theta_t), \sin(k\theta_t))$
transforming the polar action into standard Euclidean kinetic energy. -/
@[expose]
def rkAuxWCurve (lam : ℝ) (r θ : ℝ → ℝ) (t : ℝ) : ℝ × ℝ :=
  (Real.sqrt (rkParamA lam) * r t * Real.cos (rkParamK lam * θ t),
    Real.sqrt (rkParamA lam) * r t * Real.sin (rkParamK lam * θ t))

@[grind =] theorem rkAuxWCurve_def (lam : ℝ) (r θ : ℝ → ℝ) (t : ℝ) :
    rkAuxWCurve lam r θ t =
      (Real.sqrt (rkParamA lam) * r t * Real.cos (rkParamK lam * θ t),
        Real.sqrt (rkParamA lam) * r t * Real.sin (rkParamK lam * θ t)) := (rfl)

/-- Time derivative of `rkAuxWCurve lam r θ` at `t`. -/
theorem hasDerivAt_rkAuxWCurve (lam : ℝ) {r θ : ℝ → ℝ} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hθ : DifferentiableAt ℝ θ t) :
    HasDerivAt (rkAuxWCurve lam r θ)
      ((Real.sqrt (rkParamA lam) * deriv r t) * Real.cos (rkParamK lam * θ t) +
        (Real.sqrt (rkParamA lam) * r t) *
          (-Real.sin (rkParamK lam * θ t) * (rkParamK lam * deriv θ t)),
       (Real.sqrt (rkParamA lam) * deriv r t) * Real.sin (rkParamK lam * θ t) +
        (Real.sqrt (rkParamA lam) * r t) *
          (Real.cos (rkParamK lam * θ t) * (rkParamK lam * deriv θ t))) t :=
  ((hr.hasDerivAt.const_mul (Real.sqrt (rkParamA lam))).mul
      (hθ.hasDerivAt.const_mul (rkParamK lam)).cos).prodMk
    ((hr.hasDerivAt.const_mul (Real.sqrt (rkParamA lam))).mul
      (hθ.hasDerivAt.const_mul (rkParamK lam)).sin)

/-- **Rescaled auxiliary kinetic identity:**
$\|\dot{w}_t\|^2 = a(\dot{r}_t^2 + k^2 r_t^2 \dot{\theta}_t^2)$. -/
theorem deriv_rkAuxWCurve_sq_eq {lam : ℝ} (hlam : 0 ≤ lam) {r θ : ℝ → ℝ} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hθ : DifferentiableAt ℝ θ t) :
    (deriv (rkAuxWCurve lam r θ) t).1 ^ 2 + (deriv (rkAuxWCurve lam r θ) t).2 ^ 2 =
      rkParamA lam * (deriv r t ^ 2 + (rkParamK lam) ^ 2 * r t ^ 2 * deriv θ t ^ 2) := by
  rw [(hasDerivAt_rkAuxWCurve lam hr hθ).deriv]; dsimp only
  have hsq : (Real.sqrt (rkParamA lam) * deriv r t * Real.cos (rkParamK lam * θ t) +
        Real.sqrt (rkParamA lam) * r t *
          (-Real.sin (rkParamK lam * θ t) * (rkParamK lam * deriv θ t))) ^ 2 +
      (Real.sqrt (rkParamA lam) * deriv r t * Real.sin (rkParamK lam * θ t) +
        Real.sqrt (rkParamA lam) * r t *
          (Real.cos (rkParamK lam * θ t) * (rkParamK lam * deriv θ t))) ^ 2 =
      Real.sqrt (rkParamA lam) ^ 2 *
        (deriv r t ^ 2 + (rkParamK lam) ^ 2 * r t ^ 2 * deriv θ t ^ 2) *
        (Real.cos (rkParamK lam * θ t) ^ 2 + Real.sin (rkParamK lam * θ t) ^ 2) := by ring
  rw [hsq, Real.sq_sqrt (rkParamA_nonneg hlam), Real.cos_sq_add_sin_sq, mul_one]

/-- **Polar Lagrangian kinetic identity:**
$\|\dot{w}_t\|^2 = \frac{1}{4} r_t^2 \dot{\theta}_t^2 + (\frac{1}{4} + \lambda)\dot{r}_t^2$. -/
theorem deriv_rkAuxWCurve_sq_eq_polar_lagrangian {lam : ℝ} (hlam : 0 ≤ lam) {r θ : ℝ → ℝ} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hθ : DifferentiableAt ℝ θ t) :
    (deriv (rkAuxWCurve lam r θ) t).1 ^ 2 + (deriv (rkAuxWCurve lam r θ) t).2 ^ 2 =
      (1 / 4 : ℝ) * r t ^ 2 * deriv θ t ^ 2 + (1 / 4 + lam) * deriv r t ^ 2 := by
  rw [deriv_rkAuxWCurve_sq_eq hlam hr hθ]
  linear_combination r t ^ 2 * deriv θ t ^ 2 * rkParamA_mul_rkParamK_sq hlam +
    deriv r t ^ 2 * (rkParamA_def lam)

/-- The displacement-interpolated auxiliary path
$w_t = \sqrt{a}((1 - t) r_0 + t r_1 \cos(k\alpha), t r_1 \sin(k\alpha))$. -/
def rkAnalyticW (lam r₀ r₁ α t : ℝ) : ℝ × ℝ :=
  (Real.sqrt (rkParamA lam) * ((1 - t) * r₀ + t * r₁ * Real.cos (rkParamK lam * α)),
    Real.sqrt (rkParamA lam) * (t * r₁ * Real.sin (rkParamK lam * α)))

@[grind =] theorem rkAnalyticW_def (lam r₀ r₁ α t : ℝ) :
    rkAnalyticW lam r₀ r₁ α t =
      (Real.sqrt (rkParamA lam) * ((1 - t) * r₀ + t * r₁ * Real.cos (rkParamK lam * α)),
        Real.sqrt (rkParamA lam) * (t * r₁ * Real.sin (rkParamK lam * α))) := (rfl)

@[simp] theorem rkAnalyticW_zero (lam r₀ r₁ α : ℝ) :
    rkAnalyticW lam r₀ r₁ α 0 = (Real.sqrt (rkParamA lam) * r₀, 0) := by simp [rkAnalyticW]

@[simp] theorem rkAnalyticW_one (lam r₀ r₁ α : ℝ) :
    rkAnalyticW lam r₀ r₁ α 1 =
      (Real.sqrt (rkParamA lam) * (r₁ * Real.cos (rkParamK lam * α)),
        Real.sqrt (rkParamA lam) * (r₁ * Real.sin (rkParamK lam * α))) := by simp [rkAnalyticW]

/-- Time derivative of `rkAnalyticW lam r₀ r₁ α` at `t`. -/
theorem hasDerivAt_rkAnalyticW (lam r₀ r₁ α t : ℝ) :
    HasDerivAt (rkAnalyticW lam r₀ r₁ α)
      (Real.sqrt (rkParamA lam) * (-r₀ + r₁ * Real.cos (rkParamK lam * α)),
        Real.sqrt (rkParamA lam) * (r₁ * Real.sin (rkParamK lam * α))) t := by
  have ha : HasDerivAt (fun s ↦ (1 - s) * r₀) (-r₀) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).mul_const r₀
  have hb : HasDerivAt (fun s ↦ s * r₁ * Real.cos (rkParamK lam * α))
      (r₁ * Real.cos (rkParamK lam * α)) t := by
    simpa [mul_assoc] using (hasDerivAt_id t).mul_const (r₁ * Real.cos (rkParamK lam * α))
  have hc : HasDerivAt (fun s ↦ s * r₁ * Real.sin (rkParamK lam * α))
      (r₁ * Real.sin (rkParamK lam * α)) t := by
    simpa [mul_assoc] using (hasDerivAt_id t).mul_const (r₁ * Real.sin (rkParamK lam * α))
  exact ((ha.add hb).const_mul (Real.sqrt (rkParamA lam))).prodMk
    (hc.const_mul (Real.sqrt (rkParamA lam)))

/-- **Squared speed along the displacement-interpolated auxiliary path:**
$\|\dot{w}_t\|^2 = a(r_0^2 + r_1^2 - 2 r_0 r_1 \cos(k\alpha))$. -/
theorem deriv_rkAnalyticW_sq {lam : ℝ} (hlam : 0 ≤ lam) (r₀ r₁ α t : ℝ) :
    (deriv (rkAnalyticW lam r₀ r₁ α) t).1 ^ 2 + (deriv (rkAnalyticW lam r₀ r₁ α) t).2 ^ 2 =
      rkParamA lam * (r₀ ^ 2 + r₁ ^ 2 - 2 * r₀ * r₁ * Real.cos (rkParamK lam * α)) := by
  rw [(hasDerivAt_rkAnalyticW lam r₀ r₁ α t).deriv]; dsimp only
  rw [show (Real.sqrt (rkParamA lam) * (-r₀ + r₁ * Real.cos (rkParamK lam * α))) ^ 2 +
      (Real.sqrt (rkParamA lam) * (r₁ * Real.sin (rkParamK lam * α))) ^ 2 =
      Real.sqrt (rkParamA lam) ^ 2 *
        (r₀ ^ 2 + r₁ ^ 2 * (Real.cos (rkParamK lam * α) ^ 2 + Real.sin (rkParamK lam * α) ^ 2) -
          2 * r₀ * r₁ * Real.cos (rkParamK lam * α)) by ring,
    Real.sq_sqrt (rkParamA_nonneg hlam), Real.cos_sq_add_sin_sq, mul_one]

/-- The analytic polar radius trajectory
$r_t = \sqrt{(1 - t)^2 r_0^2 + t^2 r_1^2 + 2 t (1 - t) r_0 r_1 \cos(k\alpha)}$. -/
def rkAnalyticRadius (lam r₀ r₁ α t : ℝ) : ℝ :=
  Real.sqrt ((1 - t) ^ 2 * r₀ ^ 2 + t ^ 2 * r₁ ^ 2 +
    2 * t * (1 - t) * r₀ * r₁ * Real.cos (rkParamK lam * α))

@[grind =] theorem rkAnalyticRadius_def (lam r₀ r₁ α t : ℝ) :
    rkAnalyticRadius lam r₀ r₁ α t =
      Real.sqrt ((1 - t) ^ 2 * r₀ ^ 2 + t ^ 2 * r₁ ^ 2 +
        2 * t * (1 - t) * r₀ * r₁ * Real.cos (rkParamK lam * α)) := (rfl)

/-- The analytic polar angle trajectory
$\theta_t = \sqrt{1 + 4\lambda}\,\mathrm{Arg}((1 - t) r_0 + t r_1 \cos(k\alpha)
+ i t r_1 \sin(k\alpha))$. -/
@[expose]
def rkAnalyticTheta (lam r₀ r₁ α t : ℝ) : ℝ :=
  Real.sqrt (1 + 4 * lam) *
    Complex.arg
      (((1 - t) * r₀ + t * r₁ * Real.cos (rkParamK lam * α) : ℝ) +
        (t * r₁ * Real.sin (rkParamK lam * α) : ℝ) * Complex.I)

@[grind =] theorem rkAnalyticTheta_def (lam r₀ r₁ α t : ℝ) :
    rkAnalyticTheta lam r₀ r₁ α t =
      Real.sqrt (1 + 4 * lam) *
        Complex.arg
          (((1 - t) * r₀ + t * r₁ * Real.cos (rkParamK lam * α) : ℝ) +
            (t * r₁ * Real.sin (rkParamK lam * α) : ℝ) * Complex.I) := (rfl)

theorem rkAnalyticRadius_nonneg (lam r₀ r₁ α t : ℝ) : 0 ≤ rkAnalyticRadius lam r₀ r₁ α t :=
  Real.sqrt_nonneg _
theorem rkAnalyticRadius_zero {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (lam r₁ α : ℝ) :
    rkAnalyticRadius lam r₀ r₁ α 0 = r₀ := by rw [rkAnalyticRadius_def]; simp [Real.sqrt_sq hr₀]
theorem rkAnalyticRadius_one {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (lam r₀ α : ℝ) :
    rkAnalyticRadius lam r₀ r₁ α 1 = r₁ := by rw [rkAnalyticRadius_def]; simp [Real.sqrt_sq hr₁]

/-- Exact relation $\|w_t\|^2 = a r_t^2$ between `rkAnalyticW` and `rkAnalyticRadius`. -/
theorem rkAnalyticW_norm_sq_eq_rkParamA_mul_rkAnalyticRadius_sq {lam : ℝ} (hlam : 0 ≤ lam)
    (r₀ r₁ α t : ℝ) :
    (rkAnalyticW lam r₀ r₁ α t).1 ^ 2 + (rkAnalyticW lam r₀ r₁ α t).2 ^ 2 =
      rkParamA lam * (rkAnalyticRadius lam r₀ r₁ α t) ^ 2 := by
  have hrad_eq :
      (1 - t) ^ 2 * r₀ ^ 2 + t ^ 2 * r₁ ^ 2 +
          2 * t * (1 - t) * r₀ * r₁ * Real.cos (rkParamK lam * α) =
        ((1 - t) * r₀ + t * r₁ * Real.cos (rkParamK lam * α)) ^ 2 +
          (t * r₁ * Real.sin (rkParamK lam * α)) ^ 2 := by
    linear_combination t ^ 2 * r₁ ^ 2 * (Real.cos_sq_add_sin_sq (rkParamK lam * α)).symm
  rw [rkAnalyticW_def, rkAnalyticRadius_def, Real.sq_sqrt (hrad_eq ▸ by positivity), hrad_eq,
    show (Real.sqrt (rkParamA lam) * ((1 - t) * r₀ + t * r₁ * Real.cos (rkParamK lam * α))) ^ 2 +
        (Real.sqrt (rkParamA lam) * (t * r₁ * Real.sin (rkParamK lam * α))) ^ 2 =
        Real.sqrt (rkParamA lam) ^ 2 *
          (((1 - t) * r₀ + t * r₁ * Real.cos (rkParamK lam * α)) ^ 2 +
            (t * r₁ * Real.sin (rkParamK lam * α)) ^ 2) by ring,
    Real.sq_sqrt (rkParamA_nonneg hlam)]

end AnalyticPolarPath

/-! ### Closed-Form Analytic Path Action $\mathcal{A}(z, z')$ (Equation `\ref{eq:RK action}`) -/

section AnalyticPathAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The relative angle $\alpha = \arccos\frac{\langle q_0, q_1\rangle}{\|q_0\|\|q_1\|}$ between two
relative displacement vectors $q_0, q_1 \in E$. -/
@[expose]
def pairRelAngle (q₀ q₁ : E) : ℝ := Real.arccos (⟪q₀, q₁⟫ / (‖q₀‖ * ‖q₁‖))

@[grind =] theorem pairRelAngle_def (q₀ q₁ : E) :
    pairRelAngle q₀ q₁ = Real.arccos (⟪q₀, q₁⟫ / (‖q₀‖ * ‖q₁‖)) := (rfl)

theorem pairRelAngle_nonneg (q₀ q₁ : E) : 0 ≤ pairRelAngle q₀ q₁ := Real.arccos_nonneg _
theorem pairRelAngle_le_pi (q₀ q₁ : E) : pairRelAngle q₀ q₁ ≤ Real.pi := Real.arccos_le_pi _

/-- When $q_0 \neq 0$ and $q_1 \neq 0$, $\cos(\mathrm{pairRelAngle}(q_0, q_1)) =
\frac{\langle q_0, q_1\rangle}{\|q_0\|\|q_1\|}$. -/
theorem cos_pairRelAngle {q₀ q₁ : E} (hq₀ : q₀ ≠ 0) (hq₁ : q₁ ≠ 0) :
    Real.cos (pairRelAngle q₀ q₁) = ⟪q₀, q₁⟫ / (‖q₀‖ * ‖q₁‖) := by
  have hpos : 0 < ‖q₀‖ * ‖q₁‖ := mul_pos (norm_pos_iff.mpr hq₀) (norm_pos_iff.mpr hq₁)
  have hcs := abs_le.mp (abs_real_inner_le_norm q₀ q₁)
  exact Real.cos_arccos ((le_div_iff₀ hpos).mpr (by linarith [hcs.1]))
    ((div_le_iff₀ hpos).mpr (by linarith [hcs.2]))

/-- Unconditional identity $\|q_0\|\|q_1\|\cos(\mathrm{pairRelAngle}(q_0, q_1)) =
\langle q_0, q_1\rangle$, valid for all $q_0, q_1 \in E$ including when $q_0 = 0$ or $q_1 = 0$. -/
theorem mul_norm_mul_cos_pairRelAngle (q₀ q₁ : E) :
    ‖q₀‖ * ‖q₁‖ * Real.cos (pairRelAngle q₀ q₁) = ⟪q₀, q₁⟫ := by
  by_cases hq₀ : q₀ = 0
  · simp [hq₀]
  · by_cases hq₁ : q₁ = 0
    · simp [hq₁]
    · rw [cos_pairRelAngle hq₀ hq₁, mul_div_cancel₀ _
        (mul_ne_zero (norm_ne_zero_iff.mpr hq₀) (norm_ne_zero_iff.mpr hq₁))]

/-- The closed-form analytic path action
$\mathcal{A}_\lambda(z, z') = \|c_1 - c_0\|^2 + (\frac{1}{4} + \lambda)(r_0^2 + r_1^2
- 2 r_0 r_1 \cos(k(\lambda)\alpha))$ for the dynamic fusion Lagrangian
$\Phi = |\frac{\mathrm{d}}{\mathrm{d}t}\|q_t\||^2$. -/
@[expose]
def rkAnalyticPathAction (lam : ℝ) (z z' : E × E) : ℝ :=
  ‖pairBarycenter z.2 z'.2 - pairBarycenter z.1 z'.1‖ ^ 2 +
    (1 / 4 + lam) *
      (‖pairRelDisp z.1 z'.1‖ ^ 2 + ‖pairRelDisp z.2 z'.2‖ ^ 2 -
        2 * ‖pairRelDisp z.1 z'.1‖ * ‖pairRelDisp z.2 z'.2‖ *
          Real.cos (rkParamK lam * pairRelAngle (pairRelDisp z.1 z'.1) (pairRelDisp z.2 z'.2)))

@[grind =] theorem rkAnalyticPathAction_def (lam : ℝ) (z z' : E × E) :
    rkAnalyticPathAction lam z z' =
      ‖pairBarycenter z.2 z'.2 - pairBarycenter z.1 z'.1‖ ^ 2 +
        (1 / 4 + lam) *
          (‖pairRelDisp z.1 z'.1‖ ^ 2 + ‖pairRelDisp z.2 z'.2‖ ^ 2 -
            2 * ‖pairRelDisp z.1 z'.1‖ * ‖pairRelDisp z.2 z'.2‖ *
              Real.cos
                (rkParamK lam * pairRelAngle (pairRelDisp z.1 z'.1) (pairRelDisp z.2 z'.2))) :=
  (rfl)

/-- When either initial or terminal relative displacement vanishes, the angle-dependent cross term
in `rkAnalyticPathAction` vanishes automatically. -/
theorem rkAnalyticPathAction_of_relDisp_eq_zero (lam : ℝ) {z z' : E × E}
    (h : pairRelDisp z.1 z'.1 = 0 ∨ pairRelDisp z.2 z'.2 = 0) :
    rkAnalyticPathAction lam z z' =
      ‖pairBarycenter z.2 z'.2 - pairBarycenter z.1 z'.1‖ ^ 2 +
        (1 / 4 + lam) * (‖pairRelDisp z.1 z'.1‖ ^ 2 + ‖pairRelDisp z.2 z'.2‖ ^ 2) := by
  rw [rkAnalyticPathAction_def]; rcases h with h | h <;> simp [h]

omit [InnerProductSpace ℝ E] in
/-- Exact identity relating `gwCost z.1 z.2 z'.1 z'.2` and the squared difference of relative
displacement norms `(‖pairRelDisp z.2 z'.2‖ - ‖pairRelDisp z.1 z'.1‖) ^ 2`. -/
theorem gwCost_eq_relDisp_norm_sub_sq (z z' : E × E) :
    gwCost z.1 z.2 z'.1 z'.2 =
      (‖pairRelDisp z.2 z'.2‖ - ‖pairRelDisp z.1 z'.1‖) ^ 2 := by
  rw [gwCost_def, pairRelDisp_def, pairRelDisp_def, dist_eq_norm, dist_eq_norm]; ring

/-- Lower bound on `rkAnalyticPathAction lam z z'` in terms of the barycenter displacement and
radial distortion `(‖q₁‖ - ‖q₀‖) ^ 2` for $\lambda \ge 0$. -/
theorem rkAnalyticPathAction_ge_radial_sq {lam : ℝ} (hlam : 0 ≤ lam) (z z' : E × E) :
    ‖pairBarycenter z.2 z'.2 - pairBarycenter z.1 z'.1‖ ^ 2 +
        (1 / 4 + lam) * (‖pairRelDisp z.2 z'.2‖ - ‖pairRelDisp z.1 z'.1‖) ^ 2 ≤
      rkAnalyticPathAction lam z z' := by
  rw [rkAnalyticPathAction_def]
  have hcos := Real.cos_le_one
    (rkParamK lam * pairRelAngle (pairRelDisp z.1 z'.1) (pairRelDisp z.2 z'.2))
  have hr : 0 ≤ 2 * ‖pairRelDisp z.1 z'.1‖ * ‖pairRelDisp z.2 z'.2‖ := by positivity
  linarith [mul_le_mul_of_nonneg_left (show (‖pairRelDisp z.2 z'.2‖ - ‖pairRelDisp z.1 z'.1‖) ^ 2 ≤
      ‖pairRelDisp z.1 z'.1‖ ^ 2 + ‖pairRelDisp z.2 z'.2‖ ^ 2 -
        2 * ‖pairRelDisp z.1 z'.1‖ * ‖pairRelDisp z.2 z'.2‖ *
          Real.cos (rkParamK lam * pairRelAngle (pairRelDisp z.1 z'.1) (pairRelDisp z.2 z'.2)) by
      nlinarith) (by linarith : 0 ≤ 1 / 4 + lam)]

/-- For $\lambda \ge 0$,
`(1 / 4 + lam) * gwCost z.1 z.2 z'.1 z'.2 ≤ rkAnalyticPathAction lam z z'`. -/
theorem gwCost_mul_le_rkAnalyticPathAction {lam : ℝ} (hlam : 0 ≤ lam) (z z' : E × E) :
    (1 / 4 + lam) * gwCost z.1 z.2 z'.1 z'.2 ≤ rkAnalyticPathAction lam z z' := by
  rw [gwCost_eq_relDisp_norm_sub_sq]
  linarith [rkAnalyticPathAction_ge_radial_sq hlam z z',
    sq_nonneg ‖pairBarycenter z.2 z'.2 - pairBarycenter z.1 z'.1‖]

/-- Non-negativity of `rkAnalyticPathAction lam z z'` for $\lambda \ge 0$. -/
theorem rkAnalyticPathAction_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (z z' : E × E) :
    0 ≤ rkAnalyticPathAction lam z z' :=
  (by rw [gwCost_def]; positivity : 0 ≤ (1 / 4 + lam) * gwCost z.1 z.2 z'.1 z'.2).trans
    (gwCost_mul_le_rkAnalyticPathAction hlam z z')

end AnalyticPathAction

end Papers.arxiv_2609_20008
