module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "State-space models
   through the lens of ensemble control", arXiv:2603.13587v1, https://arxiv.org/abs/2603.13587.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13587.PontryaginDefs

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Needle Variation State Estimates for Ensemble Problem $(\mathbf{P})$

Joint measurability of state/gradient data along `(u_star, x_star)`, truncated Carath'eodory
needle systems, and uniform `L^∞` and `W^{1,1}` state perturbation bounds for Theorem 3.1
(`arXiv:2603.13587v1`, `main.tex:507-549`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_13587.needle_b_trunc_car`.
* `Papers.arxiv_2603_13587.needle_state_estimates`.
-/

public section

namespace Papers.arxiv_2603_13587

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal Interval InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 3. Needle Variations, Adjoint Construction, and Maximum Principle for $(\mathbf{P})$ -/

/-- Joint measurability `(t, ω) ↦ x(t, ω)` of an admissible state trajectory.
-/
lemma measurable_joint_state {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : EnsembleProblem n m Ω} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsAdmissiblePair P u x) :
    Measurable (fun q : Icc 0 P.T × Ω ↦ x q.1.1 q.2) := by
  have hx' := isAdmissiblePair_iff.mp hx
  have hs' := isEnsembleSolution_iff.mp hx'.2.2.1
  exact measurable_of_continuousOn_measurable P.hT x
    (fun ω ↦ uIcc_of_le P.hT.le ▸ (hs'.1 ω).continuousOn) hx'.2.1

/-- Measurability of the subtype-valued control map `t ↦ ⟨u t, _⟩` on `[0, P.T]`.
-/
lemma measurable_u_sub {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : EnsembleProblem n m Ω} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : IsAdmissibleControl P u) :
    Measurable (fun t : Icc 0 P.T ↦
      (⟨u t.1, (isAdmissibleControl_iff.mp hu).2 t.1 t.2⟩ : ↥P.U)) :=
  Measurable.subtype_mk (f := fun t : Icc 0 P.T ↦ u t.1) (isAdmissibleControl_iff.mp hu).1

/-- Constant controls taking values in `P.U` are admissible.
-/
lemma isAdmissibleControl_const {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) {v : EuclideanSpace ℝ (Fin m)} (hv : v ∈ P.U) :
    IsAdmissibleControl P (fun _ ↦ v) :=
  isAdmissibleControl_iff.mpr ⟨measurable_const, fun _ _ ↦ hv⟩

/-- Joint measurability of `(t, ω) ↦ D_x b(t, x*(t, ω), u*(t), ω)`.
-/
lemma measurable_fderiv_b_star {n m : ℕ} {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {P : EnsembleProblem n m Ω} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {x_star : ℝ → Ω → EuclideanSpace ℝ (Fin n)} {δ M : ℝ} {θ : ℝ → ℝ}
    (hA : EnsemblePMPAssumption P u_star x_star δ M θ)
    (hx_adm : IsAdmissiblePair P u_star x_star) :
    Measurable (fun q : Icc 0 P.T × Ω ↦
      fderiv ℝ (fun y ↦ P.b q.1.1 y (u_star q.1.1) q.2) (x_star q.1.1 q.2)) := by
  have hu' := isAdmissibleControl_iff.mp (isAdmissiblePair_iff.mp hx_adm).1
  have hxm := measurable_joint_state hx_adm
  have hum := measurable_u_sub (isAdmissiblePair_iff.mp hx_adm).1
  exact measurable_fderiv_eval_param (fun (q : Icc 0 P.T × Ω) y ↦ P.b q.1.1 y (u_star q.1.1) q.2)
    (fun q ↦ x_star q.1.1 q.2)
    (fun _ ↦ hA.measurable_b.comp (measurable_fst.prodMk
      ((hxm.add measurable_const).prodMk ((hum.comp measurable_fst).prodMk measurable_snd))))
    (fun q ↦ ((hA.contDiff_x_b q.1.1 q.1.2 q.2 (u_star q.1.1)
      (hu'.2 q.1.1 q.1.2)).differentiableOn one_ne_zero _
        (Metric.mem_ball_self hA.hδ_pos)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hA.hδ_pos)))

/-- Joint measurability of `(t, ω) ↦ ∇_x L(t, x*(t, ω), u*(t), ω)`.
-/
lemma measurable_gradient_L_star {n m : ℕ} {Ω : Type*} [MetricSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {P : EnsembleProblem n m Ω}
    {u_star : ℝ → EuclideanSpace ℝ (Fin m)} {x_star : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    {δ M : ℝ} {θ : ℝ → ℝ} (hA : EnsemblePMPAssumption P u_star x_star δ M θ)
    (hx_adm : IsAdmissiblePair P u_star x_star) :
    Measurable (fun q : Icc 0 P.T × Ω ↦
      gradient (fun y ↦ P.L q.1.1 y (u_star q.1.1) q.2) (x_star q.1.1 q.2)) := by
  have hu' := isAdmissibleControl_iff.mp (isAdmissiblePair_iff.mp hx_adm).1
  have hxm := measurable_joint_state hx_adm
  have hum := measurable_u_sub (isAdmissiblePair_iff.mp hx_adm).1
  exact measurable_gradient_param (fun (q : Icc 0 P.T × Ω) y ↦ P.L q.1.1 y (u_star q.1.1) q.2)
    (fun q ↦ x_star q.1.1 q.2)
    (fun _ ↦ hA.measurable_L.comp (measurable_fst.prodMk
      ((hxm.add measurable_const).prodMk ((hum.comp measurable_fst).prodMk measurable_snd))))
    (fun q ↦ ((hA.contDiff_x_L q.1.1 q.1.2 q.2 (u_star q.1.1)
      (hu'.2 q.1.1 q.1.2)).differentiableOn one_ne_zero _
        (Metric.mem_ball_self hA.hδ_pos)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hA.hδ_pos)))

/-- Interval integrability of ensemble expectations of bounded measurable functions.
-/
lemma intervalIntegrable_avg_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T C : ℝ} (hT : 0 < T) (F : Icc 0 T × Ω → ℝ)
    (hF_m : Measurable F) (hF_bd : ∀ q, |F q| ≤ C) :
    IntervalIntegrable (fun t ↦ ∫ ω, F (Set.projIcc 0 T hT.le t, ω) ∂μ) volume 0 T := by
  have hprod : Integrable (fun q : ℝ × Ω ↦ F (Set.projIcc 0 T hT.le q.1, q.2))
      ((volume.restrict (Ioc 0 T)).prod μ) :=
    Integrable.of_bound ((hF_m.comp (((continuous_projIcc (h := hT.le)).measurable.comp
      measurable_fst).prodMk measurable_snd)).stronglyMeasurable.aestronglyMeasurable) C
      (Eventually.of_forall fun q ↦ hF_bd _)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hprod.integral_prod_left

/-- Quadratic Taylor remainder bound for real-valued `C¹` functions with Lipschitz gradient.
-/
lemma mvt_linearized_grad_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {x₀ y : E} {δ M : ℝ}
    (hM : 0 ≤ M) (hy_ball : y ∈ Metric.ball x₀ δ)
    (hdiff : ContDiffOn ℝ 1 φ (Metric.ball x₀ δ))
    (hlip : ∀ z ∈ Metric.ball x₀ δ, ‖gradient φ z - gradient φ x₀‖ ≤ M * ‖z - x₀‖) :
    |φ y - φ x₀ - fderiv ℝ φ x₀ (y - x₀)| ≤ M * ‖y - x₀‖ ^ 2 :=
  mvt_linearized_ball hM hy_ball hdiff fun z hz ↦ by
    rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E).symm, map_sub]
    exact hlip z hz

/-- Measurability of `a ↦ radialProj (c a) r (x a)` for measurable `c` and `x`.
-/
lemma measurable_radialProj_pair {n : ℕ} {α : Type*} [MeasurableSpace α]
    {r : ℝ} (hr : 0 < r) {c x : α → EuclideanSpace ℝ (Fin n)}
    (hc : Measurable c) (hx : Measurable x) :
    Measurable (fun a ↦ radialProj (c a) r (x a)) := by
  have h1 : (fun a ↦ radialProj (c a) r (x a)) =
      fun a ↦ c a + radialProj (0 : EuclideanSpace ℝ (Fin n)) r (x a - c a) :=
    funext fun a ↦ radialProj_eq_add_zero (c a) r (x a)
  rw [h1]
  exact hc.add ((radialProj_lipschitz (0 : EuclideanSpace ℝ (Fin n)) hr).continuous.measurable.comp
    (hx.sub hc))

/-- Measurability of `P.b` composed with radial projection onto the `δ/2`-tube.
-/
lemma measurable_b_radial_comp {n m : ℕ} {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {P : EnsembleProblem n m Ω} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {x_star : ℝ → Ω → EuclideanSpace ℝ (Fin n)} {δ M : ℝ} {θ : ℝ → ℝ}
    (hA : EnsemblePMPAssumption P u_star x_star δ M θ)
    (hx_joint : Measurable (fun q : Icc 0 P.T × Ω ↦ x_star q.1.1 q.2))
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControl P u)
    {α : Type*} [MeasurableSpace α] (t_fn : α → Icc 0 P.T) (ω_fn : α → Ω)
    (ht_m : Measurable t_fn) (hω_m : Measurable ω_fn)
    (x_fn : α → EuclideanSpace ℝ (Fin n)) (hx_m : Measurable x_fn) :
    Measurable (fun a ↦ P.b (t_fn a).1 (radialProj (x_star (t_fn a).1 (ω_fn a)) (δ / 2)
      (x_fn a)) (u (t_fn a).1) (ω_fn a)) := by
  have hu' := isAdmissibleControl_iff.mp hu
  have hu_meas : Measurable (fun t : Icc 0 P.T ↦ (⟨u t.1, hu'.2 t.1 t.2⟩ : ↥P.U)) :=
    Measurable.subtype_mk (f := fun t : Icc 0 P.T ↦ u t.1) hu'.1
  have hrad : Measurable (fun a ↦
      radialProj (x_star (t_fn a).1 (ω_fn a)) (δ / 2) (x_fn a)) :=
    measurable_radialProj_pair (half_pos hA.hδ_pos) (hx_joint.comp (ht_m.prodMk hω_m)) hx_m
  let g : α → Icc 0 P.T × EuclideanSpace ℝ (Fin n) × ↥P.U × Ω :=
    fun a ↦ (t_fn a, radialProj (x_star (t_fn a).1 (ω_fn a)) (δ / 2) (x_fn a),
      ⟨u (t_fn a).1, hu'.2 (t_fn a).1 (t_fn a).2⟩, ω_fn a)
  have hg : Measurable g := ht_m.prodMk (hrad.prodMk ((hu_meas.comp ht_m).prodMk hω_m))
  exact hA.measurable_b.comp hg

/-- Truncated needle-perturbed drift satisfies Carath'eodory-Lipschitz hypotheses on `[0, P.T]`.
-/
lemma needle_b_trunc_car {n m : ℕ} {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {P : EnsembleProblem n m Ω} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {x_star : ℝ → Ω → EuclideanSpace ℝ (Fin n)} {δ M : ℝ} {θ : ℝ → ℝ}
    (hA : EnsemblePMPAssumption P u_star x_star δ M θ)
    (hx_adm : IsAdmissiblePair P u_star x_star) (u : ℝ → EuclideanSpace ℝ (Fin m))
    (hu : IsAdmissibleControl P u) :
    ∀ ω, ODE.IsCaratheodoryLipschitzOn
      (fun t x ↦ P.b t (radialProj (x_star t ω) (δ / 2) x) (u t) ω) 0 P.T (fun _ ↦ M) := by
  have hT := P.hT
  have hx_adm' := isAdmissiblePair_iff.mp hx_adm
  have hx_sol' := isEnsembleSolution_iff.mp hx_adm'.2.2.1
  have hu' := isAdmissibleControl_iff.mp hu
  have hx_joint : Measurable (fun q : Icc 0 P.T × Ω ↦ x_star q.1.1 q.2) :=
    measurable_of_continuousOn_measurable hT x_star
      (fun ω ↦ uIcc_of_le hT.le ▸ (hx_sol'.1 ω).continuousOn) hx_adm'.2.1
  have hball (ω : Ω) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
      radialProj (x_star t ω) (δ / 2) z ∈ Metric.ball (x_star t ω) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (radialProj_norm_le _ (half_pos hA.hδ_pos).le _).trans_lt (half_lt_self hA.hδ_pos)
  have hmeas_x (ω : Ω) (z : EuclideanSpace ℝ (Fin n)) :
      AEStronglyMeasurable (fun t ↦ P.b t (radialProj (x_star t ω) (δ / 2) z) (u t) ω)
        (volume.restrict (Icc 0 P.T)) := by
    have hm : Measurable (fun t : Icc 0 P.T ↦
        P.b t.1 (radialProj (x_star t.1 ω) (δ / 2) z) (u t.1) ω) :=
      measurable_b_radial_comp hA hx_joint hu id (fun _ ↦ ω) measurable_id
        measurable_const (fun _ ↦ z) measurable_const
    have hproj : Continuous (Set.projIcc 0 P.T hT.le) := continuous_projIcc
    exact (hm.comp hproj.measurable).stronglyMeasurable.aestronglyMeasurable.congr (by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun t ht ↦ by simp [Set.projIcc_of_mem hT.le ht])
  intro ω
  refine ⟨hT.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall (fun _ ↦ hA.hM_pos.le), hmeas_x ω, ?_, ?_⟩
  · refine IntegrableOn.of_bound measure_Icc_lt_top (hmeas_x ω 0) M ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun t ht ↦ hA.bound_b t ht ω _ (hball ω t 0) (u t) (hu'.2 t ht)
  · rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht x y ↦ ?_
    calc ‖P.b t (radialProj (x_star t ω) (δ / 2) x) (u t) ω -
          P.b t (radialProj (x_star t ω) (δ / 2) y) (u t) ω‖
        ≤ M * (‖radialProj (x_star t ω) (δ / 2) x -
            radialProj (x_star t ω) (δ / 2) y‖ + ‖u t - u t‖) :=
          hA.lip_b t ht ω _ (hball ω t x) _ (hball ω t y) (u t) (hu'.2 t ht) (u t) (hu'.2 t ht)
      _ ≤ M * ‖x - y‖ := by
          simp only [sub_self, norm_zero, add_zero]
          refine mul_le_mul_of_nonneg_left ?_ hA.hM_pos.le
          simpa [dist_eq_norm] using
            (radialProj_lipschitz (x_star t ω) (half_pos hA.hδ_pos)).dist_le_mul x y

/-- State `L^∞` and `W^{1,1}` sensitivity estimates for a needle control perturbation.
-/
lemma needle_state_estimates {n m : ℕ} {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {P : EnsembleProblem n m Ω} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {x_star : ℝ → Ω → EuclideanSpace ℝ (Fin n)} {δ M : ℝ} {θ : ℝ → ℝ}
    (hA : EnsemblePMPAssumption P u_star x_star δ M θ)
    (hx_adm : IsAdmissiblePair P u_star x_star) {τ : ℝ} (hτ : τ ∈ Ioo 0 P.T)
    {v : EuclideanSpace ℝ (Fin m)} (hv : v ∈ P.U)
    {ε : ℝ} (_hε_pos : 0 < ε) (hε_left : 0 ≤ τ - ε)
    (hε_small : 2 * M * Real.exp (M * P.T) * ε ≤ δ / 2) :
    let u_ε := needleControl u_star τ ε v
    let hu_ε := isAdmissibleControl_needle P u_star ((isAdmissiblePair_iff.mp hx_adm).1) τ ε hv
    let hb_car := needle_b_trunc_car hA hx_adm u_ε hu_ε
    let x_ε : ℝ → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦ (hb_car ω).forwardSol (P.x₀ ω) t
    IsAdmissiblePair P u_ε x_ε ∧
      (∀ ω, ∀ t ∈ Icc 0 (τ - ε), x_ε t ω = x_star t ω) ∧
      (∀ ω, ∀ t ∈ Icc 0 P.T, ‖x_ε t ω - x_star t ω‖ ≤ 2 * M * Real.exp (M * P.T) * ε) ∧
      (∀ ω, w11Norm P.T (fun t ↦ x_star t ω - x_ε t ω) ≤
        2 * M * (1 + (P.T + M * P.T) * Real.exp (M * P.T)) * ε) := by
  intro u_ε hu_ε hb_car x_ε
  have hT := P.hT
  have hx_adm' := isAdmissiblePair_iff.mp hx_adm
  have hx_sol' := isEnsembleSolution_iff.mp hx_adm'.2.2.1
  have hu_star' := isAdmissibleControl_iff.mp hx_adm'.1
  have hu_ε' := isAdmissibleControl_iff.mp hu_ε
  have hx_joint := measurable_joint_state hx_adm
  have hball (ω : Ω) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
      radialProj (x_star t ω) (δ / 2) z ∈ Metric.ball (x_star t ω) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (radialProj_norm_le _ (half_pos hA.hδ_pos).le _).trans_lt (half_lt_self hA.hδ_pos)
  have hx_meas : ∀ t ∈ Icc 0 P.T, Measurable (fun ω ↦ x_ε t ω) :=
    measurable_forwardSol_param hT hA.hM_pos.le
      (fun t x ω ↦ P.b t (radialProj (x_star t ω) (δ / 2) x) (u_ε t) ω) P.x₀ P.hx₀_meas
      (measurable_b_radial_comp hA hx_joint hu_ε
        (fun q : Icc 0 P.T × EuclideanSpace ℝ (Fin n) × Ω ↦ q.1)
        (fun q ↦ q.2.2) measurable_fst (measurable_snd.comp measurable_snd)
        (fun q ↦ q.2.1) (measurable_fst.comp measurable_snd))
      (fun t ht x ω ↦ hA.bound_b t ht ω _ (hball ω t x) (u_ε t) (hu_ε'.2 t ht))
      (fun t ht x y ω ↦ (hA.lip_b t ht ω _ (hball ω t x) _ (hball ω t y) (u_ε t) (hu_ε'.2 t ht)
        (u_ε t) (hu_ε'.2 t ht)).trans (by
          simp only [sub_self, norm_zero, add_zero]
          exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using
            (radialProj_lipschitz (x_star t ω) (half_pos hA.hδ_pos)).dist_le_mul x y)
            hA.hM_pos.le))
      hb_car
  have hx_star_int (ω : Ω) :
      IntegrableOn (fun s ↦ P.b s (x_star s ω) (u_star s) ω) (Icc 0 P.T) := by
    refine IntegrableOn.of_bound measure_Icc_lt_top
      ((aestronglyMeasurable_deriv (f := fun t ↦ x_star t ω)
        (μ := volume.restrict (Icc 0 P.T))).congr
        ((hx_sol'.2.2 ω).mono fun s hs ↦ hs.deriv)) M ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun s hs ↦
      hA.bound_b s hs ω _ (Metric.mem_ball_self hA.hδ_pos) (u_star s) (hu_star'.2 s hs)
  have hx_star_eq (ω : Ω) : ∀ t ∈ Icc 0 P.T,
      x_star t ω = P.x₀ ω + ∫ s in (0 : ℝ)..t, P.b s (x_star s ω) (u_star s) ω := fun t ht ↦ by
    simpa only [hx_sol'.2.1 ω] using
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT.le (hx_star_int ω)).mp ⟨hx_sol'.1 ω, hx_sol'.2.2 ω⟩ t ht
  have hgr (ω : Ω) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
      ‖x_ε t ω - x_star t ω‖ ≤
        (∫ s in (0 : ℝ)..t,
          ‖P.b s (radialProj (x_star s ω) (δ / 2) (x_star s ω)) (u_ε s) ω -
            P.b s (x_star s ω) (u_star s) ω‖) * Real.exp (M * P.T) := by
    have hgr0 := ODE.norm_sub_le_of_eq_add_intervalIntegral
      (f₂ := fun s _ ↦ P.b s (x_star s ω) (u_star s) ω) (hb_car ω)
      ((hb_car ω).continuousOn_forwardSol (P.x₀ ω))
      (uIcc_of_le hT.le ▸ (hx_sol'.1 ω).continuousOn) (hx_star_int ω)
      (fun r hr ↦ by rw [(hb_car ω).forwardSol_initial]; exact
        (hb_car ω).forwardSol_eq_add_intervalIntegral (P.x₀ ω) r hr)
      (fun r hr ↦ by rw [hx_sol'.2.1 ω]; exact hx_star_eq ω r hr) t ht
    rw [(hb_car ω).forwardSol_initial, hx_sol'.2.1 ω, sub_self, norm_zero, zero_add] at hgr0
    have hexp_le : Real.exp (∫ _ in (0 : ℝ)..t, (M : ℝ)) ≤ Real.exp (M * P.T) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t M, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left ht.2 hA.hM_pos.le
    exact hgr0.trans (mul_le_mul_of_nonneg_left hexp_le
      (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _))
  have hind_int (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable
      (Set.indicator (Ioc (τ - ε) τ) (fun _ ↦ 2 * M)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ioc)
  have hind_full : (∫ s in (0 : ℝ)..P.T,
      Set.indicator (Ioc (τ - ε) τ) (fun _ ↦ 2 * M) s) = 2 * M * ε := by
    rw [intervalIntegral.integral_of_le hT.le,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Ioc_subset_Ioc hε_left hτ.2.le),
      MeasureTheory.setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le (by linarith : τ - ε ≤ τ), sub_sub_cancel, mul_comm]
  have hclose : ∀ ω, ∀ t ∈ Icc 0 P.T,
      ‖x_ε t ω - x_star t ω‖ ≤ 2 * M * Real.exp (M * P.T) * ε := fun ω t ht ↦ by
    have hint_d : IntervalIntegrable (fun s ↦
        ‖P.b s (radialProj (x_star s ω) (δ / 2) (x_star s ω)) (u_ε s) ω -
          P.b s (x_star s ω) (u_star s) ω‖) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (MeasureTheory.IntegrableOn.mono_set
          (((hb_car ω).integrableOn_comp (uIcc_of_le hT.le ▸ (hx_sol'.1 ω).continuousOn)).sub
            (hx_star_int ω)).norm (Icc_subset_Icc_right ht.2))
    have hdiff_le : (∫ s in (0 : ℝ)..t,
        ‖P.b s (radialProj (x_star s ω) (δ / 2) (x_star s ω)) (u_ε s) ω -
          P.b s (x_star s ω) (u_star s) ω‖) ≤ 2 * M * ε := by
      refine (intervalIntegral.integral_mono_on ht.1 hint_d (hind_int t ht.1) fun s hs ↦ ?_).trans
        ((intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Eventually.of_forall fun _ ↦
            Set.indicator_nonneg (fun _ _ ↦ by linarith [hA.hM_pos]) _)
          (hind_int P.T hT.le)).trans_eq hind_full)
      have hsT : s ∈ Icc 0 P.T := ⟨hs.1, hs.2.trans ht.2⟩
      rw [radialProj_eq_self (by simp [(half_pos hA.hδ_pos).le])]
      by_cases hmem : s ∈ Ioc (τ - ε) τ
      · simp only [Set.indicator_of_mem hmem, u_ε, needleControl_of_mem _ _ hmem]
        exact (norm_sub_le _ _).trans ((add_le_add
          (hA.bound_b s hsT ω (x_star s ω) (Metric.mem_ball_self hA.hδ_pos) v hv)
          (hA.bound_b s hsT ω (x_star s ω) (Metric.mem_ball_self hA.hδ_pos) (u_star s)
            (hu_star'.2 s hsT))).trans_eq (by ring))
      · simp only [Set.indicator_of_notMem hmem, u_ε, needleControl_of_notMem _ _ hmem,
          sub_self, norm_zero, le_rfl]
    exact (hgr ω ht).trans ((mul_le_mul_of_nonneg_right hdiff_le (Real.exp_nonneg _)).trans_eq
      (by ring))
  have hsol_orig (ω : Ω) : ∀ t ∈ Icc 0 P.T,
      x_ε t ω = P.x₀ ω + ∫ s in (0 : ℝ)..t, P.b s (x_ε s ω) (u_ε s) ω := fun t ht ↦ by
    dsimp only [x_ε]; rw [(hb_car ω).forwardSol_eq_add_intervalIntegral (P.x₀ ω) t ht]
    exact congrArg _ (intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      rw [radialProj_eq_self ((hclose ω s ⟨hs.1, hs.2.trans ht.2⟩).trans hε_small)])
  have hxε_b_int (ω : Ω) : IntegrableOn (fun s ↦ P.b s (x_ε s ω) (u_ε s) ω) (Icc 0 P.T) :=
    ((hb_car ω).integrableOn_comp ((hb_car ω).continuousOn_forwardSol (P.x₀ ω))).congr_fun
      (fun s hs ↦ by dsimp only [x_ε]; rw [radialProj_eq_self ((hclose ω s hs).trans hε_small)])
      measurableSet_Icc
  have hx_sol_eps : IsEnsembleSolution P u_ε x_ε := by
    rw [isEnsembleSolution_iff]
    refine ⟨fun ω ↦ (hb_car ω).absolutelyContinuousOnInterval_forwardSol (P.x₀ ω),
      fun ω ↦ (hb_car ω).forwardSol_initial (P.x₀ ω), fun ω ↦ ?_⟩
    exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT.le (hxε_b_int ω)).mpr fun t ht ↦ by
        rw [show x_ε 0 ω = P.x₀ ω from (hb_car ω).forwardSol_initial (P.x₀ ω)]
        exact hsol_orig ω t ht).2
  have hadm_eps : IsAdmissiblePair P u_ε x_ε :=
    isAdmissiblePair_iff.mpr ⟨hu_ε, hx_meas, hx_sol_eps, fun ω y hy_ac hy_0 hy_deriv ↦
      first_exit_uniqueness hT hA.hδ_pos hA.hM_pos.le
        (uIcc_of_le hT.le ▸ (hx_sol'.1 ω).continuousOn) (hx_sol'.2.1 ω)
        ((hb_car ω).continuousOn_forwardSol (P.x₀ ω)) (fun t ht ↦ (hclose ω t ht).trans hε_small)
        (hsol_orig ω) (hxε_b_int ω) hy_ac hy_0 hy_deriv
        (fun t ht z hz ↦ hA.bound_b t ht ω z hz (u_ε t) (hu_ε'.2 t ht))
        (fun t ht z₁ hz₁ z₂ hz₂ ↦ by
          simpa using hA.lip_b t ht ω z₁ hz₁ z₂ hz₂ (u_ε t) (hu_ε'.2 t ht) (u_ε t)
            (hu_ε'.2 t ht))⟩
  have hleft_eq : ∀ ω, ∀ t ∈ Icc 0 (τ - ε), x_ε t ω = x_star t ω := fun ω t ht ↦ by
    have hgr_t := hgr ω ⟨ht.1, ht.2.trans (by linarith [hτ.2])⟩
    have hzero : (∫ s in (0 : ℝ)..t,
        ‖P.b s (radialProj (x_star s ω) (δ / 2) (x_star s ω)) (u_ε s) ω -
          P.b s (x_star s ω) (u_star s) ω‖) = 0 := by
      trans ∫ _ in (0 : ℝ)..t, (0 : ℝ)
      · refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        have hnot : s ∉ Ioc (τ - ε) τ := fun hmem ↦ not_lt.mpr (hs.2.trans ht.2) hmem.1
        rw [radialProj_eq_self (by simp [(half_pos hA.hδ_pos).le])]
        simp [u_ε, hnot]
      · exact intervalIntegral.integral_zero
    rw [hzero, zero_mul] at hgr_t; exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr_t)
  have hw11 : ∀ ω, w11Norm P.T (fun t ↦ x_star t ω - x_ε t ω) ≤
      2 * M * (1 + (P.T + M * P.T) * Real.exp (M * P.T)) * ε := fun ω ↦ by
    rw [w11Norm_def]
    have hnorm_cont : ContinuousOn (fun t ↦ ‖x_star t ω - x_ε t ω‖) (Icc 0 P.T) :=
      ((uIcc_of_le hT.le ▸ (hx_sol'.1 ω).continuousOn).sub
        ((hb_car ω).continuousOn_forwardSol (P.x₀ ω))).norm
    have hint1 : (∫ t in (0 : ℝ)..P.T, ‖x_star t ω - x_ε t ω‖) ≤
        2 * M * P.T * Real.exp (M * P.T) * ε :=
      (intervalIntegral.integral_mono_on hT.le (hnorm_cont.intervalIntegrable_of_Icc hT.le)
        intervalIntegrable_const fun t ht ↦ by rw [norm_sub_rev]; exact hclose ω t ht).trans_eq
        (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring)
    have hae_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 P.T),
        deriv (fun s ↦ x_star s ω - x_ε s ω) t =
          P.b t (x_star t ω) (u_star t) ω - P.b t (x_ε t ω) (u_ε t) ω := by
      filter_upwards [hx_sol'.2.2 ω, (isEnsembleSolution_iff.mp hx_sol_eps).2.2 ω] with t h1 h2
      exact (h1.sub h2).deriv
    have hderiv_int : IntervalIntegrable
        (fun t ↦ ‖deriv (fun s ↦ x_star s ω - x_ε s ω) t‖) volume 0 P.T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        (Integrable.congr ((hx_star_int ω).sub (hxε_b_int ω)).norm
          (hae_deriv.mono fun t ht ↦ by simp [ht]))
    let hbd_fn : ℝ → ℝ := fun t ↦
      Set.indicator (Ioc (τ - ε) τ) (fun _ ↦ 2 * M) t + M * (2 * M * Real.exp (M * P.T) * ε)
    have hpt2 : (fun t ↦ ‖deriv (fun s ↦ x_star s ω - x_ε s ω) t‖) ≤ᵐ[volume.restrict (Icc 0 P.T)]
        hbd_fn := by
      filter_upwards [hae_deriv, ae_restrict_mem measurableSet_Icc] with t ht htT
      rw [ht]
      have hxε_ball : x_ε t ω ∈ Metric.ball (x_star t ω) δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact (hclose ω t htT).trans_lt (hε_small.trans_lt (half_lt_self hA.hδ_pos))
      by_cases hmem : t ∈ Ioc (τ - ε) τ
      · simp only [hbd_fn, Set.indicator_of_mem hmem, u_ε, needleControl_of_mem _ _ hmem]
        have h1 : ‖P.b t (x_star t ω) (u_star t) ω - P.b t (x_ε t ω) v ω‖ ≤ 2 * M :=
          (norm_sub_le _ _).trans ((add_le_add
            (hA.bound_b t htT ω (x_star t ω) (Metric.mem_ball_self hA.hδ_pos) (u_star t)
              (hu_star'.2 t htT))
            (hA.bound_b t htT ω (x_ε t ω) hxε_ball v hv)).trans_eq (by ring))
        have hM := hA.hM_pos.le; have hε := _hε_pos.le
        exact le_add_of_le_of_nonneg h1 (by positivity)
      · simp only [hbd_fn, Set.indicator_of_notMem hmem, u_ε, needleControl_of_notMem _ _ hmem,
          zero_add]
        calc ‖P.b t (x_star t ω) (u_star t) ω - P.b t (x_ε t ω) (u_star t) ω‖
            ≤ M * (‖x_star t ω - x_ε t ω‖ + ‖u_star t - u_star t‖) :=
              hA.lip_b t htT ω _ (Metric.mem_ball_self hA.hδ_pos) _ hxε_ball
                (u_star t) (hu_star'.2 t htT) (u_star t) (hu_star'.2 t htT)
          _ ≤ M * (2 * M * Real.exp (M * P.T) * ε) := by
              simp only [sub_self, norm_zero, add_zero]
              exact mul_le_mul_of_nonneg_left ((norm_sub_rev _ _).trans_le (hclose ω t htT))
                hA.hM_pos.le
    have hint2 : (∫ t in (0 : ℝ)..P.T, ‖deriv (fun s ↦ x_star s ω - x_ε s ω) t‖) ≤
        2 * M * ε + 2 * M * (M * P.T * Real.exp (M * P.T)) * ε := by
      calc (∫ t in (0 : ℝ)..P.T, ‖deriv (fun s ↦ x_star s ω - x_ε s ω) t‖)
          ≤ ∫ t in (0 : ℝ)..P.T, hbd_fn t :=
            intervalIntegral.integral_mono_ae_restrict hT.le hderiv_int
              ((hind_int P.T hT.le).add intervalIntegrable_const) hpt2
        _ = 2 * M * ε + P.T * (M * (2 * M * Real.exp (M * P.T) * ε)) := by
            rw [intervalIntegral.integral_add (hind_int P.T hT.le) intervalIntegrable_const,
              hind_full, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        _ = 2 * M * ε + 2 * M * (M * P.T * Real.exp (M * P.T)) * ε := by ring
    linarith
  exact ⟨hadm_eps, hleft_eq, hclose, hw11⟩

end Papers.arxiv_2603_13587
