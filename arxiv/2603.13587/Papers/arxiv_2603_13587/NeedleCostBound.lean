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

public import Papers.arxiv_2603_13587.NeedleVariations

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Needle Cost Variation Inequality for Ensemble Problem $(\mathbf{P})$

Adjoint integration-by-parts duality and second-order remainder estimates bounding
`ensembleCost P u_ε x_ε - ensembleCost P u_star x_star` along needle variations in Section 3
(`arXiv:2603.13587v1`, `main.tex:507-549`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_13587.needle_cost_diff_le`.
-/

public section

namespace Papers.arxiv_2603_13587

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal Interval InnerProductSpace Matrix Matrix.Norms.L2Operator

/-- Second-order cost variation inequality for needle perturbations of `(u_star, x_star)`:
bounds `J(u_ε) - J(u_star)` by the integrated Hamiltonian increment, the terminal `g` Taylor
remainder, and `O(ε²)` error.
-/
theorem needle_cost_diff_le {n m : ℕ} {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {P : EnsembleProblem n m Ω} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {x_star p : ℝ → Ω → EuclideanSpace ℝ (Fin n)} {δ M : ℝ} {θ : ℝ → ℝ}
    (hA : EnsemblePMPAssumption P u_star x_star δ M θ)
    (hx_adm : IsAdmissiblePair P u_star x_star)
    (hp_adj : IsEnsembleAdjoint P u_star x_star p)
    (hp_meas : ∀ t ∈ Icc 0 P.T, Measurable (fun ω ↦ p t ω))
    (hp_bd : ∀ ω, ∀ t ∈ Icc 0 P.T, ‖p t ω‖ ≤ M * (1 + P.T) * Real.exp (M * P.T))
    {τ : ℝ} (hτ : τ ∈ Ioo 0 P.T) {v : EuclideanSpace ℝ (Fin m)} (hv : v ∈ P.U)
    {ε : ℝ} (hε : 0 < ε) (hε_left : 0 ≤ τ - ε)
    (hε_small : 2 * M * Real.exp (M * P.T) * ε ≤ δ / 2) :
    let u_ε := needleControl u_star τ ε v
    let hu_ε := isAdmissibleControl_needle P u_star ((isAdmissiblePair_iff.mp hx_adm).1) τ ε hv
    let x_ε : ℝ → Ω → EuclideanSpace ℝ (Fin n) :=
      fun t ω ↦ (needle_b_trunc_car hA hx_adm u_ε hu_ε ω).forwardSol (P.x₀ ω) t
    let M_p := M * (1 + P.T) * Real.exp (M * P.T)
    let C₀ := 2 * M * Real.exp (M * P.T)
    let K_rem := 2 * M * C₀ * (M_p + 1) + P.T * M * (M_p + 1) * C₀ ^ 2
    ensembleCost P u_ε x_ε - ensembleCost P u_star x_star ≤
      -(∫ s in (τ - ε)..τ,
        (ensembleHamiltonian P (x_star s) (p s) v s -
          ensembleHamiltonian P (x_star s) (p s) (u_star s) s)) +
      (∫ ω, (P.g (x_ε P.T ω) ω - P.g (x_star P.T ω) ω -
        fderiv ℝ (fun y ↦ P.g y ω) (x_star P.T ω) (x_ε P.T ω - x_star P.T ω)) ∂P.μ) +
      K_rem * ε ^ 2 := by
  intro u_ε hu_ε x_ε M_p C₀ K_rem
  have hT := P.hT
  have : IsProbabilityMeasure P.μ := P.isProb
  have hx_adm' := isAdmissiblePair_iff.mp hx_adm
  have hx_sol' := isEnsembleSolution_iff.mp hx_adm'.2.2.1
  have hu_star' := isAdmissibleControl_iff.mp hx_adm'.1
  have hu_ε' := isAdmissibleControl_iff.mp hu_ε
  have hp_adj' := isEnsembleAdjoint_iff.mp hp_adj
  have hMp_nn : 0 ≤ M_p := by
    dsimp [M_p]; have := hA.hM_pos.le; have := hT.le; positivity
  have hest := needle_state_estimates hA hx_adm hτ hv hε hε_left hε_small
  have hadm_ε := isAdmissiblePair_iff.mp hest.1
  have hsol_ε := isEnsembleSolution_iff.mp hadm_ε.2.2.1
  have hclose : ∀ ω, ∀ t ∈ Icc 0 P.T, ‖x_ε t ω - x_star t ω‖ ≤ C₀ * ε := hest.2.2.1
  have hxε_ball : ∀ ω, ∀ t ∈ Icc 0 P.T, x_ε t ω ∈ Metric.ball (x_star t ω) δ := fun ω t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hclose ω t ht).trans_lt (hε_small.trans_lt (half_lt_self hA.hδ_pos))
  have hx_joint : Measurable (fun q : Icc 0 P.T × Ω ↦ x_star q.1.1 q.2) :=
    measurable_of_continuousOn_measurable hT x_star
      (fun ω ↦ uIcc_of_le hT.le ▸ (hx_sol'.1 ω).continuousOn) hx_adm'.2.1
  have hxε_joint : Measurable (fun q : Icc 0 P.T × Ω ↦ x_ε q.1.1 q.2) :=
    measurable_of_continuousOn_measurable hT x_ε
      (fun ω ↦ uIcc_of_le hT.le ▸ (hsol_ε.1 ω).continuousOn) hadm_ε.2.1
  have hp_joint : Measurable (fun q : Icc 0 P.T × Ω ↦ p q.1.1 q.2) :=
    measurable_of_continuousOn_measurable hT p
      (fun ω ↦ uIcc_of_le hT.le ▸ (hp_adj'.1 ω).continuousOn) hp_meas
  have hu_star_m : Measurable (fun t : Icc 0 P.T ↦ (⟨u_star t.1, hu_star'.2 t.1 t.2⟩ : ↥P.U)) :=
    Measurable.subtype_mk (f := fun t : Icc 0 P.T ↦ u_star t.1) hu_star'.1
  have hu_ε_m : Measurable (fun t : Icc 0 P.T ↦ (⟨u_ε t.1, hu_ε'.2 t.1 t.2⟩ : ↥P.U)) :=
    Measurable.subtype_mk (f := fun t : Icc 0 P.T ↦ u_ε t.1) hu_ε'.1
  let proj := Set.projIcc 0 P.T hT.le
  have hproj_m : Measurable proj := (continuous_projIcc (a := (0 : ℝ)) (b := P.T)
    (h := hT.le)).measurable
  have hL_eps_joint :
      Measurable (fun q : Icc 0 P.T × Ω ↦ P.L q.1.1 (x_ε q.1.1 q.2) (u_ε q.1.1) q.2) :=
    hA.measurable_L.comp (measurable_fst.prodMk (hxε_joint.prodMk
      ((hu_ε_m.comp measurable_fst).prodMk measurable_snd)))
  have hL_star_joint : Measurable (fun q : Icc 0 P.T × Ω ↦
      P.L q.1.1 (x_star q.1.1 q.2) (u_star q.1.1) q.2) :=
    hA.measurable_L.comp (measurable_fst.prodMk (hx_joint.prodMk
      ((hu_star_m.comp measurable_fst).prodMk measurable_snd)))
  have hL_eps_int : IntervalIntegrable
      (fun t ↦ ∫ ω, P.L t (x_ε t ω) (u_ε t) ω ∂P.μ) volume 0 P.T := by
    have hprod : Integrable (fun q : ℝ × Ω ↦
        P.L (proj q.1).1 (x_ε (proj q.1).1 q.2) (u_ε (proj q.1).1) q.2)
        ((volume.restrict (Ioc 0 P.T)).prod P.μ) :=
      Integrable.of_bound
        ((hL_eps_joint.comp ((hproj_m.comp measurable_fst).prodMk
          measurable_snd)).stronglyMeasurable.aestronglyMeasurable) M
        (Eventually.of_forall fun q ↦ hA.bound_L (proj q.1).1 (proj q.1).2 q.2 _
          (hxε_ball q.2 (proj q.1).1 (proj q.1).2) _ (hu_ε'.2 (proj q.1).1 (proj q.1).2))
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr ?_
    exact IntegrableOn.congr_fun hprod.integral_prod_left
      (fun t ht ↦ by simp [proj, Set.projIcc_of_mem hT.le (Ioc_subset_Icc_self ht)])
      measurableSet_Ioc
  have hL_star_int : IntervalIntegrable
      (fun t ↦ ∫ ω, P.L t (x_star t ω) (u_star t) ω ∂P.μ) volume 0 P.T := by
    have hprod : Integrable (fun q : ℝ × Ω ↦
        P.L (proj q.1).1 (x_star (proj q.1).1 q.2) (u_star (proj q.1).1) q.2)
        ((volume.restrict (Ioc 0 P.T)).prod P.μ) :=
      Integrable.of_bound
        ((hL_star_joint.comp ((hproj_m.comp measurable_fst).prodMk
          measurable_snd)).stronglyMeasurable.aestronglyMeasurable) M
        (Eventually.of_forall fun q ↦ hA.bound_L (proj q.1).1 (proj q.1).2 q.2 _
          (Metric.mem_ball_self hA.hδ_pos) _ (hu_star'.2 (proj q.1).1 (proj q.1).2))
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr ?_
    exact IntegrableOn.congr_fun hprod.integral_prod_left
      (fun t ht ↦ by simp [proj, Set.projIcc_of_mem hT.le (Ioc_subset_Icc_self ht)])
      measurableSet_Ioc
  let ΔL (t : ℝ) (ω : Ω) : ℝ := P.L (proj t).1 (x_ε (proj t).1 ω) (u_ε (proj t).1) ω -
    P.L (proj t).1 (x_star (proj t).1 ω) (u_star (proj t).1) ω
  have hΔL_meas : AEStronglyMeasurable (Function.uncurry ΔL)
      ((volume.restrict (Ioc 0 P.T)).prod P.μ) :=
    (((hL_eps_joint.sub hL_star_joint).comp
      ((hproj_m.comp measurable_fst).prodMk
        measurable_snd)).stronglyMeasurable.aestronglyMeasurable)
  have hΔL_bd : ∀ t ∈ Ioc 0 P.T, ∀ ω, |ΔL t ω| ≤ 2 * M := fun t _ ω ↦ by
    have hb1 := hA.bound_L (proj t).1 (proj t).2 ω _ (hxε_ball ω _ (proj t).2) _
      (hu_ε'.2 _ (proj t).2)
    have hb2 := hA.bound_L (proj t).1 (proj t).2 ω _ (Metric.mem_ball_self hA.hδ_pos) _
      (hu_star'.2 _ (proj t).2)
    exact (abs_sub _ _).trans (by linarith)
  have hL_diff_eq : (∫ t in (0 : ℝ)..P.T, ∫ ω, P.L t (x_ε t ω) (u_ε t) ω ∂P.μ) -
      (∫ t in (0 : ℝ)..P.T, ∫ ω, P.L t (x_star t ω) (u_star t) ω ∂P.μ) =
      ∫ ω, (∫ t in (0 : ℝ)..P.T, ΔL t ω) ∂P.μ := by
    rw [← intervalIntegral.integral_sub hL_eps_int hL_star_int]
    have hcongr : EqOn (fun t ↦ (∫ ω, P.L t (x_ε t ω) (u_ε t) ω ∂P.μ) -
        ∫ ω, P.L t (x_star t ω) (u_star t) ω ∂P.μ) (fun t ↦ ∫ ω, ΔL t ω ∂P.μ) (uIcc 0 P.T) := by
      intro t ht
      rw [uIcc_of_le hT.le] at ht
      have hm1 : Integrable (fun ω ↦ P.L t (x_ε t ω) (u_ε t) ω) P.μ :=
        Integrable.of_bound
          ((hL_eps_joint.comp ((measurable_const (a := (⟨t, ht⟩ : Icc 0 P.T))).prodMk
            measurable_id)).aestronglyMeasurable) M
          (Eventually.of_forall fun ω ↦ hA.bound_L t ht ω _ (hxε_ball ω t ht) _ (hu_ε'.2 t ht))
      have hm2 : Integrable (fun ω ↦ P.L t (x_star t ω) (u_star t) ω) P.μ :=
        Integrable.of_bound
          ((hL_star_joint.comp ((measurable_const (a := (⟨t, ht⟩ : Icc 0 P.T))).prodMk
            measurable_id)).aestronglyMeasurable) M
          (Eventually.of_forall fun ω ↦ hA.bound_L t ht ω _ (Metric.mem_ball_self hA.hδ_pos) _
            (hu_star'.2 t ht))
      dsimp only
      rw [← integral_sub hm1 hm2]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp [ΔL, proj, Set.projIcc_of_mem hT.le ht]
    rw [intervalIntegral.integral_congr hcongr]
    exact fubini_Ioc_prob hT.le ΔL hΔL_meas hΔL_bd
  have hg_eps_int : Integrable (fun ω ↦ P.g (x_ε P.T ω) ω) P.μ :=
    Integrable.of_bound (hA.measurable_g.comp ((hadm_ε.2.1 P.T (right_mem_Icc.mpr hT.le)).prodMk
      measurable_id)).aestronglyMeasurable M (Eventually.of_forall fun ω ↦
        hA.bound_g ω _ (hxε_ball ω P.T (right_mem_Icc.mpr hT.le)))
  have hg_star_int : Integrable (fun ω ↦ P.g (x_star P.T ω) ω) P.μ :=
    Integrable.of_bound (hA.measurable_g.comp ((hx_adm'.2.1 P.T (right_mem_Icc.mpr hT.le)).prodMk
      measurable_id)).aestronglyMeasurable M (Eventually.of_forall fun ω ↦
        hA.bound_g ω _ (Metric.mem_ball_self hA.hδ_pos))
  have hg_diff_eq : (∫ ω, P.g (x_ε P.T ω) ω ∂P.μ) - (∫ ω, P.g (x_star P.T ω) ω ∂P.μ) =
      ∫ ω, (P.g (x_ε P.T ω) ω - P.g (x_star P.T ω) ω) ∂P.μ :=
    (integral_sub hg_eps_int hg_star_int).symm
  let r_g (ω : Ω) : ℝ := P.g (x_ε P.T ω) ω - P.g (x_star P.T ω) ω -
    fderiv ℝ (fun y ↦ P.g y ω) (x_star P.T ω) (x_ε P.T ω - x_star P.T ω)
  let φ_needle (t : ℝ) (ω : Ω) : ℝ :=
    (⟪p (proj t).1 ω, P.b (proj t).1 (x_star (proj t).1 ω) (u_ε (proj t).1) ω⟫_ℝ -
      P.L (proj t).1 (x_star (proj t).1 ω) (u_ε (proj t).1) ω) -
    (⟪p (proj t).1 ω, P.b (proj t).1 (x_star (proj t).1 ω) (u_star (proj t).1) ω⟫_ℝ -
      P.L (proj t).1 (x_star (proj t).1 ω) (u_star (proj t).1) ω)
  have hφ_n_meas : AEStronglyMeasurable (Function.uncurry φ_needle)
      ((volume.restrict (Ioc 0 P.T)).prod P.μ) := by
    have hb_e := hA.measurable_b.comp (measurable_fst.prodMk (hx_joint.prodMk
      ((hu_ε_m.comp measurable_fst).prodMk measurable_snd)))
    have hL_e := hA.measurable_L.comp (measurable_fst.prodMk (hx_joint.prodMk
      ((hu_ε_m.comp measurable_fst).prodMk measurable_snd)))
    have hb_s := hA.measurable_b.comp (measurable_fst.prodMk (hx_joint.prodMk
      ((hu_star_m.comp measurable_fst).prodMk measurable_snd)))
    have hL_s := hA.measurable_L.comp (measurable_fst.prodMk (hx_joint.prodMk
      ((hu_star_m.comp measurable_fst).prodMk measurable_snd)))
    have hj := ((continuous_inner.measurable.comp (hp_joint.prodMk hb_e)).sub hL_e).sub
      ((continuous_inner.measurable.comp (hp_joint.prodMk hb_s)).sub hL_s)
    exact (hj.comp ((hproj_m.comp measurable_fst).prodMk
      measurable_snd)).stronglyMeasurable.aestronglyMeasurable
  have hφ_n_bd : ∀ t ∈ Ioc 0 P.T, ∀ ω, |φ_needle t ω| ≤ 2 * (M_p * M + M) := fun t _ ω ↦ by
    have h1 : |⟪p (proj t).1 ω, P.b (proj t).1 (x_star (proj t).1 ω) (u_ε (proj t).1) ω⟫_ℝ -
        P.L (proj t).1 (x_star (proj t).1 ω) (u_ε (proj t).1) ω| ≤ M_p * M + M :=
      (abs_sub _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hp_bd ω _ (proj t).2) (hA.bound_b _ (proj t).2 ω _
          (Metric.mem_ball_self hA.hδ_pos) _ (hu_ε'.2 _ (proj t).2)) (norm_nonneg _)
          (by positivity)))
        (hA.bound_L _ (proj t).2 ω _ (Metric.mem_ball_self hA.hδ_pos) _ (hu_ε'.2 _ (proj t).2)))
    have h2 : |⟪p (proj t).1 ω, P.b (proj t).1 (x_star (proj t).1 ω) (u_star (proj t).1) ω⟫_ℝ -
        P.L (proj t).1 (x_star (proj t).1 ω) (u_star (proj t).1) ω| ≤ M_p * M + M :=
      (abs_sub _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hp_bd ω _ (proj t).2) (hA.bound_b _ (proj t).2 ω _
          (Metric.mem_ball_self hA.hδ_pos) _ (hu_star'.2 _ (proj t).2)) (norm_nonneg _)
          (by positivity)))
        (hA.bound_L _ (proj t).2 ω _ (Metric.mem_ball_self hA.hδ_pos) _
          (hu_star'.2 _ (proj t).2)))
    exact (abs_sub _ _).trans (by linarith)
  have hpt_ω (ω : Ω) : P.g (x_ε P.T ω) ω - P.g (x_star P.T ω) ω + ∫ t in (0 : ℝ)..P.T, ΔL t ω ≤
      -(∫ t in (0 : ℝ)..P.T, φ_needle t ω) + r_g ω + K_rem * ε ^ 2 := by
    let A_ω (t : ℝ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      fderiv ℝ (fun z ↦ P.b (proj t).1 z (u_star (proj t).1) ω) (x_star (proj t).1 ω)
    let g_ω (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
      -gradient (fun z ↦ P.L (proj t).1 z (u_star (proj t).1) ω) (x_star (proj t).1 ω)
    let y_ω (t : ℝ) : EuclideanSpace ℝ (Fin n) := x_ε t ω - x_star t ω
    let v_ω (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
      P.b (proj t).1 (x_ε (proj t).1 ω) (u_ε (proj t).1) ω -
        P.b (proj t).1 (x_star (proj t).1 ω) (u_star (proj t).1) ω - A_ω t (y_ω (proj t).1)
    have hA_m : AEStronglyMeasurable A_ω (volume.restrict (Icc 0 P.T)) := by
      have hAj : Measurable (fun q : Icc 0 P.T × Ω ↦
          fderiv ℝ (fun z ↦ P.b q.1.1 z (u_star q.1.1) q.2) (x_star q.1.1 q.2)) :=
        measurable_fderiv_eval_param (fun (q : Icc 0 P.T × Ω) z ↦ P.b q.1.1 z (u_star q.1.1) q.2)
          (fun (q : Icc 0 P.T × Ω) ↦ x_star q.1.1 q.2)
          (fun _ ↦ hA.measurable_b.comp (measurable_fst.prodMk
            ((hx_joint.add measurable_const).prodMk
              ((hu_star_m.comp measurable_fst).prodMk measurable_snd))))
          (fun q ↦ ((hA.contDiff_x_b q.1.1 q.1.2 q.2 (u_star q.1.1)
            (hu_star'.2 q.1.1 q.1.2)).differentiableOn one_ne_zero _
              (Metric.mem_ball_self hA.hδ_pos)).differentiableAt
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hA.hδ_pos)))
      exact (hAj.comp (hproj_m.prodMk
        measurable_const)).stronglyMeasurable.aestronglyMeasurable
    have hA_int : IntegrableOn (fun t ↦ ‖A_ω t‖) (Icc 0 P.T) :=
      IntegrableOn.of_bound measure_Icc_lt_top hA_m.norm M
        (Eventually.of_forall fun t ↦ by
          simpa using hA.bound_grad_b (proj t).1 (proj t).2 ω _ (Metric.mem_ball_self hA.hδ_pos)
            _ (hu_star'.2 (proj t).1 (proj t).2))
    have hg_m : AEStronglyMeasurable g_ω (volume.restrict (Icc 0 P.T)) := by
      have hLj : Measurable (fun q : Icc 0 P.T × Ω ↦
          gradient (fun z ↦ P.L q.1.1 z (u_star q.1.1) q.2) (x_star q.1.1 q.2)) :=
        measurable_gradient_param (fun (q : Icc 0 P.T × Ω) z ↦ P.L q.1.1 z (u_star q.1.1) q.2)
          (fun (q : Icc 0 P.T × Ω) ↦ x_star q.1.1 q.2)
          (fun _ ↦ hA.measurable_L.comp (measurable_fst.prodMk
            ((hx_joint.add measurable_const).prodMk
              ((hu_star_m.comp measurable_fst).prodMk measurable_snd))))
          (fun q ↦ ((hA.contDiff_x_L q.1.1 q.1.2 q.2 (u_star q.1.1)
            (hu_star'.2 q.1.1 q.1.2)).differentiableOn one_ne_zero _
              (Metric.mem_ball_self hA.hδ_pos)).differentiableAt
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hA.hδ_pos)))
      exact ((hLj.comp (hproj_m.prodMk
        measurable_const)).neg).stronglyMeasurable.aestronglyMeasurable
    have hg_int : IntegrableOn g_ω (Icc 0 P.T) :=
      IntegrableOn.of_bound measure_Icc_lt_top hg_m M
        (Eventually.of_forall fun t ↦ by
          rw [norm_neg]
          exact hA.bound_grad_L (proj t).1 (proj t).2 ω _ (Metric.mem_ball_self hA.hδ_pos)
            _ (hu_star'.2 (proj t).1 (proj t).2))
    have hb_e_m : AEStronglyMeasurable
        (fun t ↦ P.b (proj t).1 (x_ε (proj t).1 ω) (u_ε (proj t).1) ω)
        (volume.restrict (Icc 0 P.T)) :=
      ((hA.measurable_b.comp (measurable_fst.prodMk (hxε_joint.prodMk
        ((hu_ε_m.comp measurable_fst).prodMk measurable_snd)))).comp
        (hproj_m.prodMk measurable_const)).stronglyMeasurable.aestronglyMeasurable
    have hb_s_m : AEStronglyMeasurable
        (fun t ↦ P.b (proj t).1 (x_star (proj t).1 ω) (u_star (proj t).1) ω)
        (volume.restrict (Icc 0 P.T)) :=
      ((hA.measurable_b.comp (measurable_fst.prodMk (hx_joint.prodMk
        ((hu_star_m.comp measurable_fst).prodMk measurable_snd)))).comp
        (hproj_m.prodMk measurable_const)).stronglyMeasurable.aestronglyMeasurable
    have hy_cont : ContinuousOn y_ω (Icc 0 P.T) :=
      (uIcc_of_le hT.le ▸ (hsol_ε.1 ω).continuousOn).sub
        (uIcc_of_le hT.le ▸ (hx_sol'.1 ω).continuousOn)
    have hp_cont : ContinuousOn (fun t ↦ p t ω) (Icc 0 P.T) :=
      uIcc_of_le hT.le ▸ (hp_adj'.1 ω).continuousOn
    have hAy_int : IntegrableOn (fun t ↦ A_ω t (y_ω t)) (Icc 0 P.T) :=
      IntegrableOn.of_bound measure_Icc_lt_top
        (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          (hA_m.prodMk (hy_cont.aestronglyMeasurable measurableSet_Icc))) (M * (C₀ * ε))
        (by
          rw [ae_restrict_iff' measurableSet_Icc]
          exact Eventually.of_forall fun t ht ↦ (A_ω t).le_opNorm _ |>.trans
            (mul_le_mul (hA.bound_grad_b (proj t).1 (proj t).2 ω _ (Metric.mem_ball_self hA.hδ_pos)
              _ (hu_star'.2 _ (proj t).2)) (hclose ω t ht) (norm_nonneg _) hA.hM_pos.le))
    have hv_int : IntegrableOn v_ω (Icc 0 P.T) := by
      have hb_diff_int : IntegrableOn (fun t ↦
          P.b (proj t).1 (x_ε (proj t).1 ω) (u_ε (proj t).1) ω -
            P.b (proj t).1 (x_star (proj t).1 ω) (u_star (proj t).1) ω) (Icc 0 P.T) :=
        IntegrableOn.of_bound measure_Icc_lt_top (hb_e_m.sub hb_s_m) (2 * M)
          (Eventually.of_forall fun t ↦ by
            have hb1 := hA.bound_b _ (proj t).2 ω _ (hxε_ball ω _ (proj t).2) _
              (hu_ε'.2 _ (proj t).2)
            have hb2 := hA.bound_b _ (proj t).2 ω _ (Metric.mem_ball_self hA.hδ_pos) _
              (hu_star'.2 _ (proj t).2)
            exact (norm_sub_le _ _).trans (by linarith))
      have hv_eq : EqOn (fun t ↦ (P.b (proj t).1 (x_ε (proj t).1 ω) (u_ε (proj t).1) ω -
          P.b (proj t).1 (x_star (proj t).1 ω) (u_star (proj t).1) ω) - A_ω t (y_ω t))
          v_ω (Icc 0 P.T) := fun t ht ↦ by simp [v_ω, proj, Set.projIcc_of_mem hT.le ht]
      exact (hb_diff_int.sub hAy_int).congr_fun hv_eq measurableSet_Icc
    have hy_sol_eq : ∀ t ∈ Icc 0 P.T,
        y_ω t = y_ω 0 + ∫ s in (0 : ℝ)..t, (A_ω s (y_ω s) + v_ω s) := by
      have hb_int_orig : IntegrableOn (fun t ↦
          P.b t (x_ε t ω) (u_ε t) ω - P.b t (x_star t ω) (u_star t) ω) (Icc 0 P.T) :=
        IntegrableOn.of_bound measure_Icc_lt_top
          ((aestronglyMeasurable_deriv (f := y_ω) (μ := volume.restrict (Icc 0 P.T))).congr
            (((hsol_ε.2.2 ω).and (hx_sol'.2.2 ω)).mono fun s hs ↦ (hs.1.sub hs.2).deriv)) (2 * M)
          (by
            rw [ae_restrict_iff' measurableSet_Icc]
            exact Eventually.of_forall fun s hs ↦ by
              have hb1 := hA.bound_b s hs ω _ (hxε_ball ω s hs) _ (hu_ε'.2 s hs)
              have hb2 := hA.bound_b s hs ω _ (Metric.mem_ball_self hA.hδ_pos) _
                (hu_star'.2 s hs)
              exact (norm_sub_le _ _).trans (by linarith))
      have hy_ac : AbsolutelyContinuousOnInterval y_ω 0 P.T := (hsol_ε.1 ω).sub (hx_sol'.1 ω)
      have hy_ae : ∀ᵐ s ∂volume.restrict (Icc 0 P.T),
          HasDerivAt y_ω (P.b s (x_ε s ω) (u_ε s) ω - P.b s (x_star s ω) (u_star s) ω) s :=
        ((hsol_ε.2.2 ω).and (hx_sol'.2.2 ω)).mono fun s hs ↦ hs.1.sub hs.2
      have heq0 := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT.le hb_int_orig).mp ⟨hy_ac, hy_ae⟩
      intro t ht
      rw [heq0 t ht]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      simp [v_ω, proj, Set.projIcc_of_mem hT.le ⟨hs.1, hs.2.trans ht.2⟩]
    have hp_sol_eq : ∀ t ∈ Icc 0 P.T,
        p t ω = p P.T ω + ∫ s in t..P.T, ((A_ω s).adjoint (p s ω) + g_ω s) := by
      have hp_int_orig :
          IntegrableOn (fun t ↦ -((A_ω t).adjoint (p t ω)) - g_ω t) (Icc 0 P.T) :=
        (ODE.isCaratheodoryLipschitzOn_neg_adjoint hT.le hA_m hA_int hg_int).integrableOn_comp
          hp_cont
      have hp_ae : ∀ᵐ t ∂volume.restrict (Icc 0 P.T),
          HasDerivAt (fun s ↦ p s ω) (-((A_ω t).adjoint (p t ω)) - g_ω t) t := by
        filter_upwards [hp_adj'.2.2 ω, ae_restrict_mem measurableSet_Icc] with t ht htT
        simpa only [A_ω, g_ω, proj, Set.projIcc_of_mem hT.le htT, sub_neg_eq_add] using ht
      have heq0 :=
        (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
          hT.le hp_int_orig).mp ⟨hp_adj'.1 ω, hp_ae⟩
      intro t ht
      rw [heq0 t ht, sub_eq_add_neg, ← intervalIntegral.integral_neg]
      congr 1
      exact intervalIntegral.integral_congr fun s _ ↦ by abel
    have hdual := ODE.inner_adjoint_sub_eq_integral hT.le hA_m hA_int hv_int hg_int hy_cont hp_cont
      hy_sol_eq hp_sol_eq
    have hy0 : y_ω 0 = 0 := by
      dsimp only [y_ω]; rw [show x_ε 0 ω = P.x₀ ω from hsol_ε.2.1 ω, hx_sol'.2.1 ω, sub_self]
    have hpT : p P.T ω = -gradient (fun y ↦ P.g y ω) (x_star P.T ω) := hp_adj'.2.1 ω
    have hdual_rew : -fderiv ℝ (fun y ↦ P.g y ω) (x_star P.T ω) (y_ω P.T) =
        ∫ t in (0 : ℝ)..P.T, (⟪p t ω, v_ω t⟫_ℝ - ⟪g_ω t, y_ω t⟫_ℝ) := by
      rw [hy0, inner_zero_right, sub_zero, hpT, inner_neg_left, gradient,
        InnerProductSpace.toDual_symm_apply] at hdual
      exact hdual
    let rem (t : ℝ) : ℝ :=
      -⟪p (proj t).1 ω, (P.b (proj t).1 (x_ε (proj t).1 ω) (u_ε (proj t).1) ω -
          P.b (proj t).1 (x_ε (proj t).1 ω) (u_star (proj t).1) ω) -
          (P.b (proj t).1 (x_star (proj t).1 ω) (u_ε (proj t).1) ω -
          P.b (proj t).1 (x_star (proj t).1 ω) (u_star (proj t).1) ω)⟫_ℝ -
        ⟪p (proj t).1 ω, P.b (proj t).1 (x_ε (proj t).1 ω) (u_star (proj t).1) ω -
          P.b (proj t).1 (x_star (proj t).1 ω) (u_star (proj t).1) ω -
          A_ω t (y_ω (proj t).1)⟫_ℝ +
        ((P.L (proj t).1 (x_ε (proj t).1 ω) (u_ε (proj t).1) ω -
          P.L (proj t).1 (x_ε (proj t).1 ω) (u_star (proj t).1) ω) -
          (P.L (proj t).1 (x_star (proj t).1 ω) (u_ε (proj t).1) ω -
          P.L (proj t).1 (x_star (proj t).1 ω) (u_star (proj t).1) ω)) +
        (P.L (proj t).1 (x_ε (proj t).1 ω) (u_star (proj t).1) ω -
          P.L (proj t).1 (x_star (proj t).1 ω) (u_star (proj t).1) ω -
          fderiv ℝ (fun z ↦ P.L (proj t).1 z (u_star (proj t).1) ω) (x_star (proj t).1 ω)
            (y_ω (proj t).1))
    have hi_ΔL : IntervalIntegrable (fun t ↦ ΔL t ω) volume 0 P.T := by
      have hm : Measurable (fun t : ℝ ↦ ΔL t ω) :=
        (hL_eps_joint.sub hL_star_joint).comp (hproj_m.prodMk measurable_const)
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
        (IntegrableOn.of_bound measure_Ioc_lt_top
          hm.stronglyMeasurable.aestronglyMeasurable.restrict (2 * M) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hΔL_bd t ht ω
    have hi_dual : IntervalIntegrable (fun t ↦ ⟪p t ω, v_ω t⟫_ℝ - ⟪g_ω t, y_ω t⟫_ℝ)
        volume 0 P.T := by
      have h1 : IntegrableOn (fun t ↦ ⟪p t ω, v_ω t⟫_ℝ) (Icc 0 P.T) :=
        IntegrableOn.of_bound measure_Icc_lt_top ((continuous_inner.comp_aestronglyMeasurable
          ((hp_cont.aestronglyMeasurable measurableSet_Icc).prodMk
            hv_int.aestronglyMeasurable))) (M_p * (2 * M + M * (C₀ * ε)))
          (by
            rw [ae_restrict_iff' measurableSet_Icc]
            exact Eventually.of_forall fun t ht ↦ (abs_real_inner_le_norm _ _).trans
              (mul_le_mul (hp_bd ω t ht) ((norm_sub_le _ _).trans (add_le_add
                ((norm_sub_le _ _).trans (by
                  simp only [proj, Set.projIcc_of_mem hT.le ht]
                  have hb1 := hA.bound_b t ht ω _ (hxε_ball ω t ht) _ (hu_ε'.2 t ht)
                  have hb2 := hA.bound_b t ht ω _ (Metric.mem_ball_self hA.hδ_pos) _
                    (hu_star'.2 t ht)
                  linarith))
                ((A_ω t).le_opNorm _ |>.trans (mul_le_mul (hA.bound_grad_b _ (proj t).2 ω _
                  (Metric.mem_ball_self hA.hδ_pos) _ (hu_star'.2 _ (proj t).2))
                  (by simpa [proj, Set.projIcc_of_mem hT.le ht] using hclose ω t ht)
                  (norm_nonneg _) hA.hM_pos.le)))) (norm_nonneg _) hMp_nn))
      have h2 : IntegrableOn (fun t ↦ ⟪g_ω t, y_ω t⟫_ℝ) (Icc 0 P.T) :=
        IntegrableOn.of_bound measure_Icc_lt_top (continuous_inner.comp_aestronglyMeasurable
          (hg_m.prodMk (hy_cont.aestronglyMeasurable measurableSet_Icc))) (M * (C₀ * ε))
          (by
            rw [ae_restrict_iff' measurableSet_Icc]
            refine Eventually.of_forall fun t ht ↦ (abs_real_inner_le_norm _ _).trans ?_
            refine mul_le_mul ?_ (hclose ω t ht) (norm_nonneg _) hA.hM_pos.le
            rw [norm_neg]
            exact hA.bound_grad_L _ (proj t).2 ω _ (Metric.mem_ball_self hA.hδ_pos) _
              (hu_star'.2 _ (proj t).2))
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (h1.sub h2)
    have hi_φ : IntervalIntegrable (fun t ↦ φ_needle t ω) volume 0 P.T := by
      have hm : AEStronglyMeasurable (fun t ↦ φ_needle t ω) (volume.restrict (Icc 0 P.T)) := by
        have hp_m' : Measurable (fun t : Icc 0 P.T ↦ p t.1 ω) :=
          hp_joint.comp (measurable_id.prodMk measurable_const)
        have hx_m' : Measurable (fun t : Icc 0 P.T ↦ x_star t.1 ω) :=
          hx_joint.comp (measurable_id.prodMk measurable_const)
        have hb_e : Measurable (fun t : Icc 0 P.T ↦ P.b t.1 (x_star t.1 ω) (u_ε t.1) ω) :=
          hA.measurable_b.comp (measurable_id.prodMk (hx_m'.prodMk
            (hu_ε_m.prodMk measurable_const)))
        have hL_e : Measurable (fun t : Icc 0 P.T ↦ P.L t.1 (x_star t.1 ω) (u_ε t.1) ω) :=
          hA.measurable_L.comp (measurable_id.prodMk (hx_m'.prodMk
            (hu_ε_m.prodMk measurable_const)))
        have hb_s : Measurable (fun t : Icc 0 P.T ↦ P.b t.1 (x_star t.1 ω) (u_star t.1) ω) :=
          hA.measurable_b.comp (measurable_id.prodMk (hx_m'.prodMk
            (hu_star_m.prodMk measurable_const)))
        have hL_s : Measurable (fun t : Icc 0 P.T ↦ P.L t.1 (x_star t.1 ω) (u_star t.1) ω) :=
          hA.measurable_L.comp (measurable_id.prodMk (hx_m'.prodMk
            (hu_star_m.prodMk measurable_const)))
        exact (((((continuous_inner.measurable.comp (hp_m'.prodMk hb_e)).sub hL_e).sub
          ((continuous_inner.measurable.comp (hp_m'.prodMk hb_s)).sub hL_s)).comp
          hproj_m)).stronglyMeasurable.aestronglyMeasurable
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
        (IntegrableOn.of_bound measure_Ioc_lt_top
          (hm.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
          (2 * (M_p * M + M)) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hφ_n_bd t ht ω
    have hi_rem : IntervalIntegrable rem volume 0 P.T := by
      have hcongr_r : EqOn (fun t ↦ (ΔL t ω - (⟪p t ω, v_ω t⟫_ℝ - ⟪g_ω t, y_ω t⟫_ℝ)) +
          φ_needle t ω) rem (Icc 0 P.T) := fun t ht ↦ by
        have hg_eval : ⟪g_ω t, y_ω t⟫_ℝ =
            -fderiv ℝ (fun z ↦ P.L t z (u_star t) ω) (x_star t ω) (y_ω t) := by
          simp [g_ω, proj, Set.projIcc_of_mem hT.le ht]
        dsimp only
        rw [hg_eval]
        simp only [rem, ΔL, φ_needle, v_ω, proj, Set.projIcc_of_mem hT.le ht, inner_sub_right]
        ring
      exact ((hi_ΔL.sub hi_dual).add hi_φ).congr fun t ht ↦ by
        rw [uIoc_of_le hT.le] at ht; exact hcongr_r (Ioc_subset_Icc_self ht)
    have hsplit_int : (∫ t in (0 : ℝ)..P.T, ΔL t ω) -
        ∫ t in (0 : ℝ)..P.T, (⟪p t ω, v_ω t⟫_ℝ - ⟪g_ω t, y_ω t⟫_ℝ) =
        -(∫ t in (0 : ℝ)..P.T, φ_needle t ω) + ∫ t in (0 : ℝ)..P.T, rem t := by
      have hint_r : (∫ t in (0 : ℝ)..P.T, -φ_needle t ω) + ∫ t in (0 : ℝ)..P.T, rem t =
          ∫ t in (0 : ℝ)..P.T, (-φ_needle t ω + rem t) :=
        (intervalIntegral.integral_add hi_φ.neg hi_rem).symm
      rw [← intervalIntegral.integral_sub hi_ΔL hi_dual, ← intervalIntegral.integral_neg,
        hint_r]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hT.le] at ht
      have hg_eval : ⟪g_ω t, y_ω t⟫_ℝ =
          -fderiv ℝ (fun z ↦ P.L t z (u_star t) ω) (x_star t ω) (y_ω t) := by
        simp [g_ω, proj, Set.projIcc_of_mem hT.le ht]
      rw [hg_eval]
      dsimp only [rem, ΔL, φ_needle, v_ω]
      simp only [proj, Set.projIcc_of_mem hT.le ht, inner_sub_right]
      ring
    have hrem_bd : ∫ t in (0 : ℝ)..P.T, rem t ≤ K_rem * ε ^ 2 := by
      let bd (t : ℝ) : ℝ :=
        Set.indicator (Ioc (τ - ε) τ) (fun _ ↦ 2 * M * C₀ * (M_p + 1) * ε) t +
          M * (M_p + 1) * C₀ ^ 2 * ε ^ 2
      have hi_bd : IntervalIntegrable bd volume 0 P.T :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
          ((integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator
            measurableSet_Ioc)).add intervalIntegrable_const
      have hbd_int : ∫ t in (0 : ℝ)..P.T, bd t = K_rem * ε ^ 2 := by
        have hind_int : IntervalIntegrable
            (Set.indicator (Ioc (τ - ε) τ) (fun _ ↦ 2 * M * C₀ * (M_p + 1) * ε)) volume 0 P.T :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
            ((integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ioc)
        rw [intervalIntegral.integral_add hind_int intervalIntegrable_const,
          intervalIntegral.integral_of_le hT.le,
          MeasureTheory.setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr (Ioc_subset_Ioc hε_left hτ.2.le),
          MeasureTheory.setIntegral_const, smul_eq_mul,
          Real.volume_real_Ioc_of_le (by linarith : τ - ε ≤ τ), sub_sub_cancel,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        dsimp [K_rem]; ring
      refine (intervalIntegral.integral_mono_on hT.le hi_rem hi_bd fun t ht ↦ ?_).trans_eq hbd_int
      have hp_t : ‖p t ω‖ ≤ M_p := hp_bd ω t ht
      have hx_t : ‖y_ω t‖ ≤ C₀ * ε := hclose ω t ht
      have hxb_t : x_ε t ω ∈ Metric.ball (x_star t ω) δ := hxε_ball ω t ht
      have ht_m13 : -⟪p t ω, (P.b t (x_ε t ω) (u_ε t) ω - P.b t (x_ε t ω) (u_star t) ω) -
            (P.b t (x_star t ω) (u_ε t) ω - P.b t (x_star t ω) (u_star t) ω)⟫_ℝ +
          ((P.L t (x_ε t ω) (u_ε t) ω - P.L t (x_ε t ω) (u_star t) ω) -
            (P.L t (x_star t ω) (u_ε t) ω - P.L t (x_star t ω) (u_star t) ω)) ≤
          Set.indicator (Ioc (τ - ε) τ) (fun _ ↦ 2 * M * C₀ * (M_p + 1) * ε) t := by
        by_cases hmem : t ∈ Ioc (τ - ε) τ
        · simp only [Set.indicator_of_mem hmem, u_ε, needleControl_of_mem _ _ hmem]
          have hbe : (P.b t (x_ε t ω) v ω - P.b t (x_ε t ω) (u_star t) ω) -
              (P.b t (x_star t ω) v ω - P.b t (x_star t ω) (u_star t) ω) =
              (P.b t (x_ε t ω) v ω - P.b t (x_star t ω) v ω) -
              (P.b t (x_ε t ω) (u_star t) ω - P.b t (x_star t ω) (u_star t) ω) := by abel
          have hbn : ‖(P.b t (x_ε t ω) v ω - P.b t (x_ε t ω) (u_star t) ω) -
              (P.b t (x_star t ω) v ω - P.b t (x_star t ω) (u_star t) ω)‖ ≤ 2 * M * C₀ * ε := by
            rw [hbe]
            have h1 := (hA.lip_b t ht ω _ hxb_t _ (Metric.mem_ball_self hA.hδ_pos) v hv v hv)
            have h2 := (hA.lip_b t ht ω _ hxb_t _ (Metric.mem_ball_self hA.hδ_pos)
              (u_star t) (hu_star'.2 t ht) (u_star t) (hu_star'.2 t ht))
            simp only [sub_self, norm_zero, add_zero] at h1 h2
            calc ‖(P.b t (x_ε t ω) v ω - P.b t (x_star t ω) v ω) -
                  (P.b t (x_ε t ω) (u_star t) ω - P.b t (x_star t ω) (u_star t) ω)‖
                ≤ ‖P.b t (x_ε t ω) v ω - P.b t (x_star t ω) v ω‖ +
                  ‖P.b t (x_ε t ω) (u_star t) ω - P.b t (x_star t ω) (u_star t) ω‖ :=
                    norm_sub_le _ _
              _ ≤ M * ‖y_ω t‖ + M * ‖y_ω t‖ := add_le_add h1 h2
              _ ≤ M * (C₀ * ε) + M * (C₀ * ε) :=
                    add_le_add (mul_le_mul_of_nonneg_left hx_t hA.hM_pos.le)
                      (mul_le_mul_of_nonneg_left hx_t hA.hM_pos.le)
              _ = 2 * M * C₀ * ε := by ring
          have hT1 : -⟪p t ω, (P.b t (x_ε t ω) v ω - P.b t (x_ε t ω) (u_star t) ω) -
              (P.b t (x_star t ω) v ω - P.b t (x_star t ω) (u_star t) ω)⟫_ℝ ≤
              M_p * (2 * M * C₀ * ε) :=
            (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul hp_t hbn (norm_nonneg _) hMp_nn))
          have hL1 := (hA.lip_L t ht ω _ hxb_t _ (Metric.mem_ball_self hA.hδ_pos) v hv v hv)
          have hL2 := (hA.lip_L t ht ω _ hxb_t _ (Metric.mem_ball_self hA.hδ_pos)
            (u_star t) (hu_star'.2 t ht) (u_star t) (hu_star'.2 t ht))
          simp only [sub_self, norm_zero, add_zero] at hL1 hL2
          have hT3 : (P.L t (x_ε t ω) v ω - P.L t (x_ε t ω) (u_star t) ω) -
              (P.L t (x_star t ω) v ω - P.L t (x_star t ω) (u_star t) ω) ≤
              2 * M * C₀ * ε := by
            have hle : (P.L t (x_ε t ω) v ω - P.L t (x_ε t ω) (u_star t) ω) -
                (P.L t (x_star t ω) v ω - P.L t (x_star t ω) (u_star t) ω) =
                (P.L t (x_ε t ω) v ω - P.L t (x_star t ω) v ω) -
                (P.L t (x_ε t ω) (u_star t) ω - P.L t (x_star t ω) (u_star t) ω) := by ring
            rw [hle]
            calc (P.L t (x_ε t ω) v ω - P.L t (x_star t ω) v ω) -
                  (P.L t (x_ε t ω) (u_star t) ω - P.L t (x_star t ω) (u_star t) ω)
                ≤ |P.L t (x_ε t ω) v ω - P.L t (x_star t ω) v ω| +
                  |P.L t (x_ε t ω) (u_star t) ω - P.L t (x_star t ω) (u_star t) ω| :=
                    (le_abs_self _).trans (abs_sub _ _)
              _ ≤ M * ‖y_ω t‖ + M * ‖y_ω t‖ := add_le_add hL1 hL2
              _ ≤ M * (C₀ * ε) + M * (C₀ * ε) :=
                    add_le_add (mul_le_mul_of_nonneg_left hx_t hA.hM_pos.le)
                      (mul_le_mul_of_nonneg_left hx_t hA.hM_pos.le)
              _ = 2 * M * C₀ * ε := by ring
          linarith
        · simp only [Set.indicator_of_notMem hmem, u_ε, needleControl_of_notMem _ _ hmem,
            sub_self, inner_zero_right, neg_zero, add_zero, le_rfl]
      have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; have := hA.hM_pos.le; positivity
      have hbm : ‖P.b t (x_ε t ω) (u_star t) ω - P.b t (x_star t ω) (u_star t) ω -
          A_ω t (y_ω t)‖ ≤ M * (C₀ * ε) ^ 2 := by
        have hmvt := mvt_linearized_ball hA.hM_pos.le hxb_t
          (hA.contDiff_x_b t ht ω (u_star t) (hu_star'.2 t ht))
          fun z hz ↦ by
            simpa only [sub_self, norm_zero, add_zero] using
              hA.lip_grad_b t ht ω z hz (x_star t ω) (Metric.mem_ball_self hA.hδ_pos)
                (u_star t) (hu_star'.2 t ht) (u_star t) (hu_star'.2 t ht)
        have hA_eq : fderiv ℝ (fun y ↦ P.b t y (u_star t) ω) (x_star t ω) = A_ω t := by
          simp [A_ω, proj, Set.projIcc_of_mem hT.le ht]
        rw [hA_eq] at hmvt
        exact hmvt.trans (mul_le_mul_of_nonneg_left
          (sq_le_sq' (by linarith [norm_nonneg (y_ω t), mul_nonneg hC₀_nn hε.le]) hx_t)
          hA.hM_pos.le)
      have hT2 : -⟪p t ω, P.b t (x_ε t ω) (u_star t) ω - P.b t (x_star t ω) (u_star t) ω -
          A_ω t (y_ω t)⟫_ℝ ≤ M_p * (M * (C₀ * ε) ^ 2) :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul hp_t hbm (norm_nonneg _) hMp_nn))
      have hT4 : |P.L t (x_ε t ω) (u_star t) ω - P.L t (x_star t ω) (u_star t) ω -
          fderiv ℝ (fun z ↦ P.L t z (u_star t) ω) (x_star t ω) (y_ω t)| ≤ M * (C₀ * ε) ^ 2 := by
        have hmvt := mvt_linearized_grad_ball hA.hM_pos.le hxb_t
          (hA.contDiff_x_L t ht ω (u_star t) (hu_star'.2 t ht))
          fun z hz ↦ by
            simpa only [sub_self, norm_zero, add_zero] using
              hA.lip_grad_L t ht ω z hz (x_star t ω) (Metric.mem_ball_self hA.hδ_pos)
                (u_star t) (hu_star'.2 t ht) (u_star t) (hu_star'.2 t ht)
        exact hmvt.trans (mul_le_mul_of_nonneg_left
          (sq_le_sq' (by linarith [norm_nonneg (y_ω t), mul_nonneg hC₀_nn hε.le]) hx_t)
          hA.hM_pos.le)
      have hT4' := (le_abs_self _).trans hT4
      dsimp only [rem, bd]
      simp only [proj, Set.projIcc_of_mem hT.le ht]
      linarith
    have hsum_eq : P.g (x_ε P.T ω) ω - P.g (x_star P.T ω) ω + ∫ t in (0 : ℝ)..P.T, ΔL t ω =
        -(∫ t in (0 : ℝ)..P.T, φ_needle t ω) + r_g ω + ∫ t in (0 : ℝ)..P.T, rem t := by
      have h1 : P.g (x_ε P.T ω) ω - P.g (x_star P.T ω) ω =
          r_g ω + fderiv ℝ (fun y ↦ P.g y ω) (x_star P.T ω) (y_ω P.T) := by
        dsimp [r_g, y_ω]; ring
      linarith [h1, hdual_rew, hsplit_int]
    linarith [hrem_bd]
  have hΔL_prod_int :
      Integrable (Function.uncurry ΔL) ((volume.restrict (Ioc 0 P.T)).prod P.μ) := by
    have : SFinite (volume.restrict (Ioc 0 P.T)) := inferInstance
    refine Integrable.of_bound hΔL_meas (2 * M) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with q hq
    exact hΔL_bd q.1 hq q.2
  have hΔL_int_ω : Integrable (fun ω ↦ ∫ t in (0 : ℝ)..P.T, ΔL t ω) P.μ := by
    have h0 : Integrable (fun ω ↦ ∫ t in Ioc 0 P.T, ΔL t ω) P.μ :=
      hΔL_prod_int.integral_prod_right
    simpa only [intervalIntegral.integral_of_le hT.le] using h0
  have hφ_prod_int :
      Integrable (Function.uncurry φ_needle) ((volume.restrict (Ioc 0 P.T)).prod P.μ) := by
    have : SFinite (volume.restrict (Ioc 0 P.T)) := inferInstance
    refine Integrable.of_bound hφ_n_meas (2 * (M_p * M + M)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with q hq
    exact hφ_n_bd q.1 hq q.2
  have hφ_int_ω : Integrable (fun ω ↦ ∫ t in (0 : ℝ)..P.T, φ_needle t ω) P.μ := by
    have h0 : Integrable (fun ω ↦ ∫ t in Ioc 0 P.T, φ_needle t ω) P.μ :=
      hφ_prod_int.integral_prod_right
    simpa only [intervalIntegral.integral_of_le hT.le] using h0
  have hrg_int : Integrable r_g P.μ := by
    have hfd_m : Measurable (fun ω ↦ fderiv ℝ (fun y ↦ P.g y ω) (x_star P.T ω)) :=
      measurable_fderiv_eval_param (fun ω y ↦ P.g y ω) (fun ω ↦ x_star P.T ω)
        (fun _ ↦ hA.measurable_g.comp
          (((hx_adm'.2.1 P.T (right_mem_Icc.mpr hT.le)).add measurable_const).prodMk
            measurable_id))
        (fun ω ↦ hA.diff_g ω (x_star P.T ω) (Metric.mem_ball_self hA.hδ_pos))
    have hxd_m : Measurable (fun ω ↦ x_ε P.T ω - x_star P.T ω) :=
      (hadm_ε.2.1 P.T (right_mem_Icc.mpr hT.le)).sub
        (hx_adm'.2.1 P.T (right_mem_Icc.mpr hT.le))
    have hlin_int : Integrable
        (fun ω ↦ fderiv ℝ (fun y ↦ P.g y ω) (x_star P.T ω) (x_ε P.T ω - x_star P.T ω)) P.μ :=
      Integrable.of_bound
        ((isBoundedBilinearMap_apply.continuous.measurable.comp
          (hfd_m.prodMk hxd_m)).stronglyMeasurable.aestronglyMeasurable) (M * (C₀ * ε))
        (Eventually.of_forall fun ω ↦ (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (norm_fderiv_le_of_lip_ball hA.hδ_pos hA.hM_pos.le
            (hA.diff_g ω (x_star P.T ω) (Metric.mem_ball_self hA.hδ_pos))
            fun y hy ↦ hA.lip_g ω y hy (x_star P.T ω) (Metric.mem_ball_self hA.hδ_pos))
            (hclose ω P.T (right_mem_Icc.mpr hT.le)) (norm_nonneg _) hA.hM_pos.le))
    exact (hg_eps_int.sub hg_star_int).sub hlin_int
  have hφ_swap : (∫ ω, -(∫ t in (0 : ℝ)..P.T, φ_needle t ω) ∂P.μ) =
      -(∫ s in (τ - ε)..τ,
        (ensembleHamiltonian P (x_star s) (p s) v s -
          ensembleHamiltonian P (x_star s) (p s) (u_star s) s)) := by
    rw [integral_neg, ← fubini_Ioc_prob hT.le φ_needle hφ_n_meas hφ_n_bd,
      intervalIntegral.integral_of_le hT.le]
    let Hdiff (t : ℝ) : ℝ := ensembleHamiltonian P (x_star t) (p t) v t -
      ensembleHamiltonian P (x_star t) (p t) (u_star t) t
    have hcongr : EqOn (fun t ↦ ∫ ω, φ_needle t ω ∂P.μ)
        (Set.indicator (Ioc (τ - ε) τ) Hdiff) (Ioc 0 P.T) := by
      intro t ht
      have htT : t ∈ Icc 0 P.T := Ioc_subset_Icc_self ht
      by_cases hmem : t ∈ Ioc (τ - ε) τ
      · rw [Set.indicator_of_mem hmem]
        have h1_m : Measurable (fun ω ↦
            ⟪p t ω, P.b t (x_star t ω) v ω⟫_ℝ - P.L t (x_star t ω) v ω) := by
          have hp_t := hp_meas t htT
          have hx_t := hx_adm'.2.1 t htT
          have ht_c : Measurable (fun _ : Ω ↦ (⟨t, htT⟩ : Icc 0 P.T)) := measurable_const
          have hv_c : Measurable (fun _ : Ω ↦ (⟨v, hv⟩ : ↥P.U)) := measurable_const
          have hb_t := hA.measurable_b.comp (ht_c.prodMk (hx_t.prodMk (hv_c.prodMk measurable_id)))
          have hL_t := hA.measurable_L.comp (ht_c.prodMk (hx_t.prodMk (hv_c.prodMk measurable_id)))
          exact (continuous_inner.measurable.comp (hp_t.prodMk hb_t)).sub hL_t
        have h2_m : Measurable (fun ω ↦
            ⟪p t ω, P.b t (x_star t ω) (u_star t) ω⟫_ℝ - P.L t (x_star t ω) (u_star t) ω) := by
          have hp_t := hp_meas t htT
          have hx_t := hx_adm'.2.1 t htT
          have ht_c : Measurable (fun _ : Ω ↦ (⟨t, htT⟩ : Icc 0 P.T)) := measurable_const
          have hu_c : Measurable (fun _ : Ω ↦ (⟨u_star t, hu_star'.2 t htT⟩ : ↥P.U)) :=
            measurable_const
          have hb_t := hA.measurable_b.comp (ht_c.prodMk (hx_t.prodMk (hu_c.prodMk measurable_id)))
          have hL_t := hA.measurable_L.comp (ht_c.prodMk (hx_t.prodMk (hu_c.prodMk measurable_id)))
          exact (continuous_inner.measurable.comp (hp_t.prodMk hb_t)).sub hL_t
        have h1_i : Integrable (fun ω ↦
            ⟪p t ω, P.b t (x_star t ω) v ω⟫_ℝ - P.L t (x_star t ω) v ω) P.μ :=
          Integrable.of_bound h1_m.stronglyMeasurable.aestronglyMeasurable (M_p * M + M)
            (Eventually.of_forall fun ω ↦ (abs_sub _ _).trans (add_le_add
              ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hp_bd ω t htT)
                (hA.bound_b t htT ω _ (Metric.mem_ball_self hA.hδ_pos) v hv)
                (norm_nonneg _) hMp_nn))
              (hA.bound_L t htT ω _ (Metric.mem_ball_self hA.hδ_pos) v hv)))
        have h2_i : Integrable (fun ω ↦
            ⟪p t ω, P.b t (x_star t ω) (u_star t) ω⟫_ℝ - P.L t (x_star t ω) (u_star t) ω) P.μ :=
          Integrable.of_bound h2_m.stronglyMeasurable.aestronglyMeasurable (M_p * M + M)
            (Eventually.of_forall fun ω ↦ (abs_sub _ _).trans (add_le_add
              ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hp_bd ω t htT)
                (hA.bound_b t htT ω _ (Metric.mem_ball_self hA.hδ_pos) _ (hu_star'.2 t htT))
                (norm_nonneg _) hMp_nn))
              (hA.bound_L t htT ω _ (Metric.mem_ball_self hA.hδ_pos) _ (hu_star'.2 t htT))))
        dsimp only [Hdiff]
        rw [ensembleHamiltonian_apply, ensembleHamiltonian_apply, ← integral_sub h1_i h2_i]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        simp [φ_needle, proj, Set.projIcc_of_mem hT.le htT, u_ε, hmem]
      · rw [Set.indicator_of_notMem hmem]
        simp [φ_needle, proj, Set.projIcc_of_mem hT.le htT, u_ε, hmem]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Ioc_subset_Ioc hε_left hτ.2.le),
      ← intervalIntegral.integral_of_le (by linarith : τ - ε ≤ τ)]
  have hg_sub_int : Integrable (fun ω ↦ P.g (x_ε P.T ω) ω - P.g (x_star P.T ω) ω) P.μ :=
    hg_eps_int.sub hg_star_int
  have hcost_eq : ensembleCost P u_ε x_ε - ensembleCost P u_star x_star =
      ∫ ω, ((P.g (x_ε P.T ω) ω - P.g (x_star P.T ω) ω) + ∫ t in (0 : ℝ)..P.T, ΔL t ω) ∂P.μ := by
    rw [ensembleCost_def, ensembleCost_def, show
      ((∫ t in (0 : ℝ)..P.T, ∫ ω, P.L t (x_ε t ω) (u_ε t) ω ∂P.μ) + ∫ ω, P.g (x_ε P.T ω) ω ∂P.μ) -
      ((∫ t in (0 : ℝ)..P.T, ∫ ω, P.L t (x_star t ω) (u_star t) ω ∂P.μ) +
        ∫ ω, P.g (x_star P.T ω) ω ∂P.μ) =
      ((∫ ω, P.g (x_ε P.T ω) ω ∂P.μ) - ∫ ω, P.g (x_star P.T ω) ω ∂P.μ) +
      ((∫ t in (0 : ℝ)..P.T, ∫ ω, P.L t (x_ε t ω) (u_ε t) ω ∂P.μ) -
        ∫ t in (0 : ℝ)..P.T, ∫ ω, P.L t (x_star t ω) (u_star t) ω ∂P.μ) by ring,
      hg_diff_eq, hL_diff_eq, integral_add hg_sub_int hΔL_int_ω]
  have hφ_neg : Integrable (fun ω ↦ -(∫ t in (0 : ℝ)..P.T, φ_needle t ω)) P.μ := hφ_int_ω.neg
  have hrhs_int1 : Integrable (fun ω ↦ -(∫ t in (0 : ℝ)..P.T, φ_needle t ω) + r_g ω) P.μ :=
    hφ_neg.add hrg_int
  have hrhs_eq : (∫ ω, (-(∫ t in (0 : ℝ)..P.T, φ_needle t ω) + r_g ω + K_rem * ε ^ 2) ∂P.μ) =
      -(∫ s in (τ - ε)..τ,
        (ensembleHamiltonian P (x_star s) (p s) v s -
          ensembleHamiltonian P (x_star s) (p s) (u_star s) s)) +
      (∫ ω, r_g ω ∂P.μ) + K_rem * ε ^ 2 := by
    rw [integral_add hrhs_int1 (integrable_const _),
      integral_add hφ_neg hrg_int,
      hφ_swap, integral_const, smul_eq_mul, probReal_univ, one_mul]
  rw [hcost_eq, ← hrhs_eq]
  exact integral_mono (hg_sub_int.add hΔL_int_ω) (hrhs_int1.add (integrable_const _)) hpt_ω

end Papers.arxiv_2603_13587
