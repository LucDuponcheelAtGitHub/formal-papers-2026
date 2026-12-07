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

public import Papers.arxiv_2603_13587.NeedleCostBound

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Ensemble Pontryagin Maximum Principle for Problem $(\mathbf{P})$ (Theorem 3.1)

Direct needle-variation proof under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of the ensemble Pontryagin maximum principle (`pontryagin_maximum_principle`,
Theorem 3.1 of `main.tex:507-549`). See `SSMPontryagin` for the specialization to $(\mathbf{PS})$.

## Main declarations

* `Papers.arxiv_2603_13587.ensemble_adjoint_exists`.
* `Papers.arxiv_2603_13587.pontryagin_maximum_principle`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.13587v1`, Section 3):
Theorem 3.1 (`main.tex:507-549`).
-/

public section

namespace Papers.arxiv_2603_13587

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal Interval InnerProductSpace Matrix Matrix.Norms.L2Operator

/-- Existence, joint measurability, and uniform norm bound for the backward ensemble adjoint
trajectory `p` associated to `(u_star, x_star)` under `EnsemblePMPAssumption`.
-/
theorem ensemble_adjoint_exists {n m : ℕ} {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {P : EnsembleProblem n m Ω} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {x_star : ℝ → Ω → EuclideanSpace ℝ (Fin n)} {δ M : ℝ} {θ : ℝ → ℝ}
    (hA : EnsemblePMPAssumption P u_star x_star δ M θ)
    (hx_adm : IsAdmissiblePair P u_star x_star) :
    ∃ p : ℝ → Ω → EuclideanSpace ℝ (Fin n),
      IsEnsembleAdjoint P u_star x_star p ∧
      (∀ t ∈ Icc 0 P.T, Measurable (fun ω ↦ p t ω)) ∧
      (∀ ω, ∀ t ∈ Icc 0 P.T, ‖p t ω‖ ≤ M * (1 + P.T) * Real.exp (M * P.T)) := by
  have hT := P.hT
  have hx_adm' := isAdmissiblePair_iff.mp hx_adm
  have hu_star' := isAdmissibleControl_iff.mp hx_adm'.1
  have hA_joint := measurable_fderiv_b_star hA hx_adm
  have hL_joint := measurable_gradient_L_star hA hx_adm
  let p_T : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ -gradient (fun y ↦ P.g y ω) (x_star P.T ω)
  have hpT_meas : Measurable p_T :=
    (measurable_gradient_param (fun ω y ↦ P.g y ω) (fun ω ↦ x_star P.T ω)
      (fun _ ↦ hA.measurable_g.comp
        (((hx_adm'.2.1 P.T (right_mem_Icc.mpr hT.le)).add measurable_const).prodMk measurable_id))
      (fun ω ↦ hA.diff_g ω (x_star P.T ω) (Metric.mem_ball_self hA.hδ_pos))).neg
  let proj := Set.projIcc 0 P.T hT.le
  let A (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fderiv ℝ (fun y ↦ P.b (proj t).1 y (u_star (proj t).1) ω) (x_star (proj t).1 ω)
  let g_rhs (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
    -gradient (fun y ↦ P.L (proj t).1 y (u_star (proj t).1) ω) (x_star (proj t).1 ω)
  have hproj_cont : Continuous proj := continuous_projIcc
  have hA_meas_t (ω : Ω) :
      AEStronglyMeasurable (fun t ↦ A t ω) (volume.restrict (Icc 0 P.T)) :=
    (hA_joint.comp
      (hproj_cont.measurable.prodMk measurable_const)).stronglyMeasurable.aestronglyMeasurable
  have hg_meas_t (ω : Ω) :
      AEStronglyMeasurable (fun t ↦ g_rhs t ω) (volume.restrict (Icc 0 P.T)) :=
    ((hL_joint.comp (hproj_cont.measurable.prodMk
      measurable_const)).neg).stronglyMeasurable.aestronglyMeasurable
  have hA_bd (t : ℝ) (ω : Ω) : ‖A t ω‖ ≤ M :=
    hA.bound_grad_b (proj t).1 (proj t).2 ω _ (Metric.mem_ball_self hA.hδ_pos)
      (u_star (proj t).1) (hu_star'.2 (proj t).1 (proj t).2)
  have hg_bd (t : ℝ) (ω : Ω) : ‖g_rhs t ω‖ ≤ M := by
    rw [norm_neg]
    exact hA.bound_grad_L (proj t).1 (proj t).2 ω _ (Metric.mem_ball_self hA.hδ_pos)
      (u_star (proj t).1) (hu_star'.2 (proj t).1 (proj t).2)
  have hpT_bd (ω : Ω) : ‖p_T ω‖ ≤ M := by
    rw [norm_neg]
    exact norm_gradient_le_of_lip_ball hA.hδ_pos hA.hM_pos.le
      (hA.diff_g ω (x_star P.T ω) (Metric.mem_ball_self hA.hδ_pos))
      fun y hy ↦ hA.lip_g ω y hy (x_star P.T ω) (Metric.mem_ball_self hA.hδ_pos)
  have hex (ω : Ω) := ODE.existsUnique_backwardAdjointSol hT.le (hA_meas_t ω)
    (IntegrableOn.of_bound measure_Icc_lt_top (hA_meas_t ω).norm M
      (Eventually.of_forall fun t ↦ by simpa using hA_bd t ω))
    (IntegrableOn.of_bound measure_Icc_lt_top (hg_meas_t ω) M
      (Eventually.of_forall fun t ↦ hg_bd t ω)) (p_T ω)
  let p : ℝ → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦ (hex ω).choose t
  have hp_spec (ω : Ω) := (hex ω).choose_spec
  have hp_adj : IsEnsembleAdjoint P u_star x_star p := by
    rw [isEnsembleAdjoint_iff]
    refine ⟨fun ω ↦ (hp_spec ω).1, fun ω ↦ (hp_spec ω).2.1, fun ω ↦ ?_⟩
    filter_upwards [(hp_spec ω).2.2.2.1, ae_restrict_mem measurableSet_Icc] with t ht htT
    dsimp only [p]
    exact (by simpa only [A, g_rhs, proj, Set.projIcc_of_mem hT.le htT, sub_neg_eq_add] using ht :
      HasDerivAt (hex ω).choose _ t)
  let M_p : ℝ := M * (1 + P.T) * Real.exp (M * P.T)
  have hM_p : 0 ≤ M_p :=
    mul_nonneg (mul_nonneg hA.hM_pos.le (by linarith)) (Real.exp_nonneg _)
  have hp_bd : ∀ ω, ∀ t ∈ Icc 0 P.T, ‖p t ω‖ ≤ M_p := by
    intro ω t ht
    have hp_cont : ContinuousOn (fun s ↦ p s ω) (Icc 0 P.T) :=
      uIcc_of_le hT.le ▸ (hp_spec ω).1.continuousOn
    have hgr : ∀ r ∈ Icc 0 P.T, ‖p r ω‖ ≤ M * (1 + P.T) + ∫ s in r..P.T, M * ‖p s ω‖ := by
      intro r hr
      dsimp only [p]; rw [(hp_spec ω).2.2.1 r hr]
      have hm_int : IntervalIntegrable (fun s ↦ M * ‖p s ω‖ + M) volume r P.T :=
        (((hp_cont.mono (Icc_subset_Icc_left hr.1)).norm.const_mul M).add
          continuousOn_const).intervalIntegrable_of_Icc hr.2
      calc ‖p_T ω + ∫ s in r..P.T, ((A s ω).adjoint (p s ω) + g_rhs s ω)‖
          ≤ ‖p_T ω‖ + ‖∫ s in r..P.T, ((A s ω).adjoint (p s ω) + g_rhs s ω)‖ := norm_add_le _ _
        _ ≤ M + ∫ s in r..P.T, (M * ‖p s ω‖ + M) := by
            refine add_le_add (hpT_bd ω) (intervalIntegral.norm_integral_le_of_norm_le hr.2
              (Eventually.of_forall fun s _ ↦ ?_) hm_int)
            calc ‖(A s ω).adjoint (p s ω) + g_rhs s ω‖
                ≤ ‖(A s ω).adjoint (p s ω)‖ + ‖g_rhs s ω‖ := norm_add_le _ _
              _ ≤ ‖A s ω‖ * ‖p s ω‖ + M := add_le_add
                  ((by rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (A s ω)]
                       exact (A s ω).adjoint.le_opNorm _)) (hg_bd s ω)
              _ ≤ M * ‖p s ω‖ + M := add_le_add
                  (mul_le_mul_of_nonneg_right (hA_bd s ω) (norm_nonneg _)) le_rfl
        _ = M + ((∫ s in r..P.T, M * ‖p s ω‖) + (P.T - r) * M) := by
            have hnorm_m : IntervalIntegrable (fun s ↦ M * ‖p s ω‖) volume r P.T :=
              ((hp_cont.mono (Icc_subset_Icc_left hr.1)).norm.const_mul
                M).intervalIntegrable_of_Icc hr.2
            rw [intervalIntegral.integral_add hnorm_m intervalIntegrable_const,
              intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ M * (1 + P.T) + ∫ s in r..P.T, M * ‖p s ω‖ := by
            have : (P.T - r) * M ≤ P.T * M := by nlinarith [hr.1, hA.hM_pos]
            linarith
    have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hp_cont.norm
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hA.hM_pos.le) hgr t ht
    rw [intervalIntegral.integral_const, smul_eq_mul] at hres
    refine hres.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg hA.hM_pos.le (by linarith [hT])))
    nlinarith [ht.1, hA.hM_pos]
  let r_p : ℝ := M_p + 1
  have hr_p : 0 < r_p := by dsimp [r_p]; linarith
  let M_rev : ℝ := M * (r_p + 1)
  have hM_rev : 0 ≤ M_rev := mul_nonneg hA.hM_pos.le (by linarith)
  let f_rev (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
    (A (P.T - s) ω).adjoint (radialProj 0 r_p y) + g_rhs (P.T - s) ω
  have hf_rev_meas : Measurable
      (fun q : Icc 0 P.T × EuclideanSpace ℝ (Fin n) × Ω ↦ f_rev q.1.1 q.2.1 q.2.2) := by
    have hq_pair : Measurable (fun q : Icc 0 P.T × EuclideanSpace ℝ (Fin n) × Ω ↦
        (proj (P.T - q.1.1), q.2.2)) :=
      (hproj_cont.measurable.comp (measurable_const.sub (continuous_subtype_val.measurable.comp
        measurable_fst))).prodMk (measurable_snd.comp measurable_snd)
    have hA_q := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin n))).continuous.measurable.comp (hA_joint.comp hq_pair)
    have hy_q : Measurable (fun q : Icc 0 P.T × EuclideanSpace ℝ (Fin n) × Ω ↦
        radialProj 0 r_p q.2.1) :=
      (radialProj_lipschitz (0 : EuclideanSpace ℝ (Fin n)) hr_p).continuous.measurable.comp
        (measurable_fst.comp measurable_snd)
    exact (isBoundedBilinearMap_apply.continuous.measurable.comp (hA_q.prodMk hy_q)).add
      (hL_joint.comp hq_pair).neg
  have hf_rev_bd : ∀ s ∈ Icc 0 P.T, ∀ y ω, ‖f_rev s y ω‖ ≤ M_rev := fun s _ y ω ↦ by
    calc ‖f_rev s y ω‖
        ≤ ‖(A (P.T - s) ω).adjoint (radialProj 0 r_p y)‖ + ‖g_rhs (P.T - s) ω‖ :=
          norm_add_le _ _
      _ ≤ ‖A (P.T - s) ω‖ * ‖radialProj 0 r_p y‖ + M := add_le_add
          ((by rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (A (P.T - s) ω)]
               exact (A (P.T - s) ω).adjoint.le_opNorm _)) (hg_bd (P.T - s) ω)
      _ ≤ M * r_p + M := add_le_add (mul_le_mul (hA_bd (P.T - s) ω)
          (by simpa only [sub_zero] using radialProj_norm_le 0 hr_p.le y)
          (norm_nonneg _) hA.hM_pos.le) le_rfl
      _ = M_rev := by dsimp [M_rev]; ring
  have hf_rev_lip : ∀ s ∈ Icc 0 P.T, ∀ y₁ y₂ ω,
      ‖f_rev s y₁ ω - f_rev s y₂ ω‖ ≤ M_rev * ‖y₁ - y₂‖ := fun s _ y₁ y₂ ω ↦ by
    rw [show f_rev s y₁ ω - f_rev s y₂ ω =
        (A (P.T - s) ω).adjoint (radialProj 0 r_p y₁ - radialProj 0 r_p y₂) from
      (by simp [f_rev, map_sub])]
    calc ‖(A (P.T - s) ω).adjoint (radialProj 0 r_p y₁ - radialProj 0 r_p y₂)‖
        ≤ ‖A (P.T - s) ω‖ * ‖radialProj 0 r_p y₁ - radialProj 0 r_p y₂‖ := by
          rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (A (P.T - s) ω)]
          exact (A (P.T - s) ω).adjoint.le_opNorm _
      _ ≤ M * ‖y₁ - y₂‖ := mul_le_mul (hA_bd (P.T - s) ω)
          (by simpa [dist_eq_norm] using (radialProj_lipschitz 0 hr_p).dist_le_mul y₁ y₂)
          (norm_nonneg _) hA.hM_pos.le
      _ ≤ M_rev * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_right
          (by dsimp [M_rev]; nlinarith [hA.hM_pos, hr_p]) (norm_nonneg _)
  have hf_rev_car (ω : Ω) :
      ODE.IsCaratheodoryLipschitzOn (fun s y ↦ f_rev s y ω) 0 P.T (fun _ ↦ M_rev) := by
    have hs_proj : Measurable (fun s : ℝ ↦ (proj (P.T - s), ω)) :=
      (hproj_cont.measurable.comp (measurable_const.sub measurable_id)).prodMk measurable_const
    have hm_t (y : EuclideanSpace ℝ (Fin n)) :
        AEStronglyMeasurable (fun s ↦ f_rev s y ω) (volume.restrict (Icc 0 P.T)) := by
      have hA_s : Measurable (fun s : ℝ ↦ (A (P.T - s) ω).adjoint (radialProj 0 r_p y)) :=
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
          (radialProj 0 r_p y)).continuous.measurable.comp
          ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
            (F := EuclideanSpace ℝ (Fin n))).continuous.measurable.comp (hA_joint.comp hs_proj))
      have hg_s : Measurable (fun s : ℝ ↦ g_rhs (P.T - s) ω) :=
        (hL_joint.comp hs_proj).neg
      exact (hA_s.add hg_s).stronglyMeasurable.aestronglyMeasurable
    refine ⟨hT.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall (fun _ ↦ hM_rev), hm_t,
      IntegrableOn.of_bound measure_Icc_lt_top (hm_t 0) M_rev ?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun s hs ↦ hf_rev_bd s hs 0 ω
    · rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun s hs y₁ y₂ ↦ hf_rev_lip s hs y₁ y₂ ω
  have hsol_fwd := measurable_forwardSol_param hT hM_rev f_rev p_T hpT_meas hf_rev_meas
    hf_rev_bd hf_rev_lip hf_rev_car
  have hp_meas : ∀ t ∈ Icc 0 P.T, Measurable (fun ω ↦ p t ω) := by
    intro t ht
    have hpt_eq : (fun ω ↦ p t ω) = fun ω ↦ (hf_rev_car ω).forwardSol (p_T ω) (P.T - t) := by
      funext ω
      have hp_rev_cont : ContinuousOn (fun s ↦ p (P.T - s) ω) (Icc 0 P.T) :=
        (uIcc_of_le hT.le ▸ (hp_spec ω).1.continuousOn).comp
          (continuous_const.sub continuous_id).continuousOn fun _ hs ↦
            ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hsol_rev : ∀ s ∈ Icc 0 P.T,
          p (P.T - s) ω = p_T ω + ∫ r in (0 : ℝ)..s, f_rev r (p (P.T - r) ω) ω := by
        intro s hs
        dsimp only [p]
        rw [(hp_spec ω).2.2.1 (P.T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
        congr 1
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun τ ↦ (A τ ω).adjoint (p τ ω) + g_rhs τ ω) P.T (a := 0) (b := s)
        simp only [sub_zero] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hs.1] at hr
        have hr_T : P.T - r ∈ Icc 0 P.T := ⟨by linarith [hr.2, hs.2], by linarith [hr.1]⟩
        have hproj_r : radialProj 0 r_p (p (P.T - r) ω) = p (P.T - r) ω :=
          radialProj_eq_self (by simpa only [sub_zero] using (hp_bd ω _ hr_T).trans (by linarith))
        dsimp only [f_rev]
        rw [hproj_r]
      have heq := (hf_rev_car ω).eqOn_forwardSol_of_eq_add_intervalIntegral hp_rev_cont hsol_rev
        (show P.T - t ∈ Icc 0 P.T from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      dsimp only [p] at heq ⊢
      rwa [sub_sub_cancel] at heq
    rw [hpt_eq]
    exact hsol_fwd (P.T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact ⟨p, hp_adj, hp_meas, hp_bd⟩

private lemma ae_hamiltonian_le_of_val {n m : ℕ} {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {P : EnsembleProblem n m Ω} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {x_star p : ℝ → Ω → EuclideanSpace ℝ (Fin n)} {δ M : ℝ} {θ : ℝ → ℝ}
    (hmin : IsW11LocalMinimizer P u_star x_star)
    (hA : EnsemblePMPAssumption P u_star x_star δ M θ)
    (hp_adj : IsEnsembleAdjoint P u_star x_star p)
    (hp_meas : ∀ t ∈ Icc 0 P.T, Measurable (fun ω ↦ p t ω))
    (hp_bd : ∀ ω, ∀ t ∈ Icc 0 P.T, ‖p t ω‖ ≤ M * (1 + P.T) * Real.exp (M * P.T))
    {v : EuclideanSpace ℝ (Fin m)} (hv : v ∈ P.U) :
    ∀ᵐ τ ∂volume.restrict (Icc 0 P.T),
      ensembleHamiltonian P (x_star τ) (p τ) v τ ≤
        ensembleHamiltonian P (x_star τ) (p τ) (u_star τ) τ := by
  have hT := P.hT
  have : IsProbabilityMeasure P.μ := P.isProb
  obtain ⟨hx_adm, ε₀, hε₀_pos, hε₀_min⟩ := isW11LocalMinimizer_iff.mp hmin
  have hx_adm' := isAdmissiblePair_iff.mp hx_adm
  have hx_sol' := isEnsembleSolution_iff.mp hx_adm'.2.2.1
  have hu_star' := isAdmissibleControl_iff.mp hx_adm'.1
  have hp_adj' := isEnsembleAdjoint_iff.mp hp_adj
  let M_p := M * (1 + P.T) * Real.exp (M * P.T)
  have hMp_nn : 0 ≤ M_p := by dsimp [M_p]; have := hA.hM_pos.le; have := hT.le; positivity
  let C₀ := 2 * M * Real.exp (M * P.T)
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; have := hA.hM_pos; positivity
  let C_w11 := 2 * M * (1 + (P.T + M * P.T) * Real.exp (M * P.T))
  have hCw11_pos : 0 < C_w11 := by
    dsimp [C_w11]; have := hA.hM_pos; have := hT.le; positivity
  let K_rem := 2 * M * C₀ * (M_p + 1) + P.T * M * (M_p + 1) * C₀ ^ 2
  have hx_joint : Measurable (fun q : Icc 0 P.T × Ω ↦ x_star q.1.1 q.2) :=
    measurable_joint_state hx_adm
  have hp_joint : Measurable (fun q : Icc 0 P.T × Ω ↦ p q.1.1 q.2) :=
    measurable_of_continuousOn_measurable hT p
      (fun ω ↦ uIcc_of_le hT.le ▸ (hp_adj'.1 ω).continuousOn) hp_meas
  have hu_star_m := measurable_u_sub hx_adm'.1
  let F_v : Icc 0 P.T × Ω → ℝ := fun q ↦
    (⟪p q.1.1 q.2, P.b q.1.1 (x_star q.1.1 q.2) v q.2⟫_ℝ -
      P.L q.1.1 (x_star q.1.1 q.2) v q.2) -
    (⟪p q.1.1 q.2, P.b q.1.1 (x_star q.1.1 q.2) (u_star q.1.1) q.2⟫_ℝ -
      P.L q.1.1 (x_star q.1.1 q.2) (u_star q.1.1) q.2)
  have hFv_m : Measurable F_v := by
    have hv_c : Measurable (fun _ : Icc 0 P.T × Ω ↦ (⟨v, hv⟩ : ↥P.U)) := measurable_const
    have hb_v := hA.measurable_b.comp
      (measurable_fst.prodMk (hx_joint.prodMk (hv_c.prodMk measurable_snd)))
    have hL_v := hA.measurable_L.comp
      (measurable_fst.prodMk (hx_joint.prodMk (hv_c.prodMk measurable_snd)))
    have hb_s := hA.measurable_b.comp
      (measurable_fst.prodMk (hx_joint.prodMk
        ((hu_star_m.comp measurable_fst).prodMk measurable_snd)))
    have hL_s := hA.measurable_L.comp
      (measurable_fst.prodMk (hx_joint.prodMk
        ((hu_star_m.comp measurable_fst).prodMk measurable_snd)))
    exact ((continuous_inner.measurable.comp (hp_joint.prodMk hb_v)).sub hL_v).sub
      ((continuous_inner.measurable.comp (hp_joint.prodMk hb_s)).sub hL_s)
  have hFv_bd : ∀ q, |F_v q| ≤ 2 * (M_p * M + M) := fun q ↦ by
    have h1 : |⟪p q.1.1 q.2, P.b q.1.1 (x_star q.1.1 q.2) v q.2⟫_ℝ -
        P.L q.1.1 (x_star q.1.1 q.2) v q.2| ≤ M_p * M + M :=
      (abs_sub _ _).trans (add_le_add
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hp_bd q.2 q.1.1 q.1.2)
          (hA.bound_b q.1.1 q.1.2 q.2 _ (Metric.mem_ball_self hA.hδ_pos) v hv)
          (norm_nonneg _) hMp_nn))
        (hA.bound_L q.1.1 q.1.2 q.2 _ (Metric.mem_ball_self hA.hδ_pos) v hv))
    have h2 : |⟪p q.1.1 q.2, P.b q.1.1 (x_star q.1.1 q.2) (u_star q.1.1) q.2⟫_ℝ -
        P.L q.1.1 (x_star q.1.1 q.2) (u_star q.1.1) q.2| ≤ M_p * M + M :=
      (abs_sub _ _).trans (add_le_add
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hp_bd q.2 q.1.1 q.1.2)
          (hA.bound_b q.1.1 q.1.2 q.2 _ (Metric.mem_ball_self hA.hδ_pos) _
            (hu_star'.2 q.1.1 q.1.2))
          (norm_nonneg _) hMp_nn))
        (hA.bound_L q.1.1 q.1.2 q.2 _ (Metric.mem_ball_self hA.hδ_pos) _
          (hu_star'.2 q.1.1 q.1.2)))
    exact (abs_sub _ _).trans (by linarith)
  let g_v : ℝ → ℝ := fun t ↦ ∫ ω, F_v (Set.projIcc 0 P.T hT.le t, ω) ∂P.μ
  have hg_int : IntervalIntegrable g_v volume 0 P.T :=
    intervalIntegrable_avg_bound hT F_v hFv_m hFv_bd
  have hg_eq : ∀ s ∈ Icc 0 P.T, g_v s =
      ensembleHamiltonian P (x_star s) (p s) v s -
        ensembleHamiltonian P (x_star s) (p s) (u_star s) s := by
    intro s hs
    have hp_s : Measurable (fun ω ↦ p s ω) := hp_meas s hs
    have hx_s : Measurable (fun ω ↦ x_star s ω) := hx_adm'.2.1 s hs
    have h1_m : Measurable
        (fun ω ↦ ⟪p s ω, P.b s (x_star s ω) v ω⟫_ℝ - P.L s (x_star s ω) v ω) := by
      have hs_c : Measurable (fun _ : Ω ↦ (⟨s, hs⟩ : Icc 0 P.T)) := measurable_const
      have hv_c : Measurable (fun _ : Ω ↦ (⟨v, hv⟩ : ↥P.U)) := measurable_const
      have hb_t := hA.measurable_b.comp (hs_c.prodMk (hx_s.prodMk (hv_c.prodMk measurable_id)))
      have hL_t := hA.measurable_L.comp (hs_c.prodMk (hx_s.prodMk (hv_c.prodMk measurable_id)))
      exact (continuous_inner.measurable.comp (hp_s.prodMk hb_t)).sub hL_t
    have h2_m : Measurable (fun ω ↦
        ⟪p s ω, P.b s (x_star s ω) (u_star s) ω⟫_ℝ - P.L s (x_star s ω) (u_star s) ω) := by
      have hs_c : Measurable (fun _ : Ω ↦ (⟨s, hs⟩ : Icc 0 P.T)) := measurable_const
      have hu_c : Measurable (fun _ : Ω ↦ (⟨u_star s, hu_star'.2 s hs⟩ : ↥P.U)) :=
        measurable_const
      have hb_t := hA.measurable_b.comp (hs_c.prodMk (hx_s.prodMk (hu_c.prodMk measurable_id)))
      have hL_t := hA.measurable_L.comp (hs_c.prodMk (hx_s.prodMk (hu_c.prodMk measurable_id)))
      exact (continuous_inner.measurable.comp (hp_s.prodMk hb_t)).sub hL_t
    have h1_i : Integrable
        (fun ω ↦ ⟪p s ω, P.b s (x_star s ω) v ω⟫_ℝ - P.L s (x_star s ω) v ω) P.μ :=
      Integrable.of_bound h1_m.stronglyMeasurable.aestronglyMeasurable (M_p * M + M)
        (Eventually.of_forall fun ω ↦ (abs_sub _ _).trans (add_le_add
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hp_bd ω s hs)
            (hA.bound_b s hs ω _ (Metric.mem_ball_self hA.hδ_pos) v hv)
            (norm_nonneg _) hMp_nn))
          (hA.bound_L s hs ω _ (Metric.mem_ball_self hA.hδ_pos) v hv)))
    have h2_i : Integrable (fun ω ↦
        ⟪p s ω, P.b s (x_star s ω) (u_star s) ω⟫_ℝ - P.L s (x_star s ω) (u_star s) ω) P.μ :=
      Integrable.of_bound h2_m.stronglyMeasurable.aestronglyMeasurable (M_p * M + M)
        (Eventually.of_forall fun ω ↦ (abs_sub _ _).trans (add_le_add
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hp_bd ω s hs)
            (hA.bound_b s hs ω _ (Metric.mem_ball_self hA.hδ_pos) _ (hu_star'.2 s hs))
            (norm_nonneg _) hMp_nn))
          (hA.bound_L s hs ω _ (Metric.mem_ball_self hA.hδ_pos) _ (hu_star'.2 s hs))))
    dsimp only [g_v]
    simp only [F_v, Set.projIcc_of_mem hT.le hs]
    rw [integral_sub h1_i h2_i, ensembleHamiltonian_apply, ensembleHamiltonian_apply]
  have hae_res : ∀ᵐ τ ∂volume.restrict (Icc 0 P.T),
      τ ∈ Ioo 0 P.T ∧ HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, g_v s) (g_v τ) τ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have h0_ne : ∀ᵐ τ ∂volume, τ ≠ (0 : ℝ) :=
      ae_iff.mpr (by simp [measure_singleton (0 : ℝ)])
    have hT_ne : ∀ᵐ τ ∂volume, τ ≠ P.T :=
      ae_iff.mpr (by simp [measure_singleton P.T])
    filter_upwards [hg_int.ae_hasDerivAt_integral, h0_ne, hT_ne] with τ hτ_d hτ0 hτT hτI
    refine ⟨⟨lt_of_le_of_ne hτI.1 hτ0.symm, lt_of_le_of_ne hτI.2 hτT⟩, ?_⟩
    exact hτ_d (uIcc_of_le hT.le ▸ hτI) 0 (uIcc_of_le hT.le ▸ left_mem_Icc.mpr hT.le)
  filter_upwards [hae_res] with τ ⟨hτ, hderiv⟩
  let x_needle (ε : ℝ) (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
    (needle_b_trunc_car hA hx_adm (needleControl u_star τ ε v)
      (isAdmissibleControl_needle P u_star hx_adm'.1 τ ε hv) ω).forwardSol (P.x₀ ω) t
  let r_g (ε : ℝ) (ω : Ω) : ℝ :=
    P.g (x_needle ε P.T ω) ω - P.g (x_star P.T ω) ω -
      fderiv ℝ (fun y ↦ P.g y ω) (x_star P.T ω) (x_needle ε P.T ω - x_star P.T ω)
  let ε₁ : ℝ := min τ (min ((δ / 2) / C₀) (ε₀ / C_w11))
  have hε₁_pos : 0 < ε₁ :=
    lt_min hτ.1 (lt_min (div_pos (half_pos hA.hδ_pos) hC₀_pos) (div_pos hε₀_pos hCw11_pos))
  have h_inv_rg_tend :
      Tendsto (fun ε : ℝ ↦ ∫ ω, ε⁻¹ * r_g ε ω ∂P.μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        AEStronglyMeasurable (fun ω ↦ ε⁻¹ * r_g ε ω) P.μ := by
      filter_upwards [Ioo_mem_nhdsGT hε₁_pos] with ε hε_mem
      have hε : 0 < ε := hε_mem.1
      have hε_left : 0 ≤ τ - ε := by linarith [hε_mem.2.trans_le (min_le_left _ _)]
      have hε_small : C₀ * ε ≤ δ / 2 := by
        have h1 : ε ≤ (δ / 2) / C₀ :=
          hε_mem.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
        exact (mul_comm C₀ ε).trans_le ((le_div_iff₀ hC₀_pos).mp h1)
      have hest := needle_state_estimates hA hx_adm hτ hv hε hε_left hε_small
      have hadm_ε := isAdmissiblePair_iff.mp hest.1
      have hxε_m : Measurable (fun ω ↦ x_needle ε P.T ω) :=
        hadm_ε.2.1 P.T (right_mem_Icc.mpr hT.le)
      have hxs_m : Measurable (fun ω ↦ x_star P.T ω) :=
        hx_adm'.2.1 P.T (right_mem_Icc.mpr hT.le)
      have hg1_m : Measurable (fun ω ↦ P.g (x_needle ε P.T ω) ω) :=
        hA.measurable_g.comp (hxε_m.prodMk measurable_id)
      have hg2_m : Measurable (fun ω ↦ P.g (x_star P.T ω) ω) :=
        hA.measurable_g.comp (hxs_m.prodMk measurable_id)
      have hfd_m : Measurable (fun ω ↦ fderiv ℝ (fun y ↦ P.g y ω) (x_star P.T ω)) :=
        measurable_fderiv_eval_param (fun ω y ↦ P.g y ω) (fun ω ↦ x_star P.T ω)
          (fun _ ↦ hA.measurable_g.comp ((hxs_m.add measurable_const).prodMk measurable_id))
          (fun ω ↦ hA.diff_g ω (x_star P.T ω) (Metric.mem_ball_self hA.hδ_pos))
      have hlin_m : Measurable (fun ω ↦
          fderiv ℝ (fun y ↦ P.g y ω) (x_star P.T ω) (x_needle ε P.T ω - x_star P.T ω)) :=
        isBoundedBilinearMap_apply.continuous.measurable.comp (hfd_m.prodMk (hxε_m.sub hxs_m))
      exact ((measurable_const.mul ((hg1_m.sub hg2_m).sub hlin_m)).stronglyMeasurable
        ).aestronglyMeasurable
    have h_bd : ∃ C, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂P.μ, ‖ε⁻¹ * r_g ε ω‖ ≤ C := by
      refine ⟨2 * M * C₀, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hε₁_pos] with ε hε_mem
      have hε : 0 < ε := hε_mem.1
      have hε_left : 0 ≤ τ - ε := by linarith [hε_mem.2.trans_le (min_le_left _ _)]
      have hε_small : C₀ * ε ≤ δ / 2 := by
        have h1 : ε ≤ (δ / 2) / C₀ :=
          hε_mem.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
        exact (mul_comm C₀ ε).trans_le ((le_div_iff₀ hC₀_pos).mp h1)
      have hest := needle_state_estimates hA hx_adm hτ hv hε hε_left hε_small
      refine Eventually.of_forall fun ω ↦ ?_
      have hclose : ‖x_needle ε P.T ω - x_star P.T ω‖ ≤ C₀ * ε :=
        hest.2.2.1 ω P.T (right_mem_Icc.mpr hT.le)
      have hball : x_needle ε P.T ω ∈ Metric.ball (x_star P.T ω) δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact hclose.trans_lt (hε_small.trans_lt (half_lt_self hA.hδ_pos))
      have hdg := hA.lip_g ω _ hball _ (Metric.mem_ball_self hA.hδ_pos)
      have hlin : ‖fderiv ℝ (fun y ↦ P.g y ω) (x_star P.T ω)
          (x_needle ε P.T ω - x_star P.T ω)‖ ≤ M * ‖x_needle ε P.T ω - x_star P.T ω‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          (norm_fderiv_le_of_lip_ball hA.hδ_pos hA.hM_pos.le
            (hA.diff_g ω (x_star P.T ω) (Metric.mem_ball_self hA.hδ_pos))
            fun y hy ↦ hA.lip_g ω y hy _ (Metric.mem_ball_self hA.hδ_pos)) (norm_nonneg _))
      have hrg_bd : |r_g ε ω| ≤ 2 * M * (C₀ * ε) := by
        dsimp only [r_g]
        calc |P.g (x_needle ε P.T ω) ω - P.g (x_star P.T ω) ω -
              fderiv ℝ (fun y ↦ P.g y ω) (x_star P.T ω) (x_needle ε P.T ω - x_star P.T ω)|
            ≤ |P.g (x_needle ε P.T ω) ω - P.g (x_star P.T ω) ω| +
              ‖fderiv ℝ (fun y ↦ P.g y ω) (x_star P.T ω) (x_needle ε P.T ω - x_star P.T ω)‖ :=
              abs_sub _ _
          _ ≤ M * ‖x_needle ε P.T ω - x_star P.T ω‖ +
              M * ‖x_needle ε P.T ω - x_star P.T ω‖ := add_le_add hdg hlin
          _ ≤ M * (C₀ * ε) + M * (C₀ * ε) :=
              add_le_add (mul_le_mul_of_nonneg_left hclose hA.hM_pos.le)
                (mul_le_mul_of_nonneg_left hclose hA.hM_pos.le)
          _ = 2 * M * (C₀ * ε) := by ring
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε)]
      calc ε⁻¹ * |r_g ε ω| ≤ ε⁻¹ * (2 * M * (C₀ * ε)) :=
            mul_le_mul_of_nonneg_left hrg_bd (inv_pos.mpr hε).le
        _ = 2 * M * C₀ := by field_simp [hε.ne']
    have h_lim : ∀ᵐ ω ∂P.μ, Tendsto (fun ε : ℝ ↦ ε⁻¹ * r_g ε ω) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine Eventually.of_forall fun ω ↦ ?_
      rw [Metric.tendsto_nhds]
      intro η hη
      have hdiff :=
        (hA.diff_g ω (x_star P.T ω) (Metric.mem_ball_self hA.hδ_pos)).hasFDerivAt.isLittleO
      have hbo := hdiff.bound (div_pos (half_pos hη) hC₀_pos)
      rw [Metric.eventually_nhds_iff] at hbo
      rcases hbo with ⟨r, hr_pos, hr_bound⟩
      let ε₂ : ℝ := min ε₁ (r / C₀)
      have hε₂_pos : 0 < ε₂ := lt_min hε₁_pos (div_pos hr_pos hC₀_pos)
      filter_upwards [Ioo_mem_nhdsGT hε₂_pos] with ε hε_mem
      have hε : 0 < ε := hε_mem.1
      have hε₁_lt : ε < ε₁ := hε_mem.2.trans_le (min_le_left _ _)
      have hε_left : 0 ≤ τ - ε := by linarith [hε₁_lt.trans_le (min_le_left _ _)]
      have hε_small : C₀ * ε ≤ δ / 2 := by
        have h1 : ε ≤ (δ / 2) / C₀ :=
          hε₁_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
        exact (mul_comm C₀ ε).trans_le ((le_div_iff₀ hC₀_pos).mp h1)
      have hest := needle_state_estimates hA hx_adm hτ hv hε hε_left hε_small
      have hclose : ‖x_needle ε P.T ω - x_star P.T ω‖ ≤ C₀ * ε :=
        hest.2.2.1 ω P.T (right_mem_Icc.mpr hT.le)
      have hdist_r : dist (x_needle ε P.T ω) (x_star P.T ω) < r := by
        rw [dist_eq_norm]
        have hε_r : ε < r / C₀ := hε_mem.2.trans_le (min_le_right _ _)
        exact hclose.trans_lt ((mul_comm C₀ ε).trans_lt ((lt_div_iff₀ hC₀_pos).mp hε_r))
      have hrg_η : |r_g ε ω| ≤ ((η / 2) / C₀) * (C₀ * ε) := by
        have hb := hr_bound hdist_r
        dsimp only [r_g]
        rw [Real.norm_eq_abs] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left hclose (by positivity))
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hε)]
      calc ε⁻¹ * |r_g ε ω| ≤ ε⁻¹ * (((η / 2) / C₀) * (C₀ * ε)) :=
            mul_le_mul_of_nonneg_left hrg_η (inv_pos.mpr hε).le
        _ = η / 2 := by field_simp [hε.ne', hC₀_pos.ne']
        _ < η := half_lt_self hη
    simpa only [integral_zero] using
      MeasureTheory.tendsto_integral_filter_of_norm_le_const h_meas h_bd h_lim
  have htend_lhs :
      Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ s in (τ - ε)..τ, g_v s) (𝓝[>] (0 : ℝ)) (𝓝 (g_v τ)) :=
    tendsto_avg_Ioc_left_of_hasDerivAt hg_int hτ hderiv
  have htend_rhs :
      Tendsto (fun ε : ℝ ↦ (∫ ω, ε⁻¹ * r_g ε ω ∂P.μ) + K_rem * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hK_tend : Tendsto (fun ε : ℝ ↦ K_rem * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [id_eq, mul_zero] using
        (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul K_rem
    simpa only [add_zero] using h_inv_rg_tend.add hK_tend
  have h_ev_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε⁻¹ * ∫ s in (τ - ε)..τ, g_v s ≤ (∫ ω, ε⁻¹ * r_g ε ω ∂P.μ) + K_rem * ε := by
    filter_upwards [Ioo_mem_nhdsGT hε₁_pos] with ε hε_mem
    have hε : 0 < ε := hε_mem.1
    have hε_left : 0 ≤ τ - ε := by linarith [hε_mem.2.trans_le (min_le_left _ _)]
    have hε_small : C₀ * ε ≤ δ / 2 := by
      have h1 : ε ≤ (δ / 2) / C₀ :=
        hε_mem.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      exact (mul_comm C₀ ε).trans_le ((le_div_iff₀ hC₀_pos).mp h1)
    have hε_w11 : C_w11 * ε ≤ ε₀ := by
      have h1 : ε ≤ ε₀ / C_w11 :=
        hε_mem.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      exact (mul_comm C_w11 ε).trans_le ((le_div_iff₀ hCw11_pos).mp h1)
    have hest := needle_state_estimates hA hx_adm hτ hv hε hε_left hε_small
    have hcost_ge : 0 ≤ ensembleCost P (needleControl u_star τ ε v) (x_needle ε) -
        ensembleCost P u_star x_star :=
      sub_nonneg.mpr (hε₀_min _ _ hest.1 fun ω ↦ (hest.2.2.2 ω).trans hε_w11)
    have hdiff_le := needle_cost_diff_le hA hx_adm hp_adj hp_meas hp_bd hτ hv hε hε_left hε_small
    have hcongr_int : (∫ s in (τ - ε)..τ,
        (ensembleHamiltonian P (x_star s) (p s) v s -
          ensembleHamiltonian P (x_star s) (p s) (u_star s) s)) =
        ∫ s in (τ - ε)..τ, g_v s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by linarith : τ - ε ≤ τ)] at hs
      exact (hg_eq s ⟨by linarith [hs.1], by linarith [hs.2, hτ.2]⟩).symm
    dsimp only at hdiff_le
    rw [hcongr_int] at hdiff_le
    have h_raw : ∫ s in (τ - ε)..τ, g_v s ≤ (∫ ω, r_g ε ω ∂P.μ) + K_rem * ε ^ 2 := by
      linarith
    have h_div : ε⁻¹ * ∫ s in (τ - ε)..τ, g_v s ≤
        ε⁻¹ * ((∫ ω, r_g ε ω ∂P.μ) + K_rem * ε ^ 2) :=
      mul_le_mul_of_nonneg_left h_raw (inv_pos.mpr hε).le
    have h_rhs_eq : ε⁻¹ * ((∫ ω, r_g ε ω ∂P.μ) + K_rem * ε ^ 2) =
        (∫ ω, ε⁻¹ * r_g ε ω ∂P.μ) + K_rem * ε := by
      rw [mul_add, integral_const_mul]
      have : ε⁻¹ * (K_rem * ε ^ 2) = K_rem * ε := by field_simp [hε.ne']
      rw [this]
    exact h_div.trans_eq h_rhs_eq
  have hgv_nonpos : g_v τ ≤ 0 := le_of_tendsto_of_tendsto htend_lhs htend_rhs h_ev_le
  rw [hg_eq τ (Ioo_subset_Icc_self hτ)] at hgv_nonpos
  linarith

/-- **Ensemble Pontryagin Maximum Principle for Problem $(\mathbf{P})$ (Theorem 3.1).**
Under `(A1)–(A6)` (`EnsemblePMPAssumption`), every $W^{1,1}$-local minimizer `(u_star, x_star)`
admits an adjoint trajectory `p : ℝ → Ω → ℝⁿ` satisfying the backward adjoint ODE
`IsEnsembleAdjoint` with uniform bound `‖p t ω‖ ≤ M (1 + T) e^{MT}`, such that `u_star(t)`
maximizes the ensemble Hamiltonian `ensembleHamiltonian` over `P.U` for a.e. `t ∈ [0, T]`. -/
theorem pontryagin_maximum_principle {n m : ℕ} {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {P : EnsembleProblem n m Ω} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {x_star : ℝ → Ω → EuclideanSpace ℝ (Fin n)} {δ M : ℝ} {θ : ℝ → ℝ}
    (hmin : IsW11LocalMinimizer P u_star x_star)
    (hA : EnsemblePMPAssumption P u_star x_star δ M θ) :
    ∃ p : ℝ → Ω → EuclideanSpace ℝ (Fin n),
      IsEnsembleAdjoint P u_star x_star p ∧
      (∀ t ∈ Icc 0 P.T, Measurable (fun ω ↦ p t ω)) ∧
      (∀ ω, ∀ t ∈ Icc 0 P.T, ‖p t ω‖ ≤ M * (1 + P.T) * Real.exp (M * P.T)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 P.T),
        IsMaxOn (fun u ↦ ensembleHamiltonian P (x_star t) (p t) u t) P.U (u_star t)) := by
  have hx_adm : IsAdmissiblePair P u_star x_star := (isW11LocalMinimizer_iff.mp hmin).1
  have hx_adm' := isAdmissiblePair_iff.mp hx_adm
  obtain ⟨p, hp_adj, hp_meas, hp_bd⟩ := ensemble_adjoint_exists hA hx_adm
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense ↥P.U
  have : Countable D₀ := hD₀_cnt.to_subtype
  have h_ae_all : ∀ᵐ t ∂volume.restrict (Icc 0 P.T), ∀ v : D₀,
      ensembleHamiltonian P (x_star t) (p t) v.1.1 t ≤
        ensembleHamiltonian P (x_star t) (p t) (u_star t) t :=
    ae_all_iff.mpr fun v ↦ ae_hamiltonian_le_of_val hmin hA hp_adj hp_meas hp_bd v.1.2
  let M_p := M * (1 + P.T) * Real.exp (M * P.T)
  have hMp_nn : 0 ≤ M_p := by dsimp [M_p]; have := hA.hM_pos.le; have := P.hT.le; positivity
  refine ⟨p, hp_adj, hp_meas, hp_bd, ?_⟩
  filter_upwards [h_ae_all, ae_restrict_mem measurableSet_Icc] with t ht_D₀ htT
  intro u hu
  have : IsProbabilityMeasure P.μ := P.isProb
  have h_int (w : EuclideanSpace ℝ (Fin m)) (hw : w ∈ P.U) :
      Integrable (fun ω ↦ ⟪p t ω, P.b t (x_star t ω) w ω⟫_ℝ - P.L t (x_star t ω) w ω) P.μ := by
    have hp_t := hp_meas t htT
    have hx_t := hx_adm'.2.1 t htT
    have ht_c : Measurable (fun _ : Ω ↦ (⟨t, htT⟩ : Icc 0 P.T)) := measurable_const
    have hw_c : Measurable (fun _ : Ω ↦ (⟨w, hw⟩ : ↥P.U)) := measurable_const
    have hb_t := hA.measurable_b.comp (ht_c.prodMk (hx_t.prodMk (hw_c.prodMk measurable_id)))
    have hL_t := hA.measurable_L.comp (ht_c.prodMk (hx_t.prodMk (hw_c.prodMk measurable_id)))
    have hm := (continuous_inner.measurable.comp (hp_t.prodMk hb_t)).sub hL_t
    exact Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable (M_p * M + M)
      (Eventually.of_forall fun ω ↦ (abs_sub _ _).trans (add_le_add
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hp_bd ω t htT)
          (hA.bound_b t htT ω _ (Metric.mem_ball_self hA.hδ_pos) w hw)
          (norm_nonneg _) hMp_nn))
        (hA.bound_L t htT ω _ (Metric.mem_ball_self hA.hδ_pos) w hw)))
  have hφ_cont : Continuous
      (fun w : ↥P.U ↦ ensembleHamiltonian P (x_star t) (p t) w.1 t) := by
    have hC_nn : 0 ≤ M_p * M + M := add_nonneg (mul_nonneg hMp_nn hA.hM_pos.le) hA.hM_pos.le
    have hden_pos : 0 < M_p * M + M + 1 := by linarith
    refine Metric.continuous_iff.mpr fun w₁ ε hε ↦ ⟨ε / (M_p * M + M + 1), div_pos hε hden_pos, ?_⟩
    intro w₂ hw₂
    have hdiff : |ensembleHamiltonian P (x_star t) (p t) w₂.1 t -
        ensembleHamiltonian P (x_star t) (p t) w₁.1 t| ≤
        (M_p * M + M) * dist w₂ w₁ := by
      rw [ensembleHamiltonian_apply, ensembleHamiltonian_apply, ← integral_sub
        (h_int w₂.1 w₂.2) (h_int w₁.1 w₁.2), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpt : ∀ ω, ‖(⟪p t ω, P.b t (x_star t ω) w₂.1 ω⟫_ℝ - P.L t (x_star t ω) w₂.1 ω) -
          (⟪p t ω, P.b t (x_star t ω) w₁.1 ω⟫_ℝ - P.L t (x_star t ω) w₁.1 ω)‖ ≤
          (M_p * M + M) * dist w₂ w₁ := fun ω ↦ by
        have heq : (⟪p t ω, P.b t (x_star t ω) w₂.1 ω⟫_ℝ - P.L t (x_star t ω) w₂.1 ω) -
            (⟪p t ω, P.b t (x_star t ω) w₁.1 ω⟫_ℝ - P.L t (x_star t ω) w₁.1 ω) =
            ⟪p t ω, P.b t (x_star t ω) w₂.1 ω - P.b t (x_star t ω) w₁.1 ω⟫_ℝ -
              (P.L t (x_star t ω) w₂.1 ω - P.L t (x_star t ω) w₁.1 ω) := by
          rw [inner_sub_right]; ring
        rw [Real.norm_eq_abs, heq]
        have hb := hA.lip_b t htT ω _ (Metric.mem_ball_self hA.hδ_pos)
          _ (Metric.mem_ball_self hA.hδ_pos) w₂.1 w₂.2 w₁.1 w₁.2
        have hL := hA.lip_L t htT ω _ (Metric.mem_ball_self hA.hδ_pos)
          _ (Metric.mem_ball_self hA.hδ_pos) w₂.1 w₂.2 w₁.1 w₁.2
        simp only [sub_self, norm_zero, zero_add] at hb hL
        calc |⟪p t ω, P.b t (x_star t ω) w₂.1 ω - P.b t (x_star t ω) w₁.1 ω⟫_ℝ -
              (P.L t (x_star t ω) w₂.1 ω - P.L t (x_star t ω) w₁.1 ω)|
            ≤ |⟪p t ω, P.b t (x_star t ω) w₂.1 ω - P.b t (x_star t ω) w₁.1 ω⟫_ℝ| +
              |P.L t (x_star t ω) w₂.1 ω - P.L t (x_star t ω) w₁.1 ω| := abs_sub _ _
          _ ≤ M_p * (M * ‖w₂.1 - w₁.1‖) + M * ‖w₂.1 - w₁.1‖ := add_le_add
              ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hp_bd ω t htT) hb
                (norm_nonneg _) hMp_nn)) hL
          _ = (M_p * M + M) * dist w₂ w₁ := by rw [Subtype.dist_eq, dist_eq_norm]; ring
      exact (integral_mono ((h_int w₂.1 w₂.2).sub (h_int w₁.1 w₁.2)).norm
        (integrable_const _) hpt).trans_eq (by
        rw [integral_const, probReal_univ, one_smul])
    rw [Real.dist_eq]
    calc |ensembleHamiltonian P (x_star t) (p t) w₂.1 t -
          ensembleHamiltonian P (x_star t) (p t) w₁.1 t|
        ≤ (M_p * M + M) * dist w₂ w₁ := hdiff
      _ ≤ (M_p * M + M) * (ε / (M_p * M + M + 1)) :=
          mul_le_mul_of_nonneg_left hw₂.le hC_nn
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ hden_pos]
          nlinarith [hε]
  let S : Set ↥P.U := {w | ensembleHamiltonian P (x_star t) (p t) w.1 t ≤
    ensembleHamiltonian P (x_star t) (p t) (u_star t) t}
  have hS_closed : IsClosed S := isClosed_Iic.preimage hφ_cont
  have hD₀_sub : D₀ ⊆ S := fun w hw ↦ ht_D₀ ⟨w, hw⟩
  have h_univ : (Set.univ : Set ↥P.U) ⊆ S := by
    rw [← hD₀_dense.closure_eq]
    exact hS_closed.closure_subset_iff.mpr hD₀_sub
  exact h_univ (Set.mem_univ (⟨u, hu⟩ : ↥P.U))

end Papers.arxiv_2603_13587
