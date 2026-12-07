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

public import Papers.arxiv_2603_13587.SuccessiveApproximationsDefs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Descent, $L^2$ Convergence, and Uniform Convergence of Algorithm 1 (Theorem 4.1, Steps 2–3)

Monotonic cost descent, summability and $L^2$ convergence of control increments, equicontinuity
of the Hamiltonian gradient and generated controls, and uniform convergence
`‖u^{(k+1)} - u^{(k)}‖_{C([0, T])} → 0` for Algorithm 1, proved under
standard Lean axioms.

## Main declarations

* `constLambda_sub_constCE_pos`, `constLambda_pos_of_constBeta0_lt`.
* `norm_ssmForwardSol_sub_control_le`, `norm_ssmIterState_diff_le`.
* `ssmCost_ssmIter_sub`, `ssmCost_ssmIter_succ_le`, `tendsto_l2_ssmIterControl_diff`.
* `equicont_gradUHamiltonian_ssmIter`, `equicont_ssmIterControl`,
  `tendsto_uniform_ssmIterControl_diff`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.13587v1`, Section 4):
Theorem 4.1 (Steps 2–3, Eq. (4.10), Eq. (4.11), Eq. (4.12), `main.tex:711-880`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_13587

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal Interval InnerProductSpace Matrix Matrix.Norms.L2Operator

section Helpers

variable {n m d d' : ℕ} (S : SSMProblem n m d d') {M_out M_A M_B : ℝ}

/-- When `constBeta0 < S.β`, the descent coefficient `constLambda / 2 - constCE` is positive. -/
theorem constLambda_sub_constCE_pos (hβ : constBeta0 S M_out M_A M_B < S.β) :
    0 < constLambda S M_out M_A M_B / 2 - constCE S M_out M_A M_B := by
  rw [constLambda_def]; rw [constBeta0_def] at hβ; linarith

/-- When `constBeta0 < S.β`, `constLambda` is positive. -/
theorem constLambda_pos_of_constBeta0_lt (h : SSMRepairedAssumption S M_out M_A M_B)
    (hβ : constBeta0 S M_out M_A M_B < S.β) :
    0 < constLambda S M_out M_A M_B := by
  linarith [constLambda_sub_constCE_pos S hβ, h.constCE_nonneg]

/-- Control-Lipschitz bound for `S.A t ω` on `S.U`. -/
theorem norm_A_sub_le (h : SSMRepairedAssumption S M_out M_A M_B) {t : ℝ} (ht : t ∈ Icc 0 S.T)
    {ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))} (hω : ω ∈ S.ΩTilde)
    {u₁ u₂ : EuclideanSpace ℝ (Fin m)} (hu₁ : u₁ ∈ S.U) (hu₂ : u₂ ∈ S.U) :
    ‖S.A t ω u₁ - S.A t ω u₂‖ ≤ constGA S * ‖u₁ - u₂‖ := by
  obtain ⟨V, hV, hUV, hC2⟩ := h.exists_open_contDiff_u
  have hdiff : DifferentiableOn ℝ (fun u ↦ S.A t ω u) V :=
    (hC2 t ht ω hω).1.differentiableOn (by decide)
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (fun z hz ↦ ((hdiff z (hUV hz)).differentiableAt (hV.mem_nhds (hUV hz))).hasFDerivAt
      |>.hasFDerivWithinAt)
    (fun z hz ↦ h.norm_fderiv_A_le ht hω hz) h.convex_U hu₂ hu₁

/-- Control-Lipschitz bound for `S.B t ω` on `S.U`. -/
theorem norm_B_sub_le (h : SSMRepairedAssumption S M_out M_A M_B) {t : ℝ} (ht : t ∈ Icc 0 S.T)
    {ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))} (hω : ω ∈ S.ΩTilde)
    {u₁ u₂ : EuclideanSpace ℝ (Fin m)} (hu₁ : u₁ ∈ S.U) (hu₂ : u₂ ∈ S.U) :
    ‖S.B t ω u₁ - S.B t ω u₂‖ ≤ constGB S * ‖u₁ - u₂‖ := by
  obtain ⟨V, hV, hUV, hC2⟩ := h.exists_open_contDiff_u
  have hdiff : DifferentiableOn ℝ (fun u ↦ S.B t ω u) V :=
    (hC2 t ht ω hω).2.differentiableOn (by decide)
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (fun z hz ↦ ((hdiff z (hUV hz)).differentiableAt (hV.mem_nhds (hUV hz))).hasFDerivAt
      |>.hasFDerivWithinAt)
    (fun z hz ↦ h.norm_fderiv_B_le ht hω hz) h.convex_U hu₂ hu₁

private lemma continuousOn_ssmTargetAt_sub_prod (h : SSMRepairedAssumption S M_out M_A M_B) :
    ContinuousOn (fun p : ℝ × ↥S.ΩSet ↦ ssmTargetAt S p.2.1 p.1) (Icc 0 S.T ×ˢ univ) :=
  (continuousOn_ssmTargetAt_prod h).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
    fun p hp ↦ ⟨hp.1, S.hΩ_sub p.2.prop⟩

private lemma integrable_prod_of_continuousOn {f : ℝ → ↥S.ΩSet → ℝ} {C : ℝ}
    (hfc : ContinuousOn (Function.uncurry f) (Icc 0 S.T ×ˢ univ))
    (hfb : ∀ t ∈ Icc 0 S.T, ∀ ω : ↥S.ΩSet, ‖f t ω‖ ≤ C) :
    Integrable (Function.uncurry f) ((volume.restrict (uIoc 0 S.T)).prod S.μ) := by
  have : IsProbabilityMeasure S.μ := S.isProb
  rw [uIoc_of_le S.hT.le]
  have hm : (volume.restrict (Ioc 0 S.T)).prod S.μ =
      (volume.prod S.μ).restrict (Ioc 0 S.T ×ˢ univ) := by
    rw [← Measure.restrict_univ (μ := S.μ), Measure.prod_restrict, Measure.restrict_univ]
  have hasm : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Ioc 0 S.T)).prod S.μ) := by
    rw [hm]
    exact (hfc.mono (prod_mono Ioc_subset_Icc_self le_rfl)).aestronglyMeasurable
      (measurableSet_Ioc.prod MeasurableSet.univ)
  refine Integrable.of_bound hasm C ?_
  rw [hm, ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)]
  exact Eventually.of_forall fun p hp ↦ hfb p.1 (Ioc_subset_Icc_self hp.1) p.2

private lemma intervalIntegral_sq_le_mul_integral_sq {g : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hg : ContinuousOn g (Icc 0 a)) :
    (∫ s in (0 : ℝ)..a, g s) ^ 2 ≤ a * ∫ s in (0 : ℝ)..a, g s ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  let I := ∫ s in (0 : ℝ)..a, g s
  let S₂ := ∫ s in (0 : ℝ)..a, g s ^ 2
  have hi1 : IntervalIntegrable g volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha_pos.le).mpr hg.integrableOn_Icc
  have hi2 : IntervalIntegrable (fun s ↦ g s ^ 2) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha_pos.le).mpr (hg.pow 2).integrableOn_Icc
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..a, (a * g s - I) ^ 2 :=
    intervalIntegral.integral_nonneg ha_pos.le fun _ _ ↦ sq_nonneg _
  have hexp : (fun s ↦ (a * g s - I) ^ 2) =
      fun s ↦ a ^ 2 * g s ^ 2 - 2 * a * I * g s + I ^ 2 := by
    ext s; ring
  have hint : (∫ s in (0 : ℝ)..a, (a * g s - I) ^ 2) = a * (a * S₂ - I ^ 2) := by
    rw [hexp, intervalIntegral.integral_add ((hi2.const_mul (a ^ 2)).sub
      (hi1.const_mul (2 * a * I))) intervalIntegrable_const,
      intervalIntegral.integral_sub (hi2.const_mul (a ^ 2)) (hi1.const_mul (2 * a * I)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    change a ^ 2 * S₂ - 2 * a * I * I + a * I ^ 2 = a * (a * S₂ - I ^ 2)
    ring
  rw [hint] at hnn
  have : 0 ≤ a * S₂ - I ^ 2 := nonneg_of_mul_nonneg_right hnn ha_pos
  linarith

private lemma intervalIntegral_mul_primitive_eq {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 S.T)) :
    (∫ t in (0 : ℝ)..S.T, (∫ s in (0 : ℝ)..t, g s) * g t) =
      (∫ s in (0 : ℝ)..S.T, g s) ^ 2 / 2 := by
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hg_u : IntegrableOn g (uIcc 0 S.T) := by
    rw [uIcc_of_le S.hT.le]; exact hg.integrableOn_Icc
  have hF_cont : ContinuousOn F (Icc 0 S.T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) hg_u
    rwa [uIcc_of_le S.hT.le] at h
  have hF_deriv : ∀ t ∈ Ioo 0 S.T, HasDerivAt (fun r ↦ F r ^ 2 / 2) (F t * g t) t := by
    intro t ht
    have hd := (hasDerivWithinAt_intervalIntegral_right_Icc S.hT hg 0 t
      (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hd' : HasDerivAt F (g t) t :=
      hd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ (zero_add (F r)).symm)
    exact ((hd'.pow 2).div_const 2).congr_deriv (by ring)
  have hint_prod : IntervalIntegrable (fun t ↦ F t * g t) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (hF_cont.mul hg).integrableOn_Icc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le S.hT.le
    ((hF_cont.pow 2).div_const 2) hF_deriv hint_prod]
  simp [F]

end Helpers

section L2Convergence

variable {n m d d' : ℕ} (S : SSMProblem n m d d') {M_out M_A M_B : ℝ}

/-- Control-difference forward Grönwall estimate (Eq. (4.10)): for any two
continuous `S.U`-valued controls `u, v`,
`‖x_v(t, ω) - x_u(t, ω)‖ ≤ constCX * ∫_{0}^{t} ‖v(s) - u(s)‖ ds`. -/
theorem norm_ssmForwardSol_sub_control_le (h : SSMRepairedAssumption S M_out M_A M_B)
    {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu_c : ContinuousOn u (Icc 0 S.T)) (hu_U : ∀ t ∈ Icc 0 S.T, u t ∈ S.U)
    (hv_c : ContinuousOn v (Icc 0 S.T)) (hv_U : ∀ t ∈ Icc 0 S.T, v t ∈ S.U)
    {ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))} (hω : ω ∈ S.ΩSet)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) :
    ‖ssmForwardSol S h v (isAdmissibleControl_of_continuousOn hv_c hv_U) ω t -
        ssmForwardSol S h u (isAdmissibleControl_of_continuousOn hu_c hu_U) ω t‖ ≤
      constCX S M_A M_B * ∫ s in (0 : ℝ)..t, ‖v s - u s‖ := by
  let hu := isAdmissibleControl_of_continuousOn hu_c hu_U
  let hv := isAdmissibleControl_of_continuousOn hv_c hv_U
  have hω_tilde := S.hΩ_sub hω
  have hf_int := (ssmForwardField_caratheodory S h hv hω_tilde).integrableOn_comp
    (continuousOn_ssmForwardSol S h hv hω_tilde)
  have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
    (f₂ := fun s x ↦ matVec (S.A s ω (v s)) x + S.B s ω (v s))
    (ssmForwardField_caratheodory S h hu hω_tilde)
    (continuousOn_ssmForwardSol S h hu hω_tilde)
    (continuousOn_ssmForwardSol S h hv hω_tilde) hf_int
    (fun r hr ↦ by
      rw [ssmForwardSol_initial S h hu hω_tilde]
      exact ssmForwardSol_eq_add_intervalIntegral S h hu hω_tilde r hr)
    (fun r hr ↦ by
      rw [ssmForwardSol_initial S h hv hω_tilde]
      exact ssmForwardSol_eq_add_intervalIntegral S h hv hω_tilde r hr) t ht
  rw [norm_sub_rev]
  rw [ssmForwardSol_initial S h hu hω_tilde, ssmForwardSol_initial S h hv hω_tilde,
    sub_self, norm_zero, zero_add, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hgr
  have hi_f : IntervalIntegrable (fun s ↦
      ‖(matVec (S.A s ω (u s)) (ssmForwardSol S h v hv ω s) + S.B s ω (u s)) -
        (matVec (S.A s ω (v s)) (ssmForwardSol S h v hv ω s) + S.B s ω (v s))‖) volume 0 t :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      ((((ssmForwardField_caratheodory S h hu hω_tilde).integrableOn_comp
        (continuousOn_ssmForwardSol S h hv hω_tilde)).sub hf_int).norm)).mono_set
      (uIcc_subset_uIcc_left (uIcc_of_le S.hT.le ▸ ht))
  have hi_u : IntervalIntegrable (fun s ↦ ‖v s - u s‖) volume 0 t :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (hv_c.sub hu_c).norm.integrableOn_Icc).mono_set
      (uIcc_subset_uIcc_left (uIcc_of_le S.hT.le ▸ ht))
  have hmono : (∫ s in (0 : ℝ)..t,
      ‖(matVec (S.A s ω (u s)) (ssmForwardSol S h v hv ω s) + S.B s ω (u s)) -
        (matVec (S.A s ω (v s)) (ssmForwardSol S h v hv ω s) + S.B s ω (v s))‖) ≤
      (constGA S * constMX S M_A M_B + constGB S) * ∫ s in (0 : ℝ)..t, ‖v s - u s‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.1 hi_f
      (hi_u.const_mul (constGA S * constMX S M_A M_B + constGB S)) fun s hs ↦ ?_
    have hs_T : s ∈ Icc 0 S.T := ⟨hs.1, hs.2.trans ht.2⟩
    have heq : (matVec (S.A s ω (u s)) (ssmForwardSol S h v hv ω s) + S.B s ω (u s)) -
        (matVec (S.A s ω (v s)) (ssmForwardSol S h v hv ω s) + S.B s ω (v s)) =
        matVec (S.A s ω (u s) - S.A s ω (v s)) (ssmForwardSol S h v hv ω s) +
          (S.B s ω (u s) - S.B s ω (v s)) := by
      rw [matVec_sub_left]; abel
    rw [heq]
    calc ‖matVec (S.A s ω (u s) - S.A s ω (v s)) (ssmForwardSol S h v hv ω s) +
          (S.B s ω (u s) - S.B s ω (v s))‖
      _ ≤ ‖matVec (S.A s ω (u s) - S.A s ω (v s)) (ssmForwardSol S h v hv ω s)‖ +
          ‖S.B s ω (u s) - S.B s ω (v s)‖ := norm_add_le _ _
      _ ≤ ‖S.A s ω (u s) - S.A s ω (v s)‖ * ‖ssmForwardSol S h v hv ω s‖ +
          constGB S * ‖u s - v s‖ := add_le_add (norm_matVec_le _ _)
          (norm_B_sub_le S h hs_T hω_tilde (hu_U s hs_T) (hv_U s hs_T))
      _ ≤ (constGA S * ‖u s - v s‖) * constMX S M_A M_B + constGB S * ‖u s - v s‖ :=
          add_le_add (mul_le_mul (norm_A_sub_le S h hs_T hω_tilde (hu_U s hs_T) (hv_U s hs_T))
            (norm_ssmForwardSol_le_constMX S h hv hω s hs_T) (norm_nonneg _)
            (mul_nonneg h.constGA_nonneg (norm_nonneg _))) le_rfl
      _ = (constGA S * constMX S M_A M_B + constGB S) * ‖v s - u s‖ := by
          rw [norm_sub_rev (u s) (v s)]; ring
  have hexp : Real.exp (t * M_A) ≤ Real.exp (M_A * S.T) :=
    Real.exp_le_exp.mpr
      (by rw [mul_comm M_A S.T]; exact mul_le_mul_of_nonneg_right ht.2 h.hM_A_pos.le)
  have hint_nn : 0 ≤
      (constGA S * constMX S M_A M_B + constGB S) * ∫ s in (0 : ℝ)..t, ‖v s - u s‖ :=
    mul_nonneg (add_nonneg (mul_nonneg h.constGA_nonneg h.constMX_pos.le) h.constGB_nonneg)
      (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _)
  calc ‖ssmForwardSol S h u hu ω t - ssmForwardSol S h v hv ω t‖
    _ ≤ (∫ s in (0 : ℝ)..t,
        ‖(matVec (S.A s ω (u s)) (ssmForwardSol S h v hv ω s) + S.B s ω (u s)) -
          (matVec (S.A s ω (v s)) (ssmForwardSol S h v hv ω s) + S.B s ω (v s))‖) *
        Real.exp (t * M_A) := hgr
    _ ≤ ((constGA S * constMX S M_A M_B + constGB S) * ∫ s in (0 : ℝ)..t, ‖v s - u s‖) *
        Real.exp (M_A * S.T) := mul_le_mul hmono hexp (Real.exp_nonneg _) hint_nn
    _ = constCX S M_A M_B * ∫ s in (0 : ℝ)..t, ‖v s - u s‖ := by
        rw [constCX_def]; ring

/-- Step-to-step forward state difference bound (Eq. (4.10)) for Algorithm 1. -/
theorem norm_ssmIterState_diff_le (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B) (k : ℕ) {ω : ↥S.ΩSet} {t : ℝ}
    (ht : t ∈ Icc 0 S.T) :
    ‖ssmIterState S h u₀ hu₀_cont hu₀_U hlam (k + 1) t ω -
        ssmIterState S h u₀ hu₀_cont hu₀_U hlam k t ω‖ ≤
      constCX S M_A M_B * ∫ s in (0 : ℝ)..t,
        ‖ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) s -
          ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k s‖ := by
  simp only [ssmIterState_apply]
  exact norm_ssmForwardSol_sub_control_le S h
    (continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k)
    (mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k)
    (continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1))
    (mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1))
    ω.prop ht

private lemma ssmIterState_eq_ssmForwardSol (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B) (k : ℕ) (t : ℝ) :
    ssmIterState S h u₀ hu₀_cont hu₀_U hlam k t = fun ω : ↥S.ΩSet ↦
      ssmForwardSol S h (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k)
        (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k) ω.val t :=
  funext fun ω ↦ ssmIterState_apply S h u₀ hu₀_cont hu₀_U hlam k t ω

private lemma ssmIterAdjoint_eq_ssmAdjointSol (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B) (k : ℕ) (t : ℝ) :
    ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k t = fun ω : ↥S.ΩSet ↦
      ssmAdjointSol S h (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k)
        (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k) ω.val t :=
  funext fun ω ↦ ssmIterAdjoint_apply S h u₀ hu₀_cont hu₀_U hlam k t ω

private lemma aesm_ssmIterState (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S.T) :
    AEStronglyMeasurable (ssmIterState S h u₀ hu₀_cont hu₀_U hlam k t) S.μ := by
  rw [ssmIterState_eq_ssmForwardSol]
  exact aesm_ssmForwardSol S h
    (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k) ht

private lemma aesm_ssmIterAdjoint (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S.T) :
    AEStronglyMeasurable (ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k t) S.μ := by
  rw [ssmIterAdjoint_eq_ssmAdjointSol]
  exact aesm_ssmAdjointSol S h
    (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k) ht

private lemma continuousOn_ssmIterState_prod (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B) (k : ℕ) :
    ContinuousOn (fun p : ℝ × ↥S.ΩSet ↦ ssmIterState S h u₀ hu₀_cont hu₀_U hlam k p.1 p.2)
      (Icc 0 S.T ×ˢ univ) := by
  simp only [ssmIterState_apply]
  exact (continuousOn_ssmForwardSol_prod S h
    (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k)).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
    fun p (hp : p ∈ Icc 0 S.T ×ˢ univ) ↦ ⟨hp.1, S.hΩ_sub p.2.prop⟩

private lemma continuousOn_ssmIterAdjoint_prod (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B) (k : ℕ) :
    ContinuousOn (fun p : ℝ × ↥S.ΩSet ↦ ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k p.1 p.2)
      (Icc 0 S.T ×ˢ univ) := by
  simp only [ssmIterAdjoint_apply]
  exact (continuousOn_ssmAdjointSol_prod S h
    (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k)).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
    fun p (hp : p ∈ Icc 0 S.T ×ˢ univ) ↦ ⟨hp.1, S.hΩ_sub p.2.prop⟩

private lemma continuousOn_integral_omega (h : SSMRepairedAssumption S M_out M_A M_B)
    {f : ℝ → ↥S.ΩSet → ℝ} (hfc : ContinuousOn (Function.uncurry f) (Icc 0 S.T ×ˢ univ)) :
    ContinuousOn (fun t ↦ ∫ ω : ↥S.ΩSet, f t ω ∂S.μ) (Icc 0 S.T) := by
  have : IsProbabilityMeasure S.μ := S.isProb
  have : CompactSpace ↥S.ΩSet := isCompact_iff_compactSpace.mp h.isCompact_omega
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hfc
  intro t₀ ht₀
  refine continuousWithinAt_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
  · exact Eventually.mono self_mem_nhdsWithin fun t ht ↦
      aesm_of_continuous_omega S h (continuousOn_univ.mp (hfc.comp
        (continuousOn_const.prodMk continuousOn_id) fun ω _ ↦ ⟨ht, trivial⟩))
  · exact Eventually.mono self_mem_nhdsWithin fun t ht ↦
      Eventually.of_forall fun ω ↦ hC (t, ω) ⟨ht, trivial⟩
  · exact Eventually.of_forall fun ω ↦
      (hfc.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, trivial⟩) t₀ ht₀

private lemma integrable_omega_of_continuousOn (h : SSMRepairedAssumption S M_out M_A M_B)
    {f : ℝ → ↥S.ΩSet → ℝ} (hfc : ContinuousOn (Function.uncurry f) (Icc 0 S.T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc 0 S.T) : Integrable (f t) S.μ := by
  have : IsProbabilityMeasure S.μ := S.isProb
  have : CompactSpace ↥S.ΩSet := isCompact_iff_compactSpace.mp h.isCompact_omega
  have hc : Continuous (f t) := continuousOn_univ.mp
    (hfc.comp (continuousOn_const.prodMk continuousOn_id) fun ω _ ↦ ⟨ht, trivial⟩)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound (aesm_of_continuous_omega S h hc) C
    (Eventually.of_forall fun ω ↦ hC ω trivial)

private lemma integrable_prod_of_continuousOn' (h : SSMRepairedAssumption S M_out M_A M_B)
    {f : ℝ → ↥S.ΩSet → ℝ} (hfc : ContinuousOn (Function.uncurry f) (Icc 0 S.T ×ˢ univ)) :
    Integrable (Function.uncurry f) ((volume.restrict (uIoc 0 S.T)).prod S.μ) := by
  have : CompactSpace ↥S.ΩSet := isCompact_iff_compactSpace.mp h.isCompact_omega
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hfc
  exact integrable_prod_of_continuousOn S hfc fun t ht ω ↦ hC (t, ω) ⟨ht, trivial⟩

private lemma intervalIntegrable_integral_omega (h : SSMRepairedAssumption S M_out M_A M_B)
    {f : ℝ → ↥S.ΩSet → ℝ} (hfc : ContinuousOn (Function.uncurry f) (Icc 0 S.T ×ˢ univ)) :
    IntervalIntegrable (fun t ↦ ∫ ω : ↥S.ΩSet, f t ω ∂S.μ) volume 0 S.T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
    (continuousOn_integral_omega S h hfc).integrableOn_Icc

private lemma continuousOn_ssmIterA_prod (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B) (k : ℕ) :
    ContinuousOn (fun p : ℝ × ↥S.ΩSet ↦
        S.A p.1 p.2.1 (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k p.1))
      (Icc 0 S.T ×ˢ univ) :=
  h.continuous_A.comp (continuousOn_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).continuousOn.prodMk
      ((continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k).comp continuousOn_fst
        fun _ (hp : _ ∈ Icc 0 S.T ×ˢ univ) ↦ hp.1)))
    fun p hp ↦ ⟨hp.1, S.hΩ_sub p.2.prop, mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k p.1 hp.1⟩

private lemma continuousOn_ssmIterB_prod (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B) (k : ℕ) :
    ContinuousOn (fun p : ℝ × ↥S.ΩSet ↦
        S.B p.1 p.2.1 (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k p.1))
      (Icc 0 S.T ×ˢ univ) :=
  h.continuous_B.comp (continuousOn_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).continuousOn.prodMk
      ((continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k).comp continuousOn_fst
        fun _ (hp : _ ∈ Icc 0 S.T ×ˢ univ) ↦ hp.1)))
    fun p hp ↦ ⟨hp.1, S.hΩ_sub p.2.prop, mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k p.1 hp.1⟩

private lemma ssmIter_duality_omega (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B) (k : ℕ) (ω : ↥S.ΩSet) :
    (∫ t in (0 : ℝ)..S.T,
        2 * S.α * ⟪matVec S.C (ssmIterState S h u₀ hu₀_cont hu₀_U hlam k t ω) -
          ssmTargetAt S ω.1 t,
          matVec S.C (ssmIterState S h u₀ hu₀_cont hu₀_U hlam (k + 1) t ω -
            ssmIterState S h u₀ hu₀_cont hu₀_U hlam k t ω)⟫_ℝ) =
      -∫ t in (0 : ℝ)..S.T,
        ⟪ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k t ω,
          matVec (S.A t ω.1 (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t) -
              S.A t ω.1 (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t))
            (ssmIterState S h u₀ hu₀_cont hu₀_U hlam (k + 1) t ω) +
          (S.B t ω.1 (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t) -
            S.B t ω.1 (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t))⟫_ℝ := by
  let u_k := ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k
  let u_n := ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1)
  let x_k := fun t ↦ ssmIterState S h u₀ hu₀_cont hu₀_U hlam k t ω
  let x_n := fun t ↦ ssmIterState S h u₀ hu₀_cont hu₀_U hlam (k + 1) t ω
  let p_k := fun t ↦ ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k t ω
  let hu_k := isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k
  let hu_n := isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1)
  have hω_t := S.hΩ_sub ω.prop
  let Aω : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun s ↦ matVecLI (S.A s ω.1 (u_k s))
  let vω : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    matVec (S.A s ω.1 (u_n s) - S.A s ω.1 (u_k s)) (x_n s) +
      (S.B s ω.1 (u_n s) - S.B s ω.1 (u_k s))
  let gω : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    -(2 * S.α) • matVec S.Cᵀ (matVec S.C (x_k s) - ssmTargetAt S ω.1 s)
  have hx_kc : ContinuousOn x_k (Icc 0 S.T) := by
    simpa only [x_k, ssmIterState_apply] using continuousOn_ssmForwardSol S h hu_k hω_t
  have hx_nc : ContinuousOn x_n (Icc 0 S.T) := by
    simpa only [x_n, ssmIterState_apply] using continuousOn_ssmForwardSol S h hu_n hω_t
  have hp_kc : ContinuousOn p_k (Icc 0 S.T) := by
    simpa only [p_k, ssmIterAdjoint_apply] using continuousOn_ssmAdjointSol S h hu_k hω_t
  have hAω_c : ContinuousOn Aω (Icc 0 S.T) := matVecLI.continuous.comp_continuousOn
    ((continuousOn_ssmIterA_prod S h u₀ hu₀_cont hu₀_U hlam k).comp
      (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, trivial⟩)
  have hAn_c : ContinuousOn (fun s ↦ S.A s ω.1 (u_n s)) (Icc 0 S.T) :=
    (continuousOn_ssmIterA_prod S h u₀ hu₀_cont hu₀_U hlam (k + 1)).comp
      (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, trivial⟩
  have hBk_c : ContinuousOn (fun s ↦ S.B s ω.1 (u_k s)) (Icc 0 S.T) :=
    (continuousOn_ssmIterB_prod S h u₀ hu₀_cont hu₀_U hlam k).comp
      (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, trivial⟩
  have hBn_c : ContinuousOn (fun s ↦ S.B s ω.1 (u_n s)) (Icc 0 S.T) :=
    (continuousOn_ssmIterB_prod S h u₀ hu₀_cont hu₀_U hlam (k + 1)).comp
      (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, trivial⟩
  have hAk_c : ContinuousOn (fun s ↦ S.A s ω.1 (u_k s)) (Icc 0 S.T) :=
    (continuousOn_ssmIterA_prod S h u₀ hu₀_cont hu₀_U hlam k).comp
      (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, trivial⟩
  have hvω_c : ContinuousOn vω (Icc 0 S.T) :=
    (continuous_matVec.comp_continuousOn ((hAn_c.sub hAk_c).prodMk hx_nc)).add (hBn_c.sub hBk_c)
  have hTω_c : ContinuousOn (fun s ↦ ssmTargetAt S ω.1 s) (Icc 0 S.T) :=
    (continuousOn_ssmTargetAt_sub_prod S h).comp
      (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, trivial⟩
  have hgω_c : ContinuousOn gω (Icc 0 S.T) := by
    have h1 : ContinuousOn (fun s ↦ matVec S.C (x_k s)) (Icc 0 S.T) :=
      continuous_matVec.comp_continuousOn (continuousOn_const.prodMk hx_kc)
    have h2 : ContinuousOn (fun s ↦ matVec S.Cᵀ (matVec S.C (x_k s) - ssmTargetAt S ω.1 s))
        (Icc 0 S.T) :=
      continuous_matVec.comp_continuousOn (continuousOn_const.prodMk (h1.sub hTω_c))
    exact h2.const_smul (-(2 * S.α))
  let y : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x_n t - x_k t
  have hy0 : y 0 = 0 := by
    simp only [y, x_n, x_k, ssmIterState_apply, ssmForwardSol_initial S h hu_n hω_t,
      ssmForwardSol_initial S h hu_k hω_t, sub_self]
  have hpT : p_k S.T = 0 := by
    simp only [p_k, ssmIterAdjoint_apply]
    exact ssmAdjointSol_terminal S h hu_k hω_t
  have hy_eq : ∀ t ∈ Icc 0 S.T, y t = y 0 + ∫ s in (0 : ℝ)..t, (Aω s (y s) + vω s) := by
    intro t ht
    have hfn : ContinuousOn (fun s ↦ matVec (S.A s ω.1 (u_n s)) (x_n s) + S.B s ω.1 (u_n s))
        (Icc 0 S.T) :=
      (continuous_matVec.comp_continuousOn (hAn_c.prodMk hx_nc)).add hBn_c
    have hfk : ContinuousOn (fun s ↦ matVec (S.A s ω.1 (u_k s)) (x_k s) + S.B s ω.1 (u_k s))
        (Icc 0 S.T) :=
      (continuous_matVec.comp_continuousOn (hAk_c.prodMk hx_kc)).add hBk_c
    have hin := ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (hfn.integrableOn_Icc (μ := volume))).mono_set
      (uIcc_subset_uIcc_left (uIcc_of_le S.hT.le ▸ ht))
    have hik := ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (hfk.integrableOn_Icc (μ := volume))).mono_set
      (uIcc_subset_uIcc_left (uIcc_of_le S.hT.le ▸ ht))
    rw [hy0, zero_add]
    change x_n t - x_k t = _
    have hxn_eq : x_n t = S.x₀ ω.1 + ∫ s in (0 : ℝ)..t,
        (matVec (S.A s ω.1 (u_n s)) (x_n s) + S.B s ω.1 (u_n s)) := by
      simpa only [x_n, ssmIterState_apply] using
        ssmForwardSol_eq_add_intervalIntegral S h hu_n hω_t t ht
    have hxk_eq : x_k t = S.x₀ ω.1 + ∫ s in (0 : ℝ)..t,
        (matVec (S.A s ω.1 (u_k s)) (x_k s) + S.B s ω.1 (u_k s)) := by
      simpa only [x_k, ssmIterState_apply] using
        ssmForwardSol_eq_add_intervalIntegral S h hu_k hω_t t ht
    rw [hxn_eq, hxk_eq, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hin hik]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [Aω, vω, y, matVecLI_apply, matVec_sub_left, matVec_sub_right]; abel
  have hp_eq : ∀ t ∈ Icc 0 S.T,
      p_k t = p_k S.T + ∫ s in t..S.T, ((Aω s).adjoint (p_k s) + gω s) := by
    intro t ht
    rw [hpT, zero_add]
    simp only [p_k, x_k, Aω, gω, ssmIterAdjoint_apply, ssmIterState_apply,
      adjoint_matVecLI, matVecLI_apply]
    refine (ssmAdjointSol_eq_sub_intervalIntegral S h hu_k hω_t t ht).trans ?_
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [neg_smul]; abel
  have hdu := ODE.inner_adjoint_sub_eq_integral S.hT.le
    (hAω_c.aestronglyMeasurable measurableSet_Icc) hAω_c.norm.integrableOn_Icc
    hvω_c.integrableOn_Icc hgω_c.integrableOn_Icc (hx_nc.sub hx_kc) hp_kc hy_eq hp_eq
  change ⟪p_k S.T, y S.T⟫_ℝ - ⟪p_k 0, y 0⟫_ℝ =
    ∫ t in (0 : ℝ)..S.T, ⟪p_k t, vω t⟫_ℝ - ⟪gω t, y t⟫_ℝ at hdu
  rw [hy0, hpT, inner_zero_left, inner_zero_right, sub_self] at hdu
  have hdu' : (∫ t in (0 : ℝ)..S.T, -⟪gω t, y t⟫_ℝ) = -∫ t in (0 : ℝ)..S.T, ⟪p_k t, vω t⟫_ℝ := by
    have hpv_i : IntervalIntegrable (fun t ↦ ⟪p_k t, vω t⟫_ℝ) volume 0 S.T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
        (continuous_inner.comp_continuousOn (hp_kc.prodMk hvω_c)).integrableOn_Icc
    have hgy_i : IntervalIntegrable (fun t ↦ ⟪gω t, y t⟫_ℝ) volume 0 S.T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
        (continuous_inner.comp_continuousOn (hgω_c.prodMk (hx_nc.sub hx_kc))).integrableOn_Icc
    rw [intervalIntegral.integral_sub hpv_i hgy_i] at hdu
    rw [intervalIntegral.integral_neg]; linarith
  refine Eq.trans ?_ hdu'
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [gω, y, neg_smul, inner_neg_left, neg_neg, real_inner_smul_left, inner_matVec_left,
    Matrix.transpose_transpose]; ring

/-- Cost descent identity (`main.tex:753-755`) for successive Algorithm 1 iterates. -/
theorem ssmCost_ssmIter_sub (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B) (k : ℕ) :
    ssmCost S (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1))
        (ssmIterState S h u₀ hu₀_cont hu₀_U hlam (k + 1)) -
      ssmCost S (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k)
        (ssmIterState S h u₀ hu₀_cont hu₀_U hlam k) =
      -(∫ t in (0 : ℝ)..S.T,
          ssmHamiltonian S (ssmIterState S h u₀ hu₀_cont hu₀_U hlam k t)
            (ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k t)
            (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t) t -
          ssmHamiltonian S (ssmIterState S h u₀ hu₀_cont hu₀_U hlam k t)
            (ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k t)
            (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t) t) -
        (∫ t in (0 : ℝ)..S.T, ∫ ω : ↥S.ΩSet,
          ⟪ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k t ω,
            matVec (S.A t ω.1 (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t) -
              S.A t ω.1 (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t))
              (ssmIterState S h u₀ hu₀_cont hu₀_U hlam (k + 1) t ω -
                ssmIterState S h u₀ hu₀_cont hu₀_U hlam k t ω)⟫_ℝ ∂S.μ) +
        S.α * ∫ t in (0 : ℝ)..S.T, ∫ ω : ↥S.ΩSet,
          ‖matVec S.C (ssmIterState S h u₀ hu₀_cont hu₀_U hlam (k + 1) t ω -
            ssmIterState S h u₀ hu₀_cont hu₀_U hlam k t ω)‖ ^ 2 ∂S.μ := by
  have : IsProbabilityMeasure S.μ := S.isProb
  let u_k := ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k
  let u_n := ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1)
  let x_k := ssmIterState S h u₀ hu₀_cont hu₀_U hlam k
  let x_n := ssmIterState S h u₀ hu₀_cont hu₀_U hlam (k + 1)
  let p_k := ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k
  have hx_kc := continuousOn_ssmIterState_prod S h u₀ hu₀_cont hu₀_U hlam k
  have hx_nc := continuousOn_ssmIterState_prod S h u₀ hu₀_cont hu₀_U hlam (k + 1)
  have hp_kc := continuousOn_ssmIterAdjoint_prod S h u₀ hu₀_cont hu₀_U hlam k
  have hAk_c := continuousOn_ssmIterA_prod S h u₀ hu₀_cont hu₀_U hlam k
  have hAn_c := continuousOn_ssmIterA_prod S h u₀ hu₀_cont hu₀_U hlam (k + 1)
  have hBk_c := continuousOn_ssmIterB_prod S h u₀ hu₀_cont hu₀_U hlam k
  have hBn_c := continuousOn_ssmIterB_prod S h u₀ hu₀_cont hu₀_U hlam (k + 1)
  have hT_c := continuousOn_ssmTargetAt_sub_prod S h
  let res_k : ℝ → ↥S.ΩSet → ℝ := fun t ω ↦
    ‖matVec S.C (x_k t ω) - ssmTargetAt S ω.1 t‖ ^ 2
  let res_n : ℝ → ↥S.ΩSet → ℝ := fun t ω ↦
    ‖matVec S.C (x_n t ω) - ssmTargetAt S ω.1 t‖ ^ 2
  have hres_k : ContinuousOn (Function.uncurry res_k) (Icc 0 S.T ×ˢ univ) :=
    ((continuous_matVec.comp_continuousOn (continuousOn_const.prodMk hx_kc)).sub hT_c).norm.pow 2
  have hres_n : ContinuousOn (Function.uncurry res_n) (Icc 0 S.T ×ˢ univ) :=
    ((continuous_matVec.comp_continuousOn (continuousOn_const.prodMk hx_nc)).sub hT_c).norm.pow 2
  have huk_sq : IntervalIntegrable (fun t ↦ ‖u_k t‖ ^ 2) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      ((continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k).norm.pow 2).integrableOn_Icc
  have hun_sq : IntervalIntegrable (fun t ↦ ‖u_n t‖ ^ 2) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      ((continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1)).norm.pow 2).integrableOn_Icc
  have hJk := ssmCost_eq_split S u_k x_k
    (fun t ht ↦ integrable_omega_of_continuousOn S h hres_k ht)
    (intervalIntegrable_integral_omega S h hres_k) huk_sq
  have hJn := ssmCost_eq_split S u_n x_n
    (fun t ht ↦ integrable_omega_of_continuousOn S h hres_n ht)
    (intervalIntegrable_integral_omega S h hres_n) hun_sq
  let F1 : ℝ → ↥S.ΩSet → ℝ := fun t ω ↦
    2 * S.α * ⟪matVec S.C (x_k t ω) - ssmTargetAt S ω.1 t,
      matVec S.C (x_n t ω - x_k t ω)⟫_ℝ
  let F2 : ℝ → ↥S.ΩSet → ℝ := fun t ω ↦ ‖matVec S.C (x_n t ω - x_k t ω)‖ ^ 2
  let V : ℝ → ↥S.ΩSet → ℝ := fun t ω ↦
    ⟪p_k t ω, matVec (S.A t ω.1 (u_n t) - S.A t ω.1 (u_k t)) (x_n t ω) +
      (S.B t ω.1 (u_n t) - S.B t ω.1 (u_k t))⟫_ℝ
  let E1f : ℝ → ↥S.ΩSet → ℝ := fun t ω ↦
    ⟪p_k t ω, matVec (S.A t ω.1 (u_n t) - S.A t ω.1 (u_k t)) (x_n t ω - x_k t ω)⟫_ℝ
  let dHf : ℝ → ↥S.ΩSet → ℝ := fun t ω ↦
    ssmHamIntegrand S (x_k t) (p_k t) (u_n t) t ω -
      ssmHamIntegrand S (x_k t) (p_k t) (u_k t) t ω
  have hF1_c : ContinuousOn (Function.uncurry F1) (Icc 0 S.T ×ˢ univ) := continuousOn_const.mul
    (continuous_inner.comp_continuousOn
      (((continuous_matVec.comp_continuousOn (continuousOn_const.prodMk hx_kc)).sub hT_c).prodMk
        (continuous_matVec.comp_continuousOn (continuousOn_const.prodMk (hx_nc.sub hx_kc)))))
  have hF2_c : ContinuousOn (Function.uncurry F2) (Icc 0 S.T ×ˢ univ) :=
    (continuous_matVec.comp_continuousOn (continuousOn_const.prodMk (hx_nc.sub hx_kc))).norm.pow 2
  have hV_c : ContinuousOn (Function.uncurry V) (Icc 0 S.T ×ˢ univ) :=
    continuous_inner.comp_continuousOn (hp_kc.prodMk
      ((continuous_matVec.comp_continuousOn ((hAn_c.sub hAk_c).prodMk hx_nc)).add
        (hBn_c.sub hBk_c)))
  have hE1_c : ContinuousOn (Function.uncurry E1f) (Icc 0 S.T ×ˢ univ) :=
    continuous_inner.comp_continuousOn (hp_kc.prodMk
      (continuous_matVec.comp_continuousOn ((hAn_c.sub hAk_c).prodMk (hx_nc.sub hx_kc))))
  have hdH_c : ContinuousOn (Function.uncurry dHf) (Icc 0 S.T ×ˢ univ) := by
    have hc (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : ContinuousOn u (Icc 0 S.T))
        (hA : ContinuousOn (fun p : ℝ × ↥S.ΩSet ↦ S.A p.1 p.2.1 (u p.1)) (Icc 0 S.T ×ˢ univ))
        (hB : ContinuousOn (fun p : ℝ × ↥S.ΩSet ↦ S.B p.1 p.2.1 (u p.1)) (Icc 0 S.T ×ˢ univ)) :
        ContinuousOn (fun p : ℝ × ↥S.ΩSet ↦
          ssmHamIntegrand S (x_k p.1) (p_k p.1) (u p.1) p.1 p.2) (Icc 0 S.T ×ˢ univ) := by
      simp only [ssmHamIntegrand_apply]
      exact ((continuous_inner.comp_continuousOn (hp_kc.prodMk
          ((continuous_matVec.comp_continuousOn (hA.prodMk hx_kc)).add hB))).sub
        (continuousOn_const.mul hres_k)).sub
        (continuousOn_const.mul ((hu.comp continuousOn_fst
          fun _ (hp : _ ∈ Icc 0 S.T ×ˢ univ) ↦ hp.1).norm.pow 2))
    exact (hc u_n (continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1)) hAn_c hBn_c).sub
      (hc u_k (continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k) hAk_c hBk_c)
  have hF1_sw := MeasureTheory.intervalIntegral_integral_swap
    (integrable_prod_of_continuousOn' S h hF1_c)
  have hV_sw := MeasureTheory.intervalIntegral_integral_swap
    (integrable_prod_of_continuousOn' S h hV_c)
  have hJ_eq1 : (∫ t in (0 : ℝ)..S.T,
      ∫ ω : ↥S.ΩSet, ‖matVec S.C (x_n t ω) - ssmTargetAt S ω.1 t‖ ^ 2 ∂S.μ) -
      (∫ t in (0 : ℝ)..S.T,
      ∫ ω : ↥S.ΩSet, ‖matVec S.C (x_k t ω) - ssmTargetAt S ω.1 t‖ ^ 2 ∂S.μ) =
      (∫ t in (0 : ℝ)..S.T, ∫ ω : ↥S.ΩSet,
        (2 * ⟪matVec S.C (x_k t ω) - ssmTargetAt S ω.1 t,
            matVec S.C (x_n t ω - x_k t ω)⟫_ℝ + F2 t ω) ∂S.μ) := by
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_integral_omega S h hres_n)
      (intervalIntegrable_integral_omega S h hres_k)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le S.hT.le] at ht
    rw [← integral_sub (integrable_omega_of_continuousOn S h hres_n ht)
      (integrable_omega_of_continuousOn S h hres_k ht)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have hsplit : matVec S.C (x_n t ω) - ssmTargetAt S ω.1 t =
        (matVec S.C (x_k t ω) - ssmTargetAt S ω.1 t) + matVec S.C (x_n t ω - x_k t ω) := by
      rw [matVec_sub_right]; abel
    dsimp only [res_n, res_k, F2]; rw [hsplit, norm_add_sq_real]; ring
  have hJ_mul : S.α * ((∫ t in (0 : ℝ)..S.T,
      ∫ ω : ↥S.ΩSet, ‖matVec S.C (x_n t ω) - ssmTargetAt S ω.1 t‖ ^ 2 ∂S.μ) -
      (∫ t in (0 : ℝ)..S.T,
      ∫ ω : ↥S.ΩSet, ‖matVec S.C (x_k t ω) - ssmTargetAt S ω.1 t‖ ^ 2 ∂S.μ)) =
      (∫ t in (0 : ℝ)..S.T, ∫ ω : ↥S.ΩSet, F1 t ω ∂S.μ) +
        S.α * ∫ t in (0 : ℝ)..S.T, ∫ ω : ↥S.ΩSet, F2 t ω ∂S.μ := by
    rw [hJ_eq1, ← intervalIntegral.integral_const_mul]
    let F1_half : ℝ → ↥S.ΩSet → ℝ := fun t ω ↦
      2 * ⟪matVec S.C (x_k t ω) - ssmTargetAt S ω.1 t,
        matVec S.C (x_n t ω - x_k t ω)⟫_ℝ
    have hF1_half : ContinuousOn (Function.uncurry F1_half) (Icc 0 S.T ×ˢ univ) :=
      continuousOn_const.mul (continuous_inner.comp_continuousOn
        (((continuous_matVec.comp_continuousOn (continuousOn_const.prodMk hx_kc)).sub hT_c).prodMk
          (continuous_matVec.comp_continuousOn (continuousOn_const.prodMk (hx_nc.sub hx_kc)))))
    have hcongr : EqOn (fun t ↦ S.α * ∫ ω : ↥S.ΩSet,
          (2 * ⟪matVec S.C (x_k t ω) - ssmTargetAt S ω.1 t,
            matVec S.C (x_n t ω - x_k t ω)⟫_ℝ + F2 t ω) ∂S.μ)
        (fun t ↦ (∫ ω : ↥S.ΩSet, F1 t ω ∂S.μ) + S.α * ∫ ω : ↥S.ΩSet, F2 t ω ∂S.μ)
        (uIcc 0 S.T) := fun t ht ↦ by
      rw [uIcc_of_le S.hT.le] at ht
      dsimp only
      have hadd := integral_add (integrable_omega_of_continuousOn S h hF1_half ht)
        (integrable_omega_of_continuousOn S h hF2_c ht)
      dsimp only [F1_half] at hadd
      rw [hadd, mul_add, ← integral_const_mul]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun ω ↦ by simp only [F1]; ring)
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add (intervalIntegrable_integral_omega S h hF1_c)
        ((intervalIntegrable_integral_omega S h hF2_c).const_mul S.α),
      intervalIntegral.integral_const_mul]
  have hF1_eq_V : (∫ t in (0 : ℝ)..S.T, ∫ ω : ↥S.ΩSet, F1 t ω ∂S.μ) =
      -∫ t in (0 : ℝ)..S.T, ∫ ω : ↥S.ΩSet, V t ω ∂S.μ := by
    rw [hF1_sw, hV_sw, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦
      ssmIter_duality_omega S h u₀ hu₀_cont hu₀_U hlam k ω)
  have hV_eq_H : (-∫ t in (0 : ℝ)..S.T, ∫ ω : ↥S.ΩSet, V t ω ∂S.μ) +
      S.β * ((∫ t in (0 : ℝ)..S.T, ‖u_n t‖ ^ 2) - ∫ t in (0 : ℝ)..S.T, ‖u_k t‖ ^ 2) =
      -(∫ t in (0 : ℝ)..S.T,
          ssmHamiltonian S (x_k t) (p_k t) (u_n t) t -
          ssmHamiltonian S (x_k t) (p_k t) (u_k t) t) -
        ∫ t in (0 : ℝ)..S.T, ∫ ω : ↥S.ΩSet, E1f t ω ∂S.μ := by
    have hV_neg : IntervalIntegrable (fun t ↦ -∫ ω : ↥S.ΩSet, V t ω ∂S.μ) volume 0 S.T :=
      (intervalIntegrable_integral_omega S h hV_c).neg
    rw [← intervalIntegral.integral_sub hun_sq huk_sq, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_add hV_neg ((hun_sq.sub huk_sq).const_mul S.β)]
    have hH_eq : ∀ t ∈ Icc 0 S.T,
        ssmHamiltonian S (x_k t) (p_k t) (u_n t) t -
          ssmHamiltonian S (x_k t) (p_k t) (u_k t) t = ∫ ω : ↥S.ΩSet, dHf t ω ∂S.μ := by
      intro t ht
      have hH_n := integrable_ssmHamIntegrand S h
        (aesm_ssmIterState S h u₀ hu₀_cont hu₀_U hlam k ht)
        (aesm_ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k ht)
        (fun ω ↦ norm_ssmIterState_le_constMX S h u₀ hu₀_cont hu₀_U hlam k ht ω)
        (fun ω ↦ norm_ssmIterAdjoint_le_constMP S h u₀ hu₀_cont hu₀_U hlam k ht ω) ht
        (mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t ht)
      have hH_k := integrable_ssmHamIntegrand S h
        (aesm_ssmIterState S h u₀ hu₀_cont hu₀_U hlam k ht)
        (aesm_ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k ht)
        (fun ω ↦ norm_ssmIterState_le_constMX S h u₀ hu₀_cont hu₀_U hlam k ht ω)
        (fun ω ↦ norm_ssmIterAdjoint_le_constMP S h u₀ hu₀_cont hu₀_U hlam k ht ω) ht
        (mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t ht)
      simp only [ssmHamiltonian_eq_integral_ssmHamIntegrand]
      rw [← integral_sub hH_n hH_k]
    have hcongr1 : EqOn (fun t ↦ -(∫ ω : ↥S.ΩSet, V t ω ∂S.μ) +
          S.β * (‖u_n t‖ ^ 2 - ‖u_k t‖ ^ 2))
        (fun t ↦ -(∫ ω : ↥S.ΩSet, dHf t ω ∂S.μ) -
          ∫ ω : ↥S.ΩSet, E1f t ω ∂S.μ) (uIcc 0 S.T) := fun t ht ↦ by
      rw [uIcc_of_le S.hT.le] at ht
      dsimp only
      have hpt : ∀ ω : ↥S.ΩSet,
          -V t ω + S.β * (‖u_n t‖ ^ 2 - ‖u_k t‖ ^ 2) = -dHf t ω - E1f t ω := fun ω ↦ by
        simp only [V, dHf, E1f, ssmHamIntegrand_apply]
        have hxn : x_n t ω = x_k t ω + (x_n t ω - x_k t ω) := by abel
        conv_lhs => rw [hxn, matVec_add_right]
        simp only [matVec_sub_left, inner_add_right, inner_sub_right]
        ring
      have hV_neg_i : Integrable (fun ω ↦ -V t ω) S.μ :=
        (integrable_omega_of_continuousOn S h hV_c ht).neg
      have hdH_neg_i : Integrable (fun ω ↦ -dHf t ω) S.μ :=
        (integrable_omega_of_continuousOn S h hdH_c ht).neg
      have hcon : (∫ _ : ↥S.ΩSet, S.β * (‖u_n t‖ ^ 2 - ‖u_k t‖ ^ 2) ∂S.μ) =
          S.β * (‖u_n t‖ ^ 2 - ‖u_k t‖ ^ 2) := by simp
      calc -(∫ ω : ↥S.ΩSet, V t ω ∂S.μ) + S.β * (‖u_n t‖ ^ 2 - ‖u_k t‖ ^ 2)
        _ = (∫ ω : ↥S.ΩSet, -V t ω ∂S.μ) +
              ∫ _ : ↥S.ΩSet, S.β * (‖u_n t‖ ^ 2 - ‖u_k t‖ ^ 2) ∂S.μ := by
            rw [integral_neg, hcon]
        _ = ∫ ω : ↥S.ΩSet, (-V t ω + S.β * (‖u_n t‖ ^ 2 - ‖u_k t‖ ^ 2)) ∂S.μ :=
            (integral_add hV_neg_i (integrable_const _)).symm
        _ = ∫ ω : ↥S.ΩSet, (-dHf t ω - E1f t ω) ∂S.μ :=
            integral_congr_ae (Eventually.of_forall hpt)
        _ = (∫ ω : ↥S.ΩSet, -dHf t ω ∂S.μ) - ∫ ω : ↥S.ΩSet, E1f t ω ∂S.μ :=
            integral_sub hdH_neg_i (integrable_omega_of_continuousOn S h hE1_c ht)
        _ = -(∫ ω : ↥S.ΩSet, dHf t ω ∂S.μ) - ∫ ω : ↥S.ΩSet, E1f t ω ∂S.μ := by
            rw [integral_neg]
    have hdH_neg : IntervalIntegrable (fun t ↦ -∫ ω : ↥S.ΩSet, dHf t ω ∂S.μ) volume 0 S.T :=
      (intervalIntegrable_integral_omega S h hdH_c).neg
    rw [intervalIntegral.integral_congr hcongr1,
      intervalIntegral.integral_sub hdH_neg (intervalIntegrable_integral_omega S h hE1_c),
      intervalIntegral.integral_neg]
    congr 2
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le S.hT.le] at ht
    exact (hH_eq t ht).symm
  rw [hJn, hJk]
  calc S.α * (∫ t in (0 : ℝ)..S.T,
          ∫ ω : ↥S.ΩSet, ‖matVec S.C (x_n t ω) - ssmTargetAt S ω.1 t‖ ^ 2 ∂S.μ) +
        S.β * (∫ t in (0 : ℝ)..S.T, ‖u_n t‖ ^ 2) -
        (S.α * (∫ t in (0 : ℝ)..S.T,
          ∫ ω : ↥S.ΩSet, ‖matVec S.C (x_k t ω) - ssmTargetAt S ω.1 t‖ ^ 2 ∂S.μ) +
        S.β * (∫ t in (0 : ℝ)..S.T, ‖u_k t‖ ^ 2))
    _ = S.α * ((∫ t in (0 : ℝ)..S.T,
          ∫ ω : ↥S.ΩSet, ‖matVec S.C (x_n t ω) - ssmTargetAt S ω.1 t‖ ^ 2 ∂S.μ) -
          (∫ t in (0 : ℝ)..S.T,
          ∫ ω : ↥S.ΩSet, ‖matVec S.C (x_k t ω) - ssmTargetAt S ω.1 t‖ ^ 2 ∂S.μ)) +
        S.β * ((∫ t in (0 : ℝ)..S.T, ‖u_n t‖ ^ 2) - ∫ t in (0 : ℝ)..S.T, ‖u_k t‖ ^ 2) := by
        ring
    _ = ((∫ t in (0 : ℝ)..S.T, ∫ ω : ↥S.ΩSet, F1 t ω ∂S.μ) +
          S.β * ((∫ t in (0 : ℝ)..S.T, ‖u_n t‖ ^ 2) - ∫ t in (0 : ℝ)..S.T, ‖u_k t‖ ^ 2)) +
        S.α * ∫ t in (0 : ℝ)..S.T, ∫ ω : ↥S.ΩSet, F2 t ω ∂S.μ := by rw [hJ_mul]; ring
    _ = (-(∫ t in (0 : ℝ)..S.T,
          ssmHamiltonian S (x_k t) (p_k t) (u_n t) t -
          ssmHamiltonian S (x_k t) (p_k t) (u_k t) t) -
          ∫ t in (0 : ℝ)..S.T, ∫ ω : ↥S.ΩSet, E1f t ω ∂S.μ) +
        S.α * ∫ t in (0 : ℝ)..S.T, ∫ ω : ↥S.ΩSet, F2 t ω ∂S.μ := by
        rw [hF1_eq_V, hV_eq_H]

/-- Strong concavity lower bound on the Hamiltonian increment in Algorithm 1. -/
theorem half_mul_constLambda_le_ssmHamiltonian_sub (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B) (k : ℕ) :
    (constLambda S M_out M_A M_B / 2) *
        ∫ t in (0 : ℝ)..S.T,
          ‖ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t -
            ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..S.T,
        ssmHamiltonian S (ssmIterState S h u₀ hu₀_cont hu₀_U hlam k t)
          (ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k t)
          (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t) t -
        ssmHamiltonian S (ssmIterState S h u₀ hu₀_cont hu₀_U hlam k t)
          (ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k t)
          (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t) t := by
  let u_k := ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k
  let u_n := ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1)
  let x_k := ssmIterState S h u₀ hu₀_cont hu₀_U hlam k
  let p_k := ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k
  have hx_kc := continuousOn_ssmIterState_prod S h u₀ hu₀_cont hu₀_U hlam k
  have hp_kc := continuousOn_ssmIterAdjoint_prod S h u₀ hu₀_cont hu₀_U hlam k
  have hAk_c := continuousOn_ssmIterA_prod S h u₀ hu₀_cont hu₀_U hlam k
  have hAn_c := continuousOn_ssmIterA_prod S h u₀ hu₀_cont hu₀_U hlam (k + 1)
  have hBk_c := continuousOn_ssmIterB_prod S h u₀ hu₀_cont hu₀_U hlam k
  have hBn_c := continuousOn_ssmIterB_prod S h u₀ hu₀_cont hu₀_U hlam (k + 1)
  have hT_c := continuousOn_ssmTargetAt_sub_prod S h
  have hres_k : ContinuousOn (fun p : ℝ × ↥S.ΩSet ↦
      ‖matVec S.C (x_k p.1 p.2) - ssmTargetAt S p.2.1 p.1‖ ^ 2) (Icc 0 S.T ×ˢ univ) :=
    ((continuous_matVec.comp_continuousOn (continuousOn_const.prodMk hx_kc)).sub hT_c).norm.pow 2
  let dHf : ℝ → ↥S.ΩSet → ℝ := fun t ω ↦
    ssmHamIntegrand S (x_k t) (p_k t) (u_n t) t ω -
      ssmHamIntegrand S (x_k t) (p_k t) (u_k t) t ω
  have hdH_c : ContinuousOn (Function.uncurry dHf) (Icc 0 S.T ×ˢ univ) := by
    have hc (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : ContinuousOn u (Icc 0 S.T))
        (hA : ContinuousOn (fun p : ℝ × ↥S.ΩSet ↦ S.A p.1 p.2.1 (u p.1)) (Icc 0 S.T ×ˢ univ))
        (hB : ContinuousOn (fun p : ℝ × ↥S.ΩSet ↦ S.B p.1 p.2.1 (u p.1)) (Icc 0 S.T ×ˢ univ)) :
        ContinuousOn (fun p : ℝ × ↥S.ΩSet ↦
          ssmHamIntegrand S (x_k p.1) (p_k p.1) (u p.1) p.1 p.2) (Icc 0 S.T ×ˢ univ) := by
      simp only [ssmHamIntegrand_apply]
      exact ((continuous_inner.comp_continuousOn (hp_kc.prodMk
          ((continuous_matVec.comp_continuousOn (hA.prodMk hx_kc)).add hB))).sub
        (continuousOn_const.mul hres_k)).sub
        (continuousOn_const.mul ((hu.comp continuousOn_fst
          fun _ (hp : _ ∈ Icc 0 S.T ×ˢ univ) ↦ hp.1).norm.pow 2))
    exact (hc u_n (continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1)) hAn_c hBn_c).sub
      (hc u_k (continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k) hAk_c hBk_c)
  have hd_u : IntervalIntegrable (fun t ↦ ‖u_n t - u_k t‖ ^ 2) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (((continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1)).sub
        (continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k)).norm.pow 2).integrableOn_Icc
  have hH_int : IntervalIntegrable (fun t ↦
      ssmHamiltonian S (x_k t) (p_k t) (u_n t) t -
        ssmHamiltonian S (x_k t) (p_k t) (u_k t) t) volume 0 S.T := by
    refine (intervalIntegrable_integral_omega S h hdH_c).congr fun t ht ↦ ?_
    rw [uIoc_of_le S.hT.le] at ht
    have htI := Ioc_subset_Icc_self ht
    have hH_n := integrable_ssmHamIntegrand S h
      (aesm_ssmIterState S h u₀ hu₀_cont hu₀_U hlam k htI)
      (aesm_ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k htI)
      (fun ω ↦ norm_ssmIterState_le_constMX S h u₀ hu₀_cont hu₀_U hlam k htI ω)
      (fun ω ↦ norm_ssmIterAdjoint_le_constMP S h u₀ hu₀_cont hu₀_U hlam k htI ω) htI
      (mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t htI)
    have hH_k := integrable_ssmHamIntegrand S h
      (aesm_ssmIterState S h u₀ hu₀_cont hu₀_U hlam k htI)
      (aesm_ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k htI)
      (fun ω ↦ norm_ssmIterState_le_constMX S h u₀ hu₀_cont hu₀_U hlam k htI ω)
      (fun ω ↦ norm_ssmIterAdjoint_le_constMP S h u₀ hu₀_cont hu₀_U hlam k htI ω) htI
      (mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t htI)
    simp only [ssmHamiltonian_eq_integral_ssmHamIntegrand]
    rw [← integral_sub hH_n hH_k]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on S.hT.le
    (hd_u.const_mul (constLambda S M_out M_A M_B / 2)) hH_int fun t ht ↦ ?_
  have hsc := strongConcaveOn_ssmHamiltonian S h
    (aesm_ssmIterState S h u₀ hu₀_cont hu₀_U hlam k ht)
    (aesm_ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k ht)
    (fun ω ↦ norm_ssmIterState_le_constMX S h u₀ hu₀_cont hu₀_U hlam k ht ω)
    (fun ω ↦ norm_ssmIterAdjoint_le_constMP S h u₀ hu₀_cont hu₀_U hlam k ht ω) ht
  have hd := hasFDerivWithinAt_ssmHamiltonian S h
    (aesm_ssmIterState S h u₀ hu₀_cont hu₀_U hlam k ht)
    (aesm_ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k ht)
    (fun ω ↦ norm_ssmIterState_le_constMX S h u₀ hu₀_cont hu₀_U hlam k ht ω)
    (fun ω ↦ norm_ssmIterAdjoint_le_constMP S h u₀ hu₀_cont hu₀_U hlam k ht ω) ht
    (mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t ht)
  have hquad := le_add_inner_sub_half_of_strongConcaveOn_within hsc
    (mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t ht)
    (mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t ht) hd
  have hvi := inner_sub_nonpos_of_isMaxOn_within h.convex_U
    (isMaxOn_ssmIterControl_succ S h u₀ hu₀_cont hu₀_U hlam k ht)
    (mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t ht) hd
    (u_k t) (mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t ht)
  rw [norm_sub_rev (u_k t) (u_n t)] at hquad
  linarith

private lemma continuousOn_ssmIterControl_diff_norm (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B) (k : ℕ) :
    ContinuousOn (fun t ↦ ‖ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t -
      ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t‖) (Icc 0 S.T) :=
  ((continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1)).sub
    (continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k)).norm

/-- Quadratic $L^2$ upper bound on the bilinear error term `E₁`. -/
theorem abs_ssmIter_E1_le (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B) (k : ℕ) :
    |∫ t in (0 : ℝ)..S.T, ∫ ω : ↥S.ΩSet,
        ⟪ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k t ω,
          matVec (S.A t ω.1 (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t) -
            S.A t ω.1 (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t))
            (ssmIterState S h u₀ hu₀_cont hu₀_U hlam (k + 1) t ω -
              ssmIterState S h u₀ hu₀_cont hu₀_U hlam k t ω)⟫_ℝ ∂S.μ| ≤
      ((1 / 2) * constCX S M_A M_B * S.T * (constMP S M_out M_A M_B * constGA S)) *
        ∫ t in (0 : ℝ)..S.T,
          ‖ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t -
            ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t‖ ^ 2 := by
  let u_k := ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k
  let u_n := ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1)
  let g : ℝ → ℝ := fun t ↦ ‖u_n t - u_k t‖
  have hg_c : ContinuousOn g (Icc 0 S.T) :=
    continuousOn_ssmIterControl_diff_norm S h u₀ hu₀_cont hu₀_U hlam k
  let x_k := ssmIterState S h u₀ hu₀_cont hu₀_U hlam k
  let x_n := ssmIterState S h u₀ hu₀_cont hu₀_U hlam (k + 1)
  let p_k := ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k
  let E1f : ℝ → ↥S.ΩSet → ℝ := fun t ω ↦
    ⟪p_k t ω, matVec (S.A t ω.1 (u_n t) - S.A t ω.1 (u_k t)) (x_n t ω - x_k t ω)⟫_ℝ
  have hE1_c : ContinuousOn (Function.uncurry E1f) (Icc 0 S.T ×ˢ univ) :=
    continuous_inner.comp_continuousOn ((continuousOn_ssmIterAdjoint_prod S h u₀ hu₀_cont hu₀_U hlam
      k).prodMk (continuous_matVec.comp_continuousOn
      (((continuousOn_ssmIterA_prod S h u₀ hu₀_cont hu₀_U hlam (k + 1)).sub
        (continuousOn_ssmIterA_prod S h u₀ hu₀_cont hu₀_U hlam k)).prodMk
        ((continuousOn_ssmIterState_prod S h u₀ hu₀_cont hu₀_U hlam (k + 1)).sub
          (continuousOn_ssmIterState_prod S h u₀ hu₀_cont hu₀_U hlam k)))))
  let M := constMP S M_out M_A M_B * constGA S * constCX S M_A M_B
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg h.constMP_nonneg h.constGA_nonneg) h.constCX_nonneg
  have hF_c : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (Icc 0 S.T) := by
    have hu : IntegrableOn g (uIcc 0 S.T) := by rw [uIcc_of_le S.hT.le]; exact hg_c.integrableOn_Icc
    have h0 := intervalIntegral.continuousOn_primitive_interval (μ := volume) hu
    rwa [uIcc_of_le S.hT.le] at h0
  have hrhs_i : IntervalIntegrable (fun t ↦ M * ((∫ s in (0 : ℝ)..t, g s) * g t)) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (continuousOn_const.mul (hF_c.mul hg_c)).integrableOn_Icc
  have hE1_int := intervalIntegrable_integral_omega S h hE1_c
  have hpt : ∀ t ∈ Icc 0 S.T,
      ‖∫ ω : ↥S.ΩSet, E1f t ω ∂S.μ‖ ≤ M * ((∫ s in (0 : ℝ)..t, g s) * g t) := fun t ht ↦ by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi_norm := (integrable_omega_of_continuousOn S h hE1_c ht).norm
    have hbd_ω : ∀ ω : ↥S.ΩSet, ‖E1f t ω‖ ≤ M * ((∫ s in (0 : ℝ)..t, g s) * g t) := fun ω ↦ by
      rw [Real.norm_eq_abs]
      have h1 : |E1f t ω| ≤ ‖p_k t ω‖ *
          (‖S.A t ω.1 (u_n t) - S.A t ω.1 (u_k t)‖ * ‖x_n t ω - x_k t ω‖) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (norm_matVec_le _ _) (norm_nonneg _))
      have hA : ‖S.A t ω.1 (u_n t) - S.A t ω.1 (u_k t)‖ ≤ constGA S * g t :=
        norm_A_sub_le S h ht (S.hΩ_sub ω.prop)
          (mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t ht)
          (mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t ht)
      have hx : ‖x_n t ω - x_k t ω‖ ≤ constCX S M_A M_B * ∫ s in (0 : ℝ)..t, g s :=
        norm_ssmIterState_diff_le S h u₀ hu₀_cont hu₀_U hlam k ht
      refine h1.trans ((mul_le_mul
        (norm_ssmIterAdjoint_le_constMP S h u₀ hu₀_cont hu₀_U hlam k ht ω)
        (mul_le_mul hA hx (norm_nonneg _) (mul_nonneg h.constGA_nonneg (norm_nonneg _)))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h.constMP_nonneg).trans_eq ?_)
      dsimp only [M]; ring
    have : IsProbabilityMeasure S.μ := S.isProb
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono hi_norm (integrable_const _) hbd_ω
  have h1 : |∫ t in (0 : ℝ)..S.T, ∫ ω : ↥S.ΩSet, E1f t ω ∂S.μ| ≤
      M * ((∫ s in (0 : ℝ)..S.T, g s) ^ 2 / 2) := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ t in (0 : ℝ)..S.T, ∫ ω : ↥S.ΩSet, E1f t ω ∂S.μ‖
      _ ≤ ∫ t in (0 : ℝ)..S.T, ‖∫ ω : ↥S.ΩSet, E1f t ω ∂S.μ‖ :=
          intervalIntegral.norm_integral_le_integral_norm S.hT.le
      _ ≤ ∫ t in (0 : ℝ)..S.T, M * ((∫ s in (0 : ℝ)..t, g s) * g t) :=
          intervalIntegral.integral_mono_on S.hT.le hE1_int.norm hrhs_i hpt
      _ = M * ∫ t in (0 : ℝ)..S.T, (∫ s in (0 : ℝ)..t, g s) * g t :=
          intervalIntegral.integral_const_mul _ _
      _ = M * ((∫ s in (0 : ℝ)..S.T, g s) ^ 2 / 2) := by
          rw [intervalIntegral_mul_primitive_eq S hg_c]
  have hcs := intervalIntegral_sq_le_mul_integral_sq S.hT.le hg_c
  refine h1.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcs zero_le_two)
    hM_nn).trans_eq ?_)
  dsimp only [M, g]; ring

/-- Quadratic $L^2$ upper bound on the readout error term `E₂`. -/
theorem ssmIter_E2_le (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B) (k : ℕ) :
    S.α * ∫ t in (0 : ℝ)..S.T, ∫ ω : ↥S.ΩSet,
        ‖matVec S.C (ssmIterState S h u₀ hu₀_cont hu₀_U hlam (k + 1) t ω -
          ssmIterState S h u₀ hu₀_cont hu₀_U hlam k t ω)‖ ^ 2 ∂S.μ ≤
      ((1 / 2) * constCX S M_A M_B * S.T * (S.α * ‖S.C‖ ^ 2 * constCX S M_A M_B * S.T)) *
        ∫ t in (0 : ℝ)..S.T,
          ‖ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t -
            ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t‖ ^ 2 := by
  let x_k := ssmIterState S h u₀ hu₀_cont hu₀_U hlam k
  let x_n := ssmIterState S h u₀ hu₀_cont hu₀_U hlam (k + 1)
  let g : ℝ → ℝ := fun t ↦
    ‖ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t -
      ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t‖
  have hg_c : ContinuousOn g (Icc 0 S.T) :=
    continuousOn_ssmIterControl_diff_norm S h u₀ hu₀_cont hu₀_U hlam k
  have hg2_i : IntervalIntegrable (fun s ↦ g s ^ 2) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr (hg_c.pow 2).integrableOn_Icc
  let F2 : ℝ → ↥S.ΩSet → ℝ := fun t ω ↦ ‖matVec S.C (x_n t ω - x_k t ω)‖ ^ 2
  have hF2_c : ContinuousOn (Function.uncurry F2) (Icc 0 S.T ×ˢ univ) :=
    (continuous_matVec.comp_continuousOn (continuousOn_const.prodMk
      ((continuousOn_ssmIterState_prod S h u₀ hu₀_cont hu₀_U hlam (k + 1)).sub
        (continuousOn_ssmIterState_prod S h u₀ hu₀_cont hu₀_U hlam k)))).norm.pow 2
  let L2 := ∫ s in (0 : ℝ)..S.T, g s ^ 2
  let K := ‖S.C‖ ^ 2 * constCX S M_A M_B ^ 2 * L2
  have hK_nn : 0 ≤ K :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (intervalIntegral.integral_nonneg S.hT.le fun _ _ ↦ sq_nonneg _)
  have hpt : ∀ t ∈ Icc 0 S.T, (∫ ω : ↥S.ΩSet, F2 t ω ∂S.μ) ≤ K * t := fun t ht ↦ by
    have hbd_ω : ∀ ω : ↥S.ΩSet, F2 t ω ≤ K * t := fun ω ↦ by
      have hx := norm_ssmIterState_diff_le S h u₀ hu₀_cont hu₀_U hlam k ht (ω := ω)
      have hCx : ‖matVec S.C (x_n t ω - x_k t ω)‖ ≤
          ‖S.C‖ * (constCX S M_A M_B * ∫ s in (0 : ℝ)..t, g s) :=
        (norm_matVec_le _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
      have hsq1 : F2 t ω ≤ ‖S.C‖ ^ 2 * constCX S M_A M_B ^ 2 * (∫ s in (0 : ℝ)..t, g s) ^ 2 := by
        dsimp only [F2]
        exact (pow_le_pow_left₀ (norm_nonneg _) hCx 2).trans_eq (by ring)
      have hcs := intervalIntegral_sq_le_mul_integral_sq ht.1
        (hg_c.mono (Icc_subset_Icc_right ht.2))
      have hmono := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hg2_i
      have hsq2 : (∫ s in (0 : ℝ)..t, g s) ^ 2 ≤ L2 * t :=
        hcs.trans ((mul_le_mul_of_nonneg_left hmono ht.1).trans_eq (mul_comm _ _))
      exact hsq1.trans ((mul_le_mul_of_nonneg_left hsq2
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (by dsimp only [K]; ring))
    have : IsProbabilityMeasure S.μ := S.isProb
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_omega_of_continuousOn S h hF2_c ht) (integrable_const _) hbd_ω
  have hint_id : (∫ t in (0 : ℝ)..S.T, K * t) = K * (S.T ^ 2 / 2) := by
    have ht_id : (∫ t in (0 : ℝ)..S.T, t) = S.T ^ 2 / 2 := by
      have hd : ∀ x ∈ Ioo 0 S.T, HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) x x := fun x _ ↦
        (((hasDerivAt_id x).pow 2).div_const 2).congr_deriv (by simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le S.hT.le
        ((continuous_pow 2).div_const 2).continuousOn hd
        ((continuous_id : Continuous (fun t : ℝ ↦ t)).intervalIntegrable 0 S.T)]
      ring
    rw [intervalIntegral.integral_const_mul, ht_id]
  have hint_rhs : IntervalIntegrable (fun t ↦ K * t) volume 0 S.T :=
    (continuous_const.mul continuous_id : Continuous (fun t : ℝ ↦ K * t)).intervalIntegrable 0 S.T
  have hint_le := intervalIntegral.integral_mono_on S.hT.le
    (intervalIntegrable_integral_omega S h hF2_c) hint_rhs hpt
  rw [hint_id] at hint_le
  exact (mul_le_mul_of_nonneg_left hint_le S.hα.le).trans_eq (by dsimp only [K, L2, g]; ring)

/-- Monotonic cost descent (Eq. (4.11)) along Algorithm 1 iterates. -/
theorem ssmCost_ssmIter_succ_le (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B) (k : ℕ) :
    ssmCost S (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1))
        (ssmIterState S h u₀ hu₀_cont hu₀_U hlam (k + 1)) -
      ssmCost S (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k)
        (ssmIterState S h u₀ hu₀_cont hu₀_U hlam k) ≤
      -(constLambda S M_out M_A M_B / 2 - constCE S M_out M_A M_B) *
        ∫ t in (0 : ℝ)..S.T,
          ‖ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t -
            ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t‖ ^ 2 := by
  have hsub := ssmCost_ssmIter_sub S h u₀ hu₀_cont hu₀_U hlam k
  have hH := half_mul_constLambda_le_ssmHamiltonian_sub S h u₀ hu₀_cont hu₀_U hlam k
  have hE1 := (abs_le.mp (abs_ssmIter_E1_le S h u₀ hu₀_cont hu₀_U hlam k)).1
  have hE2 := ssmIter_E2_le S h u₀ hu₀_cont hu₀_U hlam k
  rw [constCE_def]
  linarith

/-- Summability of `∫ 0..T, ‖u^{(k+1)}(t) - u^{(k)}(t)‖^2 dt` when `constBeta0 < S.β`. -/
theorem summable_l2_ssmIterControl_diff (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B) (hβ : constBeta0 S M_out M_A M_B < S.β) :
    Summable fun k ↦ ∫ t in (0 : ℝ)..S.T,
      ‖ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t -
        ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t‖ ^ 2 := by
  let c := constLambda S M_out M_A M_B / 2 - constCE S M_out M_A M_B
  have hc : 0 < c := constLambda_sub_constCE_pos S hβ
  let a : ℕ → ℝ := fun k ↦ ∫ t in (0 : ℝ)..S.T,
    ‖ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t -
      ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t‖ ^ 2
  have ha_nn : ∀ k, 0 ≤ a k :=
    fun k ↦ intervalIntegral.integral_nonneg S.hT.le fun _ _ ↦ sq_nonneg _
  let J : ℕ → ℝ := fun k ↦ ssmCost S (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k)
    (ssmIterState S h u₀ hu₀_cont hu₀_U hlam k)
  refine summable_of_sum_range_le ha_nn (c := J 0 / c) fun N ↦ ?_
  rw [le_div_iff₀' hc, Finset.mul_sum]
  have hstep : ∀ k, c * a k ≤ J k - J (k + 1) := fun k ↦ by
    have hle : J (k + 1) - J k ≤ -c * a k :=
      ssmCost_ssmIter_succ_le S h u₀ hu₀_cont hu₀_U hlam k
    linarith
  calc ∑ k ∈ Finset.range N, c * a k
    _ ≤ ∑ k ∈ Finset.range N, (J k - J (k + 1)) := Finset.sum_le_sum fun k _ ↦ hstep k
    _ = J 0 - J N := Finset.sum_range_sub' J N
    _ ≤ J 0 := sub_le_self (J 0) (ssmCost_nonneg S _ _)

/-- $L^2([0, T])$ convergence `∫ 0..T, ‖u^{(k+1)}(t) - u^{(k)}(t)‖^2 dt → 0` as `k → ∞`. -/
theorem tendsto_l2_ssmIterControl_diff (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B) (hβ : constBeta0 S M_out M_A M_B < S.β) :
    Tendsto (fun k ↦ ∫ t in (0 : ℝ)..S.T,
        ‖ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t -
          ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t‖ ^ 2)
      atTop (𝓝 0) :=
  (summable_l2_ssmIterControl_diff S h u₀ hu₀_cont hu₀_U hlam hβ).tendsto_atTop_zero

end L2Convergence

section UniformConvergence

variable {n m d d' : ℕ} (S : SSMProblem n m d d') {M_out M_A M_B : ℝ}

/-- Uniform equicontinuity of `∇_u H^{(k)}(t, u)` in `t ∈ [0, T]` (Eq. (4.12)). -/
theorem equicont_gradUHamiltonian_ssmIter (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B) :
    ∃ θ : ℝ → ℝ, IsModulusOfContinuity θ ∧
      ∀ (k : ℕ) {t s : ℝ}, t ∈ Icc 0 S.T → s ∈ Icc 0 S.T →
        ∀ u ∈ S.U,
          ‖gradUHamiltonian S (ssmIterState S h u₀ hu₀_cont hu₀_U hlam k t)
              (ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k t) t u -
            gradUHamiltonian S (ssmIterState S h u₀ hu₀_cont hu₀_U hlam k s)
              (ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k s) s u‖ ≤ θ |t - s| := by
  have : IsProbabilityMeasure S.μ := S.isProb
  obtain ⟨θ_A, θ_B, hθA, hθB, hduA, hduB⟩ := h.equicont_du
  let L_X := M_A * constMX S M_A M_B + M_B
  let L_P := M_A * constMP S M_out M_A M_B +
    2 * S.α * ‖S.C‖ * (‖S.C‖ * constMX S M_A M_B + M_out)
  have hL_X : 0 ≤ L_X := by
    have := h.hM_A_pos.le; have := h.hM_B_pos.le; have := h.constMX_pos.le
    dsimp only [L_X]; positivity
  have hL_P : 0 ≤ L_P := by
    have := h.hM_A_pos.le; have := S.hα.le; have := h.hM_out_pos.le
    have := h.constMX_pos.le; have := h.constMP_nonneg
    dsimp only [L_P]; positivity
  let c₁ := L_P * constGA S * constMX S M_A M_B + constMP S M_out M_A M_B * constGA S * L_X +
    L_P * constGB S
  have hc₁ : 0 ≤ c₁ := by
    have := h.hM_A_pos.le; have := h.hM_B_pos.le; have := S.hα.le; have := h.hM_out_pos.le
    have := h.constMX_pos.le; have := h.constMP_nonneg; have := h.constGA_nonneg
    have := h.constGB_nonneg; positivity
  let θ : ℝ → ℝ := fun r ↦
    c₁ * r + constMP S M_out M_A M_B * constMX S M_A M_B * θ_A r + constMP S M_out M_A M_B * θ_B r
  have hθ : IsModulusOfContinuity θ :=
    ((isModulusOfContinuity_mul_left hc₁).add (hθA.const_mul
      (mul_nonneg h.constMP_nonneg h.constMX_pos.le))).add (hθB.const_mul h.constMP_nonneg)
  refine ⟨θ, hθ, fun k {t s} ht hs u hu ↦ ?_⟩
  let hu_k := isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k
  let x_k := ssmIterState S h u₀ hu₀_cont hu₀_U hlam k
  let p_k := ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k
  have ht_i := integrable_ssmHamGradIntegrand S h
    (aesm_ssmIterState S h u₀ hu₀_cont hu₀_U hlam k ht)
    (aesm_ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k ht)
    (fun ω ↦ norm_ssmIterState_le_constMX S h u₀ hu₀_cont hu₀_U hlam k ht ω)
    (fun ω ↦ norm_ssmIterAdjoint_le_constMP S h u₀ hu₀_cont hu₀_U hlam k ht ω) ht hu
  have hs_i := integrable_ssmHamGradIntegrand S h
    (aesm_ssmIterState S h u₀ hu₀_cont hu₀_U hlam k hs)
    (aesm_ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k hs)
    (fun ω ↦ norm_ssmIterState_le_constMX S h u₀ hu₀_cont hu₀_U hlam k hs ω)
    (fun ω ↦ norm_ssmIterAdjoint_le_constMP S h u₀ hu₀_cont hu₀_U hlam k hs ω) hs hu
  rw [gradUHamiltonian_def, gradUHamiltonian_def, ← integral_sub ht_i hs_i]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hbd_ω : ∀ ω : ↥S.ΩSet,
      ‖ssmHamGradIntegrand S (x_k t) (p_k t) u t ω -
        ssmHamGradIntegrand S (x_k s) (p_k s) u s ω‖ ≤ θ |t - s| := fun ω ↦ by
    have hω_t := S.hΩ_sub ω.prop
    let DA_t := fderiv ℝ (fun v ↦ S.A t ω.1 v) u
    let DA_s := fderiv ℝ (fun v ↦ S.A s ω.1 v) u
    let DB_t := fderiv ℝ (fun v ↦ S.B t ω.1 v) u
    let DB_s := fderiv ℝ (fun v ↦ S.B s ω.1 v) u
    let L_t := (innerSL ℝ (p_k t ω)).comp ((matVecApplyCLM (x_k t ω)).comp DA_t + DB_t)
    let L_s := (innerSL ℝ (p_k s ω)).comp ((matVecApplyCLM (x_k s ω)).comp DA_s + DB_s)
    have hdiff_eq : ssmHamGradIntegrand S (x_k t) (p_k t) u t ω -
        ssmHamGradIntegrand S (x_k s) (p_k s) u s ω =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (L_t - L_s) := by
      simp only [ssmHamGradIntegrand_def, L_t, L_s, map_sub]; abel
    rw [hdiff_eq, LinearIsometryEquiv.norm_map]
    have hL_split : L_t - L_s =
        (innerSL ℝ (p_k t ω - p_k s ω)).comp ((matVecApplyCLM (x_k t ω)).comp DA_t) +
        (innerSL ℝ (p_k s ω)).comp ((matVecApplyCLM (x_k t ω - x_k s ω)).comp DA_t) +
        (innerSL ℝ (p_k s ω)).comp ((matVecApplyCLM (x_k s ω)).comp (DA_t - DA_s)) +
        (innerSL ℝ (p_k t ω - p_k s ω)).comp DB_t +
        (innerSL ℝ (p_k s ω)).comp (DB_t - DB_s) := by
      ext v
      simp only [L_t, L_s, sub_apply, add_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, matVecApplyCLM_apply,
        matVec_sub_right, matVec_sub_left, inner_sub_left, inner_add_right, inner_sub_right]
      ring
    have hin_le (z : EuclideanSpace ℝ (Fin n)) : ‖innerSL ℝ z‖ ≤ ‖z‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun w ↦ by
        rw [innerSL_apply_apply]; exact abs_real_inner_le_norm z w
    have hp_diff : ‖p_k t ω - p_k s ω‖ ≤ L_P * |t - s| := by
      simpa only [p_k, ssmIterAdjoint_apply] using
        norm_ssmAdjointSol_sub_le S h hu_k ω.prop ht hs
    have hx_diff : ‖x_k t ω - x_k s ω‖ ≤ L_X * |t - s| := by
      simpa only [x_k, ssmIterState_apply] using
        norm_ssmForwardSol_sub_le S h hu_k ω.prop ht hs
    have hp_s : ‖p_k s ω‖ ≤ constMP S M_out M_A M_B :=
      norm_ssmIterAdjoint_le_constMP S h u₀ hu₀_cont hu₀_U hlam k hs ω
    have hx_t : ‖x_k t ω‖ ≤ constMX S M_A M_B :=
      norm_ssmIterState_le_constMX S h u₀ hu₀_cont hu₀_U hlam k ht ω
    have hx_s : ‖x_k s ω‖ ≤ constMX S M_A M_B :=
      norm_ssmIterState_le_constMX S h u₀ hu₀_cont hu₀_U hlam k hs ω
    have hDA_t : ‖DA_t‖ ≤ constGA S := h.norm_fderiv_A_le ht hω_t hu
    have hDB_t : ‖DB_t‖ ≤ constGB S := h.norm_fderiv_B_le ht hω_t hu
    have hDA_diff : ‖DA_t - DA_s‖ ≤ θ_A |t - s| := hduA t ht s hs ω.1 ω.prop u hu
    have hDB_diff : ‖DB_t - DB_s‖ ≤ θ_B |t - s| := hduB t ht s hs ω.1 ω.prop u hu
    have h1 : ‖(innerSL ℝ (p_k t ω - p_k s ω)).comp ((matVecApplyCLM (x_k t ω)).comp DA_t)‖ ≤
        L_P * constGA S * constMX S M_A M_B * |t - s| := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hsub := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ((norm_matVecApplyCLM_le _).trans hx_t) hDA_t (norm_nonneg _)
          h.constMX_pos.le)
      exact (mul_le_mul ((hin_le _).trans hp_diff) hsub (norm_nonneg _)
        (mul_nonneg hL_P (abs_nonneg _))).trans_eq (by ring)
    have h2 : ‖(innerSL ℝ (p_k s ω)).comp ((matVecApplyCLM (x_k t ω - x_k s ω)).comp DA_t)‖ ≤
        constMP S M_out M_A M_B * constGA S * L_X * |t - s| := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hsub := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ((norm_matVecApplyCLM_le _).trans hx_diff) hDA_t (norm_nonneg _)
          (mul_nonneg hL_X (abs_nonneg _)))
      exact (mul_le_mul ((hin_le _).trans hp_s) hsub (norm_nonneg _)
        h.constMP_nonneg).trans_eq (by ring)
    have h3 : ‖(innerSL ℝ (p_k s ω)).comp ((matVecApplyCLM (x_k s ω)).comp (DA_t - DA_s))‖ ≤
        constMP S M_out M_A M_B * constMX S M_A M_B * θ_A |t - s| := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hsub := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ((norm_matVecApplyCLM_le _).trans hx_s) hDA_diff (norm_nonneg _)
          h.constMX_pos.le)
      exact (mul_le_mul ((hin_le _).trans hp_s) hsub (norm_nonneg _)
        h.constMP_nonneg).trans_eq (by ring)
    have h4 : ‖(innerSL ℝ (p_k t ω - p_k s ω)).comp DB_t‖ ≤ L_P * constGB S * |t - s| := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact (mul_le_mul ((hin_le _).trans hp_diff) hDB_t (norm_nonneg _)
        (mul_nonneg hL_P (abs_nonneg _))).trans_eq (by ring)
    have h5 : ‖(innerSL ℝ (p_k s ω)).comp (DB_t - DB_s)‖ ≤
        constMP S M_out M_A M_B * θ_B |t - s| := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact mul_le_mul ((hin_le _).trans hp_s) hDB_diff (norm_nonneg _) h.constMP_nonneg
    rw [hL_split]
    calc ‖(innerSL ℝ (p_k t ω - p_k s ω)).comp ((matVecApplyCLM (x_k t ω)).comp DA_t) +
          (innerSL ℝ (p_k s ω)).comp ((matVecApplyCLM (x_k t ω - x_k s ω)).comp DA_t) +
          (innerSL ℝ (p_k s ω)).comp ((matVecApplyCLM (x_k s ω)).comp (DA_t - DA_s)) +
          (innerSL ℝ (p_k t ω - p_k s ω)).comp DB_t +
          (innerSL ℝ (p_k s ω)).comp (DB_t - DB_s)‖
      _ ≤ ‖(innerSL ℝ (p_k t ω - p_k s ω)).comp ((matVecApplyCLM (x_k t ω)).comp DA_t)‖ +
          ‖(innerSL ℝ (p_k s ω)).comp ((matVecApplyCLM (x_k t ω - x_k s ω)).comp DA_t)‖ +
          ‖(innerSL ℝ (p_k s ω)).comp ((matVecApplyCLM (x_k s ω)).comp (DA_t - DA_s))‖ +
          ‖(innerSL ℝ (p_k t ω - p_k s ω)).comp DB_t‖ +
          ‖(innerSL ℝ (p_k s ω)).comp (DB_t - DB_s)‖ := by
          grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le]
      _ ≤ θ |t - s| := by dsimp only [θ, c₁]; linarith
  have hsub_i : Integrable (fun ω ↦
      ssmHamGradIntegrand S (x_k t) (p_k t) u t ω -
        ssmHamGradIntegrand S (x_k s) (p_k s) u s ω) S.μ := ht_i.sub hs_i
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono hsub_i.norm (integrable_const (θ |t - s|)) hbd_ω

/-- Uniform time-equicontinuity of the sequence `{u^{(k)}}_{k ∈ ℕ}` on `[0, T]`. -/
theorem equicont_ssmIterControl (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B) :
    ∀ ε > 0, ∃ δ > 0, ∀ k : ℕ, ∀ t ∈ Icc 0 S.T, ∀ s ∈ Icc 0 S.T,
      |t - s| < δ → ‖ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t -
        ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k s‖ < ε := by
  obtain ⟨θ, hθ, hgrad⟩ := equicont_gradUHamiltonian_ssmIter S h u₀ hu₀_cont hu₀_U hlam
  have hu0_uc := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hu₀_cont)
  intro ε hε
  obtain ⟨δ₀, hδ₀, hδ₀_b⟩ := hu0_uc ε hε
  have hθ_lim : Tendsto (fun r ↦ θ r / constLambda S M_out M_A M_B) (𝓝[≥] 0) (𝓝 0) := by
    simpa only [zero_div] using
      (isModulusOfContinuity_iff.mp hθ).2.div_const (constLambda S M_out M_A M_B)
  obtain ⟨δ₁, hδ₁, hδ₁_b⟩ := Metric.tendsto_nhdsWithin_nhds.mp hθ_lim ε hε
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun k t ht s hs hts ↦ ?_⟩
  rcases k with _ | k
  · rw [ssmIterControl_zero]
    exact hδ₀_b t ht s hs ((Real.dist_eq t s).symm ▸ hts.trans_le (min_le_left _ _))
  · let u₁ := ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t
    let u₂ := ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) s
    have hu₁ := mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t ht
    have hu₂ := mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) s hs
    have hstab := norm_sub_le_of_isMaxOn_within hlam
      (strongConcaveOn_ssmHamiltonian S h
        (aesm_ssmIterState S h u₀ hu₀_cont hu₀_U hlam k ht)
        (aesm_ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k ht)
        (fun ω ↦ norm_ssmIterState_le_constMX S h u₀ hu₀_cont hu₀_U hlam k ht ω)
        (fun ω ↦ norm_ssmIterAdjoint_le_constMP S h u₀ hu₀_cont hu₀_U hlam k ht ω) ht)
      hu₁ hu₂
      (isMaxOn_ssmIterControl_succ S h u₀ hu₀_cont hu₀_U hlam k ht)
      (isMaxOn_ssmIterControl_succ S h u₀ hu₀_cont hu₀_U hlam k hs)
      (hasFDerivWithinAt_ssmHamiltonian S h
        (aesm_ssmIterState S h u₀ hu₀_cont hu₀_U hlam k ht)
        (aesm_ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k ht)
        (fun ω ↦ norm_ssmIterState_le_constMX S h u₀ hu₀_cont hu₀_U hlam k ht ω)
        (fun ω ↦ norm_ssmIterAdjoint_le_constMP S h u₀ hu₀_cont hu₀_U hlam k ht ω) ht hu₁)
      (hasFDerivWithinAt_ssmHamiltonian S h
        (aesm_ssmIterState S h u₀ hu₀_cont hu₀_U hlam k ht)
        (aesm_ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k ht)
        (fun ω ↦ norm_ssmIterState_le_constMX S h u₀ hu₀_cont hu₀_U hlam k ht ω)
        (fun ω ↦ norm_ssmIterAdjoint_le_constMP S h u₀ hu₀_cont hu₀_U hlam k ht ω) ht hu₂)
      (hasFDerivWithinAt_ssmHamiltonian S h
        (aesm_ssmIterState S h u₀ hu₀_cont hu₀_U hlam k hs)
        (aesm_ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k hs)
        (fun ω ↦ norm_ssmIterState_le_constMX S h u₀ hu₀_cont hu₀_U hlam k hs ω)
        (fun ω ↦ norm_ssmIterAdjoint_le_constMP S h u₀ hu₀_cont hu₀_U hlam k hs ω) hs hu₂)
    have hdiv := div_le_div_of_nonneg_right (hgrad k ht hs u₂ hu₂) hlam.le
    have hθ_b := hδ₁_b (abs_nonneg (t - s)) (by
      simpa only [Real.dist_eq, sub_zero, abs_abs] using hts.trans_le (min_le_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (div_nonneg ((isModulusOfContinuity_iff.mp hθ).1 _ (abs_nonneg _)) hlam.le)] at hθ_b
    exact (hstab.trans hdiv).trans_lt hθ_b

/-- Uniform convergence `sup_{t ∈ [0, T]} ‖u^{(k+1)}(t) - u^{(k)}(t)‖ → 0` as `k → ∞`. -/
theorem tendsto_uniform_ssmIterControl_diff (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B) (hβ : constBeta0 S M_out M_A M_B < S.β) :
    ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc 0 S.T,
      ‖ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t -
        ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t‖ < ε := by
  by_contra! hnot
  obtain ⟨ε₀, hε₀, hseq⟩ := hnot
  obtain ⟨δ, hδ, heq⟩ := equicont_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (ε₀ / 4) (by linarith)
  let δ' := min (δ / 2) (S.T / 2)
  have hδ' : 0 < δ' := lt_min (by linarith) (by linarith [S.hT])
  have hl2 := Metric.tendsto_atTop.mp
    (tendsto_l2_ssmIterControl_diff S h u₀ hu₀_cont hu₀_U hlam hβ)
    (δ' * (ε₀ / 2) ^ 2) (by positivity)
  obtain ⟨N, hN⟩ := hl2
  obtain ⟨k, hkN, t₀, ht₀, hk_bd⟩ := hseq N
  have hL2_lt : ∫ t in (0 : ℝ)..S.T,
      ‖ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t -
        ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t‖ ^ 2 < δ' * (ε₀ / 2) ^ 2 := by
    have hn := hN k hkN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (intervalIntegral.integral_nonneg S.hT.le fun _ _ ↦ sq_nonneg _)] at hn
    exact hn
  have hsub : ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ S.T ∧ b - a = δ' ∧
      ∀ t ∈ Icc a b, |t - t₀| < δ := by
    by_cases ht_half : t₀ ≤ S.T / 2
    · refine ⟨t₀, t₀ + δ', ht₀.1, by linarith, by linarith [min_le_right (δ / 2) (S.T / 2)],
        by ring, fun t ht ↦ ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2, min_le_left (δ / 2) (S.T / 2)]
    · refine ⟨t₀ - δ', t₀, by linarith [min_le_right (δ / 2) (S.T / 2)], by linarith, ht₀.2,
        by ring, fun t ht ↦ ?_⟩
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      linarith [ht.1, min_le_left (δ / 2) (S.T / 2)]
  obtain ⟨a, b, ha0, hab, hbT, hba, hdist⟩ := hsub
  let δu : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦
    ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t -
      ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t
  have hδu_c : ContinuousOn δu (Icc 0 S.T) :=
    (continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1)).sub
      (continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k)
  have hδu_i : IntervalIntegrable (fun t ↦ ‖δu t‖ ^ 2) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (hδu_c.norm.pow 2).integrableOn_Icc
  have hlow : ∀ t ∈ Icc a b, (ε₀ / 2) ^ 2 ≤ ‖δu t‖ ^ 2 := fun t ht ↦ by
    have ht_T : t ∈ Icc 0 S.T := ⟨ha0.trans ht.1, ht.2.trans hbT⟩
    have h1 := heq (k + 1) t₀ ht₀ t ht_T (by rw [abs_sub_comm]; exact hdist t ht)
    have h2 := heq k t₀ ht₀ t ht_T (by rw [abs_sub_comm]; exact hdist t ht)
    have hdiff : ‖δu t₀ - δu t‖ < ε₀ / 2 := by
      rw [show δu t₀ - δu t =
          (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t₀ -
            ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t) -
          (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t₀ -
            ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t) by simp only [δu]; abel]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    have hnorm : ε₀ / 2 ≤ ‖δu t‖ := by
      have htri := norm_le_norm_sub_add (δu t₀) (δu t)
      linarith
    exact pow_le_pow_left₀ (by positivity) hnorm 2
  have hchain : δ' * (ε₀ / 2) ^ 2 ≤ ∫ t in (0 : ℝ)..S.T, ‖δu t‖ ^ 2 :=
    calc δ' * (ε₀ / 2) ^ 2
      _ = ∫ _ in a..b, (ε₀ / 2) ^ 2 := by rw [intervalIntegral.integral_const, hba, smul_eq_mul]
      _ ≤ ∫ t in a..b, ‖δu t‖ ^ 2 := intervalIntegral.integral_mono_on hab
          intervalIntegrable_const
          (hδu_i.mono_set (uIcc_subset_uIcc (uIcc_of_le S.hT.le ▸ ⟨ha0, hab.trans hbT⟩)
            (uIcc_of_le S.hT.le ▸ ⟨ha0.trans hab, hbT⟩))) hlow
      _ ≤ ∫ t in (0 : ℝ)..S.T, ‖δu t‖ ^ 2 :=
          intervalIntegral.integral_mono_interval ha0 hab hbT
            (Eventually.of_forall fun _ ↦ sq_nonneg _) hδu_i
  linarith

end UniformConvergence
end Papers.arxiv_2603_13587
