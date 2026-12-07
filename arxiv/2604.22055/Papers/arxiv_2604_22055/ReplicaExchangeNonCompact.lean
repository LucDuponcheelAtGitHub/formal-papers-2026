module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, "A Replica
   Exchange Markov Chain Monte Carlo Method for Disconnected Implicit Manifolds via Tubular
   Relaxation", arXiv:2604.22055 (v1), https://arxiv.org/abs/2604.22055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.HarrisErgodic
public import Papers.arxiv_2604_22055.ReplicaExchangeDrift

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Non-Compact Replica Exchange Harris Ergodicity (`arXiv:2604.22055v1`)

Extends **Theorem 4.4** to non-compact implicit manifolds `M = ξ⁻¹(0)` assuming only
`Integrable (fun q ↦ Real.exp (-V q)) (surfaceMeasure n m (implicitManifold ξ))`,
`ColdDriftSamplerAssumptions`, and sublevel `HotDriftSamplerAssumptions` (with exchange drift
compatibility on `manifoldInvolutiveTube ξ τ`), without assuming `IsCompact (implicitManifold ξ)`:

- `Papers.arxiv_2604_22055.replicaExchangeKernel_tvDist_tendsto_of_drift`
- `Papers.arxiv_2604_22055.isHarrisRecurrent_replicaExchangeKernel_of_drift`
- `Papers.arxiv_2604_22055.replicaExchangeKernel_invariant_unique_of_drift`
- `Papers.arxiv_2604_22055.isIrreducible_replicaExchangeKernel_of_drift`
- `Papers.arxiv_2604_22055.isAperiodicGeneral_replicaExchangeKernel_of_drift`
-/

public section

namespace Papers.arxiv_2604_22055

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology TauCeti
open TauCeti.Probability
open scoped ENNReal InnerProductSpace

section NonCompactTheorem44

variable {n m : ℕ}

private lemma measurable_ind1_nc {α : Type*} [MeasurableSpace α] {S : Set α}
    (hS : MeasurableSet S) : Measurable (fun x : α ↦ S.indicator (1 : α → ℝ≥0∞) x) :=
  measurable_one.indicator hS

private lemma measurable_extend_subtype_zero_nc {α : Type*} [MeasurableSpace α] {S : Set α}
    (hS : MeasurableSet S) {g : ↥S → ℝ≥0∞} (hg : Measurable g) :
    Measurable (Function.extend (Subtype.val : ↥S → α) g 0) := by
  classical
  intro s hs
  let f : α → ℝ≥0∞ := Function.extend (Subtype.val : ↥S → α) g 0
  have hf_mem : ∀ {q : α} (hq : q ∈ S), f q = g ⟨q, hq⟩ := fun {_} hq ↦
    Subtype.val_injective.extend_apply g 0 ⟨_, hq⟩
  have hf_not : ∀ {q : α}, q ∉ S → f q = 0 := fun {q} hq ↦
    Function.extend_apply' g (0 : α → ℝ≥0∞) q (fun ⟨⟨y, hy⟩, hyq⟩ ↦ hq (hyq ▸ hy))
  have himg : MeasurableSet (Subtype.val '' (g ⁻¹' s)) :=
    (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr (hg hs)
  by_cases h0 : (0 : ℝ≥0∞) ∈ s
  · have hpre : f ⁻¹' s = (Subtype.val '' (g ⁻¹' s)) ∪ Sᶜ := by
      ext q; constructor
      · intro hq; by_cases hqS : q ∈ S
        · exact Or.inl ⟨⟨q, hqS⟩, by simpa [hf_mem hqS] using hq, rfl⟩
        · exact Or.inr hqS
      · rintro (⟨⟨q, hqS⟩, hqs, rfl⟩ | hqS)
        · simpa [hf_mem hqS] using hqs
        · simpa [hf_not hqS] using h0
    rw [hpre]; exact himg.union hS.compl
  · have hpre : f ⁻¹' s = Subtype.val '' (g ⁻¹' s) := by
      ext q; constructor
      · intro hq; by_cases hqS : q ∈ S
        · exact ⟨⟨q, hqS⟩, by simpa [hf_mem hqS] using hq, rfl⟩
        · exfalso; apply h0; simpa [hf_not hqS] using hq
      · rintro ⟨⟨q, hqS⟩, hqs, rfl⟩; simpa [hf_mem hqS] using hqs
    rw [hpre]; exact himg

private lemma local_tube_TA_pos
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : PotentialAssumptions V) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {A_M A_1 T_A K_ball : Set (EuclideanSpace ℝ (Fin n))}
    (hAM_sub : A_M ⊆ implicitManifold ξ) (hAM_sub_A1 : A_M ⊆ A_1)
    (hAM_meas : MeasurableSet A_M) (hAM_pos : 0 < surfaceMeasure n m (implicitManifold ξ) A_M)
    (hTA_meas : MeasurableSet T_A) (hTA_tub : T_A ⊆ tubularDomain (implicitManifold ξ) τ)
    (hTA_K : T_A ⊆ K_ball)
    {r_fix c_J_tub V_max Ξ_max c_dens c_Jd : ℝ}
    (hr_fix : 0 < r_fix) (hc_Jd : 0 < c_Jd) (hc_dens : 0 < c_dens)
    (hc_dens_eq : c_dens = Real.exp (-V_max - Ξ_max / ε))
    (hc_Jd_eq : c_Jd = c_J_tub * c_dens)
    (hng_small : ∀ q ∈ A_1, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖v‖ ≤ r_fix → ‖normalGrad ξ q v‖ < τ)
    (hc_J_tub_min : ∀ q ∈ A_1, ∀ v : EuclideanSpace ℝ (Fin m),
      v ∈ closedBall 0 r_fix → c_J_tub ≤ tubularJac ξ q v)
    (hnb_TA : ∀ q ∈ A_M, ∀ v : EuclideanSpace ℝ (Fin m),
      v ∈ closedBall 0 r_fix → normalBundleInv ξ (q, v) ∈ T_A)
    (hx_Vmax : ∀ x ∈ K_ball, V x ≤ V_max)
    (hx_ξmax : ∀ x ∈ K_ball, ‖ξ x‖ ^ 2 ≤ Ξ_max) :
    0 < relaxedMeasure V ξ ε T_A := by
  have hw_meas := measurable_relaxedWeight ε hV.smooth.continuous hξ.smooth.continuous
  obtain ⟨_, hw_eq⟩ := relaxedNormalizer_lintegral_eq hV hξ.smooth.continuous hε
  rw [relaxedMeasure_def, normalizedDensityMeasure_apply _ _ hTA_meas, hw_eq]
  have hnum_eq : ∫⁻ x in T_A, relaxedWeight V ξ ε x ∂volume =
      ∫⁻ x in tubularDomain (implicitManifold ξ) τ,
        T_A.indicator (relaxedWeight V ξ ε) x ∂volume := by
    have h1 : ∫⁻ x in tubularDomain (implicitManifold ξ) τ,
          T_A.indicator (relaxedWeight V ξ ε) x ∂volume =
        ∫⁻ x in T_A ∩ tubularDomain (implicitManifold ξ) τ, relaxedWeight V ξ ε x ∂volume :=
      setLIntegral_indicator hTA_meas (relaxedWeight V ξ ε)
    rw [inter_eq_left.mpr hTA_tub] at h1; exact h1.symm
  have hdis := lintegral_tubularDomain_eq hξ hM hτ hreach hjac (hw_meas.indicator hTA_meas)
  rw [hnum_eq, hdis]
  have hinner_mono : ∀ q ∈ A_M,
      ENNReal.ofReal c_Jd * (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix) ≤
        ∫⁻ v in {v : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ q v‖ < τ},
          ENNReal.ofReal (tubularJac ξ q v) *
            T_A.indicator (relaxedWeight V ξ ε) (normalBundleInv ξ (q, v)) ∂volume := by
    intro q hqM
    have hsub_V : closedBall (0 : EuclideanSpace ℝ (Fin m)) r_fix ⊆
        {v | ‖normalGrad ξ q v‖ < τ} := fun v hv ↦
      hng_small q (hAM_sub_A1 hqM) v (by simpa [mem_closedBall, dist_zero_right] using hv)
    have hpt_ball : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) r_fix,
        ENNReal.ofReal c_Jd ≤ ENNReal.ofReal (tubularJac ξ q v) *
          T_A.indicator (relaxedWeight V ξ ε) (normalBundleInv ξ (q, v)) := fun v hv ↦ by
      have hnb_mem : normalBundleInv ξ (q, v) ∈ T_A := hnb_TA q hqM v hv
      have hjac_lo : c_J_tub ≤ tubularJac ξ q v := hc_J_tub_min q (hAM_sub_A1 hqM) v hv
      have hnb_K_mem : normalBundleInv ξ (q, v) ∈ K_ball := hTA_K hnb_mem
      have hdens_lo : c_dens ≤ Real.exp (-V (normalBundleInv ξ (q, v)) -
          ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 / ε) := by
        rw [hc_dens_eq]; refine Real.exp_le_exp.mpr ?_
        have hV_le : V (normalBundleInv ξ (q, v)) ≤ V_max := hx_Vmax _ hnb_K_mem
        have hξ_le : ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 ≤ Ξ_max := hx_ξmax _ hnb_K_mem
        have hdiv : ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 / ε ≤ Ξ_max / ε :=
          div_le_div_of_nonneg_right hξ_le hε.le
        linarith
      rw [indicator_of_mem hnb_mem, relaxedWeight_def,
        ← ENNReal.ofReal_mul (tubularJac_nonneg _ _ _), hc_Jd_eq]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul hjac_lo hdens_lo hc_dens.le (tubularJac_nonneg _ _ _))
    have hball_le : ENNReal.ofReal c_Jd *
          (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix) ≤
        ∫⁻ v in closedBall (0 : EuclideanSpace ℝ (Fin m)) r_fix,
          ENNReal.ofReal (tubularJac ξ q v) *
            T_A.indicator (relaxedWeight V ξ ε) (normalBundleInv ξ (q, v)) ∂volume := by
      rw [← setLIntegral_const (closedBall (0 : EuclideanSpace ℝ (Fin m)) r_fix)
        (ENNReal.ofReal c_Jd)]
      exact setLIntegral_mono' measurableSet_closedBall hpt_ball
    exact hball_le.trans (lintegral_mono_set hsub_V)
  have houter : ENNReal.ofReal c_Jd *
        (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix) *
        surfaceMeasure n m (implicitManifold ξ) A_M ≤
      ∫⁻ q in implicitManifold ξ, ∫⁻ v in {v | ‖normalGrad ξ q v‖ < τ},
        ENNReal.ofReal (tubularJac ξ q v) *
          T_A.indicator (relaxedWeight V ξ ε) (normalBundleInv ξ (q, v)) ∂volume ∂μHE[n - m] := by
    calc ENNReal.ofReal c_Jd *
          (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix) *
          surfaceMeasure n m (implicitManifold ξ) A_M
      _ = (ENNReal.ofReal c_Jd *
            (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix)) *
            μHE[n - m] A_M := by
          rw [surfaceMeasure_def, Measure.restrict_apply hAM_meas, inter_eq_left.mpr hAM_sub]
      _ = ∫⁻ _q in A_M, ENNReal.ofReal c_Jd *
            (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix) ∂μHE[n - m] :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ q in A_M, ∫⁻ v in {v | ‖normalGrad ξ q v‖ < τ},
            ENNReal.ofReal (tubularJac ξ q v) *
              T_A.indicator (relaxedWeight V ξ ε) (normalBundleInv ξ (q, v)) ∂volume
            ∂μHE[n - m] := setLIntegral_mono' hAM_meas hinner_mono
      _ ≤ ∫⁻ q in implicitManifold ξ, ∫⁻ v in {v | ‖normalGrad ξ q v‖ < τ},
            ENNReal.ofReal (tubularJac ξ q v) *
              T_A.indicator (relaxedWeight V ξ ε) (normalBundleInv ξ (q, v)) ∂volume
            ∂μHE[n - m] := lintegral_mono_set hAM_sub
  have hpos_outer : 0 < ENNReal.ofReal c_Jd *
      (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix) *
      surfaceMeasure n m (implicitManifold ξ) A_M := by
    have hv_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix) :=
      Metric.measure_closedBall_pos volume 0 hr_fix
    exact ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_Jd).ne' hv_pos.ne').ne'
      hAM_pos.ne'
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (hpos_outer.trans_le houter).ne'

private lemma local_tube_TA_push
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : PotentialAssumptions V) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    (hP_cont : ContinuousOn (tubularProj ξ) (tubularDomain (implicitManifold ξ) τ))
    (hleft : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
      p.1 ∈ implicitManifold ξ → ‖normalGrad ξ p.1 p.2‖ < τ →
      normalBundleInv ξ p ∈ tubularDomain (implicitManifold ξ) τ ∧
        tubularProj ξ (normalBundleInv ξ p) = p.1 ∧
        tubularNormalCoord ξ (normalBundleInv ξ p) = p.2)
    {A_M A_1 T_A K_ball : Set (EuclideanSpace ℝ (Fin n))}
    (hAM_sub : A_M ⊆ implicitManifold ξ) (hAM_sub_A1 : A_M ⊆ A_1)
    (hAM_meas : MeasurableSet A_M) (hTA_meas : MeasurableSet T_A)
    (hTA_tub : T_A ⊆ tubularDomain (implicitManifold ξ) τ) (hTA_K : T_A ⊆ K_ball)
    (hA1_mem_K : ∀ q ∈ A_1, q ∈ K_ball)
    {r_fix c_J_tub V_max V_min Ξ_max c_dens c_Jd Z_T Z_ε c_ball c_q : ℝ}
    (_hr_fix : 0 < r_fix) (hc_dens : 0 < c_dens) (hc_Jd : 0 < c_Jd) (hc_ball : 0 < c_ball)
    (hZT_pos : 0 < Z_T) (hZ_pos : 0 < Z_ε)
    (hZT_lt_top : ∫⁻ q, targetWeight V q ∂surfaceMeasure n m (implicitManifold ξ) < ⊤)
    (hZT_eq : Z_T = (∫⁻ q, targetWeight V q ∂surfaceMeasure n m (implicitManifold ξ)).toReal)
    (hZ_eq : Z_ε = relaxedNormalizer V ξ ε)
    (hc_dens_eq : c_dens = Real.exp (-V_max - Ξ_max / ε))
    (hc_Jd_eq : c_Jd = c_J_tub * c_dens)
    (hc_ball_eq : c_ball = (volume : Measure (EuclideanSpace ℝ (Fin m))).real (closedBall 0 r_fix))
    (hc_q_eq : c_q = (c_Jd * c_ball * Real.exp V_min * Z_T) / Z_ε)
    (hng_small : ∀ q ∈ A_1, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖v‖ ≤ r_fix → ‖normalGrad ξ q v‖ < τ)
    (hc_J_tub_min : ∀ q ∈ A_1, ∀ v : EuclideanSpace ℝ (Fin m),
      v ∈ closedBall 0 r_fix → c_J_tub ≤ tubularJac ξ q v)
    (hnb_TA : ∀ q ∈ A_M, ∀ v : EuclideanSpace ℝ (Fin m),
      v ∈ closedBall 0 r_fix → normalBundleInv ξ (q, v) ∈ T_A)
    (hx_Vmax : ∀ x ∈ K_ball, V x ≤ V_max) (hx_Vmin : ∀ x ∈ K_ball, V_min ≤ V x)
    (hx_ξmax : ∀ x ∈ K_ball, ‖ξ x‖ ^ 2 ≤ Ξ_max)
    (f : ↥(implicitManifold ξ) → ℝ≥0∞) (hf : Measurable f) :
    ENNReal.ofReal c_q *
        ∫⁻ q in (Subtype.val ⁻¹' A_M : Set (↥(implicitManifold ξ))),
          f q ∂(manifoldTargetMeasure V ξ) ≤
      ∫⁻ x in T_A, Function.extend Subtype.val f 0 (tubularProj ξ x)
        ∂(relaxedMeasure V ξ ε) := by
  have hM_meas := (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
  have htw_eq : targetWeight V = fun q ↦ ENNReal.ofReal (Real.exp (-V q)) :=
    funext (targetWeight_def V)
  have htw_meas : Measurable (targetWeight V) := by
    rw [htw_eq]
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp hV.smooth.continuous.neg.measurable)
  let F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := Function.extend Subtype.val f 0
  have hF_meas : Measurable F := measurable_extend_subtype_zero_nc hM_meas hf
  let F_A : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := A_M.indicator F
  have hFA_meas : Measurable F_A := hF_meas.indicator hAM_meas
  have hT_meas := measurableSet_tubularDomain (implicitManifold ξ) τ
  have hg_proj_meas : Measurable ((tubularDomain (implicitManifold ξ) τ).indicator
      (tubularProj ξ)) := measurable_indicator_of_continuousOn hT_meas hP_cont
  have hFg_meas : Measurable (fun x ↦ F ((tubularDomain (implicitManifold ξ) τ).indicator
      (tubularProj ξ) x)) := hF_meas.comp hg_proj_meas
  have hw_meas := measurable_relaxedWeight ε hV.smooth.continuous hξ.smooth.continuous
  obtain ⟨_, hw_eq⟩ := relaxedNormalizer_lintegral_eq hV hξ.smooth.continuous hε
  have hdis := lintegral_tubularDomain_eq hξ hM hτ hreach hjac
    ((hw_meas.mul hFg_meas).indicator hTA_meas)
  have hRHS_eq : ∫⁻ x in T_A, F (tubularProj ξ x) ∂(relaxedMeasure V ξ ε) =
      (ENNReal.ofReal Z_ε)⁻¹ *
        ∫⁻ x in tubularDomain (implicitManifold ξ) τ,
          T_A.indicator (relaxedWeight V ξ ε * fun x ↦
            F ((tubularDomain (implicitManifold ξ) τ).indicator (tubularProj ξ) x)) x
          ∂volume := by
    let g_fn := relaxedWeight V ξ ε * fun x ↦
      F ((tubularDomain (implicitManifold ξ) τ).indicator (tubularProj ξ) x)
    have hcongr : ∫⁻ x in T_A, F (tubularProj ξ x) ∂(relaxedMeasure V ξ ε) =
        ∫⁻ x in T_A, F ((tubularDomain (implicitManifold ξ) τ).indicator
          (tubularProj ξ) x) ∂(relaxedMeasure V ξ ε) :=
      setLIntegral_congr_fun hTA_meas fun x hx ↦ by rw [indicator_of_mem (hTA_tub hx)]
    rw [hcongr, relaxedMeasure_def, normalizedDensityMeasure_def, Measure.restrict_smul,
      lintegral_smul_measure, hZ_eq, hw_eq, smul_eq_mul, ← lintegral_indicator hTA_meas,
      lintegral_withDensity_eq_lintegral_mul _ hw_meas (hFg_meas.indicator hTA_meas)]
    congr 1
    calc ∫⁻ x, relaxedWeight V ξ ε x *
          T_A.indicator (fun x ↦
            F ((tubularDomain (implicitManifold ξ) τ).indicator (tubularProj ξ) x)) x ∂volume
      _ = ∫⁻ x, (tubularDomain (implicitManifold ξ) τ).indicator (T_A.indicator g_fn) x
            ∂volume := by
          congr 1; ext x
          by_cases hx : x ∈ T_A
          · simp only [g_fn, Pi.mul_apply, indicator_of_mem hx, indicator_of_mem (hTA_tub hx)]
          · rw [indicator_of_notMem hx, mul_zero]
            by_cases hxT : x ∈ tubularDomain (implicitManifold ξ) τ
            · rw [indicator_of_mem hxT, indicator_of_notMem hx]
            · rw [indicator_of_notMem hxT]
      _ = ∫⁻ x in tubularDomain (implicitManifold ξ) τ, T_A.indicator g_fn x ∂volume :=
          lintegral_indicator hT_meas _
  have hinner_mono : ∀ q ∈ A_M,
      ENNReal.ofReal c_Jd * (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix) *
          F q ≤
        ∫⁻ v in {v : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ q v‖ < τ},
          ENNReal.ofReal (tubularJac ξ q v) *
            T_A.indicator (relaxedWeight V ξ ε * fun x ↦
              F ((tubularDomain (implicitManifold ξ) τ).indicator (tubularProj ξ) x))
              (normalBundleInv ξ (q, v)) ∂volume := by
    intro q hqM
    have hsub_V : closedBall (0 : EuclideanSpace ℝ (Fin m)) r_fix ⊆
        {v | ‖normalGrad ξ q v‖ < τ} := fun v hv ↦
      hng_small q (hAM_sub_A1 hqM) v (by simpa [mem_closedBall, dist_zero_right] using hv)
    calc ENNReal.ofReal c_Jd *
          (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix) * F q
      _ = ∫⁻ _ in closedBall (0 : EuclideanSpace ℝ (Fin m)) r_fix,
            ENNReal.ofReal c_Jd * F q ∂volume := by
          rw [setLIntegral_const]; ring
      _ ≤ ∫⁻ v in closedBall (0 : EuclideanSpace ℝ (Fin m)) r_fix,
            ENNReal.ofReal (tubularJac ξ q v) *
              T_A.indicator (relaxedWeight V ξ ε * fun x ↦
                F ((tubularDomain (implicitManifold ξ) τ).indicator (tubularProj ξ) x))
                (normalBundleInv ξ (q, v)) ∂volume := by
          refine setLIntegral_mono' measurableSet_closedBall fun v hv ↦ ?_
          have hv_le : ‖v‖ ≤ r_fix := by simpa [mem_closedBall, dist_zero_right] using hv
          have hnb_mem : normalBundleInv ξ (q, v) ∈ T_A := hnb_TA q hqM v hv
          obtain ⟨hnb_T, hP_eq, _⟩ := hleft (q, v) (hAM_sub hqM)
            (hng_small q (hAM_sub_A1 hqM) v hv_le)
          have hnb_K_mem : normalBundleInv ξ (q, v) ∈ K_ball := hTA_K hnb_mem
          have hjac_lo : c_J_tub ≤ tubularJac ξ q v := hc_J_tub_min q (hAM_sub_A1 hqM) v hv
          have hdens_lo : c_dens ≤ Real.exp (-V (normalBundleInv ξ (q, v)) -
              ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 / ε) := by
            rw [hc_dens_eq]; refine Real.exp_le_exp.mpr ?_
            have hV_le := hx_Vmax _ hnb_K_mem
            have hξ_le := hx_ξmax _ hnb_K_mem
            have hdiv := div_le_div_of_nonneg_right hξ_le hε.le
            linarith
          rw [indicator_of_mem hnb_mem, Pi.mul_apply, indicator_of_mem hnb_T, hP_eq,
            relaxedWeight_def, ← mul_assoc, ← ENNReal.ofReal_mul (tubularJac_nonneg _ _ _),
            hc_Jd_eq]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal
            (mul_le_mul hjac_lo hdens_lo hc_dens.le (tubularJac_nonneg _ _ _))) le_rfl
      _ ≤ _ := lintegral_mono_set hsub_V
  have houter_lb : ENNReal.ofReal c_Jd *
        (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix) *
        ∫⁻ q in A_M, F q ∂μHE[n - m] ≤
      ∫⁻ x in tubularDomain (implicitManifold ξ) τ,
        T_A.indicator (relaxedWeight V ξ ε * fun x ↦
          F ((tubularDomain (implicitManifold ξ) τ).indicator (tubularProj ξ) x)) x ∂volume := by
    rw [hdis, ← lintegral_const_mul _ hF_meas]
    calc ∫⁻ q in A_M, ENNReal.ofReal c_Jd *
            (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix) * F q
          ∂μHE[n - m]
      _ ≤ ∫⁻ q in A_M, ∫⁻ v in {v | ‖normalGrad ξ q v‖ < τ},
            ENNReal.ofReal (tubularJac ξ q v) *
              T_A.indicator (relaxedWeight V ξ ε * fun x ↦
                F ((tubularDomain (implicitManifold ξ) τ).indicator (tubularProj ξ) x))
                (normalBundleInv ξ (q, v)) ∂volume ∂μHE[n - m] :=
          setLIntegral_mono' hAM_meas hinner_mono
      _ ≤ ∫⁻ q in implicitManifold ξ, ∫⁻ v in {v | ‖normalGrad ξ q v‖ < τ},
            ENNReal.ofReal (tubularJac ξ q v) *
              T_A.indicator (relaxedWeight V ξ ε * fun x ↦
                F ((tubularDomain (implicitManifold ξ) τ).indicator (tubularProj ξ) x))
                (normalBundleInv ξ (q, v)) ∂volume ∂μHE[n - m] :=
          lintegral_mono_set hAM_sub
  have hLHS_ub :
      ∫⁻ q in (Subtype.val ⁻¹' A_M : Set (↥(implicitManifold ξ))),
          f q ∂(manifoldTargetMeasure V ξ) ≤
        (ENNReal.ofReal Z_T)⁻¹ * ENNReal.ofReal (Real.exp (-V_min)) *
          ∫⁻ q in A_M, F q ∂μHE[n - m] := by
    have hf_eq : ∫⁻ q in (Subtype.val ⁻¹' A_M : Set (↥(implicitManifold ξ))),
          f q ∂(manifoldTargetMeasure V ξ) =
        ∫⁻ q : ↥(implicitManifold ξ), F_A q.1 ∂(manifoldTargetMeasure V ξ) := by
      rw [← lintegral_indicator (measurable_subtype_coe hAM_meas)]
      congr 1; ext q
      by_cases hq : q.1 ∈ A_M
      · simp only [F_A, F, indicator_of_mem (show q ∈ Subtype.val ⁻¹' A_M from hq),
          indicator_of_mem hq]
        exact (Subtype.val_injective.extend_apply f 0 q).symm
      · simp [F_A, indicator_of_notMem (show q ∉ Subtype.val ⁻¹' A_M from hq),
          indicator_of_notMem hq]
    have htf := lintegral_manifoldTargetMeasure (V := V) hξ.smooth.continuous hFA_meas
    have hZT_e : ENNReal.ofReal Z_T =
        ∫⁻ q, targetWeight V q ∂surfaceMeasure n m (implicitManifold ξ) := by
      rw [hZT_eq, ENNReal.ofReal_toReal hZT_lt_top.ne]
    rw [hf_eq, htf, targetMeasure_def, normalizedDensityMeasure_def, lintegral_smul_measure,
      smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _ htw_meas hFA_meas, ← hZT_e, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [surfaceMeasure_def]
    calc ∫⁻ q in implicitManifold ξ, (targetWeight V * F_A) q ∂μHE[n - m]
      _ ≤ ∫⁻ q in implicitManifold ξ, ENNReal.ofReal (Real.exp (-V_min)) * F_A q ∂μHE[n - m] := by
          refine setLIntegral_mono' hM_meas fun q _ ↦ ?_
          by_cases hqA : q ∈ A_M
          · rw [Pi.mul_apply, targetWeight_def]
            have hV_le : V_min ≤ V q := hx_Vmin q (hA1_mem_K q (hAM_sub_A1 hqA))
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hV_le)))
              le_rfl
          · simp [F_A, indicator_of_notMem hqA]
      _ = ENNReal.ofReal (Real.exp (-V_min)) *
            ∫⁻ q in implicitManifold ξ, A_M.indicator F q ∂μHE[n - m] := by
          rw [lintegral_const_mul _ hFA_meas]
      _ = ENNReal.ofReal (Real.exp (-V_min)) * ∫⁻ q in A_M, F q ∂μHE[n - m] := by
          rw [setLIntegral_indicator hAM_meas, inter_eq_left.mpr hAM_sub]
  have hball_eq : (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix) =
      ENNReal.ofReal c_ball := by
    rw [hc_ball_eq]
    exact (ENNReal.ofReal_toReal (measure_closedBall_lt_top (μ := volume)
      (x := (0 : EuclideanSpace ℝ (Fin m))) (r := r_fix)).ne).symm
  have hc_q : 0 < c_q := by rw [hc_q_eq]; positivity
  have hcq_prod_eq :
      ENNReal.ofReal c_q * ((ENNReal.ofReal Z_T)⁻¹ * ENNReal.ofReal (Real.exp (-V_min))) =
      (ENNReal.ofReal Z_ε)⁻¹ * (ENNReal.ofReal c_Jd *
        (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix)) := by
    rw [hball_eq, ← ENNReal.ofReal_inv_of_pos hZT_pos, ← ENNReal.ofReal_inv_of_pos hZ_pos,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [Real.exp_neg, hc_q_eq]
    field_simp [hZ_pos.ne', hZT_pos.ne', (Real.exp_pos V_min).ne']
  calc ENNReal.ofReal c_q *
        ∫⁻ q in (Subtype.val ⁻¹' A_M : Set (↥(implicitManifold ξ))),
          f q ∂(manifoldTargetMeasure V ξ)
    _ ≤ ENNReal.ofReal c_q * ((ENNReal.ofReal Z_T)⁻¹ * ENNReal.ofReal (Real.exp (-V_min)) *
          ∫⁻ q in A_M, F q ∂μHE[n - m]) := mul_le_mul' le_rfl hLHS_ub
    _ = (ENNReal.ofReal Z_ε)⁻¹ * (ENNReal.ofReal c_Jd *
          (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix) *
          ∫⁻ q in A_M, F q ∂μHE[n - m]) := by
        rw [← mul_assoc, hcq_prod_eq, mul_assoc]
    _ ≤ (ENNReal.ofReal Z_ε)⁻¹ *
          ∫⁻ x in tubularDomain (implicitManifold ξ) τ,
            T_A.indicator (relaxedWeight V ξ ε * fun x ↦
              F ((tubularDomain (implicitManifold ξ) τ).indicator (tubularProj ξ) x)) x
            ∂volume := mul_le_mul' le_rfl houter_lb
    _ = ∫⁻ x in T_A, F (tubularProj ξ x) ∂(relaxedMeasure V ξ ε) := hRHS_eq.symm

private lemma local_tube_TA_accept
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    {A_M A_1 T_A K_ball : Set (EuclideanSpace ℝ (Fin n))}
    (hAM_sub_A1 : A_M ⊆ A_1) (hTA_K : T_A ⊆ K_ball) (hA1_mem_K : ∀ q ∈ A_1, q ∈ K_ball)
    (hA1_T_tube : A_1 ×ˢ T_A ⊆ involutiveTube ξ τ)
    {r_fix c_J_ex V_max V_min Ξ_max c_rat c_α : ℝ}
    (hc_J_ex : 0 < c_J_ex)
    (hc_rat_eq : c_rat = Real.exp (-2 * V_max + 2 * V_min - Ξ_max / ε))
    (hc_α_eq : c_α = min 1 (c_J_ex * c_rat))
    (hng_small : ∀ q ∈ A_1, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖v‖ ≤ r_fix → ‖normalGrad ξ q v‖ < τ)
    (hnb_K : ∀ q ∈ A_1, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → normalBundleInv ξ (q, v) ∈ K_ball)
    (hTA_sub : ∀ x ∈ T_A, tubularProj ξ x ∈ A_M ∧ ‖tubularNormalCoord ξ x‖ ≤ r_fix)
    (hz_min : ∀ z ∈ A_1 ×ˢ T_A, c_J_ex ≤ exactExchangeJac ξ z)
    (hx_Vmax : ∀ x ∈ K_ball, V x ≤ V_max) (hx_Vmin : ∀ x ∈ K_ball, V_min ≤ V x)
    (hx_ξmax : ∀ x ∈ K_ball, ‖ξ x‖ ^ 2 ≤ Ξ_max)
    (z : StateSpace ξ) (hz1 : z.1.1 ∈ A_1) (hz2 : z.2 ∈ T_A) :
    ENNReal.ofReal c_α ≤ exactExchangeAcceptProb V ξ τ ε z ∧
      (manifoldExchangeMap ξ τ z).2 ∈ K_ball := by
  have hz_amb : (z.1.1, z.2) ∈ A_1 ×ˢ T_A := ⟨hz1, hz2⟩
  have hzD_amb : (z.1.1, z.2) ∈ involutiveTube ξ τ := hA1_T_tube hz_amb
  have hzD : z ∈ manifoldInvolutiveTube ξ τ := (mem_manifoldInvolutiveTube_iff).mpr hzD_amb
  have hJ_ex : c_J_ex ≤ exactExchangeJac ξ (z.1.1, z.2) := hz_min _ hz_amb
  have hxv_le : ‖tubularNormalCoord ξ z.2‖ ≤ r_fix := (hTA_sub z.2 hz2).2
  have hcoe := coe_manifoldExchangeMap hξ hM hτ hreach z
  have hS : exchangeMap ξ τ (z.1.1, z.2) =
      (tubularProj ξ z.2, normalBundleInv ξ (z.1.1, tubularNormalCoord ξ z.2)) :=
    exchangeMap_of_mem hzD_amb
  have hx'_K : normalBundleInv ξ (z.1.1, tubularNormalCoord ξ z.2) ∈ K_ball :=
    hnb_K z.1.1 hz1 _ (hng_small z.1.1 hz1 _ hxv_le)
  have hx_K : z.2 ∈ K_ball := hTA_K hz2
  have hS2_K : (manifoldExchangeMap ξ τ z).2 ∈ K_ball := by
    have h2_eq : (manifoldExchangeMap ξ τ z).2 =
        normalBundleInv ξ (z.1.1, tubularNormalCoord ξ z.2) := by
      have h := congrArg Prod.snd hcoe
      rw [h, hS]
    rwa [h2_eq]
  have hrat_le : c_rat ≤ unnormProdDensity V ξ ε (exchangeMap ξ τ (z.1.1, z.2)) /
      unnormProdDensity V ξ ε (z.1.1, z.2) := by
    rw [hc_rat_eq, hS, unnormProdDensity_def, unnormProdDensity_def, ← Real.exp_add,
      ← Real.exp_add, ← Real.exp_sub]
    refine Real.exp_le_exp.mpr ?_
    have hV1 : V_min ≤ V z.1.1 := hx_Vmin z.1.1 (hA1_mem_K z.1.1 hz1)
    have hV2 : V_min ≤ V z.2 := hx_Vmin z.2 hx_K
    have hV3 : V (tubularProj ξ z.2) ≤ V_max :=
      hx_Vmax _ (hA1_mem_K _ (hAM_sub_A1 (hTA_sub z.2 hz2).1))
    have hV4 : V (normalBundleInv ξ (z.1.1, tubularNormalCoord ξ z.2)) ≤ V_max :=
      hx_Vmax _ hx'_K
    have hξ_x' : ‖ξ (normalBundleInv ξ (z.1.1, tubularNormalCoord ξ z.2))‖ ^ 2 / ε ≤
        Ξ_max / ε :=
      div_le_div_of_nonneg_right (hx_ξmax _ hx'_K) hε.le
    have hξ2 : 0 ≤ ‖ξ z.2‖ ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
    dsimp only; linarith
  have hdens_nn : 0 ≤ unnormProdDensity V ξ ε (exchangeMap ξ τ (z.1.1, z.2)) /
      unnormProdDensity V ξ ε (z.1.1, z.2) :=
    div_nonneg (unnormProdDensity_pos _ _ _ _).le (unnormProdDensity_pos _ _ _ _).le
  rw [exactExchangeAcceptProb_of_mem hzD, hc_α_eq]
  exact ⟨ENNReal.ofReal_le_ofReal (min_le_min le_rfl
    ((mul_comm c_J_ex c_rat).le.trans (mul_le_mul hrat_le hJ_ex hc_J_ex.le hdens_nn))), hS2_K⟩

/-- Local compact-subset tube mass, acceptance probability, and `tubularProj` pushforward lower
bound on possibly non-compact `implicitManifold ξ` under `Integrable (exp (-V))`. -/
private lemma local_tube_proj_pushforward_of_subset
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hint : Integrable (fun q ↦ Real.exp (-V q)) (surfaceMeasure n m (implicitManifold ξ)))
    (hV : PotentialAssumptions V)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {A_M A_1 : Set (EuclideanSpace ℝ (Fin n))}
    (hAM_sub : A_M ⊆ implicitManifold ξ) (hAM_comp : IsCompact A_M) (hAM_ne : A_M.Nonempty)
    (hAM_pos : 0 < surfaceMeasure n m (implicitManifold ξ) A_M)
    (hA1_sub : A_1 ⊆ implicitManifold ξ) (hA1_comp : IsCompact A_1) (hAM_sub_A1 : A_M ⊆ A_1) :
    ∃ R_ball c_q c_α : ℝ, ∃ T_A : Set (EuclideanSpace ℝ (Fin n)),
      0 ≤ R_ball ∧ 0 < c_q ∧ 0 < c_α ∧ c_α ≤ 1 ∧ MeasurableSet T_A ∧
      T_A ⊆ tubularDomain (implicitManifold ξ) τ ∧
      T_A ⊆ closedBall 0 R_ball ∧
      (A_1 ×ˢ T_A) ⊆ involutiveTube ξ τ ∧
      0 < relaxedMeasure V ξ ε T_A ∧
      (∀ z : StateSpace ξ, z.1.1 ∈ A_1 → z.2 ∈ T_A →
        ENNReal.ofReal c_α ≤ exactExchangeAcceptProb V ξ τ ε z ∧
        (manifoldExchangeMap ξ τ z).2 ∈ closedBall 0 R_ball) ∧
      (∀ f : ↥(implicitManifold ξ) → ℝ≥0∞, Measurable f →
        ENNReal.ofReal c_q *
            ∫⁻ q in (Subtype.val ⁻¹' A_M : Set (↥(implicitManifold ξ))),
              f q ∂(manifoldTargetMeasure V ξ) ≤
          ∫⁻ x in T_A, Function.extend Subtype.val f 0 (tubularProj ξ x)
            ∂(relaxedMeasure V ξ ε)) := by
  have hAM_meas : MeasurableSet A_M := hAM_comp.isClosed.measurableSet
  have hA1_ne : A_1.Nonempty := hAM_ne.mono hAM_sub_A1
  obtain ⟨q_max, _, hq_max_norm⟩ := hA1_comp.exists_isMaxOn hA1_ne continuous_norm.continuousOn
  obtain ⟨q_ng, _, hq_ng⟩ := hA1_comp.exists_isMaxOn hA1_ne
    (continuous_normalGrad hξ.smooth).norm.continuousOn
  obtain ⟨R₁, hR₁_eq⟩ : ∃ R₁ : ℝ, R₁ = max ‖q_max‖ 1 := ⟨_, rfl⟩
  have hA1_R₁ : ∀ q ∈ A_1, ‖q‖ ≤ R₁ := fun q hq ↦
    (hq_max_norm hq).trans (hR₁_eq ▸ le_max_left _ _)
  obtain ⟨B_grad, hB_grad_eq⟩ : ∃ B_grad : ℝ, B_grad = max ‖normalGrad ξ q_ng‖ 1 := ⟨_, rfl⟩
  have hB_grad : 0 < B_grad :=
    lt_of_lt_of_le zero_lt_one (hB_grad_eq ▸ le_max_right _ _)
  have hA1_B : ∀ q ∈ A_1, ‖normalGrad ξ q‖ ≤ B_grad := fun q hq ↦
    (hq_ng hq).trans (hB_grad_eq ▸ le_max_left _ _)
  obtain ⟨r_fix, hr_fix_eq⟩ : ∃ r_fix : ℝ, r_fix = τ / (2 * B_grad) := ⟨_, rfl⟩
  have hr_fix : 0 < r_fix := by rw [hr_fix_eq]; positivity
  have hng_small : ∀ q ∈ A_1, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖v‖ ≤ r_fix → ‖normalGrad ξ q v‖ < τ := fun q hq v hv ↦ by
    calc ‖normalGrad ξ q v‖ ≤ ‖normalGrad ξ q‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ B_grad * r_fix := mul_le_mul (hA1_B q hq) hv (norm_nonneg _) hB_grad.le
      _ = τ / 2 := by rw [hr_fix_eq]; field_simp [hB_grad.ne']
      _ < τ := half_lt_self hτ
  obtain ⟨R_ball, hR_ball_eq⟩ : ∃ R_ball : ℝ, R_ball = R₁ + τ := ⟨_, rfl⟩
  have hR_ball_nn : 0 ≤ R_ball := by
    have hR₁0 : 0 ≤ R₁ := hR₁_eq ▸ le_trans zero_le_one (le_max_right _ _)
    rw [hR_ball_eq]; positivity
  have hK_ne : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R_ball).Nonempty :=
    ⟨0, mem_closedBall_self hR_ball_nn⟩
  have hK_comp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) R_ball) :=
    isCompact_closedBall 0 R_ball
  obtain ⟨x_Vmax, _, hx_Vmax⟩ := hK_comp.exists_isMaxOn hK_ne hV.smooth.continuous.continuousOn
  obtain ⟨x_Vmin, _, hx_Vmin⟩ := hK_comp.exists_isMinOn hK_ne hV.smooth.continuous.continuousOn
  obtain ⟨x_ξmax, _, hx_ξmax⟩ := hK_comp.exists_isMaxOn hK_ne
    (hξ.smooth.continuous.norm.pow 2).continuousOn
  obtain ⟨V_max, hV_max_eq⟩ : ∃ V_max : ℝ, V_max = V x_Vmax := ⟨_, rfl⟩
  obtain ⟨V_min, hV_min_eq⟩ : ∃ V_min : ℝ, V_min = V x_Vmin := ⟨_, rfl⟩
  obtain ⟨Ξ_max, hΞ_max_eq⟩ : ∃ Ξ_max : ℝ, Ξ_max = ‖ξ x_ξmax‖ ^ 2 := ⟨_, rfl⟩
  have hVmax_ub : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R_ball, V x ≤ V_max :=
    fun x hx ↦ hV_max_eq ▸ hx_Vmax hx
  have hVmin_lb : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R_ball, V_min ≤ V x :=
    fun x hx ↦ hV_min_eq ▸ hx_Vmin hx
  have hΞmax_ub : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R_ball, ‖ξ x‖ ^ 2 ≤ Ξ_max :=
    fun x hx ↦ hΞ_max_eq ▸ hx_ξmax hx
  have hnb_K : ∀ q ∈ A_1, ∀ v : EuclideanSpace ℝ (Fin m), ‖normalGrad ξ q v‖ < τ →
      normalBundleInv ξ (q, v) ∈ closedBall 0 R_ball := fun q hq v hv ↦ by
    simp only [mem_closedBall, dist_zero_right, normalBundleInv_def]
    calc ‖q + normalGrad ξ q v‖ ≤ ‖q‖ + ‖normalGrad ξ q v‖ := norm_add_le _ _
      _ ≤ R₁ + τ := add_le_add (hA1_R₁ q hq) hv.le
      _ = R_ball := hR_ball_eq.symm
  have hA1_mem_K : ∀ q ∈ A_1, q ∈ closedBall 0 R_ball := fun q hq ↦ by
    simp only [mem_closedBall, dist_zero_right]
    exact (hA1_R₁ q hq).trans (by rw [hR_ball_eq]; linarith)
  have hP1_comp : IsCompact (A_1 ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin m)) r_fix) :=
    hA1_comp.prod (isCompact_closedBall 0 r_fix)
  have hP1_ne : (A_1 ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin m)) r_fix).Nonempty :=
    hA1_ne.prod ⟨0, mem_closedBall_self hr_fix.le⟩
  have hjac_cont1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      tubularJac ξ p.1 p.2) (A_1 ×ˢ closedBall 0 r_fix) :=
    (continuousOn_tubularJac hξ).mono (fun _ hp ↦ ⟨hA1_sub hp.1, mem_univ _⟩)
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := hP1_comp.exists_isMinOn hP1_ne hjac_cont1
  obtain ⟨c_J_tub, hc_J_tub_eq⟩ : ∃ c_J_tub : ℝ, c_J_tub = tubularJac ξ p_min.1 p_min.2 := ⟨_, rfl⟩
  have hc_J_tub : 0 < c_J_tub := by
    rw [hc_J_tub_eq]
    exact hjac p_min.1 (hA1_sub hp_min_mem.1) p_min.2 (hng_small p_min.1 hp_min_mem.1 p_min.2
      (by simpa [mem_closedBall, dist_zero_right] using hp_min_mem.2))
  have hc_J_tub_min : ∀ q ∈ A_1, ∀ v : EuclideanSpace ℝ (Fin m),
      v ∈ closedBall 0 r_fix → c_J_tub ≤ tubularJac ξ q v := fun q hq v hv ↦ by
    rw [hc_J_tub_eq]; exact hp_min (Set.mk_mem_prod hq hv)
  obtain ⟨_, hP_cont, _, _, hleft, hright⟩ :=
    tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  have hnb_cont : Continuous (normalBundleInv ξ) := by
    have hev : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        normalGrad ξ p.1 p.2 :=
      ((continuous_normalGrad hξ.smooth).comp continuous_fst).clm_apply continuous_snd
    exact (continuous_fst.add hev).congr fun p ↦ (normalBundleInv_def ξ p).symm
  obtain ⟨T_A, hTA_def⟩ : ∃ T_A : Set (EuclideanSpace ℝ (Fin n)),
      T_A = normalBundleInv ξ '' (A_M ×ˢ closedBall 0 r_fix) := ⟨_, rfl⟩
  have hPM_comp : IsCompact (A_M ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin m)) r_fix) :=
    hAM_comp.prod (isCompact_closedBall 0 r_fix)
  have hPM_ne : (A_M ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin m)) r_fix).Nonempty :=
    hAM_ne.prod ⟨0, mem_closedBall_self hr_fix.le⟩
  have hTA_comp : IsCompact T_A := by rw [hTA_def]; exact hPM_comp.image hnb_cont
  have hTA_ne : T_A.Nonempty := by rw [hTA_def]; exact hPM_ne.image _
  have hTA_meas : MeasurableSet T_A := hTA_comp.isClosed.measurableSet
  have hTA_eq : T_A = {x ∈ tubularDomain (implicitManifold ξ) τ |
      tubularProj ξ x ∈ A_M ∧ ‖tubularNormalCoord ξ x‖ ≤ r_fix} := by
    rw [hTA_def]; ext x; constructor
    · rintro ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
      have hv' : ‖v‖ ≤ r_fix := by simpa [mem_closedBall, dist_zero_right] using hv
      obtain ⟨hnb, hP, hv_eq⟩ := hleft (q, v) (hAM_sub hq) (hng_small q (hAM_sub_A1 hq) v hv')
      exact ⟨hnb, by simpa [hP] using hq, by simpa [hv_eq] using hv'⟩
    · rintro ⟨hxT, hxA, hxv⟩
      exact ⟨(tubularProj ξ x, tubularNormalCoord ξ x),
        ⟨hxA, by simpa [mem_closedBall, dist_zero_right] using hxv⟩, (hright x hxT).2.2⟩
  have hTA_sub : ∀ x ∈ T_A, tubularProj ξ x ∈ A_M ∧ ‖tubularNormalCoord ξ x‖ ≤ r_fix :=
    fun x hx ↦ (hTA_eq ▸ hx).2
  have hTA_tub : T_A ⊆ tubularDomain (implicitManifold ξ) τ := by rw [hTA_eq]; exact fun _ hx ↦ hx.1
  have hTA_K : T_A ⊆ closedBall 0 R_ball := by
    rw [hTA_def]; rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
    have hv' : ‖v‖ ≤ r_fix := by simpa [mem_closedBall, dist_zero_right] using hv
    exact hnb_K q (hAM_sub_A1 hq) v (hng_small q (hAM_sub_A1 hq) v hv')
  have hA1_T_tube : A_1 ×ˢ T_A ⊆ involutiveTube ξ τ := by
    rw [hTA_def]; rintro ⟨q₁, _⟩ ⟨hq₁, ⟨⟨q, v⟩, ⟨hqM, hv⟩, rfl⟩⟩
    have hv' : ‖v‖ ≤ r_fix := by simpa [mem_closedBall, dist_zero_right] using hv
    obtain ⟨hnb, _, hv_eq⟩ := hleft (q, v) (hAM_sub hqM) (hng_small q (hAM_sub_A1 hqM) v hv')
    rw [mem_involutiveTube_iff_norm_normalGrad_lt hξ hM hτ hreach]
    exact ⟨hA1_sub hq₁, hnb, by simpa [hv_eq] using hng_small q₁ hq₁ v hv'⟩
  have hex_cont : ContinuousOn (exactExchangeJac ξ) (A_1 ×ˢ T_A) :=
    (continuousOn_exactExchangeJac hξ hM hτ hreach hjac).mono hA1_T_tube
  obtain ⟨z_min, hz_min_mem, hz_min⟩ :=
    (hA1_comp.prod hTA_comp).exists_isMinOn (hA1_ne.prod hTA_ne) hex_cont
  obtain ⟨c_J_ex, hc_J_ex_eq⟩ : ∃ c_J_ex : ℝ, c_J_ex = exactExchangeJac ξ z_min := ⟨_, rfl⟩
  have hc_J_ex : 0 < c_J_ex := by
    rcases (mem_involutiveTube_iff_norm_normalGrad_lt hξ hM hτ hreach).mp
      (hA1_T_tube hz_min_mem) with ⟨hz1, hz2, hng1⟩
    obtain ⟨hqx, hng2, _⟩ := hright z_min.2 hz2
    rw [hc_J_ex_eq, exactExchangeJac_def]
    exact div_pos (hjac _ hz1 _ hng1) (hjac _ hqx _ hng2)
  obtain ⟨c_dens, hc_dens_eq⟩ : ∃ c_dens : ℝ, c_dens = Real.exp (-V_max - Ξ_max / ε) := ⟨_, rfl⟩
  have hc_dens : 0 < c_dens := by rw [hc_dens_eq]; exact Real.exp_pos _
  obtain ⟨c_rat, hc_rat_eq⟩ :
      ∃ c_rat : ℝ, c_rat = Real.exp (-2 * V_max + 2 * V_min - Ξ_max / ε) := ⟨_, rfl⟩
  obtain ⟨c_α, hc_α_eq⟩ : ∃ c_α : ℝ, c_α = min 1 (c_J_ex * c_rat) := ⟨_, rfl⟩
  have hc_α : 0 < c_α := by
    rw [hc_α_eq, hc_rat_eq]; exact lt_min zero_lt_one (mul_pos hc_J_ex (Real.exp_pos _))
  have hc_α_le1 : c_α ≤ 1 := by rw [hc_α_eq]; exact min_le_left _ _
  have hZT_pos_e : 0 < ∫⁻ q, targetWeight V q ∂surfaceMeasure n m (implicitManifold ξ) := by
    have htw_meas : Measurable (targetWeight V) := by
      rw [funext (targetWeight_def V)]
      exact ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp hV.smooth.continuous.neg.measurable)
    rw [lintegral_pos_iff_support htw_meas]
    have hsupp : Function.support (targetWeight V) = univ := by
      ext q; simp [(targetWeight_pos V q).ne']
    rw [hsupp]; exact hAM_pos.trans_le (measure_mono (subset_univ A_M))
  have hZT_lt_top : ∫⁻ q, targetWeight V q ∂surfaceMeasure n m (implicitManifold ξ) < ⊤ := by
    have heq : targetWeight V = fun q ↦ ‖Real.exp (-V q)‖ₑ := by
      ext q; rw [targetWeight_def, Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    rw [heq]; exact hint.hasFiniteIntegral
  obtain ⟨Z_T, hZT_eq⟩ : ∃ Z_T : ℝ,
      Z_T = (∫⁻ q, targetWeight V q ∂surfaceMeasure n m (implicitManifold ξ)).toReal := ⟨_, rfl⟩
  have hZT_pos : 0 < Z_T := by rw [hZT_eq]; exact ENNReal.toReal_pos hZT_pos_e.ne' hZT_lt_top.ne
  obtain ⟨c_ball, hc_ball_eq⟩ : ∃ c_ball : ℝ,
      c_ball = (volume : Measure (EuclideanSpace ℝ (Fin m))).real (closedBall 0 r_fix) := ⟨_, rfl⟩
  have hc_ball : 0 < c_ball := by
    rw [hc_ball_eq]
    exact ENNReal.toReal_pos
      (Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin m)) hr_fix).ne'
      (measure_closedBall_lt_top (μ := volume)
        (x := (0 : EuclideanSpace ℝ (Fin m))) (r := r_fix)).ne
  obtain ⟨c_Jd, hc_Jd_eq⟩ : ∃ c_Jd : ℝ, c_Jd = c_J_tub * c_dens := ⟨_, rfl⟩
  have hc_Jd : 0 < c_Jd := by rw [hc_Jd_eq]; exact mul_pos hc_J_tub hc_dens
  obtain ⟨Z_ε, hZ_eq⟩ : ∃ Z_ε : ℝ, Z_ε = relaxedNormalizer V ξ ε := ⟨_, rfl⟩
  have hZ_pos : 0 < Z_ε := by rw [hZ_eq]; exact relaxedNormalizer_pos hV hξ.smooth.continuous hε
  obtain ⟨c_q, hc_q_eq⟩ : ∃ c_q : ℝ, c_q = (c_Jd * c_ball * Real.exp V_min * Z_T) / Z_ε := ⟨_, rfl⟩
  have hc_q : 0 < c_q := by rw [hc_q_eq]; positivity
  have hnb_TA : ∀ q ∈ A_M, ∀ v : EuclideanSpace ℝ (Fin m),
      v ∈ closedBall 0 r_fix → normalBundleInv ξ (q, v) ∈ T_A := fun q hq v hv ↦ by
    rw [hTA_def]; exact ⟨(q, v), ⟨hq, hv⟩, rfl⟩
  have hTA_pos : 0 < relaxedMeasure V ξ ε T_A :=
    local_tube_TA_pos hξ hM hV hε hτ hreach hjac hAM_sub hAM_sub_A1 hAM_meas hAM_pos hTA_meas
      hTA_tub hTA_K hr_fix hc_Jd hc_dens hc_dens_eq hc_Jd_eq hng_small hc_J_tub_min hnb_TA
      hVmax_ub hΞmax_ub
  refine ⟨R_ball, c_q, c_α, T_A, hR_ball_nn, hc_q, hc_α, hc_α_le1, hTA_meas, hTA_tub,
    hTA_K, hA1_T_tube, hTA_pos,
    fun z hz1 hz2 ↦ local_tube_TA_accept hξ hM hε hτ hreach hAM_sub_A1 hTA_K hA1_mem_K hA1_T_tube
      hc_J_ex hc_rat_eq hc_α_eq hng_small hnb_K hTA_sub
      (fun w hw ↦ by rw [hc_J_ex_eq]; exact hz_min hw)
      hVmax_ub hVmin_lb hΞmax_ub z hz1 hz2,
    fun f hf ↦ local_tube_TA_push hξ hM hV hε hτ hreach hjac hP_cont hleft hAM_sub hAM_sub_A1
      hAM_meas hTA_meas hTA_tub hTA_K hA1_mem_K hr_fix hc_dens hc_Jd hc_ball hZT_pos hZ_pos
      hZT_lt_top hZT_eq hZ_eq hc_dens_eq hc_Jd_eq hc_ball_eq hc_q_eq hng_small hc_J_tub_min
      hnb_TA hVmax_ub hVmin_lb hΞmax_ub f hf⟩

private lemma replicaExchangeKernel_drift_ergodic_core
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hint : Integrable (fun q ↦ Real.exp (-V q)) (surfaceMeasure n m (implicitManifold ξ)))
    (hV : PotentialAssumptions V)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    {W_c : ↥(implicitManifold ξ) → ℝ} {γ_c b_c : ℝ}
    (hcold : ColdDriftSamplerAssumptions V ξ P_cold K W_c γ_c b_c)
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {γ b : ℝ}
    (hW_loc : ∀ R : ℝ, 0 ≤ R → ∃ M_W : ℝ, 0 ≤ M_W ∧ ∀ x ∈ closedBall 0 R, W x ≤ M_W)
    {η_ex C_ex : ℝ} (hη_ex : 1 ≤ η_ex) (hC_ex : 0 ≤ C_ex) (hγ_ex : η_ex * max γ_c γ < 1)
    (hW_ex : ∀ z ∈ manifoldInvolutiveTube ξ τ,
      W_c (manifoldExchangeMap ξ τ z).1 + W (manifoldExchangeMap ξ τ z).2 ≤
        η_ex * (W_c z.1 + W z.2) + C_ex)
    (hhot_drift : ∀ R_min : ℝ, 0 < R_min →
      ∃ R_s δ_s : ℝ, R_min ≤ R_s ∧ HotDriftSamplerAssumptions V ξ ε P_hot K W γ b R_s δ_s) :
    let P := replicaExchangeKernel V ξ τ ε P_cold P_hot K
    P.Invariant (jointTargetMeasure V ξ ε) ∧
      (∀ π' : Measure (StateSpace ξ), IsProbabilityMeasure π' → P.Invariant π' →
        π' = jointTargetMeasure V ξ ε) ∧
      (∀ z : StateSpace ξ, Tendsto
        (fun N : ℕ ↦ tvDist ((P ^ N : Kernel (StateSpace ξ) (StateSpace ξ)) ∘ₘ Measure.dirac z)
          (jointTargetMeasure V ξ ε))
        atTop (𝓝 0)) := by
  intro P
  obtain ⟨R_s1, δ_s1, _, hhot1⟩ := hhot_drift 1 zero_lt_one
  have := hcold.cold_isMarkov
  have := hhot1.hot_isMarkov
  have : IsProbabilityMeasure (manifoldTargetMeasure V ξ) :=
    isProbabilityMeasure_manifoldTargetMeasure hξ hM hV.smooth.continuous hint
  have : IsProbabilityMeasure (relaxedMeasure V ξ ε) :=
    isProbabilityMeasure_relaxedMeasure hV hξ.smooth.continuous hε
  let π₀ := jointTargetMeasure V ξ ε
  have : IsProbabilityMeasure π₀ := isProbabilityMeasure_jointTargetMeasure hξ hM hV hint hε
  let R_ex := exactExchangeKernel V ξ τ ε
  let Q := indepEvolutionKernel P_cold P_hot K
  have : IsMarkovKernel R_ex :=
    isMarkovKernel_exactExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac
  have : IsMarkovKernel Q := isMarkovKernel_indepEvolutionKernel P_cold P_hot K
  have : IsMarkovKernel P :=
    isMarkovKernel_replicaExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac P_cold P_hot K
  have hP_inv : P.Invariant π₀ :=
    replicaExchangeKernel_invariant hξ hM hV hint hε hτ hreach hjac K
      hcold.cold_reversible.invariant hhot1.hot_reversible.invariant
  let W_tot : StateSpace ξ → ℝ := fun z ↦ W_c z.1 + W z.2
  have hW_tot_meas : Measurable W_tot :=
    (hcold.W_c_measurable.comp measurable_fst).add (hhot1.W_measurable.comp measurable_snd)
  have hW_tot_nn : ∀ z, 0 ≤ W_tot z := fun z ↦
    add_nonneg (hcold.W_c_nonneg z.1) (hhot1.W_nonneg z.2)
  have hW_tot_ofReal : Measurable (fun z ↦ ENNReal.ofReal (W_tot z)) :=
    ENNReal.measurable_ofReal.comp hW_tot_meas
  let γ_max : ℝ := max γ_c γ
  have hγ_max0 : 0 ≤ γ_max := le_max_of_le_left hcold.gamma_c_nonneg
  have hγ_tot_nn : 0 ≤ η_ex * γ_max := mul_nonneg (by linarith) hγ_max0
  let γ_tot : ℝ := η_ex * γ_max
  let b_tot : ℝ := η_ex * (b_c + b) + C_ex
  have hb_tot_nn : 0 ≤ b_tot := by
    have : 0 ≤ b_c + b := add_nonneg hcold.b_c_nonneg hhot1.b_nonneg
    dsimp [b_tot]; positivity
  have hdrift1 : ∀ z : StateSpace ξ, Integrable W_tot (P z) ∧
      ∫ y, W_tot y ∂(P z) ≤ γ_tot * W_tot z + b_tot := fun z ↦ by
    have hR_le : ∀ z₁ : StateSpace ξ,
        ∫⁻ y, ENNReal.ofReal (W_tot y) ∂(R_ex z₁) ≤
          ENNReal.ofReal (η_ex * W_tot z₁ + C_ex) := fun z₁ ↦ by
      by_cases hz₁ : z₁ ∈ manifoldInvolutiveTube ξ τ
      · have hR_app := exactExchangeKernel_apply hξ hM hV.smooth.continuous ε hτ hreach hjac z₁
        let α₁ := exactExchangeAcceptProb V ξ τ ε z₁
        have hα₁_le : α₁ ≤ 1 := exactExchangeAcceptProb_le_one V ξ τ ε z₁
        rw [hR_app, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
          lintegral_dirac' _ hW_tot_ofReal, lintegral_dirac' _ hW_tot_ofReal, smul_eq_mul,
          smul_eq_mul]
        have hS_bd : W_tot (manifoldExchangeMap ξ τ z₁) ≤ η_ex * W_tot z₁ + C_ex := hW_ex z₁ hz₁
        have hz_bd : W_tot z₁ ≤ η_ex * W_tot z₁ + C_ex := by
          nlinarith [hW_tot_nn z₁]
        have h1 : α₁ * ENNReal.ofReal (W_tot (manifoldExchangeMap ξ τ z₁)) ≤
            α₁ * ENNReal.ofReal (η_ex * W_tot z₁ + C_ex) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hS_bd) bot_le
        have h2 : (1 - α₁) * ENNReal.ofReal (W_tot z₁) ≤
            (1 - α₁) * ENNReal.ofReal (η_ex * W_tot z₁ + C_ex) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hz_bd) bot_le
        calc α₁ * ENNReal.ofReal (W_tot (manifoldExchangeMap ξ τ z₁)) +
              (1 - α₁) * ENNReal.ofReal (W_tot z₁)
          _ ≤ α₁ * ENNReal.ofReal (η_ex * W_tot z₁ + C_ex) +
                (1 - α₁) * ENNReal.ofReal (η_ex * W_tot z₁ + C_ex) := add_le_add h1 h2
          _ = (α₁ + (1 - α₁)) * ENNReal.ofReal (η_ex * W_tot z₁ + C_ex) := by ring
          _ = ENNReal.ofReal (η_ex * W_tot z₁ + C_ex) := by
              rw [add_tsub_cancel_of_le hα₁_le, one_mul]
      · rw [exactExchangeKernel_apply_not_mem hξ hM hV.smooth.continuous ε hτ hreach hjac hz₁,
          lintegral_dirac' _ hW_tot_ofReal]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [hW_tot_nn z₁])
    have hP_lin : ∫⁻ y, ENNReal.ofReal (W_tot y) ∂(P z) ≤
        ENNReal.ofReal (γ_tot * W_tot z + b_tot) := by
      dsimp only [P]
      rw [replicaExchangeKernel_def, Kernel.comp_apply,
        Measure.lintegral_bind (Kernel.aemeasurable _) hW_tot_ofReal.aemeasurable]
      have hQ_lin : ∫⁻ z₁, ENNReal.ofReal (W_tot z₁) ∂(Q z) ≤
          ENNReal.ofReal (γ_max * W_tot z + (b_c + b)) := by
        have hWc_ofReal : Measurable (fun z₁ : StateSpace ξ ↦
            ENNReal.ofReal (W_c z₁.1)) :=
          ENNReal.measurable_ofReal.comp (hcold.W_c_measurable.comp measurable_fst)
        have hWh_ofReal : Measurable (fun z₁ : StateSpace ξ ↦
            ENNReal.ofReal (W z₁.2)) :=
          ENNReal.measurable_ofReal.comp (hhot1.W_measurable.comp measurable_snd)
        calc ∫⁻ z₁, ENNReal.ofReal (W_tot z₁) ∂(Q z)
          _ = ∫⁻ z₁, ENNReal.ofReal (W_c z₁.1) + ENNReal.ofReal (W z₁.2) ∂(Q z) := by
              refine lintegral_congr fun z₁ ↦
                ENNReal.ofReal_add (hcold.W_c_nonneg z₁.1) (hhot1.W_nonneg z₁.2)
          _ = (∫⁻ z₁, ENNReal.ofReal (W_c z₁.1) ∂(Q z)) +
                (∫⁻ z₁, ENNReal.ofReal (W z₁.2) ∂(Q z)) :=
              lintegral_add_left hWc_ofReal _
          _ = (∫⁻ q₁, ENNReal.ofReal (W_c q₁) ∂((P_cold ^ K) z.1)) +
                (∫⁻ x₁, ENNReal.ofReal (W x₁) ∂((P_hot ^ K) z.2)) := by
              congr 1
              · rw [indepEvolutionKernel_apply,
                  MeasureTheory.lintegral_prod _ hWc_ofReal.aemeasurable]
                dsimp only; simp_rw [lintegral_const, measure_univ, mul_one]
              · rw [indepEvolutionKernel_apply,
                  MeasureTheory.lintegral_prod _ hWh_ofReal.aemeasurable]
                dsimp only; rw [lintegral_const, measure_univ, mul_one]
          _ = ENNReal.ofReal (∫ q₁, W_c q₁ ∂((P_cold ^ K) z.1)) +
                ENNReal.ofReal (∫ x₁, W x₁ ∂((P_hot ^ K) z.2)) := by
              congr 1
              · exact (ofReal_integral_eq_lintegral_ofReal (hcold.cold_drift z.1).1
                  (ae_of_all _ hcold.W_c_nonneg)).symm
              · exact (ofReal_integral_eq_lintegral_ofReal (hhot1.hot_drift z.2).1
                  (ae_of_all _ hhot1.W_nonneg)).symm
          _ ≤ ENNReal.ofReal (γ_c * W_c z.1 + b_c) + ENNReal.ofReal (γ * W z.2 + b) :=
              add_le_add (ENNReal.ofReal_le_ofReal (hcold.cold_drift z.1).2)
                (ENNReal.ofReal_le_ofReal (hhot1.hot_drift z.2).2)
          _ = ENNReal.ofReal ((γ_c * W_c z.1 + b_c) + (γ * W z.2 + b)) := by
              rw [ENNReal.ofReal_add
                (add_nonneg (mul_nonneg hcold.gamma_c_nonneg (hcold.W_c_nonneg z.1))
                  hcold.b_c_nonneg)
                (add_nonneg (mul_nonneg hhot1.gamma_nonneg (hhot1.W_nonneg z.2))
                  hhot1.b_nonneg)]
          _ ≤ ENNReal.ofReal (γ_max * W_tot z + (b_c + b)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have h1 := mul_le_mul_of_nonneg_right (le_max_left γ_c γ) (hcold.W_c_nonneg z.1)
              have h2 := mul_le_mul_of_nonneg_right (le_max_right γ_c γ) (hhot1.W_nonneg z.2)
              dsimp [W_tot]; linarith
      calc ∫⁻ z₁, ∫⁻ y, ENNReal.ofReal (W_tot y) ∂(R_ex z₁) ∂(Q z)
        _ ≤ ∫⁻ z₁, ENNReal.ofReal (η_ex * W_tot z₁ + C_ex) ∂(Q z) := lintegral_mono hR_le
        _ = ∫⁻ z₁, ENNReal.ofReal η_ex * ENNReal.ofReal (W_tot z₁) + ENNReal.ofReal C_ex
              ∂(Q z) := by
            refine lintegral_congr fun z₁ ↦ ?_
            rw [ENNReal.ofReal_add (mul_nonneg (by linarith) (hW_tot_nn z₁)) hC_ex,
              ENNReal.ofReal_mul (by linarith)]
        _ = ENNReal.ofReal η_ex * (∫⁻ z₁, ENNReal.ofReal (W_tot z₁) ∂(Q z)) +
              ENNReal.ofReal C_ex := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hW_tot_ofReal,
              lintegral_const, measure_univ, mul_one]
        _ ≤ ENNReal.ofReal η_ex * ENNReal.ofReal (γ_max * W_tot z + (b_c + b)) +
              ENNReal.ofReal C_ex := by gcongr
        _ = ENNReal.ofReal (γ_tot * W_tot z + b_tot) := by
            have hnn : 0 ≤ γ_max * W_tot z + (b_c + b) :=
              add_nonneg (mul_nonneg hγ_max0 (hW_tot_nn z))
                (add_nonneg hcold.b_c_nonneg hhot1.b_nonneg)
            rw [← ENNReal.ofReal_mul (by linarith),
              ← ENNReal.ofReal_add (mul_nonneg (by linarith) hnn) hC_ex]
            congr 1; dsimp [γ_tot, b_tot]; ring
    have hint_P : Integrable W_tot (P z) := by
      refine ⟨hW_tot_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : (fun y ↦ ‖W_tot y‖ₑ) = fun y ↦ ENNReal.ofReal (W_tot y) := by
        ext y; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hW_tot_nn y)]
      rw [heq]; exact hP_lin.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hint_P, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hγ_tot_nn (hW_tot_nn z)) hb_tot_nn),
      ofReal_integral_eq_lintegral_ofReal hint_P (ae_of_all _ hW_tot_nn)]
    exact hP_lin
  let γ₂ : ℝ := γ_tot ^ 2
  let K₂ : ℝ := (γ_tot + 1) * b_tot
  have hγ₂0 : 0 ≤ γ₂ := sq_nonneg γ_tot
  have hγ₂1 : γ₂ < 1 := by nlinarith
  have hK₂0 : 0 ≤ K₂ := mul_nonneg (by linarith) hb_tot_nn
  have hdrift2 : ∀ z : StateSpace ξ, Integrable W_tot ((P ^ 2) z) ∧
      ∫ y, W_tot y ∂((P ^ 2) z) ≤ γ₂ * W_tot z + K₂ := fun z ↦ by
    have h2_lin : ∫⁻ y, ENNReal.ofReal (W_tot y) ∂((P ^ 2) z) ≤
        ENNReal.ofReal (γ₂ * W_tot z + K₂) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Kernel.pow_add, pow_one, Kernel.comp_apply,
        Measure.lintegral_bind (Kernel.aemeasurable _) hW_tot_ofReal.aemeasurable]
      calc ∫⁻ z₁, ∫⁻ y, ENNReal.ofReal (W_tot y) ∂(P z₁) ∂(P z)
        _ = ∫⁻ z₁, ENNReal.ofReal (∫ y, W_tot y ∂(P z₁)) ∂(P z) := by
            refine lintegral_congr fun z₁ ↦
              (ofReal_integral_eq_lintegral_ofReal (hdrift1 z₁).1
                (ae_of_all _ hW_tot_nn)).symm
        _ ≤ ∫⁻ z₁, ENNReal.ofReal (γ_tot * W_tot z₁ + b_tot) ∂(P z) :=
            lintegral_mono fun z₁ ↦ ENNReal.ofReal_le_ofReal (hdrift1 z₁).2
        _ = ∫⁻ z₁, ENNReal.ofReal γ_tot * ENNReal.ofReal (W_tot z₁) + ENNReal.ofReal b_tot
              ∂(P z) := by
            refine lintegral_congr fun z₁ ↦ ?_
            rw [ENNReal.ofReal_add (mul_nonneg hγ_tot_nn (hW_tot_nn z₁)) hb_tot_nn,
              ENNReal.ofReal_mul hγ_tot_nn]
        _ = ENNReal.ofReal γ_tot * (∫⁻ z₁, ENNReal.ofReal (W_tot z₁) ∂(P z)) +
              ENNReal.ofReal b_tot := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hW_tot_ofReal,
              lintegral_const, measure_univ, mul_one]
        _ = ENNReal.ofReal γ_tot * ENNReal.ofReal (∫ z₁, W_tot z₁ ∂(P z)) +
              ENNReal.ofReal b_tot := by
            rw [ofReal_integral_eq_lintegral_ofReal (hdrift1 z).1 (ae_of_all _ hW_tot_nn)]
        _ ≤ ENNReal.ofReal γ_tot * ENNReal.ofReal (γ_tot * W_tot z + b_tot) +
              ENNReal.ofReal b_tot := by gcongr; exact (hdrift1 z).2
        _ = ENNReal.ofReal (γ₂ * W_tot z + K₂) := by
            have hnn1 : 0 ≤ γ_tot * W_tot z + b_tot :=
              add_nonneg (mul_nonneg hγ_tot_nn (hW_tot_nn z)) hb_tot_nn
            rw [← ENNReal.ofReal_mul hγ_tot_nn,
              ← ENNReal.ofReal_add (mul_nonneg hγ_tot_nn hnn1) hb_tot_nn]
            congr 1; dsimp [γ₂, K₂]; ring
    have hint2 : Integrable W_tot ((P ^ 2) z) := by
      refine ⟨hW_tot_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : (fun y ↦ ‖W_tot y‖ₑ) = fun y ↦ ENNReal.ofReal (W_tot y) := by
        ext y; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hW_tot_nn y)]
      rw [heq]; exact h2_lin.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hint2, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hγ₂0 (hW_tot_nn z)) hK₂0),
      ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ hW_tot_nn)]
    exact h2_lin
  let R_tot : ℝ := 2 * K₂ / (1 - γ₂) + 1
  have h1γ₂ : 0 < 1 - γ₂ := sub_pos.mpr hγ₂1
  have hR_tot_gt : 2 * K₂ / (1 - γ₂) < R_tot := by linarith
  have hR_tot_ge1 : 1 ≤ R_tot := by
    have : 0 ≤ 2 * K₂ / (1 - γ₂) := div_nonneg (by positivity) h1γ₂.le
    dsimp [R_tot]; linarith
  let C_sub : Set (StateSpace ξ) := {z | W_tot z ≤ R_tot}
  have hC_sub_meas : MeasurableSet C_sub := hW_tot_meas measurableSet_Iic
  have hex_ball : ∃ N₀ : ℕ,
      0 < manifoldTargetMeasure V ξ (Subtype.val ⁻¹' closedBall 0 (N₀ : ℝ)) := by
    by_contra hnone
    push Not at hnone
    have h0 : ∀ N : ℕ, manifoldTargetMeasure V ξ (Subtype.val ⁻¹' closedBall 0 (N : ℝ)) = 0 :=
      fun N ↦ le_antisymm (hnone N) bot_le
    have hunion : (⋃ N : ℕ, (Subtype.val ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin n)) (N : ℝ) :
        Set (↥(implicitManifold ξ)))) = univ := by
      ext q; simp only [mem_iUnion, mem_preimage, mem_closedBall, dist_zero_right, mem_univ,
        iff_true]
      exact exists_nat_ge ‖q.1‖
    have huniv0 : manifoldTargetMeasure V ξ univ = 0 := by
      rw [← hunion]; exact measure_iUnion_null h0
    exact one_ne_zero (measure_univ.symm.trans huniv0)
  obtain ⟨N₀, hN₀_pos⟩ := hex_ball
  let R₀ : ℝ := N₀
  let A_M : Set (EuclideanSpace ℝ (Fin n)) := implicitManifold ξ ∩ closedBall 0 R₀
  let A_M_sub : Set (↥(implicitManifold ξ)) := Subtype.val ⁻¹' A_M
  have hAM_sub_eq : A_M_sub = Subtype.val ⁻¹' closedBall 0 R₀ := by
    ext q; simp [A_M_sub, A_M]
  have hAM_sub_meas : MeasurableSet A_M_sub := by
    rw [hAM_sub_eq]; exact measurable_subtype_coe measurableSet_closedBall
  have hAM_sub_pos : 0 < manifoldTargetMeasure V ξ A_M_sub := by rwa [hAM_sub_eq]
  have hAM_img : Subtype.val '' A_M_sub = A_M := by
    ext x; constructor
    · rintro ⟨q, hq, rfl⟩; exact hq
    · intro hx; exact ⟨⟨x, hx.1⟩, hx, rfl⟩
  have hAM_pos : 0 < surfaceMeasure n m (implicitManifold ξ) A_M := by
    rw [← hAM_img]
    exact surfaceMeasure_image_pos_of_manifoldTargetMeasure_pos hξ.smooth.continuous
      hAM_sub_meas hAM_sub_pos
  have hAM_sub : A_M ⊆ implicitManifold ξ := inter_subset_left
  have hAM_comp : IsCompact A_M :=
    (isCompact_closedBall 0 R₀).inter_left (isClosed_implicitManifold hξ.smooth.continuous)
  have hAM_ne : A_M.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hAM_pos
    exact lt_irrefl 0 hAM_pos
  let R_mid : ℝ := 2 * (γ_c * R_tot + b_c + 1)
  have hR_mid_pos : 0 < R_mid := by
    have := hcold.gamma_c_nonneg
    have := hcold.b_c_nonneg
    dsimp [R_mid]; positivity
  obtain ⟨R_M_mid, hR_M_mid0, hcoer_mid⟩ := hcold.W_c_coercive R_mid hR_mid_pos.le
  let R₁ : ℝ := max R₀ R_M_mid
  let A_1 : Set (EuclideanSpace ℝ (Fin n)) := implicitManifold ξ ∩ closedBall 0 R₁
  have hAM_sub_A1 : A_M ⊆ A_1 := fun q hq ↦
    ⟨hq.1, closedBall_subset_closedBall (le_max_left _ _) hq.2⟩
  have hA1_comp : IsCompact A_1 :=
    (isCompact_closedBall 0 R₁).inter_left (isClosed_implicitManifold hξ.smooth.continuous)
  obtain ⟨R_ball, c_q, c_α, T_A, hR_ball_nn, hc_q, hc_α, _, hTA_meas, hTA_tub, hTA_K,
      hA1_T_tube, hTA_pos, hTA_ex, hTA_push⟩ :=
    local_tube_proj_pushforward_of_subset hξ hM hint hV hε hτ hreach hjac hAM_sub hAM_comp
      hAM_ne hAM_pos inter_subset_left hA1_comp hAM_sub_A1
  obtain ⟨M_W, hM_W0, hW_ball⟩ := hW_loc R_ball hR_ball_nn
  let R_min : ℝ := max R_tot (max M_W 1)
  have hR_min_pos : 0 < R_min := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _)
    (le_max_right _ _))
  obtain ⟨R_s, δ_s, hR_s_ge, hhot_s⟩ := hhot_drift R_min hR_min_pos
  have hR_tot_le_Rs : R_tot ≤ R_s := (le_max_left _ _).trans hR_s_ge
  have hM_W_le_Rs : M_W ≤ R_s := ((le_max_left _ _).trans (le_max_right _ _)).trans hR_s_ge
  let S_hot : Set (EuclideanSpace ℝ (Fin n)) := {y | W y ≤ R_s}
  have hS_hot_meas : MeasurableSet S_hot := hhot_s.W_measurable measurableSet_Iic
  have hK_sub_Shot : closedBall (0 : EuclideanSpace ℝ (Fin n)) R_ball ⊆ S_hot := fun x hx ↦
    (hW_ball x hx).trans hM_W_le_Rs
  have hTA_sub_Shot : T_A ⊆ S_hot := hTA_K.trans hK_sub_Shot
  have hC_sub_Shot : ∀ z₀ ∈ C_sub, z₀.2 ∈ S_hot := fun z₀ hz₀ ↦ by
    have h1 : W z₀.2 ≤ W_tot z₀ := by dsimp [W_tot]; linarith [hcold.W_c_nonneg z₀.1]
    exact (h1.trans hz₀).trans hR_tot_le_Rs
  let μ := manifoldTargetMeasure V ξ
  let π_hot := relaxedMeasure V ξ ε
  let A_1_sub : Set (↥(implicitManifold ξ)) := {q₁ | W_c q₁ ≤ R_mid}
  have hA1_sub_meas : MeasurableSet A_1_sub := hcold.W_c_measurable measurableSet_Iic
  have hA1_sub_A1 : ∀ q₁ ∈ A_1_sub, q₁.1 ∈ A_1 := fun q₁ hq₁ ↦
    ⟨q₁.2, by
      rw [mem_closedBall, dist_zero_right]; exact (hcoer_mid q₁ hq₁).trans (le_max_right _ _)⟩
  have hhalf_eq : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_one, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_div_of_pos zero_lt_two]
  have hcold_mid : ∀ z₀ ∈ C_sub, (1 / 2 : ℝ≥0∞) ≤ (P_cold ^ K) z₀.1 A_1_sub := fun z₀ hz₀ ↦ by
    have hWc_le : W_c z₀.1 ≤ R_tot :=
      (show W_c z₀.1 ≤ W_tot z₀ by dsimp [W_tot]; linarith [hhot1.W_nonneg z₀.2]).trans hz₀
    have hlint_eq : ∫⁻ q₁, ENNReal.ofReal (W_c q₁) ∂((P_cold ^ K) z₀.1) =
        ENNReal.ofReal (∫ q₁, W_c q₁ ∂((P_cold ^ K) z₀.1)) :=
      (ofReal_integral_eq_lintegral_ofReal (hcold.cold_drift z₀.1).1
        (ae_of_all _ hcold.W_c_nonneg)).symm
    have hcompl_le : (P_cold ^ K) z₀.1 A_1_subᶜ ≤ 1 / 2 := by
      have hset_sub : A_1_subᶜ ⊆ {q₁ | ENNReal.ofReal R_mid ≤ ENNReal.ofReal (W_c q₁)} :=
        fun _ hq₁ ↦ ENNReal.ofReal_le_ofReal (lt_of_not_ge hq₁).le
      have hm := mul_meas_ge_le_lintegral₀
        (ENNReal.measurable_ofReal.comp hcold.W_c_measurable).aemeasurable
        (ENNReal.ofReal R_mid) (μ := (P_cold ^ K) z₀.1)
      have hm2 : ENNReal.ofReal R_mid * (P_cold ^ K) z₀.1 A_1_subᶜ ≤
          ENNReal.ofReal (γ_c * R_tot + b_c) := by
        calc ENNReal.ofReal R_mid * (P_cold ^ K) z₀.1 A_1_subᶜ
          _ ≤ ENNReal.ofReal R_mid *
                (P_cold ^ K) z₀.1 {q₁ | ENNReal.ofReal R_mid ≤ ENNReal.ofReal (W_c q₁)} :=
              mul_le_mul' le_rfl (measure_mono hset_sub)
          _ ≤ ∫⁻ q₁, ENNReal.ofReal (W_c q₁) ∂((P_cold ^ K) z₀.1) := hm
          _ = ENNReal.ofReal (∫ q₁, W_c q₁ ∂((P_cold ^ K) z₀.1)) := hlint_eq
          _ ≤ ENNReal.ofReal (γ_c * W_c z₀.1 + b_c) :=
              ENNReal.ofReal_le_ofReal (hcold.cold_drift z₀.1).2
          _ ≤ ENNReal.ofReal (γ_c * R_tot + b_c) :=
              ENNReal.ofReal_le_ofReal (by nlinarith [hcold.gamma_c_nonneg])
      have hhalf_le : ENNReal.ofReal (γ_c * R_tot + b_c) ≤
          ENNReal.ofReal R_mid * (1 / 2 : ℝ≥0∞) := by
        rw [hhalf_eq, ← ENNReal.ofReal_mul hR_mid_pos.le]
        exact ENNReal.ofReal_le_ofReal (by dsimp [R_mid]; linarith)
      have hR_pos_e : (ENNReal.ofReal R_mid) ≠ 0 := (ENNReal.ofReal_pos.mpr hR_mid_pos).ne'
      have hmul_inv := mul_le_mul' le_rfl (hm2.trans hhalf_le) (a := (ENNReal.ofReal R_mid)⁻¹)
      rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hR_pos_e ENNReal.ofReal_ne_top,
        one_mul, one_mul] at hmul_inv
    have hsum1 : (P_cold ^ K) z₀.1 A_1_sub + (P_cold ^ K) z₀.1 A_1_subᶜ = 1 := by
      rw [measure_add_measure_compl hA1_sub_meas, measure_univ]
    have hadd_half : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
      rw [hhalf_eq, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    calc (1 / 2 : ℝ≥0∞) = 1 - (1 / 2 : ℝ≥0∞) := by
          exact (ENNReal.sub_eq_of_eq_add_rev
            (hhalf_eq ▸ ENNReal.ofReal_ne_top) hadd_half.symm).symm
      _ ≤ 1 - (P_cold ^ K) z₀.1 A_1_subᶜ := tsub_le_tsub_left hcompl_le 1
      _ = (P_cold ^ K) z₀.1 A_1_sub := by
          rw [← hsum1, ENNReal.add_sub_cancel_right (measure_ne_top _ _)]
  let ν_0 : Measure (StateSpace ξ) :=
    ((P_cold ^ K : Kernel _ _) ∘ₘ (μ.restrict A_M_sub)).prod (π_hot.restrict S_hot)
  have hν_0_pos : 0 < ν_0 univ := by
    have hfirst_pos : 0 < ((P_cold ^ K : Kernel _ _) ∘ₘ (μ.restrict A_M_sub)) univ := by
      rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
      have hcongr : ∀ q, (P_cold ^ K) q univ = 1 := fun q ↦ measure_univ
      simp_rw [hcongr]
      rwa [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul]
    have hsecond_pos : 0 < (π_hot.restrict S_hot) univ := by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact hhot_s.sublevel_pos
    rw [← univ_prod_univ, Measure.prod_prod]
    exact ENNReal.mul_pos hfirst_pos.ne' hsecond_pos.ne'
  have hν_0_ne_top : ν_0 univ ≠ ⊤ := (measure_lt_top ν_0 univ).ne
  let ν_mid : Measure (StateSpace ξ) := (ν_0 univ)⁻¹ • ν_0
  have hν_mid_prob : IsProbabilityMeasure ν_mid := ⟨by
    rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hν_0_pos.ne' hν_0_ne_top]⟩
  let ν_fin : Measure (StateSpace ξ) := R_ex ∘ₘ ν_mid
  have hν_fin_prob : IsProbabilityMeasure ν_fin := inferInstance
  have hδ_s : 0 < δ_s := hhot_s.delta_s_pos
  let δ_raw : ℝ := (1 / 2) * (δ_s * (c_α * δ_s * c_q))
  have hδ_raw : 0 < δ_raw := by positivity
  let δ_eff : ℝ := δ_raw * (ν_0 univ).toReal
  have hν0_real_pos : 0 < (ν_0 univ).toReal := ENNReal.toReal_pos hν_0_pos.ne' hν_0_ne_top
  have hδ_eff : 0 < δ_eff := mul_pos hδ_raw hν0_real_pos
  have hmin_sq : IsSmallSetDoeblinMinorized (P ^ 2) C_sub δ_eff ν_fin := by
    refine isSmallSetDoeblinMinorized_iff.mpr ⟨hδ_eff.le, hν_fin_prob, fun z₀ hz₀ B hB ↦ ?_⟩
    have hmid_core : ∀ ⦃S : Set (StateSpace ξ)⦄, MeasurableSet S →
        ENNReal.ofReal δ_raw * ν_0 S ≤ (Q ∘ₖ (R_ex ∘ₖ Q)) z₀ S := fun S hS ↦ by
      rw [Kernel.comp_apply' _ _ _ hS]
      let g : ↥(implicitManifold ξ) → ℝ≥0∞ := fun q₂ ↦
        ∫⁻ x₂, S.indicator 1 (q₂, x₂) ∂(π_hot.restrict S_hot)
      have hg_meas : Measurable g := (measurable_ind1_nc hS).lintegral_prod_right'
      let G : ↥(implicitManifold ξ) → ℝ≥0∞ := fun q' ↦ ∫⁻ q₂, g q₂ ∂((P_cold ^ K) q')
      have hG_meas : Measurable G := hg_meas.lintegral_kernel
      have hQ_lb : ∀ z₁' : StateSpace ξ, z₁'.2 ∈ S_hot →
          ENNReal.ofReal δ_s * G z₁'.1 ≤ Q z₁' S := fun z₁' hz₁' ↦ by
        rw [indepEvolutionKernel_apply, ← lintegral_indicator_one hS,
          MeasureTheory.lintegral_prod _ (measurable_ind1_nc hS).aemeasurable]
        have hsm : ENNReal.ofReal δ_s • π_hot.restrict S_hot ≤ (P_hot ^ K) z₁'.2 :=
          Measure.le_iff.mpr fun T hT ↦ by
            simpa only [_root_.smul_apply, smul_eq_mul] using
              hhot_s.hot_sublevel_minorized z₁'.2 hz₁' hT
        have hle_pt : ∀ q₂, ENNReal.ofReal δ_s * g q₂ ≤
            ∫⁻ x₂, S.indicator 1 (q₂, x₂) ∂((P_hot ^ K) z₁'.2) := fun q₂ ↦ by
          calc ENNReal.ofReal δ_s * g q₂
            _ = ∫⁻ x₂, S.indicator 1 (q₂, x₂) ∂(ENNReal.ofReal δ_s • π_hot.restrict S_hot) := by
                rw [lintegral_smul_measure, smul_eq_mul]
            _ ≤ _ := lintegral_mono' hsm le_rfl
        simpa only [G, ← lintegral_const_mul _ hg_meas] using
          lintegral_mono (μ := (P_cold ^ K) z₁'.1) hle_pt
      let F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := Function.extend Subtype.val G 0
      have hR_lb_pt : ∀ q₁ : ↥(implicitManifold ξ), q₁ ∈ A_1_sub →
          ∀ x₁ ∈ T_A, ENNReal.ofReal (c_α * δ_s) * F (tubularProj ξ x₁) ≤
            ∫⁻ z₁', Q z₁' S ∂(R_ex (q₁, x₁)) := fun q₁ hq₁ x₁ hx₁ ↦ by
        have hq₁_A1 : q₁.1 ∈ A_1 := hA1_sub_A1 q₁ hq₁
        have hzD : (q₁.1, x₁) ∈ involutiveTube ξ τ := hA1_T_tube ⟨hq₁_A1, hx₁⟩
        have hcoe := coe_manifoldExchangeMap hξ hM hτ hreach (q₁, x₁)
        have hS_fst : (manifoldExchangeMap ξ τ (q₁, x₁)).1.1 = tubularProj ξ x₁ := by
          have h1 := congrArg
            (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1) hcoe
          dsimp only at h1
          rw [h1, exchangeMap_of_mem hzD]
        have hF_eq : F (tubularProj ξ x₁) = G (manifoldExchangeMap ξ τ (q₁, x₁)).1 := by
          rw [← hS_fst]
          exact Subtype.val_injective.extend_apply G 0 (manifoldExchangeMap ξ τ (q₁, x₁)).1
        have hS_ex := hTA_ex (q₁, x₁) hq₁_A1 hx₁
        have hQ_S : ENNReal.ofReal δ_s * G (manifoldExchangeMap ξ τ (q₁, x₁)).1 ≤
            Q (manifoldExchangeMap ξ τ (q₁, x₁)) S := hQ_lb _ (hK_sub_Shot hS_ex.2)
        have hR_le_dirac : exactExchangeAcceptProb V ξ τ ε (q₁, x₁) •
            Measure.dirac (manifoldExchangeMap ξ τ (q₁, x₁)) ≤ R_ex (q₁, x₁) :=
          Measure.le_iff.mpr fun U hU ↦ by
            rw [exactExchangeKernel_apply hξ hM hV.smooth.continuous ε hτ hreach hjac,
              add_apply, _root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hU]
            exact le_self_add
        calc ENNReal.ofReal (c_α * δ_s) * F (tubularProj ξ x₁)
          _ = ENNReal.ofReal c_α *
                (ENNReal.ofReal δ_s * G (manifoldExchangeMap ξ τ (q₁, x₁)).1) := by
              rw [hF_eq, ENNReal.ofReal_mul hc_α.le, mul_assoc]
          _ ≤ exactExchangeAcceptProb V ξ τ ε (q₁, x₁) * Q (manifoldExchangeMap ξ τ (q₁, x₁)) S :=
              mul_le_mul' hS_ex.1 hQ_S
          _ = ∫⁻ z₁', Q z₁' S ∂(exactExchangeAcceptProb V ξ τ ε (q₁, x₁) •
                Measure.dirac (manifoldExchangeMap ξ τ (q₁, x₁))) := by
              rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
          _ ≤ ∫⁻ z₁', Q z₁' S ∂(R_ex (q₁, x₁)) := lintegral_mono' hR_le_dirac le_rfl
      have hQ_meas : Measurable fun z₁' : StateSpace ξ ↦ Q z₁' S := Q.measurable_coe hS
      have hRQ_meas : Measurable fun z₁ : StateSpace ξ ↦ ∫⁻ z₁', Q z₁' S ∂(R_ex z₁) :=
        hQ_meas.lintegral_kernel
      have h_inner_x : ∀ q₁ ∈ A_1_sub,
          ENNReal.ofReal (δ_s * (c_α * δ_s * c_q)) * ∫⁻ q in A_M_sub, G q ∂μ ≤
            ∫⁻ x₁, (∫⁻ z₁', Q z₁' S ∂(R_ex (q₁, x₁))) ∂((P_hot ^ K) z₀.2) := fun q₁ hq₁ ↦ by
        have hsm : ENNReal.ofReal δ_s • π_hot.restrict S_hot ≤ (P_hot ^ K) z₀.2 :=
          Measure.le_iff.mpr fun T hT ↦ by
            simpa only [_root_.smul_apply, smul_eq_mul] using
              hhot_s.hot_sublevel_minorized z₀.2 (hC_sub_Shot z₀ hz₀) hT
        have hmul : ENNReal.ofReal (δ_s * (c_α * δ_s * c_q)) =
            ENNReal.ofReal δ_s * (ENNReal.ofReal (c_α * δ_s) * ENNReal.ofReal c_q) := by
          rw [← ENNReal.ofReal_mul (mul_pos hc_α hhot_s.delta_s_pos).le,
            ← ENNReal.ofReal_mul hhot_s.delta_s_pos.le]
        calc ENNReal.ofReal (δ_s * (c_α * δ_s * c_q)) * ∫⁻ q in A_M_sub, G q ∂μ
          _ = ENNReal.ofReal δ_s * (ENNReal.ofReal (c_α * δ_s) *
                (ENNReal.ofReal c_q * ∫⁻ q in A_M_sub, G q ∂μ)) := by
              rw [hmul, mul_assoc, mul_assoc]
          _ ≤ ENNReal.ofReal δ_s * (ENNReal.ofReal (c_α * δ_s) *
                ∫⁻ x₁ in T_A, F (tubularProj ξ x₁) ∂π_hot) :=
              mul_le_mul' le_rfl (mul_le_mul' le_rfl (hTA_push G hG_meas))
          _ = ENNReal.ofReal δ_s *
                ∫⁻ x₁ in T_A, ENNReal.ofReal (c_α * δ_s) * F (tubularProj ξ x₁) ∂π_hot := by
              rw [lintegral_const_mul' (ENNReal.ofReal (c_α * δ_s)) _ ENNReal.ofReal_ne_top]
          _ ≤ ENNReal.ofReal δ_s *
                ∫⁻ x₁ in T_A, (∫⁻ z₁', Q z₁' S ∂(R_ex (q₁, x₁))) ∂π_hot :=
              mul_le_mul' le_rfl (setLIntegral_mono' hTA_meas fun x₁ hx₁ ↦ hR_lb_pt q₁ hq₁ x₁ hx₁)
          _ ≤ ENNReal.ofReal δ_s *
                ∫⁻ x₁ in S_hot, (∫⁻ z₁', Q z₁' S ∂(R_ex (q₁, x₁))) ∂π_hot :=
              mul_le_mul' le_rfl (lintegral_mono_set hTA_sub_Shot)
          _ = ∫⁻ x₁, (∫⁻ z₁', Q z₁' S ∂(R_ex (q₁, x₁)))
                ∂(ENNReal.ofReal δ_s • π_hot.restrict S_hot) := by
              rw [lintegral_smul_measure, smul_eq_mul]
          _ ≤ ∫⁻ x₁, (∫⁻ z₁', Q z₁' S ∂(R_ex (q₁, x₁))) ∂((P_hot ^ K) z₀.2) :=
              lintegral_mono' hsm le_rfl
      have hν0_eq : ∫⁻ q in A_M_sub, G q ∂μ = ν_0 S := by
        calc ∫⁻ q in A_M_sub, G q ∂μ
          _ = ∫⁻ q₂, g q₂ ∂((P_cold ^ K : Kernel _ _) ∘ₘ (μ.restrict A_M_sub)) :=
              (Measure.lintegral_bind (Kernel.aemeasurable _) hg_meas.aemeasurable).symm
          _ = ν_0 S := by
              rw [← lintegral_indicator_one hS,
                MeasureTheory.lintegral_prod _ (measurable_ind1_nc hS).aemeasurable]
      rw [Kernel.lintegral_comp _ _ _ hQ_meas, indepEvolutionKernel_apply,
        MeasureTheory.lintegral_prod _ hRQ_meas.aemeasurable, ← hν0_eq]
      calc ENNReal.ofReal δ_raw * ∫⁻ q in A_M_sub, G q ∂μ
        _ = ENNReal.ofReal (1 / 2) *
              (ENNReal.ofReal (δ_s * (c_α * δ_s * c_q)) * ∫⁻ q in A_M_sub, G q ∂μ) := by
            dsimp [δ_raw]
            rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
        _ ≤ (P_cold ^ K) z₀.1 A_1_sub *
              (ENNReal.ofReal (δ_s * (c_α * δ_s * c_q)) * ∫⁻ q in A_M_sub, G q ∂μ) := by
            rw [← hhalf_eq]
            exact mul_le_mul' (hcold_mid z₀ hz₀) le_rfl
        _ = ∫⁻ _q₁ in A_1_sub,
              ENNReal.ofReal (δ_s * (c_α * δ_s * c_q)) * ∫⁻ q in A_M_sub, G q ∂μ
              ∂((P_cold ^ K) z₀.1) := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ q₁ in A_1_sub,
              ∫⁻ x₁, (∫⁻ z₁', Q z₁' S ∂(R_ex (q₁, x₁))) ∂((P_hot ^ K) z₀.2)
              ∂((P_cold ^ K) z₀.1) := setLIntegral_mono' hA1_sub_meas h_inner_x
        _ ≤ ∫⁻ q₁, ∫⁻ x₁, (∫⁻ z₁', Q z₁' S ∂(R_ex (q₁, x₁))) ∂((P_hot ^ K) z₀.2)
              ∂((P_cold ^ K) z₀.1) := setLIntegral_le_lintegral _ _
    have hsm_qrq : ENNReal.ofReal δ_eff • ν_mid ≤ (Q ∘ₖ (R_ex ∘ₖ Q)) z₀ :=
      Measure.le_iff.mpr fun S hS ↦ by
        have hmul_eq : ENNReal.ofReal δ_eff * ν_mid S = ENNReal.ofReal δ_raw * ν_0 S := by
          dsimp only [δ_eff, ν_mid]
          rw [ENNReal.ofReal_mul hδ_raw.le, ENNReal.ofReal_toReal hν_0_ne_top, _root_.smul_apply,
            smul_eq_mul, mul_assoc, ← mul_assoc (ν_0 univ) (ν_0 univ)⁻¹,
            ENNReal.mul_inv_cancel hν_0_pos.ne' hν_0_ne_top, one_mul]
        rw [_root_.smul_apply, smul_eq_mul, hmul_eq]
        exact hmid_core hS
    have hsq_eq : (P ^ 2 : Kernel (StateSpace ξ) (StateSpace ξ)) = R_ex ∘ₖ (Q ∘ₖ (R_ex ∘ₖ Q)) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Kernel.pow_add, pow_one]
      dsimp only [P, R_ex, Q]
      rw [replicaExchangeKernel_def, Kernel.comp_assoc]
    dsimp only [ν_fin]
    rw [Measure.bind_apply hB R_ex.aemeasurable, ← smul_eq_mul, ← lintegral_smul_measure,
      hsq_eq, Kernel.comp_apply' _ _ _ hB]
    exact lintegral_mono' hsm_qrq le_rfl
  obtain ⟨q_ne, hq_ne⟩ := hM
  have : Nonempty (StateSpace ξ) := ⟨(⟨q_ne, hq_ne⟩, 0)⟩
  obtain ⟨hc_pos, hlt_d, hdrift_sq⟩ := satisfiesUnivariateDrift_of_linear_drift hW_tot_meas
    hW_tot_nn hγ₂0 hγ₂1 hK₂0 hR_tot_gt hdrift2
  let K_C : ℝ := 1 + ((1 - γ₂) / ((1 - γ₂) * R_tot - 2 * K₂)) * R_tot
  obtain ⟨π_sq, ρ_sq, _, _, hπ_sq_uniq, _, _, hρ_sq0, hρ_sq1, _, htv_sq_pt⟩ :=
    hdrift_sq.exists_tvDist_geometric_of_isSmallSetDoeblinMinorized hC_sub_meas hmin_sq hδ_eff
      (K_C := K_C) (d := K_C)
      (fun z hz ↦ by dsimp [K_C]; linarith [mul_le_mul_of_nonneg_left hz hc_pos.le])
      (fun z hz ↦ by
        have hzgt : R_tot < W_tot z := lt_of_not_ge (by simpa [C_sub] using hz)
        dsimp [K_C]; linarith [mul_le_mul_of_nonneg_left hzgt.le hc_pos.le])
      hlt_d
  have hpi_eq : π_sq = π₀ := (hπ_sq_uniq π₀ inferInstance (hP_inv.pow 2)).symm
  have htv_sq_π₀ : ∀ w : StateSpace ξ,
      Tendsto (fun m : ℕ ↦ tvDist (((P ^ 2) ^ m) w) π₀) atTop (𝓝 0) := fun w ↦ by
    have hlim : Tendsto (fun m : ℕ ↦ 2 * (ρ_sq ^ m *
        (1 + (1 + ((1 - γ₂) / ((1 - γ₂) * R_tot - 2 * K₂)) * W_tot w) +
          (1 - γ₂ + ((1 - γ₂) / ((1 - γ₂) * R_tot - 2 * K₂)) * K₂) / (1 - (γ₂ + 1) / 2))))
        atTop (𝓝 0) := by
      simpa only [zero_mul, mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
        hρ_sq0 hρ_sq1).mul_const _).const_mul 2
    exact squeeze_zero (fun _ ↦ tvDist_nonneg) (fun m ↦ by
      have hle := htv_sq_pt w m
      rw [hpi_eq] at hle
      linarith) hlim
  have hconv_z : ∀ z : StateSpace ξ, Tendsto
      (fun N : ℕ ↦ tvDist ((P ^ N : Kernel (StateSpace ξ) (StateSpace ξ)) ∘ₘ Measure.dirac z) π₀)
      atTop (𝓝 0) := fun z ↦ by
    have htv_even : Tendsto (fun m : ℕ ↦ tvDist ((P ^ (2 * m)) ∘ₘ Measure.dirac z) π₀)
        atTop (𝓝 0) := by
      simpa only [← pow_mul, Measure.dirac_bind (Kernel.measurable _)] using htv_sq_π₀ z
    have htv_odd : Tendsto (fun m : ℕ ↦ tvDist ((P ^ (2 * m + 1)) ∘ₘ Measure.dirac z) π₀)
        atTop (𝓝 0) := by
      have hcomp_pt : ∀ m : ℕ,
          (P ^ (2 * m + 1)) ∘ₘ Measure.dirac z = ((P ^ 2) ^ m : Kernel _ _) ∘ₘ (P z) := by
        intro m
        have hpow_m : (P ^ (2 * m) : Kernel _ _) = (P ^ 2) ^ m := pow_mul P 2 m
        rw [Kernel.pow_add, pow_one, hpow_m, ← Measure.comp_assoc, Measure.dirac_bind P.measurable]
      simp_rw [hcomp_pt]
      exact tendsto_tvDist_pow_comp_of_forall_tendsto htv_sq_π₀ (P z)
    rw [Metric.tendsto_atTop] at htv_even htv_odd ⊢
    intro ε_tv hε_tv
    obtain ⟨N_e, hNe⟩ := htv_even ε_tv hε_tv
    obtain ⟨N_o, hNo⟩ := htv_odd ε_tv hε_tv
    refine ⟨2 * max N_e N_o + 1, fun N hN ↦ ?_⟩
    rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact hNe m (by omega) |> fun h ↦ by simpa [two_mul] using h
    · exact hNo m (by omega)
  exact ⟨hP_inv,
    fun π' _ hπ' ↦ (hπ_sq_uniq π' inferInstance (hπ'.pow 2)).trans hpi_eq, hconv_z⟩

/-- **Non-compact Theorem 4.4 (convergence in total variation)**: `‖P^N(z, ·) - Π‖_TV → 0` as
`N → ∞` for every initial state `z = (q, x) ∈ ↥M × ℝ^n`, without `IsCompact (implicitManifold ξ)`.
Requires only `Integrable (exp (-V))` on `surfaceMeasure`, `ColdDriftSamplerAssumptions`,
exchange drift compatibility on `manifoldInvolutiveTube ξ τ`, and sublevel
`HotDriftSamplerAssumptions`. -/
theorem replicaExchangeKernel_tvDist_tendsto_of_drift
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hint : Integrable (fun q ↦ Real.exp (-V q)) (surfaceMeasure n m (implicitManifold ξ)))
    (hV : PotentialAssumptions V)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    {W_c : ↥(implicitManifold ξ) → ℝ} {γ_c b_c : ℝ}
    (hcold : ColdDriftSamplerAssumptions V ξ P_cold K W_c γ_c b_c)
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {γ b : ℝ}
    (hW_loc : ∀ R : ℝ, 0 ≤ R → ∃ M_W : ℝ, 0 ≤ M_W ∧ ∀ x ∈ closedBall 0 R, W x ≤ M_W)
    {η_ex C_ex : ℝ} (hη_ex : 1 ≤ η_ex) (hC_ex : 0 ≤ C_ex) (hγ_ex : η_ex * max γ_c γ < 1)
    (hW_ex : ∀ z ∈ manifoldInvolutiveTube ξ τ,
      W_c (manifoldExchangeMap ξ τ z).1 + W (manifoldExchangeMap ξ τ z).2 ≤
        η_ex * (W_c z.1 + W z.2) + C_ex)
    (hhot_drift : ∀ R_min : ℝ, 0 < R_min →
      ∃ R_s δ_s : ℝ, R_min ≤ R_s ∧ HotDriftSamplerAssumptions V ξ ε P_hot K W γ b R_s δ_s)
    (z : StateSpace ξ) :
    Tendsto
      (fun N : ℕ ↦ tvDist ((replicaExchangeKernel V ξ τ ε P_cold P_hot K ^ N :
        Kernel (StateSpace ξ) (StateSpace ξ)) ∘ₘ Measure.dirac z)
        (jointTargetMeasure V ξ ε))
      atTop (𝓝 0) :=
  (replicaExchangeKernel_drift_ergodic_core hξ hM hint hV hε hτ hreach hjac hcold hW_loc hη_ex
    hC_ex hγ_ex hW_ex hhot_drift).2.2 z

/-- **Non-compact Theorem 4.4 (Harris recurrence)**: `replicaExchangeKernel` is Harris recurrent
wrt `jointTargetMeasure V ξ ε` without assuming `IsCompact (implicitManifold ξ)`. -/
theorem isHarrisRecurrent_replicaExchangeKernel_of_drift
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hint : Integrable (fun q ↦ Real.exp (-V q)) (surfaceMeasure n m (implicitManifold ξ)))
    (hV : PotentialAssumptions V)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    {W_c : ↥(implicitManifold ξ) → ℝ} {γ_c b_c : ℝ}
    (hcold : ColdDriftSamplerAssumptions V ξ P_cold K W_c γ_c b_c)
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {γ b : ℝ}
    (hW_loc : ∀ R : ℝ, 0 ≤ R → ∃ M_W : ℝ, 0 ≤ M_W ∧ ∀ x ∈ closedBall 0 R, W x ≤ M_W)
    {η_ex C_ex : ℝ} (hη_ex : 1 ≤ η_ex) (hC_ex : 0 ≤ C_ex) (hγ_ex : η_ex * max γ_c γ < 1)
    (hW_ex : ∀ z ∈ manifoldInvolutiveTube ξ τ,
      W_c (manifoldExchangeMap ξ τ z).1 + W (manifoldExchangeMap ξ τ z).2 ≤
        η_ex * (W_c z.1 + W z.2) + C_ex)
    (hhot_drift : ∀ R_min : ℝ, 0 < R_min →
      ∃ R_s δ_s : ℝ, R_min ≤ R_s ∧ HotDriftSamplerAssumptions V ξ ε P_hot K W γ b R_s δ_s) :
    have := hcold.cold_isMarkov
    have := (hhot_drift 1 zero_lt_one).choose_spec.choose_spec.2.hot_isMarkov
    have := isMarkovKernel_replicaExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac
      P_cold P_hot K
    (replicaExchangeKernel V ξ τ ε P_cold P_hot K).IsHarrisRecurrent
      (jointTargetMeasure V ξ ε) := by
  have := hcold.cold_isMarkov
  have := (hhot_drift 1 zero_lt_one).choose_spec.choose_spec.2.hot_isMarkov
  have : IsProbabilityMeasure (jointTargetMeasure V ξ ε) :=
    isProbabilityMeasure_jointTargetMeasure hξ hM hV hint hε
  have : IsMarkovKernel (replicaExchangeKernel V ξ τ ε P_cold P_hot K) :=
    isMarkovKernel_replicaExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac P_cold P_hot K
  obtain ⟨hinv, _, hconv⟩ := replicaExchangeKernel_drift_ergodic_core hξ hM hint hV hε hτ hreach
    hjac hcold hW_loc hη_ex hC_ex hγ_ex hW_ex hhot_drift
  have hconv_pt : ∀ z : StateSpace ξ, Tendsto
      (fun N : ℕ ↦ tvDist ((replicaExchangeKernel V ξ τ ε P_cold P_hot K ^ N) z)
        (jointTargetMeasure V ξ ε)) atTop (𝓝 0) := fun z ↦ by
    simpa only [Measure.dirac_bind (Kernel.measurable _)] using hconv z
  exact Kernel.isHarrisRecurrent_of_tendsto_tvDist hinv hconv_pt

/-- **Non-compact Theorem 4.4 (uniqueness of stationary measure)**: `jointTargetMeasure V ξ ε` is
the unique invariant probability measure of `replicaExchangeKernel`, without `IsCompact M`. -/
theorem replicaExchangeKernel_invariant_unique_of_drift
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hint : Integrable (fun q ↦ Real.exp (-V q)) (surfaceMeasure n m (implicitManifold ξ)))
    (hV : PotentialAssumptions V)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    {W_c : ↥(implicitManifold ξ) → ℝ} {γ_c b_c : ℝ}
    (hcold : ColdDriftSamplerAssumptions V ξ P_cold K W_c γ_c b_c)
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {γ b : ℝ}
    (hW_loc : ∀ R : ℝ, 0 ≤ R → ∃ M_W : ℝ, 0 ≤ M_W ∧ ∀ x ∈ closedBall 0 R, W x ≤ M_W)
    {η_ex C_ex : ℝ} (hη_ex : 1 ≤ η_ex) (hC_ex : 0 ≤ C_ex) (hγ_ex : η_ex * max γ_c γ < 1)
    (hW_ex : ∀ z ∈ manifoldInvolutiveTube ξ τ,
      W_c (manifoldExchangeMap ξ τ z).1 + W (manifoldExchangeMap ξ τ z).2 ≤
        η_ex * (W_c z.1 + W z.2) + C_ex)
    (hhot_drift : ∀ R_min : ℝ, 0 < R_min →
      ∃ R_s δ_s : ℝ, R_min ≤ R_s ∧ HotDriftSamplerAssumptions V ξ ε P_hot K W γ b R_s δ_s)
    {π' : Measure (StateSpace ξ)} [IsProbabilityMeasure π']
    (hπ' : (replicaExchangeKernel V ξ τ ε P_cold P_hot K).Invariant π') :
    π' = jointTargetMeasure V ξ ε :=
  (replicaExchangeKernel_drift_ergodic_core hξ hM hint hV hε hτ hreach hjac hcold hW_loc hη_ex
    hC_ex hγ_ex hW_ex hhot_drift).2.1 π' inferInstance hπ'

/-- **Non-compact Theorem 4.4 (`Π`-irreducibility)**: `replicaExchangeKernel` is
`jointTargetMeasure V ξ ε`-irreducible without assuming `IsCompact (implicitManifold ξ)`. -/
theorem isIrreducible_replicaExchangeKernel_of_drift
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hint : Integrable (fun q ↦ Real.exp (-V q)) (surfaceMeasure n m (implicitManifold ξ)))
    (hV : PotentialAssumptions V)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    {W_c : ↥(implicitManifold ξ) → ℝ} {γ_c b_c : ℝ}
    (hcold : ColdDriftSamplerAssumptions V ξ P_cold K W_c γ_c b_c)
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {γ b : ℝ}
    (hW_loc : ∀ R : ℝ, 0 ≤ R → ∃ M_W : ℝ, 0 ≤ M_W ∧ ∀ x ∈ closedBall 0 R, W x ≤ M_W)
    {η_ex C_ex : ℝ} (hη_ex : 1 ≤ η_ex) (hC_ex : 0 ≤ C_ex) (hγ_ex : η_ex * max γ_c γ < 1)
    (hW_ex : ∀ z ∈ manifoldInvolutiveTube ξ τ,
      W_c (manifoldExchangeMap ξ τ z).1 + W (manifoldExchangeMap ξ τ z).2 ≤
        η_ex * (W_c z.1 + W z.2) + C_ex)
    (hhot_drift : ∀ R_min : ℝ, 0 < R_min →
      ∃ R_s δ_s : ℝ, R_min ≤ R_s ∧ HotDriftSamplerAssumptions V ξ ε P_hot K W γ b R_s δ_s) :
    Kernel.IsIrreducible (jointTargetMeasure V ξ ε)
      (replicaExchangeKernel V ξ τ ε P_cold P_hot K) := by
  obtain ⟨_, _, _, hhot1⟩ := hhot_drift 1 zero_lt_one
  have := hcold.cold_isMarkov
  have := hhot1.hot_isMarkov
  have : IsMarkovKernel (replicaExchangeKernel V ξ τ ε P_cold P_hot K) :=
    isMarkovKernel_replicaExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac P_cold P_hot K
  exact (isHarrisRecurrent_replicaExchangeKernel_of_drift hξ hM hint hV hε hτ hreach hjac hcold
    hW_loc hη_ex hC_ex hγ_ex hW_ex hhot_drift).isIrreducible

/-- **Non-compact Theorem 4.4 (general-state-space aperiodicity)**: `replicaExchangeKernel`
satisfies `Kernel.IsAperiodicGeneral` without assuming `IsCompact (implicitManifold ξ)`. -/
theorem isAperiodicGeneral_replicaExchangeKernel_of_drift
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hint : Integrable (fun q ↦ Real.exp (-V q)) (surfaceMeasure n m (implicitManifold ξ)))
    (hV : PotentialAssumptions V)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    {W_c : ↥(implicitManifold ξ) → ℝ} {γ_c b_c : ℝ}
    (hcold : ColdDriftSamplerAssumptions V ξ P_cold K W_c γ_c b_c)
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {γ b : ℝ}
    (hW_loc : ∀ R : ℝ, 0 ≤ R → ∃ M_W : ℝ, 0 ≤ M_W ∧ ∀ x ∈ closedBall 0 R, W x ≤ M_W)
    {η_ex C_ex : ℝ} (hη_ex : 1 ≤ η_ex) (hC_ex : 0 ≤ C_ex) (hγ_ex : η_ex * max γ_c γ < 1)
    (hW_ex : ∀ z ∈ manifoldInvolutiveTube ξ τ,
      W_c (manifoldExchangeMap ξ τ z).1 + W (manifoldExchangeMap ξ τ z).2 ≤
        η_ex * (W_c z.1 + W z.2) + C_ex)
    (hhot_drift : ∀ R_min : ℝ, 0 < R_min →
      ∃ R_s δ_s : ℝ, R_min ≤ R_s ∧ HotDriftSamplerAssumptions V ξ ε P_hot K W γ b R_s δ_s) :
    (replicaExchangeKernel V ξ τ ε P_cold P_hot K).IsAperiodicGeneral := by
  obtain ⟨_, _, _, hhot1⟩ := hhot_drift 1 zero_lt_one
  have := hcold.cold_isMarkov
  have := hhot1.hot_isMarkov
  have : IsProbabilityMeasure (jointTargetMeasure V ξ ε) :=
    isProbabilityMeasure_jointTargetMeasure hξ hM hV hint hε
  let P := replicaExchangeKernel V ξ τ ε P_cold P_hot K
  let pi_joint := jointTargetMeasure V ξ ε
  have : IsMarkovKernel P :=
    isMarkovKernel_replicaExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac P_cold P_hot K
  rw [Kernel.isAperiodicGeneral_iff, Kernel.isPeriodic_iff]
  rintro ⟨d, hd, S, hS_meas, hS_ne, hS_disj, hS_step⟩
  have hpow_step : ∀ (n_step : ℕ) (i : Fin d), ∀ x ∈ S i,
      (P ^ n_step) x (S ⟨(i.1 + n_step) % d, Nat.mod_lt _ (by omega)⟩) = 1 := by
    intro n_step
    induction n_step with
    | zero =>
      intro i x hx
      have hmod : (⟨(i.1 + 0) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = i := by
        ext; simp [Nat.mod_eq_of_lt i.2]
      rw [pow_zero, Kernel.one_def, Kernel.id_apply, hmod, Measure.dirac_apply' _ (hS_meas i),
        indicator_of_mem hx, Pi.one_apply]
    | succ k ih =>
      intro i x hx
      have hidx : ⟨(i.1 + (k + 1)) % d, Nat.mod_lt _ (by omega)⟩ =
          (⟨((⟨(i.1 + k) % d, Nat.mod_lt _ (by omega)⟩ : Fin d).1 + 1) % d,
            Nat.mod_lt _ (by omega)⟩ : Fin d) := by
        ext; simp [Nat.add_assoc, Nat.mod_add_mod]
      let i_k : Fin d := ⟨(i.1 + k) % d, Nat.mod_lt _ (by omega)⟩
      let i_next : Fin d := ⟨(i.1 + (k + 1)) % d, Nat.mod_lt _ (by omega)⟩
      have hstep_ae : ∀ᵐ y ∂((P ^ k) x), P y (S i_next) = 1 := by
        have hcomp0 : (P ^ k) x (S i_k)ᶜ = 0 :=
          (prob_compl_eq_zero_iff (hS_meas i_k)).mpr (ih i x hx)
        filter_upwards [ae_iff.mpr hcomp0] with y hy
        dsimp only [i_next]; rw [hidx]; exact hS_step i_k y (by simpa [i_k] using hy)
      have hpow : (P ^ (k + 1) : Kernel _ _) = P ∘ₖ (P ^ k) := by
        rw [Nat.add_comm k 1, Kernel.pow_add, pow_one]
      rw [hpow, Kernel.comp_apply' _ _ _ (hS_meas i_next), lintegral_congr_ae hstep_ae,
        lintegral_const, one_mul, measure_univ]
  obtain ⟨z0, hz0⟩ := hS_ne ⟨0, by omega⟩
  have htv := replicaExchangeKernel_tvDist_tendsto_of_drift hξ hM hint hV hε hτ hreach hjac hcold
    hW_loc hη_ex hC_ex hγ_ex hW_ex hhot_drift z0
  have h_eq_one : ∀ i : Fin d, pi_joint (S i) = 1 := fun i ↦ by
    have hsub : Tendsto (fun m : ℕ ↦
        tvDist ((P ^ (m * d + i.1)) ∘ₘ Measure.dirac z0) pi_joint) atTop (𝓝 0) :=
      htv.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦
        hm.trans ((Nat.le_mul_of_pos_right m (by omega)).trans (Nat.le_add_right _ _))⟩)
    have hev : ∀ m : ℕ, ((P ^ (m * d + i.1)) ∘ₘ Measure.dirac z0).real (S i) = 1 := fun m ↦ by
      rw [Measure.dirac_bind (Kernel.measurable _)]
      have hmod : (⟨(0 + (m * d + i.1)) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = i := by
        ext; simp [Nat.mod_eq_of_lt i.2]
      have h1 := hpow_step (m * d + i.1) ⟨0, by omega⟩ z0 hz0
      rw [hmod] at h1; simp [Measure.real, h1]
    have hdiff : Tendsto (fun m : ℕ ↦ |1 - pi_joint.real (S i)|) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsub
        (fun _ ↦ abs_nonneg _) fun m ↦ ?_
      have hle := abs_measureReal_sub_le_tvDist
        (μ := (P ^ (m * d + i.1)) ∘ₘ Measure.dirac z0) (ν := pi_joint) (hS_meas i)
      rwa [hev m] at hle
    have hreal : pi_joint.real (S i) = 1 := by
      linarith [abs_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hdiff)]
    rw [← ENNReal.ofReal_one, ← hreal, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top pi_joint _)]
  have hsum : pi_joint (S ⟨0, by omega⟩ ∪ S ⟨1, by omega⟩) = 2 := by
    rw [measure_union (hS_disj (by simp [Fin.ext_iff])) (hS_meas _), h_eq_one _, h_eq_one _]
    norm_num
  have hle1 : pi_joint (S ⟨0, by omega⟩ ∪ S ⟨1, by omega⟩) ≤ 1 := prob_le_one
  rw [hsum] at hle1; norm_num at hle1

end NonCompactTheorem44

end Papers.arxiv_2604_22055
