module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Alekseev, "Spectral Structure of the
   Mixed Hessian of the Dispersionless Toda $τ$-Function", arXiv:2603.23424 (v2),
   https://arxiv.org/abs/2603.23424. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23424.StieltjesMeasureUnique

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Calculus.DSlope.Basic

/-!
# Parametric Holomorphic Integrals and Spectral Density Endpoint Factorization

Formalizes parametric holomorphicity of `dslope` and truncated Cauchy–Stieltjes integrals together
with the holomorphic endpoint factorization of the Raney density on $(0, \tau_s]$ and of the
squared-Raney spectral density `gpSpectralDensity` on $(0, \tau_s^2]$ (including the exact
right-endpoint value at $\tau_s^2 = \zeta_c^{-2}$), providing the analytic foundation for the
branch-point resonant expansion, cut continuation, and Sokhotski–Plemelj inversion in Sections
`\ref{sec:regime-2}` and `\ref{sec:univalence}` and Appendix `\ref{app:B1}` of
`arXiv:2603.23424v2`.

## Main declarations

* `Papers.«arxiv-2603.23424».analyticOnNhd_setIntegral_dslope_Ioo`
* `Papers.«arxiv-2603.23424».analyticOnNhd_setIntegral_stieltjes_Ioo`
* `Papers.«arxiv-2603.23424».exists_gpSpectralDensity_holomorphic_factor`

## Source correspondence

* Section `\ref{sec:regime-2}` (`sections/regime-ii.tex`), Section `\ref{sec:univalence}`
  (`sections/univalence.tex`), and Appendix `\ref{app:B1}` (`appendices/app-log-coefficient.tex`)
  of `arXiv:2603.23424v2`: `\label{thm:resonant-expansion}`, `\label{prop:B1-closed}`,
  `\label{prop:stieltjes}`, `\label{lem:interior-cut-ordinary}`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2603_23424

/-! ### 1. Parametric Holomorphic Integrals and Schwarz Reflection -/

section ParametricHolomorphic

private lemma analyticOnNhd_conj_refl {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsymm : ∀ z ∈ U, starRingEnd ℂ z ∈ U) (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) U := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hU
  have hdf : HasDerivAt f (deriv f (starRingEnd ℂ z)) (starRingEnd ℂ z) :=
    (hf (starRingEnd ℂ z) (hsymm z hz)).differentiableAt.hasDerivAt
  have hsl : Tendsto (fun t : ℂ ↦ t⁻¹ • (f (starRingEnd ℂ z + t) - f (starRingEnd ℂ z)))
      (𝓝[≠] 0) (𝓝 (deriv f (starRingEnd ℂ z))) :=
    hasDerivAt_iff_tendsto_slope_zero.mp hdf
  have hc_nhds : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (Complex.continuous_conj.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t ht ↦ mt (congrArg (starRingEnd ℂ)) (by simpa using ht)⟩
  have hcomp := (Complex.continuous_conj.tendsto _).comp (hsl.comp hc_nhds)
  have hd : HasDerivAt (fun w ↦ starRingEnd ℂ (f (starRingEnd ℂ w)))
      (starRingEnd ℂ (deriv f (starRingEnd ℂ z))) z := by
    refine hasDerivAt_iff_tendsto_slope_zero.mpr (hcomp.congr fun t ↦ ?_)
    dsimp only [Function.comp_apply, smul_eq_mul]
    rw [map_mul, map_inv₀, map_sub, Complex.conj_conj, map_add]
  exact hd.differentiableAt.differentiableWithinAt

private lemma analyticOnNhd_complex_log : AnalyticOnNhd ℂ Complex.log Complex.slitPlane :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz ↦
      (Complex.hasStrictDerivAt_log hz).hasDerivAt.differentiableAt.differentiableWithinAt)
    Complex.isOpen_slitPlane

private lemma analyticAt_cpow_of_slitPlane (c : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun w : ℂ ↦ w ^ c) z :=
  (DifferentiableOn.analyticOnNhd
    (fun _ hw ↦
      (Complex.hasStrictDerivAt_cpow_const hw).hasDerivAt.differentiableAt.differentiableWithinAt)
    Complex.isOpen_slitPlane) z hz

private lemma analyticOnNhd_setIntegral_Ioo {U : Set ℂ} (hU : IsOpen U) {a b : ℝ} (_hab : a ≤ b)
    {G : ℂ → ℝ → ℂ}
    (hG_ana : ∀ t ∈ Set.Ioo a b, AnalyticOnNhd ℂ (fun z ↦ G z t) U)
    (hG_cont : ContinuousOn (fun p : ℂ × ℝ ↦ G p.1 p.2) (U ×ˢ Set.Icc a b)) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ t in Set.Ioo a b, G z t) U := by
  refine DifferentiableOn.analyticOnNhd (fun z₀ hz₀ ↦ ?_) hU
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have hfin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let δ : ℝ := r / 3
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have h2δ_sub : Metric.closedBall z₀ (2 * δ) ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp [δ]; linarith)).trans hr_sub
  have hK_comp : IsCompact (Metric.closedBall z₀ (2 * δ) ×ˢ Set.Icc a b) :=
    (isCompact_closedBall z₀ (2 * δ)).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn
    (hG_cont.mono (Set.prod_mono_left h2δ_sub))
  let B : ℝ := max M 0 / δ
  let F' : ℂ → ℝ → ℂ := fun z t ↦ deriv (fun w ↦ G w t) z
  have hcont_slice : ∀ z ∈ U, ContinuousOn (fun t : ℝ ↦ G z t) (Set.Icc a b) := fun z hz ↦
    hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hz, ht⟩
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (G z) μ :=
    eventually_of_mem (hU.mem_nhds hz₀) fun z hz ↦
      ((hcont_slice z hz).mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hF_int : Integrable (G z₀) μ := by
    refine (integrable_const (max M 0)).mono'
      (((hcont_slice z₀ hz₀).mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
    exact (hM (z₀, t) ⟨Metric.mem_closedBall_self (by positivity),
      Set.Ioo_subset_Icc_self ht⟩).trans (le_max_left _ _)
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ := by
    let h_seq : ℕ → ℂ := fun n ↦ ((δ / (n + 2 : ℝ) : ℝ) : ℂ)
    have hh_ne : ∀ n : ℕ, h_seq n ≠ 0 := fun n ↦
      Complex.ofReal_ne_zero.mpr (div_ne_zero hδ_pos.ne' (by positivity))
    have hh_mem : ∀ n : ℕ, z₀ + h_seq n ∈ U := fun n ↦ h2δ_sub (by
      rw [Metric.mem_closedBall, dist_self_add_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have : δ / (n + 2 : ℝ) ≤ δ := div_le_self hδ_pos.le (by linarith)
      linarith)
    have hh_tend : Tendsto h_seq atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have h0 : Tendsto (fun n : ℕ ↦ δ / (n + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        exact ((Complex.continuous_ofReal.tendsto 0).comp h0).congr fun _ ↦ rfl,
        Eventually.of_forall hh_ne⟩
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n t ↦ (h_seq n)⁻¹ * (G (z₀ + h_seq n) t - G z₀ t))
      (fun n ↦ ?_) ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
    · have hc : ContinuousOn (fun t : ℝ ↦ (h_seq n)⁻¹ * (G (z₀ + h_seq n) t - G z₀ t))
          (Set.Ioo a b) :=
        (continuousOn_const.mul ((hcont_slice _ (hh_mem n)).sub
          (hcont_slice z₀ hz₀))).mono Set.Ioo_subset_Icc_self
      exact hc.aestronglyMeasurable measurableSet_Ioo
    · have hd := (hG_ana t ht z₀ hz₀).differentiableAt.hasDerivAt
      exact ((hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hh_tend).congr fun n ↦ by
        simp [Function.comp_apply, smul_eq_mul]
  have h_bound : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ δ, ‖F' z t‖ ≤ B := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht z hz ↦ ?_
    have hcl_sub : Metric.closedBall z δ ⊆ Metric.closedBall z₀ (2 * δ) := fun w hw ↦ by
      rw [Metric.mem_closedBall] at hw ⊢
      exact (dist_triangle w z z₀).trans (by linarith [Metric.mem_ball.mp hz])
    have hd_on : DifferentiableOn ℂ (fun w ↦ G w t) (Metric.closedBall z δ) :=
      (hG_ana t ht).differentiableOn.mono (hcl_sub.trans h2δ_sub)
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ_pos
      (hd_on.mono Metric.closure_ball_subset_closedBall).diffContOnCl fun w hw ↦
        (hM (w, t) ⟨hcl_sub (Metric.sphere_subset_closedBall hw),
          Set.Ioo_subset_Icc_self ht⟩).trans (le_max_left _ _)
  have h_diff : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ δ, HasDerivAt (fun w ↦ G w t) (F' z t) z :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht z hz ↦
      (hG_ana t ht z (h2δ_sub (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith)) hz))).differentiableAt.hasDerivAt
  obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ hδ_pos) hF_meas hF_int hF'_meas h_bound (integrable_const B) h_diff
  exact hd.differentiableAt.differentiableWithinAt

private lemma dslope_eq_segment_integral {Φ : ℂ → ℂ} {z₀ : ℂ} {R : ℝ}
    (hΦ : AnalyticOnNhd ℂ Φ (Metric.ball z₀ R)) {w z : ℂ}
    (hw : w ∈ Metric.ball z₀ R) (hz : z ∈ Metric.ball z₀ R) :
    dslope Φ w z = ∫ s in (0 : ℝ)..1, deriv Φ (w + (s : ℂ) * (z - w)) := by
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, w + (s : ℂ) * (z - w) ∈ Metric.ball z₀ R := fun s hs ↦ by
    have hconv := convex_ball z₀ R hw hz (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have heq : w + (s : ℂ) * (z - w) = (1 - s) • w + s • z := by
      rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rwa [heq]
  have hcont_d : ContinuousOn (fun s : ℝ ↦ deriv Φ (w + (s : ℂ) * (z - w))) (Set.Icc 0 1) :=
    (hΦ.deriv.continuousOn).comp
      (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
      hmem
  rcases eq_or_ne z w with rfl | hne
  · simp [dslope_same]
  · have hftc : ∫ s in (0 : ℝ)..1, deriv Φ (w + (s : ℂ) * (z - w)) * (z - w) = Φ z - Φ w := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ Φ (w + (t : ℂ) * (z - w)))
          (deriv Φ (w + (s : ℂ) * (z - w)) * (z - w)) s := fun s hs ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hγ : HasDerivAt (fun t : ℝ ↦ w + (t : ℂ) * (z - w)) (z - w) s := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (z - w)).const_add w
        exact (hΦ _ (hmem s hs)).differentiableAt.hasDerivAt.comp s hγ
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hcont_d.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one)
    rw [intervalIntegral.integral_mul_const] at hftc
    rw [dslope_of_ne _ hne, slope_def_field, ← hftc, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]

private lemma continuousOn_dslope_prod {W : Set ℂ} (hW : IsOpen W) {Φ : ℂ → ℂ}
    (hΦ : AnalyticOnNhd ℂ Φ W) :
    ContinuousOn (fun p : ℂ × ℂ ↦ dslope Φ p.1 p.2) (W ×ˢ W) := by
  intro ⟨w₀, z₀⟩ ⟨hw₀, hz₀⟩
  rcases eq_or_ne w₀ z₀ with rfl | hne
  · obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hW w₀ hw₀
    let δ : ℝ := R / 2
    have hδ_pos : 0 < δ := half_pos hR_pos
    have hcl_sub : Metric.closedBall w₀ δ ⊆ Metric.ball w₀ R :=
      Metric.closedBall_subset_ball (half_lt_self hR_pos)
    obtain ⟨M, hM⟩ := (isCompact_closedBall w₀ δ).exists_bound_of_continuousOn
      ((hΦ.deriv).continuousOn.mono (hcl_sub.trans hR_sub))
    have hcont_int : ContinuousAt
        (fun p : ℂ × ℂ ↦ ∫ s in (0 : ℝ)..1, deriv Φ (p.1 + (s : ℂ) * (p.2 - p.1))) (w₀, w₀) := by
      have hnhd : Metric.ball w₀ δ ×ˢ Metric.ball w₀ δ ∈ 𝓝 (w₀, w₀) :=
        (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
          ⟨Metric.mem_ball_self hδ_pos, Metric.mem_ball_self hδ_pos⟩
      have hseg : ∀ p : ℂ × ℂ, p ∈ Metric.ball w₀ δ ×ˢ Metric.ball w₀ δ →
          ∀ s ∈ Set.uIoc (0 : ℝ) 1, p.1 + (s : ℂ) * (p.2 - p.1) ∈ Metric.closedBall w₀ δ := by
        intro p hp s hs
        rw [Set.uIoc_of_le zero_le_one] at hs
        have hconv := convex_closedBall w₀ δ (Metric.ball_subset_closedBall hp.1)
          (Metric.ball_subset_closedBall hp.2) (sub_nonneg.mpr hs.2) hs.1.le (by ring)
        have heq : p.1 + (s : ℂ) * (p.2 - p.1) = (1 - s) • p.1 + s • p.2 := by
          rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
        rwa [heq]
      refine intervalIntegral.continuousAt_of_dominated_interval
        (bound := fun _ ↦ M)
        (eventually_of_mem hnhd fun p hp ↦ ?_)
        (eventually_of_mem hnhd fun p hp ↦ ae_of_all _ fun s hs ↦
          hM _ (hseg p hp s hs))
        intervalIntegrable_const (ae_of_all _ fun s hs ↦ ?_)
      · have hc : ContinuousOn (fun s : ℝ ↦ deriv Φ (p.1 + (s : ℂ) * (p.2 - p.1))) (Set.Icc 0 1) :=
          (hΦ.deriv.continuousOn).comp
            (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
            fun s hs ↦ hR_sub (hcl_sub (by
              have hconv := convex_closedBall w₀ δ (Metric.ball_subset_closedBall hp.1)
                (Metric.ball_subset_closedBall hp.2) (sub_nonneg.mpr hs.2) hs.1 (by ring)
              have heq : p.1 + (s : ℂ) * (p.2 - p.1) = (1 - s) • p.1 + s • p.2 := by
                rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
                ring
              rwa [heq]))
        rw [Set.uIoc_of_le zero_le_one]
        exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · rw [Set.uIoc_of_le zero_le_one] at hs
        have hpt : w₀ + (s : ℂ) * (w₀ - w₀) ∈ W := by simpa using hw₀
        have hg_cont : ContinuousAt (fun p : ℂ × ℂ ↦ p.1 + (s : ℂ) * (p.2 - p.1)) (w₀, w₀) :=
          continuousAt_fst.add (continuousAt_const.mul (continuousAt_snd.sub continuousAt_fst))
        exact ContinuousAt.comp (g := deriv Φ) (f := fun p : ℂ × ℂ ↦ p.1 + (s : ℂ) * (p.2 - p.1))
          (hΦ _ hpt).deriv.continuousAt hg_cont
    have hnhdR : Metric.ball w₀ R ×ˢ Metric.ball w₀ R ∈ 𝓝 (w₀, w₀) :=
      (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        ⟨Metric.mem_ball_self hR_pos, Metric.mem_ball_self hR_pos⟩
    have hev : (fun p : ℂ × ℂ ↦ dslope Φ p.1 p.2) =ᶠ[𝓝 (w₀, w₀)]
        fun p ↦ ∫ s in (0 : ℝ)..1, deriv Φ (p.1 + (s : ℂ) * (p.2 - p.1)) :=
      eventually_of_mem hnhdR fun p hp ↦ dslope_eq_segment_integral (hΦ.mono hR_sub) hp.1 hp.2
    exact (hcont_int.congr hev.symm).continuousWithinAt
  · have hopen_ne : IsOpen {p : ℂ × ℂ | p.1 ∈ W ∧ p.2 ∈ W ∧ p.2 ≠ p.1} :=
      (hW.preimage continuous_fst).inter ((hW.preimage continuous_snd).inter
        (isClosed_eq continuous_snd continuous_fst).isOpen_compl)
    have hcont_quot : ContinuousAt (fun p : ℂ × ℂ ↦ (Φ p.2 - Φ p.1) / (p.2 - p.1)) (w₀, z₀) :=
      (((hΦ z₀ hz₀).continuousAt.comp continuousAt_snd).sub
        ((hΦ w₀ hw₀).continuousAt.comp continuousAt_fst)).div
        (continuousAt_snd.sub continuousAt_fst) (sub_ne_zero.mpr hne.symm)
    have hev : (fun p : ℂ × ℂ ↦ dslope Φ p.1 p.2) =ᶠ[𝓝 (w₀, z₀)]
        fun p ↦ (Φ p.2 - Φ p.1) / (p.2 - p.1) :=
      eventually_of_mem (hopen_ne.mem_nhds ⟨hw₀, hz₀, hne.symm⟩) fun p hp ↦ by
        change dslope Φ p.1 p.2 = (Φ p.2 - Φ p.1) / (p.2 - p.1)
        rw [dslope_of_ne _ hp.2.2, slope_def_field]
    exact (hcont_quot.congr hev.symm).continuousWithinAt

/-- Parametric holomorphicity of the `dslope` integral `z ↦ ∫ t in Ioo a b, dslope Φ z t` on an
open neighborhood `W` of `[a, b]`. -/
theorem analyticOnNhd_setIntegral_dslope_Ioo {W : Set ℂ} (hW : IsOpen W) {a b : ℝ} (hab : a ≤ b)
    (hsub : ((↑) : ℝ → ℂ) '' Set.Icc a b ⊆ W) {Φ : ℂ → ℂ} (hΦ : AnalyticOnNhd ℂ Φ W) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ t in Set.Ioo a b, dslope Φ z (t : ℂ)) W := by
  have hcomm : (fun z ↦ ∫ t in Set.Ioo a b, dslope Φ z (t : ℂ)) =
      fun z ↦ ∫ t in Set.Ioo a b, dslope Φ (t : ℂ) z := by
    ext z; refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ TauCeti.dslope_comm Φ z (t : ℂ)
  rw [hcomm]
  refine analyticOnNhd_setIntegral_Ioo hW hab
    (fun t _ ↦ hΦ.dslope (t : ℂ))
    ((continuousOn_dslope_prod hW hΦ).comp
      ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.prodMk continuousOn_fst)
      fun p hp ↦ ⟨hsub ⟨p.2, hp.2, rfl⟩, hp.1⟩)

/-- Parametric holomorphicity of a truncated Cauchy–Stieltjes integral
`u ↦ ∫ t in Ioo a b, (f t : ℂ) / (1 - u * t)` away from the real segment `[a, b]`. -/
theorem analyticOnNhd_setIntegral_stieltjes_Ioo {U : Set ℂ} (hU : IsOpen U) {a b : ℝ}
    (hab : a ≤ b) {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioo a b))
    (hne : ∀ u ∈ U, ∀ t ∈ Set.Icc a b, 1 - u * (t : ℂ) ≠ 0) :
    AnalyticOnNhd ℂ (fun u ↦ ∫ t in Set.Ioo a b, (f t : ℂ) / (1 - u * (t : ℂ))) U := by
  refine DifferentiableOn.analyticOnNhd (fun u₀ hu₀ ↦ ?_) hU
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hcl_sub : Metric.closedBall u₀ δ ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  have hK : IsCompact (Metric.closedBall u₀ δ ×ˢ Set.Icc a b) :=
    (isCompact_closedBall u₀ δ).prod isCompact_Icc
  have hK_ne : (Metric.closedBall u₀ δ ×ˢ Set.Icc a b).Nonempty :=
    ⟨(u₀, a), Metric.mem_closedBall_self hδ_pos.le, left_mem_Icc.mpr hab⟩
  have hcont_den : ContinuousOn (fun p : ℂ × ℝ ↦ ‖1 - p.1 * (p.2 : ℂ)‖)
      (Metric.closedBall u₀ δ ×ˢ Set.Icc a b) :=
    (continuous_const.sub (continuous_fst.mul
      (Complex.continuous_ofReal.comp continuous_snd))).norm.continuousOn
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hK_ne hcont_den
  let m : ℝ := ‖1 - p₀.1 * (p₀.2 : ℂ)‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hne p₀.1 (hcl_sub hp₀.1) p₀.2 hp₀.2)
  let R_t : ℝ := max |a| |b|
  have hRt_nn : 0 ≤ R_t := le_trans (abs_nonneg a) (le_max_left _ _)
  let F : ℂ → ℝ → ℂ := fun u t ↦ (f t : ℂ) / (1 - u * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun u t ↦ (f t : ℂ) * (t : ℂ) / (1 - u * (t : ℂ)) ^ 2
  have hf_meas : AEStronglyMeasurable (fun t : ℝ ↦ (f t : ℂ)) μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hF_meas : ∀ᶠ u in 𝓝 u₀, AEStronglyMeasurable (F u) μ := by
    refine eventually_of_mem (hU.mem_nhds hu₀) fun u hu ↦ ?_
    have hc : ContinuousOn (fun t : ℝ ↦ (1 - u * (t : ℂ))⁻¹) (Set.Ioo a b) :=
      ((continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousOn.inv₀
        fun t ht ↦ hne u hu t ht).mono Set.Ioo_subset_Icc_self
    exact (hf_meas.mul (hc.aestronglyMeasurable measurableSet_Ioo)).congr
      (ae_of_all _ fun t ↦ div_eq_mul_inv _ _)
  have hF_int : Integrable (F u₀) μ := by
    have haesm : AEStronglyMeasurable (F u₀) μ := hF_meas.self_of_nhds
    refine (hf.norm.const_mul m⁻¹).mono' haesm ((ae_restrict_mem measurableSet_Ioo).mono
      fun t ht ↦ ?_)
    have hm_le : m ≤ ‖1 - u₀ * (t : ℂ)‖ :=
      isMinOn_iff.mp hmin (u₀, t) ⟨Metric.mem_closedBall_self hδ_pos.le, Set.Ioo_subset_Icc_self ht⟩
    rw [norm_div, Complex.norm_real, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hm_pos hm_le) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' u₀) μ := by
    have hc : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * ((1 - u₀ * (t : ℂ)) ^ 2)⁻¹) (Set.Ioo a b) :=
      (Complex.continuous_ofReal.continuousOn.mul
        (((continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).pow
          2).continuousOn.inv₀ fun t ht ↦ pow_ne_zero 2 (hne u₀ hu₀ t ht))).mono
        Set.Ioo_subset_Icc_self
    exact (hf_meas.mul (hc.aestronglyMeasurable measurableSet_Ioo)).congr
      (ae_of_all _ fun t ↦ by dsimp [F']; rw [div_eq_mul_inv, mul_assoc])
  have h_bound : ∀ᵐ t ∂μ, ∀ u ∈ Metric.ball u₀ δ, ‖F' u t‖ ≤ (R_t / m ^ 2) * ‖f t‖ := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht u hu ↦ ?_
    have hm_le : m ≤ ‖1 - u * (t : ℂ)‖ :=
      isMinOn_iff.mp hmin (u, t) ⟨Metric.ball_subset_closedBall hu, Set.Ioo_subset_Icc_self ht⟩
    have ht_le : |t| ≤ R_t := abs_le.mpr ⟨by
      have := le_max_left |a| |b|; linarith [le_abs_self (-a), abs_neg a, ht.1],
      (ht.2.le.trans (le_abs_self b)).trans (le_max_right _ _)⟩
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs (t), norm_pow]
    calc ‖f t‖ * |t| / ‖1 - u * (t : ℂ)‖ ^ 2
        ≤ ‖f t‖ * R_t / m ^ 2 := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left ht_le (norm_nonneg _)) (pow_pos hm_pos 2)
          (pow_le_pow_left₀ hm_pos.le hm_le 2)
      _ = (R_t / m ^ 2) * ‖f t‖ := by ring
  have h_diff : ∀ᵐ t ∂μ, ∀ u ∈ Metric.ball u₀ δ, HasDerivAt (fun w ↦ F w t) (F' u t) u := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht u hu ↦ ?_
    have hd_den : HasDerivAt (fun w : ℂ ↦ 1 - w * (t : ℂ)) (-(t : ℂ)) u := by
      simpa using ((hasDerivAt_id u).mul_const (t : ℂ)).const_sub 1
    have hden_ne : 1 - u * (t : ℂ) ≠ 0 :=
      hne u (hcl_sub (Metric.ball_subset_closedBall hu)) t (Set.Ioo_subset_Icc_self ht)
    exact ((hasDerivAt_const u (f t : ℂ)).div hd_den hden_ne).congr_deriv (by dsimp [F']; ring)
  obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds u₀ hδ_pos) hF_meas hF_int hF'_meas h_bound
    (hf.norm.const_mul (R_t / m ^ 2)) h_diff
  exact hd.differentiableAt.differentiableWithinAt

end ParametricHolomorphic

/-! ### 2. Entire Sinc-Square Function and Holomorphic Density Factorization -/

section HolomorphicDensityFactor

private noncomputable def sincSqCoeff (c : ℝ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * (c : ℂ) ^ (2 * k + 1) / (((2 * k + 1).factorial : ℕ) : ℂ)

private noncomputable def sincSq (c : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, sincSqCoeff c k * z ^ k

private lemma hasFPowerSeriesOnBall_sincSq (c : ℝ) :
    HasFPowerSeriesOnBall (sincSq c) (FormalMultilinearSeries.ofScalars ℂ (sincSqCoeff c)) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℂ (sincSqCoeff c)
  have hrad : p.radius = ⊤ := by
    refine eq_top_iff.mpr (ENNReal.le_of_forall_nnreal_lt fun r _ ↦ ?_)
    have hsum : Summable fun k : ℕ ↦ ‖sincSqCoeff c k‖ * (r : ℝ) ^ k := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        ((Real.summable_pow_div_factorial (|c| ^ 2 * (r : ℝ))).mul_left |c|)
      dsimp only [sincSqCoeff]
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      have hfac : (k.factorial : ℝ) ≤ ((2 * k + 1).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (by omega))
      calc |c| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) * (r : ℝ) ^ k
          ≤ |c| ^ (2 * k + 1) / (k.factorial : ℝ) * (r : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (by positivity)
                (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac)
              (pow_nonneg r.coe_nonneg k)
        _ = |c| * ((|c| ^ 2 * (r : ℝ)) ^ k / (k.factorial : ℝ)) := by
            rw [pow_succ |c| (2 * k), pow_mul |c| 2 k, mul_pow]; ring
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
    refine FormalMultilinearSeries.le_radius_of_bound p
      (1 + ∑ k ∈ Finset.range N, ‖sincSqCoeff c k‖ * (r : ℝ) ^ k) fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    by_cases hk : k < N
    · linarith [Finset.single_le_sum (f := fun j ↦ ‖sincSqCoeff c j‖ * (r : ℝ) ^ j)
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hk)]
    · linarith [(hN k (not_lt.mp hk)).le, Finset.sum_nonneg (s := Finset.range N)
        fun j _ ↦ mul_nonneg (norm_nonneg (sincSqCoeff c j)) (pow_nonneg r.coe_nonneg j)]
  refine ⟨hrad.ge, ENNReal.coe_lt_top, fun {z} _ ↦ ?_⟩
  rw [zero_add]
  have hz_mem : z ∈ Metric.eball (0 : ℂ) p.radius := by simp [hrad]
  have hs := (p.hasFPowerSeriesOnBall (by simp [hrad])).hasSum (y := z) (by simpa using hz_mem)
  rw [zero_add] at hs
  have heq : sincSq c z = p.sum z := tsum_congr fun k ↦ by
    simp [p, smul_eq_mul, mul_comm]
  rwa [heq]

private lemma analyticOnNhd_sincSq (c : ℝ) : AnalyticOnNhd ℂ (sincSq c) Set.univ := fun z _ ↦
  (hasFPowerSeriesOnBall_sincSq c).analyticAt_of_mem (by simp)

private lemma continuous_sincSq (c : ℝ) : Continuous (sincSq c) :=
  continuousOn_univ.mp (analyticOnNhd_sincSq c).continuousOn

private lemma sincSq_zero (c : ℝ) : sincSq c 0 = (c : ℂ) := by
  rw [sincSq, tsum_eq_single 0 fun k hk ↦ by simp [hk]]
  simp [sincSqCoeff]

private lemma deriv_sincSq_zero (c : ℝ) : deriv (sincSq c) 0 = -(c : ℂ) ^ 3 / 6 := by
  have hd := (hasFPowerSeriesOnBall_sincSq c).hasFPowerSeriesAt.deriv
  rw [hd, FormalMultilinearSeries.ofScalars_apply_eq]
  simp [sincSqCoeff]; ring

private lemma sincSq_sq_eq_sin_div (c : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    sincSq c ((θ : ℂ) ^ 2) = ((Real.sin (c * θ) / θ : ℝ) : ℂ) := by
  have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  have hsin := Complex.hasSum_sin ((c : ℂ) * (θ : ℂ))
  have hser : HasSum (fun k : ℕ ↦ sincSqCoeff c k * ((θ : ℂ) ^ 2) ^ k)
      (sincSq c ((θ : ℂ) ^ 2)) := by
    have hp := (hasFPowerSeriesOnBall_sincSq c).hasSum (y := (θ : ℂ) ^ 2) (by simp)
    rw [zero_add] at hp
    exact hp.congr_fun fun k ↦ by simp [smul_eq_mul, mul_comm]
  have hmul : HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k * ((c : ℂ) * (θ : ℂ)) ^ (2 * k + 1) /
      (((2 * k + 1).factorial : ℕ) : ℂ)) (sincSq c ((θ : ℂ) ^ 2) * (θ : ℂ)) :=
    (hser.mul_right (θ : ℂ)).congr_fun fun k ↦ by
      dsimp [sincSqCoeff]
      rw [← pow_mul (θ : ℂ) 2 k, mul_pow (c : ℂ) (θ : ℂ) (2 * k + 1),
        pow_succ (θ : ℂ) (2 * k)]
      ring
  have heq : sincSq c ((θ : ℂ) ^ 2) * (θ : ℂ) = (Real.sin (c * θ) : ℂ) := by
    have hsin' : Complex.sin ((c : ℂ) * (θ : ℂ)) = (Real.sin (c * θ) : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_sin]
    rw [← hsin']
    refine hmul.unique ?_
    refine hsin.congr_fun fun k ↦ ?_
    ring
  rw [Complex.ofReal_div, eq_div_iff hθC]
  exact heq

private noncomputable def raneyCurveTHolo (s : ℕ) (z : ℂ) : ℂ :=
  (sincSq s z) ^ s / (sincSq 1 z * (sincSq ((s - 1 : ℕ) : ℝ) z) ^ (s - 1))

private noncomputable def raneyCurveRHolo (s : ℕ) (z : ℂ) : ℂ :=
  sincSq s z / sincSq ((s - 1 : ℕ) : ℝ) z

private def raneyHoloDom (s : ℕ) : Set ℂ :=
  {z : ℂ | sincSq 1 z ≠ 0 ∧ sincSq ((s - 1 : ℕ) : ℝ) z ≠ 0}

private lemma isOpen_raneyHoloDom (s : ℕ) : IsOpen (raneyHoloDom s) :=
  (isOpen_ne.preimage (continuous_sincSq 1)).inter
    (isOpen_ne.preimage (continuous_sincSq ((s - 1 : ℕ) : ℝ)))

private lemma analyticOnNhd_raneyHoloDom {s : ℕ} :
    AnalyticOnNhd ℂ (raneyCurveTHolo s) (raneyHoloDom s) ∧
      AnalyticOnNhd ℂ (raneyCurveRHolo s) (raneyHoloDom s) := by
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact ((analyticOnNhd_sincSq s z trivial).pow s).div
      ((analyticOnNhd_sincSq 1 z trivial).mul
        ((analyticOnNhd_sincSq ((s - 1 : ℕ) : ℝ) z trivial).pow (s - 1)))
      (mul_ne_zero hz.1 (pow_ne_zero _ hz.2))
  · exact (analyticOnNhd_sincSq s z trivial).div
      (analyticOnNhd_sincSq ((s - 1 : ℕ) : ℝ) z trivial) hz.2

private lemma mem_raneyHoloDom_of_mem_Ico {s : ℕ} (hs : 2 ≤ s) {y : ℝ}
    (hy : y ∈ Set.Ico 0 ((Real.pi / s) ^ 2)) :
    (y : ℂ) ∈ raneyHoloDom s ∧
      raneyCurveTHolo s (y : ℂ) = (raneyCurveTExt s (Real.sqrt y) : ℂ) := by
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hsub1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
  · simp only [Complex.ofReal_zero, Real.sqrt_zero, raneyCurveTExt_zero]
    have h1 : sincSq 1 0 = 1 := by simp [sincSq_zero]
    have h2 : sincSq ((s - 1 : ℕ) : ℝ) 0 = (((s - 1 : ℕ) : ℝ) : ℂ) := sincSq_zero _
    have hs1_ne : (((s - 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    refine ⟨⟨by simp [h1], by simpa [h2] using hs1_ne⟩, ?_⟩
    rw [raneyCurveTHolo, sincSq_zero, h1, h2, one_mul, hsub1, tauS_eq]
    push_cast; rfl
  · let θ := Real.sqrt y
    have hθ_pos : 0 < θ := Real.sqrt_pos.mpr hy_pos
    have hθ_lt : θ < Real.pi / s := (Real.sqrt_lt' (div_pos Real.pi_pos hs0)).mpr hy.2
    have hθ_sq : (θ : ℂ) ^ 2 = (y : ℂ) := by
      exact_mod_cast Real.sq_sqrt hy_pos.le
    have hsin1 : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos
        (hθ_lt.trans (div_lt_self Real.pi_pos (Nat.one_lt_cast.mpr hs)))
    have hsin2 : 0 < Real.sin (((s - 1 : ℕ) : ℝ) * θ) := by
      have hm : ((s - 1 : ℕ) : ℝ) * θ = (s : ℝ) * θ - θ := by rw [hsub1]; ring
      have hst : (s : ℝ) * θ < Real.pi := (lt_div_iff₀' hs0).mp hθ_lt
      have h2θ : 2 * θ ≤ (s : ℝ) * θ :=
        mul_le_mul_of_nonneg_right (Nat.ofNat_le_cast.mpr hs) hθ_pos.le
      exact Real.sin_pos_of_pos_of_lt_pi (by rw [hm]; linarith) (by rw [hm]; linarith)
    have hsq1 : sincSq 1 (y : ℂ) = ((Real.sin θ / θ : ℝ) : ℂ) := by
      rw [← hθ_sq, sincSq_sq_eq_sin_div 1 hθ_pos.ne', one_mul]
    have hsq2 : sincSq ((s - 1 : ℕ) : ℝ) (y : ℂ) =
        ((Real.sin (((s - 1 : ℕ) : ℝ) * θ) / θ : ℝ) : ℂ) := by
      rw [← hθ_sq, sincSq_sq_eq_sin_div _ hθ_pos.ne']
    have hsqs : sincSq s (y : ℂ) = ((Real.sin ((s : ℝ) * θ) / θ : ℝ) : ℂ) := by
      rw [← hθ_sq, sincSq_sq_eq_sin_div _ hθ_pos.ne']
    refine ⟨⟨by rw [hsq1]; exact Complex.ofReal_ne_zero.mpr (div_pos hsin1 hθ_pos).ne',
      by rw [hsq2]; exact Complex.ofReal_ne_zero.mpr (div_pos hsin2 hθ_pos).ne'⟩, ?_⟩
    rw [raneyCurveTHolo, hsq1, hsq2, hsqs, raneyCurveTExt_eq_of_ne_zero s hθ_pos.ne',
      raneyCurveT_def]
    have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ_pos.ne'
    have hs_pow : (θ : ℂ) ^ s = (θ : ℂ) * (θ : ℂ) ^ (s - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    push_cast
    rw [div_pow, div_pow, hs_pow]
    field_simp [hθC, pow_ne_zero (s - 1) hθC,
      Complex.ofReal_ne_zero.mpr hsin1.ne', Complex.ofReal_ne_zero.mpr hsin2.ne']

private lemma hasDerivAt_sincSq_zero (c : ℝ) : HasDerivAt (sincSq c) (-(c : ℂ) ^ 3 / 6) 0 := by
  rw [← deriv_sincSq_zero c]
  exact (analyticOnNhd_sincSq c 0 trivial).differentiableAt.hasDerivAt

private lemma deriv_raneyCurveTHolo_zero {s : ℕ} (hs : 2 ≤ s) :
    deriv (raneyCurveTHolo s) 0 = -(tauS s : ℂ) * ((s - 1 : ℂ) * (s : ℂ)) / 2 := by
  let m : ℕ := s - 1
  have hm1 : 1 ≤ m := by omega
  have hsm : s = m + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ s)).symm
  let a : ℂ := (m : ℂ)
  have ha_ne : a ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_eq : (s : ℂ) = a + 1 := by dsimp [a]; rw [hsm, Nat.cast_add, Nat.cast_one]
  have hd_s : HasDerivAt (sincSq (s : ℝ)) (-(s : ℂ) ^ 3 / 6) 0 := by
    simpa using hasDerivAt_sincSq_zero (s : ℝ)
  have hd_1 : HasDerivAt (sincSq 1) (-(1 : ℂ) ^ 3 / 6) 0 := by
    simpa using hasDerivAt_sincSq_zero 1
  have hd_m : HasDerivAt (sincSq (m : ℝ)) (-a ^ 3 / 6) 0 := by
    simpa [a] using hasDerivAt_sincSq_zero (m : ℝ)
  have hz_s : sincSq (s : ℝ) 0 = (s : ℂ) := by simpa using sincSq_zero (s : ℝ)
  have hz_1 : sincSq 1 0 = 1 := by simp [sincSq_zero]
  have hz_m : sincSq (m : ℝ) 0 = a := by simp [sincSq_zero, a]
  have hd_num : HasDerivAt (fun x ↦ sincSq (s : ℝ) x ^ s)
      (((s : ℕ) : ℂ) * (s : ℂ) ^ (s - 1) * (-(s : ℂ) ^ 3 / 6)) 0 :=
    (hd_s.pow s).congr_deriv (by rw [hz_s])
  have hd_den : HasDerivAt (fun x ↦ sincSq 1 x * sincSq (m : ℝ) x ^ m)
      ((-(1 : ℂ) ^ 3 / 6) * a ^ m + 1 * (((m : ℕ) : ℂ) * a ^ (m - 1) * (-a ^ 3 / 6))) 0 := by
    have hm_pow : HasDerivAt (fun x ↦ sincSq (m : ℝ) x ^ m)
        (((m : ℕ) : ℂ) * a ^ (m - 1) * (-a ^ 3 / 6)) 0 :=
      (hd_m.pow m).congr_deriv (by rw [hz_m])
    exact (hd_1.mul hm_pow).congr_deriv (by rw [hz_1, hz_m])
  have hden0_ne : sincSq 1 0 * sincSq (m : ℝ) 0 ^ m ≠ 0 := by
    rw [hz_1, hz_m]; simp [ha_ne]
  have hd_full : HasDerivAt (raneyCurveTHolo s)
      ((((s : ℕ) : ℂ) * (s : ℂ) ^ (s - 1) * (-(s : ℂ) ^ 3 / 6) *
        (sincSq 1 0 * sincSq (m : ℝ) 0 ^ m) -
        sincSq (s : ℝ) 0 ^ s *
          ((-(1 : ℂ) ^ 3 / 6) * a ^ m + 1 * (((m : ℕ) : ℂ) * a ^ (m - 1) * (-a ^ 3 / 6)))) /
        (sincSq 1 0 * sincSq (m : ℝ) 0 ^ m) ^ 2) 0 := by
    change HasDerivAt (fun x ↦ sincSq (s : ℝ) x ^ s / (sincSq 1 x * sincSq (m : ℝ) x ^ m)) _ 0
    exact hd_num.div hd_den hden0_ne
  rw [hd_full.deriv, hz_s, hz_1, hz_m]
  have hs_pow : (s : ℂ) * (s : ℂ) ^ (s - 1) = (s : ℂ) ^ s := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have ha_pow : a * a ^ (m - 1) = a ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm1]
  have htau : (tauS s : ℂ) = (s : ℂ) ^ s / a ^ m := by
    rw [tauS_eq, show ((s : ℝ) - 1) = (m : ℝ) by dsimp [m]; rw [Nat.cast_sub (by omega)]; simp]
    push_cast; rfl
  rw [htau]
  have hnum1 : ((s : ℕ) : ℂ) * (s : ℂ) ^ (s - 1) * (-(s : ℂ) ^ 3 / 6) =
      -(s : ℂ) ^ s * (s : ℂ) ^ 3 / 6 := by
    calc ((s : ℕ) : ℂ) * (s : ℂ) ^ (s - 1) * (-(s : ℂ) ^ 3 / 6)
        = ((s : ℂ) * (s : ℂ) ^ (s - 1)) * (-(s : ℂ) ^ 3 / 6) := by ring
      _ = -(s : ℂ) ^ s * (s : ℂ) ^ 3 / 6 := by rw [hs_pow]; ring
  have hden1 : ((m : ℕ) : ℂ) * a ^ (m - 1) * (-a ^ 3 / 6) = -a ^ m * a ^ 3 / 6 := by
    calc ((m : ℕ) : ℂ) * a ^ (m - 1) * (-a ^ 3 / 6)
        = (a * a ^ (m - 1)) * (-a ^ 3 / 6) := by dsimp [a]
      _ = -a ^ m * a ^ 3 / 6 := by rw [ha_pow]; ring
  rw [hnum1, hden1]
  field_simp [ha_ne, pow_ne_zero m ha_ne]
  rw [hs_eq]; ring

private lemma deriv_raneyCurveTHolo_ne_zero {s : ℕ} (hs : 2 ≤ s) {y : ℝ}
    (hy : y ∈ Set.Ico 0 ((Real.pi / s) ^ 2)) :
    deriv (raneyCurveTHolo s) (y : ℂ) ≠ 0 := by
  rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
  · rw [Complex.ofReal_zero, deriv_raneyCurveTHolo_zero hs]
    have htau : (tauS s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (tauS_pos hs).ne'
    have hs1 : ((s : ℂ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
      exact_mod_cast (by linarith : (s : ℝ) - 1 ≠ 0)
    have hs0 : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr htau) (mul_ne_zero hs1 hs0)) two_ne_zero
  · have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    let θ := Real.sqrt y
    have hθ : θ ∈ Set.Ioo 0 (Real.pi / s) :=
      ⟨Real.sqrt_pos.mpr hy_pos, (Real.sqrt_lt' (div_pos Real.pi_pos hs0)).mpr hy.2⟩
    have hθ_sq : (θ : ℂ) ^ 2 = (y : ℂ) := by exact_mod_cast Real.sq_sqrt hy_pos.le
    have hdom := (mem_raneyHoloDom_of_mem_Ico hs hy).1
    have hd_holo : HasDerivAt (fun t : ℝ ↦ raneyCurveTHolo s ((t : ℂ) ^ 2))
        (deriv (raneyCurveTHolo s) (y : ℂ) * (2 * (θ : ℂ))) θ := by
      have hsq_d : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (θ : ℂ)) θ := by
        have hpow_r : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * θ) θ := by
          simpa using hasDerivAt_pow 2 θ
        exact ((hpow_r.ofReal_comp).congr_deriv (by push_cast; rfl)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by push_cast; rfl)
      have hf_d : HasDerivAt (raneyCurveTHolo s) (deriv (raneyCurveTHolo s) (y : ℂ))
          ((θ : ℂ) ^ 2) := by
        rw [hθ_sq]
        exact (analyticOnNhd_raneyHoloDom.1 (y : ℂ) hdom).differentiableAt.hasDerivAt
      exact hf_d.comp θ hsq_d
    have hev : (fun t : ℝ ↦ raneyCurveTHolo s ((t : ℂ) ^ 2)) =ᶠ[𝓝 θ]
        fun t : ℝ ↦ (raneyCurveT s t : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
      have ht_ico : t ^ 2 ∈ Set.Ico 0 ((Real.pi / s) ^ 2) :=
        ⟨sq_nonneg t, pow_lt_pow_left₀ ht.2 ht.1.le (by norm_num)⟩
      have hval := (mem_raneyHoloDom_of_mem_Ico hs ht_ico).2
      rw [Real.sqrt_sq ht.1.le, raneyCurveTExt_eq_of_ne_zero s ht.1.ne'] at hval
      exact_mod_cast hval
    have hd_real : HasDerivAt (fun t : ℝ ↦ (raneyCurveT s t : ℂ))
        ((deriv (raneyCurveT s) θ : ℝ) : ℂ) θ := by
      have hdiff_c : DifferentiableAt ℝ (fun t : ℝ ↦ (raneyCurveT s t : ℂ)) θ :=
        (hd_holo.congr_of_eventuallyEq hev.symm).differentiableAt
      have hre : (fun t : ℝ ↦ ((fun u ↦ (raneyCurveT s u : ℂ)) t).re) = raneyCurveT s := by
        ext t; simp
      have hdiff_r : DifferentiableAt ℝ (raneyCurveT s) θ := by
        rw [← hre]; exact Complex.reCLM.differentiableAt.comp θ hdiff_c
      exact hdiff_r.hasDerivAt.ofReal_comp
    have heq_d := (hd_holo.congr_of_eventuallyEq hev.symm).unique hd_real
    intro h0
    rw [h0, zero_mul] at heq_d
    exact (deriv_raneyCurveT_neg hs hθ).ne (Complex.ofReal_eq_zero.mp heq_d.symm)

private lemma exists_biholomorphic_nbhd_of_compact {D K : Set ℂ} (hD : IsOpen D)
    (hK : IsCompact K) (hKD : K ⊆ D) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D)
    (hinj : Set.InjOn f K) (hderiv : ∀ z ∈ K, deriv f z ≠ 0) :
    ∃ V U : Set ℂ, IsOpen V ∧ IsOpen U ∧ K ⊆ V ∧ V ⊆ D ∧ Set.BijOn f V U ∧
      AnalyticOnNhd ℂ (Function.invFunOn f V) U := by
  have hloc : ∀ z (hz : z ∈ K), ∃ Θ : OpenPartialHomeomorph ℂ ℂ, ⇑Θ = f ∧ z ∈ Θ.source ∧
      Θ.source ⊆ D ∧ AnalyticOnNhd ℂ f Θ.source ∧ AnalyticOnNhd ℂ Θ.symm Θ.target := by
    intro z hz
    let u : ℂˣ := Units.mk0 (deriv f z) (hderiv z hz)
    let L : ℂ ≃L[ℂ] ℂ := u • ContinuousLinearEquiv.refl ℂ ℂ
    have hL : fderiv ℂ f z = (L : ℂ →L[ℂ] ℂ) := by
      apply ContinuousLinearMap.ext; intro w
      rw [(hf z (hKD hz)).differentiableAt.hasDerivAt.hasFDerivAt.fderiv]
      simp [L, u, mul_comm]
    exact (hf z (hKD hz)).exists_openPartialHomeomorph hL (hD.mem_nhds (hKD hz))
  choose Θ hΘ_coe hΘ_mem hΘ_sub _ hΘ_symm using hloc
  let D₀ : Set ℂ := ⋃ (z : ℂ) (hz : z ∈ K), (Θ z hz).source
  have hD₀_open : IsOpen D₀ := isOpen_iUnion fun z ↦ isOpen_iUnion fun hz ↦ (Θ z hz).open_source
  have hKD₀ : K ⊆ D₀ := fun z hz ↦ Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hz, hΘ_mem z hz⟩⟩
  have hD₀D : D₀ ⊆ D := Set.iUnion₂_subset fun z hz ↦ hΘ_sub z hz
  have hex_n : ∃ n : ℕ, Set.InjOn f ((Metric.thickening (1 / (n + 1 : ℝ)) K) ∩ D₀) := by
    by_contra hnot
    push Not at hnot
    have hex_pair : ∀ n : ℕ, ∃ w₁ w₂ z₁ z₂ : ℂ,
        w₁ ∈ D₀ ∧ w₂ ∈ D₀ ∧ z₁ ∈ K ∧ z₂ ∈ K ∧
        dist w₁ z₁ < 1 / (n + 1 : ℝ) ∧ dist w₂ z₂ < 1 / (n + 1 : ℝ) ∧
        w₁ ≠ w₂ ∧ f w₁ = f w₂ := by
      intro n
      have hn := hnot n
      dsimp only [Set.InjOn] at hn
      push Not at hn
      obtain ⟨w₁, ⟨hw₁_th, hw₁_D⟩, w₂, ⟨hw₂_th, hw₂_D⟩, hfw, hw_ne⟩ := hn
      obtain ⟨z₁, hz₁, hdw₁⟩ := Metric.mem_thickening_iff.mp hw₁_th
      obtain ⟨z₂, hz₂, hdw₂⟩ := Metric.mem_thickening_iff.mp hw₂_th
      exact ⟨w₁, w₂, z₁, z₂, hw₁_D, hw₂_D, hz₁, hz₂, hdw₁, hdw₂, hw_ne, hfw⟩
    choose w₁ w₂ z₁ z₂ _ _ hz₁ hz₂ hdw₁ hdw₂ hw_ne hfw using hex_pair
    obtain ⟨⟨z₁₀, z₂₀⟩, ⟨hz₁₀, hz₂₀⟩, φ, hφ_mono, hφ_lim⟩ :=
      (hK.prod hK).isSeqCompact (x := fun n ↦ (z₁ n, z₂ n)) fun n ↦ ⟨hz₁ n, hz₂ n⟩
    rw [Prod.tendsto_iff] at hφ_lim
    have h1_zero : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).comp
        hφ_mono.tendsto_atTop
    have hw₁_lim : Tendsto (w₁ ∘ φ) atTop (𝓝 z₁₀) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hφ_lim.1 (ε / 2) (half_pos hε),
        h1_zero.eventually (gt_mem_nhds (half_pos hε))] with k hk1 hk2
      dsimp only [Function.comp_apply] at hk1 ⊢
      exact (dist_triangle (w₁ (φ k)) (z₁ (φ k)) z₁₀).trans_lt (by linarith [hdw₁ (φ k)])
    have hw₂_lim : Tendsto (w₂ ∘ φ) atTop (𝓝 z₂₀) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hφ_lim.2 (ε / 2) (half_pos hε),
        h1_zero.eventually (gt_mem_nhds (half_pos hε))] with k hk1 hk2
      dsimp only [Function.comp_apply] at hk1 ⊢
      exact (dist_triangle (w₂ (φ k)) (z₂ (φ k)) z₂₀).trans_lt (by linarith [hdw₂ (φ k)])
    have hfz_eq : f z₁₀ = f z₂₀ := by
      have hl1 := ((hf z₁₀ (hKD hz₁₀)).continuousAt.tendsto).comp hw₁_lim
      have hl2 := ((hf z₂₀ (hKD hz₂₀)).continuousAt.tendsto).comp hw₂_lim
      exact tendsto_nhds_unique hl1 (hl2.congr fun k ↦ (hfw (φ k)).symm)
    have hz_eq : z₁₀ = z₂₀ := hinj hz₁₀ hz₂₀ hfz_eq
    subst hz_eq
    have hsrc : (Θ z₁₀ hz₁₀).source ∈ 𝓝 z₁₀ :=
      (Θ z₁₀ hz₁₀).open_source.mem_nhds (hΘ_mem z₁₀ hz₁₀)
    obtain ⟨k, hk1, hk2⟩ := ((hw₁_lim.eventually hsrc).and (hw₂_lim.eventually hsrc)).exists
    have hinj_Θ := (Θ z₁₀ hz₁₀).injOn hk1 hk2 (by rw [hΘ_coe z₁₀ hz₁₀]; exact hfw (φ k))
    exact hw_ne (φ k) hinj_Θ
  obtain ⟨n, hinj_V⟩ := hex_n
  have hpos_n : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
  let V : Set ℂ := Metric.thickening (1 / (n + 1 : ℝ)) K ∩ D₀
  have hV_open : IsOpen V := Metric.isOpen_thickening.inter hD₀_open
  have hKV : K ⊆ V := fun z hz ↦ ⟨Metric.self_subset_thickening hpos_n K hz, hKD₀ hz⟩
  let U : Set ℂ := f '' V
  have hbij : Set.BijOn f V U := hinj_V.bijOn_image
  have hloc_inv : ∀ y ∈ U, ∃ W : Set ℂ, IsOpen W ∧ y ∈ W ∧ W ⊆ U ∧
      ∃ (x : ℂ) (hxK : x ∈ K),
        W ⊆ (Θ x hxK).target ∧ Set.EqOn (Function.invFunOn f V) (Θ x hxK).symm W := by
    rintro y ⟨z, hzV, rfl⟩
    obtain ⟨x, hxK, hzx⟩ := Set.mem_iUnion₂.mp hzV.2
    let V_x : Set ℂ := V ∩ (Θ x hxK).source
    have hVx_open : IsOpen V_x := hV_open.inter (Θ x hxK).open_source
    have hVx_sub : V_x ⊆ (Θ x hxK).source := Set.inter_subset_right
    let W : Set ℂ := (Θ x hxK) '' V_x
    have hW_open : IsOpen W := (Θ x hxK).isOpen_image_of_subset_source hVx_open hVx_sub
    have hW_eq : W = f '' V_x := by dsimp only [W]; rw [hΘ_coe x hxK]
    refine ⟨W, hW_open, ?_, ?_, x, hxK, ?_, ?_⟩
    · rw [hW_eq]; exact ⟨z, ⟨hzV, hzx⟩, rfl⟩
    · rw [hW_eq]; exact Set.image_mono Set.inter_subset_left
    · exact ((Θ x hxK).mapsTo.mono hVx_sub Subset.rfl).image_subset
    · intro w hw
      rw [hW_eq] at hw
      obtain ⟨z', ⟨hz'V, hz'x⟩, rfl⟩ := hw
      have h1 : Function.invFunOn f V (f z') = z' := hinj_V.leftInvOn_invFunOn hz'V
      have h2 : (Θ x hxK).symm (f z') = z' := by
        rw [← hΘ_coe x hxK]; exact (Θ x hxK).left_inv hz'x
      rw [h1, h2]
  have hU_open : IsOpen U := isOpen_iff_forall_mem_open.mpr fun y hy ↦ by
    obtain ⟨W, hW_open, hyW, hWU, _⟩ := hloc_inv y hy
    exact ⟨W, hWU, hW_open, hyW⟩
  refine ⟨V, U, hV_open, hU_open, hKV, Set.inter_subset_right.trans hD₀D, hbij, fun y hy ↦ ?_⟩
  obtain ⟨W, hW_open, hyW, _, x, hxK, hW_tgt, heq_on⟩ := hloc_inv y hy
  exact (hΘ_symm x hxK y (hW_tgt hyW)).congr
    (EventuallyEq.symm (eventually_of_mem (hW_open.mem_nhds hyW) heq_on))

private lemma exists_raneyDensity_holomorphic_factor {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p)
    {c : ℝ} (hc : c ∈ Set.Ioo 0 (tauS s)) :
    ∃ (U : Set ℂ) (Φ : ℂ → ℂ),
      IsOpen U ∧ ((↑) : ℝ → ℂ) '' Set.Icc c (tauS s) ⊆ U ∧
      (∀ w ∈ U, 0 < w.re) ∧
      AnalyticOnNhd ℂ Φ U ∧
      (Φ (tauS s : ℂ)) ^ 2 = ((4 * gpAsympConst s p / (Real.pi * tauS s ^ 3) : ℝ) : ℂ) ∧
      ∀ x ∈ Set.Ioo c (tauS s),
        (raneyDensity s p x : ℂ) = (Real.sqrt (tauS s - x) : ℂ) * Φ (x : ℂ) := by
  let b_c : ℝ := (raneyTheta s c) ^ 2
  have hθ_c : raneyTheta s c ∈ Set.Ioo 0 (Real.pi / s) := raneyTheta_mem_Ioo hs hc
  have hbc_lt : b_c < (Real.pi / s) ^ 2 := pow_lt_pow_left₀ hθ_c.2 hθ_c.1.le (by norm_num)
  let I_y : Set ℝ := Set.Icc 0 b_c
  let K : Set ℂ := ((↑) : ℝ → ℂ) '' I_y
  have hK_comp : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hI_sub : I_y ⊆ Set.Ico 0 ((Real.pi / s) ^ 2) :=
    fun y hy ↦ ⟨hy.1, hy.2.trans_lt hbc_lt⟩
  have hKD : K ⊆ raneyHoloDom s := by
    rintro _ ⟨y, hy, rfl⟩; exact (mem_raneyHoloDom_of_mem_Ico hs (hI_sub hy)).1
  have hinj_K : Set.InjOn (raneyCurveTHolo s) K := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ heq
    rw [(mem_raneyHoloDom_of_mem_Ico hs (hI_sub hy₁)).2,
      (mem_raneyHoloDom_of_mem_Ico hs (hI_sub hy₂)).2] at heq
    have hre := Complex.ofReal_injective heq
    have hs1 : Real.sqrt y₁ ∈ Set.Icc 0 (Real.pi / s) :=
      ⟨Real.sqrt_nonneg _, ((Real.sqrt_le_sqrt hy₁.2).trans_eq
        (Real.sqrt_sq hθ_c.1.le)).trans hθ_c.2.le⟩
    have hs2 : Real.sqrt y₂ ∈ Set.Icc 0 (Real.pi / s) :=
      ⟨Real.sqrt_nonneg _, ((Real.sqrt_le_sqrt hy₂.2).trans_eq
        (Real.sqrt_sq hθ_c.1.le)).trans hθ_c.2.le⟩
    have hsq_eq := (strictAntiOn_raneyCurveTExt hs).injOn hs1 hs2 hre
    have : (Real.sqrt y₁) ^ 2 = (Real.sqrt y₂) ^ 2 := congrArg (· ^ 2) hsq_eq
    rw [Real.sq_sqrt hy₁.1, Real.sq_sqrt hy₂.1] at this
    exact congrArg _ this
  have hderiv_K : ∀ z ∈ K, deriv (raneyCurveTHolo s) z ≠ 0 := by
    rintro _ ⟨y, hy, rfl⟩; exact deriv_raneyCurveTHolo_ne_zero hs (hI_sub hy)
  obtain ⟨V, U₀, hV_open, hU₀_open, hKV, hVD, hbij, hZ_ana⟩ :=
    exists_biholomorphic_nbhd_of_compact (isOpen_raneyHoloDom s) hK_comp hKD
      analyticOnNhd_raneyHoloDom.1 hinj_K hderiv_K
  let Z : ℂ → ℂ := Function.invFunOn (raneyCurveTHolo s) V
  have hZ_maps : Set.MapsTo Z U₀ V := fun w hw ↦
    Function.invFunOn_mem (hbij.surjOn hw)
  have hfZ : ∀ w ∈ U₀, raneyCurveTHolo s (Z w) = w := fun w hw ↦
    Function.invFunOn_eq (hbij.surjOn hw)
  have hZ_real : ∀ x ∈ Set.Icc c (tauS s),
      (x : ℂ) ∈ U₀ ∧ Z (x : ℂ) = ((raneyTheta s x ^ 2 : ℝ) : ℂ) := by
    intro x hx
    have hx_sub : x ∈ Set.Icc 0 (tauS s) := ⟨hc.1.le.trans hx.1, hx.2⟩
    let y := (raneyTheta s x) ^ 2
    have hθ_le : raneyTheta s x ≤ raneyTheta s c :=
      (strictAntiOn_raneyTheta hs).antitoneOn ⟨hc.1.le, hc.2.le⟩ hx_sub hx.1
    have hθ_nn : 0 ≤ raneyTheta s x := (raneyTheta_mem_Icc hs hx_sub).1
    have hy_mem : y ∈ I_y := ⟨sq_nonneg _, pow_le_pow_left₀ hθ_nn hθ_le 2⟩
    have hyV : (y : ℂ) ∈ V := hKV ⟨y, hy_mem, rfl⟩
    have hfy : raneyCurveTHolo s (y : ℂ) = (x : ℂ) := by
      rw [(mem_raneyHoloDom_of_mem_Ico hs (hI_sub hy_mem)).2,
        Real.sqrt_sq hθ_nn, raneyCurveTExt_raneyTheta hs hx_sub]
    refine ⟨hbij.mapsTo hyV |> fun h ↦ by rwa [hfy] at h, ?_⟩
    rw [← hfy]; exact hbij.injOn.leftInvOn_invFunOn hyV
  have hτ_mem : (tauS s : ℂ) ∈ U₀ := (hZ_real (tauS s) ⟨hc.2.le, le_rfl⟩).1
  have hZ_tau : Z (tauS s : ℂ) = 0 := by
    have h0 : raneyTheta s (tauS s) = 0 := by
      have := raneyTheta_raneyCurveTExt hs
        (⟨le_rfl, div_nonneg Real.pi_pos.le (Nat.cast_nonneg s)⟩ : 0 ∈ Set.Icc 0 (Real.pi / s))
      rwa [raneyCurveTExt_zero] at this
    simpa [h0] using (hZ_real (tauS s) ⟨hc.2.le, le_rfl⟩).2
  let Q : ℂ → ℂ := fun w ↦ -dslope Z (tauS s : ℂ) w
  have hQ_ana : AnalyticOnNhd ℂ Q U₀ := (hZ_ana.dslope (tauS s : ℂ)).neg
  have hZ_fact : ∀ w : ℂ, ((tauS s : ℂ) - w) * Q w = Z w := fun w ↦ by
    dsimp [Q]
    have := sub_smul_dslope_of_zero hZ_tau w
    rw [smul_eq_mul] at this
    linear_combination this
  have htau_pos := tauS_pos hs
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hs)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  let κ : ℝ := tauS s * ((s : ℝ) - 1) * s / 2
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hQ_tau : Q (tauS s : ℂ) = ((κ⁻¹ : ℝ) : ℂ) := by
    have hd_comp : HasDerivAt (fun w ↦ raneyCurveTHolo s (Z w))
        (deriv (raneyCurveTHolo s) 0 * deriv Z (tauS s : ℂ)) (tauS s : ℂ) := by
      have hZd := (hZ_ana (tauS s : ℂ) hτ_mem).differentiableAt.hasDerivAt
      have hfd : HasDerivAt (raneyCurveTHolo s) (deriv (raneyCurveTHolo s) 0)
          (Z (tauS s : ℂ)) := by
        rw [hZ_tau]
        exact (analyticOnNhd_raneyHoloDom.1 0
          (mem_raneyHoloDom_of_mem_Ico hs ⟨le_rfl, by positivity⟩).1).differentiableAt.hasDerivAt
      exact hfd.comp (tauS s : ℂ) hZd
    have hev_id : (fun w ↦ raneyCurveTHolo s (Z w)) =ᶠ[𝓝 (tauS s : ℂ)] id :=
      eventually_of_mem (hU₀_open.mem_nhds hτ_mem) hfZ
    have hprod_one : deriv (raneyCurveTHolo s) 0 * deriv Z (tauS s : ℂ) = 1 :=
      hd_comp.unique ((hasDerivAt_id (tauS s : ℂ)).congr_of_eventuallyEq hev_id)
    rw [deriv_raneyCurveTHolo_zero hs] at hprod_one
    have hκ_eq : -(tauS s : ℂ) * ((s - 1 : ℂ) * (s : ℂ)) / 2 = -(κ : ℂ) := by
      dsimp [κ]; push_cast; ring
    rw [hκ_eq] at hprod_one
    have hdZ : deriv Z (tauS s : ℂ) = -((κ⁻¹ : ℝ) : ℂ) := by
      have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ_pos.ne'
      apply mul_left_cancel₀ (neg_ne_zero.mpr hκC)
      rw [hprod_one, neg_mul_neg]
      exact_mod_cast (mul_inv_cancel₀ hκ_pos.ne').symm
    dsimp [Q]
    rw [dslope_same, hdZ, neg_neg]
  have hQ_re_pos : ∀ x ∈ Set.Icc c (tauS s), 0 < (Q (x : ℂ)).re := by
    intro x hx
    rcases lt_or_eq_of_le hx.2 with hlt | rfl
    · have hne : (x : ℂ) ≠ (tauS s : ℂ) := Complex.ofReal_inj.not.mpr hlt.ne
      have hθ_pos : 0 < raneyTheta s x :=
        (raneyTheta_mem_Ioo hs ⟨hc.1.trans_le hx.1, hlt⟩).1
      have hQx : Q (x : ℂ) = (((raneyTheta s x ^ 2 / (tauS s - x) : ℝ)) : ℂ) := by
        dsimp [Q]
        rw [dslope_of_ne _ hne, slope_def_field, (hZ_real x hx).2, hZ_tau, sub_zero]
        push_cast
        have hsub_ne : (tauS s : ℂ) - (x : ℂ) ≠ 0 := sub_ne_zero.mpr hne.symm
        field_simp [hsub_ne, sub_ne_zero.mpr hne]
        ring
      rw [hQx, Complex.ofReal_re]
      exact div_pos (sq_pos_of_pos hθ_pos) (sub_pos.mpr hlt)
    · rw [hQ_tau, Complex.ofReal_re]
      exact inv_pos.mpr hκ_pos
  let U : Set ℂ := {w ∈ U₀ | 0 < w.re ∧ 0 < (Q w).re}
  have hU_open : IsOpen U := by
    refine isOpen_iff_forall_mem_open.mpr fun w ⟨hw0, hw_re, hQ_re⟩ ↦ ?_
    have h1 : {z : ℂ | 0 < z.re} ∈ 𝓝 w :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw_re
    have h2 : {z : ℂ | 0 < (Q z).re} ∈ 𝓝 w :=
      (Complex.continuous_re.continuousAt.comp (hQ_ana w hw0).continuousAt).eventually
        ((isOpen_lt continuous_const continuous_id).mem_nhds hQ_re)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (hU₀_open.mem_nhds hw0) (Filter.inter_mem h1 h2))
    exact ⟨Metric.ball w r, fun z hz ↦ ⟨(hr_sub hz).1, (hr_sub hz).2.1, (hr_sub hz).2.2⟩,
      Metric.isOpen_ball, Metric.mem_ball_self hr_pos⟩
  have hsub_U : ((↑) : ℝ → ℂ) '' Set.Icc c (tauS s) ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(hZ_real x hx).1, by simpa using hc.1.trans_le hx.1, hQ_re_pos x hx⟩
  let Φ : ℂ → ℂ := fun w ↦
    (1 / ((Real.pi : ℂ) * w)) * (raneyCurveRHolo s (Z w)) ^ p *
      ((Q w) ^ (1 / 2 : ℂ) * sincSq p (Z w))
  have hΦ_ana : AnalyticOnNhd ℂ Φ U := fun w ⟨hw0, hw_re, hQ_re⟩ ↦ by
    have hw_ne : (Real.pi : ℂ) * w ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        (fun h0 ↦ hw_re.ne' (by simp [h0]))
    have hZw_dom : Z w ∈ raneyHoloDom s := hVD (hZ_maps hw0)
    have hQ_slit : Q w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hQ_re)
    exact ((analyticAt_const.div (analyticAt_const.mul analyticAt_id) hw_ne).mul
      (((analyticOnNhd_raneyHoloDom.2 (Z w) hZw_dom).comp (hZ_ana w hw0)).pow p)).mul
      (((analyticAt_cpow_of_slitPlane (1 / 2 : ℂ) hQ_slit).comp (hQ_ana w hw0)).mul
        ((analyticOnNhd_sincSq p (Z w) trivial).comp (hZ_ana w hw0)))
  have hΦ_tau_sq :
      (Φ (tauS s : ℂ)) ^ 2 = ((4 * gpAsympConst s p / (Real.pi * tauS s ^ 3) : ℝ) : ℂ) := by
    have hsub1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hR0 : raneyCurveRHolo s 0 = (((s : ℝ) / ((s : ℝ) - 1) : ℝ) : ℂ) := by
      rw [raneyCurveRHolo, sincSq_zero, sincSq_zero, hsub1]; push_cast; rfl
    have hQ_half : (Q (tauS s : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt κ⁻¹ : ℂ) := by
      rw [hQ_tau, Real.sqrt_eq_rpow, Complex.ofReal_cpow (inv_nonneg.mpr hκ_pos.le)]
      push_cast; rfl
    have hΦ_tau : Φ (tauS s : ℂ) =
        (((1 / (Real.pi * tauS s)) * ((s : ℝ) / ((s : ℝ) - 1)) ^ p *
          (Real.sqrt κ⁻¹ * (p : ℝ)) : ℝ) : ℂ) := by
      dsimp only [Φ]
      rw [hZ_tau, hR0, hQ_half, sincSq_zero]
      push_cast; rfl
    rw [hΦ_tau, ← Complex.ofReal_pow]
    congr 1
    have hsq_sqrt : (Real.sqrt κ⁻¹) ^ 2 = κ⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hκ_pos.le)
    have hs_pow : (s : ℝ) ^ (2 * p) = (s : ℝ) * (s : ℝ) ^ (2 * p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [gpAsympConst_def]
    have hpow_div : (((s : ℝ) / ((s : ℝ) - 1)) ^ p) ^ 2 =
        (s : ℝ) ^ (2 * p) / ((s : ℝ) - 1) ^ (2 * p) := by
      rw [← pow_mul, mul_comm p 2, div_pow]
    calc ((1 / (Real.pi * tauS s)) * ((s : ℝ) / ((s : ℝ) - 1)) ^ p * (Real.sqrt κ⁻¹ * (p : ℝ))) ^ 2
        = (1 / (Real.pi * tauS s)) ^ 2 * (((s : ℝ) / ((s : ℝ) - 1)) ^ p) ^ 2 *
            ((Real.sqrt κ⁻¹) ^ 2 * (p : ℝ) ^ 2) := by ring
      _ = (1 / (Real.pi * tauS s)) ^ 2 * ((s : ℝ) ^ (2 * p) / ((s : ℝ) - 1) ^ (2 * p)) *
            (κ⁻¹ * (p : ℝ) ^ 2) := by rw [hsq_sqrt, hpow_div]
      _ = 4 * ((p : ℝ) ^ 2 / (2 * Real.pi) * (s : ℝ) ^ (2 * p - 1) /
            ((s : ℝ) - 1) ^ (2 * p + 1)) / (Real.pi * tauS s ^ 3) := by
          dsimp [κ]
          rw [hs_pow, pow_succ ((s : ℝ) - 1) (2 * p)]
          field_simp [Real.pi_ne_zero, htau_pos.ne', hs1_pos.ne', hs_pos.ne']
          ring
  refine ⟨U, Φ, hU_open, hsub_U, fun w hw ↦ hw.2.1, hΦ_ana, hΦ_tau_sq, fun x hx ↦ ?_⟩
  have hx_full : x ∈ Set.Ioo 0 (tauS s) := ⟨hc.1.trans hx.1, hx.2⟩
  let θ := raneyTheta s x
  have hθ : θ ∈ Set.Ioo 0 (Real.pi / s) := raneyTheta_mem_Ioo hs hx_full
  have hx_icc : x ∈ Set.Icc c (tauS s) := ⟨hx.1.le, hx.2.le⟩
  have hZx : Z (x : ℂ) = ((θ ^ 2 : ℝ) : ℂ) := (hZ_real x hx_icc).2
  have hQx_val : Q (x : ℂ) = ((θ ^ 2 / (tauS s - x) : ℝ) : ℂ) := by
    have hsub_pos : 0 < tauS s - x := sub_pos.mpr hx.2
    have hsubC : ((tauS s : ℂ) - (x : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr hsub_pos.ne'
    apply mul_left_cancel₀ hsubC
    rw [hZ_fact (x : ℂ), hZx]
    push_cast; field_simp [hsubC]
  have hR_val : raneyCurveRHolo s (Z (x : ℂ)) = (raneyCurveR s θ : ℂ) := by
    rw [hZx, show ((θ ^ 2 : ℝ) : ℂ) = (θ : ℂ) ^ 2 by push_cast; rfl, raneyCurveRHolo,
      sincSq_sq_eq_sin_div _ hθ.1.ne', sincSq_sq_eq_sin_div _ hθ.1.ne',
      ← Complex.ofReal_div, div_div_div_cancel_right₀ hθ.1.ne', raneyCurveR_def]
  have hQ_cpow : (Q (x : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (θ ^ 2 / (tauS s - x)) : ℂ) := by
    have hq_nn : 0 ≤ θ ^ 2 / (tauS s - x) :=
      div_nonneg (sq_nonneg θ) (sub_pos.mpr hx.2).le
    rw [hQx_val, Real.sqrt_eq_rpow, Complex.ofReal_cpow hq_nn]
    push_cast; rfl
  have hsinc_p : sincSq p (Z (x : ℂ)) = ((Real.sin ((p : ℝ) * θ) / θ : ℝ) : ℂ) := by
    rw [hZx, show ((θ ^ 2 : ℝ) : ℂ) = (θ : ℂ) ^ 2 by push_cast; rfl,
      sincSq_sq_eq_sin_div _ hθ.1.ne']
  have hsqrt_prod : Real.sqrt (tauS s - x) * Real.sqrt (θ ^ 2 / (tauS s - x)) = θ := by
    have hsub_pos : 0 < tauS s - x := sub_pos.mpr hx.2
    rw [← Real.sqrt_mul hsub_pos.le, mul_div_cancel₀ _ hsub_pos.ne', Real.sqrt_sq hθ.1.le]
  rw [raneyDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hx_full h]
  dsimp only [Φ]
  rw [hR_val, hQ_cpow, hsinc_p]
  have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.1.ne'
  have hsqrtC : (Real.sqrt (tauS s - x) : ℂ) * (Real.sqrt (θ ^ 2 / (tauS s - x)) : ℂ) =
      (θ : ℂ) := by exact_mod_cast hsqrt_prod
  change ((1 / (Real.pi * x) * raneyCurveR s θ ^ p * Real.sin ((p : ℝ) * θ) : ℝ) : ℂ) =
    (Real.sqrt (tauS s - x) : ℂ) *
      (1 / ((Real.pi : ℂ) * (x : ℂ)) * (raneyCurveR s θ : ℂ) ^ p *
        ((Real.sqrt (θ ^ 2 / (tauS s - x)) : ℂ) *
          (((Real.sin ((p : ℝ) * θ) / θ : ℝ) : ℂ))))
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one]
  calc 1 / ((Real.pi : ℂ) * (x : ℂ)) * (raneyCurveR s θ : ℂ) ^ p * (Real.sin ((p : ℝ) * θ) : ℂ)
      = 1 / ((Real.pi : ℂ) * (x : ℂ)) * (raneyCurveR s θ : ℂ) ^ p *
          ((θ : ℂ) * ((Real.sin ((p : ℝ) * θ) : ℂ) / (θ : ℂ))) := by
        rw [mul_div_cancel₀ _ hθC]
    _ = (Real.sqrt (tauS s - x) : ℂ) *
          (1 / ((Real.pi : ℂ) * (x : ℂ)) * (raneyCurveR s θ : ℂ) ^ p *
            ((Real.sqrt (θ ^ 2 / (tauS s - x)) : ℂ) *
              ((Real.sin ((p : ℝ) * θ) : ℂ) / (θ : ℂ)))) := by
        rw [← hsqrtC]; ring

private lemma setIntegral_sqrt_mul_one_sub_Ioo :
    ∫ v in Set.Ioo (0 : ℝ) 1, Real.sqrt (v * (1 - v)) = Real.pi / 8 := by
  let F : ℝ → ℝ := fun v ↦
    (2 * v - 1) / 4 * Real.sqrt (v * (1 - v)) + Real.arcsin (2 * v - 1) / 8
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
    dsimp [F]
    exact (((continuous_const.mul continuous_id).sub continuous_const).div_const 4 |>.mul
      (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id)))).add
      ((Real.continuous_arcsin.comp
        ((continuous_const.mul continuous_id).sub continuous_const)).div_const 8) |>.continuousOn
  have hF_deriv : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (Real.sqrt (v * (1 - v))) v := by
    intro v hv
    have hvv_pos : 0 < v * (1 - v) := mul_pos hv.1 (sub_pos.mpr hv.2)
    have hsq_pos : 0 < Real.sqrt (v * (1 - v)) := Real.sqrt_pos.mpr hvv_pos
    have hd_lin : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 v := by
      simpa using ((hasDerivAt_id v).const_mul (2 : ℝ)).sub_const 1
    have hd_quad : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * v) v := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) v := by
        simpa using (hasDerivAt_id v).const_sub 1
      have hmul : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 * (1 - v) + v * (-1)) v := by
        change HasDerivAt (fun x : ℝ ↦ id x * (1 - x)) _ v
        exact (hasDerivAt_id v).mul h1
      exact hmul.congr_deriv (by ring)
    have hd_sqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x * (1 - x)))
        ((1 - 2 * v) / (2 * Real.sqrt (v * (1 - v)))) v :=
      hd_quad.sqrt hvv_pos.ne'
    have hd_part1 : HasDerivAt (fun x : ℝ ↦ (2 * x - 1) / 4 * Real.sqrt (x * (1 - x)))
        ((2 / 4) * Real.sqrt (v * (1 - v)) +
          (2 * v - 1) / 4 * ((1 - 2 * v) / (2 * Real.sqrt (v * (1 - v))))) v :=
      (hd_lin.div_const 4).mul hd_sqrt
    have hd_asin : HasDerivAt (fun x : ℝ ↦ Real.arcsin (2 * x - 1) / 8)
        ((2 / Real.sqrt (1 - (2 * v - 1) ^ 2)) / 8) v := by
      have h_out : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (2 * v - 1) ^ 2)) (2 * v - 1) :=
        Real.hasDerivAt_arcsin (by linarith [hv.1]) (by linarith [hv.2])
      have hcomp : HasDerivAt (fun x : ℝ ↦ Real.arcsin (2 * x - 1) / 8)
          ((1 / Real.sqrt (1 - (2 * v - 1) ^ 2) * 2) / 8) v := by
        change HasDerivAt (fun x : ℝ ↦ (Real.arcsin ∘ fun y ↦ 2 * y - 1) x / 8) _ v
        exact (h_out.comp v hd_lin).div_const 8
      exact hcomp.congr_deriv (by ring)
    have h1_sub : 1 - (2 * v - 1) ^ 2 = (2 : ℝ) ^ 2 * (v * (1 - v)) := by ring
    have hsqrt_1_sub : Real.sqrt (1 - (2 * v - 1) ^ 2) = 2 * Real.sqrt (v * (1 - v)) := by
      rw [h1_sub, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hsq_val : Real.sqrt (v * (1 - v)) ^ 2 = v * (1 - v) := Real.sq_sqrt hvv_pos.le
    refine (hd_part1.add hd_asin).congr_deriv ?_
    rw [hsqrt_1_sub]
    field_simp [hsq_pos.ne']
    nlinarith [hsq_val]
  have hint_cont : IntervalIntegrable (fun v : ℝ ↦ Real.sqrt (v * (1 - v))) volume 0 1 :=
    (Real.continuous_sqrt.comp
      (continuous_id.mul (continuous_const.sub continuous_id))).continuousOn
      |>.intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    zero_le_one hF_cont hF_deriv hint_cont
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    at hftc
  rw [hftc]
  dsimp [F]
  rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, show (2 : ℝ) * 0 - 1 = -1 by norm_num,
    Real.arcsin_neg, Real.arcsin_one]
  norm_num
  ring

/-- **Holomorphic endpoint factorization of `gpSpectralDensity`** on `[a, τ_s ^ 2]` for every
`a ∈ (0, τ_s ^ 2)`: there exist a conjugation-invariant open neighborhood `W_a ⊆ ℂ` of
`[a, τ_s ^ 2]` and a holomorphic factor `Ψ_a : ℂ → ℂ` on `W_a` satisfying Schwarz reflection,
`(gpSpectralDensity s p t : ℂ) = (τ_s ^ 2 - t) ^ 2 * Ψ_a t` for all `t ∈ (a, τ_s ^ 2)`, and the
exact right-endpoint value `Ψ_a (τ_s ^ 2) = gpAsympConst s p / (2 * τ_s ^ 6)`. -/
theorem exists_gpSpectralDensity_holomorphic_factor {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p)
    {a : ℝ} (ha : a ∈ Set.Ioo 0 (tauS s ^ 2)) :
    ∃ (W_a : Set ℂ) (Ψ_a : ℂ → ℂ),
      IsOpen W_a ∧
      ((↑) : ℝ → ℂ) '' Set.Icc a (tauS s ^ 2) ⊆ W_a ∧
      (∀ z ∈ W_a, starRingEnd ℂ z ∈ W_a) ∧
      AnalyticOnNhd ℂ Ψ_a W_a ∧
      (∀ z ∈ W_a, Ψ_a (starRingEnd ℂ z) = starRingEnd ℂ (Ψ_a z)) ∧
      Ψ_a ((tauS s ^ 2 : ℝ) : ℂ) = ((gpAsympConst s p / (2 * tauS s ^ 6) : ℝ) : ℂ) ∧
      ∀ t ∈ Set.Ioo a (tauS s ^ 2),
        (gpSpectralDensity s p t : ℂ) = (((tauS s ^ 2 - t : ℝ) : ℂ) ^ 2) * Ψ_a (t : ℂ) := by
  let τ : ℝ := tauS s
  have hτ_pos : 0 < τ := tauS_pos hs
  let c : ℝ := a / (2 * τ)
  have hc_mem : c ∈ Set.Ioo 0 τ := by
    refine ⟨div_pos ha.1 (by positivity), ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [ha.2, hτ_pos]
  obtain ⟨U, Φ, hU_open, hU_sub, hU_re, hΦ_ana, hΦ_tau_sq, hΦ_eq⟩ :=
    exists_raneyDensity_holomorphic_factor hs hp hc_mem
  let X : ℂ → ℝ → ℂ := fun z v ↦ z / (τ : ℂ) + (v : ℂ) * ((τ : ℂ) - z / (τ : ℂ))
  have hX_cont : Continuous (fun p : ℂ × ℝ ↦ X p.1 p.2) := by
    dsimp [X]
    exact (continuous_fst.div_const (τ : ℂ)).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul
        (continuous_const.sub (continuous_fst.div_const (τ : ℂ))))
  let Ω₁ : Set (ℂ × ℝ) := {p : ℂ × ℝ | X p.1 p.2 ∈ U}
  have hΩ₁_open : IsOpen Ω₁ := hU_open.preimage hX_cont
  have hquot_cont : ContinuousOn (fun p : ℂ × ℝ ↦ p.1 / X p.1 p.2) Ω₁ :=
    continuousOn_fst.div hX_cont.continuousOn fun p hp ↦
      fun h0 ↦ (hU_re _ hp).ne' (by simp [h0])
  let Ω : Set (ℂ × ℝ) := Ω₁ ∩ (fun p : ℂ × ℝ ↦ p.1 / X p.1 p.2) ⁻¹' U
  have hΩ_open : IsOpen Ω := hquot_cont.isOpen_inter_preimage hΩ₁_open hU_open
  let K_t : Set ℂ := ((↑) : ℝ → ℂ) '' Set.Icc a (τ ^ 2)
  have hKt_comp : IsCompact K_t := isCompact_Icc.image Complex.continuous_ofReal
  have hprod_sub : K_t ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Ω := by
    rintro ⟨_, v⟩ ⟨⟨t, ht, rfl⟩, hv⟩
    have ht_pos : 0 < t := ha.1.trans_le ht.1
    let x : ℝ := t / τ + v * (τ - t / τ)
    have ht_div_le : t / τ ≤ τ := (div_le_iff₀ hτ_pos).mpr (by simpa [sq] using ht.2)
    have hx_ge : t / τ ≤ x := le_add_of_nonneg_right (mul_nonneg hv.1 (sub_nonneg.mpr ht_div_le))
    have hx_le : x ≤ τ := by
      calc t / τ + v * (τ - t / τ) ≤ t / τ + 1 * (τ - t / τ) :=
            add_le_add_right (mul_le_mul_of_nonneg_right hv.2 (sub_nonneg.mpr ht_div_le)) _
        _ = τ := by ring
    have hc_lt_div : c < t / τ := by
      dsimp [c]
      calc a / (2 * τ) < a / τ := div_lt_div_of_pos_left ha.1 hτ_pos (by linarith)
        _ ≤ t / τ := div_le_div_of_nonneg_right ht.1 hτ_pos.le
    have hx_pos : 0 < x := hc_mem.1.trans (hc_lt_div.trans_le hx_ge)
    have hx_icc : x ∈ Set.Icc c τ := ⟨hc_lt_div.le.trans hx_ge, hx_le⟩
    have hy_icc : t / x ∈ Set.Icc c τ :=
      ⟨hc_lt_div.le.trans (div_le_div_of_nonneg_left ht_pos.le hx_pos hx_le),
        (div_le_iff₀ hx_pos).mpr (by
          have htx : t ≤ x * τ := by
            have := mul_le_mul_of_nonneg_left hx_ge hτ_pos.le
            rwa [mul_div_cancel₀ t hτ_pos.ne', mul_comm] at this
          linarith)⟩
    have hX_eq : X (t : ℂ) v = (x : ℂ) := by dsimp [X, x]; push_cast; rfl
    have hY_eq : (t : ℂ) / X (t : ℂ) v = ((t / x : ℝ) : ℂ) := by rw [hX_eq, Complex.ofReal_div]
    exact ⟨by change X (t : ℂ) v ∈ U; rw [hX_eq]; exact hU_sub ⟨x, hx_icc, rfl⟩,
      by change (t : ℂ) / X (t : ℂ) v ∈ U; rw [hY_eq]; exact hU_sub ⟨t / x, hy_icc, rfl⟩⟩
  obtain ⟨W₀, V₀, hW₀_open, _, hKt_W₀, hI_V₀, hWV_sub⟩ :=
    generalized_tube_lemma hKt_comp isCompact_Icc hΩ_open hprod_sub
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hKt_comp.exists_thickening_subset_open hW₀_open hKt_W₀
  let W_a : Set ℂ := Metric.thickening δ K_t
  have hWa_open : IsOpen W_a := Metric.isOpen_thickening
  have hKt_Wa : K_t ⊆ W_a := Metric.self_subset_thickening hδ_pos K_t
  have hWa_Ω : ∀ z ∈ W_a, ∀ v ∈ Set.Icc (0 : ℝ) 1, (z, v) ∈ Ω := fun z hz v hv ↦
    hWV_sub ⟨hδ_sub hz, hI_V₀ hv⟩
  have hWa_symm : ∀ z ∈ W_a, starRingEnd ℂ z ∈ W_a := by
    intro z hz
    obtain ⟨w, ⟨t, ht, rfl⟩, hdist⟩ := Metric.mem_thickening_iff.mp hz
    refine Metric.mem_thickening_iff.mpr ⟨(t : ℂ), ⟨t, ht, rfl⟩, ?_⟩
    have hc : starRingEnd ℂ (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
    rw [← hc, Complex.dist_conj_conj]
    exact hdist
  let G : ℂ → ℝ → ℂ := fun z v ↦
    ((Real.sqrt (v * (1 - v)) / (τ * Real.sqrt τ) : ℝ) : ℂ) *
      (X z v) ^ (-(3 / 2 : ℂ)) * Φ (X z v) * Φ (z / X z v)
  have hG_ana : ∀ v ∈ Set.Ioo (0 : ℝ) 1, AnalyticOnNhd ℂ (fun z ↦ G z v) W_a := by
    intro v hv z hz
    have hΩ_zv : (z, v) ∈ Ω := hWa_Ω z hz v (Set.Ioo_subset_Icc_self hv)
    have hXU : X z v ∈ U := hΩ_zv.1
    have hYU : z / X z v ∈ U := hΩ_zv.2
    have hX_slit : X z v ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (hU_re _ hXU))
    have hX_ne : X z v ≠ 0 := fun h0 ↦ (hU_re _ hXU).ne' (by simp [h0])
    have hXa : AnalyticAt ℂ (fun w ↦ X w v) z := by
      dsimp [X]
      have hdiv : AnalyticAt ℂ (fun w : ℂ ↦ w / (τ : ℂ)) z :=
        analyticAt_id.div analyticAt_const (Complex.ofReal_ne_zero.mpr hτ_pos.ne')
      exact hdiv.add (analyticAt_const.mul (analyticAt_const.sub hdiv))
    have hYa : AnalyticAt ℂ (fun w ↦ w / X w v) z := analyticAt_id.div hXa hX_ne
    have hcp : AnalyticAt ℂ (fun w : ℂ ↦ (X w v) ^ (-(3 / 2 : ℂ))) z :=
      AnalyticAt.comp (f := fun w : ℂ ↦ X w v) (g := fun u : ℂ ↦ u ^ (-(3 / 2 : ℂ)))
        (analyticAt_cpow_of_slitPlane (-(3 / 2 : ℂ)) hX_slit) hXa
    have hΦ1 : AnalyticAt ℂ (fun w : ℂ ↦ Φ (X w v)) z :=
      AnalyticAt.comp (f := fun w : ℂ ↦ X w v) (g := Φ) (hΦ_ana _ hXU) hXa
    have hΦ2 : AnalyticAt ℂ (fun w : ℂ ↦ Φ (w / X w v)) z :=
      AnalyticAt.comp (f := fun w : ℂ ↦ w / X w v) (g := Φ) (hΦ_ana _ hYU) hYa
    exact ((analyticAt_const.mul hcp).mul hΦ1).mul hΦ2
  have hG_cont : ContinuousOn (fun p : ℂ × ℝ ↦ G p.1 p.2) (W_a ×ˢ Set.Icc 0 1) := by
    have hX_slit_on : Set.MapsTo (fun p : ℂ × ℝ ↦ X p.1 p.2) (W_a ×ˢ Set.Icc 0 1)
        Complex.slitPlane := fun p hp ↦
      Complex.mem_slitPlane_iff.mpr (Or.inl (hU_re _ (hWa_Ω p.1 hp.1 p.2 hp.2).1))
    have hXU_on : Set.MapsTo (fun p : ℂ × ℝ ↦ X p.1 p.2) (W_a ×ˢ Set.Icc 0 1) U :=
      fun p hp ↦ (hWa_Ω p.1 hp.1 p.2 hp.2).1
    have hYU_on : Set.MapsTo (fun p : ℂ × ℝ ↦ p.1 / X p.1 p.2) (W_a ×ˢ Set.Icc 0 1) U :=
      fun p hp ↦ (hWa_Ω p.1 hp.1 p.2 hp.2).2
    have hcpow_cont : ContinuousOn (fun w : ℂ ↦ w ^ (-(3 / 2 : ℂ))) Complex.slitPlane :=
      fun w hw ↦ (analyticAt_cpow_of_slitPlane (-(3 / 2 : ℂ)) hw).continuousAt.continuousWithinAt
    have hw_cont : Continuous (fun p : ℂ × ℝ ↦
        ((Real.sqrt (p.2 * (1 - p.2)) / (τ * Real.sqrt τ) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((Real.continuous_sqrt.comp
          (continuous_snd.mul (continuous_const.sub continuous_snd))).div_const _)
    have hX_cont_on : ContinuousOn (fun p : ℂ × ℝ ↦ X p.1 p.2) (W_a ×ˢ Set.Icc 0 1) :=
      hX_cont.continuousOn
    have hquot_cont_on : ContinuousOn (fun p : ℂ × ℝ ↦ p.1 / X p.1 p.2) (W_a ×ˢ Set.Icc 0 1) :=
      hquot_cont.mono fun p hp ↦ (hWa_Ω p.1 hp.1 p.2 hp.2).1
    dsimp [G]
    exact (((hw_cont.continuousOn.mul (hcpow_cont.comp hX_cont_on hX_slit_on)).mul
      (hΦ_ana.continuousOn.comp hX_cont_on hXU_on)).mul
      (hΦ_ana.continuousOn.comp hquot_cont_on hYU_on))
  let Ψ₀ : ℂ → ℂ := fun z ↦ ∫ v in Set.Ioo (0 : ℝ) 1, G z v
  have hΨ₀_ana : AnalyticOnNhd ℂ Ψ₀ W_a :=
    analyticOnNhd_setIntegral_Ioo hWa_open zero_le_one hG_ana hG_cont
  let Ψ_a : ℂ → ℂ := fun z ↦ (Ψ₀ z + starRingEnd ℂ (Ψ₀ (starRingEnd ℂ z))) / 2
  have hΨ_ana : AnalyticOnNhd ℂ Ψ_a W_a := fun z hz ↦
    ((hΨ₀_ana z hz).add
      (analyticOnNhd_conj_refl hWa_open hWa_symm hΨ₀_ana z hz)).div analyticAt_const two_ne_zero
  have hΨ_symm : ∀ z ∈ W_a, Ψ_a (starRingEnd ℂ z) = starRingEnd ℂ (Ψ_a z) := fun z _ ↦ by
    dsimp [Ψ_a]
    rw [Complex.conj_conj, map_div₀, map_add, Complex.conj_conj, map_ofNat, add_comm]
  have hΨ₀_tau : Ψ₀ ((τ ^ 2 : ℝ) : ℂ) = ((gpAsympConst s p / (2 * τ ^ 6) : ℝ) : ℂ) := by
    have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_pos.ne'
    have hX_tau : ∀ v : ℝ, X ((τ ^ 2 : ℝ) : ℂ) v = (τ : ℂ) := fun v ↦ by
      dsimp [X]; push_cast; field_simp [hτC]; ring
    have hcpow_tau : (τ : ℂ) ^ (-(3 / 2 : ℂ)) = ((1 / (τ * Real.sqrt τ) : ℝ) : ℂ) := by
      rw [show (-(3 / 2 : ℂ)) = (((-(3 / 2 : ℝ) : ℝ)) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hτ_pos.le]
      congr 1
      rw [Real.rpow_neg hτ_pos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hτ_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
    have hsq_τ : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ_pos.le
    have hτ_prod : (τ * Real.sqrt τ) * (τ * Real.sqrt τ) = τ ^ 3 := by
      calc (τ * Real.sqrt τ) * (τ * Real.sqrt τ)
          = τ * τ * (Real.sqrt τ * Real.sqrt τ) := by ring
        _ = τ ^ 3 := by rw [hsq_τ]; ring
    have hprodC : ((τ : ℂ) * (Real.sqrt τ : ℂ)) * ((τ : ℂ) * (Real.sqrt τ : ℂ)) =
        (τ : ℂ) ^ 3 := by exact_mod_cast hτ_prod
    have hG_tau : ∀ v ∈ Set.Ioo (0 : ℝ) 1, G ((τ ^ 2 : ℝ) : ℂ) v =
        ((Φ (τ : ℂ)) ^ 2 / ((τ : ℂ) ^ 3)) * (Real.sqrt (v * (1 - v)) : ℂ) := by
      intro v _
      dsimp only [G]
      rw [hX_tau v, show ((τ ^ 2 : ℝ) : ℂ) / (τ : ℂ) = (τ : ℂ) by push_cast; field_simp [hτC],
        hcpow_tau]
      push_cast
      have hsub_prod :
          ((Real.sqrt (v * (1 - v)) : ℂ) / ((τ : ℂ) * (Real.sqrt τ : ℂ))) *
            ((1 : ℂ) / ((τ : ℂ) * (Real.sqrt τ : ℂ))) * Φ (τ : ℂ) * Φ (τ : ℂ) =
          ((Φ (τ : ℂ)) ^ 2 / (((τ : ℂ) * (Real.sqrt τ : ℂ)) * ((τ : ℂ) * (Real.sqrt τ : ℂ)))) *
            (Real.sqrt (v * (1 - v)) : ℂ) := by ring
      rw [hsub_prod, hprodC]
    have hint_eq : Ψ₀ ((τ ^ 2 : ℝ) : ℂ) =
        ((Φ (τ : ℂ)) ^ 2 / ((τ : ℂ) ^ 3)) *
          ∫ v in Set.Ioo (0 : ℝ) 1, (Real.sqrt (v * (1 - v)) : ℂ) := by
      dsimp [Ψ₀]
      rw [setIntegral_congr_fun measurableSet_Ioo hG_tau, integral_const_mul]
    have hint_val : (∫ v in Set.Ioo (0 : ℝ) 1, (Real.sqrt (v * (1 - v)) : ℂ)) =
        ((Real.pi / 8 : ℝ) : ℂ) := by
      have hof : (∫ v in Set.Ioo (0 : ℝ) 1, (Real.sqrt (v * (1 - v)) : ℂ)) =
          ((∫ v in Set.Ioo (0 : ℝ) 1, Real.sqrt (v * (1 - v)) : ℝ) : ℂ) :=
        integral_ofReal
      rw [hof, setIntegral_sqrt_mul_one_sub_Ioo]
    rw [hint_eq, hint_val, hΦ_tau_sq]
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hτ_eq : (tauS s : ℂ) = (τ : ℂ) := rfl
    rw [← hτ_eq]
    change ((4 * gpAsympConst s p / (Real.pi * tauS s ^ 3) : ℝ) : ℂ) / (tauS s : ℂ) ^ 3 *
        ((Real.pi / 8 : ℝ) : ℂ) =
      ((gpAsympConst s p / (2 * tauS s ^ 6) : ℝ) : ℂ)
    push_cast
    field_simp [hτC, hpiC]
    ring
  have hΨ_tau : Ψ_a ((τ ^ 2 : ℝ) : ℂ) = ((gpAsympConst s p / (2 * τ ^ 6) : ℝ) : ℂ) := by
    dsimp [Ψ_a]
    rw [Complex.conj_ofReal, hΨ₀_tau, Complex.conj_ofReal]
    ring
  have hΨ₀_real : ∀ t ∈ Set.Ioo a (τ ^ 2),
      (gpSpectralDensity s p t : ℂ) = (((τ ^ 2 - t : ℝ) : ℂ) ^ 2) * Ψ₀ (t : ℂ) := by
    intro t ht
    have ht_pos : 0 < t := ha.1.trans ht.1
    have ht_full : t ∈ Set.Ioo 0 (τ ^ 2) := ⟨ht_pos, ht.2⟩
    let d : ℝ := (τ ^ 2 - t) / τ
    have hsub_pos : 0 < τ ^ 2 - t := sub_pos.mpr ht.2
    have hd_pos : 0 < d := div_pos hsub_pos hτ_pos
    let φ : ℝ → ℝ := fun v ↦ t / τ + v * d
    have hφ_img : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (t / τ) τ := by
      ext x
      simp only [Set.mem_image, Set.mem_Ioo, φ, d]
      constructor
      · rintro ⟨v, ⟨hv0, hv1⟩, rfl⟩
        refine ⟨lt_add_of_pos_right _ (mul_pos hv0 hd_pos), ?_⟩
        have hlt_tau : t / τ + v * ((τ ^ 2 - t) / τ) < t / τ + 1 * ((τ ^ 2 - t) / τ) := by
          linarith [mul_lt_mul_of_pos_right hv1 hd_pos]
        calc t / τ + v * ((τ ^ 2 - t) / τ) < t / τ + 1 * ((τ ^ 2 - t) / τ) := hlt_tau
          _ = τ := by field_simp [hτ_pos.ne']; ring
      · rintro ⟨hx1, hx2⟩
        refine ⟨(x - t / τ) / d, ⟨div_pos (sub_pos.mpr hx1) hd_pos,
          (div_lt_one hd_pos).mpr ?_⟩, by rw [div_mul_cancel₀ _ hd_pos.ne']; ring⟩
        dsimp [d]
        have : x - t / τ < τ - t / τ := sub_lt_sub_right hx2 _
        refine this.trans_eq ?_
        field_simp [hτ_pos.ne']
    have hφ_deriv : ∀ v ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt φ d (Set.Ioo 0 1) v := fun v _ ↦ by
      simpa [φ] using (((hasDerivAt_id v).mul_const d).const_add (t / τ)).hasDerivWithinAt
    have hφ_inj : Set.InjOn φ (Set.Ioo 0 1) := fun v₁ _ v₂ _ heq ↦ by
      dsimp [φ] at heq
      exact mul_right_cancel₀ hd_pos.ne' (by linarith)
    rw [gpSpectralDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd ht_full h]
    rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj]
    have hof_int : ((∫ x : ℝ in Set.Ioo (0 : ℝ) 1,
        |d| • (raneyDensity s p (φ x) * raneyDensity s p (t / φ x) / φ x) : ℝ) : ℂ) =
      ∫ x : ℝ in Set.Ioo (0 : ℝ) 1,
        ((|d| • (raneyDensity s p (φ x) * raneyDensity s p (t / φ x) / φ x) : ℝ) : ℂ) :=
      integral_ofReal.symm
    rw [hof_int]
    dsimp only [Ψ₀]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    rw [smul_eq_mul, abs_of_pos hd_pos, Complex.ofReal_mul]
    let x : ℝ := φ v
    have hc_lt_div : c < t / τ := by
      dsimp [c]
      calc a / (2 * τ) < a / τ := div_lt_div_of_pos_left ha.1 hτ_pos (by linarith)
        _ < t / τ := div_lt_div_of_pos_right ht.1 hτ_pos
    have hx_ioo : x ∈ Set.Ioo (t / τ) τ := hφ_img ▸ ⟨v, hv, rfl⟩
    have hx_pos : 0 < x := (div_pos ht_pos hτ_pos).trans hx_ioo.1
    have hx_mem : x ∈ Set.Ioo c τ := ⟨hc_lt_div.trans hx_ioo.1, hx_ioo.2⟩
    have hy_mem : t / x ∈ Set.Ioo c τ :=
      ⟨hc_lt_div.trans (div_lt_div_of_pos_left ht_pos hx_pos hx_ioo.2),
        (div_lt_iff₀ hx_pos).mpr (by
          have htx : t < τ * x := by
            have := mul_lt_mul_of_pos_left hx_ioo.1 hτ_pos
            rwa [mul_div_cancel₀ t hτ_pos.ne'] at this
          linarith)⟩
    have hX_eq : X (t : ℂ) v = (x : ℂ) := by
      dsimp [X, x, φ, d]
      have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_pos.ne'
      push_cast; field_simp [hτC]
    have hY_eq : (t : ℂ) / X (t : ℂ) v = ((t / x : ℝ) : ℂ) := by rw [hX_eq, Complex.ofReal_div]
    have hcpow_x : (x : ℂ) ^ (-(3 / 2 : ℂ)) = ((1 / (x * Real.sqrt x) : ℝ) : ℂ) := by
      rw [show (-(3 / 2 : ℂ)) = (((-(3 / 2 : ℝ) : ℝ)) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hx_pos.le]
      congr 1
      rw [Real.rpow_neg hx_pos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hx_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
    have hsub1 : τ - x = (1 - v) * (τ ^ 2 - t) / τ := by
      dsimp [x, φ, d]; field_simp [hτ_pos.ne']; ring
    have hsub2 : τ - t / x = v * (τ ^ 2 - t) / x := by
      have hx_ne := hx_pos.ne'
      have hτx : τ * x - t = v * (τ ^ 2 - t) := by
        dsimp [x, φ, d]; field_simp [hτ_pos.ne']; ring
      field_simp [hx_ne]; linarith
    have hsqrt_id : Real.sqrt (τ - x) * Real.sqrt (τ - t / x) =
        (τ ^ 2 - t) * Real.sqrt (v * (1 - v)) / (Real.sqrt τ * Real.sqrt x) := by
      rw [hsub1, hsub2,
        Real.sqrt_div (mul_nonneg (sub_nonneg.mpr hv.2.le) hsub_pos.le),
        Real.sqrt_div (mul_nonneg hv.1.le hsub_pos.le),
        Real.sqrt_mul (sub_nonneg.mpr hv.2.le),
        Real.sqrt_mul hv.1.le]
      have hsq_sub : Real.sqrt (τ ^ 2 - t) * Real.sqrt (τ ^ 2 - t) = τ ^ 2 - t :=
        Real.mul_self_sqrt hsub_pos.le
      have hmul_v : Real.sqrt (1 - v) * Real.sqrt v = Real.sqrt (v * (1 - v)) := by
        rw [← Real.sqrt_mul (sub_nonneg.mpr hv.2.le), mul_comm]
      calc (Real.sqrt (1 - v) * Real.sqrt (τ ^ 2 - t) / Real.sqrt τ) *
            (Real.sqrt v * Real.sqrt (τ ^ 2 - t) / Real.sqrt x)
          = ((Real.sqrt (τ ^ 2 - t) * Real.sqrt (τ ^ 2 - t)) *
              (Real.sqrt (1 - v) * Real.sqrt v)) / (Real.sqrt τ * Real.sqrt x) := by ring
        _ = (τ ^ 2 - t) * Real.sqrt (v * (1 - v)) / (Real.sqrt τ * Real.sqrt x) := by
            rw [hsq_sub, hmul_v]
    have hsqrtC : (Real.sqrt (τ - x) : ℂ) * (Real.sqrt (τ - t / x) : ℂ) =
        (((τ ^ 2 - t) * Real.sqrt (v * (1 - v)) / (Real.sqrt τ * Real.sqrt x) : ℝ) : ℂ) := by
      exact_mod_cast hsqrt_id
    change (d : ℂ) * (((raneyDensity s p x * raneyDensity s p (t / x) / x : ℝ)) : ℂ) =
      (((τ ^ 2 - t : ℝ) : ℂ) ^ 2) *
        (((Real.sqrt (v * (1 - v)) / (τ * Real.sqrt τ) : ℝ) : ℂ) *
          (X (t : ℂ) v) ^ (-(3 / 2 : ℂ)) * Φ (X (t : ℂ) v) * Φ ((t : ℂ) / X (t : ℂ) v))
    rw [hY_eq, hX_eq, hcpow_x,
      show ((raneyDensity s p x * raneyDensity s p (t / x) / x : ℝ) : ℂ) =
        (raneyDensity s p x : ℂ) * (raneyDensity s p (t / x) : ℂ) / (x : ℂ) by push_cast; rfl,
      hΦ_eq x hx_mem, hΦ_eq (t / x) hy_mem]
    have hfactor :
        (d : ℂ) * ((Real.sqrt (τ - x) : ℂ) * Φ (x : ℂ) *
          ((Real.sqrt (τ - t / x) : ℂ) * Φ ((t / x : ℝ) : ℂ)) / (x : ℂ)) =
        (d : ℂ) * ((Real.sqrt (τ - x) : ℂ) * (Real.sqrt (τ - t / x) : ℂ)) / (x : ℂ) *
          Φ (x : ℂ) * Φ ((t / x : ℝ) : ℂ) := by ring
    rw [hfactor, hsqrtC]
    have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_pos.ne'
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have hsqτC : (Real.sqrt τ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hτ_pos).ne'
    have hsqxC : (Real.sqrt x : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx_pos).ne'
    dsimp [d]
    push_cast
    field_simp [hτC, hxC, hsqτC, hsqxC]
  refine ⟨W_a, Ψ_a, hWa_open, hKt_Wa, hWa_symm, hΨ_ana, hΨ_symm, hΨ_tau, fun t ht ↦ ?_⟩
  have h0 := hΨ₀_real t ht
  have hsub_ne : (((τ ^ 2 - t : ℝ) : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (sub_pos.mpr ht.2).ne')
  have hconj_eq : starRingEnd ℂ (Ψ₀ (t : ℂ)) = Ψ₀ (t : ℂ) := by
    apply mul_left_cancel₀ hsub_ne
    have hc0 := congrArg (starRingEnd ℂ) h0
    rw [Complex.conj_ofReal, map_mul, map_pow, Complex.conj_ofReal] at hc0
    exact hc0.symm.trans h0
  change (gpSpectralDensity s p t : ℂ) = (((τ ^ 2 - t : ℝ) : ℂ) ^ 2) * Ψ_a (t : ℂ)
  rw [h0]
  congr 1
  dsimp [Ψ_a]
  rw [Complex.conj_ofReal, hconj_eq]
  ring

end HolomorphicDensityFactor

end Papers.arxiv_2603_23424
