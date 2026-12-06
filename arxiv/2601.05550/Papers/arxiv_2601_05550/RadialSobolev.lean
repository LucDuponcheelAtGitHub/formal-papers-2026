/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feida Jiang, Neil S. Trudinger, Qiao-Qiao
   Xu, "On a class of Cauchy problems with applications in nonlinear partial differential
   equations", arXiv:2601.05550, https://arxiv.org/abs/2601.05550, DOI:
   https://doi.org/10.1016/j.jde.2026.114525. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05550.RadialHessian

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Radial $W^{2,\delta}_{\mathrm{loc}}$ Regularity, $C^1$ $p$-Gradient, and Cone-Barrier Principle

Formalizes second-order Sobolev membership
$w(x) = v(|x|) \in W^{2,\delta}_{\mathrm{loc}}(\mathbb{R}^n)$ via `TauCeti.Wkp`, $C^1$ regularity
of $|Dw|^{p-2} Dw$ across the origin (equations (4.23)–(4.30) of `arXiv:2601.05550`), and the
cone-barrier maximum principle ruling out interior maxima at the origin when
$\mathrm{tr}(D(|Du|^{p-2} Du)) > 0$ on $B_R \setminus \{0\}$.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Polynomial Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2601_05550

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma rpow_sub_two_mul_sob {a p : ℝ} (ha : 0 < a) : a ^ (p - 2) * a = a ^ (p - 1) := by
  calc a ^ (p - 2) * a = a ^ (p - 2) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = a ^ (p - 1) := by rw [← Real.rpow_add ha]; congr 1; ring

/-! ### 1. Radial $W^{2,\delta}_{\mathrm{loc}}(\mathbb{R}^n)$ Regularity -/

private lemma memLp_rpow_coord_on_ball {n : ℕ} (hn : 1 ≤ n) {R δ γ : ℝ}
    (hR : 0 < R) (hδ : 1 < δ) (hγ : -1 < δ * γ) (hγ_neg : γ < 0) :
    MemLp (fun x : Euc n ↦ ‖x‖ ^ γ) (ENNReal.ofReal δ) (volume.restrict (Metric.ball 0 R)) := by
  let i0 : Fin n := ⟨0, hn⟩; let g : Euc n → ℝ := fun x ↦ ‖x‖ ^ γ
  have h0_vol : (volume : Measure (Euc n)) ({0} : Set _) = 0 := by
    have : Nonempty (Fin n) := ⟨i0⟩; exact measure_singleton 0
  have hcont_g : ContinuousOn g (Metric.ball 0 R \ {0}) := fun x hx ↦
    ((Real.continuousAt_rpow_const _ _ (Or.inl (norm_pos_iff.mpr hx.2).ne')).comp
      continuous_norm.continuousAt).continuousWithinAt
  have hmeas : AEStronglyMeasurable g (volume.restrict (Metric.ball 0 R)) := by
    have hm := hcont_g.aestronglyMeasurable (μ := volume)
      (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet
    rwa [Measure.restrict_congr_set
      (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right h0_vol))] at hm
  have hδ_pos : 0 < δ := by linarith
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hδ_pos).ne'
    ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hδ_pos.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  let box : Set (Euc n) := {x | ∀ i : Fin n, x i ∈ Icc (-R) R}
  have hsub : Metric.ball (0 : Euc n) R ⊆ box := fun x hx i ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hxi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    exact abs_le.mp (hxi.trans hx.le)
  have hle_coord : ∀ᵐ (x : Euc n) ∂(volume.restrict (Metric.ball 0 R)),
      ‖g x‖ₑ ^ δ ≤ ENNReal.ofReal (|x i0| ^ (δ * γ)) := by
    have hzero_set : (volume : Measure (Euc n)) {x : Euc n | x i0 = 0} = 0 := by
      let L : Euc n →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦ x i0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      refine Measure.addHaar_submodule volume (LinearMap.ker L) fun htop ↦ ?_
      have hmem : EuclideanSpace.single i0 (1 : ℝ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
      have h1 : Pi.single (M := fun _ : Fin n ↦ ℝ) i0 (1 : ℝ) i0 = 0 := hmem
      simp at h1
    have hae : ∀ᵐ (x : Euc n) ∂(volume.restrict (Metric.ball 0 R)), x i0 ≠ 0 := by
      rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
      filter_upwards [compl_mem_ae_iff.mpr hzero_set] with x hx _; exact hx
    filter_upwards [hae] with x hx
    have hnn : 0 ≤ ‖x‖ ^ γ := Real.rpow_nonneg (norm_nonneg x) γ
    rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn hδ_pos.le,
      ← Real.rpow_mul (norm_nonneg x), mul_comm γ δ]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hx)
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i0)
      (mul_nonpos_of_nonneg_of_nonpos hδ_pos.le hγ_neg.le))
  refine ne_of_lt (lt_of_le_of_lt
    ((lintegral_mono_ae hle_coord).trans (lintegral_mono_set hsub)) ?_)
  have he := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  let boxPi : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n ↦ Icc (-R) R)
  have hbox_meas : MeasurableSet box := by
    have heq : box = ⋂ i : Fin n, (fun x : Euc n ↦ x i) ⁻¹' Icc (-R) R := by
      ext x; simp [box]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage
      (EuclideanSpace.proj i).continuous.measurable
  have hpre : (MeasurableEquiv.toLp 2 (Fin n → ℝ)) ⁻¹' box = boxPi := by
    ext y; simp [box, boxPi, Pi.le_def, forall_and]
  have hm0 : Measurable (fun x : Euc n ↦ ENNReal.ofReal (|x i0| ^ (δ * γ))) :=
    ((continuous_abs.comp (EuclideanSpace.proj i0).continuous).measurable.pow_const
      (δ * γ)).ennreal_ofReal
  have hmap : ∫⁻ (x : Euc n) in box, ENNReal.ofReal (|x i0| ^ (δ * γ)) =
      ∫⁻ (y : Fin n → ℝ) in boxPi, ENNReal.ofReal (|y i0| ^ (δ * γ)) := by
    rw [← hpre, ← (he.restrict_preimage hbox_meas).lintegral_comp
      (f := fun x : Euc n ↦ ENNReal.ofReal (|x i0| ^ (δ * γ))) hm0]; rfl
  rw [hmap, show volume.restrict boxPi =
      Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Icc (-R) R)) by
    simp only [boxPi, volume_pi, Measure.restrict_pi_pi]]
  let μ1 : Measure ℝ := (volume : Measure ℝ).restrict (Icc (-R) R)
  have : IsFiniteMeasure μ1 := ⟨by simp [μ1, Real.volume_Icc]⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  have hm := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ1) i0
  have hm1 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ (δ * γ))) :=
    (continuous_abs.measurable.pow_const (δ * γ)).ennreal_ofReal
  have hm2 : Measurable (fun z : ℝ × (Fin m → ℝ) ↦ ENNReal.ofReal (|z.1| ^ (δ * γ))) :=
    hm1.comp measurable_fst
  have hcomp : ∫⁻ y : Fin (m + 1) → ℝ, ENNReal.ofReal (|y i0| ^ (δ * γ))
        ∂(Measure.pi fun _ ↦ μ1) =
      ∫⁻ z : ℝ × (Fin m → ℝ), ENNReal.ofReal (|z.1| ^ (δ * γ))
        ∂(μ1.prod (Measure.pi fun _ ↦ μ1)) := by
    rw [← hm.lintegral_comp (f := fun z : ℝ × (Fin m → ℝ) ↦ ENNReal.ofReal (|z.1| ^ (δ * γ)))
      hm2]; rfl
  rw [hcomp, MeasureTheory.lintegral_prod _ hm2.aemeasurable]
  simp only [lintegral_const, lintegral_mul_const _ hm1]
  refine ENNReal.mul_lt_top ?_ (measure_lt_top _ _)
  have hint : IntervalIntegrable (fun t : ℝ ↦ |t| ^ (δ * γ)) volume (-R) R := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ |t| ^ (δ * γ)) volume 0 R :=
      (intervalIntegral.intervalIntegrable_rpow' hγ).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun t ht ↦ by
          rw [Set.uIoc_of_le hR.le] at ht; dsimp only; rw [abs_of_pos ht.1]))
    have h2 : IntervalIntegrable (fun t : ℝ ↦ |t| ^ (δ * γ)) volume (-R) 0 := by
      simpa [zero_sub, abs_neg] using (h1.comp_sub_left 0).symm
    exact h2.trans h1
  have hion : IntegrableOn (fun t : ℝ ↦ |t| ^ (δ * γ)) (Icc (-R) R) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hint
  simpa [μ1, HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)]
    using hion.2

/-- If `v ∈ C^1[0, +∞) ∩ C^2(0, +∞)` with `v'(0) = 0`, and near `0` both `|v''(r)|` and
`|v'(r) / r|` are `O(r^γ)` with `δ > 1` and `-1 < δ * γ`, then `x ↦ v ‖x‖` belongs to
`W^{2, δ}_{loc}(ℝⁿ)` (`MemW2pLocRn`) via `TauCeti.Wkp`. -/
theorem memW2pLocRn_radial {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 1 < δ) {v : ℝ → ℝ}
    (hv1 : ContDiffOn ℝ 1 v (Ici 0)) (hv2 : ContDiffOn ℝ 2 v (Ioi 0))
    (hv0 : derivWithin v (Ici 0) 0 = 0) {γ C₀ r₀ : ℝ}
    (hγ : -1 < δ * γ) (hC₀ : 0 < C₀) (hr₀ : 0 < r₀)
    (hbd : ∀ r ∈ Ioo 0 r₀, |deriv (deriv v) r| ≤ C₀ * r ^ γ ∧ |deriv v r / r| ≤ C₀ * r ^ γ) :
    MemW2pLocRn δ hδ.le (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) := by
  let w : Euc n → ℝ := fun x ↦ v ‖x‖
  have hw1 : ContDiff ℝ 1 w := contDiff_radial_one hv1 hv0
  have hw2 : ContDiffOn ℝ 2 w ({0}ᶜ) := contDiffOn_radial_two_compl_zero hv2
  have hgrad_cont : Continuous (gradient w) :=
    (InnerProductSpace.toDual ℝ (Euc n)).symm.continuous.comp (hw1.continuous_fderiv (by norm_num))
  have hgrad_c1 : ContDiffOn ℝ 1 (gradient w) ({0}ᶜ) :=
    (InnerProductSpace.toDual ℝ (Euc n)).symm.contDiff.comp_contDiffOn
      (hw2.fderiv_of_isOpen isClosed_singleton.isOpen_compl (by norm_num))
  have hgrad0 : gradient w 0 = 0 :=
    gradient_radial_zero one_pos
      (hasDerivWithinAt_zero_of_contDiffOn (by norm_num)
        (hv1.mono Ico_subset_Ici_self) ⟨le_rfl, one_pos⟩
        (by
          have h := (hv1.differentiableOn (by norm_num) 0 self_mem_Ici).hasDerivWithinAt
          rw [hv0] at h
          exact (h.mono Ico_subset_Ici_self).derivWithin
            (uniqueDiffOn_Ico (0 : ℝ) 1 0 ⟨le_rfl, one_pos⟩)))
  have h0_vol : (volume : Measure (Euc n)) ({0} : Set _) = 0 := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; exact measure_singleton 0
  rw [memW2pLocRn_def]
  dsimp only
  have : Fact (1 ≤ ENNReal.ofReal δ) := ⟨by simpa using ENNReal.ofReal_le_ofReal hδ.le⟩
  intro R hR
  let Ω : TopologicalSpace.Opens (Euc n) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  have hfin_ball : IsFiniteMeasure (volume.restrict (Ω : Set (Euc n))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨w₁, hw₁_ae, hgrad_ae⟩ :
      ∃ w₁ : TauCeti.Wkp volume Ω (ENNReal.ofReal δ) 1,
        (TauCeti.Wkp.value 1 w₁ : Euc n → ℝ) =ᵐ[volume.restrict Ω] w ∧
        (TauCeti.Wkp.iteratedGradient 0 w₁ : Euc n → Euc n) =ᵐ[volume.restrict Ω] gradient w := by
    have hmem0 : MemLp (iteratedFDeriv ℝ 0 w) (ENNReal.ofReal δ) (volume.restrict Ω) := by
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc n) R).exists_bound_of_continuousOn
        hw1.continuous.continuousOn
      refine MemLp.of_bound
        ((hw1.continuous_iteratedFDeriv (m := 0) (by norm_num)).aestronglyMeasurable) M ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      rw [norm_iteratedFDeriv_zero]; exact hM x (Metric.ball_subset_closedBall hx)
    have hmem1 : MemLp (iteratedFDeriv ℝ 1 w) (ENNReal.ofReal δ) (volume.restrict Ω) := by
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc n) R).exists_bound_of_continuousOn
        (hw1.continuous_fderiv (by norm_num)).continuousOn
      refine MemLp.of_bound
        ((hw1.continuous_iteratedFDeriv (m := 1) (by norm_num)).aestronglyMeasurable) M ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      rw [norm_iteratedFDeriv_one]; exact hM x (Metric.ball_subset_closedBall hx)
    obtain ⟨w₁, hw₁_eq⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn 1 hw1.contDiffOn
      (fun i hi ↦ by interval_cases i <;> assumption)
    exact ⟨w₁, hw₁_eq, TauCeti.iteratedGradientChain_zero w ▸
      TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 w₁ hw1.contDiffOn hw₁_eq⟩
  let H : Euc n → TauCeti.IteratedGradient (Euc n) 1 := fderiv ℝ (gradient w)
  have hH_cont : ContinuousOn H ({0}ᶜ) :=
    (hgrad_c1.fderiv_of_isOpen isClosed_singleton.isOpen_compl (m := 0) (by norm_num)).continuousOn
  have hH_norm_ne : ∀ x : Euc n, x ≠ 0 →
      ‖H x‖ ≤ 2 * |deriv v ‖x‖ / ‖x‖| + |deriv (deriv v) ‖x‖| := fun x hx ↦ by
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hgv_ev : gradient w =ᶠ[𝓝 x] fun y ↦ (deriv v ‖y‖ / ‖y‖) • y := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy
      exact gradient_radial_of_ne_zero hy
        ((hv2.contDiffAt (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr hy))).differentiableAt
          (by norm_num)).hasDerivAt
    have hdv_d := ((hv2.contDiffAt (isOpen_Ioi.mem_nhds hr)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
    have hdv_diff : DifferentiableAt ℝ (deriv v) ‖x‖ :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt).comp ‖x‖ hdv_d
    have hfd := hgv_ev.fderiv_eq.trans
      (hasFDerivAt_radial_vec_of_ne_zero hx hdv_diff.hasDerivAt).fderiv
    change ‖fderiv ℝ (gradient w) x‖ ≤ _
    rw [hfd]
    have h1 := norm_radial_vec_fderiv_sub_smul_id x hx (deriv (deriv v) ‖x‖) (deriv v ‖x‖ / ‖x‖) 0
    simp only [zero_smul, sub_zero] at h1
    have htri : |deriv (deriv v) ‖x‖ - deriv v ‖x‖ / ‖x‖| ≤
        |deriv (deriv v) ‖x‖| + |deriv v ‖x‖ / ‖x‖| := abs_sub _ _
    linarith
  have hH_memLp : MemLp H (ENNReal.ofReal δ) (volume.restrict Ω) := by
    have hmeas_H : AEStronglyMeasurable H (volume.restrict Ω) := by
      have hm := (hH_cont.mono
        (show Metric.ball (0 : Euc n) R \ {0} ⊆ {0}ᶜ from fun _ hx ↦ hx.2)).aestronglyMeasurable
        (μ := volume) (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet
      rwa [Measure.restrict_congr_set
        (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right h0_vol))] at hm
    let r₁ : ℝ := min (r₀ / 2) (R / 2)
    have hr₁ : 0 < r₁ := lt_min (half_pos hr₀) (half_pos hR)
    have hr₁_lt_r₀ : r₁ < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)
    have hK_ann : IsCompact (Metric.closedBall (0 : Euc n) R \ Metric.ball 0 r₁) :=
      (isCompact_closedBall (0 : Euc n) R).diff Metric.isOpen_ball
    obtain ⟨M₂, hM₂⟩ := hK_ann.exists_bound_of_continuousOn
      (hH_cont.mono fun x hx h0 ↦ hx.2 (by rw [h0]; exact Metric.mem_ball_self hr₁))
    by_cases hγ_neg : γ < 0
    · have hpow := memLp_rpow_coord_on_ball (n := n) hn hR hδ hγ hγ_neg
      have hdom := (hpow.const_mul (3 * C₀)).add (memLp_const (max M₂ 0))
      refine hdom.mono' hmeas_H ?_
      rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
      filter_upwards [compl_mem_ae_iff.mpr h0_vol] with x hx0 hxB
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      by_cases hlt : ‖x‖ < r₁
      · have h1 := hbd ‖x‖ ⟨hnx, hlt.trans hr₁_lt_r₀⟩
        have h2 := hH_norm_ne x hx0
        have h3 : ‖H x‖ ≤ 3 * C₀ * ‖x‖ ^ γ := by linarith
        simp only [Pi.add_apply]
        linarith [le_max_right M₂ 0]
      · push Not at hlt
        have hxA : x ∈ Metric.closedBall (0 : Euc n) R \ Metric.ball 0 r₁ :=
          ⟨Metric.ball_subset_closedBall hxB, fun hm ↦ by
            rw [Metric.mem_ball, dist_zero_right] at hm; linarith⟩
        have h4 : 0 ≤ 3 * C₀ * ‖x‖ ^ γ := by positivity
        simp only [Pi.add_apply]
        linarith [hM₂ x hxA, le_max_left M₂ 0]
    · push Not at hγ_neg
      refine MemLp.of_bound hmeas_H (max (3 * C₀ * r₁ ^ γ) (max M₂ 0)) ?_
      rw [ae_restrict_iff' Ω.isOpen.measurableSet]
      filter_upwards [compl_mem_ae_iff.mpr h0_vol] with x hx0 hxB
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      by_cases hlt : ‖x‖ < r₁
      · have h1 := hbd ‖x‖ ⟨hnx, hlt.trans hr₁_lt_r₀⟩
        have h2 := hH_norm_ne x hx0
        have hpow_le : ‖x‖ ^ γ ≤ r₁ ^ γ := Real.rpow_le_rpow hnx.le hlt.le hγ_neg
        exact (by nlinarith : ‖H x‖ ≤ 3 * C₀ * r₁ ^ γ).trans (le_max_left _ _)
      · push Not at hlt
        have hxA : x ∈ Metric.closedBall (0 : Euc n) R \ Metric.ball 0 r₁ :=
          ⟨Metric.ball_subset_closedBall hxB, fun hm ↦ by
            rw [Metric.mem_ball, dist_zero_right] at hm; linarith⟩
        exact ((hM₂ x hxA).trans (le_max_left _ _)).trans (le_max_right _ _)
  let D := hH_memLp.toLp H
  have hweak_H : TauCeti.HasWeakFDerivOn volume Ω (gradient w) H := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro dir
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    have hloc_g : LocallyIntegrableOn (gradient w) Ω volume :=
      hgrad_cont.locallyIntegrable.locallyIntegrableOn Ω
    have hmem_dir : MemLp (fun x ↦ H x dir) (ENNReal.ofReal δ) (volume.restrict Ω) :=
      ((ContinuousLinearMap.apply ℝ (Euc n) dir).comp_memLp D).ae_eq
        (hH_memLp.coeFn_toLp.mono fun _ hx ↦ congrArg (fun f ↦ f dir) hx)
    have hint_dir : IntegrableOn (fun x ↦ H x dir) Ω volume :=
      hmem_dir.integrable (by simpa using ENNReal.ofReal_le_ofReal hδ.le)
    have hloc_H : LocallyIntegrableOn (fun x ↦ H x dir) Ω volume :=
      hint_dir.locallyIntegrableOn
    refine ⟨inferInstance, hloc_g, hloc_H, fun φ ↦ ?_⟩
    have hφ_diff : Differentiable ℝ (φ : Euc n → ℝ) := φ.contDiff.differentiable (by norm_num)
    let b0 : ContDiffBump (0 : Euc n) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let χ : ℕ → Euc n → ℝ := fun m x ↦ 1 - b0 (((m : ℝ) + 1) • x)
    have hχ_c1 : ∀ m : ℕ, ContDiff ℝ 1 (χ m) := fun m ↦
      contDiff_const.sub ((b0.contDiff (n := 1)).comp (contDiff_const_smul ((m : ℝ) + 1)))
    have hχ_bounds : ∀ m x, 0 ≤ χ m x ∧ χ m x ≤ 1 := fun m x ↦
      ⟨sub_nonneg.mpr b0.le_one, sub_le_self 1 b0.nonneg⟩
    obtain ⟨Cb, hCb0, hCb⟩ : ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ y : Euc n, ‖fderiv ℝ b0 y‖ ≤ Cb := by
      obtain ⟨y₀, hy₀⟩ := ((b0.contDiff (n := 1)).continuous_fderiv
        (by norm_num)).norm.exists_forall_ge_of_hasCompactSupport
        (b0.hasCompactSupport.fderiv ℝ).norm
      exact ⟨max ‖fderiv ℝ b0 y₀‖ 0, le_max_right _ _, fun y ↦ (hy₀ y).trans (le_max_left _ _)⟩
    have hχ_fderiv_le : ∀ m x, ‖fderiv ℝ (χ m) x‖ ≤ ((m : ℝ) + 1) * Cb := fun m x ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h1 : HasFDerivAt (fun y : Euc n ↦ b0 (((m : ℝ) + 1) • y))
          ((fderiv ℝ b0 (((m : ℝ) + 1) • x)).comp
            (((m : ℝ) + 1) • ContinuousLinearMap.id ℝ (Euc n))) x :=
        ((b0.contDiffAt (n := 1)).differentiableAt (by norm_num)).hasFDerivAt.comp x
          (((m : ℝ) + 1) • ContinuousLinearMap.id ℝ (Euc n)).hasFDerivAt
      have hχ_fd : HasFDerivAt (χ m)
          (0 - (fderiv ℝ b0 (((m : ℝ) + 1) • x)).comp
            (((m : ℝ) + 1) • ContinuousLinearMap.id ℝ (Euc n))) x :=
        (hasFDerivAt_const (1 : ℝ) x).sub h1
      rw [hχ_fd.fderiv, zero_sub]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
      change ‖-(fderiv ℝ b0 (((m : ℝ) + 1) • x) (((m : ℝ) + 1) • z))‖ ≤ _
      rw [norm_neg, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hm_pos]
      calc ((m : ℝ) + 1) * ‖fderiv ℝ b0 (((m : ℝ) + 1) • x) z‖
          ≤ ((m : ℝ) + 1) * (‖fderiv ℝ b0 (((m : ℝ) + 1) • x)‖ * ‖z‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((m : ℝ) + 1) * (Cb * ‖z‖) := by gcongr; exact hCb _
        _ = ((m : ℝ) + 1) * Cb * ‖z‖ := by ring
    have hχ_fderiv_zero : ∀ (m : ℕ) (x : Euc n),
        2 / ((m : ℝ) + 1) < ‖x‖ → fderiv ℝ (χ m) x = 0 := fun m x hx ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hev : χ m =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
        have hge : 2 ≤ dist (((m : ℝ) + 1) • y) 0 := by
          rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hm_pos]
          have := (mul_lt_mul_of_pos_left hy hm_pos).le
          rwa [mul_div_cancel₀ _ hm_pos.ne'] at this
        simp [χ, b0.zero_of_le_dist hge]
      rw [hev.fderiv_eq]; exact fderiv_const_apply (1 : ℝ)
    have hld_eq : ∀ x, lineDeriv ℝ (φ : Euc n → ℝ) x dir = fderiv ℝ (φ : Euc n → ℝ) x dir :=
      fun x ↦ ((hφ_diff x).hasFDerivAt.hasLineDerivAt dir).lineDeriv
    have hIBP : ∀ m : ℕ,
        (∫ x, (χ m x * lineDeriv ℝ (φ : Euc n → ℝ) x dir) • gradient w x) +
          (∫ x, (fderiv ℝ (χ m) x dir * (φ : Euc n → ℝ) x) • gradient w x) =
        -∫ x, (χ m x * (φ : Euc n → ℝ) x) • H x dir := fun m ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      let f : Euc n → ℝ := fun x ↦ χ m x * (φ : Euc n → ℝ) x
      have hf_fderiv : ∀ x, fderiv ℝ f x dir =
          χ m x * lineDeriv ℝ (φ : Euc n → ℝ) x dir +
            fderiv ℝ (χ m) x dir * (φ : Euc n → ℝ) x := fun x ↦ by
        have hfd_f : HasFDerivAt f
            (χ m x • fderiv ℝ (φ : Euc n → ℝ) x +
              (φ : Euc n → ℝ) x • fderiv ℝ (χ m) x) x :=
          (((hχ_c1 m).differentiable (by norm_num) x).hasFDerivAt).mul (hφ_diff x).hasFDerivAt
        rw [hfd_f.fderiv, hld_eq x]
        simp [mul_comm]
      have hf_zero_near : ∀ᶠ y in 𝓝 (0 : Euc n), f y = 0 := by
        filter_upwards [Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)]
          with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        have hmem : ((m : ℝ) + 1) • y ∈ Metric.closedBall (0 : Euc n) b0.rIn := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos hm_pos]
          have := mul_le_mul_of_nonneg_left hy.le hm_pos.le
          rwa [mul_one_div_cancel hm_pos.ne'] at this
        simp [f, χ, b0.one_of_mem_closedBall hmem]
      have htsupp_ne0 : ∀ x ∈ tsupport f, x ≠ 0 := fun x hx h0 ↦ by
        subst h0; exact notMem_tsupport_iff_eventuallyEq.mpr hf_zero_near hx
      have hcs_f : HasCompactSupport f := φ.hasCompactSupport.mul_left
      have hf_cont : Continuous f := ((hχ_c1 m).continuous).mul φ.contDiff.continuous
      have h1_int : Integrable (fun x ↦
          (χ m x * lineDeriv ℝ (φ : Euc n → ℝ) x dir) • gradient w x) volume := by
        simp_rw [hld_eq]
        exact ((((hχ_c1 m).continuous).mul ((ContinuousLinearMap.apply ℝ ℝ dir).continuous.comp
          (φ.contDiff.continuous_fderiv (by norm_num)))).smul
            hgrad_cont).integrable_of_hasCompactSupport
          (((φ.hasCompactSupport.fderiv ℝ).comp_left rfl).mul_left.smul_right)
      have h2_int : Integrable (fun x ↦
          (fderiv ℝ (χ m) x dir * (φ : Euc n → ℝ) x) • gradient w x) volume :=
        ((((ContinuousLinearMap.apply ℝ ℝ dir).continuous.comp
          ((hχ_c1 m).continuous_fderiv (by norm_num))).mul φ.contDiff.continuous).smul
            hgrad_cont).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left.smul_right
      have hf'g_int : Integrable (fun x ↦ fderiv ℝ f x dir • gradient w x) volume := by
        have heq : (fun x ↦ fderiv ℝ f x dir • gradient w x) = fun x ↦
            (χ m x * lineDeriv ℝ (φ : Euc n → ℝ) x dir) • gradient w x +
              (fderiv ℝ (χ m) x dir * (φ : Euc n → ℝ) x) • gradient w x :=
          funext fun x ↦ by rw [hf_fderiv x, add_smul]
        rw [heq]; exact h1_int.add h2_int
      have hfg'_int : Integrable (fun x ↦ f x • H x dir) volume := by
        have hc : Continuous (fun x ↦ f x • H x dir) := continuous_iff_continuousAt.mpr fun x ↦ by
          by_cases hx0 : x = 0
          · subst hx0
            have hev0 : (fun y ↦ f y • H y dir) =ᶠ[𝓝 (0 : Euc n)] fun _ ↦ 0 :=
              hf_zero_near.mono fun y hy ↦ by simp [hy]
            exact continuousAt_const.congr hev0.symm
          · exact hf_cont.continuousAt.smul
              (((ContinuousLinearMap.apply ℝ _ dir).continuous.continuousAt).comp
                (hH_cont.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hx0)))
        exact hc.integrable_of_hasCompactSupport hcs_f.smul_right
      have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume) (f := f)
        (g := gradient w) (v := dir) hf'g_int hfg'_int
        ((hf_cont.smul hgrad_cont).integrable_of_hasCompactSupport hcs_f.smul_right)
        (fun x _ ↦ ((hχ_c1 m).differentiable (by norm_num) x).mul (hφ_diff x))
        (fun x hx ↦ (hgrad_c1.contDiffAt
          (isClosed_singleton.isOpen_compl.mem_nhds (htsupp_ne0 x hx))).differentiableAt
          (by norm_num))
      have hneg := congrArg Neg.neg hibp; rw [neg_neg] at hneg
      have hsum : (∫ x, fderiv ℝ f x dir • gradient w x) =
          (∫ x, (χ m x * lineDeriv ℝ (φ : Euc n → ℝ) x dir) • gradient w x) +
          (∫ x, (fderiv ℝ (χ m) x dir * (φ : Euc n → ℝ) x) • gradient w x) := by
        rw [← integral_add h1_int h2_int]; congr 1; funext x; rw [hf_fderiv x, add_smul]
      rw [← hsum, ← hneg]
    have hχ_tendsto : ∀ᵐ x ∂volume, Tendsto (fun m : ℕ ↦ χ m x) atTop (𝓝 1) := by
      filter_upwards [compl_mem_ae_iff.mpr h0_vol] with x hx
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (2 / ‖x‖)) fun m hm ↦ ?_
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hge : 2 ≤ dist (((m : ℝ) + 1) • x) 0 := by
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have h2 : 2 ≤ (m : ℝ) * ‖x‖ := by
          have := mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm)) hnx.le
          rwa [div_mul_cancel₀ _ hnx.ne'] at this
        nlinarith
      simp [χ, b0.zero_of_le_dist hge]
    have hlim_L1 : Tendsto (fun m : ℕ ↦
        ∫ x, (χ m x * lineDeriv ℝ (φ : Euc n → ℝ) x dir) • gradient w x)
        atTop (𝓝 (∫ x, lineDeriv ℝ (φ : Euc n → ℝ) x dir • gradient w x)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ ‖lineDeriv ℝ (φ : Euc n → ℝ) x dir • gradient w x‖)
        (fun m ↦ by
          simp_rw [hld_eq]
          exact ((((hχ_c1 m).continuous).mul ((ContinuousLinearMap.apply ℝ ℝ dir).continuous.comp
            (φ.contDiff.continuous_fderiv (by norm_num)))).smul hgrad_cont).aestronglyMeasurable)
        (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hloc_g φ dir).norm
        (fun m ↦ Filter.Eventually.of_forall fun x ↦ by
          rw [mul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_bounds m x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bounds m x).2) ?_
      filter_upwards [hχ_tendsto] with x hx
      simpa [mul_smul] using hx.smul_const (lineDeriv ℝ (φ : Euc n → ℝ) x dir • gradient w x)
    have hlim_R : Tendsto (fun m : ℕ ↦
        -∫ x, (χ m x * (φ : Euc n → ℝ) x) • H x dir)
        atTop (𝓝 (-∫ x, (φ : Euc n → ℝ) x • H x dir)) := by
      have hφH_int : Integrable (fun x ↦ (φ : Euc n → ℝ) x • H x dir) volume := by
        have hion_K : IntegrableOn (fun x ↦ (φ : Euc n → ℝ) x • H x dir)
            (tsupport (φ : Euc n → ℝ)) volume :=
          ((hloc_H.mono_set φ.tsupport_subset).integrableOn_isCompact
            φ.hasCompactSupport.isCompact).continuousOn_smul
            φ.contDiff.continuous.continuousOn φ.hasCompactSupport.isCompact
        exact (integrableOn_iff_integrable_of_support_subset
          (fun x hx ↦ subset_tsupport _ (fun h0 ↦ hx (by simp [h0])))).mp hion_K
      refine Tendsto.neg (tendsto_integral_of_dominated_convergence
        (fun x ↦ ‖(φ : Euc n → ℝ) x • H x dir‖)
        (fun m ↦ (((hχ_c1 m).continuous).aestronglyMeasurable.smul
          hφH_int.aestronglyMeasurable).congr
            (Filter.Eventually.of_forall fun x ↦ by simp [mul_smul]))
        hφH_int.norm (fun m ↦ Filter.Eventually.of_forall fun x ↦ by
          rw [mul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_bounds m x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bounds m x).2) ?_)
      filter_upwards [hχ_tendsto] with x hx
      simpa [mul_smul] using hx.smul_const ((φ : Euc n → ℝ) x • H x dir)
    have hlim_L2 : Tendsto (fun m : ℕ ↦
        ∫ x, (fderiv ℝ (χ m) x dir * (φ : Euc n → ℝ) x) • gradient w x) atTop (𝓝 0) := by
      obtain ⟨Mφ, hMφ0, hMφ⟩ : ∃ Mφ : ℝ, 0 ≤ Mφ ∧ ∀ x, |(φ : Euc n → ℝ) x| ≤ Mφ := by
        obtain ⟨x₀, hx₀⟩ := φ.contDiff.continuous.norm.exists_forall_ge_of_hasCompactSupport
          φ.hasCompactSupport.norm
        refine ⟨max ‖(φ : Euc n → ℝ) x₀‖ 0, le_max_right _ _, fun x ↦ ?_⟩
        have hx' : |(φ : Euc n → ℝ) x| ≤ ‖(φ : Euc n → ℝ) x₀‖ := by
          simpa [Real.norm_eq_abs] using hx₀ x
        exact hx'.trans (le_max_left _ _)
      rw [Metric.tendsto_atTop]; intro ε hε
      let V1 : ℝ := (volume (Metric.ball (0 : Euc n) 1)).toReal
      have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
      let K_const : ℝ := Cb * ‖dir‖ * Mφ * (2 : ℝ) ^ n * V1
      have hK_nn : 0 ≤ K_const := by positivity
      let η : ℝ := ε / (K_const + 1); have hη : 0 < η := div_pos hε (by linarith)
      obtain ⟨δ₀, hδ₀, hgrad_small⟩ := Metric.continuousAt_iff.mp hgrad_cont.continuousAt η hη
      refine ⟨Nat.ceil (2 / δ₀), fun m hm ↦ ?_⟩
      rw [dist_zero_right]
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      let rm : ℝ := 2 / ((m : ℝ) + 1); have hrm_pos : 0 < rm := by positivity
      have hrm_lt : rm < δ₀ := by
        have h2 : 2 < ((m : ℝ) + 1) * δ₀ := by
          have := mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm)) hδ₀.le
          rw [div_mul_cancel₀ _ hδ₀.ne'] at this; linarith
        exact (div_lt_iff₀ hm_pos).mpr (by linarith)
      have hsupp : ∀ x, x ∉ Metric.closedBall (0 : Euc n) rm →
          (fderiv ℝ (χ m) x dir * (φ : Euc n → ℝ) x) • gradient w x = 0 := fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx; simp [hχ_fderiv_zero m x hx]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
      have hpt : ∀ x ∈ Metric.closedBall (0 : Euc n) rm,
          ‖(fderiv ℝ (χ m) x dir * (φ : Euc n → ℝ) x) • gradient w x‖ ≤
            ((m : ℝ) + 1) * Cb * ‖dir‖ * Mφ * η := fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        have hgx : ‖gradient w x‖ < η := by
          have := hgrad_small (show dist x 0 < δ₀ by
            rw [dist_zero_right]; exact lt_of_le_of_lt hx hrm_lt)
          rwa [hgrad0, dist_zero_right] at this
        have hfd_le : |fderiv ℝ (χ m) x dir| ≤ ((m : ℝ) + 1) * Cb * ‖dir‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hχ_fderiv_le m x) (norm_nonneg dir))
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have hmul1 : |fderiv ℝ (χ m) x dir| * |(φ : Euc n → ℝ) x| ≤
            (((m : ℝ) + 1) * Cb * ‖dir‖) * Mφ :=
          mul_le_mul hfd_le (hMφ x) (abs_nonneg _) (by positivity)
        calc |fderiv ℝ (χ m) x dir| * |(φ : Euc n → ℝ) x| * ‖gradient w x‖
            ≤ ((((m : ℝ) + 1) * Cb * ‖dir‖) * Mφ) * η :=
              mul_le_mul hmul1 hgx.le (norm_nonneg _) (by positivity)
          _ = ((m : ℝ) + 1) * Cb * ‖dir‖ * Mφ * η := by ring
      have hnorm_int := norm_setIntegral_le_of_norm_le_const
        (measure_closedBall_lt_top (μ := volume) (x := (0 : Euc n)) (r := rm)) hpt
      rw [Measure.real, Measure.addHaar_closedBall volume (0 : Euc n) hrm_pos.le,
        finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hrm_pos.le n)] at hnorm_int
      have hrm_pow : ((m : ℝ) + 1) * rm ^ n ≤ (2 : ℝ) ^ n := by
        simp only [rm, div_pow]
        have hsplit : ((m : ℝ) + 1) ^ n = ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
        rw [hsplit, mul_div_assoc', mul_div_mul_left _ _ hm_pos.ne']
        exact div_le_self (by positivity) (one_le_pow₀ (by linarith))
      have hle_final : ((m : ℝ) + 1) * Cb * ‖dir‖ * Mφ * η * (rm ^ n * V1) ≤ K_const * η := by
        calc ((m : ℝ) + 1) * Cb * ‖dir‖ * Mφ * η * (rm ^ n * V1)
            = (Cb * ‖dir‖ * Mφ * V1 * η) * (((m : ℝ) + 1) * rm ^ n) := by ring
          _ ≤ (Cb * ‖dir‖ * Mφ * V1 * η) * (2 : ℝ) ^ n := by gcongr
          _ = K_const * η := by simp only [K_const]; ring
      have hlt_eps : K_const * η < ε := by
        simp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
      exact lt_of_le_of_lt (hnorm_int.trans hle_final) hlt_eps
    have hlim_sum := hlim_L1.add hlim_L2; rw [add_zero] at hlim_sum
    exact tendsto_nhds_unique (by simpa only [hIBP] using hlim_sum) hlim_R
  have hweak_D : TauCeti.HasWeakFDerivOn volume Ω (TauCeti.Wkp.iteratedGradient 0 w₁) D :=
    (hweak_H.congr_ae hgrad_ae.symm).congr_ae_deriv hH_memLp.coeFn_toLp.symm
  exact ⟨TauCeti.Wkp.mk 0 w₁ D hweak_D, by rw [TauCeti.Wkp.value_mk]; exact hw₁_ae⟩

/-! ### 2. $C^1$ Regularity of $|Dw|^{p-2} Dw$ for Radial Solutions -/

/-- If `v ∈ C^1[0, R) ∩ C^2(0, R)` with `v'(0) = 0`, `v' > 0` on `(0, R)`, and both
`(v'(r))^{p-1} / r` and `((v')^{p-1})'(r)` converge to a common limit `L` as `r → 0⁺`, then
`pGrad p (fun x ↦ v ‖x‖)` is `C^1` on `B_R(0)` (equations (4.23)–(4.30)). -/
theorem contDiffOn_pGrad_radial {n : ℕ} {R p : ℝ} (hR : 0 < R) (_hp : 1 < p) {v : ℝ → ℝ}
    (hv1 : ContDiffOn ℝ 1 v (Ico 0 R)) (hv2 : ContDiffOn ℝ 2 v (Ioo 0 R))
    (hv0 : derivWithin v (Ico 0 R) 0 = 0) (hvpos : ∀ r ∈ Ioo 0 R, 0 < deriv v r)
    (hlim : ∃ L : ℝ,
      Tendsto (fun r ↦ (deriv v r) ^ (p - 1) / r) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (fun r ↦ deriv (fun t ↦ (deriv v t) ^ (p - 1)) r) (𝓝[>] 0) (𝓝 L)) :
    ContDiffOn ℝ 1 (pGrad p (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖)) (Metric.ball 0 R) := by
  obtain ⟨L, hlim1, hlim2⟩ := hlim
  have hdv_c1 : ContDiffOn ℝ 1 (deriv v) (Ioo 0 R) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn
      (hv2.fderiv_of_isOpen isOpen_Ioo (by norm_num))
  have hψ_c1 : ContDiffOn ℝ 1 (fun r ↦ (deriv v r) ^ (p - 1)) (Ioo 0 R) := fun r hr ↦
    ((Real.contDiffAt_rpow_const (Or.inl (hvpos r hr).ne')).comp r
      (hdv_c1.contDiffAt (isOpen_Ioo.mem_nhds hr))).contDiffWithinAt
  have hpGrad0 : pGrad p (fun x : Euc n ↦ v ‖x‖) 0 = 0 := by
    have hg0 : gradient (fun x : Euc n ↦ v ‖x‖) 0 = 0 :=
      gradient_radial_zero hR
        (hasDerivWithinAt_zero_of_contDiffOn (by norm_num) hv1 ⟨le_rfl, hR⟩ hv0)
    simp [pGrad_def, hg0]
  have hpGrad_ne : ∀ x ∈ Metric.ball (0 : Euc n) R, x ≠ 0 →
      pGrad p (fun y ↦ v ‖y‖) x = ((deriv v ‖x‖) ^ (p - 1) / ‖x‖) • x := fun x hx hne ↦ by
    have hr : ‖x‖ ∈ Ioo 0 R := ⟨norm_pos_iff.mpr hne, by simpa [Metric.mem_ball] using hx⟩
    exact pGrad_radial_of_pos hne
      ((hv2.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by norm_num)) (hvpos ‖x‖ hr)
  exact contDiffOn_one_radial_vec hR hψ_c1 hpGrad0 hpGrad_ne hlim1 hlim2

/-! ### 3. Cone-Barrier Maximum Principle at the Origin -/

/-- Cone-barrier maximum principle: if `u ∈ C^1(ℝⁿ) ∩ C^2(ℝⁿ \ {0})` (`n ≥ 1`, `p > 1`, `R > 0`)
satisfies `DifferentiableAt ℝ (pGrad p u) x` and `0 < (pHessianMatrix p u x).trace` on
`B_R(0) \ {0}`, then `u` cannot attain its maximum on `B_R(0)` at the origin `0`. -/
theorem no_local_max_at_zero_of_pLaplacian_pos {n : ℕ} (hn : 1 ≤ n) {p R : ℝ}
    (hp : 1 < p) (hR : 0 < R) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu1 : ContDiff ℝ 1 u) (hu2 : ContDiffOn ℝ 2 u ({0}ᶜ))
    (hpos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, x ≠ 0 →
      DifferentiableAt ℝ (pGrad p u) x ∧ 0 < (pHessianMatrix p u x).trace) :
    ¬ (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, u x ≤ u 0) := by
  intro hmax
  by_cases hhit : ∃ x₁ ∈ Metric.ball (0 : Euc n) R, x₁ ≠ 0 ∧ u x₁ = u 0
  · obtain ⟨x₁, hx₁B, hx₁0, hx₁eq⟩ := hhit
    obtain ⟨hdiff_pGrad, htr_pos⟩ := hpos x₁ hx₁B hx₁0
    have hlocmax : IsLocalMax u x₁ := Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hx₁B)
      fun y hy ↦ (hmax y hy).trans_eq hx₁eq.symm
    have hg1 : gradient u x₁ = 0 := by
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ u x₁) = 0
      rw [hlocmax.fderiv_eq_zero, map_zero]
    have hpg1 : pGrad p u x₁ = 0 := by simp [pGrad_def, hg1]
    have hdiag_le : ∀ i : Fin n, pHessianMatrix p u x₁ i i ≤ 0 := fun i ↦ by
      by_contra hlt; push Not at hlt
      let ei : Euc n := EuclideanSpace.single i 1
      let f : ℝ → ℝ := fun t ↦ pGrad p u (x₁ + t • ei) i
      have hf_deriv : HasDerivAt f (pHessianMatrix p u x₁ i i) 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ x₁ + t • ei) ei 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add x₁
        have hclm : HasFDerivAt (fun v : Euc n ↦ v i) (innerSL ℝ ei) (pGrad p u x₁) := by
          have heq : (fun v : Euc n ↦ v i) = fun v ↦ inner ℝ ei v :=
            funext fun v ↦ by simp [ei, EuclideanSpace.inner_single_left]
          rw [heq]; exact (innerSL ℝ ei).hasFDerivAt
        have h1 : HasFDerivAt (fun y ↦ pGrad p u y i)
            ((innerSL ℝ ei).comp (fderiv ℝ (pGrad p u) x₁)) (x₁ + (0 : ℝ) • ei) := by
          rw [zero_smul, add_zero]; exact hclm.comp x₁ hdiff_pGrad.hasFDerivAt
        have h2 := h1.comp_hasDerivAt (0 : ℝ) hline
        have hval : ((innerSL ℝ ei).comp (fderiv ℝ (pGrad p u) x₁)) ei =
            pHessianMatrix p u x₁ i i := by
          simp [pHessianMatrix_apply, ei, EuclideanSpace.inner_single_left]
        exact hval ▸ h2
      have hf0 : f 0 = 0 := by simp [f, hpg1]
      have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t := by
        have hsl := (hasDerivAt_iff_tendsto_slope.mp hf_deriv).mono_left
          (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t ht ↦ ne_of_gt ht))
        filter_upwards [hsl.eventually (lt_mem_nhds hlt), self_mem_nhdsWithin] with t ht ht0
        rw [slope_def_field, hf0, sub_zero, sub_zero] at ht
        exact (div_pos_iff_of_pos_right ht0).mp ht
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_ev
      obtain ⟨δ₁, hδ₁, hδ₁p⟩ := hpos_ev
      obtain ⟨δ₂, hδ₂, hball_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x₁ hx₁B
      let δ := min δ₁ δ₂ / 2; have hδ : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
      let g : ℝ → ℝ := fun t ↦ u (x₁ + t • ei)
      have hg_diff : ∀ t : ℝ, HasDerivAt g (gradient u (x₁ + t • ei) i) t := fun t ↦ by
        have hline : HasDerivAt (fun s : ℝ ↦ x₁ + s • ei) ei t := by
          simpa using ((hasDerivAt_id t).smul_const ei).const_add x₁
        have hcomp := (hu1.differentiable (by norm_num) (x₁ + t • ei)).hasFDerivAt.comp_hasDerivAt
          t hline
        have hinner : inner ℝ (gradient u (x₁ + t • ei)) ei = fderiv ℝ u (x₁ + t • ei) ei := by
          change inner ℝ ((InnerProductSpace.toDual ℝ _).symm (fderiv ℝ u (x₁ + t • ei))) ei = _
          exact InnerProductSpace.toDual_symm_apply
        rw [EuclideanSpace.inner_single_right] at hinner
        exact (show fderiv ℝ u (x₁ + t • ei) ei = gradient u (x₁ + t • ei) i by
          simpa [ei] using hinner.symm) ▸ hcomp
      obtain ⟨t, ht, hslope⟩ := exists_deriv_eq_slope g hδ
        (fun t _ ↦ (hg_diff t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg_diff t).differentiableAt.differentiableWithinAt)
      have hδ_lt1 : δ < δ₁ := by dsimp only [δ]; linarith [min_le_left δ₁ δ₂]
      have hδ_lt2 : δ < δ₂ := by dsimp only [δ]; linarith [min_le_right δ₁ δ₂]
      have hδ_mem : x₁ + δ • ei ∈ Metric.ball (0 : Euc n) R := by
        refine hball_sub ?_
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hδ, show ‖ei‖ = 1 by simp [ei], mul_one]; exact hδ_lt2
      have hgt_le : gradient u (x₁ + t • ei) i ≤ 0 := by
        rw [← (hg_diff t).deriv, hslope, sub_zero]
        exact div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (by simpa [g, hx₁eq] using hmax (x₁ + δ • ei) hδ_mem)) hδ.le
      have hft_le : f t ≤ 0 := by
        simp only [f, pGrad_def]; split_ifs
        · simp
        · simp only [PiLp.smul_apply, smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg _) _) hgt_le
      have hft_pos : 0 < f t := hδ₁p (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans hδ_lt1) ht.1
      linarith
    exact not_le_of_gt htr_pos (Finset.sum_nonpos fun i _ ↦ hdiag_le i)
  · push Not at hhit
    let r₀ : ℝ := R / 2; have hr₀ : 0 < r₀ := half_pos hR; have hr₀_lt : r₀ < R := half_lt_self hR
    let e0 : Euc n := EuclideanSpace.single ⟨0, hn⟩ 1
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have hS_ne : (Metric.sphere (0 : Euc n) r₀).Nonempty :=
      ⟨r₀ • e0, by simp [norm_smul, abs_of_pos hr₀, he0_norm]⟩
    obtain ⟨y₀, hy₀S, hy₀max⟩ := (isCompact_sphere (0 : Euc n) r₀).exists_isMaxOn
      hS_ne hu1.continuous.continuousOn
    have hy₀B : y₀ ∈ Metric.ball (0 : Euc n) R := by
      rw [Metric.mem_sphere, dist_zero_right] at hy₀S
      rw [Metric.mem_ball, dist_zero_right, hy₀S]; exact hr₀_lt
    have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hy₀S; linarith
    have hm₀_lt : u y₀ < u 0 := lt_of_le_of_ne (hmax y₀ hy₀B) (hhit y₀ hy₀B hy₀_ne)
    let η : ℝ := (u 0 - u y₀) / (2 * r₀)
    have hη : 0 < η := div_pos (sub_pos.mpr hm₀_lt) (by positivity)
    let φ : Euc n → ℝ := fun x ↦ u 0 - η * ‖x‖; let hfun : Euc n → ℝ := fun x ↦ u x - φ x
    have hh_cont : Continuous hfun :=
      hu1.continuous.sub (continuous_const.sub (continuous_const.mul continuous_norm))
    obtain ⟨x₂, hx₂K, hx₂max⟩ := (isCompact_closedBall (0 : Euc n) r₀).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self hr₀.le⟩ hh_cont.continuousOn
    have hloc0 : IsLocalMax u 0 :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)) hmax
    have hfd0 : HasFDerivAt u 0 0 := hloc0.fderiv_eq_zero ▸
      (hu1.differentiable (by norm_num) 0).hasFDerivAt
    have hpos_max : 0 < hfun x₂ := by
      have ho := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hfd0)
        (half_pos hη)
      rw [Metric.eventually_nhds_iff] at ho; obtain ⟨δ, hδ, hδp⟩ := ho
      let t := min (δ / 2) r₀; have ht : 0 < t := lt_min (half_pos hδ) hr₀
      have hte_mem : t • e0 ∈ Metric.closedBall (0 : Euc n) r₀ := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht, he0_norm, mul_one]; exact min_le_right _ _
      have hbd := hδp (show dist (t • e0) 0 < δ by
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht, he0_norm, mul_one]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
      simp only [zero_add, zero_apply, sub_zero, Real.norm_eq_abs,
        norm_smul, abs_of_pos ht, he0_norm, mul_one] at hbd
      have hneg : -(η / 2 * t) ≤ u (t • e0) - u 0 := (abs_le.mp hbd).1
      have hval : 0 < hfun (t • e0) := by
        simp only [hfun, φ, norm_smul, Real.norm_eq_abs, abs_of_pos ht, he0_norm, mul_one]
        nlinarith [mul_pos hη ht]
      exact lt_of_lt_of_le hval (hx₂max hte_mem)
    have hx₂0 : x₂ ≠ 0 := fun h0 ↦ by subst h0; simp [hfun, φ] at hpos_max
    have hx₂_lt : ‖x₂‖ < r₀ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx₂K
      refine lt_of_le_of_ne hx₂K fun heq ↦ ?_
      have hux₂ : u x₂ ≤ u y₀ := hy₀max (by rw [Metric.mem_sphere, dist_zero_right]; exact heq)
      have hηr : η * r₀ = (u 0 - u y₀) / 2 := by simp only [η]; field_simp [hr₀.ne']
      have hlt0 : hfun x₂ < 0 := by simp only [hfun, φ, heq]; linarith
      linarith
    have hx₂B : x₂ ∈ Metric.ball (0 : Euc n) R := by rw [Metric.mem_ball, dist_zero_right]; linarith
    have hloc_h : IsLocalMax hfun x₂ :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds (show x₂ ∈ Metric.ball 0 r₀ by
        rw [Metric.mem_ball, dist_zero_right]; exact hx₂_lt))
        fun y hy ↦ hx₂max (Metric.ball_subset_closedBall hy)
    have hu_c2 := hu2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx₂0)
    have hφ_c2 : ContDiffAt ℝ 2 φ x₂ :=
      contDiffAt_const.sub (contDiffAt_const.mul ((contDiffAt_norm ℝ hx₂0).of_le le_top))
    have hlin_deriv : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ u 0 - η * s) (-η) r := fun r ↦ by
      simpa using ((hasDerivAt_id r).const_mul η).const_sub (u 0)
    have hgφ : gradient φ x₂ = (-η / ‖x₂‖) • x₂ := gradient_radial_of_ne_zero hx₂0 (hlin_deriv ‖x₂‖)
    have hgφ_ne : gradient φ x₂ ≠ 0 := by
      rw [hgφ]
      exact smul_ne_zero (div_ne_zero (neg_ne_zero.mpr hη.ne') (norm_ne_zero_iff.mpr hx₂0)) hx₂0
    obtain ⟨hgeq, hH_psd⟩ := gradient_eq_and_hessianMatrix_sub_psd_of_isLocalMax hu_c2 hφ_c2 hloc_h
    obtain ⟨_, _, _, hchar_u⟩ := pHessianMatrix_similar_symm hp hu_c2 (hgeq ▸ hgφ_ne)
    obtain ⟨_, _, _, hchar_φ⟩ := pHessianMatrix_similar_symm hp hφ_c2 hgφ_ne
    set A := pGradJacSqrt p (gradient φ x₂)
    set Su := A * TauCeti.PDE.hessianMatrix u x₂ * A
    set Sφ := A * TauCeti.PDE.hessianMatrix φ x₂ * A
    have hA_symm : Aᵀ = A := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        pGradJacSqrt_isHermitian p (gradient φ x₂)
    have hS_psd : ∀ ξ : Fin n → ℝ, 0 ≤ ξ ⬝ᵥ ((Sφ - Su) *ᵥ ξ) := fun ξ ↦ by
      have hdiff : Sφ - Su =
          A * (TauCeti.PDE.hessianMatrix φ x₂ - TauCeti.PDE.hessianMatrix u x₂) * A := by
        simp only [Sφ, Su, Matrix.mul_sub, Matrix.sub_mul]
      rw [hdiff, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        show ξ ᵥ* A = A *ᵥ ξ by rw [← hA_symm, Matrix.vecMul_transpose, hA_symm],
        ← Matrix.mulVec_mulVec]
      exact hH_psd (A *ᵥ ξ)
    have htr_le : (pHessianMatrix p u x₂).trace ≤ (pHessianMatrix p φ x₂).trace := by
      have htr_u : (pHessianMatrix p u x₂).trace = Su.trace := by
        rw [← TauCeti.PDE.elemSymmMatrix_one hn, ← TauCeti.PDE.elemSymmMatrix_one hn]
        simp only [TauCeti.PDE.elemSymmMatrix_def, hgeq, A, Su, hchar_u]
      have htr_φ : (pHessianMatrix p φ x₂).trace = Sφ.trace := by
        rw [← TauCeti.PDE.elemSymmMatrix_one hn, ← TauCeti.PDE.elemSymmMatrix_one hn]
        simp only [TauCeti.PDE.elemSymmMatrix_def, hchar_φ]
      rw [htr_u, htr_φ]
      have hdiff_nn : 0 ≤ (Sφ - Su).trace := Finset.sum_nonneg fun i _ ↦ by
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hS_psd (Pi.single i 1)
      rw [Matrix.trace_sub] at hdiff_nn; linarith
    have htr_φ_le : (pHessianMatrix p φ x₂).trace ≤ 0 := by
      have hpGrad_φ : pGrad p φ =ᶠ[𝓝 x₂] fun y ↦ (-(η ^ (p - 1)) / ‖y‖) • y := by
        filter_upwards [continuousAt_id.eventually_ne hx₂0] with y hy
        have hy' : y ≠ 0 := hy; have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy'
        have hgy : gradient φ y = (-η / ‖y‖) • y := gradient_radial_of_ne_zero hy' (hlin_deriv ‖y‖)
        have hngy : ‖gradient φ y‖ = η := by
          rw [hgy, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hη, abs_of_pos hny,
            div_mul_cancel₀ _ hny.ne']
        have hgy_ne : gradient φ y ≠ 0 := by rw [← norm_ne_zero_iff, hngy]; exact hη.ne'
        rw [pGrad_def]; simp only [hgy_ne, ↓reduceIte]
        rw [hngy, hgy, smul_smul, mul_div_assoc', mul_neg, rpow_sub_two_mul_sob hη, neg_div]
      have hfd := hpGrad_φ.fderiv_eq.trans
        (hasFDerivAt_radial_vec_of_ne_zero hx₂0 (hasDerivAt_const ‖x₂‖ (-(η ^ (p - 1))))).fderiv
      have htr_eq : (pHessianMatrix p φ x₂).trace = -((n : ℝ) - 1) * η ^ (p - 1) / ‖x₂‖ := by
        simp only [Matrix.trace, Matrix.diag, pHessianMatrix_apply, hfd, add_apply, smul_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_right,
          zero_sub, Finset.sum_add_distrib]
        have h1 : ∑ i : Fin n, -η ^ (p - 1) / ‖x₂‖ * (EuclideanSpace.single i (1 : ℝ)).ofLp i =
            -(n : ℝ) * η ^ (p - 1) / ‖x₂‖ := by
          have hsing : ∀ i : Fin n, (EuclideanSpace.single i (1 : ℝ)).ofLp i = 1 := fun i ↦ by
            change Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ) i = 1; simp
          simp only [hsing, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; ring
        have h2 : ∑ i : Fin n, -(-η ^ (p - 1) / ‖x₂‖) / ‖x₂‖ ^ 2 *
            (1 * (starRingEnd ℝ) (x₂ i)) * x₂ i = η ^ (p - 1) / ‖x₂‖ := by
          have hnorm_sq : ∑ i : Fin n, (x₂ i) ^ 2 = ‖x₂‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
          calc ∑ i : Fin n, -(-η ^ (p - 1) / ‖x₂‖) / ‖x₂‖ ^ 2 *
                  (1 * (starRingEnd ℝ) (x₂ i)) * x₂ i
              = (η ^ (p - 1) / ‖x₂‖ / ‖x₂‖ ^ 2) * ∑ i : Fin n, (x₂ i) ^ 2 := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp; ring
            _ = η ^ (p - 1) / ‖x₂‖ := by
                  rw [hnorm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₂0))]
        rw [h1, h2]; ring
      rw [htr_eq, neg_mul, neg_div]
      exact neg_nonpos.mpr (div_nonneg
        (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) (Real.rpow_nonneg hη.le _))
        (norm_nonneg x₂))
    linarith [(hpos x₂ hx₂B hx₂0).2]

end Papers.arxiv_2601_05550
