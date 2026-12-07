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

public import Papers.arxiv_2601_05550.KHessian

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2601_05550.CauchyScalingKO
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Singular $W^{2,\delta}_{\mathrm{loc}}$ Counterexample (`arXiv:2601.05550`)

Formalizes the counterexample `singular_subsol_without_C1_counterexample` proving that omitting
`ContDiff ℝ 1 u` (`u ∈ C^1(ℝⁿ)`) from the singular `W^{2, δ}_{loc}(ℝⁿ)` subsolution class refutes
the literal statements of Lemma 4.1(ii), Lemma 4.2(ii), Theorem 4.1(ii), Lemma 5.1(ii),
Lemma 5.2(ii), and Theorem 5.1(ii).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2601_05550

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma memLp_rpow_fin2_on_ball {R δ γ : ℝ}
    (hR : 0 < R) (hδ : 1 < δ) (hγ : -2 < δ * γ) (hγ_neg : γ < 0) :
    MemLp (fun x : Euc 2 ↦ ‖x‖ ^ γ) (ENNReal.ofReal δ) (volume.restrict (Metric.ball 0 R)) := by
  let g : Euc 2 → ℝ := fun x ↦ ‖x‖ ^ γ
  have h0_vol : (volume : Measure (Euc 2)) ({0} : Set _) = 0 := measure_singleton 0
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
  let box : Set (Euc 2) := {x | ∀ i : Fin 2, x i ∈ Icc (-R) R}
  have hsub : Metric.ball (0 : Euc 2) R ⊆ box := fun x hx i ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hxi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    exact abs_le.mp (hxi.trans hx.le)
  have hcoord_zero : ∀ i : Fin 2, (volume : Measure (Euc 2)) {x : Euc 2 | x i = 0} = 0 := fun i ↦ by
    let L : Euc 2 →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    refine Measure.addHaar_submodule volume (LinearMap.ker L) fun htop ↦ ?_
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    have h1 : Pi.single (M := fun _ : Fin 2 ↦ ℝ) i (1 : ℝ) i = 0 := hmem
    simp at h1
  let e : ℝ := δ * γ / 2
  have hle_prod : ∀ᵐ (x : Euc 2) ∂(volume.restrict (Metric.ball 0 R)),
      ‖g x‖ₑ ^ δ ≤ ENNReal.ofReal (|x 0| ^ e) * ENNReal.ofReal (|x 1| ^ e) := by
    have hae0 : ∀ᵐ (x : Euc 2) ∂(volume.restrict (Metric.ball 0 R)), x 0 ≠ 0 := by
      rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
      filter_upwards [compl_mem_ae_iff.mpr (hcoord_zero 0)] with x hx _; exact hx
    have hae1 : ∀ᵐ (x : Euc 2) ∂(volume.restrict (Metric.ball 0 R)), x 1 ≠ 0 := by
      rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
      filter_upwards [compl_mem_ae_iff.mpr (hcoord_zero 1)] with x hx _; exact hx
    filter_upwards [hae0.and hae1] with x ⟨hx0, hx1⟩
    have hnn : 0 ≤ ‖x‖ ^ γ := Real.rpow_nonneg (norm_nonneg x) γ
    have hnsq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hamgm : |x 0| * |x 1| ≤ ‖x‖ ^ 2 := by
      have hsq : 0 ≤ (|x 0| - |x 1|) ^ 2 := sq_nonneg _
      have h0 : |x 0| ^ 2 = (x 0) ^ 2 := sq_abs _
      have h1 : |x 1| ^ 2 = (x 1) ^ 2 := sq_abs _
      nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
    have hsqrt : |x 0| ^ ((1 : ℝ) / 2) * |x 1| ^ ((1 : ℝ) / 2) ≤ ‖x‖ := by
      rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      calc (|x 0| * |x 1|) ^ ((1 : ℝ) / 2)
          ≤ (‖x‖ ^ 2) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hamgm (by norm_num)
        _ = ‖x‖ := by
            rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]; norm_num
    have hprod_pos : 0 < |x 0| ^ ((1 : ℝ) / 2) * |x 1| ^ ((1 : ℝ) / 2) :=
      mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hx0) _)
        (Real.rpow_pos_of_pos (abs_pos.mpr hx1) _)
    have hpow_le : ‖x‖ ^ (δ * γ) ≤ |x 0| ^ e * |x 1| ^ e := by
      calc ‖x‖ ^ (δ * γ)
          ≤ (|x 0| ^ ((1 : ℝ) / 2) * |x 1| ^ ((1 : ℝ) / 2)) ^ (δ * γ) :=
            Real.rpow_le_rpow_of_nonpos hprod_pos hsqrt
              (mul_nonpos_of_nonneg_of_nonpos hδ_pos.le hγ_neg.le)
        _ = (|x 0| ^ ((1 : ℝ) / 2)) ^ (δ * γ) * (|x 1| ^ ((1 : ℝ) / 2)) ^ (δ * γ) :=
            Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
        _ = |x 0| ^ e * |x 1| ^ e := by
            rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
            simp only [e]; congr 2 <;> ring
    rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn hδ_pos.le,
      ← Real.rpow_mul (norm_nonneg x), mul_comm γ δ,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal hpow_le
  refine ne_of_lt (lt_of_le_of_lt
    ((lintegral_mono_ae hle_prod).trans (lintegral_mono_set hsub)) ?_)
  have he := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  let boxPi : Set (Fin 2 → ℝ) := Set.univ.pi (fun _ : Fin 2 ↦ Icc (-R) R)
  have hbox_meas : MeasurableSet box := by
    have heq : box = ⋂ i : Fin 2, (fun x : Euc 2 ↦ x i) ⁻¹' Icc (-R) R := by ext x; simp [box]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage
      (EuclideanSpace.proj i).continuous.measurable
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ⁻¹' box = boxPi := by
    ext y; simp [box, boxPi, Pi.le_def, forall_and]
  have hm1 : Measurable (fun t : ℝ ↦ ENNReal.ofReal (|t| ^ e)) :=
    (continuous_abs.measurable.pow_const e).ennreal_ofReal
  have hm_prod : Measurable (fun x : Euc 2 ↦
      ENNReal.ofReal (|x 0| ^ e) * ENNReal.ofReal (|x 1| ^ e)) :=
    (hm1.comp (EuclideanSpace.proj 0).continuous.measurable).mul
      (hm1.comp (EuclideanSpace.proj 1).continuous.measurable)
  have hmap : ∫⁻ (x : Euc 2) in box,
        ENNReal.ofReal (|x 0| ^ e) * ENNReal.ofReal (|x 1| ^ e) =
      ∫⁻ (y : Fin 2 → ℝ) in boxPi,
        ENNReal.ofReal (|y 0| ^ e) * ENNReal.ofReal (|y 1| ^ e) := by
    rw [← hpre, ← (he.restrict_preimage hbox_meas).lintegral_comp
      (f := fun x : Euc 2 ↦ ENNReal.ofReal (|x 0| ^ e) * ENNReal.ofReal (|x 1| ^ e)) hm_prod]; rfl
  rw [hmap, show volume.restrict boxPi =
      Measure.pi (fun _ : Fin 2 ↦ (volume : Measure ℝ).restrict (Icc (-R) R)) by
    simp only [boxPi, volume_pi, Measure.restrict_pi_pi]]
  let μ1 : Measure ℝ := (volume : Measure ℝ).restrict (Icc (-R) R)
  have : IsFiniteMeasure μ1 := ⟨by simp [μ1, Real.volume_Icc]⟩
  have hmp2 := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ μ1) 0
  have hmp1 := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 1 ↦ μ1) 0
  have hm_pair : Measurable (fun z : ℝ × (Fin 1 → ℝ) ↦
      ENNReal.ofReal (|z.1| ^ e) * ENNReal.ofReal (|z.2 0| ^ e)) :=
    (hm1.comp measurable_fst).mul (hm1.comp ((measurable_pi_apply (0 : Fin 1)).comp measurable_snd))
  have hstep2 : ∫⁻ y : Fin 2 → ℝ,
        ENNReal.ofReal (|y 0| ^ e) * ENNReal.ofReal (|y 1| ^ e) ∂(Measure.pi fun _ ↦ μ1) =
      ∫⁻ z : ℝ × (Fin 1 → ℝ),
        ENNReal.ofReal (|z.1| ^ e) * ENNReal.ofReal (|z.2 0| ^ e)
          ∂(μ1.prod (Measure.pi fun _ ↦ μ1)) := by
    rw [← hmp2.lintegral_comp
      (f := fun z : ℝ × (Fin 1 → ℝ) ↦
        ENNReal.ofReal (|z.1| ^ e) * ENNReal.ofReal (|z.2 0| ^ e)) hm_pair]; rfl
  have hstep1 : ∫⁻ b : Fin 1 → ℝ, ENNReal.ofReal (|b 0| ^ e) ∂(Measure.pi fun _ ↦ μ1) =
      ∫⁻ t : ℝ, ENNReal.ofReal (|t| ^ e) ∂μ1 := by
    have hm1p : Measurable (fun z : ℝ × (Fin 0 → ℝ) ↦ ENNReal.ofReal (|z.1| ^ e)) :=
      hm1.comp measurable_fst
    have hc : ∫⁻ b : Fin 1 → ℝ, ENNReal.ofReal (|b 0| ^ e) ∂(Measure.pi fun _ ↦ μ1) =
        ∫⁻ z : ℝ × (Fin 0 → ℝ), ENNReal.ofReal (|z.1| ^ e)
          ∂(μ1.prod (Measure.pi fun _ ↦ μ1)) := by
      rw [← hmp1.lintegral_comp (f := fun z : ℝ × (Fin 0 → ℝ) ↦ ENNReal.ofReal (|z.1| ^ e)) hm1p]
      rfl
    rw [hc, MeasureTheory.lintegral_prod _ hm1p.aemeasurable]
    simp [lintegral_const]
  rw [hstep2, MeasureTheory.lintegral_prod _ hm_pair.aemeasurable]
  have hm_pi1 : Measurable (fun b : Fin 1 → ℝ ↦ ENNReal.ofReal (|b 0| ^ e)) :=
    hm1.comp (measurable_pi_apply (0 : Fin 1))
  simp_rw [lintegral_const_mul _ hm_pi1, hstep1]
  rw [lintegral_mul_const _ hm1]
  have h1d : ∫⁻ t : ℝ, ENNReal.ofReal (|t| ^ e) ∂μ1 < ⊤ := by
    have he_gt : -1 < e := by simp only [e]; linarith
    have hint : IntervalIntegrable (fun t : ℝ ↦ |t| ^ e) volume (-R) R := by
      have h1 : IntervalIntegrable (fun t : ℝ ↦ |t| ^ e) volume 0 R :=
        (intervalIntegral.intervalIntegrable_rpow' he_gt).congr_ae
          ((ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun t ht ↦ by
            rw [Set.uIoc_of_le hR.le] at ht; dsimp only; rw [abs_of_pos ht.1]))
      have h2 : IntervalIntegrable (fun t : ℝ ↦ |t| ^ e) volume (-R) 0 := by
        simpa [zero_sub, abs_neg] using (h1.comp_sub_left 0).symm
      exact h2.trans h1
    have hion : IntegrableOn (fun t : ℝ ↦ |t| ^ e) (Icc (-R) R) volume := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hint
    simpa [μ1, HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)]
      using hion.2
  exact ENNReal.mul_lt_top h1d h1d

private lemma hasWeakFDerivOn_punctured_zero_fin2 {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {R : ℝ}
    {F : Euc 2 → G} {DF : Euc 2 → (Euc 2 →L[ℝ] G)}
    (hF_c1 : ContDiffOn ℝ 1 F ({0}ᶜ))
    (hDF_eq : ∀ x : Euc 2, x ≠ 0 → fderiv ℝ F x = DF x)
    (hloc_F : LocallyIntegrableOn F (Metric.ball 0 R) volume)
    (hloc_DF : LocallyIntegrableOn DF (Metric.ball 0 R) volume)
    (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Euc 2, x ≠ 0 → ‖x‖ ≤ 2 →
      ‖F x‖ ≤ C * (1 + ‖x‖ ^ (-(1 / 2 : ℝ)))) :
    TauCeti.HasWeakFDerivOn volume ⟨Metric.ball (0 : Euc 2) R, Metric.isOpen_ball⟩ F DF := by
  let Ω : TopologicalSpace.Opens (Euc 2) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  have h0_vol : (volume : Measure (Euc 2)) ({0} : Set _) = 0 := measure_singleton 0
  have hDF_cont : ContinuousOn DF ({0}ᶜ) := by
    have hfc := (hF_c1.fderiv_of_isOpen isClosed_singleton.isOpen_compl (m := 0)
      (by norm_num)).continuousOn
    exact hfc.congr fun x hx ↦ (hDF_eq x hx).symm
  rw [TauCeti.hasWeakFDerivOn_iff]; intro dir
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  have hloc_DF_dir : LocallyIntegrableOn (fun x ↦ DF x dir) Ω volume := fun x hx ↦ by
    obtain ⟨s, hs, hint⟩ := hloc_DF x hx
    exact ⟨s, hs, (ContinuousLinearMap.apply ℝ G dir).integrable_comp hint⟩
  refine ⟨inferInstance, hloc_F, hloc_DF_dir, fun φ ↦ ?_⟩
  have hφ_diff : Differentiable ℝ (φ : Euc 2 → ℝ) := φ.contDiff.differentiable (by norm_num)
  let b0 : ContDiffBump (0 : Euc 2) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let χ : ℕ → Euc 2 → ℝ := fun m x ↦ 1 - b0 (((m : ℝ) + 1) • x)
  have hχ_c1 : ∀ m : ℕ, ContDiff ℝ 1 (χ m) := fun m ↦
    contDiff_const.sub ((b0.contDiff (n := 1)).comp (contDiff_const_smul ((m : ℝ) + 1)))
  have hχ_bounds : ∀ m x, 0 ≤ χ m x ∧ χ m x ≤ 1 := fun m x ↦
    ⟨sub_nonneg.mpr b0.le_one, sub_le_self 1 b0.nonneg⟩
  obtain ⟨Cb, hCb0, hCb⟩ : ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ y : Euc 2, ‖fderiv ℝ b0 y‖ ≤ Cb := by
    obtain ⟨y₀, hy₀⟩ := ((b0.contDiff (n := 1)).continuous_fderiv
      (by norm_num)).norm.exists_forall_ge_of_hasCompactSupport
      (b0.hasCompactSupport.fderiv ℝ).norm
    exact ⟨max ‖fderiv ℝ b0 y₀‖ 0, le_max_right _ _, fun y ↦ (hy₀ y).trans (le_max_left _ _)⟩
  have hχ_fderiv_le : ∀ m x, ‖fderiv ℝ (χ m) x‖ ≤ ((m : ℝ) + 1) * Cb := fun m x ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 : HasFDerivAt (fun y : Euc 2 ↦ b0 (((m : ℝ) + 1) • y))
        ((fderiv ℝ b0 (((m : ℝ) + 1) • x)).comp
          (((m : ℝ) + 1) • ContinuousLinearMap.id ℝ (Euc 2))) x :=
      ((b0.contDiffAt (n := 1)).differentiableAt (by norm_num)).hasFDerivAt.comp x
        (((m : ℝ) + 1) • ContinuousLinearMap.id ℝ (Euc 2)).hasFDerivAt
    have hχ_fd : HasFDerivAt (χ m)
        (0 - (fderiv ℝ b0 (((m : ℝ) + 1) • x)).comp
          (((m : ℝ) + 1) • ContinuousLinearMap.id ℝ (Euc 2))) x :=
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
  have hχ_zero_near : ∀ m : ℕ, ∀ᶠ y in 𝓝 (0 : Euc 2), χ m y = 0 := fun m ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    filter_upwards [Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)]
      with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hmem : ((m : ℝ) + 1) • y ∈ Metric.closedBall (0 : Euc 2) b0.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hm_pos]
      have := mul_le_mul_of_nonneg_left hy.le hm_pos.le
      rwa [mul_one_div_cancel hm_pos.ne'] at this
    simp [χ, b0.one_of_mem_closedBall hmem]
  have hχ_fderiv_zero_in : ∀ (m : ℕ) (x : Euc 2),
      ‖x‖ < 1 / ((m : ℝ) + 1) → fderiv ℝ (χ m) x = 0 := fun m x hx ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hev : χ m =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      have hmem : ((m : ℝ) + 1) • y ∈ Metric.closedBall (0 : Euc 2) b0.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hm_pos]
        have := mul_le_mul_of_nonneg_left hy.le hm_pos.le
        rwa [mul_one_div_cancel hm_pos.ne'] at this
      simp [χ, b0.one_of_mem_closedBall hmem]
    rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
  have hχ_fderiv_zero_out : ∀ (m : ℕ) (x : Euc 2),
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
  have hld_eq : ∀ x, lineDeriv ℝ (φ : Euc 2 → ℝ) x dir = fderiv ℝ (φ : Euc 2 → ℝ) x dir :=
    fun x ↦ ((hφ_diff x).hasFDerivAt.hasLineDerivAt dir).lineDeriv
  have hIBP : ∀ m : ℕ,
      (∫ x, (χ m x * lineDeriv ℝ (φ : Euc 2 → ℝ) x dir) • F x) +
        (∫ x, (fderiv ℝ (χ m) x dir * (φ : Euc 2 → ℝ) x) • F x) =
      -∫ x, (χ m x * (φ : Euc 2 → ℝ) x) • DF x dir := fun m ↦ by
    let f : Euc 2 → ℝ := fun x ↦ χ m x * (φ : Euc 2 → ℝ) x
    have hf_fderiv : ∀ x, fderiv ℝ f x dir =
        χ m x * lineDeriv ℝ (φ : Euc 2 → ℝ) x dir +
          fderiv ℝ (χ m) x dir * (φ : Euc 2 → ℝ) x := fun x ↦ by
      have hfd_f : HasFDerivAt f
          (χ m x • fderiv ℝ (φ : Euc 2 → ℝ) x +
            (φ : Euc 2 → ℝ) x • fderiv ℝ (χ m) x) x :=
        (((hχ_c1 m).differentiable (by norm_num) x).hasFDerivAt).mul (hφ_diff x).hasFDerivAt
      rw [hfd_f.fderiv, hld_eq x]; simp [mul_comm]
    have hf_zero_near : ∀ᶠ y in 𝓝 (0 : Euc 2), f y = 0 :=
      (hχ_zero_near m).mono fun y hy ↦ by simp [f, hy]
    have htsupp_ne0 : ∀ x ∈ tsupport f, x ≠ 0 := fun x hx h0 ↦ by
      subst h0; exact notMem_tsupport_iff_eventuallyEq.mpr hf_zero_near hx
    have hcs_f : HasCompactSupport f := φ.hasCompactSupport.mul_left
    have hf_cont : Continuous f := ((hχ_c1 m).continuous).mul φ.contDiff.continuous
    have hcont_smul_F : ∀ {h : Euc 2 → ℝ}, Continuous h →
        (∀ᶠ y in 𝓝 (0 : Euc 2), h y = 0) → Continuous (fun x ↦ h x • F x) := fun {h} hh h0 ↦
      continuous_iff_continuousAt.mpr fun x ↦ by
        by_cases hx0 : x = 0
        · subst hx0
          have hev : (fun _ : Euc 2 ↦ (0 : G)) =ᶠ[𝓝 (0 : Euc 2)] fun y ↦ h y • F y :=
            h0.mono fun y hy ↦ by simp [hy]
          exact continuousAt_const.congr hev
        · exact hh.continuousAt.smul
            (hF_c1.continuousOn.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hx0))
    have h1_int : Integrable (fun x ↦
        (χ m x * lineDeriv ℝ (φ : Euc 2 → ℝ) x dir) • F x) volume := by
      simp_rw [hld_eq]
      refine (hcont_smul_F
        (((hχ_c1 m).continuous).mul ((ContinuousLinearMap.apply ℝ ℝ dir).continuous.comp
          (φ.contDiff.continuous_fderiv (by norm_num))))
        ((hχ_zero_near m).mono fun y hy ↦ by simp [hy])).integrable_of_hasCompactSupport
        (((φ.hasCompactSupport.fderiv ℝ).comp_left rfl).mul_left.smul_right)
    have h2_int : Integrable (fun x ↦
        (fderiv ℝ (χ m) x dir * (φ : Euc 2 → ℝ) x) • F x) volume := by
      have hfd0 : ∀ᶠ y in 𝓝 (0 : Euc 2), fderiv ℝ (χ m) y dir * (φ : Euc 2 → ℝ) y = 0 := by
        filter_upwards [Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)]
          with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        rw [hχ_fderiv_zero_in m y hy]; simp
      exact (hcont_smul_F
        (((ContinuousLinearMap.apply ℝ ℝ dir).continuous.comp
          ((hχ_c1 m).continuous_fderiv (by norm_num))).mul φ.contDiff.continuous)
        hfd0).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left.smul_right
    have hf'g_int : Integrable (fun x ↦ fderiv ℝ f x dir • F x) volume := by
      have heq : (fun x ↦ fderiv ℝ f x dir • F x) = fun x ↦
          (χ m x * lineDeriv ℝ (φ : Euc 2 → ℝ) x dir) • F x +
            (fderiv ℝ (χ m) x dir * (φ : Euc 2 → ℝ) x) • F x :=
        funext fun x ↦ by rw [hf_fderiv x, add_smul]
      rw [heq]; exact h1_int.add h2_int
    have hfg_int : Integrable (fun x ↦ f x • F x) volume :=
      (hcont_smul_F hf_cont hf_zero_near).integrable_of_hasCompactSupport hcs_f.smul_right
    have hfg'_int : Integrable (fun x ↦ f x • fderiv ℝ F x dir) volume := by
      have hc : Continuous (fun x ↦ f x • fderiv ℝ F x dir) :=
        continuous_iff_continuousAt.mpr fun x ↦ by
          by_cases hx0 : x = 0
          · subst hx0
            have hev : (fun _ : Euc 2 ↦ (0 : G)) =ᶠ[𝓝 (0 : Euc 2)] fun y ↦ f y • fderiv ℝ F y dir :=
              hf_zero_near.mono fun y hy ↦ by simp [hy]
            exact continuousAt_const.congr hev
          · have hev : (fun y ↦ f y • DF y dir) =ᶠ[𝓝 x] fun y ↦ f y • fderiv ℝ F y dir :=
              Filter.eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hx0)
                fun y hy ↦ by dsimp only; rw [hDF_eq y hy]
            exact (hf_cont.continuousAt.smul
              (((ContinuousLinearMap.apply ℝ G dir).continuous.continuousAt).comp
                (hDF_cont.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hx0)))).congr hev
      exact hc.integrable_of_hasCompactSupport hcs_f.smul_right
    have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume) (f := f)
      (g := F) (v := dir) hf'g_int hfg'_int hfg_int
      (fun x _ ↦ ((hχ_c1 m).differentiable (by norm_num) x).mul (hφ_diff x))
      (fun x hx ↦ (hF_c1.contDiffAt
        (isClosed_singleton.isOpen_compl.mem_nhds (htsupp_ne0 x hx))).differentiableAt
        (by norm_num))
    have hneg := congrArg Neg.neg hibp; rw [neg_neg] at hneg
    have hsum : (∫ x, fderiv ℝ f x dir • F x) =
        (∫ x, (χ m x * lineDeriv ℝ (φ : Euc 2 → ℝ) x dir) • F x) +
        (∫ x, (fderiv ℝ (χ m) x dir * (φ : Euc 2 → ℝ) x) • F x) := by
      rw [← integral_add h1_int h2_int]; congr 1; funext x; rw [hf_fderiv x, add_smul]
    have hDF_int_eq : (∫ x, f x • fderiv ℝ F x dir) = ∫ x, f x • DF x dir := by
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr h0_vol] with x hx
      rw [hDF_eq x hx]
    rw [← hsum, ← hDF_int_eq, ← hneg]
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
  have hldF_int : Integrable (fun x ↦ lineDeriv ℝ (φ : Euc 2 → ℝ) x dir • F x) volume :=
    TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hloc_F φ dir
  have hlim_L1 : Tendsto (fun m : ℕ ↦
      ∫ x, (χ m x * lineDeriv ℝ (φ : Euc 2 → ℝ) x dir) • F x)
      atTop (𝓝 (∫ x, lineDeriv ℝ (φ : Euc 2 → ℝ) x dir • F x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖lineDeriv ℝ (φ : Euc 2 → ℝ) x dir • F x‖)
      (fun m ↦ (((hχ_c1 m).continuous).aestronglyMeasurable.smul
        hldF_int.aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun x ↦ by simp [mul_smul]))
      hldF_int.norm (fun m ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [mul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_bounds m x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bounds m x).2) ?_
    filter_upwards [hχ_tendsto] with x hx
    simpa [mul_smul] using hx.smul_const (lineDeriv ℝ (φ : Euc 2 → ℝ) x dir • F x)
  have hlim_R : Tendsto (fun m : ℕ ↦ -∫ x, (χ m x * (φ : Euc 2 → ℝ) x) • DF x dir)
      atTop (𝓝 (-∫ x, (φ : Euc 2 → ℝ) x • DF x dir)) := by
    have hφDF_int : Integrable (fun x ↦ (φ : Euc 2 → ℝ) x • DF x dir) volume := by
      have hion_K : IntegrableOn (fun x ↦ (φ : Euc 2 → ℝ) x • DF x dir)
          (tsupport (φ : Euc 2 → ℝ)) volume :=
        ((hloc_DF_dir.mono_set φ.tsupport_subset).integrableOn_isCompact
          φ.hasCompactSupport.isCompact).continuousOn_smul
          φ.contDiff.continuous.continuousOn φ.hasCompactSupport.isCompact
      exact (integrableOn_iff_integrable_of_support_subset
        (fun x hx ↦ subset_tsupport _ (fun h0 ↦ hx (by simp [h0])))).mp hion_K
    refine Tendsto.neg (tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖(φ : Euc 2 → ℝ) x • DF x dir‖)
      (fun m ↦ (((hχ_c1 m).continuous).aestronglyMeasurable.smul
        hφDF_int.aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun x ↦ by simp [mul_smul]))
      hφDF_int.norm (fun m ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [mul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_bounds m x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bounds m x).2) ?_)
    filter_upwards [hχ_tendsto] with x hx
    simpa [mul_smul] using hx.smul_const ((φ : Euc 2 → ℝ) x • DF x dir)
  have hlim_L2 : Tendsto (fun m : ℕ ↦
      ∫ x, (fderiv ℝ (χ m) x dir * (φ : Euc 2 → ℝ) x) • F x) atTop (𝓝 0) := by
    obtain ⟨C, hC0, hC⟩ := hbd
    obtain ⟨Mφ, hMφ0, hMφ⟩ : ∃ Mφ : ℝ, 0 ≤ Mφ ∧ ∀ x, |(φ : Euc 2 → ℝ) x| ≤ Mφ := by
      obtain ⟨x₀, hx₀⟩ := φ.contDiff.continuous.norm.exists_forall_ge_of_hasCompactSupport
        φ.hasCompactSupport.norm
      refine ⟨max ‖(φ : Euc 2 → ℝ) x₀‖ 0, le_max_right _ _, fun x ↦ ?_⟩
      exact (show |(φ : Euc 2 → ℝ) x| ≤ ‖(φ : Euc 2 → ℝ) x₀‖ by
        simpa [Real.norm_eq_abs] using hx₀ x).trans (le_max_left _ _)
    let V1 : ℝ := (volume (Metric.ball (0 : Euc 2) 1)).toReal
    have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
    let K_const : ℝ := 8 * Cb * ‖dir‖ * Mφ * C * V1
    have hK_nn : 0 ≤ K_const := by positivity
    rw [Metric.tendsto_atTop]; intro ε hε
    refine ⟨Nat.ceil ((K_const / ε) ^ 2), fun m hm ↦ ?_⟩
    rw [dist_zero_right]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
    let rm : ℝ := 2 / ((m : ℝ) + 1); have hrm_pos : 0 < rm := by positivity
    have hrm_le2 : rm ≤ 2 := div_le_self (by norm_num) hm_ge1
    have hsupp : ∀ x, x ∉ Metric.closedBall (0 : Euc 2) rm →
        (fderiv ℝ (χ m) x dir * (φ : Euc 2 → ℝ) x) • F x = 0 := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      simp [hχ_fderiv_zero_out m x hx]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    have hpt : ∀ x ∈ Metric.closedBall (0 : Euc 2) rm,
        ‖(fderiv ℝ (χ m) x dir * (φ : Euc 2 → ℝ) x) • F x‖ ≤
          2 * ((m : ℝ) + 1) * Cb * ‖dir‖ * Mφ * C * ((m : ℝ) + 1) ^ ((1 : ℝ) / 2) := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      by_cases hlt : ‖x‖ < 1 / ((m : ℝ) + 1)
      · rw [hχ_fderiv_zero_in m x hlt]
        simp only [zero_apply, zero_mul, zero_smul, norm_zero]; positivity
      · push Not at hlt
        have hnx_pos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hlt
        have hx0 : x ≠ 0 := norm_pos_iff.mp hnx_pos
        have hrpow_le : ‖x‖ ^ (-(1 / 2 : ℝ)) ≤ ((m : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
          calc ‖x‖ ^ (-(1 / 2 : ℝ))
              ≤ (1 / ((m : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hlt (by norm_num)
            _ = ((m : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
                rw [one_div, Real.inv_rpow hm_pos.le, Real.rpow_neg hm_pos.le, inv_inv]
        have h1_le : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ ((1 : ℝ) / 2) :=
          Real.one_le_rpow hm_ge1 (by norm_num)
        have hFx : ‖F x‖ ≤ C * (2 * ((m : ℝ) + 1) ^ ((1 : ℝ) / 2)) :=
          (hC x hx0 (hx.trans hrm_le2)).trans
            (mul_le_mul_of_nonneg_left (by linarith) hC0)
        have hfd_le : |fderiv ℝ (χ m) x dir| ≤ ((m : ℝ) + 1) * Cb * ‖dir‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hχ_fderiv_le m x) (norm_nonneg dir))
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have hmul1 : |fderiv ℝ (χ m) x dir| * |(φ : Euc 2 → ℝ) x| ≤
            (((m : ℝ) + 1) * Cb * ‖dir‖) * Mφ :=
          mul_le_mul hfd_le (hMφ x) (abs_nonneg _) (by positivity)
        calc |fderiv ℝ (χ m) x dir| * |(φ : Euc 2 → ℝ) x| * ‖F x‖
            ≤ ((((m : ℝ) + 1) * Cb * ‖dir‖) * Mφ) *
                (C * (2 * ((m : ℝ) + 1) ^ ((1 : ℝ) / 2))) :=
              mul_le_mul hmul1 hFx (norm_nonneg _) (by positivity)
          _ = 2 * ((m : ℝ) + 1) * Cb * ‖dir‖ * Mφ * C * ((m : ℝ) + 1) ^ ((1 : ℝ) / 2) := by ring
    have hnorm_int := norm_setIntegral_le_of_norm_le_const
      (measure_closedBall_lt_top (μ := volume) (x := (0 : Euc 2)) (r := rm)) hpt
    rw [Measure.real, Measure.addHaar_closedBall volume (0 : Euc 2) hrm_pos.le,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hrm_pos.le 2)] at hnorm_int
    have hprod_eq :
        2 * ((m : ℝ) + 1) * Cb * ‖dir‖ * Mφ * C * ((m : ℝ) + 1) ^ ((1 : ℝ) / 2) *
          (rm ^ 2 * V1) = K_const / ((m : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
      have hsq : (((m : ℝ) + 1) ^ ((1 : ℝ) / 2)) ^ 2 = (m : ℝ) + 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
      have hsp : (0 : ℝ) < ((m : ℝ) + 1) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hm_pos _
      simp only [rm, K_const]
      field_simp [hm_pos.ne', hsp.ne']
      nlinarith [hsq]
    rw [hprod_eq] at hnorm_int
    have hlt_eps : K_const / ((m : ℝ) + 1) ^ ((1 : ℝ) / 2) < ε := by
      have hsp : (0 : ℝ) < ((m : ℝ) + 1) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hm_pos _
      rw [div_lt_iff₀ hsp]
      have hsq_gt : (K_const / ε) ^ 2 < (m : ℝ) + 1 := by
        have h1 : (K_const / ε) ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
        linarith
      have hlt_sqrt : K_const / ε < ((m : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
        have hsq_eq : (((m : ℝ) + 1) ^ ((1 : ℝ) / 2)) ^ 2 = (m : ℝ) + 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
        nlinarith [div_nonneg hK_nn hε.le, hsp]
      rwa [div_lt_iff₀ hε, mul_comm] at hlt_sqrt
    exact lt_of_le_of_lt hnorm_int hlt_eps
  have hlim_sum := hlim_L1.add hlim_L2; rw [add_zero] at hlim_sum
  exact tendsto_nhds_unique (by simpa only [hIBP] using hlim_sum) hlim_R

private lemma hasDerivAt_neg_sqrt_sub30 {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ -(t ^ ((1 : ℝ) / 2)) - 30)
      (-(1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ))) r := by
  have h1 := ((Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2)
    (Or.inl hr.ne')).neg.sub_const (30 : ℝ))
  convert h1 using 1
  rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num]; ring

private lemma gradient_neg_sqrt_fin2 {x : Euc 2} (hx : x ≠ 0) :
    gradient (fun y : Euc 2 ↦ -(‖y‖ ^ ((1 : ℝ) / 2)) - 30) x =
      (-(1 / 2 : ℝ) * ‖x‖ ^ (-(1 / 2 : ℝ)) / ‖x‖) • x :=
  gradient_radial_of_ne_zero hx (hasDerivAt_neg_sqrt_sub30 (norm_pos_iff.mpr hx))

private lemma norm_gradient_neg_sqrt_fin2 {x : Euc 2} (hx : x ≠ 0) :
    ‖gradient (fun y : Euc 2 ↦ -(‖y‖ ^ ((1 : ℝ) / 2)) - 30) x‖ =
      (1 / 2 : ℝ) * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [gradient_neg_sqrt_fin2 hx, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_pos (Real.rpow_pos_of_pos hr _), abs_of_pos hr, div_mul_cancel₀ _ hr.ne']

private lemma norm_hessian_neg_sqrt_fin2 {x : Euc 2} (hx : x ≠ 0) :
    ‖fderiv ℝ (gradient (fun y : Euc 2 ↦ -(‖y‖ ^ ((1 : ℝ) / 2)) - 30)) x‖ ≤
      (5 / 4 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let ψ : ℝ → ℝ := fun r ↦ -(1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ))
  have hψ_d : HasDerivAt ψ ((1 / 4 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ))) ‖x‖ := by
    have h := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ))
      (Or.inl hr.ne')).const_mul (-(1 / 2 : ℝ))
    convert h using 1; rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
  have hev : gradient (fun y : Euc 2 ↦ -(‖y‖ ^ ((1 : ℝ) / 2)) - 30) =ᶠ[𝓝 x]
      fun y ↦ (ψ ‖y‖ / ‖y‖) • y :=
    Filter.eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hx)
      fun y hy ↦ gradient_neg_sqrt_fin2 hy
  have hfd : fderiv ℝ (gradient (fun y : Euc 2 ↦ -(‖y‖ ^ ((1 : ℝ) / 2)) - 30)) x =
      (ψ ‖x‖ / ‖x‖) • ContinuousLinearMap.id ℝ (Euc 2) +
        ((((1 / 4 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) - ψ ‖x‖ / ‖x‖) / ‖x‖ ^ 2) •
          innerSL ℝ x).smulRight x :=
    hev.fderiv_eq.trans (hasFDerivAt_radial_vec_of_ne_zero hx hψ_d).fderiv
  have hψ_div : ψ ‖x‖ / ‖x‖ = -(1 / 2 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
    simp only [ψ, mul_div_assoc, ← Real.rpow_sub_one hr.ne']
    congr 2; norm_num
  have h1 := norm_radial_vec_fderiv_sub_smul_id x hx
    ((1 / 4 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ))) (ψ ‖x‖ / ‖x‖) 0
  simp only [zero_smul, sub_zero] at h1
  have hpow_pos : 0 < ‖x‖ ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hr _
  have h2 : |-(1 / 2 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ))| = (1 / 2 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hpow_pos]
  have h3 : |(1 / 4 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) - -(1 / 2 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ))| =
      (3 / 4 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
    rw [show (1 / 4 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) - -(1 / 2 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) =
      (3 / 4 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) by ring, abs_of_pos (by positivity)]
  calc ‖fderiv ℝ (gradient (fun y : Euc 2 ↦ -(‖y‖ ^ ((1 : ℝ) / 2)) - 30)) x‖
      ≤ |ψ ‖x‖ / ‖x‖| + |(1 / 4 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) - ψ ‖x‖ / ‖x‖| := by
        rw [hfd]; exact h1
    _ = (5 / 4 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) := by rw [hψ_div, h2, h3]; ring

private lemma memW2pLocRn_neg_sqrt_fin2 {δ : ℝ} (hδ : δ ∈ Ioo (1 : ℝ) (4 / 3)) :
    MemW2pLocRn δ hδ.1.le (fun x : Euc 2 ↦ -(‖x‖ ^ ((1 : ℝ) / 2)) - 30) := by
  let u : Euc 2 → ℝ := fun x ↦ -(‖x‖ ^ ((1 : ℝ) / 2)) - 30
  let v : ℝ → ℝ := fun r ↦ -(r ^ ((1 : ℝ) / 2)) - 30
  have hu_cont : Continuous u :=
    (continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num)).neg.sub continuous_const
  have hv_c2 : ContDiffOn ℝ 2 v (Ioi 0) := fun r hr ↦
    ((Real.contDiffAt_rpow_const (p := (1 : ℝ) / 2) (n := 2)
      (Or.inl (ne_of_gt hr))).neg.sub contDiffAt_const).contDiffWithinAt
  have hu_c2 : ContDiffOn ℝ 2 u ({0}ᶜ) := contDiffOn_radial_two_compl_zero hv_c2
  have hgrad_c1 : ContDiffOn ℝ 1 (gradient u) ({0}ᶜ) :=
    (InnerProductSpace.toDual ℝ (Euc 2)).symm.contDiff.comp_contDiffOn
      (hu_c2.fderiv_of_isOpen isClosed_singleton.isOpen_compl (by norm_num))
  let H : Euc 2 → TauCeti.IteratedGradient (Euc 2) 1 := fderiv ℝ (gradient u)
  have h0_vol : (volume : Measure (Euc 2)) ({0} : Set _) = 0 := measure_singleton 0
  have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal δ := by simpa using ENNReal.ofReal_le_ofReal hδ.1.le
  rw [memW2pLocRn_def]; dsimp only
  have : Fact (1 ≤ ENNReal.ofReal δ) := ⟨h1_le⟩
  intro R hR
  let Ω : TopologicalSpace.Opens (Euc 2) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc 2))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hu_memLp : MemLp u (ENNReal.ofReal δ) (volume.restrict Ω) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc 2) R).exists_bound_of_continuousOn
      hu_cont.continuousOn
    refine MemLp.of_bound hu_cont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hM x (Metric.ball_subset_closedBall hx)
  have hgrad_memLp : MemLp (gradient u) (ENNReal.ofReal δ) (volume.restrict Ω) := by
    have hmeas_g : AEStronglyMeasurable (gradient u) (volume.restrict Ω) := by
      have hm := (hgrad_c1.continuousOn.mono
        (show Metric.ball (0 : Euc 2) R \ {0} ⊆ {0}ᶜ from fun _ hx ↦ hx.2)).aestronglyMeasurable
        (μ := volume) (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet
      rwa [Measure.restrict_congr_set
        (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right h0_vol))] at hm
    have hpow := memLp_rpow_fin2_on_ball hR hδ.1 (γ := -(1 / 2 : ℝ))
      (by linarith [hδ.2]) (by norm_num)
    refine (hpow.const_mul (1 / 2 : ℝ)).mono' hmeas_g ?_
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards [compl_mem_ae_iff.mpr h0_vol] with x hx0 _
    rw [norm_gradient_neg_sqrt_fin2 hx0]
  have hD1_memLp : MemLp (fun x ↦ innerSL ℝ (gradient u x)) (ENNReal.ofReal δ)
      (volume.restrict Ω) := by
    refine hgrad_memLp.norm.mono'
      ((InnerProductSpace.toDual ℝ (Euc 2)).continuous.comp_aestronglyMeasurable
        hgrad_memLp.aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
    change ‖InnerProductSpace.toDual ℝ (Euc 2) (gradient u x)‖ ≤ ‖gradient u x‖
    rw [LinearIsometryEquiv.norm_map]
  have hH_memLp : MemLp H (ENNReal.ofReal δ) (volume.restrict Ω) := by
    have hH_cont : ContinuousOn H ({0}ᶜ) :=
      (hgrad_c1.fderiv_of_isOpen isClosed_singleton.isOpen_compl
        (m := 0) (by norm_num)).continuousOn
    have hmeas_H : AEStronglyMeasurable H (volume.restrict Ω) := by
      have hm := (hH_cont.mono
        (show Metric.ball (0 : Euc 2) R \ {0} ⊆ {0}ᶜ from fun _ hx ↦ hx.2)).aestronglyMeasurable
        (μ := volume) (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet
      rwa [Measure.restrict_congr_set
        (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right h0_vol))] at hm
    have hpow := memLp_rpow_fin2_on_ball hR hδ.1 (γ := -(3 / 2 : ℝ))
      (by linarith [hδ.2]) (by norm_num)
    refine (hpow.const_mul (5 / 4 : ℝ)).mono' hmeas_H ?_
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards [compl_mem_ae_iff.mpr h0_vol] with x hx0 _
    exact norm_hessian_neg_sqrt_fin2 hx0
  have hweak1 : TauCeti.HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (gradient u x)) := by
    refine hasWeakFDerivOn_punctured_zero_fin2 (hu_c2.of_le (by norm_num))
      (fun x _ ↦ ?_) (IntegrableOn.locallyIntegrableOn (hu_memLp.integrable h1_le))
      (IntegrableOn.locallyIntegrableOn (hD1_memLp.integrable h1_le))
      ⟨32, by norm_num, fun x _ hx2 ↦ ?_⟩
    · change fderiv ℝ u x = InnerProductSpace.toDual ℝ (Euc 2)
        ((InnerProductSpace.toDual ℝ (Euc 2)).symm (fderiv ℝ u x))
      simp
    · have hrt : ‖x‖ ^ ((1 : ℝ) / 2) ≤ 2 := by
        calc ‖x‖ ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (norm_nonneg x) hx2 (by norm_num)
          _ ≤ 2 := by
              have h1 : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              simpa using h1
      have habs : ‖u x‖ ≤ 32 := by
        simp only [u, Real.norm_eq_abs]
        rw [abs_le]; constructor <;> linarith [Real.rpow_nonneg (norm_nonneg x) ((1 : ℝ) / 2)]
      nlinarith [Real.rpow_nonneg (norm_nonneg x) (-(1 / 2 : ℝ))]
  obtain ⟨w₁, hw₁_val, hw₁_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu_memLp hD1_memLp hweak1
  let w₁' : TauCeti.Wkp volume Ω (ENNReal.ofReal δ) 1 := w₁
  have hgrad_ae : (TauCeti.Wkp.iteratedGradient 0 w₁' : Euc 2 → Euc 2) =ᵐ[volume.restrict Ω]
      gradient u := by
    rw [TauCeti.Wkp.iteratedGradient_zero]
    refine hw₁_grad.trans (Filter.Eventually.of_forall fun x ↦ ?_)
    change (InnerProductSpace.toDual ℝ (Euc 2)).symm
      (InnerProductSpace.toDual ℝ (Euc 2) (gradient u x)) = gradient u x
    exact (InnerProductSpace.toDual ℝ (Euc 2)).symm_apply_apply (gradient u x)
  have hweak2 : TauCeti.HasWeakFDerivOn volume Ω (gradient u) H :=
    hasWeakFDerivOn_punctured_zero_fin2 hgrad_c1 (fun _ _ ↦ rfl)
      (IntegrableOn.locallyIntegrableOn (hgrad_memLp.integrable h1_le))
      (IntegrableOn.locallyIntegrableOn (hH_memLp.integrable h1_le))
      ⟨1 / 2, by norm_num, fun x hx0 _ ↦ by
        rw [norm_gradient_neg_sqrt_fin2 hx0]; linarith⟩
  let D := hH_memLp.toLp H
  have hweak_D : TauCeti.HasWeakFDerivOn volume Ω (TauCeti.Wkp.iteratedGradient 0 w₁') D :=
    (hweak2.congr_ae hgrad_ae.symm).congr_ae_deriv hH_memLp.coeFn_toLp.symm
  refine ⟨TauCeti.Wkp.mk 0 w₁' D hweak_D, ?_⟩
  change (TauCeti.Wkp.value 2 (TauCeti.Wkp.mk 0 w₁' D hweak_D) : Euc 2 → ℝ) =ᵐ[volume.restrict Ω] u
  rw [TauCeti.Wkp.value_mk, TauCeti.Wkp.value_one]
  exact hw₁_val

/-- Counterexample demonstrating why `ContDiff ℝ 1 u` is mathematically required in
`IsEntireKHessianSubsolW2` and `IsEntirePiKHessianSubsolW2` for the singular regime
(`p > α + β + 2`, `(p - 1) * α + β ≥ 0`): on `ℝ²`, the punctured radial function
`u(x) = -‖x‖^(1 / 2) - 30` with `p = 4`, `α = β = 0`, `f(t) = e^t`, and any
`δ ∈ (1, 4 / 3) ⊂ (1, (p - β - 1) / (p - α - β - 2)) = (1, 3 / 2)` lies in
`C^0(ℝ²) ∩ C^2(ℝ² \ {0}) ∩ W^{2, δ}_{loc}(ℝ²)` (failing `C^1(ℝ²)` at `0`), is nontrivial, and
satisfies both the `k = 1` `$p$-$k$-Hessian` and `k = 2` `$p$-$\Pi_k$-Hessian` admissibility and
subsolution inequalities pointwise everywhere on `ℝ² \ {0}`, yet:
1. `f(t) = e^t` violates the Keller–Osserman conditions (4.30) and (5.21) (refuting the literal
   omission of `C^1(ℝⁿ)` in Theorems 4.1(ii) and 5.1(ii));
2. the corresponding radial Cauchy problem (4.19)/(5.16) admits no entire solution (refuting the
   literal omission of `C^1(ℝⁿ)` in Lemmas 4.2(ii) and 5.2(ii));
3. there exists a blow-up radial Cauchy solution `v` on `[0, R)` with `v(0) = -31` violating
   `u(0) ≤ v(0)` (refuting the literal omission of `C^1(ℝⁿ)` in Lemmas 4.1(ii) and 5.1(ii)). -/
theorem singular_subsol_without_C1_counterexample :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(‖x‖ ^ ((1 : ℝ) / 2)) - 30
    Continuous u ∧
    ContDiffOn ℝ 2 u ({0}ᶜ) ∧
    (∀ δ : ℝ, (hδ : δ ∈ Ioo (1 : ℝ) (4 / 3)) → MemW2pLocRn δ hδ.1.le u) ∧
    ¬ ContDiff ℝ 1 u ∧
    (∃ x y, u x ≠ u y) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
      DifferentiableAt ℝ (pGrad 4 u) x ∧
      (∃ lam : Fin 2 → ℝ,
        HasRealEigenvalues (pHessianMatrix 4 u x) lam ∧ lam ∈ GardingVecCone 2 1) ∧
      ‖x‖ ^ (0 : ℝ) * ‖gradient u x‖ ^ (0 : ℝ) * Real.exp (u x) ≤
        normalizedSK 1 (pHessianMatrix 4 u x) ∧
      (∃ lam : Fin 2 → ℝ,
        HasRealEigenvalues (pHessianMatrix 4 u x) lam ∧ lam ∈ PiKVecCone 2 2 ∧
        ‖x‖ ^ (0 : ℝ) * ‖gradient u x‖ ^ (0 : ℝ) * Real.exp (u x) ≤ normalizedPiKVec 2 lam)) ∧
    ¬ SatisfiesKO ((1 : ℝ) * ((4 : ℝ) - 0 - 1)) (fun t ↦ (Real.exp t) ^ (1 : ℕ)) ∧
    ¬ SatisfiesKO ((2 : ℝ) * ((4 : ℝ) - 0 - 1) / (2 : ℕ))
        (fun t ↦ (Real.exp t) ^ ((2 : ℝ) / (2 : ℕ))) ∧
    (¬ ∃ a : ℝ, ∃ v : ℝ → ℝ,
      IsEntireCauchySol (kHessianC 2 1 4 0) (kHessianQ 2 1 4)
        (kHessianTau 2 1 4 0 0) (kHessianTheta 1 4 0) a (fun t ↦ (Real.exp t) ^ (1 : ℕ)) v) ∧
    (∃ R > 0, ∃ v : ℝ → ℝ,
      IsCauchySolOn (kHessianC 2 1 4 0) (kHessianQ 2 1 4)
        (kHessianTau 2 1 4 0 0) (kHessianTheta 1 4 0) (-31)
        (fun t ↦ (Real.exp t) ^ (1 : ℕ)) v R ∧
      Tendsto v (𝓝[<] R) atTop ∧
      v ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < u 0) := by
  let u : Euc 2 → ℝ := fun x ↦ -(‖x‖ ^ ((1 : ℝ) / 2)) - 30
  let v : ℝ → ℝ := fun r ↦ -(r ^ ((1 : ℝ) / 2)) - 30
  have hu_cont : Continuous u :=
    (continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num)).neg.sub continuous_const
  have hv_c2 : ContDiffOn ℝ 2 v (Ioi 0) := fun r hr ↦
    ((Real.contDiffAt_rpow_const (p := (1 : ℝ) / 2) (n := 2)
      (Or.inl (ne_of_gt hr))).neg.sub contDiffAt_const).contDiffWithinAt
  have hu_c2 : ContDiffOn ℝ 2 u ({0}ᶜ) := contDiffOn_radial_two_compl_zero hv_c2
  have hu_not_c1 : ¬ ContDiff ℝ 1 u := fun hc1 ↦ by
    let e0 : Euc 2 := EuclideanSpace.single 0 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    let g : ℝ → ℝ := fun t ↦ u (t • e0)
    have hline : HasDerivAt (fun t : ℝ ↦ t • e0) e0 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e0
    have hg_diff : DifferentiableAt ℝ g 0 := by
      change DifferentiableAt ℝ (u ∘ fun t : ℝ ↦ t • e0) 0
      exact (hc1.differentiable (by norm_num) ((0 : ℝ) • e0)).comp (0 : ℝ) hline.differentiableAt
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hg_diff.hasDerivAt).mono_left
      (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t ht ↦ ne_of_gt ht))
    have hlt := hsl.eventually (lt_mem_nhds (show deriv g 0 - 1 < deriv g 0 by linarith))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlt
    obtain ⟨δ, hδ, hδp⟩ := hlt
    let M : ℝ := max (|deriv g 0| + 2) (1 / δ + 1)
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    let t : ℝ := 1 / M ^ 2
    have ht_pos : 0 < t := by positivity
    have ht_lt : t < δ := by
      have hM1 : 1 / δ < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hM_ge1 : 1 < M := lt_of_lt_of_le (by linarith [abs_nonneg (deriv g 0)]) (le_max_left _ _)
      have hM_lt_sq : M < M ^ 2 := by nlinarith
      have h1 : 1 < M ^ 2 * δ := by
        have := (div_lt_iff₀ hδ).mp (hM1.trans hM_lt_sq); linarith
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have hbd := hδp (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt) ht_pos
    have hslope_eq : slope g 0 t = -M := by
      have hnt : ‖t • e0‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he0, mul_one]
      have hrt : t ^ ((1 : ℝ) / 2) = 1 / M := by
        rw [show t = (M ^ 2)⁻¹ by simp [t], Real.inv_rpow (sq_nonneg M),
          ← Real.rpow_natCast M 2, ← Real.rpow_mul hM_pos.le]; norm_num
      simp only [slope_def_field, g, u, zero_smul, norm_zero,
        Real.zero_rpow (by norm_num : ((1 : ℝ) / 2) ≠ 0), hnt, hrt, sub_zero]
      field_simp [hM_pos.ne']; simp only [t]; field_simp [hM_pos.ne']; ring
    rw [hslope_eq] at hbd
    have hM_ge : |deriv g 0| + 2 ≤ M := le_max_left _ _
    linarith [neg_abs_le (deriv g 0)]
  have hnt : ∃ x y : Euc 2, u x ≠ u y := by
    let e0 : Euc 2 := EuclideanSpace.single 0 1
    refine ⟨e0, 0, ne_of_lt ?_⟩
    simp only [u, show ‖e0‖ = 1 by simp [e0], norm_zero, Real.one_rpow,
      Real.zero_rpow (by norm_num : ((1 : ℝ) / 2) ≠ 0)]; norm_num
  have hpde : ∀ x : Euc 2, x ≠ 0 →
      DifferentiableAt ℝ (pGrad 4 u) x ∧
      (∃ lam : Fin 2 → ℝ,
        HasRealEigenvalues (pHessianMatrix 4 u x) lam ∧ lam ∈ GardingVecCone 2 1) ∧
      ‖x‖ ^ (0 : ℝ) * ‖gradient u x‖ ^ (0 : ℝ) * Real.exp (u x) ≤
        normalizedSK 1 (pHessianMatrix 4 u x) ∧
      (∃ lam : Fin 2 → ℝ,
        HasRealEigenvalues (pHessianMatrix 4 u x) lam ∧ lam ∈ PiKVecCone 2 2 ∧
        ‖x‖ ^ (0 : ℝ) * ‖gradient u x‖ ^ (0 : ℝ) * Real.exp (u x) ≤ normalizedPiKVec 2 lam) := by
    intro x hx
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let ψ : ℝ → ℝ := fun r ↦ -(1 / 8 : ℝ) * r ^ (-(3 / 2 : ℝ))
    have hpGrad_ev : pGrad 4 u =ᶠ[𝓝 x] fun y : Euc 2 ↦ (ψ ‖y‖ / ‖y‖) • y := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy
      have hry : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hgy : gradient u y = (-(1 / 2 : ℝ) * ‖y‖ ^ (-(1 / 2 : ℝ)) / ‖y‖) • y :=
        gradient_neg_sqrt_fin2 hy
      have hngy : ‖gradient u y‖ = (1 / 2 : ℝ) * ‖y‖ ^ (-(1 / 2 : ℝ)) :=
        norm_gradient_neg_sqrt_fin2 hy
      have hgy_ne : gradient u y ≠ 0 := by
        rw [← norm_ne_zero_iff, hngy]; positivity
      rw [pGrad_def]; simp only [hgy_ne, ↓reduceIte]
      rw [hngy, hgy, show (4 : ℝ) - 2 = 2 by norm_num, Real.rpow_two, smul_smul]
      congr 1
      have hrp : (‖y‖ ^ (-(1 / 2 : ℝ))) ^ 2 * ‖y‖ ^ (-(1 / 2 : ℝ)) = ‖y‖ ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hry.le, ← Real.rpow_add hry]; norm_num
      simp only [ψ]
      rw [mul_pow, mul_div_assoc', show ((1 / 2 : ℝ) ^ 2 * (‖y‖ ^ (-(1 / 2 : ℝ))) ^ 2) *
        (-(1 / 2 : ℝ) * ‖y‖ ^ (-(1 / 2 : ℝ))) =
        -(1 / 8 : ℝ) * ((‖y‖ ^ (-(1 / 2 : ℝ))) ^ 2 * ‖y‖ ^ (-(1 / 2 : ℝ))) by ring, hrp]
    have hψ_d : HasDerivAt ψ ((3 / 16 : ℝ) * ‖x‖ ^ (-(5 / 2 : ℝ))) ‖x‖ := by
      have h := (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ))
        (Or.inl hr.ne')).const_mul (-(1 / 8 : ℝ))
      convert h using 1; rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring
    have hfd_rad := hasFDerivAt_radial_vec_of_ne_zero hx hψ_d
    have hdiff_pGrad : DifferentiableAt ℝ (pGrad 4 u) x :=
      hfd_rad.differentiableAt.congr_of_eventuallyEq hpGrad_ev
    have hfd_eq : fderiv ℝ (pGrad 4 u) x =
        (ψ ‖x‖ / ‖x‖) • ContinuousLinearMap.id ℝ (Euc 2) +
          ((((3 / 16 : ℝ) * ‖x‖ ^ (-(5 / 2 : ℝ)) - ψ ‖x‖ / ‖x‖) / ‖x‖ ^ 2) •
            innerSL ℝ x).smulRight x :=
      hpGrad_ev.fderiv_eq.trans hfd_rad.fderiv
    let a : ℝ := (3 / 16 : ℝ) * ‖x‖ ^ (-(5 / 2 : ℝ))
    let b : ℝ := -(1 / 8 : ℝ) * ‖x‖ ^ (-(5 / 2 : ℝ))
    have hψ_div : ψ ‖x‖ / ‖x‖ = b := by
      simp only [ψ, b, mul_div_assoc, ← Real.rpow_sub_one hr.ne']; congr 2; norm_num
    let M : Matrix (Fin 2) (Fin 2) ℝ := pHessianMatrix 4 u x
    have hM_entry : ∀ i j : Fin 2,
        M i j = b * (if i = j then 1 else 0) + ((a - b) / ‖x‖ ^ 2) * x j * x i := fun i j ↦ by
      simp only [M, pHessianMatrix_apply, hfd_eq, hψ_div, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_right]
      have hsing : (EuclideanSpace.single j (1 : ℝ)).ofLp i = if i = j then 1 else 0 := by
        change Pi.single (M := fun _ : Fin 2 ↦ ℝ) j (1 : ℝ) i = _
        simp [Pi.single_apply]
      rw [hsing]; simp only [a, conj_trivial]; ring
    have hnsq : (x 0) ^ 2 + (x 1) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have htr : M 0 0 + M 1 1 = a + b := by
      rw [hM_entry 0 0, hM_entry 1 1]; simp only [↓reduceIte, mul_one]
      have hne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
      field_simp [hne]; rw [← hnsq]; ring
    have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = a * b := by
      rw [hM_entry 0 0, hM_entry 1 1, hM_entry 0 1, hM_entry 1 0]
      simp only [↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero, zero_add]
      have hne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
      have hnsq4 : ‖x‖ ^ 4 = ((x 0) ^ 2 + (x 1) ^ 2) ^ 2 := by rw [hnsq]; ring
      field_simp [hne]; rw [hnsq4, ← hnsq]; ring
    let lam : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then a else b
    have heig : HasRealEigenvalues M lam := by
      rw [hasRealEigenvalues_def, Matrix.charpoly, Fin.prod_univ_two, Matrix.det_fin_two]
      simp only [Matrix.charmatrix_apply_eq,
        M.charmatrix_apply_ne 0 1 (by decide),
        M.charmatrix_apply_ne 1 0 (by decide),
        lam, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
      have hsub1 : (Polynomial.X - Polynomial.C (M 0 0)) * (Polynomial.X - Polynomial.C (M 1 1)) -
          -Polynomial.C (M 0 1) * -Polynomial.C (M 1 0) =
          Polynomial.X ^ 2 - Polynomial.C (M 0 0 + M 1 1) * Polynomial.X +
            Polynomial.C (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
        simp only [map_add, map_sub, map_mul]; ring
      have hsub2 : (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) =
          Polynomial.X ^ 2 - Polynomial.C (a + b) * Polynomial.X + Polynomial.C (a * b) := by
        simp only [map_add, map_mul]; ring
      rw [hsub1, hsub2, htr, hdet]
    have hsum_eq : a + b = (1 / 16 : ℝ) * ‖x‖ ^ (-(5 / 2 : ℝ)) := by simp only [a, b]; ring
    have hsum_pos : 0 < a + b := by rw [hsum_eq]; positivity
    have hS1_eq : elemSymmVec 1 lam = a + b := by
      rw [elemSymmVec_one, Fin.sum_univ_two]; simp [lam]
    have hgard : lam ∈ GardingVecCone 2 1 := by
      rw [mem_gardingVecCone_iff]; intro j hj
      have hj1 : j = 1 := by simp only [Finset.mem_Icc] at hj; omega
      subst hj1; rw [hS1_eq]; exact hsum_pos
    have hpiK_eq : piKVec 2 lam = a + b := by
      rw [piKVec_def, show (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} by
        ext s; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_singleton]
        exact ⟨fun h ↦ Finset.eq_univ_of_card s (by simpa using h),
          fun h ↦ by subst h; simp⟩, Finset.prod_singleton, Fin.sum_univ_two]
      simp [lam]
    have hpik_cone : lam ∈ PiKVecCone 2 2 := by
      rw [mem_piKVecCone_iff]; intro s hs
      have hsu : s = Finset.univ := Finset.eq_univ_of_card s
        (by simpa using (Finset.mem_powersetCard.mp hs).2)
      subst hsu; rw [Fin.sum_univ_two]; simpa [lam] using hsum_pos
    have hnormSK : normalizedSK 1 M = a + b := by
      rw [normalizedSK_def, elemSymmMatrix_eq_elemSymmVec heig (by omega), hS1_eq]
      norm_num
    have hnormPiK : normalizedPiKVec 2 lam = a + b := by
      rw [normalizedPiKVec_def, hpiK_eq]; norm_num
    have hineq : ‖x‖ ^ (0 : ℝ) * ‖gradient u x‖ ^ (0 : ℝ) * Real.exp (u x) ≤ a + b := by
      simp only [Real.rpow_zero, one_mul, hsum_eq]
      let s : ℝ := ‖x‖ ^ ((1 : ℝ) / 2)
      have hs_pos : 0 < s := Real.rpow_pos_of_pos hr _
      have hpow5 : ‖x‖ ^ (-(5 / 2 : ℝ)) = (s ^ 5)⁻¹ := by
        simp only [s, ← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_neg hr.le]
        congr 1; norm_num
      rw [hpow5]
      have hexp1 : s / 5 ≤ Real.exp (s / 5) := by linarith [Real.add_one_le_exp (s / 5)]
      have hexp5 : s ^ 5 ≤ 3125 * Real.exp s := by
        have h1 : (s / 5) ^ 5 ≤ (Real.exp (s / 5)) ^ 5 :=
          pow_le_pow_left₀ (by positivity) hexp1 5
        rw [← Real.exp_nat_mul, show (5 : ℕ) * (s / 5) = s by norm_num; ring, div_pow] at h1
        have h2 : (5 : ℝ) ^ 5 = 3125 := by norm_num
        rw [h2, div_le_iff₀ (by norm_num)] at h1; linarith
      have hexp30 : (50000 : ℝ) ≤ Real.exp 30 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h3 : (2 : ℝ) ^ 30 ≤ (Real.exp 1) ^ 30 := pow_le_pow_left₀ (by norm_num) h2 30
        rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith
      have hmul : 16 * s ^ 5 * Real.exp (-s - 30) ≤ 1 := by
        have h1 : 16 * s ^ 5 ≤ Real.exp s * Real.exp 30 := by nlinarith [Real.exp_pos s]
        rw [← Real.exp_add] at h1
        calc 16 * s ^ 5 * Real.exp (-s - 30)
            ≤ Real.exp (s + 30) * Real.exp (-s - 30) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      change Real.exp (-s - 30) ≤ 1 / 16 * (s ^ 5)⁻¹
      calc Real.exp (-s - 30)
          = (16 * s ^ 5 * Real.exp (-s - 30)) * (1 / 16 * (s ^ 5)⁻¹) := by
            have hne : s ^ 5 ≠ 0 := pow_ne_zero 5 hs_pos.ne'
            field_simp [hne]
        _ ≤ 1 * (1 / 16 * (s ^ 5)⁻¹) := by gcongr
        _ = 1 / 16 * (s ^ 5)⁻¹ := one_mul _
    exact ⟨hdiff_pGrad, ⟨lam, heig, hgard⟩, hnormSK.symm ▸ hineq,
      ⟨lam, heig, hpik_cone, hnormPiK.symm ▸ hineq⟩⟩
  have hnotKO1 : ¬ SatisfiesKO ((1 : ℝ) * ((4 : ℝ) - 0 - 1)) (fun t ↦ (Real.exp t) ^ (1 : ℕ)) := by
    have hfun : (fun t : ℝ ↦ (Real.exp t) ^ (1 : ℕ)) = fun t ↦ Real.exp (1 * t) :=
      funext fun t ↦ by simp
    rw [hfun, satisfiesKO_exp_iff (by norm_num) zero_le_one]; norm_num
  have hnotKO2 : ¬ SatisfiesKO ((2 : ℝ) * ((4 : ℝ) - 0 - 1) / (2 : ℕ))
      (fun t ↦ (Real.exp t) ^ ((2 : ℝ) / (2 : ℕ))) := by
    have hfun : (fun t : ℝ ↦ (Real.exp t) ^ ((2 : ℝ) / (2 : ℕ))) = fun t ↦ Real.exp (1 * t) :=
      funext fun t ↦ by norm_num
    rw [hfun, satisfiesKO_exp_iff (by norm_num) zero_le_one]; norm_num
  have hparams := kHessian_params_basic (n := 2) (k := 1) le_rfl (by omega)
    (p := 4) (α := 0) (β := 0) (by norm_num) (by norm_num) (by norm_num)
  have htau_ge : kHessianTheta 1 4 0 * kHessianQ 2 1 4 + 1 ≤ kHessianTau 2 1 4 0 0 := by
    rw [kHessianTheta_def, kHessianQ_def, kHessianTau_def]; norm_num
  have hnotKO1' : ¬ SatisfiesKO (kHessianTheta 1 4 0) (fun t ↦ (Real.exp t) ^ (1 : ℕ)) := by
    simpa [kHessianTheta_def] using hnotKO1
  have hno_entire : ¬ ∃ a : ℝ, ∃ v : ℝ → ℝ,
      IsEntireCauchySol (kHessianC 2 1 4 0) (kHessianQ 2 1 4)
        (kHessianTau 2 1 4 0 0) (kHessianTheta 1 4 0) a (fun t ↦ (Real.exp t) ^ (1 : ℕ)) v :=
    fun hex ↦ hnotKO1' (theorem_1_2_necessity (Real.continuous_exp.pow 1)
      (fun _ _ h ↦ pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_monotone h) 1)
      (fun t ↦ pow_pos (Real.exp_pos t) 1) hparams.2.1 hparams.2.2.1 hparams.1 htau_ge hex)
  have hblow_ex : ∃ R > 0, ∃ v : ℝ → ℝ,
      IsCauchySolOn (kHessianC 2 1 4 0) (kHessianQ 2 1 4)
        (kHessianTau 2 1 4 0 0) (kHessianTheta 1 4 0) (-31)
        (fun t ↦ (Real.exp t) ^ (1 : ℕ)) v R ∧
      Tendsto v (𝓝[<] R) atTop ∧
      v ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < u 0 := by
    rcases exists_maximal_cauchy_solution (Real.continuous_exp.pow 1)
        (fun _ _ h ↦ pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_monotone h) 1)
        (fun t ↦ pow_pos (Real.exp_pos t) 1) hparams.2.1 hparams.2.2.1 hparams.1
        hparams.2.2.2 (-31) with ⟨v, hv⟩ | ⟨R, v, hsol, hblow⟩
    · exact absurd ⟨-31, v, hv⟩ hno_entire
    · have hsol' := hsol
      rw [isCauchySolOn_def] at hsol'
      refine ⟨R, hsol'.1, v, hsol, hblow, ?_⟩
      rw [norm_zero, hsol'.2.2.2.1]
      simp only [u, norm_zero, Real.zero_rpow (by norm_num : ((1 : ℝ) / 2) ≠ 0)]
      norm_num
  exact ⟨hu_cont, hu_c2, fun _ hδ ↦ memW2pLocRn_neg_sqrt_fin2 hδ, hu_not_c1, hnt, hpde,
    hnotKO1, hnotKO2, hno_entire, hblow_ex⟩

end Papers.arxiv_2601_05550
