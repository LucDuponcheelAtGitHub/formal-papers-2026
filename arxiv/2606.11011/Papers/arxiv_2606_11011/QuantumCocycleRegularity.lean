module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George E. Andrews, Mohamed El Bachraoui, Aritram Dhar, Ankush Goswami, and Runqiao Li,
"Weighted partitions with interval restrictions: exact formulas and a bivariate master identity",
arXiv:2606.11011, https://arxiv.org/abs/2606.11011. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2606_11011.QuantumBoundaryLimits

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cocycle Regularity and Lower-Half-Plane Stolz-Cone Convergence

This module formalizes the analytic regularity of the obstruction cocycles $r_{\gamma,\psi}$ and
$R_{\delta,\psi}$ on $\mathbb{H}^-$ and $\mathbb{R}$, continuity on the closed lower half-plane,
and non-tangential Stolz-cone convergence of the lower-half-plane Eichler integral $E$ to
$\vartheta_\psi(\alpha)$ at all rational cusps $\alpha \in \mathbb{Q}$.

## Main declarations

- `Papers.«arxiv-2606.11011».differentiableOn_rGammaPsi_lowerHalfPlane`,
  `Papers.«arxiv-2606.11011».analyticOnNhd_rGammaPsi`,
  `Papers.«arxiv-2606.11011».continuousOn_rGammaPsi_closedLowerHalfPlane`,
  `Papers.«arxiv-2606.11011».contDiff_rGammaPsi`,
  `Papers.«arxiv-2606.11011».differentiableOn_RDeltaPsi_lowerHalfPlane`,
  `Papers.«arxiv-2606.11011».analyticOnNhd_RDeltaPsi`,
  `Papers.«arxiv-2606.11011».contDiff_RDeltaPsi`:
  holomorphy on $\mathbb{H}^-$, real-analyticity away from the singular cusp, continuity on the
  closed lower half-plane, and $C^\infty$-smoothness on $\mathbb{R}$ for $r_{\gamma,\psi}$ and
  $R_{\delta,\psi}$.
- `Papers.«arxiv-2606.11011».tendsto_eichlerLower_cone_rat`:
  non-tangential Stolz-cone convergence of $E(z)$ to $\vartheta_\psi(\alpha)$ for every
  $\alpha \in \mathbb{Q}$.

## Source correspondence

Corresponds to the regularity claims for $r_{\gamma,\psi}$ and $R_{\delta,\psi}$ in Section 6
(lines 1077--1089 and Theorem 3) of `ABDGL_joint_final.tex`, and supplies the lower-half-plane
Stolz-cone limit used in `Papers.«arxiv-2606.11011».QuantumModularity`.

## Formalization notes

See `Papers.«arxiv-2606.11011».QuantumModularity` for the Section 6 prefactor and
$T$-multiplier discrepancies.
-/

public section

open Complex Filter Matrix Matrix.SpecialLinearGroup MeasureTheory Real Set
  Topology UpperHalfPlane
open scoped ContDiff MatrixGroups ModularGroup Real

namespace Papers.arxiv_2606_11011

/-! ### 1. Regularity of the obstruction cocycles $r_{\gamma,\psi}$ and $R_{\delta,\psi}$ -/

private lemma rpow_mul_exp_inv_le_const (m : ℕ) {c₀ t : ℝ} (hc₀ : 0 < c₀) (ht : 0 < t) :
    t ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / t) * t ^ (-(1 / 2 : ℝ) - (m : ℝ)) ≤
      (((m + 2 : ℕ) : ℝ) / c₀) ^ (m + 2) := by
  have hm_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + 1)
  have hrpow_combine : t ^ (-(3 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ) - (m : ℝ)) = (t ^ (m + 2))⁻¹ := by
    rw [← Real.rpow_add ht, show -(3 / 2 : ℝ) + (-(1 / 2 : ℝ) - (m : ℝ)) = -((m + 2 : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_neg ht.le, Real.rpow_natCast]
  rw [mul_right_comm, hrpow_combine, neg_div, Real.exp_neg, ← mul_inv,
    ← one_div, div_le_iff₀ (mul_pos (pow_pos ht _) (Real.exp_pos (c₀ / t)))]
  let u : ℝ := c₀ / (((m + 2 : ℕ) : ℝ) * t)
  have hpow_le : u ^ (m + 2) ≤ Real.exp (c₀ / t) :=
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp u] : u ≤ Real.exp u)
      (m + 2)).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; dsimp [u]; field_simp [hm_pos.ne', ht.ne'])
  have h1 : ((((m + 2 : ℕ) : ℝ) / c₀) * t * u) ^ (m + 2) = 1 := by
    rw [show (((m + 2 : ℕ) : ℝ) / c₀) * t * u = 1 by
      dsimp [u]; field_simp [hc₀.ne', hm_pos.ne', ht.ne'], one_pow]
  calc (1 : ℝ)
      = ((((m + 2 : ℕ) : ℝ) / c₀) * t * u) ^ (m + 2) := h1.symm
    _ = (((m + 2 : ℕ) : ℝ) / c₀) ^ (m + 2) * t ^ (m + 2) * u ^ (m + 2) := by
          rw [mul_pow, mul_pow]
    _ ≤ (((m + 2 : ℕ) : ℝ) / c₀) ^ (m + 2) * t ^ (m + 2) * Real.exp (c₀ / t) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = (((m + 2 : ℕ) : ℝ) / c₀) ^ (m + 2) * (t ^ (m + 2) * Real.exp (c₀ / t)) := by ring

private lemma integrableOn_norm_cusp_ray_mul_rpow {γ : SL(2, ℤ)} (hγ : γ ∈ ModularGroup.GammaTheta)
    (hc : γ 1 0 ≠ 0) (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦
      ‖thetaShadowPsi (((-(γ 1 1 : ℝ) / (γ 1 0 : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
        t ^ (-(1 / 2 : ℝ) - (m : ℝ))) (Ioi 0) := by
  set x₀ : ℝ := -(γ 1 1 : ℝ) / (γ 1 0 : ℝ)
  obtain ⟨C_v, hC_v, c₀, hc₀, hvert⟩ := thetaShadowPsi_cusp_vertical_bound hγ hc
  obtain ⟨C_i, hC_i, hinf⟩ := norm_thetaShadowPsi_le_of_le_im (by norm_num : (0 : ℝ) < 1 / 2)
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ ‖thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖ *
        t ^ (-(1 / 2 : ℝ) - (m : ℝ))) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_pos : 0 < t := ht
    exact (((continuousAt_thetaShadowPsi_ray (x₀ : ℂ) (by simp [ht_pos])).norm).mul
      (ContinuousAt.rpow continuousAt_id continuousAt_const
        (Or.inl ht_pos.ne'))).continuousWithinAt
  rw [show Ioi (0 : ℝ) = Ioc 0 (1 / 2) ∪ Ioi (1 / 2) by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun h ↦ le_or_gt t (1 / 2) |>.imp (fun hle ↦ ⟨h, hle⟩) id,
      fun h ↦ h.elim And.left fun hgt ↦ by linarith⟩]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := C_v * (((m + 2 : ℕ) : ℝ) / c₀) ^ (m + 2))
        (hs := measure_Ioc_lt_top.ne)).mono' (hmeas.mono_set Ioc_subset_Ioi_self)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ht.1.le _))]
    have h1 := mul_le_mul_of_nonneg_right (hvert t ⟨ht.1, by linarith [ht.2]⟩)
      (Real.rpow_nonneg ht.1.le (-(1 / 2 : ℝ) - (m : ℝ)))
    calc ‖thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖ * t ^ (-(1 / 2 : ℝ) - (m : ℝ))
        ≤ (C_v * t ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / t)) * t ^ (-(1 / 2 : ℝ) - (m : ℝ)) := h1
      _ = C_v * (t ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / t) *
            t ^ (-(1 / 2 : ℝ) - (m : ℝ))) := by ring
      _ ≤ C_v * (((m + 2 : ℕ) : ℝ) / c₀) ^ (m + 2) :=
          mul_le_mul_of_nonneg_left (rpow_mul_exp_inv_le_const m hc₀ ht.1) hC_v.le
  · let K₁ : ℝ := C_i * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ) - (m : ℝ))
    refine (((integrableOn_exp_neg_mul_Ioi (by positivity : 0 < Real.pi / 8)).mono_set
        (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2))).const_mul K₁).mono'
      (hmeas.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2)))
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    have ht_half : (1 / 2 : ℝ) < t := ht; have ht_pos : 0 < t := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ht_pos.le _))]
    have hθ_le : ‖thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C_i * Real.exp (-(Real.pi / 8) * t) :=
      (hinf ((x₀ : ℂ) + (t : ℂ) * Complex.I) (by simp; linarith)).trans_eq
        (by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]; ring_nf)
    exact (mul_le_mul hθ_le (Real.rpow_le_rpow_of_nonpos (by norm_num) ht_half.le
      (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith))
      (Real.rpow_nonneg ht_pos.le _) (by positivity)).trans_eq (by dsimp [K₁]; ring)

private lemma integrableOn_norm_cusp_ray {γ : SL(2, ℤ)} (hγ : γ ∈ ModularGroup.GammaTheta)
    (hc : γ 1 0 ≠ 0) :
    IntegrableOn (fun t : ℝ ↦
      ‖thetaShadowPsi (((-(γ 1 1 : ℝ) / (γ 1 0 : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
      (Ioi 0) := by
  let x₀ : ℝ := -(γ 1 1 : ℝ) / (γ 1 0 : ℝ)
  obtain ⟨C_i, hC_i, hinf⟩ := norm_thetaShadowPsi_le_of_le_im (by norm_num : (0 : ℝ) < 1 / 2)
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ ‖thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖)
      (volume.restrict (Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable
      (fun t ht ↦ ((continuousAt_thetaShadowPsi_ray (x₀ : ℂ)
        (by have : 0 < t := ht; simp [this])).norm).continuousWithinAt) measurableSet_Ioi
  have hmul_int : IntegrableOn (fun t : ℝ ↦
      ‖thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖ * t ^ (-(1 / 2 : ℝ))) (Ioi 0) := by
    simpa [x₀] using integrableOn_norm_cusp_ray_mul_rpow hγ hc 0
  refine (hmul_int.add
      ((integrableOn_exp_neg_mul_Ioi (by positivity : 0 < Real.pi / 8)).const_mul C_i)).mono'
    hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
  have ht_pos : 0 < t := ht
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  by_cases ht1 : t ≤ 1
  · have h1 : 1 ≤ t ^ (-(1 / 2 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left h1
      (norm_nonneg (thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I)))
    have hpos2 : 0 ≤ C_i * Real.exp (-(Real.pi / 8) * t) := by positivity
    dsimp [Pi.add_apply]; linarith
  · push Not at ht1
    have hθ_le : ‖thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C_i * Real.exp (-(Real.pi / 8) * t) :=
      (hinf ((x₀ : ℂ) + (t : ℂ) * Complex.I) (by simp; linarith)).trans_eq
        (by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]; ring_nf)
    have hpos1 : 0 ≤ ‖thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖ * t ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ht_pos.le _)
    dsimp [Pi.add_apply]; linarith

private lemma cpow_neg_half_rot_neg_I {u : ℂ} (hu : 0 < u.im) :
    Complex.exp (-Real.pi * Complex.I / 4) * (-Complex.I * u) ^ (-(1 / 2 : ℂ)) =
      u ^ (-(1 / 2 : ℂ)) := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hIu0 : -Complex.I * u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hu0
  have harg_pos : 0 < u.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hu.le) fun h ↦ by
    have := Complex.arg_eq_zero_iff.mp h.symm; linarith
  have harg_lt : u.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hu.ne')
  have hlog : Complex.log (-Complex.I * u) = Complex.log u - (Real.pi / 2 : ℝ) * Complex.I := by
    have hexp : Complex.exp (Complex.log u - (Real.pi / 2 : ℝ) * Complex.I) = -Complex.I * u := by
      rw [Complex.exp_sub, Complex.exp_log hu0, Complex.exp_mul_I]; simp [div_I]; ring
    rw [← hexp, Complex.log_exp] <;>
    · simp only [Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one]
      linarith [Real.pi_pos]
  rw [Complex.cpow_def_of_ne_zero hIu0, Complex.cpow_def_of_ne_zero hu0, hlog, sub_mul,
    ← Complex.exp_add]; congr 1; push_cast; ring

private noncomputable def rGammaPsiRotated (γ : SL(2, ℤ)) (z : ℂ) : ℂ :=
  let x₀ : ℝ := -(γ 1 1 : ℝ) / (γ 1 0 : ℝ)
  ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ *
    ∫ t in Ioi (0 : ℝ), thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I) *
      (Complex.exp (-Real.pi * Complex.I / 4) *
        (-Complex.I * ((x₀ : ℂ) + (t : ℂ) * Complex.I - z)) ^ (-(1 / 2 : ℂ))) * Complex.I

private lemma rGammaPsiRotated_eq_of_im_nonpos {γ : SL(2, ℤ)} (hc : γ 1 0 ≠ 0) {z : ℂ}
    (hz : z.im ≤ 0) : rGammaPsiRotated γ z = rGammaPsi γ z := by
  dsimp [rGammaPsiRotated]; simp only [rGammaPsi_def, hc, ↓reduceIte, eichlerRayIntegral_def]
  rw [show ((-(γ 1 1 : ℝ) / (γ 1 0 : ℝ) : ℝ) : ℂ) = -(γ 1 1 : ℂ) / (γ 1 0 : ℂ) by push_cast; rfl]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := ht
  have him : 0 < (-(γ 1 1 : ℂ) / (γ 1 0 : ℂ) + (t : ℂ) * Complex.I - z).im := by
    rw [show -(γ 1 1 : ℂ) / (γ 1 0 : ℂ) = ((-(γ 1 1 : ℝ) / (γ 1 0 : ℝ) : ℝ) : ℂ) by
      push_cast; rfl]; simp; linarith
  rw [cpow_neg_half_rot_neg_I him]

private lemma differentiableAt_rGammaPsiRotated {γ : SL(2, ℤ)} (hγ : γ ∈ ModularGroup.GammaTheta)
    (hc : γ 1 0 ≠ 0) {z₁ : ℂ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hball : ∀ z ∈ Metric.ball z₁ δ₀, ∀ t : ℝ, 0 < t →
      -Complex.I * (((-(γ 1 1 : ℝ) / (γ 1 0 : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I - z) ∈
        Complex.slitPlane ∧
      δ₀ ≤ ‖-Complex.I * (((-(γ 1 1 : ℝ) / (γ 1 0 : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I - z)‖) :
    DifferentiableAt ℂ (rGammaPsiRotated γ) z₁ := by
  set x₀ : ℝ := -(γ 1 1 : ℝ) / (γ 1 0 : ℝ)
  let cω : ℂ := Complex.exp (-Real.pi * Complex.I / 4)
  have hcω_norm : ‖cω‖ = 1 := by
    dsimp [cω]; rw [show -(Real.pi : ℂ) * Complex.I / 4 = ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  let F : ℂ → ℝ → ℂ := fun z t ↦
    thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I) *
      (cω * (-Complex.I * ((x₀ : ℂ) + (t : ℂ) * Complex.I - z)) ^ (-(1 / 2 : ℂ))) * Complex.I
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I) *
      (cω * ((-Complex.I / 2) * (-Complex.I * ((x₀ : ℂ) + (t : ℂ) * Complex.I - z)) ^
        (-(3 / 2 : ℂ)))) * Complex.I
  have hmeas_aux (z : ℂ) (hz : z ∈ Metric.ball z₁ δ₀) (e : ℂ) : AEStronglyMeasurable
      (fun t : ℝ ↦ thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I) *
        (-Complex.I * ((x₀ : ℂ) + (t : ℂ) * Complex.I - z)) ^ e) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_pos : 0 < t := ht
    have hcpow_c : ContinuousAt (fun s : ℝ ↦
        (-Complex.I * ((x₀ : ℂ) + (s : ℂ) * Complex.I - z)) ^ e) t :=
      ContinuousAt.comp (f := fun s : ℝ ↦ -Complex.I * ((x₀ : ℂ) + (s : ℂ) * Complex.I - z))
        (_root_.continuousAt_cpow_const (hball z hz t ht_pos).1)
        (by fun_prop : Continuous _).continuousAt
    exact ((continuousAt_thetaShadowPsi_ray (x₀ : ℂ) (by simp [ht_pos])).mul
      hcpow_c).continuousWithinAt
  have hF_meas : ∀ᶠ z in nhds z₁, AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) := by
    filter_upwards [Metric.ball_mem_nhds z₁ hδ₀] with z hz
    have hm := ((hmeas_aux z hz (-(1 / 2 : ℂ))).const_mul cω).mul_const Complex.I
    exact hm.congr (Eventually.of_forall fun t ↦ by dsimp [F]; ring)
  have hF'_meas : AEStronglyMeasurable (F' z₁) (volume.restrict (Ioi 0)) := by
    have hm := ((hmeas_aux z₁ (Metric.mem_ball_self hδ₀) (-(3 / 2 : ℂ))).const_mul
      (cω * (-Complex.I / 2))).mul_const Complex.I
    exact hm.congr (Eventually.of_forall fun t ↦ by dsimp [F']; ring)
  have hF_int : IntegrableOn (F z₁) (Ioi 0) :=
    ((integrableOn_norm_cusp_ray hγ hc).const_mul (δ₀ ^ (-(1 / 2 : ℝ)))).mono'
      hF_meas.self_of_nhds ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        have hge := (hball z₁ (Metric.mem_ball_self hδ₀) t ht).2
        have hne : -Complex.I * ((x₀ : ℂ) + (t : ℂ) * Complex.I - z₁) ≠ 0 :=
          norm_pos_iff.mp (lt_of_lt_of_le hδ₀ hge)
        dsimp [F]; rw [norm_mul, Complex.norm_I, mul_one, norm_mul, norm_mul, hcω_norm, one_mul,
          show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real hne,
          mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hδ₀ hge (by norm_num))
          (norm_nonneg _))
  have h_diff : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ z ∈ Metric.ball z₁ δ₀,
      HasDerivAt (F · t) (F' z t) z :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht z hz ↦ by
      have hsub : HasDerivAt (fun w : ℂ ↦ (x₀ : ℂ) + (t : ℂ) * Complex.I - w) (-1) z :=
        ((hasDerivAt_id z).neg.const_add _).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ sub_eq_add_neg _ _) |>.congr_deriv (by ring)
      have hlin : HasDerivAt (fun w : ℂ ↦ -Complex.I * ((x₀ : ℂ) + (t : ℂ) * Complex.I - w))
          Complex.I z := (hsub.const_mul (-Complex.I)).congr_deriv (by ring)
      exact ((((hlin.cpow_const (hball z hz t ht).1).const_mul cω).const_mul
        (thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I))).mul_const Complex.I).congr_deriv
        (by dsimp [F']; norm_num; ring)
  have h_bd : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ z ∈ Metric.ball z₁ δ₀,
      ‖F' z t‖ ≤ ((1 / 2 : ℝ) * δ₀ ^ (-(3 / 2 : ℝ))) *
        ‖thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖ :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht z hz ↦ by
      have hge := (hball z hz t ht).2
      have hne : -Complex.I * ((x₀ : ℂ) + (t : ℂ) * Complex.I - z) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le hδ₀ hge)
      dsimp [F']; rw [norm_mul, Complex.norm_I, mul_one, norm_mul, norm_mul, hcω_norm, one_mul,
        norm_mul, show ‖-Complex.I / (2 : ℂ)‖ = (1 / 2 : ℝ) by simp,
        show (-(3 / 2 : ℂ)) = ((-(3 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real hne,
        mul_comm ‖thetaShadowPsi _‖]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ₀ hge (by norm_num))
          (by norm_num)) (norm_nonneg _)
  obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₁ hδ₀) hF_meas hF_int hF'_meas h_bd
    ((integrableOn_norm_cusp_ray hγ hc).const_mul _) h_diff
  exact (hd.const_mul _).differentiableAt

/-- The obstruction cocycle $r_{\gamma,\psi}$ is holomorphic on the lower half-plane
$\{z \in \mathbb{C} \mid \mathrm{im}\,z < 0\}$ for every $\gamma \in \Gamma_\theta$. -/
theorem differentiableOn_rGammaPsi_lowerHalfPlane (γ : SL(2, ℤ))
    (hγ : γ ∈ ModularGroup.GammaTheta) :
    DifferentiableOn ℂ (rGammaPsi γ) {z : ℂ | z.im < 0} := by
  by_cases hc : γ 1 0 = 0
  · rw [show rGammaPsi γ = fun _ ↦ 0 from funext (rGammaPsi_of_one_zero_eq_zero hc)]
    exact differentiableOn_const 0
  · refine DifferentiableOn.congr (f := rGammaPsiRotated γ) (fun z₀ hz₀ ↦ ?_)
      (fun z hz ↦ (rGammaPsiRotated_eq_of_im_nonpos hc (le_of_lt hz)).symm)
    have hz₀_neg : z₀.im < 0 := hz₀
    let δ₀ : ℝ := -z₀.im / 2; have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; linarith
    refine (differentiableAt_rGammaPsiRotated hγ hc hδ₀ fun z hz t _ ↦ ?_).differentiableWithinAt
    have hd := (Complex.abs_im_le_norm (z - z₀)).trans_lt (mem_ball_iff_norm.mp hz)
    rw [abs_lt] at hd; simp only [Complex.sub_im] at hd
    have hre : δ₀ < (-Complex.I * (((-(γ 1 1 : ℝ) / (γ 1 0 : ℝ) : ℝ) : ℂ) +
        (t : ℂ) * Complex.I - z)).re := by simp; dsimp [δ₀] at hd ⊢; linarith
    exact ⟨Or.inl (lt_trans hδ₀ hre),
      (hre.le.trans (le_abs_self _)).trans (Complex.abs_re_le_norm _)⟩

/-- The restriction $x \mapsto r_{\gamma,\psi}(x)$ is real-analytic on
$\mathbb{R} \setminus \{\gamma^{-1}(i\infty)\} = \{x \in \mathbb{R} \mid cx + d \neq 0\}$
for every $\gamma \in \Gamma_\theta$. -/
theorem analyticOnNhd_rGammaPsi (γ : SL(2, ℤ)) (hγ : γ ∈ ModularGroup.GammaTheta) :
    AnalyticOnNhd ℝ (fun x : ℝ ↦ rGammaPsi γ (x : ℂ))
      {x : ℝ | (γ 1 0 : ℝ) * x + (γ 1 1 : ℝ) ≠ 0} := by
  by_cases hc : γ 1 0 = 0
  · simp_rw [rGammaPsi_of_one_zero_eq_zero hc]; exact analyticOnNhd_const
  · intro x₀_pt hx₀_pt
    have hc_real : (γ 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
    set x₀ : ℝ := -(γ 1 1 : ℝ) / (γ 1 0 : ℝ)
    have hx_ne : x₀_pt ≠ x₀ := fun h ↦ hx₀_pt (by rw [h]; dsimp [x₀]; field_simp [hc_real]; ring)
    let δ₀ : ℝ := |x₀_pt - x₀| / 2
    have hδ₀ : 0 < δ₀ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hx_ne))
    have hg_diff : DifferentiableOn ℂ (rGammaPsiRotated γ) (Metric.ball (x₀_pt : ℂ) δ₀) := by
      intro z₁ hz₁
      have hd₁ : dist z₁ (x₀_pt : ℂ) < δ₀ := Metric.mem_ball.mp hz₁
      let r₁ : ℝ := (δ₀ - dist z₁ (x₀_pt : ℂ)) / 2
      have hr₁ : 0 < r₁ := half_pos (sub_pos.mpr hd₁)
      refine (differentiableAt_rGammaPsiRotated hγ hc hr₁ fun z hz t _ ↦ ?_)
        |>.differentiableWithinAt
      have hz_in : z ∈ Metric.ball (x₀_pt : ℂ) δ₀ :=
        Metric.ball_subset_ball' (by dsimp [r₁]; linarith) hz
      have hd : |z.re - x₀_pt| < δ₀ := by
        simpa using (Complex.abs_re_le_norm (z - (x₀_pt : ℂ))).trans_lt
          (mem_ball_iff_norm.mp hz_in)
      have htri : |x₀_pt - x₀| - |z.re - x₀_pt| ≤ |z.re - x₀| := by
        simpa [abs_sub_comm z.re x₀_pt] using abs_sub_abs_le_abs_sub (x₀_pt - x₀) (x₀_pt - z.re)
      have hre_gt : r₁ < |z.re - x₀| := by
        have : 0 ≤ dist z₁ (x₀_pt : ℂ) := dist_nonneg
        have hδ_eq : |x₀_pt - x₀| = 2 * δ₀ := by dsimp [δ₀]; ring
        have hr₁_le : r₁ ≤ δ₀ / 2 := by dsimp [r₁]; linarith
        linarith
      let u := -Complex.I * ((x₀ : ℂ) + (t : ℂ) * Complex.I - z)
      have hu_im : u.im = z.re - x₀ := by simp [u]
      exact ⟨Or.inr (hu_im ▸ abs_pos.mp (lt_trans hr₁ hre_gt)),
        (hre_gt.le.trans_eq (by rw [hu_im])).trans (Complex.abs_im_le_norm u)⟩
    have hg_an : AnalyticAt ℂ (rGammaPsiRotated γ) (x₀_pt : ℂ) :=
      hg_diff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))
    exact ((hg_an.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt x₀_pt)).congr
      (Eventually.of_forall fun y ↦ rGammaPsiRotated_eq_of_im_nonpos hc (by simp))

/-- Continuity of the obstruction cocycle $r_{\gamma,\psi}$ on the closed lower half-plane
$\{z \in \mathbb{C} \mid \mathrm{im}\,z \le 0\}$ for every $\gamma \in \Gamma_\theta$. -/
theorem continuousOn_rGammaPsi_closedLowerHalfPlane {γ : SL(2, ℤ)}
    (hγ : γ ∈ ModularGroup.GammaTheta) :
    ContinuousOn (rGammaPsi γ) {z : ℂ | z.im ≤ 0} := by
  by_cases hc : γ 1 0 = 0
  · rw [show rGammaPsi γ = fun _ ↦ 0 from funext (rGammaPsi_of_one_zero_eq_zero hc)]
    exact continuousOn_const
  · let x₀ : ℝ := -(γ 1 1 : ℝ) / (γ 1 0 : ℝ)
    let F : ℂ → ℝ → ℂ := fun z t ↦
      thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I) *
        ((x₀ : ℂ) + (t : ℂ) * Complex.I - z) ^ (-(1 / 2 : ℂ)) * Complex.I
    have hbound_int : IntegrableOn (fun t : ℝ ↦
        ‖thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖ * t ^ (-(1 / 2 : ℝ))) (Ioi 0) := by
      simpa [x₀] using integrableOn_norm_cusp_ray_mul_rpow hγ hc 0
    have hint_cont : ContinuousOn (fun z : ℂ ↦ ∫ t in Ioi (0 : ℝ), F z t) {z : ℂ | z.im ≤ 0} := by
      refine continuousOn_of_dominated (fun z hz ↦ ?_) (fun z hz ↦ ?_) hbound_int ?_
      · have hz_le : z.im ≤ 0 := hz
        refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
        have ht_pos : 0 < t := ht
        have hcpow_c : ContinuousAt (fun s : ℝ ↦ ((x₀ : ℂ) + (s : ℂ) * Complex.I - z) ^
            (-(1 / 2 : ℂ))) t :=
          ContinuousAt.comp (f := fun s : ℝ ↦ (x₀ : ℂ) + (s : ℂ) * Complex.I - z)
            (_root_.continuousAt_cpow_const (Or.inr (by simp; linarith)))
            (by fun_prop : Continuous _).continuousAt
        exact (((continuousAt_thetaShadowPsi_ray (x₀ : ℂ) (by simp [ht_pos])).mul hcpow_c).mul
          continuousAt_const).continuousWithinAt
      · have hz_le : z.im ≤ 0 := hz
        refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
        have ht_pos : 0 < t := ht
        have him : t ≤ ((x₀ : ℂ) + (t : ℂ) * Complex.I - z).im := by simp; linarith
        have hge : t ≤ ‖(x₀ : ℂ) + (t : ℂ) * Complex.I - z‖ :=
          (him.trans (le_abs_self _)).trans (Complex.abs_im_le_norm _)
        have hne : (x₀ : ℂ) + (t : ℂ) * Complex.I - z ≠ 0 :=
          norm_pos_iff.mp (lt_of_lt_of_le ht_pos hge)
        dsimp [F]; rw [norm_mul, Complex.norm_I, mul_one, norm_mul,
          show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real hne]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht_pos hge (by norm_num))
          (norm_nonneg _)
      · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht z hz ↦ ?_
        have ht_pos : 0 < t := ht; have hz_le : z.im ≤ 0 := hz
        exact ((continuousAt_const.mul (ContinuousAt.comp
          (f := fun w : ℂ ↦ (x₀ : ℂ) + (t : ℂ) * Complex.I - w)
          (_root_.continuousAt_cpow_const (Or.inr (by simp; linarith)))
          (by fun_prop : Continuous _).continuousAt)).mul continuousAt_const).continuousWithinAt
    have hr_eq : rGammaPsi γ = fun z ↦
        ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ * ∫ t in Ioi (0 : ℝ), F z t := by
      ext z; simp only [rGammaPsi_def, hc, ↓reduceIte, eichlerRayIntegral_def, F]
      rw [show (x₀ : ℂ) = -(γ 1 1 : ℂ) / (γ 1 0 : ℂ) by dsimp [x₀]; push_cast; rfl]
    rw [hr_eq]; exact continuousOn_const.mul hint_cont

/-- The restriction $x \mapsto r_{\gamma,\psi}(x)$ extends $C^\infty$-smoothly to the entire real
line $\mathbb{R}$ for every $\gamma \in \Gamma_\theta$. -/
theorem contDiff_rGammaPsi (γ : SL(2, ℤ)) (hγ : γ ∈ ModularGroup.GammaTheta) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ rGammaPsi γ (x : ℂ)) := by
  by_cases hc : γ 1 0 = 0
  · simp_rw [rGammaPsi_of_one_zero_eq_zero hc]; exact contDiff_const
  · set x₀ : ℝ := -(γ 1 1 : ℝ) / (γ 1 0 : ℝ)
    let G : ℕ → ℝ → ℝ → ℂ := fun m x t ↦
      thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I) *
        ((x₀ : ℂ) + (t : ℂ) * Complex.I - (x : ℂ)) ^ (-(1 / 2 : ℂ) - (m : ℂ)) * Complex.I
    let I_ray : ℕ → ℝ → ℂ := fun m x ↦ ∫ t in Ioi (0 : ℝ), G m x t
    have hG_meas (m : ℕ) (x : ℝ) : AEStronglyMeasurable (G m x) (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      have ht_pos : 0 < t := ht
      have hcpow_c : ContinuousAt (fun s : ℝ ↦ ((x₀ : ℂ) + (s : ℂ) * Complex.I - (x : ℂ)) ^
          (-(1 / 2 : ℂ) - (m : ℂ))) t :=
        ContinuousAt.comp (f := fun s : ℝ ↦ (x₀ : ℂ) + (s : ℂ) * Complex.I - (x : ℂ))
          (_root_.continuousAt_cpow_const (Or.inr (by simp [ht_pos.ne'])))
          (by fun_prop : Continuous _).continuousAt
      exact (((continuousAt_thetaShadowPsi_ray (x₀ : ℂ) (by simp [ht_pos])).mul hcpow_c).mul
        continuousAt_const).continuousWithinAt
    have hG_bd (m : ℕ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
        ‖G m x t‖ ≤ ‖thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖ *
          t ^ (-(1 / 2 : ℝ) - (m : ℝ)) := by
      let u := (x₀ : ℂ) + (t : ℂ) * Complex.I - (x : ℂ)
      have hge : t ≤ ‖u‖ :=
        (show |u.im| = t by simp [u, abs_of_pos ht]) ▸ Complex.abs_im_le_norm u
      have hne : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le ht hge)
      dsimp [G]; rw [norm_mul, Complex.norm_I, mul_one, norm_mul,
        show -(1 / 2 : ℂ) - (m : ℂ) = ((-(1 / 2 : ℝ) - (m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        norm_cpow_real hne]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht hge
        (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)) (norm_nonneg _)
    have hI_cont (m : ℕ) : Continuous (I_ray m) :=
      continuous_of_dominated (hG_meas m)
        (fun x ↦ (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hG_bd m x ht)
        (integrableOn_norm_cusp_ray_mul_rpow hγ hc m)
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ continuous_iff_continuousAt.mpr
          fun x ↦ (continuousAt_const.mul (ContinuousAt.comp
            (f := fun y : ℝ ↦ (x₀ : ℂ) + (t : ℂ) * Complex.I - (y : ℂ))
            (_root_.continuousAt_cpow_const (Or.inr (by have : 0 < t := ht; simp [this.ne'])))
            (by fun_prop : Continuous _).continuousAt)).mul continuousAt_const)
    have hI_deriv (m : ℕ) (x : ℝ) :
        HasDerivAt (I_ray m) ((1 / 2 + (m : ℂ)) * I_ray (m + 1) x) x := by
      let F' : ℝ → ℝ → ℂ := fun y t ↦ (1 / 2 + (m : ℂ)) * G (m + 1) y t
      have hF_int : IntegrableOn (G m x) (Ioi 0) :=
        (integrableOn_norm_cusp_ray_mul_rpow hγ hc m).mono' (hG_meas m x)
          ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hG_bd m x ht)
      have h_diff : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ y ∈ (univ : Set ℝ),
          HasDerivAt (G m · t) (F' y t) y :=
        (ae_restrict_mem measurableSet_Ioi).mono fun t ht y _ ↦ by
          have ht_pos : 0 < t := ht
          have hslit : (x₀ : ℂ) + (t : ℂ) * Complex.I - (y : ℂ) ∈ Complex.slitPlane :=
            Or.inr (by simp [ht_pos.ne'])
          have hsub : HasDerivAt (fun u : ℝ ↦ (x₀ : ℂ) + (t : ℂ) * Complex.I - (u : ℂ)) (-1) y :=
            (Complex.ofRealCLM.hasDerivAt.neg.const_add _).congr_of_eventuallyEq
              (Eventually.of_forall fun u ↦ (sub_eq_add_neg _ _).symm) |>.congr_deriv (by simp)
          have hc_d : HasDerivAt (fun w : ℂ ↦ w ^ (-(1 / 2 : ℂ) - (m : ℂ)))
              ((-(1 / 2 : ℂ) - (m : ℂ)) *
                ((x₀ : ℂ) + (t : ℂ) * Complex.I - (y : ℂ)) ^ (-(1 / 2 : ℂ) - (m : ℂ) - 1))
              ((x₀ : ℂ) + (t : ℂ) * Complex.I - (y : ℂ)) := by
            simpa using (hasDerivAt_id _).cpow_const hslit
          have hcomp :=
            HasDerivAt.comp (h₂ := fun w : ℂ ↦ w ^ (-(1 / 2 : ℂ) - (m : ℂ))) y hc_d hsub
          refine ((hcomp.const_mul (thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I))).mul_const
            Complex.I).congr_deriv ?_
          dsimp [F', G]; rw [show -(1 / 2 : ℂ) - (m : ℂ) - 1 = -(1 / 2 : ℂ) - ((m + 1 : ℕ) : ℂ) by
            push_cast; ring]; ring
      have h_bd : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ y ∈ (univ : Set ℝ),
          ‖F' y t‖ ≤ (1 / 2 + (m : ℝ)) * (‖thetaShadowPsi ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖ *
            t ^ (-(1 / 2 : ℝ) - ((m + 1 : ℕ) : ℝ))) :=
        (ae_restrict_mem measurableSet_Ioi).mono fun t ht y _ ↦ by
          dsimp [F']; rw [norm_mul, show ‖(1 / 2 : ℂ) + (m : ℂ)‖ = 1 / 2 + (m : ℝ) by
            rw [show (1 / 2 : ℂ) + (m : ℂ) = ((1 / 2 + (m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
          exact mul_le_mul_of_nonneg_left (hG_bd (m + 1) y ht) (by positivity)
      obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
        (Eventually.of_forall (hG_meas m)) hF_int ((hG_meas (m + 1) x).const_mul _) h_bd
        ((integrableOn_norm_cusp_ray_mul_rpow hγ hc (m + 1)).const_mul _) h_diff
      simpa [F', integral_const_mul, I_ray] using hd
    have hcd_all (n : ℕ) : ∀ m : ℕ, ContDiff ℝ n (I_ray m) := by
      induction n with
      | zero => intro m; exact contDiff_zero.mpr (hI_cont m)
      | succ n ih =>
        intro m; rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        refine ⟨fun x ↦ (hI_deriv m x).differentiableAt, by simp, ?_⟩
        rw [show deriv (I_ray m) = fun x ↦ (1 / 2 + (m : ℂ)) * I_ray (m + 1) x from
          funext fun x ↦ (hI_deriv m x).deriv]
        exact contDiff_const.mul (ih (m + 1))
    have hr_eq : (fun x : ℝ ↦ rGammaPsi γ (x : ℂ)) =
        fun x ↦ ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ * I_ray 0 x := by
      ext x; simp only [rGammaPsi_def, hc, ↓reduceIte, eichlerRayIntegral_def, I_ray, G,
        Nat.cast_zero, sub_zero]
      rw [show (x₀ : ℂ) = -(γ 1 1 : ℂ) / (γ 1 0 : ℂ) by dsimp [x₀]; push_cast; rfl]
    rw [hr_eq]; exact contDiff_const.mul (contDiff_infty.mpr fun n ↦ hcd_all n 0)

/-- The dilated obstruction cocycle $R_{\delta,\psi}$ is holomorphic on the lower half-plane
$\{z \in \mathbb{C} \mid \mathrm{im}\,z < 0\}$ for every $\delta \in \Gamma_\Theta$. -/
theorem differentiableOn_RDeltaPsi_lowerHalfPlane (δ : gammaThetaConj) :
    DifferentiableOn ℂ (RDeltaPsi δ) {z : ℂ | z.im < 0} := by
  rw [show RDeltaPsi δ = fun τ ↦ rGammaPsi (conjByD δ) (2 * τ) from funext (RDeltaPsi_def δ)]
  refine (differentiableOn_rGammaPsi_lowerHalfPlane (conjByD δ) (conjByD_mem_gammaTheta δ)).comp
    (differentiable_id.const_mul 2).differentiableOn fun z hz ↦ ?_
  have hz_neg : z.im < 0 := hz
  change (2 * z).im < 0
  rw [show (2 * z).im = 2 * z.im by simp]; linarith

/-- The restriction $x \mapsto R_{\delta,\psi}(x)$ extends $C^\infty$-smoothly to the entire real
line $\mathbb{R}$ for every $\delta \in \Gamma_\Theta$. -/
theorem contDiff_RDeltaPsi (δ : gammaThetaConj) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ RDeltaPsi δ (x : ℂ)) := by
  simp_rw [RDeltaPsi_def]
  have h2 : (fun x : ℝ ↦ rGammaPsi (conjByD δ) (2 * (x : ℂ))) =
      fun x : ℝ ↦ rGammaPsi (conjByD δ) (((2 * x : ℝ) : ℂ)) := by ext x; push_cast; rfl
  rw [h2]
  exact (contDiff_rGammaPsi (conjByD δ) (conjByD_mem_gammaTheta δ)).comp
    (contDiff_const.mul contDiff_id)

/-- The restriction $x \mapsto R_{\delta,\psi}(x)$ is real-analytic on
$\mathbb{R} \setminus \{\delta^{-1}(i\infty)\} = \{x \in \mathbb{R} \mid cx + d \neq 0\}$
for every $\delta \in \Gamma_\Theta$. -/
theorem analyticOnNhd_RDeltaPsi (δ : gammaThetaConj) :
    AnalyticOnNhd ℝ (fun x : ℝ ↦ RDeltaPsi δ (x : ℂ))
      {x : ℝ | (δ.1 1 0 : ℝ) * x + (δ.1 1 1 : ℝ) ≠ 0} := by
  simp_rw [RDeltaPsi_def]
  have hdvd : (32 : ℤ) ∣ δ.1 1 0 := ((mem_gammaThetaConj_iff δ.1).mp δ.2).2.2
  have hdiv : (2 : ℝ) * ((δ.1 1 0 / 2 : ℤ) : ℝ) = (δ.1 1 0 : ℝ) := by
    exact_mod_cast Int.mul_ediv_cancel' (by omega)
  have h2 : (fun x : ℝ ↦ rGammaPsi (conjByD δ) (2 * (x : ℂ))) =
      fun x : ℝ ↦ rGammaPsi (conjByD δ) (((2 * x : ℝ) : ℂ)) := by ext x; push_cast; rfl
  rw [h2]
  refine (analyticOnNhd_rGammaPsi (conjByD δ) (conjByD_mem_gammaTheta δ)).comp
    (analyticOnNhd_const.mul analyticOnNhd_id) fun x hx ↦ ?_
  have hx' : (δ.1 1 0 : ℝ) * x + (δ.1 1 1 : ℝ) ≠ 0 := hx
  change ((conjByD δ) 1 0 : ℝ) * (2 * x) + ((conjByD δ) 1 1 : ℝ) ≠ 0
  simp only [conjByD_apply_one_zero, conjByD_apply_one_one]
  intro h0; apply hx'; linear_combination h0 - x * hdiv

/-! ### 2. Non-tangential Stolz-cone convergence of `eichlerLower` -/

private lemma integrableOn_rpow_neg_half_mul_exp_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-a * t)) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-a * t))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    exact ((ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl (ht : 0 < t).ne')).mul (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul continuousAt_id))).continuousWithinAt
  rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun h ↦ le_or_gt t 1 |>.imp (fun hle ↦ ⟨h, hle⟩) id,
      fun h ↦ h.elim And.left fun hgt ↦ by linarith⟩]
  refine IntegrableOn.union ?_ ?_
  · refine (intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).1.mono' (hmeas.mono_set Ioc_subset_Ioi_self)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _)
      (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
  · refine ((integrableOn_exp_neg_mul_Ioi ha).mono_set (Ioi_subset_Ioi zero_le_one)).mono'
      (hmeas.mono_set (Ioi_subset_Ioi zero_le_one))
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    have ht1 : 1 < t := ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by norm_num))

private lemma rpow_neg_half_sub_le {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    t ^ (-(1 / 2 : ℝ)) - (t + 2 * y) ^ (-(1 / 2 : ℝ)) ≤ y / (t * Real.sqrt t) := by
  let a : ℝ := Real.sqrt t; let b : ℝ := Real.sqrt (t + 2 * y)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr ht
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hid : a⁻¹ - b⁻¹ = (b ^ 2 - a ^ 2) / (a * b * (a + b)) := by
    field_simp [ha_pos.ne', hb_pos.ne', (by positivity : a + b ≠ 0)]; ring
  have hden : 2 * (a ^ 2 * a) ≤ a * b * (a + b) := by
    calc 2 * (a ^ 2 * a) = a * a * (a + a) := by ring
      _ ≤ a * b * (a + b) := by gcongr
  calc t ^ (-(1 / 2 : ℝ)) - (t + 2 * y) ^ (-(1 / 2 : ℝ))
      = (2 * y) / (a * b * (a + b)) := by
          rw [Real.rpow_neg ht.le, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow,
            ← Real.sqrt_eq_rpow]; dsimp [a, b] at hid ⊢
          rw [hid, Real.sq_sqrt (by linarith), Real.sq_sqrt ht.le]; ring_nf
    _ ≤ (2 * y) / (2 * (a ^ 2 * a)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = y / (t * Real.sqrt t) := by rw [Real.sq_sqrt ht.le]; dsimp [a]; ring

private lemma rpow_neg_three_halves_mul_exp_inv_le_three {c₀ t : ℝ} (hc₀ : 0 < c₀) (ht : 0 < t) :
    t ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / (2 * t)) / (t * Real.sqrt t) ≤ (6 / c₀) ^ 3 := by
  have hcomb : t ^ (-(3 / 2 : ℝ)) / (t * Real.sqrt t) = (t ^ 3)⁻¹ := by
    rw [Real.sqrt_eq_rpow]
    have hmul : t * t ^ (1 / 2 : ℝ) = t ^ (3 / 2 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht]; norm_num
    rw [hmul, div_eq_mul_inv, ← Real.rpow_neg ht.le, ← Real.rpow_add ht,
      show -(3 / 2 : ℝ) + -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg ht.le, Real.rpow_natCast]
  rw [mul_div_right_comm, hcomb, neg_div, Real.exp_neg, ← mul_inv, ← one_div,
    div_le_iff₀ (mul_pos (pow_pos ht 3) (Real.exp_pos (c₀ / (2 * t))))]
  let u : ℝ := c₀ / (6 * t)
  have hu_le : u ^ 3 ≤ Real.exp (c₀ / (2 * t)) :=
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp u] : u ≤ Real.exp u)
      3).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; dsimp [u]; field_simp [ht.ne']; ring)
  calc (1 : ℝ)
      = (6 / c₀) ^ 3 * t ^ 3 * u ^ 3 := by dsimp [u]; field_simp [hc₀.ne', ht.ne']
    _ ≤ (6 / c₀) ^ 3 * t ^ 3 * Real.exp (c₀ / (2 * t)) :=
        mul_le_mul_of_nonneg_left hu_le (by positivity)
    _ = (6 / c₀) ^ 3 * (t ^ 3 * Real.exp (c₀ / (2 * t))) := by ring

private lemma inv_mul_exp_inv_le_self {c₀ y : ℝ} (hc₀ : 0 < c₀) (hy : 0 < y) :
    y⁻¹ * Real.exp (-c₀ / (2 * y)) ≤ (16 / c₀ ^ 2) * y := by
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  let u : ℝ := c₀ / (4 * y)
  have hu2 : u ^ 2 ≤ Real.exp (c₀ / (2 * y)) :=
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp u] : u ≤ Real.exp u)
      2).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; dsimp [u]; field_simp [hy.ne']; ring)
  calc y⁻¹
      = (16 / c₀ ^ 2) * y * u ^ 2 := by dsimp [u]; field_simp [hc₀.ne', hy.ne']; ring
    _ ≤ (16 / c₀ ^ 2) * y * Real.exp (c₀ / (2 * y)) :=
        mul_le_mul_of_nonneg_left hu2 (by positivity)

/-- Non-tangential Stolz-cone convergence of the lower-half-plane Eichler integral:
$E(z) \to \vartheta_\psi(\alpha)$ as $z \to \alpha$ inside any lower Stolz cone
$\{z \in \mathbb{C} \mid \mathrm{im}\,z < 0,\; |\mathrm{re}\,z - \alpha| \le K(-\mathrm{im}\,z)\}$
for every $\alpha \in \mathbb{Q}$. -/
theorem tendsto_eichlerLower_cone_rat (α : ℚ) {K : ℝ} (hK : 0 < K) :
    Tendsto eichlerLower
      (nhdsWithin (α : ℂ) {z : ℂ | z.im < 0 ∧ |z.re - (α : ℝ)| ≤ K * (-z.im)})
      (nhds (varthetaPsiRat α)) := by
  let S_low : Set ℂ := {z : ℂ | z.im < 0 ∧ |z.re - (α : ℝ)| ≤ K * (-z.im)}
  let S_up : Set ℂ := {w : ℂ | 0 < w.im ∧ |w.re - (α : ℝ)| ≤ K * w.im}
  have hconj_lim : Tendsto (starRingEnd ℂ) (nhdsWithin (α : ℂ) S_low)
      (nhdsWithin (α : ℂ) S_up) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by have hc := Complex.continuous_conj.tendsto (α : ℂ)
          simpa using hc.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun z hz ↦ ⟨by simpa using hz.1, by simpa using hz.2⟩⟩
  have hlim_vt : Tendsto (fun z : ℂ ↦ varthetaPsi (starRingEnd ℂ z))
      (nhdsWithin (α : ℂ) S_low) (nhds (varthetaPsiRat α)) :=
    (tendsto_varthetaPsi_cone_rat α hK).comp hconj_lim
  obtain ⟨C_c, hC_c, c₀, hc₀, δ_c, hδ_c, hcusp⟩ := thetaShadowPsi_cusp_approach_bound_rat α hK
  let δ₁ : ℝ := min (δ_c / 2) (1 / 2)
  have hδ₁ : 0 < δ₁ := lt_min (half_pos hδ_c) (by norm_num)
  obtain ⟨C_i, hC_i, hinf⟩ := norm_thetaShadowPsi_le_of_le_im hδ₁
  let P0 : ℝ := ‖((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹‖
  let I_exp : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-(Real.pi / 8) * t)
  let K_tot : ℝ := P0 * (2 * C_c * (16 / c₀ ^ 2) +
    C_c * (6 / c₀) ^ 3 * δ₁ + C_i * (δ₁ * Real.sqrt δ₁)⁻¹ * I_exp)
  have hdiff_bound : ∀ z ∈ S_low, ‖z - (α : ℂ)‖ < δ₁ →
      ‖eichlerLower z - varthetaPsi (starRingEnd ℂ z)‖ ≤ K_tot * (-z.im) := by
    intro z hz hdist
    let w : ℂ := starRingEnd ℂ z
    let y : ℝ := -z.im
    have hy_pos : 0 < y := by dsimp [y]; linarith [hz.1]
    have hy_le : y ≤ δ₁ := by
      have him_eq : y = |(z - (α : ℂ)).im| := by simp [y, abs_of_neg hz.1]
      exact (him_eq ▸ Complex.abs_im_le_norm (z - (α : ℂ))).trans hdist.le
    have hw_im : w.im = y := by simp [w, y]
    have hw_cone : |w.re - (α : ℝ)| ≤ K * y := by simpa [w, y] using hz.2
    rw [eichlerLower_def, varthetaPsi_eq_eichlerRayIntegral (by rw [hw_im]; exact hy_pos),
      eichlerRayIntegral_def, eichlerRayIntegral_def, ← mul_sub]
    let f₁ : ℝ → ℂ := fun t ↦
      thetaShadowPsi (w + (t : ℂ) * Complex.I) * (w + (t : ℂ) * Complex.I - z) ^ (-(1 / 2 : ℂ)) *
        Complex.I
    let f₂ : ℝ → ℂ := fun t ↦
      thetaShadowPsi (w + (t : ℂ) * Complex.I) * (w + (t : ℂ) * Complex.I - w) ^ (-(1 / 2 : ℂ)) *
        Complex.I
    obtain ⟨C_y, hC_y, hbd_y⟩ := norm_thetaShadowPsi_le_of_le_im hy_pos
    have hdom_int : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(Real.pi / 8) * t)) (Ioi 0) :=
      integrableOn_rpow_neg_half_mul_exp_Ioi (by positivity)
    have hint_ray (ζ : ℂ) (hζ : ζ.im ≤ w.im) : IntegrableOn (fun t : ℝ ↦
        thetaShadowPsi (w + (t : ℂ) * Complex.I) * (w + (t : ℂ) * Complex.I - ζ) ^
          (-(1 / 2 : ℂ)) * Complex.I) (Ioi 0) := by
      have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ thetaShadowPsi (w + (t : ℂ) * Complex.I) *
          (w + (t : ℂ) * Complex.I - ζ) ^ (-(1 / 2 : ℂ)) * Complex.I)
          (volume.restrict (Ioi 0)) := by
        refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
        have ht_pos : 0 < t := ht
        have hcp : ContinuousAt (fun s : ℝ ↦
            (w + (s : ℂ) * Complex.I - ζ) ^ (-(1 / 2 : ℂ))) t :=
          ContinuousAt.comp (f := fun s : ℝ ↦ w + (s : ℂ) * Complex.I - ζ)
            (_root_.continuousAt_cpow_const (Or.inr (by simp; linarith)))
            (by fun_prop : Continuous _).continuousAt
        exact (((continuousAt_thetaShadowPsi_ray w (by simp; linarith)).mul hcp).mul
          continuousAt_const).continuousWithinAt
      refine (hdom_int.const_mul C_y).mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono
        fun t ht ↦ ?_)
      have ht_pos : 0 < t := ht
      have hθ : ‖thetaShadowPsi (w + (t : ℂ) * Complex.I)‖ ≤
          C_y * Real.exp (-(Real.pi / 8) * t) :=
        (hbd_y (w + (t : ℂ) * Complex.I) (by simp [hw_im]; linarith)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
            simp [hw_im]; nlinarith [Real.pi_pos, hy_pos])) hC_y.le)
      have him_ge : t ≤ ‖w + (t : ℂ) * Complex.I - ζ‖ :=
        (show t ≤ (w + (t : ℂ) * Complex.I - ζ).im by simp; linarith).trans
          ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      have hne : w + (t : ℂ) * Complex.I - ζ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le ht_pos him_ge)
      have hcp : ‖(w + (t : ℂ) * Complex.I - ζ) ^ (-(1 / 2 : ℂ))‖ ≤ t ^ (-(1 / 2 : ℝ)) := by
        rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real hne]
        exact Real.rpow_le_rpow_of_nonpos ht_pos him_ge (by norm_num)
      rw [norm_mul, Complex.norm_I, mul_one, norm_mul]
      exact (mul_le_mul hθ hcp (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hf₁_int : IntegrableOn f₁ (Ioi 0) := hint_ray z (by linarith [hz.1, hw_im])
    have hf₂_int : IntegrableOn f₂ (Ioi 0) := hint_ray w le_rfl
    rw [norm_mul, ← integral_sub hf₁_int hf₂_int]
    let g : ℝ → ℝ := fun t ↦ ‖f₁ t - f₂ t‖
    have hg_int : IntegrableOn g (Ioi 0) := (hf₁_int.sub hf₂_int).norm
    have hg_eq {t : ℝ} (ht : 0 < t) : g t = ‖thetaShadowPsi (w + (t : ℂ) * Complex.I)‖ *
        (t ^ (-(1 / 2 : ℝ)) - (t + 2 * y) ^ (-(1 / 2 : ℝ))) := by
      have hwz : w + (t : ℂ) * Complex.I - z = ((t + 2 * y : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [w, y]; ring
      have hww : w + (t : ℂ) * Complex.I - w = (t : ℂ) * Complex.I := by ring
      have hsub_eq : f₁ t - f₂ t = thetaShadowPsi (w + (t : ℂ) * Complex.I) *
          (((t + 2 * y) ^ (-(1 / 2 : ℝ)) - t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-Real.pi * Complex.I / 4) * Complex.I := by
        dsimp [f₁, f₂]
        rw [hwz, hww, cpow_neg_half_pos_mul_I (by positivity), cpow_neg_half_pos_mul_I ht]
        push_cast; ring
      have hle_rp : (t + 2 * y) ^ (-(1 / 2 : ℝ)) ≤ t ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos ht (by linarith) (by norm_num)
      dsimp [g]; rw [hsub_eq, norm_mul, Complex.norm_I, mul_one, norm_mul,
        show -Real.pi * Complex.I / 4 = ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hle_rp), neg_sub]
    have hg_split : ∫ t in Ioi (0 : ℝ), g t =
        (∫ t in Ioc (0 : ℝ) y, g t) + (∫ t in Ioc y δ₁, g t) + (∫ t in Ioi δ₁, g t) := by
      have hU1 : Ioi (0 : ℝ) = Ioc 0 δ₁ ∪ Ioi δ₁ := by
        ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
        exact ⟨fun h ↦ le_or_gt t δ₁ |>.imp (fun hle ↦ ⟨h, hle⟩) id,
          fun h ↦ h.elim And.left fun hgt ↦ by linarith⟩
      have hU2 : Ioc (0 : ℝ) δ₁ = Ioc 0 y ∪ Ioc y δ₁ := by
        ext t; simp only [mem_union, mem_Ioc]
        exact ⟨fun ⟨h0, h1⟩ ↦ le_or_gt t y |>.imp (fun hle ↦ ⟨h0, hle⟩) (fun hgt ↦ ⟨hgt, h1⟩),
          fun h ↦ h.elim (fun ⟨h0, hle⟩ ↦ ⟨h0, hle.trans hy_le⟩) fun ⟨hgt, h1⟩ ↦
            ⟨by linarith, h1⟩⟩
      rw [hU1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hg_int.mono_set Ioc_subset_Ioi_self)
          (hg_int.mono_set (Ioi_subset_Ioi hδ₁.le)),
        hU2, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hg_int.mono_set Ioc_subset_Ioi_self)
          (hg_int.mono_set fun _ ht ↦ lt_trans hy_pos ht.1)]
    have hθ_cone {t : ℝ} (ht0 : 0 < t) (ht_δ : t ≤ δ₁) :
        ‖thetaShadowPsi (w + (t : ℂ) * Complex.I)‖ ≤
          C_c * (y + t) ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / (y + t)) := by
      have hu_im : (w + (t : ℂ) * Complex.I).im = y + t := by simp [hw_im]
      have hu_le : (w + (t : ℂ) * Complex.I).im ≤ δ_c := by
        rw [hu_im]; linarith [hy_le.trans (min_le_left _ _), ht_δ.trans (min_le_left _ _)]
      have hu_cone : |(w + (t : ℂ) * Complex.I).re - (α : ℝ)| ≤
          K * (w + (t : ℂ) * Complex.I).im := by
        rw [show (w + (t : ℂ) * Complex.I).re = w.re by simp, hu_im]; nlinarith
      simpa [hu_im] using hcusp (w + (t : ℂ) * Complex.I) (by rw [hu_im]; linarith) hu_le hu_cone
    have hpiece1 : ∫ t in Ioc (0 : ℝ) y, g t ≤ 2 * C_c * (16 / c₀ ^ 2) * y := by
      let M₁ : ℝ := C_c * y ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / (2 * y))
      have hint_rp : IntegrableOn (fun t : ℝ ↦ M₁ * t ^ (-(1 / 2 : ℝ))) (Ioc 0 y) :=
        (intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).1.const_mul M₁
      have hmono := setIntegral_mono_on (hg_int.mono_set Ioc_subset_Ioi_self) hint_rp
        measurableSet_Ioc fun t ht ↦ ?_
      · have hint_val : ∫ t in Ioc (0 : ℝ) y, M₁ * t ^ (-(1 / 2 : ℝ)) =
            M₁ * (2 * y ^ (1 / 2 : ℝ)) := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hy_pos.le,
            integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))),
            Real.zero_rpow (by norm_num : -(1 / 2 : ℝ) + 1 ≠ 0),
            show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
          ring
        have hcomb : y ^ (-(3 / 2 : ℝ)) * y ^ (1 / 2 : ℝ) = y⁻¹ := by
          rw [← Real.rpow_add hy_pos, show -(3 / 2 : ℝ) + (1 / 2 : ℝ) = -1 by norm_num,
            Real.rpow_neg_one]
        calc ∫ t in Ioc (0 : ℝ) y, g t
            ≤ M₁ * (2 * y ^ (1 / 2 : ℝ)) := hmono.trans_eq hint_val
          _ = 2 * C_c * (y⁻¹ * Real.exp (-c₀ / (2 * y))) := by
              dsimp [M₁]; rw [← hcomb]; ring
          _ ≤ 2 * C_c * ((16 / c₀ ^ 2) * y) :=
              mul_le_mul_of_nonneg_left (inv_mul_exp_inv_le_self hc₀ hy_pos) (by positivity)
          _ = 2 * C_c * (16 / c₀ ^ 2) * y := by ring
      · have ht_pos : 0 < t := ht.1; have ht_le : t ≤ y := ht.2
        have hθ_bd : ‖thetaShadowPsi (w + (t : ℂ) * Complex.I)‖ ≤ M₁ :=
          (hθ_cone ht_pos (ht_le.trans hy_le)).trans <| by
            dsimp [M₁]
            have hrp := Real.rpow_le_rpow_of_nonpos hy_pos (by linarith : y ≤ y + t)
              (by norm_num : -(3 / 2 : ℝ) ≤ 0)
            have hexp : Real.exp (-c₀ / (y + t)) ≤ Real.exp (-c₀ / (2 * y)) :=
              Real.exp_le_exp.mpr (by
                rw [neg_div, neg_div, neg_le_neg_iff]
                exact div_le_div_of_nonneg_left hc₀.le (by positivity) (by linarith))
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hrp hexp (Real.exp_pos _).le (Real.rpow_nonneg hy_pos.le _)) hC_c.le
        have hrdiff : t ^ (-(1 / 2 : ℝ)) - (t + 2 * y) ^ (-(1 / 2 : ℝ)) ≤ t ^ (-(1 / 2 : ℝ)) := by
          linarith [Real.rpow_nonneg (by linarith : 0 ≤ t + 2 * y) (-(1 / 2 : ℝ))]
        rw [hg_eq ht_pos]
        exact mul_le_mul hθ_bd hrdiff
          (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ht_pos (by linarith) (by norm_num)))
          (by dsimp [M₁]; positivity)
    have hpiece2 : ∫ t in Ioc y δ₁, g t ≤ C_c * (6 / c₀) ^ 3 * δ₁ * y := by
      let M₂ : ℝ := C_c * (6 / c₀) ^ 3 * y
      have hsub2 : Ioc y δ₁ ⊆ Ioi (0 : ℝ) := fun _ ht ↦ lt_trans hy_pos ht.1
      have hmono := setIntegral_mono_on (hg_int.mono_set hsub2)
        (integrableOn_const (C := M₂) (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc fun t ht ↦ ?_
      · have hconst : ∫ _ in Ioc y δ₁, M₂ = M₂ * (δ₁ - y) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hy_le, mul_comm]
        exact (hmono.trans_eq hconst).trans
          ((mul_le_mul_of_nonneg_left (by linarith : δ₁ - y ≤ δ₁)
            (by dsimp [M₂]; positivity)).trans_eq (by dsimp [M₂]; ring))
      · have ht_y : y < t := ht.1; have ht_δ : t ≤ δ₁ := ht.2
        have ht_pos : 0 < t := lt_trans hy_pos ht_y
        have hθ_bd : ‖thetaShadowPsi (w + (t : ℂ) * Complex.I)‖ ≤
            C_c * (t ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / (2 * t))) :=
          (hθ_cone ht_pos ht_δ).trans <| by
            have hrp := Real.rpow_le_rpow_of_nonpos ht_pos (by linarith : t ≤ y + t)
              (by norm_num : -(3 / 2 : ℝ) ≤ 0)
            have hexp : Real.exp (-c₀ / (y + t)) ≤ Real.exp (-c₀ / (2 * t)) :=
              Real.exp_le_exp.mpr (by
                rw [neg_div, neg_div, neg_le_neg_iff]
                exact div_le_div_of_nonneg_left hc₀.le (by positivity) (by linarith))
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hrp hexp (Real.exp_pos _).le (Real.rpow_nonneg ht_pos.le _)) hC_c.le
        rw [hg_eq ht_pos]
        calc ‖thetaShadowPsi (w + (t : ℂ) * Complex.I)‖ *
              (t ^ (-(1 / 2 : ℝ)) - (t + 2 * y) ^ (-(1 / 2 : ℝ)))
            ≤ (C_c * (t ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / (2 * t)))) *
                (y / (t * Real.sqrt t)) :=
              mul_le_mul hθ_bd (rpow_neg_half_sub_le ht_pos hy_pos)
                (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ht_pos (by linarith) (by norm_num)))
                (by positivity)
          _ = C_c * (t ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / (2 * t)) / (t * Real.sqrt t)) * y := by
              ring
          _ ≤ M₂ := by
              dsimp [M₂]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (rpow_neg_three_halves_mul_exp_inv_le_three hc₀ ht_pos)
                  hC_c.le) hy_pos.le
    have hpiece3 : ∫ t in Ioi δ₁, g t ≤ C_i * (δ₁ * Real.sqrt δ₁)⁻¹ * I_exp * y := by
      let M₃ : ℝ := y * (C_i * (δ₁ * Real.sqrt δ₁)⁻¹)
      have hint_exp : IntegrableOn (fun t : ℝ ↦ M₃ * Real.exp (-(Real.pi / 8) * t)) (Ioi δ₁) :=
        ((integrableOn_exp_neg_mul_Ioi (by positivity : 0 < Real.pi / 8)).mono_set
          (Ioi_subset_Ioi hδ₁.le)).const_mul M₃
      have hmono := setIntegral_mono_on (hg_int.mono_set (Ioi_subset_Ioi hδ₁.le)) hint_exp
        measurableSet_Ioi fun t ht ↦ ?_
      · have hle_Ioi : ∫ t in Ioi δ₁, M₃ * Real.exp (-(Real.pi / 8) * t) ≤ M₃ * I_exp := by
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by dsimp [M₃]; positivity)
          have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(Real.pi / 8) * t)) (Ioi 0) :=
            integrableOn_exp_neg_mul_Ioi (by positivity : 0 < Real.pi / 8)
          have hU : Ioi (0 : ℝ) = Ioc 0 δ₁ ∪ Ioi δ₁ := by
            ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
            exact ⟨fun h ↦ le_or_gt t δ₁ |>.imp (fun hle ↦ ⟨h, hle⟩) id,
              fun h ↦ h.elim And.left fun hgt ↦ by linarith⟩
          have hsplit : I_exp = (∫ t in Ioc (0 : ℝ) δ₁, Real.exp (-(Real.pi / 8) * t)) +
              ∫ t in Ioi δ₁, Real.exp (-(Real.pi / 8) * t) := by
            dsimp [I_exp]
            rw [hU, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
              (hexp_int.mono_set Ioc_subset_Ioi_self)
              (hexp_int.mono_set (Ioi_subset_Ioi hδ₁.le))]
          have hnn : 0 ≤ ∫ t in Ioc (0 : ℝ) δ₁, Real.exp (-(Real.pi / 8) * t) :=
            setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ (Real.exp_pos _).le
          linarith
        exact (hmono.trans hle_Ioi).trans_eq (by dsimp [M₃]; ring)
      · have ht_δ : δ₁ < t := ht; have ht_pos : 0 < t := lt_trans hδ₁ ht_δ
        have hθ_bd : ‖thetaShadowPsi (w + (t : ℂ) * Complex.I)‖ ≤
            C_i * Real.exp (-(Real.pi / 8) * t) :=
          (hinf (w + (t : ℂ) * Complex.I) (by simp [hw_im]; linarith)).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
              simp [hw_im]; nlinarith [Real.pi_pos, hy_pos])) hC_i.le)
        have hden_le : δ₁ * Real.sqrt δ₁ ≤ t * Real.sqrt t :=
          mul_le_mul ht_δ.le (Real.sqrt_le_sqrt ht_δ.le) (Real.sqrt_nonneg _) ht_pos.le
        have hrdiff : t ^ (-(1 / 2 : ℝ)) - (t + 2 * y) ^ (-(1 / 2 : ℝ)) ≤
            y * (δ₁ * Real.sqrt δ₁)⁻¹ :=
          (rpow_neg_half_sub_le ht_pos hy_pos).trans
            ((div_le_div_of_nonneg_left hy_pos.le (by positivity) hden_le).trans_eq
              (div_eq_mul_inv _ _))
        rw [hg_eq ht_pos]
        exact (mul_le_mul hθ_bd hrdiff
          (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ht_pos (by linarith) (by norm_num)))
          (by positivity)).trans_eq (by dsimp [M₃]; ring)
    have hnorm_int : ‖∫ t in Ioi (0 : ℝ), (f₁ t - f₂ t)‖ ≤
        (2 * C_c * (16 / c₀ ^ 2) + C_c * (6 / c₀) ^ 3 * δ₁ +
          C_i * (δ₁ * Real.sqrt δ₁)⁻¹ * I_exp) * y := by
      refine (norm_integral_le_integral_norm _).trans ?_
      change ∫ t in Ioi (0 : ℝ), g t ≤ _
      rw [hg_split]; linarith
    exact (mul_le_mul_of_nonneg_left hnorm_int (norm_nonneg _)).trans_eq
      (by dsimp [K_tot, P0]; ring)
  have hlim_diff : Tendsto (fun z : ℂ ↦ eichlerLower z - varthetaPsi (starRingEnd ℂ z))
      (nhdsWithin (α : ℂ) S_low) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd_zero : Tendsto (fun z : ℂ ↦ K_tot * (-z.im)) (nhdsWithin (α : ℂ) S_low) (nhds 0) := by
      have hcont : Continuous (fun z : ℂ ↦ K_tot * (-z.im)) := by fun_prop
      simpa using (hcont.tendsto (α : ℂ)).mono_left (nhdsWithin_le_nhds (s := S_low))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd_zero
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (α : ℂ) hδ₁)] with z hz hball
    exact hdiff_bound z hz (by simpa [Metric.mem_ball, dist_eq_norm] using hball)
  simpa only [sub_add_cancel, zero_add] using hlim_diff.add hlim_vt


end Papers.arxiv_2606_11011
