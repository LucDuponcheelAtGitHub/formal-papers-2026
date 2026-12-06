module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George E. Andrews, Mohamed El Bachraoui, Aritram Dhar, Ankush Goswami, and Runqiao Li,
"Weighted partitions with interval restrictions: exact formulas and a bivariate master identity",
arXiv:2606.11011, https://arxiv.org/abs/2606.11011. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_11011.QuantumEichler

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Eichler Integral Bridge, Rational Cusp Decay, and Stolz-Cone Limits

This module formalizes the vertical Eichler ray representation of $\vartheta_\psi$ on the upper
half-plane $\mathbb{H}$, generalized non-tangential Stolz-cone exponential decay of the unary
weight-$3/2$ shadow $\Theta_\psi$ at all rational cusps $\alpha \in \mathbb{Q}$, and Stolz-cone
convergence of $\vartheta_\psi$ to $\vartheta_\psi(\alpha)$.

## Main declarations

- `Papers.«arxiv-2606.11011».varthetaPsi_eq_eichlerRayIntegral`:
  identifies $\vartheta_\psi(z)$ with the vertical Eichler ray integral `eichlerRayIntegral z z`
  for all $z \in \mathbb{H}$.
- `Papers.«arxiv-2606.11011».thetaShadowPsi_cusp_approach_bound_rat`:
  exponential decay of $\Theta_\psi(w)$ in every Stolz cone at any $\alpha \in \mathbb{Q}$.
- `Papers.«arxiv-2606.11011».tendsto_varthetaPsi_cone_rat`:
  non-tangential Stolz-cone convergence of $\vartheta_\psi$ from $\mathbb{H}$ to
  $\vartheta_\psi(\alpha)$ at every $\alpha \in \mathbb{Q}$.

## Source correspondence

Supports Section 6 (lines 1050--1109) of `ABDGL_joint_final.tex` by supplying the vertical Eichler
ray representation, general rational cusp decay, and upper-half-plane Stolz-cone convergence needed
for the boundary quantum modularity theorems in `Papers.«arxiv-2606.11011».QuantumModularity`.

## Formalization notes

None in this module; see `Papers.«arxiv-2606.11011».QuantumModularity` for the Section 6
prefactor and $T$-multiplier discrepancies.
-/

public section

open Complex Filter Matrix Matrix.SpecialLinearGroup MeasureTheory Real Set Topology UpperHalfPlane
open scoped MatrixGroups ModularGroup Real

namespace Papers.arxiv_2606_11011

/-! ### 1. Upper-to-lower-half-plane Eichler ray bridge -/

private lemma log_ofReal_mul_I {c : ℝ} (hc : 0 < c) :
    Complex.log ((c : ℂ) * Complex.I) =
      (Real.log c : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
  have hexp : Complex.exp ((Real.log c : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      (c : ℂ) * Complex.I := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hc, Complex.exp_mul_I]; simp
  rw [← hexp, Complex.log_exp] <;>
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_add]
    linarith [Real.pi_pos]

/-- Principal value of `(c * I) ^ (1 / 2 : ℂ)` for positive real `c`. -/
private lemma cpow_half_pos_mul_I {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) * Complex.I) ^ (1 / 2 : ℂ) =
      (Real.sqrt c : ℂ) * Complex.exp (Real.pi * Complex.I / 4) := by
  have hc0 : (c : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') Complex.I_ne_zero
  rw [Complex.cpow_def_of_ne_zero hc0, log_ofReal_mul_I hc, add_mul, Complex.exp_add,
    show (Real.log c : ℂ) * (1 / 2 : ℂ) = ((Real.log c * (1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hc, ← Real.sqrt_eq_rpow]
  congr 2; push_cast; ring

/-- Principal value of `(c * I) ^ (-(1 / 2 : ℂ))` for positive real `c`. -/
lemma cpow_neg_half_pos_mul_I {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) =
      ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-Real.pi * Complex.I / 4) := by
  have hc0 : (c : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') Complex.I_ne_zero
  rw [Complex.cpow_def_of_ne_zero hc0, log_ofReal_mul_I hc, add_mul, Complex.exp_add,
    show (Real.log c : ℂ) * -(1 / 2 : ℂ) =
      ((Real.log c * -(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hc]
  congr 2; push_cast; ring

private lemma eichler_prefactor_cancel {t : ℝ} (ht : 0 < t) :
    ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ * (2 * Complex.I) *
        ((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) =
      (((2 * Real.sqrt 2 : ℝ)⁻¹ * t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  have h32 : ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ)) =
      ((4 * Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Real.pi * Complex.I / 4) := by
    have hs32 : Real.sqrt 32 = 4 * Real.sqrt 2 := by
      rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    simpa [hs32] using cpow_half_pos_mul_I (by norm_num : (0 : ℝ) < 32)
  have hI_exp : Complex.I = Complex.exp (Real.pi * Complex.I / 2) := by
    rw [show (Real.pi : ℂ) * Complex.I / 2 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]; simp
  have hexp_one : (Complex.exp (Real.pi * Complex.I / 4))⁻¹ * Complex.I *
      Complex.exp (-Real.pi * Complex.I / 4) = 1 := by
    nth_rw 2 [hI_exp]
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add,
      show -(Real.pi * Complex.I / 4) + Real.pi * Complex.I / 2 + -Real.pi * Complex.I / 4 = 0 by
        ring, Complex.exp_zero]
  rw [h32, cpow_neg_half_pos_mul_I ht, mul_inv, mul_assoc]
  calc ((4 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (Complex.exp (Real.pi * Complex.I / 4))⁻¹ *
        (2 * Complex.I * (((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-Real.pi * Complex.I / 4)))
      = (((4 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2 * ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
          ((Complex.exp (Real.pi * Complex.I / 4))⁻¹ * Complex.I *
            Complex.exp (-Real.pi * Complex.I / 4)) := by ring
    _ = (((4 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2 * ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) := by
          rw [hexp_one, mul_one]
    _ = (((2 * Real.sqrt 2 : ℝ)⁻¹ * t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
          push_cast; ring

private lemma integrableOn_and_integral_rpow_neg_half_mul_exp {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-c * t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-c * t) = Real.sqrt (Real.pi / c) := by
  have hint_union : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-c * t)) (Ioi 0) := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-c * t))
        (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      have hrp : ContinuousAt (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) t :=
        ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt ht))
      have hexp : ContinuousAt (fun s : ℝ ↦ Real.exp (-c * s)) t :=
        Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)
      exact (hrp.mul hexp).continuousWithinAt
    rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun h ↦ le_or_gt t 1 |>.imp (fun hle ↦ ⟨h, hle⟩) id,
        fun h ↦ h.elim And.left fun hgt ↦ by linarith⟩]
    refine IntegrableOn.union ?_ ?_
    · have hrpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
        (intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).1
      refine hrpow_int.mono' (hmeas.mono_set Ioc_subset_Ioi_self)
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _)
        (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
    · refine ((integrableOn_exp_neg_mul_Ioi hc).mono_set (Ioi_subset_Ioi zero_le_one)).mono'
        (hmeas.mono_set (Ioi_subset_Ioi zero_le_one))
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
      have ht1 : 1 ≤ t := le_of_lt ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le
        (Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num))
  have him : (fun x : ℝ ↦ x ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; constructor
    · rintro ⟨x, hx, rfl⟩; exact sq_pos_of_pos hx
    · intro ht; exact ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt ht.le⟩
  have hsub := integral_image_eq_integral_deriv_smul_of_monotoneOn (f := fun x : ℝ ↦ x ^ 2)
    (f' := fun x : ℝ ↦ 2 * x) measurableSet_Ioi
    (fun x _ ↦ ((hasDerivAt_pow 2 x).congr_deriv (by ring)).hasDerivWithinAt)
    (fun x hx y _ hxy ↦ pow_le_pow_left₀ hx.le hxy 2)
    (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-c * t))
  rw [him] at hsub
  have hcongr : ∫ x in Ioi (0 : ℝ), (2 * x) • ((x ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-c * x ^ 2)) =
      ∫ x in Ioi (0 : ℝ), 2 * Real.exp (-c * x ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := hx
    have hrp : (x ^ 2) ^ (-(1 / 2 : ℝ)) = x⁻¹ := by
      rw [← Real.rpow_two, ← Real.rpow_mul hx_pos.le]; norm_num; exact Real.rpow_neg_one x
    rw [smul_eq_mul, hrp]; field_simp [hx_pos.ne']
  rw [hsub, hcongr, integral_const_mul, integral_gaussian_Ioi]
  exact ⟨hint_union, by ring⟩

/-- Vertical Eichler ray representation of $\vartheta_\psi$ on the upper half-plane
$\{z \in \mathbb{C} \mid \mathrm{im}\, z > 0\}$:
$\vartheta_\psi(z) = (32i)^{-1/2} \int_0^\infty \Theta_\psi(z + it)(it)^{-1/2} i\,dt$. -/
theorem varthetaPsi_eq_eichlerRayIntegral {z : ℂ} (hz : 0 < z.im) :
    varthetaPsi z = eichlerRayIntegral z z := by
  let a : ℕ → ℂ := fun r ↦
    (psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16)
  let F : ℕ → ℝ → ℂ := fun r t ↦ if r = 0 then 0 else
    (((2 * Real.sqrt 2 : ℝ)⁻¹ * t ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * (r : ℝ) ^ 2 * t / 8) :
        ℝ) : ℂ) * ((r : ℂ) * a r)
  have hF_int (r : ℕ) : Integrable (F r) (volume.restrict (Ioi 0)) := by
    by_cases hr : r = 0
    · simp only [F, hr, ↓reduceIte]; exact integrable_zero _ _ _
    · have hc : 0 < Real.pi * (r : ℝ) ^ 2 / 8 := by positivity
      have hbase := (integrableOn_and_integral_rpow_neg_half_mul_exp hc).1
      have hscale : Integrable (fun t : ℝ ↦
          (Complex.ofRealCLM ((2 * Real.sqrt 2 : ℝ)⁻¹ *
            (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(Real.pi * (r : ℝ) ^ 2 / 8) * t)))) *
          ((r : ℂ) * a r)) (volume.restrict (Ioi 0)) :=
        (Complex.ofRealCLM.integrable_comp (hbase.const_mul (2 * Real.sqrt 2 : ℝ)⁻¹)).mul_const _
      refine hscale.congr ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ ?_)
      simp only [F, hr, ↓reduceIte, Complex.ofRealCLM_apply]; push_cast; ring_nf
  have hF_norm_int (r : ℕ) :
      ∫ t in Ioi (0 : ℝ), ‖F r t‖ = ‖a r‖ := by
    by_cases hr : r = 0
    · simp [F, a, hr]
    · have hc : 0 < Real.pi * (r : ℝ) ^ 2 / 8 := by positivity
      have hval := (integrableOn_and_integral_rpow_neg_half_mul_exp hc).2
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
      have hnorm_congr : ∫ t in Ioi (0 : ℝ), ‖F r t‖ =
          ((2 * Real.sqrt 2 : ℝ)⁻¹ * r * ‖a r‖) *
            ∫ t in Ioi (0 : ℝ),
              t ^ (-(1 / 2 : ℝ)) * Real.exp (-(Real.pi * (r : ℝ) ^ 2 / 8) * t) := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have ht_pos : 0 < t := ht
        have hpos_fac : 0 ≤ (2 * Real.sqrt 2 : ℝ)⁻¹ * t ^ (-(1 / 2 : ℝ)) *
            Real.exp (-Real.pi * (r : ℝ) ^ 2 * t / 8) :=
          mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ht_pos.le _)) (Real.exp_pos _).le
        simp only [F, hr, ↓reduceIte, norm_mul, Complex.norm_real, Complex.norm_natCast,
          Real.norm_of_nonneg hpos_fac]
        rw [show -Real.pi * (r : ℝ) ^ 2 * t / 8 = -(Real.pi * (r : ℝ) ^ 2 / 8) * t by ring]; ring
      have hsqrt_c : Real.sqrt (Real.pi / (Real.pi * (r : ℝ) ^ 2 / 8)) = 2 * Real.sqrt 2 / r := by
        rw [show Real.pi / (Real.pi * (r : ℝ) ^ 2 / 8) = (2 * Real.sqrt 2 / r) ^ 2 by
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
          field_simp [Real.pi_ne_zero, hr_pos.ne']
          ring, Real.sqrt_sq (by positivity)]
      rw [hnorm_congr, hval, hsqrt_c]; field_simp [Real.sqrt_ne_zero'.mpr two_pos, hr_pos.ne']
  have hF_sum : Summable (fun r : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖F r t‖) := by
    simp_rw [hF_norm_int]; exact summable_norm_varthetaPsi_term hz
  have hF_val (r : ℕ) : ∫ t in Ioi (0 : ℝ), F r t = a r := by
    by_cases hr : r = 0
    · simp [F, a, hr]
    · have hc : 0 < Real.pi * (r : ℝ) ^ 2 / 8 := by positivity
      have hval := (integrableOn_and_integral_rpow_neg_half_mul_exp hc).2
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
      have hcongr : ∫ t in Ioi (0 : ℝ), F r t =
          (((2 * Real.sqrt 2 : ℝ)⁻¹ * (r : ℝ) : ℝ) : ℂ) * a r *
            ((∫ t in Ioi (0 : ℝ),
              t ^ (-(1 / 2 : ℝ)) * Real.exp (-(Real.pi * (r : ℝ) ^ 2 / 8) * t) : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp only [F, hr, ↓reduceIte]; push_cast; ring_nf
      have hsqrt_c : Real.sqrt (Real.pi / (Real.pi * (r : ℝ) ^ 2 / 8)) = 2 * Real.sqrt 2 / r := by
        rw [show Real.pi / (Real.pi * (r : ℝ) ^ 2 / 8) = (2 * Real.sqrt 2 / r) ^ 2 by
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
          field_simp [Real.pi_ne_zero, hr_pos.ne']
          ring, Real.sqrt_sq (by positivity)]
      rw [hcongr, hval, hsqrt_c]
      have hreal_cancel :
          ((2 * Real.sqrt 2 : ℝ)⁻¹ * (r : ℝ)) * (2 * Real.sqrt 2 / (r : ℝ)) = 1 := by
        field_simp [Real.sqrt_ne_zero'.mpr two_pos, hr_pos.ne']
      calc (((2 * Real.sqrt 2 : ℝ)⁻¹ * (r : ℝ) : ℝ) : ℂ) * a r *
            ((2 * Real.sqrt 2 / (r : ℝ) : ℝ) : ℂ)
          = ((((2 * Real.sqrt 2 : ℝ)⁻¹ * (r : ℝ)) *
              (2 * Real.sqrt 2 / (r : ℝ)) : ℝ) : ℂ) * a r := by
            push_cast; ring
        _ = a r := by rw [hreal_cancel, Complex.ofReal_one, one_mul]
  have hint_tsum := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hrhs_congr : eichlerRayIntegral z z = ∫ t in Ioi (0 : ℝ), ∑' r : ℕ, F r t := by
    rw [eichlerRayIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := ht
    have him : 0 < (z + (t : ℂ) * Complex.I).im := by simp; linarith
    rw [thetaShadowPsi_eq_two_mul_tsum_nat him, show z + (t : ℂ) * Complex.I - z =
      (t : ℂ) * Complex.I by ring]
    have hmul_eq : ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ *
          (2 * (∑' r : ℕ, (r : ℂ) * (psi r : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (z + (t : ℂ) * Complex.I) * (r : ℂ) ^ 2 / 16)) *
            ((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * Complex.I) =
        (((2 * Real.sqrt 2 : ℝ)⁻¹ * t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ∑' r : ℕ, (r : ℂ) * (psi r : ℂ) *
            Complex.exp
              (2 * Real.pi * Complex.I * (z + (t : ℂ) * Complex.I) * (r : ℂ) ^ 2 / 16) := by
      have hfac := eichler_prefactor_cancel ht_pos
      linear_combination (∑' r : ℕ, (r : ℂ) * (psi r : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (z + (t : ℂ) * Complex.I) * (r : ℂ) ^ 2 / 16)) * hfac
    rw [hmul_eq, ← tsum_mul_left]; refine tsum_congr fun r ↦ ?_
    by_cases hr : r = 0
    · simp [F, hr]
    · simp only [F, a, hr, ↓reduceIte]
      have hexp : Complex.exp
            (2 * Real.pi * Complex.I * (z + (t : ℂ) * Complex.I) * (r : ℂ) ^ 2 / 16) =
          Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16) *
            ((Real.exp (-Real.pi * (r : ℝ) ^ 2 * t / 8) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
        push_cast; linear_combination (Real.pi * (r : ℂ) ^ 2 * t / 8) * Complex.I_sq
      rw [hexp]; push_cast; ring
  rw [hrhs_congr, ← hint_tsum, varthetaPsi_def]; exact tsum_congr fun r ↦ (hF_val r).symm

/-! ### 2. Generalized Stolz-cone decay at arbitrary rational cusps -/

private def chi4 (r : ℤ) : ℤ :=
  if r % 4 = 1 then 1 else if r % 4 = 3 then -1 else 0

private lemma chi4_four_mul_sub (m a : ℤ) : chi4 (4 * m - a) = -chi4 a := by
  have hm : (4 * m - a) % 4 = (-a) % 4 := by
    rw [sub_eq_add_neg, Int.add_emod, Int.mul_emod_right, zero_add, Int.emod_emod]
  have h1 : ∀ x : ℤ, chi4 (x % 4) = chi4 x := fun x ↦ by simp [chi4]
  rw [← h1 (4 * m - a), hm, h1 (-a)]
  have hneg : (-a) % 4 = if a % 4 = 0 then 0 else 4 - a % 4 := by
    have h0 := Int.emod_nonneg a (by norm_num : (4 : ℤ) ≠ 0)
    have h4 := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 4)
    have hdiv := Int.mul_ediv_add_emod a 4
    split_ifs with ha <;> [rw [show -a = 4 * -(a / 4) by omega];
      rw [show -a = 4 * (-(a / 4) - 1) + (4 - a % 4) by omega]] <;> omega
  rw [chi4, chi4, hneg]; split_ifs <;> omega

private lemma norm_chi4_le_one (r : ℤ) : ‖(chi4 r : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast (by rw [chi4]; split_ifs <;> norm_num : |chi4 r| ≤ 1)

private noncomputable def thetaTildePsi (z : ℂ) : ℂ :=
  ∑' r : ℤ, (r : ℂ) * (chi4 r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16)

private lemma summable_norm_thetaTildePsi_term {z : ℂ} (hz : 0 < z.im) : Summable (fun r : ℤ ↦
    ‖(r : ℂ) * (chi4 r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16)‖) := by
  have hz8 : 0 < (z / 8).im := by simpa using (by positivity : 0 < z.im / 8)
  refine (summable_pow_mul_jacobiTheta₂_term_bound 0 hz8 1).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun r ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_intCast, Int.cast_abs, Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16).re =
      -Real.pi * (z / 8).im * (r : ℝ) ^ 2 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * z * (r : ℂ) ^ 2 / 16 =
        ((Real.pi * (r : ℝ) ^ 2 / 8 : ℝ) : ℂ) * (z * Complex.I) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.mul_I_re]; simp; ring
  rw [hre]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_chi4_le_one r) (abs_nonneg _))
    (Real.exp_pos _).le).trans_eq ?_
  simp only [mul_one, pow_one, mul_zero]; ring_nf

private lemma summable_thetaTildePsi_term {z : ℂ} (hz : 0 < z.im) : Summable (fun r : ℤ ↦
    (r : ℂ) * (chi4 r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16)) :=
  (summable_norm_thetaTildePsi_term hz).of_norm

private lemma thetaShadowPsi_one_add {z : ℂ} :
    thetaShadowPsi (1 + z) = Complex.exp (Real.pi * Complex.I / 8) * thetaTildePsi z := by
  rw [thetaShadowPsi_def, thetaTildePsi, ← tsum_mul_left]; refine tsum_congr fun r ↦ ?_
  by_cases hr : psi r = 0
  · have hchi : chi4 r = 0 := by
      have h0 : 0 ≤ r % 8 := Int.emod_nonneg r (by norm_num)
      have h1 : r % 8 < 8 := Int.emod_lt_of_pos r (by norm_num)
      rw [psi_def] at hr
      have heven : Even r := by
        have hm : r % 8 = 0 ∨ r % 8 = 2 ∨ r % 8 = 4 ∨ r % 8 = 6 := by split_ifs at hr <;> omega
        exact ⟨r / 2, by omega⟩
      rcases heven with ⟨k, rfl⟩; rw [chi4]; split_ifs <;> omega
    simp [hr, hchi]
  · have h0 : 0 ≤ r % 8 := Int.emod_nonneg r (by norm_num)
    have h1 : r % 8 < 8 := Int.emod_lt_of_pos r (by norm_num)
    have hdiv := Int.mul_ediv_add_emod r 8
    have hm : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by
      rw [psi_def] at hr; split_ifs at hr <;> omega
    have hrel : (psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * 1 * (r : ℂ) ^ 2 / 16) =
        Complex.exp (Real.pi * Complex.I / 8) * (chi4 r : ℂ) := by
      rcases hm with h | h | h | h
      · have hk : r ^ 2 = 16 * (4 * (r / 8) ^ 2 + (r / 8)) + 1 := by
          have hdiv' : 8 * (r / 8) + 1 = r := by linarith
          nlinarith
        have hkc : (r : ℂ) ^ 2 = 16 * ((4 * (r / 8) ^ 2 + (r / 8) : ℤ) : ℂ) + 1 := by
          exact_mod_cast hk
        have hexp : 2 * Real.pi * Complex.I * 1 * (r : ℂ) ^ 2 / 16 =
            Real.pi * Complex.I / 8 + ((4 * (r / 8) ^ 2 + (r / 8) : ℤ) : ℂ) *
              (2 * Real.pi * Complex.I) := by rw [hkc]; ring
        have hp : psi r = 1 := by rw [psi_def, h]; norm_num
        have hc : chi4 r = 1 := by rw [chi4, show r % 4 = 1 by omega]; norm_num
        rw [hp, hc, hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]; simp
      · have hk : r ^ 2 = 16 * (4 * (r / 8) ^ 2 + 3 * (r / 8)) + 9 := by
          have hdiv' : 8 * (r / 8) + 3 = r := by linarith
          nlinarith
        have hkc : (r : ℂ) ^ 2 = 16 * ((4 * (r / 8) ^ 2 + 3 * (r / 8) : ℤ) : ℂ) + 9 := by
          exact_mod_cast hk
        have hexp : 2 * Real.pi * Complex.I * 1 * (r : ℂ) ^ 2 / 16 =
            Real.pi * Complex.I / 8 + Real.pi * Complex.I +
              ((4 * (r / 8) ^ 2 + 3 * (r / 8) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hkc]; ring
        have hp : psi r = 1 := by rw [psi_def, h]; norm_num
        have hc : chi4 r = -1 := by rw [chi4, show r % 4 = 3 by omega]; norm_num
        rw [hp, hc, hexp, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
          Complex.exp_int_mul_two_pi_mul_I]; simp
      · have hk : r ^ 2 = 16 * (4 * (r / 8) ^ 2 + 5 * (r / 8)) + 25 := by
          have hdiv' : 8 * (r / 8) + 5 = r := by linarith
          nlinarith
        have hkc : (r : ℂ) ^ 2 = 16 * ((4 * (r / 8) ^ 2 + 5 * (r / 8) : ℤ) : ℂ) + 25 := by
          exact_mod_cast hk
        have hexp : 2 * Real.pi * Complex.I * 1 * (r : ℂ) ^ 2 / 16 =
            Real.pi * Complex.I / 8 + Real.pi * Complex.I +
              (((4 * (r / 8) ^ 2 + 5 * (r / 8) + 1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hkc]; push_cast; ring
        have hp : psi r = -1 := by rw [psi_def, h]; norm_num
        have hc : chi4 r = 1 := by rw [chi4, show r % 4 = 1 by omega]; norm_num
        rw [hp, hc, hexp, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
          Complex.exp_int_mul_two_pi_mul_I]; simp
      · have hk : r ^ 2 = 16 * (4 * (r / 8) ^ 2 + 7 * (r / 8)) + 49 := by
          have hdiv' : 8 * (r / 8) + 7 = r := by linarith
          nlinarith
        have hkc : (r : ℂ) ^ 2 = 16 * ((4 * (r / 8) ^ 2 + 7 * (r / 8) : ℤ) : ℂ) + 49 := by
          exact_mod_cast hk
        have hexp : 2 * Real.pi * Complex.I * 1 * (r : ℂ) ^ 2 / 16 =
            Real.pi * Complex.I / 8 +
              (((4 * (r / 8) ^ 2 + 7 * (r / 8) + 3 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hkc]; push_cast; ring
        have hp : psi r = -1 := by rw [psi_def, h]; norm_num
        have hc : chi4 r = -1 := by rw [chi4, show r % 4 = 3 by omega]; norm_num
        rw [hp, hc, hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]; simp
    rw [show 2 * Real.pi * Complex.I * (1 + z) * (r : ℂ) ^ 2 / 16 =
        2 * Real.pi * Complex.I * 1 * (r : ℂ) ^ 2 / 16 +
          2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16 by ring, Complex.exp_add]
    calc (r : ℂ) * (psi r : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * 1 * (r : ℂ) ^ 2 / 16) *
          Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16))
        = (r : ℂ) * ((psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * 1 * (r : ℂ) ^ 2 / 16)) *
            Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16) := by ring
      _ = _ := by rw [hrel]; ring

private lemma gaussSum_chi4 (r : ℤ) : ∑ a ∈ Finset.range 4,
      (chi4 a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (a : ℂ) / 4) =
    2 * Complex.I * (chi4 r : ℂ) := by
  have hchi0123 : chi4 0 = 0 ∧ chi4 1 = 1 ∧ chi4 2 = 0 ∧ chi4 3 = -1 := ⟨rfl, rfl, rfl, rfl⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, hchi0123, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, add_zero,
    zero_add, one_mul, neg_one_mul]
  have hi : Complex.exp (Real.pi * Complex.I / 2) = Complex.I := by
    rw [show (Real.pi : ℂ) * Complex.I / 2 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]; simp
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * 1 / 4) =
      Complex.I ^ (r % 4).toNat := by
    have hdiv : (r : ℂ) = 4 * ((r / 4 : ℤ) : ℂ) + (((r % 4).toNat : ℕ) : ℂ) := by
      have h1 := Int.mul_ediv_add_emod r 4
      have h2 : ((r % 4).toNat : ℤ) = r % 4 :=
        Int.toNat_of_nonneg (Int.emod_nonneg r (by norm_num))
      exact_mod_cast (by linarith : r = 4 * (r / 4) + ((r % 4).toNat : ℤ))
    have hexp : 2 * Real.pi * Complex.I * (r : ℂ) * 1 / 4 =
        ((r / 4 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          (((r % 4).toNat : ℕ) : ℂ) * (Real.pi * Complex.I / 2) := by
      rw [hdiv]; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      Complex.exp_nat_mul, hi]
  have h3 : Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * 3 / 4) =
      (Complex.I ^ (r % 4).toNat) ^ 3 := by
    rw [show 2 * Real.pi * Complex.I * (r : ℂ) * 3 / 4 =
        (3 : ℕ) * (2 * Real.pi * Complex.I * (r : ℂ) * 1 / 4) by push_cast; ring,
      Complex.exp_nat_mul, h1]
  rw [h1, h3]
  set m : ℕ := (r % 4).toNat
  have hm_lt : m < 4 := by
    have := Int.emod_lt_of_pos r (by norm_num : (0 : ℤ) < 4)
    have := Int.emod_nonneg r (by norm_num : (4 : ℤ) ≠ 0); omega
  have hchi_m : chi4 r = chi4 (m : ℤ) := by
    have : (m : ℤ) = r % 4 := Int.toNat_of_nonneg (Int.emod_nonneg r (by norm_num))
    rw [chi4, chi4, this]; simp
  rw [hchi_m]
  interval_cases m
  · simp [chi4]
  · simp [chi4]; ring
  · simp [chi4, Complex.I_sq]; ring
  · have hval : Complex.I ^ 3 + -(Complex.I ^ 3) ^ 3 = -(2 * Complex.I) := by
      calc Complex.I ^ 3 + -(Complex.I ^ 3) ^ 3
          = Complex.I * Complex.I ^ 2 - (Complex.I * Complex.I ^ 2) ^ 3 := by ring
        _ = -Complex.I - (-Complex.I) ^ 3 := by rw [Complex.I_sq]; ring
        _ = -Complex.I + Complex.I * Complex.I ^ 2 := by ring
        _ = -(2 * Complex.I) := by rw [Complex.I_sq]; ring
    simpa [chi4] using hval

private def finFourIntEquiv : Fin 4 × ℤ ≃ ℤ where
  toFun p := 4 * p.2 - (p.1 : ℤ)
  invFun r := (⟨((-r) % 4).toNat, by
    have := Int.emod_nonneg (-r) (by norm_num : (4 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos (-r) (by norm_num : (0 : ℤ) < 4); omega⟩, -((-r) / 4))
  left_inv p := by
    have := p.1.isLt; ext
    · dsimp; rw [show -(4 * p.2 - (p.1 : ℤ)) % 4 = (p.1 : ℤ) by omega]; exact Int.toNat_natCast p.1
    · dsimp; omega
  right_inv r := by
    dsimp; have hcast : ((((-r) % 4).toNat : ℕ) : ℤ) = (-r) % 4 :=
      Int.toNat_of_nonneg (Int.emod_nonneg (-r) (by norm_num))
    rw [hcast]; have := Int.mul_ediv_add_emod (-r) 4; omega

private lemma tsum_int_mod_four {f : ℤ → ℂ} (hf : Summable f) :
    ∑' r : ℤ, f r = ∑ a ∈ Finset.range 4, ∑' m : ℤ, f (4 * m - (a : ℤ)) := by
  rw [← finFourIntEquiv.tsum_eq]; have hf' := finFourIntEquiv.summable_iff.mpr hf
  change ∑' p : Fin 4 × ℤ, (f ∘ finFourIntEquiv) p = _; rw [hf'.tsum_prod, tsum_fintype]
  exact Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ ∑' m : ℤ, f (4 * m - (a : ℤ))) 4

private lemma cpow_half_ofReal_mul {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w ≠ 0) :
    ((c : ℂ) * w) ^ (1 / 2 : ℂ) = (Real.sqrt c : ℂ) * w ^ (1 / 2 : ℂ) := by
  have hcw0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') hw
  have hlog : Complex.log ((c : ℂ) * w) = (Real.log c : ℂ) + Complex.log w := by
    have hexp : Complex.exp ((Real.log c : ℂ) + Complex.log w) = (c : ℂ) * w := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hc, Complex.exp_log hw]
    rw [← hexp, Complex.log_exp] <;>
    · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.log_im]
      first | exact Complex.neg_pi_lt_arg w | exact Complex.arg_le_pi w
  rw [Complex.cpow_def_of_ne_zero hcw0, Complex.cpow_def_of_ne_zero hw, hlog, add_mul,
    Complex.exp_add, show ((Real.log c : ℝ) : ℂ) * (1 / 2 : ℂ) =
      ((Real.log c * (1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hc, ← Real.sqrt_eq_rpow]

private lemma thetaTildePsi_functional_eq {z : ℂ} (hz : 0 < z.im) :
    thetaTildePsi z = (Real.sqrt 8 : ℂ) * ((-Complex.I * z) ^ (3 / 2 : ℂ))⁻¹ *
      thetaTildePsi (-4 / z) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hz8_im : 0 < (z / 8).im := by simpa using (by positivity : 0 < z.im / 8)
  have h4_im : 0 < (-4 / z).im := by
    rw [show (-4 : ℂ) / z = ((-4 : ℝ) : ℂ) * z⁻¹ by push_cast; ring,
      Complex.im_ofReal_mul, Complex.inv_im,
      show (-4 : ℝ) * (-z.im / Complex.normSq z) = 4 * z.im / Complex.normSq z by ring]
    exact div_pos (mul_pos (by norm_num) hz) (Complex.normSq_pos.mpr hz0)
  have h8_im : 0 < (-8 / z).im := by
    rw [show -8 / z = ((2 : ℝ) : ℂ) * (-4 / z) by push_cast; ring, Complex.im_ofReal_mul]
    exact mul_pos two_pos h4_im
  let lhs : ℂ := ∑ a ∈ Finset.range 4, (chi4 a : ℂ) * jacobiTheta₂' ((a : ℂ) / 4) (z / 8)
  have hlhs_eq : lhs = -4 * Real.pi * thetaTildePsi z := by
    have hswap : lhs = ∑' r : ℤ, ∑ a ∈ Finset.range 4,
        (chi4 a : ℂ) * jacobiTheta₂'_term r ((a : ℂ) / 4) (z / 8) := by
      dsimp [lhs]; simp_rw [jacobiTheta₂', ← tsum_mul_left]
      exact (Summable.tsum_finsetSum (s := Finset.range 4) fun a _ ↦
        ((hasSum_jacobiTheta₂'_term ((a : ℂ) / 4) hz8_im).summable).mul_left _).symm
    rw [hswap, thetaTildePsi, ← tsum_mul_left]; refine tsum_congr fun r ↦ ?_
    have hterm_r (a : ℕ) : (chi4 a : ℂ) * jacobiTheta₂'_term r ((a : ℂ) / 4) (z / 8) =
        (2 * Real.pi * Complex.I * (r : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16)) *
          ((chi4 a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (a : ℂ) / 4)) := by
      rw [jacobiTheta₂'_term, jacobiTheta₂_term,
        show 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * ((a : ℂ) / 4) +
            Real.pi * Complex.I * (r : ℂ) ^ 2 * (z / 8) =
          (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16) +
            (2 * Real.pi * Complex.I * (r : ℂ) * (a : ℂ) / 4) by ring, Complex.exp_add]; ring
    simp_rw [hterm_r, ← Finset.mul_sum, gaussSum_chi4 r]
    linear_combination ((r : ℂ) * (chi4 r : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16) * (4 * Real.pi)) * Complex.I_sq
  have hrhs_term (a : ℕ) : (chi4 a : ℂ) * jacobiTheta₂' ((a : ℂ) / 4) (z / 8) =
      -(1 / (-Complex.I * (z / 8)) ^ (1 / 2 : ℂ) / (z / 8) * (2 * Real.pi * Complex.I / 4)) *
        ∑' m : ℤ, ((4 * m - (a : ℤ) : ℤ) : ℂ) * (chi4 (4 * m - (a : ℤ)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (-4 / z) *
            ((4 * m - (a : ℤ) : ℤ) : ℂ) ^ 2 / 16) := by
    rw [jacobiTheta₂'_functional_equation ((a : ℂ) / 4) (z / 8)]
    have h8eq : -1 / (z / 8) = -8 / z := by ring
    have hdiff : jacobiTheta₂' (((a : ℂ) / 4) / (z / 8)) (-1 / (z / 8)) - 2 * Real.pi * Complex.I *
        ((a : ℂ) / 4) * jacobiTheta₂ (((a : ℂ) / 4) / (z / 8)) (-1 / (z / 8)) =
        ∑' m : ℤ, (jacobiTheta₂'_term m (((a : ℂ) / 4) / (z / 8)) (-1 / (z / 8)) -
          (2 * Real.pi * Complex.I * ((a : ℂ) / 4)) *
            jacobiTheta₂_term m (((a : ℂ) / 4) / (z / 8)) (-1 / (z / 8))) := by
      rw [jacobiTheta₂', jacobiTheta₂, ← tsum_mul_left]
      exact ((hasSum_jacobiTheta₂'_term _ (h8eq ▸ h8_im)).summable.tsum_sub
        ((hasSum_jacobiTheta₂_term _ (h8eq ▸ h8_im)).summable.mul_left _)).symm
    rw [hdiff, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    rw [chi4_four_mul_sub m (a : ℤ), jacobiTheta₂'_term, jacobiTheta₂_term]
    have hexp : (-Real.pi * Complex.I * ((a : ℂ) / 4) ^ 2 / (z / 8)) +
          (2 * Real.pi * Complex.I * (m : ℂ) * (((a : ℂ) / 4) / (z / 8)) +
            Real.pi * Complex.I * (m : ℂ) ^ 2 * (-1 / (z / 8))) =
        2 * Real.pi * Complex.I * (-4 / z) * ((4 * m - (a : ℤ) : ℤ) : ℂ) ^ 2 / 16 := by
      push_cast; field_simp; ring
    rw [← hexp]; simp only [Complex.exp_add]; push_cast; ring
  have hrhs_eq : lhs = -(1 / (-Complex.I * (z / 8)) ^ (1 / 2 : ℂ) / (z / 8) *
      (2 * Real.pi * Complex.I / 4)) * thetaTildePsi (-4 / z) := by
    dsimp [lhs]; simp_rw [hrhs_term, ← Finset.mul_sum]
    congr 1; exact (tsum_int_mod_four (summable_thetaTildePsi_term h4_im)).symm
  have hIz0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz0
  have hsqrt8_cpow : (-Complex.I * (z / 8)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt 8 : ℝ) : ℂ)⁻¹ * (-Complex.I * z) ^ (1 / 2 : ℂ) := by
    rw [show -Complex.I * (z / 8) = ((8⁻¹ : ℝ) : ℂ) * (-Complex.I * z) by push_cast; ring,
      cpow_half_ofReal_mul (by norm_num) hIz0, Real.sqrt_inv]; push_cast; rfl
  have hsqrt8_ne : (Real.sqrt 8 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)).ne'
  have hcpow_ne : (-Complex.I * z) ^ (1 / 2 : ℂ) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr hIz0
  have hpref : -(1 / (-Complex.I * (z / 8)) ^ (1 / 2 : ℂ) / (z / 8) *
      (2 * Real.pi * Complex.I / 4)) =
      (-4 * Real.pi * (Real.sqrt 8 : ℂ)) * ((-Complex.I * z) ^ (3 / 2 : ℂ))⁻¹ := by
    rw [hsqrt8_cpow, show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Complex.cpow_add _ _ hIz0,
      Complex.cpow_one]; field_simp [hsqrt8_ne, hcpow_ne, hz0, hIz0]
    simp only [Complex.I_sq]; ring
  have hnz : (-4 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  have heq : (-4 * (Real.pi : ℂ)) * thetaTildePsi z =
      (-4 * (Real.pi : ℂ)) * ((Real.sqrt 8 : ℂ) * ((-Complex.I * z) ^ (3 / 2 : ℂ))⁻¹ *
        thetaTildePsi (-4 / z)) := by
    calc (-4 * (Real.pi : ℂ)) * thetaTildePsi z = lhs := hlhs_eq.symm
      _ = _ := by rw [hrhs_eq, hpref]; ring
  exact mul_left_cancel₀ hnz heq

private lemma norm_thetaTildePsi_le_of_le_im {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ C > 0, ∀ ζ : ℂ, y₀ ≤ ζ.im → ‖thetaTildePsi ζ‖ ≤ C * Real.exp (-Real.pi * ζ.im / 8) := by
  let a : ℝ := Real.pi * y₀ / 8; have ha : 0 < a := by positivity
  let u : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * Real.exp (-a * (k : ℝ))
  have hu_sum : Summable u := by
    have h0 := Real.summable_pow_mul_exp_neg_nat_mul 0 ha
    have h1 := Real.summable_pow_mul_exp_neg_nat_mul 1 ha
    simp only [pow_zero, one_mul, pow_one] at h0 h1; simpa [u, add_mul] using h1.add h0
  let C : ℝ := 2 * ∑' k : ℕ, u k
  have hC_pos : 0 < C := by
    have hle := hu_sum.le_tsum 0 (fun _ _ ↦ by positivity); have hu0 : u 0 = 1 := by simp [u]
    dsimp [C]; linarith
  refine ⟨C, hC_pos, fun ζ hζ ↦ ?_⟩
  have hζ_im : 0 < ζ.im := lt_of_lt_of_le hy₀ hζ
  let term : ℤ → ℂ := fun r ↦
    (r : ℂ) * (chi4 r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ζ * (r : ℂ) ^ 2 / 16)
  have hf : HasSum term (thetaTildePsi ζ) := (summable_thetaTildePsi_term hζ_im).hasSum
  have hf_nat := hf.nat_add_neg; rw [show term 0 = 0 by simp [term], add_zero] at hf_nat
  have hnat_sum : Summable (fun n : ℕ ↦ term n) :=
    (summable_norm_thetaTildePsi_term hζ_im).of_norm.comp_injective Nat.cast_injective
  have hneg_sum : Summable (fun n : ℕ ↦ term (-(n : ℤ))) :=
    (summable_norm_thetaTildePsi_term hζ_im).of_norm.comp_injective (fun m n h ↦ by omega)
  have hfold : thetaTildePsi ζ = ∑' k : ℕ, (term (k + 1 : ℕ) + term (-((k + 1 : ℕ) : ℤ))) := by
    have htot := hf_nat.tsum_eq.symm
    have hshift : (∑' n : ℕ, (term n + term (-(n : ℤ)))) =
        ∑' k : ℕ, (term (k + 1 : ℕ) + term (-((k + 1 : ℕ) : ℤ))) := by
      rw [((hasSum_nat_add_iff' 1).mpr (hnat_sum.add hneg_sum).hasSum).tsum_eq,
        Finset.sum_range_one]; simp [term]
    rw [htot, hshift]
  have hbd (k : ℕ) : ‖term (k + 1 : ℕ) + term (-((k + 1 : ℕ) : ℤ))‖ ≤
      2 * u k * Real.exp (-Real.pi * ζ.im / 8) := by
    have hnorm1 (r : ℤ) (hr : 1 ≤ |r|) :
        ‖term r‖ ≤ (|r| : ℝ) * Real.exp (-a * ((|r| : ℝ) - 1)) *
          Real.exp (-Real.pi * ζ.im / 8) := by
      dsimp [term]; rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_exp]
      have hre : (2 * Real.pi * Complex.I * ζ * (r : ℂ) ^ 2 / 16).re =
          -Real.pi * ζ.im * (r : ℝ) ^ 2 / 8 := by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * ζ * (r : ℂ) ^ 2 / 16 =
            ((Real.pi * (r : ℝ) ^ 2 / 8 : ℝ) : ℂ) * (ζ * Complex.I) by push_cast; ring,
          Complex.re_ofReal_mul, Complex.mul_I_re]; ring
      rw [hre]
      have hr1 : (|r| : ℝ) * ‖(chi4 r : ℂ)‖ ≤ (|r| : ℝ) := by
        simpa [Int.cast_abs] using mul_le_mul_of_nonneg_left (norm_chi4_le_one r)
          (by positivity : 0 ≤ (|r| : ℝ))
      have hsq : ((|r| : ℝ) - 1 : ℝ) ≤ (r : ℝ) ^ 2 - 1 := by
        have h_abs : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast hr
        rw [← sq_abs (r : ℝ)]; nlinarith
      have hexp : Real.exp (-Real.pi * ζ.im * (r : ℝ) ^ 2 / 8) ≤
          Real.exp (-a * ((|r| : ℝ) - 1)) * Real.exp (-Real.pi * ζ.im / 8) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have h1 : Real.pi * y₀ / 8 * ((|r| : ℝ) - 1) ≤ Real.pi * ζ.im / 8 * ((r : ℝ) ^ 2 - 1) := by
          have : 0 ≤ (|r| : ℝ) - 1 := by exact_mod_cast Int.sub_nonneg_of_le hr
          exact mul_le_mul (by gcongr) hsq this (by positivity)
        dsimp [a]; linarith
      exact (mul_le_mul (by simpa [Int.cast_abs] using hr1) hexp (Real.exp_pos _).le
        (by positivity)).trans_eq (by ring)
    have hpos_b : ‖term (k + 1 : ℕ)‖ ≤
        ((k : ℝ) + 1) * Real.exp (-a * (k : ℝ)) * Real.exp (-Real.pi * ζ.im / 8) := by
      have h1 := hnorm1 (k + 1 : ℕ) (by rw [Int.abs_natCast]; omega)
      push_cast at h1
      rwa [abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), add_sub_cancel_right] at h1
    have hneg_b : ‖term (-((k + 1 : ℕ) : ℤ))‖ ≤
        ((k : ℝ) + 1) * Real.exp (-a * (k : ℝ)) * Real.exp (-Real.pi * ζ.im / 8) := by
      have h1 := hnorm1 (-((k + 1 : ℕ) : ℤ)) (by rw [abs_neg, Int.abs_natCast]; omega)
      push_cast at h1
      rwa [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), add_sub_cancel_right] at h1
    calc ‖term (k + 1 : ℕ) + term (-((k + 1 : ℕ) : ℤ))‖
        ≤ ‖term (k + 1 : ℕ)‖ + ‖term (-((k + 1 : ℕ) : ℤ))‖ := norm_add_le _ _
      _ ≤ ((k : ℝ) + 1) * Real.exp (-a * (k : ℝ)) * Real.exp (-Real.pi * ζ.im / 8) +
            ((k : ℝ) + 1) * Real.exp (-a * (k : ℝ)) * Real.exp (-Real.pi * ζ.im / 8) :=
          add_le_add hpos_b hneg_b
      _ = 2 * u k * Real.exp (-Real.pi * ζ.im / 8) := by dsimp [u]; ring
  have hterm_sum : Summable (fun k : ℕ ↦ ‖term (k + 1 : ℕ) + term (-((k + 1 : ℕ) : ℤ))‖) :=
    ((hu_sum.mul_left 2).mul_right _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  rw [hfold]
  refine (norm_tsum_le_tsum_norm hterm_sum).trans
    ((hterm_sum.tsum_mono ((hu_sum.mul_left 2).mul_right _) hbd).trans_eq ?_)
  rw [tsum_mul_right, tsum_mul_left]

/-- Generalized Stolz-cone exponential decay of $\Theta_\psi$ at every rational cusp
$\alpha \in \mathbb{Q}$. -/
theorem thetaShadowPsi_cusp_approach_bound_rat (α : ℚ) {K : ℝ} (hK : 0 < K) :
    ∃ C > 0, ∃ c₀ > 0, ∃ δ > 0, ∀ w : ℂ, 0 < w.im → w.im ≤ δ →
      |w.re - (α : ℝ)| ≤ K * w.im →
      ‖thetaShadowPsi w‖ ≤ C * w.im ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / w.im) := by
  let p : ℤ := α.num; let q : ℤ := α.den
  have hq_pos : 0 < q := Nat.cast_pos.mpr α.pos
  have hcop : IsCoprime p q := by
    have hgcd : Int.gcd p q = 1 := by
      rw [Int.gcd_def, Int.natAbs_natCast]; exact α.reduced
    refine ⟨Int.gcdA p q, Int.gcdB p q, ?_⟩
    have hg := Int.gcd_eq_gcd_ab p q; rw [hgcd, Nat.cast_one] at hg; linarith
  obtain ⟨u, v, huv⟩ := hcop
  by_cases hpar : Even (p + q)
  · have hp_odd : p % 2 = 1 := by
      by_contra h
      have hp2 : p % 2 = 0 := by omega
      have hq2 : q % 2 = 0 := by rcases hpar with ⟨m, hm⟩; omega
      have hdiv_u : (u * p + v * q) % 2 = 0 := by
        have hp' : p = 2 * (p / 2) := by omega
        have hq' : q = 2 * (q / 2) := by omega
        rw [hp', hq', show u * (2 * (p / 2)) + v * (2 * (q / 2)) =
          2 * (u * (p / 2) + v * (q / 2)) by ring, Int.mul_emod_right]
      omega
    have hq_odd : q % 2 = 1 := by rcases hpar with ⟨m, hm⟩; omega
    let b : ℤ := -v; let d : ℤ := u
    have hbez : p * d - b * q = 1 := by dsimp [b, d]; linear_combination huv
    have hbd_odd : (b + d) % 2 = 1 := by
      have h1 : (p * d - b * q) % 2 = (d - b) % 2 := by
        have hp' : p = 2 * (p / 2) + 1 := by omega
        have hq' : q = 2 * (q / 2) + 1 := by omega
        conv_lhs => rw [hp', hq']
        have hmul : (2 * (p / 2) + 1) * d - b * (2 * (q / 2) + 1) =
            2 * ((p / 2) * d - b * (q / 2)) + (d - b) := by ring
        rw [hmul, Int.add_emod, Int.mul_emod_right, zero_add, Int.emod_emod]
      omega
    let M : SL(2, ℤ) := ⟨!![p - b, b; q - d, d], by
      simp only [Matrix.det_fin_two_of]; linear_combination hbez⟩
    have hM : M ∈ ModularGroup.GammaTheta := by
      rw [mem_GammaTheta_iff_even]
      refine ⟨⟨(p - (b + d)) / 2, ?_⟩, ⟨(b + d - q) / 2, ?_⟩⟩ <;>
      · simp [M]; omega
    let qr : ℝ := q; have hqr_pos : 0 < qr := Int.cast_pos.mpr hq_pos
    let K₁ : ℝ := (9 / 2 : ℝ) * (K + 1)
    let δ : ℝ := min (1 / (4 * qr ^ 2 * (|(q - d : ℝ)| + 1) * (K + 1)))
      (1 / (4 * qr ^ 2 * (K₁ ^ 2 + 1)))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨C_tt, hC_tt, htt_bd⟩ := norm_thetaTildePsi_le_of_le_im (by norm_num : (0 : ℝ) < 1)
    let C : ℝ := (2 * qr) ^ (3 / 2 : ℝ) * Real.sqrt 8 * C_tt * (9 / (4 * qr ^ 2)) ^ (3 / 2 : ℝ)
    let c₀ : ℝ := Real.pi / (8 * qr ^ 2 * (K₁ ^ 2 + 1))
    refine ⟨C, by positivity, c₀, by positivity, δ, hδ_pos, fun w hw_pos hw_le hcone ↦ ?_⟩
    let τ_w : ℍ := ⟨w, hw_pos⟩
    let τ : ℍ := M⁻¹ • τ_w
    let z : ℂ := (τ : ℂ) - 1
    have hz_im : 0 < z.im := by simpa [z] using τ.im_pos
    have hM_smul : ((M • τ : ℍ) : ℂ) = w := by simp [τ, τ_w]
    have hθ_smul := thetaShadowPsi_smul hM τ
    rw [hM_smul] at hθ_smul
    let denInv : ℂ := -((q - d : ℂ)) * w + (p - b : ℂ)
    have hα_c : (α : ℂ) = (p : ℂ) / (q : ℂ) := by rw [Rat.cast_def]; rfl
    have hq_c0 : (q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hq_pos.ne'
    have hbez_c : (p : ℂ) * (d : ℂ) - (b : ℂ) * (q : ℂ) = 1 := by exact_mod_cast hbez
    have hdenInv_eq : denInv = 1 / (q : ℂ) - (q - d : ℂ) * (w - (α : ℂ)) := by
      dsimp [denInv]; rw [hα_c]; field_simp [hq_c0]; linear_combination hbez_c
    have hw_norm_bd : ‖w - (α : ℂ)‖ ≤ (K + 1) * w.im := by
      have him_abs : |(w - (α : ℂ)).im| = w.im := by simp [abs_of_pos hw_pos]
      have hre_abs : |(w - (α : ℂ)).re| ≤ K * w.im := by simpa using hcone
      exact (Complex.norm_le_abs_re_add_abs_im (w - (α : ℂ))).trans (by linarith)
    have hdenInv_err : ‖(q - d : ℂ) * (w - (α : ℂ))‖ ≤ 1 / (2 * qr) := by
      have hδ1 : w.im ≤ 1 / (4 * qr ^ 2 * (|(q - d : ℝ)| + 1) * (K + 1)) :=
        hw_le.trans (min_le_left _ _)
      rw [norm_mul, show (q - d : ℂ) = ((q - d : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs]
      have h1 : |(q - d : ℝ)| * ‖w - (α : ℂ)‖ ≤ |(q - d : ℝ)| * ((K + 1) * w.im) :=
        mul_le_mul_of_nonneg_left hw_norm_bd (abs_nonneg _)
      have h2 : |(q - d : ℝ)| * ((K + 1) * w.im) ≤ (|(q - d : ℝ)| + 1) * (K + 1) * w.im := by
        nlinarith [hw_pos]
      have h3 : (|(q - d : ℝ)| + 1) * (K + 1) * w.im ≤
          (|(q - d : ℝ)| + 1) * (K + 1) * (1 / (4 * qr ^ 2 * (|(q - d : ℝ)| + 1) * (K + 1))) :=
        mul_le_mul_of_nonneg_left hδ1 (by positivity)
      have h4 : (|(q - d : ℝ)| + 1) * (K + 1) *
            (1 / (4 * qr ^ 2 * (|(q - d : ℝ)| + 1) * (K + 1))) ≤ 1 / (2 * qr) := by
        rw [show (|(q - d : ℝ)| + 1) * (K + 1) *
              (1 / (4 * qr ^ 2 * (|(q - d : ℝ)| + 1) * (K + 1))) = 1 / (4 * qr ^ 2) by
            field_simp [(by positivity : |(q - d : ℝ)| + 1 ≠ 0), (by positivity : K + 1 ≠ 0),
              hqr_pos.ne']]
        have hq1 : 1 ≤ qr := by dsimp [qr]; exact_mod_cast hq_pos
        have hq_le : 2 * qr ≤ 4 * qr ^ 2 := by
          rw [sq]
          exact (mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 4 * qr) hqr_pos.le).trans_eq
            (by ring)
        exact one_div_le_one_div_of_le (mul_pos two_pos hqr_pos) hq_le
      linarith
    have hinvq_norm : ‖(1 : ℂ) / (q : ℂ)‖ = 1 / qr := by
      rw [one_div, norm_inv, Complex.norm_intCast, abs_of_pos (Int.cast_pos.mpr hq_pos), one_div]
    have hdenInv_ge : 1 / (2 * qr) ≤ ‖denInv‖ := by
      have htri := norm_sub_norm_le ((1 : ℂ) / (q : ℂ)) ((q - d : ℂ) * (w - (α : ℂ)))
      have hhalf : 1 / qr - 1 / (2 * qr) = 1 / (2 * qr) := by ring
      rw [← hdenInv_eq, hinvq_norm] at htri; linarith
    have hdenInv_le : ‖denInv‖ ≤ 3 / (2 * qr) := by
      have htri := norm_sub_le ((1 : ℂ) / (q : ℂ)) ((q - d : ℂ) * (w - (α : ℂ)))
      have hadd : 1 / qr + 1 / (2 * qr) = 3 / (2 * qr) := by ring
      rw [← hdenInv_eq, hinvq_norm] at htri; linarith
    have hdenInv0 : denInv ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hdenInv_ge)
    have hM_inv : M⁻¹.1 0 0 = d ∧ M⁻¹.1 0 1 = -b ∧ M⁻¹.1 1 0 = -q + d ∧ M⁻¹.1 1 1 = p - b := by
      rw [show M⁻¹.1 = adjugate M.1 from Matrix.SpecialLinearGroup.coe_inv M,
        Matrix.adjugate_fin_two]
      simp [M]; ring
    have hτ_expl : (τ : ℂ) = ((d : ℂ) * w - (b : ℂ)) / denInv := by
      change ((M⁻¹ • τ_w : ℍ) : ℂ) = _
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      change ((M⁻¹.1 0 0 : ℂ) * (τ_w : ℂ) + (M⁻¹.1 0 1 : ℂ)) /
          ((M⁻¹.1 1 0 : ℂ) * (τ_w : ℂ) + (M⁻¹.1 1 1 : ℂ)) = _
      rw [hM_inv.1, hM_inv.2.1, hM_inv.2.2.1, hM_inv.2.2.2]
      dsimp [denInv, τ_w]; push_cast; ring
    have hz_eq : z = (q : ℂ) * (w - (α : ℂ)) / denInv := by
      dsimp [z]; rw [hτ_expl, eq_div_iff hdenInv0, sub_mul, div_mul_cancel₀ _ hdenInv0, hα_c]
      dsimp [denInv]; field_simp [hq_c0]; ring
    have hdenM_eq : UpperHalfPlane.denom M τ * denInv = 1 := by
      rw [ModularGroup.denom_apply, hτ_expl]
      have hM10 : (M 1 0 : ℂ) = (q - d : ℂ) := by simp [M]
      have hM11 : (M 1 1 : ℂ) = (d : ℂ) := by simp [M]
      rw [hM10, hM11, add_mul, mul_assoc, div_mul_cancel₀ _ hdenInv0]
      dsimp [denInv]; linear_combination hbez_c
    have hdenM_norm : ‖UpperHalfPlane.denom M τ‖ ≤ 2 * qr := by
      have hmul : ‖UpperHalfPlane.denom M τ‖ * ‖denInv‖ = 1 := by
        rw [← norm_mul, hdenM_eq, norm_one]
      have h1 : ‖UpperHalfPlane.denom M τ‖ = 1 / ‖denInv‖ := eq_one_div_of_mul_eq_one_left hmul
      rw [h1]
      exact (one_div_le_one_div_of_le (by positivity) hdenInv_ge).trans_eq (one_div_one_div _)
    have hzim_eq : z.im = w.im / ‖denInv‖ ^ 2 := by
      rw [show z.im = τ.im by simp [z], show τ = M⁻¹ • τ_w from rfl,
        ModularGroup.im_smul_eq_div_normSq]
      have hden_inv_m : UpperHalfPlane.denom
          (Matrix.SpecialLinearGroup.toGL
            (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) M⁻¹)) τ_w = denInv := by
        rw [ModularGroup.denom_apply]
        rw [hM_inv.2.2.1, hM_inv.2.2.2]; dsimp [denInv, τ_w]; push_cast; ring
      rw [hden_inv_m, Complex.sq_norm]; rfl
    have hzim_ge : (4 * qr ^ 2 / 9) * w.im ≤ z.im := by
      rw [hzim_eq]
      have hsq : ‖denInv‖ ^ 2 ≤ (3 / (2 * qr)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdenInv_le 2
      have hdiv := div_le_div_of_nonneg_left hw_pos.le (pow_pos (norm_pos_iff.mpr hdenInv0) 2) hsq
      refine le_trans (le_of_eq (by field_simp [hqr_pos.ne']; ring)) hdiv
    have hzim_le : z.im ≤ 4 * qr ^ 2 * w.im := by
      rw [hzim_eq]
      have hsq : (1 / (2 * qr)) ^ 2 ≤ ‖denInv‖ ^ 2 := pow_le_pow_left₀ (by positivity) hdenInv_ge 2
      have hdiv := div_le_div_of_nonneg_left hw_pos.le (by positivity) hsq
      exact hdiv.trans_eq (by field_simp [hqr_pos.ne']; ring)
    have hz_cone : |z.re| ≤ K₁ * z.im := by
      have hzn : ‖z‖ ≤ 2 * qr ^ 2 * (K + 1) * w.im := by
        rw [hz_eq, norm_div, norm_mul, Complex.norm_intCast, abs_of_pos hqr_pos]
        have h1 : qr * ‖w - (α : ℂ)‖ / ‖denInv‖ ≤ qr * ((K + 1) * w.im) / (1 / (2 * qr)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hw_norm_bd hqr_pos.le)
            (by positivity) hdenInv_ge
        exact h1.trans_eq (by field_simp [hqr_pos.ne'])
      have h2 : 2 * qr ^ 2 * (K + 1) * w.im ≤ K₁ * ((4 * qr ^ 2 / 9) * w.im) := by
        dsimp [K₁]; linarith
      exact (Complex.abs_re_le_norm z).trans (hzn.trans (h2.trans (mul_le_mul_of_nonneg_left hzim_ge
        (by positivity))))
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_im
    have h4z_im : 4 / ((K₁ ^ 2 + 1) * z.im) ≤ (-4 / z).im := by
      have him4 : (-4 / z).im = 4 * z.im / Complex.normSq z := by
        rw [show (-4 : ℂ) / z = ((-4 : ℝ) : ℂ) * z⁻¹ by push_cast; ring,
          Complex.im_ofReal_mul, Complex.inv_im]; ring
      have hnsq : Complex.normSq z ≤ (K₁ ^ 2 + 1) * z.im ^ 2 := by
        rw [Complex.normSq_apply, ← sq, ← sq]
        have hsq_re : z.re ^ 2 ≤ K₁ ^ 2 * z.im ^ 2 := by
          rw [← sq_abs z.re, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz_cone 2
        nlinarith
      rw [him4]
      exact (show 4 / ((K₁ ^ 2 + 1) * z.im) = (4 * z.im) / ((K₁ ^ 2 + 1) * z.im ^ 2) by
        field_simp [hz_im.ne']).trans_le
        (div_le_div_of_nonneg_left (by positivity) (Complex.normSq_pos.mpr hz0) hnsq)
    have h4z_one : 1 ≤ (-4 / z).im := by
      refine le_trans (one_le_div (by positivity) |>.mpr ?_) h4z_im
      have hδ2 : w.im ≤ 1 / (4 * qr ^ 2 * (K₁ ^ 2 + 1)) := hw_le.trans (min_le_right _ _)
      have hzim_bound : z.im ≤ 1 / (K₁ ^ 2 + 1) := hzim_le.trans <|
        (mul_le_mul_of_nonneg_left hδ2 (by positivity)).trans_eq
          (by field_simp [hqr_pos.ne', (by positivity : K₁ ^ 2 + 1 ≠ 0)])
      have hmul_le : (K₁ ^ 2 + 1) * z.im ≤ 1 := by
        rwa [le_div_iff₀ (by positivity : 0 < K₁ ^ 2 + 1), mul_comm] at hzim_bound
      linarith
    have hτ1 : (τ : ℂ) = 1 + z := by simp [z]
    have hθ_norm : ‖thetaShadowPsi w‖ =
        ‖UpperHalfPlane.denom M τ‖ ^ (3 / 2 : ℝ) * ‖thetaTildePsi z‖ := by
      rw [hθ_smul, norm_mul, norm_mul, norm_muPsi, one_mul,
        show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl,
        norm_cpow_real (UpperHalfPlane.denom_ne_zero M τ), hτ1, thetaShadowPsi_one_add, norm_mul,
        show Complex.exp (Real.pi * Complex.I / 8) =
          Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) by congr 1; push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have hIz0 : -Complex.I * z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz0
    have hIz_norm : ‖(-Complex.I * z) ^ (-(3 / 2 : ℂ))‖ ≤ z.im ^ (-(3 / 2 : ℝ)) := by
      rw [show -(3 / 2 : ℂ) = ((-(3 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real hIz0,
        norm_mul, norm_neg, Complex.norm_I, one_mul]
      have hge : z.im ≤ ‖z‖ := (le_abs_self z.im).trans (Complex.abs_im_le_norm z)
      exact Real.rpow_le_rpow_of_nonpos hz_im hge (by norm_num)
    have htt_norm : ‖thetaTildePsi z‖ ≤
        Real.sqrt 8 * z.im ^ (-(3 / 2 : ℝ)) * (C_tt * Real.exp (-c₀ / w.im)) := by
      rw [thetaTildePsi_functional_eq hz_im,
        show (((-Complex.I * z) ^ (3 / 2 : ℂ))⁻¹) = (-Complex.I * z) ^ (-(3 / 2 : ℂ)) by
          rw [Complex.cpow_neg],
        norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h1 := mul_le_mul hIz_norm (htt_bd (-4 / z) h4z_one) (norm_nonneg _) (by positivity)
      have h2 : Real.exp (-Real.pi * (-4 / z).im / 8) ≤ Real.exp (-c₀ / w.im) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul : Real.pi / (2 * (K₁ ^ 2 + 1) * z.im) ≤ Real.pi * (-4 / z).im / 8 := by
          have h1' : Real.pi / (2 * (K₁ ^ 2 + 1) * z.im) =
              Real.pi / 8 * (4 / ((K₁ ^ 2 + 1) * z.im)) := by
            field_simp [(by positivity : K₁ ^ 2 + 1 ≠ 0), hz_im.ne']; ring
          rw [h1']
          exact (mul_le_mul_of_nonneg_left h4z_im (by positivity : 0 ≤ Real.pi / 8)).trans_eq
            (by ring)
        have hzw : c₀ / w.im ≤ Real.pi / (2 * (K₁ ^ 2 + 1) * z.im) := by
          have hcw : c₀ / w.im = Real.pi / (2 * (K₁ ^ 2 + 1) * (4 * qr ^ 2 * w.im)) := by
            dsimp [c₀]; field_simp [hqr_pos.ne', hw_pos.ne', (by positivity : K₁ ^ 2 + 1 ≠ 0)]; ring
          rw [hcw]; exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
            (mul_le_mul_of_nonneg_left hzim_le (by positivity))
        calc -Real.pi * (-4 / z).im / 8
            = -(Real.pi * (-4 / z).im / 8) := by rw [neg_mul, neg_div]
          _ ≤ -(c₀ / w.im) := neg_le_neg (hzw.trans hmul)
          _ = -c₀ / w.im := by rw [neg_div]
      calc Real.sqrt 8 * ‖(-Complex.I * z) ^ (-(3 / 2 : ℂ))‖ * ‖thetaTildePsi (-4 / z)‖
          ≤ Real.sqrt 8 * (z.im ^ (-(3 / 2 : ℝ)) *
              (C_tt * Real.exp (-Real.pi * (-4 / z).im / 8))) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 8)
        _ ≤ Real.sqrt 8 * (z.im ^ (-(3 / 2 : ℝ)) * (C_tt * Real.exp (-c₀ / w.im))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h2 hC_tt.le) (Real.rpow_nonneg hz_im.le _))
              (Real.sqrt_nonneg 8)
        _ = _ := by ring
    have hden_pow : ‖UpperHalfPlane.denom M τ‖ ^ (3 / 2 : ℝ) ≤ (2 * qr) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) hdenM_norm (by norm_num)
    have hzim_pow : z.im ^ (-(3 / 2 : ℝ)) ≤
        (9 / (4 * qr ^ 2)) ^ (3 / 2 : ℝ) * w.im ^ (-(3 / 2 : ℝ)) := by
      have h1 : z.im ^ (-(3 / 2 : ℝ)) ≤ ((4 * qr ^ 2 / 9) * w.im) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hzim_ge (by norm_num)
      rw [Real.mul_rpow (by positivity) hw_pos.le,
        show (4 * qr ^ 2 / 9) ^ (-(3 / 2 : ℝ)) = (9 / (4 * qr ^ 2)) ^ (3 / 2 : ℝ) by
          rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]] at h1
      exact h1
    rw [hθ_norm]
    calc ‖UpperHalfPlane.denom M τ‖ ^ (3 / 2 : ℝ) * ‖thetaTildePsi z‖
        ≤ (2 * qr) ^ (3 / 2 : ℝ) *
            (Real.sqrt 8 * z.im ^ (-(3 / 2 : ℝ)) * (C_tt * Real.exp (-c₀ / w.im))) :=
          mul_le_mul hden_pow htt_norm (norm_nonneg _) (by positivity)
      _ ≤ (2 * qr) ^ (3 / 2 : ℝ) *
            (Real.sqrt 8 * ((9 / (4 * qr ^ 2)) ^ (3 / 2 : ℝ) * w.im ^ (-(3 / 2 : ℝ))) *
              (C_tt * Real.exp (-c₀ / w.im))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hzim_pow (Real.sqrt_nonneg _)) (by positivity))
            (by positivity)
      _ = C * w.im ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / w.im) := by dsimp [C]; ring
  · have hodd : (p + q) % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one (p + q) with h | h
      · exact False.elim (hpar (Int.even_iff.mpr h))
      · exact h
    let k₀ : ℤ := if Even (u - p) ∧ Even (v + q) then 0 else 1
    let a : ℤ := u - k₀ * q; let b : ℤ := v + k₀ * p
    have hab : a * p + b * q = 1 := by dsimp [a, b]; linear_combination huv
    have hpar_ab : Even (a - p) ∧ Even (b + q) := by
      have hp0 := Int.mul_ediv_add_emod p 2; have hq0 := Int.mul_ediv_add_emod q 2
      rcases Int.emod_two_eq_zero_or_one p with hp | hp <;>
        rcases Int.emod_two_eq_zero_or_one q with hq | hq
      · omega
      · have hp' : p = 2 * (p / 2) := by omega
        have hq' : q = 2 * (q / 2) + 1 := by omega
        have huv' : 2 * (u * (p / 2) + v * (q / 2)) + v = 1 := by rw [hp', hq'] at huv; linarith
        have hvq : Even (v + q) := by rw [Int.even_iff]; omega
        by_cases hu : Even (u - p)
        · have hk0 : k₀ = 0 := ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hu, hvq⟩)
          simpa [k₀, hk0, a, b] using ⟨hu, hvq⟩
        · have hk1 : k₀ = 1 := ite_eq_right_iff.mpr fun h ↦ False.elim (hu h.1)
          have hu_odd : (u - p) % 2 = 1 := Int.odd_iff.mp (Int.not_even_iff_odd.mp hu)
          refine ⟨?_, ?_⟩ <;> [dsimp only [a]; dsimp only [b]] <;>
            rw [hk1, one_mul, Int.even_iff] <;> omega
      · have hp' : p = 2 * (p / 2) + 1 := by omega
        have hq' : q = 2 * (q / 2) := by omega
        have huv' : 2 * (u * (p / 2) + v * (q / 2)) + u = 1 := by rw [hp', hq'] at huv; linarith
        have hup : Even (u - p) := by rw [Int.even_iff]; omega
        by_cases hv : Even (v + q)
        · have hk0 : k₀ = 0 := ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hup, hv⟩)
          simpa [k₀, hk0, a, b] using ⟨hup, hv⟩
        · have hk1 : k₀ = 1 := ite_eq_right_iff.mpr fun h ↦ False.elim (hv h.2)
          have hv_odd : (v + q) % 2 = 1 := Int.odd_iff.mp (Int.not_even_iff_odd.mp hv)
          refine ⟨?_, ?_⟩ <;> [dsimp only [a]; dsimp only [b]] <;>
            rw [hk1, one_mul, Int.even_iff] <;> omega
      · omega
    let γ : SL(2, ℤ) := ⟨!![a, b; -q, p], by
      simp only [Matrix.det_fin_two_of]; linear_combination hab⟩
    have hγ : γ ∈ ModularGroup.GammaTheta := by
      rw [mem_GammaTheta_iff_even]; simpa [γ, sub_neg_eq_add] using hpar_ab
    have hc : γ 1 0 ≠ 0 := by change -q ≠ 0; omega
    have hcusp : -(γ 1 1 : ℝ) / (γ 1 0 : ℝ) = (α : ℝ) := by
      rw [show (γ 1 1 : ℝ) = (p : ℝ) by simp [γ], show (γ 1 0 : ℝ) = -(q : ℝ) by simp [γ]]
      dsimp [p, q]; rw [Rat.cast_def]; push_cast; ring
    simpa [hcusp] using thetaShadowPsi_cusp_approach_bound hγ hc hK

/-! ### 3. Non-tangential Stolz-cone radial limits -/

private lemma norm_second_diff_cexp_sq_le {a : ℂ} {K b : ℝ} (hb : 0 < b)
    (ha_re : a.re = b) (ha_norm : ‖a‖ ^ 2 ≤ (K ^ 2 + 1) * b ^ 2) (k : ℕ) :
    ‖Complex.exp (-a * ((k + 1 : ℕ) : ℂ) ^ 2) - 2 * Complex.exp (-a * ((k + 2 : ℕ) : ℂ) ^ 2) +
        Complex.exp (-a * ((k + 3 : ℕ) : ℂ) ^ 2)‖ ≤
      10 * (K ^ 2 + 1) * b * Real.exp (-(b / 2) * ((k : ℝ) + 1) ^ 2) := by
  let h : ℝ → ℂ := fun t ↦ Complex.exp (-a * (t : ℂ) ^ 2)
  let h' : ℝ → ℂ := fun t ↦ -2 * a * (t : ℂ) * h t
  let h'' : ℝ → ℂ := fun t ↦ (4 * a ^ 2 * (t : ℂ) ^ 2 - 2 * a) * h t
  have hh_d (t : ℝ) : HasDerivAt h (h' t) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2) (2 * (t : ℂ)) t := by
      simpa using (hasDerivAt_pow 2 t).ofReal_comp
    exact ((hp.const_mul (-a)).cexp).congr_deriv (by dsimp [h, h']; ring)
  have hh'_d (t : ℝ) : HasDerivAt h' (h'' t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -2 * a * (s : ℂ)) (-2 * a) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt).const_mul (-2 * a)
    exact (h1.mul (hh_d t)).congr_deriv (by dsimp [h', h'']; ring)
  have hcont_h' : Continuous h' := by dsimp [h', h]; fun_prop
  have hcomp (m s : ℝ) :
      HasDerivAt (fun u : ℝ ↦ h ((k : ℝ) + m + u)) (h' ((k : ℝ) + m + s)) s := by
    change HasDerivAt (h ∘ fun u : ℝ ↦ (k : ℝ) + m + u) _ s
    have hlin : HasDerivAt (fun u : ℝ ↦ (k : ℝ) + m + u) 1 s := by
      simpa using (hasDerivAt_id s).const_add ((k : ℝ) + m)
    exact ((hh_d ((k : ℝ) + m + s)).scomp s hlin).congr_deriv (one_smul ℝ _)
  have hint1 : h ((k : ℝ) + 2) - h ((k : ℝ) + 1) = ∫ s in (0 : ℝ)..1, h' ((k : ℝ) + 1 + s) := by
    have h1 : h ((k : ℝ) + 1 + 1) - h ((k : ℝ) + 1 + 0) = h ((k : ℝ) + 2) - h ((k : ℝ) + 1) := by
      ring_nf
    rw [← h1]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hcomp 1 s)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)).symm
  have hint2 : h ((k : ℝ) + 3) - h ((k : ℝ) + 2) = ∫ s in (0 : ℝ)..1, h' ((k : ℝ) + 2 + s) := by
    have h2 : h ((k : ℝ) + 2 + 1) - h ((k : ℝ) + 2 + 0) = h ((k : ℝ) + 3) - h ((k : ℝ) + 2) := by
      ring_nf
    rw [← h2]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hcomp 2 s)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)).symm
  have hdiff_eq : Complex.exp (-a * ((k + 1 : ℕ) : ℂ) ^ 2) -
        2 * Complex.exp (-a * ((k + 2 : ℕ) : ℂ) ^ 2) +
        Complex.exp (-a * ((k + 3 : ℕ) : ℂ) ^ 2) =
      ∫ s in (0 : ℝ)..1, (h' ((k : ℝ) + 2 + s) - h' ((k : ℝ) + 1 + s)) := by
    have hsub : (h ((k : ℝ) + 3) - h ((k : ℝ) + 2)) - (h ((k : ℝ) + 2) - h ((k : ℝ) + 1)) =
        ∫ s in (0 : ℝ)..1, (h' ((k : ℝ) + 2 + s) - h' ((k : ℝ) + 1 + s)) := by
      rw [hint2, hint1, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    rw [← hsub]; dsimp [h]; push_cast; ring_nf
  have hnorm_a_le : ‖a‖ ≤ (K ^ 2 + 1) * b := by
    have h1 : ‖a‖ ^ 2 ≤ ((K ^ 2 + 1) * b) ^ 2 := by
      have : (1 : ℝ) ≤ K ^ 2 + 1 := by nlinarith [sq_nonneg K]
      nlinarith [sq_nonneg b]
    exact (abs_le_of_sq_le_sq' h1 (by positivity)).2
  let M : ℝ := 10 * (K ^ 2 + 1) * b * Real.exp (-(b / 2) * ((k : ℝ) + 1) ^ 2)
  have hM_bound : ∀ t ∈ Icc ((k : ℝ) + 1) ((k : ℝ) + 3), ‖h'' t‖ ≤ M := fun t ht ↦ by
    have ht0 : 0 ≤ t := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]
    have hht : ‖h t‖ = Real.exp (-b * t ^ 2) := by
      dsimp [h]; rw [Complex.norm_exp]; congr 1
      rw [show -a * (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) * (-a) by push_cast; ring,
        Complex.re_ofReal_mul, Complex.neg_re, ha_re]; ring
    have hpoly : ‖4 * a ^ 2 * (t : ℂ) ^ 2 - 2 * a‖ ≤
        (K ^ 2 + 1) * (4 * b ^ 2 * t ^ 2 + 2 * b) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ht0, norm_mul, Complex.norm_ofNat]
      nlinarith [sq_nonneg t]
    have hexp_trick : 4 * b ^ 2 * t ^ 2 * Real.exp (-b * t ^ 2) ≤
        8 * b * Real.exp (-(b / 2) * t ^ 2) := by
      have hu : (b / 2) * t ^ 2 ≤ Real.exp ((b / 2) * t ^ 2) := by
        linarith [Real.add_one_le_exp ((b / 2) * t ^ 2)]
      have hmul := mul_le_mul_of_nonneg_right hu (Real.exp_pos (-(b / 2) * t ^ 2)).le
      rw [← Real.exp_add, show (b / 2) * t ^ 2 + -(b / 2) * t ^ 2 = 0 by ring,
        Real.exp_zero] at hmul
      have hexp_split : Real.exp (-b * t ^ 2) =
          Real.exp (-(b / 2) * t ^ 2) * Real.exp (-(b / 2) * t ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split]
      calc 4 * b ^ 2 * t ^ 2 * (Real.exp (-(b / 2) * t ^ 2) * Real.exp (-(b / 2) * t ^ 2))
          = 8 * b * (b / 2 * t ^ 2 * Real.exp (-(b / 2) * t ^ 2)) *
              Real.exp (-(b / 2) * t ^ 2) := by ring
        _ ≤ 8 * b * 1 * Real.exp (-(b / 2) * t ^ 2) := by gcongr
        _ = 8 * b * Real.exp (-(b / 2) * t ^ 2) := by ring
    have hexp_half : Real.exp (-b * t ^ 2) ≤ Real.exp (-(b / 2) * t ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
    have hexp_k : Real.exp (-(b / 2) * t ^ 2) ≤ Real.exp (-(b / 2) * ((k : ℝ) + 1) ^ 2) :=
      Real.exp_le_exp.mpr (by
        have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) ht.1 2
        nlinarith)
    dsimp [h'', M]; rw [norm_mul, hht]
    calc ‖4 * a ^ 2 * (t : ℂ) ^ 2 - 2 * a‖ * Real.exp (-b * t ^ 2)
        ≤ (K ^ 2 + 1) * (4 * b ^ 2 * t ^ 2 + 2 * b) * Real.exp (-b * t ^ 2) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = (K ^ 2 + 1) * (4 * b ^ 2 * t ^ 2 * Real.exp (-b * t ^ 2) +
            2 * b * Real.exp (-b * t ^ 2)) := by ring
      _ ≤ (K ^ 2 + 1) * (8 * b * Real.exp (-(b / 2) * t ^ 2) +
            2 * b * Real.exp (-(b / 2) * t ^ 2)) := by gcongr
      _ = 10 * (K ^ 2 + 1) * b * Real.exp (-(b / 2) * t ^ 2) := by ring
      _ ≤ 10 * (K ^ 2 + 1) * b * Real.exp (-(b / 2) * ((k : ℝ) + 1) ^ 2) := by gcongr
  rw [hdiff_eq]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun s hs ↦ ?_).trans
    (by simp [M])
  rw [uIoc_of_le zero_le_one] at hs
  have hs1 : (k : ℝ) + 1 + s ∈ Icc ((k : ℝ) + 1) ((k : ℝ) + 3) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hs2 : (k : ℝ) + 2 + s ∈ Icc ((k : ℝ) + 1) ((k : ℝ) + 3) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmvt := (convex_Icc ((k : ℝ) + 1) ((k : ℝ) + 3)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hh'_d t).hasDerivWithinAt) hM_bound hs1 hs2
  simpa [show ((k : ℝ) + 2 + s) - ((k : ℝ) + 1 + s) = 1 by ring] using hmvt

private lemma tsum_exp_neg_sq_succ_le {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ ↦ Real.exp (-c * ((k : ℝ) + 1) ^ 2)) ∧
      ∑' k : ℕ, Real.exp (-c * ((k : ℝ) + 1) ^ 2) ≤ Real.sqrt (Real.pi / c) / 2 := by
  have hpart (N : ℕ) : ∑ k ∈ Finset.range N, Real.exp (-c * ((k : ℝ) + 1) ^ 2) ≤
      Real.sqrt (Real.pi / c) / 2 := by
    have hstep (k : ℕ) : Real.exp (-c * ((k : ℝ) + 1) ^ 2) ≤
        ∫ x in (k : ℝ)..((k : ℝ) + 1), Real.exp (-c * x ^ 2) := by
      have hint : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-c * x ^ 2)) volume (k : ℝ)
          ((k : ℝ) + 1) :=
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hle := intervalIntegral.integral_mono_on (a := (k : ℝ)) (b := (k : ℝ) + 1) (by linarith)
        (intervalIntegrable_const (c := Real.exp (-c * ((k : ℝ) + 1) ^ 2))) hint fun x hx ↦
          Real.exp_le_exp.mpr <| by
            have hx0 : 0 ≤ x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
            have hsq : x ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hx0 hx.2 2
            nlinarith
      simpa using hle
    have hsum_int : ∑ k ∈ Finset.range N, ∫ x in (k : ℝ)..((k : ℝ) + 1), Real.exp (-c * x ^ 2) =
        ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-c * x ^ 2) := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, Nat.cast_succ]
        exact intervalIntegral.integral_add_adjacent_intervals
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hle_Ioi : ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-c * x ^ 2) ≤
        ∫ x in Ioi (0 : ℝ), Real.exp (-c * x ^ 2) := by
      have hIoc_sub : Ioc (0 : ℝ) (N : ℝ) ⊆ Ioi 0 := Ioc_subset_Ioi_self
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
      exact setIntegral_mono_set (integrable_exp_neg_mul_sq hc).integrableOn
        (Eventually.of_forall fun x ↦ (Real.exp_pos _).le) hIoc_sub.eventuallySubset
    have hgauss := integral_gaussian_Ioi c
    exact (Finset.sum_le_sum fun k _ ↦ hstep k).trans (hsum_int ▸ hle_Ioi.trans_eq hgauss)
  have hsum := summable_of_sum_range_le (fun _ ↦ (Real.exp_pos _).le) hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

private lemma norm_cexp_neg_sub_one_le {a : ℂ} (ha : 0 ≤ a.re) :
    ‖Complex.exp (-a) - 1‖ ≤ ‖a‖ := by
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ Complex.exp (-a * (s : ℂ)))
        (-a * Complex.exp (-a * (t : ℂ))) (Icc (0 : ℝ) 1) t := fun t _ ↦ by
    have hl : HasDerivAt (fun s : ℝ ↦ -a * (s : ℂ)) (-a) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt).const_mul (-a)
    exact (hl.cexp.congr_deriv (by ring)).hasDerivWithinAt
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖-a * Complex.exp (-a * (t : ℂ))‖ ≤ ‖a‖ := fun t ht ↦ by
    rw [norm_mul, norm_neg, Complex.norm_exp]
    have hre : (-a * (t : ℂ)).re = -a.re * t := by simp
    rw [hre]; exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.1))
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbd
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa using hmvt

private lemma abel_cone_part_bound (α : ℚ) {K B b c_u : ℝ} (hc_u : 0 ≤ c_u) (hb_pos : 0 < b)
    (hB_nonneg : 0 ≤ B)
    (hB_bound : ∀ (f : ℕ → ℝ),
      Summable (fun r : ℕ ↦ (psi r : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16) * (f r : ℂ)) →
      Tendsto f atTop (nhds 0) →
      Summable (fun k : ℕ ↦ |f (k + 1) - f (k + 2)|) →
      Summable (fun k : ℕ ↦ |f (k + 1) - 2 * f (k + 2) + f (k + 3)|) →
      ‖(∑' r : ℕ, (psi r : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16) * (f r : ℂ)) -
        varthetaPsiRat α‖ ≤
          ‖varthetaPsiRat α‖ * |f 1 - 1| +
            B * ∑' k : ℕ, |f (k + 1) - 2 * f (k + 2) + f (k + 3)|)
    (u : ℕ → ℝ) (hu_le : ∀ r : ℕ, |u r| ≤ c_u * Real.exp (-b * (r : ℝ) ^ 2))
    (hu_d2 : ∀ k : ℕ, |u (k + 1) - 2 * u (k + 2) + u (k + 3)| ≤
      c_u * (10 * (K ^ 2 + 1) * b * Real.exp (-(b / 2) * ((k : ℝ) + 1) ^ 2))) :
    Summable (fun r : ℕ ↦ (psi r : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16) * (u r : ℂ)) ∧
      ‖(∑' r : ℕ, (psi r : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16) * (u r : ℂ)) -
          varthetaPsiRat α‖ ≤
        ‖varthetaPsiRat α‖ * |u 1 - 1| +
          B * (c_u * (5 * (K ^ 2 + 1) * Real.sqrt (2 * Real.pi * b))) := by
  have hsum_exp : Summable (fun r : ℕ ↦ Real.exp (-b * (r : ℝ) ^ 2)) :=
    (Real.summable_pow_mul_exp_neg_nat_mul 0 hb_pos).of_nonneg_of_le
      (fun _ ↦ (Real.exp_pos _).le) fun r ↦ by
        simp only [pow_zero, one_mul]; exact Real.exp_le_exp.mpr <| by
          have hle : (r : ℝ) ≤ (r : ℝ) ^ 2 := by
            rcases r with _ | r
            · simp
            · have : (1 : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast Nat.succ_pos r
              nlinarith
          nlinarith
  have hsum_u : Summable (fun r : ℕ ↦ (psi r : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16) * (u r : ℂ)) :=
    (hsum_exp.mul_left c_u).of_norm_bounded fun r ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_intCast,
        Complex.norm_exp]
      have hre_0 : (2 * Real.pi * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16).re = 0 := by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16 =
          (((Real.pi * (α : ℝ) * (r : ℝ) ^ 2 / 8 : ℝ) : ℂ)) * Complex.I by push_cast; ring,
          Complex.re_ofReal_mul]; simp
      rw [hre_0, Real.exp_zero, mul_one]
      have hpsi1 : |(psi r : ℝ)| ≤ 1 := by
        exact_mod_cast (by rw [psi_def]; split_ifs <;> norm_num : |psi r| ≤ 1)
      exact (mul_le_mul hpsi1 (hu_le r) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hu_0 : Tendsto u atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm0 : Tendsto (fun r : ℕ ↦ c_u * Real.exp (-b * (r : ℝ) ^ 2)) atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp <| Tendsto.const_mul_atTop_of_neg
        (by linarith : -b < 0)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)).const_mul c_u
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ by rw [Real.norm_eq_abs]; exact hu_le r)
      hnorm0
  have hd1_1 : Summable (fun k : ℕ ↦ c_u * Real.exp (-b * ((k + 1 : ℕ) : ℝ) ^ 2)) :=
    (hsum_exp.comp_injective (fun _ _ h ↦ by dsimp at h; omega :
      Function.Injective (fun k : ℕ ↦ k + 1))).mul_left c_u
  have hd1_2 : Summable (fun k : ℕ ↦ c_u * Real.exp (-b * ((k + 2 : ℕ) : ℝ) ^ 2)) :=
    (hsum_exp.comp_injective (fun _ _ h ↦ by dsimp at h; omega :
      Function.Injective (fun k : ℕ ↦ k + 2))).mul_left c_u
  have hd1_u : Summable (fun k : ℕ ↦ |u (k + 1) - u (k + 2)|) :=
    (hd1_1.add hd1_2).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      fun k ↦ (abs_sub _ _).trans (add_le_add (hu_le _) (hu_le _))
  obtain ⟨hsucc_sum, hsucc_le⟩ := tsum_exp_neg_sq_succ_le (by positivity : 0 < b / 2)
  have hd2_dom : Summable (fun k : ℕ ↦
      c_u * (10 * (K ^ 2 + 1) * b * Real.exp (-(b / 2) * ((k : ℝ) + 1) ^ 2))) :=
    (hsucc_sum.mul_left (10 * (K ^ 2 + 1) * b)).mul_left c_u
  have hd2_u : Summable (fun k : ℕ ↦ |u (k + 1) - 2 * u (k + 2) + u (k + 3)|) :=
    hd2_dom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hu_d2
  have hd2_tsum : ∑' k : ℕ, |u (k + 1) - 2 * u (k + 2) + u (k + 3)| ≤
      c_u * (5 * (K ^ 2 + 1) * Real.sqrt (2 * Real.pi * b)) := by
    have h1 := hd2_u.tsum_mono hd2_dom hu_d2
    rw [tsum_mul_left, tsum_mul_left] at h1
    have h2 : 10 * (K ^ 2 + 1) * b * ∑' k : ℕ, Real.exp (-(b / 2) * ((k : ℝ) + 1) ^ 2) ≤
        5 * (K ^ 2 + 1) * Real.sqrt (2 * Real.pi * b) := by
      have hle := mul_le_mul_of_nonneg_left hsucc_le
        (by positivity : 0 ≤ 10 * (K ^ 2 + 1) * b)
      have hsq : b * Real.sqrt (Real.pi / (b / 2)) = Real.sqrt (2 * Real.pi * b) := by
        nth_rw 1 [← Real.sqrt_sq hb_pos.le]
        rw [← Real.sqrt_mul (sq_nonneg b)]
        congr 1; field_simp [hb_pos.ne']
      refine hle.trans_eq ?_
      calc 10 * (K ^ 2 + 1) * b * (Real.sqrt (Real.pi / (b / 2)) / 2)
          = 5 * (K ^ 2 + 1) * (b * Real.sqrt (Real.pi / (b / 2))) := by ring
        _ = 5 * (K ^ 2 + 1) * Real.sqrt (2 * Real.pi * b) := by rw [hsq]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hc_u)
  refine ⟨hsum_u, (hB_bound u hsum_u hu_0 hd1_u hd2_u).trans ?_⟩
  exact add_le_add_right (mul_le_mul_of_nonneg_left hd2_tsum hB_nonneg) _

private lemma norm_varthetaPsi_sub_rat_le_cone (α : ℚ) {K B : ℝ}
    (hB_nonneg : 0 ≤ B)
    (hB_bound : ∀ (f : ℕ → ℝ),
      Summable (fun r : ℕ ↦ (psi r : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16) * (f r : ℂ)) →
      Tendsto f atTop (nhds 0) →
      Summable (fun k : ℕ ↦ |f (k + 1) - f (k + 2)|) →
      Summable (fun k : ℕ ↦ |f (k + 1) - 2 * f (k + 2) + f (k + 3)|) →
      ‖(∑' r : ℕ, (psi r : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16) * (f r : ℂ)) -
        varthetaPsiRat α‖ ≤
          ‖varthetaPsiRat α‖ * |f 1 - 1| +
            B * ∑' k : ℕ, |f (k + 1) - 2 * f (k + 2) + f (k + 3)|)
    {w : ℂ} (hw_im : 0 < w.im) (hcone : |w.re - (α : ℝ)| ≤ K * w.im) :
    ‖varthetaPsi w - varthetaPsiRat α‖ ≤
      4 * (‖varthetaPsiRat α‖ * (Real.pi / 8 * (K + 1) * w.im)) +
        4 * (B * (5 * (K ^ 2 + 1) * Real.sqrt (2 * Real.pi * (Real.pi * w.im / 8)))) := by
  let M : ℂ := varthetaPsiRat α
  let a : ℂ := -2 * Real.pi * Complex.I * (w - (α : ℂ)) / 16
  let b : ℝ := Real.pi * w.im / 8
  have hb_pos : 0 < b := by positivity
  have ha_re : a.re = b := by
    dsimp [a, b]; rw [show -2 * (Real.pi : ℂ) * Complex.I * (w - (α : ℂ)) / 16 =
      (((Real.pi / 8 : ℝ) : ℂ)) * (-(w - (α : ℂ)) * Complex.I) by push_cast; ring,
      Complex.re_ofReal_mul]; simp; ring
  have hw_norm : ‖w - (α : ℂ)‖ ≤ (K + 1) * w.im := by
    have him : |(w - (α : ℂ)).im| = w.im := by simp [abs_of_pos hw_im]
    have hre : |(w - (α : ℂ)).re| ≤ K * w.im := by simpa using hcone
    exact (Complex.norm_le_abs_re_add_abs_im (w - (α : ℂ))).trans (by linarith)
  have ha_norm : ‖a‖ ≤ Real.pi / 8 * (K + 1) * w.im := by
    dsimp [a]; rw [show -2 * (Real.pi : ℂ) * Complex.I * (w - (α : ℂ)) / 16 =
        (((Real.pi / 8 : ℝ) : ℂ) * (-Complex.I)) * (w - (α : ℂ)) by push_cast; ring,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_neg, Complex.norm_I, mul_one]
    exact (mul_le_mul_of_nonneg_left hw_norm (by positivity)).trans_eq (by ring)
  have ha_sq : ‖a‖ ^ 2 ≤ (K ^ 2 + 1) * b ^ 2 := by
    have hre_sq : (w - (α : ℂ)).re ^ 2 ≤ K ^ 2 * w.im ^ 2 := by
      rw [← sq_abs (w - (α : ℂ)).re, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using hcone) 2
    have hnsq : ‖w - (α : ℂ)‖ ^ 2 ≤ (K ^ 2 + 1) * w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_im, Complex.ratCast_im, sub_zero, ← sq] at hre_sq ⊢; linarith
    dsimp [a, b]; rw [show -2 * (Real.pi : ℂ) * Complex.I * (w - (α : ℂ)) / 16 =
        (((Real.pi / 8 : ℝ) : ℂ) * (-Complex.I)) * (w - (α : ℂ)) by push_cast; ring,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_neg, Complex.norm_I, mul_one, mul_pow]
    nlinarith [sq_nonneg Real.pi]
  let f : ℕ → ℂ := fun r ↦ Complex.exp (-a * (r : ℂ) ^ 2)
  let u₁ : ℕ → ℝ := fun r ↦ (f r).re
  let u₂ : ℕ → ℝ := fun r ↦ (f r).re + (f r).im
  have hf_norm (r : ℕ) : ‖f r‖ = Real.exp (-b * (r : ℝ) ^ 2) := by
    dsimp [f]; rw [Complex.norm_exp]; congr 1
    rw [show -a * (r : ℂ) ^ 2 = (((r : ℝ) ^ 2 : ℝ) : ℂ) * (-a) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.neg_re, ha_re]; ring
  have hf2_le (k : ℕ) : ‖f (k + 1) - 2 * f (k + 2) + f (k + 3)‖ ≤
      10 * (K ^ 2 + 1) * b * Real.exp (-(b / 2) * ((k : ℝ) + 1) ^ 2) :=
    norm_second_diff_cexp_sq_le hb_pos ha_re ha_sq k
  obtain ⟨hsum_u1, hbd1⟩ := abel_cone_part_bound α zero_le_one hb_pos hB_nonneg hB_bound u₁
    (fun r ↦ (Complex.abs_re_le_norm (f r)).trans_eq (by rw [hf_norm r, one_mul]))
    (fun k ↦ by
      have heq : u₁ (k + 1) - 2 * u₁ (k + 2) + u₁ (k + 3) =
          (f (k + 1) - 2 * f (k + 2) + f (k + 3)).re := by dsimp [u₁]; simp
      rw [heq, one_mul]; exact (Complex.abs_re_le_norm _).trans (hf2_le k))
  obtain ⟨hsum_u2, hbd2⟩ := abel_cone_part_bound α zero_le_two hb_pos hB_nonneg hB_bound u₂
    (fun r ↦ by
      dsimp [u₂]
      calc |(f r).re + (f r).im|
          ≤ |(f r).re| + |(f r).im| := abs_add_le _ _
        _ ≤ ‖f r‖ + ‖f r‖ := add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
        _ = 2 * Real.exp (-b * (r : ℝ) ^ 2) := by rw [hf_norm r]; ring)
    (fun k ↦ by
      have heq : u₂ (k + 1) - 2 * u₂ (k + 2) + u₂ (k + 3) =
          (f (k + 1) - 2 * f (k + 2) + f (k + 3)).re +
            (f (k + 1) - 2 * f (k + 2) + f (k + 3)).im := by dsimp [u₂]; simp; ring
      rw [heq]
      calc |(f (k + 1) - 2 * f (k + 2) + f (k + 3)).re +
              (f (k + 1) - 2 * f (k + 2) + f (k + 3)).im|
          ≤ |(f (k + 1) - 2 * f (k + 2) + f (k + 3)).re| +
              |(f (k + 1) - 2 * f (k + 2) + f (k + 3)).im| := abs_add_le _ _
        _ ≤ ‖f (k + 1) - 2 * f (k + 2) + f (k + 3)‖ +
              ‖f (k + 1) - 2 * f (k + 2) + f (k + 3)‖ :=
            add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
        _ ≤ 2 * (10 * (K ^ 2 + 1) * b * Real.exp (-(b / 2) * ((k : ℝ) + 1) ^ 2)) := by
            linarith [hf2_le k])
  let S₁ : ℂ := ∑' r : ℕ, (psi r : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16) * (u₁ r : ℂ)
  let S₂ : ℂ := ∑' r : ℕ, (psi r : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16) * (u₂ r : ℂ)
  have hsplit : varthetaPsi w - M = (S₁ - M) + Complex.I * ((S₂ - M) - (S₁ - M)) := by
    have hvp : varthetaPsi w = S₁ + Complex.I * (S₂ - S₁) := by
      have hsub_u : S₂ - S₁ = ∑' r : ℕ, (psi r : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16) *
            ((u₂ r : ℂ) - (u₁ r : ℂ)) := by
        rw [← hsum_u2.tsum_sub hsum_u1]; refine tsum_congr fun r ↦ by ring
      have hsum_diff : Summable (fun r : ℕ ↦ Complex.I * ((psi r : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16) *
            ((u₂ r : ℂ) - (u₁ r : ℂ)))) :=
        ((hsum_u2.sub hsum_u1).congr fun r ↦ by ring).mul_left Complex.I
      rw [varthetaPsi_def, hsub_u, ← tsum_mul_left, ← hsum_u1.tsum_add hsum_diff]
      refine tsum_congr fun r ↦ ?_
      have hf_split : f r = (u₁ r : ℂ) + Complex.I * ((u₂ r : ℂ) - (u₁ r : ℂ)) := by
        dsimp [u₁, u₂]; push_cast; rw [add_sub_cancel_left]
        exact (Complex.re_add_im (f r)).symm.trans (by ring)
      have hexp_w : Complex.exp (2 * Real.pi * Complex.I * w * (r : ℂ) ^ 2 / 16) =
          Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16) * f r := by
        dsimp [f, a]; rw [← Complex.exp_add]; congr 1; ring
      rw [hexp_w, hf_split]; ring
    rw [hvp]; ring
  have hnorm_tri : ‖varthetaPsi w - M‖ ≤ 2 * ‖S₁ - M‖ + ‖S₂ - M‖ := by
    rw [hsplit]
    calc ‖(S₁ - M) + Complex.I * ((S₂ - M) - (S₁ - M))‖
        ≤ ‖S₁ - M‖ + ‖Complex.I * ((S₂ - M) - (S₁ - M))‖ := norm_add_le _ _
      _ = ‖S₁ - M‖ + ‖(S₂ - M) - (S₁ - M)‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ ‖S₁ - M‖ + (‖S₂ - M‖ + ‖S₁ - M‖) := by linarith [norm_sub_le (S₂ - M) (S₁ - M)]
      _ = 2 * ‖S₁ - M‖ + ‖S₂ - M‖ := by ring
  have hf1_err : ‖f 1 - 1‖ ≤ Real.pi / 8 * (K + 1) * w.im := by
    have hf1_eq : f 1 = Complex.exp (-a) := by dsimp [f]; simp
    rw [hf1_eq]; exact (norm_cexp_neg_sub_one_le (by linarith)).trans ha_norm
  have hu1_err : |u₁ 1 - 1| ≤ Real.pi / 8 * (K + 1) * w.im := by
    have : u₁ 1 - 1 = (f 1 - 1).re := by dsimp [u₁]
    rw [this]; exact (Complex.abs_re_le_norm _).trans hf1_err
  have hu2_err : |u₂ 1 - 1| ≤ 2 * (Real.pi / 8 * (K + 1) * w.im) := by
    have : u₂ 1 - 1 = (f 1 - 1).re + (f 1 - 1).im := by dsimp [u₂]; simp; ring
    rw [this]; exact (abs_add_le _ _).trans (by
      have := add_le_add (Complex.abs_re_le_norm (f 1 - 1)) (Complex.abs_im_le_norm (f 1 - 1))
      linarith)
  have hS1 : ‖S₁ - M‖ ≤ ‖M‖ * (Real.pi / 8 * (K + 1) * w.im) +
      B * (5 * (K ^ 2 + 1) * Real.sqrt (2 * Real.pi * b)) := by
    have h := hbd1.trans (add_le_add (mul_le_mul_of_nonneg_left hu1_err (norm_nonneg _)) le_rfl)
    simpa [one_mul] using h
  have hS2 : ‖S₂ - M‖ ≤ ‖M‖ * (2 * (Real.pi / 8 * (K + 1) * w.im)) +
      B * (2 * (5 * (K ^ 2 + 1) * Real.sqrt (2 * Real.pi * b))) :=
    hbd2.trans (add_le_add (mul_le_mul_of_nonneg_left hu2_err (norm_nonneg _)) le_rfl)
  change _ ≤ 4 * (‖M‖ * (Real.pi / 8 * (K + 1) * w.im)) +
    4 * (B * (5 * (K ^ 2 + 1) * Real.sqrt (2 * Real.pi * b)))
  linarith

/-- Non-tangential Stolz-cone convergence $\vartheta_\psi(w) \to \vartheta_\psi(\alpha)$ as
$w \to \alpha$ in $\{w \in \mathbb{C} \mid \mathrm{im}\, w > 0,\, |\mathrm{re}\, w - \alpha| \le
K\,\mathrm{im}\, w\}$ for every $\alpha \in \mathbb{Q}$. -/
theorem tendsto_varthetaPsi_cone_rat (α : ℚ) {K : ℝ} (hK : 0 < K) :
    Tendsto varthetaPsi
      (nhdsWithin (α : ℂ) {w : ℂ | 0 < w.im ∧ |w.re - (α : ℝ)| ≤ K * w.im})
      (nhds (varthetaPsiRat α)) := by
  obtain ⟨B, hB_nonneg, hB_bound⟩ := exists_abel_bound_varthetaPsiRat α
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  let M : ℂ := varthetaPsiRat α
  have hlim_zero : Tendsto (fun t : ℝ ↦
      4 * (‖M‖ * (Real.pi / 8 * (K + 1) * t)) +
        4 * (B * (5 * (K ^ 2 + 1) * Real.sqrt (2 * Real.pi * (Real.pi * t / 8)))))
      (nhds 0) (nhds 0) := by
    have hcont : Continuous (fun t : ℝ ↦
        4 * (‖M‖ * (Real.pi / 8 * (K + 1) * t)) +
          4 * (B * (5 * (K ^ 2 + 1) * Real.sqrt (2 * Real.pi * (Real.pi * t / 8))))) := by
      fun_prop
    simpa using hcont.tendsto 0
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hlim_zero ε hε
  refine ⟨min δ K, lt_min hδ_pos hK, fun w hw_cone hw_dist ↦ ?_⟩
  have htot := norm_varthetaPsi_sub_rat_le_cone α hB_nonneg hB_bound hw_cone.1 hw_cone.2
  have hw_im_dist : dist w.im 0 < δ := by
    rw [Real.dist_0_eq_abs]
    have him_eq : |w.im| = |(w - (α : ℂ)).im| := by simp
    exact (him_eq ▸ Complex.abs_im_le_norm (w - (α : ℂ))).trans_lt
      (lt_of_lt_of_le (by simpa [dist_eq_norm] using hw_dist) (min_le_left δ K))
  have hlt := hδ hw_im_dist
  rw [Real.dist_0_eq_abs] at hlt
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (htot.trans (le_abs_self _)) hlt

end Papers.arxiv_2606_11011

