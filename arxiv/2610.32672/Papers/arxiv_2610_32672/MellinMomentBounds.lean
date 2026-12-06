module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SeungJu Lee, "The Hardy-Littlewood
   asymptotic for prime pairs of fixed even difference from a uniform zeta-ratios conjecture",
   arXiv:2610.32672, https://arxiv.org/abs/2610.32672. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32672.MellinMomentPrep

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Truncation and Shifted-Time Error Bounds for Mean Square of `Q_x(t)` (§4.3)

Supporting truncation, shifted-time integral evaluation, and tail-scaling bounds for
`Proposition \ref{prop:moment-formula}` (`(4.10)`) in Section 4.3 of SeungJu Lee,
*The Hardy--Littlewood asymptotic for prime pairs of fixed even difference from a uniform
zeta-ratios conjecture* (`arXiv:2610.32672`).

## Formalization notes

None.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators Interval ComplexConjugate

namespace Papers.arxiv_2610_32672

private lemma cpow_div_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    ((a : ℂ) / (b : ℂ)) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ (-z) := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hdiv_ne : (a : ℂ) / (b : ℂ) ≠ 0 := div_ne_zero ha_ne hb_ne
  rw [Complex.cpow_def_of_ne_zero hdiv_ne, Complex.cpow_def_of_ne_zero ha_ne,
    Complex.cpow_def_of_ne_zero hb_ne, ← Complex.exp_add, ← Complex.ofReal_div,
    ← Complex.ofReal_log (div_pos ha hb).le, ← Complex.ofReal_log ha.le,
    ← Complex.ofReal_log hb.le, Real.log_div ha.ne' hb.ne']
  congr 1; push_cast; ring

lemma ibp_shift_main_eval {h : ℕ} {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) {T : ℝ} (hT_pos : 0 < T) (z : ℂ)
    (hz_re : z.re = 2 * eta) :
    (∫ t in Set.Ioi (0 : ℝ), (g (t / T) : ℂ) *
      (vonMangoldtSqDirichletSeries z +
        (2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z * (t : ℂ) ^ (-z))) =
    (T : ℂ) * weightMellinG g 1 * vonMangoldtSqDirichletSeries z +
    (T : ℂ) * ((2 * (Real.pi : ℂ) / (T : ℂ)) ^ z * ratiosConstantFactor z *
      weightMellinG g (1 - z)) := by
  have hg_cont : ContDiff ℝ (⊤ : ℕ∞) g := by
    rcases hg with rfl | rfl
    · exact timeWeightPlus_contDiff h
    · exact timeWeightMinus_contDiff h
  have hint_g1 : IntegrableOn
      (fun t : ℝ ↦ (g (t / T) : ℂ) * vonMangoldtSqDirichletSeries z) (Set.Ioi 0) := by
    have hadm_g : Integrable (fun u : ℝ ↦ (g u : ℂ)) := by
      obtain ⟨C0, _, hb0⟩ := (by
        rcases hg with rfl | rfl
        · exact timeWeightPlus_rapid_decay h 0
        · exact timeWeightMinus_rapid_decay h 0 : ∃ C > 0, ∀ t : ℝ, |t| ^ 0 * |g t| ≤ C)
      obtain ⟨C2, _, hb2⟩ := (by
        rcases hg with rfl | rfl
        · exact timeWeightPlus_rapid_decay h 2
        · exact timeWeightMinus_rapid_decay h 2 : ∃ C > 0, ∀ t : ℝ, |t| ^ 2 * |g t| ≤ C)
      refine (integrable_inv_one_add_sq.const_mul (C0 + C2 + 1)).mono
        (Complex.continuous_ofReal.comp hg_cont.continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u ↦ ?_)
      have hpos : 0 < 1 + u ^ 2 := by positivity
      rw [Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (mul_nonneg (by positivity) (by positivity)), le_mul_inv_iff₀ hpos]
      have h0 : |g u| ≤ C0 := by simpa using hb0 u
      have h2 : |u| ^ 2 * |g u| ≤ C2 := hb2 u
      rw [sq_abs] at h2
      linarith [show |g u| * (1 + u ^ 2) = |g u| + u ^ 2 * |g u| by ring]
    have hsc : Integrable (fun t : ℝ ↦ (g (t / T) : ℂ)) := by
      simpa [div_eq_mul_inv, mul_comm] using hadm_g.comp_mul_left' (inv_ne_zero hT_pos.ne')
    exact (hsc.mul_const (vonMangoldtSqDirichletSeries z)).integrableOn
  have hint_g2 : IntegrableOn (fun t : ℝ ↦ (g (t / T) : ℂ) *
      ((2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z * (t : ℂ) ^ (-z))) (Set.Ioi 0) := by
    have hm_g : IntegrableOn (fun v : ℝ ↦ (g v : ℂ) * (v : ℂ) ^ (1 - z - 1)) (Set.Ioi 0) := by
      obtain ⟨C₀, hC₀, hb₀⟩ := (by
        rcases hg with rfl | rfl
        · exact abs_timeWeightPlus_le_mul_sq h
        · exact abs_timeWeightMinus_le_mul_sq h : ∃ C > 0, ∀ t : ℝ, |g t| ≤ C * t ^ 2)
      obtain ⟨CN, hCN, hbN⟩ := (by
        rcases hg with rfl | rfl
        · exact timeWeightPlus_rapid_decay h 2
        · exact timeWeightMinus_rapid_decay h 2 : ∃ C > 0, ∀ t : ℝ, |t| ^ 2 * |g t| ≤ C)
      refine (integrable_inv_one_add_sq.const_mul (4 * (C₀ + CN) + 1)).integrableOn.mono'
        ((ContinuousOn.mul (Complex.continuous_ofReal.comp hg_cont.continuous).continuousOn
          (ContinuousOn.cpow_const continuous_ofReal.continuousOn fun v hv ↦
            Or.inl (by
              simp only [Complex.ofReal_re]
              exact Set.mem_Ioi.mp hv))).aestronglyMeasurable
              measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv_pos : 0 < v := Set.mem_Ioi.mp hv
      have hre_sub : (1 - z - 1).re = -(2 * eta) := by simp [hz_re]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hv_pos, hre_sub,
        le_mul_inv_iff₀ (by positivity)]
      rcases le_or_gt v 1 with hv1 | hv1
      · have hv_r : v ^ (-(2 * eta)) * v ^ (2 : ℝ) ≤ 2 := by
          rw [← Real.rpow_add hv_pos]
          have hexp : -(2 * eta) + 2 = 15 / 8 := by rw [eta_def]; norm_num
          rw [hexp]
          have := Real.rpow_le_one hv_pos.le hv1 (by norm_num : (0 : ℝ) ≤ 15 / 8)
          linarith
        calc |g v| * v ^ (-(2 * eta)) * (1 + v ^ 2)
            ≤ (C₀ * v ^ 2) * v ^ (-(2 * eta)) * (1 + 1) := by
              gcongr
              · exact hb₀ v
              · nlinarith
          _ = 2 * C₀ * (v ^ (-(2 * eta)) * v ^ (2 : ℝ)) := by
              rw [Real.rpow_two]; ring
          _ ≤ 2 * C₀ * 2 := by gcongr
          _ ≤ 4 * (C₀ + CN) + 1 := by nlinarith [hC₀, hCN]
      · have hv_r : v ^ (-(2 * eta)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hv1.le (by rw [eta_def]; norm_num)
        have h2v : |g v| * (1 + v ^ 2) ≤ 2 * CN := by
          have h0 := hbN v
          rw [abs_of_pos hv_pos] at h0
          have : |g v| ≤ CN := by
            have hv2 : 1 ≤ v ^ 2 := by nlinarith
            nlinarith [abs_nonneg (g v)]
          nlinarith [sq_abs v, show |g v| * (1 + v ^ 2) = |g v| + v ^ 2 * |g v| by ring]
        calc |g v| * v ^ (-(2 * eta)) * (1 + v ^ 2)
            ≤ |g v| * 1 * (1 + v ^ 2) := by gcongr
          _ = |g v| * (1 + v ^ 2) := by ring
          _ ≤ 2 * CN := h2v
          _ ≤ 4 * (C₀ + CN) + 1 := by linarith [hC₀, hCN]
    have hsc : IntegrableOn (fun t : ℝ ↦ (g (t / T) : ℂ) * (t : ℂ) ^ (-z)) (Set.Ioi 0) := by
      have hm_g_scale : IntegrableOn (fun v : ℝ ↦ (T : ℂ) ^ (-z) * ((g v : ℂ) * (v : ℂ) ^ (-z)))
          (Set.Ioi 0) :=
        (hm_g.congr_fun (fun v _ ↦ by
          rw [show (1 - z - 1 : ℂ) = -z by ring]) measurableSet_Ioi).const_mul ((T : ℂ) ^ (-z))
      have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
        (fun t : ℝ ↦ (g (t / T) : ℂ) * (t : ℂ) ^ (-z)) 0 hT_pos).mp
      rw [mul_zero] at hcomp
      refine hcomp ?_
      refine hm_g_scale.congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
      have hv_pos : 0 < v := Set.mem_Ioi.mp hv
      dsimp only
      rw [mul_div_cancel_left₀ v hT_pos.ne', Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hT_pos.le hv_pos.le]
      ring
    have hsc_mul : IntegrableOn
        (fun t : ℝ ↦ ((2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z) *
          ((g (t / T) : ℂ) * (t : ℂ) ^ (-z))) (Set.Ioi 0) :=
      hsc.const_mul _
    exact hsc_mul.congr_fun (fun t _ ↦ by ring) measurableSet_Ioi
  rw [MeasureTheory.integral_congr_ae (ae_restrict_mem measurableSet_Ioi |>.mono fun t _ ↦
      mul_add (g (t / T) : ℂ) (vonMangoldtSqDirichletSeries z)
        ((2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z * (t : ℂ) ^ (-z))),
    MeasureTheory.integral_add hint_g1 hint_g2]
  have he1 : (∫ t in Set.Ioi (0 : ℝ), (g (t / T) : ℂ) * vonMangoldtSqDirichletSeries z) =
      (T : ℂ) * weightMellinG g 1 * vonMangoldtSqDirichletSeries z := by
    rw [MeasureTheory.integral_mul_const, integral_Ioi_comp_mul_left _ hT_pos, Complex.real_smul]
    have hrew : (∫ v in Set.Ioi (0 : ℝ), (g ((T * v) / T) : ℂ)) = weightMellinG g 1 := by
      rw [weightMellinG_def, mellinTransform_def]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      rw [mul_div_cancel_left₀ v hT_pos.ne', sub_self, Complex.cpow_zero, mul_one]
    rw [hrew]
  have he2 : (∫ t in Set.Ioi (0 : ℝ), (g (t / T) : ℂ) *
        ((2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z * (t : ℂ) ^ (-z))) =
      (T : ℂ) * ((2 * (Real.pi : ℂ) / (T : ℂ)) ^ z * ratiosConstantFactor z *
        weightMellinG g (1 - z)) := by
    have hcongr : (fun t : ℝ ↦ (g (t / T) : ℂ) *
          ((2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z * (t : ℂ) ^ (-z))) =
        fun t : ℝ ↦ ((2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z) *
          ((g (t / T) : ℂ) * (t : ℂ) ^ (-z)) := by
      ext t; ring
    rw [hcongr, MeasureTheory.integral_const_mul, integral_Ioi_comp_mul_left _ hT_pos,
      Complex.real_smul]
    have hsub : ∫ v in Set.Ioi (0 : ℝ), (g ((T * v) / T) : ℂ) * ((T * v : ℝ) : ℂ) ^ (-z) =
        (T : ℂ) ^ (-z) * weightMellinG g (1 - z) := by
      rw [weightMellinG_def, mellinTransform_def, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
      have hv_pos : 0 < v := Set.mem_Ioi.mp hv
      rw [mul_div_cancel_left₀ v hT_pos.ne', Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hT_pos.le hv_pos.le]
      simp only [sub_sub_cancel_left]
      ring
    rw [hsub, show (2 * (Real.pi : ℂ) / (T : ℂ)) = (((2 * Real.pi : ℝ) : ℂ) / (T : ℂ)) by
        push_cast; rfl,
      cpow_div_of_pos (by positivity : 0 < 2 * Real.pi) hT_pos z]
    push_cast; ring
  rw [he1, he2]

private lemma log_two_add_two_pi_mul_pow_four {x : ℝ} (hx : 2 ≤ x) :
    (Real.log (2 + 2 * Real.pi * x)) ^ 4 ≤ 16384 * x ^ (1 / 2 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have h1 := Real.log_le_rpow_div (by positivity : 0 ≤ 2 + 2 * Real.pi * x)
    (by norm_num : (0 : ℝ) < 1 / 8)
  rw [div_eq_mul_inv, show ((1 / 8 : ℝ))⁻¹ = 8 by norm_num] at h1
  have hge1 : 1 ≤ 2 + 2 * Real.pi * x := by nlinarith [Real.pi_gt_three]
  have h2 := pow_le_pow_left₀ (Real.log_nonneg hge1) h1 4
  rw [mul_pow, ← Real.rpow_natCast ((2 + 2 * Real.pi * x) ^ (1 / 8 : ℝ)) 4,
    ← Real.rpow_mul (by positivity)] at h2
  norm_num at h2
  have hsum : 2 + 2 * Real.pi * x ≤ 9 * x := by
    have := Real.pi_lt_four
    nlinarith
  have h9x : (9 * x) ^ (1 / 2 : ℝ) ≤ 3 * x ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hx_pos.le]
    have hsqrt9 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      exact hsq
    rw [hsqrt9]
  have hx_half : (2 + 2 * Real.pi * x) ^ (1 / 2 : ℝ) ≤ 3 * x ^ (1 / 2 : ℝ) :=
    (Real.rpow_le_rpow (by positivity) hsum (by norm_num)).trans h9x
  have h4096 : (2 + 2 * Real.pi * x) ^ (1 / 2 : ℝ) * 4096 ≤ 12288 * x ^ (1 / 2 : ℝ) := by linarith
  have hnn : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx_pos.le _
  nlinarith

lemma moment_tail_scaled_bound {ν As_max C_W_tail C_tail x : ℝ}
    (hν_lo : 0 < ν) (hAs_max_nn : 0 ≤ As_max) (hC_W_tail : 0 < C_W_tail) (hx2 : 2 ≤ x)
    (hC_tail_eq : C_tail = 2 * (C_W_tail ^ 2 * 2 ^ As_max * 4 *
      (∫ y : ℝ, (1 + y ^ 2)⁻¹) ^ 2) + 1)
    (F : ℝ → ℝ → ℂ) (K₀ : ℝ) (hK₀ : 0 < K₀)
    (hG_int : Integrable (Function.uncurry
      (fun y₁ y₂ ↦ (1 / (((2 * Real.pi * x) * K₀ : ℝ) : ℂ)) * F y₁ y₂)))
    (hG_bd : ∀ y₁ y₂ : ℝ, ‖(1 / ((2 * Real.pi * x : ℝ) : ℂ)) * F y₁ y₂‖ ≤
      K₀ * (C_W_tail * (1 + |y₁|) ^ (-(As_max + (4 / ν + 4))) *
        (C_W_tail * (1 + |y₂|) ^ (-(As_max + (4 / ν + 4)))) *
        (x ^ (1 / 8 : ℝ) * ((1 + |y₁ + y₂|) ^ As_max)))) :
    ‖((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
      ((∫ y₁ : ℝ, ∫ y₂ : ℝ, F y₁ y₂) -
        (∫ y₁ in Set.Icc (-(x ^ (ν / 4))) (x ^ (ν / 4)),
          ∫ y₂ in Set.Icc (-(x ^ (ν / 4))) (x ^ (ν / 4)), F y₁ y₂))‖ ≤
      ((1 / (2 * Real.pi)) * K₀ * C_tail) * x ^ (1 / 8 : ℝ) := by
  let T : ℝ := 2 * Real.pi * x
  let K : ℝ := x ^ (ν / 4)
  let S_K : Set ℝ := Set.Icc (-K) K
  let M_tail : ℝ := 4 / ν + 4
  have hx_pos : 0 < x := by linarith
  have hx_ge1 : 1 ≤ x := by linarith
  have hT_pos : 0 < T := by positivity
  have hK_nn : 0 ≤ K := Real.rpow_nonneg hx_pos.le _
  have hKx_inv : (1 + K) ^ (-(M_tail - 2)) ≤ x ^ (-(1 : ℝ)) := by
    have hK_pow : x ≤ (1 + K) ^ (M_tail - 2) := by
      have hexp : (ν / 4) * (M_tail - 2) = 1 + ν / 2 := by
        dsimp only [M_tail]; field_simp [hν_lo.ne']; ring
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ (1 + ν / 2) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
        _ = (x ^ (ν / 4)) ^ (M_tail - 2) := by rw [← Real.rpow_mul hx_pos.le, hexp]
        _ ≤ (1 + K) ^ (M_tail - 2) := Real.rpow_le_rpow hK_nn (by linarith)
            (by dsimp only [M_tail]; linarith [show (0 : ℝ) < 4 / ν by positivity])
    rw [Real.rpow_neg (by linarith), Real.rpow_neg hx_pos.le, Real.rpow_one]
    exact inv_anti₀ hx_pos hK_pow
  have hK₀_ne : (K₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK₀.ne'
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT_pos.ne'
  let G : ℝ → ℝ → ℂ := fun y₁ y₂ ↦ (1 / ((T * K₀ : ℝ) : ℂ)) * F y₁ y₂
  have hG_bd' : ∀ y₁ y₂ : ℝ, ‖G y₁ y₂‖ ≤
      C_W_tail * (1 + |y₁|) ^ (-(As_max + M_tail)) *
        (C_W_tail * (1 + |y₂|) ^ (-(As_max + M_tail))) *
        (x ^ (1 / 8 : ℝ) * ((1 + |y₁ + y₂|) ^ As_max)) := by
    intro y₁ y₂; dsimp only [G]
    have heq : (1 / ((T * K₀ : ℝ) : ℂ)) * F y₁ y₂ =
        (1 / (K₀ : ℂ)) * ((1 / (T : ℂ)) * F y₁ y₂) := by
      push_cast; field_simp [hT_ne, hK₀_ne]
    rw [heq, norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hK₀.le,
      inv_mul_le_iff₀ hK₀]
    exact hG_bd y₁ y₂
  have htail := norm_dbl_tail_le hν_lo hAs_max_nn hC_W_tail hx2 G hG_int hG_bd'
  dsimp only at htail
  have hsplit : ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
      ((∫ y₁ : ℝ, ∫ y₂ : ℝ, F y₁ y₂) - (∫ y₁ in S_K, ∫ y₂ in S_K, F y₁ y₂)) =
      ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) * ((T * K₀ : ℝ) : ℂ) *
        ((∫ y₁ : ℝ, ∫ y₂ : ℝ, G y₁ y₂) - (∫ y₁ in S_K, ∫ y₂ in S_K, G y₁ y₂)) := by
    have hTK : ((T * K₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hT_pos hK₀).ne'
    have hF_eq : ∀ y₁ y₂ : ℝ, F y₁ y₂ = ((T * K₀ : ℝ) : ℂ) * G y₁ y₂ := fun y₁ y₂ ↦ by
      dsimp only [G]; field_simp [hTK]
    have hfull_eq : (∫ y₁ : ℝ, ∫ y₂ : ℝ, F y₁ y₂) =
        ((T * K₀ : ℝ) : ℂ) * ∫ y₁ : ℝ, ∫ y₂ : ℝ, G y₁ y₂ := by
      simp_rw [hF_eq, MeasureTheory.integral_const_mul]
    have hsub_eq : (∫ y₁ in S_K, ∫ y₂ in S_K, F y₁ y₂) =
        ((T * K₀ : ℝ) : ℂ) * ∫ y₁ in S_K, ∫ y₂ in S_K, G y₁ y₂ := by
      simp_rw [hF_eq, MeasureTheory.integral_const_mul]
    rw [hfull_eq, hsub_eq]; ring
  rw [hsplit, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hcoeff : (1 / (2 * Real.pi) ^ 2) * (T * K₀) = (1 / (2 * Real.pi)) * K₀ * x := by
    dsimp only [T]; field_simp [Real.pi_ne_zero]
  rw [hcoeff, hC_tail_eq]
  calc (1 / (2 * Real.pi)) * K₀ * x *
        ‖(∫ y₁ : ℝ, ∫ y₂ : ℝ, G y₁ y₂) - (∫ y₁ in S_K, ∫ y₂ in S_K, G y₁ y₂)‖
      ≤ (1 / (2 * Real.pi)) * K₀ * x *
          ((2 * (C_W_tail ^ 2 * 2 ^ As_max * 4 * (∫ y : ℝ, (1 + y ^ 2)⁻¹) ^ 2) + 1) *
            x ^ (1 / 8 : ℝ) * (1 + K) ^ (-(M_tail - 2))) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * K₀ * x *
          ((2 * (C_W_tail ^ 2 * 2 ^ As_max * 4 * (∫ y : ℝ, (1 + y ^ 2)⁻¹) ^ 2) + 1) *
            x ^ (1 / 8 : ℝ) * x ^ (-(1 : ℝ))) := by gcongr
    _ = ((1 / (2 * Real.pi)) * K₀ *
          (2 * (C_W_tail ^ 2 * 2 ^ As_max * 4 * (∫ y : ℝ, (1 + y ^ 2)⁻¹) ^ 2) + 1)) *
          (x * x ^ (-(1 : ℝ))) * x ^ (1 / 8 : ℝ) := by ring
    _ = _ := by rw [Real.rpow_neg hx_pos.le, Real.rpow_one, mul_inv_cancel₀ hx_pos.ne', mul_one]

lemma moment_trunc_err_bound {ϑ ν C_Q C_g4 C_tr : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hν_lo : 0 < ν) (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ} (hh : 1 ≤ h)
    {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W)
    {g : ℝ → ℝ} (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) {ε x : ℝ}
    (hε_lo : 0 < ε) (hx2 : 2 ≤ x)
    (hQ_bd : ∀ x : ℝ, 2 ≤ x → ∀ t : ℝ,
      ‖contourRemainderQ W x t‖ ≤ C_Q * x ^ eta * (Real.log (2 + |t|)) ^ 2)
    (hg4 : ∀ T : ℝ, 2 ≤ T →
      IntegrableOn (fun t : ℝ ↦ |g (t / T)| * (Real.log (2 + t)) ^ 4) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), |g (t / T)| * (Real.log (2 + t)) ^ 4 ≤
        C_g4 * T * (Real.log (2 + T)) ^ 4)
    (htr : ∀ x : ℝ, 2 ≤ x → ∀ K : ℝ, 0 ≤ K → ∀ t : ℝ,
      ‖contourRemainderQ W x t - contourRemainderQTrunc W x K t‖ ≤
        C_tr * x ^ eta * (Real.log (2 + |t|)) ^ 2 * (1 + K) ^ (-(8 / ν + 4)))
    (hC_Q : 0 < C_Q) (hC_g4 : 0 < C_g4) (hC_tr : 0 < C_tr) :
    let T : ℝ := 2 * Real.pi * x; let K : ℝ := x ^ (ν / 4)
    IntegrableOn (fun t : ℝ ↦ g (t / T) * ‖contourRemainderQ W x t‖ ^ 2) (Set.Ioi 0) ∧
    IntegrableOn (fun t : ℝ ↦ g (t / T) * ‖contourRemainderQTrunc W x K t‖ ^ 2) (Set.Ioi 0) ∧
    ‖((∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQ W x t‖ ^ 2 : ℝ) : ℂ) -
        ((∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQTrunc W x K t‖ ^ 2 : ℝ) : ℂ)‖ ≤
      (16384 * (2 * C_tr * C_Q + C_tr ^ 2 + 1) * C_g4 * 2 * Real.pi) * x ^ (ϑ + 1 / 8 + ε) := by
  intro T K
  let M : ℝ := 8 / ν + 4; let K_M : ℝ := 2 * C_tr * C_Q + C_tr ^ 2 + 1
  have hx_pos : 0 < x := by linarith
  have hx_ge1 : 1 ≤ x := by linarith
  have hT_ge2 : 2 ≤ T := by dsimp only [T]; nlinarith [Real.pi_gt_three]
  have hK_nn : 0 ≤ K := Real.rpow_nonneg hx_pos.le _
  have hK1 : (1 + K) ^ (-M) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    (by dsimp only [M]; linarith [div_pos (by norm_num : (0 : ℝ) < 8) hν_lo])
  have hx_eta : x ^ (2 * eta) = x ^ (1 / 8 : ℝ) := by rw [eta_def]; norm_num
  have hfac : x ^ eta * x ^ eta = x ^ (2 * eta) := by
    rw [← Real.rpow_add hx_pos]; congr 1; ring
  have hKx_M : (1 + K) ^ (-M) ≤ x ^ (-(2 : ℝ)) := by
    have hexp : (ν / 4) * M = 2 + ν := by dsimp only [M]; field_simp [hν_lo.ne']; ring
    have hK_pow : x ^ (2 : ℝ) ≤ (1 + K) ^ M := by
      calc x ^ (2 : ℝ) ≤ x ^ (2 + ν) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
        _ = (x ^ (ν / 4)) ^ M := by rw [← Real.rpow_mul hx_pos.le, hexp]
        _ ≤ (1 + K) ^ M := Real.rpow_le_rpow hK_nn (by linarith) (by dsimp only [M]; positivity)
    rw [Real.rpow_neg (by linarith), Real.rpow_neg hx_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos _) hK_pow
  have hg_cont : ContDiff ℝ (⊤ : ℕ∞) g := by
    rcases hg with rfl | rfl <;> [exact timeWeightPlus_contDiff h; exact timeWeightMinus_contDiff h]
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := by
    rcases hg with rfl | rfl <;> [exact timeWeightPlus_nonneg h; exact timeWeightMinus_nonneg h]
  have hQ_cont := continuous_contourRemainderQ hrat hh hW hx_pos
  have hQT_cont := continuous_contourRemainderQTrunc (K := K) hrat hh hW hx_pos
  have hint_bd : ∀ (f : ℝ → ℂ) (Cf : ℝ), Continuous f → (0 ≤ Cf) →
      (∀ t : ℝ, 0 < t → ‖f t‖ ≤ Cf * x ^ eta * (Real.log (2 + t)) ^ 2) →
      IntegrableOn (fun t : ℝ ↦ g (t / T) * ‖f t‖ ^ 2) (Set.Ioi 0) := fun f Cf hf hCf hbd ↦ by
    refine ((hg4 T hT_ge2).1.const_mul (Cf ^ 2 * x ^ (2 * eta))).mono'
      (((hg_cont.continuous.comp (by fun_prop)).mul (hf.norm.pow 2)).aestronglyMeasurable).restrict
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hlog_nn : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith [Set.mem_Ioi.mp ht])
    have hsq : ‖f t‖ ^ 2 ≤ Cf ^ 2 * x ^ (2 * eta) * (Real.log (2 + t)) ^ 4 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hbd t ht) 2
      have h2 : (x ^ eta) ^ 2 = x ^ (2 * eta) := by
        rw [← Real.rpow_natCast (x ^ eta) 2, ← Real.rpow_mul hx_pos.le]; congr 1; ring
      rw [mul_pow, mul_pow, h2] at h1; exact h1.trans_eq (by ring)
    rw [Real.norm_of_nonneg (mul_nonneg (hg_nn _) (sq_nonneg _))]
    calc g (t / T) * ‖f t‖ ^ 2
        = |g (t / T)| * ‖f t‖ ^ 2 := by rw [abs_of_nonneg (hg_nn _)]
      _ ≤ |g (t / T)| * (Cf ^ 2 * x ^ (2 * eta) * (Real.log (2 + t)) ^ 4) :=
          mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
      _ = (Cf ^ 2 * x ^ (2 * eta)) * (|g (t / T)| * (Real.log (2 + t)) ^ 4) := by ring
  have hQ_intOn := hint_bd (contourRemainderQ W x) C_Q hQ_cont hC_Q.le fun t ht ↦ by
    have h := hQ_bd x hx2 t; rwa [abs_of_pos ht] at h
  have hQT_intOn := hint_bd (contourRemainderQTrunc W x K) (C_Q + C_tr) hQT_cont (by positivity)
    fun t ht ↦ by
      have h1 := htr x hx2 K hK_nn t; have h2 := hQ_bd x hx2 t; rw [abs_of_pos ht] at h1 h2
      have hlog_nn : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
      have htr' : ‖contourRemainderQ W x t - contourRemainderQTrunc W x K t‖ ≤
          C_tr * x ^ eta * (Real.log (2 + t)) ^ 2 :=
        h1.trans (mul_le_of_le_one_right (by positivity) hK1)
      have htri : ‖contourRemainderQTrunc W x K t‖ ≤ ‖contourRemainderQ W x t‖ +
          ‖contourRemainderQ W x t - contourRemainderQTrunc W x K t‖ := by
        simpa [sub_sub_cancel] using norm_sub_le (contourRemainderQ W x t)
          (contourRemainderQ W x t - contourRemainderQTrunc W x K t)
      linarith
  refine ⟨hQ_intOn, hQT_intOn, ?_⟩
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    ← MeasureTheory.integral_sub hQ_intOn hQT_intOn]
  have hsub_pt : ∀ t ∈ Set.Ioi (0 : ℝ),
      |g (t / T) * ‖contourRemainderQ W x t‖ ^ 2 -
        g (t / T) * ‖contourRemainderQTrunc W x K t‖ ^ 2| ≤
      (K_M * x ^ (2 * eta) * (1 + K) ^ (-M)) * (|g (t / T)| * (Real.log (2 + t)) ^ 4) := by
    intro t ht
    have h_tr := htr x hx2 K hK_nn t; have h_Q := hQ_bd x hx2 t
    rw [abs_of_pos (Set.mem_Ioi.mp ht)] at h_tr h_Q
    have hlog_nn : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith [Set.mem_Ioi.mp ht])
    have hdiff_tri : ‖contourRemainderQ W x t‖ + ‖contourRemainderQTrunc W x K t‖ ≤
        2 * ‖contourRemainderQ W x t‖ +
          ‖contourRemainderQ W x t - contourRemainderQTrunc W x K t‖ := by
      have hsub := norm_sub_le (contourRemainderQ W x t)
        (contourRemainderQ W x t - contourRemainderQTrunc W x K t)
      simp only [sub_sub_cancel] at hsub; linarith
    have hsq_diff : |‖contourRemainderQ W x t‖ ^ 2 - ‖contourRemainderQTrunc W x K t‖ ^ 2| ≤
        ‖contourRemainderQ W x t - contourRemainderQTrunc W x K t‖ *
          (2 * ‖contourRemainderQ W x t‖ +
            ‖contourRemainderQ W x t - contourRemainderQTrunc W x K t‖) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul (abs_norm_sub_norm_le _ _) hdiff_tri (by positivity) (norm_nonneg _)
    have htr1 : ‖contourRemainderQ W x t - contourRemainderQTrunc W x K t‖ ≤
        C_tr * x ^ eta * (Real.log (2 + t)) ^ 2 :=
      h_tr.trans (mul_le_of_le_one_right (by positivity) hK1)
    have hsum_le : 2 * ‖contourRemainderQ W x t‖ +
          ‖contourRemainderQ W x t - contourRemainderQTrunc W x K t‖ ≤
        (2 * C_Q + C_tr) * x ^ eta * (Real.log (2 + t)) ^ 2 := by linarith
    rw [← mul_sub, abs_mul]
    calc |g (t / T)| * |‖contourRemainderQ W x t‖ ^ 2 - ‖contourRemainderQTrunc W x K t‖ ^ 2|
        ≤ |g (t / T)| * ((C_tr * x ^ eta * (Real.log (2 + t)) ^ 2 * (1 + K) ^ (-M)) *
            ((2 * C_Q + C_tr) * x ^ eta * (Real.log (2 + t)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hsq_diff.trans (mul_le_mul h_tr hsum_le
            (by positivity) (by positivity))) (abs_nonneg _)
      _ = (2 * C_tr * C_Q + C_tr ^ 2) * (x ^ eta * x ^ eta) * (1 + K) ^ (-M) *
            (|g (t / T)| * (Real.log (2 + t)) ^ 2 * (Real.log (2 + t)) ^ 2) := by ring
      _ ≤ (K_M * x ^ (2 * eta) * (1 + K) ^ (-M)) * (|g (t / T)| * (Real.log (2 + t)) ^ 4) := by
          rw [hfac]; have : 2 * C_tr * C_Q + C_tr ^ 2 ≤ K_M := by dsimp only [K_M]; linarith
          calc _ = (2 * C_tr * C_Q + C_tr ^ 2) * x ^ (2 * eta) * (1 + K) ^ (-M) *
                (|g (t / T)| * (Real.log (2 + t)) ^ 4) := by ring
            _ ≤ _ := by gcongr
  have hint_abs := (MeasureTheory.norm_integral_le_integral_norm _).trans
    (MeasureTheory.setIntegral_mono_on (hQ_intOn.sub hQT_intOn).norm
      ((hg4 T hT_ge2).1.const_mul (K_M * x ^ (2 * eta) * (1 + K) ^ (-M)))
      measurableSet_Ioi hsub_pt)
  rw [MeasureTheory.integral_const_mul] at hint_abs
  have hlogT4 : (Real.log (2 + T)) ^ 4 ≤ 16384 * x ^ (1 / 2 : ℝ) :=
    log_two_add_two_pi_mul_pow_four hx2
  have hT_pow : x ^ (1 / 2 : ℝ) * x ^ (2 * eta) * x ^ (-(2 : ℝ)) * T ≤
      (2 * Real.pi) * x ^ (ϑ + 1 / 8 + ε) := by
    have hprod : x ^ (1 / 2 : ℝ) * x ^ (2 * eta) * x ^ (-(2 : ℝ)) * x = x ^ (-(3 / 8 : ℝ)) := by
      rw [hx_eta]
      calc x ^ (1 / 2 : ℝ) * x ^ (1 / 8 : ℝ) * x ^ (-(2 : ℝ)) * x
          = x ^ (1 / 2 : ℝ) * x ^ (1 / 8 : ℝ) * x ^ (-(2 : ℝ)) * x ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = x ^ ((1 / 2 : ℝ) + 1 / 8 + -(2 : ℝ) + 1) := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        _ = x ^ (-(3 / 8 : ℝ)) := by congr 1; norm_num
    have hx_cmp : x ^ (-(3 / 8 : ℝ)) ≤ x ^ (ϑ + 1 / 8 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith [hϑ_lo, hε_lo])
    calc x ^ (1 / 2 : ℝ) * x ^ (2 * eta) * x ^ (-(2 : ℝ)) * T
        = (2 * Real.pi) * (x ^ (1 / 2 : ℝ) * x ^ (2 * eta) * x ^ (-(2 : ℝ)) * x) := by
          dsimp only [T]; ring
      _ ≤ (2 * Real.pi) * x ^ (ϑ + 1 / 8 + ε) := by rw [hprod]; gcongr
  calc ‖∫ t in Set.Ioi (0 : ℝ), _‖
      ≤ (K_M * x ^ (2 * eta) * (1 + K) ^ (-M)) *
          ∫ t in Set.Ioi (0 : ℝ), |g (t / T)| * (Real.log (2 + t)) ^ 4 := hint_abs
    _ ≤ (K_M * x ^ (2 * eta) * x ^ (-(2 : ℝ))) * (C_g4 * T * (16384 * x ^ (1 / 2 : ℝ))) := by
        refine mul_le_mul (by gcongr) ((hg4 T hT_ge2).2.trans (by gcongr))
          (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity)
          (by positivity)
    _ = 16384 * K_M * C_g4 * (x ^ (1 / 2 : ℝ) * x ^ (2 * eta) * x ^ (-(2 : ℝ)) * T) := by ring
    _ ≤ (16384 * K_M * C_g4 * 2 * Real.pi) * x ^ (ϑ + 1 / 8 + ε) := by
        calc _ ≤ 16384 * K_M * C_g4 * ((2 * Real.pi) * x ^ (ϑ + 1 / 8 + ε)) := by gcongr
          _ = _ := by ring

end Papers.arxiv_2610_32672
