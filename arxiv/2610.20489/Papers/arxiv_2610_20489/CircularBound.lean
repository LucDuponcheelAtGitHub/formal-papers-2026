module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Hernández, Joan Mateu, Laura Prat,
   "Uniform $L^2$-bounds for the $n$-th Calderón commutator on Lipschitz graphs",
   arXiv:2610.20489, https://arxiv.org/abs/2610.20489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20489.CalderonOperator

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Circular Contour $O(\log n)$ Estimate (Section 6)

This module formalizes the first contour estimate in Section 6 (lines 810–858) of Hernández,
Mateu, and Prat (`arXiv:2610.20489v3`): applying Corollary 9
(`opNorm_calderonOp_le_contourIntegral`) to the circle $\Gamma_{1 + 1/n} = \{|\lambda| = 1 + 1/n\}$
yields
$$
\|T_{A, n}\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R})} \le 2 e \, C_1 (1 + \log n).
$$
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_20489

/-- On the circle $\Gamma_{1 + 1/n}$ ($n \ge 1$), every point satisfies
$M(\lambda) \le 1$ (Section 6, lines 812–814). -/
theorem circleContour_one_add_inv_lipBound {n : ℕ} (hn : 1 ≤ n)
    {lam : ℂ} (hlam : lam ∈ (circleContour (1 + 1 / (n : ℝ))).carrier) :
    graphLipBound lam ≤ 1 := by
  rcases hlam with ⟨p, hp, t, _, rfl⟩
  simp only [circleContour_pieces, List.mem_singleton] at hp
  subst hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
  have hρ_gt : 1 < 1 + 1 / (n : ℝ) := by linarith [one_div_pos.mpr hn_pos]
  have hnorm : ‖((1 + 1 / (n : ℝ) : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ =
      1 + 1 / (n : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnot : ((1 + 1 / (n : ℝ) : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∉
      realUnitSegment := by
    rintro ⟨a, ha, ha_eq⟩
    have ha_norm : ‖(a : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ha
    rw [← ha_eq] at hnorm
    linarith
  have hω : visualAngle (((1 + 1 / (n : ℝ) : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) <
      Real.pi / 2 :=
    (visualAngle_lt_pi_div_two_iff hnot).mpr (by linarith)
  rw [graphLipBound_def]
  calc Real.tan (visualAngle (((1 + 1 / (n : ℝ) : ℝ) : ℂ) *
        Complex.exp ((t : ℂ) * Complex.I)) / 2)
      ≤ Real.tan (Real.pi / 4) :=
        (Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two
          (by linarith [visualAngle_nonneg (((1 + 1 / (n : ℝ) : ℝ) : ℂ) *
            Complex.exp ((t : ℂ) * Complex.I))])
          (by linarith [Real.pi_pos]) (by linarith)).le
    _ = 1 := Real.tan_pi_div_four

/-- Arclength integral bound on the circle $\Gamma_{1 + 1/n}$ (Section 6, lines 826–854):
$$\int_{\Gamma_{1 + 1/n}} \frac{|\lambda|^n}{d_\lambda}\,|d\lambda|
\le 4\pi e (1 + \log n).$$ -/
theorem circleContour_one_add_inv_arcIntegral_le {n : ℕ} (hn : 1 ≤ n) :
    contourArcIntegral (circleContour (1 + 1 / (n : ℝ)))
      (fun lam : ℂ ↦ ‖lam‖ ^ n / unitSegmentDist lam) ≤
      4 * Real.pi * Real.exp 1 * (1 + Real.log n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
  set ρ : ℝ := 1 + 1 / (n : ℝ)
  have hρ_gt : 1 < ρ := by simp only [ρ]; linarith [one_div_pos.mpr hn_pos]
  have hρ_le2 : ρ ≤ 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hdiv : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn1 hn_pos.le
    simp only [ρ]; linarith
  have hρ_pow : ρ ^ n ≤ Real.exp 1 := by
    calc ρ ^ n = (1 + 1 / (n : ℝ)) ^ n := rfl
      _ ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) n
      _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by congr 1; field_simp [hn_pos.ne']
  simp only [contourArcIntegral_def, circleContour_pieces, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  let g : ℝ → ℝ := fun t ↦ 1 / max (1 / (n : ℝ)) |Real.sin t|
  have hpt_le : ∀ t : ℝ,
      (‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ n /
        unitSegmentDist ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) *
        ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Complex.I‖ ≤
      (2 * Real.exp 1) * g t := by
    intro t
    let lam : ℂ := (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
    have hlam_norm : ‖lam‖ = ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsp : ‖lam * Complex.I‖ = ρ := by
      rw [norm_mul, hlam_norm, Complex.norm_I, mul_one]
    have hd1 : 1 / (n : ℝ) ≤ unitSegmentDist lam := by
      have := norm_sub_one_le_unitSegmentDist lam
      rw [hlam_norm] at this
      simp only [ρ] at this
      linarith
    have hd2 : |Real.sin t| ≤ unitSegmentDist lam := by
      have him : lam.im = ρ * Real.sin t := by
        simp [lam, Complex.mul_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
      have h1 := abs_im_le_unitSegmentDist lam
      rw [him, abs_mul, abs_of_pos (by positivity : 0 < ρ)] at h1
      calc |Real.sin t| = 1 * |Real.sin t| := (one_mul _).symm
        _ ≤ ρ * |Real.sin t| := mul_le_mul_of_nonneg_right hρ_gt.le (abs_nonneg _)
        _ ≤ unitSegmentDist lam := h1
    have hd_max : max (1 / (n : ℝ)) |Real.sin t| ≤ unitSegmentDist lam := max_le hd1 hd2
    have hmax_pos : 0 < max (1 / (n : ℝ)) |Real.sin t| :=
      lt_of_lt_of_le (one_div_pos.mpr hn_pos) (le_max_left _ _)
    have hdiv : ‖lam‖ ^ n / unitSegmentDist lam ≤ Real.exp 1 / max (1 / (n : ℝ)) |Real.sin t| := by
      rw [hlam_norm]
      exact div_le_div₀ (Real.exp_nonneg 1) hρ_pow hmax_pos hd_max
    rw [hsp]
    calc (‖lam‖ ^ n / unitSegmentDist lam) * ρ
        ≤ (Real.exp 1 / max (1 / (n : ℝ)) |Real.sin t|) * 2 :=
          mul_le_mul hdiv hρ_le2 (by positivity) (by positivity)
      _ = (2 * Real.exp 1) * g t := by simp only [g]; ring
  have hg_cont : Continuous g :=
    continuous_const.div
      (continuous_const.max (continuous_abs.comp Real.continuous_sin))
      fun t ↦ ne_of_gt (lt_of_lt_of_le (one_div_pos.mpr hn_pos) (le_max_left _ _))
  have hdist_cont : Continuous (fun t : ℝ ↦
      unitSegmentDist ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) :=
    (Metric.continuous_infDist_pt realUnitSegment).comp (by fun_prop)
  have hdist_pos : ∀ t : ℝ, 0 < unitSegmentDist ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
    intro t
    refine unitSegmentDist_pos ?_
    rintro ⟨a, ha, ha_eq⟩
    have hnorm : ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have ha_norm : ‖(a : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ha
    rw [← ha_eq] at hnorm
    linarith
  have hstep1 : (∫ t in (0 : ℝ)..(2 * Real.pi),
      (‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ n /
        unitSegmentDist ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) *
        ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Complex.I‖) ≤
      (2 * Real.exp 1) * ∫ t in (0 : ℝ)..(2 * Real.pi), g t := by
    rw [← intervalIntegral.integral_const_mul]
    have hlhs_cont : Continuous fun t : ℝ ↦
        (‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ n /
          unitSegmentDist ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) *
          ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Complex.I‖ :=
      (((by fun_prop : Continuous fun t : ℝ ↦
        ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ n).div hdist_cont
          fun t ↦ (hdist_pos t).ne').mul
        (by fun_prop : Continuous fun t : ℝ ↦
          ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Complex.I‖))
    refine intervalIntegral.integral_mono_on (by positivity)
      (hlhs_cont.intervalIntegrable _ _)
      ((continuous_const.mul hg_cont).intervalIntegrable _ _)
      fun t _ ↦ hpt_le t
  have hquarter : (∫ t in (0 : ℝ)..(2 * Real.pi), g t) =
      4 * ∫ t in (0 : ℝ)..(Real.pi / 2), g t := by
    have h1 : (∫ t in (0 : ℝ)..(2 * Real.pi), g t) =
        (∫ t in (0 : ℝ)..Real.pi, g t) + (∫ t in Real.pi..(2 * Real.pi), g t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    have h2 : (∫ t in Real.pi..(2 * Real.pi), g t) = ∫ t in (0 : ℝ)..Real.pi, g t := by
      have hsub := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi) g Real.pi
      have heq : (fun t : ℝ ↦ g (t + Real.pi)) = g := by
        ext t; simp [g, Real.sin_add_pi]
      rw [heq, zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hsub
      exact hsub.symm
    have h3 : (∫ t in (0 : ℝ)..Real.pi, g t) =
        (∫ t in (0 : ℝ)..(Real.pi / 2), g t) + (∫ t in (Real.pi / 2)..Real.pi, g t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    have h4 : (∫ t in (Real.pi / 2)..Real.pi, g t) = ∫ t in (0 : ℝ)..(Real.pi / 2), g t := by
      have hsub :=
        intervalIntegral.integral_comp_sub_left (a := Real.pi / 2) (b := Real.pi) g Real.pi
      have heq : (fun t : ℝ ↦ g (Real.pi - t)) = g := by
        ext t; simp [g, Real.sin_pi_sub]
      rw [heq, sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
      exact hsub
    linarith
  let a₀ : ℝ := Real.pi / (2 * (n : ℝ))
  have ha₀_pos : 0 < a₀ := by positivity
  have ha₀_le : a₀ ≤ Real.pi / 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [a₀]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have hint_split : (∫ t in (0 : ℝ)..(Real.pi / 2), g t) =
      (∫ t in (0 : ℝ)..a₀, g t) + (∫ t in a₀..(Real.pi / 2), g t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  have hint_left : (∫ t in (0 : ℝ)..a₀, g t) ≤ Real.pi / 2 := by
    have hle_n : ∀ t ∈ Set.Icc (0 : ℝ) a₀, g t ≤ (n : ℝ) := by
      intro t _
      have hmax_ge : 1 / (n : ℝ) ≤ max (1 / (n : ℝ)) |Real.sin t| := le_max_left _ _
      calc g t = 1 / max (1 / (n : ℝ)) |Real.sin t| := rfl
        _ ≤ 1 / (1 / (n : ℝ)) :=
            div_le_div_of_nonneg_left zero_le_one (one_div_pos.mpr hn_pos) hmax_ge
        _ = (n : ℝ) := one_div_one_div _
    calc (∫ t in (0 : ℝ)..a₀, g t)
        ≤ ∫ _ in (0 : ℝ)..a₀, (n : ℝ) :=
          intervalIntegral.integral_mono_on ha₀_pos.le (hg_cont.intervalIntegrable _ _)
            intervalIntegrable_const hle_n
      _ = a₀ * (n : ℝ) := by simp [smul_eq_mul]
      _ = Real.pi / 2 := by simp only [a₀]; field_simp [hn_pos.ne']
  have hint_right : (∫ t in a₀..(Real.pi / 2), g t) ≤ (Real.pi / 2) * Real.log n := by
    have hle_inv : ∀ t ∈ Set.Icc a₀ (Real.pi / 2), g t ≤ (Real.pi / 2) * t⁻¹ := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le ha₀_pos ht.1
      have hsin_nonneg : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_nonneg_of_le_pi ht_pos.le (by linarith [ht.2, Real.pi_pos])
      have hsin_ge : (2 / Real.pi) * t ≤ |Real.sin t| := by
        rw [abs_of_nonneg hsin_nonneg]
        exact Real.mul_le_sin ht_pos.le ht.2
      have hmax_ge : (2 / Real.pi) * t ≤ max (1 / (n : ℝ)) |Real.sin t| :=
        hsin_ge.trans (le_max_right _ _)
      calc g t = 1 / max (1 / (n : ℝ)) |Real.sin t| := rfl
        _ ≤ 1 / ((2 / Real.pi) * t) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) hmax_ge
        _ = (Real.pi / 2) * t⁻¹ := by field_simp [Real.pi_ne_zero, ht_pos.ne']
    have hint_inv_int :
        IntervalIntegrable (fun t : ℝ ↦ (Real.pi / 2) * t⁻¹) volume a₀ (Real.pi / 2) :=
      (intervalIntegral.intervalIntegrable_inv (fun t ht ↦ by
        rw [Set.uIcc_of_le ha₀_le] at ht
        exact ne_of_gt (lt_of_lt_of_le ha₀_pos ht.1))
        continuousOn_id).const_mul _
    calc (∫ t in a₀..(Real.pi / 2), g t)
        ≤ ∫ t in a₀..(Real.pi / 2), (Real.pi / 2) * t⁻¹ :=
          intervalIntegral.integral_mono_on ha₀_le (hg_cont.intervalIntegrable _ _)
            hint_inv_int hle_inv
      _ = (Real.pi / 2) * ∫ t in a₀..(Real.pi / 2), t⁻¹ :=
          intervalIntegral.integral_const_mul _ _
      _ = (Real.pi / 2) * Real.log ((Real.pi / 2) / a₀) := by
          rw [integral_inv_of_pos ha₀_pos (by positivity)]
      _ = (Real.pi / 2) * Real.log n := by
          congr 2
          simp only [a₀]
          field_simp [Real.pi_ne_zero, hn_pos.ne']
  calc (∫ t in (0 : ℝ)..(2 * Real.pi),
      (‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ n /
        unitSegmentDist ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) *
        ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Complex.I‖)
      ≤ (2 * Real.exp 1) * (4 * (Real.pi / 2 + (Real.pi / 2) * Real.log n)) := by
        nlinarith [Real.exp_pos 1]
    _ = 4 * Real.pi * Real.exp 1 * (1 + Real.log n) := by ring

/-- **Circular contour $O(\log n)$ estimate** (Section 6, line 857):
for every $1$-Lipschitz $A : \mathbb{R} \to \mathbb{R}$ and every $n \ge 1$,
$$\|T_{A, n}\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R})} \le 2 e \, C_1 (1 + \log n).$$ -/
theorem opNorm_calderonOp_le_log_bound {A : ℝ → ℝ} (hA : LipschitzWith 1 A)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖calderonOp A n‖ ≤ 2 * Real.exp 1 * cmmConstant 1 * (1 + Real.log n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
  have hcirc := circleContour_isPositivelyOrientedJordanEnclosingUnitSegment
    (ρ := 1 + 1 / (n : ℝ)) (by linarith [one_div_pos.mpr hn_pos])
  have hcor := opNorm_calderonOp_le_contourIntegral hA hcirc
    (fun _ hlam ↦ circleContour_one_add_inv_lipBound hn hlam) hn
  calc ‖calderonOp A n‖
      ≤ (cmmConstant 1 / (2 * Real.pi)) *
          contourArcIntegral (circleContour (1 + 1 / (n : ℝ)))
            (fun lam : ℂ ↦ ‖lam‖ ^ n / unitSegmentDist lam) := hcor
    _ ≤ (cmmConstant 1 / (2 * Real.pi)) * (4 * Real.pi * Real.exp 1 * (1 + Real.log n)) :=
        mul_le_mul_of_nonneg_left (circleContour_one_add_inv_arcIntegral_le hn)
          (div_nonneg (cmmConstant_nonneg 1) (by positivity))
    _ = 2 * Real.exp 1 * cmmConstant 1 * (1 + Real.log n) := by
        field_simp [Real.pi_ne_zero]
        ring

end Papers.arxiv_2610_20489
