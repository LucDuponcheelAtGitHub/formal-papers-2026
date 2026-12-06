module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2604_04162.GhostLaplace

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2604_04162.GhostEulerMascheroni

/-!
# Third Derivative at Zero and the Ghost Transition Theorem (`thm:ghost`)

This module completes the proof of Theorem `thm:ghost` (Section 6, L1049–1101) of
Fontinha–Buescu–Ramalho (`arXiv:2604.04162`):
- `iteratedDeriv_three_ghostKernel_zero`: $f^{(3)}(0) = \gamma / 2$, proved by substituting
  $w = -\zeta^2$ via an entire primitive on disks and taking the limit $L \to +\infty$ to reduce to
  `integral_one_sub_exp_neg_exp_Iic_sub_Ioi`,
- `iteratedDeriv_three_ghostKernel_zero_ne_zero`: $f^{(3)}(0) \neq 0$,
- `measure_ghostRightFn_ne_ghostLeftFn_pos`: $f_r - f_l$ is nonzero on a set of positive Lebesgue
  measure,
- `thm_ghost`: full existence theorem for the ghost transition (Theorem 6.4).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Revised_Laplace_ghosts.tex`:
  - Theorem 6.4 (L1049–1101): `iteratedDeriv_three_ghostKernel_zero`,
    `iteratedDeriv_three_ghostKernel_zero_ne_zero`, `measure_ghostRightFn_ne_ghostLeftFn_pos`,
    `thm_ghost`.
-/

public section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped Topology

private lemma norm_inv_two_pi_I : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]

private lemma ghostRawContourCCW_cubed_eq_tail (L : ℝ) (hL : 3 ≤ L) :
    ghostRawContourCCW 1 (fun ζ : ℂ ↦ ghostExp ζ * ζ ^ 3) =
      -(Complex.I / 2) * (∫ θ in (-Real.pi)..Real.pi,
        ((-L : ℂ) + (θ : ℂ) * Complex.I) *
          (Complex.exp (Complex.exp ((-L : ℂ) + (θ : ℂ) * Complex.I)) - 1)) +
        (Real.pi * Complex.I) *
          (((∫ u in (-L)..0, (1 - Real.exp (-Real.exp u)) : ℝ) : ℂ) -
            ((∫ u in Ioi (0 : ℝ), Real.exp (-Real.exp u) : ℝ) : ℂ)) := by
  let K : ℂ → ℂ := fun w ↦ w * Complex.exp (Complex.exp w)
  have hK_diff : Differentiable ℂ K :=
    differentiable_id.mul (Complex.differentiable_exp.comp Complex.differentiable_exp)
  let R : ℝ := L + 10
  obtain ⟨P, hP⟩ := (hK_diff.differentiableOn (s := Metric.ball 0 R)).isExactOn_ball
  let x₀ : ℝ := 1 - (Real.pi / 2) ^ 2
  have hx₀_lo : -3 < x₀ := by
    have hpi : Real.pi / 2 < 2 := by linarith [Real.pi_lt_four]
    have hsq : (Real.pi / 2) ^ 2 < 4 := by nlinarith [Real.pi_pos]
    dsimp [x₀]; linarith
  have hx₀_lt0 : x₀ < 0 := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hsq : (9 / 4 : ℝ) < (Real.pi / 2) ^ 2 := by nlinarith
    dsimp [x₀]; linarith
  have hLx₀ : -L ≤ x₀ := by linarith
  have hmem_ball : ∀ x y : ℝ, -L ≤ x → x ≤ 1 → |y| ≤ Real.pi →
      (x : ℂ) + (y : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) R := fun x y hx1 hx2 hy ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ |x| + |y| := by
      calc
        ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |x| + |y| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs]
    have h2 : |x| ≤ L := abs_le.2 ⟨hx1, by linarith⟩
    linarith [Real.pi_lt_four]
  have hbot_eq : 2 * ∫ σ in (-Real.pi / 2)..(Real.pi / 2),
      ghostExp (ghostBottomPoint 1 σ) * (ghostBottomPoint 1 σ) ^ 3 =
      P ((x₀ : ℂ) - (Real.pi : ℂ) * Complex.I) - P ((x₀ : ℂ) + (Real.pi : ℂ) * Complex.I) := by
    let ψ : ℝ → ℂ := fun σ ↦ -(ghostBottomPoint 1 σ) ^ 2
    have hderiv : ∀ σ ∈ uIcc (-Real.pi / 2) (Real.pi / 2),
        HasDerivAt (fun t : ℝ ↦ P (ψ t))
          (2 * (ghostExp (ghostBottomPoint 1 σ) * (ghostBottomPoint 1 σ) ^ 3)) σ := fun σ hσ ↦ by
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hσ
      have hψ_mem : ψ σ ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right]
        dsimp [ψ]
        rw [norm_neg, norm_pow]
        have hbn : ‖ghostBottomPoint 1 σ‖ ^ 2 = σ ^ 2 + 1 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [ghostBottomPoint_re, ghostBottomPoint_im]
          ring
        have hσ2 : σ ^ 2 ≤ (Real.pi / 2) ^ 2 := sq_le_sq.2 (by
          rw [abs_of_pos (half_pos Real.pi_pos)]
          exact abs_le.2 ⟨by linarith [hσ.1], hσ.2⟩)
        have hpi2 : (Real.pi / 2) ^ 2 < 4 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
        linarith
      have hψ_deriv : HasDerivAt ψ (-2 * ghostBottomPoint 1 σ) σ := by
        have hbot_fn : ghostBottomPoint 1 = fun t : ℝ ↦ (t : ℂ) + (1 : ℂ) * Complex.I :=
          funext (ghostBottomPoint_def 1)
        have hbot_d : HasDerivAt (ghostBottomPoint 1) 1 σ := by
          rw [hbot_fn]
          simpa using (Complex.ofRealCLM.hasDerivAt).add_const ((1 : ℂ) * Complex.I)
        convert (hbot_d.pow 2).neg using 1
        simp
      have hP_comp := (hP (ψ σ) hψ_mem).comp σ hψ_deriv
      refine hP_comp.congr_deriv ?_
      dsimp [K, ψ]
      rw [ghostExp_def]
      ring
    have hbot_cont : Continuous (fun σ : ℝ ↦
        2 * (ghostExp (ghostBottomPoint 1 σ) * (ghostBottomPoint 1 σ) ^ 3)) :=
      continuous_const.mul ((ghostExp_continuous.comp (continuous_ghostBottomPoint 1)).mul
        ((continuous_ghostBottomPoint 1).pow 3))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hbot_cont.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at hftc
    have hpt1 : ψ (Real.pi / 2) = (x₀ : ℂ) - (Real.pi : ℂ) * Complex.I := by
      dsimp [ψ, x₀]; rw [ghostBottomPoint_def]
      apply Complex.ext <;> simp [sq]
    have hpt2 : ψ (-Real.pi / 2) = (x₀ : ℂ) + (Real.pi : ℂ) * Complex.I := by
      dsimp [ψ, x₀]; rw [ghostBottomPoint_def]
      apply Complex.ext
      · simp [sq]; ring
      · simp [sq]
    rw [hpt1, hpt2] at hftc
    exact hftc
  have hvert_eq : -Complex.I * ∫ θ in (-Real.pi)..Real.pi, K ((-L : ℂ) + (θ : ℂ) * Complex.I) =
      P ((-L : ℂ) - (Real.pi : ℂ) * Complex.I) - P ((-L : ℂ) + (Real.pi : ℂ) * Complex.I) := by
    have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun y : ℝ ↦ P ((-L : ℂ) + (y : ℂ) * Complex.I))
          (Complex.I * K ((-L : ℂ) + (θ : ℂ) * Complex.I)) θ := fun θ hθ ↦ by
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hmem : (-L : ℂ) + (θ : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) R := by
        rw [← Complex.ofReal_neg]
        exact hmem_ball (-L) θ le_rfl (by linarith) (abs_le.2 hθ)
      have hlin : HasDerivAt (fun y : ℝ ↦ (-L : ℂ) + (y : ℂ) * Complex.I) Complex.I θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (-L : ℂ)
      exact ((hP _ hmem).comp θ hlin).congr_deriv (mul_comm _ _)
    have hc : Continuous (fun θ : ℝ ↦ Complex.I * K ((-L : ℂ) + (θ : ℂ) * Complex.I)) :=
      continuous_const.mul (hK_diff.continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at hftc
    have hpt1 : (-L : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I =
        (-L : ℂ) + (Real.pi : ℂ) * Complex.I := rfl
    have hpt2 : (-L : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I =
        (-L : ℂ) - (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [hpt1, hpt2] at hftc
    linear_combination -hftc
  have hhoriz : ∀ y : ℝ, |y| ≤ Real.pi →
      ∫ x in (-L)..x₀, K ((x : ℂ) + (y : ℂ) * Complex.I) =
        P ((x₀ : ℂ) + (y : ℂ) * Complex.I) - P ((-L : ℂ) + (y : ℂ) * Complex.I) := fun y hy ↦ by
    have hderiv : ∀ x ∈ uIcc (-L) x₀,
        HasDerivAt (fun u : ℝ ↦ P ((u : ℂ) + (y : ℂ) * Complex.I))
          (K ((x : ℂ) + (y : ℂ) * Complex.I)) x := fun x hx ↦ by
      rw [uIcc_of_le hLx₀] at hx
      have hmem : (x : ℂ) + (y : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) R :=
        hmem_ball x y hx.1 (hx.2.trans (by linarith)) hy
      have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) + (y : ℂ) * Complex.I) 1 x := by
        simpa using Complex.ofRealCLM.hasDerivAt.add_const ((y : ℂ) * Complex.I)
      exact ((hP _ hmem).comp x hlin).congr_deriv (mul_one _)
    have hc : Continuous (fun x : ℝ ↦ K ((x : ℂ) + (y : ℂ) * Complex.I)) :=
      hK_diff.continuous.comp (Complex.continuous_ofReal.add continuous_const)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable _ _)
    simpa [Complex.ofReal_neg] using hftc
  have hseg_bot_eq : ∫ x in (-L)..x₀, K ((x : ℂ) - (Real.pi : ℂ) * Complex.I) =
      P ((x₀ : ℂ) - (Real.pi : ℂ) * Complex.I) - P ((-L : ℂ) - (Real.pi : ℂ) * Complex.I) := by
    have h := hhoriz (-Real.pi) (by simp [abs_of_pos Real.pi_pos])
    simpa only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using h
  have hseg_top_eq := hhoriz Real.pi (by simp [abs_of_pos Real.pi_pos])
  have hK_diff_val : ∀ u : ℝ,
      K ((u : ℂ) - (Real.pi : ℂ) * Complex.I) - K ((u : ℂ) + (Real.pi : ℂ) * Complex.I) =
        -(2 * Real.pi * Complex.I) * (Real.exp (-Real.exp u) : ℂ) := fun u ↦ by
    have hm : Complex.exp ((u : ℂ) - (Real.pi : ℂ) * Complex.I) = -(Real.exp u : ℂ) := by
      rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
        mul_neg_one, Complex.ofReal_exp]
    have hp : Complex.exp ((u : ℂ) + (Real.pi : ℂ) * Complex.I) = -(Real.exp u : ℂ) := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, Complex.ofReal_exp]
    dsimp [K]
    rw [hm, hp, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    ring
  have hseg_diff :
      (∫ x in (-L)..x₀, K ((x : ℂ) - (Real.pi : ℂ) * Complex.I)) -
        (∫ x in (-L)..x₀, K ((x : ℂ) + (Real.pi : ℂ) * Complex.I)) =
        -(2 * Real.pi * Complex.I) * ((∫ u in (-L)..x₀, Real.exp (-Real.exp u) : ℝ) : ℂ) := by
    have hc1 : Continuous (fun x : ℝ ↦ K ((x : ℂ) - (Real.pi : ℂ) * Complex.I)) :=
      hK_diff.continuous.comp (Complex.continuous_ofReal.sub continuous_const)
    have hc2 : Continuous (fun x : ℝ ↦ K ((x : ℂ) + (Real.pi : ℂ) * Complex.I)) :=
      hK_diff.continuous.comp (Complex.continuous_ofReal.add continuous_const)
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    have hcongr : (∫ x in (-L)..x₀,
        (K ((x : ℂ) - (Real.pi : ℂ) * Complex.I) - K ((x : ℂ) + (Real.pi : ℂ) * Complex.I))) =
        -(2 * Real.pi * Complex.I) * ∫ u in (-L)..x₀, (Real.exp (-Real.exp u) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ hK_diff_val u
    rw [hcongr, intervalIntegral.integral_ofReal]
  let φ : ℝ → ℝ := fun τ ↦ τ ^ 2 - (Real.pi / (2 * τ)) ^ 2
  let φ' : ℝ → ℝ := fun τ ↦ 2 * τ + Real.pi ^ 2 / (2 * τ ^ 3)
  have hφ_lim : Tendsto φ atTop atTop := by
    have hsq : Tendsto (fun τ : ℝ ↦ τ ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hinv : Tendsto (fun τ : ℝ ↦ (Real.pi / (2 * τ)) ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun τ : ℝ ↦ Real.pi / (2 * τ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
      simpa using h0.pow 2
    have hadd := hsq.atTop_add hinv.neg
    simpa [φ, sub_eq_add_neg] using hadd
  have hφ_cont : ContinuousOn φ (Ici 1) := fun τ (hτ : 1 ≤ τ) ↦
    ((continuousAt_id.pow 2).sub
      ((continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (mul_ne_zero two_ne_zero (by dsimp; linarith))).pow 2)).continuousWithinAt
  have hφ1 : φ 1 = x₀ := by simp [φ, x₀]
  have hφ_Ici : φ '' Ici 1 = Ici x₀ := by
    apply Subset.antisymm
    · rintro _ ⟨τ, (hτ : 1 ≤ τ), rfl⟩
      have h1 : 1 ≤ τ ^ 2 := by nlinarith
      have h2 : (Real.pi / (2 * τ)) ^ 2 ≤ (Real.pi / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)) 2
      change x₀ ≤ φ τ
      dsimp [φ, x₀]; linarith
    · rw [← hφ1]
      exact intermediate_value_Ici hφ_cont hφ_lim
  have hx₀_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-Real.exp u)) (Ioi x₀) := by
    have hc : Continuous (fun u : ℝ ↦ Real.exp (-Real.exp u)) := by fun_prop
    have hIoc : IntegrableOn (fun u : ℝ ↦ Real.exp (-Real.exp u)) (Ioc x₀ 0) :=
      (hc.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [← Set.Ioc_union_Ioi_eq_Ioi hx₀_lt0.le]
    exact hIoc.union integrableOn_exp_neg_exp_Ioi
  have hR_pow_int : IntegrableOn (fun τ : ℝ ↦
      ghostRightDeriv τ * (ghostExp (ghostRightCurve τ) * (ghostRightCurve τ) ^ 3)) (Ioi 1) := by
    simpa only [mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero] using
      integrableOn_ghostBranch_pow_cexp zero_lt_one ghostRightCurve ghostRightDeriv
        (fun τ hτ ↦ (hasDerivAt_ghostRightCurve (zero_lt_one.trans_le hτ).ne').continuousAt)
        (fun τ hτ ↦ norm_ghostCurve_le zero_lt_one hτ (ghostRightCurve_re_abs_le zero_lt_one hτ)
          (ghostRightCurve_im τ))
        (fun _ _ _ hc hb ↦ integrableOn_ghostRight_of_exp_bound zero_lt_one hc hb) 3 0
  have hL_pow_int : IntegrableOn (fun τ : ℝ ↦
      ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) * (ghostLeftCurve τ) ^ 3)) (Ioi 1) := by
    simpa only [mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero] using
      integrableOn_ghostBranch_pow_cexp zero_lt_one ghostLeftCurve ghostLeftDeriv
        (fun τ hτ ↦ (hasDerivAt_ghostLeftCurve (zero_lt_one.trans_le hτ).ne').continuousAt)
        (fun τ hτ ↦ norm_ghostCurve_le zero_lt_one hτ (ghostLeftCurve_re_abs_le zero_lt_one hτ)
          (ghostLeftCurve_im τ))
        (fun _ _ _ hc hb ↦ integrableOn_ghostLeft_of_exp_bound zero_lt_one hc hb) 3 0
  have hray_id : ∀ τ : ℝ, 1 ≤ τ →
      2 * (ghostRightDeriv τ * (ghostExp (ghostRightCurve τ) * (ghostRightCurve τ) ^ 3) -
        ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) * (ghostLeftCurve τ) ^ 3)) =
      -(2 * Real.pi * Complex.I) * ((Real.exp (-Real.exp (φ τ)) * φ' τ : ℝ) : ℂ) := fun τ hτ ↦ by
    have hτ0 : τ ≠ 0 := (zero_lt_one.trans_le hτ).ne'
    have hgR : ghostExp (ghostRightCurve τ) = (Real.exp (-Real.exp (φ τ)) : ℂ) := by
      rw [ghostExp_def, cexp_neg_sq_ghostRightCurve hτ0]; dsimp [φ]; norm_cast
    have hgL : ghostExp (ghostLeftCurve τ) = (Real.exp (-Real.exp (φ τ)) : ℂ) := by
      rw [ghostExp_def, cexp_neg_sq_ghostLeftCurve hτ0]; dsimp [φ]; norm_cast
    rw [hgR, hgL]
    have halg : 2 * (ghostRightDeriv τ * (ghostRightCurve τ) ^ 3 -
        ghostLeftDeriv τ * (ghostLeftCurve τ) ^ 3) =
        -(2 * Real.pi * Complex.I) * (φ' τ : ℂ) := by
      rw [ghostRightDeriv_def, ghostLeftDeriv_def, ghostRightCurve_def, ghostLeftCurve_def]
      apply Complex.ext <;>
      · simp only [φ', Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat,
          pow_three]
        field_simp [hτ0]
        ring
    rw [Complex.ofReal_mul]
    linear_combination (Real.exp (-Real.exp (φ τ)) : ℂ) * halg
  have hint_r : IntegrableOn (fun τ : ℝ ↦ Real.exp (-Real.exp (φ τ)) * φ' τ) (Ioi 1) := by
    have hint_c : IntegrableOn (fun τ : ℝ ↦
        ((Real.exp (-Real.exp (φ τ)) * φ' τ : ℝ) : ℂ)) (Ioi 1) := by
      have hdiff_int : IntegrableOn (fun τ : ℝ ↦ (Complex.I / Real.pi) *
          (ghostRightDeriv τ * (ghostExp (ghostRightCurve τ) * (ghostRightCurve τ) ^ 3) -
            ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) * (ghostLeftCurve τ) ^ 3)))
          (Ioi 1) := (hR_pow_int.sub hL_pow_int).const_mul (Complex.I / Real.pi)
      refine hdiff_int.congr_fun (fun τ (hτ : 1 < τ) ↦ ?_) measurableSet_Ioi
      have h := hray_id τ hτ.le
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      calc
        (Complex.I / Real.pi) * (ghostRightDeriv τ * (ghostExp (ghostRightCurve τ) *
            (ghostRightCurve τ) ^ 3) -
          ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) * (ghostLeftCurve τ) ^ 3))
          = (Complex.I / (2 * Real.pi)) *
              (2 * (ghostRightDeriv τ * (ghostExp (ghostRightCurve τ) *
                (ghostRightCurve τ) ^ 3) -
              ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) * (ghostLeftCurve τ) ^ 3))) := by
            ring
        _ = (Complex.I / (2 * Real.pi)) *
              (-(2 * Real.pi * Complex.I) * ((Real.exp (-Real.exp (φ τ)) * φ' τ : ℝ) : ℂ)) := by
            rw [h]
        _ = ((Real.exp (-Real.exp (φ τ)) * φ' τ : ℝ) : ℂ) := by
            field_simp [hpi]
            linear_combination (-((Real.exp (-Real.exp (φ τ)) * φ' τ : ℝ) : ℂ)) * Complex.I_sq
    have hre : (fun τ ↦ Complex.reCLM ((Real.exp (-Real.exp (φ τ)) * φ' τ : ℝ) : ℂ)) =
        fun τ ↦ Real.exp (-Real.exp (φ τ)) * φ' τ := by
      ext τ; simp only [Complex.reCLM_apply, Complex.ofReal_re]
    rw [← hre]
    exact Complex.reCLM.integrable_comp hint_c
  have hcomp_real : ∫ τ in Ioi (1 : ℝ), Real.exp (-Real.exp (φ τ)) * φ' τ =
      ∫ u in Ioi x₀, Real.exp (-Real.exp u) := by
    rw [← hφ1]
    refine integral_comp_mul_deriv_Ioi (a := 1) (f := φ) (f' := φ')
      (g := fun u : ℝ ↦ Real.exp (-Real.exp u)) hφ_cont hφ_lim
      (fun τ (hτ : 1 < τ) ↦ by
        have hτ0 : τ ≠ 0 := (zero_lt_one.trans hτ).ne'
        have h1 := (hasDerivAt_id τ).pow 2
        have h2 : HasDerivAt (fun t : ℝ ↦ (Real.pi / (2 * t)) ^ 2)
            (-Real.pi ^ 2 / (2 * τ ^ 3)) τ := by
          have hm : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 τ := by
            simpa using (hasDerivAt_id τ).const_mul (2 : ℝ)
          have hd := (hasDerivAt_const τ Real.pi).fun_div hm (mul_ne_zero two_ne_zero hτ0)
          refine (hd.pow 2).congr_deriv ?_
          norm_num
          field_simp [hτ0]
        exact ((h1.fun_sub h2).congr_deriv (by
          dsimp [φ']; field_simp [hτ0]; ring)).hasDerivWithinAt)
      (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-Real.exp u)).continuousOn
      (hφ_Ici ▸ hx₀_int.congr_set_ae Ioi_ae_eq_Ici.symm)
      (hint_r.congr_set_ae Ioi_ae_eq_Ici.symm)
  have hray_eq : 2 * ((∫ τ in Ioi 1,
      ghostRightDeriv τ * (ghostExp (ghostRightCurve τ) * (ghostRightCurve τ) ^ 3)) -
      ∫ τ in Ioi 1, ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) * (ghostLeftCurve τ) ^ 3)) =
      -(2 * Real.pi * Complex.I) * ((∫ u in Ioi x₀, Real.exp (-Real.exp u) : ℝ) : ℂ) := by
    rw [← integral_sub hR_pow_int hL_pow_int, ← integral_const_mul]
    have hcongr : (∫ τ in Ioi (1 : ℝ), 2 * (ghostRightDeriv τ *
        (ghostExp (ghostRightCurve τ) * (ghostRightCurve τ) ^ 3) -
        ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) * (ghostLeftCurve τ) ^ 3))) =
        -(2 * Real.pi * Complex.I) *
          ∫ τ in Ioi (1 : ℝ), ((Real.exp (-Real.exp (φ τ)) * φ' τ : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 1 < τ) ↦ hray_id τ hτ.le
    have hre_c : (∫ τ in Ioi (1 : ℝ), ((Real.exp (-Real.exp (φ τ)) * φ' τ : ℝ) : ℂ)) =
        ((∫ τ in Ioi (1 : ℝ), Real.exp (-Real.exp (φ τ)) * φ' τ : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_r
    rw [hcongr, hre_c, hcomp_real]
  have hcombine_real : (∫ u in (-L)..x₀, Real.exp (-Real.exp u)) +
      (∫ u in Ioi x₀, Real.exp (-Real.exp u)) =
      L - (∫ u in (-L)..0, (1 - Real.exp (-Real.exp u))) +
        ∫ u in Ioi (0 : ℝ), Real.exp (-Real.exp u) := by
    have hc : Continuous (fun u : ℝ ↦ Real.exp (-Real.exp u)) := by fun_prop
    have hsplit1 : (∫ u in (-L)..0, Real.exp (-Real.exp u)) =
        (∫ u in (-L)..x₀, Real.exp (-Real.exp u)) + ∫ u in x₀..0, Real.exp (-Real.exp u) :=
      (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)).symm
    have hsplit2 : ∫ u in Ioi x₀, Real.exp (-Real.exp u) =
        (∫ u in x₀..0, Real.exp (-Real.exp u)) + ∫ u in Ioi (0 : ℝ), Real.exp (-Real.exp u) := by
      rw [intervalIntegral.integral_of_le hx₀_lt0.le, ← setIntegral_union
        Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hx₀_int.mono_set Ioc_subset_Ioi_self) integrableOn_exp_neg_exp_Ioi,
        Set.Ioc_union_Ioi_eq_Ioi hx₀_lt0.le]
    have hsplit3 : ∫ u in (-L)..0, Real.exp (-Real.exp u) =
        L - ∫ u in (-L)..0, (1 - Real.exp (-Real.exp u)) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith
  have hvert_split :
      ∫ θ in (-Real.pi)..Real.pi, K ((-L : ℂ) + (θ : ℂ) * Complex.I) =
        -(2 * Real.pi * L : ℂ) +
          ∫ θ in (-Real.pi)..Real.pi,
            ((-L : ℂ) + (θ : ℂ) * Complex.I) *
              (Complex.exp (Complex.exp ((-L : ℂ) + (θ : ℂ) * Complex.I)) - 1) := by
    have hc1 : Continuous (fun θ : ℝ ↦ (-L : ℂ) + (θ : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hc2 : Continuous (fun θ : ℝ ↦ ((-L : ℂ) + (θ : ℂ) * Complex.I) *
        (Complex.exp (Complex.exp ((-L : ℂ) + (θ : ℂ) * Complex.I)) - 1)) :=
      hc1.mul ((hc1.cexp.cexp).sub continuous_const)
    have hcongr : (fun θ : ℝ ↦ K ((-L : ℂ) + (θ : ℂ) * Complex.I)) =
        fun θ : ℝ ↦ ((-L : ℂ) + (θ : ℂ) * Complex.I) +
          ((-L : ℂ) + (θ : ℂ) * Complex.I) *
            (Complex.exp (Complex.exp ((-L : ℂ) + (θ : ℂ) * Complex.I)) - 1) := by
      ext θ; dsimp [K]; ring
    have hlin : ∫ θ in (-Real.pi)..Real.pi, ((-L : ℂ) + (θ : ℂ) * Complex.I) =
        -(2 * Real.pi * L : ℂ) := by
      have h1 : IntervalIntegrable (fun _ : ℝ ↦ (-L : ℂ)) volume (-Real.pi) Real.pi :=
        intervalIntegrable_const
      have h2 : IntervalIntegrable (fun θ : ℝ ↦ (θ : ℂ) * Complex.I) volume (-Real.pi) Real.pi :=
        (Complex.continuous_ofReal.mul continuous_const).intervalIntegrable _ _
      have hodd : ∫ θ in (-Real.pi)..Real.pi, (θ : ℂ) * Complex.I = 0 := by
        have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
          (f := fun θ : ℝ ↦ (θ : ℂ) * Complex.I)
        have hneg : (fun θ : ℝ ↦ ((-θ : ℝ) : ℂ) * Complex.I) =
            fun θ : ℝ ↦ -((θ : ℂ) * Complex.I) := by ext θ; push_cast; ring
        rw [hneg, intervalIntegral.integral_neg, neg_neg] at hcomp
        have h2int : (2 : ℂ) * ∫ θ in (-Real.pi)..Real.pi, (θ : ℂ) * Complex.I = 0 := by
          linear_combination -hcomp
        exact (mul_eq_zero.1 h2int).resolve_left (two_ne_zero' ℂ)
      rw [intervalIntegral.integral_add h1 h2, hodd, add_zero, intervalIntegral.integral_const,
        Complex.real_smul]
      push_cast; ring
    rw [hcongr, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _), hlin]
  have hcomb_real_c :
      ((∫ u in (-L)..x₀, Real.exp (-Real.exp u) : ℝ) : ℂ) +
        ((∫ u in Ioi x₀, Real.exp (-Real.exp u) : ℝ) : ℂ) =
        ((L - (∫ u in (-L)..0, (1 - Real.exp (-Real.exp u))) +
          ∫ u in Ioi (0 : ℝ), Real.exp (-Real.exp u) : ℝ) : ℂ) := by
    exact_mod_cast hcombine_real
  have h2raw : 2 * ghostRawContourCCW 1 (fun ζ : ℂ ↦ ghostExp ζ * ζ ^ 3) =
      -(Complex.I) * (∫ θ in (-Real.pi)..Real.pi,
        ((-L : ℂ) + (θ : ℂ) * Complex.I) *
          (Complex.exp (Complex.exp ((-L : ℂ) + (θ : ℂ) * Complex.I)) - 1)) +
        (2 * Real.pi * Complex.I) *
          (((∫ u in (-L)..0, (1 - Real.exp (-Real.exp u)) : ℝ) : ℂ) -
            ((∫ u in Ioi (0 : ℝ), Real.exp (-Real.exp u) : ℝ) : ℂ)) := by
    rw [ghostRawContourCCW_def]
    have hbot1 : (∫ σ in (-Real.pi / (2 * 1))..(Real.pi / (2 * 1)),
        ghostExp (ghostBottomPoint 1 σ) * (ghostBottomPoint 1 σ) ^ 3) =
        ∫ σ in (-Real.pi / 2)..(Real.pi / 2),
          ghostExp (ghostBottomPoint 1 σ) * (ghostBottomPoint 1 σ) ^ 3 := by
      simp only [mul_one]
    have hmain : 2 * (∫ σ in (-Real.pi / 2)..(Real.pi / 2),
        ghostExp (ghostBottomPoint 1 σ) * (ghostBottomPoint 1 σ) ^ 3) =
        -Complex.I * (∫ θ in (-Real.pi)..Real.pi, K ((-L : ℂ) + (θ : ℂ) * Complex.I)) +
          -(2 * Real.pi * Complex.I) * ((∫ u in (-L)..x₀, Real.exp (-Real.exp u) : ℝ) : ℂ) := by
      linear_combination hbot_eq - hvert_eq - hseg_bot_eq + hseg_top_eq + hseg_diff
    have htmp : 2 * ((∫ σ in (-Real.pi / (2 * 1))..(Real.pi / (2 * 1)),
        ghostExp (ghostBottomPoint 1 σ) * (ghostBottomPoint 1 σ) ^ 3) +
        (∫ τ in Ioi 1, ghostRightDeriv τ *
          (ghostExp (ghostRightCurve τ) * (ghostRightCurve τ) ^ 3)) -
        ∫ τ in Ioi 1, ghostLeftDeriv τ *
          (ghostExp (ghostLeftCurve τ) * (ghostLeftCurve τ) ^ 3)) =
        -Complex.I * (∫ θ in (-Real.pi)..Real.pi, K ((-L : ℂ) + (θ : ℂ) * Complex.I)) -
          (2 * Real.pi * Complex.I) *
            (((∫ u in (-L)..x₀, Real.exp (-Real.exp u) : ℝ) : ℂ) +
              ((∫ u in Ioi x₀, Real.exp (-Real.exp u) : ℝ) : ℂ)) := by
      rw [hbot1]
      linear_combination hmain + hray_eq
    rw [htmp, hvert_split, hcomb_real_c]
    push_cast
    ring
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  rw [h2raw]
  ring

/-- Third derivative at $0$ of `ghostKernel`: `f^(3)(0) = γ / 2` (`thm:ghost`, L1099–1100). -/
theorem iteratedDeriv_three_ghostKernel_zero :
    iteratedDeriv 3 ghostKernel 0 = ((Real.eulerMascheroniConstant : ℂ) / 2) := by
  have h3 : iteratedDeriv 3 ghostKernel 0 =
      (2 * Real.pi * Complex.I)⁻¹ *
        ghostRawContourCCW 1 (fun ζ : ℂ ↦ ghostExp ζ * ζ ^ 3) := by
    rw [iteratedDeriv_ghostKernel zero_lt_one 3 0, ghostContourIntegralCCW_def]
    congr 1
    simp only [ghostRawContourCCW_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  let err : ℕ → ℂ := fun n ↦
    -((2 * Real.pi * Complex.I)⁻¹ * (Complex.I / 2)) *
      ∫ θ in (-Real.pi)..Real.pi,
        ((-(n : ℝ) : ℂ) + (θ : ℂ) * Complex.I) *
          (Complex.exp (Complex.exp ((-(n : ℝ) : ℂ) + (θ : ℂ) * Complex.I)) - 1)
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hcoeff : ‖-((2 * Real.pi * Complex.I)⁻¹ * (Complex.I / 2))‖ = (4 * Real.pi)⁻¹ := by
      rw [norm_neg, norm_mul, norm_inv_two_pi_I, norm_div, Complex.norm_I, Complex.norm_ofNat]
      field_simp [Real.pi_ne_zero]
      norm_num
    have hmaj : Tendsto (fun n : ℕ ↦
        (4 * Real.pi)⁻¹ * ((2 * Real.pi) * (((n : ℝ) + Real.pi) * (2 * Real.exp (-(n : ℝ))))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
        ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one).comp
          tendsto_natCast_atTop_atTop).congr fun n ↦ by simp
      have h2 : Tendsto (fun n : ℕ ↦ Real.pi * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          tendsto_natCast_atTop_atTop).const_mul Real.pi
      have h12 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + Real.pi) * (2 * Real.exp (-(n : ℝ))))
          atTop (𝓝 0) := by
        have hsum := (h1.add h2).const_mul 2
        rw [add_zero, mul_zero] at hsum
        exact hsum.congr fun n ↦ by ring
      simpa using (h12.const_mul (2 * Real.pi)).const_mul (4 * Real.pi)⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 3] with n _
    dsimp [err]
    rw [norm_mul, hcoeff]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    have hc_norm : Continuous (fun θ : ℝ ↦
        ‖((-(n : ℝ) : ℂ) + (θ : ℂ) * Complex.I) *
          (Complex.exp (Complex.exp ((-(n : ℝ) : ℂ) + (θ : ℂ) * Complex.I)) - 1)‖) := by
      have hc : Continuous (fun θ : ℝ ↦ (-(n : ℝ) : ℂ) + (θ : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact (hc.mul ((hc.cexp.cexp).sub continuous_const)).norm
    calc
      ‖∫ θ in (-Real.pi)..Real.pi,
          ((-(n : ℝ) : ℂ) + (θ : ℂ) * Complex.I) *
            (Complex.exp (Complex.exp ((-(n : ℝ) : ℂ) + (θ : ℂ) * Complex.I)) - 1)‖
        ≤ ∫ θ in (-Real.pi)..Real.pi,
            ‖((-(n : ℝ) : ℂ) + (θ : ℂ) * Complex.I) *
              (Complex.exp (Complex.exp ((-(n : ℝ) : ℂ) + (θ : ℂ) * Complex.I)) - 1)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hpi_le
      _ ≤ ∫ _ in (-Real.pi)..Real.pi, ((n : ℝ) + Real.pi) * (2 * Real.exp (-(n : ℝ))) := by
          refine intervalIntegral.integral_mono_on hpi_le
            (hc_norm.continuousOn.mono (by rw [uIcc_of_le hpi_le])).intervalIntegrable
            intervalIntegrable_const fun θ hθ ↦ ?_
          rw [norm_mul]
          have h1 : ‖(-(n : ℝ) : ℂ) + (θ : ℂ) * Complex.I‖ ≤ (n : ℝ) + Real.pi := by
            calc
              ‖(-(n : ℝ) : ℂ) + (θ : ℂ) * Complex.I‖
                ≤ ‖(-(n : ℝ) : ℂ)‖ + ‖(θ : ℂ) * Complex.I‖ := norm_add_le _ _
              _ = (n : ℝ) + |θ| := by
                  rw [← Complex.ofReal_neg, Complex.norm_real, Real.norm_eq_abs, abs_neg,
                    abs_of_nonneg (Nat.cast_nonneg n), norm_mul, Complex.norm_real,
                    Complex.norm_I, mul_one, Real.norm_eq_abs]
              _ ≤ (n : ℝ) + Real.pi := by linarith [abs_le.2 hθ]
          have hnorm_exp : ‖Complex.exp ((-(n : ℝ) : ℂ) + (θ : ℂ) * Complex.I)‖ =
              Real.exp (-(n : ℝ)) := by
            rw [Complex.norm_exp]
            simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
          have h2 : ‖Complex.exp (Complex.exp ((-(n : ℝ) : ℂ) + (θ : ℂ) * Complex.I)) - 1‖ ≤
              2 * Real.exp (-(n : ℝ)) := by
            have hle1 : ‖Complex.exp ((-(n : ℝ) : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ 1 := by
              rw [hnorm_exp]
              exact Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg n))
            simpa only [hnorm_exp] using Complex.norm_exp_sub_one_le hle1
          exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (2 * Real.pi) * (((n : ℝ) + Real.pi) * (2 * Real.exp (-(n : ℝ)))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hIic_lim : Tendsto (fun n : ℕ ↦
      ((∫ u in (-(n : ℝ))..0, (1 - Real.exp (-Real.exp u)) : ℝ) : ℂ))
      atTop (𝓝 ((∫ u in Iic (0 : ℝ), (1 - Real.exp (-Real.exp u)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (intervalIntegral_tendsto_integral_Iic 0 integrableOn_one_sub_exp_neg_exp_Iic
        (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  have hrhs_lim : Tendsto (fun n : ℕ ↦ err n + (2 : ℂ)⁻¹ *
      (((∫ u in (-(n : ℝ))..0, (1 - Real.exp (-Real.exp u)) : ℝ) : ℂ) -
        ((∫ u in Ioi (0 : ℝ), Real.exp (-Real.exp u) : ℝ) : ℂ)))
      atTop (𝓝 ((2 : ℂ)⁻¹ *
        (((∫ u in Iic (0 : ℝ), (1 - Real.exp (-Real.exp u)) : ℝ) : ℂ) -
          ((∫ u in Ioi (0 : ℝ), Real.exp (-Real.exp u) : ℝ) : ℂ)))) := by
    have hmul := (hIic_lim.sub (tendsto_const_nhds
      (x := ((∫ u in Ioi (0 : ℝ), Real.exp (-Real.exp u) : ℝ) : ℂ)))).const_mul (2 : ℂ)⁻¹
    simpa using herr_lim.add hmul
  have hev_eq : (fun _ : ℕ ↦ iteratedDeriv 3 ghostKernel 0) =ᶠ[atTop]
      fun n : ℕ ↦ err n + (2 : ℂ)⁻¹ *
        (((∫ u in (-(n : ℝ))..0, (1 - Real.exp (-Real.exp u)) : ℝ) : ℂ) -
          ((∫ u in Ioi (0 : ℝ), Real.exp (-Real.exp u) : ℝ) : ℂ)) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have htail := ghostRawContourCCW_cubed_eq_tail (n : ℝ) (by exact_mod_cast hn)
    rw [h3, htail, mul_add]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hcoeff_eq : (2 * Real.pi * Complex.I)⁻¹ * (Real.pi * Complex.I) = (2 : ℂ)⁻¹ := by
      field_simp [hpi, Complex.I_ne_zero]
    rw [← mul_assoc (2 * Real.pi * Complex.I)⁻¹ (Real.pi * Complex.I), hcoeff_eq]
    dsimp [err]
    ring
  have heq_c : iteratedDeriv 3 ghostKernel 0 = (2 : ℂ)⁻¹ *
      (((∫ u in Iic (0 : ℝ), (1 - Real.exp (-Real.exp u)) : ℝ) : ℂ) -
        ((∫ u in Ioi (0 : ℝ), Real.exp (-Real.exp u) : ℝ) : ℂ)) :=
    tendsto_nhds_unique tendsto_const_nhds (hrhs_lim.congr' hev_eq.symm)
  rw [heq_c]
  have hreal_c :
      ((∫ u in Iic (0 : ℝ), (1 - Real.exp (-Real.exp u)) : ℝ) : ℂ) -
        ((∫ u in Ioi (0 : ℝ), Real.exp (-Real.exp u) : ℝ) : ℂ) =
        (Real.eulerMascheroniConstant : ℂ) := by
    exact_mod_cast integral_one_sub_exp_neg_exp_Iic_sub_Ioi
  rw [hreal_c]
  ring

/-- `iteratedDeriv 3 ghostKernel 0 ≠ 0`. -/
theorem iteratedDeriv_three_ghostKernel_zero_ne_zero :
    iteratedDeriv 3 ghostKernel 0 ≠ 0 := by
  rw [iteratedDeriv_three_ghostKernel_zero]
  have hpos : (0 : ℝ) < Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  exact div_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') (two_ne_zero' ℂ)

/-- The difference `ghostRightFn - ghostLeftFn` is nonzero on a set of positive Lebesgue measure
(`thm:ghost`, L1101). -/
theorem measure_ghostRightFn_ne_ghostLeftFn_pos :
    0 < volume {t : ℝ | ghostRightFn t ≠ ghostLeftFn t} := by
  have heq : {t : ℝ | ghostRightFn t ≠ ghostLeftFn t} = {t : ℝ | ghostKernel t ≠ 0} := by
    ext t
    simp only [Set.mem_ofPred_eq, ne_eq]
    rw [← sub_eq_zero, ghostRightFn_sub_ghostLeftFn]
  rw [heq]
  have hopen : IsOpen {t : ℝ | ghostKernel t ≠ 0} :=
    isOpen_ne_fun continuous_ghostKernel continuous_const
  have hne : {t : ℝ | ghostKernel t ≠ 0}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hzero : ghostKernel = 0 := by
      ext t
      by_contra ht
      have hmem : t ∈ ({t : ℝ | ghostKernel t ≠ 0} : Set ℝ) := ht
      rw [hempty] at hmem
      exact hmem
    have h3 : iteratedDeriv 3 ghostKernel 0 = 0 := by
      rw [hzero]
      simp
    exact iteratedDeriv_three_ghostKernel_zero_ne_zero h3
  exact hopen.measure_pos volume hne

/-- **Ghost Transition Theorem** (`thm:ghost`, L1049–1101): the entire function `ghostEntire`
defines an absolutely continuous ghost transition `(ghostLeftFn, ghostRightFn)` over $\mathbb{C}$
with separatrix $\mathrm{Re}\,s = 0$, together with the induced cumulative ghost transition,
everywhere difference `ghostRightFn t - ghostLeftFn t = ghostKernel t`, and real-analytic
smoothness of `ghostKernel`. -/
theorem thm_ghost :
    IsAbsContGhostTransition ghostEntire ghostLeftFn ghostRightFn ⊥ 0 ⊤ ∧
      IsGhostTransition ghostEntire (absContPrimitive ghostLeftFn)
        (absContPrimitive ghostRightFn) ⊥ 0 ⊤ ∧
      (∀ t : ℝ, ghostRightFn t - ghostLeftFn t = ghostKernel t) ∧
      ContDiff ℝ ⊤ ghostKernel := by
  have hAC : IsAbsContGhostTransition ghostEntire ghostLeftFn ghostRightFn ⊥ 0 ⊤ :=
    (isAbsContGhostTransition_iff _ _ _ _ _ _).2 ⟨differentiable_ghostEntire.differentiableOn,
      isAbsContLaplacePair_ghostEntire, measure_ghostRightFn_ne_ghostLeftFn_pos⟩
  exact ⟨hAC, hAC.toIsGhostTransition, ghostRightFn_sub_ghostLeftFn, contDiff_ghostKernel⟩

end Papers.arxiv_2604_04162
