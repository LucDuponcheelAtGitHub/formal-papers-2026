module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Job Feldbrugge, Christopher
   J. Howls, "Which Saddles Contribute? The South-East Rule for Multidimensional Integrals",
   arXiv:2606.28271 (v2), https://arxiv.org/abs/2606.28271. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28271.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Contour Deformation and Convergence Helpers for the Pearcey Integral

This helper module establishes the Cauchy contour deformation from $\mathbb{R}$ to the rotated
ray $e^{i\pi/8} \mathbb{R}$ for quartic exponential integrands, proves that the phase-rotated
($\theta \to 0^+$) and Gaussian-regularized ($\varepsilon \to 0^+$) Pearcey integrals agree for
all real parameters $y, z \in \mathbb{R}$ and $k \ge 0$, and proves $\theta \to 0^+$ convergence
to the $\theta = 0$ integral when $k > 0$ and $\mathrm{Im}(y) > 0$.
-/

public section

namespace Papers.arxiv_2606_28271

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

private noncomputable def quarticRayDir : ℂ :=
  Complex.exp (Complex.I * ((Real.pi / 8 : ℝ) : ℂ))

private noncomputable def pearceyPoly (y z w : ℂ) : ℂ :=
  w ^ 4 + y * w ^ 2 + z * w

private lemma pearceyPoly_differentiable (y z : ℂ) : Differentiable ℂ (pearceyPoly y z) := by
  unfold pearceyPoly; fun_prop

private lemma re_mul_ofReal (w : ℂ) (r : ℝ) : (w * (r : ℂ)).re = w.re * r := by
  rw [mul_comm, Complex.re_ofReal_mul]; ring

private lemma quarticRayDir_norm : ‖quarticRayDir‖ = 1 := by
  dsimp [quarticRayDir]
  rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]

private lemma quarticRayDir_pow_four : quarticRayDir ^ 4 = Complex.I := by
  dsimp only [quarticRayDir]
  rw [← Complex.exp_nat_mul]
  have harg : (4 : ℕ) * (Complex.I * ((Real.pi / 8 : ℝ) : ℂ)) =
      (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

private lemma quarticRayDir_sq_re : 0 < (quarticRayDir ^ 2).re := by
  dsimp only [quarticRayDir]
  rw [← Complex.exp_nat_mul]
  have harg : (2 : ℕ) * (Complex.I * ((Real.pi / 8 : ℝ) : ℂ)) =
      ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : ((Real.cos (Real.pi / 4) : ℂ) + (Real.sin (Real.pi / 4) : ℂ) * Complex.I).re =
      Real.cos (Real.pi / 4) := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  rw [hre]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma integrable_exp_quartic_abs {a b c : ℝ} (ha : a < 0) :
    Integrable fun u : ℝ ↦ Real.exp (a * u ^ 4 + b * u ^ 2 + c * |u|) := by
  let r : ℝ := -a
  have hr : 0 < r := neg_pos.mpr ha
  let M : ℝ := b + 1
  refine ((integrable_exp_neg_mul_sq (half_pos hr)).const_mul
    (Real.exp (r / 2 + M ^ 2 / r + c ^ 2 / 4))).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hc : c * |u| ≤ u ^ 2 + c ^ 2 / 4 := by
    nlinarith [sq_nonneg (|u| - c / 2), sq_abs u]
  have hM : M * u ^ 2 ≤ r / 2 * u ^ 4 + M ^ 2 / (2 * r) := by
    have h0 : 0 ≤ (r * u ^ 2 - M) ^ 2 / (2 * r) := by positivity
    have hid : r / 2 * u ^ 4 + M ^ 2 / (2 * r) - M * u ^ 2 =
        (r * u ^ 2 - M) ^ 2 / (2 * r) := by
      field_simp [hr.ne']; ring
    linarith
  have hsq : r / 2 * u ^ 2 ≤ r / 2 * u ^ 4 + r / 8 := by
    nlinarith [sq_nonneg (u ^ 2 - 1 / 2)]
  have h1 : M ^ 2 / (2 * r) ≤ M ^ 2 / r :=
    div_le_div_of_nonneg_left (sq_nonneg M) hr (by linarith)
  nlinarith

private lemma integrable_exp_quad_abs {a c : ℝ} (ha : a < 0) :
    Integrable fun u : ℝ ↦ Real.exp (a * u ^ 2 + c * |u|) := by
  let r : ℝ := -a
  have hr : 0 < r := neg_pos.mpr ha
  refine ((integrable_exp_neg_mul_sq (half_pos hr)).const_mul
    (Real.exp (c ^ 2 / (2 * r)))).mono' (by fun_prop) (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h0 : 0 ≤ (r * |u| - c) ^ 2 / (2 * r) := by positivity
  have hid : r / 2 * u ^ 2 + c ^ 2 / (2 * r) - c * |u| = (r * |u| - c) ^ 2 / (2 * r) := by
    rw [← sq_abs u]; field_simp [hr.ne']; ring
  linarith

private lemma integral_comp_exp_mul_exp (H : ℝ → ℂ) (hH : Continuous H) (a b : ℝ) :
    (∫ x in a..b, H (Real.exp x) * (Real.exp x : ℂ)) =
      ∫ u in (Real.exp a)..(Real.exp b), H u := by
  let G : ℝ → ℂ := fun u ↦ ∫ t in (0 : ℝ)..u, H t
  have hG : ∀ u : ℝ, HasDerivAt G (H u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable _ _)
      (hH.stronglyMeasurableAtFilter _ _) hH.continuousAt
  have hcomp : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ G (Real.exp x))
      ((Real.exp x) • H (Real.exp x)) x := fun x ↦
    (hG (Real.exp x)).scomp x (Real.hasDerivAt_exp x)
  have heq : (∫ x in a..b, (Real.exp x) • H (Real.exp x)) = G (Real.exp b) - G (Real.exp a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hcomp x)
      (Continuous.intervalIntegrable (by fun_prop) a b)
  rw [show (fun x : ℝ ↦ H (Real.exp x) * (Real.exp x : ℂ)) =
      (fun x : ℝ ↦ (Real.exp x) • H (Real.exp x)) from
    funext fun x ↦ by rw [Complex.real_smul, mul_comm]]
  rw [heq]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hG u)
    (hH.intervalIntegrable _ _)).symm

private lemma integral_eq_pi_div_eight_contour {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hF_real : Integrable (fun u : ℝ ↦ F (u : ℂ)))
    (hF_rot : Integrable (fun s : ℝ ↦ F (quarticRayDir * (s : ℂ))))
    (harc_pos : Tendsto (fun R : ℝ ↦ ∫ φ in (0 : ℝ)..(Real.pi / 8),
        F ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) atTop (nhds 0))
    (harc_neg : Tendsto (fun R : ℝ ↦ ∫ φ in (0 : ℝ)..(Real.pi / 8),
        F (-(R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) atTop (nhds 0)) :
    (∫ u : ℝ, F (u : ℂ)) = quarticRayDir * ∫ s : ℝ, F (quarticRayDir * (s : ℂ)) := by
  have halfLine : ∀ (σ : ℂ) (R : ℝ), 0 < R →
      (∫ u in (0 : ℝ)..R, F (σ * (u : ℂ))) -
        quarticRayDir * (∫ s in (0 : ℝ)..R, F (σ * (quarticRayDir * (s : ℂ)))) +
        Complex.I * (∫ φ in (0 : ℝ)..(Real.pi / 8),
          F (σ * ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
            ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) = 0 := by
    intro σ R hR
    let g : ℂ → ℂ := fun w ↦ F (σ * Complex.exp w) * Complex.exp w
    have hg : Differentiable ℂ g :=
      (hF.comp (differentiable_const σ |>.mul Complex.differentiable_exp)).mul
        Complex.differentiable_exp
    have hrect : ∀ δ : ℝ, 0 < δ →
        (∫ u in δ..R, F (σ * (u : ℂ))) -
          quarticRayDir * (∫ s in δ..R, F (σ * (quarticRayDir * (s : ℂ)))) +
          Complex.I * (∫ φ in (0 : ℝ)..(Real.pi / 8),
            F (σ * ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
              ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) -
          Complex.I * (∫ φ in (0 : ℝ)..(Real.pi / 8),
            F (σ * ((δ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
              ((δ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) = 0 := by
      intro δ hδ
      have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
        (Real.log δ : ℂ) ((Real.log R : ℂ) + (Real.pi / 8 : ℝ) * Complex.I)
        hg.differentiableOn
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        mul_one, add_zero, zero_add, Complex.ofReal_zero, zero_mul, smul_eq_mul] at hcg
      have hbot : (∫ x in (Real.log δ)..(Real.log R), g (x : ℂ)) =
          ∫ u in δ..R, F (σ * (u : ℂ)) := by
        have h1 : (fun x : ℝ ↦ g (x : ℂ)) =
            fun x : ℝ ↦ F (σ * ((Real.exp x : ℝ) : ℂ)) * (Real.exp x : ℂ) := by
          ext x; simp [g, Complex.ofReal_exp]
        rw [h1, integral_comp_exp_mul_exp (fun u ↦ F (σ * (u : ℂ)))
          (hF.continuous.comp (continuous_const.mul Complex.continuous_ofReal)),
          Real.exp_log hδ, Real.exp_log hR]
      have htop : (∫ x in (Real.log δ)..(Real.log R),
            g ((x : ℂ) + (Real.pi / 8 : ℝ) * Complex.I)) =
          quarticRayDir * ∫ s in δ..R, F (σ * (quarticRayDir * (s : ℂ))) := by
        have h1 : (fun x : ℝ ↦ g ((x : ℂ) + (Real.pi / 8 : ℝ) * Complex.I)) =
            fun x : ℝ ↦ quarticRayDir *
              (F (σ * (quarticRayDir * ((Real.exp x : ℝ) : ℂ))) * (Real.exp x : ℂ)) := by
          ext x
          have hexp : Complex.exp ((x : ℂ) + (Real.pi / 8 : ℝ) * Complex.I) =
              quarticRayDir * (Real.exp x : ℂ) := by
            rw [Complex.exp_add, Complex.ofReal_exp, quarticRayDir]
            ring_nf
          simp only [g, hexp]; ring
        rw [h1, intervalIntegral.integral_const_mul,
          integral_comp_exp_mul_exp (fun s ↦ F (σ * (quarticRayDir * (s : ℂ))))
            (hF.continuous.comp (continuous_const.mul
              (continuous_const.mul Complex.continuous_ofReal))),
          Real.exp_log hδ, Real.exp_log hR]
      have hright :
          (∫ φ in (0 : ℝ)..(Real.pi / 8), g ((Real.log R : ℂ) + (φ : ℂ) * Complex.I)) =
          ∫ φ in (0 : ℝ)..(Real.pi / 8),
            F (σ * ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
              ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by
        refine intervalIntegral.integral_congr fun φ _ ↦ ?_
        have hexp : Complex.exp ((Real.log R : ℂ) + (φ : ℂ) * Complex.I) =
            (R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR, mul_comm (φ : ℂ) Complex.I]
        simp only [g, hexp]
      have hleft :
          (∫ φ in (0 : ℝ)..(Real.pi / 8), g ((Real.log δ : ℂ) + (φ : ℂ) * Complex.I)) =
          ∫ φ in (0 : ℝ)..(Real.pi / 8),
            F (σ * ((δ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
              ((δ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by
        refine intervalIntegral.integral_congr fun φ _ ↦ ?_
        have hexp : Complex.exp ((Real.log δ : ℂ) + (φ : ℂ) * Complex.I) =
            (δ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hδ, mul_comm (φ : ℂ) Complex.I]
        simp only [g, hexp]
      rw [hbot, htop, hright, hleft] at hcg
      exact hcg
    have hcont_G1 : Continuous fun δ : ℝ ↦ ∫ u in (0 : ℝ)..δ, F (σ * (u : ℂ)) := by
      have hc : Continuous fun u : ℝ ↦ F (σ * (u : ℂ)) :=
        hF.continuous.comp (continuous_const.mul Complex.continuous_ofReal)
      exact continuous_iff_continuousAt.mpr fun u ↦
        (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
          (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).continuousAt
    have hcont_G2 :
        Continuous fun δ : ℝ ↦ ∫ s in (0 : ℝ)..δ, F (σ * (quarticRayDir * (s : ℂ))) := by
      have hc : Continuous fun s : ℝ ↦ F (σ * (quarticRayDir * (s : ℂ))) :=
        hF.continuous.comp (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))
      exact continuous_iff_continuousAt.mpr fun s ↦
        (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
          (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).continuousAt
    have hlim1 : Tendsto (fun δ : ℝ ↦ ∫ u in δ..R, F (σ * (u : ℂ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ u in (0 : ℝ)..R, F (σ * (u : ℂ)))) := by
      have hc : Continuous fun u : ℝ ↦ F (σ * (u : ℂ)) :=
        hF.continuous.comp (continuous_const.mul Complex.continuous_ofReal)
      have heq : (fun δ : ℝ ↦ ∫ u in δ..R, F (σ * (u : ℂ))) =
          fun δ ↦ (∫ u in (0 : ℝ)..R, F (σ * (u : ℂ))) -
            ∫ u in (0 : ℝ)..δ, F (σ * (u : ℂ)) := by
        ext δ
        exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _))
      rw [heq]
      have h0 : Tendsto (fun δ : ℝ ↦ (∫ u in (0 : ℝ)..R, F (σ * (u : ℂ))) -
            ∫ u in (0 : ℝ)..δ, F (σ * (u : ℂ)))
          (nhds 0) (nhds ((∫ u in (0 : ℝ)..R, F (σ * (u : ℂ))) -
            ∫ u in (0 : ℝ)..(0 : ℝ), F (σ * (u : ℂ)))) :=
        tendsto_const_nhds.sub hcont_G1.continuousAt.tendsto
      simp only [intervalIntegral.integral_same, sub_zero] at h0
      exact tendsto_nhdsWithin_of_tendsto_nhds h0
    have hlim2 : Tendsto (fun δ : ℝ ↦ ∫ s in δ..R, F (σ * (quarticRayDir * (s : ℂ))))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∫ s in (0 : ℝ)..R, F (σ * (quarticRayDir * (s : ℂ))))) := by
      have hc : Continuous fun s : ℝ ↦ F (σ * (quarticRayDir * (s : ℂ))) :=
        hF.continuous.comp (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))
      have heq : (fun δ : ℝ ↦ ∫ s in δ..R, F (σ * (quarticRayDir * (s : ℂ)))) =
          fun δ ↦ (∫ s in (0 : ℝ)..R, F (σ * (quarticRayDir * (s : ℂ)))) -
            ∫ s in (0 : ℝ)..δ, F (σ * (quarticRayDir * (s : ℂ))) := by
        ext δ
        exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _))
      rw [heq]
      have h0 : Tendsto (fun δ : ℝ ↦ (∫ s in (0 : ℝ)..R, F (σ * (quarticRayDir * (s : ℂ)))) -
            ∫ s in (0 : ℝ)..δ, F (σ * (quarticRayDir * (s : ℂ))))
          (nhds 0) (nhds ((∫ s in (0 : ℝ)..R, F (σ * (quarticRayDir * (s : ℂ)))) -
            ∫ s in (0 : ℝ)..(0 : ℝ), F (σ * (quarticRayDir * (s : ℂ))))) :=
        tendsto_const_nhds.sub hcont_G2.continuousAt.tendsto
      simp only [intervalIntegral.integral_same, sub_zero] at h0
      exact tendsto_nhdsWithin_of_tendsto_nhds h0
    have hlim_left : Tendsto (fun δ : ℝ ↦ Complex.I * ∫ φ in (0 : ℝ)..(Real.pi / 8),
        F (σ * ((δ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
          ((δ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hcont_norm : Continuous fun w : ℂ ↦ ‖F (σ * w)‖ :=
        continuous_norm.comp (hF.continuous.comp (continuous_const.mul continuous_id))
      obtain ⟨M, hM⟩ := isCompact_closedBall (0 : ℂ) 1 |>.exists_bound_of_continuousOn
        hcont_norm.continuousOn
      have hbound : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
          ‖Complex.I * ∫ φ in (0 : ℝ)..(Real.pi / 8),
            F (σ * ((δ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
              ((δ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ≤ (Real.pi / 8 * M) * δ := by
        intro δ ⟨hδ0, hδ1⟩
        rw [norm_mul, Complex.norm_I, one_mul]
        have hle : ∀ φ ∈ Set.uIoc (0 : ℝ) (Real.pi / 8),
            ‖F (σ * ((δ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
              ((δ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ≤ M * δ := by
          intro φ _
          have hwn : ‖(δ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ = δ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ0.le,
              mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
          have hmem : (δ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ∈ Metric.closedBall 0 1 := by
            rw [Metric.mem_closedBall, dist_zero_right, hwn]; exact hδ1.le
          have hFm : ‖F (σ * ((δ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))‖ ≤ M := by
            simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM _ hmem
          rw [norm_mul, hwn]
          exact mul_le_mul_of_nonneg_right hFm hδ0.le
        have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hle
        have hpi0 : (0 : ℝ) ≤ Real.pi / 8 := by positivity
        rw [sub_zero, abs_of_nonneg hpi0] at hint_le
        linarith [show M * δ * (Real.pi / 8) = Real.pi / 8 * M * δ by ring]
      have htend : Tendsto (fun δ : ℝ ↦ (Real.pi / 8 * M) * δ)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using tendsto_nhdsWithin_of_tendsto_nhds
          ((tendsto_const_nhds.mul tendsto_id) : Tendsto (fun δ : ℝ ↦ (Real.pi / 8 * M) * δ)
            (nhds 0) (nhds ((Real.pi / 8 * M) * 0)))
      exact squeeze_zero_norm' (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) hbound) htend
    have hlim_all : Tendsto (fun δ : ℝ ↦
        (∫ u in δ..R, F (σ * (u : ℂ))) -
          quarticRayDir * (∫ s in δ..R, F (σ * (quarticRayDir * (s : ℂ)))) +
          Complex.I * (∫ φ in (0 : ℝ)..(Real.pi / 8),
            F (σ * ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
              ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) -
          Complex.I * (∫ φ in (0 : ℝ)..(Real.pi / 8),
            F (σ * ((δ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
              ((δ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((∫ u in (0 : ℝ)..R, F (σ * (u : ℂ))) -
          quarticRayDir * (∫ s in (0 : ℝ)..R, F (σ * (quarticRayDir * (s : ℂ)))) +
          Complex.I * (∫ φ in (0 : ℝ)..(Real.pi / 8),
            F (σ * ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
              ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) - 0)) :=
      (((hlim1.sub (tendsto_const_nhds.mul hlim2)).add tendsto_const_nhds).sub hlim_left)
    have hzero : Tendsto (fun _ : ℝ ↦ (0 : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_const_nhds
    have hev : (fun δ : ℝ ↦
        (∫ u in δ..R, F (σ * (u : ℂ))) -
          quarticRayDir * (∫ s in δ..R, F (σ * (quarticRayDir * (s : ℂ)))) +
          Complex.I * (∫ φ in (0 : ℝ)..(Real.pi / 8),
            F (σ * ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
              ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) -
          Complex.I * (∫ φ in (0 : ℝ)..(Real.pi / 8),
            F (σ * ((δ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
              ((δ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun _ ↦ 0) :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ hrect δ hδ
    simpa only [sub_zero] using tendsto_nhds_unique (hlim_all.congr' hev) hzero
  have hsum : ∀ R : ℝ, 0 < R →
      (∫ u in (-R)..R, F (u : ℂ)) -
        quarticRayDir * (∫ s in (-R)..R, F (quarticRayDir * (s : ℂ))) +
        Complex.I * (∫ φ in (0 : ℝ)..(Real.pi / 8),
          F ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
            ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
        Complex.I * (∫ φ in (0 : ℝ)..(Real.pi / 8),
          F (-(R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
            ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) = 0 := by
    intro R hR
    have hpos := halfLine 1 R hR
    have hneg := halfLine (-1) R hR
    have hr1 : (∫ u in (0 : ℝ)..R, F ((1 : ℂ) * (u : ℂ))) +
        (∫ u in (0 : ℝ)..R, F ((-1 : ℂ) * (u : ℂ))) = ∫ u in (-R)..R, F (u : ℂ) := by
      have h1 : (∫ u in (0 : ℝ)..R, F ((1 : ℂ) * (u : ℂ))) = ∫ u in (0 : ℝ)..R, F (u : ℂ) := by
        simp
      have h2 : (∫ u in (0 : ℝ)..R, F ((-1 : ℂ) * (u : ℂ))) = ∫ u in (-R)..0, F (u : ℂ) := by
        have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) fun u ↦ F (u : ℂ)
        simpa [neg_zero] using this
      rw [h1, h2, add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals
        ((hF.continuous.comp Complex.continuous_ofReal).intervalIntegrable _ _)
        ((hF.continuous.comp Complex.continuous_ofReal).intervalIntegrable _ _)
    have hr2 : (∫ s in (0 : ℝ)..R, F ((1 : ℂ) * (quarticRayDir * (s : ℂ)))) +
        (∫ s in (0 : ℝ)..R, F ((-1 : ℂ) * (quarticRayDir * (s : ℂ)))) =
        ∫ s in (-R)..R, F (quarticRayDir * (s : ℂ)) := by
      have hc : Continuous fun s : ℝ ↦ F (quarticRayDir * (s : ℂ)) :=
        hF.continuous.comp (continuous_const.mul Complex.continuous_ofReal)
      have h1 : (∫ s in (0 : ℝ)..R, F ((1 : ℂ) * (quarticRayDir * (s : ℂ)))) =
          ∫ s in (0 : ℝ)..R, F (quarticRayDir * (s : ℂ)) := by simp
      have h2 : (∫ s in (0 : ℝ)..R, F ((-1 : ℂ) * (quarticRayDir * (s : ℂ)))) =
          ∫ s in (-R)..0, F (quarticRayDir * (s : ℂ)) := by
        have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R)
          fun s ↦ F (quarticRayDir * (s : ℂ))
        simpa [neg_zero, mul_neg] using this
      rw [h1, h2, add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    have harc : (∫ φ in (0 : ℝ)..(Real.pi / 8),
        F ((-1 : ℂ) * ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
          ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) =
        ∫ φ in (0 : ℝ)..(Real.pi / 8),
          F (-(R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
            ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      simp [neg_mul]
    simp only [one_mul] at hpos hr1 hr2
    rw [harc] at hneg
    linear_combination hpos + hneg - hr1 + quarticRayDir * hr2
  have hlim_real : Tendsto (fun R : ℝ ↦ ∫ u in (-R)..R, F (u : ℂ))
      atTop (nhds (∫ u : ℝ, F (u : ℂ))) :=
    intervalIntegral_tendsto_integral hF_real (tendsto_neg_atTop_atBot.comp tendsto_id) tendsto_id
  have hlim_rot : Tendsto (fun R : ℝ ↦ ∫ s in (-R)..R, F (quarticRayDir * (s : ℂ)))
      atTop (nhds (∫ s : ℝ, F (quarticRayDir * (s : ℂ)))) :=
    intervalIntegral_tendsto_integral hF_rot (tendsto_neg_atTop_atBot.comp tendsto_id) tendsto_id
  have hlim_sum : Tendsto (fun R : ℝ ↦
      (∫ u in (-R)..R, F (u : ℂ)) -
        quarticRayDir * (∫ s in (-R)..R, F (quarticRayDir * (s : ℂ))) +
        Complex.I * (∫ φ in (0 : ℝ)..(Real.pi / 8),
          F ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
            ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
        Complex.I * (∫ φ in (0 : ℝ)..(Real.pi / 8),
          F (-(R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
            ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))))
      atTop
      (nhds ((∫ u : ℝ, F (u : ℂ)) - quarticRayDir * (∫ s : ℝ, F (quarticRayDir * (s : ℂ))) +
        Complex.I * 0 + Complex.I * 0)) :=
    (((hlim_real.sub (tendsto_const_nhds.mul hlim_rot)).add
      (tendsto_const_nhds.mul harc_pos)).add (tendsto_const_nhds.mul harc_neg))
  have hev : (fun R : ℝ ↦
      (∫ u in (-R)..R, F (u : ℂ)) -
        quarticRayDir * (∫ s in (-R)..R, F (quarticRayDir * (s : ℂ))) +
        Complex.I * (∫ φ in (0 : ℝ)..(Real.pi / 8),
          F ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
            ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) +
        Complex.I * (∫ φ in (0 : ℝ)..(Real.pi / 8),
          F (-(R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
            ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))) =ᶠ[atTop] (fun _ ↦ 0) :=
    Filter.eventually_of_mem (Ioi_mem_atTop 0) fun R hR ↦ hsum R hR
  have hzero := tendsto_nhds_unique (hlim_sum.congr' hev)
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℂ)) atTop (nhds 0))
  simp only [mul_zero, add_zero] at hzero
  exact sub_eq_zero.mp hzero

private lemma arc_re_bound_sin (φ : ℝ) (hφ : φ ∈ Set.uIcc 0 (Real.pi / 8)) :
    0 ≤ Real.sin (2 * φ) ∧ Real.sin (2 * φ) ≤ Real.sin (4 * φ) := by
  have h0 : 0 ≤ φ := by
    rw [Set.uIcc_of_le (by positivity)] at hφ; exact hφ.1
  have h1 : φ ≤ Real.pi / 8 := by
    rw [Set.uIcc_of_le (by positivity)] at hφ; exact hφ.2
  have hsin2 : 0 ≤ Real.sin (2 * φ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos2 : (1 / 2 : ℝ) ≤ Real.cos (2 * φ) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have hsin4 : Real.sin (4 * φ) = 2 * Real.sin (2 * φ) * Real.cos (2 * φ) := by
    rw [show (4 : ℝ) * φ = 2 * (2 * φ) by ring, Real.sin_two_mul]
  refine ⟨hsin2, ?_⟩
  rw [hsin4]
  nlinarith

private lemma re_I_mul_exp_I_mul_pow (m : ℕ) (θ φ : ℝ) :
    (Complex.I * Complex.exp (Complex.I * (θ : ℂ)) *
      (Complex.exp (Complex.I * (φ : ℂ))) ^ m).re = -Real.sin (θ + m * φ) := by
  rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
  have harg : Complex.I * (θ : ℂ) + (m : ℕ) * (Complex.I * (φ : ℂ)) =
      ((θ + (m : ℝ) * φ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.I_mul_re,
    Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.I_im, Complex.ofReal_re,
    Complex.I_re]
  ring

private lemma pearcey_ray_exp_bound (y z : ℝ) {k : ℝ} (hk : 0 < k) {ε' : ℝ} (hε' : 0 ≤ ε')
    (s : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * pearceyPoly y z (quarticRayDir * (s : ℂ)) -
      (ε' : ℂ) * (quarticRayDir * (s : ℂ)) ^ 2)‖ ≤
      Real.exp (-k * s ^ 4 + (k * |y|) * s ^ 2 + (k * |z|) * |s|) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have h4 : (Complex.I * (k : ℂ) * (quarticRayDir * (s : ℂ)) ^ 4).re = -k * s ^ 4 := by
    rw [mul_pow, quarticRayDir_pow_four]
    calc (Complex.I * (k : ℂ) * (Complex.I * (s : ℂ) ^ 4)).re
        = (((-k * s ^ 4 : ℝ) : ℂ)).re := by
          congr 1; push_cast; linear_combination (k : ℂ) * (s : ℂ) ^ 4 * Complex.I_sq
      _ = -k * s ^ 4 := Complex.ofReal_re _
  have h2 : (Complex.I * (k : ℂ) * ((y : ℂ) * (quarticRayDir * (s : ℂ)) ^ 2)).re ≤
      (k * |y|) * s ^ 2 := by
    rw [mul_pow, ← Complex.ofReal_pow, show Complex.I * (k : ℂ) * ((y : ℂ) *
        (quarticRayDir ^ 2 * ((s ^ 2 : ℝ) : ℂ))) =
        (Complex.I * (k : ℂ) * (y : ℂ) * quarticRayDir ^ 2) * ((s ^ 2 : ℝ) : ℂ) by ring,
      re_mul_ofReal]
    refine mul_le_mul_of_nonneg_right ((Complex.re_le_norm _).trans (le_of_eq ?_)) (sq_nonneg s)
    simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hk.le, quarticRayDir_norm, one_pow, mul_one]
  have h1 : (Complex.I * (k : ℂ) * ((z : ℂ) * (quarticRayDir * (s : ℂ)))).re ≤
      (k * |z|) * |s| := by
    rw [show Complex.I * (k : ℂ) * ((z : ℂ) * (quarticRayDir * (s : ℂ))) =
        (Complex.I * (k : ℂ) * (z : ℂ) * quarticRayDir) * (s : ℂ) by ring,
      re_mul_ofReal]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul (le_trans (Complex.abs_re_le_norm _) (le_of_eq ?_)) le_rfl
      (abs_nonneg s) (by positivity)
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hk.le, quarticRayDir_norm, mul_one]
  have heps : 0 ≤ ((ε' : ℂ) * (quarticRayDir * (s : ℂ)) ^ 2).re := by
    rw [mul_pow, ← Complex.ofReal_pow, show (ε' : ℂ) * (quarticRayDir ^ 2 * ((s ^ 2 : ℝ) : ℂ)) =
        (((ε' * s ^ 2 : ℝ) : ℂ)) * quarticRayDir ^ 2 by push_cast; ring,
      Complex.re_ofReal_mul]
    exact mul_nonneg (mul_nonneg hε' (sq_nonneg s)) quarticRayDir_sq_re.le
  have hsplit : Complex.I * (k : ℂ) * pearceyPoly y z (quarticRayDir * (s : ℂ)) -
      (ε' : ℂ) * (quarticRayDir * (s : ℂ)) ^ 2 =
      Complex.I * (k : ℂ) * (quarticRayDir * (s : ℂ)) ^ 4 +
        Complex.I * (k : ℂ) * ((y : ℂ) * (quarticRayDir * (s : ℂ)) ^ 2) +
        Complex.I * (k : ℂ) * ((z : ℂ) * (quarticRayDir * (s : ℂ))) -
        (ε' : ℂ) * (quarticRayDir * (s : ℂ)) ^ 2 := by
    dsimp [pearceyPoly]; ring
  rw [hsplit, Complex.sub_re, Complex.add_re, Complex.add_re, h4]
  linarith

private lemma tendsto_pearcey_gaussian_ray (y z : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun ε : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin 1),
        Complex.exp (Complex.I * (k : ℂ) * (((x 0) ^ 4 + y * (x 0) ^ 2 + z * (x 0) : ℝ) : ℂ) -
          (ε : ℂ) * (‖x‖ : ℂ) ^ 2))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (quarticRayDir * ∫ s : ℝ,
        Complex.exp (Complex.I * (k : ℂ) *
          ((quarticRayDir * (s : ℂ)) ^ 4 + (y : ℂ) * (quarticRayDir * (s : ℂ)) ^ 2 +
            (z : ℂ) * (quarticRayDir * (s : ℂ)))))) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (MeasureTheory.measurePreserving_funUnique volume (Fin 1))
  have hP_diff := pearceyPoly_differentiable y z
  have heq_contour : ∀ ε : ℝ, 0 < ε →
      (∫ x : EuclideanSpace ℝ (Fin 1),
        Complex.exp (Complex.I * (k : ℂ) * (((x 0) ^ 4 + y * (x 0) ^ 2 + z * (x 0) : ℝ) : ℂ) -
          (ε : ℂ) * (‖x‖ : ℂ) ^ 2)) =
      quarticRayDir * ∫ s : ℝ,
        Complex.exp (Complex.I * (k : ℂ) * pearceyPoly y z (quarticRayDir * (s : ℂ)) -
          (ε : ℂ) * (quarticRayDir * (s : ℂ)) ^ 2) := by
    intro ε hε
    let F : ℂ → ℂ := fun w ↦
      Complex.exp (Complex.I * (k : ℂ) * pearceyPoly y z w - (ε : ℂ) * w ^ 2)
    have hF_diff : Differentiable ℂ F :=
      Complex.differentiable_exp.comp
        ((differentiable_const _ |>.mul hP_diff).sub
          (differentiable_const _ |>.mul (differentiable_id.pow 2)))
    have hF_real : Integrable (fun u : ℝ ↦ F (u : ℂ)) := by
      have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ F (u : ℂ)) volume :=
        (hF_diff.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      refine (integrable_exp_neg_mul_sq hε).mono' hmeas (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only [F, pearceyPoly]
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr (le_of_eq ?_)
      have him : Complex.I * (k : ℂ) *
          ((u : ℂ) ^ 4 + (y : ℂ) * (u : ℂ) ^ 2 + (z : ℂ) * (u : ℂ)) =
          (((k * (u ^ 4 + y * u ^ 2 + z * u) : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [Complex.sub_re, him]
      simp [Complex.mul_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    have hF_rot : Integrable (fun s : ℝ ↦ F (quarticRayDir * (s : ℂ))) := by
      have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ F (quarticRayDir * (s : ℂ))) volume :=
        (hF_diff.continuous.comp
          (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
      exact (integrable_exp_quartic_abs (b := k * |y|) (c := k * |z|)
        (neg_lt_zero.mpr hk)).mono' hmeas
        (Filter.Eventually.of_forall fun s ↦ pearcey_ray_exp_bound y z hk hε.le s)
    have harc : ∀ σ : ℝ, |σ| = 1 → Tendsto (fun R : ℝ ↦ ∫ φ in (0 : ℝ)..(Real.pi / 8),
        F ((σ : ℂ) * (R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) atTop (nhds 0) := by
      intro σ hσ
      have hbound : ∀ R : ℝ, max (Real.sqrt (|y| + 1)) 1 ≤ R →
          ‖∫ φ in (0 : ℝ)..(Real.pi / 8),
            F ((σ : ℂ) * (R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
              ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ≤
            (Real.pi / 8) * (R * Real.exp (-(ε / 2) * R ^ 2 + (k * |z|) * R)) := by
        intro R hR
        have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
        have hR_pos : 0 < R := by linarith
        have hRy : |y| ≤ R ^ 2 := by
          have : Real.sqrt (|y| + 1) ≤ R := (le_max_left _ _).trans hR
          have hsq := Real.sq_sqrt (by positivity : 0 ≤ |y| + 1)
          nlinarith [sq_nonneg (R - Real.sqrt (|y| + 1)), Real.sqrt_nonneg (|y| + 1)]
        have hle : ∀ φ ∈ Set.uIoc (0 : ℝ) (Real.pi / 8),
            ‖F ((σ : ℂ) * (R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
              ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ≤
              R * Real.exp (-(ε / 2) * R ^ 2 + (k * |z|) * R) := by
          intro φ hφ
          have hφ_mem : φ ∈ Set.uIcc (0 : ℝ) (Real.pi / 8) := Set.Ioc_subset_Icc_self hφ
          have hnorm_w : ‖(R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ = R := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
              mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
          rw [norm_mul, hnorm_w, mul_comm _ R]
          refine mul_le_mul_of_nonneg_left ?_ hR_pos.le
          change ‖Complex.exp _‖ ≤ _
          rw [Complex.norm_exp]
          refine Real.exp_le_exp.mpr ?_
          have hσ2_r : σ ^ 2 = 1 := by rw [← sq_abs σ, hσ, one_pow]
          have hσ2 : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2_r
          have hσ4 : (σ : ℂ) ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hσ2, one_pow]
          let eφ : ℂ := Complex.exp (Complex.I * (φ : ℂ))
          have heφ_norm : ‖eφ‖ = 1 := by
            dsimp [eφ]; rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
          have he4 : (Complex.I * (k : ℂ) * ((σ : ℂ) * (R : ℂ) * eφ) ^ 4).re =
              -k * R ^ 4 * Real.sin (4 * φ) := by
            rw [mul_pow, mul_pow, hσ4, one_mul, ← Complex.ofReal_pow,
              show Complex.I * (k : ℂ) * (((R ^ 4 : ℝ) : ℂ) * eφ ^ 4) =
                (((k * R ^ 4 : ℝ) : ℂ)) *
                  (Complex.I * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) * eφ ^ 4) by
                simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; push_cast
                ring,
              Complex.re_ofReal_mul, re_I_mul_exp_I_mul_pow]
            norm_num
          have he2 : (Complex.I * (k : ℂ) * ((y : ℂ) * ((σ : ℂ) * (R : ℂ) * eφ) ^ 2)).re =
              -k * y * R ^ 2 * Real.sin (2 * φ) := by
            rw [mul_pow, mul_pow, hσ2, one_mul, ← Complex.ofReal_pow,
              show Complex.I * (k : ℂ) * ((y : ℂ) * (((R ^ 2 : ℝ) : ℂ) * eφ ^ 2)) =
                (((k * y * R ^ 2 : ℝ) : ℂ)) *
                  (Complex.I * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) * eφ ^ 2) by
                simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; push_cast
                ring,
              Complex.re_ofReal_mul, re_I_mul_exp_I_mul_pow]
            norm_num
          have he1 : (Complex.I * (k : ℂ) * ((z : ℂ) * ((σ : ℂ) * (R : ℂ) * eφ))).re ≤
              (k * |z|) * R := by
            refine (Complex.re_le_norm _).trans (le_of_eq ?_)
            simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg hk.le, abs_of_nonneg hR_pos.le, hσ, heφ_norm, mul_one]
            ring
          have heps : ((ε : ℂ) * ((σ : ℂ) * (R : ℂ) * eφ) ^ 2).re =
              ε * R ^ 2 * Real.cos (2 * φ) := by
            rw [mul_pow, mul_pow, hσ2, one_mul, ← Complex.ofReal_pow,
              show (ε : ℂ) * (((R ^ 2 : ℝ) : ℂ) * eφ ^ 2) =
                (((ε * R ^ 2 : ℝ) : ℂ)) * eφ ^ 2 by push_cast; ring,
              Complex.re_ofReal_mul]
            dsimp [eφ]
            rw [← Complex.exp_nat_mul, show (2 : ℕ) * (Complex.I * (φ : ℂ)) =
                ((2 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
              ← Complex.ofReal_cos, ← Complex.ofReal_sin]
            simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
          have hsin := arc_re_bound_sin φ hφ_mem
          have hcos : (1 / 2 : ℝ) ≤ Real.cos (2 * φ) := by
            rw [Set.uIcc_of_le (by positivity)] at hφ_mem
            rw [← Real.cos_pi_div_three]
            exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hφ_mem.1])
              (by linarith [hφ_mem.2, Real.pi_pos]) (by linarith [hφ_mem.2, Real.pi_pos])
          have h42 : -k * R ^ 4 * Real.sin (4 * φ) + -k * y * R ^ 2 * Real.sin (2 * φ) ≤ 0 := by
            have h1 : k * R ^ 2 * |y| ≤ k * R ^ 4 := by
              have := mul_le_mul_of_nonneg_left hRy (by positivity : 0 ≤ k * R ^ 2)
              nlinarith
            have h2 : -k * y * R ^ 2 ≤ k * R ^ 2 * |y| := by
              have := neg_le_abs y
              nlinarith [show 0 ≤ k * R ^ 2 by positivity]
            have h3 : -k * R ^ 4 * Real.sin (4 * φ) ≤ -k * R ^ 4 * Real.sin (2 * φ) := by
              have := mul_le_mul_of_nonneg_left hsin.2 (by positivity : 0 ≤ k * R ^ 4)
              linarith
            have h4 : (-k * R ^ 4 + -k * y * R ^ 2) * Real.sin (2 * φ) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) hsin.1
            linarith
          have heps_le : -(ε * R ^ 2 * Real.cos (2 * φ)) ≤ -(ε / 2) * R ^ 2 := by
            have := mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ ε * R ^ 2)
            linarith
          have hsplit : Complex.I * (k : ℂ) * pearceyPoly y z ((σ : ℂ) * (R : ℂ) * eφ) -
              (ε : ℂ) * ((σ : ℂ) * (R : ℂ) * eφ) ^ 2 =
              Complex.I * (k : ℂ) * ((σ : ℂ) * (R : ℂ) * eφ) ^ 4 +
                Complex.I * (k : ℂ) * ((y : ℂ) * ((σ : ℂ) * (R : ℂ) * eφ) ^ 2) +
                Complex.I * (k : ℂ) * ((z : ℂ) * ((σ : ℂ) * (R : ℂ) * eφ)) -
                (ε : ℂ) * ((σ : ℂ) * (R : ℂ) * eφ) ^ 2 := by
            dsimp [pearceyPoly]; ring
          rw [hsplit, Complex.sub_re, Complex.add_re, Complex.add_re, he4, he2, heps]
          linarith
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
        rw [sub_zero, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 8)] at hint
        linarith [show R * Real.exp (-(ε / 2) * R ^ 2 + k * |z| * R) * (Real.pi / 8) =
          Real.pi / 8 * (R * Real.exp (-(ε / 2) * R ^ 2 + k * |z| * R)) by ring]
      have hdecay : Tendsto (fun R : ℝ ↦
          (Real.pi / 8) * (R * Real.exp (-(ε / 2) * R ^ 2 + (k * |z|) * R)))
          atTop (nhds 0) := by
        have hlin : Tendsto (fun R : ℝ ↦ R * Real.exp (-(ε / 2) * R ^ 2 + (k * |z|) * R))
            atTop (nhds 0) := by
          have hpow : Tendsto (fun R : ℝ ↦ R * Real.exp (-((ε / 4) * R ^ 2))) atTop (nhds 0) := by
            have hsq : Tendsto (fun R : ℝ ↦ R * Real.exp (-(ε / 4) * R)) atTop (nhds 0) := by
              simpa [Real.rpow_one, neg_mul] using
                (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (ε / 4)
                  (by positivity : 0 < ε / 4))
            have hle : ∀ᶠ R in atTop, ‖R * Real.exp (-((ε / 4) * R ^ 2))‖ ≤
                R * Real.exp (-(ε / 4) * R) :=
              Filter.eventually_of_mem (Ici_mem_atTop 1) fun R hR ↦ by
                have hR1 : 1 ≤ R := hR
                have hR0 : 0 ≤ R := by linarith
                rw [Real.norm_of_nonneg (mul_nonneg hR0 (Real.exp_nonneg _))]
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hR0
                nlinarith [show 0 ≤ (ε / 4) * R * (R - 1) by positivity]
            exact squeeze_zero_norm' hle hsq
          have hdom : ∀ᶠ R in atTop,
              ‖R * Real.exp (-(ε / 2) * R ^ 2 + (k * |z|) * R)‖ ≤
                Real.exp ((k * |z|) ^ 2 / ε) * (R * Real.exp (-((ε / 4) * R ^ 2))) :=
            Filter.eventually_of_mem (Ici_mem_atTop 0) fun R hR ↦ by
              have hR0 : 0 ≤ R := hR
              rw [Real.norm_of_nonneg (mul_nonneg hR0 (Real.exp_nonneg _)),
                show Real.exp ((k * |z|) ^ 2 / ε) * (R * Real.exp (-((ε / 4) * R ^ 2))) =
                  R * Real.exp ((k * |z|) ^ 2 / ε - (ε / 4) * R ^ 2) by
                  rw [sub_eq_add_neg, Real.exp_add]; ring]
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hR0
              have h0 : 0 ≤ (ε * R / 2 - k * |z|) ^ 2 / ε := by positivity
              have hid : (k * |z|) ^ 2 / ε - (ε / 4) * R ^ 2 - (-(ε / 2) * R ^ 2 + k * |z| * R) =
                  (ε * R / 2 - k * |z|) ^ 2 / ε := by field_simp [hε.ne']; ring
              linarith
          exact squeeze_zero_norm' hdom (by simpa using tendsto_const_nhds.mul hpow)
        simpa using tendsto_const_nhds.mul hlin
      exact squeeze_zero_norm' (Filter.eventually_of_mem (Ici_mem_atTop _) hbound) hdecay
    have harc_pos : Tendsto (fun R : ℝ ↦ ∫ φ in (0 : ℝ)..(Real.pi / 8),
        F ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) atTop (nhds 0) := by
      simpa using harc 1 (by norm_num)
    have harc_neg : Tendsto (fun R : ℝ ↦ ∫ φ in (0 : ℝ)..(Real.pi / 8),
        F (-(R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) atTop (nhds 0) := by
      simpa [neg_mul] using harc (-1) (by norm_num)
    have hcont := integral_eq_pi_div_eight_contour hF_diff hF_real hF_rot harc_pos harc_neg
    have hLHS : (∫ x : EuclideanSpace ℝ (Fin 1),
        Complex.exp (Complex.I * (k : ℂ) * (((x 0) ^ 4 + y * (x 0) ^ 2 + z * (x 0) : ℝ) : ℂ) -
          (ε : ℂ) * (‖x‖ : ℂ) ^ 2)) = ∫ u : ℝ, F (u : ℂ) := by
      rw [← he.integral_comp' (fun u : ℝ ↦ F (u : ℂ))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      have hex : e x = x 0 := rfl
      have hnr : (‖x‖ : ℂ) ^ 2 = (x 0 : ℂ) ^ 2 := by
        have h : ‖x‖ ^ 2 = (x 0) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
        exact_mod_cast h
      dsimp only [Function.comp_apply, F, pearceyPoly]
      rw [hex, hnr]; push_cast; ring_nf
    exact hLHS.trans hcont
  have hdom_int : Integrable fun s : ℝ ↦
      Real.exp (-k * s ^ 4 + (k * |y|) * s ^ 2 + (k * |z|) * |s|) :=
    integrable_exp_quartic_abs (b := k * |y|) (c := k * |z|) (neg_lt_zero.mpr hk)
  have hlim_ray : Tendsto (fun ε : ℝ ↦
      quarticRayDir * ∫ s : ℝ,
        Complex.exp (Complex.I * (k : ℂ) * pearceyPoly y z (quarticRayDir * (s : ℂ)) -
          (ε : ℂ) * (quarticRayDir * (s : ℂ)) ^ 2))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (quarticRayDir *
        ∫ s : ℝ,
          Complex.exp (Complex.I * (k : ℂ) * pearceyPoly y z (quarticRayDir * (s : ℂ))))) := by
    refine tendsto_const_nhds.mul (MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ Real.exp (-k * s ^ 4 + (k * |y|) * s ^ 2 + (k * |z|) * |s|))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε _ ↦
        (Complex.continuous_exp.comp ((continuous_const.mul
          (hP_diff.continuous.comp (continuous_const.mul Complex.continuous_ofReal))).sub
          (continuous_const.mul
            ((continuous_const.mul Complex.continuous_ofReal).pow 2)))).aestronglyMeasurable)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦
        Filter.Eventually.of_forall fun s ↦ pearcey_ray_exp_bound y z hk hε.le s)
      hdom_int
      (Filter.Eventually.of_forall fun s ↦ ?_))
    have hcont_ε : Continuous fun ε : ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) * pearceyPoly y z (quarticRayDir * (s : ℂ)) -
          (ε : ℂ) * (quarticRayDir * (s : ℂ)) ^ 2) := by fun_prop
    have h0 := hcont_ε.continuousAt (x := (0 : ℝ)) |>.tendsto
    simp only [Complex.ofReal_zero, zero_mul, sub_zero] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  exact hlim_ray.congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ (heq_contour ε hε).symm)

private lemma pearcey_rot_ray_bound (y z : ℝ) {k θ : ℝ} (hk : 0 < k)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 8)) (s : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
      pearceyPoly y z (quarticRayDir * (s : ℂ)))‖ ≤
      Real.exp (-(k * Real.cos (Real.pi / 8)) * s ^ 4 + (k * |y|) * s ^ 2 + (k * |z|) * |s|) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have h4 : (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
      (quarticRayDir * (s : ℂ)) ^ 4).re ≤ -(k * Real.cos (Real.pi / 8)) * s ^ 4 := by
    rw [mul_pow, quarticRayDir_pow_four,
      show Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * (Complex.I * (s : ℂ) ^ 4) =
        (((-k * s ^ 4 : ℝ) : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) by
        push_cast; linear_combination (k : ℂ) * (s : ℂ) ^ 4 *
          Complex.exp (Complex.I * (θ : ℂ)) * Complex.I_sq,
      Complex.re_ofReal_mul]
    have hce : (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
      rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [hce]
    have hcos_le : Real.cos (Real.pi / 8) ≤ Real.cos θ :=
      Real.cos_le_cos_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos]) hθ.2.le
    nlinarith [sq_nonneg (s ^ 2), show 0 ≤ k * s ^ 4 by positivity]
  have h2 : (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
      ((y : ℂ) * (quarticRayDir * (s : ℂ)) ^ 2)).re ≤ (k * |y|) * s ^ 2 := by
    rw [mul_pow, ← Complex.ofReal_pow,
      show Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        ((y : ℂ) * (quarticRayDir ^ 2 * ((s ^ 2 : ℝ) : ℂ))) =
        (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * (y : ℂ) *
          quarticRayDir ^ 2) * ((s ^ 2 : ℝ) : ℂ) by ring,
      re_mul_ofReal]
    refine mul_le_mul_of_nonneg_right ((Complex.re_le_norm _).trans (le_of_eq ?_)) (sq_nonneg s)
    simp only [norm_mul, norm_pow, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hk.le, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I,
      quarticRayDir_norm, one_pow, mul_one]
  have h1 : (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
      ((z : ℂ) * (quarticRayDir * (s : ℂ)))).re ≤ (k * |z|) * |s| := by
    rw [show Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        ((z : ℂ) * (quarticRayDir * (s : ℂ))) =
        (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * (z : ℂ) *
          quarticRayDir) * (s : ℂ) by ring,
      re_mul_ofReal]
    refine (le_abs_self _).trans ?_; rw [abs_mul]
    refine mul_le_mul (le_trans (Complex.abs_re_le_norm _) (le_of_eq ?_)) le_rfl
      (abs_nonneg s) (by positivity)
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hk.le, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, quarticRayDir_norm,
      mul_one]
  have hsplit : Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
      pearceyPoly y z (quarticRayDir * (s : ℂ)) =
      Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * (quarticRayDir * (s : ℂ)) ^ 4 +
        Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
          ((y : ℂ) * (quarticRayDir * (s : ℂ)) ^ 2) +
        Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
          ((z : ℂ) * (quarticRayDir * (s : ℂ))) := by
    dsimp [pearceyPoly]; ring
  rw [hsplit, Complex.add_re, Complex.add_re]; linarith

private lemma tendsto_pearcey_rotated_ray (y z : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun θ : ℝ ↦ ∫ u : ℝ,
        Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
          ((u : ℂ) ^ 4 + (y : ℂ) * (u : ℂ) ^ 2 + (z : ℂ) * (u : ℂ))))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (quarticRayDir * ∫ s : ℝ,
        Complex.exp (Complex.I * (k : ℂ) *
          ((quarticRayDir * (s : ℂ)) ^ 4 + (y : ℂ) * (quarticRayDir * (s : ℂ)) ^ 2 +
            (z : ℂ) * (quarticRayDir * (s : ℂ)))))) := by
  have hP_diff := pearceyPoly_differentiable y z
  have hcos8 : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have heq_contour : ∀ θ : ℝ, θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 8) →
      (∫ u : ℝ, Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        pearceyPoly y z (u : ℂ))) =
      quarticRayDir * ∫ s : ℝ,
        Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
          pearceyPoly y z (quarticRayDir * (s : ℂ))) := by
    intro θ hθ
    let F : ℂ → ℂ := fun w ↦
      Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * pearceyPoly y z w)
    have hF_diff : Differentiable ℂ F :=
      Complex.differentiable_exp.comp (differentiable_const _ |>.mul hP_diff)
    have hF_real : Integrable (fun u : ℝ ↦ F (u : ℂ)) := by
      let w : ℂ := Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      have hw_norm : ‖w‖ = k := by
        dsimp [w]; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hk.le, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hw_re : w.re = -(k * Real.sin θ) := by
        have h := re_I_mul_exp_I_mul_pow 0 θ 0
        simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero] at h
        rw [show w = (k : ℂ) * (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) by ring,
          Complex.re_ofReal_mul, h]
        ring
      have hsinθ : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have ha : -(k * Real.sin θ) < 0 := neg_lt_zero.mpr (mul_pos hk hsinθ)
      refine (integrable_exp_quartic_abs (b := k * |y|) (c := k * |z|) ha).mono'
        (hF_diff.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only [F, pearceyPoly]
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hu4 : (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * (u : ℂ) ^ 4).re =
          -(k * Real.sin θ) * u ^ 4 := by
        rw [← Complex.ofReal_pow, show Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
            ((u ^ 4 : ℝ) : ℂ) = ((u ^ 4 : ℝ) : ℂ) * w by ring, Complex.re_ofReal_mul, hw_re]
        ring
      have hu2 : (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
          ((y : ℂ) * (u : ℂ) ^ 2)).re ≤ (k * |y|) * u ^ 2 := by
        rw [← Complex.ofReal_pow, show Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
            ((y : ℂ) * ((u ^ 2 : ℝ) : ℂ)) = (w * (y : ℂ)) * ((u ^ 2 : ℝ) : ℂ) by ring,
          re_mul_ofReal]
        refine mul_le_mul_of_nonneg_right ((Complex.re_le_norm _).trans (le_of_eq ?_)) (sq_nonneg u)
        rw [norm_mul, hw_norm, Complex.norm_real, Real.norm_eq_abs]
      have hu1 : (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
          ((z : ℂ) * (u : ℂ))).re ≤ (k * |z|) * |u| := by
        rw [show Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
            ((z : ℂ) * (u : ℂ)) = (w * (z : ℂ)) * (u : ℂ) by ring, re_mul_ofReal]
        refine (le_abs_self _).trans ?_; rw [abs_mul]
        refine mul_le_mul (le_trans (Complex.abs_re_le_norm _) (le_of_eq ?_)) le_rfl
          (abs_nonneg u) (by positivity)
        rw [norm_mul, hw_norm, Complex.norm_real, Real.norm_eq_abs]
      have hsplit : Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
          ((u : ℂ) ^ 4 + (y : ℂ) * (u : ℂ) ^ 2 + (z : ℂ) * (u : ℂ)) =
          Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * (u : ℂ) ^ 4 +
            Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * ((y : ℂ) * (u : ℂ) ^ 2) +
            Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * ((z : ℂ) * (u : ℂ)) := by
        ring
      rw [hsplit, Complex.add_re, Complex.add_re, hu4]; linarith
    have hF_rot : Integrable (fun s : ℝ ↦ F (quarticRayDir * (s : ℂ))) := by
      have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ F (quarticRayDir * (s : ℂ))) volume :=
        (hF_diff.continuous.comp
          (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
      exact (integrable_exp_quartic_abs (b := k * |y|) (c := k * |z|)
        (neg_lt_zero.mpr (mul_pos hk hcos8))).mono' hmeas
        (Filter.Eventually.of_forall (pearcey_rot_ray_bound y z hk hθ))
    have harc : ∀ σ : ℝ, |σ| = 1 → Tendsto (fun R : ℝ ↦ ∫ φ in (0 : ℝ)..(Real.pi / 8),
        F ((σ : ℂ) * (R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) atTop (nhds 0) := by
      intro σ hσ
      have hsinθ : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hbound : ∀ R : ℝ, 0 ≤ R →
          ‖∫ φ in (0 : ℝ)..(Real.pi / 8),
            F ((σ : ℂ) * (R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
              ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ≤
            (Real.pi / 8) *
              (R * Real.exp (-(k * Real.sin θ) * R ^ 4 + (k * |y|) * R ^ 2 + (k * |z|) * R)) := by
        intro R hR
        have hle : ∀ φ ∈ Set.uIoc (0 : ℝ) (Real.pi / 8),
            ‖F ((σ : ℂ) * (R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
              ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ≤
              R * Real.exp (-(k * Real.sin θ) * R ^ 4 + (k * |y|) * R ^ 2 + (k * |z|) * R) := by
          intro φ hφ
          have hφ_mem : φ ∈ Set.uIcc (0 : ℝ) (Real.pi / 8) := Set.Ioc_subset_Icc_self hφ
          have hnorm_w : ‖(R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ = R := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR,
              mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
          rw [norm_mul, hnorm_w, mul_comm _ R]
          refine mul_le_mul_of_nonneg_left ?_ hR
          change ‖Complex.exp _‖ ≤ _
          rw [Complex.norm_exp]
          refine Real.exp_le_exp.mpr ?_
          have hσ2_r : σ ^ 2 = 1 := by rw [← sq_abs σ, hσ, one_pow]
          have hσ2 : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2_r
          have hσ4 : (σ : ℂ) ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hσ2, one_pow]
          let eφ : ℂ := Complex.exp (Complex.I * (φ : ℂ))
          have heφ_norm : ‖eφ‖ = 1 := by
            dsimp [eφ]; rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
          have he4 : (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
              ((σ : ℂ) * (R : ℂ) * eφ) ^ 4).re ≤ -(k * Real.sin θ) * R ^ 4 := by
            rw [mul_pow, mul_pow, hσ4, one_mul, ← Complex.ofReal_pow,
              show Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
                (((R ^ 4 : ℝ) : ℂ) * eφ ^ 4) =
                (((k * R ^ 4 : ℝ) : ℂ)) *
                  (Complex.I * Complex.exp (Complex.I * (θ : ℂ)) * eφ ^ 4) by
                push_cast; ring,
              Complex.re_ofReal_mul, re_I_mul_exp_I_mul_pow]
            norm_num
            rw [Set.uIcc_of_le (by positivity)] at hφ_mem
            have hsin_le : Real.sin θ ≤ Real.sin (θ + 4 * φ) := by
              by_cases hle : θ + 4 * φ ≤ Real.pi / 2
              · exact Real.monotoneOn_sin
                  ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
                  ⟨by linarith [hθ.1, hφ_mem.1, Real.pi_pos], hle⟩
                  (by linarith [hφ_mem.1])
              · have hge : Real.pi / 2 ≤ θ + 4 * φ := le_of_not_ge hle
                have hlt : Real.pi - (θ + 4 * φ) ≤ Real.pi / 2 := by linarith
                have hle2 : θ ≤ Real.pi - (θ + 4 * φ) := by linarith [hθ.2, hφ_mem.2]
                have := Real.monotoneOn_sin
                  ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
                  ⟨by linarith [hθ.2, hφ_mem.2, Real.pi_pos], hlt⟩ hle2
                rwa [Real.sin_pi_sub] at this
            have := mul_le_mul_of_nonneg_left hsin_le (by positivity : 0 ≤ k * R ^ 4)
            nlinarith
          have he2 : (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
              ((y : ℂ) * ((σ : ℂ) * (R : ℂ) * eφ) ^ 2)).re ≤ (k * |y|) * R ^ 2 := by
            refine (Complex.re_le_norm _).trans (le_of_eq ?_)
            simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg hk.le, mul_comm Complex.I _,
              Complex.norm_exp_ofReal_mul_I, hσ, abs_of_nonneg hR, heφ_norm, mul_one]
            ring
          have he1 : (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
              ((z : ℂ) * ((σ : ℂ) * (R : ℂ) * eφ))).re ≤ (k * |z|) * R := by
            refine (Complex.re_le_norm _).trans (le_of_eq ?_)
            simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg hk.le, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, hσ,
              abs_of_nonneg hR, heφ_norm, mul_one]
            ring
          have hsplit : Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
              pearceyPoly y z ((σ : ℂ) * (R : ℂ) * eφ) =
              Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
                ((σ : ℂ) * (R : ℂ) * eφ) ^ 4 +
                Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
                  ((y : ℂ) * ((σ : ℂ) * (R : ℂ) * eφ) ^ 2) +
                Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
                  ((z : ℂ) * ((σ : ℂ) * (R : ℂ) * eφ)) := by
            dsimp [pearceyPoly]; ring
          rw [hsplit, Complex.add_re, Complex.add_re]; linarith
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
        rw [sub_zero, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 8)] at hint
        linarith [show R * Real.exp (-(k * Real.sin θ) * R ^ 4 + k * |y| * R ^ 2 + k * |z| * R) *
          (Real.pi / 8) = Real.pi / 8 * (R * Real.exp (-(k * Real.sin θ) * R ^ 4 +
          k * |y| * R ^ 2 + k * |z| * R)) by ring]
      have hdecay : Tendsto (fun R : ℝ ↦ (Real.pi / 8) *
          (R * Real.exp (-(k * Real.sin θ) * R ^ 4 + (k * |y|) * R ^ 2 + (k * |z|) * R)))
          atTop (nhds 0) := by
        let a := k * Real.sin θ
        have ha : 0 < a := mul_pos hk hsinθ
        have hpow : Tendsto (fun R : ℝ ↦ R * Real.exp (-(a / 2) * R)) atTop (nhds 0) := by
          simpa [Real.rpow_one, neg_mul] using
            (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (a / 2)
              (by positivity : 0 < a / 2))
        let C₀ := (k * |y| + 1) ^ 2 / (2 * a) + (k * |z|) ^ 2 / 4 + a / 8
        have hdom : ∀ᶠ R in atTop,
            ‖R * Real.exp (-a * R ^ 4 + (k * |y|) * R ^ 2 + (k * |z|) * R)‖ ≤
              Real.exp C₀ * (R * Real.exp (-(a / 2) * R)) :=
          Filter.eventually_of_mem (Ici_mem_atTop 1) fun R hR ↦ by
            have hR1 : 1 ≤ R := hR
            have hR0 : 0 ≤ R := by linarith
            rw [Real.norm_of_nonneg (mul_nonneg hR0 (Real.exp_nonneg _))]
            have h1 : Real.exp C₀ * (R * Real.exp (-(a / 2) * R)) =
                R * Real.exp (C₀ - (a / 2) * R) := by
              rw [← mul_assoc (Real.exp C₀), mul_comm (Real.exp C₀) R, mul_assoc R,
                ← Real.exp_add, neg_mul, ← sub_eq_add_neg]
            rw [h1]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hR0
            have hc : (k * |z|) * R ≤ R ^ 2 + (k * |z|) ^ 2 / 4 := by
              nlinarith [sq_nonneg (R - k * |z| / 2)]
            have hM : (k * |y| + 1) * R ^ 2 ≤ a / 2 * R ^ 4 + (k * |y| + 1) ^ 2 / (2 * a) := by
              have h0 : 0 ≤ (a * R ^ 2 - (k * |y| + 1)) ^ 2 / (2 * a) := by positivity
              have hid : a / 2 * R ^ 4 + (k * |y| + 1) ^ 2 / (2 * a) - (k * |y| + 1) * R ^ 2 =
                  (a * R ^ 2 - (k * |y| + 1)) ^ 2 / (2 * a) := by field_simp [ha.ne']; ring
              linarith
            have hR4 : R ≤ R ^ 4 := by
              have hR2 : R ≤ R ^ 2 := by nlinarith
              nlinarith
            have ha4 : (a / 2) * R ≤ (a / 2) * R ^ 4 :=
              mul_le_mul_of_nonneg_left hR4 (by positivity)
            dsimp [C₀]
            linarith [show 0 ≤ a / 8 by positivity]
        have hlin := squeeze_zero_norm' hdom (by simpa using tendsto_const_nhds.mul hpow)
        simpa using tendsto_const_nhds.mul hlin
      exact squeeze_zero_norm' (Filter.eventually_of_mem (Ici_mem_atTop 0) hbound) hdecay
    have harc_pos : Tendsto (fun R : ℝ ↦ ∫ φ in (0 : ℝ)..(Real.pi / 8),
        F ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) atTop (nhds 0) := by
      simpa using harc 1 (by norm_num)
    have harc_neg : Tendsto (fun R : ℝ ↦ ∫ φ in (0 : ℝ)..(Real.pi / 8),
        F (-(R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
          ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) atTop (nhds 0) := by
      simpa [neg_mul] using harc (-1) (by norm_num)
    exact integral_eq_pi_div_eight_contour hF_diff hF_real hF_rot harc_pos harc_neg
  have hdom_int : Integrable fun s : ℝ ↦
      Real.exp (-(k * Real.cos (Real.pi / 8)) * s ^ 4 + (k * |y|) * s ^ 2 + (k * |z|) * |s|) :=
    integrable_exp_quartic_abs (b := k * |y|) (c := k * |z|)
      (neg_lt_zero.mpr (mul_pos hk hcos8))
  have hlim_ray : Tendsto (fun θ : ℝ ↦
      quarticRayDir * ∫ s : ℝ,
        Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
          pearceyPoly y z (quarticRayDir * (s : ℂ))))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (quarticRayDir *
        ∫ s : ℝ,
          Complex.exp (Complex.I * (k : ℂ) * pearceyPoly y z (quarticRayDir * (s : ℂ))))) := by
    refine tendsto_const_nhds.mul (MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ Real.exp (-(k * Real.cos (Real.pi / 8)) * s ^ 4 +
        (k * |y|) * s ^ 2 + (k * |z|) * |s|))
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by positivity : 0 < Real.pi / 8)) fun θ _ ↦
        (Complex.continuous_exp.comp (continuous_const.mul
          (hP_diff.continuous.comp
            (continuous_const.mul Complex.continuous_ofReal)))).aestronglyMeasurable)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by positivity : 0 < Real.pi / 8)) fun θ hθ ↦
        Filter.Eventually.of_forall (pearcey_rot_ray_bound y z hk hθ))
      hdom_int
      (Filter.Eventually.of_forall fun s ↦ ?_))
    have hcont_θ : Continuous fun θ : ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
          pearceyPoly y z (quarticRayDir * (s : ℂ))) := by fun_prop
    have h0 := hcont_θ.continuousAt (x := (0 : ℝ)) |>.tendsto
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  exact hlim_ray.congr'
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by positivity : 0 < Real.pi / 8))
      fun θ hθ ↦ (heq_contour θ hθ).symm)

/-- For real parameters $y, z \in \mathbb{R}$ and $k \ge 0$, the phase-rotation analytic
continuation limit agrees with the Gaussian-regulated `oscillatoryIntegral` on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem tendsto_rotated_pearcey_eq_oscillatoryIntegral (y z : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (fun θ : ℝ ↦
        oscillatoryPrefactor 1 k *
          ∫ u : ℝ, Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
            ((u : ℂ) ^ 4 + (y : ℂ) * (u : ℂ) ^ 2 + (z : ℂ) * (u : ℂ)))) =
      oscillatoryIntegral 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (x 0) ^ 4 + y * (x 0) ^ 2 + z * (x 0)) k := by
  rcases eq_or_lt_of_le hk with rfl | hk_pos
  · simp [oscillatoryIntegral_def, oscillatoryPrefactor_def]
  · have h1 := (tendsto_const_nhds (x := oscillatoryPrefactor 1 k)).mul
      (tendsto_pearcey_rotated_ray y z hk_pos)
    have h2 := tendsto_pearcey_gaussian_ray y z hk_pos
    rw [h1.limUnder_eq, oscillatoryIntegral_eq_mul_of_tendsto h2]

/-- For $k > 0$ and $\mathrm{Im}(y) > 0$, the phase-rotated Pearcey integral converges to the
$\theta = 0$ Bochner integral as $\theta \to 0^+$. -/
theorem tendsto_pearcey_rotated_eq_zero_of_im_pos {y z : ℂ} {k : ℝ}
    (hk : 0 < k) (hy : 0 < y.im) :
    Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (fun θ : ℝ ↦
        oscillatoryPrefactor 1 k *
          ∫ u : ℝ, Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
            ((u : ℂ) ^ 4 + y * (u : ℂ) ^ 2 + z * (u : ℂ)))) =
      oscillatoryPrefactor 1 k *
        ∫ u : ℝ, Complex.exp (Complex.I * (k : ℂ) *
          ((u : ℂ) ^ 4 + y * (u : ℂ) ^ 2 + z * (u : ℂ))) := by
  have hcont_fn : Continuous fun θ : ℝ ↦ y.re * Real.sin θ + y.im * Real.cos θ := by fun_prop
  have h0_gt : y.im / 2 < y.re * Real.sin 0 + y.im * Real.cos 0 := by simp; linarith
  have hmem : ∀ᶠ θ in nhds (0 : ℝ), y.im / 2 < y.re * Real.sin θ + y.im * Real.cos θ :=
    hcont_fn.continuousAt.tendsto.eventually (lt_mem_nhds h0_gt)
  rw [Metric.eventually_nhds_iff] at hmem
  obtain ⟨δ₀, hδ₀, hball⟩ := hmem
  let δ : ℝ := min δ₀ (Real.pi / 4)
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hbound : ∀ θ ∈ Set.Ioo (0 : ℝ) δ, ∀ u : ℝ,
      ‖Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        ((u : ℂ) ^ 4 + y * (u : ℂ) ^ 2 + z * (u : ℂ)))‖ ≤
        Real.exp (-(k * (y.im / 2)) * u ^ 2 + (k * ‖z‖) * |u|) := by
    intro θ hθ u
    have hθ_ball : dist θ 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ.1]
      exact hθ.2.trans_le (min_le_left _ _)
    have hyθ : y.im / 2 < y.re * Real.sin θ + y.im * Real.cos θ := hball hθ_ball
    have hθ_pi : θ < Real.pi / 4 := hθ.2.trans_le (min_le_right _ _)
    have hsinθ : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    let w : ℂ := Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hw_norm : ‖w‖ = k := by
      dsimp [w]; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hk.le, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hw_re : w.re = -(k * Real.sin θ) := by
      have h := re_I_mul_exp_I_mul_pow 0 θ 0
      simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero] at h
      rw [show w = (k : ℂ) * (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) by ring,
        Complex.re_ofReal_mul, h]
      ring
    have hw_im : w.im = k * Real.cos θ := by
      dsimp [w]
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im]
      ring
    have hu4 : (w * (u : ℂ) ^ 4).re ≤ 0 := by
      rw [← Complex.ofReal_pow, re_mul_ofReal, hw_re]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
    have hu2 : (w * (y * (u : ℂ) ^ 2)).re ≤ -(k * (y.im / 2)) * u ^ 2 := by
      rw [← Complex.ofReal_pow, ← mul_assoc, re_mul_ofReal]
      have hwy : (w * y).re = -k * (y.re * Real.sin θ + y.im * Real.cos θ) := by
        rw [Complex.mul_re, hw_re, hw_im]; ring
      rw [hwy]
      have := mul_le_mul_of_nonneg_left hyθ.le (by positivity : 0 ≤ k * u ^ 2)
      nlinarith
    have hu1 : (w * (z * (u : ℂ))).re ≤ (k * ‖z‖) * |u| := by
      rw [← mul_assoc, re_mul_ofReal]
      refine (le_abs_self _).trans ?_; rw [abs_mul]
      refine mul_le_mul (le_trans (Complex.abs_re_le_norm _) (le_of_eq ?_)) le_rfl
        (abs_nonneg u) (by positivity)
      rw [norm_mul, hw_norm]
    have hsplit : Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        ((u : ℂ) ^ 4 + y * (u : ℂ) ^ 2 + z * (u : ℂ)) =
        w * (u : ℂ) ^ 4 + w * (y * (u : ℂ) ^ 2) + w * (z * (u : ℂ)) := by
      dsimp [w]; ring
    rw [hsplit, Complex.add_re, Complex.add_re]; linarith
  have hdom_int : Integrable fun u : ℝ ↦
      Real.exp (-(k * (y.im / 2)) * u ^ 2 + (k * ‖z‖) * |u|) :=
    integrable_exp_quad_abs (neg_lt_zero.mpr (by positivity))
  have hlim_int : Tendsto (fun θ : ℝ ↦ ∫ u : ℝ,
      Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        ((u : ℂ) ^ 4 + y * (u : ℂ) ^ 2 + z * (u : ℂ))))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (∫ u : ℝ, Complex.exp (Complex.I * (k : ℂ) *
        ((u : ℂ) ^ 4 + y * (u : ℂ) ^ 2 + z * (u : ℂ))))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ Real.exp (-(k * (y.im / 2)) * u ^ 2 + (k * ‖z‖) * |u|))
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun θ _ ↦
        (Complex.continuous_exp.comp (continuous_const.mul
          (pearceyPoly_differentiable y z).continuous |>.comp
          Complex.continuous_ofReal)).aestronglyMeasurable)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun θ hθ ↦
        Filter.Eventually.of_forall (hbound θ hθ))
      hdom_int
      (Filter.Eventually.of_forall fun u ↦ ?_)
    have hcont_θ : Continuous fun θ : ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
          ((u : ℂ) ^ 4 + y * (u : ℂ) ^ 2 + z * (u : ℂ))) := by fun_prop
    have h0 := hcont_θ.continuousAt (x := (0 : ℝ)) |>.tendsto
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  exact ((tendsto_const_nhds (x := oscillatoryPrefactor 1 k)).mul hlim_int).limUnder_eq

end

end Papers.arxiv_2606_28271
