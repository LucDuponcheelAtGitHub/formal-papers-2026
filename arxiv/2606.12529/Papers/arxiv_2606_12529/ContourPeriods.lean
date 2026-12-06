module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Paolo Arnaudo, Alex
   Ratcliffe, Michał Spaliński, "Analytic approaches to perturbations of strongly coupled
   Yang-Mills plasma", arXiv:2606.12529 (v1), https://arxiv.org/abs/2606.12529. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12529.Defs
public import Papers.arxiv_2606_12529.ExactWKB
public import Papers.arxiv_2606_12529.PeriodTheorem
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Cycle.Basic
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.Contour.Winding.StarConvex
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic

/-!
# Contour Period Integrals, Hypergeometric Evaluation, and PNP Symmetry

WKB contour periods (`P(k, m)`, `P(k, m, n, A^2)`, App. D.3), finite Laurent expansion of `α_m`
(`m ≥ 1`, line 898), and P/NP period symmetry (`β(q) = α(i q)`, lines 800–801, 872–875,
Section 5.3) for `arXiv:2606.12529v1` under standard Lean axioms.

## Formalization notes
- App. D.3 (line 2411) writes `exp(π i (m + k/2 + 3/2))`; `contourP_eq_paper_trig` uses `+ 1/2`.
- App. D.3 (line 2461) omits `A^{3/2}` from line 898; lines 2416/2418 flip `(z^2 - 1)` vs
  `(1 - z^2)` relative to `±I * wkbSneg1Branch`.
-/

namespace Papers.arxiv_2606_12529

open Complex Filter Topology MeasureTheory
open scoped Real

public section

/-! ### Part 1: Cut domain, `contourIntegrand`, `contourP`, and Gamma evaluation -/

/-- Branch-cut characterization: `(u - 1) / u ∈ slitPlane` iff `u ∉ [0, 1]`. -/
theorem slitPlane_div_sub_one_iff (u : ℂ) :
    (u - 1) / u ∈ slitPlane ↔ ∀ x ∈ Set.Icc (0 : ℝ) 1, u ≠ (x : ℂ) := by
  refine ⟨fun hu x hx hux ↦ ?_, fun hu ↦ ?_⟩
  · subst hux; rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · simp at hu
    · have hle : ((x - 1) / x : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) hx.1
      rw [show ((x : ℂ) - 1) / (x : ℂ) = (((x - 1) / x : ℝ) : ℂ) by push_cast; rfl,
        mem_slitPlane_iff] at hu
      simp only [ofReal_re, ofReal_im, ne_eq, not_true_eq_false, or_false] at hu; linarith
  · have hu0 : u ≠ 0 := by simpa using hu 0 ⟨le_rfl, zero_le_one⟩
    by_contra hnot; rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hnot
    let r : ℝ := ((u - 1) / u).re
    have hu_eq : ((1 - r : ℝ) : ℂ) * u = 1 := by
      have hm := div_mul_cancel₀ (u - 1) hu0
      rw [show (u - 1) / u = (r : ℂ) from Complex.ext rfl (by simp [hnot.2])] at hm
      push_cast; linear_combination -hm
    exact hu ((1 - r)⁻¹) ⟨inv_nonneg.mpr (by linarith [hnot.1]),
        inv_le_one_of_one_le₀ (by linarith [hnot.1])⟩
      (by rw [ofReal_inv]; exact eq_inv_of_mul_eq_one_right hu_eq)

/-- Every point of `closedBall (1 / 2) (4 / 5)` satisfies `1 + u ∈ slitPlane`. -/
theorem closedBall_subset_one_add_slitPlane :
    Metric.closedBall (1 / 2 : ℂ) (4 / 5) ⊆ {u : ℂ | 1 + u ∈ slitPlane} := fun u hu ↦ by
  rw [Metric.mem_closedBall, dist_eq_norm] at hu
  have h1 : -(4 / 5 : ℝ) ≤ (u - 1 / 2).re := (abs_le.mp ((abs_re_le_norm _).trans hu)).1
  rw [Set.mem_ofPred_eq, mem_slitPlane_iff]; left; rw [add_re, one_re]; rw [sub_re] at h1
  norm_num at h1; linarith

/-- The real unit interval `[0, 1]` lies inside `Metric.ball (1 / 2 : ℂ) (3 / 4)`. -/
theorem unitIcc_subset_ball :
    ((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1 ⊆ Metric.ball (1 / 2 : ℂ) (3 / 4) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm, show (x : ℂ) - 1 / 2 = ((x - 1 / 2 : ℝ) : ℂ) by
    push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private noncomputable abbrev cutBall : Set ℂ :=
  Metric.ball (1 / 2 : ℂ) (4 / 5) \ ((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1

private lemma mem_ball_of_re_im_bounds {u : ℂ} (hre : |u.re - 1 / 2| < 5 / 8)
    (him : |u.im| < 1 / 8) : u ∈ Metric.ball (1 / 2 : ℂ) (4 / 5) := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hsq : ‖u - (1 / 2 : ℂ)‖ ^ 2 = (u.re - 1 / 2) ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; simp [sq]
  have := sq_lt_sq' (by linarith [abs_lt.mp hre]) (abs_lt.mp hre).2
  have := sq_lt_sq' (by linarith [abs_lt.mp him]) (abs_lt.mp him).2
  nlinarith [norm_nonneg (u - (1 / 2 : ℂ))]

private lemma sphere_subset_cutBall : Metric.sphere (1 / 2 : ℂ) (3 / 4) ⊆ cutBall := fun _ hu ↦ by
  rw [Metric.mem_sphere] at hu
  exact ⟨Metric.mem_ball.mpr (by linarith), fun hK ↦
    by have := Metric.mem_ball.mp (unitIcc_subset_ball hK); linarith⟩

private lemma mem_slit_of_mem_cutBall {u : ℂ} (hu : u ∈ cutBall) :
    1 + u ∈ slitPlane ∧ (u - 1) / u ∈ slitPlane ∧ u ≠ 0 ∧ u - 1 ≠ 0 :=
  ⟨closedBall_subset_one_add_slitPlane (Metric.ball_subset_closedBall hu.1),
    (slitPlane_div_sub_one_iff u).mpr fun x hx h ↦ hu.2 ⟨x, hx, h.symm⟩,
    fun h ↦ hu.2 ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h]⟩,
    fun h ↦ hu.2 ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [sub_eq_zero.mp h]⟩⟩

/-- Single-valued holomorphic integrand for `P(k, m)` (`k = k₀ + 1/2`, `m = m₀ + 1/2`). -/
noncomputable def contourIntegrand (k₀ m₀ : ℤ) (u : ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ((m₀ : ℂ) + 1 / 2)) * u ^ (k₀ + m₀ + 1 : ℤ) *
    ((u - 1) / u) ^ ((m₀ : ℂ) + 1 / 2) * (1 + u) ^ ((m₀ : ℂ) + 1 / 2)

theorem contourIntegrand_def : contourIntegrand = fun (k₀ m₀ : ℤ) (u : ℂ) ↦
    Complex.exp (Real.pi * Complex.I * ((m₀ : ℂ) + 1 / 2)) * u ^ (k₀ + m₀ + 1 : ℤ) *
      ((u - 1) / u) ^ ((m₀ : ℂ) + 1 / 2) * (1 + u) ^ ((m₀ : ℂ) + 1 / 2) := by rfl

@[simp]
theorem contourIntegrand_apply (k₀ m₀ : ℤ) (u : ℂ) : contourIntegrand k₀ m₀ u =
    Complex.exp (Real.pi * Complex.I * ((m₀ : ℂ) + 1 / 2)) * u ^ (k₀ + m₀ + 1 : ℤ) *
      ((u - 1) / u) ^ ((m₀ : ℂ) + 1 / 2) * (1 + u) ^ ((m₀ : ℂ) + 1 / 2) := by rfl

/-- Anticlockwise contour integral `P(k, m)` around `[0, 1]` along `C(1 / 2, 3 / 4)`. -/
noncomputable def contourP (k₀ m₀ : ℤ) : ℂ :=
  ∮ u in C(1 / 2, 3 / 4), contourIntegrand k₀ m₀ u

theorem contourP_def :
    contourP = fun k₀ m₀ ↦ ∮ u in C(1 / 2, 3 / 4), contourIntegrand k₀ m₀ u := by rfl

private lemma hasDerivAt_div_sub_one {u : ℂ} (hu0 : u ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ (w - 1) / w) (1 / u ^ 2) u :=
  (((hasDerivAt_id' u).sub_const 1).div (hasDerivAt_id' u) hu0).congr_deriv
    (by field_simp [hu0]; ring)

private lemma differentiableOn_contourIntegrand (k₀ m₀ : ℤ) :
    DifferentiableOn ℂ (contourIntegrand k₀ m₀) cutBall := fun u hu ↦ by
  obtain ⟨h1, h2, hu0, _⟩ := mem_slit_of_mem_cutBall hu
  exact (((((differentiableAt_const _).mul (differentiableAt_zpow.mpr (Or.inl hu0))).mul
    ((hasDerivAt_div_sub_one hu0).cpow_const (mem_slitPlane_iff.mp h2)).differentiableAt).mul
    (((hasDerivAt_const u 1).add (hasDerivAt_id' u)).cpow_const
      (mem_slitPlane_iff.mp h1)).differentiableAt)).differentiableWithinAt

private lemma continuousOn_contourIntegrand_sphere (k₀ m₀ : ℤ) :
    ContinuousOn (contourIntegrand k₀ m₀) (Metric.sphere (1 / 2 : ℂ) (3 / 4)) :=
  (differentiableOn_contourIntegrand k₀ m₀).continuousOn.mono sphere_subset_cutBall

private lemma exp_pi_I_half_succ (m₀ : ℤ) :
    exp (Real.pi * I * (((m₀ + 1 : ℤ) : ℂ) + 1 / 2)) = -exp (Real.pi * I * ((m₀ : ℂ) + 1 / 2)) := by
  rw [show Real.pi * I * (((m₀ + 1 : ℤ) : ℂ) + 1 / 2) =
      Real.pi * I * ((m₀ : ℂ) + 1 / 2) + Real.pi * I by push_cast; ring, exp_add, exp_pi_mul_I]
  ring

private lemma contourIntegrand_add_two_left (k₀ m₀ : ℤ) {u : ℂ} (hu0 : u ≠ 0) :
    contourIntegrand (k₀ + 2) m₀ u = u ^ 2 * contourIntegrand k₀ m₀ u := by
  simp only [contourIntegrand_apply]
  rw [show u ^ (k₀ + 2 + m₀ + 1 : ℤ) = u ^ (2 : ℕ) * u ^ (k₀ + m₀ + 1 : ℤ) from by
    rw [← zpow_natCast, ← zpow_add₀ hu0]; congr 1; omega]; ring

private lemma contourIntegrand_add_one_right (k₀ m₀ : ℤ) {u : ℂ} (hu : u ∈ cutBall) :
    contourIntegrand k₀ (m₀ + 1) u = (1 - u ^ 2) * contourIntegrand k₀ m₀ u := by
  obtain ⟨h1, h2, hu0, _⟩ := mem_slit_of_mem_cutBall hu
  simp only [contourIntegrand_apply, exp_pi_I_half_succ]
  rw [show u ^ (k₀ + (m₀ + 1) + 1 : ℤ) = u * u ^ (k₀ + m₀ + 1 : ℤ) from by
      rw [← zpow_one_add₀ hu0]; congr 1; omega,
    show (((m₀ + 1 : ℤ) : ℂ) + 1 / 2) = 1 + ((m₀ : ℂ) + 1 / 2) by push_cast; ring,
    cpow_add _ _ (slitPlane_ne_zero h2), cpow_add _ _ (slitPlane_ne_zero h1), cpow_one, cpow_one]
  field_simp [hu0]; ring

private lemma quarter_ne_neg_nat (a : ℤ) (n : ℕ) : (a : ℂ) / 2 + 1 / 4 ≠ -(n : ℂ) := fun h ↦ by
  have hr := congrArg (fun z : ℂ ↦ (4 * z).re) h; norm_num [mul_add] at hr
  have : (2 * a + 1 : ℤ) = -(4 * (n : ℤ)) := by
    exact_mod_cast (by linarith : (2 : ℝ) * a + 1 = -(4 * n))
  omega

private lemma half_ne_neg_nat (a : ℤ) (n : ℕ) : (a : ℂ) + 1 / 2 ≠ -(n : ℂ) := fun h ↦ by
  have hr := congrArg (fun z : ℂ ↦ (2 * z).re) h; norm_num [mul_add] at hr
  have : (2 * a + 1 : ℤ) = -(2 * (n : ℤ)) := by
    exact_mod_cast (by linarith : (2 : ℝ) * a + 1 = -(2 * n))
  omega

private lemma half_odd_ne_zero (n : ℤ) : (n : ℂ) + 1 / 2 ≠ 0 := by simpa using half_ne_neg_nat n 0
private lemma quarter_ne_zero (a : ℤ) : (a : ℂ) / 2 + 1 / 4 ≠ 0 := by
  simpa using quarter_ne_neg_nat a 0

private lemma hasDerivAt_mul_contourIntegrand_succ (k₀ m₀ : ℤ) {u : ℂ} (hu : u ∈ cutBall) :
    HasDerivAt (fun w ↦ w * contourIntegrand k₀ (m₀ + 1) w)
      (((k₀ : ℂ) + 3 / 2) * contourIntegrand k₀ m₀ u -
        ((k₀ : ℂ) + 2 * (m₀ : ℂ) + 9 / 2) * contourIntegrand (k₀ + 2) m₀ u) u := by
  obtain ⟨h1, h2, hu0, hu1⟩ := mem_slit_of_mem_cutBall hu
  have h10 := slitPlane_ne_zero h1; have h20 := slitPlane_ne_zero h2
  let c : ℂ := ((m₀ + 1 : ℤ) : ℂ) + 1 / 2
  have h₁ := (hasDerivAt_zpow (k₀ + m₀ + 3) u (Or.inl hu0)).congr_deriv
    (by rw [show k₀ + m₀ + 3 - 1 = k₀ + m₀ + 2 by omega])
  have h₂ : HasDerivAt (fun w : ℂ ↦ ((w - 1) / w) ^ c)
      (c * ((u - 1) / u) ^ (c - 1) * (1 / u ^ 2)) u := by
    simpa [mul_assoc] using (hasDerivAt_div_sub_one hu0).cpow_const (mem_slitPlane_iff.mp h2)
  have h₃ : HasDerivAt (fun w : ℂ ↦ (1 + w) ^ c) (c * (1 + u) ^ (c - 1) * 1) u := by
    simpa [mul_assoc] using
      ((hasDerivAt_const u 1).add (hasDerivAt_id' u)).cpow_const (mem_slitPlane_iff.mp h1)
  have heq : ∀ w : ℂ, exp (Real.pi * I * c) *
      ((w ^ (k₀ + m₀ + 3 : ℤ) * ((w - 1) / w) ^ c) * (1 + w) ^ c) =
      w * contourIntegrand k₀ (m₀ + 1) w := fun w ↦ by
    by_cases hw0 : w = 0
    · subst hw0; rw [contourIntegrand_apply, zero_sub, div_zero,
        show ((m₀ + 1 : ℤ) : ℂ) + 1 / 2 = c from rfl, zero_cpow (half_odd_ne_zero (m₀ + 1))]; ring
    · rw [contourIntegrand_apply, show w ^ (k₀ + m₀ + 3 : ℤ) = w * w ^ (k₀ + (m₀ + 1) + 1 : ℤ)
        from by rw [← zpow_one_add₀ hw0]; congr 1; omega]; dsimp only [c]; ring
  refine ((((h₁.mul h₂).mul h₃).const_mul (exp (Real.pi * I * c)))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ (heq w).symm)).congr_deriv ?_
  simp only [Pi.mul_apply]; rw [contourIntegrand_add_two_left k₀ m₀ hu0, contourIntegrand_apply,
    show u ^ (k₀ + m₀ + 2 : ℤ) = u * u ^ (k₀ + m₀ + 1 : ℤ) from by
      rw [← zpow_one_add₀ hu0]; congr 1; omega,
    show u ^ (k₀ + m₀ + 3 : ℤ) = u ^ 2 * u ^ (k₀ + m₀ + 1 : ℤ) from by
      rw [← zpow_natCast, ← zpow_add₀ hu0]; congr 1; omega,
    show c - 1 = (m₀ : ℂ) + 1 / 2 by dsimp [c]; push_cast; ring,
    show exp (Real.pi * I * c) = -exp (Real.pi * I * ((m₀ : ℂ) + 1 / 2)) from
      exp_pi_I_half_succ m₀,
    show c = 1 + ((m₀ : ℂ) + 1 / 2) by dsimp [c]; push_cast; ring,
    cpow_add _ _ h20, cpow_add _ _ h10, cpow_one, cpow_one]
  field_simp [hu0, hu1, h10]; push_cast; ring

private lemma circleIntegrable_const_mul_contourIntegrand (c : ℂ) (k₀ m₀ : ℤ) :
    CircleIntegrable (fun u ↦ c * contourIntegrand k₀ m₀ u) (1 / 2) (3 / 4) :=
  ((continuousOn_const (c := c)).mul (continuousOn_contourIntegrand_sphere k₀ m₀)).circleIntegrable
    (by norm_num)

/-- Left index shift recurrence: `(k + 1) P(k, m) = (k + 2m + 3) P(k + 2, m)` (`∀ k₀, m₀ : ℤ`). -/
theorem contourP_recurrence_left (k₀ m₀ : ℤ) :
    ((k₀ : ℂ) + 3 / 2) * contourP k₀ m₀ =
      ((k₀ : ℂ) + 2 * (m₀ : ℂ) + 9 / 2) * contourP (k₀ + 2) m₀ := by
  have hzero : (∮ u in C(1 / 2, 3 / 4), ((k₀ : ℂ) + 3 / 2) * contourIntegrand k₀ m₀ u -
      ((k₀ : ℂ) + 2 * (m₀ : ℂ) + 9 / 2) * contourIntegrand (k₀ + 2) m₀ u) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt (by norm_num) fun u hu ↦
      (hasDerivAt_mul_contourIntegrand_succ k₀ m₀ (sphere_subset_cutBall hu)).hasDerivWithinAt
  rw [circleIntegral.integral_sub (circleIntegrable_const_mul_contourIntegrand _ _ _)
      (circleIntegrable_const_mul_contourIntegrand _ _ _),
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul, sub_eq_zero] at hzero
  simpa [contourP_def] using hzero

/-- Right index shift recurrence: `(k + 2m + 3) P(k, m + 1) = 2(m + 1) P(k, m)` (`∀ k₀, m₀ : ℤ`). -/
theorem contourP_recurrence_right (k₀ m₀ : ℤ) :
    ((k₀ : ℂ) + 2 * (m₀ : ℂ) + 9 / 2) * contourP k₀ (m₀ + 1) =
      (2 * (m₀ : ℂ) + 3) * contourP k₀ m₀ := by
  have hcongr : contourP k₀ (m₀ + 1) = contourP k₀ m₀ - contourP (k₀ + 2) m₀ := by
    have hi1 := (continuousOn_contourIntegrand_sphere k₀ m₀).circleIntegrable (by norm_num)
    have hi2 := (continuousOn_contourIntegrand_sphere (k₀ + 2) m₀).circleIntegrable (by norm_num)
    simp only [contourP_def]; rw [← circleIntegral.integral_sub hi1 hi2]
    refine circleIntegral.integral_congr (by norm_num) fun u hu ↦ ?_
    have hm := sphere_subset_cutBall hu
    rw [contourIntegrand_add_one_right k₀ m₀ hm,
      contourIntegrand_add_two_left k₀ m₀ (mem_slit_of_mem_cutBall hm).2.2.1]; ring
  rw [hcongr, mul_sub, ← contourP_recurrence_left k₀ m₀]; ring

private lemma contourP_eq_rectBoundary {δ : ℝ} (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8) (k₀ m₀ : ℤ) :
    contourP k₀ m₀ = ∫ t in (0 : ℝ)..4,
      deriv (rectBoundary (-(δ : ℂ) - I * (δ : ℂ)) ((1 + δ : ℂ) + I * (δ : ℂ))) t •
      contourIntegrand k₀ m₀ (rectBoundary (-(δ : ℂ) - I * (δ : ℂ))
        ((1 + δ : ℂ) + I * (δ : ℂ)) t) := by
  let z₀ : ℂ := -(δ : ℂ) - I * (δ : ℂ); let w₀ : ℂ := (1 + δ : ℂ) + I * (δ : ℂ)
  have hzw : z₀.re = -δ ∧ z₀.im = -δ ∧ w₀.re = 1 + δ ∧ w₀.im = δ := by simp [z₀, w₀]
  have hRect_sub : Rectangle z₀ w₀ ⊆ Metric.ball (1 / 2 : ℂ) (4 / 5) := fun u hu ↦ by
    rw [Rectangle, mem_reProdIm, Set.uIcc_of_le (by linarith [hzw.1, hzw.2.2.1]),
      Set.uIcc_of_le (by linarith [hzw.2.1, hzw.2.2.2])] at hu
    exact mem_ball_of_re_im_bounds
      (abs_lt.mpr ⟨by linarith [hu.1.1, hzw.1], by linarith [hu.1.2, hzw.2.2.1]⟩)
      (abs_lt.mpr ⟨by linarith [hu.2.1, hzw.2.1], by linarith [hu.2.2, hzw.2.2.2]⟩)
  have hfr_sub : frontier (Rectangle z₀ w₀) ⊆ cutBall := fun u hu ↦ by
    refine ⟨hRect_sub ((isClosed_rectangle z₀ w₀).frontier_subset hu), ?_⟩
    rintro ⟨x, hx, rfl⟩; rw [frontier_rectangle, Set.mem_union] at hu
    rcases hu with ⟨_, him⟩ | ⟨hre, _⟩
    · simp only [Set.mem_preimage, ofReal_im, Set.mem_insert_iff, Set.mem_singleton_iff,
        hzw.2.1, hzw.2.2.2] at him; rcases him with h | h <;> linarith
    · simp only [Set.mem_preimage, ofReal_re, Set.mem_insert_iff, Set.mem_singleton_iff,
        hzw.1, hzw.2.2.1] at hre; rcases hre with h | h <;> linarith [hx.1, hx.2]
  open TauCeti.Contour in
  let C : Cycle := FreeAbelianGroup.of (PiecewiseC1ClosedCurve.of (circleMap (1 / 2) (3 / 4))
    (TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_circleMap (1 / 2) (3 / 4) (n := 1)).contDiffOn)
    (by simpa using (periodic_circleMap (1 / 2) (3 / 4) 0).symm))
  open TauCeti.Contour in
  let D : Cycle := FreeAbelianGroup.of (PiecewiseC1ClosedCurve.of (rectBoundary z₀ w₀)
    (isPiecewiseC1On_rectBoundary z₀ w₀) (by rw [rectBoundary_zero, rectBoundary_four]))
  have hCU' : TauCeti.Contour.Cycle.IsIn C cutBall :=
    (TauCeti.Contour.Cycle.isIn_of_raw_iff _ _ _ _).mpr fun θ _ ↦
      sphere_subset_cutBall (circleMap_mem_sphere (1 / 2) (by norm_num) θ)
  have hDU' : TauCeti.Contour.Cycle.IsIn D cutBall :=
    (TauCeti.Contour.Cycle.isIn_of_raw_iff _ _ _ _).mpr fun t _ ↦
      hfr_sub (rectBoundary_mem_frontier t)
  have heq := TauCeti.Contour.Cycle.integral_eq_of_windingNumber_eq Metric.isOpen_ball
    (isCompact_Icc.image continuous_ofReal).isClosed (differentiableOn_contourIntegrand k₀ m₀)
    hCU' hDU' (TauCeti.Contour.Cycle.isNullHomologous_of_starConvex
      ((convex_ball (1 / 2 : ℂ) (4 / 5)).starConvex (Metric.mem_ball_self (by norm_num)))
      (TauCeti.Contour.Cycle.isIn_iff.mpr ((TauCeti.Contour.Cycle.isIn_iff.mp hCU').trans
        Set.sdiff_subset)))
    ((TauCeti.Contour.Cycle.isNullHomologous_of_raw_iff _ _ _ _).mpr
      (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub))
    fun z hz ↦ by
      rw [TauCeti.Contour.Cycle.windingNumber_of_raw, TauCeti.Contour.Cycle.windingNumber_of_raw,
        TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt
          (Metric.mem_ball.mp (unitIcc_subset_ball hz))]
      obtain ⟨x, hx, rfl⟩ := hz
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo, hzw.1, hzw.2.1, hzw.2.2.1, hzw.2.2.2,
          ofReal_re, ofReal_im]
        exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith, by linarith⟩⟩)]
  rw [TauCeti.Contour.Cycle.integral_of_raw, TauCeti.Contour.Cycle.integral_of_raw] at heq
  simp only [contourP_def, circleIntegral_def_Icc]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]; exact heq

private lemma norm_contourIntegrand_le {k₀ m₀ : ℤ} (hk : 0 ≤ k₀) (hm : 0 ≤ m₀) {u : ℂ}
    (hu : u ∈ cutBall) : ‖contourIntegrand k₀ m₀ u‖ ≤
      (2 : ℝ) ^ ((k₀ : ℝ) + 1 / 2) * (2 : ℝ) ^ ((m₀ : ℝ) + 1 / 2) *
        (3 : ℝ) ^ ((m₀ : ℝ) + 1 / 2) := by
  obtain ⟨_, _, hu0, _⟩ := mem_slit_of_mem_cutBall hu
  have hexp : ‖exp (Real.pi * I * ((m₀ : ℂ) + 1 / 2))‖ = 1 := by
    rw [show Real.pi * I * ((m₀ : ℂ) + 1 / 2) =
        ((Real.pi * ((m₀ : ℝ) + 1 / 2) : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  have hnorm_eq : ‖contourIntegrand k₀ m₀ u‖ = ‖u‖ ^ ((k₀ : ℝ) + 1 / 2) *
      ‖u - 1‖ ^ ((m₀ : ℝ) + 1 / 2) * ‖1 + u‖ ^ ((m₀ : ℝ) + 1 / 2) := by
    rw [contourIntegrand_apply, norm_mul, norm_mul, norm_mul, hexp, one_mul,
      show (m₀ : ℂ) + 1 / 2 = (((m₀ : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_real, norm_cpow_real, norm_div, Real.div_rpow (norm_nonneg _) (norm_nonneg _),
      mul_div_assoc', ← show ‖u ^ (k₀ + m₀ + 1 : ℤ)‖ / ‖u‖ ^ ((m₀ : ℝ) + 1 / 2) =
          ‖u‖ ^ ((k₀ : ℝ) + 1 / 2) from by
        rw [norm_zpow, ← Real.rpow_intCast, ← Real.rpow_sub (norm_pos_iff.mpr hu0)]
        congr 1; push_cast; ring]; ring
  have hball := Metric.mem_ball.mp hu.1; rw [dist_eq_norm] at hball
  have hu_le : ‖u‖ ≤ 2 := (norm_add_le (u - 1 / 2) (1 / 2) |>.trans' (by rw [sub_add_cancel])).trans
    (by norm_num at *; linarith)
  have hu1_le : ‖u - 1‖ ≤ 2 := (norm_sub_le (u - 1 / 2) (1 / 2) |>.trans'
    (by rw [show u - 1 / 2 - 1 / 2 = u - 1 by ring])).trans (by norm_num at *; linarith)
  have h1u_le : ‖1 + u‖ ≤ 3 := (norm_add_le _ _).trans (by norm_num; linarith)
  rw [hnorm_eq]
  exact mul_le_mul (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hu_le (by positivity))
    (Real.rpow_le_rpow (norm_nonneg _) hu1_le (by positivity)) (by positivity) (by positivity))
    (Real.rpow_le_rpow (norm_nonneg _) h1u_le (by positivity)) (by positivity) (by positivity)

private lemma w_cpow_tendsto {w : ℕ → ℂ} {L : ℝ} (hL : 0 < L)
    (hw : Tendsto w atTop (𝓝 (-(L : ℂ)))) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (him : ∀ n, 0 < sgn * (w n).im) (c : ℂ) :
    Tendsto (fun n ↦ w n ^ c) atTop (𝓝 (exp ((sgn : ℂ) * Real.pi * I * c) * (L : ℂ) ^ c)) := by
  let j : ℂ := if sgn = 1 then -I else I
  have hs1 : (-1 : ℝ) ≠ 1 := by norm_num
  have hjc0 : j ^ c ≠ 0 := cpow_ne_zero_iff.mpr
    (Or.inl (by rcases hsgn with rfl | rfl <;> simp [j, hs1, I_ne_zero]))
  have h_eq : ∀ n, w n ^ c = (j ^ c)⁻¹ * (j * w n) ^ c := fun n ↦ by
    have harg : j.arg + (w n).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rcases hsgn with rfl | rfl
      · have hwim : 0 < (w n).im := by simpa using him n
        have h1 : 0 < (w n).arg := lt_of_le_of_ne (arg_nonneg_iff.mpr hwim.le)
          fun h ↦ by have := (arg_eq_zero_iff.mp h.symm).2; linarith
        have h2 : (w n).arg < Real.pi := lt_of_le_of_ne (arg_le_pi _)
          fun h ↦ by have := (arg_eq_pi_iff.mp h).2; linarith
        simp only [j, ↓reduceIte, arg_neg_I, Set.mem_Ioc]; exact ⟨by linarith, by linarith⟩
      · have hwim : (w n).im < 0 := by linarith [him n]
        simp only [j, hs1, ↓reduceIte, arg_I, Set.mem_Ioc]
        exact ⟨by linarith [neg_pi_lt_arg (w n), Real.pi_pos],
          by linarith [arg_neg_iff.mpr hwim, Real.pi_pos]⟩
    rw [TauCeti.mul_cpow_of_arg_add_mem harg, ← mul_assoc, inv_mul_cancel₀ hjc0, one_mul]
  have hmem : j * -(L : ℂ) ∈ slitPlane := by
    rcases hsgn with rfl | rfl <;> simp [j, hs1, mem_slitPlane_iff, hL.ne']
  have hlim : Tendsto (fun n ↦ (j ^ c)⁻¹ * (j * w n) ^ c) atTop
      (𝓝 ((j ^ c)⁻¹ * (j * -(L : ℂ)) ^ c)) :=
    ((continuousAt_cpow_const hmem).tendsto.comp (tendsto_const_nhds.mul hw)).const_mul (j ^ c)⁻¹
  simp only [← h_eq] at hlim; convert hlim using 2
  have hI : I ^ c = exp ((Real.pi / 2 : ℂ) * I * c) := by rw [cpow_def_of_ne_zero I_ne_zero, log_I]
  have hnI : (-I) ^ c = exp (-(Real.pi / 2 : ℂ) * I * c) := by
    rw [cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero), log_neg_I]
  rcases hsgn with rfl | rfl
  · simp only [j, ↓reduceIte, neg_mul, ofReal_one, one_mul]
    rw [show -(I * -(L : ℂ)) = (L : ℂ) * I by ring, TauCeti.ofReal_mul_cpow hL.le, hnI, hI,
      ← exp_neg, mul_left_comm (exp _), ← exp_add, mul_comm ((L : ℂ) ^ c)]; congr 2; ring
  · simp only [j, hs1, ↓reduceIte, ofReal_neg, ofReal_one, neg_mul]
    rw [show I * -(L : ℂ) = (L : ℂ) * (-I) by ring, TauCeti.ofReal_mul_cpow hL.le, hI, hnI,
      ← exp_neg, mul_left_comm (exp _), ← exp_add, mul_comm ((L : ℂ) ^ c)]; congr 2; ring

private lemma div_sub_one_mul_one_add_cpow {u : ℝ} (hu : 1 < u) (c : ℂ) :
    (((u : ℂ) - 1) / (u : ℂ)) ^ c * (1 + (u : ℂ)) ^ c =
      ((u ^ 2 - 1 : ℝ) : ℂ) ^ c * (u : ℂ) ^ (-c) := by
  rw [show ((u : ℂ) - 1) / (u : ℂ) = (((u - 1) / u : ℝ) : ℂ) by push_cast; rfl,
    show 1 + (u : ℂ) = ((1 + u : ℝ) : ℂ) by push_cast; rfl,
    ← mul_cpow_ofReal_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith), ← ofReal_mul,
    show (u - 1) / u * (1 + u) = (u ^ 2 - 1) * u⁻¹ by ring, ofReal_mul,
    mul_cpow_ofReal_nonneg (by nlinarith) (inv_nonneg.mpr (by linarith)), ofReal_inv,
      inv_cpow_eq_ite,
    ite_eq_right_iff.mpr fun h ↦ absurd (h.symm.trans (arg_ofReal_of_nonneg (by linarith)))
      Real.pi_ne_zero, cpow_neg]

private lemma real_mul_sq_sub_sq_cpow {A u : ℝ} (hA : 0 ≤ A) (hu : 1 ≤ u) (c : ℂ) :
    (((A : ℂ) * (u : ℂ)) ^ 2 - (A : ℂ) ^ 2) ^ c =
      (A : ℂ) ^ (2 * c) * ((u ^ 2 - 1 : ℝ) : ℂ) ^ c := by
  rw [show ((A : ℂ) * (u : ℂ)) ^ 2 - (A : ℂ) ^ 2 = ((A ^ 2 : ℝ) : ℂ) * ((u ^ 2 - 1 : ℝ) : ℂ) by
      push_cast; ring, mul_cpow_ofReal_nonneg (sq_nonneg A) (by nlinarith), ofReal_pow,
    TauCeti.ofReal_pow_cpow hA]; norm_num

private lemma tendsto_contourIntegrand_lip {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (k₀ m₀ : ℤ)
    (δ : ℕ → ℝ) (hδpos : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    Tendsto (fun n ↦ contourIntegrand k₀ m₀ ((x : ℂ) + (sgn * δ n : ℝ) * I)) atTop
      (𝓝 (-sgn * ((x : ℂ) ^ ((k₀ : ℂ) + 1 / 2) * (1 - (x : ℂ) ^ 2) ^ ((m₀ : ℂ) + 1 / 2)))) := by
  let c : ℂ := (m₀ : ℂ) + 1 / 2
  let u : ℕ → ℂ := fun n ↦ (x : ℂ) + ((sgn * δ n : ℝ) : ℂ) * I
  let w : ℕ → ℂ := fun n ↦ (u n - 1) / u n
  have hu_tend : Tendsto u atTop (𝓝 (x : ℂ)) := by
    have h0 : Tendsto (fun n ↦ ((sgn * δ n : ℝ) : ℂ) * I) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ofReal_zero, zero_mul] using
        ((continuous_ofReal.tendsto 0).comp
          (by simpa [mul_zero] using hδ0.const_mul sgn)).mul_const I
    simpa [u] using tendsto_const_nhds.add h0
  have hxne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
  have hw_tend : Tendsto w atTop (𝓝 (-(((1 - x) / x : ℝ) : ℂ))) := by
    convert (hu_tend.sub tendsto_const_nhds).div hu_tend hxne using 2
    push_cast; field_simp [hxne]; ring
  have hcp_tend := w_cpow_tendsto (div_pos (sub_pos.mpr hx1) hx0) hw_tend hsgn (fun n ↦ by
    have hns : normSq ((x : ℂ) + (sgn * δ n : ℝ) * I) = x ^ 2 + (sgn * δ n) ^ 2 := by
      rw [normSq_apply]; simp [sq]
    have him : (w n).im = (sgn * δ n) / (x ^ 2 + (sgn * δ n) ^ 2) := by
      dsimp only [w, u]; rw [div_im, hns]; simp [sq]; ring
    rw [him, ← mul_div_assoc]
    exact div_pos (by rcases hsgn with rfl | rfl <;> nlinarith [hδpos n]) (by positivity)) c
  have hz_tend : Tendsto (fun n ↦ u n ^ (k₀ + m₀ + 1 : ℤ)) atTop
      (𝓝 ((x : ℂ) ^ (k₀ + m₀ + 1 : ℤ))) :=
    ((differentiableAt_zpow.mpr (Or.inl hxne)).continuousAt.tendsto).comp hu_tend
  have h1u_tend : Tendsto (fun n ↦ (1 + u n) ^ c) atTop (𝓝 ((1 + (x : ℂ)) ^ c)) :=
    ((continuousAt_cpow_const (by rw [mem_slitPlane_iff]; left; simp; linarith)).tendsto).comp
      (tendsto_const_nhds.add hu_tend)
  rw [show (fun n ↦ contourIntegrand k₀ m₀ ((x : ℂ) + (sgn * δ n : ℝ) * I)) =
      fun n ↦ exp (Real.pi * I * c) * u n ^ (k₀ + m₀ + 1 : ℤ) * w n ^ c * (1 + u n) ^ c from
    funext fun _ ↦ contourIntegrand_apply _ _ _]
  convert ((tendsto_const_nhds.mul hz_tend).mul hcp_tend).mul h1u_tend using 2
  have hexp_sgn : exp (Real.pi * I * c) * exp ((sgn : ℂ) * Real.pi * I * c) = -(sgn : ℂ) := by
    rw [← exp_add]; rcases hsgn with rfl | rfl
    · rw [show Real.pi * I * c + ((1 : ℝ) : ℂ) * Real.pi * I * c =
          (m₀ : ℤ) * (2 * Real.pi * I) + Real.pi * I by dsimp [c]; ring,
        exp_add, exp_int_mul_two_pi_mul_I, one_mul, exp_pi_mul_I]; norm_num
    · rw [show Real.pi * I * c + ((-1 : ℝ) : ℂ) * Real.pi * I * c = 0 by
          dsimp [c]; push_cast; ring, exp_zero]; norm_num
  have h1mx : (((1 - x) / x : ℝ) : ℂ) ^ c = ((1 - x : ℝ) : ℂ) ^ c * (x : ℂ) ^ (-c) := by
    rw [div_eq_mul_inv, ofReal_mul, mul_cpow_ofReal_nonneg (sub_nonneg.mpr hx1.le)
      (inv_nonneg.mpr hx0.le), ofReal_inv, inv_cpow_eq_ite, ite_eq_right_iff.mpr fun h ↦
      absurd (h.symm.trans (arg_ofReal_of_nonneg hx0.le)) Real.pi_ne_zero, cpow_neg]
  have hxz : (x : ℂ) ^ (k₀ + m₀ + 1 : ℤ) * (x : ℂ) ^ (-c) = (x : ℂ) ^ ((k₀ : ℂ) + 1 / 2) := by
    rw [← cpow_intCast, ← cpow_add _ _ hxne]; congr 1; dsimp [c]; push_cast; ring
  have h1mx2 : ((1 - x : ℝ) : ℂ) ^ c * (1 + (x : ℂ)) ^ c = (1 - (x : ℂ) ^ 2) ^ c := by
    rw [show (1 + (x : ℂ)) = ((1 + x : ℝ) : ℂ) by push_cast; rfl,
      ← mul_cpow_ofReal_nonneg (sub_nonneg.mpr hx1.le) (by linarith)]; congr 1; push_cast; ring
  rw [← hexp_sgn, ← hxz, ← h1mx2, h1mx]; ring

private lemma rect_line_mem_cutBall {δ : ℝ} (hδ8 : δ < 1 / 8)
    {u : ℂ} (hre : u.re ∈ Set.Icc (-δ) (1 + δ)) (him : u.im ∈ Set.Icc (-δ) δ)
    (hnz : u.im ≠ 0 ∨ u.re < 0 ∨ 1 < u.re) : u ∈ cutBall := by
  refine ⟨mem_ball_of_re_im_bounds (abs_lt.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩)
    (abs_lt.mpr ⟨by linarith [him.1], by linarith [him.2]⟩), ?_⟩
  rintro ⟨x, hx, hux⟩
  have him0 : u.im = 0 := by rw [← hux, ofReal_im]
  have hre0 : u.re = x := by rw [← hux, ofReal_re]
  rcases hnz with h | h | h <;> [exact h him0; linarith [hx.1]; linarith [hx.2]]

private lemma frontier_rect_mem_cutBall {δ : ℝ} (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8)
    {u : ℂ} (hu : u ∈ frontier (Rectangle (-(δ : ℂ) - I * (δ : ℂ))
      ((1 + δ : ℂ) + I * (δ : ℂ)))) : u ∈ cutBall := by
  rw [frontier_rectangle] at hu; rcases hu with ⟨hr, hi⟩ | ⟨hr, hi⟩
  · rw [Set.mem_preimage, Set.uIcc_of_le (by simp; linarith)] at hr
    simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, sub_im, neg_im,
      ofReal_im, mul_im, I_re, I_im, ofReal_re, add_im, one_im] at hi
    exact rect_line_mem_cutBall hδ8 (by simpa using hr)
      ⟨by rcases hi with h | h <;> linarith, by rcases hi with h | h <;> linarith⟩
      (Or.inl (by rcases hi with h | h <;> rw [h] <;> linarith))
  · simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, sub_re, neg_re,
      ofReal_re, mul_re, I_re, I_im, ofReal_im, add_re, one_re] at hr
    rw [Set.mem_preimage, Set.uIcc_of_le (by simp; linarith)] at hi
    exact rect_line_mem_cutBall hδ8 ⟨by rcases hr with h | h <;> linarith,
      by rcases hr with h | h <;> linarith⟩ (by simpa using hi)
      (Or.inr (by rcases hr with h | h <;> [left; right] <;> rw [h] <;> linarith))

private lemma contourP_eq_intervalIntegral_of_nonneg {k₀ m₀ : ℤ} (hk : 0 ≤ k₀) (hm : 0 ≤ m₀) :
    contourP k₀ m₀ =
      2 * ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ ((k₀ : ℂ) + 1 / 2) * (1 - (t : ℂ) ^ 2) ^ ((m₀ : ℂ) + 1 / 2) := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 10)
  have hδpos : ∀ n, 0 < δ n := fun n ↦ by positivity
  have hδ8 : ∀ n, δ n < 1 / 8 := fun n ↦ by
    dsimp [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let M : ℝ := (2 : ℝ) ^ ((k₀ : ℝ) + 1 / 2) * (2 : ℝ) ^ ((m₀ : ℝ) + 1 / 2) *
    (3 : ℝ) ^ ((m₀ : ℝ) + 1 / 2)
  let f := contourIntegrand k₀ m₀
  let f_lip (sgn : ℝ) (n : ℕ) (t : ℝ) : ℂ := f ((t : ℂ) + ((sgn * δ n : ℝ) : ℂ) * I)
  let g : ℝ → ℂ := fun t ↦
    2 * ((t : ℂ) ^ ((k₀ : ℂ) + 1 / 2) * (1 - (t : ℂ) ^ 2) ^ ((m₀ : ℂ) + 1 / 2))
  let F : ℕ → ℝ → ℂ := fun n t ↦ f_lip (-1) n t - f_lip 1 n t
  have hmem_h : ∀ n (sgn : ℝ), sgn = 1 ∨ sgn = -1 → ∀ {t : ℝ},
      t ∈ Set.Icc (-δ n) (1 + δ n) → (t : ℂ) + (sgn * δ n : ℝ) * I ∈ cutBall :=
    fun n sgn hsgn t ht ↦ rect_line_mem_cutBall (hδ8 n) (by simpa using ht) (by
      simp only [ofReal_mul, add_im, ofReal_im, mul_im, mul_re, ofReal_re, mul_zero, sub_zero,
        I_im, mul_one, zero_mul, add_zero, I_re, zero_add, Set.mem_Icc]
      rcases hsgn with rfl | rfl <;> exact ⟨by linarith [hδpos n], by linarith [hδpos n]⟩)
      (Or.inl (by rcases hsgn with rfl | rfl <;> simp [(hδpos n).ne']))
  have hcont_h : ∀ n (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
      ContinuousOn (f_lip sgn n) (Set.Icc (-δ n) (1 + δ n)) := fun n sgn hsgn ↦
    (differentiableOn_contourIntegrand k₀ m₀).continuousOn.comp
      (Continuous.continuousOn (by fun_prop)) fun t ht ↦ hmem_h n sgn hsgn ht
  have hsub01 : ∀ n, Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (-δ n) (1 + δ n) := fun n ↦
    Set.Icc_subset_Icc (by linarith [hδpos n]) (by linarith [hδpos n])
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioc 0 1)) := fun n ↦
    ((((hcont_h n (-1) (Or.inr rfl)).mono (hsub01 n)).sub
      ((hcont_h n 1 (Or.inl rfl)).mono (hsub01 n))).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_bound : ∀ n, ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 1)), ‖F n t‖ ≤ 2 * M := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hti : t ∈ Set.Icc (-δ n) (1 + δ n) :=
      ⟨by linarith [ht.1, hδpos n], by linarith [ht.2, hδpos n]⟩
    have hb : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ‖f_lip sgn n t‖ ≤ M := fun sgn hs ↦
      norm_contourIntegrand_le hk hm (hmem_h n sgn hs hti)
    exact (norm_sub_le _ _).trans ((add_le_add (hb (-1) (Or.inr rfl)) (hb 1 (Or.inl rfl))).trans_eq
      (two_mul M).symm)
  have hF_lim : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 1)), Tendsto (fun n ↦ F n t) atTop (𝓝 (g t)) := by
    have hIoo : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 1)), t ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬ t ≠ 1} = 0)] with t ht1 htioc
      exact ⟨htioc.1, lt_of_le_of_ne htioc.2 ht1⟩
    filter_upwards [hIoo] with t ht
    convert (tendsto_contourIntegrand_lip ht.1 ht.2 k₀ m₀ δ hδpos hδ0 (-1) (Or.inr rfl)).sub
      (tendsto_contourIntegrand_lip ht.1 ht.2 k₀ m₀ δ hδpos hδ0 1 (Or.inl rfl)) using 2
    dsimp [g]; push_cast; ring
  have hmain : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, F n t) atTop (𝓝 (∫ t in (0 : ℝ)..1, g t)) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M) hF_meas
      (integrable_const (2 * M)) hF_bound hF_lim
  have herr : ∀ n, ‖contourP k₀ m₀ - ∫ t in (0 : ℝ)..1, F n t‖ ≤ 8 * M * δ n := fun n ↦ by
    let z₀ : ℂ := -(δ n : ℂ) - I * (δ n : ℂ); let w₀ : ℂ := (1 + δ n : ℂ) + I * (δ n : ℂ)
    let hInt (a b sgn : ℝ) : ℂ := ∫ x in a..b, f_lip sgn n x
    let vInt (x₀ : ℝ) : ℂ := I • ∫ y in (-δ n)..(δ n), f ((x₀ : ℂ) + (y : ℂ) * I)
    have hP := contourP_eq_rectBoundary (hδpos n) (hδ8 n) k₀ m₀
    rw [integral_rectBoundary ((differentiableOn_contourIntegrand k₀ m₀).continuousOn.mono
      fun u hu ↦ frontier_rect_mem_cutBall (hδpos n) (hδ8 n) hu)] at hP
    have hzw : z₀.im = -δ n ∧ w₀.im = δ n ∧ z₀.re = -δ n ∧ w₀.re = 1 + δ n := by simp [z₀, w₀]
    rw [hzw.1, hzw.2.1, hzw.2.2.1, hzw.2.2.2] at hP
    have hseg : ∀ a b sgn : ℝ, a ≤ b → sgn = 1 ∨ sgn = -1 →
        Set.Icc a b ⊆ Set.Icc (-δ n) (1 + δ n) → ‖hInt a b sgn‖ ≤ M * (b - a) :=
      fun a b sgn hab hs hsub ↦ (intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
        fun x hx ↦ by rw [Set.uIoc_of_le hab] at hx
                      exact norm_contourIntegrand_le hk hm (hmem_h n sgn hs (hsub ⟨hx.1.le, hx.2⟩))
        ).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hab)])
    have hhor : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        ‖hInt (-δ n) (1 + δ n) sgn - hInt 0 1 sgn‖ ≤ 2 * M * δ n := fun sgn hs ↦ by
      have hii : ∀ a b, -δ n ≤ a → a ≤ b → b ≤ 1 + δ n →
          IntervalIntegrable (f_lip sgn n) volume a b := fun a b ha _ hb ↦
        ((hcont_h n sgn hs).mono (Set.uIcc_subset_Icc ⟨ha, by linarith⟩
          ⟨by linarith, hb⟩)).intervalIntegrable
      have h0 : -δ n ≤ 0 := by linarith [hδpos n]
      have h1 : (1 : ℝ) ≤ 1 + δ n := by linarith [hδpos n]
      have hsplit : hInt (-δ n) (1 + δ n) sgn - hInt 0 1 sgn =
          hInt (-δ n) 0 sgn + hInt 1 (1 + δ n) sgn := by
        dsimp only [hInt]
        rw [← intervalIntegral.integral_add_adjacent_intervals
            ((hii (-δ n) 0 le_rfl h0 (by linarith)).trans (hii 0 1 h0 zero_le_one h1))
            (hii 1 (1 + δ n) (by linarith) h1 le_rfl),
          ← intervalIntegral.integral_add_adjacent_intervals
            (hii (-δ n) 0 le_rfl h0 (by linarith)) (hii 0 1 h0 zero_le_one h1)]; ring
      rw [hsplit]; exact (norm_add_le _ _).trans (by
        linarith [hseg (-δ n) 0 sgn h0 hs (Set.Icc_subset_Icc le_rfl (by linarith)),
          hseg 1 (1 + δ n) sgn h1 hs (Set.Icc_subset_Icc (by linarith) le_rfl)])
    have hvert : ∀ x₀ : ℝ, x₀ ∈ Set.Icc (-δ n) (1 + δ n) → (x₀ < 0 ∨ 1 < x₀) →
        ‖vInt x₀‖ ≤ 2 * M * δ n := fun x₀ hx₀ hnz ↦ by
      dsimp only [vInt]; rw [norm_smul, norm_I, one_mul]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun y hy ↦ ?_).trans_eq ?_
      · rw [Set.uIoc_of_le (by linarith [hδpos n])] at hy
        exact norm_contourIntegrand_le hk hm (rect_line_mem_cutBall (hδ8 n) (by simpa using hx₀)
          (by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add, Set.mem_Icc]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
          (Or.inr (by simpa using hnz)))
      · rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith [hδpos n])]; ring
    have hI_F : ∫ t in (0 : ℝ)..1, F n t = hInt 0 1 (-1) - hInt 0 1 1 :=
      intervalIntegral.integral_sub
        (((hcont_h n (-1) (Or.inr rfl)).mono (hsub01 n)).intervalIntegrable_of_Icc zero_le_one)
        (((hcont_h n 1 (Or.inl rfl)).mono (hsub01 n)).intervalIntegrable_of_Icc zero_le_one)
    rw [show contourP k₀ m₀ - ∫ t in (0 : ℝ)..1, F n t =
        (hInt (-δ n) (1 + δ n) (-1) - hInt 0 1 (-1)) -
        (hInt (-δ n) (1 + δ n) 1 - hInt 0 1 1) + vInt (1 + δ n) - vInt (-δ n) by
      rw [hP, hI_F]; dsimp only [hInt, vInt, f_lip]
      simp only [neg_one_mul, one_mul, ofReal_neg]; ring]
    exact ((norm_sub_le _ _).trans <| add_le_add ((norm_add_le _ _).trans <| add_le_add
      ((norm_sub_le _ _).trans <| add_le_add (hhor (-1) (Or.inr rfl)) (hhor 1 (Or.inl rfl)))
      (hvert (1 + δ n) ⟨by linarith [hδpos n], le_rfl⟩ (Or.inr (by linarith [hδpos n]))))
      (hvert (-δ n) ⟨le_rfl, by linarith [hδpos n]⟩ (Or.inl (by linarith [hδpos n])))).trans
      (by linarith)
  have hconst : Tendsto (fun n ↦ contourP k₀ m₀ - ∫ t in (0 : ℝ)..1, F n t) atTop (𝓝 0) :=
    squeeze_zero_norm herr (by simpa using (tendsto_const_nhds.mul hδ0 :
      Tendsto (fun n ↦ (8 * M) * δ n) atTop (𝓝 ((8 * M) * 0))))
  have hlim_P : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, F n t) atTop (𝓝 (contourP k₀ m₀)) := by
    simpa using (tendsto_const_nhds (x := contourP k₀ m₀)).sub hconst
  rw [tendsto_nhds_unique hlim_P hmain, ← intervalIntegral.integral_const_mul]


private lemma contourP_eq_betaIntegral_of_nonneg {k₀ m₀ : ℤ} (hk : 0 ≤ k₀) (hm : 0 ≤ m₀) :
    contourP k₀ m₀ =
      Complex.betaIntegral (((k₀ : ℂ) + 1 / 2) / 2 + 1 / 2) (((m₀ : ℂ) + 1 / 2) + 1) := by
  rw [contourP_eq_intervalIntegral_of_nonneg hk hm, betaIntegral,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
  let G : ℝ → ℂ := fun x ↦
    (x : ℂ) ^ ((((k₀ : ℂ) + 1 / 2) / 2 + 1 / 2) - 1) * (1 - (x : ℂ)) ^ (((m₀ : ℂ) + 1 / 2 + 1) - 1)
  have hsub := integral_Icc_deriv_smul_of_deriv_nonneg (f := fun t : ℝ ↦ t ^ 2)
    (f' := fun t : ℝ ↦ 2 * t) (g := G) (a := 0) (b := 1) (by fun_prop)
    (fun t _ ↦ (hasDerivAt_pow 2 t).congr_deriv (by norm_num)) (fun t ht ↦ by linarith [ht.1])
    zero_le_one
  have heq : (∫ t in Set.Icc (0 : ℝ) 1, (2 * t) • G (t ^ 2)) = ∫ t in Set.Icc (0 : ℝ) 1,
      2 * ((t : ℂ) ^ ((k₀ : ℂ) + 1 / 2) * (1 - (t : ℂ) ^ 2) ^ ((m₀ : ℂ) + 1 / 2)) :=
    setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by
      rw [real_smul]; rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [mul_zero, ofReal_zero, zero_mul, zero_cpow (half_odd_ne_zero k₀), zero_mul, mul_zero]
      · dsimp only [G]
        rw [ofReal_pow, TauCeti.ofReal_pow_cpow ht0.le,
          show ((2 : ℕ) : ℂ) * ((((k₀ : ℂ) + 1 / 2) / 2 + 1 / 2) - 1) = (k₀ : ℂ) - 1 / 2 by
            push_cast; ring, show (m₀ : ℂ) + 1 / 2 + 1 - 1 = (m₀ : ℂ) + 1 / 2 by ring,
          ofReal_mul, ofReal_ofNat, mul_assoc (2 : ℂ) _, ← mul_assoc (t : ℂ) ((t : ℂ) ^ _),
          show (t : ℂ) * (t : ℂ) ^ ((k₀ : ℂ) - 1 / 2) = (t : ℂ) ^ ((k₀ : ℂ) + 1 / 2) from by
            conv_lhs => lhs; rw [← cpow_one (t : ℂ)]
            rw [← cpow_add _ _ (ofReal_ne_zero.mpr ht0.ne')]; congr 1; ring]
  simpa [G] using heq.symm.trans hsub

private lemma gamma_quarter_ne_zero (a : ℤ) : Gamma ((a : ℂ) / 2 + 1 / 4) ≠ 0 :=
  Gamma_ne_zero (quarter_ne_neg_nat a)

private lemma gamma_half_ne_zero (a : ℤ) : Gamma ((a : ℂ) + 1 / 2) ≠ 0 :=
  Gamma_ne_zero (half_ne_neg_nat a)

/-- Exact Beta/Gamma evaluation of `P(k, m)` for ALL integers `k₀, m₀ : ℤ`. -/
theorem contourP_eq_gamma (k₀ m₀ : ℤ) :
    contourP k₀ m₀ =
      Complex.Gamma ((m₀ : ℂ) + 3 / 2) * Complex.Gamma ((k₀ : ℂ) / 2 + 3 / 4) /
        Complex.Gamma ((k₀ : ℂ) / 2 + (m₀ : ℂ) + 9 / 4) := by
  let G : ℤ → ℤ → ℂ := fun a b ↦
    Gamma ((b : ℂ) + 3 / 2) * Gamma ((a : ℂ) / 2 + 3 / 4) / Gamma ((a : ℂ) / 2 + (b : ℂ) + 9 / 4)
  have hne : ∀ a b : ℤ, (a : ℂ) / 2 + (b : ℂ) + 9 / 4 ≠ 0 := fun a b ↦ by
    convert quarter_ne_zero (a + 2 * b + 4) using 1; push_cast; ring
  have hG_nonneg : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → contourP a b = G a b := fun a b ha hb ↦ by
    have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
    rw [contourP_eq_betaIntegral_of_nonneg ha hb, betaIntegral_eq_Gamma_mul_div _ _
      (by simp only [add_re, div_ofNat_re, intCast_re, one_div]; norm_num; linarith)
      (by simp only [add_re, intCast_re, one_div]; norm_num; linarith),
      show ((a : ℂ) + 1 / 2) / 2 + 1 / 2 = (a : ℂ) / 2 + 3 / 4 by ring,
      show (b : ℂ) + 1 / 2 + 1 = (b : ℂ) + 3 / 2 by ring,
      show (a : ℂ) / 2 + 3 / 4 + ((b : ℂ) + 3 / 2) = (a : ℂ) / 2 + (b : ℂ) + 9 / 4 by ring,
      mul_comm (Gamma ((a : ℂ) / 2 + 3 / 4))]
  have hG_rec_left : ∀ a b : ℤ,
      ((a : ℂ) + 3 / 2) * G a b = ((a : ℂ) + 2 * (b : ℂ) + 9 / 2) * G (a + 2) b := fun a b ↦ by
    dsimp only [G]
    rw [show ((a + 2 : ℤ) : ℂ) / 2 + 3 / 4 = ((a : ℂ) / 2 + 3 / 4) + 1 by push_cast; ring,
      show ((a + 2 : ℤ) : ℂ) / 2 + (b : ℂ) + 9 / 4 = ((a : ℂ) / 2 + (b : ℂ) + 9 / 4) + 1 by
        push_cast; ring,
      Gamma_add_one _ (by convert quarter_ne_zero (a + 1) using 1; push_cast; ring),
      Gamma_add_one _ (hne a b), show (a : ℂ) + 3 / 2 = 2 * ((a : ℂ) / 2 + 3 / 4) by ring,
      show (a : ℂ) + 2 * (b : ℂ) + 9 / 2 = 2 * ((a : ℂ) / 2 + (b : ℂ) + 9 / 4) by ring,
      mul_assoc 2 ((a : ℂ) / 2 + (b : ℂ) + 9 / 4),
      ← mul_div_assoc ((a : ℂ) / 2 + (b : ℂ) + 9 / 4), mul_div_mul_left _ _ (hne a b)]; ring
  have hG_rec_right : ∀ a b : ℤ,
      ((a : ℂ) + 2 * (b : ℂ) + 9 / 2) * G a (b + 1) = (2 * (b : ℂ) + 3) * G a b := fun a b ↦ by
    dsimp only [G]
    rw [show ((b + 1 : ℤ) : ℂ) + 3 / 2 = ((b : ℂ) + 3 / 2) + 1 by push_cast; ring,
      show (a : ℂ) / 2 + ((b + 1 : ℤ) : ℂ) + 9 / 4 = ((a : ℂ) / 2 + (b : ℂ) + 9 / 4) + 1 by
        push_cast; ring,
      Gamma_add_one _ (by convert half_odd_ne_zero (b + 1) using 1; push_cast; ring),
      Gamma_add_one _ (hne a b), show 2 * (b : ℂ) + 3 = 2 * ((b : ℂ) + 3 / 2) by ring,
      show (a : ℂ) + 2 * (b : ℂ) + 9 / 2 = 2 * ((a : ℂ) / 2 + (b : ℂ) + 9 / 4) by ring,
      mul_assoc 2 ((a : ℂ) / 2 + (b : ℂ) + 9 / 4),
      ← mul_div_assoc ((a : ℂ) / 2 + (b : ℂ) + 9 / 4), mul_div_mul_left _ _ (hne a b)]; ring
  have hrow : ∀ b : ℤ, 0 ≤ b → ∀ a : ℤ, contourP a b = G a b := fun b hb a ↦ by
    rcases le_or_gt 0 a with ha | ha
    · exact hG_nonneg a b ha hb
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 1 - a by omega)
      have hall : ∀ m : ℕ, contourP (1 - (m : ℤ)) b = G (1 - (m : ℤ)) b := fun m ↦ by
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          match m with
          | 0 => exact hG_nonneg 1 b (by omega) hb
          | 1 => exact hG_nonneg 0 b le_rfl hb
          | m + 2 =>
            have hL1 := contourP_recurrence_left (1 - ((m + 2 : ℕ) : ℤ)) b
            have hL2 := hG_rec_left (1 - ((m + 2 : ℕ) : ℤ)) b
            have hadd : (1 - ((m + 2 : ℕ) : ℤ)) + 2 = 1 - (m : ℤ) := by omega
            rw [hadd, ih m (by omega)] at hL1; rw [hadd] at hL2
            have hne0 : ((1 - ((m + 2 : ℕ) : ℤ) : ℤ) : ℂ) + 3 / 2 ≠ 0 := by
              convert half_odd_ne_zero (2 - ((m + 2 : ℕ) : ℤ)) using 1; push_cast; ring
            exact mul_left_cancel₀ hne0 (hL1.trans hL2.symm)
      simpa [show 1 - (n : ℤ) = a by omega] using hall n
  rcases le_or_gt 0 m₀ with hm | hm
  · exact hrow m₀ hm k₀
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m₀ by omega)
    have hall : ∀ m : ℕ, contourP k₀ (-(m : ℤ)) = G k₀ (-(m : ℤ)) := fun m ↦ by
      induction m with
      | zero => exact hrow 0 le_rfl k₀
      | succ m ih =>
        have hR1 := contourP_recurrence_right k₀ (-((m + 1 : ℕ) : ℤ))
        have hR2 := hG_rec_right k₀ (-((m + 1 : ℕ) : ℤ))
        have hadd : (-((m + 1 : ℕ) : ℤ)) + 1 = -(m : ℤ) := by omega
        rw [hadd, ih] at hR1; rw [hadd] at hR2
        have hne0 : 2 * ((-((m + 1 : ℕ) : ℤ) : ℤ) : ℂ) + 3 ≠ 0 := fun h ↦ by
          apply half_odd_ne_zero (-(m : ℤ)); push_cast at h ⊢; linear_combination (1 / 2 : ℂ) * h
        exact mul_left_cancel₀ hne0 (hR1.symm.trans hR2)
    simpa [show -(n : ℤ) = m₀ by omega] using hall n

private lemma exp_int_mul_pi_mul_I (n : ℤ) : exp ((n : ℂ) * (Real.pi * I)) = (-1 : ℂ) ^ n := by
  rw [show (n : ℂ) * (Real.pi * I) = (((n : ℝ) * Real.pi : ℝ) : ℂ) * I by push_cast; ring,
    exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_int_mul_pi, Real.sin_int_mul_pi]; simp

private lemma neg_one_zpow_eq_or (n : ℤ) : (-1 : ℂ) ^ n = 1 ∨ (-1 : ℂ) ^ n = -1 := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left; rw [← two_mul, zpow_mul]; simp
  · right; rw [zpow_add₀ (by norm_num), zpow_mul]; simp

private lemma one_add_exp_pi_I_half_ne_zero (k₀ : ℤ) :
    1 + exp (Real.pi * I * ((k₀ : ℂ) + 1 / 2)) ≠ 0 := by
  rw [show Real.pi * I * ((k₀ : ℂ) + 1 / 2) = (k₀ : ℂ) * (Real.pi * I) + Real.pi / 2 * I by ring,
    exp_add, exp_int_mul_pi_mul_I, exp_pi_div_two_mul_I]
  rcases neg_one_zpow_eq_or k₀ with hk0 | hk0 <;> rw [hk0] <;>
    intro h <;> have him := congrArg im h <;> simp at him

private lemma paper_trig_prefactor_eq_one (k₀ m₀ : ℤ) :
    let k : ℂ := (k₀ : ℂ) + 1 / 2; let m : ℂ := (m₀ : ℂ) + 1 / 2
    2 * exp (Real.pi * I * (m + k / 2 + 1 / 2)) * sin (Real.pi * (m + 1)) *
        sin (Real.pi * (k / 2 + 1 / 2)) / (exp (Real.pi * I * k) + 1) = 1 := by
  intro k m
  have hexpk : exp (Real.pi * I * k) + 1 ≠ 0 := by
    rw [add_comm]; exact one_add_exp_pi_I_half_ne_zero k₀
  have hsink : 2 * exp (Real.pi * I * (k / 2 + 1 / 2)) * sin (Real.pi * (k / 2 + 1 / 2)) /
      (exp (Real.pi * I * k) + 1) = I := by
    rw [sin, div_eq_iff hexpk]
    have hmul : exp (Real.pi * I * (k / 2 + 1 / 2)) *
        (exp (-(Real.pi * (k / 2 + 1 / 2)) * I) - exp (Real.pi * (k / 2 + 1 / 2) * I)) =
        1 + exp (Real.pi * I * k) := by
      rw [mul_sub, ← exp_add, ← exp_add,
        show Real.pi * I * (k / 2 + 1 / 2) + -(Real.pi * (k / 2 + 1 / 2)) * I = 0 by ring,
        show Real.pi * I * (k / 2 + 1 / 2) + Real.pi * (k / 2 + 1 / 2) * I =
          Real.pi * I * k + Real.pi * I by ring, exp_zero, exp_add, exp_pi_mul_I]; ring
    linear_combination I * hmul
  have hsinm : exp (Real.pi * I * m) * sin (Real.pi * (m + 1)) = -I := by
    have h1 : exp (Real.pi * I * m) = I * (-1 : ℂ) ^ m₀ := by
      rw [show Real.pi * I * m = (m₀ : ℂ) * (Real.pi * I) + Real.pi / 2 * I by dsimp [m]; ring,
        exp_add, exp_int_mul_pi_mul_I, exp_pi_div_two_mul_I]; ring
    have h2 : sin (Real.pi * (m + 1)) = -((-1 : ℂ) ^ m₀) := by
      rw [show Real.pi * (m + 1) = (((m₀ : ℝ) * Real.pi : ℝ) : ℂ) + (Real.pi + Real.pi / 2) by
          dsimp [m]; push_cast; ring, sin_add, ← ofReal_sin, ← ofReal_cos,
        Real.sin_int_mul_pi, Real.cos_int_mul_pi, sin_add, cos_pi, sin_pi, sin_pi_div_two]; simp
    rw [h1, h2]; rcases neg_one_zpow_eq_or m₀ with hm0 | hm0 <;> rw [hm0] <;> ring
  rw [show Real.pi * I * (m + k / 2 + 1 / 2) =
      Real.pi * I * m + Real.pi * I * (k / 2 + 1 / 2) by ring, exp_add,
    show 2 * (exp (Real.pi * I * m) * exp (Real.pi * I * (k / 2 + 1 / 2))) *
        sin (Real.pi * (m + 1)) * sin (Real.pi * (k / 2 + 1 / 2)) / (exp (Real.pi * I * k) + 1) =
      (exp (Real.pi * I * m) * sin (Real.pi * (m + 1))) *
        (2 * exp (Real.pi * I * (k / 2 + 1 / 2)) * sin (Real.pi * (k / 2 + 1 / 2)) /
          (exp (Real.pi * I * k) + 1)) by ring, hsinm, hsink]; simp

/-- Corrected trigonometric Gamma/Beta formula (`\label{form of sodd periods2}`, line 2411,
fixing `m + k/2 + 3/2` to `m + k/2 + 1/2`). -/
theorem contourP_eq_paper_trig (k₀ m₀ : ℤ) :
    let k : ℂ := (k₀ : ℂ) + 1 / 2
    let m : ℂ := (m₀ : ℂ) + 1 / 2
    contourP k₀ m₀ =
      2 * Complex.exp (Real.pi * Complex.I * (m + k / 2 + 1 / 2)) *
        Complex.sin (Real.pi * (m + 1)) * Complex.sin (Real.pi * (k / 2 + 1 / 2)) /
        (Complex.exp (Real.pi * Complex.I * k) + 1) *
        (Complex.Gamma (m + 1) * Complex.Gamma (k / 2 + 1 / 2) /
          Complex.Gamma (3 / 2 + k / 2 + m)) := by
  intro k m; rw [paper_trig_prefactor_eq_one k₀ m₀, one_mul, contourP_eq_gamma,
    show (m₀ : ℂ) + 3 / 2 = m + 1 by dsimp [m]; ring,
    show (k₀ : ℂ) / 2 + 3 / 4 = k / 2 + 1 / 2 by dsimp [k]; ring,
    show (k₀ : ℂ) / 2 + (m₀ : ℂ) + 9 / 4 = 3 / 2 + k / 2 + m by dsimp [k, m]; ring]

/-! ### Hypergeometric evaluation `P(k, m, n, A^2)` -/

/-- Four-parameter contour integral `P(k, m, n, A^2)` (`n : ℕ` representing `-n ≤ 0`). -/
noncomputable def contourP4 (k₀ m₀ : ℤ) (n : ℕ) (A2 : ℂ) : ℂ :=
  ∮ u in C(1 / 2, 3 / 4), contourIntegrand k₀ m₀ u * (1 - A2 * u ^ 2) ^ (-(n : ℤ))

theorem contourP4_def : contourP4 = fun (k₀ m₀ : ℤ) (n : ℕ) (A2 : ℂ) ↦
    ∮ u in C(1 / 2, 3 / 4), contourIntegrand k₀ m₀ u * (1 - A2 * u ^ 2) ^ (-(n : ℤ)) := by rfl

@[simp]
theorem contourP4_apply (k₀ m₀ : ℤ) (n : ℕ) (A2 : ℂ) : contourP4 k₀ m₀ n A2 =
    ∮ u in C(1 / 2, 3 / 4), contourIntegrand k₀ m₀ u * (1 - A2 * u ^ 2) ^ (-(n : ℤ)) := by rfl

private lemma choose_add_eq_ascPochhammer_div (m j : ℕ) : (Nat.choose (m + j) m : ℂ) =
    (ascPochhammer ℂ j).eval ((m + 1 : ℕ) : ℂ) / (j.factorial : ℂ) := by
  rw [ascPochhammer_nat_eq_natCast_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.choose_symm_add,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr j.factorial_ne_zero)]

private lemma gamma_quarter_add_nat (a : ℤ) (j : ℕ) :
    Gamma ((a : ℂ) / 2 + 1 / 4 + j) =
      (ascPochhammer ℂ j).eval ((a : ℂ) / 2 + 1 / 4) * Gamma ((a : ℂ) / 2 + 1 / 4) :=
  (div_eq_iff (gamma_quarter_ne_zero a)).mp (Gamma_add_nat_div_Gamma_eq _ (quarter_ne_neg_nat a))

/-- Exact hypergeometric representation of `contourP4` for `‖A2‖ < 16 / 25`. -/
theorem contourP4_eq_contourP_mul_hypergeometric (k₀ m₀ : ℤ) (n : ℕ) {A2 : ℂ}
    (hA2 : ‖A2‖ < 16 / 25) :
    contourP4 k₀ m₀ n A2 =
      contourP k₀ m₀ *
        ₂F₁ (n : ℂ) ((k₀ : ℂ) / 2 + 3 / 4) ((k₀ : ℂ) / 2 + (m₀ : ℂ) + 9 / 4) A2 := by
  rcases n with _ | m
  · have hF0 : ₂F₁ (0 : ℂ) ((k₀ : ℂ) / 2 + 3 / 4) ((k₀ : ℂ) / 2 + (m₀ : ℂ) + 9 / 4) A2 = 1 := by
      rw [ordinaryHypergeometric_eq_tsum]; simp_rw [fun j : ℕ ↦ show ((j.factorial : ℂ)⁻¹ *
        (ascPochhammer ℂ j).eval 0 * (ascPochhammer ℂ j).eval ((k₀ : ℂ) / 2 + 3 / 4) *
        ((ascPochhammer ℂ j).eval ((k₀ : ℂ) / 2 + (m₀ : ℂ) + 9 / 4))⁻¹) • A2 ^ j =
        if j = 0 then 1 else 0 from by rcases j with _ | j <;> simp [ascPochhammer_succ_left],
        tsum_ite_eq]
    rw [contourP4_apply]; simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    rw [hF0, mul_one, contourP_def]
  · obtain ⟨C, hC⟩ := (isCompact_sphere (1 / 2 : ℂ) (3 / 4)).exists_bound_of_continuousOn
      (continuousOn_contourIntegrand_sphere k₀ m₀)
    let C' : ℝ := max C 0; let r : ℝ := (25 / 16 : ℝ) * ‖A2‖
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hsphere_u : ∀ u ∈ Metric.sphere (1 / 2 : ℂ) (3 / 4), ‖u‖ ≤ 5 / 4 ∧ u ≠ 0 := fun u hu ↦ by
      rw [Metric.mem_sphere, dist_eq_norm] at hu
      exact ⟨(norm_add_le (u - 1 / 2) (1 / 2) |>.trans' (by rw [sub_add_cancel])).trans
        (by rw [hu]; norm_num), fun h0 ↦ by subst h0; norm_num at hu⟩
    have hAu_bound : ∀ u ∈ Metric.sphere (1 / 2 : ℂ) (3 / 4), ‖A2 * u ^ 2‖ ≤ r := fun u hu ↦ by
      rw [norm_mul, norm_pow]; exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (hsphere_u u hu).1 2) (norm_nonneg _)).trans_eq (by dsimp [r]; ring)
    have hfps := one_div_one_sub_pow_hasFPowerSeriesOnBall_zero m
    have hr_eb : (r : ℂ) ∈ Metric.eball 0 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one, norm_real,
        Real.norm_of_nonneg hr0]; exact hr1
    have hsum_r : Summable fun j : ℕ ↦ (Nat.choose (m + j) m : ℝ) * r ^ j := by
      simpa [abs_of_nonneg hr0, mul_comm] using (hfps.hasSum hr_eb).summable.norm
    let g : ℕ → ℂ → ℂ := fun j u ↦
      contourIntegrand k₀ m₀ u * ((Nat.choose (m + j) m : ℂ) * A2 ^ j * u ^ (2 * j))
    have hg_bound : ∀ j u, u ∈ Metric.sphere (1 / 2 : ℂ) (3 / 4) →
        ‖g j u‖ ≤ C' * (Nat.choose (m + j) m : ℝ) * r ^ j := fun j u hu ↦ by
      rw [show ‖g j u‖ = ‖contourIntegrand k₀ m₀ u‖ *
          ((Nat.choose (m + j) m : ℝ) * ‖A2 * u ^ 2‖ ^ j) from by
        dsimp [g]; rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow,
          pow_mul, mul_assoc _ (‖A2‖ ^ j), ← mul_pow, ← norm_pow _ 2, ← norm_mul], mul_assoc]
      exact mul_le_mul ((hC u hu).trans (le_max_left _ _)) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hAu_bound u hu) j) (Nat.cast_nonneg _))
        (by positivity) (le_max_right _ _)
    have hg_tsum : ∀ u ∈ Metric.sphere (1 / 2 : ℂ) (3 / 4), (∑' j : ℕ, g j u) =
        contourIntegrand k₀ m₀ u * (1 - A2 * u ^ 2) ^ (-((m + 1 : ℕ) : ℤ)) := fun u hu ↦ by
      have hu_eb : A2 * u ^ 2 ∈ Metric.eball 0 1 := by
        rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
        exact (hAu_bound u hu).trans_lt hr1
      have hval := (hfps.hasSum hu_eb).tsum_eq
      simp only [FormalMultilinearSeries.ofScalars_apply_eq, zero_add, smul_eq_mul] at hval
      dsimp only [g]; rw [tsum_mul_left, zpow_neg, zpow_natCast, ← one_div, ← hval]
      congr 1; exact tsum_congr fun j ↦ by rw [mul_pow, ← pow_mul, mul_assoc]
    have hcont_g : ∀ j, ContinuousOn (g j) (Metric.sphere (1 / 2 : ℂ) (3 / 4)) := fun j ↦
      (continuousOn_contourIntegrand_sphere k₀ m₀).mul (Continuous.continuousOn (by fun_prop))
    have htend := (tendstoUniformlyOn_tsum_nat (hsum_r.mul_left C') fun j u hu ↦
      (hg_bound j u hu).trans_eq (mul_assoc _ _ _)).tendsto_circleIntegral_of_continuousOn
      (by norm_num) (Eventually.of_forall fun _ ↦ continuousOn_finsetSum _ fun j _ ↦ hcont_g j)
    rw [circleIntegral.integral_congr (by norm_num) hg_tsum] at htend
    simp_rw [fun _ ↦ circleIntegral.integral_fun_sum (c := (1 / 2 : ℂ)) (R := (3 / 4 : ℝ))
      fun j _ ↦ (hcont_g j).circleIntegrable (by norm_num)] at htend
    have hsum_P4 := (hasSum_iff_tendsto_nat_of_summable_norm (Summable.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun j ↦ (circleIntegral.norm_integral_le_of_norm_le_const
        (by norm_num) fun u hu ↦ hg_bound j u hu).trans_eq (by ring))
      ((hsum_r.mul_left C').mul_left (2 * Real.pi * (3 / 4))))).mpr htend
    have hterm_eq : ∀ j : ℕ, (∮ u in C(1 / 2, 3 / 4), g j u) = contourP k₀ m₀ *
        ((((j.factorial : ℂ)⁻¹ * (ascPochhammer ℂ j).eval ((m + 1 : ℕ) : ℂ) *
          (ascPochhammer ℂ j).eval ((k₀ : ℂ) / 2 + 3 / 4) *
          ((ascPochhammer ℂ j).eval ((k₀ : ℂ) / 2 + (m₀ : ℂ) + 9 / 4))⁻¹) • A2 ^ j)) := fun j ↦ by
      have hcongr : (∮ u in C(1 / 2, 3 / 4), g j u) =
          (Nat.choose (m + j) m : ℂ) * A2 ^ j * contourP (k₀ + 2 * (j : ℤ)) m₀ := by
        rw [contourP_def, ← circleIntegral.integral_const_mul]
        refine circleIntegral.integral_congr (by norm_num) fun u hu ↦ ?_
        dsimp only [g]; simp only [contourIntegrand_apply]
        rw [show u ^ (k₀ + 2 * (j : ℤ) + m₀ + 1 : ℤ) = u ^ (2 * j) * u ^ (k₀ + m₀ + 1 : ℤ) from by
          rw [← zpow_natCast, ← zpow_add₀ (hsphere_u u hu).2]; congr 1; omega]; ring
      have hP_shift : contourP (k₀ + 2 * (j : ℤ)) m₀ = contourP k₀ m₀ *
          ((ascPochhammer ℂ j).eval ((k₀ : ℂ) / 2 + 3 / 4) *
            ((ascPochhammer ℂ j).eval ((k₀ : ℂ) / 2 + (m₀ : ℂ) + 9 / 4))⁻¹) := by
        have h1 := gamma_quarter_add_nat (k₀ + 1) j
        have h2 := gamma_quarter_add_nat (k₀ + 2 * m₀ + 4) j
        rw [show ((k₀ + 1 : ℤ) : ℂ) / 2 + 1 / 4 = (k₀ : ℂ) / 2 + 3 / 4 by push_cast; ring] at h1
        rw [show ((k₀ + 2 * m₀ + 4 : ℤ) : ℂ) / 2 + 1 / 4 =
          (k₀ : ℂ) / 2 + (m₀ : ℂ) + 9 / 4 by push_cast; ring] at h2
        rw [contourP_eq_gamma, contourP_eq_gamma,
          show ((k₀ + 2 * (j : ℤ) : ℤ) : ℂ) / 2 + 3 / 4 = ((k₀ : ℂ) / 2 + 3 / 4) + j by
            push_cast; ring,
          show ((k₀ + 2 * (j : ℤ) : ℤ) : ℂ) / 2 + (m₀ : ℂ) + 9 / 4 =
            ((k₀ : ℂ) / 2 + (m₀ : ℂ) + 9 / 4) + j by push_cast; ring,
          h1, h2, ← div_eq_mul_inv, div_mul_div_comm]; congr 1 <;> ring
      rw [hcongr, hP_shift, choose_add_eq_ascPochhammer_div, smul_eq_mul]; ring
    simp_rw [hterm_eq] at hsum_P4
    rw [contourP4_apply, ← hsum_P4.tsum_eq, tsum_mul_left, ordinaryHypergeometric_eq_tsum]

/-- Verbatim Pochhammer contour identity (`\label{leadingperiod2}`, line 2395). -/
theorem contourP4_eq_paper_pochhammer (k₀ m₀ : ℤ) (n : ℕ) {A2 : ℂ} (hA2 : ‖A2‖ < 16 / 25) :
    let k : ℂ := (k₀ : ℂ) + 1 / 2
    let m : ℂ := (m₀ : ℂ) + 1 / 2
    contourP4 k₀ m₀ n A2 =
      Complex.exp (Real.pi * Complex.I * (1 / 2 + k / 2 + m)) * 4 * (Real.pi : ℂ) ^ 2 *
          ₂F₁ (n : ℂ) (k / 2 + 1 / 2) (3 / 2 + k / 2 + m) A2 /
        (2 * (1 + Complex.exp (Real.pi * Complex.I * k)) *
          Complex.Gamma (1 / 2 - k / 2) * Complex.Gamma (-m) *
          Complex.Gamma (3 / 2 + k / 2 + m)) := by
  intro k m
  have href1 : Gamma (k / 2 + 1 / 2) * Gamma (1 / 2 - k / 2) =
      (Real.pi : ℂ) / sin (Real.pi * (k / 2 + 1 / 2)) := by
    rw [show 1 / 2 - k / 2 = 1 - (k / 2 + 1 / 2) by ring, Gamma_mul_Gamma_one_sub]
  have href2 : Gamma (m + 1) * Gamma (-m) = (Real.pi : ℂ) / sin (Real.pi * (m + 1)) := by
    rw [show -m = 1 - (m + 1) by ring, Gamma_mul_Gamma_one_sub]
  have hg1 : Gamma (1 / 2 - k / 2) ≠ 0 := by
    convert gamma_quarter_ne_zero (-k₀) using 2; dsimp [k]; push_cast; ring
  have hg2 : Gamma (-m) ≠ 0 := by
    convert gamma_half_ne_zero (-m₀ - 1) using 2; dsimp [m]; push_cast; ring
  have hg3 : Gamma (3 / 2 + k / 2 + m) ≠ 0 := by
    convert gamma_quarter_ne_zero (k₀ + 2 * m₀ + 4) using 2; dsimp [k, m]; push_cast; ring
  have hsin1 : sin (Real.pi * (k / 2 + 1 / 2)) ≠ 0 := fun h ↦ by
    rw [h, div_zero, mul_eq_zero] at href1
    exact href1.elim (by convert gamma_quarter_ne_zero (k₀ + 1) using 2; dsimp [k]; push_cast; ring)
      hg1
  have hsin2 : sin (Real.pi * (m + 1)) ≠ 0 := fun h ↦ by
    rw [h, div_zero, mul_eq_zero] at href2
    refine href2.elim (fun h0 ↦ ?_) hg2
    exact gamma_half_ne_zero (m₀ + 1) (by convert h0 using 2; dsimp [m]; push_cast; ring)
  have hGmul : Gamma (m + 1) * Gamma (k / 2 + 1 / 2) = (Real.pi : ℂ) ^ 2 /
      (sin (Real.pi * (m + 1)) * sin (Real.pi * (k / 2 + 1 / 2)) * Gamma (1 / 2 - k / 2) *
        Gamma (-m)) := by
    rw [eq_div_of_mul_eq hg2 href2, eq_div_of_mul_eq hg1 href1]
    field_simp [hsin1, hsin2, hg1, hg2]
  have htrig : 2 * exp (Real.pi * I * (1 / 2 + k / 2 + m)) *
      (sin (Real.pi * (m + 1)) * sin (Real.pi * (k / 2 + 1 / 2))) = 1 + exp (Real.pi * I * k) := by
    have hp := paper_trig_prefactor_eq_one k₀ m₀; dsimp only at hp
    rw [add_comm (exp (Real.pi * I * ((k₀ : ℂ) + 1 / 2))) 1] at hp
    have hq := (div_eq_iff (one_add_exp_pi_I_half_ne_zero k₀)).mp hp
    dsimp only [k, m]; rw [show 1 / 2 + ((k₀ : ℂ) + 1 / 2) / 2 + ((m₀ : ℂ) + 1 / 2) =
      (m₀ : ℂ) + 1 / 2 + ((k₀ : ℂ) + 1 / 2) / 2 + 1 / 2 by ring]; linear_combination hq
  have halg : ∀ a b g1 g2 d e f : ℂ, b ≠ 0 → g1 ≠ 0 → g2 ≠ 0 → d ≠ 0 → e ≠ 0 →
      (a / (b * g1 * g2) / d) * f = (e * 4 * a * f) / (2 * (2 * e * b) * g1 * g2 * d) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by field_simp; ring
  rw [contourP4_eq_contourP_mul_hypergeometric k₀ m₀ n hA2, contourP_eq_gamma,
    show ((m₀ : ℂ) + 3 / 2) = m + 1 by dsimp [m]; ring,
    show ((k₀ : ℂ) / 2 + 3 / 4) = k / 2 + 1 / 2 by dsimp [k]; ring,
    show ((k₀ : ℂ) / 2 + (m₀ : ℂ) + 9 / 4) = 3 / 2 + k / 2 + m by dsimp [k, m]; ring, hGmul,
    halg _ _ _ _ _ (exp (Real.pi * I * (1 / 2 + k / 2 + m))) _ (mul_ne_zero hsin2 hsin1)
      hg1 hg2 hg3 (exp_ne_zero _), htrig]

/-- Leading period `q α_0 = q A^{3/2} ν ₂F₁(1, 1/4; 7/4; A^2)` (`\label{leadingperiod2}`, L2398)
for `‖A^2‖ < 16 / 25`. -/
theorem leading_alpha0_eq_hypergeometric (q A : ℂ) (hA2 : ‖A ^ 2‖ < 16 / 25) :
    (q * A ^ (3 / 2 : ℂ) / 2) * contourP4 (-1) 0 1 (A ^ 2) =
      q * A ^ (3 / 2 : ℂ) * wkbNu * ₂F₁ 1 (1 / 4 : ℂ) (7 / 4 : ℂ) (A ^ 2) := by
  rw [contourP4_eq_contourP_mul_hypergeometric (-1) 0 1 hA2, contourP_eq_gamma, wkbNu_def]
  norm_num; ring

/-- Branch match for `m = 0` on real `A > 0`, `u > 1` with `A^2 = 1 - s^2`:
`-I * wkbSneg1Branch s` reproduces the `+` integrand of `\label{leadingperiod2}` (line 2385). -/
theorem leading_alpha0_integrand_branch_match {s : ℂ} {A u : ℝ} (hA : 0 < A) (hu : 1 < u)
    (hA2 : (A : ℂ) ^ 2 = 1 - s ^ 2) :
    (A : ℂ) * (-Complex.I * wkbSneg1Branch s ((A : ℂ) * (u : ℂ))) =
      ((A : ℂ) ^ (3 / 2 : ℂ) / 2) * contourIntegrand (-1) 0 (u : ℂ) *
        (1 - (A : ℂ) ^ 2 * (u : ℂ) ^ 2) ^ (-(1 : ℤ)) := by
  have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hA0 : (A : ℂ) ≠ 0 := ofReal_ne_zero.mpr hA.ne'
  have hnum : (((A : ℂ) * (u : ℂ)) ^ 2 - (1 - s ^ 2)) ^ (1 / 2 : ℂ) =
      (A : ℂ) * ((u ^ 2 - 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
    rw [← hA2, real_mul_sq_sub_sq_cpow hA.le hu.le]; norm_num
  have hcut : contourIntegrand (-1) 0 (u : ℂ) =
      I * (((u ^ 2 - 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) / (u : ℂ) ^ (1 / 2 : ℂ)) := by
    simp only [contourIntegrand_apply, Int.cast_zero, show (-1 : ℤ) + 0 + 1 = 0 by omega,
      zpow_zero, mul_one, zero_add]
    rw [show Real.pi * I * (1 / 2 : ℂ) = Real.pi / 2 * I by ring, exp_pi_div_two_mul_I,
      mul_assoc I, div_sub_one_mul_one_add_cpow hu, cpow_neg, ← div_eq_mul_inv]
  have hA32 : (A : ℂ) ^ (3 / 2 : ℂ) * (A : ℂ) ^ (1 / 2 : ℂ) = (A : ℂ) ^ 2 := by
    rw [← cpow_add _ _ hA0, show (3 / 2 : ℂ) + 1 / 2 = (2 : ℕ) by norm_num, cpow_natCast]
  rw [wkbSneg1Branch_apply, hnum, mul_cpow_ofReal_nonneg hA.le (by linarith) (1 / 2 : ℂ), hcut,
    zpow_neg_one, show ((A : ℂ) * (u : ℂ)) ^ 2 - 1 = -(1 - (A : ℂ) ^ 2 * (u : ℂ) ^ 2) by ring]
  by_cases hAu1 : 1 - (A : ℂ) ^ 2 * (u : ℂ) ^ 2 = 0
  · simp [hAu1]
  · field_simp [cpow_ne_zero_iff.mpr (Or.inl hA0), cpow_ne_zero_iff.mpr (Or.inl hu0), hAu1]
    rw [mul_assoc _ ((A : ℂ) ^ (1 / 2 : ℂ)), mul_comm ((A : ℂ) ^ (1 / 2 : ℂ)), hA32]; ring_nf


/-! ### Part 2: Finite Laurent expansion of `α_m` (`m ≥ 1`) -/

private lemma evalBivarPoly_eq_double_sum (P : Polynomial (Polynomial ℚ)) (X Y : ℂ) :
    evalBivarPoly P X Y = ∑ r ∈ Finset.range (P.natDegree + 1),
      ∑ b ∈ Finset.range ((P.coeff r).natDegree + 1),
        (((P.coeff r).coeff b : ℚ) : ℂ) * X ^ b * Y ^ r := by
  rw [evalBivarPoly_def]; dsimp only; rw [Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ by simp only [eq_ratCast]

/-- Single-valued `C(1/2, 3/4)` cut integrand for `A * S_{odd, 2m-1}(A u)` (`m ≥ 1`). -/
noncomputable def wkbCutSOddA (m : ℕ) (A u : ℂ) : ℂ :=
  A ^ (3 / 2 : ℂ) * ∑ r ∈ Finset.range ((wkbPoly (2 * m - 1)).natDegree + 1),
    ∑ b ∈ Finset.range (((wkbPoly (2 * m - 1)).coeff r).natDegree + 1),
      ((((wkbPoly (2 * m - 1)).coeff r).coeff b : ℚ) : ℂ) *
        A ^ (2 * ((r + b - 2 * m : ℕ) : ℤ) - 3 * (m : ℤ)) *
        contourIntegrand (2 * (r : ℤ) - (m : ℤ) - 1) (-(3 * (m : ℤ))) u

theorem wkbCutSOddA_def : wkbCutSOddA = fun m A u ↦
    A ^ (3 / 2 : ℂ) * ∑ r ∈ Finset.range ((wkbPoly (2 * m - 1)).natDegree + 1),
      ∑ b ∈ Finset.range (((wkbPoly (2 * m - 1)).coeff r).natDegree + 1),
        ((((wkbPoly (2 * m - 1)).coeff r).coeff b : ℚ) : ℂ) *
          A ^ (2 * ((r + b - 2 * m : ℕ) : ℤ) - 3 * (m : ℤ)) *
          contourIntegrand (2 * (r : ℤ) - (m : ℤ) - 1) (-(3 * (m : ℤ))) u := by rfl

@[simp] theorem wkbCutSOddA_apply (m : ℕ) (A u : ℂ) : wkbCutSOddA m A u =
    A ^ (3 / 2 : ℂ) * ∑ r ∈ Finset.range ((wkbPoly (2 * m - 1)).natDegree + 1),
      ∑ b ∈ Finset.range (((wkbPoly (2 * m - 1)).coeff r).natDegree + 1),
        ((((wkbPoly (2 * m - 1)).coeff r).coeff b : ℚ) : ℂ) *
          A ^ (2 * ((r + b - 2 * m : ℕ) : ℤ) - 3 * (m : ℤ)) *
          contourIntegrand (2 * (r : ℤ) - (m : ℤ) - 1) (-(3 * (m : ℤ))) u := by rfl

/-- Exact Laurent coefficient `c_{m, 2m - k'}` (`0 ≤ k' < 2m`) for `wkbCutSOddA`. -/
noncomputable def wkbAlphaTermCoeff (m k' : ℕ) : ℂ :=
  ∑ r ∈ Finset.range ((wkbPoly (2 * m - 1)).natDegree + 1),
    ∑ b ∈ Finset.range (((wkbPoly (2 * m - 1)).coeff r).natDegree + 1),
      if r + b = 2 * m + k' then ((((wkbPoly (2 * m - 1)).coeff r).coeff b : ℚ) : ℂ) *
        contourP (2 * (r : ℤ) - (m : ℤ) - 1) (-(3 * (m : ℤ))) else 0

theorem wkbAlphaTermCoeff_def : wkbAlphaTermCoeff = fun m k' ↦
    ∑ r ∈ Finset.range ((wkbPoly (2 * m - 1)).natDegree + 1),
      ∑ b ∈ Finset.range (((wkbPoly (2 * m - 1)).coeff r).natDegree + 1),
        if r + b = 2 * m + k' then ((((wkbPoly (2 * m - 1)).coeff r).coeff b : ℚ) : ℂ) *
          contourP (2 * (r : ℤ) - (m : ℤ) - 1) (-(3 * (m : ℤ))) else 0 := by rfl

@[simp] theorem wkbAlphaTermCoeff_apply (m k' : ℕ) : wkbAlphaTermCoeff m k' =
    ∑ r ∈ Finset.range ((wkbPoly (2 * m - 1)).natDegree + 1),
      ∑ b ∈ Finset.range (((wkbPoly (2 * m - 1)).coeff r).natDegree + 1),
        if r + b = 2 * m + k' then ((((wkbPoly (2 * m - 1)).coeff r).coeff b : ℚ) : ℂ) *
          contourP (2 * (r : ℤ) - (m : ℤ) - 1) (-(3 * (m : ℤ))) else 0 := by rfl

/-- Signed Laurent coefficient for the physical `-I * wkbSneg1Branch` branch. -/
noncomputable def wkbAlphaLaurentCoeff (m k' : ℕ) : ℂ := -wkbAlphaTermCoeff m k'

theorem wkbAlphaLaurentCoeff_def :
    wkbAlphaLaurentCoeff = fun m k' ↦ -wkbAlphaTermCoeff m k' := by rfl

@[simp] theorem wkbAlphaLaurentCoeff_apply (m k' : ℕ) :
    wkbAlphaLaurentCoeff m k' = -wkbAlphaTermCoeff m k' := by rfl

/-- Exact equality on `u > 1`, `A > 0` between `wkbCutSOddA` and `A * S_{odd, 2m-1}(A u)`. -/
theorem wkbCutSOddA_eq_mul_wkbOdd_of_real_gt_one {s : ℂ} {A u : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hA : 0 < A) (hu : 1 < u) (hA2 : (A : ℂ) ^ 2 = 1 - s ^ 2)
    (hAu_ne : ((A : ℂ) * (u : ℂ)) ^ 2 ≠ 1) :
    (A : ℂ) * wkbOdd scalarV2 (fun w ↦ Complex.I * wkbSneg1Branch s w) (2 * m)
        ((A : ℂ) * (u : ℂ)) =
      wkbCutSOddA m (A : ℂ) (u : ℂ) := by
  have hbranch : (A : ℂ) * (u : ℂ) ∈ wkbBranchDomain s := by
    rw [mem_wkbBranchDomain_iff, mem_slitPlane_iff, mem_slitPlane_iff]
    refine ⟨Or.inl (by simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]; positivity),
      Or.inl ?_, hAu_ne⟩
    rw [← hA2, show ((A : ℂ) * (u : ℂ)) ^ 2 - (A : ℂ) ^ 2 = ((A ^ 2 * (u ^ 2 - 1) : ℝ) : ℂ) by
      push_cast; ring]
    exact mul_pos (sq_pos_of_pos hA) (by nlinarith)
  rw [wkbOdd_even_idx, show 2 * m = (2 * m - 1) + 1 by omega,
    wkbPlus_i_mul_branch_eq (2 * m - 1) (by omega) hbranch, ← hA2, evalBivarPoly_eq_double_sum]
  have hnegI : (-I) ^ (2 * m - 1) = I * (-1 : ℂ) ^ m := by
    rcases m with _ | m'; · omega
    rw [show 2 * (m' + 1) - 1 = 2 * m' + 1 by omega, pow_succ, pow_mul,
      show (-I) ^ 2 = -1 by ring_nf; simp, pow_succ]; ring
  have hexpI : exp (Real.pi * I * (-(3 * (m : ℤ) : ℂ) + 1 / 2)) = I * (-1 : ℂ) ^ m := by
    rw [show Real.pi * I * (-(3 * (m : ℤ) : ℂ) + 1 / 2) =
        ((-(3 * (m : ℤ)) : ℤ) : ℂ) * (Real.pi * I) + Real.pi / 2 * I by push_cast; ring,
      exp_add, exp_int_mul_pi_mul_I, exp_pi_div_two_mul_I,
      show -(3 * (m : ℤ)) = -((3 * m : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      show 3 * m = m + 2 * m by omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rcases neg_one_pow_eq_or ℂ m with h1 | h1 <;> rw [h1] <;> ring
  have hA0 : (A : ℂ) ≠ 0 := ofReal_ne_zero.mpr hA.ne'
  have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hu2m1 : ((u ^ 2 - 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by nlinarith)
  have h2m : ((2 * m - 1 : ℕ) : ℂ) = 2 * (m : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
  have hzpow : ((A : ℂ) * (u : ℂ)) ^ (1 + ((2 * m - 1 : ℕ) : ℂ) / 2) =
      (A : ℂ) ^ ((m : ℂ) + 1 / 2) * (u : ℂ) ^ ((m : ℂ) + 1 / 2) := by
    rw [mul_cpow_ofReal_nonneg hA.le (by linarith), h2m]; ring_nf
  have hDzpow : (((A : ℂ) * (u : ℂ)) ^ 2 - (A : ℂ) ^ 2) ^ (1 + 3 * ((2 * m - 1 : ℕ) : ℂ) / 2) =
      (A : ℂ) ^ (6 * (m : ℂ) - 1) * ((u ^ 2 - 1 : ℝ) : ℂ) ^ (3 * (m : ℂ) - 1 / 2) := by
    rw [real_mul_sq_sub_sq_cpow hA.le hu.le, h2m]; ring_nf
  rw [hnegI, mul_div_assoc', Finset.mul_sum, Finset.mul_sum, Finset.sum_div,
    wkbCutSOddA_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hcoeff : ((wkbPoly (2 * m - 1)).coeff r).coeff b = 0
  · simp [hcoeff]
  · obtain ⟨hlo, _, _⟩ := wkbPoly_odd_order_totalDegBounds hm hcoeff
    have hAexp : (A : ℂ) * (((A : ℂ) ^ 2) ^ b * (((A : ℂ) * (u : ℂ)) ^ 2) ^ r) =
        (A : ℂ) ^ (3 / 2 : ℂ) * (A : ℂ) ^ (2 * ((r + b - 2 * m : ℕ) : ℤ) - 3 * (m : ℤ)) *
          (u : ℂ) ^ (2 * r) * ((A : ℂ) ^ ((m : ℂ) + 1 / 2) * (A : ℂ) ^ (6 * (m : ℂ) - 1)) := by
      have h1 := wkbPoly_odd_order_A_exponent_cpow hA0 hm hlo
      have hcast : ((2 * ((r + b - 2 * m : ℕ) : ℤ) - 3 * (m : ℤ) : ℤ) : ℂ) =
          2 * ((r + b - 2 * m : ℕ) : ℂ) - 3 * (m : ℂ) := by push_cast; rfl
      rw [show (A : ℂ) * (((A : ℂ) ^ 2) ^ b * (((A : ℂ) * (u : ℂ)) ^ 2) ^ r) =
          (A : ℂ) ^ (2 * r + 2 * b + 1 : ℕ) * (u : ℂ) ^ (2 * r) by ring,
        ← cpow_natCast (A : ℂ), ← cpow_add _ _ hA0, ← cpow_intCast (A : ℂ), hcast, ← h1,
        mul_right_comm _ ((u : ℂ) ^ (2 * r)), ← cpow_add _ _ hA0, h2m]; congr 2; push_cast; ring
    have hucut : contourIntegrand (2 * (r : ℤ) - (m : ℤ) - 1) (-(3 * (m : ℤ))) (u : ℂ) =
        I * (-1 : ℂ) ^ m * (u : ℂ) ^ (2 * r) /
          ((u : ℂ) ^ ((m : ℂ) + 1 / 2) * ((u ^ 2 - 1 : ℝ) : ℂ) ^ (3 * (m : ℂ) - 1 / 2)) := by
      let c : ℂ := -(3 * (m : ℤ) : ℂ) + 1 / 2
      simp only [contourIntegrand_apply]
      rw [show ((-(3 * (m : ℤ)) : ℤ) : ℂ) + 1 / 2 = c by dsimp [c]; push_cast; rfl,
        show exp (Real.pi * I * c) = I * (-1 : ℂ) ^ m from hexpI, mul_assoc (I * (-1 : ℂ) ^ m * _),
        div_sub_one_mul_one_add_cpow hu,
        show c = -(3 * (m : ℂ) - 1 / 2) by dsimp [c]; push_cast; ring, cpow_neg, neg_neg,
        mul_comm (((u ^ 2 - 1 : ℝ) : ℂ) ^ (3 * (m : ℂ) - 1 / 2))⁻¹, ← mul_assoc _ ((u : ℂ) ^ _),
        mul_assoc (I * (-1 : ℂ) ^ m) _ ((u : ℂ) ^ _), ← cpow_intCast (u : ℂ), ← cpow_add _ _ hu0,
        show ((2 * (r : ℤ) - (m : ℤ) - 1 + -(3 * (m : ℤ)) + 1 : ℤ) : ℂ) + (3 * (m : ℂ) - 1 / 2) =
          ((2 * r : ℕ) : ℂ) - ((m : ℂ) + 1 / 2) by push_cast; ring,
        cpow_sub _ _ hu0, cpow_natCast, ← div_eq_mul_inv, ← mul_div_assoc, div_div]
    rw [hzpow, hDzpow, hucut, show (A : ℂ) * (I * (-1 : ℂ) ^ m *
        (((((wkbPoly (2 * m - 1)).coeff r).coeff b : ℚ) : ℂ) * ((A : ℂ) ^ 2) ^ b *
          (((A : ℂ) * (u : ℂ)) ^ 2) ^ r)) = ((((wkbPoly (2 * m - 1)).coeff r).coeff b : ℚ) : ℂ) *
        (I * (-1 : ℂ) ^ m) * ((A : ℂ) * (((A : ℂ) ^ 2) ^ b * (((A : ℂ) * (u : ℂ)) ^ 2) ^ r)) by
        ring, hAexp]
    field_simp [cpow_ne_zero_iff.mpr (Or.inl hA0), cpow_ne_zero_iff.mpr (Or.inl hu0),
      cpow_ne_zero_iff.mpr (Or.inl hu2m1)]

/-- Physical `-I * wkbSneg1Branch s` satisfies `A * S_{odd, 2m-1}(A u) = -wkbCutSOddA m A u`. -/
theorem neg_wkbCutSOddA_eq_mul_wkbOdd_physical {s : ℂ} {A u : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hA : 0 < A) (hu : 1 < u) (hA2 : (A : ℂ) ^ 2 = 1 - s ^ 2)
    (hAu_ne : ((A : ℂ) * (u : ℂ)) ^ 2 ≠ 1) :
    (A : ℂ) * wkbOdd scalarV2 (fun w ↦ -Complex.I * wkbSneg1Branch s w) (2 * m)
        ((A : ℂ) * (u : ℂ)) =
      -wkbCutSOddA m (A : ℂ) (u : ℂ) := by
  have hodd : wkbOdd scalarV2 (fun w ↦ -I * wkbSneg1Branch s w) (2 * m) ((A : ℂ) * (u : ℂ)) =
      -wkbOdd scalarV2 (fun w ↦ I * wkbSneg1Branch s w) (2 * m) ((A : ℂ) * (u : ℂ)) := by
    rw [wkbOdd_even_idx, wkbOdd_even_idx, wkbPlus_apply, wkbPlus_apply,
      show (fun w ↦ -I * wkbSneg1Branch s w) = fun w ↦ (-1 : ℂ) * (I * wkbSneg1Branch s w) from
        by ext w; ring, wkbRiccatiSeq_const_mul _ _ (by norm_num),
      show (1 - ((2 * m : ℕ) : ℤ)) = -((2 * m - 1 : ℕ) : ℤ) by omega,
      zpow_neg, ← inv_zpow, inv_neg, inv_one, zpow_natCast,
      show 2 * m - 1 = 2 * (m - 1) + 1 by omega, pow_succ, pow_mul]; simp
  rw [hodd, mul_neg, wkbCutSOddA_eq_mul_wkbOdd_of_real_gt_one hm hA hu hA2 hAu_ne]

/-- Exact finite Laurent expansion of `∮ u in C(1/2, 3/4), wkbCutSOddA m A u` (`m ≥ 1`), with
`A^{3/2}` (`\label{largeqexpansionofalpha}`, line 898) and `k' < 2m` truncation. -/
theorem circleIntegral_wkbCutSOddA_eq_laurent {m : ℕ} (hm : 1 ≤ m) (A : ℂ) :
    (∮ u in C(1 / 2, 3 / 4), wkbCutSOddA m A u) =
      A ^ (3 / 2 : ℂ) *
        ∑ k' ∈ Finset.range (2 * m),
          wkbAlphaTermCoeff m k' * A ^ (2 * (k' : ℤ) - 3 * (m : ℤ)) := by
  have hsum : ∀ r : ℕ, CircleIntegrable (fun u ↦
      ∑ b ∈ Finset.range (((wkbPoly (2 * m - 1)).coeff r).natDegree + 1),
        ((((wkbPoly (2 * m - 1)).coeff r).coeff b : ℚ) : ℂ) *
          A ^ (2 * ((r + b - 2 * m : ℕ) : ℤ) - 3 * (m : ℤ)) *
          contourIntegrand (2 * (r : ℤ) - (m : ℤ) - 1) (-(3 * (m : ℤ))) u) (1 / 2) (3 / 4) :=
    fun r ↦ (continuousOn_finsetSum _ fun b _ ↦
      continuousOn_const.mul (continuousOn_contourIntegrand_sphere _ _)).circleIntegrable
      (by norm_num)
  simp_rw [wkbCutSOddA_apply, circleIntegral.integral_const_mul,
    circleIntegral.integral_fun_sum fun r _ ↦ hsum r,
    circleIntegral.integral_fun_sum fun _ _ ↦ circleIntegrable_const_mul_contourIntegrand _ _ _,
    circleIntegral.integral_const_mul,
    ← show ∀ a b, contourP a b = ∮ u in C(1 / 2, 3 / 4), contourIntegrand a b u from fun _ _ ↦ rfl,
    wkbAlphaTermCoeff_def, Finset.sum_mul]
  congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hcoeff : ((wkbPoly (2 * m - 1)).coeff r).coeff b = 0
  · simp [hcoeff]
  · obtain ⟨hlo, _, hhi⟩ := wkbPoly_odd_order_totalDegBounds hm hcoeff
    rw [Finset.sum_eq_single (r + b - 2 * m)]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]; ring
    · exact fun k' _ hk' ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hk', zero_mul]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Signed finite Laurent expansion for `-wkbCutSOddA` (physical `-I * wkbSneg1Branch` branch). -/
theorem circleIntegral_neg_wkbCutSOddA_eq_laurent {m : ℕ} (hm : 1 ≤ m) (A : ℂ) :
    (∮ u in C(1 / 2, 3 / 4), -wkbCutSOddA m A u) =
      A ^ (3 / 2 : ℂ) *
        ∑ k' ∈ Finset.range (2 * m),
          wkbAlphaLaurentCoeff m k' * A ^ (2 * (k' : ℤ) - 3 * (m : ℤ)) := by
  rw [show (fun u ↦ -wkbCutSOddA m A u) = fun u ↦ (-1 : ℂ) * wkbCutSOddA m A u from by ext u; ring,
    circleIntegral.integral_const_mul, circleIntegral_wkbCutSOddA_eq_laurent hm A]
  simp only [wkbAlphaLaurentCoeff_apply, neg_mul, Finset.sum_neg_distrib]; ring

/-! ### Part 3: PNP Period Symmetry -/

theorem scalarV0_neg (s z : ℂ) : scalarV0 s (-z) = -scalarV0 s z := by
  simp only [scalarV0_apply, neg_sq]
  rw [show 4 * -z * (1 - z ^ 2) ^ 2 = -(4 * z * (1 - z ^ 2) ^ 2) by ring, div_neg]

theorem scalarV2_neg (z : ℂ) : scalarV2 (-z) = scalarV2 z := by
  simp only [scalarV2_apply]; ring

theorem scalarPotential_sym (q s z : ℂ) :
    scalarPotential (Complex.I * q) s (-z) = scalarPotential q s z := by
  simp only [scalarPotential_apply, scalarV0_neg, scalarV2_neg, mul_pow, I_sq]; ring

/-- Unconditional parity of `wkbRiccatiSeq` under `z ↦ -z` whenever `V₂(-w) = V₂(w)`. -/
theorem wkbRiccatiSeq_comp_neg {V₂ : ℂ → ℂ} (hV₂ : ∀ w, V₂ (-w) = V₂ w) (Sneg1 : ℂ → ℂ)
    (k : ℕ) (z : ℂ) :
    wkbRiccatiSeq V₂ (fun w ↦ Sneg1 (-w)) k z =
      (-1 : ℂ) ^ k * wkbRiccatiSeq V₂ Sneg1 k (-z) := by
  induction k using Nat.strong_induction_on generalizing z with
  | ind k ih =>
    rcases k with _ | _ | _ | j
    · simp
    · rw [wkbRiccatiSeq_one, wkbRiccatiSeq_one, deriv_comp_neg]; norm_num; ring
    · have h1 : wkbRiccatiSeq V₂ (fun w ↦ Sneg1 (-w)) 1 =
          -(fun w ↦ wkbRiccatiSeq V₂ Sneg1 1 (-w)) :=
        funext fun w ↦ by simpa using ih 1 (by decide) w
      rw [wkbRiccatiSeq_two, wkbRiccatiSeq_two, h1, deriv.neg, deriv_comp_neg, neg_neg, hV₂ z]
      norm_num
    · have hf : ∀ m < j + 3, wkbRiccatiSeq V₂ (fun w ↦ Sneg1 (-w)) m =
          fun w ↦ (-1 : ℂ) ^ m * wkbRiccatiSeq V₂ Sneg1 m (-w) :=
        fun m hm ↦ funext fun w ↦ ih m hm w
      have hd : deriv (wkbRiccatiSeq V₂ (fun w ↦ Sneg1 (-w)) (j + 2)) z =
          (-1 : ℂ) ^ (j + 3) * deriv (wkbRiccatiSeq V₂ Sneg1 (j + 2)) (-z) := by
        rw [hf (j + 2) (Nat.lt_succ_self _), deriv_const_mul_field']; dsimp only
        rw [deriv_comp_neg, pow_succ]; ring
      have hsum : ∑ r ∈ Finset.range (j + 2),
            wkbRiccatiSeq V₂ (fun w ↦ Sneg1 (-w)) (j + 2 - r) z *
              wkbRiccatiSeq V₂ (fun w ↦ Sneg1 (-w)) (r + 1) z =
          (-1 : ℂ) ^ (j + 3) * ∑ r ∈ Finset.range (j + 2),
            wkbRiccatiSeq V₂ Sneg1 (j + 2 - r) (-z) * wkbRiccatiSeq V₂ Sneg1 (r + 1) (-z) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr; rw [hf (j + 2 - r) (by omega), hf (r + 1) (by omega)]
        have hexp : (-1 : ℂ) ^ (j + 2 - r) * (-1 : ℂ) ^ (r + 1) = (-1 : ℂ) ^ (j + 3) := by
          rw [← pow_add]; congr 1; omega
        dsimp only; linear_combination
          wkbRiccatiSeq V₂ Sneg1 (j + 2 - r) (-z) * wkbRiccatiSeq V₂ Sneg1 (r + 1) (-z) * hexp
      rw [wkbRiccatiSeq_add_three, wkbRiccatiSeq_add_three, hd, hsum, ← mul_add]; ring

private lemma I_zpow_one_sub_two_mul (m : ℕ) : I ^ (1 - 2 * (m : ℤ)) = I * (-1 : ℂ) ^ m := by
  rw [zpow_sub₀ I_ne_zero, zpow_one, show 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast, pow_mul, I_sq]
  rcases neg_one_pow_eq_or ℂ m with hm | hm <;> rw [hm] <;> simp [div_neg]

theorem wkbPlus_i_mul_comp_neg (Sneg1 : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    wkbPlus scalarV2 (fun w ↦ Complex.I * Sneg1 (-w)) k z =
      (-1 : ℂ) ^ k * Complex.I ^ (1 - (k : ℤ)) * wkbPlus scalarV2 Sneg1 k (-z) := by
  let g : ℂ → ℂ := fun u ↦ I * Sneg1 u; change wkbPlus scalarV2 (fun w ↦ g (-w)) k z = _
  rw [wkbPlus_apply, wkbPlus_apply, wkbRiccatiSeq_comp_neg scalarV2_neg g,
    wkbRiccatiSeq_const_mul _ _ I_ne_zero]; ring

theorem wkbOdd_i_mul_comp_neg_even (Sneg1 : ℂ → ℂ) (m : ℕ) (z : ℂ) :
    wkbOdd scalarV2 (fun w ↦ -Complex.I * Sneg1 (-w)) (2 * m) z =
      -(Complex.I * (-1 : ℂ) ^ m) * wkbOdd scalarV2 Sneg1 (2 * m) (-z) := by
  let g : ℂ → ℂ := fun u ↦ -I * Sneg1 u; change wkbOdd scalarV2 (fun w ↦ g (-w)) (2 * m) z = _
  rw [wkbOdd_even_idx, wkbOdd_even_idx, wkbPlus_apply, wkbPlus_apply,
    wkbRiccatiSeq_comp_neg scalarV2_neg g, wkbRiccatiSeq_const_mul _ _ (neg_ne_zero.mpr I_ne_zero),
    pow_mul, neg_one_sq, one_pow, one_mul,
    show (1 - ((2 * m : ℕ) : ℤ)) = 1 - 2 * (m : ℤ) by push_cast; rfl,
    show (-I) ^ (1 - 2 * (m : ℤ)) = -(I * (-1 : ℂ) ^ m) from by
      rw [show (-I : ℂ) = (-1 : ℂ) * I by ring, mul_zpow,
        show (-1 : ℂ) ^ (1 - 2 * (m : ℤ)) = -1 from by
          rw [zpow_sub₀ (by norm_num), zpow_one,
            show 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, pow_mul,
            neg_one_sq, one_pow, div_one], I_zpow_one_sub_two_mul]; ring]

/-- Reflection identity for circle integrals: `∮ z in C(-c, R), f z = ∮ w in C(c, R), -f (-w)`. -/
theorem circleIntegral_comp_neg (f : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    (∮ z in C(-c, R), f z) = ∮ w in C(c, R), -f (-w) := by
  rw [circleIntegral_def_Icc, circleIntegral_def_Icc, integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity),
    ← intervalIntegral.integral_of_le (by positivity)]
  have hper : Function.Periodic (fun θ ↦ deriv (circleMap (-c) R) θ • f (circleMap (-c) R θ))
      (2 * Real.pi) := fun θ ↦ by
    dsimp only; rw [periodic_circleMap, deriv_circleMap, deriv_circleMap, periodic_circleMap]
  have hshift := intervalIntegral.integral_comp_add_right
    (fun θ ↦ deriv (circleMap (-c) R) θ • f (circleMap (-c) R θ)) Real.pi
    (a := 0) (b := 2 * Real.pi)
  rw [← zero_add (2 * Real.pi), hper.intervalIntegral_add_eq 0 Real.pi, zero_add]
  rw [zero_add] at hshift; rw [add_comm Real.pi (2 * Real.pi), ← hshift]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show circleMap (-c) R (θ + Real.pi) = -circleMap c R θ by
      simp [circleMap, add_mul, exp_add, exp_pi_mul_I]; ring,
    show deriv (circleMap (-c) R) (θ + Real.pi) = -deriv (circleMap c R) θ by
      rw [deriv_circleMap, deriv_circleMap]; simp [circleMap, add_mul, exp_add, exp_pi_mul_I],
    neg_smul, smul_neg]

/-- Beta-period Laurent coefficient `β_m = i (-1)^m α_m` under `q ↦ i q`. -/
noncomputable def wkbBetaLaurentCoeff (m : ℕ) (α : ℕ → ℂ) : ℂ := Complex.I * (-1 : ℂ) ^ m * α m

theorem wkbBetaLaurentCoeff_def :
    wkbBetaLaurentCoeff = fun m α ↦ Complex.I * (-1 : ℂ) ^ m * α m := by rfl

@[simp] theorem wkbBetaLaurentCoeff_apply (m : ℕ) (α : ℕ → ℂ) :
    wkbBetaLaurentCoeff m α = Complex.I * (-1 : ℂ) ^ m * α m := by rfl

/-- Contour-level PNP relation: integrating `S^β_{odd, 2m-1}(A u)` around `C(-1/2, 3/4)`
equals `i (-1)^m` times integrating `S^α_{odd, 2m-1}(A u)` around `C(1/2, 3/4)`. -/
theorem pnp_circleIntegral_eq (Sneg1 : ℂ → ℂ) (A : ℂ) (m : ℕ) :
    (∮ u in C(-(1 / 2 : ℂ), 3 / 4),
        wkbOdd scalarV2 (fun w ↦ -Complex.I * Sneg1 (-w)) (2 * m) (A * u)) =
      Complex.I * (-1 : ℂ) ^ m *
        ∮ u in C(1 / 2, 3 / 4), wkbOdd scalarV2 Sneg1 (2 * m) (A * u) := by
  rw [circleIntegral_comp_neg,
    show (fun w ↦ -wkbOdd scalarV2 (fun z ↦ -I * Sneg1 (-z)) (2 * m) (A * (-w))) =
      fun w ↦ (I * (-1 : ℂ) ^ m) * wkbOdd scalarV2 Sneg1 (2 * m) (A * w) from by
      ext w; rw [wkbOdd_i_mul_comp_neg_even, show -(A * (-w)) = A * w by ring]; ring,
    circleIntegral.integral_const_mul]

/-- Term-by-term PNP relation `\label{PNP}` (line 801):
`(i q)^{1-2m} α_m = q^{1-2m} (i (-1)^m α_m)`. -/
theorem pnp_laurent_term_eq (q : ℂ) (m : ℕ) (α : ℕ → ℂ) :
    (Complex.I * q) ^ (1 - 2 * (m : ℤ)) * α m =
      q ^ (1 - 2 * (m : ℤ)) * wkbBetaLaurentCoeff m α := by
  rw [mul_zpow, I_zpow_one_sub_two_mul, wkbBetaLaurentCoeff_apply]; ring

/-- Leading `β_0 = i q (1 - s^2)^{3/4} ν ₂F₁(1, 1/4; 7/4; 1 - s^2)` (`\label{Leading beta term}`,
line 1143) for `‖A^2‖ < 16 / 25`. -/
theorem leading_beta0_eq_hypergeometric (q A : ℂ) (hA2 : ‖A ^ 2‖ < 16 / 25) :
    wkbBetaLaurentCoeff 0 (fun _ ↦ q * A ^ (3 / 2 : ℂ) / 2 * contourP4 (-1) 0 1 (A ^ 2)) =
      Complex.I * q * A ^ (3 / 2 : ℂ) * wkbNu * ₂F₁ 1 (1 / 4 : ℂ) (7 / 4 : ℂ) (A ^ 2) := by
  rw [wkbBetaLaurentCoeff_apply, pow_zero, mul_one, leading_alpha0_eq_hypergeometric q A hA2]; ring

/-- Section 5.3 truncated `T_n(i x)` Laurent matching (`\label{Tnx}` & line 1169):
replacing `x ↦ i x` transforms each coefficient `c_{m, 2m - n}` to `i (-1)^m c_{m, 2m - n}`. -/
theorem pnp_trunc_seriesT_eq (c : ℕ → ℕ → ℂ) (n M : ℕ) (x : ℂ) :
    ∑ m ∈ Finset.Icc (n / 2 + 1) M, c m (2 * m - n) * (Complex.I * x) ^ (1 - 2 * (m : ℤ)) =
      ∑ m ∈ Finset.Icc (n / 2 + 1) M,
        wkbBetaLaurentCoeff m (fun k ↦ c k (2 * k - n)) * x ^ (1 - 2 * (m : ℤ)) :=
  Finset.sum_congr rfl fun m _ ↦ by
    rw [mul_comm (c m _), pnp_laurent_term_eq x m (fun k ↦ c k (2 * k - n))]; ring

/-- Section 5.3 double-scaling hypergeometric term + truncated `T_n(i x)` for `β_n` (line 1169). -/
theorem pnp_double_scaling_beta_leading (c : ℕ → ℕ → ℂ) (n M : ℕ) (x : ℂ) :
    wkbNu * ((ascPochhammer ℂ n).eval (1 / 4 : ℂ) /
          (ascPochhammer ℂ n).eval (7 / 4 : ℂ)) * (Complex.I * x) +
        ∑ m ∈ Finset.Icc (n / 2 + 1) M, c m (2 * m - n) * (Complex.I * x) ^ (1 - 2 * (m : ℤ)) =
      Complex.I * wkbNu * ((ascPochhammer ℂ n).eval (1 / 4 : ℂ) /
          (ascPochhammer ℂ n).eval (7 / 4 : ℂ)) * x +
        ∑ m ∈ Finset.Icc (n / 2 + 1) M,
          wkbBetaLaurentCoeff m (fun k ↦ c k (2 * k - n)) * x ^ (1 - 2 * (m : ℤ)) := by
  rw [pnp_trunc_seriesT_eq]; ring

end

end Papers.arxiv_2606_12529
