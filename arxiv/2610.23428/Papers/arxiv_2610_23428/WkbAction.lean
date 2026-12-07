module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirza Karamehmedović, Faouzi Triki,
   "Accelerated Born series for high-frequency strong scattering by weakly non-radial media",
   arXiv:2610.23428, https://arxiv.org/abs/2610.23428. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Papers.arxiv_2610_23428.VolumePotential

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# WKB Spectral Propagation and Action Conservation in One, Two, and Three Dimensions

This module formalizes the Wentzel–Kramers–Brillouin (WKB) spectral propagation and action
conservation laws for high-frequency Helmholtz scattering in dimensions $d = 1, 2, 3$, proved in
standard Lean axioms.

Starting from the linear homotopy $q_t = (1 - t) q_0 + t q_{\mathrm{rad}}$ between a constant
reference contrast $q_0$ and a radial contrast profile $q_{\mathrm{rad}}$, we construct a
continuous square-root branch `lowerSqrt` holomorphic across $(-\infty, 0)$ (with branch cut along
the nonnegative imaginary ray $\{i y \mid 0 \le y\}$), establish boundary positivity and
nonvanishing of $q_t$ along the homotopy, prove $O(r)$ singularity cancellation of the radial WKB
momentum differences at $r = 0$ for all real centrifugal constants $c_{\mathrm{ang}} \in \mathbb{R}$
(including $c_{\mathrm{ang}} < 0$ for the $d = 2, m = 0$ mode), and prove exact conservation of
the WKB action along solutions of the scalar spectral propagation differential equations.

## Main declarations

* `Papers.arxiv_2610_23428.lowerSqrt`, `Papers.arxiv_2610_23428.homotopyProfile`,
  `Papers.arxiv_2610_23428.homotopyProfile_tendsto_of_tendsto`,
  `Papers.arxiv_2610_23428.homotopyProfile_limit_pos`,
  `Papers.arxiv_2610_23428.isAdmissibleMedium1D_homotopyProfile_boundary_limits`,
  `Papers.arxiv_2610_23428.homotopyProfile_radial_boundary_pos`:
  continuous lower-half-plane square-root branch with cut along $\{i y \mid 0 \le y\}$ and linear
  contrast homotopy $q_t(x) = (1 - t) q_0 + t q_{\mathrm{rad}}(x)$, together with principal-branch
  agreement, negative-real evaluation, norm bounds, holomorphicity, and boundary positivity.
* `Papers.arxiv_2610_23428.radialWkbArg`, `Papers.arxiv_2610_23428.radialWkbMom`,
  `Papers.arxiv_2610_23428.radialWkbAction_deriv_zero_and_eq_zero`:
  shared radial WKB momentum engine parametrized by an arbitrary real centrifugal constant
  $c_{\mathrm{ang}} \in \mathbb{R}$, $O(r)$ singularity cancellation at $r = 0$, and action
  conservation along the radial WKB spectral ODE.

## Source correspondence

* `main.tex`:
  - Eq. (5) and boundary nonvanishing of $q_t$ on $\partial D$: `lowerSqrt`,
    `homotopyProfile`, `homotopyProfile_tendsto_of_tendsto`, `homotopyProfile_limit_pos`,
    `isAdmissibleMedium1D_homotopyProfile_boundary_limits`,
    `homotopyProfile_radial_boundary_pos`.
  - Shared radial WKB momentum and action conservation (Eq. (9), Eq. (11),
    Eq. (13)): `radialWkbArg`, `radialWkbMom`,
    `radialWkbAction_deriv_zero_and_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2610_23428

/-! ### 1. Continuous Lower-Half-Plane Square-Root Branch and Homotopy Profile -/

/-- Square-root branch with branch cut along the nonnegative imaginary ray $\{i y \mid 0 \le y\}$,
defined by $w \mapsto e^{-i\pi/4} (i w)^{1/2}$. This branch agrees with the principal square root on
the open lower half-plane and nonnegative real axis while remaining continuous and holomorphic
across the negative real axis $(-\infty, 0)$. -/
@[expose] def lowerSqrt (w : ℂ) : ℂ :=
  Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) * (Complex.I * w) ^ (1 / 2 : ℂ)

/-- Definitional unfolding of `lowerSqrt`. -/
lemma lowerSqrt_def (w : ℂ) :
    lowerSqrt w =
      Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) * (Complex.I * w) ^ (1 / 2 : ℂ) := rfl

private lemma exp_neg_I_pi_div_two :
    Complex.exp ((-Real.pi / 2 : ℝ) * Complex.I) = -Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast; ring

private lemma exp_neg_I_pi_div_four_sq :
    Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) ^ 2 = -Complex.I := by
  rw [sq, ← Complex.exp_add,
    show -Complex.I * (Real.pi : ℂ) / 4 + -Complex.I * (Real.pi : ℂ) / 4 =
      ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact exp_neg_I_pi_div_two

private lemma measurable_lowerSqrt : Measurable lowerSqrt := by
  have hm_arg : Measurable Complex.arg := by
    unfold Complex.arg
    exact Measurable.ite (measurableSet_le measurable_const Complex.measurable_re)
      (Real.measurable_arcsin.comp (Complex.measurable_im.div measurable_norm))
      (Measurable.ite (measurableSet_le measurable_const Complex.measurable_im)
        ((Real.measurable_arcsin.comp
          ((Complex.measurable_im.comp measurable_neg).div measurable_norm)).add measurable_const)
        ((Real.measurable_arcsin.comp
          ((Complex.measurable_im.comp measurable_neg).div measurable_norm)).sub measurable_const))
  have hm_log : Measurable Complex.log := by
    unfold Complex.log
    exact (Complex.measurable_ofReal.comp (Real.measurable_log.comp measurable_norm)).add
      ((Complex.measurable_ofReal.comp hm_arg).mul measurable_const)
  have hm_cpow : Measurable fun z : ℂ ↦ z ^ (1 / 2 : ℂ) := by
    refine Measurable.ite (measurableSet_singleton 0) measurable_const
      (Complex.measurable_exp.comp (hm_log.mul measurable_const))
  unfold lowerSqrt
  exact measurable_const.mul (hm_cpow.comp (measurable_const.mul measurable_id))

/-- At `w = 0`, `lowerSqrt 0 = 0`. -/
@[simp, grind =]
theorem lowerSqrt_zero : lowerSqrt 0 = 0 := by
  rw [lowerSqrt, mul_zero, Complex.zero_cpow (by norm_num), mul_zero]

/-- `lowerSqrt w = 0` if and only if `w = 0`. -/
@[simp, grind =]
theorem lowerSqrt_eq_zero_iff {w : ℂ} : lowerSqrt w = 0 ↔ w = 0 := by
  rw [lowerSqrt, mul_eq_zero, Complex.cpow_eq_zero_iff]
  simp [Complex.exp_ne_zero, Complex.I_ne_zero]

/-- Nonvanishing of `lowerSqrt w` for `w ≠ 0`. -/
theorem lowerSqrt_ne_zero {w : ℂ} (hw : w ≠ 0) : lowerSqrt w ≠ 0 :=
  lowerSqrt_eq_zero_iff.not.mpr hw

/-- Algebraic square identity `(lowerSqrt w)^2 = w` for every `w : ℂ`. -/
@[simp, grind =]
theorem sq_lowerSqrt (w : ℂ) : lowerSqrt w ^ 2 = w := by
  rw [lowerSqrt, mul_pow, exp_neg_I_pi_div_four_sq,
    show (1 / 2 : ℂ) = (2 : ℂ)⁻¹ by norm_num, Complex.cpow_ofNat_inv_pow]
  linear_combination -w * Complex.I_sq

/-- Rationalization identity `(lowerSqrt w₁ - lowerSqrt w₀) * (lowerSqrt w₁ + lowerSqrt w₀) =
w₁ - w₀`. -/
theorem lowerSqrt_sub_mul_add (w₁ w₀ : ℂ) :
    (lowerSqrt w₁ - lowerSqrt w₀) * (lowerSqrt w₁ + lowerSqrt w₀) = w₁ - w₀ := by
  calc (lowerSqrt w₁ - lowerSqrt w₀) * (lowerSqrt w₁ + lowerSqrt w₀)
      = lowerSqrt w₁ ^ 2 - lowerSqrt w₀ ^ 2 := by ring
    _ = w₁ - w₀ := by rw [sq_lowerSqrt, sq_lowerSqrt]

/-- At `w = 1`, `lowerSqrt 1 = 1`. -/
@[simp, grind =]
theorem lowerSqrt_one : lowerSqrt 1 = 1 := by
  rw [lowerSqrt, mul_one, Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I,
    ← Complex.exp_add,
    show -Complex.I * (Real.pi : ℂ) / 4 + (Real.pi : ℂ) / 2 * Complex.I * (1 / 2) = 0 by ring,
    Complex.exp_zero]

/-- Membership criterion `i w ∈ Complex.slitPlane` when `w ≠ 0` and `w.im ≤ 0`. -/
theorem I_mul_mem_slitPlane_of_im_nonpos {w : ℂ} (hw : w ≠ 0) (him : w.im ≤ 0) :
    Complex.I * w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases him.lt_or_eq with hlt | heq
  · left; simp [hlt]
  · right
    have hre : w.re ≠ 0 := fun hr ↦ hw (Complex.ext hr heq)
    simpa [heq] using hre

/-- Agreement of `lowerSqrt` with the principal complex square root `w ^ (1 / 2 : ℂ)` on the open
lower half-plane and the nonnegative real axis. -/
theorem lowerSqrt_eq_cpow_of_im_neg_or_re_nonneg {w : ℂ}
    (hw : w.im < 0 ∨ 0 ≤ w.re ∧ w.im = 0) :
    lowerSqrt w = w ^ (1 / 2 : ℂ) := by
  rcases eq_or_ne w 0 with rfl | hne
  · rw [lowerSqrt_zero, Complex.zero_cpow (by norm_num)]
  · have harg : Complex.I.arg + w.arg ∈ Ioc (-Real.pi) Real.pi := by
      rw [Complex.arg_I]
      rcases hw with hneg | ⟨hre, him⟩
      · constructor
        · linarith [Complex.neg_pi_lt_arg w, Real.pi_pos]
        · have hlt0 : w.arg < 0 := Complex.arg_neg_iff.mpr hneg
          linarith [Real.pi_pos]
      · rw [Complex.arg_eq_zero_iff.mpr ⟨hre, him⟩]
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [lowerSqrt, Complex.cpow_def_of_ne_zero (mul_ne_zero Complex.I_ne_zero hne),
      Complex.cpow_def_of_ne_zero hne, Complex.log_mul Complex.I_ne_zero hne harg,
      Complex.log_I, ← Complex.exp_add]
    congr 1; ring

/-- Agreement of `lowerSqrt` with `√r` on nonnegative reals. -/
@[simp, grind =]
theorem lowerSqrt_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    lowerSqrt (r : ℂ) = (Real.sqrt r : ℂ) := by
  rw [lowerSqrt_eq_cpow_of_im_neg_or_re_nonneg (Or.inr ⟨by simpa using hr, Complex.ofReal_im r⟩),
    Real.sqrt_eq_rpow, Complex.ofReal_cpow hr]
  push_cast; rfl

/-- Exact evaluation `lowerSqrt (-r) = -i √r` along the negative real axis for `0 ≤ r`. -/
@[simp, grind =]
theorem lowerSqrt_neg_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    lowerSqrt (-(r : ℂ)) = -Complex.I * (Real.sqrt r : ℂ) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp
  · have hI : (-Complex.I) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have harg : (r : ℂ).arg + (-Complex.I).arg ∈ Ioc (-Real.pi) Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hr, Complex.arg_neg_I]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [lowerSqrt, show Complex.I * -(r : ℂ) = (r : ℂ) * (-Complex.I) by ring,
      Complex.cpow_def_of_ne_zero (mul_ne_zero hr_ne hI),
      Complex.log_mul hr_ne hI harg, Complex.log_neg_I, add_mul, Complex.exp_add,
      ← mul_assoc, mul_comm (Complex.exp (-Complex.I * (Real.pi : ℂ) / 4)), mul_assoc,
      ← Complex.exp_add,
      show -Complex.I * (Real.pi : ℂ) / 4 + -((Real.pi : ℂ) / 2) * Complex.I * (1 / 2) =
        ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      exp_neg_I_pi_div_two, ← Complex.cpow_def_of_ne_zero hr_ne, Real.sqrt_eq_rpow,
      Complex.ofReal_cpow hr]
    push_cast; ring

/-- Exact modulus identity `‖lowerSqrt w‖ = √‖w‖` for all `w : ℂ`. -/
@[simp, grind =]
theorem norm_lowerSqrt (w : ℂ) : ‖lowerSqrt w‖ = Real.sqrt ‖w‖ := by
  have hre : (-Complex.I * (Real.pi : ℂ) / 4).re = 0 := by
    rw [show -Complex.I * (Real.pi : ℂ) / 4 = ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    simp
  rw [lowerSqrt, norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_real, norm_mul, Complex.norm_I, one_mul, Real.sqrt_eq_rpow]

/-- Unconditional lower bound `√(-w.im) ≤ ‖lowerSqrt w‖` for every `w : ℂ` (active when `w.im < 0`,
trivial when `0 ≤ w.im`). -/
theorem sqrt_neg_im_le_norm_lowerSqrt (w : ℂ) :
    Real.sqrt (-w.im) ≤ ‖lowerSqrt w‖ := by
  rw [norm_lowerSqrt]
  refine Real.sqrt_le_sqrt ?_
  calc -w.im ≤ |w.im| := neg_le_abs w.im
    _ ≤ ‖w‖ := Complex.abs_im_le_norm w

/-- Sign of the real and imaginary parts of `lowerSqrt w` when `w ≠ 0` and `w.im ≤ 0`:
`0 ≤ (lowerSqrt w).re` and `(lowerSqrt w).im ≤ 0`. -/
theorem re_nonneg_and_im_nonpos_lowerSqrt {w : ℂ} (hw : w ≠ 0) (him : w.im ≤ 0) :
    0 ≤ (lowerSqrt w).re ∧ (lowerSqrt w).im ≤ 0 := by
  have hIw : Complex.I * w ≠ 0 := mul_ne_zero Complex.I_ne_zero hw
  have hre_Iw : 0 ≤ (Complex.I * w).re := by simp [him]
  have harg_lo : -(Real.pi / 2) ≤ (Complex.I * w).arg := by
    rw [Complex.arg_of_re_nonneg hre_Iw]
    exact Real.neg_pi_div_two_le_arcsin _
  have harg_hi : (Complex.I * w).arg ≤ Real.pi / 2 :=
    Complex.arg_le_pi_div_two_iff.mpr (Or.inl hre_Iw)
  set θ : ℝ := -Real.pi / 4 + (Complex.I * w).arg / 2
  have hθ_lo : -(Real.pi / 2) ≤ θ := by dsimp [θ]; linarith
  have hθ_hi : θ ≤ 0 := by dsimp [θ]; linarith
  have hexp : lowerSqrt w =
      ((Real.sqrt ‖w‖ * Real.cos θ : ℝ) : ℂ) +
        ((Real.sqrt ‖w‖ * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [lowerSqrt, Complex.cpow_def_of_ne_zero hIw, Complex.log, ← Complex.exp_add,
      norm_mul, Complex.norm_I, one_mul,
      show -Complex.I * (Real.pi : ℂ) / 4 +
          ((Real.log ‖w‖ : ℂ) + ((Complex.I * w).arg : ℂ) * Complex.I) * (1 / 2) =
        ((Real.log ‖w‖ / 2 : ℝ) : ℂ) + (θ : ℂ) * Complex.I by dsimp [θ]; push_cast; ring,
      Complex.exp_add_mul_I, ← Complex.ofReal_exp,
      show Real.log ‖w‖ / 2 = Real.log (Real.sqrt ‖w‖) by
        rw [Real.sqrt_eq_rpow, Real.log_rpow (norm_pos_iff.mpr hw)]; ring,
      Real.exp_log (Real.sqrt_pos.mpr (norm_pos_iff.mpr hw)),
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hre_eq : (lowerSqrt w).re = Real.sqrt ‖w‖ * Real.cos θ := by
    rw [hexp, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have him_eq : (lowerSqrt w).im = Real.sqrt ‖w‖ * Real.sin θ := by
    rw [hexp, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [hre_eq, him_eq]
  have hsqrt : 0 ≤ Real.sqrt ‖w‖ := Real.sqrt_nonneg _
  have hcos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨hθ_lo, hθ_hi.trans (by linarith [Real.pi_pos])⟩
  have hsin : Real.sin θ ≤ 0 := by
    have hs := Real.sin_nonneg_of_mem_Icc
      ⟨neg_nonneg.mpr hθ_hi, (neg_le_neg hθ_lo).trans (by linarith [Real.pi_pos])⟩
    rw [Real.sin_neg] at hs; linarith
  exact ⟨mul_nonneg hsqrt hcos, mul_nonpos_of_nonneg_of_nonpos hsqrt hsin⟩

/-- Explicit negative-imaginary-part bound `(lowerSqrt w).im ≤ -√((-w.re) / 2)` when `w.re < 0`
and `w.im ≤ 0`. -/
theorem im_lowerSqrt_le_neg_sqrt {w : ℂ} (hre : w.re < 0) (him : w.im ≤ 0) :
    (lowerSqrt w).im ≤ -Real.sqrt (-w.re / 2) := by
  have hw : w ≠ 0 := fun h ↦ by simp [h] at hre
  obtain ⟨_, him_sq⟩ := re_nonneg_and_im_nonpos_lowerSqrt hw him
  have hsq := congrArg Complex.re (sq_lowerSqrt w)
  rw [sq, Complex.mul_re] at hsq
  have him2 : -w.re ≤ 2 * (-(lowerSqrt w).im) ^ 2 := by linarith [sq_nonneg (lowerSqrt w).re]
  have hsqrt_le : Real.sqrt (-w.re / 2) ≤ -(lowerSqrt w).im := by
    rw [← Real.sqrt_sq (neg_nonneg.mpr him_sq)]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith

/-- Explicit positive-real-part bound `√(w.re) ≤ (lowerSqrt w).re` when `0 < w.re` and
`w.im ≤ 0`. -/
private lemma re_lowerSqrt_ge_sqrt {w : ℂ} (hre : 0 < w.re) (him : w.im ≤ 0) :
    Real.sqrt w.re ≤ (lowerSqrt w).re := by
  have hw : w ≠ 0 := fun h ↦ by simp [h] at hre
  obtain ⟨hre_sq, _⟩ := re_nonneg_and_im_nonpos_lowerSqrt hw him
  have hsq := congrArg Complex.re (sq_lowerSqrt w)
  rw [sq, Complex.mul_re] at hsq
  have hre2 : w.re ≤ (lowerSqrt w).re ^ 2 := by linarith [sq_nonneg (lowerSqrt w).im]
  rw [← Real.sqrt_sq hre_sq]
  exact Real.sqrt_le_sqrt hre2

/-- Continuity of `lowerSqrt` at every `w` with `i w ∈ Complex.slitPlane`. -/
theorem continuousAt_lowerSqrt {w : ℂ} (hw : Complex.I * w ∈ Complex.slitPlane) :
    ContinuousAt lowerSqrt w := by
  unfold lowerSqrt
  exact continuousAt_const.mul
    ((continuous_const.mul continuous_id).continuousAt.cpow continuousAt_const hw)

/-- Continuity of `lowerSqrt` at `w = 0`. -/
theorem continuousAt_lowerSqrt_zero : ContinuousAt lowerSqrt 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε ^ 2, sq_pos_of_pos hε, fun w hw ↦ ?_⟩
  rw [dist_zero_right] at hw
  rw [lowerSqrt_zero, dist_zero_right, norm_lowerSqrt, ← Real.sqrt_sq hε.le]
  exact Real.sqrt_lt_sqrt (norm_nonneg w) hw

/-- Continuity of `lowerSqrt` restricted to `{w : ℂ | w.im ≤ 0}` at every point `w` with
`w.im ≤ 0` (including `w = 0`). -/
theorem continuousWithinAt_lowerSqrt_im_nonpos {w : ℂ} (him : w.im ≤ 0) :
    ContinuousWithinAt lowerSqrt {z : ℂ | z.im ≤ 0} w := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact continuousAt_lowerSqrt_zero.continuousWithinAt
  · exact (continuousAt_lowerSqrt (I_mul_mem_slitPlane_of_im_nonpos hw him)).continuousWithinAt

/-- Complex differentiability of `lowerSqrt` at every `w` with `i w ∈ Complex.slitPlane`:
`HasDerivAt lowerSqrt (1 / (2 * lowerSqrt w)) w`. -/
theorem hasDerivAt_lowerSqrt {w : ℂ} (hw : Complex.I * w ∈ Complex.slitPlane) :
    HasDerivAt lowerSqrt (1 / (2 * lowerSqrt w)) w := by
  have hIw : Complex.I * w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hw_ne : w ≠ 0 := right_ne_zero_of_mul hIw
  have hd : HasDerivAt lowerSqrt
      (Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) *
        ((1 / 2 : ℂ) * (Complex.I * w) ^ ((1 / 2 : ℂ) - 1) * (Complex.I * 1))) w := by
    unfold lowerSqrt
    exact (((hasDerivAt_id w).const_mul Complex.I).cpow_const hw).const_mul
      (Complex.exp (-Complex.I * (Real.pi : ℂ) / 4))
  refine hd.congr_deriv ?_
  have hls_ne : lowerSqrt w ≠ 0 := lowerSqrt_ne_zero hw_ne
  apply mul_right_cancel₀ (mul_ne_zero two_ne_zero hls_ne)
  rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hls_ne)]
  have hpow : (Complex.I * w) ^ ((1 / 2 : ℂ) - 1) * (Complex.I * w) ^ (1 / 2 : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ hIw, show (1 / 2 : ℂ) - 1 + 1 / 2 = 0 by ring, Complex.cpow_zero]
  calc Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) *
        (1 / 2 * (Complex.I * w) ^ ((1 / 2 : ℂ) - 1) * (Complex.I * 1)) * (2 * lowerSqrt w)
      = Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) ^ 2 * Complex.I *
          ((Complex.I * w) ^ ((1 / 2 : ℂ) - 1) * (Complex.I * w) ^ (1 / 2 : ℂ)) := by
        rw [lowerSqrt]; ring
    _ = (-Complex.I) * Complex.I * 1 := by rw [exp_neg_I_pi_div_four_sq, hpow]
    _ = 1 := by linear_combination -Complex.I_sq

/-- Holomorphicity of `lowerSqrt` on `{w ≠ 0 | w.im ≤ 0}`. -/
theorem hasDerivAt_lowerSqrt_of_im_nonpos {w : ℂ} (hw : w ≠ 0) (him : w.im ≤ 0) :
    HasDerivAt lowerSqrt (1 / (2 * lowerSqrt w)) w :=
  hasDerivAt_lowerSqrt (I_mul_mem_slitPlane_of_im_nonpos hw him)

/-- Linear contrast homotopy $q_t(x) = (1 - t) q_0 + t q_{\mathrm{rad}}(x)$ between a constant
reference contrast $q_0$ and a radial contrast profile $q_{\mathrm{rad}}$. -/
@[expose] def homotopyProfile (q₀ : ℝ) (qRad : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1 - t) * q₀ + t * qRad x

/-- Definitional unfolding of `homotopyProfile`. -/
lemma homotopyProfile_def (q₀ : ℝ) (qRad : ℝ → ℝ) (t x : ℝ) :
    homotopyProfile q₀ qRad t x = (1 - t) * q₀ + t * qRad x := rfl

/-- At `t = 0`, `homotopyProfile` evaluates to the constant reference contrast `q₀`. -/
@[simp, grind =]
theorem homotopyProfile_zero (q₀ : ℝ) (qRad : ℝ → ℝ) (x : ℝ) :
    homotopyProfile q₀ qRad 0 x = q₀ := by simp [homotopyProfile]

/-- At `t = 1`, `homotopyProfile` evaluates to the radial profile `qRad x`. -/
@[simp, grind =]
theorem homotopyProfile_one (q₀ : ℝ) (qRad : ℝ → ℝ) (x : ℝ) :
    homotopyProfile q₀ qRad 1 x = qRad x := by simp [homotopyProfile]

/-- Nonnegativity of `homotopyProfile q₀ qRad t x` for `t ∈ [0, 1]`, `0 ≤ q₀`, `0 ≤ qRad x`. -/
theorem homotopyProfile_nonneg {q₀ : ℝ} {qRad : ℝ → ℝ} {t x : ℝ}
    (ht : t ∈ Icc 0 1) (hq₀ : 0 ≤ q₀) (hq : 0 ≤ qRad x) :
    0 ≤ homotopyProfile q₀ qRad t x :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hq₀) (mul_nonneg ht.1 hq)

/-- Lower bound `(1 - t) * q₀ ≤ homotopyProfile q₀ qRad t x` for `0 ≤ t` and `0 ≤ qRad x`. -/
theorem one_sub_mul_le_homotopyProfile {q₀ : ℝ} {qRad : ℝ → ℝ} {t x : ℝ}
    (ht : 0 ≤ t) (hq : 0 ≤ qRad x) :
    (1 - t) * q₀ ≤ homotopyProfile q₀ qRad t x := by
  rw [homotopyProfile]; linarith [mul_nonneg ht hq]

/-- Strict positivity of `homotopyProfile q₀ qRad t x` for `t ∈ [0, 1)`, `0 < q₀`, `0 ≤ qRad x`. -/
theorem homotopyProfile_pos {q₀ : ℝ} {qRad : ℝ → ℝ} {t x : ℝ}
    (ht : t ∈ Ico 0 1) (hq₀ : 0 < q₀) (hq : 0 ≤ qRad x) :
    0 < homotopyProfile q₀ qRad t x :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr ht.2) hq₀) (one_sub_mul_le_homotopyProfile ht.1 hq)

/-- Upper bound `homotopyProfile q₀ qRad t x ≤ max q₀ M` for `t ∈ [0, 1]` and `qRad x ≤ M`. -/
theorem homotopyProfile_le_max {q₀ M : ℝ} {qRad : ℝ → ℝ} {t x : ℝ}
    (ht : t ∈ Icc 0 1) (hq : qRad x ≤ M) :
    homotopyProfile q₀ qRad t x ≤ max q₀ M := by
  have h1 : (1 - t) * q₀ ≤ (1 - t) * max q₀ M :=
    mul_le_mul_of_nonneg_left (le_max_left q₀ M) (sub_nonneg.mpr ht.2)
  have h2 : t * qRad x ≤ t * max q₀ M :=
    mul_le_mul_of_nonneg_left (hq.trans (le_max_right q₀ M)) ht.1
  rw [homotopyProfile]; linarith

/-- Derivative of `homotopyProfile` with respect to the homotopy parameter `t`. -/
theorem hasDerivAt_homotopyProfile (q₀ : ℝ) (qRad : ℝ → ℝ) (t x : ℝ) :
    HasDerivAt (fun s ↦ homotopyProfile q₀ qRad s x) (qRad x - q₀) t := by
  unfold homotopyProfile
  refine (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const q₀).add
    ((hasDerivAt_id t).mul_const (qRad x)))).congr_deriv ?_
  ring

/-- Limit transfer for `homotopyProfile`: if `qRad` converges to `l` along a filter `F`, then
`homotopyProfile q₀ qRad t` converges to `(1 - t) * q₀ + t * l` along `F`. -/
theorem homotopyProfile_tendsto_of_tendsto {F : Filter ℝ} {q₀ l t : ℝ} {qRad : ℝ → ℝ}
    (hq : Tendsto qRad F (𝓝 l)) :
    Tendsto (fun x ↦ homotopyProfile q₀ qRad t x) F (𝓝 ((1 - t) * q₀ + t * l)) := by
  unfold homotopyProfile
  exact tendsto_const_nhds.add (hq.const_mul t)

/-- Convex combination strict positivity `0 < (1 - t) * q₀ + t * l` for `t ∈ [0, 1]`, `0 < q₀`,
`0 ≤ l`, and `l ≠ 0`. -/
theorem homotopyProfile_limit_pos {q₀ l t : ℝ} (ht : t ∈ Icc 0 1) (hq₀ : 0 < q₀)
    (hl_nonneg : 0 ≤ l) (hl_ne : l ≠ 0) :
    0 < (1 - t) * q₀ + t * l := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa using hq₀
  · have hl_pos : 0 < l := lt_of_le_of_ne hl_nonneg hl_ne.symm
    linarith [mul_nonneg (sub_nonneg.mpr ht.2) hq₀.le, mul_pos ht_pos hl_pos]

/-- Boundary nonvanishing of the contrast homotopy in $d = 1$: for an admissible 1D medium `q` on
`(0, L)`, positive reference contrast `q₀ > 0`, and `t ∈ [0, 1]`, `homotopyProfile q₀ q t` admits
strictly positive one-sided limits at `0⁺` and `L⁻`. -/
theorem isAdmissibleMedium1D_homotopyProfile_boundary_limits {L q₀ t : ℝ} {q : ℝ → ℝ}
    (hq : IsAdmissibleMedium1D L q) (hq₀ : 0 < q₀) (ht : t ∈ Icc 0 1) :
    (∃ l₀ > 0, Tendsto (fun x ↦ homotopyProfile q₀ q t x) (𝓝[>] 0) (𝓝 l₀)) ∧
      (∃ lL > 0, Tendsto (fun x ↦ homotopyProfile q₀ q t x) (𝓝[<] L) (𝓝 lL)) := by
  rw [isAdmissibleMedium1D_def] at hq
  obtain ⟨_, _, _, hnonneg, ⟨a₀, ha₀_ne, ha₀⟩, ⟨aL, haL_ne, haL⟩⟩ := hq
  have ha₀_nn : 0 ≤ a₀ :=
    ge_of_tendsto ha₀ (eventually_nhdsWithin_of_forall fun x _ ↦ hnonneg x)
  have haL_nn : 0 ≤ aL :=
    ge_of_tendsto haL (eventually_nhdsWithin_of_forall fun x _ ↦ hnonneg x)
  exact ⟨⟨(1 - t) * q₀ + t * a₀, homotopyProfile_limit_pos ht hq₀ ha₀_nn ha₀_ne,
      homotopyProfile_tendsto_of_tendsto ha₀⟩,
    ⟨(1 - t) * q₀ + t * aL, homotopyProfile_limit_pos ht hq₀ haL_nn haL_ne,
      homotopyProfile_tendsto_of_tendsto haL⟩⟩

/-- Boundary nonvanishing of the radial contrast homotopy at `r = R⁻`: for a radial profile `qRad`
nonnegative on `[0, R)` (`0 < R`) with a nonzero left-hand limit at `R⁻`, positive reference
contrast `q₀ > 0`, and `t ∈ [0, 1]`, `homotopyProfile q₀ qRad t` has a strictly positive limit at
`𝓝[<] R`. -/
theorem homotopyProfile_radial_boundary_pos {R q₀ t : ℝ} {qRad : ℝ → ℝ}
    (hR : 0 < R) (hq₀ : 0 < q₀) (hq_nonneg : ∀ r ∈ Ico 0 R, 0 ≤ qRad r)
    (hq_lim : ∃ l ≠ 0, Tendsto qRad (𝓝[<] R) (𝓝 l)) (ht : t ∈ Icc 0 1) :
    ∃ l > 0, Tendsto (fun r ↦ homotopyProfile q₀ qRad t r) (𝓝[<] R) (𝓝 l) := by
  obtain ⟨l, hl_ne, hl⟩ := hq_lim
  have hev : ∀ᶠ r in 𝓝[<] R, 0 ≤ qRad r := by
    filter_upwards [Ioo_mem_nhdsLT hR] with r hr
    exact hq_nonneg r ⟨hr.1.le, hr.2⟩
  have hl_nn : 0 ≤ l := ge_of_tendsto hl hev
  exact ⟨(1 - t) * q₀ + t * l, homotopyProfile_limit_pos ht hq₀ hl_nn hl_ne,
    homotopyProfile_tendsto_of_tendsto hl⟩

/-! ### Shared Radial WKB Momentum Engine (Parametrized by Centrifugal Constant `cAng`) -/

/-- Radial WKB square-root argument $1 + q_t(r)/z - c_{\mathrm{ang}}/r^2$. -/
@[expose] def radialWkbArg (cAng q₀ : ℝ) (qRad : ℝ → ℝ) (t r : ℝ) (z : ℂ) : ℂ :=
  1 + (homotopyProfile q₀ qRad t r : ℂ) / z - ((cAng / r ^ 2 : ℝ) : ℂ)

/-- Radial WKB momentum $(1 + q_t(r)/z - c_{\mathrm{ang}}/r^2)^{1/2}$ using `lowerSqrt`. -/
@[expose] def radialWkbMom (cAng q₀ : ℝ) (qRad : ℝ → ℝ) (t r : ℝ) (z : ℂ) : ℂ :=
  lowerSqrt (radialWkbArg cAng q₀ qRad t r z)

private lemma im_ofReal_div_of_im_pos {a : ℝ} {z : ℂ} (ha : 0 ≤ a) (hz : 0 < z.im) :
    ((a : ℂ) / z).im = -(a * z.im / Complex.normSq z) ∧ ((a : ℂ) / z).im ≤ 0 := by
  have hsq : 0 < Complex.normSq z := by
    rw [Complex.normSq_apply]
    linarith [sq_nonneg z.re, mul_pos hz hz]
  have him : ((a : ℂ) / z).im = -(a * z.im / Complex.normSq z) := by
    rw [Complex.div_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, zero_sub,
      mul_div_assoc]
  exact ⟨him, by rw [him]; exact neg_nonpos.mpr (div_nonneg (mul_nonneg ha hz.le) hsq.le)⟩

private lemma im_ofReal_div_neg_of_pos {a : ℝ} {z : ℂ} (ha : 0 < a) (hz : 0 < z.im) :
    ((a : ℂ) / z).im < 0 := by
  have hsq : 0 < Complex.normSq z := by
    rw [Complex.normSq_apply]; linarith [sq_nonneg z.re, mul_pos hz hz]
  rw [(im_ofReal_div_of_im_pos ha.le hz).1]
  exact neg_neg_of_pos (div_pos (mul_pos ha hz) hsq)

private lemma im_radialWkbArg_eq (cAng q₀ : ℝ) (qRad : ℝ → ℝ) (t r : ℝ) (z : ℂ) :
    (radialWkbArg cAng q₀ qRad t r z).im = ((homotopyProfile q₀ qRad t r : ℂ) / z).im := by
  rw [radialWkbArg, Complex.sub_im, Complex.add_im, Complex.one_im, Complex.ofReal_im]
  ring

private lemma im_radialWkbArg_nonpos {cAng q₀ : ℝ} {qRad : ℝ → ℝ} {t r : ℝ} {z : ℂ}
    (ht : t ∈ Icc 0 1) (hq₀ : 0 ≤ q₀) (hq : 0 ≤ qRad r) (hz : 0 < z.im) :
    (radialWkbArg cAng q₀ qRad t r z).im ≤ 0 := by
  rw [im_radialWkbArg_eq]
  exact (im_ofReal_div_of_im_pos (homotopyProfile_nonneg ht hq₀ hq) hz).2

private lemma im_radialWkbArg_neg {cAng q₀ : ℝ} {qRad : ℝ → ℝ} {t r : ℝ} {z : ℂ}
    (ht : t ∈ Ico 0 1) (hq₀ : 0 < q₀) (hq : 0 ≤ qRad r) (hz : 0 < z.im) :
    (radialWkbArg cAng q₀ qRad t r z).im < 0 := by
  rw [im_radialWkbArg_eq]
  exact im_ofReal_div_neg_of_pos (homotopyProfile_pos ht hq₀ hq) hz

private lemma norm_radialWkbMom_lower_bound {cAng q₀ : ℝ} {qRad : ℝ → ℝ} {t r : ℝ} {z : ℂ}
    (ht : t ∈ Ico 0 1) (hq₀ : 0 < q₀) (hq : 0 ≤ qRad r) (hz : 0 < z.im) :
    Real.sqrt ((1 - t) * q₀ * z.im / ‖z‖ ^ 2) ≤ ‖radialWkbMom cAng q₀ qRad t r z‖ := by
  have hsq : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le hz (Complex.im_le_norm z))
  have him_le : (1 - t) * q₀ * z.im / ‖z‖ ^ 2 ≤ -(radialWkbArg cAng q₀ qRad t r z).im := by
    rw [im_radialWkbArg_eq,
      (im_ofReal_div_of_im_pos (homotopyProfile_nonneg ⟨ht.1, ht.2.le⟩ hq₀.le hq) hz).1,
      neg_neg, Complex.normSq_eq_norm_sq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (one_sub_mul_le_homotopyProfile ht.1 hq) hz.le) hsq.le
  exact (Real.sqrt_le_sqrt him_le).trans (sqrt_neg_im_le_norm_lowerSqrt _)

private lemma aestronglyMeasurable_radialWkbMom (cAng q₀ : ℝ) {qRad : ℝ → ℝ} {s : Set ℝ}
    (hq_meas : AEStronglyMeasurable qRad (volume.restrict s)) (t : ℝ) (z : ℂ) :
    AEStronglyMeasurable (fun r ↦ radialWkbMom cAng q₀ qRad t r z) (volume.restrict s) := by
  have hm_hom : AEStronglyMeasurable (fun r ↦ (homotopyProfile q₀ qRad t r : ℂ))
      (volume.restrict s) := by
    unfold homotopyProfile
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add (hq_meas.const_mul t))
  have hm_cent : AEStronglyMeasurable (fun r : ℝ ↦ ((cAng / r ^ 2 : ℝ) : ℂ))
      (volume.restrict s) :=
    (Complex.measurable_ofReal.comp
      (measurable_const.div (measurable_id.pow_const 2))).aestronglyMeasurable
  have hm_arg : AEStronglyMeasurable (fun r ↦ radialWkbArg cAng q₀ qRad t r z)
      (volume.restrict s) := by
    unfold radialWkbArg
    exact (aestronglyMeasurable_const.add (hm_hom.mul_const z⁻¹)).sub hm_cent
  exact (measurable_lowerSqrt.comp hm_arg.aemeasurable.measurable_mk).aestronglyMeasurable.congr
    (hm_arg.aemeasurable.ae_eq_mk.symm.fun_comp lowerSqrt)

private lemma integrableOn_div_radialWkbMom {cAng R q₀ : ℝ} {qRad num : ℝ → ℝ} {t : ℝ} {z : ℂ}
    (ht : t ∈ Ico 0 1) (hq₀ : 0 < q₀) (hz : 0 < z.im)
    (hq_meas : AEStronglyMeasurable qRad (volume.restrict (Ioo 0 R)))
    (hq_nonneg : ∀ r ∈ Ioo 0 R, 0 ≤ qRad r)
    (hnum_meas : AEStronglyMeasurable num (volume.restrict (Ioo 0 R)))
    {B : ℝ} (hnum_bdd : ∀ r ∈ Ioo 0 R, |num r| ≤ B) :
    IntegrableOn (fun r ↦ ((num r : ℝ) : ℂ) / radialWkbMom cAng q₀ qRad t r z) (Ioo 0 R) := by
  set δ := Real.sqrt ((1 - t) * q₀ * z.im / ‖z‖ ^ 2)
  have hznorm : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le hz (Complex.im_le_norm z))
  have hδ_pos : 0 < δ :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos (sub_pos.mpr ht.2) hq₀) hz) hznorm)
  have hmeas : AEStronglyMeasurable
      (fun r ↦ ((num r : ℝ) : ℂ) * (radialWkbMom cAng q₀ qRad t r z)⁻¹)
      (volume.restrict (Ioo 0 R)) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hnum_meas).mul
      ((aestronglyMeasurable_radialWkbMom cAng q₀ hq_meas t z).inv₀)
  have hfin : volume (Ioo 0 R) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hmeas_div : AEStronglyMeasurable
      (fun r ↦ ((num r : ℝ) : ℂ) / radialWkbMom cAng q₀ qRad t r z)
      (volume.restrict (Ioo 0 R)) := by
    simpa only [div_eq_mul_inv] using hmeas
  refine Integrable.mono' (integrableOn_const (C := max B 0 / δ) hfin) hmeas_div ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  exact div_le_div₀ (le_max_of_le_right le_rfl)
    ((hnum_bdd r hr).trans (le_max_left B 0)) hδ_pos
    (norm_radialWkbMom_lower_bound ht hq₀ (hq_nonneg r hr) hz)

/-- Uniform $O(r)$ singularity cancellation at $r = 0$: for any real centrifugal constant
`cAng : ℝ`, the difference `radialWkbMom cAng q₀ qRad t r z - radialWkbMom cAng q₀ qRad 0 r z₀` is
uniformly bounded on `[0, 1] × K × (0, R)` whenever `K` is bounded away from `0` in
`{z | 0 < z.im}`. -/
private lemma exists_norm_sub_radialWkbMom_le {cAng R q₀ M : ℝ} {qRad : ℝ → ℝ}
    (_hR : 0 < R) (hq₀ : 0 ≤ q₀)
    (hq_nonneg : ∀ r ∈ Ioo 0 R, 0 ≤ qRad r) (hq_bdd : ∀ r ∈ Ioo 0 R, qRad r ≤ M)
    {K : Set ℂ} (hK_im : ∀ z ∈ K, 0 < z.im) (z₀ : ℂ) (hz₀ : 0 < z₀.im)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hK_lo : ∀ z ∈ K, μ₀ ≤ ‖z‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, ∀ r ∈ Ioo 0 R,
      ‖radialWkbMom cAng q₀ qRad t r z - radialWkbMom cAng q₀ qRad 0 r z₀‖ ≤ C := by
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hz₀
  set Qmax : ℝ := max q₀ (max M 0)
  have hQmax : 0 ≤ Qmax := le_max_of_le_right (le_max_right M 0)
  set A : ℝ := 1 + Qmax / min μ₀ ‖z₀‖
  have hmin_pos : 0 < min μ₀ ‖z₀‖ := lt_min hμ₀ hz₀_pos
  have hdiff_bdd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, ∀ r ∈ Ioo 0 R,
      ‖radialWkbArg cAng q₀ qRad t r z - radialWkbArg cAng q₀ qRad 0 r z₀‖ ≤ 2 * A := by
    intro t ht z hzK r hr
    have hsub : radialWkbArg cAng q₀ qRad t r z - radialWkbArg cAng q₀ qRad 0 r z₀ =
        (homotopyProfile q₀ qRad t r : ℂ) / z - (q₀ : ℂ) / z₀ := by
      simp [radialWkbArg]
    rw [hsub]
    have hhom_nn : 0 ≤ homotopyProfile q₀ qRad t r :=
      homotopyProfile_nonneg ht hq₀ (hq_nonneg r hr)
    have hhom_le : homotopyProfile q₀ qRad t r ≤ Qmax :=
      homotopyProfile_le_max ht ((hq_bdd r hr).trans (le_max_left M 0))
    have h1 : ‖(homotopyProfile q₀ qRad t r : ℂ) / z‖ ≤ A := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hhom_nn]
      have hd : homotopyProfile q₀ qRad t r / ‖z‖ ≤ Qmax / min μ₀ ‖z₀‖ :=
        div_le_div₀ hQmax hhom_le hmin_pos ((min_le_left _ _).trans (hK_lo z hzK))
      dsimp [A]; linarith
    have h2 : ‖(q₀ : ℂ) / z₀‖ ≤ A := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq₀]
      have hd : q₀ / ‖z₀‖ ≤ Qmax / min μ₀ ‖z₀‖ :=
        div_le_div₀ hQmax (le_max_left q₀ _) hmin_pos (min_le_right _ _)
      dsimp [A]; linarith
    calc ‖(homotopyProfile q₀ qRad t r : ℂ) / z - (q₀ : ℂ) / z₀‖
        ≤ ‖(homotopyProfile q₀ qRad t r : ℂ) / z‖ + ‖(q₀ : ℂ) / z₀‖ := norm_sub_le _ _
      _ ≤ 2 * A := by linarith
  rcases lt_trichotomy cAng 0 with hc_neg | rfl | hc_pos
  · set cNeg : ℝ := -cAng
    have hcNeg_pos : 0 < cNeg := by dsimp [cNeg]; linarith
    set r₀ : ℝ := Real.sqrt (cNeg / (2 * A))
    have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (div_pos hcNeg_pos (by positivity))
    set C_near : ℝ := 2 * A * R / Real.sqrt (2 * cNeg)
    set C_far : ℝ := 2 * Real.sqrt (3 * A)
    refine ⟨max C_near C_far, by positivity, fun t ht z hzK r hr ↦ ?_⟩
    rcases le_or_gt r r₀ with hr_small | hr_large
    · have hr_pos : 0 < r := hr.1
      have hr2_le : r ^ 2 ≤ cNeg / (2 * A) := by
        calc r ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hr_pos.le hr_small 2
          _ = cNeg / (2 * A) := Real.sq_sqrt (div_nonneg hcNeg_pos.le (by positivity))
      have hc_ge : 2 * A ≤ cNeg / r ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hr_pos)]
        have hmul := mul_le_mul_of_nonneg_left hr2_le (by positivity : (0 : ℝ) ≤ 2 * A)
        rwa [mul_div_cancel₀ _ (by positivity : (2 * A : ℝ) ≠ 0)] at hmul
      have hre_bound : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ζ : ℂ, min μ₀ ‖z₀‖ ≤ ‖ζ‖ → 0 < ζ.im →
          cNeg / (2 * r ^ 2) ≤ (radialWkbArg cAng q₀ qRad s r ζ).re := by
        intro s hs ζ hζ_lo _
        have hhom_nn := homotopyProfile_nonneg hs hq₀ (hq_nonneg r hr)
        have hhom_le := homotopyProfile_le_max (q₀ := q₀) hs ((hq_bdd r hr).trans (le_max_left M 0))
        have hre_div : -‖(homotopyProfile q₀ qRad s r : ℂ) / ζ‖ ≤
            ((homotopyProfile q₀ qRad s r : ℂ) / ζ).re :=
          (abs_le.mp (Complex.abs_re_le_norm _)).1
        have hnorm_div : ‖(homotopyProfile q₀ qRad s r : ℂ) / ζ‖ ≤ Qmax / min μ₀ ‖z₀‖ := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hhom_nn]
          exact div_le_div₀ hQmax hhom_le hmin_pos hζ_lo
        have hre_eq : (radialWkbArg cAng q₀ qRad s r ζ).re =
            1 + ((homotopyProfile q₀ qRad s r : ℂ) / ζ).re + cNeg / r ^ 2 := by
          simp only [radialWkbArg, Complex.sub_re, Complex.add_re, Complex.one_re,
            Complex.ofReal_re]
          dsimp [cNeg]; ring
        have half_c : cNeg / r ^ 2 = cNeg / (2 * r ^ 2) + cNeg / (2 * r ^ 2) := by ring
        rw [hre_eq, half_c]; dsimp [A] at hc_ge; linarith
      have hre₁ := hre_bound t ht z ((min_le_left _ _).trans (hK_lo z hzK)) (hK_im z hzK)
      have hre₀ := hre_bound 0 ⟨le_rfl, zero_le_one⟩ z₀ (min_le_right _ _) hz₀
      have hc2_pos : 0 < cNeg / (2 * r ^ 2) := div_pos hcNeg_pos (by positivity)
      have hre_ls₁ := re_lowerSqrt_ge_sqrt (lt_of_lt_of_le hc2_pos hre₁)
        (im_radialWkbArg_nonpos ht hq₀ (hq_nonneg r hr) (hK_im z hzK))
      have hre_ls₀ := re_lowerSqrt_ge_sqrt (lt_of_lt_of_le hc2_pos hre₀)
        (im_radialWkbArg_nonpos ⟨le_rfl, zero_le_one⟩ hq₀ (hq_nonneg r hr) hz₀)
      have hsqrt_eq : Real.sqrt (cNeg / (2 * r ^ 2)) = Real.sqrt (2 * cNeg) / (2 * r) := by
        rw [show cNeg / (2 * r ^ 2) = (2 * cNeg) / (2 * r) ^ 2 by ring,
          Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
      have hlb₁ : Real.sqrt (2 * cNeg) / (2 * r) ≤
          (lowerSqrt (radialWkbArg cAng q₀ qRad t r z)).re :=
        hsqrt_eq ▸ (Real.sqrt_le_sqrt hre₁).trans hre_ls₁
      have hlb₀ : Real.sqrt (2 * cNeg) / (2 * r) ≤
          (lowerSqrt (radialWkbArg cAng q₀ qRad 0 r z₀)).re :=
        hsqrt_eq ▸ (Real.sqrt_le_sqrt hre₀).trans hre_ls₀
      have hsum_re : Real.sqrt (2 * cNeg) / r ≤
          (radialWkbMom cAng q₀ qRad t r z + radialWkbMom cAng q₀ qRad 0 r z₀).re := by
        rw [Complex.add_re]; dsimp [radialWkbMom]
        have hhalf : Real.sqrt (2 * cNeg) / (2 * r) + Real.sqrt (2 * cNeg) / (2 * r) =
            Real.sqrt (2 * cNeg) / r := by ring
        linarith
      have hsum_norm : Real.sqrt (2 * cNeg) / r ≤
          ‖radialWkbMom cAng q₀ qRad t r z + radialWkbMom cAng q₀ qRad 0 r z₀‖ :=
        hsum_re.trans (Complex.re_le_norm _)
      have hsum_pos : 0 < Real.sqrt (2 * cNeg) / r :=
        div_pos (Real.sqrt_pos.mpr (by positivity)) hr_pos
      have hsum_ne : radialWkbMom cAng q₀ qRad t r z + radialWkbMom cAng q₀ qRad 0 r z₀ ≠ 0 :=
        norm_ne_zero_iff.mp (lt_of_lt_of_le hsum_pos hsum_norm).ne'
      have hrat : radialWkbMom cAng q₀ qRad t r z - radialWkbMom cAng q₀ qRad 0 r z₀ =
          (radialWkbArg cAng q₀ qRad t r z - radialWkbArg cAng q₀ qRad 0 r z₀) /
            (radialWkbMom cAng q₀ qRad t r z + radialWkbMom cAng q₀ qRad 0 r z₀) := by
        rw [eq_div_iff hsum_ne]
        exact lowerSqrt_sub_mul_add _ _
      rw [hrat, norm_div]
      have hq_le : ‖radialWkbArg cAng q₀ qRad t r z - radialWkbArg cAng q₀ qRad 0 r z₀‖ /
            ‖radialWkbMom cAng q₀ qRad t r z + radialWkbMom cAng q₀ qRad 0 r z₀‖ ≤
          C_near := by
        calc ‖radialWkbArg cAng q₀ qRad t r z - radialWkbArg cAng q₀ qRad 0 r z₀‖ /
              ‖radialWkbMom cAng q₀ qRad t r z + radialWkbMom cAng q₀ qRad 0 r z₀‖
            ≤ (2 * A) / (Real.sqrt (2 * cNeg) / r) :=
              div_le_div₀ (by positivity) (hdiff_bdd t ht z hzK r hr) hsum_pos hsum_norm
          _ = 2 * A * r / Real.sqrt (2 * cNeg) := by
              field_simp [hr_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * cNeg)).ne']
          _ ≤ 2 * A * R / Real.sqrt (2 * cNeg) := by gcongr; exact hr.2.le
      exact hq_le.trans (le_max_left _ _)
    · have hr2_gt : cNeg / (2 * A) < r ^ 2 := by
        calc cNeg / (2 * A) = r₀ ^ 2 :=
              (Real.sq_sqrt (div_nonneg hcNeg_pos.le (by positivity))).symm
          _ < r ^ 2 := pow_lt_pow_left₀ hr_large hr₀_pos.le two_ne_zero
      have hc_le : cNeg / r ^ 2 ≤ 2 * A := by
        rw [div_le_iff₀ (sq_pos_of_pos (hr₀_pos.trans hr_large))]
        have hmul := mul_lt_mul_of_pos_left hr2_gt (by positivity : (0 : ℝ) < 2 * A)
        rw [mul_div_cancel₀ _ (by positivity : (2 * A : ℝ) ≠ 0)] at hmul
        linarith
      have hterm_bdd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ζ : ℂ, min μ₀ ‖z₀‖ ≤ ‖ζ‖ →
          ‖radialWkbMom cAng q₀ qRad s r ζ‖ ≤ Real.sqrt (3 * A) := by
        intro s hs ζ hζ_lo
        rw [radialWkbMom, norm_lowerSqrt]
        refine Real.sqrt_le_sqrt ?_
        have hhom_nn := homotopyProfile_nonneg hs hq₀ (hq_nonneg r hr)
        have hhom_le := homotopyProfile_le_max (q₀ := q₀) hs ((hq_bdd r hr).trans (le_max_left M 0))
        have hd : homotopyProfile q₀ qRad s r / ‖ζ‖ ≤ Qmax / min μ₀ ‖z₀‖ :=
          div_le_div₀ hQmax hhom_le hmin_pos hζ_lo
        calc ‖radialWkbArg cAng q₀ qRad s r ζ‖
            ≤ ‖(1 : ℂ) + (homotopyProfile q₀ qRad s r : ℂ) / ζ‖ +
                ‖((cAng / r ^ 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
          _ ≤ 1 + homotopyProfile q₀ qRad s r / ‖ζ‖ + cNeg / r ^ 2 := by
              have h12 := norm_add_le (1 : ℂ) ((homotopyProfile q₀ qRad s r : ℂ) / ζ)
              rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg hhom_nn] at h12
              have h3 : ‖((cAng / r ^ 2 : ℝ) : ℂ)‖ = cNeg / r ^ 2 := by
                rw [Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hc_neg.le (sq_nonneg r)),
                  neg_div]
              linarith
          _ ≤ A + 2 * A := by dsimp [A]; linarith
          _ = 3 * A := by ring
      have h1 := hterm_bdd t ht z ((min_le_left _ _).trans (hK_lo z hzK))
      have h2 := hterm_bdd 0 ⟨le_rfl, zero_le_one⟩ z₀ (min_le_right _ _)
      calc ‖radialWkbMom cAng q₀ qRad t r z - radialWkbMom cAng q₀ qRad 0 r z₀‖
          ≤ ‖radialWkbMom cAng q₀ qRad t r z‖ + ‖radialWkbMom cAng q₀ qRad 0 r z₀‖ :=
            norm_sub_le _ _
        _ ≤ C_far := by dsimp [C_far]; linarith
        _ ≤ max C_near C_far := le_max_right _ _
  · refine ⟨2 * Real.sqrt A, by positivity, fun t ht z hzK r hr ↦ ?_⟩
    have h1 : ‖radialWkbMom 0 q₀ qRad t r z‖ ≤ Real.sqrt A := by
      rw [radialWkbMom, norm_lowerSqrt]
      refine Real.sqrt_le_sqrt ?_
      have harg : radialWkbArg 0 q₀ qRad t r z = 1 + (homotopyProfile q₀ qRad t r : ℂ) / z := by
        simp [radialWkbArg]
      rw [harg]
      have hhom_nn := homotopyProfile_nonneg ht hq₀ (hq_nonneg r hr)
      have hhom_le := homotopyProfile_le_max (q₀ := q₀) ht ((hq_bdd r hr).trans (le_max_left M 0))
      calc ‖(1 : ℂ) + (homotopyProfile q₀ qRad t r : ℂ) / z‖
          ≤ ‖(1 : ℂ)‖ + ‖(homotopyProfile q₀ qRad t r : ℂ) / z‖ := norm_add_le _ _
        _ = 1 + homotopyProfile q₀ qRad t r / ‖z‖ := by
            rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hhom_nn]
        _ ≤ A := by
            dsimp [A]
            linarith [div_le_div₀ hQmax hhom_le hmin_pos ((min_le_left _ _).trans (hK_lo z hzK))]
    have h2 : ‖radialWkbMom 0 q₀ qRad 0 r z₀‖ ≤ Real.sqrt A := by
      rw [radialWkbMom, norm_lowerSqrt]
      refine Real.sqrt_le_sqrt ?_
      have harg : radialWkbArg 0 q₀ qRad 0 r z₀ = 1 + (q₀ : ℂ) / z₀ := by simp [radialWkbArg]
      rw [harg]
      calc ‖(1 : ℂ) + (q₀ : ℂ) / z₀‖
          ≤ ‖(1 : ℂ)‖ + ‖(q₀ : ℂ) / z₀‖ := norm_add_le _ _
        _ = 1 + q₀ / ‖z₀‖ := by
            rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq₀]
        _ ≤ A := by
            dsimp [A]
            linarith [div_le_div₀ hQmax (le_max_left q₀ _) hmin_pos (min_le_right _ _)]
    calc ‖radialWkbMom 0 q₀ qRad t r z - radialWkbMom 0 q₀ qRad 0 r z₀‖
        ≤ ‖radialWkbMom 0 q₀ qRad t r z‖ + ‖radialWkbMom 0 q₀ qRad 0 r z₀‖ := norm_sub_le _ _
      _ ≤ 2 * Real.sqrt A := by linarith
  · set r₀ : ℝ := Real.sqrt (cAng / (2 * A))
    have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (div_pos hc_pos (by positivity))
    set C_near : ℝ := 2 * A * R / Real.sqrt cAng
    set C_far : ℝ := 2 * Real.sqrt (3 * A)
    refine ⟨max C_near C_far, by positivity, fun t ht z hzK r hr ↦ ?_⟩
    rcases le_or_gt r r₀ with hr_small | hr_large
    · have hr_pos : 0 < r := hr.1
      have hr2_le : r ^ 2 ≤ cAng / (2 * A) := by
        calc r ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hr_pos.le hr_small 2
          _ = cAng / (2 * A) := Real.sq_sqrt (div_nonneg hc_pos.le (by positivity))
      have hc_ge : 2 * A ≤ cAng / r ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hr_pos)]
        have hmul := mul_le_mul_of_nonneg_left hr2_le (by positivity : (0 : ℝ) ≤ 2 * A)
        rwa [mul_div_cancel₀ _ (by positivity : (2 * A : ℝ) ≠ 0)] at hmul
      have hre_bound : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ζ : ℂ, min μ₀ ‖z₀‖ ≤ ‖ζ‖ → 0 < ζ.im →
          (radialWkbArg cAng q₀ qRad s r ζ).re ≤ -(cAng / (2 * r ^ 2)) := by
        intro s hs ζ hζ_lo _
        have hhom_nn := homotopyProfile_nonneg hs hq₀ (hq_nonneg r hr)
        have hhom_le := homotopyProfile_le_max (q₀ := q₀) hs ((hq_bdd r hr).trans (le_max_left M 0))
        have hre_div : ((homotopyProfile q₀ qRad s r : ℂ) / ζ).re ≤
            ‖(homotopyProfile q₀ qRad s r : ℂ) / ζ‖ := Complex.re_le_norm _
        have hnorm_div : ‖(homotopyProfile q₀ qRad s r : ℂ) / ζ‖ ≤ Qmax / min μ₀ ‖z₀‖ := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hhom_nn]
          exact div_le_div₀ hQmax hhom_le hmin_pos hζ_lo
        have hre_eq : (radialWkbArg cAng q₀ qRad s r ζ).re =
            1 + ((homotopyProfile q₀ qRad s r : ℂ) / ζ).re - cAng / r ^ 2 := by
          simp only [radialWkbArg, Complex.sub_re, Complex.add_re, Complex.one_re,
            Complex.ofReal_re]
        have half_c : cAng / (2 * r ^ 2) = (cAng / r ^ 2) / 2 := by ring
        rw [hre_eq, half_c]; dsimp [A] at hc_ge; linarith
      have hre₁ := hre_bound t ht z ((min_le_left _ _).trans (hK_lo z hzK)) (hK_im z hzK)
      have hre₀ := hre_bound 0 ⟨le_rfl, zero_le_one⟩ z₀ (min_le_right _ _) hz₀
      have hc2_pos : 0 < cAng / (2 * r ^ 2) := div_pos hc_pos (by positivity)
      have him₁ := im_lowerSqrt_le_neg_sqrt (lt_of_le_of_lt hre₁ (neg_neg_of_pos hc2_pos))
        (im_radialWkbArg_nonpos ht hq₀ (hq_nonneg r hr) (hK_im z hzK))
      have him₀ := im_lowerSqrt_le_neg_sqrt (lt_of_le_of_lt hre₀ (neg_neg_of_pos hc2_pos))
        (im_radialWkbArg_nonpos ⟨le_rfl, zero_le_one⟩ hq₀ (hq_nonneg r hr) hz₀)
      have hsqrt_lb : Real.sqrt cAng / (2 * r) ≤
          Real.sqrt (-(radialWkbArg cAng q₀ qRad t r z).re / 2) := by
        have heq : Real.sqrt cAng / (2 * r) = Real.sqrt ((cAng / (2 * r ^ 2)) / 2) := by
          rw [show (cAng / (2 * r ^ 2)) / 2 = cAng / (2 * r) ^ 2 by ring,
            Real.sqrt_div hc_pos.le, Real.sqrt_sq (by positivity)]
        rw [heq]; exact Real.sqrt_le_sqrt (by linarith)
      have hsqrt_lb₀ : Real.sqrt cAng / (2 * r) ≤
          Real.sqrt (-(radialWkbArg cAng q₀ qRad 0 r z₀).re / 2) := by
        have heq : Real.sqrt cAng / (2 * r) = Real.sqrt ((cAng / (2 * r ^ 2)) / 2) := by
          rw [show (cAng / (2 * r ^ 2)) / 2 = cAng / (2 * r) ^ 2 by ring,
            Real.sqrt_div hc_pos.le, Real.sqrt_sq (by positivity)]
        rw [heq]; exact Real.sqrt_le_sqrt (by linarith)
      have hsum_im : (radialWkbMom cAng q₀ qRad t r z + radialWkbMom cAng q₀ qRad 0 r z₀).im ≤
          -(Real.sqrt cAng / r) := by
        rw [Complex.add_im]; dsimp [radialWkbMom]
        have hhalf : Real.sqrt cAng / (2 * r) + Real.sqrt cAng / (2 * r) = Real.sqrt cAng / r := by
          ring
        linarith
      have hsum_norm : Real.sqrt cAng / r ≤
          ‖radialWkbMom cAng q₀ qRad t r z + radialWkbMom cAng q₀ qRad 0 r z₀‖ := by
        calc Real.sqrt cAng / r
            ≤ -(radialWkbMom cAng q₀ qRad t r z + radialWkbMom cAng q₀ qRad 0 r z₀).im := by
              linarith
          _ ≤ |(radialWkbMom cAng q₀ qRad t r z + radialWkbMom cAng q₀ qRad 0 r z₀).im| :=
              neg_le_abs _
          _ ≤ ‖radialWkbMom cAng q₀ qRad t r z + radialWkbMom cAng q₀ qRad 0 r z₀‖ :=
              Complex.abs_im_le_norm _
      have hsum_pos : 0 < Real.sqrt cAng / r := div_pos (Real.sqrt_pos.mpr hc_pos) hr_pos
      have hsum_ne : radialWkbMom cAng q₀ qRad t r z + radialWkbMom cAng q₀ qRad 0 r z₀ ≠ 0 :=
        norm_ne_zero_iff.mp (lt_of_lt_of_le hsum_pos hsum_norm).ne'
      have hrat : radialWkbMom cAng q₀ qRad t r z - radialWkbMom cAng q₀ qRad 0 r z₀ =
          (radialWkbArg cAng q₀ qRad t r z - radialWkbArg cAng q₀ qRad 0 r z₀) /
            (radialWkbMom cAng q₀ qRad t r z + radialWkbMom cAng q₀ qRad 0 r z₀) := by
        rw [eq_div_iff hsum_ne]
        exact lowerSqrt_sub_mul_add _ _
      rw [hrat, norm_div]
      have hq_le : ‖radialWkbArg cAng q₀ qRad t r z - radialWkbArg cAng q₀ qRad 0 r z₀‖ /
            ‖radialWkbMom cAng q₀ qRad t r z + radialWkbMom cAng q₀ qRad 0 r z₀‖ ≤
          C_near := by
        calc ‖radialWkbArg cAng q₀ qRad t r z - radialWkbArg cAng q₀ qRad 0 r z₀‖ /
              ‖radialWkbMom cAng q₀ qRad t r z + radialWkbMom cAng q₀ qRad 0 r z₀‖
            ≤ (2 * A) / (Real.sqrt cAng / r) :=
              div_le_div₀ (by positivity) (hdiff_bdd t ht z hzK r hr) hsum_pos hsum_norm
          _ = 2 * A * r / Real.sqrt cAng := by
              field_simp [hr_pos.ne', (Real.sqrt_pos.mpr hc_pos).ne']
          _ ≤ 2 * A * R / Real.sqrt cAng := by gcongr; exact hr.2.le
      exact hq_le.trans (le_max_left _ _)
    · have hr2_gt : cAng / (2 * A) < r ^ 2 := by
        calc cAng / (2 * A) = r₀ ^ 2 := (Real.sq_sqrt (div_nonneg hc_pos.le (by positivity))).symm
          _ < r ^ 2 := pow_lt_pow_left₀ hr_large hr₀_pos.le two_ne_zero
      have hc_le : cAng / r ^ 2 ≤ 2 * A := by
        rw [div_le_iff₀ (sq_pos_of_pos (hr₀_pos.trans hr_large))]
        have hmul := mul_lt_mul_of_pos_left hr2_gt (by positivity : (0 : ℝ) < 2 * A)
        rw [mul_div_cancel₀ _ (by positivity : (2 * A : ℝ) ≠ 0)] at hmul
        linarith
      have hterm_bdd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ζ : ℂ, min μ₀ ‖z₀‖ ≤ ‖ζ‖ →
          ‖radialWkbMom cAng q₀ qRad s r ζ‖ ≤ Real.sqrt (3 * A) := by
        intro s hs ζ hζ_lo
        rw [radialWkbMom, norm_lowerSqrt]
        refine Real.sqrt_le_sqrt ?_
        have hhom_nn := homotopyProfile_nonneg hs hq₀ (hq_nonneg r hr)
        have hhom_le := homotopyProfile_le_max (q₀ := q₀) hs ((hq_bdd r hr).trans (le_max_left M 0))
        have hd : homotopyProfile q₀ qRad s r / ‖ζ‖ ≤ Qmax / min μ₀ ‖z₀‖ :=
          div_le_div₀ hQmax hhom_le hmin_pos hζ_lo
        calc ‖radialWkbArg cAng q₀ qRad s r ζ‖
            ≤ ‖(1 : ℂ) + (homotopyProfile q₀ qRad s r : ℂ) / ζ‖ +
                ‖((cAng / r ^ 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
          _ ≤ 1 + homotopyProfile q₀ qRad s r / ‖ζ‖ + cAng / r ^ 2 := by
              have h12 := norm_add_le (1 : ℂ) ((homotopyProfile q₀ qRad s r : ℂ) / ζ)
              rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg hhom_nn] at h12
              have h3 : ‖((cAng / r ^ 2 : ℝ) : ℂ)‖ = cAng / r ^ 2 := by
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              linarith
          _ ≤ A + 2 * A := by dsimp [A]; linarith
          _ = 3 * A := by ring
      have h1 := hterm_bdd t ht z ((min_le_left _ _).trans (hK_lo z hzK))
      have h2 := hterm_bdd 0 ⟨le_rfl, zero_le_one⟩ z₀ (min_le_right _ _)
      calc ‖radialWkbMom cAng q₀ qRad t r z - radialWkbMom cAng q₀ qRad 0 r z₀‖
          ≤ ‖radialWkbMom cAng q₀ qRad t r z‖ + ‖radialWkbMom cAng q₀ qRad 0 r z₀‖ :=
            norm_sub_le _ _
        _ ≤ C_far := by dsimp [C_far]; linarith
        _ ≤ max C_near C_far := le_max_right _ _

private lemma integrableOn_sub_radialWkbMom {cAng R q₀ M : ℝ} {qRad : ℝ → ℝ} {t : ℝ} {z₁ z₀ : ℂ}
    (hR : 0 < R) (ht : t ∈ Icc 0 1) (hq₀ : 0 ≤ q₀)
    (hq_meas : AEStronglyMeasurable qRad (volume.restrict (Ioo 0 R)))
    (hq_nonneg : ∀ r ∈ Ioo 0 R, 0 ≤ qRad r) (hq_bdd : ∀ r ∈ Ioo 0 R, qRad r ≤ M)
    (hz₁ : 0 < z₁.im) (hz₀ : 0 < z₀.im) :
    IntegrableOn (fun r ↦ radialWkbMom cAng q₀ qRad t r z₁ - radialWkbMom cAng q₀ qRad 0 r z₀)
      (Ioo 0 R) := by
  have hz₁_pos : 0 < ‖z₁‖ := lt_of_lt_of_le hz₁ (Complex.im_le_norm z₁)
  obtain ⟨C, _, hC⟩ := exists_norm_sub_radialWkbMom_le hR hq₀ hq_nonneg hq_bdd
    (K := {z₁}) (fun z hz ↦ by rwa [mem_singleton_iff.mp hz]) z₀ hz₀
    hz₁_pos (fun z hz ↦ by rw [mem_singleton_iff.mp hz])
  have hmeas : AEStronglyMeasurable
      (fun r ↦ radialWkbMom cAng q₀ qRad t r z₁ - radialWkbMom cAng q₀ qRad 0 r z₀)
      (volume.restrict (Ioo 0 R)) :=
    (aestronglyMeasurable_radialWkbMom cAng q₀ hq_meas t z₁).sub
      (aestronglyMeasurable_radialWkbMom cAng q₀ hq_meas 0 z₀)
  have hfin : volume (Ioo 0 R) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  refine Integrable.mono' (integrableOn_const (C := C) hfin) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact hC t ht z₁ (mem_singleton z₁) r hr

/-- Continuous `ℝ`-linear map `(ds, dz) ↦ (a * ds) - (b * dz)` on `ℝ × ℂ →L[ℝ] ℂ`. -/
private def radialWkbFDerivCLM (a b : ℂ) : ℝ × ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℂ) a) -
    ((ContinuousLinearMap.mulLeftRight ℝ ℂ b (1 : ℂ)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))

private lemma radialWkbFDerivCLM_apply (a b : ℂ) (p : ℝ × ℂ) :
    radialWkbFDerivCLM a b p = (p.1 : ℂ) * a - b * p.2 := by
  simp [radialWkbFDerivCLM, Complex.real_smul, mul_one]

private lemma norm_radialWkbFDerivCLM_le (a b : ℂ) :
    ‖radialWkbFDerivCLM a b‖ ≤ ‖a‖ + ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
  rw [radialWkbFDerivCLM_apply]
  have hp1 : ‖(p.1 : ℂ)‖ ≤ ‖p‖ := by
    rw [Complex.norm_real]; exact norm_fst_le p
  have hp2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  calc ‖(p.1 : ℂ) * a - b * p.2‖
      ≤ ‖(p.1 : ℂ) * a‖ + ‖b * p.2‖ := norm_sub_le _ _
    _ = ‖a‖ * ‖(p.1 : ℂ)‖ + ‖b‖ * ‖p.2‖ := by rw [norm_mul, norm_mul, mul_comm ‖(p.1 : ℂ)‖]
    _ ≤ ‖a‖ * ‖p‖ + ‖b‖ * ‖p‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hp1 (norm_nonneg a))
          (mul_le_mul_of_nonneg_left hp2 (norm_nonneg b))
    _ = (‖a‖ + ‖b‖) * ‖p‖ := by ring

private lemma continuous_radialWkbFDerivCLM :
    Continuous fun ab : ℂ × ℂ ↦ radialWkbFDerivCLM ab.1 ab.2 := by
  refine continuous_iff_continuousAt.mpr fun ⟨a₀, b₀⟩ ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / 2, half_pos hε, fun ⟨a, b⟩ hab ↦ ?_⟩
  have hsub : radialWkbFDerivCLM a b - radialWkbFDerivCLM a₀ b₀ =
      radialWkbFDerivCLM (a - a₀) (b - b₀) := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    rcases p with ⟨ds, dz⟩
    change radialWkbFDerivCLM a b (ds, dz) - radialWkbFDerivCLM a₀ b₀ (ds, dz) =
      radialWkbFDerivCLM (a - a₀) (b - b₀) (ds, dz)
    simp only [radialWkbFDerivCLM_apply]
    ring
  rw [dist_eq_norm, hsub]
  have ha : ‖a - a₀‖ < ε / 2 :=
    lt_of_le_of_lt (norm_fst_le (a - a₀, b - b₀)) (by simpa [dist_eq_norm] using hab)
  have hb : ‖b - b₀‖ < ε / 2 :=
    lt_of_le_of_lt (norm_snd_le (a - a₀, b - b₀)) (by simpa [dist_eq_norm] using hab)
  linarith [norm_radialWkbFDerivCLM_le (a - a₀) (b - b₀)]

/-- Fréchet derivative of `(s, z) ↦ radialWkbMom cAng q₀ qRad s r z - c₀` at `(s, z)` when
`s ∈ [0, 1)`, `0 < q₀`, `0 ≤ qRad r`, and `0 < z.im`. -/
private lemma hasFDerivAt_sub_radialWkbMom {cAng q₀ : ℝ} {qRad : ℝ → ℝ} {s r : ℝ} {z c₀ : ℂ}
    (hs : s ∈ Ico 0 1) (hq₀ : 0 < q₀) (hq : 0 ≤ qRad r) (hz : 0 < z.im) :
    HasFDerivAt (fun p : ℝ × ℂ ↦ radialWkbMom cAng q₀ qRad p.1 r p.2 - c₀)
      (radialWkbFDerivCLM
        (((qRad r - q₀ : ℝ) : ℂ) / (2 * z * radialWkbMom cAng q₀ qRad s r z))
        ((homotopyProfile q₀ qRad s r : ℂ) / (2 * z ^ 2 * radialWkbMom cAng q₀ qRad s r z)))
      (s, z) := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have him_neg : (radialWkbArg cAng q₀ qRad s r z).im < 0 :=
    im_radialWkbArg_neg hs hq₀ hq hz
  have hw_ne : radialWkbArg cAng q₀ qRad s r z ≠ 0 :=
    fun h ↦ by simp [h] at him_neg
  have hls : HasFDerivAt lowerSqrt
      ((ContinuousLinearMap.toSpanSingleton ℂ
        (1 / (2 * radialWkbMom cAng q₀ qRad s r z))).restrictScalars ℝ)
      (radialWkbArg cAng q₀ qRad s r z) :=
    (hasDerivAt_lowerSqrt_of_im_nonpos hw_ne him_neg.le).hasFDerivAt.restrictScalars ℝ
  have hhom_fderiv : HasFDerivAt (fun p : ℝ × ℂ ↦ (homotopyProfile q₀ qRad p.1 r : ℂ))
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℂ) ((qRad r - q₀ : ℝ) : ℂ))
      (s, z) := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ (homotopyProfile q₀ qRad t r : ℂ))
        ((qRad r - q₀ : ℝ) : ℂ) s := by
      have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_homotopyProfile q₀ qRad s r)
      exact hc.congr_deriv (by simp)
    exact hd1.hasFDerivAt.comp (s, z) (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt
  have hinv_fderiv : HasFDerivAt (fun p : ℝ × ℂ ↦ p.2⁻¹)
      (((ContinuousLinearMap.toSpanSingleton ℂ (-((z ^ 2)⁻¹))).restrictScalars ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) (s, z) := by
    have hd2 := (hasDerivAt_inv hz_ne).hasFDerivAt.restrictScalars ℝ
    exact hd2.comp (s, z) (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt
  have hquot_fderiv := HasFDerivAt.comp (𝕜 := ℝ) (s, z)
    ((ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.hasFDerivAt
      ((homotopyProfile q₀ qRad s r : ℂ), z⁻¹))
    (hhom_fderiv.prodMk hinv_fderiv)
  have harg_fderiv :=
    ((hasFDerivAt_const (1 : ℂ) (s, z)).add hquot_fderiv).sub
      (hasFDerivAt_const ((cAng / r ^ 2 : ℝ) : ℂ) (s, z))
  have hcomp := (hls.comp (s, z) harg_fderiv).sub (hasFDerivAt_const c₀ (s, z))
  have hfun_eq : (fun p : ℝ × ℂ ↦ radialWkbMom cAng q₀ qRad p.1 r p.2 - c₀) =
      fun p : ℝ × ℂ ↦ lowerSqrt ((1 : ℂ) +
        ((ContinuousLinearMap.mul ℝ ℂ) (homotopyProfile q₀ qRad p.1 r : ℂ)) p.2⁻¹ -
        ((cAng / r ^ 2 : ℝ) : ℂ)) - c₀ := by
    ext p
    simp [radialWkbMom, radialWkbArg, div_eq_mul_inv]
  rw [hfun_eq]
  refine hcomp.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun p ↦ ?_
  rcases p with ⟨ds, dz⟩
  simp [radialWkbFDerivCLM_apply, IsBoundedBilinearMap.deriv_apply, Complex.real_smul]
  have hmom_ne : radialWkbMom cAng q₀ qRad s r z ≠ 0 := lowerSqrt_ne_zero hw_ne
  field_simp [hz_ne, hmom_ne]; ring

/-- Shared radial WKB action conservation theorem: if `lam : ℝ → ℂ` is continuous on `[0, 1]`,
differentiable on `(0, 1)`, satisfies `0 < (lam t).im` on `[0, 1]`, and solves the radial WKB
spectral ODE on `(0, 1)`, then `s ↦ ∫ r in Ioo 0 R, (radialWkbMom s - radialWkbMom 0)` has zero
derivative on `(0, 1)` and vanishes identically on `[0, 1]`. -/
theorem radialWkbAction_deriv_zero_and_eq_zero {cAng R q₀ M : ℝ} {qRad : ℝ → ℝ}
    {lam : ℝ → ℂ} (hR : 0 < R) (hq₀ : 0 < q₀)
    (hq_meas : AEStronglyMeasurable qRad (volume.restrict (Ioo 0 R)))
    (hq_nonneg : ∀ r ∈ Ioo 0 R, 0 ≤ qRad r) (hq_bdd : ∀ r ∈ Ioo 0 R, qRad r ≤ M)
    (hlam_cont : ContinuousOn lam (Icc 0 1))
    (hlam_diff : DifferentiableOn ℝ lam (Ioo 0 1))
    (hlam_im : ∀ t ∈ Icc 0 1, 0 < (lam t).im)
    (hode : ∀ t ∈ Ioo 0 1,
      deriv lam t / lam t =
        (∫ r in Ioo 0 R, ((qRad r - q₀ : ℝ) : ℂ) / radialWkbMom cAng q₀ qRad t r (lam t)) /
          (∫ r in Ioo 0 R,
            (homotopyProfile q₀ qRad t r : ℂ) / radialWkbMom cAng q₀ qRad t r (lam t)) ∧
      (∫ r in Ioo 0 R,
        (homotopyProfile q₀ qRad t r : ℂ) / radialWkbMom cAng q₀ qRad t r (lam t)) ≠ 0) :
    (∀ t ∈ Ioo 0 1,
      HasDerivAt
        (fun s ↦ ∫ r in Ioo 0 R,
          (radialWkbMom cAng q₀ qRad s r (lam s) - radialWkbMom cAng q₀ qRad 0 r (lam 0)))
        0 t) ∧
    (∫ r in Ioo 0 R,
      (radialWkbMom cAng q₀ qRad 1 r (lam 1) - radialWkbMom cAng q₀ qRad 0 r (lam 0))) = 0 := by
  set G : ℝ → ℂ := fun s ↦
    ∫ r in Ioo 0 R,
      (radialWkbMom cAng q₀ qRad s r (lam s) - radialWkbMom cAng q₀ qRad 0 r (lam 0))
  have hderiv_zero : ∀ t₀ ∈ Ioo 0 1, HasDerivAt G 0 t₀ := by
    intro t₀ ht₀
    set z₀ := lam t₀
    have hz₀_im : 0 < z₀.im := hlam_im t₀ (Ioo_subset_Icc_self ht₀)
    have hz₀_ne : z₀ ≠ 0 := fun h ↦ by simp [h] at hz₀_im
    set εt_lo : ℝ := t₀ / 2
    set εt_hi : ℝ := (t₀ + 1) / 2
    set εz : ℝ := z₀.im / 2
    have hεz_pos : 0 < εz := half_pos hz₀_im
    set U : Set (ℝ × ℂ) := Ioo εt_lo εt_hi ×ˢ Metric.ball z₀ εz
    have hU_nhds : U ∈ 𝓝 (t₀, z₀) :=
      prod_mem_nhds (Ioo_mem_nhds (by dsimp [εt_lo]; linarith [ht₀.1])
        (by dsimp [εt_hi]; linarith [ht₀.2])) (Metric.ball_mem_nhds z₀ hεz_pos)
    have hU_props : ∀ p ∈ U, p.1 ∈ Ico (0 : ℝ) 1 ∧ (1 - εt_hi) ≤ 1 - p.1 ∧
        εz ≤ p.2.im ∧ εz ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ ‖z₀‖ + εz := by
      rintro ⟨s, z⟩ ⟨hs, hz⟩
      have hs_Ico : s ∈ Ico (0 : ℝ) 1 :=
        ⟨by dsimp [εt_lo] at hs; linarith [ht₀.1, hs.1],
         by dsimp [εt_hi] at hs; linarith [ht₀.2, hs.2]⟩
      have hz_dist : ‖z - z₀‖ < εz := by simpa [dist_eq_norm] using hz
      have him_diff : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
      have hz_im : εz ≤ z.im := by
        have := (abs_le.mp him_diff).1
        dsimp [εz] at hz_dist ⊢; linarith
      have hz_norm_lo : εz ≤ ‖z‖ := hz_im.trans (Complex.im_le_norm z)
      have hz_norm_hi : ‖z‖ ≤ ‖z₀‖ + εz := by
        calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
          _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
          _ ≤ ‖z₀‖ + εz := by linarith
      exact ⟨hs_Ico, by linarith [hs.2], hz_im, hz_norm_lo, hz_norm_hi⟩
    set F : ℝ × ℂ → ℝ → ℂ := fun p r ↦
      radialWkbMom cAng q₀ qRad p.1 r p.2 - radialWkbMom cAng q₀ qRad 0 r (lam 0)
    set F' : ℝ × ℂ → ℝ → (ℝ × ℂ →L[ℝ] ℂ) := fun p r ↦
      radialWkbFDerivCLM
        (((qRad r - q₀ : ℝ) : ℂ) / (2 * p.2 * radialWkbMom cAng q₀ qRad p.1 r p.2))
        ((homotopyProfile q₀ qRad p.1 r : ℂ) /
          (2 * p.2 ^ 2 * radialWkbMom cAng q₀ qRad p.1 r p.2))
    set Qmax : ℝ := max q₀ (max M 0)
    have hQmax : 0 ≤ Qmax := le_max_of_le_right (le_max_right M 0)
    set δ_mom : ℝ := Real.sqrt ((1 - εt_hi) * q₀ * εz / (‖z₀‖ + εz) ^ 2)
    have h1_sub : 0 < 1 - εt_hi := by dsimp [εt_hi]; linarith [ht₀.2]
    have hhi_pos : 0 < ‖z₀‖ + εz := by linarith [norm_nonneg z₀, hεz_pos]
    have hδ_pos : 0 < δ_mom :=
      Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos h1_sub hq₀) hεz_pos) (sq_pos_of_pos hhi_pos))
    set B_const : ℝ := (Qmax + q₀) / (2 * εz * δ_mom) + Qmax / (2 * εz ^ 2 * δ_mom)
    have hmom_lb_U : ∀ p ∈ U, ∀ r ∈ Ioo 0 R, δ_mom ≤ ‖radialWkbMom cAng q₀ qRad p.1 r p.2‖ := by
      intro p hp r hr
      obtain ⟨hs_Ico, hs_hi, hz_im, _, hz_norm_hi⟩ := hU_props p hp
      have hlb := norm_radialWkbMom_lower_bound (cAng := cAng) hs_Ico hq₀ (hq_nonneg r hr)
        (lt_of_lt_of_le hεz_pos hz_im)
      refine le_trans (Real.sqrt_le_sqrt ?_) hlb
      have hnum_le : (1 - εt_hi) * q₀ * εz ≤ (1 - p.1) * q₀ * p.2.im :=
        mul_le_mul (mul_le_mul_of_nonneg_right hs_hi hq₀.le) hz_im hεz_pos.le
          (mul_nonneg (sub_nonneg.mpr hs_Ico.2.le) hq₀.le)
      have hden_pos : 0 < ‖p.2‖ ^ 2 :=
        sq_pos_of_pos (lt_of_lt_of_le hεz_pos (hz_im.trans (Complex.im_le_norm p.2)))
      have hden_le : ‖p.2‖ ^ 2 ≤ (‖z₀‖ + εz) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg p.2) hz_norm_hi 2
      have hb_nn : 0 ≤ (1 - p.1) * q₀ * p.2.im :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hs_Ico.2.le) hq₀.le) (hεz_pos.le.trans hz_im)
      exact div_le_div₀ hb_nn hnum_le hden_pos hden_le
    have hF'_bound : ∀ p ∈ U, ∀ r ∈ Ioo 0 R, ‖F' p r‖ ≤ B_const := by
      intro p hp r hr
      obtain ⟨hs_Ico, _, _, hz_norm_lo, _⟩ := hU_props p hp
      have hmom_lb := hmom_lb_U p hp r hr
      have hq_abs : |qRad r - q₀| ≤ Qmax + q₀ := by
        rw [abs_sub_le_iff]
        have hqr_nn := hq_nonneg r hr
        have hqr_le : qRad r ≤ Qmax :=
          (hq_bdd r hr).trans ((le_max_left M 0).trans (le_max_right q₀ _))
        exact ⟨by linarith, by linarith⟩
      have hhom_nn := homotopyProfile_nonneg ⟨hs_Ico.1, hs_Ico.2.le⟩ hq₀.le (hq_nonneg r hr)
      have hhom_le : homotopyProfile q₀ qRad p.1 r ≤ Qmax :=
        homotopyProfile_le_max ⟨hs_Ico.1, hs_Ico.2.le⟩ ((hq_bdd r hr).trans (le_max_left M 0))
      have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      have hc1 : ‖((qRad r - q₀ : ℝ) : ℂ) /
          (2 * p.2 * radialWkbMom cAng q₀ qRad p.1 r p.2)‖ ≤
          (Qmax + q₀) / (2 * εz * δ_mom) := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, hnorm2]
        refine div_le_div₀ (by positivity) hq_abs (by positivity) ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left hz_norm_lo zero_le_two) hmom_lb
          hδ_pos.le (by positivity)
      have hc2 : ‖(homotopyProfile q₀ qRad p.1 r : ℂ) /
          (2 * p.2 ^ 2 * radialWkbMom cAng q₀ qRad p.1 r p.2)‖ ≤
          Qmax / (2 * εz ^ 2 * δ_mom) := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hhom_nn,
          norm_mul, norm_mul, hnorm2, norm_pow]
        refine div_le_div₀ hQmax hhom_le (by positivity) ?_
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hεz_pos.le hz_norm_lo 2) zero_le_two)
          hmom_lb hδ_pos.le (by positivity)
      calc ‖F' p r‖ ≤ _ := norm_radialWkbFDerivCLM_le _ _
        _ ≤ B_const := by dsimp [B_const]; linarith
    have hF'_meas : AEStronglyMeasurable (F' (t₀, z₀)) (volume.restrict (Ioo 0 R)) := by
      have hm_inv : AEStronglyMeasurable
          (fun r ↦ (radialWkbMom cAng q₀ qRad t₀ r z₀)⁻¹) (volume.restrict (Ioo 0 R)) :=
        (aestronglyMeasurable_radialWkbMom cAng q₀ hq_meas t₀ z₀).inv₀
      have hm1 : AEStronglyMeasurable
          (fun r ↦ ((qRad r - q₀ : ℝ) : ℂ) / (2 * z₀ * radialWkbMom cAng q₀ qRad t₀ r z₀))
          (volume.restrict (Ioo 0 R)) := by
        have h := (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hq_meas.sub (aestronglyMeasurable_const (b := q₀)))).mul
          (hm_inv.mul_const (2 * z₀)⁻¹)
        exact h.congr (Eventually.of_forall fun r ↦ by dsimp; rw [mul_inv, div_eq_mul_inv]; ring)
      have hm2 : AEStronglyMeasurable
          (fun r ↦ (homotopyProfile q₀ qRad t₀ r : ℂ) /
            (2 * z₀ ^ 2 * radialWkbMom cAng q₀ qRad t₀ r z₀))
          (volume.restrict (Ioo 0 R)) := by
        have hm_hom : AEStronglyMeasurable (fun r ↦ homotopyProfile q₀ qRad t₀ r)
            (volume.restrict (Ioo 0 R)) :=
          aestronglyMeasurable_const.add (hq_meas.const_mul t₀)
        have h := (Complex.continuous_ofReal.comp_aestronglyMeasurable hm_hom).mul
          (hm_inv.mul_const (2 * z₀ ^ 2)⁻¹)
        exact h.congr (Eventually.of_forall fun r ↦ by dsimp; rw [mul_inv, div_eq_mul_inv]; ring)
      exact continuous_radialWkbFDerivCLM.comp_aestronglyMeasurable (hm1.prodMk hm2)
    have hfin : volume (Ioo 0 R) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have hΦ_fderiv : HasFDerivAt (fun p : ℝ × ℂ ↦ ∫ r in Ioo 0 R, F p r)
        (∫ r in Ioo 0 R, F' (t₀, z₀) r) (t₀, z₀) := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ ↦ B_const)
        hU_nhds ?_ ?_ hF'_meas ?_ (integrableOn_const hfin) ?_
      · refine Eventually.of_forall fun p ↦ ?_
        exact (aestronglyMeasurable_radialWkbMom cAng q₀ hq_meas p.1 p.2).sub
          (aestronglyMeasurable_radialWkbMom cAng q₀ hq_meas 0 (lam 0))
      · exact integrableOn_sub_radialWkbMom hR (Ioo_subset_Icc_self ht₀) hq₀.le
          hq_meas hq_nonneg hq_bdd hz₀_im (hlam_im 0 ⟨le_rfl, zero_le_one⟩)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr p hp
        exact hF'_bound p hp r hr
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr p hp
        obtain ⟨hs_Ico, _, hz_im, _, _⟩ := hU_props p hp
        exact hasFDerivAt_sub_radialWkbMom hs_Ico hq₀ (hq_nonneg r hr)
          (lt_of_lt_of_le hεz_pos hz_im)
    have hlam_hd : HasDerivAt lam (deriv lam t₀) t₀ :=
      ((hlam_diff t₀ ht₀).differentiableAt (Ioo_mem_nhds ht₀.1 ht₀.2)).hasDerivAt
    have hcurve : HasDerivAt (fun s : ℝ ↦ (s, lam s)) (1, deriv lam t₀) t₀ :=
      (hasDerivAt_id t₀).prodMk hlam_hd
    have hchain : HasDerivAt G ((∫ r in Ioo 0 R, F' (t₀, z₀) r) (1, deriv lam t₀)) t₀ := by
      change HasDerivAt (fun s ↦ (fun p : ℝ × ℂ ↦ ∫ r in Ioo 0 R, F p r) (s, lam s)) _ t₀
      exact HasFDerivAt.comp_hasDerivAt t₀ hΦ_fderiv hcurve
    refine hchain.congr_deriv ?_
    have ht₀_U : (t₀, z₀) ∈ U :=
      ⟨⟨by dsimp [εt_lo]; linarith [ht₀.1], by dsimp [εt_hi]; linarith [ht₀.2]⟩,
       Metric.mem_ball_self hεz_pos⟩
    have hF'_int : IntegrableOn (F' (t₀, z₀)) (Ioo 0 R) := by
      refine Integrable.mono' (integrableOn_const (C := B_const) hfin) hF'_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hF'_bound (t₀, z₀) ht₀_U r hr
    let evalCLM : (ℝ × ℂ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (1, deriv lam t₀)
    have heval : (∫ r in Ioo 0 R, F' (t₀, z₀) r) (1, deriv lam t₀) =
        ∫ r in Ioo 0 R, F' (t₀, z₀) r (1, deriv lam t₀) :=
      (evalCLM.integral_comp_comm hF'_int).symm
    rw [heval]
    have hpt : ∀ r, F' (t₀, z₀) r (1, deriv lam t₀) =
        (1 / (2 * z₀)) * (((qRad r - q₀ : ℝ) : ℂ) / radialWkbMom cAng q₀ qRad t₀ r z₀) -
          (deriv lam t₀ / (2 * z₀ ^ 2)) *
            ((homotopyProfile q₀ qRad t₀ r : ℂ) / radialWkbMom cAng q₀ qRad t₀ r z₀) := by
      intro r
      dsimp [F']
      rw [radialWkbFDerivCLM_apply, Complex.ofReal_one, one_mul]
      ring
    simp_rw [hpt]
    have hint1 : IntegrableOn
        (fun r ↦ ((qRad r - q₀ : ℝ) : ℂ) / radialWkbMom cAng q₀ qRad t₀ r z₀) (Ioo 0 R) := by
      refine integrableOn_div_radialWkbMom ⟨ht₀.1.le, ht₀.2⟩ hq₀ hz₀_im hq_meas hq_nonneg
        (hq_meas.sub aestronglyMeasurable_const) (B := Qmax + q₀) fun r hr ↦ ?_
      rw [abs_sub_le_iff]
      have hqr_nn := hq_nonneg r hr
      have hqr_le : qRad r ≤ Qmax :=
        (hq_bdd r hr).trans ((le_max_left M 0).trans (le_max_right q₀ _))
      exact ⟨by linarith, by linarith⟩
    have hint2 : IntegrableOn
        (fun r ↦ (homotopyProfile q₀ qRad t₀ r : ℂ) / radialWkbMom cAng q₀ qRad t₀ r z₀)
        (Ioo 0 R) := by
      refine integrableOn_div_radialWkbMom ⟨ht₀.1.le, ht₀.2⟩ hq₀ hz₀_im hq_meas hq_nonneg
        (aestronglyMeasurable_const.add (hq_meas.const_mul t₀)) (B := Qmax) fun r hr ↦ ?_
      rw [abs_of_nonneg (homotopyProfile_nonneg (Ioo_subset_Icc_self ht₀) hq₀.le (hq_nonneg r hr))]
      exact homotopyProfile_le_max (Ioo_subset_Icc_self ht₀)
        ((hq_bdd r hr).trans (le_max_left M 0))
    rw [integral_sub (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul]
    obtain ⟨hode_eq, hden_ne⟩ := hode t₀ ht₀
    dsimp [z₀] at *
    have hrel : deriv lam t₀ *
        (∫ r in Ioo 0 R,
          (homotopyProfile q₀ qRad t₀ r : ℂ) / radialWkbMom cAng q₀ qRad t₀ r (lam t₀)) =
        lam t₀ *
          (∫ r in Ioo 0 R,
            ((qRad r - q₀ : ℝ) : ℂ) / radialWkbMom cAng q₀ qRad t₀ r (lam t₀)) := by
      have h1 := (div_eq_div_iff hz₀_ne hden_ne).mp hode_eq
      linear_combination h1
    field_simp [hz₀_ne]
    linear_combination -hrel
  have hG_cont : ContinuousOn G (Icc 0 1) := by
    have hIcc_ne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    obtain ⟨s_min, hs_min, hmin_im⟩ := isCompact_Icc.exists_isMinOn hIcc_ne
      (Complex.continuous_im.comp_continuousOn hlam_cont)
    have hμ₀_pos : 0 < (lam s_min).im := hlam_im s_min hs_min
    have hK_lo : ∀ z ∈ lam '' Icc 0 1, (lam s_min).im ≤ ‖z‖ := by
      rintro z ⟨s, hs, rfl⟩
      exact (hmin_im hs).trans (Complex.im_le_norm (lam s))
    have hK_im : ∀ z ∈ lam '' Icc 0 1, 0 < z.im := by
      rintro z ⟨s, hs, rfl⟩; exact hlam_im s hs
    obtain ⟨C_dom, _, hC_dom⟩ := exists_norm_sub_radialWkbMom_le hR hq₀.le hq_nonneg hq_bdd
      hK_im (lam 0) (hlam_im 0 ⟨le_rfl, zero_le_one⟩) hμ₀_pos hK_lo
    intro t ht
    rw [ContinuousWithinAt]
    have hfin : volume (Ioo 0 R) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_dom) ?_ ?_
      (integrableOn_const hfin) ?_
    · refine Eventually.of_forall fun s ↦ ?_
      exact (aestronglyMeasurable_radialWkbMom cAng q₀ hq_meas s (lam s)).sub
        (aestronglyMeasurable_radialWkbMom cAng q₀ hq_meas 0 (lam 0))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hC_dom s hs (lam s) (mem_image_of_mem lam hs) r hr
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have harg_cont : ContinuousWithinAt
          (fun s ↦ radialWkbArg cAng q₀ qRad s r (lam s)) (Icc 0 1) t := by
        unfold radialWkbArg homotopyProfile
        have hhom_c : ContinuousWithinAt
            (fun s : ℝ ↦ (((1 - s) * q₀ + s * qRad r : ℝ) : ℂ)) (Icc 0 1) t :=
          Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
            (((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_id.mul continuous_const)).continuousWithinAt
        have hz_ne : lam t ≠ 0 := fun h ↦ by have := hlam_im t ht; simp [h] at this
        exact (continuousWithinAt_const.add (hhom_c.div (hlam_cont t ht) hz_ne)).sub
          continuousWithinAt_const
      have him_le : (radialWkbArg cAng q₀ qRad t r (lam t)).im ≤ 0 :=
        im_radialWkbArg_nonpos ht hq₀.le (hq_nonneg r hr) (hlam_im t ht)
      have hmaps : MapsTo (fun s ↦ radialWkbArg cAng q₀ qRad s r (lam s))
          (Icc 0 1) {w : ℂ | w.im ≤ 0} :=
        fun s hs ↦ im_radialWkbArg_nonpos hs hq₀.le (hq_nonneg r hr) (hlam_im s hs)
      have hmom_cont : ContinuousWithinAt
          (fun s ↦ radialWkbMom cAng q₀ qRad s r (lam s)) (Icc 0 1) t :=
        ContinuousWithinAt.comp (g := lowerSqrt)
          (f := fun s ↦ radialWkbArg cAng q₀ qRad s r (lam s))
          (continuousWithinAt_lowerSqrt_im_nonpos him_le) harg_cont hmaps
      exact hmom_cont.sub continuousWithinAt_const
  refine ⟨hderiv_zero, ?_⟩
  have hG0 : G 0 = 0 := by simp [G]
  have hre_const : (G 1).re = (G 0).re := by
    have hcont_re : ContinuousOn (fun s ↦ (G s).re) (Icc 0 1) :=
      Complex.continuous_re.comp_continuousOn hG_cont
    have hdiff_re : DifferentiableOn ℝ (fun s ↦ (G s).re) (Ioo 0 1) := fun s hs ↦
      ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
        (hderiv_zero s hs)).differentiableAt).differentiableWithinAt
    obtain ⟨c, hc_mem, hslope⟩ :=
      exists_deriv_eq_slope (fun s ↦ (G s).re) zero_lt_one hcont_re hdiff_re
    have hc0 : deriv (fun s ↦ (G s).re) c = 0 :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt c (hderiv_zero c hc_mem)).deriv
    rw [hc0, sub_zero, div_one] at hslope
    linarith
  have him_const : (G 1).im = (G 0).im := by
    have hcont_im : ContinuousOn (fun s ↦ (G s).im) (Icc 0 1) :=
      Complex.continuous_im.comp_continuousOn hG_cont
    have hdiff_im : DifferentiableOn ℝ (fun s ↦ (G s).im) (Ioo 0 1) := fun s hs ↦
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
        (hderiv_zero s hs)).differentiableAt).differentiableWithinAt
    obtain ⟨c, hc_mem, hslope⟩ :=
      exists_deriv_eq_slope (fun s ↦ (G s).im) zero_lt_one hcont_im hdiff_im
    have hc0 : deriv (fun s ↦ (G s).im) c = 0 :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt c (hderiv_zero c hc_mem)).deriv
    rw [hc0, sub_zero, div_one] at hslope
    linarith
  have hG1 : G 1 = G 0 := Complex.ext hre_const him_const
  rwa [hG0] at hG1

end Papers.arxiv_2610_23428

end
