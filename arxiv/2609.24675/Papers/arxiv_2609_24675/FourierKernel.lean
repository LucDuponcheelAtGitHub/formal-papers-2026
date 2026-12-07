module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiaosheng Zhang, Lin Zhou, Xuelong Li,
   "Exact Second-Order Asymptotics for Covert Communication over DMCs with Variational Distance
   Constraints", arXiv:2609.24675 (v2), https://arxiv.org/abs/2609.24675v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# The Laplace Smoothing Kernel, Fourier Inversion, and Gaussian Desmoothing Bounds

This module formalizes the analytic Fourier and Gaussian-smoothing kernel toolkit used to
approximate the variational-distance overlap expectation $\mathbb{E}[e^{-|L_{m,\ell}|/2}]$ in
arXiv:2609.24675v2.

## Main declarations

- `Papers.arxiv_2609_24675.laplaceKernel` and
  `Papers.arxiv_2609_24675.laplaceKernelDeriv`: the kernel $h(x) = e^{-|x|/2}$ and its
  piecewise derivative (with $h'(0) = 0$), with positivity, unit upper bound, $1/2$-Lipschitz
  continuity, and first/second derivative formulas away from zero.
- `Papers.arxiv_2609_24675.laplaceKernel_perturbation_bound`: second-order Taylor-with-crossing
  perturbation bound $|h(x + y) - h(x) - y h'(x)| \le y^2 + |y|\mathbf{1}_{\{|x| \le |y|\}}$.
- `Papers.arxiv_2609_24675.laplaceKernel_fourierIntegral`,
  `Papers.arxiv_2609_24675.laplaceKernel_eq_fourier_inversion`,
  `Papers.arxiv_2609_24675.integral_laplaceKernel_eq_charFun_integral`, and
  `Papers.arxiv_2609_24675.abs_integral_laplaceKernel_sub_le_charFun`: Fourier transform,
  Fourier inversion, characteristic-function expectation formula via Fubini, and difference bound.
- `Papers.arxiv_2609_24675.integral_laplaceKernel_gaussianReal`,
  `Papers.arxiv_2609_24675.gaussianQ_lipschitz`,
  `Papers.arxiv_2609_24675.integral_tail_exp_neg_sq_div_le`,
  `Papers.arxiv_2609_24675.integral_tail_exp_neg_sq_div_sq_add_quarter_le`,
  `Papers.arxiv_2609_24675.integral_sq_gaussianReal_inv`,
  `Papers.arxiv_2609_24675.integral_abs_gaussianReal_inv`,
  `Papers.arxiv_2609_24675.charFun_gaussianReal_zero`, and
  `Papers.arxiv_2609_24675.integral_laplaceKernel_gaussianReal_desmooth`: closed-form Gaussian
  expectation of $h$, Lipschitz bound for $Q$, high-frequency Gaussian tail estimate, Gaussian
  smoothing moments and characteristic function, and the $O(m^{-1})$ Gaussian desmoothing error
  bound.

## Source correspondence

`latex_0920.tex` (`arXiv:2609.24675v2`):
- Section III.C: `laplaceKernel_fourierIntegral`,
  `laplaceKernel_eq_fourier_inversion`, `integral_laplaceKernel_eq_charFun_integral`,
  `abs_integral_laplaceKernel_sub_le_charFun`,
  `abs_integral_laplaceKernel_conv_gaussianReal_sub_le_charFun`.
- Section III.F: `integral_laplaceKernel_gaussianReal`,
  `gaussianQ_lipschitz`.
- Appendix D (`\label{appendix:proposition4}`, Proposition 4): `integral_tail_exp_neg_sq_div_le`,
  `integral_tail_exp_neg_sq_div_sq_add_quarter_le_sharp`,
  `integral_tail_exp_neg_sq_div_sq_add_quarter_le`.
- Appendix E (`\label{app:desmoothing}`, Lemma 4 and Gaussian part of Proposition 5):
  `laplaceKernel_perturbation_bound`, `integral_laplaceKernel_conv_gaussianReal_sub_le`,
  `integral_laplaceKernel_gaussianReal_desmooth`, `integral_sq_gaussianReal_inv`,
  `integral_abs_gaussianReal_inv`, and `charFun_gaussianReal_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal FourierTransform NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_24675

/-! ### The Laplace kernel $h(x) = e^{-|x|/2}$ and its derivatives -/

/-- The Laplace smoothing kernel $h(x) = e^{-|x|/2}$ on $\mathbb{R}$. -/
@[expose] def laplaceKernel (x : ℝ) : ℝ :=
  Real.exp (-|x| / 2)

/-- Defining formula for `laplaceKernel`. -/
theorem laplaceKernel_def (x : ℝ) : laplaceKernel x = Real.exp (-|x| / 2) :=
  rfl

/-- The pointwise derivative of $h(x) = e^{-|x|/2}$ for $x \ne 0$, extended by $0$ at $x = 0$. -/
@[expose] def laplaceKernelDeriv (x : ℝ) : ℝ :=
  if 0 < x then -(1 / 2) * Real.exp (-x / 2)
  else if x < 0 then (1 / 2) * Real.exp (x / 2)
  else 0

/-- Defining formula for `laplaceKernelDeriv`. -/
theorem laplaceKernelDeriv_def (x : ℝ) :
    laplaceKernelDeriv x =
      if 0 < x then -(1 / 2) * Real.exp (-x / 2)
      else if x < 0 then (1 / 2) * Real.exp (x / 2)
      else 0 :=
  rfl

@[simp, grind =]
theorem laplaceKernel_zero : laplaceKernel 0 = 1 := by
  simp [laplaceKernel]

@[simp]
theorem laplaceKernel_neg (x : ℝ) : laplaceKernel (-x) = laplaceKernel x := by
  simp [laplaceKernel]

theorem laplaceKernel_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    laplaceKernel x = Real.exp (-x / 2) := by
  rw [laplaceKernel, abs_of_nonneg hx]

theorem laplaceKernel_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    laplaceKernel x = Real.exp (x / 2) := by
  rw [laplaceKernel, abs_of_nonpos hx, neg_neg]

@[simp, grind =]
theorem laplaceKernelDeriv_zero : laplaceKernelDeriv 0 = 0 := by
  simp [laplaceKernelDeriv]

theorem laplaceKernelDeriv_of_pos {x : ℝ} (hx : 0 < x) :
    laplaceKernelDeriv x = -(1 / 2) * Real.exp (-x / 2) := by
  rw [laplaceKernelDeriv_def]
  split_ifs
  rfl

theorem laplaceKernelDeriv_of_neg {x : ℝ} (hx : x < 0) :
    laplaceKernelDeriv x = (1 / 2) * Real.exp (x / 2) := by
  rw [laplaceKernelDeriv_def]
  split_ifs with h1
  · exact absurd h1 hx.not_gt
  · rfl

theorem laplaceKernelDeriv_neg (x : ℝ) :
    laplaceKernelDeriv (-x) = -laplaceKernelDeriv x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [laplaceKernelDeriv_of_pos (neg_pos.mpr hx), laplaceKernelDeriv_of_neg hx, neg_neg]
    ring
  · simp
  · rw [laplaceKernelDeriv_of_neg (neg_lt_zero.mpr hx), laplaceKernelDeriv_of_pos hx]
    ring

/-- The Laplace kernel is strictly positive everywhere on $\mathbb{R}$. -/
theorem laplaceKernel_pos (x : ℝ) : 0 < laplaceKernel x :=
  Real.exp_pos _

/-- The Laplace kernel is nonnegative everywhere on $\mathbb{R}$. -/
theorem laplaceKernel_nonneg (x : ℝ) : 0 ≤ laplaceKernel x :=
  (laplaceKernel_pos x).le

/-- The Laplace kernel is bounded above by $1$ everywhere on $\mathbb{R}$. -/
theorem laplaceKernel_le_one (x : ℝ) : laplaceKernel x ≤ 1 := by
  rw [laplaceKernel_def, Real.exp_le_one_iff]
  linarith [abs_nonneg x]

/-- The Laplace kernel is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_laplaceKernel : Continuous laplaceKernel := by
  change Continuous (fun x : ℝ ↦ Real.exp (-|x| / 2))
  fun_prop

/-- The Laplace kernel is measurable on $\mathbb{R}$. -/
@[fun_prop]
theorem measurable_laplaceKernel : Measurable laplaceKernel :=
  continuous_laplaceKernel.measurable

/-- The piecewise derivative `laplaceKernelDeriv` is measurable on $\mathbb{R}$. -/
@[fun_prop]
theorem measurable_laplaceKernelDeriv : Measurable laplaceKernelDeriv := by
  change Measurable (fun x : ℝ ↦
    if 0 < x then -(1 / 2) * Real.exp (-x / 2)
    else if x < 0 then (1 / 2) * Real.exp (x / 2)
    else 0)
  refine Measurable.ite measurableSet_Ioi (by fun_prop)
    (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const)

/-- The Laplace kernel is integrable with respect to Lebesgue measure on $\mathbb{R}$. -/
theorem integrable_laplaceKernel : Integrable laplaceKernel := by
  have h := TauCeti.integrable_exp_neg_mul_abs (a := 1 / 2) (by norm_num)
  refine h.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [laplaceKernel_def, show -(1 / 2 * |x|) = -|x| / 2 by ring]

/-- The Laplace kernel is integrable with respect to any finite measure on $\mathbb{R}$. -/
theorem integrable_laplaceKernel_of_isFiniteMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable laplaceKernel μ :=
  Integrable.of_bound continuous_laplaceKernel.aestronglyMeasurable 1
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (laplaceKernel_nonneg x)]
      exact laplaceKernel_le_one x)

/-- The piecewise derivative of $h$ satisfies $|h'(x)| \le 1/2$ for every $x \in \mathbb{R}$. -/
theorem abs_laplaceKernelDeriv_le_half (x : ℝ) : |laplaceKernelDeriv x| ≤ 1 / 2 := by
  rw [laplaceKernelDeriv_def]
  split_ifs with h1 h2
  · have hexp : Real.exp (-x / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (Real.exp_pos _)]
    linarith
  · have hexp : Real.exp (x / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos _)]
    linarith
  · norm_num

/-- The Laplace kernel $h(x) = e^{-|x|/2}$ is $1/2$-Lipschitz on $\mathbb{R}$. -/
theorem half_lipschitz_laplaceKernel (v w : ℝ) :
    |laplaceKernel v - laplaceKernel w| ≤ (1 / 2) * |v - w| := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t / 2)
  have hg_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt g (-(1 / 2) * Real.exp (-t / 2)) (Ici 0) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2)) t :=
      ((hasDerivAt_id' t).neg.div_const 2).congr_deriv (by ring)
    simpa [g, mul_comm] using hlin.exp.hasDerivWithinAt
  have hg_bound : ∀ t ∈ Ici (0 : ℝ), ‖-(1 / 2) * Real.exp (-t / 2)‖ ≤ (1 / 2 : ℝ) := by
    intro t ht
    have hexp : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp ht])
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (Real.exp_pos _)]
    linarith
  have hmvt := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv
    hg_bound (abs_nonneg w) (abs_nonneg v)
  simp only [g, Real.norm_eq_abs] at hmvt
  calc
    |laplaceKernel v - laplaceKernel w|
        = |Real.exp (-|v| / 2) - Real.exp (-|w| / 2)| := rfl
    _ ≤ (1 / 2) * |(|v| - |w|)| := hmvt
    _ ≤ (1 / 2) * |v - w| :=
      mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub v w) (by positivity)

/-- Away from the origin, `laplaceKernel` is differentiable with derivative
`laplaceKernelDeriv`. -/
theorem hasDerivAt_laplaceKernel {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt laplaceKernel (laplaceKernelDeriv x) x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hlin : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) x :=
      ((hasDerivAt_id' x).div_const 2).congr_deriv (by ring)
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (y / 2)) ((1 / 2) * Real.exp (x / 2)) x := by
      simpa [mul_comm] using hlin.exp
    rw [laplaceKernelDeriv_of_neg hneg]
    refine hexp.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with y hy
    exact laplaceKernel_of_nonpos hy.le
  · have hlin : HasDerivAt (fun y : ℝ ↦ -y / 2) (-(1 / 2)) x :=
      ((hasDerivAt_id' x).neg.div_const 2).congr_deriv (by ring)
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y / 2)) (-(1 / 2) * Real.exp (-x / 2)) x := by
      simpa [mul_comm] using hlin.exp
    rw [laplaceKernelDeriv_of_pos hpos]
    refine hexp.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with y hy
    exact laplaceKernel_of_nonneg hy.le

/-- Away from the origin, `laplaceKernelDeriv` is differentiable with derivative
`(1 / 4) * laplaceKernel x`. -/
theorem hasDerivAt_laplaceKernelDeriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt laplaceKernelDeriv ((1 / 4) * laplaceKernel x) x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hlin : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) x :=
      ((hasDerivAt_id' x).div_const 2).congr_deriv (by ring)
    have hexp : HasDerivAt (fun y : ℝ ↦ (1 / 2) * Real.exp (y / 2))
        ((1 / 4) * Real.exp (x / 2)) x := by
      convert hlin.exp.const_mul (1 / 2) using 1
      ring
    rw [laplaceKernel_of_nonpos hneg.le]
    refine hexp.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with y hy
    exact laplaceKernelDeriv_of_neg hy
  · have hlin : HasDerivAt (fun y : ℝ ↦ -y / 2) (-(1 / 2)) x :=
      ((hasDerivAt_id' x).neg.div_const 2).congr_deriv (by ring)
    have hexp : HasDerivAt (fun y : ℝ ↦ -(1 / 2) * Real.exp (-y / 2))
        ((1 / 4) * Real.exp (-x / 2)) x := by
      convert hlin.exp.const_mul (-(1 / 2)) using 1
      ring
    rw [laplaceKernel_of_nonneg hpos.le]
    refine hexp.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with y hy
    exact laplaceKernelDeriv_of_pos hy

/-- On $\mathbb{R} \setminus \{0\}$, the second derivative of $h(x) = e^{-|x|/2}$ is
$\frac{1}{4} h(x)$. -/
theorem iteratedDeriv_two_laplaceKernel {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv 2 laplaceKernel x = (1 / 4) * laplaceKernel x := by
  have hderiv_ev : deriv laplaceKernel =ᶠ[𝓝 x] laplaceKernelDeriv := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (hasDerivAt_laplaceKernel hy).deriv
  rw [iteratedDeriv_eq_iterate, Function.iterate_succ_apply', Function.iterate_one]
  exact ((hasDerivAt_laplaceKernelDeriv hx).congr_of_eventuallyEq hderiv_ev).deriv

/-- On $\mathbb{R} \setminus \{0\}$, the second derivative satisfies $|h''(u)| \le 1/4$. -/
theorem abs_iteratedDeriv_two_laplaceKernel_le {u : ℝ} (hu : u ≠ 0) :
    |iteratedDeriv 2 laplaceKernel u| ≤ 1 / 4 := by
  rw [iteratedDeriv_two_laplaceKernel hu,
    abs_of_nonneg (mul_nonneg (by norm_num) (laplaceKernel_nonneg u))]
  linarith [laplaceKernel_le_one u]

/-! ### Perturbation bound for $h$ -/

private lemma contDiffOn_laplaceKernel_of_mul_pos {x y : ℝ} (hxy : 0 < x * (x + y)) :
    ContDiffOn ℝ 2 laplaceKernel (uIcc x (x + y)) := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hxy.ne') with hx | hx
  · have hxy_neg : x + y < 0 := by nlinarith
    have hsub : uIcc x (x + y) ⊆ Iio 0 := fun u hu ↦
      lt_of_le_of_lt hu.2 (max_lt hx hxy_neg)
    have hcd : ContDiff ℝ 2 (fun u : ℝ ↦ Real.exp (u / 2)) := by fun_prop
    exact hcd.contDiffOn.congr fun u hu ↦ laplaceKernel_of_nonpos (hsub hu).le
  · have hxy_pos : 0 < x + y := by nlinarith
    have hsub : uIcc x (x + y) ⊆ Ioi 0 := fun u hu ↦
      lt_of_lt_of_le (lt_min hx hxy_pos) hu.1
    have hcd : ContDiff ℝ 2 (fun u : ℝ ↦ Real.exp (-u / 2)) := by fun_prop
    exact hcd.contDiffOn.congr fun u hu ↦ laplaceKernel_of_nonneg (hsub hu).le

/-- When $x$ and $x + y$ lie strictly on the same side of the origin ($x(x + y) > 0$), the
second-order Taylor remainder for $h$ is at most $y^2 / 8$. -/
theorem laplaceKernel_perturbation_of_mul_pos {x y : ℝ} (hxy : 0 < x * (x + y)) :
    |laplaceKernel (x + y) - laplaceKernel x - y * laplaceKernelDeriv x| ≤ y ^ 2 / 8 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hne : x ≠ x + y := fun h ↦ hy (by linarith)
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy.ne'
  have hcd := contDiffOn_laplaceKernel_of_mul_pos hxy
  obtain ⟨ξ, hξ_mem, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hcd
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    subst h0
    rcases lt_or_gt_of_ne hx0 with hx | hx
    · have hxy_neg : x + y < 0 := by nlinarith
      linarith [hξ_mem.2, max_lt hx hxy_neg]
    · have hxy_pos : 0 < x + y := by nlinarith
      linarith [hξ_mem.1, lt_min hx hxy_pos]
  have htay : taylorWithinEval laplaceKernel 1 (uIcc x (x + y)) x (x + y) =
      laplaceKernel x + y * laplaceKernelDeriv x := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, Nat.factorial_one, add_sub_cancel_left, pow_one,
      smul_eq_mul]
    rw [iteratedDerivWithin_one,
      (hasDerivAt_laplaceKernel hx0).hasDerivWithinAt.derivWithin
        ((uniqueDiffOn_uIcc hne) x left_mem_uIcc)]
    ring
  rw [htay, add_sub_cancel_left] at hrem
  have hfact : ((Nat.factorial (1 + 1) : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [show laplaceKernel (x + y) - laplaceKernel x - y * laplaceKernelDeriv x =
      laplaceKernel (x + y) - (laplaceKernel x + y * laplaceKernelDeriv x) by ring,
    hrem, abs_div, abs_mul, hfact, show |(2 : ℝ)| = 2 by norm_num, abs_sq]
  have h2 := abs_iteratedDeriv_two_laplaceKernel_le hξ_ne
  nlinarith [sq_nonneg y]

/-- First-order Taylor perturbation bound for $h(x) = e^{-|x|/2}$ valid across the origin
kink when $h'(0) = 0$: for all $x, y \in \mathbb{R}$,
$|h(x + y) - h(x) - y h'(x)| \le y^2 + |y|\mathbf{1}_{\{|x| \le |y|\}}$. -/
theorem laplaceKernel_perturbation_bound (x y : ℝ) :
    |laplaceKernel (x + y) - laplaceKernel x - y * laplaceKernelDeriv x| ≤
      y ^ 2 + if |x| ≤ |y| then |y| else 0 := by
  by_cases hpos : 0 < x * (x + y)
  · have h1 := laplaceKernel_perturbation_of_mul_pos hpos
    have h2 : (0 : ℝ) ≤ if |x| ≤ |y| then |y| else 0 := by
      split_ifs <;> positivity
    nlinarith [sq_nonneg y]
  · push Not at hpos
    have hxy : |x| ≤ |y| := by
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hsq : |x| ^ 2 ≤ |x| * |y| := by
          calc
            |x| ^ 2 = x ^ 2 := sq_abs x
            _ ≤ -x * y := by nlinarith
            _ ≤ |(-x) * y| := le_abs_self _
            _ = |x| * |y| := by rw [abs_mul, abs_neg]
        nlinarith [abs_pos.mpr hx0]
    rw [if_pos_aux hxy]
    calc
      |laplaceKernel (x + y) - laplaceKernel x - y * laplaceKernelDeriv x|
          ≤ |laplaceKernel (x + y) - laplaceKernel x| + |y * laplaceKernelDeriv x| :=
            abs_sub _ _
      _ ≤ (1 / 2) * |(x + y) - x| + |y| * |laplaceKernelDeriv x| := by
        rw [abs_mul]
        exact add_le_add (half_lipschitz_laplaceKernel (x + y) x) le_rfl
      _ ≤ (1 / 2) * |y| + |y| * (1 / 2) := by
        rw [add_sub_cancel_left]
        gcongr
        exact abs_laplaceKernelDeriv_le_half x
      _ = |y| := by ring
      _ ≤ y ^ 2 + |y| := by linarith [sq_nonneg y]
where
  if_pos_aux {P : Prop} [Decidable P] (h : P) {a b : ℝ} : (if P then a else b) = a := by
    split_ifs
    rfl

/-! ### Fourier transform and Fourier inversion of $h$ -/

/-- The Fourier integral of $h(x) = e^{-|x|/2}$ is $(t^2 + 1/4)^{-1}$. -/
theorem laplaceKernel_fourierIntegral (t : ℝ) :
    ∫ x : ℝ, Complex.exp (-Complex.I * t * x) * (laplaceKernel x : ℂ) =
      (1 / (t ^ 2 + 1 / 4 : ℝ) : ℂ) := by
  have h := TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs (a := 1 / 2) (by norm_num) (-t)
  have heq : (fun x : ℝ ↦ Complex.exp (-Complex.I * t * x) * (laplaceKernel x : ℂ)) =
      fun x : ℝ ↦ Complex.exp (((-t : ℝ) : ℂ) * x * Complex.I) *
        (Real.exp (-(1 / 2 * |x|)) : ℂ) := by
    ext x
    congr 2
    · push_cast
      ring
    · rw [laplaceKernel_def]
      congr 2
      ring
  rw [heq, h]
  push_cast
  ring

/-- In Mathlib's normalization, the Fourier transform of $h$ is
$\widehat{h}(\xi) = ((2\pi\xi)^2 + 1/4)^{-1}$. -/
theorem laplaceKernel_fourier (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (laplaceKernel x : ℂ)) ξ =
      (1 / ((2 * Real.pi * ξ) ^ 2 + 1 / 4 : ℝ) : ℂ) := by
  have h := TauCeti.fourier_exp_neg_mul_abs (a := 1 / 2) (by norm_num) ξ
  have heq : (fun x : ℝ ↦ (laplaceKernel x : ℂ)) =
      fun x : ℝ ↦ (Real.exp (-(1 / 2 * |x|)) : ℂ) := by
    ext x
    rw [laplaceKernel_def]
    congr 2
    ring
  rw [heq, h]
  push_cast
  ring

/-- The Lorentzian weight $t \mapsto (t^2 + 1/4)^{-1}$ is integrable on $\mathbb{R}$. -/
theorem integrable_inv_sq_add_quarter :
    Integrable (fun t : ℝ ↦ 1 / (t ^ 2 + 1 / 4 : ℝ)) := by
  have h := TauCeti.integrable_inv_sq_add_sq (c := 1 / 2) (by norm_num)
  refine h.congr (.of_forall fun t ↦ ?_)
  norm_num [one_div]

private lemma integrable_fourier_laplaceKernel :
    Integrable (𝓕 (fun x : ℝ ↦ (laplaceKernel x : ℂ))) := by
  have hfun : (𝓕 (fun x : ℝ ↦ (laplaceKernel x : ℂ))) =
      fun ξ : ℝ ↦ ((1 / ((2 * Real.pi * ξ) ^ 2 + 1 / 4 : ℝ) : ℝ) : ℂ) := by
    ext ξ
    rw [laplaceKernel_fourier ξ]
    push_cast
    rfl
  rw [hfun]
  have hreal : Integrable (fun ξ : ℝ ↦ 1 / ((2 * Real.pi * ξ) ^ 2 + 1 / 4 : ℝ)) :=
    integrable_inv_sq_add_quarter.comp_mul_left' (by positivity : (2 * Real.pi) ≠ 0)
  exact hreal.ofReal

/-- Fourier inversion representation of the Laplace kernel:
$h(x) = \frac{1}{2\pi} \int_{\mathbb{R}} \frac{e^{itx}}{t^2 + 1/4}\,dt$. -/
theorem laplaceKernel_eq_fourier_inversion (x : ℝ) :
    (laplaceKernel x : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, Complex.exp (Complex.I * t * x) / (t ^ 2 + 1 / 4 : ℝ) := by
  have hf_cont : Continuous (fun v : ℝ ↦ (laplaceKernel v : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_laplaceKernel
  have hf_int : Integrable (fun v : ℝ ↦ (laplaceKernel v : ℂ)) :=
    integrable_laplaceKernel.ofReal
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int integrable_fourier_laplaceKernel) x
  rw [Real.fourierInv_eq'] at hinv
  have hrewrite :
      (∫ w : ℝ, Complex.exp ((2 * Real.pi * ⟪w, x⟫ : ℝ) * Complex.I) •
          𝓕 (fun v : ℝ ↦ (laplaceKernel v : ℂ)) w) =
        ∫ w : ℝ, Complex.exp (Complex.I * (2 * Real.pi * w) * x) /
          ((2 * Real.pi * w) ^ 2 + 1 / 4 : ℝ) := by
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    rw [laplaceKernel_fourier, smul_eq_mul, div_eq_mul_inv]
    congr 1
    · congr 1
      simp only [RCLike.inner_apply, conj_trivial]
      push_cast
      ring
    · push_cast
      rw [one_mul]
  rw [hrewrite] at hinv
  have hcov := Measure.integral_comp_mul_left
    (fun t : ℝ ↦ Complex.exp (Complex.I * t * x) / (t ^ 2 + 1 / 4 : ℝ)) (2 * Real.pi)
  rw [abs_inv, abs_of_pos Real.two_pi_pos, Complex.real_smul] at hcov
  push_cast at hinv hcov ⊢
  rw [← hinv, hcov]
  ring

/-- The total integral of the Lorentzian weight $(t^2 + 1/4)^{-1}$ over $\mathbb{R}$ is $2\pi$. -/
theorem integral_inv_sq_add_quarter :
    ∫ t : ℝ, 1 / (t ^ 2 + 1 / 4 : ℝ) = 2 * Real.pi := by
  have h0 := laplaceKernel_eq_fourier_inversion 0
  simp only [laplaceKernel_zero, Complex.ofReal_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero] at h0
  have hreal : (∫ t : ℝ, (1 : ℂ) / ((t ^ 2 + 1 / 4 : ℝ) : ℂ)) =
      ((∫ t : ℝ, 1 / (t ^ 2 + 1 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    push_cast
    rfl
  rw [hreal] at h0
  have h0' : (1 : ℂ) = ((1 / (2 * Real.pi) * ∫ t : ℝ, 1 / (t ^ 2 + 1 / 4 : ℝ) : ℝ) : ℂ) := by
    simpa [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using h0
  have hreal_eq : 1 = 1 / (2 * Real.pi) * ∫ t : ℝ, 1 / (t ^ 2 + 1 / 4 : ℝ) :=
    Complex.ofReal_inj.mp h0'
  have hmul : (2 * Real.pi) * (1 / (2 * Real.pi) * ∫ t : ℝ, 1 / (t ^ 2 + 1 / 4 : ℝ)) =
      ∫ t : ℝ, 1 / (t ^ 2 + 1 / 4 : ℝ) := by
    rw [← mul_assoc, mul_one_div_cancel Real.two_pi_pos.ne', one_mul]
  rw [← hmul, ← hreal_eq, mul_one]

/-- For any finite measure $\mu$ on $\mathbb{R}$, $t \mapsto \varphi_\mu(t) / (t^2 + 1/4)$ is
integrable on $\mathbb{R}$. -/
theorem integrable_charFun_div_sq_add_quarter (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun t : ℝ ↦ MeasureTheory.charFun μ t / (t ^ 2 + 1 / 4 : ℝ)) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ MeasureTheory.charFun μ t / (t ^ 2 + 1 / 4 : ℝ)) volume :=
    (stronglyMeasurable_charFun.div
      ((Complex.continuous_ofReal.comp
        (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 + 1 / 4)).stronglyMeasurable))
      |>.aestronglyMeasurable
  refine (integrable_inv_sq_add_quarter.const_mul (μ.real Set.univ)).mono' hmeas
    (.of_forall fun t ↦ ?_)
  have hden : 0 < t ^ 2 + 1 / 4 := by positivity
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hden.le, mul_one_div]
  exact div_le_div_of_nonneg_right (norm_charFun_le t) hden.le

/-- Characteristic-function expectation representation for $h$: for any probability measure $\mu$
on $\mathbb{R}$,
$\mathbb{E}_\mu[h(X)] = \frac{1}{2\pi} \int_{\mathbb{R}} \frac{\varphi_\mu(t)}{t^2 + 1/4}\,dt$.
-/
theorem integral_laplaceKernel_eq_charFun_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ((∫ x : ℝ, laplaceKernel x ∂μ : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, MeasureTheory.charFun μ t / (t ^ 2 + 1 / 4 : ℝ) := by
  let F : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp (Complex.I * t * x) / (t ^ 2 + 1 / 4 : ℝ)
  have hF_cont : Continuous (Function.uncurry F) := by
    refine Continuous.div ?_ ?_ fun p ↦ ?_
    · exact Complex.continuous_exp.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.I * p.2 * p.1)
    · exact Complex.continuous_ofReal.comp
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.2 ^ 2 + 1 / 4)
    · exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hdom : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * (1 / (p.2 ^ 2 + 1 / 4 : ℝ))) (μ.prod volume) :=
    (integrable_const (1 : ℝ)).mul_prod integrable_inv_sq_add_quarter
  have hF_int : Integrable (Function.uncurry F) (μ.prod volume) := by
    refine hdom.mono' hF_cont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hden : 0 < p.2 ^ 2 + 1 / 4 := by positivity
    have hexp_norm : ‖Complex.exp (Complex.I * p.2 * p.1)‖ = 1 := by
      rw [show Complex.I * (p.2 : ℂ) * p.1 = ((p.2 * p.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    change ‖Complex.exp (Complex.I * p.2 * p.1) / (p.2 ^ 2 + 1 / 4 : ℝ)‖ ≤
      1 * (1 / (p.2 ^ 2 + 1 / 4))
    rw [norm_div, hexp_norm, Complex.norm_real, Real.norm_of_nonneg hden.le, one_mul]
  calc
    ((∫ x : ℝ, laplaceKernel x ∂μ : ℝ) : ℂ)
        = ∫ x : ℝ, (laplaceKernel x : ℂ) ∂μ := (integral_complex_ofReal).symm
    _ = ∫ x : ℝ, ((1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, F x t) ∂μ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      exact laplaceKernel_eq_fourier_inversion x
    _ = (1 / (2 * Real.pi) : ℂ) * ∫ x : ℝ, (∫ t : ℝ, F x t) ∂μ := integral_const_mul _ _
    _ = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (∫ x : ℝ, F x t ∂μ) := by
      rw [integral_integral_swap hF_int]
    _ = (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, MeasureTheory.charFun μ t / (t ^ 2 + 1 / 4 : ℝ) := by
      congr 1
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [F, div_eq_mul_inv]
      rw [integral_mul_const, charFun_apply_real]
      congr 1
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [show Complex.I * (t : ℂ) * x = (t : ℂ) * x * Complex.I by ring]

/-- Comparison bound for expectations of $h$ via characteristic functions: for any two probability
measures $\mu, \nu$ on $\mathbb{R}$,
$|\mathbb{E}_\mu[h] - \mathbb{E}_\nu[h]| \le
\frac{1}{2\pi} \int_{\mathbb{R}} \frac{\|\varphi_\mu(t) - \varphi_\nu(t)\|}{t^2 + 1/4}\,dt$. -/
theorem abs_integral_laplaceKernel_sub_le_charFun (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    |∫ x : ℝ, laplaceKernel x ∂μ - ∫ x : ℝ, laplaceKernel x ∂ν| ≤
      (1 / (2 * Real.pi)) *
        ∫ t : ℝ, ‖MeasureTheory.charFun μ t - MeasureTheory.charFun ν t‖ /
          (t ^ 2 + 1 / 4) := by
  have hμ := integrable_charFun_div_sq_add_quarter μ
  have hν := integrable_charFun_div_sq_add_quarter ν
  have hdiff : ((∫ x : ℝ, laplaceKernel x ∂μ - ∫ x : ℝ, laplaceKernel x ∂ν : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, (MeasureTheory.charFun μ t - MeasureTheory.charFun ν t) /
          (t ^ 2 + 1 / 4 : ℝ) := by
    push_cast
    rw [integral_laplaceKernel_eq_charFun_integral μ,
      integral_laplaceKernel_eq_charFun_integral ν, ← mul_sub, ← integral_sub hμ hν]
    congr 1
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [← sub_div]
    push_cast
    rfl
  calc
    |∫ x : ℝ, laplaceKernel x ∂μ - ∫ x : ℝ, laplaceKernel x ∂ν|
        = ‖((∫ x : ℝ, laplaceKernel x ∂μ - ∫ x : ℝ, laplaceKernel x ∂ν : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖(1 / (2 * Real.pi) : ℂ)‖ *
          ‖∫ t : ℝ, (MeasureTheory.charFun μ t - MeasureTheory.charFun ν t) /
            (t ^ 2 + 1 / 4 : ℝ)‖ := by
          rw [hdiff, norm_mul]
    _ ≤ (1 / (2 * Real.pi)) *
          ∫ t : ℝ, ‖(MeasureTheory.charFun μ t - MeasureTheory.charFun ν t) /
            (t ^ 2 + 1 / 4 : ℝ)‖ := by
          have hpi : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
            simp [Complex.norm_real, Real.norm_eq_abs]
          rw [hpi]
          gcongr
          exact norm_integral_le_integral_norm _
    _ = (1 / (2 * Real.pi)) *
          ∫ t : ℝ, ‖MeasureTheory.charFun μ t - MeasureTheory.charFun ν t‖ /
            (t ^ 2 + 1 / 4) := by
          congr 1
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          have hden : 0 < t ^ 2 + 1 / 4 := by positivity
          dsimp only
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hden.le]

/-! ### Gaussian expectation, Lipschitz bound for $Q$, and smoothing/tail estimates -/

/-- Exact evaluation of $\mathbb{E}[h(X)]$ when $X \sim \mathcal{N}(0, v)$ with $v > 0$:
$\mathbb{E}[e^{-|X|/2}] = 2 e^{v/8} Q(\sqrt{v}/2)$. -/
theorem integral_laplaceKernel_gaussianReal (v : ℝ≥0) (hv : 0 < (v : ℝ)) :
    ∫ x : ℝ, laplaceKernel x ∂(ProbabilityTheory.gaussianReal 0 v) =
      2 * Real.exp ((v : ℝ) / 8) * ProbabilityTheory.gaussianQ (Real.sqrt (v : ℝ) / 2) := by
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp hv.ne'
  rw [integral_gaussianReal_eq_integral_smul hv_ne]
  have heven : (fun x : ℝ ↦ gaussianPDFReal 0 v x • laplaceKernel x) =
      fun x : ℝ ↦ (fun y : ℝ ↦
        (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-y ^ 2 / (2 * (v : ℝ)) - y / 2)) |x| := by
    ext x
    dsimp only
    rw [smul_eq_mul, gaussianPDFReal, laplaceKernel_def, sub_zero, sq_abs, mul_assoc,
      ← Real.exp_add]
    congr 2
    ring
  rw [heven, integral_comp_abs (f := fun y : ℝ ↦
    (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-y ^ 2 / (2 * (v : ℝ)) - y / 2))]
  have hcomplete : EqOn
      (fun y : ℝ ↦ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-y ^ 2 / (2 * (v : ℝ)) - y / 2))
      (fun y : ℝ ↦ Real.exp ((v : ℝ) / 8) * gaussianPDFReal (-(v : ℝ) / 2) v y) (Ioi 0) := by
    intro y _
    dsimp only
    rw [gaussianPDFReal_def, mul_left_comm, ← Real.exp_add]
    congr 2
    field_simp [hv.ne']
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcomplete, integral_const_mul,
    TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf (-(v : ℝ) / 2) hv_ne 0,
    ProbabilityTheory.gaussianQ_eq_cdf_neg]
  have harg : (-(v : ℝ) / 2 - 0) / Real.sqrt (v : ℝ) = -(Real.sqrt (v : ℝ) / 2) := by
    have hs_ne : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    calc
      (-(v : ℝ) / 2 - 0) / Real.sqrt (v : ℝ)
          = -(Real.sqrt (v : ℝ) ^ 2 / 2 / Real.sqrt (v : ℝ)) := by
            rw [sub_zero, neg_div, neg_div, Real.sq_sqrt hv.le]
      _ = -(Real.sqrt (v : ℝ) / 2) := by
            congr 1
            field_simp [hs_ne]
  rw [harg]
  ring

/-- The standard Gaussian tail function $Q$ is $(2\pi)^{-1/2}$-Lipschitz on $\mathbb{R}$. -/
theorem gaussianQ_lipschitz (x y : ℝ) :
    |ProbabilityTheory.gaussianQ x - ProbabilityTheory.gaussianQ y| ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * |x - y| := by
  have hderiv : ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt ProbabilityTheory.gaussianQ (-gaussianPDFReal 0 1 t) Set.univ t :=
    fun t _ ↦ (ProbabilityTheory.hasDerivAt_gaussianQ t).hasDerivWithinAt
  have hbound : ∀ t ∈ (Set.univ : Set ℝ),
      ‖-gaussianPDFReal 0 1 t‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    intro t _
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t),
      gaussianPDFReal]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    have hexp : Real.exp (-t ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    have hsp : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    nlinarith
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using hmvt

/-- Integrability of $u \mapsto e^{-u^2/2} / u^2$ on $(a, \infty)$ for $a > 0$. -/
theorem integrableOn_Ioi_exp_neg_sq_div_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2) / u ^ 2) (Ioi a) := by
  let g : ℝ → ℝ := fun u ↦ (u / a ^ 3) * Real.exp (-u ^ 2 / 2)
  let G : ℝ → ℝ := fun u ↦ -(Real.exp (-u ^ 2 / 2) / a ^ 3)
  have hG_deriv : ∀ u ∈ Ici a, HasDerivAt G (g u) u := by
    intro u _
    have hq : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-u) u := by
      convert (((hasDerivAt_pow 2 u).neg).div_const 2) using 1
      ring
    convert (hq.exp.div_const (a ^ 3)).neg using 1
    dsimp [g]
    ring
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have hsq : Tendsto (fun u : ℝ ↦ -u ^ 2 / 2) atTop atBot := by
      have h1 : Tendsto (fun u : ℝ ↦ u ^ 2 / 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
      simpa only [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp h1
    simpa [G] using ((tendsto_exp_atBot.comp hsq).div_const (a ^ 3)).neg
  have hg_int : IntegrableOn g (Ioi a) :=
    integrableOn_Ioi_deriv_of_nonneg' hG_deriv (fun u hu ↦ by
      have hu0 : 0 < u := ha.trans (mem_Ioi.mp hu)
      dsimp [g]
      positivity) hG_lim
  refine hg_int.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu_pos : 0 < u := ha.trans hu
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    Real.exp (-u ^ 2 / 2) / u ^ 2
        = (u / u ^ 3) * Real.exp (-u ^ 2 / 2) := by
          field_simp
    _ ≤ (u / a ^ 3) * Real.exp (-u ^ 2 / 2) := by
      gcongr
      exact le_of_lt hu

/-- Tail bound $\int_a^\infty u^{-2} e^{-u^2/2}\,du \le a^{-3} e^{-a^2/2}$ for $a > 0$. -/
theorem integral_tail_exp_neg_sq_div_le {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi a, Real.exp (-u ^ 2 / 2) / u ^ 2 ≤ Real.exp (-a ^ 2 / 2) / a ^ 3 := by
  let g : ℝ → ℝ := fun u ↦ (u / a ^ 3) * Real.exp (-u ^ 2 / 2)
  let G : ℝ → ℝ := fun u ↦ -(Real.exp (-u ^ 2 / 2) / a ^ 3)
  have hG_deriv : ∀ u ∈ Ici a, HasDerivAt G (g u) u := by
    intro u _
    have hq : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-u) u := by
      convert (((hasDerivAt_pow 2 u).neg).div_const 2) using 1
      ring
    convert (hq.exp.div_const (a ^ 3)).neg using 1
    dsimp [g]
    ring
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have hsq : Tendsto (fun u : ℝ ↦ -u ^ 2 / 2) atTop atBot := by
      have h1 : Tendsto (fun u : ℝ ↦ u ^ 2 / 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
      simpa only [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp h1
    simpa [G] using ((tendsto_exp_atBot.comp hsq).div_const (a ^ 3)).neg
  have hg_int : IntegrableOn g (Ioi a) :=
    integrableOn_Ioi_deriv_of_nonneg' hG_deriv (fun u hu ↦ by
      have hu0 : 0 < u := ha.trans (mem_Ioi.mp hu)
      dsimp [g]
      positivity) hG_lim
  have hg_val : ∫ u in Ioi a, g u = Real.exp (-a ^ 2 / 2) / a ^ 3 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hG_deriv (fun u hu ↦ by
      have hu0 : 0 < u := ha.trans (mem_Ioi.mp hu)
      dsimp [g]
      positivity) hG_lim]
    simp [G]
  rw [← hg_val]
  refine setIntegral_mono_on (integrableOn_Ioi_exp_neg_sq_div_sq ha) hg_int measurableSet_Ioi ?_
  intro u hu
  have hu_pos : 0 < u := ha.trans hu
  calc
    Real.exp (-u ^ 2 / 2) / u ^ 2
        = (u / u ^ 3) * Real.exp (-u ^ 2 / 2) := by
          field_simp
    _ ≤ g u := by
      dsimp [g]
      gcongr
      exact le_of_lt hu

/-- Integrability of the smoothed high-frequency weight $e^{-t^2/(2m)} / (t^2 + 1/4)$ on
$|t| > \sqrt{k m \log m}$. -/
theorem integrableOn_tail_exp_neg_sq_div_sq_add_quarter {k m : ℝ} (hk : 1 ≤ k) (hm : 2 ≤ m) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * m)) / (t ^ 2 + 1 / 4))
      {t : ℝ | Real.sqrt (k * m * Real.log m) < |t|} := by
  have hm_pos : 0 < m := by linarith
  have hk_pos : 0 < k := by linarith
  have hlog_pos : 0 < Real.log m := Real.log_pos (by linarith)
  have hmeas_set : MeasurableSet {t : ℝ | Real.sqrt (k * m * Real.log m) < |t|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  refine integrable_inv_sq_add_quarter.integrableOn.mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem hmeas_set] with t _
  have hden : 0 < t ^ 2 + 1 / 4 := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp : Real.exp (-t ^ 2 / (2 * m)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg t]) (by positivity))
  exact div_le_div_of_nonneg_right hexp hden.le

/-- Sharp high-frequency tail estimate for the Gaussian-smoothed weight on
$|t| > \sqrt{k m \log m}$:
$\int_{|t| > \sqrt{k m \log m}} \frac{e^{-t^2/(2m)}}{t^2 + 1/4}\,dt \le
2 m^{-(k + 1)/2} (k \log m)^{-3/2}$. -/
theorem integral_tail_exp_neg_sq_div_sq_add_quarter_le_sharp {k m : ℝ}
    (hk : 1 ≤ k) (hm : 2 ≤ m) :
    ∫ t in {t : ℝ | Real.sqrt (k * m * Real.log m) < |t|},
        Real.exp (-t ^ 2 / (2 * m)) / (t ^ 2 + 1 / 4) ≤
      2 * m ^ (-(k + 1) / 2) / Real.sqrt (k * Real.log m) ^ 3 := by
  have hm_pos : 0 < m := by linarith
  have hk_pos : 0 < k := by linarith
  have hlog_pos : 0 < Real.log m := Real.log_pos (by linarith)
  set a : ℝ := Real.sqrt (k * Real.log m)
  set R : ℝ := Real.sqrt (k * m * Real.log m)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (mul_pos hk_pos hlog_pos)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (mul_pos (mul_pos hk_pos hm_pos) hlog_pos)
  have hR_eq : Real.sqrt m * a = R := by
    rw [← Real.sqrt_mul hm_pos.le]
    congr 1
    ring
  have hset : {t : ℝ | R < |t|} = Iio (-R) ∪ Ioi R := by
    ext t
    simp only [Set.mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs, lt_neg]
    exact or_comm
  have hdisj : Disjoint (Iio (-R)) (Ioi R) :=
    Set.disjoint_iff.mpr fun t ⟨h1, h2⟩ ↦ by
      linarith [mem_Iio.mp h1, mem_Ioi.mp h2]
  have hint_pos : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * m)) / (t ^ 2 + 1 / 4))
      (Ioi R) :=
    (integrableOn_tail_exp_neg_sq_div_sq_add_quarter hk hm).mono_set
      (fun t ht ↦ lt_of_lt_of_le (mem_Ioi.mp ht) (le_abs_self t))
  have hint_neg : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * m)) / (t ^ 2 + 1 / 4))
      (Iio (-R)) :=
    (integrableOn_tail_exp_neg_sq_div_sq_add_quarter hk hm).mono_set
      (fun t ht ↦ by
        rw [Set.mem_ofPred_eq, abs_of_neg (lt_trans (mem_Iio.mp ht) (neg_lt_zero.mpr hR_pos))]
        linarith [mem_Iio.mp ht])
  have hneg_eq : ∫ t in Iio (-R), Real.exp (-t ^ 2 / (2 * m)) / (t ^ 2 + 1 / 4) =
      ∫ t in Ioi R, Real.exp (-t ^ 2 / (2 * m)) / (t ^ 2 + 1 / 4) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding
      (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * m)) / (t ^ 2 + 1 / 4)) (Ioi R)
    simp only [neg_preimage, neg_Ioi, neg_sq] at hmp
    exact hmp
  have hsplit : ∫ t in {t : ℝ | R < |t|}, Real.exp (-t ^ 2 / (2 * m)) / (t ^ 2 + 1 / 4) =
      2 * ∫ t in Ioi R, Real.exp (-t ^ 2 / (2 * m)) / (t ^ 2 + 1 / 4) := by
    rw [hset, setIntegral_union hdisj measurableSet_Ioi hint_neg hint_pos, hneg_eq, ← two_mul]
  have hinv_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * m)) / t ^ 2) (Ioi R) := by
    have hcomp := (integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * m)) / t ^ 2) a (Real.sqrt_pos.mpr hm_pos)).mp
    rw [hR_eq] at hcomp
    refine hcomp ?_
    have heq : (fun u : ℝ ↦ Real.exp (-(Real.sqrt m * u) ^ 2 / (2 * m)) / (Real.sqrt m * u) ^ 2) =
        fun u : ℝ ↦ m⁻¹ * (Real.exp (-u ^ 2 / 2) / u ^ 2) := by
      ext u
      rw [mul_pow, Real.sq_sqrt hm_pos.le]
      field_simp [hm_pos.ne']
    rw [heq]
    exact (integrableOn_Ioi_exp_neg_sq_div_sq ha_pos).const_mul m⁻¹
  have hstep1 : ∫ t in Ioi R, Real.exp (-t ^ 2 / (2 * m)) / (t ^ 2 + 1 / 4) ≤
      ∫ t in Ioi R, Real.exp (-t ^ 2 / (2 * m)) / t ^ 2 := by
    refine setIntegral_mono_on hint_pos hinv_int measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := hR_pos.trans ht
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (sq_pos_of_pos ht_pos) (by linarith)
  have hcov : ∫ t in Ioi R, Real.exp (-t ^ 2 / (2 * m)) / t ^ 2 =
      (Real.sqrt m)⁻¹ * ∫ u in Ioi a, Real.exp (-u ^ 2 / 2) / u ^ 2 := by
    have hs_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    have hc := integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * m)) / t ^ 2) a hs_pos
    rw [hR_eq, smul_eq_mul] at hc
    have heq : ∫ u in Ioi a, Real.exp (-(Real.sqrt m * u) ^ 2 / (2 * m)) / (Real.sqrt m * u) ^ 2 =
        m⁻¹ * ∫ u in Ioi a, Real.exp (-u ^ 2 / 2) / u ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt hm_pos.le]
      field_simp [hm_pos.ne']
    rw [heq] at hc
    have hmul : Real.sqrt m * m⁻¹ = (Real.sqrt m)⁻¹ := by
      conv_lhs => rhs; rw [← Real.sq_sqrt hm_pos.le]
      field_simp [hs_pos.ne']
    calc
      ∫ t in Ioi R, Real.exp (-t ^ 2 / (2 * m)) / t ^ 2
          = Real.sqrt m * (m⁻¹ * ∫ u in Ioi a, Real.exp (-u ^ 2 / 2) / u ^ 2) := by
            rw [hc, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
      _ = (Real.sqrt m)⁻¹ * ∫ u in Ioi a, Real.exp (-u ^ 2 / 2) / u ^ 2 := by
        rw [← mul_assoc, hmul]
  have htail := integral_tail_exp_neg_sq_div_le ha_pos
  have hexp_eq : (Real.sqrt m)⁻¹ * Real.exp (-a ^ 2 / 2) = m ^ (-(k + 1) / 2) := by
    have ha2 : a ^ 2 = k * Real.log m := Real.sq_sqrt (mul_nonneg hk_pos.le hlog_pos.le)
    rw [ha2, show -(k * Real.log m) / 2 = Real.log m * (-k / 2) by ring,
      ← Real.rpow_def_of_pos hm_pos, Real.sqrt_eq_rpow, ← Real.rpow_neg hm_pos.le,
      ← Real.rpow_add hm_pos]
    congr 1
    ring
  calc
    ∫ t in {t : ℝ | R < |t|}, Real.exp (-t ^ 2 / (2 * m)) / (t ^ 2 + 1 / 4)
        = 2 * ∫ t in Ioi R, Real.exp (-t ^ 2 / (2 * m)) / (t ^ 2 + 1 / 4) := hsplit
    _ ≤ 2 * ∫ t in Ioi R, Real.exp (-t ^ 2 / (2 * m)) / t ^ 2 := by gcongr
    _ = 2 * ((Real.sqrt m)⁻¹ * ∫ u in Ioi a, Real.exp (-u ^ 2 / 2) / u ^ 2) := by rw [hcov]
    _ ≤ 2 * ((Real.sqrt m)⁻¹ * (Real.exp (-a ^ 2 / 2) / a ^ 3)) := by gcongr
    _ = 2 * m ^ (-(k + 1) / 2) / a ^ 3 := by
      rw [← hexp_eq]
      ring

/-- Explicit $O(m^{-1})$ bound for the high-frequency Gaussian-smoothed tail integral on
$|t| > \sqrt{k m \log m}$, valid for all $k \ge 1$ and $m \ge 2$. -/
theorem integral_tail_exp_neg_sq_div_sq_add_quarter_le {k m : ℝ} (hk : 1 ≤ k) (hm : 2 ≤ m) :
    ∫ t in {t : ℝ | Real.sqrt (k * m * Real.log m) < |t|},
        Real.exp (-t ^ 2 / (2 * m)) / (t ^ 2 + 1 / 4) ≤ 6 / m := by
  have hm_pos : 0 < m := by linarith
  have hk_pos : 0 < k := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogm : (1 / 2 : ℝ) < Real.log m := hlog2.trans_le (Real.log_le_log (by norm_num) hm)
  have hklog : (1 / 2 : ℝ) < k * Real.log m := by nlinarith
  set a : ℝ := Real.sqrt (k * Real.log m)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have ha3_gt : (1 / 3 : ℝ) < a ^ 3 := by
    have ha6 : (1 / 9 : ℝ) < (a ^ 3) ^ 2 := by
      have ha2 : a ^ 2 = k * Real.log m := Real.sq_sqrt (by linarith)
      have hcube : (1 / 2 : ℝ) ^ 3 < (k * Real.log m) ^ 3 :=
        pow_lt_pow_left₀ hklog (by norm_num) (by norm_num)
      rw [← pow_mul, mul_comm 3 2, pow_mul, ha2]
      linarith
    nlinarith [pow_pos ha_pos 3]
  have hm_pow : m ^ (-(k + 1) / 2) ≤ m⁻¹ := by
    have hexp : -(k + 1) / 2 ≤ (-1 : ℝ) := by linarith
    calc
      m ^ (-(k + 1) / 2) ≤ m ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
      _ = m⁻¹ := Real.rpow_neg_one m
  calc
    ∫ t in {t : ℝ | Real.sqrt (k * m * Real.log m) < |t|},
        Real.exp (-t ^ 2 / (2 * m)) / (t ^ 2 + 1 / 4)
        ≤ 2 * m ^ (-(k + 1) / 2) / a ^ 3 :=
          integral_tail_exp_neg_sq_div_sq_add_quarter_le_sharp hk hm
    _ ≤ 2 * m⁻¹ / (1 / 3) := by
      gcongr
    _ = 6 / m := by ring

/-! ### Gaussian moments, characteristic function, and desmoothing bound -/

/-- For $G_m \sim \mathcal{N}(0, 1/m)$, $\mathbb{E}[G_m^2] = 1/m$. -/
theorem integral_sq_gaussianReal_inv (m : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 (1 / m)) = 1 / (m : ℝ) := by
  simpa using TauCeti.Probability.integral_sq_gaussianReal 0 (1 / m)

/-- For $G_m \sim \mathcal{N}(0, 1/m)$, $\mathbb{E}[|G_m|] = \sqrt{2 / (\pi m)}$. -/
theorem integral_abs_gaussianReal_inv (m : ℝ≥0) :
    ∫ x : ℝ, |x| ∂(ProbabilityTheory.gaussianReal 0 (1 / m)) =
      Real.sqrt (2 / (Real.pi * (m : ℝ))) := by
  rw [TauCeti.Probability.integral_abs_gaussianReal (1 / m)]
  congr 1
  simp only [NNReal.coe_div, NNReal.coe_one]
  ring

/-- The characteristic function of $\mathcal{N}(0, v)$ is $t \mapsto e^{-vt^2/2}$. -/
theorem charFun_gaussianReal_zero (v : ℝ≥0) (t : ℝ) :
    MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 v) t =
      Complex.exp (-((v : ℝ) * t ^ 2 / 2)) := by
  rw [ProbabilityTheory.charFun_gaussianReal]
  simp

/-- Smoothed Fourier comparison bound for $h$ against $G \sim \mathcal{N}(0, u)$:
$|\mathbb{E}_{\mu * G}[h] - \mathbb{E}_{\nu * G}[h]| \le
\frac{1}{2\pi}\int_{\mathbb{R}} \frac{e^{-ut^2/2}}{t^2 + 1/4}
\|\varphi_\mu(t) - \varphi_\nu(t)\|\,dt$. -/
theorem abs_integral_laplaceKernel_conv_gaussianReal_sub_le_charFun (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (u : ℝ≥0) :
    |∫ x : ℝ, laplaceKernel x ∂(μ ∗ ProbabilityTheory.gaussianReal 0 u) -
        ∫ x : ℝ, laplaceKernel x ∂(ν ∗ ProbabilityTheory.gaussianReal 0 u)| ≤
      (1 / (2 * Real.pi)) *
        ∫ t : ℝ, Real.exp (-((u : ℝ) * t ^ 2 / 2)) / (t ^ 2 + 1 / 4) *
          ‖MeasureTheory.charFun μ t - MeasureTheory.charFun ν t‖ := by
  let G := ProbabilityTheory.gaussianReal 0 u
  have h := abs_integral_laplaceKernel_sub_le_charFun (μ ∗ G) (ν ∗ G)
  refine h.trans_eq ?_
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [charFun_conv, charFun_conv, charFun_gaussianReal_zero, ← sub_mul, norm_mul]
  have hcexp : ‖Complex.exp (-((u : ℝ) * (t : ℂ) ^ 2 / 2))‖ =
      Real.exp (-((u : ℝ) * t ^ 2 / 2)) := by
    rw [show -((u : ℝ) * (t : ℂ) ^ 2 / 2) = ((-((u : ℝ) * t ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal]
  rw [hcexp]
  ring

private lemma integrable_laplaceKernelDeriv_of_isFiniteMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable laplaceKernelDeriv μ :=
  Integrable.of_bound measurable_laplaceKernelDeriv.aestronglyMeasurable (1 / 2)
    (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_laplaceKernelDeriv_le_half x)

/-- Gaussian desmoothing bound for $h$: for $N \sim \mathcal{N}(0, v)$ with $v \ge v_0 > 0$
and $G \sim \mathcal{N}(0, u)$,
$|\mathbb{E}[h(N + G)] - \mathbb{E}[h(N)]| \le \bigl(1 + \frac{2}{\sqrt{2\pi v_0}}\bigr) u$. -/
theorem integral_laplaceKernel_conv_gaussianReal_sub_le {u v : ℝ≥0} {v₀ : ℝ}
    (hv₀ : 0 < v₀) (hv : v₀ ≤ (v : ℝ)) :
    |∫ x : ℝ, laplaceKernel x
          ∂((ProbabilityTheory.gaussianReal 0 v).conv (ProbabilityTheory.gaussianReal 0 u)) -
        ∫ x : ℝ, laplaceKernel x ∂(ProbabilityTheory.gaussianReal 0 v)| ≤
      (1 + 2 / Real.sqrt (2 * Real.pi * v₀)) * (u : ℝ) := by
  let N := ProbabilityTheory.gaussianReal 0 v
  let G := ProbabilityTheory.gaussianReal 0 u
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp (hv₀.trans_le hv).ne'
  have hconv_int : Integrable laplaceKernel (N ∗ G) :=
    integrable_laplaceKernel_of_isFiniteMeasure (N ∗ G)
  have hN_int : Integrable laplaceKernel N := integrable_laplaceKernel_of_isFiniteMeasure N
  have hprod1 : Integrable (fun p : ℝ × ℝ ↦ laplaceKernel (p.1 + p.2)) (N.prod G) :=
    Integrable.of_bound
      ((continuous_laplaceKernel.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable) 1
      (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (laplaceKernel_nonneg _)]
        exact laplaceKernel_le_one _)
  have hprod2 : Integrable (fun p : ℝ × ℝ ↦ laplaceKernel p.1) (N.prod G) :=
    hN_int.comp_fst G
  have hG_id : Integrable (fun y : ℝ ↦ y) G :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hprod3 : Integrable (fun p : ℝ × ℝ ↦ p.2 * laplaceKernelDeriv p.1) (N.prod G) := by
    have h := (integrable_laplaceKernelDeriv_of_isFiniteMeasure N).mul_prod hG_id
    refine h.congr (.of_forall fun p ↦ ?_)
    dsimp only
    exact mul_comm _ _
  have hlin_zero : ∫ p : ℝ × ℝ, p.2 * laplaceKernelDeriv p.1 ∂(N.prod G) = 0 := by
    rw [integral_prod _ hprod3]
    have hinner : ∀ x : ℝ, ∫ y : ℝ, y * laplaceKernelDeriv x ∂G = 0 := by
      intro x
      rw [integral_mul_const, ProbabilityTheory.integral_id_gaussianReal, zero_mul]
    simp_rw [hinner, integral_zero]
  have hdiff_eq :
      (∫ x : ℝ, laplaceKernel x ∂(N ∗ G)) - ∫ x : ℝ, laplaceKernel x ∂N =
        ∫ p : ℝ × ℝ,
          (laplaceKernel (p.1 + p.2) - laplaceKernel p.1 - p.2 * laplaceKernelDeriv p.1)
          ∂(N.prod G) := by
    have hN_prod : ∫ p : ℝ × ℝ, laplaceKernel p.1 ∂(N.prod G) = ∫ x : ℝ, laplaceKernel x ∂N := by
      rw [integral_prod _ hprod2]
      simp only [integral_const, probReal_univ, one_smul]
    calc
      (∫ x : ℝ, laplaceKernel x ∂(N ∗ G)) - ∫ x : ℝ, laplaceKernel x ∂N
          = (∫ p : ℝ × ℝ, laplaceKernel (p.1 + p.2) ∂(N.prod G)) -
              (∫ p : ℝ × ℝ, laplaceKernel p.1 ∂(N.prod G)) -
              ∫ p : ℝ × ℝ, p.2 * laplaceKernelDeriv p.1 ∂(N.prod G) := by
            rw [integral_conv hconv_int, integral_prod _ hprod1, hN_prod, hlin_zero, sub_zero]
      _ = (∫ p : ℝ × ℝ, (laplaceKernel (p.1 + p.2) - laplaceKernel p.1) ∂(N.prod G)) -
            ∫ p : ℝ × ℝ, p.2 * laplaceKernelDeriv p.1 ∂(N.prod G) := by
            rw [← integral_sub hprod1 hprod2]
      _ = ∫ p : ℝ × ℝ,
            (laplaceKernel (p.1 + p.2) - laplaceKernel p.1 - p.2 * laplaceKernelDeriv p.1)
            ∂(N.prod G) :=
            (integral_sub (hprod1.sub hprod2) hprod3).symm
  have hG_sq : Integrable (fun y : ℝ ↦ y ^ 2) G := by
    have h := (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := u) 2).integrable_sq
    refine h.congr (.of_forall fun y ↦ ?_)
    simp
  have hsq_int : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (N.prod G) :=
    hG_sq.comp_snd N
  have habs_G_int : Integrable (fun y : ℝ ↦ |y|) G := hG_id.abs
  have hcross_meas : Measurable (fun p : ℝ × ℝ ↦ if |p.1| ≤ |p.2| then |p.2| else 0) :=
    Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
  have hcross_int : Integrable (fun p : ℝ × ℝ ↦ if |p.1| ≤ |p.2| then |p.2| else 0)
      (N.prod G) := by
    refine (habs_G_int.comp_snd N).mono' hcross_meas.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
    split_ifs <;> simp [abs_nonneg]
  have hpt : ∀ p : ℝ × ℝ,
      |laplaceKernel (p.1 + p.2) - laplaceKernel p.1 - p.2 * laplaceKernelDeriv p.1| ≤
        p.2 ^ 2 + (if |p.1| ≤ |p.2| then |p.2| else 0) :=
    fun p ↦ laplaceKernel_perturbation_bound p.1 p.2
  have hbound1 :
      |∫ x : ℝ, laplaceKernel x ∂(N ∗ G) - ∫ x : ℝ, laplaceKernel x ∂N| ≤
        (∫ p : ℝ × ℝ, p.2 ^ 2 ∂(N.prod G)) +
          ∫ p : ℝ × ℝ, (if |p.1| ≤ |p.2| then |p.2| else 0) ∂(N.prod G) := by
    rw [hdiff_eq]
    calc
      |∫ p : ℝ × ℝ,
          (laplaceKernel (p.1 + p.2) - laplaceKernel p.1 - p.2 * laplaceKernelDeriv p.1)
          ∂(N.prod G)|
          ≤ ∫ p : ℝ × ℝ,
              |laplaceKernel (p.1 + p.2) - laplaceKernel p.1 - p.2 * laplaceKernelDeriv p.1|
              ∂(N.prod G) := by
            convert norm_integral_le_integral_norm
              (fun p : ℝ × ℝ ↦ laplaceKernel (p.1 + p.2) - laplaceKernel p.1 -
                p.2 * laplaceKernelDeriv p.1) using 1
      _ ≤ ∫ p : ℝ × ℝ, (p.2 ^ 2 + (if |p.1| ≤ |p.2| then |p.2| else 0)) ∂(N.prod G) :=
            integral_mono ((hprod1.sub hprod2).sub hprod3).abs (hsq_int.add hcross_int) hpt
      _ = (∫ p : ℝ × ℝ, p.2 ^ 2 ∂(N.prod G)) +
            ∫ p : ℝ × ℝ, (if |p.1| ≤ |p.2| then |p.2| else 0) ∂(N.prod G) :=
            integral_add hsq_int hcross_int
  have hterm1 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(N.prod G) = (u : ℝ) := by
    rw [integral_prod_symm _ hsq_int]
    simp only [integral_const, probReal_univ, one_smul]
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 u
  have hN_ic : ∀ y : ℝ, N.real (Icc (-|y|) |y|) ≤ 2 * (Real.sqrt (2 * Real.pi * v₀))⁻¹ * |y| := by
    intro y
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv_ne,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
        gaussianPDFReal_nonneg 0 v x)]
    have hpdf_ub : ∀ x : ℝ, gaussianPDFReal 0 v x ≤ (Real.sqrt (2 * Real.pi * v₀))⁻¹ := by
      intro x
      rw [gaussianPDFReal]
      have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity))
      have hsq_le : Real.sqrt (2 * Real.pi * v₀) ≤ Real.sqrt (2 * Real.pi * (v : ℝ)) :=
        Real.sqrt_le_sqrt (by gcongr)
      have hinv_le : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ≤ (Real.sqrt (2 * Real.pi * v₀))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsq_le
      have hsp_nn : 0 ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by positivity
      calc
        (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ)))
            ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp hsp_nn
        _ ≤ (Real.sqrt (2 * Real.pi * v₀))⁻¹ := by rwa [mul_one]
    calc
      ∫ x in Icc (-|y|) |y|, gaussianPDFReal 0 v x
          ≤ ∫ _ in Icc (-|y|) |y|, (Real.sqrt (2 * Real.pi * v₀))⁻¹ := by
            refine setIntegral_mono_on
              ((integrable_gaussianPDFReal 0 v).integrableOn)
              (integrableOn_const (by simp)) measurableSet_Icc fun x _ ↦ hpdf_ub x
      _ = volume.real (Icc (-|y|) |y|) * (Real.sqrt (2 * Real.pi * v₀))⁻¹ := setIntegral_const _
      _ = 2 * (Real.sqrt (2 * Real.pi * v₀))⁻¹ * |y| := by
        rw [Real.volume_real_Icc, max_eq_left (by linarith [abs_nonneg y])]
        ring
  have hterm2 : ∫ p : ℝ × ℝ, (if |p.1| ≤ |p.2| then |p.2| else 0) ∂(N.prod G) ≤
      2 * (Real.sqrt (2 * Real.pi * v₀))⁻¹ * (u : ℝ) := by
    rw [integral_prod_symm _ hcross_int]
    have hinner_eq : ∀ y : ℝ,
        ∫ x : ℝ, (if |x| ≤ |y| then |y| else 0) ∂N = |y| * N.real (Icc (-|y|) |y|) := by
      intro y
      have hind : (fun x : ℝ ↦ if |x| ≤ |y| then |y| else 0) =
          (Icc (-|y|) |y|).indicator (fun _ ↦ |y|) := by
        ext x
        simp [Set.indicator_apply, abs_le]
      rw [hind, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_comm]
    simp_rw [hinner_eq]
    have hint_lhs : Integrable (fun y : ℝ ↦ |y| * N.real (Icc (-|y|) |y|)) G := by
      have h := hcross_int.integral_prod_right
      refine h.congr (.of_forall fun y ↦ ?_)
      dsimp only
      exact hinner_eq y
    have hint_rhs : Integrable (fun y : ℝ ↦ 2 * (Real.sqrt (2 * Real.pi * v₀))⁻¹ * y ^ 2) G :=
      hG_sq.const_mul _
    calc
      ∫ y : ℝ, |y| * N.real (Icc (-|y|) |y|) ∂G
          ≤ ∫ y : ℝ, 2 * (Real.sqrt (2 * Real.pi * v₀))⁻¹ * y ^ 2 ∂G := by
            refine integral_mono hint_lhs hint_rhs fun y ↦ ?_
            have h1 := mul_le_mul_of_nonneg_left (hN_ic y) (abs_nonneg y)
            have h2 : |y| * (2 * (Real.sqrt (2 * Real.pi * v₀))⁻¹ * |y|) =
                2 * (Real.sqrt (2 * Real.pi * v₀))⁻¹ * y ^ 2 := by
              rw [← sq_abs y]
              ring
            exact h1.trans_eq h2
      _ = 2 * (Real.sqrt (2 * Real.pi * v₀))⁻¹ * ∫ y : ℝ, y ^ 2 ∂G := integral_const_mul _ _
      _ = 2 * (Real.sqrt (2 * Real.pi * v₀))⁻¹ * (u : ℝ) := by
        simpa using congrArg (2 * (Real.sqrt (2 * Real.pi * v₀))⁻¹ * ·)
          (TauCeti.Probability.integral_sq_gaussianReal 0 u)
  calc
    |∫ x : ℝ, laplaceKernel x ∂(N ∗ G) - ∫ x : ℝ, laplaceKernel x ∂N|
        ≤ (u : ℝ) + 2 * (Real.sqrt (2 * Real.pi * v₀))⁻¹ * (u : ℝ) := by
          linarith [hbound1, hterm1, hterm2]
    _ = (1 + 2 / Real.sqrt (2 * Real.pi * v₀)) * (u : ℝ) := by
      rw [div_eq_mul_inv]
      ring

/-- Gaussian desmoothing error bound in the smoothing-variance parameter $1/m$:
for $N \sim \mathcal{N}(0, v)$ with $v \ge v_0 > 0$ and $G_m \sim \mathcal{N}(0, 1/m)$,
$|\mathbb{E}[h(N + G_m)] - \mathbb{E}[h(N)]| \le
\bigl(1 + \frac{2}{\sqrt{2\pi v_0}}\bigr) / m$. -/
theorem integral_laplaceKernel_gaussianReal_desmooth {v m : ℝ≥0} {v₀ : ℝ}
    (hv₀ : 0 < v₀) (hv : v₀ ≤ (v : ℝ)) :
    |∫ x : ℝ, laplaceKernel x
          ∂((ProbabilityTheory.gaussianReal 0 v).conv (ProbabilityTheory.gaussianReal 0 (1 / m))) -
        ∫ x : ℝ, laplaceKernel x ∂(ProbabilityTheory.gaussianReal 0 v)| ≤
      (1 + 2 / Real.sqrt (2 * Real.pi * v₀)) / (m : ℝ) := by
  have h := integral_laplaceKernel_conv_gaussianReal_sub_le (u := 1 / m) hv₀ hv
  simpa only [NNReal.coe_div, NNReal.coe_one, mul_one_div] using h

end Papers.arxiv_2609_24675

end
