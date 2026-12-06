module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Han Huang, Boris Hanin, "Top Singular
   Value in Sum-Products of Random Matrices", arXiv:2607.04047,
   https://arxiv.org/abs/2607.04047. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.CDF

import PaperLib.Probability.GaussianTail.LogConcavity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Standard Normal CDF, Complementary CDF, Perturbation, and Tail Enclosures

This module establishes the standard normal cumulative and complementary cumulative distribution
bridges (`stdNormalCdf` and `stdNormalTail`), global Lipschitz bounds near the origin, two-sided
logarithmic perturbation bounds, multiplicative ratio enclosures, and rational-exponential Gaussian
tail bounds, verified under standard Lean axioms.

## Main declarations

* **Standard normal CDF and complementary CDF API**: `stdNormalCdf`, `stdNormalCdf_def`,
  `stdNormalTail`, `stdNormalTail_def`, `stdNormalTail_eq_one_sub_stdNormalCdf`,
  `stdNormalCdf_eq_one_sub_stdNormalTail`, `stdNormalTail_neg`, `stdNormalCdf_neg`,
  `stdNormalTail_zero`, `stdNormalCdf_zero`, `stdNormalTail_pos`, `stdNormalCdf_pos`,
  `abs_stdNormalTail_sub_half_le`, `abs_stdNormalCdf_sub_half_le`.
* **Logarithmic perturbation and asymptotic enclosures**: `abs_log_stdNormalTail_sub_le_abs`,
  `abs_log_stdNormalTail_sub_le`, `abs_log_stdNormalCdf_sub_le_abs`, `abs_log_stdNormalCdf_sub_le`,
  `abs_exp_sub_one_le_two_mul_abs`, `abs_stdNormalTail_div_sub_one_le`,
  `abs_stdNormalCdf_div_sub_one_le`, `mul_sub_le_log_stdNormalTail_sub`,
  `exp_mul_sub_le_stdNormalTail_div`, `mul_sub_le_log_stdNormalCdf_sub`,
  `exp_mul_sub_le_stdNormalCdf_div`, `stdNormalTail_asymptotic_bounds`,
  `stdNormalCdf_asymptotic_bounds`, `stdNormalTail_bounds_of_nonneg`,
  `stdNormalCdf_bounds_of_nonpos`.

## Source correspondence

* Gaussian tail perturbation and rational-exponential tail enclosures:
  `51_REM_CLT_proof.tex` (lines 65–84, 179–248).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set

namespace Papers.arxiv_2607_04047

/-! ### 1. Standard Normal CDF, Complementary CDF, Perturbation, and Tail Enclosures -/

section StdNormalTailPerturbation

/-- Standard normal cumulative distribution function $\Phi(x) = \mathbb{P}(Z \le x)$ for
$Z \sim \mathcal{N}(0, 1)$. -/
def stdNormalCdf (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-- Definitional unfolding of `stdNormalCdf`. -/
theorem stdNormalCdf_def (x : ℝ) :
    stdNormalCdf x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by rfl

/-- Standard normal complementary cumulative distribution function
$\Phi^c(x) = 1 - \Phi(x) = \mathbb{P}(Z > x)$ for $Z \sim \mathcal{N}(0, 1)$. -/
def stdNormalTail (x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianQ x

/-- Definitional unfolding of `stdNormalTail`. -/
theorem stdNormalTail_def (x : ℝ) :
    stdNormalTail x = ProbabilityTheory.gaussianQ x := by rfl

/-- Complementary relation $\Phi^c(x) = 1 - \Phi(x)$. -/
theorem stdNormalTail_eq_one_sub_stdNormalCdf (x : ℝ) :
    stdNormalTail x = 1 - stdNormalCdf x := by
  rw [stdNormalTail_def, stdNormalCdf_def, gaussianQ_eq_one_sub_cdf]

/-- Complementary relation $\Phi(x) = 1 - \Phi^c(x)$. -/
theorem stdNormalCdf_eq_one_sub_stdNormalTail (x : ℝ) :
    stdNormalCdf x = 1 - stdNormalTail x := by
  linarith [stdNormalTail_eq_one_sub_stdNormalCdf x]

/-- Reflection identity $\Phi^c(-x) = \Phi(x)$. -/
@[simp, grind =]
theorem stdNormalTail_neg (x : ℝ) :
    stdNormalTail (-x) = stdNormalCdf x := by
  rw [stdNormalTail_def, stdNormalCdf_def, gaussianQ_eq_cdf_neg, neg_neg]

/-- Reflection identity $\Phi(-x) = \Phi^c(x)$. -/
@[simp, grind =]
theorem stdNormalCdf_neg (x : ℝ) :
    stdNormalCdf (-x) = stdNormalTail x := by
  rw [stdNormalTail_def, stdNormalCdf_def, gaussianQ_eq_cdf_neg]

/-- Evaluation $\Phi^c(0) = 1 / 2$ at the origin. -/
@[simp, grind =]
theorem stdNormalTail_zero : stdNormalTail 0 = 1 / 2 := by
  rw [stdNormalTail_def, gaussianQ_zero]

/-- Evaluation $\Phi(0) = 1 / 2$ at the origin. -/
@[simp, grind =]
theorem stdNormalCdf_zero : stdNormalCdf 0 = 1 / 2 := by
  rw [← stdNormalTail_neg, neg_zero, stdNormalTail_zero]

/-- `stdNormalTail` is strictly positive everywhere on $\mathbb{R}$. -/
theorem stdNormalTail_pos (x : ℝ) : 0 < stdNormalTail x := by
  rw [stdNormalTail_def]; exact gaussianQ_pos x

/-- `stdNormalTail` is nonnegative everywhere on $\mathbb{R}$. -/
theorem stdNormalTail_nonneg (x : ℝ) : 0 ≤ stdNormalTail x :=
  (stdNormalTail_pos x).le

/-- `stdNormalTail` is nowhere zero on $\mathbb{R}$. -/
theorem stdNormalTail_ne_zero (x : ℝ) : stdNormalTail x ≠ 0 :=
  (stdNormalTail_pos x).ne'

/-- `stdNormalTail` is strictly bounded above by $1$ on $\mathbb{R}$. -/
theorem stdNormalTail_lt_one (x : ℝ) : stdNormalTail x < 1 := by
  rw [stdNormalTail_def]; exact gaussianQ_lt_one x

/-- `stdNormalCdf` is strictly positive everywhere on $\mathbb{R}$. -/
theorem stdNormalCdf_pos (x : ℝ) : 0 < stdNormalCdf x := by
  rw [← stdNormalTail_neg]; exact stdNormalTail_pos (-x)

/-- `stdNormalCdf` is nonnegative everywhere on $\mathbb{R}$. -/
theorem stdNormalCdf_nonneg (x : ℝ) : 0 ≤ stdNormalCdf x :=
  (stdNormalCdf_pos x).le

/-- `stdNormalCdf` is nowhere zero on $\mathbb{R}$. -/
theorem stdNormalCdf_ne_zero (x : ℝ) : stdNormalCdf x ≠ 0 :=
  (stdNormalCdf_pos x).ne'

/-- `stdNormalCdf` is strictly bounded above by $1$ on $\mathbb{R}$. -/
theorem stdNormalCdf_lt_one (x : ℝ) : stdNormalCdf x < 1 := by
  rw [← stdNormalTail_neg]; exact stdNormalTail_lt_one (-x)

/-- `stdNormalTail` is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_stdNormalTail : StrictAnti stdNormalTail := by
  rw [funext stdNormalTail_def]; exact strictAnti_gaussianQ

/-- `stdNormalTail` is antitone on $\mathbb{R}$. -/
theorem antitone_stdNormalTail : Antitone stdNormalTail :=
  strictAnti_stdNormalTail.antitone

/-- `stdNormalCdf` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_stdNormalCdf : StrictMono stdNormalCdf := fun x y hxy ↦ by
  rw [← stdNormalTail_neg, ← stdNormalTail_neg]
  exact strictAnti_stdNormalTail (neg_lt_neg hxy)

/-- `stdNormalCdf` is monotone on $\mathbb{R}$. -/
theorem monotone_stdNormalCdf : Monotone stdNormalCdf :=
  strictMono_stdNormalCdf.monotone

/-- Measure-theoretic representation $\Phi^c(x) = (\mathcal{N}(0, 1)).\mathrm{real}((x, \infty))$.
-/
theorem stdNormalTail_eq_measureReal_Ioi (x : ℝ) :
    stdNormalTail x = (gaussianReal 0 1).real (Set.Ioi x) := by
  rw [stdNormalTail_def, gaussianQ_eq_measureReal_Ioi]

/-- Measure-theoretic representation $\Phi(x) = (\mathcal{N}(0, 1)).\mathrm{real}((-\infty, x])$. -/
theorem stdNormalCdf_eq_measureReal_Iic (x : ℝ) :
    stdNormalCdf x = (gaussianReal 0 1).real (Set.Iic x) := by
  rw [stdNormalCdf_def, cdf_eq_real]

/-- Derivative of `stdNormalTail` is the negated standard Gaussian density $-\phi(x)$. -/
theorem hasDerivAt_stdNormalTail (x : ℝ) :
    HasDerivAt stdNormalTail (-gaussianPDFReal 0 1 x) x := by
  rw [funext stdNormalTail_def]; exact hasDerivAt_gaussianQ x

/-- Derivative of `stdNormalCdf` is the standard Gaussian density $\phi(x)$. -/
theorem hasDerivAt_stdNormalCdf (x : ℝ) :
    HasDerivAt stdNormalCdf (gaussianPDFReal 0 1 x) x := by
  have h := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_stdNormalTail x)).congr_deriv (by ring)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall stdNormalCdf_eq_one_sub_stdNormalTail)

/-- Continuity of `stdNormalTail`. -/
@[fun_prop]
theorem continuous_stdNormalTail : Continuous stdNormalTail := by
  rw [funext stdNormalTail_def]; exact continuous_gaussianQ

/-- Continuity of `stdNormalCdf`. -/
@[fun_prop]
theorem continuous_stdNormalCdf : Continuous stdNormalCdf := by
  rw [funext stdNormalCdf_eq_one_sub_stdNormalTail]
  exact continuous_const.sub continuous_stdNormalTail

private lemma gaussianPDFReal_zero_one_le_inv_sqrt_two_pi (t : ℝ) :
    gaussianPDFReal 0 1 t ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hexp : Real.exp (-(t ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  exact mul_le_of_le_one_right (by positivity) hexp

/-- Global Lipschitz bound $|\Phi^c(x) - 1 / 2| \le |x| / \sqrt{2\pi}$ near the origin. -/
theorem abs_stdNormalTail_sub_half_le (x : ℝ) :
    |stdNormalTail x - 1 / 2| ≤ |x| / Real.sqrt (2 * Real.pi) := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := stdNormalTail) (f' := fun t ↦ -gaussianPDFReal 0 1 t) (s := Set.univ)
    (C := (Real.sqrt (2 * Real.pi))⁻¹)
    (fun t _ ↦ (hasDerivAt_stdNormalTail t).hasDerivWithinAt)
    (fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (gaussianPDFReal_pos 0 1 t one_ne_zero)]
      exact gaussianPDFReal_zero_one_le_inv_sqrt_two_pi t)
    convex_univ (Set.mem_univ (0 : ℝ)) (Set.mem_univ x)
  simpa only [stdNormalTail_zero, Real.norm_eq_abs, sub_zero, inv_mul_eq_div] using hmvt

/-- Global Lipschitz bound $|\Phi(x) - 1 / 2| \le |x| / \sqrt{2\pi}$ near the origin. -/
theorem abs_stdNormalCdf_sub_half_le (x : ℝ) :
    |stdNormalCdf x - 1 / 2| ≤ |x| / Real.sqrt (2 * Real.pi) := by
  rw [← stdNormalTail_neg, ← abs_neg x]
  exact abs_stdNormalTail_sub_half_le (-x)

private lemma abs_logGaussianQSecondDeriv_le_one (t : ℝ) :
    |logGaussianQSecondDeriv t| ≤ 1 :=
  abs_le.mpr ⟨(neg_one_lt_logGaussianQSecondDeriv t).le,
    (logGaussianQSecondDeriv_neg t).le.trans zero_le_one⟩

private lemma abs_logGaussianQDeriv_sub_le (s t : ℝ) :
    |logGaussianQDeriv s - logGaussianQDeriv t| ≤ |s - t| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := logGaussianQDeriv) (f' := logGaussianQSecondDeriv) (s := Set.univ) (C := 1)
    (fun u _ ↦ (hasDerivAt_logGaussianQDeriv u).hasDerivWithinAt)
    (fun u _ ↦ by
      rw [Real.norm_eq_abs]; exact abs_logGaussianQSecondDeriv_le_one u)
    convex_univ (Set.mem_univ t) (Set.mem_univ s)
  simpa only [Real.norm_eq_abs, one_mul] using hmvt

private lemma one_div_add_one_le_millsRatio {x : ℝ} (hx : 0 ≤ x) :
    1 / (x + 1) ≤ millsRatio x := by
  have hsq : Real.sqrt (x ^ 2 + 4) ≤ x + 2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hden : 0 < Real.sqrt (x ^ 2 + 4) + x := by
    have : 0 < Real.sqrt (x ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hle : 1 / (x + 1) ≤ 2 / (Real.sqrt (x ^ 2 + 4) + x) := by
    rw [div_le_div_iff₀ (by linarith) hden]; linarith
  exact hle.trans (two_div_sqrt_add_lt_millsRatio x).le

private lemma abs_logGaussianQDeriv_le_one_add_abs (x : ℝ) :
    |logGaussianQDeriv x| ≤ 1 + |x| := by
  rw [logGaussianQDeriv_eq_neg_inv_millsRatio, abs_neg,
    abs_of_pos (inv_pos.mpr (millsRatio_pos x))]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have hR := one_div_add_one_le_millsRatio hx
    have hpos : 0 < x + 1 := by linarith
    calc (millsRatio x)⁻¹ ≤ (1 / (x + 1))⁻¹ := inv_anti₀ (by positivity) hR
      _ = 1 + x := by rw [one_div, inv_inv, add_comm]
  · have hR0 : millsRatio 0 ≤ millsRatio x := antitone_millsRatio hx.le
    have h1 : 1 ≤ millsRatio 0 := by
      rw [millsRatio_zero, Real.le_sqrt zero_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    have hinv : (millsRatio x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (h1.trans hR0)
    linarith [abs_nonneg x]

/-- Global logarithmic perturbation bound for `stdNormalTail`: for all $x, y \in \mathbb{R}$,
$|\log \Phi^c(y) - \log \Phi^c(x)| \le (1 + |x|)|y - x| + (y - x)^2$. -/
theorem abs_log_stdNormalTail_sub_le_abs (x y : ℝ) :
    |Real.log (stdNormalTail y) - Real.log (stdNormalTail x)| ≤
      (1 + |x|) * |y - x| + (y - x) ^ 2 := by
  rw [stdNormalTail_def, stdNormalTail_def, ← logGaussianQ_def, ← logGaussianQ_def]
  let a := min x y
  let b := max x y
  have hx_mem : x ∈ Icc a b := ⟨min_le_left x y, le_max_left x y⟩
  have hy_mem : y ∈ Icc a b := ⟨min_le_right x y, le_max_right x y⟩
  have hderiv_bd : ∀ ξ ∈ Icc a b, ‖logGaussianQDeriv ξ‖ ≤ 1 + |x| + |y - x| := fun ξ hξ ↦ by
    rw [Real.norm_eq_abs]
    have hξx : |ξ - x| ≤ |y - x| := by
      have hba : b - a = |y - x| := by
        dsimp only [a, b]
        rcases le_total x y with hxy | hyx
        · rw [min_eq_left hxy, max_eq_right hxy, abs_of_nonneg (sub_nonneg.mpr hxy)]
        · rw [min_eq_right hyx, max_eq_left hyx, abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub]
      rw [← hba, abs_le]
      exact ⟨by linarith [hξ.1, hx_mem.2], by linarith [hξ.2, hx_mem.1]⟩
    have htri : |logGaussianQDeriv ξ| ≤
        |logGaussianQDeriv x| + |logGaussianQDeriv ξ - logGaussianQDeriv x| := by
      simpa only [add_sub_cancel] using
        abs_add_le (logGaussianQDeriv x) (logGaussianQDeriv ξ - logGaussianQDeriv x)
    linarith [abs_logGaussianQDeriv_le_one_add_abs x, abs_logGaussianQDeriv_sub_le ξ x]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := logGaussianQ) (f' := logGaussianQDeriv) (s := Icc a b) (C := 1 + |x| + |y - x|)
    (fun ξ _ ↦ (hasDerivAt_logGaussianQ ξ).hasDerivWithinAt) hderiv_bd
    (convex_Icc a b) hx_mem hy_mem
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  refine hmvt.trans_eq ?_
  calc (1 + |x| + |y - x|) * |y - x| = (1 + |x|) * |y - x| + |y - x| ^ 2 := by ring
    _ = (1 + |x|) * |y - x| + (y - x) ^ 2 := by rw [sq_abs]

/-- Logarithmic perturbation bound for `stdNormalTail` on $x \ge 0$: for every $y \in \mathbb{R}$,
$|\log \Phi^c(y) - \log \Phi^c(x)| \le (1 + x)|y - x| + (y - x)^2$. -/
theorem abs_log_stdNormalTail_sub_le {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    |Real.log (stdNormalTail y) - Real.log (stdNormalTail x)| ≤
      (1 + x) * |y - x| + (y - x) ^ 2 := by
  simpa only [abs_of_nonneg hx] using abs_log_stdNormalTail_sub_le_abs x y

/-- Global logarithmic perturbation bound for `stdNormalCdf`: for all $x, y \in \mathbb{R}$,
$|\log \Phi(y) - \log \Phi(x)| \le (1 + |x|)|y - x| + (y - x)^2$. -/
theorem abs_log_stdNormalCdf_sub_le_abs (x y : ℝ) :
    |Real.log (stdNormalCdf y) - Real.log (stdNormalCdf x)| ≤
      (1 + |x|) * |y - x| + (y - x) ^ 2 := by
  have h := abs_log_stdNormalTail_sub_le_abs (-x) (-y)
  have hdiff : |-y - -x| = |y - x| := by rw [← abs_neg]; ring_nf
  have hsq : (-y - -x) ^ 2 = (y - x) ^ 2 := by ring
  rwa [stdNormalTail_neg, stdNormalTail_neg, abs_neg, hdiff, hsq] at h

/-- Logarithmic perturbation bound for `stdNormalCdf` on $x \le 0$: for every $y \in \mathbb{R}$,
$|\log \Phi(y) - \log \Phi(x)| \le (1 - x)|y - x| + (y - x)^2$. -/
theorem abs_log_stdNormalCdf_sub_le {x : ℝ} (hx : x ≤ 0) (y : ℝ) :
    |Real.log (stdNormalCdf y) - Real.log (stdNormalCdf x)| ≤
      (1 - x) * |y - x| + (y - x) ^ 2 := by
  have h := abs_log_stdNormalCdf_sub_le_abs x y
  rw [abs_of_nonpos hx] at h
  linarith

/-- Elementary exponential linear bound $|e^u - 1| \le 2 |u|$ valid for all $|u| \le 1 / 2$. -/
theorem abs_exp_sub_one_le_two_mul_abs {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.exp u - 1| ≤ 2 * |u| := by
  rcases le_total 0 u with hu0 | hu0
  · have hu_half : u ≤ 1 / 2 := (abs_le.mp hu).2
    rw [abs_of_nonneg hu0]
    have hlo : 1 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    have hneg : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have hprod : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 : Real.exp u * (1 - u) ≤ 1 := by
      calc Real.exp u * (1 - u) ≤ Real.exp u * Real.exp (-u) :=
            mul_le_mul_of_nonneg_left hneg (Real.exp_pos u).le
        _ = 1 := hprod
    have h2 : 1 ≤ (1 + 2 * u) * (1 - u) := by nlinarith
    have hpos : 0 < 1 - u := by linarith
    nlinarith
  · rw [abs_of_nonpos hu0]
    have hhi : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu0
    have hlo : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    rw [abs_of_nonpos (sub_nonpos.mpr hhi)]
    linarith

/-- Relative ratio perturbation bound for `stdNormalTail` whenever the quadratic-linear perturbation
$(1 + |x|)|y - x| + (y - x)^2$ is at most $1 / 2$. -/
theorem abs_stdNormalTail_div_sub_one_le {x y : ℝ}
    (h : (1 + |x|) * |y - x| + (y - x) ^ 2 ≤ 1 / 2) :
    |stdNormalTail y / stdNormalTail x - 1| ≤
      2 * ((1 + |x|) * |y - x| + (y - x) ^ 2) := by
  set u := Real.log (stdNormalTail y) - Real.log (stdNormalTail x)
  have hu_le : |u| ≤ (1 + |x|) * |y - x| + (y - x) ^ 2 := abs_log_stdNormalTail_sub_le_abs x y
  have hexp : Real.exp u = stdNormalTail y / stdNormalTail x := by
    dsimp only [u]
    rw [Real.exp_sub, Real.exp_log (stdNormalTail_pos y), Real.exp_log (stdNormalTail_pos x)]
  rw [← hexp]
  exact (abs_exp_sub_one_le_two_mul_abs (hu_le.trans h)).trans (by linarith)

/-- Relative ratio perturbation bound for `stdNormalCdf` whenever the quadratic-linear perturbation
$(1 + |x|)|y - x| + (y - x)^2$ is at most $1 / 2$. -/
theorem abs_stdNormalCdf_div_sub_one_le {x y : ℝ}
    (h : (1 + |x|) * |y - x| + (y - x) ^ 2 ≤ 1 / 2) :
    |stdNormalCdf y / stdNormalCdf x - 1| ≤
      2 * ((1 + |x|) * |y - x| + (y - x) ^ 2) := by
  set u := Real.log (stdNormalCdf y) - Real.log (stdNormalCdf x)
  have hu_le : |u| ≤ (1 + |x|) * |y - x| + (y - x) ^ 2 := abs_log_stdNormalCdf_sub_le_abs x y
  have hexp : Real.exp u = stdNormalCdf y / stdNormalCdf x := by
    dsimp only [u]
    rw [Real.exp_sub, Real.exp_log (stdNormalCdf_pos y), Real.exp_log (stdNormalCdf_pos x)]
  rw [← hexp]
  exact (abs_exp_sub_one_le_two_mul_abs (hu_le.trans h)).trans (by linarith)

/-- Sharp opposite-direction logarithmic perturbation lower bound for `stdNormalTail`: for
$0 < y \le x$, $y (x - y) \le \log \Phi^c(y) - \log \Phi^c(x)$. -/
theorem mul_sub_le_log_stdNormalTail_sub {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    y * (x - y) ≤ Real.log (stdNormalTail y) - Real.log (stdNormalTail x) := by
  rw [stdNormalTail_def, stdNormalTail_def, ← logGaussianQ_def, ← logGaussianQ_def]
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope logGaussianQ logGaussianQDeriv hlt
      continuous_logGaussianQ.continuousOn fun t _ ↦ hasDerivAt_logGaussianQ t
    have hξ_pos : 0 < ξ := hy.trans hξ.1
    have hR : millsRatio ξ < ξ⁻¹ := millsRatio_lt_inv hξ_pos
    have hinv : ξ < (millsRatio ξ)⁻¹ := (lt_inv_comm₀ hξ_pos (millsRatio_pos ξ)).mpr hR
    have hderiv_gt : y < -logGaussianQDeriv ξ := by
      rw [logGaussianQDeriv_eq_neg_inv_millsRatio, neg_neg]
      exact hξ.1.trans hinv
    have hsub_pos : 0 < x - y := sub_pos.mpr hlt
    rw [eq_div_iff hsub_pos.ne'] at hmvt
    nlinarith

/-- Multiplicative ratio lower bound $\exp(y (x - y)) \le \Phi^c(y) / \Phi^c(x)$ for
$0 < y \le x$. -/
theorem exp_mul_sub_le_stdNormalTail_div {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    Real.exp (y * (x - y)) ≤ stdNormalTail y / stdNormalTail x := by
  have h := Real.exp_le_exp.mpr (mul_sub_le_log_stdNormalTail_sub hy hyx)
  rwa [Real.exp_sub, Real.exp_log (stdNormalTail_pos y), Real.exp_log (stdNormalTail_pos x)] at h

/-- Sharp opposite-direction logarithmic perturbation lower bound for `stdNormalCdf`: for
$x \le y < 0$, $(-y)(y - x) \le \log \Phi(y) - \log \Phi(x)$. -/
theorem mul_sub_le_log_stdNormalCdf_sub {x y : ℝ} (hy : y < 0) (hxy : x ≤ y) :
    (-y) * (y - x) ≤ Real.log (stdNormalCdf y) - Real.log (stdNormalCdf x) := by
  have h := mul_sub_le_log_stdNormalTail_sub (x := -x) (y := -y) (neg_pos.mpr hy) (neg_le_neg hxy)
  rwa [stdNormalTail_neg, stdNormalTail_neg, sub_neg_eq_add, add_comm (-x) y, ← sub_eq_add_neg] at h

/-- Multiplicative ratio lower bound $\exp((-y)(y - x)) \le \Phi(y) / \Phi(x)$ for
$x \le y < 0$. -/
theorem exp_mul_sub_le_stdNormalCdf_div {x y : ℝ} (hy : y < 0) (hxy : x ≤ y) :
    Real.exp ((-y) * (y - x)) ≤ stdNormalCdf y / stdNormalCdf x := by
  have h := Real.exp_le_exp.mpr (mul_sub_le_log_stdNormalCdf_sub hy hxy)
  rwa [Real.exp_sub, Real.exp_log (stdNormalCdf_pos y), Real.exp_log (stdNormalCdf_pos x)] at h

/-- Two-sided rational-exponential enclosure for `stdNormalTail` on $x \ge 1$:
$\frac{1}{2\sqrt{2\pi}\,x} e^{-x^2/2} \le \Phi^c(x) \le \frac{1}{\sqrt{2\pi}\,x} e^{-x^2/2}$. -/
theorem stdNormalTail_asymptotic_bounds {x : ℝ} (hx : 1 ≤ x) :
    1 / (2 * Real.sqrt (2 * Real.pi) * x) * Real.exp (-x ^ 2 / 2) ≤ stdNormalTail x ∧
      stdNormalTail x ≤ 1 / (Real.sqrt (2 * Real.pi) * x) * Real.exp (-x ^ 2 / 2) := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hsp_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hrep : stdNormalTail x =
      millsRatio x * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) := by
    rw [stdNormalTail_def, gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
      TauCeti.Probability.gaussianPDFReal_zero_one, neg_div]
  rw [hrep]
  constructor
  · have hR_lo : 1 / (2 * x) ≤ millsRatio x := by
      have h1 : 1 / (2 * x) ≤ x / (x ^ 2 + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact h1.trans (div_add_one_lt_millsRatio x).le
    calc 1 / (2 * Real.sqrt (2 * Real.pi) * x) * Real.exp (-x ^ 2 / 2)
        = (1 / (2 * x)) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) := by
            field_simp [hx_pos.ne', hsp_pos.ne']
      _ ≤ millsRatio x * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right hR_lo (by positivity)
  · have hR_hi : millsRatio x ≤ 1 / x := by
      rw [one_div]; exact (millsRatio_lt_inv hx_pos).le
    calc millsRatio x * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
        ≤ (1 / x) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right hR_hi (by positivity)
      _ = 1 / (Real.sqrt (2 * Real.pi) * x) * Real.exp (-x ^ 2 / 2) := by
            field_simp [hx_pos.ne', hsp_pos.ne']

/-- Symmetric two-sided rational-exponential enclosure for `stdNormalCdf` on $x \le -1$:
$\frac{1}{2\sqrt{2\pi}\,|x|} e^{-x^2/2} \le \Phi(x) \le \frac{1}{\sqrt{2\pi}\,|x|} e^{-x^2/2}$. -/
theorem stdNormalCdf_asymptotic_bounds {x : ℝ} (hx : x ≤ -1) :
    1 / (2 * Real.sqrt (2 * Real.pi) * |x|) * Real.exp (-x ^ 2 / 2) ≤ stdNormalCdf x ∧
      stdNormalCdf x ≤ 1 / (Real.sqrt (2 * Real.pi) * |x|) * Real.exp (-x ^ 2 / 2) := by
  have hnx : 1 ≤ -x := by linarith
  have habs : |x| = -x := abs_of_nonpos (by linarith)
  have h := stdNormalTail_asymptotic_bounds hnx
  simpa only [stdNormalTail_neg, neg_sq, habs] using h

/-- Global nonnegative-axis enclosure for `stdNormalTail` on $x \ge 0$:
$\frac{1}{\sqrt{2\pi}\,(x + 1)} e^{-x^2/2} \le \Phi^c(x) \le \frac{1}{2} e^{-x^2/2}$. -/
theorem stdNormalTail_bounds_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 / (Real.sqrt (2 * Real.pi) * (x + 1)) * Real.exp (-x ^ 2 / 2) ≤ stdNormalTail x ∧
      stdNormalTail x ≤ (1 / 2) * Real.exp (-x ^ 2 / 2) := by
  have hsp_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hx1_pos : 0 < x + 1 := by linarith
  constructor
  · rw [stdNormalTail_def, gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
      TauCeti.Probability.gaussianPDFReal_zero_one, ← neg_div]
    calc 1 / (Real.sqrt (2 * Real.pi) * (x + 1)) * Real.exp (-x ^ 2 / 2)
        = (1 / (x + 1)) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) := by
            field_simp [hsp_pos.ne', hx1_pos.ne']
      _ ≤ millsRatio x * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right (one_div_add_one_le_millsRatio hx) (by positivity)
  · rw [stdNormalTail_def]
    exact gaussianQ_le_half_mul_exp_neg_sq_div_two hx

/-- Symmetric nonpositive-axis enclosure for `stdNormalCdf` on $x \le 0$:
$\frac{1}{\sqrt{2\pi}\,(|x| + 1)} e^{-x^2/2} \le \Phi(x) \le \frac{1}{2} e^{-x^2/2}$. -/
theorem stdNormalCdf_bounds_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    1 / (Real.sqrt (2 * Real.pi) * (|x| + 1)) * Real.exp (-x ^ 2 / 2) ≤ stdNormalCdf x ∧
      stdNormalCdf x ≤ (1 / 2) * Real.exp (-x ^ 2 / 2) := by
  have h := stdNormalTail_bounds_of_nonneg (neg_nonneg.mpr hx)
  simpa only [stdNormalTail_neg, neg_sq, abs_of_nonpos hx] using h

end StdNormalTailPerturbation

end Papers.arxiv_2607_04047

end
