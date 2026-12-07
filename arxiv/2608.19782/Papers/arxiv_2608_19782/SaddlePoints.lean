module

/- Source paper attribution (adapted work):
   Adapted from: Yufei Bai, "The irrationality measure of arctan(1/2) is at most 8.585166",
   arXiv:2608.19782 (v1), https://arxiv.org/abs/2608.19782v1. Copyright (c) 2026 Yufei Bai,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Saddle-Point Rational Function, Critical Cubic, and Contour Bounds

This module formalizes the saddle-point rational function
$$g(y) = \frac{y(y^2 + 30y + 289)^2}{(y - 289)^3},$$
its logarithmic derivative identity, the three real roots $y_1 < y_2 < y_3$ of the numerator cubic
$2y^3 - 1445y^2 - 26588y - 83521$, the associated local extrema $N_j = |g(y_j)|$, contour modulus
estimates along the deformed imaginary-axis, horizontal-bridge, and Cauchy-circle contours, and
certified rational enclosures for $y_j$, $N_j$, and $\log N_j$.

## Main declarations

- `Papers.arxiv_2608_19782.saddleFunReal`, `Papers.arxiv_2608_19782.saddleFunComplex`,
  `Papers.arxiv_2608_19782.saddleFunComplex_sq`,
  `Papers.arxiv_2608_19782.neg_saddleFunComplex_sq`:
  the real and complex saddle-point rational functions and linear factorizations on $y = z^2$.
- `Papers.arxiv_2608_19782.saddleCubic`, `Papers.arxiv_2608_19782.quad_factor_pos`,
  `Papers.arxiv_2608_19782.deriv_saddleFunReal_div`,
  `Papers.arxiv_2608_19782.logDeriv_saddleFunReal_eq_cubic`: critical cubic polynomial, positivity
  of $y^2 + 30y + 289$, and exact logarithmic derivative identities for $g$.
- `Papers.arxiv_2608_19782.saddleRoot1`, `Papers.arxiv_2608_19782.saddleRoot2`,
  `Papers.arxiv_2608_19782.saddleRoot3`, `Papers.arxiv_2608_19782.saddleCubic_eq_zero_iff`: the
  three real roots $y_1 < y_2 < y_3$ and their exhaustive characterization.
- `Papers.arxiv_2608_19782.saddleExtremum1`, `Papers.arxiv_2608_19782.saddleExtremum2`,
  `Papers.arxiv_2608_19782.saddleExtremum3`: positive local extremal values $N_j = |g(y_j)|$,
  with `isLocalMin_saddleFunReal_saddleRoot1`, `isLocalMax_saddleFunReal_saddleRoot2`, and
  `isLocalMin_saddleFunReal_saddleRoot3`.
- `Papers.arxiv_2608_19782.saddleFunReal_neg_sq_le_saddleExtremum2`,
  `Papers.arxiv_2608_19782.norm_saddleFunComplex_horiz_le`,
  `Papers.arxiv_2608_19782.norm_saddleFunComplex_horiz_sub_le`,
  `Papers.arxiv_2608_19782.norm_saddleFunComplex_horiz_lt_saddleExtremum2`,
  `Papers.arxiv_2608_19782.norm_saddleFunComplex_horiz_sub_lt_saddleExtremum2`: modulus bounds on
  the imaginary segment $z = it$ ($t \in [-4, 4]$) and horizontal bridges $z = s \pm 4i$
  ($s \in [-1, 0]$).
- `Papers.arxiv_2608_19782.saddleCircleRadius`, `Papers.arxiv_2608_19782.saddleCirclePt`,
  `Papers.arxiv_2608_19782.saddleCircleDecay`,
  `Papers.arxiv_2608_19782.norm_saddleFunComplex_saddleCirclePt_le`,
  `Papers.arxiv_2608_19782.norm_saddleFunComplex_saddleCirclePt_le_quad`,
  `Papers.arxiv_2608_19782.norm_saddleFunComplex_saddleCirclePt_le_away`,
  `Papers.arxiv_2608_19782.exists_norm_saddleFunComplex_saddleCirclePt_div_sub_le`: Cauchy-circle
  global maximum, quantitative quadratic decay, away-from-zero decay, and local complex Taylor
  expansion around $\theta = 0$.
- `Papers.arxiv_2608_19782.saddleRoot1_bounds`, `Papers.arxiv_2608_19782.saddleRoot2_bounds`,
  `Papers.arxiv_2608_19782.saddleRoot3_bounds`,
  `Papers.arxiv_2608_19782.saddleExtremum1_bounds`,
  `Papers.arxiv_2608_19782.saddleExtremum2_bounds`,
  `Papers.arxiv_2608_19782.saddleExtremum3_bounds`,
  `Papers.arxiv_2608_19782.saddleExtremum3_lt_printed`,
  `Papers.arxiv_2608_19782.log_saddleExtremum2_bounds`,
  `Papers.arxiv_2608_19782.log_saddleExtremum3_bounds`: high-precision rational enclosures for the
  saddle roots, extremal values, and their natural logarithms.

## Source correspondence

- Proof of Proposition 2 (`arXiv:2608.19782v1`, lines 369--383): definition of $g(y)$, logarithmic
  derivative decomposition, critical cubic $2y^3 - 1445y^2 - 26588y - 83521$, real saddle points
  $y_1 < y_2 < y_3$, local extrema $N_j = |g(y_j)|$, steepest-descent contour dominance at $y_2$ and
  $y_3$, and logarithmic evaluations used in lines 388--391.

## Formalization Notes

- Statement discrepancy in Proposition 2 (`arXiv:2608.19782v1`, lines 368 and 370): the preprint
  displays $N_3 = 2621725.228\dots$, whereas evaluating $g(y_3)$ at the unique positive root
  $y_3 = 740.528203\dots$ yields $N_3 = 2621724.542431\dots < 2621725$
  (`saddleExtremum3_bounds`, `saddleExtremum3_lt_printed`), with $\log N_3 = 14.77934288\dots$
  (`log_saddleExtremum3_bounds`).
-/

public section

namespace Papers.arxiv_2608_19782

/-! ### Saddle-Point Rational Function and Logarithmic Derivative -/

/-- Real saddle-point rational function $g(y) = y(y^2 + 30y + 289)^2 / (y - 289)^3$. -/
@[expose]
noncomputable def saddleFunReal (y : ℝ) : ℝ := y * (y ^ 2 + 30 * y + 289) ^ 2 / (y - 289) ^ 3

theorem saddleFunReal_def (y : ℝ) :
    saddleFunReal y = y * (y ^ 2 + 30 * y + 289) ^ 2 / (y - 289) ^ 3 := rfl

@[simp, grind =] theorem saddleFunReal_zero : saddleFunReal 0 = 0 := by simp [saddleFunReal]

/-- Complex saddle-point rational function $g(y) = y(y^2 + 30y + 289)^2 / (y - 289)^3$. -/
@[expose]
noncomputable def saddleFunComplex (y : ℂ) : ℂ := y * (y ^ 2 + 30 * y + 289) ^ 2 / (y - 289) ^ 3

theorem saddleFunComplex_def (y : ℂ) :
    saddleFunComplex y = y * (y ^ 2 + 30 * y + 289) ^ 2 / (y - 289) ^ 3 := rfl

@[simp, grind =]
theorem saddleFunComplex_zero : saddleFunComplex 0 = 0 := by simp [saddleFunComplex]

@[simp, grind =]
theorem saddleFunComplex_ofReal (y : ℝ) :
    saddleFunComplex (y : ℂ) = (saddleFunReal y : ℂ) := by simp [saddleFunComplex, saddleFunReal]

/-- Linear factorization of `saddleFunComplex (z ^ 2)` matching the rational integrand kernel. -/
theorem saddleFunComplex_sq (z : ℂ) :
    saddleFunComplex (z ^ 2) =
      z ^ 2 * ((z + 1 + 4 * Complex.I) * (z + 1 - 4 * Complex.I) *
        (z - 1 + 4 * Complex.I) * (z - 1 - 4 * Complex.I)) ^ 2 /
        ((z + 17) ^ 3 * (z - 17) ^ 3) := by
  rw [saddleFunComplex_def]
  have hnum : (z ^ 2) ^ 2 + 30 * z ^ 2 + 289 =
      (z + 1 + 4 * Complex.I) * (z + 1 - 4 * Complex.I) *
        (z - 1 + 4 * Complex.I) * (z - 1 - 4 * Complex.I) := by
    calc
      (z ^ 2) ^ 2 + 30 * z ^ 2 + 289
          = ((z + 1) ^ 2 - 16 * (-1)) * ((z - 1) ^ 2 - 16 * (-1)) := by ring
      _ = ((z + 1) ^ 2 - 16 * Complex.I ^ 2) * ((z - 1) ^ 2 - 16 * Complex.I ^ 2) := by
            rw [Complex.I_sq]
      _ = (z + 1 + 4 * Complex.I) * (z + 1 - 4 * Complex.I) *
            (z - 1 + 4 * Complex.I) * (z - 1 - 4 * Complex.I) := by ring
  rw [hnum, show (z ^ 2 - 289) ^ 3 = (z + 17) ^ 3 * (z - 17) ^ 3 by ring]

/-- Negated factorization `-saddleFunComplex (z ^ 2)` with denominator $(17 + z)^3 (17 - z)^3$. -/
theorem neg_saddleFunComplex_sq (z : ℂ) :
    -saddleFunComplex (z ^ 2) =
      z ^ 2 * ((z + 1 + 4 * Complex.I) * (z + 1 - 4 * Complex.I) *
        (z - 1 + 4 * Complex.I) * (z - 1 - 4 * Complex.I)) ^ 2 /
        ((17 + z) ^ 3 * (17 - z) ^ 3) := by
  have hden : (17 + z) ^ 3 * (17 - z) ^ 3 = -((z + 17) ^ 3 * (z - 17) ^ 3) := by ring
  rw [saddleFunComplex_sq, hden, div_neg]

/-- Critical cubic polynomial $2y^3 - 1445y^2 - 26588y - 83521$ governing the saddle points. -/
@[expose]
def saddleCubic (y : ℝ) : ℝ := 2 * y ^ 3 - 1445 * y ^ 2 - 26588 * y - 83521

theorem saddleCubic_def (y : ℝ) :
    saddleCubic y = 2 * y ^ 3 - 1445 * y ^ 2 - 26588 * y - 83521 := rfl

/-- Strict positivity of the quadratic factor $y^2 + 30y + 289 = (y + 15)^2 + 64$. -/
theorem quad_factor_pos (y : ℝ) : 0 < y ^ 2 + 30 * y + 289 := by
  nlinarith only [show y ^ 2 + 30 * y + 289 = (y + 15) ^ 2 + 64 by ring, sq_nonneg (y + 15)]

/-- Strict positivity of `saddleFunReal` on the negative real half-line. -/
theorem saddleFunReal_pos_of_neg {y : ℝ} (hy : y < 0) : 0 < saddleFunReal y := by
  rw [saddleFunReal_def]
  have hden : (y - 289) ^ 3 < 0 := by
    linarith [pow_pos (by linarith : 0 < 289 - y) 3, show (y - 289) ^ 3 = -(289 - y) ^ 3 by ring]
  exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hy (sq_pos_of_pos (quad_factor_pos y))) hden

/-- Strict positivity of `saddleFunReal` to the right of the pole $y = 289$. -/
theorem saddleFunReal_pos_of_gt {y : ℝ} (hy : 289 < y) : 0 < saddleFunReal y := by
  rw [saddleFunReal_def]
  exact div_pos (mul_pos (by linarith) (sq_pos_of_pos (quad_factor_pos y)))
    (pow_pos (by linarith) 3)

/-- Exact scalar derivative of `saddleFunReal` away from the pole $y = 289$. -/
theorem hasDerivAt_saddleFunReal {y : ℝ} (hy289 : y ≠ 289) :
    HasDerivAt saddleFunReal ((y ^ 2 + 30 * y + 289) * saddleCubic y / (y - 289) ^ 4) y := by
  have hsub : y - 289 ≠ 0 := sub_ne_zero.mpr hy289
  have hden_ne : (y - 289) ^ 3 ≠ 0 := pow_ne_zero 3 hsub
  have hq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 30 * t + 289) (2 * y + 30) y := by
    simpa using (((hasDerivAt_pow 2 y).add ((hasDerivAt_id y).const_mul 30)).add_const (289 : ℝ))
  have hnum : HasDerivAt (fun t : ℝ ↦ t * (t ^ 2 + 30 * t + 289) ^ 2)
      (1 * (y ^ 2 + 30 * y + 289) ^ 2 + y * (2 * (y ^ 2 + 30 * y + 289) ^ 1 * (2 * y + 30))) y :=
    (hasDerivAt_id y).mul (hq.pow 2)
  have hden : HasDerivAt (fun t : ℝ ↦ (t - 289) ^ 3) (3 * (y - 289) ^ 2 * 1) y :=
    ((hasDerivAt_id y).sub_const (289 : ℝ)).pow 3
  refine (hnum.div hden hden_ne).congr_deriv ?_
  rw [saddleCubic_def]; field_simp; ring

/-- Rational-cubic form of the logarithmic derivative $g'(y) / g(y)$ away from $0$ and $289$. -/
theorem logDeriv_saddleFunReal_eq_cubic {y : ℝ} (hy0 : y ≠ 0) (hy289 : y ≠ 289) :
    deriv saddleFunReal y / saddleFunReal y =
      saddleCubic y / (y * (y ^ 2 + 30 * y + 289) * (y - 289)) := by
  rw [(hasDerivAt_saddleFunReal hy289).deriv, saddleFunReal_def, div_div]
  have hq : y ^ 2 + 30 * y + 289 ≠ 0 := (quad_factor_pos y).ne'
  have hsub : y - 289 ≠ 0 := sub_ne_zero.mpr hy289
  have hg_ne : y * (y ^ 2 + 30 * y + 289) ^ 2 / (y - 289) ^ 3 ≠ 0 :=
    div_ne_zero (mul_ne_zero hy0 (pow_ne_zero 2 hq)) (pow_ne_zero 3 hsub)
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 4 hsub) hg_ne)
    (mul_ne_zero (mul_ne_zero hy0 hq) hsub)]
  calc
    (y ^ 2 + 30 * y + 289) * saddleCubic y * (y * (y ^ 2 + 30 * y + 289) * (y - 289))
        = saddleCubic y * ((y - 289) * y * (y ^ 2 + 30 * y + 289) ^ 2) := by ring
    _ = saddleCubic y * ((y - 289) ^ 4 * (y * (y ^ 2 + 30 * y + 289) ^ 2 / (y - 289) ^ 3)) := by
          congr 1; rw [mul_div_assoc', eq_div_iff (pow_ne_zero 3 hsub)]; ring

/-- Partial-fraction form of the logarithmic derivative $g'(y) / g(y)$ away from $0$ and $289$. -/
theorem deriv_saddleFunReal_div {y : ℝ} (hy0 : y ≠ 0) (hy289 : y ≠ 289) :
    deriv saddleFunReal y / saddleFunReal y =
      1 / y + 2 * (2 * y + 30) / (y ^ 2 + 30 * y + 289) - 3 / (y - 289) := by
  rw [logDeriv_saddleFunReal_eq_cubic hy0 hy289, saddleCubic_def]
  have hq : y ^ 2 + 30 * y + 289 ≠ 0 := (quad_factor_pos y).ne'
  rw [div_add_div _ _ hy0 hq, div_sub_div _ _ (mul_ne_zero hy0 hq) (sub_ne_zero.mpr hy289)]
  congr 1; ring

/-! ### Real Roots $y_1 < y_2 < y_3$ of the Critical Cubic -/

/-- Sign-change existence principle for a real root of `saddleCubic` on an open interval. -/
theorem exists_saddleCubic_eq_zero_of_mul_neg {a b : ℝ} (hab : a < b)
    (hsign : saddleCubic a * saddleCubic b < 0) :
    ∃ y ∈ Set.Ioo a b, saddleCubic y = 0 := by
  have hcont : ContinuousOn saddleCubic (Set.Icc a b) := by unfold saddleCubic; fun_prop
  rcases lt_trichotomy (saddleCubic a) 0 with ha | ha | ha
  · exact intermediate_value_Ioo hab.le hcont ⟨ha, by nlinarith only [ha, hsign]⟩
  · rw [ha, zero_mul] at hsign; exact (lt_irrefl 0 hsign).elim
  · exact intermediate_value_Ioo' hab.le hcont ⟨by nlinarith only [ha, hsign], ha⟩

/-- Existence of a real root of `saddleCubic` in $(-15, -13)$. -/
theorem exists_saddleRoot1 : ∃ y ∈ Set.Ioo (-15 : ℝ) (-13), saddleCubic y = 0 :=
  exists_saddleCubic_eq_zero_of_mul_neg (by norm_num) (by norm_num [saddleCubic])

/-- Existence of a real root of `saddleCubic` in $(-5, -4)$. -/
theorem exists_saddleRoot2 : ∃ y ∈ Set.Ioo (-5 : ℝ) (-4), saddleCubic y = 0 :=
  exists_saddleCubic_eq_zero_of_mul_neg (by norm_num) (by norm_num [saddleCubic])

/-- Existence of a real root of `saddleCubic` in $(740, 741)$. -/
theorem exists_saddleRoot3 : ∃ y ∈ Set.Ioo (740 : ℝ) 741, saddleCubic y = 0 :=
  exists_saddleCubic_eq_zero_of_mul_neg (by norm_num) (by norm_num [saddleCubic])

/-- First real saddle root $y_1 \approx -14.000199$ of `saddleCubic`. -/
noncomputable def saddleRoot1 : ℝ := exists_saddleRoot1.choose

/-- Second real saddle root $y_2 \approx -4.028004$ of `saddleCubic`. -/
noncomputable def saddleRoot2 : ℝ := exists_saddleRoot2.choose

/-- Third real saddle root $y_3 \approx 740.528203$ of `saddleCubic`. -/
noncomputable def saddleRoot3 : ℝ := exists_saddleRoot3.choose

private lemma saddleRoot1_mem_coarse : saddleRoot1 ∈ Set.Ioo (-15 : ℝ) (-13) :=
  exists_saddleRoot1.choose_spec.1
private lemma saddleRoot2_mem_coarse : saddleRoot2 ∈ Set.Ioo (-5 : ℝ) (-4) :=
  exists_saddleRoot2.choose_spec.1
private lemma saddleRoot3_mem_coarse : saddleRoot3 ∈ Set.Ioo (740 : ℝ) 741 :=
  exists_saddleRoot3.choose_spec.1

@[simp, grind =]
theorem saddleCubic_saddleRoot1 : saddleCubic saddleRoot1 = 0 := exists_saddleRoot1.choose_spec.2
@[simp, grind =]
theorem saddleCubic_saddleRoot2 : saddleCubic saddleRoot2 = 0 := exists_saddleRoot2.choose_spec.2
@[simp, grind =]
theorem saddleCubic_saddleRoot3 : saddleCubic saddleRoot3 = 0 := exists_saddleRoot3.choose_spec.2

/-- Strict ordering $y_1 < y_2$ between the first two saddle roots. -/
theorem saddleRoot1_lt_saddleRoot2 : saddleRoot1 < saddleRoot2 := by
  linarith [saddleRoot1_mem_coarse.2, saddleRoot2_mem_coarse.1]

/-- Strict ordering $y_2 < y_3$ between the second and third saddle roots. -/
theorem saddleRoot2_lt_saddleRoot3 : saddleRoot2 < saddleRoot3 := by
  linarith [saddleRoot2_mem_coarse.2, saddleRoot3_mem_coarse.1]

/-- Strict ordering $y_1 < y_3$ between the first and third saddle roots. -/
theorem saddleRoot1_lt_saddleRoot3 : saddleRoot1 < saddleRoot3 :=
  saddleRoot1_lt_saddleRoot2.trans saddleRoot2_lt_saddleRoot3

private lemma saddleCubic_quad_factor_eq_zero {r : ℝ} (hr : saddleCubic r = 0)
    (hne : r ≠ saddleRoot1) :
    2 * r ^ 2 + (2 * saddleRoot1 - 1445) * r +
      (2 * saddleRoot1 ^ 2 - 1445 * saddleRoot1 - 26588) = 0 := by
  have h1 := saddleCubic_saddleRoot1
  rw [saddleCubic_def] at hr h1
  have hmul : (r - saddleRoot1) * (2 * r ^ 2 + (2 * saddleRoot1 - 1445) * r +
      (2 * saddleRoot1 ^ 2 - 1445 * saddleRoot1 - 26588)) = 0 := by
    linarith [show (r - saddleRoot1) * (2 * r ^ 2 + (2 * saddleRoot1 - 1445) * r +
        (2 * saddleRoot1 ^ 2 - 1445 * saddleRoot1 - 26588)) =
      (2 * r ^ 3 - 1445 * r ^ 2 - 26588 * r - 83521) -
      (2 * saddleRoot1 ^ 3 - 1445 * saddleRoot1 ^ 2 - 26588 * saddleRoot1 - 83521) by ring]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

/-- Vieta trace relation $2(y_1 + y_2 + y_3) = 1445$ for the three real roots of `saddleCubic`. -/
theorem two_mul_sum_saddleRoots : 2 * (saddleRoot1 + saddleRoot2 + saddleRoot3) = 1445 := by
  have hq2 := saddleCubic_quad_factor_eq_zero saddleCubic_saddleRoot2 saddleRoot1_lt_saddleRoot2.ne'
  have hq3 := saddleCubic_quad_factor_eq_zero saddleCubic_saddleRoot3 saddleRoot1_lt_saddleRoot3.ne'
  have hd : (saddleRoot3 - saddleRoot2) *
      (2 * (saddleRoot1 + saddleRoot2 + saddleRoot3) - 1445) = 0 := by
    linarith [show (saddleRoot3 - saddleRoot2) *
        (2 * (saddleRoot1 + saddleRoot2 + saddleRoot3) - 1445) =
      (2 * saddleRoot3 ^ 2 + (2 * saddleRoot1 - 1445) * saddleRoot3 +
        (2 * saddleRoot1 ^ 2 - 1445 * saddleRoot1 - 26588)) -
      (2 * saddleRoot2 ^ 2 + (2 * saddleRoot1 - 1445) * saddleRoot2 +
        (2 * saddleRoot1 ^ 2 - 1445 * saddleRoot1 - 26588)) by ring]
  linarith [(mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr saddleRoot2_lt_saddleRoot3.ne')]

/-- Linear factorization of `saddleCubic` over its three real roots. -/
theorem saddleCubic_eq_mul_roots (y : ℝ) :
    saddleCubic y = 2 * (y - saddleRoot1) * (y - saddleRoot2) * (y - saddleRoot3) := by
  have h1 := saddleCubic_saddleRoot1
  rw [saddleCubic_def] at h1 ⊢
  have hq2 := saddleCubic_quad_factor_eq_zero saddleCubic_saddleRoot2 saddleRoot1_lt_saddleRoot2.ne'
  have hsum := two_mul_sum_saddleRoots
  have hp : 2 * saddleRoot1 ^ 2 - 1445 * saddleRoot1 - 26588 = 2 * saddleRoot2 * saddleRoot3 := by
    calc
      2 * saddleRoot1 ^ 2 - 1445 * saddleRoot1 - 26588
          = (2 * saddleRoot2 ^ 2 + (2 * saddleRoot1 - 1445) * saddleRoot2 +
              (2 * saddleRoot1 ^ 2 - 1445 * saddleRoot1 - 26588)) -
            saddleRoot2 * (2 * (saddleRoot1 + saddleRoot2 + saddleRoot3) - 1445) +
            2 * saddleRoot2 * saddleRoot3 := by ring
      _ = 2 * saddleRoot2 * saddleRoot3 := by rw [hq2, hsum]; ring
  have hprod : 2 * saddleRoot1 * saddleRoot2 * saddleRoot3 = 83521 := by
    have hm := congr_arg (saddleRoot1 * ·) hp
    linarith [h1, show saddleRoot1 * (2 * saddleRoot1 ^ 2 - 1445 * saddleRoot1 - 26588) =
        2 * saddleRoot1 ^ 3 - 1445 * saddleRoot1 ^ 2 - 26588 * saddleRoot1 by ring,
      show saddleRoot1 * (2 * saddleRoot2 * saddleRoot3) =
        2 * saddleRoot1 * saddleRoot2 * saddleRoot3 by ring]
  have hsym2 : 2 * (saddleRoot1 * saddleRoot2 + saddleRoot1 * saddleRoot3 +
      saddleRoot2 * saddleRoot3) = -26588 := by
    calc
      2 * (saddleRoot1 * saddleRoot2 + saddleRoot1 * saddleRoot3 + saddleRoot2 * saddleRoot3)
          = saddleRoot1 * (2 * (saddleRoot1 + saddleRoot2 + saddleRoot3) - 2 * saddleRoot1) +
              2 * saddleRoot2 * saddleRoot3 := by ring
      _ = -26588 := by rw [hsum, ← hp]; ring
  calc
    2 * y ^ 3 - 1445 * y ^ 2 - 26588 * y - 83521
        = 2 * y ^ 3 - (2 * (saddleRoot1 + saddleRoot2 + saddleRoot3)) * y ^ 2 +
            (2 * (saddleRoot1 * saddleRoot2 + saddleRoot1 * saddleRoot3 +
              saddleRoot2 * saddleRoot3)) * y -
            2 * saddleRoot1 * saddleRoot2 * saddleRoot3 := by rw [hsum, hsym2, hprod]; ring
    _ = 2 * (y - saddleRoot1) * (y - saddleRoot2) * (y - saddleRoot3) := by ring

/-- Complete classification of the real zeros of `saddleCubic`. -/
theorem saddleCubic_eq_zero_iff (y : ℝ) :
    saddleCubic y = 0 ↔ y = saddleRoot1 ∨ y = saddleRoot2 ∨ y = saddleRoot3 := by
  rw [saddleCubic_eq_mul_roots]; simp [sub_eq_zero, or_assoc]

/-! ### Sign of `saddleCubic`, Monotonicity of `saddleFunReal`, and Local Extrema -/

private lemma saddleCubic_neg_of_lt_root1 {y : ℝ} (hy : y < saddleRoot1) : saddleCubic y < 0 := by
  rw [saddleCubic_eq_mul_roots]
  nlinarith only [mul_pos_of_neg_of_neg (sub_neg.mpr hy)
    (sub_neg.mpr (hy.trans saddleRoot1_lt_saddleRoot2)), hy, saddleRoot1_lt_saddleRoot3]

private lemma saddleCubic_pos_of_mem_Ioo_root1_root2 {y : ℝ}
    (hy1 : saddleRoot1 < y) (hy2 : y < saddleRoot2) : 0 < saddleCubic y := by
  rw [saddleCubic_eq_mul_roots]
  nlinarith only [mul_pos_of_neg_of_neg (sub_neg.mpr hy2)
    (sub_neg.mpr (hy2.trans saddleRoot2_lt_saddleRoot3)), hy1]

private lemma saddleCubic_neg_of_mem_Ioo_root2_root3 {y : ℝ}
    (hy2 : saddleRoot2 < y) (hy3 : y < saddleRoot3) : saddleCubic y < 0 := by
  rw [saddleCubic_eq_mul_roots]
  nlinarith only [mul_pos (sub_pos.mpr (saddleRoot1_lt_saddleRoot2.trans hy2)) (sub_pos.mpr hy2),
    hy3]

private lemma saddleCubic_pos_of_gt_root3 {y : ℝ} (hy : saddleRoot3 < y) : 0 < saddleCubic y := by
  rw [saddleCubic_eq_mul_roots]
  nlinarith only [mul_pos (sub_pos.mpr (saddleRoot1_lt_saddleRoot3.trans hy))
    (sub_pos.mpr (saddleRoot2_lt_saddleRoot3.trans hy)), hy]

private lemma sub_pole_pow_four_pos {y : ℝ} (hy : y ≠ 289) : 0 < (y - 289) ^ 4 := by
  linarith [pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hy)) 2,
    show ((y - 289) ^ 2) ^ 2 = (y - 289) ^ 4 by ring]

private lemma strictMonoOn_saddleFunReal_of_cubic_pos {s : Set ℝ} (hs : Convex ℝ s)
    (hpole : ∀ y ∈ s, y ≠ 289) (hsign : ∀ y ∈ interior s, 0 < saddleCubic y) :
    StrictMonoOn saddleFunReal s := by
  refine strictMonoOn_of_deriv_pos hs
    (fun y hy ↦ (hasDerivAt_saddleFunReal (hpole y hy)).continuousAt.continuousWithinAt)
    fun y hy ↦ ?_
  have hy289 := hpole y (interior_subset hy)
  rw [(hasDerivAt_saddleFunReal hy289).deriv]
  exact div_pos (mul_pos (quad_factor_pos y) (hsign y hy)) (sub_pole_pow_four_pos hy289)

private lemma strictAntiOn_saddleFunReal_of_cubic_neg {s : Set ℝ} (hs : Convex ℝ s)
    (hpole : ∀ y ∈ s, y ≠ 289) (hsign : ∀ y ∈ interior s, saddleCubic y < 0) :
    StrictAntiOn saddleFunReal s := by
  refine strictAntiOn_of_deriv_neg hs
    (fun y hy ↦ (hasDerivAt_saddleFunReal (hpole y hy)).continuousAt.continuousWithinAt)
    fun y hy ↦ ?_
  have hy289 := hpole y (interior_subset hy)
  rw [(hasDerivAt_saddleFunReal hy289).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (quad_factor_pos y) (hsign y hy))
    (sub_pole_pow_four_pos hy289)

private lemma strictAntiOn_saddleFunReal_Iic_root1 :
    StrictAntiOn saddleFunReal (Set.Iic saddleRoot1) :=
  strictAntiOn_saddleFunReal_of_cubic_neg (convex_Iic _)
    (fun _ hy ↦ by linarith [Set.mem_Iic.mp hy, saddleRoot1_mem_coarse.2])
    (fun _ hy ↦ saddleCubic_neg_of_lt_root1 (by rwa [interior_Iic] at hy))

private lemma strictMonoOn_saddleFunReal_Icc_root1_root2 :
    StrictMonoOn saddleFunReal (Set.Icc saddleRoot1 saddleRoot2) :=
  strictMonoOn_saddleFunReal_of_cubic_pos (convex_Icc _ _)
    (fun _ hy ↦ by linarith [hy.2, saddleRoot2_mem_coarse.2])
    (fun _ hy ↦ by rw [interior_Icc] at hy; exact saddleCubic_pos_of_mem_Ioo_root1_root2 hy.1 hy.2)

private lemma strictAntiOn_saddleFunReal_Ico_root2_pole :
    StrictAntiOn saddleFunReal (Set.Ico saddleRoot2 289) :=
  strictAntiOn_saddleFunReal_of_cubic_neg (convex_Ico _ _) (fun _ hy ↦ hy.2.ne) (fun _ hy ↦ by
    rw [interior_Ico] at hy
    exact saddleCubic_neg_of_mem_Ioo_root2_root3 hy.1
      (by linarith [hy.2, saddleRoot3_mem_coarse.1]))

private lemma strictAntiOn_saddleFunReal_Ioc_pole_root3 :
    StrictAntiOn saddleFunReal (Set.Ioc 289 saddleRoot3) :=
  strictAntiOn_saddleFunReal_of_cubic_neg (convex_Ioc _ _) (fun _ hy ↦ hy.1.ne') (fun _ hy ↦ by
    rw [interior_Ioc] at hy
    exact saddleCubic_neg_of_mem_Ioo_root2_root3
      (by linarith [hy.1, saddleRoot2_mem_coarse.2]) hy.2)

private lemma strictMonoOn_saddleFunReal_Ici_root3 :
    StrictMonoOn saddleFunReal (Set.Ici saddleRoot3) :=
  strictMonoOn_saddleFunReal_of_cubic_pos (convex_Ici _)
    (fun _ hy ↦ by linarith [Set.mem_Ici.mp hy, saddleRoot3_mem_coarse.1])
    (fun _ hy ↦ saddleCubic_pos_of_gt_root3 (by rwa [interior_Ici] at hy))

/-- First local extremum value $N_1 = |g(y_1)|$. -/
@[expose]
noncomputable def saddleExtremum1 : ℝ := |saddleFunReal saddleRoot1|
/-- Second local extremum value $N_2 = |g(y_2)|$. -/
@[expose]
noncomputable def saddleExtremum2 : ℝ := |saddleFunReal saddleRoot2|
/-- Third local extremum value $N_3 = |g(y_3)|$. -/
@[expose]
noncomputable def saddleExtremum3 : ℝ := |saddleFunReal saddleRoot3|

theorem saddleExtremum1_def : saddleExtremum1 = |saddleFunReal saddleRoot1| := rfl
theorem saddleExtremum2_def : saddleExtremum2 = |saddleFunReal saddleRoot2| := rfl
theorem saddleExtremum3_def : saddleExtremum3 = |saddleFunReal saddleRoot3| := rfl

/-- Positivity of $g(y_1)$ at the first saddle root. -/
theorem saddleFunReal_saddleRoot1_pos : 0 < saddleFunReal saddleRoot1 :=
  saddleFunReal_pos_of_neg (by linarith [saddleRoot1_mem_coarse.2])

/-- Positivity of $g(y_2)$ at the second saddle root. -/
theorem saddleFunReal_saddleRoot2_pos : 0 < saddleFunReal saddleRoot2 :=
  saddleFunReal_pos_of_neg (by linarith [saddleRoot2_mem_coarse.2])

/-- Positivity of $g(y_3)$ at the third saddle root. -/
theorem saddleFunReal_saddleRoot3_pos : 0 < saddleFunReal saddleRoot3 :=
  saddleFunReal_pos_of_gt (by linarith [saddleRoot3_mem_coarse.1])

@[simp, grind =]
theorem saddleExtremum1_eq : saddleExtremum1 = saddleFunReal saddleRoot1 :=
  abs_of_pos saddleFunReal_saddleRoot1_pos
@[simp, grind =]
theorem saddleExtremum2_eq : saddleExtremum2 = saddleFunReal saddleRoot2 :=
  abs_of_pos saddleFunReal_saddleRoot2_pos
@[simp, grind =]
theorem saddleExtremum3_eq : saddleExtremum3 = saddleFunReal saddleRoot3 :=
  abs_of_pos saddleFunReal_saddleRoot3_pos

/-- Strict positivity of the first local extremum $N_1$. -/
theorem saddleExtremum1_pos : 0 < saddleExtremum1 := by
  rw [saddleExtremum1_eq]; exact saddleFunReal_saddleRoot1_pos
/-- Strict positivity of the second local extremum $N_2$. -/
theorem saddleExtremum2_pos : 0 < saddleExtremum2 := by
  rw [saddleExtremum2_eq]; exact saddleFunReal_saddleRoot2_pos
/-- Strict positivity of the third local extremum $N_3$. -/
theorem saddleExtremum3_pos : 0 < saddleExtremum3 := by
  rw [saddleExtremum3_eq]; exact saddleFunReal_saddleRoot3_pos

/-- `saddleRoot1` is a local minimum of `saddleFunReal`. -/
theorem isLocalMin_saddleFunReal_saddleRoot1 : IsLocalMin saddleFunReal saddleRoot1 := by
  refine Filter.eventually_of_mem (Iio_mem_nhds saddleRoot1_lt_saddleRoot2) fun y hy ↦ ?_
  rcases le_total y saddleRoot1 with hle | hge
  · exact strictAntiOn_saddleFunReal_Iic_root1.antitoneOn hle le_rfl hle
  · exact strictMonoOn_saddleFunReal_Icc_root1_root2.monotoneOn
      ⟨le_rfl, saddleRoot1_lt_saddleRoot2.le⟩ ⟨hge, hy.le⟩ hge

/-- `saddleRoot2` is a local maximum of `saddleFunReal`. -/
theorem isLocalMax_saddleFunReal_saddleRoot2 : IsLocalMax saddleFunReal saddleRoot2 := by
  have h289 : saddleRoot2 < 289 := by linarith [saddleRoot2_mem_coarse.2]
  refine Filter.eventually_of_mem (Ioo_mem_nhds saddleRoot1_lt_saddleRoot2 h289) fun y hy ↦ ?_
  rcases le_total y saddleRoot2 with hle | hge
  · exact strictMonoOn_saddleFunReal_Icc_root1_root2.monotoneOn
      ⟨hy.1.le, hle⟩ ⟨saddleRoot1_lt_saddleRoot2.le, le_rfl⟩ hle
  · exact strictAntiOn_saddleFunReal_Ico_root2_pole.antitoneOn ⟨le_rfl, h289⟩ ⟨hge, hy.2⟩ hge

/-- `saddleRoot3` is a local minimum of `saddleFunReal`. -/
theorem isLocalMin_saddleFunReal_saddleRoot3 : IsLocalMin saddleFunReal saddleRoot3 := by
  have h289 : (289 : ℝ) < saddleRoot3 := by linarith [saddleRoot3_mem_coarse.1]
  refine Filter.eventually_of_mem (Ioi_mem_nhds h289) fun y hy ↦ ?_
  rcases le_total y saddleRoot3 with hle | hge
  · exact strictAntiOn_saddleFunReal_Ioc_pole_root3.antitoneOn ⟨hy, hle⟩ ⟨h289, le_rfl⟩ hle
  · exact strictMonoOn_saddleFunReal_Ici_root3.monotoneOn le_rfl hge hge

/-! ### Imaginary-Axis and Horizontal-Bridge Contour Estimates -/

/-- Continuity of $t \mapsto g(-t^2)$ along the entire imaginary axis $z = it$. -/
theorem continuous_saddleFunReal_neg_sq : Continuous (fun t : ℝ ↦ saddleFunReal (-t ^ 2)) := by
  have hcont : ContinuousOn saddleFunReal (Set.Iic (0 : ℝ)) := fun y hy ↦
    (hasDerivAt_saddleFunReal (by linarith [Set.mem_Iic.mp hy])).continuousAt.continuousWithinAt
  exact hcont.comp_continuous (by fun_prop) fun t ↦ neg_nonpos.mpr (sq_nonneg t)

/-- Nonnegativity of $g(-t^2)$ along the imaginary axis $z = it$. -/
theorem saddleFunReal_neg_sq_nonneg (t : ℝ) : 0 ≤ saddleFunReal (-t ^ 2) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · exact (saddleFunReal_pos_of_neg (neg_neg_of_pos (sq_pos_of_ne_zero ht))).le

/-- Upper bound $g(-t^2) \le N_2$ along the deformed imaginary segment $t \in [-4, 4]$. -/
theorem saddleFunReal_neg_sq_le_saddleExtremum2 {t : ℝ} (ht : t ∈ Set.Icc (-4 : ℝ) 4) :
    saddleFunReal (-t ^ 2) ≤ saddleExtremum2 := by
  rw [saddleExtremum2_eq]
  have ht2 : -16 ≤ -t ^ 2 ∧ -t ^ 2 ≤ 0 :=
    ⟨by nlinarith only [ht.1, ht.2], neg_nonpos.mpr (sq_nonneg t)⟩
  rcases le_total (-t ^ 2) saddleRoot1 with hy1 | hy1
  · have h16 := strictAntiOn_saddleFunReal_Iic_root1.antitoneOn
      (Set.mem_Iic.mpr (by linarith [saddleRoot1_mem_coarse.1])) (Set.mem_Iic.mpr hy1) ht2.1
    have h4le := strictAntiOn_saddleFunReal_Ico_root2_pole.antitoneOn
      ⟨le_rfl, by linarith [saddleRoot2_mem_coarse.2]⟩
      ⟨saddleRoot2_mem_coarse.2.le, by norm_num⟩ saddleRoot2_mem_coarse.2.le
    linarith [show saddleFunReal (-16) < 5 / 1000 by norm_num [saddleFunReal],
      show (5 / 1000 : ℝ) < saddleFunReal (-4) by norm_num [saddleFunReal]]
  · rcases le_total (-t ^ 2) saddleRoot2 with hy2 | hy2
    · exact strictMonoOn_saddleFunReal_Icc_root1_root2.monotoneOn
        ⟨hy1, hy2⟩ ⟨saddleRoot1_lt_saddleRoot2.le, le_rfl⟩ hy2
    · exact strictAntiOn_saddleFunReal_Ico_root2_pole.antitoneOn
        ⟨le_rfl, by linarith [saddleRoot2_mem_coarse.2]⟩ ⟨hy2, by linarith [ht2.2]⟩ hy2

/-- Enclosure $\sqrt{-y_2} \in (2, 2.1)$ for the imaginary-axis saddle point $z = i\sqrt{-y_2}$. -/
theorem sqrt_neg_saddleRoot2_mem_Ioo : Real.sqrt (-saddleRoot2) ∈ Set.Ioo (2 : ℝ) 2.1 := by
  have hc21 : 0 < saddleCubic (-441 / 100) := by norm_num [saddleCubic]
  have hlo : -441 / 100 < saddleRoot2 := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, saddleCubic_saddleRoot2] at hc21; linarith
    · linarith [saddleCubic_neg_of_mem_Ioo_root2_root3 hlt
        (by linarith [saddleRoot3_mem_coarse.1])]
  exact ⟨(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.trans_lt
      (Real.sqrt_lt_sqrt (by norm_num) (by linarith [saddleRoot2_mem_coarse.2])),
    (Real.sqrt_lt_sqrt (by linarith [saddleRoot2_mem_coarse.2]) (by linarith)).trans_eq
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.1))⟩

@[simp, grind =]
theorem saddleFunReal_neg_sq_sqrt_neg_saddleRoot2 :
    saddleFunReal (-Real.sqrt (-saddleRoot2) ^ 2) = saddleExtremum2 := by
  rw [Real.sq_sqrt (by linarith [saddleRoot2_mem_coarse.2]), neg_neg, saddleExtremum2_eq]

private lemma norm_saddleFunComplex_horiz_aux {s b : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0)
    (hb : b ^ 2 = 16) :
    ‖saddleFunComplex (((s : ℂ) + (b : ℂ) * Complex.I) ^ 2)‖ ≤ 3 / 1000 := by
  set z : ℂ := (s : ℂ) + (b : ℂ) * Complex.I
  simp only [saddleFunComplex_def, norm_div, norm_mul, norm_pow]
  have hz2 : z ^ 2 = ((s ^ 2 - 16 : ℝ) : ℂ) + ((2 * s * b : ℝ) : ℂ) * Complex.I := by
    calc
      z ^ 2 = (s : ℂ) ^ 2 + (b : ℂ) ^ 2 * Complex.I ^ 2 + 2 * (s : ℂ) * (b : ℂ) * Complex.I := by
            dsimp [z]; ring
      _ = ((s ^ 2 - b ^ 2 : ℝ) : ℂ) + ((2 * s * b : ℝ) : ℂ) * Complex.I := by
            rw [Complex.I_sq]; push_cast; ring
      _ = ((s ^ 2 - 16 : ℝ) : ℂ) + ((2 * s * b : ℝ) : ℂ) * Complex.I := by rw [hb]
  have hnorm_z2 : ‖z‖ ^ 2 ≤ 17 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]; nlinarith only [hs.1, hs.2, hb]
  have hden_ge : (304 : ℝ) ≤ ‖z ^ 2 - 289‖ := by
    have hsub : z ^ 2 - 289 = ((s ^ 2 - 305 : ℝ) : ℂ) + ((2 * s * b : ℝ) : ℂ) * Complex.I := by
      rw [hz2]; push_cast; ring
    have hge : (304 : ℝ) ^ 2 ≤ ‖z ^ 2 - 289‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hsub, Complex.normSq_add_mul_I]
      nlinarith only [hs.1, hs.2, sq_nonneg s, hb]
    nlinarith only [hge, norm_nonneg (z ^ 2 - 289)]
  have hnum_le : ‖(z ^ 2) ^ 2 + 30 * z ^ 2 + 289‖ ^ 2 ≤ 4352 := by
    have hpoly : (z ^ 2) ^ 2 + 30 * z ^ 2 + 289 =
        (((s ^ 2 - 1) * (s ^ 2 - 65) : ℝ) : ℂ) +
          ((4 * b * s * (s ^ 2 - 1) : ℝ) : ℂ) * Complex.I := by
      calc
        (z ^ 2) ^ 2 + 30 * z ^ 2 + 289
            = (((s ^ 2 - 16) ^ 2 + 30 * (s ^ 2 - 16) + 289 : ℝ) : ℂ) +
                ((4 * s ^ 2 * b ^ 2 : ℝ) : ℂ) * Complex.I ^ 2 +
                ((4 * (s ^ 2 - 16) * s * b + 60 * s * b : ℝ) : ℂ) * Complex.I := by
              rw [hz2]; push_cast; ring
        _ = (((s ^ 2 - 1) * (s ^ 2 - 65) : ℝ) : ℂ) +
              ((4 * b * s * (s ^ 2 - 1) : ℝ) : ℂ) * Complex.I := by
              rw [Complex.I_sq, hb]; push_cast; ring
    rw [← Complex.normSq_eq_norm_sq, hpoly, Complex.normSq_add_mul_I]
    have hs2 : 0 ≤ s ^ 2 ∧ s ^ 2 ≤ 1 := ⟨sq_nonneg s, by nlinarith only [hs.1, hs.2]⟩
    have hfac : ((s ^ 2 - 1) * (s ^ 2 - 65)) ^ 2 + (4 * b * s * (s ^ 2 - 1)) ^ 2 =
        (1 - s ^ 2) ^ 2 * (s ^ 4 + 126 * s ^ 2 + 4225) := by
      calc
        ((s ^ 2 - 1) * (s ^ 2 - 65)) ^ 2 + (4 * b * s * (s ^ 2 - 1)) ^ 2
            = (1 - s ^ 2) ^ 2 * ((s ^ 2 - 65) ^ 2 + 16 * b ^ 2 * s ^ 2) := by ring
        _ = (1 - s ^ 2) ^ 2 * (s ^ 4 + 126 * s ^ 2 + 4225) := by rw [hb]; ring
    rw [hfac]
    nlinarith only [hs2.1, hs2.2, sq_nonneg (1 - s ^ 2),
      show (1 - s ^ 2) ^ 2 ≤ 1 by nlinarith only [hs2.1, hs2.2]]
  rw [div_le_iff₀ (by positivity)]
  calc
    ‖z‖ ^ 2 * ‖(z ^ 2) ^ 2 + 30 * z ^ 2 + 289‖ ^ 2 ≤ 17 * 4352 := by
      nlinarith only [hnorm_z2, hnum_le, sq_nonneg ‖z‖, sq_nonneg ‖(z ^ 2) ^ 2 + 30 * z ^ 2 + 289‖]
    _ ≤ 3 / 1000 * (304 : ℝ) ^ 3 := by norm_num
    _ ≤ 3 / 1000 * ‖z ^ 2 - 289‖ ^ 3 := by gcongr

/-- Modulus bound $|g((s + 4i)^2)| \le 3 / 1000$ along the upper horizontal segment
$s \in [-1, 0]$. -/
theorem norm_saddleFunComplex_horiz_le {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    ‖saddleFunComplex (((s : ℂ) + 4 * Complex.I) ^ 2)‖ ≤ 3 / 1000 :=
  norm_saddleFunComplex_horiz_aux hs (by norm_num)

/-- Modulus bound $|g((s - 4i)^2)| \le 3 / 1000$ along the lower horizontal segment
$s \in [-1, 0]$. -/
theorem norm_saddleFunComplex_horiz_sub_le {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    ‖saddleFunComplex (((s : ℂ) - 4 * Complex.I) ^ 2)‖ ≤ 3 / 1000 := by
  simpa [sub_eq_add_neg] using norm_saddleFunComplex_horiz_aux (b := -4) hs (by norm_num)

/-! ### Cauchy Circle Around $-17$ Through $-\sqrt{y_3}$ -/

/-- Radius $R = \sqrt{y_3} - 17$ of the Cauchy circle around $-17$ passing through $-\sqrt{y_3}$. -/
@[expose]
noncomputable def saddleCircleRadius : ℝ := Real.sqrt saddleRoot3 - 17

theorem saddleCircleRadius_def : saddleCircleRadius = Real.sqrt saddleRoot3 - 17 := rfl

/-- Point $z(\theta) = -17 - R e^{i\theta}$ on the Cauchy circle around $-17$. -/
@[expose]
noncomputable def saddleCirclePt (θ : ℝ) : ℂ :=
  -17 - (saddleCircleRadius : ℂ) * Complex.exp (θ * Complex.I)

theorem saddleCirclePt_def (θ : ℝ) :
    saddleCirclePt θ = -17 - (saddleCircleRadius : ℂ) * Complex.exp (θ * Complex.I) := rfl

private lemma sqrt_saddleRoot3_bounds :
    (27 : ℝ) < Real.sqrt saddleRoot3 ∧ Real.sqrt saddleRoot3 < 28 := by
  have h3 := saddleRoot3_mem_coarse
  exact ⟨(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 27)).symm.trans_lt
      (Real.sqrt_lt_sqrt (by norm_num) (by linarith [h3.1])),
    (Real.sqrt_lt_sqrt (by linarith [h3.1]) (by linarith [h3.2])).trans_eq
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 28))⟩

/-- Enclosure $10 < R < 11$ for the Cauchy circle radius $R = \sqrt{y_3} - 17$. -/
theorem saddleCircleRadius_bounds :
    (10 : ℝ) < saddleCircleRadius ∧ saddleCircleRadius < 11 := by
  have hs := sqrt_saddleRoot3_bounds
  rw [saddleCircleRadius_def]; exact ⟨by linarith, by linarith⟩

/-- Strict positivity of the Cauchy circle radius $R$. -/
theorem saddleCircleRadius_pos : 0 < saddleCircleRadius := by
  linarith [saddleCircleRadius_bounds.1]

@[simp, grind =]
theorem saddleCirclePt_zero : saddleCirclePt 0 = -(Real.sqrt saddleRoot3 : ℂ) := by
  simp [saddleCirclePt_def, saddleCircleRadius_def]; ring

/-- At $\theta = 0$, the squared Cauchy circle point equals $y_3$. -/
@[grind =]
theorem saddleCirclePt_zero_sq : saddleCirclePt 0 ^ 2 = (saddleRoot3 : ℂ) := by
  rw [saddleCirclePt_zero, neg_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (by linarith [saddleRoot3_mem_coarse.1])]

@[simp, grind =]
theorem norm_saddleCirclePt_add_seventeen (θ : ℝ) :
    ‖saddleCirclePt θ + 17‖ = saddleCircleRadius := by
  have h : saddleCirclePt θ + 17 = -(saddleCircleRadius : ℂ) * Complex.exp (θ * Complex.I) := by
    rw [saddleCirclePt_def]; ring
  rw [h, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg saddleCircleRadius_pos.le,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma circle_quad_pair_saddleCirclePt (δ θ : ℝ) (hδ : δ = -1 ∨ δ = 1) :
    ‖saddleCirclePt θ - (δ : ℂ) + 4 * Complex.I‖ *
      ‖saddleCirclePt θ - (δ : ℂ) - 4 * Complex.I‖ ≤
      (Real.sqrt saddleRoot3 + δ) ^ 2 + 16 -
        2 * (17 + δ) * saddleCircleRadius * (1 - Real.cos θ) := by
  set p := 17 + δ
  set R := saddleCircleRadius
  set c := Real.cos θ
  set s := Real.sin θ
  have hcs := Real.cos_sq_add_sin_sq θ
  have hc1 := Real.neg_one_le_cos θ
  have hR_b := saddleCircleRadius_bounds
  have hp1 : saddleCirclePt θ - (δ : ℂ) + 4 * Complex.I =
      ((-p - R * c : ℝ) : ℂ) + ((-R * s + 4 : ℝ) : ℂ) * Complex.I := by
    rw [saddleCirclePt_def, Complex.exp_ofReal_mul_I]; dsimp [p, R, c, s]; push_cast; ring
  have hp2 : saddleCirclePt θ - (δ : ℂ) - 4 * Complex.I =
      ((-p - R * c : ℝ) : ℂ) + ((-R * s - 4 : ℝ) : ℂ) * Complex.I := by
    rw [saddleCirclePt_def, Complex.exp_ofReal_mul_I]; dsimp [p, R, c, s]; push_cast; ring
  have hlin : R ^ 2 * 1 + (p ^ 2 + 16) + 2 * p * R * c =
      (Real.sqrt saddleRoot3 + δ) ^ 2 + 16 - 2 * p * R * (1 - c) := by
    dsimp [p, R]; rw [saddleCircleRadius_def]; ring
  have hrhs : 0 < (Real.sqrt saddleRoot3 + δ) ^ 2 + 16 - 2 * p * R * (1 - c) := by
    rcases hδ with rfl | rfl
    · dsimp [p] at hlin ⊢; nlinarith only [hlin, sq_nonneg (R - 16), hc1, hR_b.1]
    · dsimp [p] at hlin ⊢; nlinarith only [hlin, sq_nonneg (R - 18), hc1, hR_b.1]
  have hsq : (‖saddleCirclePt θ - (δ : ℂ) + 4 * Complex.I‖ *
      ‖saddleCirclePt θ - (δ : ℂ) - 4 * Complex.I‖) ^ 2 ≤
      ((Real.sqrt saddleRoot3 + δ) ^ 2 + 16 - 2 * p * R * (1 - c)) ^ 2 := by
    rw [hp1, hp2, mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add_mul_I, Complex.normSq_add_mul_I]
    have hid : ((-p - R * c) ^ 2 + (-R * s + 4) ^ 2) * ((-p - R * c) ^ 2 + (-R * s - 4) ^ 2) =
        (R ^ 2 * (c ^ 2 + s ^ 2) + (p ^ 2 + 16) + 2 * p * R * c) ^ 2 - 64 * R ^ 2 * s ^ 2 := by
      ring
    rw [hid, hcs, hlin]; nlinarith only [sq_nonneg (R * s)]
  nlinarith only [hsq, hrhs, norm_nonneg (saddleCirclePt θ - (δ : ℂ) + 4 * Complex.I),
    norm_nonneg (saddleCirclePt θ - (δ : ℂ) - 4 * Complex.I)]

/-- Master trigonometric upper bound $|g(z(\theta)^2)| \le N_3 (1 - \frac{2}{5}(1 - \cos\theta))$
valid for all real angles $\theta$. -/
theorem norm_saddleFunComplex_saddleCirclePt_le_one_sub_cos (θ : ℝ) :
    ‖saddleFunComplex (saddleCirclePt θ ^ 2)‖ ≤
      saddleExtremum3 * (1 - 2 / 5 * (1 - Real.cos θ)) := by
  let s₃ := Real.sqrt saddleRoot3
  let R := saddleCircleRadius
  let u := 1 - Real.cos θ
  have hs₃ : 27 < s₃ ∧ s₃ < 28 := sqrt_saddleRoot3_bounds
  have hR_b : 10 < R ∧ R < 11 := saddleCircleRadius_bounds
  have hR_pos : 0 < R := saddleCircleRadius_pos
  have hu : 0 ≤ u ∧ u ≤ 2 :=
    ⟨by dsimp [u]; linarith [Real.cos_le_one θ], by dsimp [u]; linarith [Real.neg_one_le_cos θ]⟩
  have hs₃_sq : s₃ ^ 2 = saddleRoot3 := Real.sq_sqrt (by linarith [saddleRoot3_mem_coarse.1])
  have hN3 : saddleExtremum3 =
      s₃ ^ 2 * (((s₃ - 1) ^ 2 + 16) * ((s₃ + 1) ^ 2 + 16)) ^ 2 / (R ^ 3 * (s₃ + 17) ^ 3) := by
    have hQ : saddleRoot3 ^ 2 + 30 * saddleRoot3 + 289 =
        ((s₃ - 1) ^ 2 + 16) * ((s₃ + 1) ^ 2 + 16) := by rw [← hs₃_sq]; ring
    have hD : (saddleRoot3 - 289) ^ 3 = R ^ 3 * (s₃ + 17) ^ 3 := by
      rw [← hs₃_sq]; dsimp [R]; rw [saddleCircleRadius_def]; ring
    rw [saddleExtremum3_eq, saddleFunReal_def, hQ, hD]; congr 2; exact hs₃_sq.symm
  have hcs := Real.cos_sq_add_sin_sq θ
  have hz : saddleCirclePt θ =
      ((-17 - R * Real.cos θ : ℝ) : ℂ) + ((-R * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [saddleCirclePt_def, Complex.exp_ofReal_mul_I]; dsimp [R]; push_cast; ring
  have hnz2 : ‖saddleCirclePt θ‖ ^ 2 = s₃ ^ 2 - 34 * R * u := by
    rw [← Complex.normSq_eq_norm_sq, hz, Complex.normSq_add_mul_I]
    calc
      (-17 - R * Real.cos θ) ^ 2 + (-R * Real.sin θ) ^ 2
          = 289 + 34 * R * Real.cos θ + R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = s₃ ^ 2 - 34 * R * u := by rw [hcs]; dsimp [R, s₃, u]; rw [saddleCircleRadius_def]; ring
  have hnz17 : ‖saddleCirclePt θ - 17‖ ^ 2 = (s₃ + 17) ^ 2 - 68 * R * u := by
    have hz17 : saddleCirclePt θ - 17 =
        ((-34 - R * Real.cos θ : ℝ) : ℂ) + ((-R * Real.sin θ : ℝ) : ℂ) * Complex.I := by
      rw [hz]; push_cast; ring
    rw [← Complex.normSq_eq_norm_sq, hz17, Complex.normSq_add_mul_I]
    calc
      (-34 - R * Real.cos θ) ^ 2 + (-R * Real.sin θ) ^ 2
          = 1156 + 68 * R * Real.cos θ + R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = (s₃ + 17) ^ 2 - 68 * R * u := by
            rw [hcs]; dsimp [R, s₃, u]; rw [saddleCircleRadius_def]; ring
  have hB1 : ‖saddleCirclePt θ + 1 + 4 * Complex.I‖ * ‖saddleCirclePt θ + 1 - 4 * Complex.I‖ ≤
      (s₃ - 1) ^ 2 + 16 - 32 * R * u := by
    have h := circle_quad_pair_saddleCirclePt (-1) θ (Or.inl rfl)
    dsimp [s₃, R, u]; push_cast at h; ring_nf at h ⊢; exact h
  have hB2 : ‖saddleCirclePt θ - 1 + 4 * Complex.I‖ * ‖saddleCirclePt θ - 1 - 4 * Complex.I‖ ≤
      (s₃ + 1) ^ 2 + 16 - 36 * R * u := by
    have h := circle_quad_pair_saddleCirclePt 1 θ (Or.inr rfl)
    dsimp [s₃, R, u]; push_cast at h; ring_nf at h ⊢; exact h
  set nz17 := ‖saddleCirclePt θ - 17‖
  have hnz17_pos : 0 < nz17 := by
    have hpos : 0 < (s₃ + 17) ^ 2 - 68 * R * u := by
      have hid : (s₃ + 17) ^ 2 - 68 * R * 2 = (51 - s₃) ^ 2 := by
        dsimp [R, s₃]; rw [saddleCircleRadius_def]; ring
      nlinarith only [hid, hR_b.1, hu.2, hs₃.2]
    nlinarith only [hpos, hnz17, norm_nonneg (saddleCirclePt θ - 17)]
  have hcancel : ((s₃ - 1) ^ 2 + 16 - 32 * R * u) ^ 2 * (s₃ + 17) ^ 3 ≤
      ((s₃ - 1) ^ 2 + 16) ^ 2 * nz17 ^ 3 := by
    have hslope : 68 * ((s₃ - 1) ^ 2 + 16) ≤ 32 * (s₃ + 17) ^ 2 := by
      nlinarith only [hs₃.1, hs₃.2, show 32 * (s₃ + 17) ^ 2 - 68 * ((s₃ - 1) ^ 2 + 16) =
        36 * (s₃ - 27) * (28 - s₃) + 756 * (28 - s₃) + 14140 by ring]
    have hstep1 : ((s₃ - 1) ^ 2 + 16 - 32 * R * u) * (s₃ + 17) ^ 2 ≤
        ((s₃ - 1) ^ 2 + 16) * nz17 ^ 2 := by
      rw [hnz17]; nlinarith only [hslope, mul_nonneg hR_pos.le hu.1]
    have hB1_nn : 0 ≤ (s₃ - 1) ^ 2 + 16 - 32 * R * u := le_trans (by positivity) hB1
    have hsq1 := mul_le_mul hstep1 hstep1 (by positivity) (by positivity)
    have hstep2 := mul_le_mul hstep1
      (show (s₃ - 1) ^ 2 + 16 - 32 * R * u ≤ (s₃ - 1) ^ 2 + 16 by nlinarith only [hR_b.1, hu.1])
      hB1_nn (by positivity)
    have hsq_all : (((s₃ - 1) ^ 2 + 16 - 32 * R * u) ^ 2 * (s₃ + 17) ^ 3) ^ 2 ≤
        (((s₃ - 1) ^ 2 + 16) ^ 2 * nz17 ^ 3) ^ 2 := by
      linarith [mul_le_mul hsq1 hstep2 (by positivity) (by positivity),
        show (((s₃ - 1) ^ 2 + 16 - 32 * R * u) ^ 2 * (s₃ + 17) ^ 3) ^ 2 =
          (((s₃ - 1) ^ 2 + 16 - 32 * R * u) * (s₃ + 17) ^ 2 *
            (((s₃ - 1) ^ 2 + 16 - 32 * R * u) * (s₃ + 17) ^ 2)) *
          (((s₃ - 1) ^ 2 + 16 - 32 * R * u) * (s₃ + 17) ^ 2 *
            ((s₃ - 1) ^ 2 + 16 - 32 * R * u)) by ring,
        show (((s₃ - 1) ^ 2 + 16) ^ 2 * nz17 ^ 3) ^ 2 =
          (((s₃ - 1) ^ 2 + 16) * nz17 ^ 2 * (((s₃ - 1) ^ 2 + 16) * nz17 ^ 2)) *
          (((s₃ - 1) ^ 2 + 16) * nz17 ^ 2 * ((s₃ - 1) ^ 2 + 16)) by ring]
    nlinarith only [hsq_all, show 0 ≤ ((s₃ - 1) ^ 2 + 16) ^ 2 * nz17 ^ 3 by positivity,
      mul_nonneg (sq_nonneg ((s₃ - 1) ^ 2 + 16 - 32 * R * u))
        (pow_nonneg (by linarith [hs₃.1] : 0 ≤ s₃ + 17) 3)]
  have hB2_le : ((s₃ + 1) ^ 2 + 16 - 36 * R * u) ^ 2 ≤ ((s₃ + 1) ^ 2 + 16) ^ 2 :=
    pow_le_pow_left₀ (le_trans (by positivity) hB2) (by nlinarith only [hR_b.1, hu.1]) 2
  have hA_le : ‖saddleCirclePt θ‖ ^ 2 ≤ s₃ ^ 2 * (1 - 2 / 5 * u) := by
    rw [hnz2]
    have hs2R : 2 / 5 * s₃ ^ 2 ≤ 34 * R := by nlinarith only [hs₃.1, hs₃.2, hR_b.1]
    nlinarith only [hs2R, hu.1]
  have hnum_prod : (‖saddleCirclePt θ + 1 + 4 * Complex.I‖ *
      ‖saddleCirclePt θ + 1 - 4 * Complex.I‖ * ‖saddleCirclePt θ - 1 + 4 * Complex.I‖ *
      ‖saddleCirclePt θ - 1 - 4 * Complex.I‖) ^ 2 ≤
      ((s₃ - 1) ^ 2 + 16 - 32 * R * u) ^ 2 * ((s₃ + 1) ^ 2 + 16 - 36 * R * u) ^ 2 := by
    have hp := pow_le_pow_left₀ (by positivity)
      (mul_le_mul hB1 hB2 (by positivity) (le_trans (by positivity) hB1)) 2
    linarith [hp, show (‖saddleCirclePt θ + 1 + 4 * Complex.I‖ *
        ‖saddleCirclePt θ + 1 - 4 * Complex.I‖ * ‖saddleCirclePt θ - 1 + 4 * Complex.I‖ *
        ‖saddleCirclePt θ - 1 - 4 * Complex.I‖) ^ 2 =
      ((‖saddleCirclePt θ + 1 + 4 * Complex.I‖ * ‖saddleCirclePt θ + 1 - 4 * Complex.I‖) *
        (‖saddleCirclePt θ - 1 + 4 * Complex.I‖ * ‖saddleCirclePt θ - 1 - 4 * Complex.I‖)) ^ 2 by
      ring,
      show (((s₃ - 1) ^ 2 + 16 - 32 * R * u) * ((s₃ + 1) ^ 2 + 16 - 36 * R * u)) ^ 2 =
        ((s₃ - 1) ^ 2 + 16 - 32 * R * u) ^ 2 * ((s₃ + 1) ^ 2 + 16 - 36 * R * u) ^ 2 by ring]
  simp only [saddleFunComplex_sq, norm_div, norm_mul, norm_pow, norm_saddleCirclePt_add_seventeen]
  change ‖saddleCirclePt θ‖ ^ 2 * _ / (R ^ 3 * nz17 ^ 3) ≤ saddleExtremum3 * (1 - 2 / 5 * u)
  have hden1 : 0 < R ^ 3 * nz17 ^ 3 := mul_pos (pow_pos hR_pos 3) (pow_pos hnz17_pos 3)
  have hden2 : 0 < R ^ 3 * (s₃ + 17) ^ 3 :=
    mul_pos (pow_pos hR_pos 3) (pow_pos (by linarith [hs₃.1]) 3)
  rw [hN3, div_mul_eq_mul_div, div_le_div_iff₀ hden1 hden2]
  have hA_nn : 0 ≤ s₃ ^ 2 * (1 - 2 / 5 * u) := le_trans (sq_nonneg _) hA_le
  calc
    ‖saddleCirclePt θ‖ ^ 2 * _ * (R ^ 3 * (s₃ + 17) ^ 3)
        ≤ s₃ ^ 2 * (1 - 2 / 5 * u) *
            (((s₃ - 1) ^ 2 + 16 - 32 * R * u) ^ 2 * ((s₃ + 1) ^ 2 + 16) ^ 2) *
            (R ^ 3 * (s₃ + 17) ^ 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hA_le
            (hnum_prod.trans (mul_le_mul_of_nonneg_left hB2_le (sq_nonneg _)))
            (sq_nonneg _) hA_nn) hden2.le
    _ = s₃ ^ 2 * (1 - 2 / 5 * u) * ((s₃ + 1) ^ 2 + 16) ^ 2 * R ^ 3 *
          (((s₃ - 1) ^ 2 + 16 - 32 * R * u) ^ 2 * (s₃ + 17) ^ 3) := by ring
    _ ≤ s₃ ^ 2 * (1 - 2 / 5 * u) * ((s₃ + 1) ^ 2 + 16) ^ 2 * R ^ 3 *
          (((s₃ - 1) ^ 2 + 16) ^ 2 * nz17 ^ 3) :=
          mul_le_mul_of_nonneg_left hcancel
            (mul_nonneg (mul_nonneg hA_nn (sq_nonneg _)) (pow_nonneg hR_pos.le 3))
    _ = s₃ ^ 2 * (((s₃ - 1) ^ 2 + 16) * ((s₃ + 1) ^ 2 + 16)) ^ 2 *
          (1 - 2 / 5 * u) * (R ^ 3 * nz17 ^ 3) := by ring

/-- Global maximum $|g(z(\theta)^2)| \le N_3$ along the Cauchy circle around $-17$. -/
theorem norm_saddleFunComplex_saddleCirclePt_le (θ : ℝ) :
    ‖saddleFunComplex (saddleCirclePt θ ^ 2)‖ ≤ saddleExtremum3 :=
  (norm_saddleFunComplex_saddleCirclePt_le_one_sub_cos θ).trans
    (by nlinarith only [Real.cos_le_one θ, saddleExtremum3_pos])

private lemma norm_saddleFunComplex_saddleCirclePt_le_quad_pi {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    ‖saddleFunComplex (saddleCirclePt θ ^ 2)‖ ≤ saddleExtremum3 * (1 - 1 / 20 * θ ^ 2) := by
  refine (norm_saddleFunComplex_saddleCirclePt_le_one_sub_cos θ).trans ?_
  have hpi : Real.pi ^ 2 < 16 := by nlinarith only [Real.pi_pos, Real.pi_lt_four]
  have hdiv : 1 / 8 * θ ^ 2 ≤ 2 / Real.pi ^ 2 * θ ^ 2 :=
    mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ (by norm_num) (sq_pos_of_pos Real.pi_pos)).mpr (by linarith)) (sq_nonneg θ)
  nlinarith only [Real.cos_le_one_sub_mul_cos_sq hθ, hdiv, saddleExtremum3_pos]

/-- Quantitative quadratic decay $|g(z(\theta)^2)| \le N_3 (1 - \frac{1}{20}\theta^2)$ for
$|\theta| \le 1/2$. -/
theorem norm_saddleFunComplex_saddleCirclePt_le_quad {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    ‖saddleFunComplex (saddleCirclePt θ ^ 2)‖ ≤ saddleExtremum3 * (1 - 1 / 20 * θ ^ 2) :=
  norm_saddleFunComplex_saddleCirclePt_le_quad_pi (hθ.trans (by linarith [Real.two_le_pi]))

/-- Uniform modulus decay $|g(z(\theta)^2)| \le \frac{99}{100} N_3$ away from $\theta = 0$ on
$[-\pi, \pi]$. -/
theorem norm_saddleFunComplex_saddleCirclePt_le_away {θ : ℝ}
    (h1 : 1 / 2 ≤ |θ|) (h2 : |θ| ≤ Real.pi) :
    ‖saddleFunComplex (saddleCirclePt θ ^ 2)‖ ≤ 99 / 100 * saddleExtremum3 := by
  have hsq : (1 / 4 : ℝ) ≤ θ ^ 2 := by nlinarith only [h1, abs_nonneg θ, sq_abs θ]
  nlinarith only [norm_saddleFunComplex_saddleCirclePt_le_quad_pi h2, hsq, saddleExtremum3_pos]

/-- Positive quadratic curvature coefficient $\alpha > 0$ in
$g(z(\theta)^2) / N_3 = 1 - \alpha \theta^2 + O(|\theta|^3)$ around $\theta = 0$. -/
@[expose]
noncomputable def saddleCircleDecay : ℝ :=
  2 * saddleCircleRadius ^ 2 * (6 * saddleRoot3 ^ 2 - 2890 * saddleRoot3 - 26588) /
    ((saddleRoot3 ^ 2 + 30 * saddleRoot3 + 289) * (saddleRoot3 - 289))

theorem saddleCircleDecay_def :
    saddleCircleDecay =
      2 * saddleCircleRadius ^ 2 * (6 * saddleRoot3 ^ 2 - 2890 * saddleRoot3 - 26588) /
        ((saddleRoot3 ^ 2 + 30 * saddleRoot3 + 289) * (saddleRoot3 - 289)) := rfl

/-- Strict positivity of the Cauchy-circle quadratic decay coefficient `saddleCircleDecay`. -/
theorem saddleCircleDecay_pos : 0 < saddleCircleDecay := by
  rw [saddleCircleDecay_def]
  have hy3 := saddleRoot3_mem_coarse
  have hR := saddleCircleRadius_pos
  have hdc : 0 < 6 * saddleRoot3 ^ 2 - 2890 * saddleRoot3 - 26588 := by nlinarith only [hy3.1]
  have hQ := quad_factor_pos saddleRoot3
  have hD : 0 < saddleRoot3 - 289 := by linarith [hy3.1]
  positivity

private lemma circle_taylor_scalars {y₃ Q₃ D₃ R α κ : ℝ}
    (hy₃ : 740 < y₃ ∧ y₃ < 741) (hR : 10 < R ∧ R < 11)
    (hQ₃ : Q₃ = y₃ ^ 2 + 30 * y₃ + 289) (hD₃ : D₃ = y₃ - 289)
    (hcub : 2 * y₃ ^ 3 - 1445 * y₃ ^ 2 - 26588 * y₃ - 83521 = 0)
    (hα : α = 2 * R ^ 2 * (6 * y₃ ^ 2 - 2890 * y₃ - 26588) / (Q₃ * D₃))
    (hκ : κ = (6 * y₃ ^ 2 - 2890 * y₃ - 26588) / (2 * y₃ * Q₃ * D₃)) :
    (0 < α ∧ α ≤ 2) ∧ (0 < κ ∧ κ ≤ 1 / 100000) ∧
      1 / y₃ + 2 * (2 * y₃ + 30) / Q₃ - 3 / D₃ = 0 ∧
      2 / Q₃ + 2 * (2 * y₃ + 30) / (y₃ * Q₃) + (2 * y₃ + 30) ^ 2 / Q₃ ^ 2 - 3 / D₃ ^ 2 = κ ∧
      α = 4 * y₃ * R ^ 2 * κ := by
  have hy0 : 0 < y₃ := by linarith
  have hQ_b : 570000 < Q₃ := by rw [hQ₃]; nlinarith only [hy₃.1]
  have hD_b : 451 < D₃ := by rw [hD₃]; linarith only [hy₃.1]
  have hQ0 : 0 < Q₃ := by linarith
  have hD0 : 0 < D₃ := by linarith
  have hdc_pos : 0 < 6 * y₃ ^ 2 - 2890 * y₃ - 26588 := by nlinarith only [hy₃.1]
  have hdc_lt : 6 * y₃ ^ 2 - 2890 * y₃ - 26588 < 1130000 := by nlinarith only [hy₃.1, hy₃.2]
  have hR0 : 0 < R := by linarith [hR.1]
  have hy_ne : y₃ ≠ 0 := hy0.ne'
  have hQ_ne : Q₃ ≠ 0 := hQ0.ne'
  have hD_ne : D₃ ≠ 0 := hD0.ne'
  refine ⟨⟨by rw [hα]; positivity, ?_⟩, ⟨by rw [hκ]; positivity, ?_⟩, ?_, ?_,
    by rw [hα, hκ]; field_simp; ring⟩
  · rw [hα, div_le_iff₀ (mul_pos hQ0 hD0)]
    have hR2 : R ^ 2 < 121 := by nlinarith only [hR.1, hR.2]
    nlinarith only [hR2, hdc_pos, hdc_lt, hQ_b, hD_b]
  · rw [hκ, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hQD : 570000 * 451 < Q₃ * D₃ := by nlinarith only [hQ_b, hD_b]
    nlinarith only [hdc_lt, hy₃.1, hQD]
  · rw [div_add_div _ _ hy_ne hQ_ne, div_sub_div _ _ (mul_ne_zero hy_ne hQ_ne) hD_ne,
      div_eq_zero_iff]
    left
    calc
      (1 * Q₃ + y₃ * (2 * (2 * y₃ + 30))) * D₃ - y₃ * Q₃ * 3
          = 2 * y₃ ^ 3 - 1445 * y₃ ^ 2 - 26588 * y₃ - 83521 := by rw [hQ₃, hD₃]; ring
      _ = 0 := hcub
  · rw [hκ]; field_simp
    have hid : 2 * (2 * y₃ * Q₃ * D₃ ^ 2 + 2 * (2 * y₃ + 30) * Q₃ * D₃ ^ 2 +
        (2 * y₃ + 30) ^ 2 * y₃ * D₃ ^ 2 - 3 * y₃ * Q₃ ^ 2) -
        Q₃ * D₃ * (6 * y₃ ^ 2 - 2890 * y₃ - 26588) =
        2 * (2 * y₃ ^ 2 - 244 * y₃ - 4046) *
          (2 * y₃ ^ 3 - 1445 * y₃ ^ 2 - 26588 * y₃ - 83521) := by rw [hQ₃, hD₃]; ring
    rw [hcub, mul_zero] at hid; linarith only [hid]

private lemma norm_sum_five_sub_le (x₁ x₂ x₃ x₄ x₅ : ℂ) :
    ‖x₁ + x₂ + x₃ + x₄ - x₅‖ ≤ ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖ := by
  linarith only [norm_sub_le (x₁ + x₂ + x₃ + x₄) x₅, norm_add_le (x₁ + x₂ + x₃) x₄,
    norm_add_le (x₁ + x₂) x₃, norm_add_le x₁ x₂]

private lemma norm_sum_three_le (x₁ x₂ x₃ : ℂ) :
    ‖x₁ + x₂ + x₃‖ ≤ ‖x₁‖ + ‖x₂‖ + ‖x₃‖ := by
  linarith only [norm_add_le (x₁ + x₂) x₃, norm_add_le x₁ x₂]

private lemma circle_cubic_tail_bound {a b₁ b₂ c : ℂ} {α θ : ℝ}
    (hθ : |θ| ≤ 1 / 4) (hα : 0 < α ∧ α ≤ 2)
    (ha_le : ‖a‖ ≤ 2 * |θ|) (hb₁_le : ‖b₁‖ ≤ 4 * |θ|) (hb₂_le : ‖b₂‖ ≤ 4 * |θ| ^ 2)
    (hc_le : ‖c‖ ≤ 4 * |θ|) (h1c_ge : (1 / 5 : ℝ) ≤ ‖(1 : ℂ) + c‖)
    (hp1 : a + 2 * b₁ - 3 * c = 0)
    (hp2_le : ‖2 * b₂ + 2 * a * b₁ + b₁ ^ 2 - 3 * c ^ 2 + (α : ℂ) * (θ : ℂ) ^ 2‖ ≤
      23 * |θ| ^ 3) :
    ‖(1 + a) * (1 + (b₁ + b₂)) ^ 2 / (1 + c) ^ 3 - (1 - (α : ℂ) * (θ : ℂ) ^ 2)‖ ≤
      40000 * |θ| ^ 3 := by
  have h1c_ne : (1 : ℂ) + c ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h1c_ge; norm_num at h1c_ge
  have hθ2 : |θ| ^ 2 ≤ 1 / 4 * |θ| := by nlinarith only [hθ, abs_nonneg θ]
  have hb_le : ‖b₁ + b₂‖ ≤ 5 * |θ| :=
    (norm_add_le _ _).trans (by linarith only [hb₁_le, hb₂_le, hθ2])
  have hp3_le : ‖2 * a * b₂ + 2 * b₁ * b₂ + b₂ ^ 2 + a * (b₁ + b₂) ^ 2 - c ^ 3‖ ≤
      178 * |θ| ^ 3 := by
    refine (norm_sum_five_sub_le _ _ _ _ _).trans ?_
    simp only [norm_mul, norm_pow, Complex.norm_ofNat]
    calc
      2 * ‖a‖ * ‖b₂‖ + 2 * ‖b₁‖ * ‖b₂‖ + ‖b₂‖ ^ 2 + ‖a‖ * ‖b₁ + b₂‖ ^ 2 + ‖c‖ ^ 3
          ≤ 2 * (2 * |θ|) * (4 * |θ| ^ 2) + 2 * (4 * |θ|) * (4 * |θ| ^ 2) + (4 * |θ| ^ 2) ^ 2 +
              2 * |θ| * (5 * |θ|) ^ 2 + (4 * |θ|) ^ 3 := by gcongr
      _ = 162 * |θ| ^ 3 + 16 * |θ| * |θ| ^ 3 := by ring
      _ ≤ 178 * |θ| ^ 3 := by nlinarith only [hθ, pow_nonneg (abs_nonneg θ) 3]
  have hp4_le : ‖(α : ℂ) * (θ : ℂ) ^ 2 * (3 * c + 3 * c ^ 2 + c ^ 3)‖ ≤ 56 * |θ| ^ 3 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.1.le, norm_pow,
      Complex.norm_real, Real.norm_eq_abs]
    have hsum : ‖3 * c + 3 * c ^ 2 + c ^ 3‖ ≤ 28 * |θ| := by
      refine (norm_sum_three_le _ _ _).trans ?_
      simp only [norm_mul, norm_pow, Complex.norm_ofNat]
      calc
        3 * ‖c‖ + 3 * ‖c‖ ^ 2 + ‖c‖ ^ 3
            ≤ 3 * (4 * |θ|) + 3 * (4 * |θ|) ^ 2 + (4 * |θ|) ^ 3 := by gcongr
        _ = 12 * |θ| + 48 * |θ| ^ 2 + 64 * |θ| * |θ| ^ 2 := by ring
        _ ≤ 28 * |θ| := by nlinarith only [hθ, hθ2, sq_nonneg |θ|]
    calc
      α * |θ| ^ 2 * ‖3 * c + 3 * c ^ 2 + c ^ 3‖ ≤ 2 * |θ| ^ 2 * (28 * |θ|) := by
            have := hα.2; gcongr
      _ = 56 * |θ| ^ 3 := by ring
  have hsub_eq :
      (1 + a) * (1 + (b₁ + b₂)) ^ 2 / (1 + c) ^ 3 - (1 - (α : ℂ) * (θ : ℂ) ^ 2) =
        ((a + 2 * b₁ - 3 * c) +
          (2 * b₂ + 2 * a * b₁ + b₁ ^ 2 - 3 * c ^ 2 + (α : ℂ) * (θ : ℂ) ^ 2) +
          (2 * a * b₂ + 2 * b₁ * b₂ + b₂ ^ 2 + a * (b₁ + b₂) ^ 2 - c ^ 3) +
          (α : ℂ) * (θ : ℂ) ^ 2 * (3 * c + 3 * c ^ 2 + c ^ 3)) / (1 + c) ^ 3 := by
    rw [div_sub' (pow_ne_zero 3 h1c_ne)]; congr 1; ring
  rw [hsub_eq, hp1, zero_add, norm_div, norm_pow, div_le_iff₀ (pow_pos (by linarith) 3)]
  have hden_ge : (1 / 125 : ℝ) ≤ ‖(1 : ℂ) + c‖ ^ 3 :=
    (by norm_num : (1 / 125 : ℝ) = (1 / 5) ^ 3).trans_le (pow_le_pow_left₀ (by norm_num) h1c_ge 3)
  refine (norm_sum_three_le _ _ _).trans ?_
  calc
    ‖2 * b₂ + 2 * a * b₁ + b₁ ^ 2 - 3 * c ^ 2 + (α : ℂ) * (θ : ℂ) ^ 2‖ +
        ‖2 * a * b₂ + 2 * b₁ * b₂ + b₂ ^ 2 + a * (b₁ + b₂) ^ 2 - c ^ 3‖ +
        ‖(α : ℂ) * (θ : ℂ) ^ 2 * (3 * c + 3 * c ^ 2 + c ^ 3)‖
        ≤ 40000 * |θ| ^ 3 * (1 / 125) := by
          linarith [hp2_le, hp3_le, hp4_le, pow_nonneg (abs_nonneg θ) 3]
    _ ≤ 40000 * |θ| ^ 3 * ‖(1 : ℂ) + c‖ ^ 3 := mul_le_mul_of_nonneg_left hden_ge (by positivity)

/-- Local complex Taylor expansion $g(z(\theta)^2) / N_3 = 1 - \alpha \theta^2 + O(|\theta|^3)$
for $|\theta| \le 1/4$, with real positive curvature $\alpha = \mathrm{saddleCircleDecay}$. -/
theorem exists_norm_saddleFunComplex_saddleCirclePt_div_sub_le :
    ∃ C > 0, ∀ θ : ℝ, |θ| ≤ 1 / 4 →
      ‖saddleFunComplex (saddleCirclePt θ ^ 2) / (saddleExtremum3 : ℂ) -
        (1 - (saddleCircleDecay : ℂ) * (θ : ℂ) ^ 2)‖ ≤ C * |θ| ^ 3 := by
  refine ⟨40000, by norm_num, fun θ hθ ↦ ?_⟩
  let s₃ := Real.sqrt saddleRoot3
  let R := saddleCircleRadius
  let Q₃ := saddleRoot3 ^ 2 + 30 * saddleRoot3 + 289
  let D₃ := saddleRoot3 - 289
  let α := saddleCircleDecay
  let κ := (6 * saddleRoot3 ^ 2 - 2890 * saddleRoot3 - 26588) / (2 * saddleRoot3 * Q₃ * D₃)
  have hy₃ := saddleRoot3_mem_coarse
  have hs₃ : 27 < s₃ ∧ s₃ < 28 := sqrt_saddleRoot3_bounds
  have hR : 10 < R ∧ R < 11 := saddleCircleRadius_bounds
  have hs₃_sq : s₃ ^ 2 = saddleRoot3 := Real.sq_sqrt (by linarith [hy₃.1])
  have hy0 : 0 < saddleRoot3 := by linarith only [hy₃.1]
  have hQ_gt : 570000 < Q₃ := by dsimp [Q₃]; nlinarith only [hy₃.1]
  have hD_gt : 451 < D₃ := by dsimp [D₃]; linarith only [hy₃.1]
  have hQ0 : 0 < Q₃ := by linarith only [hQ_gt]
  have hD0 : 0 < D₃ := by linarith only [hD_gt]
  obtain ⟨hα, hκ, hlin, hquad, hα_eq⟩ :=
    circle_taylor_scalars (α := α) (κ := κ) hy₃ hR rfl rfl
      (by simpa [saddleCubic_def] using saddleCubic_saddleRoot3) saddleCircleDecay_def rfl
  let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I) - 1
  let r : ℂ := w - (θ : ℂ) * Complex.I
  let d : ℂ := 2 * (s₃ : ℂ) * (R : ℂ) * w + (R : ℂ) ^ 2 * w ^ 2
  have hiθ_le : ‖(θ : ℂ) * Complex.I‖ ≤ 1 := by simp; linarith only [hθ]
  have hw_le : ‖w‖ ≤ 2 * |θ| := by simpa [w] using Complex.norm_exp_sub_one_le hiθ_le
  have hr_le : ‖r‖ ≤ |θ| ^ 2 := by simpa [r, w] using Complex.norm_exp_sub_one_sub_id_le hiθ_le
  have hsR : s₃ * R ≤ 308 := by nlinarith only [hs₃.1, hs₃.2, hR.1, hR.2]
  have hR2 : R ^ 2 ≤ 121 := by nlinarith only [hR.1, hR.2]
  have hθ2 : |θ| ^ 2 ≤ 1 / 4 * |θ| := by nlinarith only [hθ, abs_nonneg θ]
  have hw2 : ‖w‖ ^ 2 ≤ 4 * |θ| ^ 2 := by nlinarith only [hw_le, norm_nonneg w, abs_nonneg θ]
  have hpt_sq : saddleCirclePt θ ^ 2 = (saddleRoot3 : ℂ) + d := by
    have hpt : saddleCirclePt θ = -(s₃ : ℂ) - (R : ℂ) * w := by
      rw [saddleCirclePt_def]; dsimp [s₃, R, w]; rw [saddleCircleRadius_def]; push_cast; ring
    calc
      saddleCirclePt θ ^ 2 = ((s₃ ^ 2 : ℝ) : ℂ) + d := by rw [hpt]; dsimp [d]; push_cast; ring
      _ = (saddleRoot3 : ℂ) + d := by rw [hs₃_sq]
  have hd_w1 : ‖2 * (s₃ : ℂ) * (R : ℂ) * w‖ ≤ 1232 * |θ| := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hs₃.1] : 0 ≤ s₃),
      Real.norm_of_nonneg (by linarith [hR.1] : 0 ≤ R)]
    nlinarith only [hsR, hw_le, norm_nonneg w, abs_nonneg θ]
  have hd_w2 : ‖(R : ℂ) ^ 2 * w ^ 2‖ ≤ 484 * |θ| ^ 2 := by
    simp only [norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hR.1] : 0 ≤ R)]
    nlinarith only [hR2, hw2, sq_nonneg ‖w‖, sq_nonneg |θ|]
  have hd_le : ‖d‖ ≤ 1400 * |θ| :=
    (norm_add_le _ _).trans (by linarith only [hd_w1, hd_w2, hθ2, abs_nonneg θ])
  let a : ℂ := d / (saddleRoot3 : ℂ)
  let b₁ : ℂ := ((2 * saddleRoot3 + 30 : ℝ) : ℂ) * d / (Q₃ : ℂ)
  let b₂ : ℂ := d ^ 2 / (Q₃ : ℂ)
  let c : ℂ := d / (D₃ : ℂ)
  have ha_le : ‖a‖ ≤ 2 * |θ| := by
    simp only [a, norm_div, Complex.norm_real, Real.norm_of_nonneg hy0.le]
    rw [div_le_iff₀ hy0]; nlinarith only [hd_le, hy₃.1, abs_nonneg θ]
  have hb₁_le : ‖b₁‖ ≤ 4 * |θ| := by
    simp only [b₁, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hy₃.1] : 0 ≤ 2 * saddleRoot3 + 30),
      Real.norm_of_nonneg hQ0.le]
    rw [div_le_iff₀ hQ0]; nlinarith only [hd_le, hy₃.2, hQ_gt, norm_nonneg d, abs_nonneg θ]
  have hb₂_le : ‖b₂‖ ≤ 4 * |θ| ^ 2 := by
    simp only [b₂, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hQ0.le]
    rw [div_le_iff₀ hQ0]
    have hd2 : ‖d‖ ^ 2 ≤ 1960000 * |θ| ^ 2 := by nlinarith only [hd_le, norm_nonneg d, abs_nonneg θ]
    nlinarith only [hd2, hQ_gt, sq_nonneg |θ|]
  have hc_le : ‖c‖ ≤ 4 * |θ| := by
    simp only [c, norm_div, Complex.norm_real, Real.norm_of_nonneg hD0.le]
    rw [div_le_iff₀ hD0]; nlinarith only [hd_le, hD_gt, abs_nonneg θ]
  have hc_lt : ‖c‖ ≤ 4 / 5 := by
    simp only [c, norm_div, Complex.norm_real, Real.norm_of_nonneg hD0.le]
    rw [div_le_iff₀ hD0]; nlinarith only [hd_le, hθ, hD_gt]
  have h1c_ge : (1 / 5 : ℝ) ≤ ‖(1 : ℂ) + c‖ := by
    simpa using (show (1 / 5 : ℝ) ≤ ‖(1 : ℂ)‖ - ‖-c‖ by simp; linarith only [hc_lt]).trans
      (norm_sub_norm_le (1 : ℂ) (-c))
  have h1c_ne : (1 : ℂ) + c ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h1c_ge; norm_num at h1c_ge
  have hratio : saddleFunComplex (saddleCirclePt θ ^ 2) / (saddleExtremum3 : ℂ) =
      (1 + a) * (1 + (b₁ + b₂)) ^ 2 / (1 + c) ^ 3 := by
    rw [hpt_sq, saddleExtremum3_eq, saddleFunComplex_def, saddleFunReal_def]
    have hyc : (saddleRoot3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
    have hqc : (Q₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ0.ne'
    have hdc : (D₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD0.ne'
    have hQeq : (saddleRoot3 : ℂ) ^ 2 + 30 * (saddleRoot3 : ℂ) + 289 = (Q₃ : ℂ) := by
      dsimp [Q₃]; push_cast; ring
    have hDeq : (saddleRoot3 : ℂ) - 289 = (D₃ : ℂ) := by dsimp [D₃]; push_cast; ring
    have hd_sub : (saddleRoot3 : ℂ) + d - 289 = (D₃ : ℂ) * (1 + c) := by
      rw [show (saddleRoot3 : ℂ) + d - 289 = ((saddleRoot3 : ℂ) - 289) + d by ring, hDeq]
      dsimp only [c]; field_simp
    have hq_add : ((saddleRoot3 : ℂ) + d) ^ 2 + 30 * ((saddleRoot3 : ℂ) + d) + 289 =
        (Q₃ : ℂ) * (1 + (b₁ + b₂)) := by
      rw [show ((saddleRoot3 : ℂ) + d) ^ 2 + 30 * ((saddleRoot3 : ℂ) + d) + 289 =
        ((saddleRoot3 : ℂ) ^ 2 + 30 * (saddleRoot3 : ℂ) + 289) +
          ((2 * saddleRoot3 + 30 : ℝ) : ℂ) * d + d ^ 2 by push_cast; ring, hQeq]
      dsimp only [b₁, b₂]; field_simp; ring
    have hy_add : (saddleRoot3 : ℂ) + d = (saddleRoot3 : ℂ) * (1 + a) := by
      dsimp only [a]; field_simp
    push_cast; rw [hd_sub, hq_add, hy_add, hQeq, hDeq]; field_simp
  have hp1 : a + 2 * b₁ - 3 * c = 0 := by
    trans d * (((1 / saddleRoot3 + 2 * (2 * saddleRoot3 + 30) / Q₃ - 3 / D₃ : ℝ)) : ℂ)
    · dsimp [a, b₁, c]; push_cast; ring
    · rw [hlin, Complex.ofReal_zero, mul_zero]
  have hp2_le : ‖2 * b₂ + 2 * a * b₁ + b₁ ^ 2 - 3 * c ^ 2 + (α : ℂ) * (θ : ℂ) ^ 2‖ ≤
      23 * |θ| ^ 3 := by
    have hq2 : 2 * b₂ + 2 * a * b₁ + b₁ ^ 2 - 3 * c ^ 2 = (κ : ℂ) * d ^ 2 := by
      trans (((2 / Q₃ + 2 * (2 * saddleRoot3 + 30) / (saddleRoot3 * Q₃) +
          (2 * saddleRoot3 + 30) ^ 2 / Q₃ ^ 2 - 3 / D₃ ^ 2 : ℝ)) : ℂ) * d ^ 2
      · dsimp [a, b₁, b₂, c]; push_cast; ring
      · rw [hquad]
    have hI2 : (2 * (s₃ : ℂ) * (R : ℂ) * (θ : ℂ) * Complex.I) ^ 2 =
        -(4 * (saddleRoot3 : ℂ) * (R : ℂ) ^ 2 * (θ : ℂ) ^ 2) := by
      calc
        (2 * (s₃ : ℂ) * (R : ℂ) * (θ : ℂ) * Complex.I) ^ 2
            = 4 * ((s₃ ^ 2 : ℝ) : ℂ) * (R : ℂ) ^ 2 * (θ : ℂ) ^ 2 * Complex.I ^ 2 := by
              push_cast; ring
        _ = -(4 * (saddleRoot3 : ℂ) * (R : ℂ) ^ 2 * (θ : ℂ) ^ 2) := by
              rw [hs₃_sq, Complex.I_sq]; ring
    have hp2_eq : 2 * b₂ + 2 * a * b₁ + b₁ ^ 2 - 3 * c ^ 2 + (α : ℂ) * (θ : ℂ) ^ 2 =
        (κ : ℂ) * (d - 2 * (s₃ : ℂ) * (R : ℂ) * (θ : ℂ) * Complex.I) *
          (d + 2 * (s₃ : ℂ) * (R : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [hq2, hα_eq]; push_cast
      calc
        (κ : ℂ) * d ^ 2 + 4 * (saddleRoot3 : ℂ) * (R : ℂ) ^ 2 * (κ : ℂ) * (θ : ℂ) ^ 2
            = (κ : ℂ) * (d ^ 2 - (2 * (s₃ : ℂ) * (R : ℂ) * (θ : ℂ) * Complex.I) ^ 2) := by
              rw [hI2]; ring
        _ = (κ : ℂ) * (d - 2 * (s₃ : ℂ) * (R : ℂ) * (θ : ℂ) * Complex.I) *
              (d + 2 * (s₃ : ℂ) * (R : ℂ) * (θ : ℂ) * Complex.I) := by ring
    rw [hp2_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.1.le]
    have hd_sub : ‖d - 2 * (s₃ : ℂ) * (R : ℂ) * (θ : ℂ) * Complex.I‖ ≤ 1100 * |θ| ^ 2 := by
      rw [show d - 2 * (s₃ : ℂ) * (R : ℂ) * (θ : ℂ) * Complex.I =
        2 * (s₃ : ℂ) * (R : ℂ) * r + (R : ℂ) ^ 2 * w ^ 2 by dsimp [d, r]; ring]
      have h1 : ‖2 * (s₃ : ℂ) * (R : ℂ) * r‖ ≤ 616 * |θ| ^ 2 := by
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hs₃.1] : 0 ≤ s₃),
          Real.norm_of_nonneg (by linarith [hR.1] : 0 ≤ R)]
        nlinarith only [hsR, hr_le, norm_nonneg r, sq_nonneg |θ|]
      exact (norm_add_le _ _).trans (by linarith only [h1, hd_w2])
    have hd_add : ‖d + 2 * (s₃ : ℂ) * (R : ℂ) * (θ : ℂ) * Complex.I‖ ≤ 2016 * |θ| := by
      have h1 : ‖2 * (s₃ : ℂ) * (R : ℂ) * (θ : ℂ) * Complex.I‖ ≤ 616 * |θ| := by
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_of_nonneg (by linarith [hs₃.1] : 0 ≤ s₃),
          Real.norm_of_nonneg (by linarith [hR.1] : 0 ≤ R)]
        nlinarith only [hsR, abs_nonneg θ]
      exact (norm_add_le _ _).trans (by linarith only [hd_le, h1])
    have hκ_prod := mul_le_mul hκ.2 (mul_le_mul hd_sub hd_add (norm_nonneg _) (by positivity))
      (by positivity) (by norm_num)
    linarith [hκ_prod, show (1 / 100000 : ℝ) * (1100 * |θ| ^ 2 * (2016 * |θ|)) =
      (22176 / 1000 : ℝ) * |θ| ^ 3 by ring, pow_nonneg (abs_nonneg θ) 3]
  rw [hratio]
  exact circle_cubic_tail_bound hθ hα ha_le hb₁_le hb₂_le hc_le h1c_ge hp1 hp2_le

/-! ### High-Precision Rational and Logarithmic Enclosures -/

/-- Six-decimal rational enclosure $-14.000200 < y_1 < -14.000199$ for `saddleRoot1`. -/
theorem saddleRoot1_bounds :
    (-14000200 / 1000000 : ℝ) < saddleRoot1 ∧ saddleRoot1 < -14000199 / 1000000 := by
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hc : saddleCubic (-14000200 / 1000000) < 0 := by norm_num [saddleCubic]
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, saddleCubic_saddleRoot1] at hc; linarith
    · linarith [saddleCubic_pos_of_mem_Ioo_root1_root2 hlt (by linarith [saddleRoot2_mem_coarse.1])]
  · by_contra hge; push Not at hge
    have hc : 0 < saddleCubic (-14000199 / 1000000) := by norm_num [saddleCubic]
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq, saddleCubic_saddleRoot1] at hc; linarith
    · linarith [saddleCubic_neg_of_lt_root1 hlt]

private lemma saddleRoot2_bounds_tight :
    (-40280037536 / 10000000000 : ℝ) < saddleRoot2 ∧
      saddleRoot2 < -40280037535 / 10000000000 := by
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hc : 0 < saddleCubic (-40280037536 / 10000000000) := by norm_num [saddleCubic]
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, saddleCubic_saddleRoot2] at hc; linarith
    · linarith [saddleCubic_neg_of_mem_Ioo_root2_root3 hlt (by linarith [saddleRoot3_mem_coarse.1])]
  · by_contra hge; push Not at hge
    have hc : saddleCubic (-40280037535 / 10000000000) < 0 := by norm_num [saddleCubic]
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq, saddleCubic_saddleRoot2] at hc; linarith
    · linarith [saddleCubic_pos_of_mem_Ioo_root1_root2 (by linarith [saddleRoot1_mem_coarse.2]) hlt]

/-- Six-decimal rational enclosure $-4.028004 < y_2 < -4.028003$ for `saddleRoot2`. -/
theorem saddleRoot2_bounds :
    (-4028004 / 1000000 : ℝ) < saddleRoot2 ∧ saddleRoot2 < -4028003 / 1000000 :=
  ⟨by linarith [saddleRoot2_bounds_tight.1], by linarith [saddleRoot2_bounds_tight.2]⟩

private lemma saddleRoot3_bounds_tight :
    (74052820311 / 100000000 : ℝ) < saddleRoot3 ∧ saddleRoot3 < 74052820312 / 100000000 := by
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hc : saddleCubic (74052820311 / 100000000) < 0 := by norm_num [saddleCubic]
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, saddleCubic_saddleRoot3] at hc; linarith
    · linarith [saddleCubic_pos_of_gt_root3 hlt]
  · by_contra hge; push Not at hge
    have hc : 0 < saddleCubic (74052820312 / 100000000) := by norm_num [saddleCubic]
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq, saddleCubic_saddleRoot3] at hc; linarith
    · linarith [saddleCubic_neg_of_mem_Ioo_root2_root3 (by linarith [saddleRoot2_mem_coarse.2]) hlt]

/-- Six-decimal rational enclosure $740.528203 < y_3 < 740.528204$ for `saddleRoot3`. -/
theorem saddleRoot3_bounds :
    (740528203 / 1000000 : ℝ) < saddleRoot3 ∧ saddleRoot3 < 740528204 / 1000000 :=
  ⟨by linarith [saddleRoot3_bounds_tight.1], by linarith [saddleRoot3_bounds_tight.2]⟩

private lemma pos_mul_sq_div_cube_lt {u₁ u₂ q₁ q₂ d₁ d₂ : ℝ}
    (hu0 : 0 < u₁) (hu : u₁ < u₂) (hq0 : 0 < q₁) (hq : q₁ < q₂)
    (hd0 : 0 < d₂) (hd : d₂ < d₁) :
    u₁ * q₁ ^ 2 / d₁ ^ 3 < u₂ * q₂ ^ 2 / d₂ ^ 3 := by
  rw [div_lt_div_iff₀ (pow_pos (hd0.trans hd) 3) (pow_pos hd0 3)]
  have h1 : u₁ * q₁ ^ 2 < u₂ * q₂ ^ 2 := by
    have hsq := pow_lt_pow_left₀ hq hq0.le (by norm_num : 2 ≠ 0)
    nlinarith only [hsq, hu0, hu, sq_pos_of_pos hq0]
  have h2 : d₂ ^ 3 < d₁ ^ 3 := pow_lt_pow_left₀ hd hd0.le (by norm_num)
  nlinarith only [h1, h2, pow_pos hd0 3, mul_pos (hu0.trans hu) (sq_pos_of_pos (hq0.trans hq))]

private lemma saddleFunReal_bounds_of_neg_Ioo {a b y : ℝ} (ha : -15 ≤ a)
    (hy : a < y ∧ y < b) (hb : b < 0) :
    (-b) * (a ^ 2 + 30 * a + 289) ^ 2 / (289 - a) ^ 3 < saddleFunReal y ∧
      saddleFunReal y < (-a) * (b ^ 2 + 30 * b + 289) ^ 2 / (289 - b) ^ 3 := by
  rw [saddleFunReal_def, show (y - 289) ^ 3 = -(289 - y) ^ 3 by ring, div_neg, ← neg_div,
    ← neg_mul]
  have hqa : a ^ 2 + 30 * a + 289 < y ^ 2 + 30 * y + 289 := by
    nlinarith only [hy.1, ha, show (y ^ 2 + 30 * y + 289) - (a ^ 2 + 30 * a + 289) =
      (y - a) * (y + a + 30) by ring]
  have hqb : y ^ 2 + 30 * y + 289 < b ^ 2 + 30 * b + 289 := by
    nlinarith only [hy.1, hy.2, ha, show (b ^ 2 + 30 * b + 289) - (y ^ 2 + 30 * y + 289) =
      (b - y) * (b + y + 30) by ring]
  refine ⟨pos_mul_sq_div_cube_lt ?_ ?_ (quad_factor_pos a) hqa ?_ ?_,
      pos_mul_sq_div_cube_lt ?_ ?_ (quad_factor_pos y) hqb ?_ ?_⟩ <;> linarith

private lemma saddleFunReal_bounds_of_gt_pole_Ioo {a b y : ℝ} (ha : 289 < a)
    (hy : a < y ∧ y < b) :
    a * (a ^ 2 + 30 * a + 289) ^ 2 / (b - 289) ^ 3 < saddleFunReal y ∧
      saddleFunReal y < b * (b ^ 2 + 30 * b + 289) ^ 2 / (a - 289) ^ 3 := by
  rw [saddleFunReal_def]
  have hqa : a ^ 2 + 30 * a + 289 < y ^ 2 + 30 * y + 289 := by
    nlinarith only [hy.1, ha, show (y ^ 2 + 30 * y + 289) - (a ^ 2 + 30 * a + 289) =
      (y - a) * (y + a + 30) by ring]
  have hqb : y ^ 2 + 30 * y + 289 < b ^ 2 + 30 * b + 289 := by
    nlinarith only [hy.1, hy.2, ha, show (b ^ 2 + 30 * b + 289) - (y ^ 2 + 30 * y + 289) =
      (b - y) * (b + y + 30) by ring]
  refine ⟨pos_mul_sq_div_cube_lt ?_ hy.1 (quad_factor_pos a) hqa ?_ ?_,
      pos_mul_sq_div_cube_lt ?_ hy.2 (quad_factor_pos y) hqb ?_ ?_⟩ <;> linarith

/-- Nine-decimal rational enclosure $0.002126311 < N_1 < 0.002126312$ for `saddleExtremum1`. -/
theorem saddleExtremum1_bounds :
    (2126311 / 1000000000 : ℝ) < saddleExtremum1 ∧
      saddleExtremum1 < 2126312 / 1000000000 := by
  rw [saddleExtremum1_eq]
  have hb := saddleFunReal_bounds_of_neg_Ioo (by norm_num) saddleRoot1_bounds (by norm_num)
  exact ⟨(by norm_num : (2126311 / 1000000000 : ℝ) < _).trans hb.1, hb.2.trans (by norm_num)⟩

/-- Eleven-decimal rational enclosure $0.00544267318 < N_2 < 0.00544267319$ for
`saddleExtremum2`. -/
theorem saddleExtremum2_bounds :
    (544267318 / 100000000000 : ℝ) < saddleExtremum2 ∧
      saddleExtremum2 < 544267319 / 100000000000 := by
  rw [saddleExtremum2_eq]
  have hb := saddleFunReal_bounds_of_neg_Ioo (by norm_num) saddleRoot2_bounds_tight (by norm_num)
  exact ⟨(by norm_num : (544267318 / 100000000000 : ℝ) < _).trans hb.1, hb.2.trans (by norm_num)⟩

/-- Strict dominance $|g((s + 4i)^2)| < N_2$ along the upper horizontal bridge $s \in [-1, 0]$. -/
theorem norm_saddleFunComplex_horiz_lt_saddleExtremum2 {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    ‖saddleFunComplex (((s : ℂ) + 4 * Complex.I) ^ 2)‖ < saddleExtremum2 :=
  (norm_saddleFunComplex_horiz_le hs).trans_lt (by linarith [saddleExtremum2_bounds.1])

/-- Strict dominance $|g((s - 4i)^2)| < N_2$ along the lower horizontal bridge $s \in [-1, 0]$. -/
theorem norm_saddleFunComplex_horiz_sub_lt_saddleExtremum2 {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    ‖saddleFunComplex (((s : ℂ) - 4 * Complex.I) ^ 2)‖ < saddleExtremum2 :=
  (norm_saddleFunComplex_horiz_sub_le hs).trans_lt (by linarith [saddleExtremum2_bounds.1])

/-- Three-decimal rational enclosure $2621724.542 < N_3 < 2621724.543$ for `saddleExtremum3`. -/
theorem saddleExtremum3_bounds :
    (2621724542 / 1000 : ℝ) < saddleExtremum3 ∧ saddleExtremum3 < 2621724543 / 1000 := by
  rw [saddleExtremum3_eq]
  have hb := saddleFunReal_bounds_of_gt_pole_Ioo (by norm_num) saddleRoot3_bounds_tight
  exact ⟨(by norm_num : (2621724542 / 1000 : ℝ) < _).trans hb.1, hb.2.trans (by norm_num)⟩

/-- Upper bound $N_3 < 2621725$, refuting the displayed approximation $2621725.228\dots$. -/
theorem saddleExtremum3_lt_printed : saddleExtremum3 < 2621725 := by
  linarith [saddleExtremum3_bounds.2]

private lemma log_div_bounds {p q : ℝ} (hq : 0 < q) (hpq : q < p) (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, ((p - q) / (p + q)) ^ (2 * i + 1) / (2 * i + 1) ≤
      Real.log (p / q) ∧
    Real.log (p / q) ≤
      2 * ((∑ i ∈ Finset.range n, ((p - q) / (p + q)) ^ (2 * i + 1) / (2 * i + 1)) +
        ((p - q) / (p + q)) ^ (2 * n + 1) / (1 - ((p - q) / (p + q)) ^ 2)) := by
  set x := (p - q) / (p + q)
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hx1 : x < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hpq_ne : p + q ≠ 0 := by linarith
  have hfrac : (1 + x) / (1 - x) = p / q := by
    have hnum : 1 + x = 2 * p / (p + q) := by dsimp [x]; field_simp; ring
    have hden : 1 - x = 2 * q / (p + q) := by dsimp [x]; field_simp; ring
    rw [hnum, hden, div_div_div_cancel_right₀ hpq_ne, mul_div_mul_left _ _ two_ne_zero]
  have hlo := Real.sum_range_le_log_div hx0 hx1 n
  have hhi := Real.log_div_le_sum_range_add hx0 hx1 n
  rw [hfrac] at hlo hhi; exact ⟨by linarith, by linarith⟩

private lemma log_two_three_five_bounds :
    ((693147180558 : ℝ) / 1000000000000 < Real.log 2 ∧
      Real.log 2 < 693147180561 / 1000000000000) ∧
    ((1098612288667 : ℝ) / 1000000000000 < Real.log 3 ∧
      Real.log 3 < 1098612288669 / 1000000000000) ∧
    ((1609437912432 : ℝ) / 1000000000000 < Real.log 5 ∧
      Real.log 5 < 1609437912436 / 1000000000000) := by
  have ha := log_div_bounds (p := 16) (q := 15) (by norm_num) (by norm_num) 4
  have hb := log_div_bounds (p := 25) (q := 24) (by norm_num) (by norm_num) 4
  have hc := log_div_bounds (p := 81) (q := 80) (by norm_num) (by norm_num) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at ha hb hc
  have h16 : Real.log (16 / 15) = 4 * Real.log 2 - Real.log 3 - Real.log 5 := by
    rw [show (16 / 15 : ℝ) = 2 ^ 4 / (3 * 5) by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]; ring
  have h25 : Real.log (25 / 24) = 2 * Real.log 5 - 3 * Real.log 2 - Real.log 3 := by
    rw [show (25 / 24 : ℝ) = 5 ^ 2 / (2 ^ 3 * 3) by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]; ring
  have h81 : Real.log (81 / 80) = 4 * Real.log 3 - 4 * Real.log 2 - Real.log 5 := by
    rw [show (81 / 80 : ℝ) = 3 ^ 4 / (2 ^ 4 * 5) by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]; ring
  rw [h16] at ha; rw [h25] at hb; rw [h81] at hc; norm_num at ha hb hc
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Eight-decimal rational enclosure $-5.21348495 < \log N_2 < -5.21348494$. -/
theorem log_saddleExtremum2_bounds :
    (-521348495 / 100000000 : ℝ) < Real.log saddleExtremum2 ∧
      Real.log saddleExtremum2 < -521348494 / 100000000 := by
  obtain ⟨h2, h3, h5⟩ := log_two_three_five_bounds
  have hN2 := saddleExtremum2_bounds
  have hr1 := log_div_bounds (p := 100000000000) (q := 544267318 * 180)
    (by norm_num) (by norm_num) 3
  have hr2 := log_div_bounds (p := 100000000000) (q := 544267319 * 180)
    (by norm_num) (by norm_num) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hr1 hr2
  have hlog (m : ℝ) (hm : 0 < m) : Real.log (m / 100000000000) =
      -Real.log (100000000000 / (m * 180)) - 2 * Real.log 2 - 2 * Real.log 3 - Real.log 5 := by
    rw [Real.log_div hm.ne' (by norm_num), Real.log_div (by norm_num) (by positivity),
      show m * 180 = m * (2 ^ 2 * 3 ^ 2 * 5) by ring,
      Real.log_mul hm.ne' (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; ring
  refine ⟨lt_trans ?_ (Real.log_lt_log (by norm_num) hN2.1),
    lt_trans (Real.log_lt_log saddleExtremum2_pos hN2.2) ?_⟩
  · rw [hlog 544267318 (by norm_num)]; norm_num at hr1 ⊢; linarith
  · rw [hlog 544267319 (by norm_num)]; norm_num at hr2 ⊢; linarith

/-- Eight-decimal rational enclosure $14.77934288 < \log N_3 < 14.77934289$. -/
theorem log_saddleExtremum3_bounds :
    (1477934288 / 100000000 : ℝ) < Real.log saddleExtremum3 ∧
      Real.log saddleExtremum3 < 1477934289 / 100000000 := by
  obtain ⟨h2, _, h5⟩ := log_two_three_five_bounds
  have hN3 := saddleExtremum3_bounds
  have hs1 := log_div_bounds (p := 2621724542) (q := 2621440000) (by norm_num) (by norm_num) 2
  have hs2 := log_div_bounds (p := 2621724543) (q := 2621440000) (by norm_num) (by norm_num) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs1 hs2
  have hlog (m : ℝ) (hm : 0 < m) : Real.log (m / 1000) =
      Real.log (m / 2621440000) + 19 * Real.log 2 + Real.log 5 := by
    rw [Real.log_div hm.ne' (by norm_num), Real.log_div hm.ne' (by norm_num),
      show (2621440000 : ℝ) = 1000 * (2 ^ 19 * 5) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; ring
  refine ⟨lt_trans ?_ (Real.log_lt_log (by norm_num) hN3.1),
    lt_trans (Real.log_lt_log saddleExtremum3_pos hN3.2) ?_⟩
  · rw [hlog 2621724542 (by norm_num)]; norm_num at hs1 ⊢; linarith
  · rw [hlog 2621724543 (by norm_num)]; norm_num at hs2 ⊢; linarith

end Papers.arxiv_2608_19782
