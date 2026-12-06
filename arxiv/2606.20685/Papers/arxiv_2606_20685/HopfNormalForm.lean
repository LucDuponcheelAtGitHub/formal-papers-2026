/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Cattani, "A Delayed Generalized
   Lotka--Volterra Model for Threshold Instability and Structural Recognition",
   arXiv:2606.20685, https://arxiv.org/abs/2606.20685. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20685.CriticalProjection

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Supercritical Hopf Normal Form at the Scalar Critical Delay $\delta = \pi/2$

Develops the cubic normal-form expansion and resonant integral for the scalar delayed logistic
equation in logarithmic coordinates $\dot{v}(t) = -v(t - \pi/2) + g(v(t - \pi/2))$ with
$g(y) = 1 + y - e^y$:

1. Taylor and mean-value Lipschitz bounds for `critNonlin`, `critQuad`, `critCubic`, and
   `critRem3` on $|y| \le 1$.
2. Explicit $2\pi$-periodic quadratic center corrector `critQuadCorr c t` solving
   $\dot{Q}_c(t) = -Q_c(t - \pi/2) - \frac{1}{2} u_1(c, t - \pi/2)^2$ and the shifted normal-form
   decomposition `critRemCurve`.
3. Exact evaluation of the $2\pi$-periodic resonant cubic integral showing that the first Lyapunov
   coefficient `critHopfCoeff` satisfies
   $\mathrm{Re}(\beta_{21}) = \frac{2 - 3\pi}{10(1 + \pi^2/4)} < 0$.

## Main declarations

* `Papers.arxiv_2606_20685.critNonlin`, `Papers.arxiv_2606_20685.critQuad`,
  `Papers.arxiv_2606_20685.critCubic`, `Papers.arxiv_2606_20685.critRem3`,
  `Papers.arxiv_2606_20685.critQ2`, `Papers.arxiv_2606_20685.critQuadCorr`,
  `Papers.arxiv_2606_20685.critEta1`, `Papers.arxiv_2606_20685.critApprox`,
  `Papers.arxiv_2606_20685.critRemCurve`, `Papers.arxiv_2606_20685.critHopfCoeff`.
* `Papers.arxiv_2606_20685.abs_critNonlin_le`,
  `Papers.arxiv_2606_20685.abs_critNonlin_sub_quad_le`,
  `Papers.arxiv_2606_20685.abs_critRem3_le`,
  `Papers.arxiv_2606_20685.abs_critNonlin_sub_le`,
  `Papers.arxiv_2606_20685.abs_critNonlin_sub_quad_diff_le`,
  `Papers.arxiv_2606_20685.hasDerivAt_critQuadCorr`,
  `Papers.arxiv_2606_20685.critZ_critQuadCorr_add_period`,
  `Papers.arxiv_2606_20685.critRemCurve_eq`,
  `Papers.arxiv_2606_20685.critHopfCoeff_re_eq`,
  `Papers.arxiv_2606_20685.critHopfCoeff_re_neg`,
  `Papers.arxiv_2606_20685.integral_critResonantCubic`.

## Source correspondence

* Supports the formal disproof analysis of `\label{thm:common-delay-spectral}`
  (`4_delayed.tex:1673-1704`).

## Formalization notes

* See `Papers/arxiv_2606_20685/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2606_20685

open Complex Filter MeasureTheory Metric Set Topology

/-! ### 1. Nonlinearity and Taylor / Mean-Value Bounds -/

section NonlinearityBounds

/-- Logarithmic-coordinate nonlinearity $g(y) = 1 + y - e^y$. -/
noncomputable def critNonlin (y : ℝ) : ℝ := 1 + y - Real.exp y

/-- Definitional unfolding of `critNonlin`. -/
theorem critNonlin_def (y : ℝ) : critNonlin y = 1 + y - Real.exp y := by rfl

/-- Quadratic Taylor part $-\frac{1}{2} y^2$ of `critNonlin`. -/
noncomputable def critQuad (y : ℝ) : ℝ := -(1 / 2 : ℝ) * y ^ 2

/-- Definitional unfolding of `critQuad`. -/
theorem critQuad_def (y : ℝ) : critQuad y = -(1 / 2 : ℝ) * y ^ 2 := by rfl

/-- Cubic Taylor part $-\frac{1}{6} y^3$ of `critNonlin`. -/
noncomputable def critCubic (y : ℝ) : ℝ := -(1 / 6 : ℝ) * y ^ 3

/-- Definitional unfolding of `critCubic`. -/
theorem critCubic_def (y : ℝ) : critCubic y = -(1 / 6 : ℝ) * y ^ 3 := by rfl

/-- Quartic Taylor remainder `critNonlin y - critQuad y - critCubic y`. -/
noncomputable def critRem3 (y : ℝ) : ℝ := critNonlin y - critQuad y - critCubic y

/-- Definitional unfolding of `critRem3`. -/
theorem critRem3_def (y : ℝ) :
    critRem3 y = critNonlin y - critQuad y - critCubic y := by rfl

/-- Quadratic bound $|g(y)| \le y^2$ for $|y| \le 1$. -/
theorem abs_critNonlin_le {y : ℝ} (hy : |y| ≤ 1) : |critNonlin y| ≤ y ^ 2 := by
  rw [critNonlin_def, show 1 + y - Real.exp y = -(Real.exp y - 1 - y) by ring, abs_neg]
  exact Real.abs_exp_sub_one_sub_id_le hy

/-- Cubic remainder bound $|g(y) + \frac{1}{2} y^2| \le |y|^3$ for $|y| \le 1$. -/
theorem abs_critNonlin_sub_quad_le {y : ℝ} (hy : |y| ≤ 1) :
    |critNonlin y - critQuad y| ≤ |y| ^ 3 := by
  have hb := Real.exp_bound hy (n := 3) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 3, y ^ m / (m.factorial : ℝ) = 1 + y + y ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial]
    ring
  rw [hsum] at hb
  have hrew : critNonlin y - critQuad y = -(Real.exp y - (1 + y + y ^ 2 / 2)) := by
    rw [critNonlin_def, critQuad_def]
    ring
  rw [hrew, abs_neg]
  have hcoef : (((3 : ℕ).succ : ℝ) / ((Nat.factorial 3 : ℝ) * (3 : ℕ))) ≤ 1 := by
    simp [Nat.factorial]
    norm_num
  calc |Real.exp y - (1 + y + y ^ 2 / 2)|
      ≤ |y| ^ 3 * (((3 : ℕ).succ : ℝ) / ((Nat.factorial 3 : ℝ) * (3 : ℕ))) := hb
    _ ≤ |y| ^ 3 * 1 := mul_le_mul_of_nonneg_left hcoef (pow_nonneg (abs_nonneg y) 3)
    _ = |y| ^ 3 := mul_one _

/-- Quartic remainder bound $|\mathrm{critRem3}(y)| \le y^4$ for $|y| \le 1$. -/
theorem abs_critRem3_le {y : ℝ} (hy : |y| ≤ 1) : |critRem3 y| ≤ y ^ 4 := by
  have hb := Real.exp_bound hy (n := 4) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 4, y ^ m / (m.factorial : ℝ) = 1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial]
    ring
  rw [hsum] at hb
  have hrew : critRem3 y = -(Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6)) := by
    rw [critRem3_def, critNonlin_def, critQuad_def, critCubic_def]
    ring
  rw [hrew, abs_neg]
  have hcoef : (((4 : ℕ).succ : ℝ) / ((Nat.factorial 4 : ℝ) * (4 : ℕ))) ≤ 1 := by
    simp [Nat.factorial]
    norm_num
  have hpow4 : |y| ^ 4 = y ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  calc |Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6)|
      ≤ |y| ^ 4 * (((4 : ℕ).succ : ℝ) / ((Nat.factorial 4 : ℝ) * (4 : ℕ))) := hb
    _ ≤ |y| ^ 4 * 1 := mul_le_mul_of_nonneg_left hcoef (pow_nonneg (abs_nonneg y) 4)
    _ = y ^ 4 := by rw [mul_one, hpow4]

private lemma abs_sub_le_mul_of_hasDerivAt {f f' : ℝ → ℝ} {C a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) (hbd : ∀ x ∈ Icc a b, |f' x| ≤ C) :
    |f b - f a| ≤ C * (b - a) := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x _ ↦ (hd x).hasDerivWithinAt) (fun x hx ↦ by
      simpa only [Real.norm_eq_abs] using hbd x (Ico_subset_Icc_self hx))
    b (right_mem_Icc.mpr hab)
  simpa only [Real.norm_eq_abs] using h

/-- Mean-value Lipschitz bound $|g(y_1) - g(y_2)| \le 2 r |y_1 - y_2|$ on $[-r, r]$ for
$r \le 1$. -/
theorem abs_critNonlin_sub_le {y₁ y₂ r : ℝ} (hr : r ≤ 1) (hy₁ : |y₁| ≤ r) (hy₂ : |y₂| ≤ r) :
    |critNonlin y₁ - critNonlin y₂| ≤ 2 * r * |y₁ - y₂| := by
  have hd : ∀ x : ℝ, HasDerivAt critNonlin (1 - Real.exp x) x := fun x ↦ by
    have heq : critNonlin = fun s ↦ (1 + s) - Real.exp s := funext critNonlin_def
    rw [heq]
    exact ((hasDerivAt_id x).const_add 1).sub (Real.hasDerivAt_exp x)
  have hbd : ∀ a b : ℝ, |a| ≤ r → |b| ≤ r → a ≤ b →
      |critNonlin b - critNonlin a| ≤ 2 * r * (b - a) := fun a b ha hb hab ↦ by
    refine abs_sub_le_mul_of_hasDerivAt hab hd fun x hx ↦ ?_
    have hxr : |x| ≤ r := abs_le.mpr ⟨(abs_le.mp ha).1.trans hx.1, hx.2.trans (abs_le.mp hb).2⟩
    have hx1 : |x| ≤ 1 := hxr.trans hr
    calc |1 - Real.exp x| = |Real.exp x - 1| := abs_sub_comm _ _
      _ ≤ 2 * |x| := Real.abs_exp_sub_one_le hx1
      _ ≤ 2 * r := mul_le_mul_of_nonneg_left hxr zero_le_two
  rcases le_total y₁ y₂ with h12 | h21
  · rw [abs_sub_comm (critNonlin y₁), abs_sub_comm y₁ y₂, abs_of_nonneg (sub_nonneg.mpr h12)]
    exact hbd y₁ y₂ hy₁ hy₂ h12
  · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
    exact hbd y₂ y₁ hy₂ hy₁ h21

/-- Cubic-order mean-value Lipschitz bound on $g(y) + \frac{1}{2} y^2$ over $[-r, r]$ for
$r \le 1$. -/
theorem abs_critNonlin_sub_quad_diff_le {y₁ y₂ r : ℝ} (hr : r ≤ 1) (hy₁ : |y₁| ≤ r)
    (hy₂ : |y₂| ≤ r) :
    |(critNonlin y₁ - critQuad y₁) - (critNonlin y₂ - critQuad y₂)| ≤ r ^ 2 * |y₁ - y₂| := by
  let h : ℝ → ℝ := fun y ↦ critNonlin y - critQuad y
  have hd : ∀ x : ℝ, HasDerivAt h (critNonlin x) x := fun x ↦ by
    have heq : h = fun s ↦ (1 + s - Real.exp s) - (-(1 / 2 : ℝ) * s ^ 2) :=
      funext fun s ↦ by dsimp [h]; rw [critNonlin_def, critQuad_def]
    rw [heq]
    have hq : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * s ^ 2) (-x) x := by
      have hp := (hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))
      convert hp using 1
      simp only [Nat.cast_ofNat]
      ring
    have hl : HasDerivAt (fun s : ℝ ↦ 1 + s - Real.exp s) (1 - Real.exp x) x :=
      ((hasDerivAt_id x).const_add 1).sub (Real.hasDerivAt_exp x)
    exact (hl.sub hq).congr_deriv (by rw [critNonlin_def]; ring)
  have hbd : ∀ a b : ℝ, |a| ≤ r → |b| ≤ r → a ≤ b →
      |h b - h a| ≤ r ^ 2 * (b - a) := fun a b ha hb hab ↦ by
    refine abs_sub_le_mul_of_hasDerivAt hab hd fun x hx ↦ ?_
    have hxr : |x| ≤ r := abs_le.mpr ⟨(abs_le.mp ha).1.trans hx.1, hx.2.trans (abs_le.mp hb).2⟩
    have hx1 : |x| ≤ 1 := hxr.trans hr
    calc |critNonlin x| ≤ x ^ 2 := abs_critNonlin_le hx1
      _ = |x| ^ 2 := (sq_abs x).symm
      _ ≤ r ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hxr 2
  rcases le_total y₁ y₂ with h12 | h21
  · rw [abs_sub_comm (h y₁), abs_sub_comm y₁ y₂, abs_of_nonneg (sub_nonneg.mpr h12)]
    exact hbd y₁ y₂ hy₁ hy₂ h12
  · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
    exact hbd y₂ y₁ hy₂ hy₁ h21

end NonlinearityBounds

/-! ### 2. Quadratic Corrector $Q_c$, Shift Residual, and Bounds -/

section QuadraticCorrector

/-- Second-harmonic quadratic corrector coefficient
$q_2 = \frac{1}{2(2i - 1)} = \frac{-1 - 2i}{10}$. -/
noncomputable def critQ2 : ℂ := (-1 - 2 * Complex.I) / 10

/-- Definitional unfolding of `critQ2`. -/
theorem critQ2_def : critQ2 = (-1 - 2 * Complex.I) / 10 := by rfl

private lemma critQ2_mul_eq : (2 * Complex.I - 1) * critQ2 = (1 / 2 : ℂ) := by
  rw [critQ2_def]
  apply Complex.ext
  · simp [Complex.mul_re]; norm_num
  · simp [Complex.mul_im]; norm_num

private lemma norm_critQ2_le : ‖critQ2‖ ≤ 1 / 2 := by
  have hsq : ‖critQ2‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, critQ2_def, Complex.normSq_div]
    have hnum : Complex.normSq (-1 - 2 * Complex.I) = 5 := by
      rw [Complex.normSq_apply]
      simp; norm_num
    have hden : Complex.normSq (10 : ℂ) = 100 := by
      rw [Complex.normSq_apply]
      norm_num
    rw [hnum, hden]
    norm_num
  nlinarith [norm_nonneg critQ2]

/-- $2\pi$-periodic quadratic center corrector
$Q_c(t) = -|c|^2 + 2\,\mathrm{Re}(q_2 c^2 e^{2it})$. -/
noncomputable def critQuadCorr (c : ℂ) (t : ℝ) : ℝ :=
  -Complex.normSq c + 2 * (critQ2 * c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re

/-- Definitional unfolding of `critQuadCorr`. -/
theorem critQuadCorr_def (c : ℂ) (t : ℝ) :
    critQuadCorr c t =
      -Complex.normSq c +
        2 * (critQ2 * c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re := by rfl

/-- Complex-conjugate form of `critQuadCorr c t`. -/
theorem critQuadCorr_ofReal_eq (c : ℂ) (t : ℝ) :
    (critQuadCorr c t : ℂ) =
      -((Complex.normSq c : ℝ) : ℂ) +
        critQ2 * c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ)) +
        starRingEnd ℂ critQ2 * (starRingEnd ℂ c) ^ 2 *
          Complex.exp (-2 * Complex.I * (t : ℂ)) := by
  rw [critQuadCorr_def]
  set z : ℂ := critQ2 * c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))
  have hz : (2 : ℂ) * (z.re : ℂ) = z + starRingEnd ℂ z := by
    apply Complex.ext
    · simp [two_mul]
    · simp
  have hconj : starRingEnd ℂ z =
      starRingEnd ℂ critQ2 * (starRingEnd ℂ c) ^ 2 * Complex.exp (-2 * Complex.I * (t : ℂ)) := by
    dsimp [z]
    rw [map_mul, map_mul, map_pow, ← Complex.exp_conj, map_mul, map_mul, map_ofNat,
      Complex.conj_I, Complex.conj_ofReal]
    ring_nf
  push_cast
  rw [hz, hconj]
  ring

/-- Continuity of `critQuadCorr c`. -/
theorem continuous_critQuadCorr (c : ℂ) : Continuous (critQuadCorr c) := by
  have heq : critQuadCorr c = fun t : ℝ ↦
      -Complex.normSq c + 2 * (critQ2 * c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re :=
    funext (critQuadCorr_def c)
  rw [heq]
  fun_prop

/-- Quadratic bound `|critQuadCorr c t| ≤ 2 * ‖c‖ ^ 2`. -/
theorem abs_critQuadCorr_le (c : ℂ) (t : ℝ) : |critQuadCorr c t| ≤ 2 * ‖c‖ ^ 2 := by
  rw [critQuadCorr_def]
  have hns : Complex.normSq c = ‖c‖ ^ 2 := Complex.normSq_eq_norm_sq c
  have hre : |(critQ2 * c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re| ≤
      (1 / 2 : ℝ) * ‖c‖ ^ 2 := by
    have h1 := Complex.abs_re_le_norm (critQ2 * c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ)))
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp,
      show (2 * Complex.I * (t : ℂ)).re = 0 by simp, Real.exp_zero, mul_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right norm_critQ2_le (sq_nonneg ‖c‖))
  calc |-Complex.normSq c + 2 * (critQ2 * c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re|
      ≤ |-Complex.normSq c| + |2 * (critQ2 * c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re| :=
        abs_add_le _ _
    _ = ‖c‖ ^ 2 + 2 * |(critQ2 * c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re| := by
        rw [abs_neg, abs_of_nonneg (Complex.normSq_nonneg c), hns, abs_mul,
          abs_of_pos zero_lt_two]
    _ ≤ ‖c‖ ^ 2 + 2 * ((1 / 2 : ℝ) * ‖c‖ ^ 2) := add_le_add le_rfl (by linarith)
    _ = 2 * ‖c‖ ^ 2 := by ring

/-- Quadratic Lipschitz bound for `critQuadCorr c t` in `c`. -/
theorem abs_critQuadCorr_sub_le (c₁ c₂ : ℂ) (t : ℝ) :
    |critQuadCorr c₁ t - critQuadCorr c₂ t| ≤ 2 * (‖c₁‖ + ‖c₂‖) * ‖c₁ - c₂‖ := by
  rw [critQuadCorr_def, critQuadCorr_def]
  have h1 : |Complex.normSq c₂ - Complex.normSq c₁| ≤ (‖c₁‖ + ‖c₂‖) * ‖c₁ - c₂‖ := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      show ‖c₂‖ ^ 2 - ‖c₁‖ ^ 2 = (‖c₁‖ + ‖c₂‖) * (‖c₂‖ - ‖c₁‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), abs_sub_comm ‖c₂‖ ‖c₁‖]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le c₁ c₂)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have h2 : |2 * (critQ2 * c₁ ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re -
      2 * (critQ2 * c₂ ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re| ≤
      (‖c₁‖ + ‖c₂‖) * ‖c₁ - c₂‖ := by
    have hdiff : 2 * (critQ2 * c₁ ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re -
        2 * (critQ2 * c₂ ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re =
        2 * (critQ2 * (c₁ + c₂) * (c₁ - c₂) * Complex.exp (2 * Complex.I * (t : ℂ))).re := by
      have hre : ((critQ2 * c₁ ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re -
          (critQ2 * c₂ ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re) =
          (critQ2 * (c₁ + c₂) * (c₁ - c₂) * Complex.exp (2 * Complex.I * (t : ℂ))).re := by
        rw [← Complex.sub_re]
        congr 1
        ring
      linarith
    rw [hdiff, abs_mul, abs_of_pos zero_lt_two]
    have hnm := Complex.abs_re_le_norm
      (critQ2 * (c₁ + c₂) * (c₁ - c₂) * Complex.exp (2 * Complex.I * (t : ℂ)))
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp,
      show (2 * Complex.I * (t : ℂ)).re = 0 by simp, Real.exp_zero, mul_one] at hnm
    have hadd := norm_add_le c₁ c₂
    calc 2 * |(critQ2 * (c₁ + c₂) * (c₁ - c₂) * Complex.exp (2 * Complex.I * (t : ℂ))).re|
        ≤ 2 * (‖critQ2‖ * ‖c₁ + c₂‖ * ‖c₁ - c₂‖) := by linarith
      _ ≤ 2 * ((1 / 2 : ℝ) * (‖c₁‖ + ‖c₂‖) * ‖c₁ - c₂‖) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul norm_critQ2_le hadd (norm_nonneg _) (by positivity)) (norm_nonneg _)
      _ = (‖c₁‖ + ‖c₂‖) * ‖c₁ - c₂‖ := by ring
  have hrew : (-Complex.normSq c₁ +
        2 * (critQ2 * c₁ ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re) -
      (-Complex.normSq c₂ +
        2 * (critQ2 * c₂ ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re) =
      (Complex.normSq c₂ - Complex.normSq c₁) +
      (2 * (critQ2 * c₁ ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re -
        2 * (critQ2 * c₂ ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re) := by ring
  rw [hrew]
  exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

private lemma two_mul_re_sq (u : ℂ) :
    (2 * u.re) ^ 2 = 2 * Complex.normSq u + 2 * (u ^ 2).re := by
  rw [Complex.normSq_apply, pow_two (2 * u.re), pow_two u, Complex.mul_re]
  ring

private lemma exp_two_mul_I_sub_critDelay (t : ℝ) :
    Complex.exp (2 * Complex.I * ((t - critDelay : ℝ) : ℂ)) =
      -Complex.exp (2 * Complex.I * (t : ℂ)) := by
  have harg : 2 * Complex.I * ((t - critDelay : ℝ) : ℂ) =
      2 * Complex.I * (t : ℂ) + (-(Real.pi : ℂ)) * Complex.I := by
    rw [critDelay_def]
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_neg, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
  simp

/-- Exact ODE satisfied by the quadratic center corrector:
$\dot{Q}_c(t) = -Q_c(t - \pi/2) - \frac{1}{2} \mathrm{critMode}(c, t - \pi/2)^2$. -/
theorem hasDerivAt_critQuadCorr (c : ℂ) (t : ℝ) :
    HasDerivAt (critQuadCorr c)
      (-critQuadCorr c (t - critDelay) + critQuad (critMode c (t - critDelay))) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ critQ2 * c ^ 2 * Complex.exp (2 * Complex.I * (s : ℂ)))
      (2 * Complex.I * critQ2 * c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))) t := by
    have ht : HasDerivAt (fun s : ℝ ↦ 2 * Complex.I * (s : ℂ)) (2 * Complex.I) t := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul (2 * Complex.I)
    convert (ht.cexp.const_mul (critQ2 * c ^ 2)) using 1
    ring
  have hd_raw := (hasDerivAt_const t (-Complex.normSq c)).add
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hexp).const_mul 2)
  rw [zero_add] at hd_raw
  have hd : HasDerivAt (critQuadCorr c)
      (2 * (2 * Complex.I * critQ2 * c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re) t := by
    refine hd_raw.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    rw [critQuadCorr_def]; rfl
  refine hd.congr_deriv ?_
  have hQdel : critQuadCorr c (t - critDelay) =
      -Complex.normSq c - 2 * (critQ2 * c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re := by
    rw [critQuadCorr_def, exp_two_mul_I_sub_critDelay]
    simp [Complex.neg_re]
    ring
  have hMdel : critMode c (t - critDelay) =
      2 * (-Complex.I * c * Complex.exp (Complex.I * (t : ℂ))).re := by
    rw [critMode_def]
    have harg : Complex.I * ((t - critDelay : ℝ) : ℂ) =
        -Complex.I * (critDelay : ℂ) + Complex.I * (t : ℂ) := by
      push_cast; ring
    rw [harg, Complex.exp_add, exp_neg_I_mul_critDelay]
    congr 2
    ring
  have hquad : critQuad (critMode c (t - critDelay)) =
      -Complex.normSq c + (c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re := by
    rw [critQuad_def, hMdel, two_mul_re_sq]
    set u : ℂ := -Complex.I * c * Complex.exp (Complex.I * (t : ℂ))
    have hexp_ns : Complex.normSq (Complex.exp (Complex.I * (t : ℂ))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, show (Complex.I * (t : ℂ)).re = 0 by simp,
        Real.exp_zero, one_pow]
    have hnu : Complex.normSq u = Complex.normSq c := by
      dsimp [u]
      rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_I, one_mul,
        hexp_ns, mul_one]
    have hu2 : u ^ 2 = -(c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))) := by
      dsimp [u]
      calc (-Complex.I * c * Complex.exp (Complex.I * (t : ℂ))) ^ 2
          = (Complex.I * Complex.I) * c ^ 2 *
              (Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (t : ℂ))) := by ring
        _ = -(c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))) := by
            rw [Complex.I_mul_I, ← Complex.exp_add]
            have h2 : Complex.I * (t : ℂ) + Complex.I * (t : ℂ) = 2 * Complex.I * (t : ℂ) := by
              ring
            rw [h2]; ring
    rw [hnu, hu2, Complex.neg_re]
    ring
  have h2iq : 2 * Complex.I * critQ2 = critQ2 + 1 / 2 := by
    linear_combination critQ2_mul_eq
  have hid_main : 2 * (2 * Complex.I * critQ2 * c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re =
      2 * (critQ2 * c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re +
        (c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re := by
    have hsplit : 2 * Complex.I * critQ2 * c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ)) =
        critQ2 * c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ)) +
          (1 / 2 : ℂ) * (c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))) := by
      rw [h2iq]; ring
    have hhalf : ((1 / 2 : ℂ) * (c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ)))).re =
        (1 / 2 : ℝ) * (c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ))).re := by
      simp [Complex.mul_re]
    rw [hsplit, Complex.add_re, hhalf]
    ring
  rw [hQdel, hquad, hid_main]
  ring

/-- $2\pi$-periodicity of `critQuadCorr c`. -/
theorem critQuadCorr_add_two_pi (c : ℂ) (t : ℝ) :
    critQuadCorr c (t + 2 * Real.pi) = critQuadCorr c t := by
  rw [critQuadCorr_def, critQuadCorr_def]
  have hexp : Complex.exp (2 * Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (2 * Complex.I * (t : ℂ)) := by
    have harg : 2 * Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) =
        2 * Complex.I * (t : ℂ) + ((2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]

/-- Periodicity of `critZ (critQuadCorr c)` under $2\pi m$ ($m \in \mathbb{N}$). -/
theorem critZ_critQuadCorr_add_period (c : ℂ) (t : ℝ) (m : ℕ) :
    critZ (critQuadCorr c) (t + (m : ℝ) * (2 * Real.pi)) = critZ (critQuadCorr c) t := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hstep : critZ (critQuadCorr c) (t + (k : ℝ) * (2 * Real.pi) + 2 * Real.pi) =
        critZ (critQuadCorr c) (t + (k : ℝ) * (2 * Real.pi)) := by
      let u : ℝ := t + (k : ℝ) * (2 * Real.pi)
      change critZ (critQuadCorr c) (u + 2 * Real.pi) = critZ (critQuadCorr c) u
      rw [critZ_def, critZ_def]
      have hexp : Complex.exp (-Complex.I * ((u + 2 * Real.pi : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (u : ℂ)) := by
        have harg : -Complex.I * ((u + 2 * Real.pi : ℝ) : ℂ) =
            -Complex.I * (u : ℂ) + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hint : ∫ s in (u + 2 * Real.pi - critDelay)..(u + 2 * Real.pi),
            Complex.exp (-Complex.I * (s : ℂ)) * (critQuadCorr c s : ℂ) =
          ∫ s in (u - critDelay)..u,
            Complex.exp (-Complex.I * (s : ℂ)) * (critQuadCorr c s : ℂ) := by
        have hcomp := intervalIntegral.integral_comp_add_right
          (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)) * (critQuadCorr c s : ℂ))
          (2 * Real.pi) (a := u - critDelay) (b := u)
        rw [show u - critDelay + 2 * Real.pi = u + 2 * Real.pi - critDelay by ring] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hexp_s : Complex.exp (-Complex.I * ((s + 2 * Real.pi : ℝ) : ℂ)) =
            Complex.exp (-Complex.I * (s : ℂ)) := by
          have harg : -Complex.I * ((s + 2 * Real.pi : ℝ) : ℂ) =
              -Complex.I * (s : ℂ) + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast; ring
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [hexp_s, critQuadCorr_add_two_pi]
      rw [hexp, critQuadCorr_add_two_pi, hint]
    have hrew : t + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
        t + (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
      push_cast; ring
    rw [hrew, hstep, ih]

/-- First-harmonic shift $\eta_1(c, t_0) = -\alpha z[Q_c](t_0)$. -/
noncomputable def critEta1 (c : ℂ) (t₀ : ℝ) : ℂ :=
  -critAlpha * critZ (critQuadCorr c) t₀

/-- Definitional unfolding of `critEta1`. -/
theorem critEta1_def (c : ℂ) (t₀ : ℝ) :
    critEta1 c t₀ = -critAlpha * critZ (critQuadCorr c) t₀ := by rfl

private lemma norm_critAlpha_le_one : ‖critAlpha‖ ≤ 1 := by
  rw [critAlpha_def, norm_inv]
  have hge : 1 ≤ ‖1 + Complex.I * (critDelay : ℂ)‖ := by
    have hsq : 1 ≤ ‖1 + Complex.I * (critDelay : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im]
      nlinarith [sq_nonneg critDelay]
    nlinarith [norm_nonneg (1 + Complex.I * (critDelay : ℂ))]
  exact inv_le_one_of_one_le₀ hge

private lemma norm_critZ_le {f : ℝ → ℝ} {t₀ M : ℝ} (hM : 0 ≤ M)
    (hf_bd : ∀ s ∈ Icc (t₀ - critDelay) t₀, |f s| ≤ M) :
    ‖critZ f t₀‖ ≤ 3 * M := by
  rw [critZ_def]
  have ht₀_mem : t₀ ∈ Icc (t₀ - critDelay) t₀ := ⟨by linarith [critDelay_pos], le_rfl⟩
  have h1 : ‖Complex.exp (-Complex.I * (t₀ : ℂ)) * (f t₀ : ℂ)‖ ≤ M := by
    rw [norm_mul, Complex.norm_exp, show (-Complex.I * (t₀ : ℂ)).re = 0 by simp, Real.exp_zero,
      one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hf_bd t₀ ht₀_mem
  have hint_bd : ‖∫ s in (t₀ - critDelay)..t₀,
      Complex.exp (-Complex.I * (s : ℂ)) * (f s : ℂ)‖ ≤ M * critDelay := by
    have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀ - critDelay) (b := t₀)
      (f := fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)) * (f s : ℂ)) (C := M)
      fun s hs ↦ by
        rw [uIoc_of_le (by linarith [critDelay_pos])] at hs
        rw [norm_mul, Complex.norm_exp, show (-Complex.I * (s : ℂ)).re = 0 by simp, Real.exp_zero,
          one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact hf_bd s ⟨hs.1.le, hs.2⟩
    rwa [show |t₀ - (t₀ - critDelay)| = critDelay by
      rw [show t₀ - (t₀ - critDelay) = critDelay by ring, abs_of_pos critDelay_pos]] at h0
  have h2 : ‖Complex.I * ∫ s in (t₀ - critDelay)..t₀,
      Complex.exp (-Complex.I * (s : ℂ)) * (f s : ℂ)‖ ≤ 2 * M := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hdel_le : critDelay ≤ 2 := by rw [critDelay_def]; linarith [Real.pi_lt_four]
    exact hint_bd.trans ((mul_le_mul_of_nonneg_left hdel_le hM).trans_eq (mul_comm M 2))
  calc ‖Complex.exp (-Complex.I * (t₀ : ℂ)) * (f t₀ : ℂ) + Complex.I * _‖
      ≤ ‖Complex.exp (-Complex.I * (t₀ : ℂ)) * (f t₀ : ℂ)‖ + ‖Complex.I * _‖ := norm_add_le _ _
    _ ≤ M + 2 * M := add_le_add h1 h2
    _ = 3 * M := by ring

/-- Quadratic bound `‖critEta1 c t₀‖ ≤ 6 * ‖c‖ ^ 2`. -/
theorem norm_critEta1_le (c : ℂ) (t₀ : ℝ) : ‖critEta1 c t₀‖ ≤ 6 * ‖c‖ ^ 2 := by
  rw [critEta1_def, neg_mul, norm_neg, norm_mul]
  have hz := norm_critZ_le (f := critQuadCorr c) (t₀ := t₀) (M := 2 * ‖c‖ ^ 2) (by positivity)
    (fun s _ ↦ abs_critQuadCorr_le c s)
  calc ‖critAlpha‖ * ‖critZ (critQuadCorr c) t₀‖
      ≤ 1 * (3 * (2 * ‖c‖ ^ 2)) := mul_le_mul norm_critAlpha_le_one hz (norm_nonneg _) zero_le_one
    _ = 6 * ‖c‖ ^ 2 := by ring

/-- Quadratic Lipschitz bound for `critEta1 c t₀` in `c`. -/
theorem norm_critEta1_sub_le (c₁ c₂ : ℂ) (t₀ : ℝ) :
    ‖critEta1 c₁ t₀ - critEta1 c₂ t₀‖ ≤ 6 * (‖c₁‖ + ‖c₂‖) * ‖c₁ - c₂‖ := by
  have hdiff : critEta1 c₁ t₀ - critEta1 c₂ t₀ =
      -(critAlpha * critZ (fun s ↦ critQuadCorr c₁ s - critQuadCorr c₂ s) t₀) := by
    rw [critEta1_def, critEta1_def, critZ_sub (continuous_critQuadCorr c₁).continuousOn
      (continuous_critQuadCorr c₂).continuousOn]
    ring
  rw [hdiff, norm_neg, norm_mul]
  have hz := norm_critZ_le (f := fun s ↦ critQuadCorr c₁ s - critQuadCorr c₂ s) (t₀ := t₀)
    (M := 2 * (‖c₁‖ + ‖c₂‖) * ‖c₁ - c₂‖) (by positivity)
    (fun s _ ↦ abs_critQuadCorr_sub_le c₁ c₂ s)
  calc ‖critAlpha‖ * ‖critZ (fun s ↦ critQuadCorr c₁ s - critQuadCorr c₂ s) t₀‖
      ≤ 1 * (3 * (2 * (‖c₁‖ + ‖c₂‖) * ‖c₁ - c₂‖)) :=
        mul_le_mul norm_critAlpha_le_one hz (norm_nonneg _) zero_le_one
    _ = 6 * (‖c₁‖ + ‖c₂‖) * ‖c₁ - c₂‖ := by ring

/-- Normal-form quadratic approximation around `(c, t₀)`:
`critMode c t + critQuadCorr c t + critMode (critEta1 c t₀) t`. -/
noncomputable def critApprox (c : ℂ) (t₀ t : ℝ) : ℝ :=
  critMode c t + critQuadCorr c t + critMode (critEta1 c t₀) t

/-- Definitional unfolding of `critApprox`. -/
theorem critApprox_def (c : ℂ) (t₀ t : ℝ) :
    critApprox c t₀ t = critMode c t + critQuadCorr c t + critMode (critEta1 c t₀) t := by rfl

/-- Remainder `v t - critApprox (critAlpha * critZ v t₀) t₀ t`. -/
noncomputable def critRemCurve (v : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  v t - critApprox (critAlpha * critZ v t₀) t₀ t

/-- Definitional unfolding of `critRemCurve`. -/
theorem critRemCurve_def (v : ℝ → ℝ) (t₀ t : ℝ) :
    critRemCurve v t₀ t = v t - critApprox (critAlpha * critZ v t₀) t₀ t := by rfl

/-- Bound `|critMode c t| ≤ 2 * ‖c‖`. -/
theorem abs_critMode_le (c : ℂ) (t : ℝ) : |critMode c t| ≤ 2 * ‖c‖ := by
  rw [critMode_def, abs_mul, abs_of_pos zero_lt_two]
  have hre := Complex.abs_re_le_norm (c * Complex.exp (Complex.I * (t : ℂ)))
  rw [norm_mul, Complex.norm_exp, show (Complex.I * (t : ℂ)).re = 0 by simp, Real.exp_zero,
    mul_one] at hre
  exact mul_le_mul_of_nonneg_left hre zero_le_two

/-- Bound `|critApprox c t₀ t| ≤ 2 * ‖c‖ + 14 * ‖c‖ ^ 2`. -/
theorem abs_critApprox_le (c : ℂ) (t₀ t : ℝ) :
    |critApprox c t₀ t| ≤ 2 * ‖c‖ + 14 * ‖c‖ ^ 2 := by
  rw [critApprox_def]
  have h1 := abs_critMode_le c t
  have h2 := abs_critQuadCorr_le c t
  have h30 := norm_critEta1_le c t₀
  have h31 := abs_critMode_le (critEta1 c t₀) t
  have h3 : |critMode (critEta1 c t₀) t| ≤ 12 * ‖c‖ ^ 2 := by linarith
  calc |critMode c t + critQuadCorr c t + critMode (critEta1 c t₀) t|
      ≤ |critMode c t + critQuadCorr c t| + |critMode (critEta1 c t₀) t| := abs_add_le _ _
    _ ≤ |critMode c t| + |critQuadCorr c t| + |critMode (critEta1 c t₀) t| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 2 * ‖c‖ + 14 * ‖c‖ ^ 2 := by linarith

/-- Difference bound for `critApprox` across `c₁, c₂` at fixed `(t₀, t)`. -/
theorem abs_critApprox_sub_le (c₁ c₂ : ℂ) (t₀ t : ℝ) :
    |critApprox c₁ t₀ t - critApprox c₂ t₀ t| ≤
      2 * ‖c₁ - c₂‖ + 14 * (‖c₁‖ + ‖c₂‖) * ‖c₁ - c₂‖ := by
  rw [critApprox_def, critApprox_def]
  have hm1 : critMode c₁ t - critMode c₂ t = critMode (c₁ - c₂) t := by
    rw [critMode_def, critMode_def, critMode_def, sub_mul, Complex.sub_re]; ring
  have hm2 : critMode (critEta1 c₁ t₀) t - critMode (critEta1 c₂ t₀) t =
      critMode (critEta1 c₁ t₀ - critEta1 c₂ t₀) t := by
    rw [critMode_def, critMode_def, critMode_def, sub_mul, Complex.sub_re]; ring
  have hrew : (critMode c₁ t + critQuadCorr c₁ t + critMode (critEta1 c₁ t₀) t) -
      (critMode c₂ t + critQuadCorr c₂ t + critMode (critEta1 c₂ t₀) t) =
      (critMode c₁ t - critMode c₂ t) + (critQuadCorr c₁ t - critQuadCorr c₂ t) +
        (critMode (critEta1 c₁ t₀) t - critMode (critEta1 c₂ t₀) t) := by ring
  rw [hrew, hm1, hm2]
  have b1 := abs_critMode_le (c₁ - c₂) t
  have b2 := abs_critQuadCorr_sub_le c₁ c₂ t
  have b30 := norm_critEta1_sub_le c₁ c₂ t₀
  have b31 := abs_critMode_le (critEta1 c₁ t₀ - critEta1 c₂ t₀) t
  have b3 : |critMode (critEta1 c₁ t₀ - critEta1 c₂ t₀) t| ≤ 12 * (‖c₁‖ + ‖c₂‖) * ‖c₁ - c₂‖ := by
    linarith
  calc |critMode (c₁ - c₂) t + (critQuadCorr c₁ t - critQuadCorr c₂ t) +
        critMode (critEta1 c₁ t₀ - critEta1 c₂ t₀) t|
      ≤ |critMode (c₁ - c₂) t + (critQuadCorr c₁ t - critQuadCorr c₂ t)| +
          |critMode (critEta1 c₁ t₀ - critEta1 c₂ t₀) t| := abs_add_le _ _
    _ ≤ |critMode (c₁ - c₂) t| + |critQuadCorr c₁ t - critQuadCorr c₂ t| +
          |critMode (critEta1 c₁ t₀ - critEta1 c₂ t₀) t| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 2 * ‖c₁ - c₂‖ + 14 * (‖c₁‖ + ‖c₂‖) * ‖c₁ - c₂‖ := by linarith

/-- Decomposition of `critRemCurve v t₀ t` into `critMode` increment and `critW` on
`ṽ := v - critQuadCorr c₀`. -/
theorem critRemCurve_eq {v : ℝ → ℝ} {t₀ t : ℝ}
    (hv₀_cont : ContinuousOn v (Icc (t₀ - critDelay) t₀)) :
    let c₀ : ℂ := critAlpha * critZ v t₀
    let vtilde : ℝ → ℝ := fun s ↦ v s - critQuadCorr c₀ s
    critRemCurve v t₀ t =
      critMode (critAlpha * critZ vtilde t - critAlpha * critZ vtilde t₀) t + critW vtilde t := by
  intro c₀ vtilde
  have hQ₀_cont : ContinuousOn (critQuadCorr c₀) (Icc (t₀ - critDelay) t₀) :=
    (continuous_critQuadCorr c₀).continuousOn
  have hZ0 : critZ vtilde t₀ = critZ v t₀ - critZ (critQuadCorr c₀) t₀ :=
    critZ_sub hv₀_cont hQ₀_cont
  have hW : critW vtilde t =
      v t - critQuadCorr c₀ t -
        2 * (critAlpha * Complex.exp (Complex.I * (t : ℂ)) * critZ vtilde t).re :=
    critW_def vtilde t
  have hm_sub : critMode (critAlpha * critZ vtilde t - critAlpha * critZ vtilde t₀) t =
      2 * (critAlpha * Complex.exp (Complex.I * (t : ℂ)) * critZ vtilde t).re -
        critMode (critAlpha * critZ vtilde t₀) t := by
    rw [critMode_def, critMode_def, sub_mul, Complex.sub_re]
    have heq : (critAlpha * critZ vtilde t * Complex.exp (Complex.I * (t : ℂ))).re =
        (critAlpha * Complex.exp (Complex.I * (t : ℂ)) * critZ vtilde t).re := by
      congr 1; ring
    linarith
  have hc₀_split : critAlpha * critZ vtilde t₀ = c₀ + critEta1 c₀ t₀ := by
    rw [hZ0, critEta1_def]
    dsimp [c₀]
    ring
  have hm_split : critMode (critAlpha * critZ vtilde t₀) t =
      critMode c₀ t + critMode (critEta1 c₀ t₀) t := by
    rw [hc₀_split, critMode_def, critMode_def, critMode_def, add_mul, Complex.add_re]
    ring
  rw [critRemCurve_def, critApprox_def, hm_sub, hm_split, hW]
  dsimp [vtilde, c₀]
  ring

/-- Value of `critRemCurve` at `t₀`: `critRemCurve v t₀ t₀ = critW (v - critQuadCorr c₀) t₀`. -/
theorem critRemCurve_self {v : ℝ → ℝ} {t₀ : ℝ}
    (hv₀_cont : ContinuousOn v (Icc (t₀ - critDelay) t₀)) :
    let c₀ : ℂ := critAlpha * critZ v t₀
    critRemCurve v t₀ t₀ = critW (fun s ↦ v s - critQuadCorr c₀ s) t₀ := by
  intro c₀
  have h := critRemCurve_eq hv₀_cont (t := t₀)
  simp only at h
  rw [h, sub_self, critMode_def, zero_mul, Complex.zero_re, mul_zero, zero_add]

/-- Identity connecting the `critW_shift_eq` initial segment `h₀` of
`ṽ := v - critQuadCorr (critAlpha * critZ v t₀)` with `critRemCurve v t₀`. -/
theorem critRemCurve_eq_shift_init {v : ℝ → ℝ} {t₀ s : ℝ}
    (hv₀_cont : ContinuousOn v (Icc (t₀ - critDelay) t₀)) :
    let c₀ : ℂ := critAlpha * critZ v t₀
    let vtilde : ℝ → ℝ := fun r ↦ v r - critQuadCorr c₀ r
    vtilde s - critMode (critAlpha * critZ vtilde t₀) s = critRemCurve v t₀ s := by
  intro c₀ vtilde
  have hQ₀_cont : ContinuousOn (critQuadCorr c₀) (Icc (t₀ - critDelay) t₀) :=
    (continuous_critQuadCorr c₀).continuousOn
  have hZ0 : critZ vtilde t₀ = critZ v t₀ - critZ (critQuadCorr c₀) t₀ :=
    critZ_sub hv₀_cont hQ₀_cont
  have hc₀_split : critAlpha * critZ vtilde t₀ = c₀ + critEta1 c₀ t₀ := by
    rw [hZ0, critEta1_def]
    dsimp [c₀]
    ring
  have hm_split : critMode (critAlpha * critZ vtilde t₀) s =
      critMode c₀ s + critMode (critEta1 c₀ t₀) s := by
    rw [hc₀_split, critMode_def, critMode_def, critMode_def, add_mul, Complex.add_re]
    ring
  rw [hm_split, critRemCurve_def, critApprox_def]
  dsimp [vtilde, c₀]
  ring

end QuadraticCorrector

/-! ### 3. Resonant Cubic Integral and First Lyapunov Coefficient -/

section ResonantHopfIntegral

/-- First Lyapunov / Hopf cubic coefficient
$\beta_{21} = \alpha \cdot \frac{1 - 3i}{5} = \frac{1 - 3i}{5(1 + i\pi/2)}$. -/
noncomputable def critHopfCoeff : ℂ := critAlpha * ((1 - 3 * Complex.I) / 5)

/-- Definitional unfolding of `critHopfCoeff`. -/
theorem critHopfCoeff_def : critHopfCoeff = critAlpha * ((1 - 3 * Complex.I) / 5) := by rfl

/-- Exact closed form $\mathrm{Re}(\beta_{21}) = \frac{2 - 3\pi}{10(1 + \pi^2 / 4)}$. -/
theorem critHopfCoeff_re_eq :
    critHopfCoeff.re = (2 - 3 * Real.pi) / (10 * (1 + Real.pi ^ 2 / 4)) := by
  have halpha : critAlpha = (1 - Complex.I * (critDelay : ℂ)) /
      ((1 + critDelay ^ 2 : ℝ) : ℂ) := by
    rw [critAlpha_def]
    refine eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (by positivity)) ?_
    calc (1 + Complex.I * (critDelay : ℂ))⁻¹ * ((1 + critDelay ^ 2 : ℝ) : ℂ)
        = (1 + Complex.I * (critDelay : ℂ))⁻¹ *
            ((1 + Complex.I * (critDelay : ℂ)) * (1 - Complex.I * (critDelay : ℂ))) := by
            congr 1
            have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
            calc ((1 + critDelay ^ 2 : ℝ) : ℂ)
                = 1 - (Complex.I * Complex.I) * (critDelay : ℂ) ^ 2 := by
                    rw [hI2]; push_cast; ring
              _ = (1 + Complex.I * (critDelay : ℂ)) * (1 - Complex.I * (critDelay : ℂ)) := by ring
      _ = 1 - Complex.I * (critDelay : ℂ) := by
          rw [← mul_assoc, inv_mul_cancel₀ one_add_I_mul_critDelay_ne_zero, one_mul]
  rw [critHopfCoeff_def, halpha, div_mul_div_comm,
    show ((1 + critDelay ^ 2 : ℝ) : ℂ) * 5 = (((1 + critDelay ^ 2) * 5 : ℝ) : ℂ) by
      push_cast; ring, Complex.div_ofReal_re]
  have hre : ((1 - Complex.I * (critDelay : ℂ)) * (1 - 3 * Complex.I)).re =
      1 - 3 * critDelay := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [hre, critDelay_def]
  have hden : (1 + (Real.pi / 2) ^ 2) * 5 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Supercriticality: $\mathrm{Re}(\beta_{21}) < 0$. -/
theorem critHopfCoeff_re_neg : critHopfCoeff.re < 0 := by
  rw [critHopfCoeff_re_eq]
  have hnum : 2 - 3 * Real.pi < 0 := by linarith [Real.pi_gt_three]
  have hden : 0 < 10 * (1 + Real.pi ^ 2 / 4) := by positivity
  exact div_neg_of_neg_of_pos hnum hden

private lemma integral_exp_int_mul_I_period {k : ℤ} (hk : k ≠ 0) (m : ℕ) (a : ℝ) :
    ∫ t in a..(a + (m : ℝ) * (2 * Real.pi)),
      Complex.exp ((k : ℂ) * Complex.I * (t : ℂ)) = 0 := by
  have hkI : (k : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
  rw [integral_exp_mul_complex hkI]
  have hper : Complex.exp ((k : ℂ) * Complex.I * ((a + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.exp ((k : ℂ) * Complex.I * (a : ℂ)) := by
    have harg : (k : ℂ) * Complex.I * ((a + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        (k : ℂ) * Complex.I * (a : ℂ) + ((k * (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hper, sub_self, zero_div]

private lemma critMode_sub_critDelay_ofReal (c : ℂ) (t : ℝ) :
    (critMode c (t - critDelay) : ℂ) =
      (-Complex.I * c) * Complex.exp (Complex.I * (t : ℂ)) +
        (Complex.I * starRingEnd ℂ c) * Complex.exp (-Complex.I * (t : ℂ)) := by
  rw [critMode_ofReal_eq]
  have h1 : Complex.exp (Complex.I * ((t - critDelay : ℝ) : ℂ)) =
      -Complex.I * Complex.exp (Complex.I * (t : ℂ)) := by
    have harg : Complex.I * ((t - critDelay : ℝ) : ℂ) =
        -Complex.I * (critDelay : ℂ) + Complex.I * (t : ℂ) := by push_cast; ring
    rw [harg, Complex.exp_add, exp_neg_I_mul_critDelay]
  have h2 : Complex.exp (-Complex.I * ((t - critDelay : ℝ) : ℂ)) =
      Complex.I * Complex.exp (-Complex.I * (t : ℂ)) := by
    have harg : -Complex.I * ((t - critDelay : ℝ) : ℂ) =
        Complex.I * (critDelay : ℂ) + -Complex.I * (t : ℂ) := by push_cast; ring
    rw [harg, Complex.exp_add, exp_I_mul_critDelay]
  rw [h1, h2]
  ring

private lemma critQuadCorr_sub_critDelay_ofReal (c : ℂ) (t : ℝ) :
    (critQuadCorr c (t - critDelay) : ℂ) =
      -((Complex.normSq c : ℝ) : ℂ) -
        critQ2 * c ^ 2 * Complex.exp (2 * Complex.I * (t : ℂ)) -
        starRingEnd ℂ critQ2 * (starRingEnd ℂ c) ^ 2 *
          Complex.exp (-2 * Complex.I * (t : ℂ)) := by
  rw [critQuadCorr_ofReal_eq, exp_two_mul_I_sub_critDelay]
  have h2neg : Complex.exp (-2 * Complex.I * ((t - critDelay : ℝ) : ℂ)) =
      -Complex.exp (-2 * Complex.I * (t : ℂ)) := by
    have harg : -2 * Complex.I * ((t - critDelay : ℝ) : ℂ) =
        -2 * Complex.I * (t : ℂ) + (Real.pi : ℂ) * Complex.I := by
      rw [critDelay_def]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi, Real.sin_pi]
    simp
  rw [h2neg]
  ring

/-- Exact evaluation of the $2\pi m$-period resonant cubic forcing integral:
$$\int_{a}^{a + 2\pi m} \alpha e^{-it}\Bigl(-u_1(c, t - \tfrac{\pi}{2}) Q_c(t - \tfrac{\pi}{2}) -
u_1(c, t - \tfrac{\pi}{2}) u_1(\eta_1, t - \tfrac{\pi}{2}) - \tfrac{1}{6} u_1(c, t -
\tfrac{\pi}{2})^3\Bigr)\,dt = 2\pi m\,\beta_{21}\,c\,|c|^2.$$ -/
theorem integral_critResonantCubic (c η₁ : ℂ) (m : ℕ) (a : ℝ) :
    ∫ t in a..(a + (m : ℝ) * (2 * Real.pi)),
      critAlpha * Complex.exp (-Complex.I * (t : ℂ)) *
        ((-critMode c (t - critDelay) * critQuadCorr c (t - critDelay) -
          critMode c (t - critDelay) * critMode η₁ (t - critDelay) +
          critCubic (critMode c (t - critDelay)) : ℝ) : ℂ) =
      ((m : ℝ) * (2 * Real.pi) : ℂ) * critHopfCoeff * c * ((Complex.normSq c : ℝ) : ℂ) := by
  let E : ℤ → ℝ → ℂ := fun k t ↦ Complex.exp ((k : ℂ) * Complex.I * (t : ℂ))
  have hE_mul : ∀ k₁ k₂ : ℤ, ∀ t : ℝ, E k₁ t * E k₂ t = E (k₁ + k₂) t := fun k₁ k₂ t ↦ by
    dsimp [E]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hE_0 : ∀ t : ℝ, E 0 t = 1 := fun t ↦ by dsimp [E]; simp
  have hEm1 : ∀ t : ℝ, Complex.exp (-Complex.I * (t : ℂ)) = E (-1) t := fun t ↦ by
    dsimp [E]; simp
  have hE1 : ∀ t : ℝ, Complex.exp (Complex.I * (t : ℂ)) = E 1 t := fun t ↦ by
    dsimp [E]; simp
  have hE2 : ∀ t : ℝ, Complex.exp (2 * Complex.I * (t : ℂ)) = E 2 t := fun t ↦ by
    dsimp [E]; push_cast; rfl
  have hEm2 : ∀ t : ℝ, Complex.exp (-2 * Complex.I * (t : ℂ)) = E (-2) t := fun t ↦ by
    dsimp [E]; push_cast; ring_nf
  let c0 : ℂ := ((1 - 3 * Complex.I) / 5) * c * ((Complex.normSq c : ℝ) : ℂ)
  let c1 : ℂ := c * η₁
  let cm1 : ℂ := -(c * starRingEnd ℂ η₁ + starRingEnd ℂ c * η₁)
  let c2 : ℂ := (-Complex.I * critQ2 - Complex.I / 6) * c ^ 3
  let cm2 : ℂ :=
    (Complex.I / 2 - Complex.I * starRingEnd ℂ critQ2) *
      starRingEnd ℂ c * ((Complex.normSq c : ℝ) : ℂ)
  let cm3 : ℂ := starRingEnd ℂ c * starRingEnd ℂ η₁
  let cm4 : ℂ := (Complex.I * starRingEnd ℂ critQ2 + Complex.I / 6) * (starRingEnd ℂ c) ^ 3
  have hq : critQ2 = (-1 - 2 * Complex.I) / 10 := critQ2_def
  have hns : c * starRingEnd ℂ c = ((Complex.normSq c : ℝ) : ℂ) := Complex.mul_conj c
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hintegrand : ∀ t : ℝ,
      Complex.exp (-Complex.I * (t : ℂ)) *
        ((-critMode c (t - critDelay) * critQuadCorr c (t - critDelay) -
          critMode c (t - critDelay) * critMode η₁ (t - critDelay) +
          critCubic (critMode c (t - critDelay)) : ℝ) : ℂ) =
      c0 + c1 * E 1 t + cm1 * E (-1) t + c2 * E 2 t + cm2 * E (-2) t + cm3 * E (-3) t +
        cm4 * E (-4) t := by
    intro t
    push_cast
    rw [critCubic_def]
    push_cast
    rw [critMode_sub_critDelay_ofReal c t, critMode_sub_critDelay_ofReal η₁ t,
      critQuadCorr_sub_critDelay_ofReal c t, hEm1, hE1, hE2, hEm2]
    set u := -Complex.I * c
    set u' := Complex.I * starRingEnd ℂ c
    set v1 := -Complex.I * η₁
    set v1' := Complex.I * starRingEnd ℂ η₁
    set q0 := ((Complex.normSq c : ℝ) : ℂ)
    set q2 := critQ2 * c ^ 2
    set q2' := starRingEnd ℂ critQ2 * (starRingEnd ℂ c) ^ 2
    have hE_p1 : E (-1) t * E 1 t = 1 := by rw [hE_mul]; simpa using hE_0 t
    have hE_1p1 : E (-1) t * (E 1 t * E 1 t) = E 1 t := by
      rw [hE_mul, hE_mul]; norm_num
    have hE_m1 : E (-1) t * (E 1 t * E (-1) t) = E (-1) t := by
      rw [hE_mul, hE_mul]; norm_num
    have hE_2 : E (-1) t * (E 1 t * E 2 t) = E 2 t := by
      rw [hE_mul, hE_mul]; norm_num
    have hE_m2a : E (-1) t * (E 1 t * E (-2) t) = E (-2) t := by
      rw [hE_mul, hE_mul]; norm_num
    have hE_m2b : E (-1) t * E (-1) t = E (-2) t := by
      rw [hE_mul]; norm_num
    have hE_0b : E (-1) t * (E (-1) t * E 2 t) = 1 := by
      rw [hE_mul, hE_mul]; simpa using hE_0 t
    have hE_m4 : E (-1) t * (E (-1) t * E (-2) t) = E (-4) t := by
      rw [hE_mul, hE_mul]; norm_num
    have hE_m3 : E (-1) t * (E (-1) t * E (-1) t) = E (-3) t := by
      rw [hE_mul, hE_mul]; norm_num
    have hE_c3a : E (-1) t * E 1 t ^ 3 = E 2 t := by
      rw [pow_three, hE_mul, hE_mul, hE_mul]; norm_num
    have hE_c3b : E (-1) t * (E 1 t ^ 2 * E (-1) t) = 1 := by
      rw [sq, hE_mul, hE_mul, hE_mul]; simpa using hE_0 t
    have hE_c3c : E (-1) t * (E 1 t * E (-1) t ^ 2) = E (-2) t := by
      rw [sq, hE_mul, hE_mul, hE_mul]; norm_num
    have hE_c3d : E (-1) t * E (-1) t ^ 3 = E (-4) t := by
      rw [pow_three, hE_mul, hE_mul, hE_mul]; norm_num
    have hpart1 : E (-1) t *
        (-(u * E 1 t + u' * E (-1) t) * (-q0 - q2 * E 2 t - q2' * E (-2) t)) =
        u * q0 * (E (-1) t * E 1 t) + u * q2 * (E (-1) t * (E 1 t * E 2 t)) +
        u * q2' * (E (-1) t * (E 1 t * E (-2) t)) + u' * q0 * (E (-1) t * E (-1) t) +
        u' * q2 * (E (-1) t * (E (-1) t * E 2 t)) +
        u' * q2' * (E (-1) t * (E (-1) t * E (-2) t)) := by ring
    have hpart2 : E (-1) t *
        (-((u * E 1 t + u' * E (-1) t) * (v1 * E 1 t + v1' * E (-1) t))) =
        -(u * v1) * (E (-1) t * (E 1 t * E 1 t)) -
        (u * v1' + u' * v1) * (E (-1) t * (E 1 t * E (-1) t)) -
        (u' * v1') * (E (-1) t * (E (-1) t * E (-1) t)) := by ring
    have hpart3 : E (-1) t * (-(1 / 6 : ℂ) * (u * E 1 t + u' * E (-1) t) ^ 3) =
        -(u ^ 3 / 6) * (E (-1) t * E 1 t ^ 3) -
        (u ^ 2 * u' / 2) * (E (-1) t * (E 1 t ^ 2 * E (-1) t)) -
        (u * u' ^ 2 / 2) * (E (-1) t * (E 1 t * E (-1) t ^ 2)) -
        (u' ^ 3 / 6) * (E (-1) t * E (-1) t ^ 3) := by ring
    have hdist : E (-1) t *
        (-(u * E 1 t + u' * E (-1) t) * (-q0 - q2 * E 2 t - q2' * E (-2) t) -
          (u * E 1 t + u' * E (-1) t) * (v1 * E 1 t + v1' * E (-1) t) +
          -(1 / 6 : ℂ) * (u * E 1 t + u' * E (-1) t) ^ 3) =
        (E (-1) t * (-(u * E 1 t + u' * E (-1) t) * (-q0 - q2 * E 2 t - q2' * E (-2) t))) +
        (E (-1) t * (-((u * E 1 t + u' * E (-1) t) * (v1 * E 1 t + v1' * E (-1) t)))) +
        (E (-1) t * (-(1 / 6 : ℂ) * (u * E 1 t + u' * E (-1) t) ^ 3)) := by ring
    rw [hdist, hpart1, hpart2, hpart3, hE_p1, hE_1p1, hE_m1, hE_2, hE_m2a, hE_0b, hE_m4, hE_m3,
      hE_m2b, hE_c3a, hE_c3b, hE_c3c, hE_c3d]
    have hE0_comb : u * q0 + u' * q2 - u ^ 2 * u' / 2 = c0 := by
      dsimp only [c0, u, u', q2, q0]
      calc (-Complex.I * c) * ((Complex.normSq c : ℝ) : ℂ) +
            (Complex.I * starRingEnd ℂ c) * (critQ2 * c ^ 2) -
            (-Complex.I * c) ^ 2 * (Complex.I * starRingEnd ℂ c) / 2
          = Complex.I * critQ2 * c * (c * starRingEnd ℂ c) -
              Complex.I * c * ((Complex.normSq c : ℝ) : ℂ) -
              (Complex.I * Complex.I) * Complex.I * c * (c * starRingEnd ℂ c) / 2 := by ring
        _ = (Complex.I * ((-1 - 2 * Complex.I) / 10) - Complex.I + Complex.I / 2) * c *
              ((Complex.normSq c : ℝ) : ℂ) := by rw [hq, hns, hI2]; ring
        _ = (-Complex.I / 10 - (Complex.I * Complex.I) / 5 - Complex.I / 2) * c *
              ((Complex.normSq c : ℝ) : ℂ) := by ring
        _ = ((1 - 3 * Complex.I) / 5) * c * ((Complex.normSq c : ℝ) : ℂ) := by
              rw [hI2]; ring
    have hEp1_comb : -(u * v1) = c1 := by
      dsimp only [c1, u, v1]
      calc -((-Complex.I * c) * (-Complex.I * η₁)) = -(Complex.I * Complex.I) * c * η₁ := by ring
        _ = c * η₁ := by rw [hI2]; ring
    have hEm1_comb : -(u * v1' + u' * v1) = cm1 := by
      dsimp only [cm1, u, u', v1, v1']
      calc -((-Complex.I * c) * (Complex.I * starRingEnd ℂ η₁) +
            (Complex.I * starRingEnd ℂ c) * (-Complex.I * η₁))
          = (Complex.I * Complex.I) * (c * starRingEnd ℂ η₁ + starRingEnd ℂ c * η₁) := by ring
        _ = -(c * starRingEnd ℂ η₁ + starRingEnd ℂ c * η₁) := by rw [hI2]; ring
    have hE2_comb : u * q2 - u ^ 3 / 6 = c2 := by
      dsimp only [c2, u, q2]
      calc (-Complex.I * c) * (critQ2 * c ^ 2) - (-Complex.I * c) ^ 3 / 6
          = -Complex.I * critQ2 * c ^ 3 + (Complex.I * Complex.I) * Complex.I / 6 * c ^ 3 := by
              ring
        _ = (-Complex.I * critQ2 - Complex.I / 6) * c ^ 3 := by rw [hI2]; ring
    have hEm2_comb : u * q2' + u' * q0 - u * u' ^ 2 / 2 = cm2 := by
      dsimp only [cm2, u, u', q2', q0]
      calc (-Complex.I * c) * (starRingEnd ℂ critQ2 * (starRingEnd ℂ c) ^ 2) +
            (Complex.I * starRingEnd ℂ c) * ((Complex.normSq c : ℝ) : ℂ) -
            (-Complex.I * c) * (Complex.I * starRingEnd ℂ c) ^ 2 / 2
          = -Complex.I * starRingEnd ℂ critQ2 * (c * starRingEnd ℂ c) * starRingEnd ℂ c +
              Complex.I * starRingEnd ℂ c * ((Complex.normSq c : ℝ) : ℂ) +
              (Complex.I * Complex.I) * Complex.I *
                (c * starRingEnd ℂ c) * starRingEnd ℂ c / 2 := by ring
        _ = (Complex.I / 2 - Complex.I * starRingEnd ℂ critQ2) *
              starRingEnd ℂ c * ((Complex.normSq c : ℝ) : ℂ) := by rw [hns, hI2]; ring
    have hEm3_comb : -(u' * v1') = cm3 := by
      dsimp only [cm3, u', v1']
      calc -((Complex.I * starRingEnd ℂ c) * (Complex.I * starRingEnd ℂ η₁))
          = -(Complex.I * Complex.I) * (starRingEnd ℂ c * starRingEnd ℂ η₁) := by ring
        _ = starRingEnd ℂ c * starRingEnd ℂ η₁ := by rw [hI2]; ring
    have hEm4_comb : u' * q2' - u' ^ 3 / 6 = cm4 := by
      dsimp only [cm4, u', q2']
      calc (Complex.I * starRingEnd ℂ c) * (starRingEnd ℂ critQ2 * (starRingEnd ℂ c) ^ 2) -
            (Complex.I * starRingEnd ℂ c) ^ 3 / 6
          = Complex.I * starRingEnd ℂ critQ2 * (starRingEnd ℂ c) ^ 3 -
              (Complex.I * Complex.I) * Complex.I / 6 * (starRingEnd ℂ c) ^ 3 := by ring
        _ = (Complex.I * starRingEnd ℂ critQ2 + Complex.I / 6) * (starRingEnd ℂ c) ^ 3 := by
              rw [hI2]; ring
    linear_combination hE0_comb + E 1 t * hEp1_comb + E (-1) t * hEm1_comb +
      E 2 t * hE2_comb + E (-2) t * hEm2_comb + E (-3) t * hEm3_comb + E (-4) t * hEm4_comb
  have hi : ∀ (k : ℤ) (coeff : ℂ), IntervalIntegrable (fun t : ℝ ↦ coeff * E k t)
      volume a (a + (m : ℝ) * (2 * Real.pi)) := fun k coeff ↦
    Continuous.intervalIntegrable (by dsimp [E]; fun_prop) _ _
  have hzero : ∀ {k : ℤ} (hk : k ≠ 0) (coeff : ℂ),
      ∫ t in a..(a + (m : ℝ) * (2 * Real.pi)), coeff * E k t = 0 := fun hk coeff ↦ by
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I_period hk m a, mul_zero]
  have hconst_int : ∫ _t in a..(a + (m : ℝ) * (2 * Real.pi)), c0 =
      ((m : ℝ) * (2 * Real.pi) : ℂ) * c0 := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left, Complex.real_smul]
    push_cast; ring
  have hint_sum : ∫ t in a..(a + (m : ℝ) * (2 * Real.pi)),
      (c0 + c1 * E 1 t + cm1 * E (-1) t + c2 * E 2 t + cm2 * E (-2) t + cm3 * E (-3) t +
        cm4 * E (-4) t) = ((m : ℝ) * (2 * Real.pi) : ℂ) * c0 := by
    have h0c : IntervalIntegrable (fun _ : ℝ ↦ c0) volume a (a + (m : ℝ) * (2 * Real.pi)) :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_add
        ((((((h0c.add (hi 1 c1)).add (hi (-1) cm1)).add (hi 2 c2)).add (hi (-2) cm2)).add
          (hi (-3) cm3))) (hi (-4) cm4),
      intervalIntegral.integral_add
        (((((h0c.add (hi 1 c1)).add (hi (-1) cm1)).add (hi 2 c2)).add (hi (-2) cm2)))
        (hi (-3) cm3),
      intervalIntegral.integral_add
        ((((h0c.add (hi 1 c1)).add (hi (-1) cm1)).add (hi 2 c2))) (hi (-2) cm2),
      intervalIntegral.integral_add
        (((h0c.add (hi 1 c1)).add (hi (-1) cm1))) (hi 2 c2),
      intervalIntegral.integral_add (h0c.add (hi 1 c1)) (hi (-1) cm1),
      intervalIntegral.integral_add h0c (hi 1 c1),
      hconst_int, hzero (by norm_num) c1, hzero (by norm_num) cm1, hzero (by norm_num) c2,
      hzero (by norm_num) cm2, hzero (by norm_num) cm3, hzero (by norm_num) cm4]
    ring
  calc ∫ t in a..(a + (m : ℝ) * (2 * Real.pi)),
        critAlpha * Complex.exp (-Complex.I * (t : ℂ)) *
          ((-critMode c (t - critDelay) * critQuadCorr c (t - critDelay) -
            critMode c (t - critDelay) * critMode η₁ (t - critDelay) +
            critCubic (critMode c (t - critDelay)) : ℝ) : ℂ)
      = ∫ t in a..(a + (m : ℝ) * (2 * Real.pi)),
          critAlpha * (c0 + c1 * E 1 t + cm1 * E (-1) t + c2 * E 2 t + cm2 * E (-2) t +
            cm3 * E (-3) t + cm4 * E (-4) t) := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [mul_assoc, hintegrand t]
    _ = critAlpha * ∫ t in a..(a + (m : ℝ) * (2 * Real.pi)),
          (c0 + c1 * E 1 t + cm1 * E (-1) t + c2 * E 2 t + cm2 * E (-2) t + cm3 * E (-3) t +
            cm4 * E (-4) t) := intervalIntegral.integral_const_mul critAlpha _
    _ = critAlpha * (((m : ℝ) * (2 * Real.pi) : ℂ) * c0) := by rw [hint_sum]
    _ = ((m : ℝ) * (2 * Real.pi) : ℂ) * critHopfCoeff * c * ((Complex.normSq c : ℝ) : ℂ) := by
          dsimp only [c0]
          rw [critHopfCoeff_def]
          ring

end ResonantHopfIntegral

end Papers.arxiv_2606_20685
