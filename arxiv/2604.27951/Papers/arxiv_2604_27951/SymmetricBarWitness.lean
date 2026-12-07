module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Flin, "Stationary Distribution of
   Brownian Motion in the Half-Plane with Two-sided Reflections", arXiv:2604.27951,
   https://arxiv.org/abs/2604.27951. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27951.SymmetricDensityLaplace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Non-Vacuity Witness for `IsBasicAdjointMeasureTriple` (Symmetric Case)

This module proves that the explicit symmetric stationary triple
`(symmetricStationaryMeasure, symmetricLateralMeasurePos, symmetricLateralMeasureNeg)`
for $(\mu_1, \mu_2, r_+, r_-) = (0, -1, -1, 1)$ satisfies the $C_b^2(\mathbb{H}_+)$ Basic Adjoint
Relationship `IsBasicAdjointMeasureTriple (-1) 1 0 (-1)`, establishing non-vacuity of
`IsBasicAdjointMeasureTriple` and complementing the uniqueness theorem
`symmetric_bar_measure_unique`.

## Proof strategy

On the open upper half-plane $\{v > 0\}$, with $r = \sqrt{u^2 + v^2}$ and $s = \sqrt{r + v}$,
the explicit density $\pi(u, v) = \pi^{-1/2} \frac{s}{r} e^{-r - v}$ admits the smooth harmonic-like
conjugate flux $H(u, v) = \pi^{-1/2} \frac{u}{r s} e^{-r - v}$ satisfying the exact first-order
identities
$$\partial_v H = \partial_u \pi, \qquad \partial_u H = -(\partial_v \pi + 2\pi).$$
Integrating by parts once in $u \in \mathbb{R}$ and once in $v \in (\varepsilon, \infty)$ for
$\varepsilon > 0$ using Clairaut's theorem ($f_{uv} = f_{vu}$) cancels all interior terms and
yields the exact strip identity
$$\iint_{v > \varepsilon} \bigl(\tfrac{1}{2}(f_{uu} + f_{vv}) - f_v\bigr)\pi\,du\,dv
  + \frac{1}{2}\int_{\mathbb{R}} f_v(u, \varepsilon)\pi(u, \varepsilon)\,du
  - \frac{1}{2}\int_{\mathbb{R}} f_u(u, \varepsilon)H(u, \varepsilon)\,du = 0.$$
Letting $\varepsilon = (n + 1)^{-1} \to 0^+$ via dominated convergence produces the BAR identity
for every $f \in C_b^2(\mathbb{H}_+)$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2604_27951

section AuxDensityFlux

private def rad (u v : ℝ) : ℝ := Real.sqrt (u ^ 2 + v ^ 2)

private def sFun (u v : ℝ) : ℝ := Real.sqrt (rad u v + v)

private def piFun (u v : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * (sFun u v / rad u v) * Real.exp (-rad u v - v)

private def hFun (u v : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * (u / (rad u v * sFun u v)) * Real.exp (-rad u v - v)

private def piU (u v : ℝ) : ℝ :=
  -(Real.sqrt Real.pi)⁻¹ *
    (u * (rad u v + 2 * v + 2 * rad u v * (rad u v + v)) /
      (2 * rad u v ^ 3 * sFun u v)) * Real.exp (-rad u v - v)

private def piV (u v : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ *
    (sFun u v * (rad u v - 2 * v - 2 * rad u v * (rad u v + v)) /
      (2 * rad u v ^ 3)) * Real.exp (-rad u v - v)

private def hU (u v : ℝ) : ℝ := -(piV u v + 2 * piFun u v)

private lemma rad_pos {u v : ℝ} (hv : 0 < v) : 0 < rad u v :=
  Real.sqrt_pos.mpr (by positivity)

private lemma rad_sq (u v : ℝ) : rad u v ^ 2 = u ^ 2 + v ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma abs_le_rad (u v : ℝ) : |u| ≤ rad u v := by
  calc |u| = Real.sqrt (u ^ 2) := (Real.sqrt_sq_eq_abs u).symm
    _ ≤ Real.sqrt (u ^ 2 + v ^ 2) := Real.sqrt_le_sqrt (by nlinarith)

private lemma le_rad {u v : ℝ} (hv : 0 ≤ v) : v ≤ rad u v := by
  calc v = Real.sqrt (v ^ 2) := (Real.sqrt_sq hv).symm
    _ ≤ Real.sqrt (u ^ 2 + v ^ 2) := Real.sqrt_le_sqrt (by nlinarith)

private lemma sFun_pos {u v : ℝ} (hv : 0 < v) : 0 < sFun u v := by
  have hr : 0 < rad u v := rad_pos hv
  exact Real.sqrt_pos.mpr (by linarith)

private lemma sFun_sq {u v : ℝ} (hv : 0 ≤ v) : sFun u v ^ 2 = rad u v + v := by
  have hr : 0 ≤ rad u v := Real.sqrt_nonneg _
  exact Real.sq_sqrt (by linarith)

private lemma sFun_le_sqrt_two_mul_rad {u v : ℝ} (hv : 0 ≤ v) :
    sFun u v ≤ Real.sqrt (2 * rad u v) :=
  Real.sqrt_le_sqrt (by linarith [le_rad (u := u) hv])

private lemma piFun_nonneg (u v : ℝ) : 0 ≤ piFun u v := by
  unfold piFun sFun rad
  positivity

private lemma piFun_eq_symmetricDensity {u v : ℝ} (hv : 0 < v) :
    piFun u v = symmetricDensity u v := by
  simp [piFun, sFun, rad, symmetricDensity_def, hv]

private lemma hasDerivAt_rad_fst {u v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun t ↦ rad t v) (u / rad u v) u := by
  have hpos : u ^ 2 + v ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t ↦ t ^ 2 + v ^ 2) (2 * u) u := by
    simpa using ((hasDerivAt_pow 2 u).add_const (v ^ 2))
  have h2 : HasDerivAt (fun t ↦ rad t v) (2 * u / (2 * rad u v)) u := h1.sqrt hpos
  refine h2.congr_deriv ?_
  have hr : rad u v ≠ 0 := (rad_pos hv).ne'
  field_simp

private lemma hasDerivAt_rad_snd {u v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun t ↦ rad u t) (v / rad u v) v := by
  have hpos : u ^ 2 + v ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t ↦ u ^ 2 + t ^ 2) (2 * v) v := by
    simpa using ((hasDerivAt_pow 2 v).const_add (u ^ 2))
  have h2 : HasDerivAt (fun t ↦ rad u t) (2 * v / (2 * rad u v)) v := h1.sqrt hpos
  refine h2.congr_deriv ?_
  have hr : rad u v ≠ 0 := (rad_pos hv).ne'
  field_simp

private lemma hasDerivAt_sFun_fst {u v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun t ↦ sFun t v) (u / (2 * rad u v * sFun u v)) u := by
  have hr : 0 < rad u v := rad_pos hv
  have hs : 0 < sFun u v := sFun_pos hv
  have hpos : rad u v + v ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t ↦ rad t v + v) (u / rad u v) u :=
    (hasDerivAt_rad_fst hv).add_const v
  have h2 : HasDerivAt (fun t ↦ sFun t v) (u / rad u v / (2 * sFun u v)) u := h1.sqrt hpos
  refine h2.congr_deriv ?_
  have hr' : rad u v ≠ 0 := hr.ne'
  have hs' : sFun u v ≠ 0 := hs.ne'
  field_simp

private lemma hasDerivAt_sFun_snd {u v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun t ↦ sFun u t) (sFun u v / (2 * rad u v)) v := by
  have hr : 0 < rad u v := rad_pos hv
  have hs : 0 < sFun u v := sFun_pos hv
  have hpos : rad u v + v ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t ↦ rad u t + t) (v / rad u v + 1) v :=
    (hasDerivAt_rad_snd hv).add (hasDerivAt_id v)
  have h2 : HasDerivAt (fun t ↦ sFun u t) ((v / rad u v + 1) / (2 * sFun u v)) v := h1.sqrt hpos
  refine h2.congr_deriv ?_
  have hr' : rad u v ≠ 0 := hr.ne'
  have hs' : sFun u v ≠ 0 := hs.ne'
  have hsq : sFun u v ^ 2 = rad u v + v := sFun_sq hv.le
  field_simp
  nlinarith

private lemma hasDerivAt_piFun_fst {u v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun t ↦ piFun t v) (piU u v) u := by
  have hr : rad u v ≠ 0 := (rad_pos hv).ne'
  have hs : sFun u v ≠ 0 := (sFun_pos hv).ne'
  have hsq : sFun u v ^ 2 = rad u v + v := sFun_sq hv.le
  have hq : HasDerivAt (fun t ↦ sFun t v / rad t v)
      ((u / (2 * rad u v * sFun u v) * rad u v - sFun u v * (u / rad u v)) / rad u v ^ 2) u :=
    (hasDerivAt_sFun_fst hv).div (hasDerivAt_rad_fst hv) hr
  have he : HasDerivAt (fun t ↦ Real.exp (-rad t v - v))
      (Real.exp (-rad u v - v) * -(u / rad u v)) u :=
    ((hasDerivAt_rad_fst (u := u) hv).neg.sub_const v).exp
  have hmul : HasDerivAt (fun t ↦ piFun t v) _ u :=
    (hq.const_mul (Real.sqrt Real.pi)⁻¹).mul he
  refine hmul.congr_deriv ?_
  unfold piU
  field_simp
  rw [hsq]
  ring

private lemma hasDerivAt_hFun_snd {u v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun t ↦ hFun u t) (piU u v) v := by
  have hr : rad u v ≠ 0 := (rad_pos hv).ne'
  have hs : sFun u v ≠ 0 := (sFun_pos hv).ne'
  have hsq : sFun u v ^ 2 = rad u v + v := sFun_sq hv.le
  have hden : HasDerivAt (fun t ↦ rad u t * sFun u t)
      (v / rad u v * sFun u v + rad u v * (sFun u v / (2 * rad u v))) v :=
    (hasDerivAt_rad_snd hv).mul (hasDerivAt_sFun_snd hv)
  have hq : HasDerivAt (fun t ↦ u / (rad u t * sFun u t))
      ((0 * (rad u v * sFun u v) -
        u * (v / rad u v * sFun u v + rad u v * (sFun u v / (2 * rad u v)))) /
        (rad u v * sFun u v) ^ 2) v :=
    (hasDerivAt_const v u).div hden (mul_ne_zero hr hs)
  have he : HasDerivAt (fun t ↦ Real.exp (-rad u t - t))
      (Real.exp (-rad u v - v) * (-(v / rad u v) - 1)) v :=
    ((hasDerivAt_rad_snd (u := u) hv).neg.sub (hasDerivAt_id v)).exp
  have hmul : HasDerivAt (fun t ↦ hFun u t) _ v :=
    (hq.const_mul (Real.sqrt Real.pi)⁻¹).mul he
  refine hmul.congr_deriv ?_
  unfold piU
  field_simp
  nlinarith

private lemma hasDerivAt_piFun_snd {u v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun t ↦ piFun u t) (piV u v) v := by
  have hr : rad u v ≠ 0 := (rad_pos hv).ne'
  have hq : HasDerivAt (fun t ↦ sFun u t / rad u t)
      ((sFun u v / (2 * rad u v) * rad u v - sFun u v * (v / rad u v)) / rad u v ^ 2) v :=
    (hasDerivAt_sFun_snd hv).div (hasDerivAt_rad_snd hv) hr
  have he : HasDerivAt (fun t ↦ Real.exp (-rad u t - t))
      (Real.exp (-rad u v - v) * (-(v / rad u v) - 1)) v :=
    ((hasDerivAt_rad_snd (u := u) hv).neg.sub (hasDerivAt_id v)).exp
  have hmul : HasDerivAt (fun t ↦ piFun u t) _ v :=
    (hq.const_mul (Real.sqrt Real.pi)⁻¹).mul he
  refine hmul.congr_deriv ?_
  unfold piV
  field_simp
  ring

private lemma hasDerivAt_hFun_fst {u v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun t ↦ hFun t v) (hU u v) u := by
  have hr : rad u v ≠ 0 := (rad_pos hv).ne'
  have hs : sFun u v ≠ 0 := (sFun_pos hv).ne'
  have hr_sq : rad u v ^ 2 = u ^ 2 + v ^ 2 := rad_sq u v
  have hs_sq : sFun u v ^ 2 = rad u v + v := sFun_sq hv.le
  have hden : HasDerivAt (fun t ↦ rad t v * sFun t v)
      (u / rad u v * sFun u v + rad u v * (u / (2 * rad u v * sFun u v))) u :=
    (hasDerivAt_rad_fst hv).mul (hasDerivAt_sFun_fst hv)
  have hq : HasDerivAt (fun t ↦ t / (rad t v * sFun t v))
      ((1 * (rad u v * sFun u v) -
        u * (u / rad u v * sFun u v + rad u v * (u / (2 * rad u v * sFun u v)))) /
        (rad u v * sFun u v) ^ 2) u :=
    (hasDerivAt_id u).div hden (mul_ne_zero hr hs)
  have he : HasDerivAt (fun t ↦ Real.exp (-rad t v - v))
      (Real.exp (-rad u v - v) * -(u / rad u v)) u :=
    ((hasDerivAt_rad_fst (u := u) hv).neg.sub_const v).exp
  have hmul : HasDerivAt (fun t ↦ hFun t v) _ u :=
    (hq.const_mul (Real.sqrt Real.pi)⁻¹).mul he
  refine hmul.congr_deriv ?_
  unfold hU piV piFun
  field_simp
  have hsub : u ^ 2 = rad u v ^ 2 - v ^ 2 := by linarith
  have hmul_s : sFun u v ^ 4 = (rad u v + v) ^ 2 := by
    calc sFun u v ^ 4 = (sFun u v ^ 2) ^ 2 := by ring
      _ = (rad u v + v) ^ 2 := by rw [hs_sq]
  rw [hs_sq, hmul_s, hsub]
  ring

/-! ### Exponential Decay Bounds on Strips $\{v \ge \varepsilon\}$ and Integrability -/

private lemma exp_neg_rad_sub_v_le (u v : ℝ) :
    Real.exp (-rad u v - v) ≤ Real.exp (-|u|) * Real.exp (-v) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [abs_le_rad u v])

private lemma abs_piFun_le_strip {ε u v : ℝ} (hε : 0 < ε) (hv : ε ≤ v) :
    |piFun u v| ≤
      ((Real.sqrt Real.pi)⁻¹ * Real.sqrt (2 / ε)) * (Real.exp (-|u|) * Real.exp (-v)) := by
  have hv0 : 0 < v := lt_of_lt_of_le hε hv
  have hr : 0 < rad u v := rad_pos hv0
  have hre : ε ≤ rad u v := hv.trans (le_rad hv0.le)
  rw [abs_of_nonneg (piFun_nonneg u v)]
  unfold piFun
  have hfrac : sFun u v / rad u v ≤ Real.sqrt (2 / ε) := by
    have h1 : sFun u v / rad u v ≤ Real.sqrt (2 * rad u v) / rad u v :=
      div_le_div_of_nonneg_right (sFun_le_sqrt_two_mul_rad hv0.le) hr.le
    have h2 : Real.sqrt (2 * rad u v) / rad u v = Real.sqrt (2 / rad u v) := by
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two,
        div_eq_div_iff hr.ne' (Real.sqrt_pos.mpr hr).ne', mul_assoc, Real.mul_self_sqrt hr.le]
    have h3 : Real.sqrt (2 / rad u v) ≤ Real.sqrt (2 / ε) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left zero_le_two hε hre)
    exact h1.trans (h2.le.trans h3)
  have hmul : (Real.sqrt Real.pi)⁻¹ * (sFun u v / rad u v) ≤
      (Real.sqrt Real.pi)⁻¹ * Real.sqrt (2 / ε) :=
    mul_le_mul_of_nonneg_left hfrac (by positivity)
  exact mul_le_mul hmul (exp_neg_rad_sub_v_le u v) (Real.exp_pos _).le (by positivity)

private lemma abs_hFun_le_strip {ε u v : ℝ} (hε : 0 < ε) (hv : ε ≤ v) :
    |hFun u v| ≤
      ((Real.sqrt Real.pi)⁻¹ / Real.sqrt (2 * ε)) * (Real.exp (-|u|) * Real.exp (-v)) := by
  have hv0 : 0 < v := lt_of_lt_of_le hε hv
  have hr : 0 < rad u v := rad_pos hv0
  have hs : 0 < sFun u v := sFun_pos hv0
  have hre : ε ≤ rad u v := hv.trans (le_rad hv0.le)
  have hs_ge : Real.sqrt (2 * ε) ≤ sFun u v := Real.sqrt_le_sqrt (by linarith)
  unfold hFun
  rw [abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : 0 < (Real.sqrt Real.pi)⁻¹),
    abs_of_pos (mul_pos hr hs), abs_of_pos (Real.exp_pos _)]
  have hfrac : |u| / (rad u v * sFun u v) ≤ 1 / Real.sqrt (2 * ε) := by
    calc |u| / (rad u v * sFun u v)
      _ ≤ rad u v / (rad u v * sFun u v) :=
          div_le_div_of_nonneg_right (abs_le_rad u v) (mul_pos hr hs).le
      _ = 1 / sFun u v := by field_simp [hr.ne']
      _ ≤ 1 / Real.sqrt (2 * ε) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hs_ge
  have hmul : (Real.sqrt Real.pi)⁻¹ * (|u| / (rad u v * sFun u v)) ≤
      (Real.sqrt Real.pi)⁻¹ / Real.sqrt (2 * ε) := by
    calc (Real.sqrt Real.pi)⁻¹ * (|u| / (rad u v * sFun u v))
      _ ≤ (Real.sqrt Real.pi)⁻¹ * (1 / Real.sqrt (2 * ε)) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (Real.sqrt Real.pi)⁻¹ / Real.sqrt (2 * ε) := by ring
  exact mul_le_mul hmul (exp_neg_rad_sub_v_le u v) (Real.exp_pos _).le (by positivity)

private lemma abs_piU_le_strip {ε u v : ℝ} (hε : 0 < ε) (hv : ε ≤ v) :
    |piU u v| ≤
      ((Real.sqrt Real.pi)⁻¹ * ((3 / ε + 4) / (2 * Real.sqrt (2 * ε)))) *
        (Real.exp (-|u|) * Real.exp (-v)) := by
  have hv0 : 0 < v := lt_of_lt_of_le hε hv
  have hr : 0 < rad u v := rad_pos hv0
  have hs : 0 < sFun u v := sFun_pos hv0
  have hre : ε ≤ rad u v := hv.trans (le_rad hv0.le)
  have hvr : v ≤ rad u v := le_rad hv0.le
  have hs_ge : Real.sqrt (2 * ε) ≤ sFun u v := Real.sqrt_le_sqrt (by linarith)
  have hnum_pos : 0 < rad u v + 2 * v + 2 * rad u v * (rad u v + v) := by positivity
  unfold piU
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (Real.sqrt Real.pi)⁻¹),
    abs_div, abs_mul, abs_of_pos hnum_pos,
    abs_of_pos (by positivity : 0 < 2 * rad u v ^ 3 * sFun u v), abs_of_pos (Real.exp_pos _)]
  have hnum : |u| * (rad u v + 2 * v + 2 * rad u v * (rad u v + v)) ≤
      rad u v * (3 * rad u v + 4 * rad u v ^ 2) :=
    mul_le_mul (abs_le_rad u v) (by nlinarith) (by positivity) hr.le
  have hfrac : |u| * (rad u v + 2 * v + 2 * rad u v * (rad u v + v)) /
      (2 * rad u v ^ 3 * sFun u v) ≤ (3 / ε + 4) / (2 * Real.sqrt (2 * ε)) := by
    have h1 : |u| * (rad u v + 2 * v + 2 * rad u v * (rad u v + v)) /
        (2 * rad u v ^ 3 * sFun u v) ≤
        rad u v * (3 * rad u v + 4 * rad u v ^ 2) / (2 * rad u v ^ 3 * sFun u v) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have h2 : rad u v * (3 * rad u v + 4 * rad u v ^ 2) / (2 * rad u v ^ 3 * sFun u v) =
        (3 / rad u v + 4) / (2 * sFun u v) := by
      field_simp [hr.ne', hs.ne']
    have h3 : (3 / rad u v + 4) / (2 * sFun u v) ≤ (3 / ε + 4) / (2 * Real.sqrt (2 * ε)) := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith)
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) hε hre
      linarith
    exact h1.trans (h2.le.trans h3)
  have hmul : (Real.sqrt Real.pi)⁻¹ *
      (|u| * (rad u v + 2 * v + 2 * rad u v * (rad u v + v)) / (2 * rad u v ^ 3 * sFun u v)) ≤
      (Real.sqrt Real.pi)⁻¹ * ((3 / ε + 4) / (2 * Real.sqrt (2 * ε))) :=
    mul_le_mul_of_nonneg_left hfrac (by positivity)
  exact mul_le_mul hmul (exp_neg_rad_sub_v_le u v) (Real.exp_pos _).le (by positivity)

private lemma abs_piV_le_strip {ε u v : ℝ} (hε : 0 < ε) (hv : ε ≤ v) :
    |piV u v| ≤
      ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt 2 * (3 / ε + 4) / (2 * Real.sqrt ε))) *
        (Real.exp (-|u|) * Real.exp (-v)) := by
  have hv0 : 0 < v := lt_of_lt_of_le hε hv
  have hr : 0 < rad u v := rad_pos hv0
  have hs : 0 < sFun u v := sFun_pos hv0
  have hre : ε ≤ rad u v := hv.trans (le_rad hv0.le)
  have hvr : v ≤ rad u v := le_rad hv0.le
  unfold piV
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (Real.sqrt Real.pi)⁻¹),
    abs_div, abs_mul, abs_of_pos hs, abs_of_pos (by positivity : 0 < 2 * rad u v ^ 3),
    abs_of_pos (Real.exp_pos _)]
  have hinner : |rad u v - 2 * v - 2 * rad u v * (rad u v + v)| ≤
      3 * rad u v + 4 * rad u v ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hnum : sFun u v * |rad u v - 2 * v - 2 * rad u v * (rad u v + v)| ≤
      Real.sqrt (2 * rad u v) * (3 * rad u v + 4 * rad u v ^ 2) :=
    mul_le_mul (sFun_le_sqrt_two_mul_rad hv0.le) hinner (abs_nonneg _) (Real.sqrt_nonneg _)
  have hfrac : sFun u v * |rad u v - 2 * v - 2 * rad u v * (rad u v + v)| / (2 * rad u v ^ 3) ≤
      Real.sqrt 2 * (3 / ε + 4) / (2 * Real.sqrt ε) := by
    have h1 : sFun u v * |rad u v - 2 * v - 2 * rad u v * (rad u v + v)| / (2 * rad u v ^ 3) ≤
        Real.sqrt (2 * rad u v) * (3 * rad u v + 4 * rad u v ^ 2) / (2 * rad u v ^ 3) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have h2 : Real.sqrt (2 * rad u v) * (3 * rad u v + 4 * rad u v ^ 2) / (2 * rad u v ^ 3) =
        Real.sqrt 2 * (3 / rad u v + 4) / (2 * Real.sqrt (rad u v)) := by
      rw [Real.sqrt_mul zero_le_two]
      have hsq : Real.sqrt (rad u v) ^ 2 = rad u v := Real.sq_sqrt hr.le
      have hsr : Real.sqrt (rad u v) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
      field_simp [hr.ne', hsr]
      nlinarith [hsq]
    have h3 : Real.sqrt 2 * (3 / rad u v + 4) / (2 * Real.sqrt (rad u v)) ≤
        Real.sqrt 2 * (3 / ε + 4) / (2 * Real.sqrt ε) := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
      · have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) hε hre
        have h2nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
        nlinarith
      · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hre) zero_le_two
    exact h1.trans (h2.le.trans h3)
  have hmul : (Real.sqrt Real.pi)⁻¹ *
      (sFun u v * |rad u v - 2 * v - 2 * rad u v * (rad u v + v)| / (2 * rad u v ^ 3)) ≤
      (Real.sqrt Real.pi)⁻¹ * (Real.sqrt 2 * (3 / ε + 4) / (2 * Real.sqrt ε)) :=
    mul_le_mul_of_nonneg_left hfrac (by positivity)
  exact mul_le_mul hmul (exp_neg_rad_sub_v_le u v) (Real.exp_pos _).le (by positivity)

private lemma abs_hU_le_strip {ε u v : ℝ} (hε : 0 < ε) (hv : ε ≤ v) :
    |hU u v| ≤
      ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt 2 * (3 / ε + 4) / (2 * Real.sqrt ε)) +
        2 * ((Real.sqrt Real.pi)⁻¹ * Real.sqrt (2 / ε))) *
        (Real.exp (-|u|) * Real.exp (-v)) := by
  unfold hU
  rw [abs_neg]
  calc |piV u v + 2 * piFun u v| ≤ |piV u v| + |2 * piFun u v| := abs_add_le _ _
    _ = |piV u v| + 2 * |piFun u v| := by rw [abs_mul, abs_two]
    _ ≤ _ := by
      have h1 := abs_piV_le_strip (u := u) hε hv
      have h2 := abs_piFun_le_strip (u := u) hε hv
      linarith

private lemma integrable_exp_neg_abs : Integrable (fun u : ℝ ↦ Real.exp (-|u|)) volume := by
  have hpos : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi 0) := by
    simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  have hpos' : IntegrableOn (fun u : ℝ ↦ Real.exp (-|u|)) (Ioi 0) :=
    hpos.congr_fun (fun u (hu : 0 < u) ↦ by simp [abs_of_pos hu]) measurableSet_Ioi
  have hneg : IntegrableOn (fun u : ℝ ↦ Real.exp (-|u|)) (Iic 0) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Iio_ae_eq_Iic]
    have hmp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      measurableEmbedding_neg (s := Ioi (0 : ℝ)) (f := fun u : ℝ ↦ Real.exp (-|u|))
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext u; simp
    rw [hpre] at hmp
    have heq : (fun u : ℝ ↦ Real.exp (-|u|)) = (fun u : ℝ ↦ Real.exp (-|u|)) ∘ Neg.neg := by
      ext u; simp
    rw [heq]
    exact hmp.mpr hpos'
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos'

private lemma integrableOn_exp_neg_Ioi (ε : ℝ) :
    IntegrableOn (fun v : ℝ ↦ Real.exp (-v)) (Ioi ε) := by
  simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) ε

private lemma integrable_exp_strip (ε : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (-|p.1|) * Real.exp (-p.2))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Ioi ε))) :=
  integrable_exp_neg_abs.mul_prod (integrableOn_exp_neg_Ioi ε)

private lemma prod_restrict_Ioi_eq (ε : ℝ) :
    ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Ioi ε))) =
      (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioi ε) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private lemma integrable_strip_of_bound {ε C : ℝ} {g : ℝ × ℝ → ℂ}
    (hm : AEStronglyMeasurable g
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Ioi ε))))
    (hb : ∀ u v : ℝ, ε < v → ‖g (u, v)‖ ≤ C * (Real.exp (-|u|) * Real.exp (-v))) :
    Integrable g ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Ioi ε))) := by
  refine ((integrable_exp_strip ε).const_mul C).mono' hm ?_
  have hmem : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Ioi ε))),
      p.2 ∈ Ioi ε := by
    rw [prod_restrict_Ioi_eq ε]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
    exact hp.2
  filter_upwards [hmem] with p hp
  exact hb p.1 p.2 hp

/-! ### Strip Integration-by-Parts Identity for $f \in C_b^2(\mathbb{H}_+)$ -/

private lemma norm_unit_fst : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by
  simp [Prod.norm_def]

private lemma norm_unit_snd : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by
  simp [Prod.norm_def]

private lemma strip_bar_identity {f : ℝ × ℝ → ℂ} (hf : IsCb2TestFun f)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ p : ℝ × ℝ,
      ((1 / 2 : ℂ) * (fderiv ℝ (fderiv ℝ f) p (1, 0) (1, 0) +
          fderiv ℝ (fderiv ℝ f) p (0, 1) (0, 1)) -
        fderiv ℝ f p (0, 1)) * (piFun p.1 p.2 : ℂ)
      ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Ioi ε)))) +
    (1 / 2 : ℂ) * (∫ u : ℝ, fderiv ℝ f (u, ε) (0, 1) * (piFun u ε : ℂ)) -
    (1 / 2 : ℂ) * (∫ u : ℝ, fderiv ℝ f (u, ε) (1, 0) * (hFun u ε : ℂ)) = 0 := by
  obtain ⟨hcd, M, hM⟩ := hf
  set M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  let fu : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ f p (1, 0)
  let fv : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ f p (0, 1)
  let fuu : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ (fderiv ℝ f) p (1, 0) (1, 0)
  let fvv : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ (fderiv ℝ f) p (0, 1) (0, 1)
  let fuv : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0)
  let fvu : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1)
  have hsymm : ∀ p : ℝ × ℝ, fvu p = fuv p := fun p ↦
    fderiv_snd_symm_of_contDiff2 hcd p (1, 0) (0, 1)
  have hcont1 : Continuous (fderiv ℝ f) := hcd.continuous_fderiv (by decide)
  have hcont2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hcd.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous_fderiv (by decide)
  have hfu_cont : Continuous fu :=
    (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).continuous.comp hcont1
  have hfv_cont : Continuous fv :=
    (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).continuous.comp hcont1
  have hfuu_cont : Continuous fuu :=
    (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).continuous.comp
      ((ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℂ) ((1 : ℝ), (0 : ℝ))).continuous.comp hcont2)
  have hfvv_cont : Continuous fvv :=
    (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).continuous.comp
      ((ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℂ) ((0 : ℝ), (1 : ℝ))).continuous.comp hcont2)
  have hfuv_cont : Continuous fuv :=
    (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).continuous.comp
      ((ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℂ) ((0 : ℝ), (1 : ℝ))).continuous.comp hcont2)
  have hfvu_cont : Continuous fvu :=
    (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).continuous.comp
      ((ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℂ) ((1 : ℝ), (0 : ℝ))).continuous.comp hcont2)
  have hfu_bd : ∀ p ∈ upperHalfPlane2D, ‖fu p‖ ≤ M' := fun p hp ↦ by
    calc ‖fderiv ℝ f p (1, 0)‖ ≤ ‖fderiv ℝ f p‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ f p‖ := by rw [norm_unit_fst, mul_one]
      _ ≤ M' := (hM p hp).2.1.trans (le_max_left M 0)
  have hfv_bd : ∀ p ∈ upperHalfPlane2D, ‖fv p‖ ≤ M' := fun p hp ↦ by
    calc ‖fderiv ℝ f p (0, 1)‖ ≤ ‖fderiv ℝ f p‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ f p‖ := by rw [norm_unit_snd, mul_one]
      _ ≤ M' := (hM p hp).2.1.trans (le_max_left M 0)
  have h2_bd : ∀ (e₁ e₂ : ℝ × ℝ), ‖e₁‖ = 1 → ‖e₂‖ = 1 →
      ∀ p ∈ upperHalfPlane2D, ‖fderiv ℝ (fderiv ℝ f) p e₁ e₂‖ ≤ M' := fun e₁ e₂ he₁ he₂ p hp ↦ by
    calc ‖fderiv ℝ (fderiv ℝ f) p e₁ e₂‖
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) p e₁‖ * ‖e₂‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fderiv ℝ f) p e₁‖ := by rw [he₂, mul_one]
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) p‖ * ‖e₁‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fderiv ℝ f) p‖ := by rw [he₁, mul_one]
      _ ≤ M' := (hM p hp).2.2.trans (le_max_left M 0)
  have hfuu_bd : ∀ p ∈ upperHalfPlane2D, ‖fuu p‖ ≤ M' :=
    h2_bd _ _ norm_unit_fst norm_unit_fst
  have hfvv_bd : ∀ p ∈ upperHalfPlane2D, ‖fvv p‖ ≤ M' :=
    h2_bd _ _ norm_unit_snd norm_unit_snd
  have hfuv_bd : ∀ p ∈ upperHalfPlane2D, ‖fuv p‖ ≤ M' :=
    h2_bd _ _ norm_unit_snd norm_unit_fst
  have hfvu_bd : ∀ p ∈ upperHalfPlane2D, ‖fvu p‖ ≤ M' :=
    h2_bd _ _ norm_unit_fst norm_unit_snd
  let μs : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Ioi ε))
  have hpi_meas : Measurable (fun p : ℝ × ℝ ↦ (piFun p.1 p.2 : ℂ)) := by
    unfold piFun sFun rad; fun_prop
  have hh_meas : Measurable (fun p : ℝ × ℝ ↦ (hFun p.1 p.2 : ℂ)) := by
    unfold hFun sFun rad; fun_prop
  have hpiU_meas : Measurable (fun p : ℝ × ℝ ↦ (piU p.1 p.2 : ℂ)) := by
    unfold piU sFun rad; fun_prop
  have hpiV_meas : Measurable (fun p : ℝ × ℝ ↦ (piV p.1 p.2 : ℂ)) := by
    unfold piV sFun rad; fun_prop
  have hhU_meas : Measurable (fun p : ℝ × ℝ ↦ (hU p.1 p.2 : ℂ)) := by
    unfold hU piV piFun sFun rad; fun_prop
  set Cpi : ℝ := (Real.sqrt Real.pi)⁻¹ * Real.sqrt (2 / ε)
  set Ch : ℝ := (Real.sqrt Real.pi)⁻¹ / Real.sqrt (2 * ε)
  set CpiU : ℝ := (Real.sqrt Real.pi)⁻¹ * ((3 / ε + 4) / (2 * Real.sqrt (2 * ε)))
  set CpiV : ℝ := (Real.sqrt Real.pi)⁻¹ * (Real.sqrt 2 * (3 / ε + 4) / (2 * Real.sqrt ε))
  set ChU : ℝ := CpiV + 2 * Cpi
  have hInt_fuu_pi : Integrable (fun p : ℝ × ℝ ↦ fuu p * (piFun p.1 p.2 : ℂ)) μs :=
    integrable_strip_of_bound (C := M' * Cpi)
      (hfuu_cont.measurable.mul hpi_meas).aestronglyMeasurable fun u v hv ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul (hfuu_bd (u, v) (hε.trans hv).le) (abs_piFun_le_strip hε hv.le)
          (abs_nonneg _) hM'_nn
  have hInt_fu_piU : Integrable (fun p : ℝ × ℝ ↦ fu p * (piU p.1 p.2 : ℂ)) μs :=
    integrable_strip_of_bound (C := M' * CpiU)
      (hfu_cont.measurable.mul hpiU_meas).aestronglyMeasurable fun u v hv ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul (hfu_bd (u, v) (hε.trans hv).le) (abs_piU_le_strip hε hv.le)
          (abs_nonneg _) hM'_nn
  have hInt_fvv_pi : Integrable (fun p : ℝ × ℝ ↦ fvv p * (piFun p.1 p.2 : ℂ)) μs :=
    integrable_strip_of_bound (C := M' * Cpi)
      (hfvv_cont.measurable.mul hpi_meas).aestronglyMeasurable fun u v hv ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul (hfvv_bd (u, v) (hε.trans hv).le) (abs_piFun_le_strip hε hv.le)
          (abs_nonneg _) hM'_nn
  have hInt_fv_piV : Integrable (fun p : ℝ × ℝ ↦ fv p * (piV p.1 p.2 : ℂ)) μs :=
    integrable_strip_of_bound (C := M' * CpiV)
      (hfv_cont.measurable.mul hpiV_meas).aestronglyMeasurable fun u v hv ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul (hfv_bd (u, v) (hε.trans hv).le) (abs_piV_le_strip hε hv.le)
          (abs_nonneg _) hM'_nn
  have hInt_fvu_h : Integrable (fun p : ℝ × ℝ ↦ fvu p * (hFun p.1 p.2 : ℂ)) μs :=
    integrable_strip_of_bound (C := M' * Ch)
      (hfvu_cont.measurable.mul hh_meas).aestronglyMeasurable fun u v hv ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul (hfvu_bd (u, v) (hε.trans hv).le) (abs_hFun_le_strip hε hv.le)
          (abs_nonneg _) hM'_nn
  have hInt_fv_hU : Integrable (fun p : ℝ × ℝ ↦ fv p * (hU p.1 p.2 : ℂ)) μs :=
    integrable_strip_of_bound (C := M' * ChU)
      (hfv_cont.measurable.mul hhU_meas).aestronglyMeasurable fun u v hv ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul (hfv_bd (u, v) (hε.trans hv).le) (abs_hU_le_strip hε hv.le)
          (abs_nonneg _) hM'_nn
  have hInt_fuv_h : Integrable (fun p : ℝ × ℝ ↦ fuv p * (hFun p.1 p.2 : ℂ)) μs :=
    integrable_strip_of_bound (C := M' * Ch)
      (hfuv_cont.measurable.mul hh_meas).aestronglyMeasurable fun u v hv ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul (hfuv_bd (u, v) (hε.trans hv).le) (abs_hFun_le_strip hε hv.le)
          (abs_nonneg _) hM'_nn
  -- Explicit Integrable sums in lambda form for Fubini and linearity
  have hInt1 : Integrable (fun p : ℝ × ℝ ↦
      fuu p * (piFun p.1 p.2 : ℂ) + fu p * (piU p.1 p.2 : ℂ)) μs := hInt_fuu_pi.add hInt_fu_piU
  have hInt2 : Integrable (fun p : ℝ × ℝ ↦
      fvv p * (piFun p.1 p.2 : ℂ) + fv p * (piV p.1 p.2 : ℂ)) μs := hInt_fvv_pi.add hInt_fv_piV
  have hInt3 : Integrable (fun p : ℝ × ℝ ↦
      fvu p * (hFun p.1 p.2 : ℂ) + fv p * (hU p.1 p.2 : ℂ)) μs := hInt_fvu_h.add hInt_fv_hU
  have hInt4 : Integrable (fun p : ℝ × ℝ ↦
      fuv p * (hFun p.1 p.2 : ℂ) + fu p * (piU p.1 p.2 : ℂ)) μs := hInt_fuv_h.add hInt_fu_piU
  -- IBP 1: ∫_{μs} (fuu * pi + fu * piU) = 0
  have hI1 : ∫ p : ℝ × ℝ, (fuu p * (piFun p.1 p.2 : ℂ) + fu p * (piU p.1 p.2 : ℂ)) ∂μs = 0 := by
    rw [integral_prod_symm _ hInt1]
    refine setIntegral_eq_zero_of_forall_eq_zero fun v (hv : ε < v) ↦ ?_
    have hv0 : 0 < v := hε.trans hv
    have hderiv : ∀ u : ℝ,
        HasDerivAt (fun t ↦ fu (t, v) * (piFun t v : ℂ))
          (fuu (u, v) * (piFun u v : ℂ) + fu (u, v) * (piU u v : ℂ)) u := fun u ↦
      (hasDerivAt_fderiv_apply_fst hcd (1, 0) u v).mul
        ((hasDerivAt_piFun_fst (u := u) hv0).ofReal_comp)
    have hInt_g : Integrable (fun u : ℝ ↦ fu (u, v) * (piFun u v : ℂ)) volume := by
      refine (integrable_exp_neg_abs.const_mul (M' * Cpi * Real.exp (-v))).mono'
        ((hfu_cont.comp (continuous_id.prodMk continuous_const)).measurable.mul
          (hpi_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        (Eventually.of_forall fun u ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖fu (u, v)‖ * |piFun u v|
        _ ≤ M' * (Cpi * (Real.exp (-|u|) * Real.exp (-v))) :=
            mul_le_mul (hfu_bd (u, v) hv0.le) (abs_piFun_le_strip hε hv.le) (abs_nonneg _) hM'_nn
        _ = M' * Cpi * Real.exp (-v) * Real.exp (-|u|) := by ring
    have hInt_g' : Integrable
        (fun u : ℝ ↦ fuu (u, v) * (piFun u v : ℂ) + fu (u, v) * (piU u v : ℂ)) volume := by
      refine (integrable_exp_neg_abs.const_mul ((M' * Cpi + M' * CpiU) * Real.exp (-v))).mono'
        (((hfuu_cont.comp (continuous_id.prodMk continuous_const)).measurable.mul
          (hpi_meas.comp (measurable_id.prodMk measurable_const))).add
          ((hfu_cont.comp (continuous_id.prodMk continuous_const)).measurable.mul
          (hpiU_meas.comp (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
        (Eventually.of_forall fun u ↦ ?_)
      have h1 : ‖fuu (u, v) * (piFun u v : ℂ)‖ ≤ M' * Cpi * (Real.exp (-|u|) * Real.exp (-v)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul (hfuu_bd (u, v) hv0.le) (abs_piFun_le_strip hε hv.le) (abs_nonneg _) hM'_nn
      have h2 : ‖fu (u, v) * (piU u v : ℂ)‖ ≤ M' * CpiU * (Real.exp (-|u|) * Real.exp (-v)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul (hfu_bd (u, v) hv0.le) (abs_piU_le_strip hε hv.le) (abs_nonneg _) hM'_nn
      calc ‖fuu (u, v) * (piFun u v : ℂ) + fu (u, v) * (piU u v : ℂ)‖
        _ ≤ ‖fuu (u, v) * (piFun u v : ℂ)‖ + ‖fu (u, v) * (piU u v : ℂ)‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    exact integral_eq_zero_of_hasDerivAt_of_integrable hderiv hInt_g' hInt_g
  -- IBP 2: ∫_{μs} (fvv * pi + fv * piV) = - ∫ u, fv (u, ε) * pi (u, ε)
  have hI2 : ∫ p : ℝ × ℝ, (fvv p * (piFun p.1 p.2 : ℂ) + fv p * (piV p.1 p.2 : ℂ)) ∂μs =
      -(∫ u : ℝ, fv (u, ε) * (piFun u ε : ℂ)) := by
    rw [integral_prod _ hInt2, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    have hderiv : ∀ v ∈ Ici ε,
        HasDerivAt (fun t ↦ fv (u, t) * (piFun u t : ℂ))
          (fvv (u, v) * (piFun u v : ℂ) + fv (u, v) * (piV u v : ℂ)) v := fun v hv ↦ by
      have hv0 : 0 < v := lt_of_lt_of_le hε hv
      exact (hasDerivAt_fderiv_apply_snd hcd (0, 1) u v).mul
        ((hasDerivAt_piFun_snd (u := u) hv0).ofReal_comp)
    have hInt_g' : IntegrableOn
        (fun v : ℝ ↦ fvv (u, v) * (piFun u v : ℂ) + fv (u, v) * (piV u v : ℂ)) (Ioi ε) := by
      refine ((integrableOn_exp_neg_Ioi ε).const_mul
          ((M' * Cpi + M' * CpiV) * Real.exp (-|u|))).mono'
        (((hfvv_cont.comp (continuous_const.prodMk continuous_id)).measurable.mul
          (hpi_meas.comp (measurable_const.prodMk measurable_id))).add
          ((hfv_cont.comp (continuous_const.prodMk continuous_id)).measurable.mul
          (hpiV_meas.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : ε < v)
      have hv0 : 0 < v := hε.trans hv
      have h1 : ‖fvv (u, v) * (piFun u v : ℂ)‖ ≤ M' * Cpi * (Real.exp (-|u|) * Real.exp (-v)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul (hfvv_bd (u, v) hv0.le) (abs_piFun_le_strip hε hv.le) (abs_nonneg _) hM'_nn
      have h2 : ‖fv (u, v) * (piV u v : ℂ)‖ ≤ M' * CpiV * (Real.exp (-|u|) * Real.exp (-v)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul (hfv_bd (u, v) hv0.le) (abs_piV_le_strip hε hv.le) (abs_nonneg _) hM'_nn
      calc ‖fvv (u, v) * (piFun u v : ℂ) + fv (u, v) * (piV u v : ℂ)‖
        _ ≤ ‖fvv (u, v) * (piFun u v : ℂ)‖ + ‖fv (u, v) * (piV u v : ℂ)‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have hlim : Tendsto (fun v : ℝ ↦ fv (u, v) * (piFun u v : ℂ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun v : ℝ ↦ M' * Cpi * Real.exp (-|u|) * Real.exp (-v)) ?_ ?_
      · filter_upwards [eventually_ge_atTop ε] with v hv
        have hv0 : 0 < v := lt_of_lt_of_le hε hv
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖fv (u, v)‖ * |piFun u v|
          _ ≤ M' * (Cpi * (Real.exp (-|u|) * Real.exp (-v))) :=
              mul_le_mul (hfv_bd (u, v) hv0.le) (abs_piFun_le_strip hε hv) (abs_nonneg _) hM'_nn
          _ = M' * Cpi * Real.exp (-|u|) * Real.exp (-v) := by ring
      · have hexp : Tendsto (fun v : ℝ ↦ Real.exp (-v)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        simpa using tendsto_const_nhds.mul hexp
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hInt_g' hlim
  -- IBP 3: ∫_{μs} (fvu * h + fv * hU) = 0
  have hI3 : ∫ p : ℝ × ℝ, (fvu p * (hFun p.1 p.2 : ℂ) + fv p * (hU p.1 p.2 : ℂ)) ∂μs = 0 := by
    rw [integral_prod_symm _ hInt3]
    refine setIntegral_eq_zero_of_forall_eq_zero fun v (hv : ε < v) ↦ ?_
    have hv0 : 0 < v := hε.trans hv
    have hderiv : ∀ u : ℝ,
        HasDerivAt (fun t ↦ fv (t, v) * (hFun t v : ℂ))
          (fvu (u, v) * (hFun u v : ℂ) + fv (u, v) * (hU u v : ℂ)) u := fun u ↦
      (hasDerivAt_fderiv_apply_fst hcd (0, 1) u v).mul
        ((hasDerivAt_hFun_fst (u := u) hv0).ofReal_comp)
    have hInt_g : Integrable (fun u : ℝ ↦ fv (u, v) * (hFun u v : ℂ)) volume := by
      refine (integrable_exp_neg_abs.const_mul (M' * Ch * Real.exp (-v))).mono'
        ((hfv_cont.comp (continuous_id.prodMk continuous_const)).measurable.mul
          (hh_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        (Eventually.of_forall fun u ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖fv (u, v)‖ * |hFun u v|
        _ ≤ M' * (Ch * (Real.exp (-|u|) * Real.exp (-v))) :=
            mul_le_mul (hfv_bd (u, v) hv0.le) (abs_hFun_le_strip hε hv.le) (abs_nonneg _) hM'_nn
        _ = M' * Ch * Real.exp (-v) * Real.exp (-|u|) := by ring
    have hInt_g' : Integrable
        (fun u : ℝ ↦ fvu (u, v) * (hFun u v : ℂ) + fv (u, v) * (hU u v : ℂ)) volume := by
      refine (integrable_exp_neg_abs.const_mul ((M' * Ch + M' * ChU) * Real.exp (-v))).mono'
        (((hfvu_cont.comp (continuous_id.prodMk continuous_const)).measurable.mul
          (hh_meas.comp (measurable_id.prodMk measurable_const))).add
          ((hfv_cont.comp (continuous_id.prodMk continuous_const)).measurable.mul
          (hhU_meas.comp (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
        (Eventually.of_forall fun u ↦ ?_)
      have h1 : ‖fvu (u, v) * (hFun u v : ℂ)‖ ≤ M' * Ch * (Real.exp (-|u|) * Real.exp (-v)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul (hfvu_bd (u, v) hv0.le) (abs_hFun_le_strip hε hv.le) (abs_nonneg _) hM'_nn
      have h2 : ‖fv (u, v) * (hU u v : ℂ)‖ ≤ M' * ChU * (Real.exp (-|u|) * Real.exp (-v)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul (hfv_bd (u, v) hv0.le) (abs_hU_le_strip hε hv.le) (abs_nonneg _) hM'_nn
      calc ‖fvu (u, v) * (hFun u v : ℂ) + fv (u, v) * (hU u v : ℂ)‖
        _ ≤ ‖fvu (u, v) * (hFun u v : ℂ)‖ + ‖fv (u, v) * (hU u v : ℂ)‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    exact integral_eq_zero_of_hasDerivAt_of_integrable hderiv hInt_g' hInt_g
  -- IBP 4: ∫_{μs} (fuv * h + fu * piU) = - ∫ u, fu (u, ε) * h (u, ε)
  have hI4 : ∫ p : ℝ × ℝ, (fuv p * (hFun p.1 p.2 : ℂ) + fu p * (piU p.1 p.2 : ℂ)) ∂μs =
      -(∫ u : ℝ, fu (u, ε) * (hFun u ε : ℂ)) := by
    rw [integral_prod _ hInt4, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    have hderiv : ∀ v ∈ Ici ε,
        HasDerivAt (fun t ↦ fu (u, t) * (hFun u t : ℂ))
          (fuv (u, v) * (hFun u v : ℂ) + fu (u, v) * (piU u v : ℂ)) v := fun v hv ↦ by
      have hv0 : 0 < v := lt_of_lt_of_le hε hv
      exact (hasDerivAt_fderiv_apply_snd hcd (1, 0) u v).mul
        ((hasDerivAt_hFun_snd (u := u) hv0).ofReal_comp)
    have hInt_g' : IntegrableOn
        (fun v : ℝ ↦ fuv (u, v) * (hFun u v : ℂ) + fu (u, v) * (piU u v : ℂ)) (Ioi ε) := by
      refine ((integrableOn_exp_neg_Ioi ε).const_mul
          ((M' * Ch + M' * CpiU) * Real.exp (-|u|))).mono'
        (((hfuv_cont.comp (continuous_const.prodMk continuous_id)).measurable.mul
          (hh_meas.comp (measurable_const.prodMk measurable_id))).add
          ((hfu_cont.comp (continuous_const.prodMk continuous_id)).measurable.mul
          (hpiU_meas.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : ε < v)
      have hv0 : 0 < v := hε.trans hv
      have h1 : ‖fuv (u, v) * (hFun u v : ℂ)‖ ≤ M' * Ch * (Real.exp (-|u|) * Real.exp (-v)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul (hfuv_bd (u, v) hv0.le) (abs_hFun_le_strip hε hv.le) (abs_nonneg _) hM'_nn
      have h2 : ‖fu (u, v) * (piU u v : ℂ)‖ ≤ M' * CpiU * (Real.exp (-|u|) * Real.exp (-v)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul (hfu_bd (u, v) hv0.le) (abs_piU_le_strip hε hv.le) (abs_nonneg _) hM'_nn
      calc ‖fuv (u, v) * (hFun u v : ℂ) + fu (u, v) * (piU u v : ℂ)‖
        _ ≤ ‖fuv (u, v) * (hFun u v : ℂ)‖ + ‖fu (u, v) * (piU u v : ℂ)‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have hlim : Tendsto (fun v : ℝ ↦ fu (u, v) * (hFun u v : ℂ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun v : ℝ ↦ M' * Ch * Real.exp (-|u|) * Real.exp (-v)) ?_ ?_
      · filter_upwards [eventually_ge_atTop ε] with v hv
        have hv0 : 0 < v := lt_of_lt_of_le hε hv
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖fu (u, v)‖ * |hFun u v|
          _ ≤ M' * (Ch * (Real.exp (-|u|) * Real.exp (-v))) :=
              mul_le_mul (hfu_bd (u, v) hv0.le) (abs_hFun_le_strip hε hv) (abs_nonneg _) hM'_nn
          _ = M' * Ch * Real.exp (-|u|) * Real.exp (-v) := by ring
      · have hexp : Tendsto (fun v : ℝ ↦ Real.exp (-v)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        simpa using tendsto_const_nhds.mul hexp
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hInt_g' hlim
  -- Combine hI1 + hI2 + hI3 - hI4
  have hsum :
      ∫ p : ℝ × ℝ,
        ((fuu p * (piFun p.1 p.2 : ℂ) + fu p * (piU p.1 p.2 : ℂ)) +
          (fvv p * (piFun p.1 p.2 : ℂ) + fv p * (piV p.1 p.2 : ℂ)) +
          (fvu p * (hFun p.1 p.2 : ℂ) + fv p * (hU p.1 p.2 : ℂ)) -
          (fuv p * (hFun p.1 p.2 : ℂ) + fu p * (piU p.1 p.2 : ℂ))) ∂μs =
      -(∫ u : ℝ, fv (u, ε) * (piFun u ε : ℂ)) + (∫ u : ℝ, fu (u, ε) * (hFun u ε : ℂ)) := by
    have h12 : Integrable
        (fun p : ℝ × ℝ ↦ (fuu p * (piFun p.1 p.2 : ℂ) + fu p * (piU p.1 p.2 : ℂ)) +
          (fvv p * (piFun p.1 p.2 : ℂ) + fv p * (piV p.1 p.2 : ℂ))) μs := hInt1.add hInt2
    have h123 : Integrable
        (fun p : ℝ × ℝ ↦ (fuu p * (piFun p.1 p.2 : ℂ) + fu p * (piU p.1 p.2 : ℂ)) +
          (fvv p * (piFun p.1 p.2 : ℂ) + fv p * (piV p.1 p.2 : ℂ)) +
          (fvu p * (hFun p.1 p.2 : ℂ) + fv p * (hU p.1 p.2 : ℂ))) μs := h12.add hInt3
    rw [integral_sub h123 hInt4, integral_add h12 hInt3, integral_add hInt1 hInt2,
      hI1, hI2, hI3, hI4]
    ring
  have hpoint :
      (fun p : ℝ × ℝ ↦
        (fuu p * (piFun p.1 p.2 : ℂ) + fu p * (piU p.1 p.2 : ℂ)) +
          (fvv p * (piFun p.1 p.2 : ℂ) + fv p * (piV p.1 p.2 : ℂ)) +
          (fvu p * (hFun p.1 p.2 : ℂ) + fv p * (hU p.1 p.2 : ℂ)) -
          (fuv p * (hFun p.1 p.2 : ℂ) + fu p * (piU p.1 p.2 : ℂ))) =
      (fun p : ℝ × ℝ ↦
        (2 : ℂ) * (((1 / 2 : ℂ) * (fuu p + fvv p) - fv p) * (piFun p.1 p.2 : ℂ))) := by
    ext p
    rw [hsymm p]
    have hhU_c : (hU p.1 p.2 : ℂ) = -((piV p.1 p.2 : ℂ) + 2 * (piFun p.1 p.2 : ℂ)) := by
      unfold hU; push_cast; ring
    rw [hhU_c]
    ring
  rw [hpoint, integral_const_mul] at hsum
  linear_combination (1 / 2 : ℂ) * hsum

/-! ### Boundary Convergence as $\varepsilon \to 0^+$ and Main BAR Witness Theorem -/

private lemma integrable_symmetricLateralDensity_univ :
    Integrable symmetricLateralDensity volume := by
  have hpos : IntegrableOn symmetricLateralDensity (Ioi (0 : ℝ)) := by
    have h1 := (integrableOn_rpow_mul_exp_neg_rpow (p := (1 : ℝ)) (s := -(1 / 2 : ℝ))
      (by norm_num) zero_lt_one).const_mul (2 * Real.sqrt Real.pi)⁻¹
    refine IntegrableOn.congr_fun h1 (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
    rw [symmetricLateralDensity_def, ite_eq_right hu.ne', abs_of_pos hu,
      Real.rpow_one, Real.rpow_neg hu.le, Real.sqrt_eq_rpow u]
    norm_num
    ring
  have hneg : IntegrableOn symmetricLateralDensity (Iic (0 : ℝ)) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Iio_ae_eq_Iic]
    have hmp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      measurableEmbedding_neg (s := Ioi (0 : ℝ)) (f := symmetricLateralDensity)
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext u; simp
    rw [hpre] at hmp
    have heq : symmetricLateralDensity = symmetricLateralDensity ∘ Neg.neg := by
      ext u; simp [symmetricLateralDensity_def]
    rw [heq]
    exact hmp.mpr hpos
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

private lemma piFun_le_boundary_dom {u ε : ℝ} (hu : u ≠ 0) (hε : 0 < ε) :
    |piFun u ε| ≤ 2 * Real.sqrt 2 * symmetricLateralDensity u := by
  have habs : 0 < |u| := abs_pos.mpr hu
  have hr : 0 < rad u ε := rad_pos hε
  have hr_ge : |u| ≤ rad u ε := abs_le_rad u ε
  rw [abs_of_nonneg (piFun_nonneg u ε)]
  unfold piFun
  rw [symmetricLateralDensity_def, ite_eq_right hu]
  have hfrac : sFun u ε / rad u ε ≤ Real.sqrt 2 / Real.sqrt |u| := by
    have h1 : sFun u ε / rad u ε ≤ Real.sqrt (2 * rad u ε) / rad u ε :=
      div_le_div_of_nonneg_right (sFun_le_sqrt_two_mul_rad hε.le) hr.le
    have h2 : Real.sqrt (2 * rad u ε) / rad u ε = Real.sqrt 2 / Real.sqrt (rad u ε) := by
      rw [Real.sqrt_mul zero_le_two, div_eq_div_iff hr.ne' (Real.sqrt_pos.mpr hr).ne',
        mul_assoc, Real.mul_self_sqrt hr.le]
    have h3 : Real.sqrt 2 / Real.sqrt (rad u ε) ≤ Real.sqrt 2 / Real.sqrt |u| :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg 2) (Real.sqrt_pos.mpr habs)
        (Real.sqrt_le_sqrt hr_ge)
    exact h1.trans (h2.le.trans h3)
  have hexp : Real.exp (-rad u ε - ε) ≤ Real.exp (-|u|) :=
    Real.exp_le_exp.mpr (by linarith)
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hfrac (by positivity :
    0 ≤ (Real.sqrt Real.pi)⁻¹)) hexp (Real.exp_pos _).le (by positivity)
  have hrhs : (Real.sqrt Real.pi)⁻¹ * (Real.sqrt 2 / Real.sqrt |u|) * Real.exp (-|u|) =
      2 * Real.sqrt 2 * ((2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-|u|) / Real.sqrt |u|) := by
    field_simp
  linarith

private lemma hFun_le_boundary_dom {u ε : ℝ} (hu : u ≠ 0) (hε : 0 < ε) :
    |hFun u ε| ≤ 2 * symmetricLateralDensity u := by
  have habs : 0 < |u| := abs_pos.mpr hu
  have hr : 0 < rad u ε := rad_pos hε
  have hs : 0 < sFun u ε := sFun_pos hε
  have hr_ge : |u| ≤ rad u ε := abs_le_rad u ε
  have hs_ge : Real.sqrt |u| ≤ sFun u ε := Real.sqrt_le_sqrt (by linarith)
  unfold hFun
  rw [symmetricLateralDensity_def, ite_eq_right hu, abs_mul, abs_mul, abs_div,
    abs_of_pos (by positivity : 0 < (Real.sqrt Real.pi)⁻¹),
    abs_of_pos (mul_pos hr hs), abs_of_pos (Real.exp_pos _)]
  have hfrac : |u| / (rad u ε * sFun u ε) ≤ 1 / Real.sqrt |u| := by
    calc |u| / (rad u ε * sFun u ε)
      _ ≤ rad u ε / (rad u ε * sFun u ε) :=
          div_le_div_of_nonneg_right hr_ge (mul_pos hr hs).le
      _ = 1 / sFun u ε := by field_simp [hr.ne']
      _ ≤ 1 / Real.sqrt |u| := one_div_le_one_div_of_le (Real.sqrt_pos.mpr habs) hs_ge
  have hexp : Real.exp (-rad u ε - ε) ≤ Real.exp (-|u|) :=
    Real.exp_le_exp.mpr (by linarith)
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hfrac (by positivity :
    0 ≤ (Real.sqrt Real.pi)⁻¹)) hexp (Real.exp_pos _).le (by positivity)
  have hrhs : (Real.sqrt Real.pi)⁻¹ * (1 / Real.sqrt |u|) * Real.exp (-|u|) =
      2 * ((2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-|u|) / Real.sqrt |u|) := by
    field_simp
  linarith

private lemma tendsto_piFun_zero {u : ℝ} (hu : u ≠ 0)
    {εn : ℕ → ℝ} (hε_lim : Tendsto εn atTop (𝓝 0)) :
    Tendsto (fun n ↦ piFun u (εn n)) atTop (𝓝 (2 * symmetricLateralDensity u)) := by
  have habs : 0 < |u| := abs_pos.mpr hu
  have hrad_lim : Tendsto (fun n ↦ rad u (εn n)) atTop (𝓝 |u|) := by
    have h1 : Tendsto (fun n ↦ u ^ 2 + εn n ^ 2) atTop (𝓝 (u ^ 2 + 0 ^ 2)) :=
      tendsto_const_nhds.add (hε_lim.pow 2)
    have h2 := (Real.continuous_sqrt.tendsto (u ^ 2)).comp (by simpa using h1)
    simpa [rad, Function.comp_def, Real.sqrt_sq_eq_abs] using h2
  have hs_lim : Tendsto (fun n ↦ sFun u (εn n)) atTop (𝓝 (Real.sqrt |u|)) := by
    have h1 : Tendsto (fun n ↦ rad u (εn n) + εn n) atTop (𝓝 (|u| + 0)) := hrad_lim.add hε_lim
    have h2 := (Real.continuous_sqrt.tendsto |u|).comp (by simpa using h1)
    simpa [sFun, Function.comp_def] using h2
  have hexp_lim :
      Tendsto (fun n ↦ Real.exp (-rad u (εn n) - εn n)) atTop (𝓝 (Real.exp (-|u|))) := by
    have h1 : Tendsto (fun n ↦ -rad u (εn n) - εn n) atTop (𝓝 (-|u| - 0)) :=
      hrad_lim.neg.sub hε_lim
    have h2 := (Real.continuous_exp.tendsto (-|u|)).comp (by simpa using h1)
    simpa [Function.comp_def] using h2
  have htot : Tendsto (fun n ↦ (Real.sqrt Real.pi)⁻¹ * (sFun u (εn n) / rad u (εn n)) *
      Real.exp (-rad u (εn n) - εn n)) atTop
      (𝓝 ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt |u| / |u|) * Real.exp (-|u|))) :=
    ((tendsto_const_nhds (x := (Real.sqrt Real.pi)⁻¹)).mul
      (hs_lim.div hrad_lim habs.ne')).mul hexp_lim
  have hval : (Real.sqrt Real.pi)⁻¹ * (Real.sqrt |u| / |u|) * Real.exp (-|u|) =
      2 * symmetricLateralDensity u := by
    rw [symmetricLateralDensity_def, ite_eq_right hu]
    have hsq : Real.sqrt |u| ^ 2 = |u| := Real.sq_sqrt habs.le
    have hsp : Real.sqrt |u| ≠ 0 := (Real.sqrt_pos.mpr habs).ne'
    field_simp [habs.ne', hsp]
    nlinarith [hsq]
  rw [hval] at htot
  exact htot

private lemma tendsto_hFun_zero {u : ℝ} (hu : u ≠ 0)
    {εn : ℕ → ℝ} (hε_lim : Tendsto εn atTop (𝓝 0)) :
    Tendsto (fun n ↦ hFun u (εn n)) atTop
      (𝓝 ((if 0 < u then (2 : ℝ) else -2) * symmetricLateralDensity u)) := by
  have habs : 0 < |u| := abs_pos.mpr hu
  have hrad_lim : Tendsto (fun n ↦ rad u (εn n)) atTop (𝓝 |u|) := by
    have h1 : Tendsto (fun n ↦ u ^ 2 + εn n ^ 2) atTop (𝓝 (u ^ 2 + 0 ^ 2)) :=
      tendsto_const_nhds.add (hε_lim.pow 2)
    have h2 := (Real.continuous_sqrt.tendsto (u ^ 2)).comp (by simpa using h1)
    simpa [rad, Function.comp_def, Real.sqrt_sq_eq_abs] using h2
  have hs_lim : Tendsto (fun n ↦ sFun u (εn n)) atTop (𝓝 (Real.sqrt |u|)) := by
    have h1 : Tendsto (fun n ↦ rad u (εn n) + εn n) atTop (𝓝 (|u| + 0)) := hrad_lim.add hε_lim
    have h2 := (Real.continuous_sqrt.tendsto |u|).comp (by simpa using h1)
    simpa [sFun, Function.comp_def] using h2
  have hexp_lim :
      Tendsto (fun n ↦ Real.exp (-rad u (εn n) - εn n)) atTop (𝓝 (Real.exp (-|u|))) := by
    have h1 : Tendsto (fun n ↦ -rad u (εn n) - εn n) atTop (𝓝 (-|u| - 0)) :=
      hrad_lim.neg.sub hε_lim
    have h2 := (Real.continuous_exp.tendsto (-|u|)).comp (by simpa using h1)
    simpa [Function.comp_def] using h2
  have hden_ne : |u| * Real.sqrt |u| ≠ 0 := mul_ne_zero habs.ne' (Real.sqrt_pos.mpr habs).ne'
  have htot : Tendsto (fun n ↦ (Real.sqrt Real.pi)⁻¹ * (u / (rad u (εn n) * sFun u (εn n))) *
      Real.exp (-rad u (εn n) - εn n)) atTop
      (𝓝 ((Real.sqrt Real.pi)⁻¹ * (u / (|u| * Real.sqrt |u|)) * Real.exp (-|u|))) :=
    ((tendsto_const_nhds (x := (Real.sqrt Real.pi)⁻¹)).mul
      ((tendsto_const_nhds (x := u)).div (hrad_lim.mul hs_lim) hden_ne)).mul hexp_lim
  have hval : (Real.sqrt Real.pi)⁻¹ * (u / (|u| * Real.sqrt |u|)) * Real.exp (-|u|) =
      (if 0 < u then (2 : ℝ) else -2) * symmetricLateralDensity u := by
    rw [symmetricLateralDensity_def, ite_eq_right hu]
    split_ifs with hpos
    · rw [abs_of_pos hpos]; field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
    · have hneg : u < 0 := lt_of_le_of_ne (not_lt.mp hpos) hu
      rw [abs_of_neg hneg]; field_simp [hneg.ne, (Real.sqrt_pos.mpr (neg_pos.mpr hneg)).ne']
  rw [hval] at htot
  exact htot

end AuxDensityFlux

/-- Non-vacuity witness for `IsBasicAdjointMeasureTriple`: the explicit symmetric stationary
triple `(symmetricStationaryMeasure, symmetricLateralMeasurePos, symmetricLateralMeasureNeg)`
satisfies the $C_b^2(\mathbb{H}_+)$ Basic Adjoint Relationship for
$(\mu_1, \mu_2, r_+, r_-) = (0, -1, -1, 1)$ (Proposition 3.7). -/
theorem symmetricStationaryMeasure_isBasicAdjointMeasureTriple :
    IsBasicAdjointMeasureTriple (-1) 1 0 (-1)
      symmetricStationaryMeasure symmetricLateralMeasurePos symmetricLateralMeasureNeg := by
  intro f Lf bPos bNeg hf hLf hbPos hbNeg _ _ _
  obtain ⟨hcd, M, hM⟩ := hf
  set M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  let fu : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ f p (1, 0)
  let fv : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ f p (0, 1)
  let fuu : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ (fderiv ℝ f) p (1, 0) (1, 0)
  let fvv : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ (fderiv ℝ f) p (0, 1) (0, 1)
  have hLf_eq : ∀ p : ℝ × ℝ, Lf p = (1 / 2 : ℂ) * (fuu p + fvv p) - fv p := fun ⟨u, v⟩ ↦ by
    have hdu : deriv (fun r : ℝ ↦ f (r, v)) u = fu (u, v) :=
      (hasDerivAt_fst_of_contDiff2 hcd u v).deriv
    have hdv : deriv (fun r : ℝ ↦ f (u, r)) v = fv (u, v) :=
      (hasDerivAt_snd_of_contDiff2 hcd u v).deriv
    have hduu : deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ f (r, v)) s) u = fuu (u, v) := by
      have heq : (fun s : ℝ ↦ deriv (fun r : ℝ ↦ f (r, v)) s) = fun s : ℝ ↦ fu (s, v) :=
        funext fun s ↦ (hasDerivAt_fst_of_contDiff2 hcd s v).deriv
      rw [heq]
      exact (hasDerivAt_fderiv_apply_fst hcd (1, 0) u v).deriv
    have hdvv : deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ f (u, r)) s) v = fvv (u, v) := by
      have heq : (fun s : ℝ ↦ deriv (fun r : ℝ ↦ f (u, r)) s) = fun s : ℝ ↦ fv (u, s) :=
        funext fun s ↦ (hasDerivAt_snd_of_contDiff2 hcd u s).deriv
      rw [heq]
      exact (hasDerivAt_fderiv_apply_snd hcd (0, 1) u v).deriv
    rw [hLf u v, hdu, hdv, hduu, hdvv]
    push_cast
    ring
  have hbPos_eq : ∀ u : ℝ, bPos u = -fu (u, 0) + fv (u, 0) := fun u ↦ by
    rw [hbPos u, (hasDerivAt_fst_of_contDiff2 hcd u 0).deriv,
      (hasDerivAt_snd_of_contDiff2 hcd u 0).deriv]
    push_cast; ring
  have hbNeg_eq : ∀ u : ℝ, bNeg u = fu (u, 0) + fv (u, 0) := fun u ↦ by
    rw [hbNeg u, (hasDerivAt_fst_of_contDiff2 hcd u 0).deriv,
      (hasDerivAt_snd_of_contDiff2 hcd u 0).deriv]
    push_cast; ring
  have hcont1 : Continuous (fderiv ℝ f) := hcd.continuous_fderiv (by decide)
  have hcont2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hcd.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous_fderiv (by decide)
  have hfu_cont : Continuous fu :=
    (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).continuous.comp hcont1
  have hfv_cont : Continuous fv :=
    (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).continuous.comp hcont1
  have hfuu_cont : Continuous fuu :=
    (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).continuous.comp
      ((ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℂ) ((1 : ℝ), (0 : ℝ))).continuous.comp hcont2)
  have hfvv_cont : Continuous fvv :=
    (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).continuous.comp
      ((ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℂ) ((0 : ℝ), (1 : ℝ))).continuous.comp hcont2)
  have hLf_cont : Continuous Lf := by
    have heq : Lf = fun p ↦ (1 / 2 : ℂ) * (fuu p + fvv p) - fv p := funext hLf_eq
    rw [heq]; fun_prop
  have hfu_bd : ∀ p ∈ upperHalfPlane2D, ‖fu p‖ ≤ M' := fun p hp ↦ by
    calc ‖fderiv ℝ f p (1, 0)‖ ≤ ‖fderiv ℝ f p‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ f p‖ := by rw [norm_unit_fst, mul_one]
      _ ≤ M' := (hM p hp).2.1.trans (le_max_left M 0)
  have hfv_bd : ∀ p ∈ upperHalfPlane2D, ‖fv p‖ ≤ M' := fun p hp ↦ by
    calc ‖fderiv ℝ f p (0, 1)‖ ≤ ‖fderiv ℝ f p‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ f p‖ := by rw [norm_unit_snd, mul_one]
      _ ≤ M' := (hM p hp).2.1.trans (le_max_left M 0)
  have hLf_bd : ∀ p ∈ upperHalfPlane2D, ‖Lf p‖ ≤ 2 * M' := fun p hp ↦ by
    have hfuu : ‖fuu p‖ ≤ M' := by
      calc ‖fderiv ℝ (fderiv ℝ f) p (1, 0) (1, 0)‖
        _ ≤ ‖fderiv ℝ (fderiv ℝ f) p (1, 0)‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ (fderiv ℝ f) p‖ * ‖((1 : ℝ), (0 : ℝ))‖ * ‖((1 : ℝ), (0 : ℝ))‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (fderiv ℝ f) p‖ := by rw [norm_unit_fst, mul_one, mul_one]
        _ ≤ M' := (hM p hp).2.2.trans (le_max_left M 0)
    have hfvv : ‖fvv p‖ ≤ M' := by
      calc ‖fderiv ℝ (fderiv ℝ f) p (0, 1) (0, 1)‖
        _ ≤ ‖fderiv ℝ (fderiv ℝ f) p (0, 1)‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ (fderiv ℝ f) p‖ * ‖((0 : ℝ), (1 : ℝ))‖ * ‖((0 : ℝ), (1 : ℝ))‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (fderiv ℝ f) p‖ := by rw [norm_unit_snd, mul_one, mul_one]
        _ ≤ M' := (hM p hp).2.2.trans (le_max_left M 0)
    rw [hLf_eq p]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    calc ‖(1 / 2 : ℂ) * (fuu p + fvv p) - fv p‖
      _ ≤ ‖(1 / 2 : ℂ) * (fuu p + fvv p)‖ + ‖fv p‖ := norm_sub_le _ _
      _ = (1 / 2 : ℝ) * ‖fuu p + fvv p‖ + ‖fv p‖ := by rw [norm_mul, hhalf]
      _ ≤ (1 / 2 : ℝ) * (‖fuu p‖ + ‖fvv p‖) + ‖fv p‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * (M' + M') + M' := by linarith [hfv_bd p hp]
      _ = 2 * M' := by ring
  let εn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < εn n := fun n ↦ by dsimp [εn]; positivity
  have hε_lim : Tendsto εn atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  -- Sequence of strip identities
  have hstrip : ∀ n : ℕ,
      (∫ p : ℝ × ℝ, (univ ×ˢ Ioi (εn n)).indicator
        (fun q ↦ Lf q * (symmetricDensity q.1 q.2 : ℂ)) p) +
      (1 / 2 : ℂ) * (∫ u : ℝ, fv (u, εn n) * (piFun u (εn n) : ℂ)) -
      (1 / 2 : ℂ) * (∫ u : ℝ, fu (u, εn n) * (hFun u (εn n) : ℂ)) = 0 := fun n ↦ by
    have hs := strip_bar_identity ⟨hcd, M, hM⟩ (hε_pos n)
    rw [prod_restrict_Ioi_eq (εn n),
      ← integral_indicator (MeasurableSet.univ.prod measurableSet_Ioi)] at hs
    have hind : (univ ×ˢ Ioi (εn n)).indicator
        (fun q : ℝ × ℝ ↦
          ((1 / 2 : ℂ) * (fuu q + fvv q) - fv q) * (piFun q.1 q.2 : ℂ)) =
        (univ ×ˢ Ioi (εn n)).indicator
          (fun q : ℝ × ℝ ↦ Lf q * (symmetricDensity q.1 q.2 : ℂ)) := by
      ext q
      by_cases hq : q ∈ univ ×ˢ Ioi (εn n)
      · rw [indicator_of_mem hq, indicator_of_mem hq, hLf_eq q,
          piFun_eq_symmetricDensity ((hε_pos n).trans hq.2)]
      · rw [indicator_of_notMem hq, indicator_of_notMem hq]
    rw [← hind]
    exact hs
  -- Limit 1: Interior integral
  have hmeas_sym : Measurable (fun p : ℝ × ℝ ↦ symmetricDensity p.1 p.2) := by
    simp only [symmetricDensity_def]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) (by fun_prop)
      measurable_const
  have hlim_int : Tendsto
      (fun n : ℕ ↦ ∫ p : ℝ × ℝ, (univ ×ˢ Ioi (εn n)).indicator
        (fun q ↦ Lf q * (symmetricDensity q.1 q.2 : ℂ)) p)
      atTop (𝓝 (∫ p : ℝ × ℝ, Lf p ∂symmetricStationaryMeasure)) := by
    have htarget : (∫ p : ℝ × ℝ, Lf p ∂symmetricStationaryMeasure) =
        ∫ p : ℝ × ℝ, Lf p * (symmetricDensity p.1 p.2 : ℂ) := by
      rw [symmetricStationaryMeasure_def,
        integral_withDensity_eq_integral_toReal_smul hmeas_sym.ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (symmetricDensity_nonneg p.1 p.2), Complex.real_smul, mul_comm]
    rw [htarget]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (μ := volume)
      (fun p : ℝ × ℝ ↦ 2 * M' * symmetricDensity p.1 p.2)
      (fun n ↦ ((hLf_cont.measurable.mul
        (Complex.continuous_ofReal.measurable.comp hmeas_sym)).indicator
        (MeasurableSet.univ.prod measurableSet_Ioi)).aestronglyMeasurable)
      (symmetricDensity_integrable.const_mul (2 * M'))
      (fun n ↦ Eventually.of_forall fun p ↦ ?_)
      (Eventually.of_forall fun p ↦ ?_)
    · by_cases hp : p ∈ univ ×ˢ Ioi (εn n)
      · rw [indicator_of_mem hp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (symmetricDensity_nonneg p.1 p.2)]
        exact mul_le_mul_of_nonneg_right (hLf_bd p ((hε_pos n).trans hp.2).le)
          (symmetricDensity_nonneg p.1 p.2)
      · rw [indicator_of_notMem hp, norm_zero]
        exact mul_nonneg (by positivity) (symmetricDensity_nonneg p.1 p.2)
    · by_cases hv : 0 < p.2
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_order.mp hε_lim).2 p.2 hv] with n hn
        have hmem : p ∈ univ ×ˢ Ioi (εn n) := Set.mk_mem_prod (mem_univ _) hn
        exact (indicator_of_mem hmem (fun q ↦ Lf q * (symmetricDensity q.1 q.2 : ℂ))).symm
      · have h0 : symmetricDensity p.1 p.2 = 0 := by simp [symmetricDensity_def, hv]
        have hconst : ∀ n : ℕ, (univ ×ˢ Ioi (εn n)).indicator
            (fun q ↦ Lf q * (symmetricDensity q.1 q.2 : ℂ)) p = 0 := fun n ↦ by
          by_cases hp : p ∈ univ ×ˢ Ioi (εn n)
          · rw [indicator_of_mem hp, h0]; simp
          · exact indicator_of_notMem hp _
        simp only [hconst, h0, Complex.ofReal_zero, mul_zero]
        exact tendsto_const_nhds
  -- Limit 2: First boundary integral (fv * piFun)
  have hpi_meas_u : ∀ n : ℕ, Measurable (fun u : ℝ ↦ (piFun u (εn n) : ℂ)) := fun n ↦ by
    unfold piFun sFun rad; fun_prop
  have hh_meas_u : ∀ n : ℕ, Measurable (fun u : ℝ ↦ (hFun u (εn n) : ℂ)) := fun n ↦ by
    unfold hFun sFun rad; fun_prop
  have hne_ae : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
    rw [ae_iff]
    simp
  have hlim_b1 : Tendsto
      (fun n : ℕ ↦ (1 / 2 : ℂ) * ∫ u : ℝ, fv (u, εn n) * (piFun u (εn n) : ℂ))
      atTop (𝓝 (∫ u : ℝ, fv (u, 0) * (symmetricLateralDensity u : ℂ))) := by
    have hlim_raw : Tendsto
        (fun n : ℕ ↦ ∫ u : ℝ, fv (u, εn n) * (piFun u (εn n) : ℂ))
        atTop (𝓝 (∫ u : ℝ, fv (u, 0) * ((2 * symmetricLateralDensity u : ℝ) : ℂ))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (μ := volume)
        (fun u : ℝ ↦ M' * (2 * Real.sqrt 2 * symmetricLateralDensity u))
        (fun n ↦ ((hfv_cont.comp (continuous_id.prodMk continuous_const)).measurable.mul
          (hpi_meas_u n)).aestronglyMeasurable)
        ((integrable_symmetricLateralDensity_univ.const_mul (2 * Real.sqrt 2)).const_mul M')
        (fun n ↦ ?_) ?_
      · filter_upwards [hne_ae] with u hu
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hfv_bd (u, εn n) (hε_pos n).le) (piFun_le_boundary_dom hu (hε_pos n))
          (abs_nonneg _) hM'_nn
      · filter_upwards [hne_ae] with u hu
        have hfv_lim : Tendsto (fun n ↦ fv (u, εn n)) atTop (𝓝 (fv (u, 0))) := by
          have hp : Tendsto (fun n ↦ (u, εn n)) atTop (𝓝 (u, 0)) :=
            tendsto_const_nhds.prodMk_nhds hε_lim
          exact (hfv_cont.tendsto (u, 0)).comp hp
        have hpi_lim : Tendsto (fun n ↦ (piFun u (εn n) : ℂ)) atTop
            (𝓝 ((2 * symmetricLateralDensity u : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto _).comp (tendsto_piFun_zero hu hε_lim)
        exact hfv_lim.mul hpi_lim
    have hmul := (tendsto_const_nhds (x := (1 / 2 : ℂ))).mul hlim_raw
    have hrhs : (1 / 2 : ℂ) * ∫ u : ℝ, fv (u, 0) * ((2 * symmetricLateralDensity u : ℝ) : ℂ) =
        ∫ u : ℝ, fv (u, 0) * (symmetricLateralDensity u : ℂ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      push_cast; ring
    rw [hrhs] at hmul
    exact hmul
  -- Limit 3: Second boundary integral (fu * hFun)
  have hlim_b2 : Tendsto
      (fun n : ℕ ↦ (1 / 2 : ℂ) * ∫ u : ℝ, fu (u, εn n) * (hFun u (εn n) : ℂ))
      atTop (𝓝 (∫ u : ℝ, ((if 0 < u then (1 : ℂ) else -1) * fu (u, 0)) *
        (symmetricLateralDensity u : ℂ))) := by
    have hlim_raw : Tendsto
        (fun n : ℕ ↦ ∫ u : ℝ, fu (u, εn n) * (hFun u (εn n) : ℂ))
        atTop (𝓝 (∫ u : ℝ, fu (u, 0) *
          (((if 0 < u then (2 : ℝ) else -2) * symmetricLateralDensity u : ℝ) : ℂ))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (μ := volume)
        (fun u : ℝ ↦ M' * (2 * symmetricLateralDensity u))
        (fun n ↦ ((hfu_cont.comp (continuous_id.prodMk continuous_const)).measurable.mul
          (hh_meas_u n)).aestronglyMeasurable)
        ((integrable_symmetricLateralDensity_univ.const_mul 2).const_mul M')
        (fun n ↦ ?_) ?_
      · filter_upwards [hne_ae] with u hu
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hfu_bd (u, εn n) (hε_pos n).le) (hFun_le_boundary_dom hu (hε_pos n))
          (abs_nonneg _) hM'_nn
      · filter_upwards [hne_ae] with u hu
        have hfu_lim : Tendsto (fun n ↦ fu (u, εn n)) atTop (𝓝 (fu (u, 0))) := by
          have hp : Tendsto (fun n ↦ (u, εn n)) atTop (𝓝 (u, 0)) :=
            tendsto_const_nhds.prodMk_nhds hε_lim
          exact (hfu_cont.tendsto (u, 0)).comp hp
        have hh_lim : Tendsto (fun n ↦ (hFun u (εn n) : ℂ)) atTop
            (𝓝 (((if 0 < u then (2 : ℝ) else -2) * symmetricLateralDensity u : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto _).comp (tendsto_hFun_zero hu hε_lim)
        exact hfu_lim.mul hh_lim
    have hmul := (tendsto_const_nhds (x := (1 / 2 : ℂ))).mul hlim_raw
    have hrhs : (1 / 2 : ℂ) * ∫ u : ℝ, fu (u, 0) *
          (((if 0 < u then (2 : ℝ) else -2) * symmetricLateralDensity u : ℝ) : ℂ) =
        ∫ u : ℝ, ((if 0 < u then (1 : ℂ) else -1) * fu (u, 0)) *
          (symmetricLateralDensity u : ℂ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      split_ifs <;> (push_cast; ring)
    rw [hrhs] at hmul
    exact hmul
  -- Combine all three limits
  have hlim_tot := (hlim_int.add hlim_b1).sub hlim_b2
  have hlim_zero : Tendsto
      (fun n : ℕ ↦
        (∫ p : ℝ × ℝ, (univ ×ˢ Ioi (εn n)).indicator
          (fun q ↦ Lf q * (symmetricDensity q.1 q.2 : ℂ)) p) +
        (1 / 2 : ℂ) * (∫ u : ℝ, fv (u, εn n) * (piFun u (εn n) : ℂ)) -
        (1 / 2 : ℂ) * (∫ u : ℝ, fu (u, εn n) * (hFun u (εn n) : ℂ)))
      atTop (𝓝 0) := by
    simpa only [hstrip] using tendsto_const_nhds
  have heq0 := tendsto_nhds_unique hlim_tot hlim_zero
  -- Rewrite the boundary integral difference as ∫ bPos ∂πPos + ∫ bNeg ∂πNeg
  have hlat_meas : Measurable (fun u : ℝ ↦ symmetricLateralDensity u) := by
    simp only [symmetricLateralDensity_def]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  have hlat_nn : ∀ u : ℝ, 0 ≤ symmetricLateralDensity u := fun u ↦ by
    rw [symmetricLateralDensity_def]
    split_ifs
    · exact le_rfl
    · positivity
  have hInt_b1 : Integrable (fun u : ℝ ↦ fv (u, 0) * (symmetricLateralDensity u : ℂ)) volume := by
    refine (integrable_symmetricLateralDensity_univ.const_mul M').mono'
      ((hfv_cont.comp (continuous_id.prodMk continuous_const)).measurable.mul
        (Complex.continuous_ofReal.measurable.comp hlat_meas)).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlat_nn u)]
    exact mul_le_mul_of_nonneg_right
      (hfv_bd (u, 0) (mem_upperHalfPlane2D_iff.mpr le_rfl)) (hlat_nn u)
  have hInt_b2 : Integrable
      (fun u : ℝ ↦ ((if 0 < u then (1 : ℂ) else -1) * fu (u, 0)) *
        (symmetricLateralDensity u : ℂ)) volume := by
    have hmeas_sgn : Measurable (fun u : ℝ ↦ if 0 < u then (1 : ℂ) else -1) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        measurable_const
    refine (integrable_symmetricLateralDensity_univ.const_mul M').mono'
      ((hmeas_sgn.mul (hfu_cont.comp (continuous_id.prodMk continuous_const)).measurable).mul
        (Complex.continuous_ofReal.measurable.comp hlat_meas)).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlat_nn u)]
    have hsgn : ‖if 0 < u then (1 : ℂ) else -1‖ = 1 := by split_ifs <;> simp
    rw [hsgn, one_mul]
    exact mul_le_mul_of_nonneg_right
      (hfu_bd (u, 0) (mem_upperHalfPlane2D_iff.mpr le_rfl)) (hlat_nn u)
  have hInt_diff : Integrable
      (fun u : ℝ ↦ fv (u, 0) * (symmetricLateralDensity u : ℂ) -
        ((if 0 < u then (1 : ℂ) else -1) * fu (u, 0)) *
          (symmetricLateralDensity u : ℂ)) volume := hInt_b1.sub hInt_b2
  have hbd_eq :
      (∫ u : ℝ, fv (u, 0) * (symmetricLateralDensity u : ℂ)) -
      (∫ u : ℝ, ((if 0 < u then (1 : ℂ) else -1) * fu (u, 0)) *
        (symmetricLateralDensity u : ℂ)) =
      (∫ u : ℝ, bPos u ∂symmetricLateralMeasurePos) +
      (∫ u : ℝ, bNeg u ∂symmetricLateralMeasureNeg) := by
    rw [← integral_sub hInt_b1 hInt_b2, ← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hInt_diff.integrableOn hInt_diff.integrableOn,
      add_comm]
    have hpos_eq :
        ∫ u in Ioi (0 : ℝ),
          (fv (u, 0) * (symmetricLateralDensity u : ℂ) -
            ((if 0 < u then (1 : ℂ) else -1) * fu (u, 0)) *
              (symmetricLateralDensity u : ℂ)) =
        ∫ u : ℝ, bPos u ∂symmetricLateralMeasurePos := by
      rw [symmetricLateralMeasurePos_def,
        integral_withDensity_eq_integral_toReal_smul hlat_meas.ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
        posAxis_def, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      simp only [hu, ↓reduceIte, hbPos_eq u, ENNReal.toReal_ofReal (hlat_nn u), Complex.real_smul]
      ring
    have hneg_eq :
        ∫ u in Iic (0 : ℝ),
          (fv (u, 0) * (symmetricLateralDensity u : ℂ) -
            ((if 0 < u then (1 : ℂ) else -1) * fu (u, 0)) *
              (symmetricLateralDensity u : ℂ)) =
        ∫ u : ℝ, bNeg u ∂symmetricLateralMeasureNeg := by
      rw [symmetricLateralMeasureNeg_def,
        integral_withDensity_eq_integral_toReal_smul hlat_meas.ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
        negAxis_def]
      refine setIntegral_congr_fun measurableSet_Iic fun u (hu : u ≤ 0) ↦ ?_
      simp only [not_lt.mpr hu, ↓reduceIte, hbNeg_eq u, ENNReal.toReal_ofReal (hlat_nn u),
        Complex.real_smul]
      ring
    rw [hpos_eq, hneg_eq]
  rw [add_sub_assoc, hbd_eq, ← add_assoc] at heq0
  exact heq0

/-- Existence and non-vacuity of a recurrent stationary $C_b^2(\mathbb{H}_+)$ BAR probability
triple supported on $(\mathbb{H}_+, \mathbb{R}_+, \mathbb{R}_-)$: witnessed by the explicit
symmetric triple `(symmetricStationaryMeasure, symmetricLateralMeasurePos,
symmetricLateralMeasureNeg)` at $(\mu_1, \mu_2, r_+, r_-) = (0, -1, -1, 1)$. -/
theorem exists_recurrent_basicAdjointMeasureTriple :
    ∃ (rPos rNeg mu1 mu2 : ℝ) (πMeasure : Measure (ℝ × ℝ)) (πPos πNeg : Measure ℝ),
      IsRecurrent rPos rNeg mu1 mu2 ∧
      IsProbabilityMeasure πMeasure ∧
      IsFiniteMeasure πPos ∧
      IsFiniteMeasure πNeg ∧
      (∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D) ∧
      (∀ᵐ u ∂πPos, u ∈ posAxis) ∧
      (∀ᵐ u ∂πNeg, u ∈ negAxis) ∧
      IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure πPos πNeg :=
  ⟨-1, 1, 0, -1, symmetricStationaryMeasure, symmetricLateralMeasurePos,
    symmetricLateralMeasureNeg, symmetric_isRecurrent, inferInstance, inferInstance,
    inferInstance, symmetricStationaryMeasure_ae_upperHalfPlane2D,
    symmetricLateralMeasurePos_ae_posAxis, symmetricLateralMeasureNeg_ae_negAxis,
    symmetricStationaryMeasure_isBasicAdjointMeasureTriple⟩

end Papers.arxiv_2604_27951
