module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert L. Frank, Paata Ivanisvili, "A
   counterexample to the Kato conjecture for positive commutators", arXiv:2608.07805 (v1),
   https://arxiv.org/abs/2608.07805. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07805.KatoBSequence
public import Papers.arxiv_2608_07805.TraceRayleigh

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Residual Estimate for $e_0$ and Sharp Operator Norm Bound $\|T_{\mathrm{even}}\| \le 0.64$

This module completes Section 3 (`\label{sec:normbound}`) of Rupert L. Frank and Paata Ivanisvili,
*A counterexample to the Kato conjecture for positive commutators* (`arXiv:2608.07805v1`):

1. Exact evaluation of the cosine-hyperbolic moments
   $\int_I e_n(\theta) \cos\theta \cosh(r\theta)\,d\theta = (-1)^n \sqrt{2/\pi}\,
   r \sinh(\pi r / 2)\, d_n(r)$ (`integral_evenCosBasis_mul_aRFun`), where
   $d_n(r) = (r^2 + 4n^2)^{-1} - (r^2 + 4(n+1)^2)^{-1}$ (`katoD`).
2. Polarization of the quadratic-form representation of $T_{\mathrm{even}}$ to obtain the matrix
   elements $\langle e_n, T_{\mathrm{even}} e_0 \rangle = \frac{(-1)^n}{\pi} \int_0^\infty
   r^3 (1 - e^{-\pi r}) d_n(r) d_0(r)\,dr$ (`inner_evenCosBasis_katoTeven_zero`) and the upper
   bound $|\langle e_n, T_{\mathrm{even}} e_0 \rangle| \le \frac{1}{\pi}\Delta_n$ for $n \ge 1$
   (`norm_inner_evenCosBasis_katoTeven_zero_le`).
3. Parseval's identity in $L^2_{\mathrm{even}}(I)$ and the telescoping tail bound from
   `KatoBSequence` yielding $\rho_0^2 = \|T_{\mathrm{even}} e_0 - a_0 e_0\|^2 \le
   \frac{1}{\pi^2}(\Delta_1^2 + \Delta_2^2 + \Delta_3 b_3) < 0.0089$
   (`norm_sq_katoTeven_apply_sub_le`, `norm_sq_katoTeven_apply_sub_lt`).
4. Combination with the trace-residual estimate `opNorm_le_of_trace_residual` and the bounds on
   $\tau$ and $a_0$ from `TraceRayleigh` to conclude $\|T_{\mathrm{even}}\| \le 0.64$
   (`norm_katoTeven_le`).

## Main declarations

* `Papers.«arxiv-2608.07805».katoD`, `Papers.«arxiv-2608.07805».katoD_def`,
  `Papers.«arxiv-2608.07805».katoD_nonneg`.
* `Papers.«arxiv-2608.07805».integral_evenCosBasis_mul_aRFun`: exact hyperbolic-cosine inner
  product with $e_n$.
* `Papers.«arxiv-2608.07805».inner_evenCosBasis_katoTeven_zero`,
  `Papers.«arxiv-2608.07805».norm_inner_evenCosBasis_katoTeven_zero_le`: matrix elements
  $\langle e_n, T_{\mathrm{even}} e_0 \rangle$ and their $\Delta_n / \pi$ upper bound.
* `Papers.«arxiv-2608.07805».norm_sq_katoTeven_apply_sub_le`,
  `Papers.«arxiv-2608.07805».norm_sq_katoTeven_apply_sub_lt`: residual bound $\rho_0^2 \le
  \pi^{-2}(\Delta_1^2 + \Delta_2^2 + \Delta_3 b_3) < 0.0089$ (`lem:e0-residual`).
* `Papers.«arxiv-2608.07805».norm_katoTeven_le`: sharp norm bound $\|T_{\mathrm{even}}\| \le 0.64$
  (`prop:normbound`).

## Source correspondence

Corresponds to `main_v4.tex` (`arXiv:2608.07805v1`):
* Section 1 (`\label{prop:normbound}`): `norm_katoTeven_le`.
* Section 3.2 (`\label{lem:e0-residual}`, `\label{eq:rho-explicit-bound}`, `\label{eq:e0-residual}`,
  `\label{eq:An-formula}`, `\label{eq:dn-def}`, `\label{eq:T-matrix-e0}`,
  `\label{eq:T-matrix-upper}`): `katoD`, `integral_evenCosBasis_mul_aRFun`,
  `inner_evenCosBasis_katoTeven_zero`, `norm_inner_evenCosBasis_katoTeven_zero_le`,
  `norm_sq_katoTeven_apply_sub_le`, `norm_sq_katoTeven_apply_sub_lt`.
* Section 3.2 (`Proof of Proposition \ref{prop:normbound}`): `norm_katoTeven_le`.

-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace Papers.arxiv_2608_07805

/-! ### 1. Rational profiles $d_n(r)$ and moments of $e_n(\theta) \cos\theta \cosh(r\theta)$ -/

section CosineMoments

/-- The rational spectral profile
$d_n(r) = \frac{1}{r^2 + 4n^2} - \frac{1}{r^2 + 4(n+1)^2}$. -/
def katoD (n : ℕ) (r : ℝ) : ℝ :=
  1 / (r ^ 2 + 4 * (n : ℝ) ^ 2) - 1 / (r ^ 2 + 4 * ((n + 1 : ℕ) : ℝ) ^ 2)

/-- Definitional characterization of `katoD`. -/
theorem katoD_def (n : ℕ) (r : ℝ) :
    katoD n r = 1 / (r ^ 2 + 4 * (n : ℝ) ^ 2) - 1 / (r ^ 2 + 4 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  rw [katoD]

/-- Measurability of `katoD n`. -/
private lemma measurable_katoD (n : ℕ) : Measurable (katoD n) := by
  have hfn : katoD n = fun r : ℝ ↦
      1 / (r ^ 2 + 4 * (n : ℝ) ^ 2) - 1 / (r ^ 2 + 4 * ((n + 1 : ℕ) : ℝ) ^ 2) :=
    funext (katoD_def n)
  rw [hfn]
  fun_prop

/-- Nonnegativity of `katoD n r` whenever `n ≥ 1` or `r ≠ 0`. -/
theorem katoD_nonneg {n : ℕ} {r : ℝ} (h : 1 ≤ n ∨ r ≠ 0) : 0 ≤ katoD n r := by
  rw [katoD_def, sub_nonneg]
  have hpos1 : 0 < r ^ 2 + 4 * (n : ℝ) ^ 2 := by
    rcases h with hn | hr
    · have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
      nlinarith [sq_nonneg r]
    · positivity
  have hle : r ^ 2 + 4 * (n : ℝ) ^ 2 ≤ r ^ 2 + 4 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact one_div_le_one_div_of_le hpos1 hle

private lemma hasDerivAt_const_mul' (c θ : ℝ) : HasDerivAt (fun x : ℝ ↦ c * x) c θ := by
  simpa using (hasDerivAt_id' θ).const_mul c

private lemma hasDerivAt_sinh (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (Real.exp y - Real.exp (-y)) / 2)
      ((Real.exp x - Real.exp (-x) * (-1)) / 2) x :=
    ((Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall Real.sinh_eq)).congr_deriv ?_
  rw [Real.cosh_eq]
  ring

private lemma hasDerivAt_cosh (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (Real.exp y + Real.exp (-y)) / 2)
      ((Real.exp x + Real.exp (-x) * (-1)) / 2) x :=
    ((Real.hasDerivAt_exp x).add ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall Real.cosh_eq)).congr_deriv ?_
  rw [Real.sinh_eq]
  ring

private lemma integral_cos_two_mul_cosh (k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      Real.cos (((2 * k : ℕ) : ℝ) * θ) * Real.cosh (r * θ) =
      2 * (-1 : ℝ) ^ k * r * Real.sinh (Real.pi * r / 2) / (r ^ 2 + 4 * (k : ℝ) ^ 2) := by
  have hden : r ^ 2 + 4 * (k : ℝ) ^ 2 ≠ 0 := by positivity
  let c : ℝ := ((2 * k : ℕ) : ℝ)
  let F : ℝ → ℝ := fun θ ↦
    (r * Real.cos (c * θ) * Real.sinh (r * θ) + c * Real.sin (c * θ) * Real.cosh (r * θ)) /
      (r ^ 2 + 4 * (k : ℝ) ^ 2)
  have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi / 2) (Real.pi / 2),
      HasDerivAt F (Real.cos (c * θ) * Real.cosh (r * θ)) θ := by
    intro θ _
    have hd_cos : HasDerivAt (fun x : ℝ ↦ Real.cos (c * x)) (-Real.sin (c * θ) * c) θ := by
      convert (Real.hasDerivAt_cos (c * θ)).comp θ (hasDerivAt_const_mul' c θ) using 1; rfl
    have hd_sin : HasDerivAt (fun x : ℝ ↦ Real.sin (c * x)) (Real.cos (c * θ) * c) θ := by
      convert (Real.hasDerivAt_sin (c * θ)).comp θ (hasDerivAt_const_mul' c θ) using 1; rfl
    have hd_sinh : HasDerivAt (fun x : ℝ ↦ Real.sinh (r * x)) (Real.cosh (r * θ) * r) θ := by
      convert (hasDerivAt_sinh (r * θ)).comp θ (hasDerivAt_const_mul' r θ) using 1; rfl
    have hd_cosh : HasDerivAt (fun x : ℝ ↦ Real.cosh (r * x)) (Real.sinh (r * θ) * r) θ := by
      convert (hasDerivAt_cosh (r * θ)).comp θ (hasDerivAt_const_mul' r θ) using 1; rfl
    have hnum : HasDerivAt (fun x : ℝ ↦
        r * Real.cos (c * x) * Real.sinh (r * x) + c * Real.sin (c * x) * Real.cosh (r * x))
        ((r ^ 2 + 4 * (k : ℝ) ^ 2) * (Real.cos (c * θ) * Real.cosh (r * θ))) θ := by
      have h1 := ((hd_cos.const_mul r).mul hd_sinh).add ((hd_sin.const_mul c).mul hd_cosh)
      refine h1.congr_deriv ?_
      dsimp only [c]
      push_cast
      ring
    refine (hnum.div_const (r ^ 2 + 4 * (k : ℝ) ^ 2)).congr_deriv ?_
    field_simp [hden]
  have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.cos (c * θ) * Real.cosh (r * θ))
      volume (-Real.pi / 2) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hc_hi : c * (Real.pi / 2) = (k : ℝ) * Real.pi := by dsimp only [c]; push_cast; ring
  have hc_lo : c * (-Real.pi / 2) = -((k : ℝ) * Real.pi) := by dsimp only [c]; push_cast; ring
  have hr_lo : r * (-Real.pi / 2) = -(Real.pi * r / 2) := by ring
  have hr_hi : r * (Real.pi / 2) = Real.pi * r / 2 := by ring
  dsimp only [F]
  rw [hc_hi, hc_lo, hr_hi, hr_lo, Real.sin_neg, Real.cos_neg, Real.sinh_neg,
    Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  ring

/-- **Equation (`eq:An-formula`)**: for every $n \ge 0$ and $r \ne 0$,
$$\int_I e_n(\theta) \cos\theta \cosh(r\theta)\,d\theta = (-1)^n \sqrt{\frac{2}{\pi}}\,
r \sinh\!\left(\frac{\pi r}{2}\right) d_n(r).$$ -/
theorem integral_evenCosBasis_mul_aRFun (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    ∫ θ, ((evenCosBasis n : evenSubspace) : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI =
      (((-1 : ℝ) ^ n * Real.sqrt (2 / Real.pi) * r * Real.sinh (Real.pi * r / 2) *
        katoD n r : ℝ) : ℂ) := by
  have h_ae : (fun θ ↦ ((evenCosBasis n : evenSubspace) : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ)) =ᵐ[
      muI] fun θ ↦ (Real.sqrt (2 / Real.pi) : ℂ) *
      (((Real.cos (((2 * n : ℕ) : ℝ) * θ) * Real.cosh (r * θ) +
        Real.cos (((2 * (n + 1) : ℕ) : ℝ) * θ) * Real.cosh (r * θ)) / 2 : ℝ) : ℂ) := by
    filter_upwards [coeFn_evenCosBasis n] with θ hθ
    rw [hθ, evenCosBasisFun_def, aRFun_def]
    have hprod : 2 * (Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ) * Real.cos θ) =
        Real.cos (((2 * n : ℕ) : ℝ) * θ) + Real.cos (((2 * (n + 1) : ℕ) : ℝ) * θ) := by
      have h := Real.two_mul_cos_mul_cos (((2 * n + 1 : ℕ) : ℝ) * θ) θ
      have h1 : ((2 * n + 1 : ℕ) : ℝ) * θ - θ = ((2 * n : ℕ) : ℝ) * θ := by push_cast; ring
      have h2 : ((2 * n + 1 : ℕ) : ℝ) * θ + θ = ((2 * (n + 1) : ℕ) : ℝ) * θ := by push_cast; ring
      rw [h1, h2] at h
      linarith
    have hreal : (Real.sqrt (2 / Real.pi) * Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ)) *
        (Real.cos θ * Real.cosh (r * θ)) =
        Real.sqrt (2 / Real.pi) * ((Real.cos (((2 * n : ℕ) : ℝ) * θ) * Real.cosh (r * θ) +
          Real.cos (((2 * (n + 1) : ℕ) : ℝ) * θ) * Real.cosh (r * θ)) / 2) := by
      calc (Real.sqrt (2 / Real.pi) * Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ)) *
            (Real.cos θ * Real.cosh (r * θ))
          = Real.sqrt (2 / Real.pi) *
              ((2 * (Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ) * Real.cos θ)) *
                Real.cosh (r * θ) / 2) := by
            ring
        _ = Real.sqrt (2 / Real.pi) * ((Real.cos (((2 * n : ℕ) : ℝ) * θ) * Real.cosh (r * θ) +
              Real.cos (((2 * (n + 1) : ℕ) : ℝ) * θ) * Real.cosh (r * θ)) / 2) := by
            rw [hprod]; ring
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
  have hi1 : IntervalIntegrable
      (fun θ : ℝ ↦ Real.cos (((2 * n : ℕ) : ℝ) * θ) * Real.cosh (r * θ))
      volume (-Real.pi / 2) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ : ℝ ↦ Real.cos (((2 * (n + 1) : ℕ) : ℝ) * θ) * Real.cosh (r * θ))
      volume (-Real.pi / 2) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [integral_congr_ae h_ae, integral_const_mul, muI_def, katoI_def,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_ofReal, intervalIntegral.integral_div,
    intervalIntegral.integral_add hi1 hi2,
    integral_cos_two_mul_cosh n hr, integral_cos_two_mul_cosh (n + 1) hr, ← Complex.ofReal_mul]
  congr 1
  rw [katoD_def, pow_succ]
  ring

end CosineMoments

/-! ### 2. Matrix elements $\langle e_n, T_{\mathrm{even}} e_0 \rangle$ and $\Delta_n/\pi$ bound -/

section MatrixElements

private lemma integrableOn_inner_aRFun_sq_weighted (u : evenSubspace) :
    IntegrableOn (fun r : ℝ ↦ (r / (Real.exp (Real.pi * r) - 1)) *
      ‖∫ θ, (u : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI‖ ^ 2) (Set.Ioi 0) := by
  have hcont : Continuous (fun r : ℝ ↦
      ∫ θ, (u : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI) := by
    rw [continuous_iff_continuousAt]
    intro r₀
    let C : ℝ := Real.exp ((|r₀| + 1) * Real.pi)
    have hmeas : ∀ᶠ r in 𝓝 r₀, AEStronglyMeasurable
        (fun θ ↦ (u : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ)) muI :=
      Filter.Eventually.of_forall fun r ↦
        ((Lp.aestronglyMeasurable (u : Lp ℂ 2 muI)).mul
          (Lp.aestronglyMeasurable (aRLp r))).congr
          (Filter.EventuallyEq.mul (Filter.EventuallyEq.refl _ _) (coeFn_aRLp r))
    have hset : ∀ᵐ θ ∂muI, θ ∈ katoI := by
      rw [muI_def]
      exact ae_restrict_mem measurableSet_katoI
    have hbound : ∀ᶠ r in 𝓝 r₀, ∀ᵐ θ ∂muI,
        ‖(u : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ)‖ ≤ ‖(u : Lp ℂ 2 muI) θ‖ * C := by
      filter_upwards [Metric.ball_mem_nhds r₀ zero_lt_one] with r hr
      have hrm : |r| ≤ |r₀| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hr
        linarith [abs_sub_abs_le_abs_sub r r₀]
      filter_upwards [hset] with θ hθ
      rw [katoI_def, Set.mem_Ioo] at hθ
      have hθ_abs : |θ| ≤ Real.pi := by
        rw [abs_le]; constructor <;> linarith [Real.pi_pos]
      have hrθ : |r * θ| ≤ (|r₀| + 1) * Real.pi := by
        rw [abs_mul]
        exact mul_le_mul hrm hθ_abs (abs_nonneg θ) (by positivity)
      have hcosh : Real.cosh (r * θ) ≤ C := by
        dsimp only [C]
        rw [Real.cosh_eq]
        have h1 : Real.exp (r * θ) ≤ Real.exp ((|r₀| + 1) * Real.pi) :=
          Real.exp_le_exp.2 ((le_abs_self _).trans hrθ)
        have h2 : Real.exp (-(r * θ)) ≤ Real.exp ((|r₀| + 1) * Real.pi) :=
          Real.exp_le_exp.2 ((neg_le_abs _).trans hrθ)
        linarith
      rw [norm_mul, aRFun_def, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.cosh_pos _)]
      have hcos_le : |Real.cos θ| * Real.cosh (r * θ) ≤ 1 * C :=
        mul_le_mul (Real.abs_cos_le_one θ) hcosh (Real.cosh_pos _).le zero_le_one
      nlinarith [norm_nonneg ((u : Lp ℂ 2 muI) θ)]
    have hdom : Integrable (fun θ ↦ ‖(u : Lp ℂ 2 muI) θ‖ * C) muI :=
      ((Lp.memLp (u : Lp ℂ 2 muI)).norm.integrable one_le_two).mul_const C
    have hcont_pt : ∀ᵐ θ ∂muI,
        ContinuousAt (fun r ↦ (u : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ)) r₀ := by
      refine Filter.Eventually.of_forall fun θ ↦ ?_
      have hfn : (fun r ↦ (u : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ)) =
          fun r ↦ (u : Lp ℂ 2 muI) θ * ((Real.cos θ * Real.cosh (r * θ) : ℝ) : ℂ) := by
        ext r; rw [aRFun_def]
      rw [hfn]
      fun_prop
    exact continuousAt_of_dominated hmeas hbound hdom hcont_pt
  have hw_meas : AEStronglyMeasurable (fun r : ℝ ↦ r / (Real.exp (Real.pi * r) - 1))
      (volume.restrict (Set.Ioi 0)) :=
    (by fun_prop : Measurable fun r : ℝ ↦ r / (Real.exp (Real.pi * r) - 1)).aestronglyMeasurable
  refine (integrableOn_cosh_sq_weighted.const_mul (‖(u : Lp ℂ 2 muI)‖ ^ 2)).mono'
    (hw_meas.mul (hcont.norm.pow 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := hr
  have hden : 0 < Real.exp (Real.pi * r) - 1 := by
    have := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hr0); linarith
  have hw_nn : 0 ≤ r / (Real.exp (Real.pi * r) - 1) := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  have hcs : ‖∫ θ, (u : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI‖ ≤
      ‖(u : Lp ℂ 2 muI)‖ * ‖aRLp r‖ := by
    have hv_mem : MemLp (fun θ ↦ ‖(u : Lp ℂ 2 muI) θ‖) 2 muI := (Lp.memLp (u : Lp ℂ 2 muI)).norm
    have ha_mem : MemLp (fun θ ↦ |aRFun r θ|) 2 muI :=
      (Lp.memLp (aRLp r)).norm.ae_eq
        ((coeFn_aRLp r).mono fun θ hθ ↦ by rw [hθ, Complex.norm_real, Real.norm_eq_abs])
    let u1 : Lp ℝ 2 muI := hv_mem.toLp (fun θ ↦ ‖(u : Lp ℂ 2 muI) θ‖)
    let u2 : Lp ℝ 2 muI := ha_mem.toLp (fun θ ↦ |aRFun r θ|)
    have hu1_norm : ‖u1‖ = ‖(u : Lp ℂ 2 muI)‖ := by
      dsimp only [u1]
      rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
      exact Lp.aestronglyMeasurable _
    have hu2_norm : ‖u2‖ = ‖aRLp r‖ := by
      dsimp only [u2]
      rw [Lp.norm_toLp, Lp.norm_def]
      congr 1
      calc eLpNorm (fun θ ↦ |aRFun r θ|) 2 muI
          = eLpNorm (fun θ ↦ ‖(aRFun r θ : ℂ)‖) 2 muI := by
            simp only [Complex.norm_real, Real.norm_eq_abs]
        _ = eLpNorm (fun θ ↦ (aRFun r θ : ℂ)) 2 muI := by
            rw [eLpNorm_norm]; exact (memLp_aRFun r).aestronglyMeasurable
        _ = eLpNorm (aRLp r : ℝ → ℂ) 2 muI := eLpNorm_congr_ae (coeFn_aRLp r).symm
    have hinner : ∫ θ, ‖(u : Lp ℂ 2 muI) θ‖ * |aRFun r θ| ∂muI = ⟪u1, u2⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hv_mem.coeFn_toLp, ha_mem.coeFn_toLp] with θ h1 h2
      rw [h1, h2, real_inner_eq_re_inner, RCLike.re_to_real]
      simp [mul_comm]
    calc ‖∫ θ, (u : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI‖
        ≤ ∫ θ, ‖(u : Lp ℂ 2 muI) θ‖ * |aRFun r θ| ∂muI :=
          (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
            (Filter.Eventually.of_forall fun θ ↦ by
              dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]))
      _ = ⟪u1, u2⟫_ℝ := hinner
      _ ≤ ‖u1‖ * ‖u2‖ := (le_abs_self _).trans (abs_real_inner_le_norm u1 u2)
      _ = ‖(u : Lp ℂ 2 muI)‖ * ‖aRLp r‖ := by rw [hu1_norm, hu2_norm]
  have hsq : ‖∫ θ, (u : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI‖ ^ 2 ≤
      ‖(u : Lp ℂ 2 muI)‖ ^ 2 * ‖aRLp r‖ ^ 2 := by
    have h1 := mul_le_mul hcs hcs (norm_nonneg _) (by positivity)
    linarith [show (‖(u : Lp ℂ 2 muI)‖ * ‖aRLp r‖) * (‖(u : Lp ℂ 2 muI)‖ * ‖aRLp r‖) =
      ‖(u : Lp ℂ 2 muI)‖ ^ 2 * ‖aRLp r‖ ^ 2 by ring]
  calc (r / (Real.exp (Real.pi * r) - 1)) *
        ‖∫ θ, (u : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI‖ ^ 2
      ≤ (r / (Real.exp (Real.pi * r) - 1)) * (‖(u : Lp ℂ 2 muI)‖ ^ 2 * ‖aRLp r‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hw_nn
    _ = ‖(u : Lp ℂ 2 muI)‖ ^ 2 * ((r / (Real.exp (Real.pi * r) - 1)) * ‖aRLp r‖ ^ 2) := by ring

private lemma re_inner_katoTeven_eq_integral (u v : evenSubspace) :
    (⟪u, katoTeven v⟫_ℂ).re = 2 * ∫ r in Set.Ioi (0 : ℝ),
      (r / (Real.exp (Real.pi * r) - 1)) *
        (starRingEnd ℂ (∫ θ, (u : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI) *
          (∫ θ, (v : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI)).re := by
  have hpol_lhs :
      (⟪u + v, katoTeven (u + v)⟫_ℂ).re - (⟪u - v, katoTeven (u - v)⟫_ℂ).re =
        4 * (⟪u, katoTeven v⟫_ℂ).re := by
    have hsym : ⟪v, katoTeven u⟫_ℂ = starRingEnd ℂ ⟪u, katoTeven v⟫_ℂ := by
      have h0 : ⟪katoTeven v, u⟫_ℂ = ⟪v, katoTeven u⟫_ℂ := isSelfAdjoint_katoTeven.isSymmetric v u
      rw [← h0, inner_conj_symm]
    have h1 : ⟪u + v, katoTeven (u + v)⟫_ℂ =
        ⟪u, katoTeven u⟫_ℂ + ⟪u, katoTeven v⟫_ℂ + ⟪v, katoTeven u⟫_ℂ + ⟪v, katoTeven v⟫_ℂ := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right]; ring
    have h2 : ⟪u - v, katoTeven (u - v)⟫_ℂ =
        ⟪u, katoTeven u⟫_ℂ - ⟪u, katoTeven v⟫_ℂ - ⟪v, katoTeven u⟫_ℂ + ⟪v, katoTeven v⟫_ℂ := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]; ring
    have hdiff : ⟪u + v, katoTeven (u + v)⟫_ℂ - ⟪u - v, katoTeven (u - v)⟫_ℂ =
        2 * (⟪u, katoTeven v⟫_ℂ + starRingEnd ℂ ⟪u, katoTeven v⟫_ℂ) := by
      rw [h1, h2, hsym]; ring
    have hre := congrArg Complex.re hdiff
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, Complex.add_re, Complex.conj_re] at hre
    linarith
  have h_add_r (r : ℝ) :
      ∫ θ, ((u + v : evenSubspace) : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI =
        (∫ θ, (u : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI) +
          (∫ θ, (v : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI) := by
    have hae : (fun θ ↦ ((u + v : evenSubspace) : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ)) =ᵐ[muI]
        fun θ ↦ (u : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) +
          (v : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) := by
      filter_upwards [Lp.coeFn_add (u : Lp ℂ 2 muI) (v : Lp ℂ 2 muI)] with θ hθ
      change ((u : Lp ℂ 2 muI) + (v : Lp ℂ 2 muI)) θ * _ = _
      rw [hθ, Pi.add_apply, add_mul]
    have hiu : Integrable (fun θ ↦ (u : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ)) muI :=
      memLp_one_iff_integrable.1 <|
        ((Lp.memLp (u : Lp ℂ 2 muI)).mul (Lp.memLp (aRLp r))).ae_eq
          (Filter.EventuallyEq.mul (Filter.EventuallyEq.refl _ _) (coeFn_aRLp r))
    have hiv : Integrable (fun θ ↦ (v : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ)) muI :=
      memLp_one_iff_integrable.1 <|
        ((Lp.memLp (v : Lp ℂ 2 muI)).mul (Lp.memLp (aRLp r))).ae_eq
          (Filter.EventuallyEq.mul (Filter.EventuallyEq.refl _ _) (coeFn_aRLp r))
    rw [integral_congr_ae hae, integral_add hiu hiv]
  have h_sub_r (r : ℝ) :
      ∫ θ, ((u - v : evenSubspace) : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI =
        (∫ θ, (u : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI) -
          (∫ θ, (v : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI) := by
    have hae : (fun θ ↦ ((u - v : evenSubspace) : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ)) =ᵐ[muI]
        fun θ ↦ (u : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) -
          (v : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) := by
      filter_upwards [Lp.coeFn_sub (u : Lp ℂ 2 muI) (v : Lp ℂ 2 muI)] with θ hθ
      change ((u : Lp ℂ 2 muI) - (v : Lp ℂ 2 muI)) θ * _ = _
      rw [hθ, Pi.sub_apply, sub_mul]
    have hiu : Integrable (fun θ ↦ (u : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ)) muI :=
      memLp_one_iff_integrable.1 <|
        ((Lp.memLp (u : Lp ℂ 2 muI)).mul (Lp.memLp (aRLp r))).ae_eq
          (Filter.EventuallyEq.mul (Filter.EventuallyEq.refl _ _) (coeFn_aRLp r))
    have hiv : Integrable (fun θ ↦ (v : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ)) muI :=
      memLp_one_iff_integrable.1 <|
        ((Lp.memLp (v : Lp ℂ 2 muI)).mul (Lp.memLp (aRLp r))).ae_eq
          (Filter.EventuallyEq.mul (Filter.EventuallyEq.refl _ _) (coeFn_aRLp r))
    rw [integral_congr_ae hae, integral_sub hiu hiv]
  have hrhs :
      (⟪u + v, katoTeven (u + v)⟫_ℂ).re - (⟪u - v, katoTeven (u - v)⟫_ℂ).re =
        8 * ∫ r in Set.Ioi (0 : ℝ), (r / (Real.exp (Real.pi * r) - 1)) *
          (starRingEnd ℂ (∫ θ, (u : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI) *
            (∫ θ, (v : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI)).re := by
    rw [inner_katoTeven_eq_integral (u + v), inner_katoTeven_eq_integral (u - v), ← mul_sub,
      ← integral_sub (integrableOn_inner_aRFun_sq_weighted (u + v))
        (integrableOn_inner_aRFun_sq_weighted (u - v))]
    have hcongr : ∫ r in Set.Ioi (0 : ℝ),
        ((r / (Real.exp (Real.pi * r) - 1)) *
          ‖∫ θ, ((u + v : evenSubspace) : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI‖ ^ 2 -
        (r / (Real.exp (Real.pi * r) - 1)) *
          ‖∫ θ, ((u - v : evenSubspace) : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI‖ ^ 2) =
        ∫ r in Set.Ioi (0 : ℝ), 4 * ((r / (Real.exp (Real.pi * r) - 1)) *
          (starRingEnd ℂ (∫ θ, (u : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI) *
            (∫ θ, (v : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI)).re) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
      dsimp only
      rw [h_add_r r, h_sub_r r]
      set z1 : ℂ := ∫ θ, (u : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI
      set z2 : ℂ := ∫ θ, (v : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI
      have hnorm_id : ‖z1 + z2‖ ^ 2 - ‖z1 - z2‖ ^ 2 = 4 * (starRingEnd ℂ z1 * z2).re := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      calc (r / (Real.exp (Real.pi * r) - 1)) * ‖z1 + z2‖ ^ 2 -
            (r / (Real.exp (Real.pi * r) - 1)) * ‖z1 - z2‖ ^ 2
          = (r / (Real.exp (Real.pi * r) - 1)) * (‖z1 + z2‖ ^ 2 - ‖z1 - z2‖ ^ 2) := by ring
        _ = 4 * ((r / (Real.exp (Real.pi * r) - 1)) * (starRingEnd ℂ z1 * z2).re) := by
            rw [hnorm_id]; ring
    rw [hcongr, integral_const_mul]
    ring
  linarith

private lemma im_inner_evenCosBasis_katoTeven_zero (n : ℕ) :
    (⟪evenCosBasis n, katoTeven (evenCosBasis 0)⟫_ℂ).im = 0 := by
  have hsub : ⟪evenCosBasis n, katoTeven (evenCosBasis 0)⟫_ℂ =
      ⟪((evenCosBasis n : evenSubspace) : Lp ℂ 2 muI),
        katoT ((evenCosBasis 0 : evenSubspace) : Lp ℂ 2 muI)⟫_ℂ := by
    change ⟪((evenCosBasis n : evenSubspace) : Lp ℂ 2 muI),
        (katoTeven (evenCosBasis 0) : Lp ℂ 2 muI)⟫_ℂ =
      ⟪((evenCosBasis n : evenSubspace) : Lp ℂ 2 muI),
        katoT ((evenCosBasis 0 : evenSubspace) : Lp ℂ 2 muI)⟫_ℂ
    rw [katoTeven_apply]
  rw [hsub, inner_katoT_right]
  have hp1 := Measure.quasiMeasurePreserving_fst (μ := muI) (ν := muI).ae (coeFn_evenCosBasis n)
  have hp2 := Measure.quasiMeasurePreserving_snd (μ := muI) (ν := muI).ae (coeFn_evenCosBasis 0)
  have hae : (fun p : ℝ × ℝ ↦
      starRingEnd ℂ (((evenCosBasis n : evenSubspace) : Lp ℂ 2 muI) p.1) *
        ((katoTKernel p.1 p.2 : ℝ) : ℂ) *
        ((evenCosBasis 0 : evenSubspace) : Lp ℂ 2 muI) p.2) =ᵐ[muI.prod muI]
      fun p : ℝ × ℝ ↦
        (((Real.sqrt (2 / Real.pi) * Real.cos (((2 * n + 1 : ℕ) : ℝ) * p.1)) *
          katoTKernel p.1 p.2 *
          (Real.sqrt (2 / Real.pi) * Real.cos (((2 * 0 + 1 : ℕ) : ℝ) * p.2)) : ℝ) : ℂ) := by
    filter_upwards [hp1, hp2] with p h1 h2
    rw [h1, h2, evenCosBasisFun_def, evenCosBasisFun_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [integral_congr_ae hae, integral_complex_ofReal, Complex.ofReal_im]

private lemma sinh_half_sq_div_exp_sub_one {r : ℝ} (hr : 0 < r) :
    Real.sinh (Real.pi * r / 2) ^ 2 / (Real.exp (Real.pi * r) - 1) =
      (1 / 4 : ℝ) * (1 - Real.exp (-Real.pi * r)) := by
  have hden1 : Real.exp (Real.pi * r) - 1 ≠ 0 := by
    have := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hr); linarith
  have hexp_pos : Real.exp (Real.pi * r / 2) ≠ 0 := Real.exp_ne_zero _
  have hsinh : Real.sinh (Real.pi * r / 2) =
      (Real.exp (Real.pi * r / 2) - Real.exp (-(Real.pi * r / 2))) / 2 := Real.sinh_eq _
  have hsq : Real.exp (Real.pi * r / 2) ^ 2 = Real.exp (Real.pi * r) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hinv_sq : Real.exp (-(Real.pi * r / 2)) ^ 2 = Real.exp (-Real.pi * r) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hprod : Real.exp (Real.pi * r / 2) * Real.exp (-(Real.pi * r / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hfactor : Real.exp (Real.pi * r) - 1 =
      Real.exp (Real.pi * r) * (1 - Real.exp (-Real.pi * r)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, show Real.pi * r + -Real.pi * r = 0 by ring,
      Real.exp_zero]
  rw [hsinh]
  have hnum : ((Real.exp (Real.pi * r / 2) - Real.exp (-(Real.pi * r / 2))) / 2) ^ 2 =
      (Real.exp (Real.pi * r) - 2 + Real.exp (-Real.pi * r)) / 4 := by
    have hmul : (Real.exp (Real.pi * r / 2) - Real.exp (-(Real.pi * r / 2))) ^ 2 =
        Real.exp (Real.pi * r / 2) ^ 2 -
          2 * (Real.exp (Real.pi * r / 2) * Real.exp (-(Real.pi * r / 2))) +
          Real.exp (-(Real.pi * r / 2)) ^ 2 := by ring
    rw [div_pow, hmul, hsq, hinv_sq, hprod]
    ring
  have hnum2 : Real.exp (Real.pi * r) - 2 + Real.exp (-Real.pi * r) =
      Real.exp (Real.pi * r) * (1 - Real.exp (-Real.pi * r)) ^ 2 := by
    have hp : Real.exp (Real.pi * r) * Real.exp (-Real.pi * r) = 1 := by
      rw [← Real.exp_add, show Real.pi * r + -Real.pi * r = 0 by ring, Real.exp_zero]
    have hsq2 : Real.exp (Real.pi * r) * (1 - Real.exp (-Real.pi * r)) ^ 2 =
        Real.exp (Real.pi * r) - 2 * (Real.exp (Real.pi * r) * Real.exp (-Real.pi * r)) +
          (Real.exp (Real.pi * r) * Real.exp (-Real.pi * r)) * Real.exp (-Real.pi * r) := by ring
    rw [hsq2, hp]
    ring
  rw [hnum, hnum2, hfactor]
  have hne : 1 - Real.exp (-Real.pi * r) ≠ 0 := by
    have : Real.exp (-Real.pi * r) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
    linarith
  field_simp [Real.exp_ne_zero (Real.pi * r), hne]

/-- **Equation (`eq:T-matrix-e0`)**: for every $n \ge 0$,
$$\langle e_n, T_{\mathrm{even}} e_0 \rangle = \frac{(-1)^n}{\pi} \int_0^\infty
r^3 (1 - e^{-\pi r}) d_n(r) d_0(r)\,dr.$$ -/
theorem inner_evenCosBasis_katoTeven_zero (n : ℕ) :
    ⟪evenCosBasis n, katoTeven (evenCosBasis 0)⟫_ℂ =
      ((((-1 : ℝ) ^ n / Real.pi) *
        ∫ r in Set.Ioi (0 : ℝ),
          r ^ 3 * (1 - Real.exp (-Real.pi * r)) * katoD n r * katoD 0 r : ℝ) : ℂ) := by
  have hre : (⟪evenCosBasis n, katoTeven (evenCosBasis 0)⟫_ℂ).re =
      ((-1 : ℝ) ^ n / Real.pi) *
        ∫ r in Set.Ioi (0 : ℝ),
          r ^ 3 * (1 - Real.exp (-Real.pi * r)) * katoD n r * katoD 0 r := by
    rw [re_inner_katoTeven_eq_integral (evenCosBasis n) (evenCosBasis 0)]
    have hcongr : ∫ r in Set.Ioi (0 : ℝ),
        (r / (Real.exp (Real.pi * r) - 1)) *
          (starRingEnd ℂ
            (∫ θ, ((evenCosBasis n : evenSubspace) : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI) *
          (∫ θ, ((evenCosBasis 0 : evenSubspace) : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI)).re =
        ∫ r in Set.Ioi (0 : ℝ),
          ((1 / 2 : ℝ) * ((-1 : ℝ) ^ n / Real.pi)) *
            (r ^ 3 * (1 - Real.exp (-Real.pi * r)) * katoD n r * katoD 0 r) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [integral_evenCosBasis_mul_aRFun n hr.ne', integral_evenCosBasis_mul_aRFun 0 hr.ne',
        Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hsqrt : Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi) = 2 / Real.pi :=
        Real.mul_self_sqrt (by positivity)
      have hsinh := sinh_half_sq_div_exp_sub_one hr
      calc (r / (Real.exp (Real.pi * r) - 1)) *
            (((-1 : ℝ) ^ n * Real.sqrt (2 / Real.pi) * r * Real.sinh (Real.pi * r / 2) *
              katoD n r) *
            ((-1 : ℝ) ^ 0 * Real.sqrt (2 / Real.pi) * r * Real.sinh (Real.pi * r / 2) *
              katoD 0 r))
          = (-1 : ℝ) ^ n * (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) *
              (Real.sinh (Real.pi * r / 2) ^ 2 / (Real.exp (Real.pi * r) - 1)) *
              r ^ 3 * katoD n r * katoD 0 r := by
            simp only [pow_zero, one_mul]; ring
        _ = (-1 : ℝ) ^ n * (2 / Real.pi) *
              ((1 / 4 : ℝ) * (1 - Real.exp (-Real.pi * r))) *
              r ^ 3 * katoD n r * katoD 0 r := by
            rw [hsqrt, hsinh]
        _ = ((1 / 2 : ℝ) * ((-1 : ℝ) ^ n / Real.pi)) *
              (r ^ 3 * (1 - Real.exp (-Real.pi * r)) * katoD n r * katoD 0 r) := by ring
    rw [hcongr, integral_const_mul]
    ring
  exact Complex.ext hre (im_inner_evenCosBasis_katoTeven_zero n)

private lemma integrableOn_and_integral_four_r_div_prod (m : ℕ) (hm : 1 ≤ m) :
    IntegrableOn (fun r : ℝ ↦ 4 * r / ((r ^ 2 + 4) * (r ^ 2 + 4 * (m : ℝ) ^ 2))) (Set.Ioi 0) ∧
      ∫ r in Set.Ioi (0 : ℝ), 4 * r / ((r ^ 2 + 4) * (r ^ 2 + 4 * (m : ℝ) ^ 2)) = katoB m := by
  have hsq_atTop : Filter.Tendsto (fun r : ℝ ↦ r ^ 2) Filter.atTop Filter.atTop :=
    (Filter.tendsto_id.atTop_mul_atTop₀ Filter.tendsto_id).congr fun r ↦ (sq r).symm
  rcases eq_or_lt_of_le hm with rfl | hm2
  · let g : ℝ → ℝ := fun r ↦ -2 / (r ^ 2 + 4)
    have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
        HasDerivAt g (4 * r / ((r ^ 2 + 4) * (r ^ 2 + 4 * ((1 : ℕ) : ℝ) ^ 2))) r := by
      intro r _
      have hden : r ^ 2 + 4 ≠ 0 := by positivity
      have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 4) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).add_const 4
      have hdiv := (hasDerivAt_const r (-2 : ℝ)).div hd hden
      refine hdiv.congr_deriv ?_
      simp only [Nat.cast_one, one_pow, mul_one, zero_mul, zero_sub]
      field_simp [hden]
      ring
    have hg_pos : ∀ r ∈ Set.Ioi (0 : ℝ),
        0 ≤ 4 * r / ((r ^ 2 + 4) * (r ^ 2 + 4 * ((1 : ℕ) : ℝ) ^ 2)) := fun r hr ↦ by
      have : 0 < r := hr; positivity
    have hg_tend : Filter.Tendsto g Filter.atTop (𝓝 0) := by
      have hlim : Filter.Tendsto (fun r : ℝ ↦ r ^ 2 + 4) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop 4 hsq_atTop
      simpa [g] using tendsto_const_nhds.div_atTop hlim
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hg_pos hg_tend, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg_pos hg_tend, katoB_one]
    dsimp only [g]
    norm_num
  · have hm_gt : (1 : ℝ) < (m : ℝ) := Nat.one_lt_cast.2 hm2
    have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans hm_gt
    have hm2_sub : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    let c : ℝ := 1 / (2 * ((m : ℝ) ^ 2 - 1))
    let g : ℝ → ℝ := fun r ↦ c * Real.log ((r ^ 2 + 4) / (r ^ 2 + 4 * (m : ℝ) ^ 2))
    have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
        HasDerivAt g (4 * r / ((r ^ 2 + 4) * (r ^ 2 + 4 * (m : ℝ) ^ 2))) r := by
      intro r _
      have hd1 : r ^ 2 + 4 ≠ 0 := by positivity
      have hd2 : r ^ 2 + 4 * (m : ℝ) ^ 2 ≠ 0 := by positivity
      have hq_pos : 0 < (r ^ 2 + 4) / (r ^ 2 + 4 * (m : ℝ) ^ 2) := by positivity
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 4) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).add_const 4
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 4 * (m : ℝ) ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).add_const (4 * (m : ℝ) ^ 2)
      have hq : HasDerivAt (fun x : ℝ ↦ (x ^ 2 + 4) / (x ^ 2 + 4 * (m : ℝ) ^ 2))
          ((2 * r * (r ^ 2 + 4 * (m : ℝ) ^ 2) - (r ^ 2 + 4) * (2 * r)) /
            (r ^ 2 + 4 * (m : ℝ) ^ 2) ^ 2) r := h1.div h2 hd2
      have hlog : HasDerivAt (fun x : ℝ ↦ Real.log ((x ^ 2 + 4) / (x ^ 2 + 4 * (m : ℝ) ^ 2)))
          (((r ^ 2 + 4) / (r ^ 2 + 4 * (m : ℝ) ^ 2))⁻¹ *
            ((2 * r * (r ^ 2 + 4 * (m : ℝ) ^ 2) - (r ^ 2 + 4) * (2 * r)) /
              (r ^ 2 + 4 * (m : ℝ) ^ 2) ^ 2)) r := by
        simpa [Function.comp_def] using (Real.hasDerivAt_log hq_pos.ne').comp r hq
      refine (hlog.const_mul c).congr_deriv ?_
      dsimp only [c]
      field_simp [hd1, hd2, hm2_sub]
      ring
    have hg_pos : ∀ r ∈ Set.Ioi (0 : ℝ),
        0 ≤ 4 * r / ((r ^ 2 + 4) * (r ^ 2 + 4 * (m : ℝ) ^ 2)) := fun r hr ↦ by
      have : 0 < r := hr; positivity
    have hg_tend : Filter.Tendsto g Filter.atTop (𝓝 0) := by
      have hratio : Filter.Tendsto (fun r : ℝ ↦ (r ^ 2 + 4) / (r ^ 2 + 4 * (m : ℝ) ^ 2))
          Filter.atTop (𝓝 1) := by
        have h_eq : ∀ᶠ r : ℝ in Filter.atTop,
            (r ^ 2 + 4) / (r ^ 2 + 4 * (m : ℝ) ^ 2) =
              (1 + 4 * (r ^ 2)⁻¹) / (1 + 4 * (m : ℝ) ^ 2 * (r ^ 2)⁻¹) := by
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
          have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
          field_simp [hr2]
        rw [Filter.tendsto_congr' h_eq]
        have hinv : Filter.Tendsto (fun r : ℝ ↦ (r ^ 2)⁻¹) Filter.atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hsq_atTop
        have hnum : Filter.Tendsto (fun r : ℝ ↦ 1 + 4 * (r ^ 2)⁻¹) Filter.atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add (hinv.const_mul 4)
        have hden : Filter.Tendsto (fun r : ℝ ↦ 1 + 4 * (m : ℝ) ^ 2 * (r ^ 2)⁻¹)
            Filter.atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add (hinv.const_mul (4 * (m : ℝ) ^ 2))
        have hdiv := hnum.div hden one_ne_zero
        rw [one_div_one] at hdiv
        exact hdiv.congr fun _ ↦ rfl
      have hlog1 : Filter.Tendsto
          (fun r : ℝ ↦ Real.log ((r ^ 2 + 4) / (r ^ 2 + 4 * (m : ℝ) ^ 2)))
          Filter.atTop (𝓝 0) := by
        have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
        rw [Real.log_one] at hcomp
        exact hcomp
      simpa [g] using hlog1.const_mul c
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hg_pos hg_tend, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg_pos hg_tend, katoB_of_two_le hm2]
    dsimp only [g, c]
    have h0_eq : (0 ^ 2 + 4) / (0 ^ 2 + 4 * (m : ℝ) ^ 2) = ((m : ℝ) ^ 2)⁻¹ := by
      field_simp [hm_pos.ne']; ring
    rw [h0_eq, Real.log_inv, Real.log_pow]
    field_simp [hm2_sub]
    ring

private lemma integrableOn_and_integral_r_cubed_katoD {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun r : ℝ ↦ r ^ 3 * katoD n r * katoD 0 r) (Set.Ioi 0) ∧
      ∫ r in Set.Ioi (0 : ℝ), r ^ 3 * katoD n r * katoD 0 r = katoDelta n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have halg : Set.EqOn (fun r : ℝ ↦ r ^ 3 * katoD n r * katoD 0 r)
      (fun r : ℝ ↦ 4 * r / ((r ^ 2 + 4) * (r ^ 2 + 4 * (n : ℝ) ^ 2)) -
        4 * r / ((r ^ 2 + 4) * (r ^ 2 + 4 * ((n + 1 : ℕ) : ℝ) ^ 2))) (Set.Ioi 0) := by
    intro r (hr : 0 < r)
    dsimp only
    rw [katoD_def, katoD_def]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, zero_add, Nat.cast_one, one_pow, mul_one]
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
    have hd0 : r ^ 2 + 4 ≠ 0 := by positivity
    have hdn : r ^ 2 + 4 * (n : ℝ) ^ 2 ≠ 0 := by positivity
    have hdn1 : r ^ 2 + 4 * ((n + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hr2, hd0, hdn, hdn1]
    ring
  obtain ⟨hi_n, hint_n⟩ := integrableOn_and_integral_four_r_div_prod n hn
  obtain ⟨hi_n1, hint_n1⟩ := integrableOn_and_integral_four_r_div_prod (n + 1) (by omega)
  refine ⟨(hi_n.sub hi_n1).congr_fun halg.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi halg, integral_sub hi_n hi_n1, hint_n, hint_n1,
    katoDelta_def]

/-- **Equation (`eq:T-matrix-upper`)**: for every $n \ge 1$,
$$|\langle e_n, T_{\mathrm{even}} e_0 \rangle| \le \frac{1}{\pi} \Delta_n.$$ -/
theorem norm_inner_evenCosBasis_katoTeven_zero_le {n : ℕ} (hn : 1 ≤ n) :
    ‖⟪evenCosBasis n, katoTeven (evenCosBasis 0)⟫_ℂ‖ ≤ (1 / Real.pi) * katoDelta n := by
  rw [inner_evenCosBasis_katoTeven_zero n, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos Real.pi_pos]
  obtain ⟨hi_dom, hint_dom⟩ := integrableOn_and_integral_r_cubed_katoD hn
  have hnonneg : ∀ r ∈ Set.Ioi (0 : ℝ),
      0 ≤ r ^ 3 * (1 - Real.exp (-Real.pi * r)) * katoD n r * katoD 0 r := by
    intro r (hr : 0 < r)
    have hexp : Real.exp (-Real.pi * r) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    have hd_n := @katoD_nonneg n r (Or.inl hn)
    have hd_0 := @katoD_nonneg 0 r (Or.inr hr.ne')
    positivity
  have hle_dom : ∀ r ∈ Set.Ioi (0 : ℝ),
      r ^ 3 * (1 - Real.exp (-Real.pi * r)) * katoD n r * katoD 0 r ≤
        r ^ 3 * katoD n r * katoD 0 r := by
    intro r (hr : 0 < r)
    have hexp_pos : 0 ≤ Real.exp (-Real.pi * r) := Real.exp_nonneg _
    have hd_n := @katoD_nonneg n r (Or.inl hn)
    have hd_0 := @katoD_nonneg 0 r (Or.inr hr.ne')
    have hfac : 0 ≤ r ^ 3 * katoD n r * katoD 0 r := by positivity
    nlinarith
  have hi_lhs : IntegrableOn
      (fun r : ℝ ↦ r ^ 3 * (1 - Real.exp (-Real.pi * r)) * katoD n r * katoD 0 r)
      (Set.Ioi 0) := by
    have hm : Measurable
        (fun r : ℝ ↦ r ^ 3 * (1 - Real.exp (-Real.pi * r)) * katoD n r * katoD 0 r) :=
      (((measurable_id.pow_const 3).mul
        (measurable_const.sub (Real.measurable_exp.comp
          (measurable_const.mul measurable_id)))).mul
        (measurable_katoD n)).mul (measurable_katoD 0)
    refine hi_dom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_of_nonneg (hnonneg r hr)]
    exact hle_dom r hr
  have hint_nonneg : 0 ≤ ∫ r in Set.Ioi (0 : ℝ),
      r ^ 3 * (1 - Real.exp (-Real.pi * r)) * katoD n r * katoD 0 r :=
    setIntegral_nonneg measurableSet_Ioi hnonneg
  have hint_le : ∫ r in Set.Ioi (0 : ℝ),
      r ^ 3 * (1 - Real.exp (-Real.pi * r)) * katoD n r * katoD 0 r ≤ katoDelta n := by
    calc ∫ r in Set.Ioi (0 : ℝ),
          r ^ 3 * (1 - Real.exp (-Real.pi * r)) * katoD n r * katoD 0 r
        ≤ ∫ r in Set.Ioi (0 : ℝ), r ^ 3 * katoD n r * katoD 0 r :=
          setIntegral_mono_on hi_lhs hi_dom measurableSet_Ioi hle_dom
      _ = katoDelta n := hint_dom
  rw [abs_of_nonneg hint_nonneg]
  exact mul_le_mul_of_nonneg_left hint_le (by positivity)

end MatrixElements

/-! ### 3. Residual estimate for $e_0$ (`lem:e0-residual`) and $\|T_{\mathrm{even}}\| \le 0.64$ -/

section NormBound

/-- **Lemma (`lem:e0-residual`, equation `eq:rho-explicit-bound`)**:
$$\rho_0^2 := \|T_{\mathrm{even}} e_0 - a_0 e_0\|^2 \le \frac{1}{\pi^2}
\left(\Delta_1^2 + \Delta_2^2 + \Delta_3 b_3\right).$$ -/
theorem norm_sq_katoTeven_apply_sub_le :
    let a₀ := (⟪evenCosBasis 0, katoTeven (evenCosBasis 0)⟫_ℂ).re
    ‖katoTeven (evenCosBasis 0) - (a₀ : ℂ) • evenCosBasis 0‖ ^ 2 ≤
      (1 / Real.pi ^ 2) * (katoDelta 1 ^ 2 + katoDelta 2 ^ 2 + katoDelta 3 * katoB 3) := by
  dsimp only
  set a₀ : ℝ := (⟪evenCosBasis 0, katoTeven (evenCosBasis 0)⟫_ℂ).re
  set w : evenSubspace := katoTeven (evenCosBasis 0) - (a₀ : ℂ) • evenCosBasis 0
  have ha₀_eq : (a₀ : ℂ) = ⟪evenCosBasis 0, katoTeven (evenCosBasis 0)⟫_ℂ :=
    Complex.ext rfl ((Complex.ofReal_im a₀).trans (im_inner_evenCosBasis_katoTeven_zero 0).symm)
  have horth0 : ⟪evenCosBasis 0, evenCosBasis 0⟫_ℂ = 1 := by
    simpa using orthonormal_iff_ite.1 evenCosBasis.orthonormal 0 0
  have hw_zero : ⟪evenCosBasis 0, w⟫_ℂ = 0 := by
    dsimp only [w]
    rw [inner_sub_right, inner_smul_right, ha₀_eq, horth0, mul_one, sub_self]
  have hw_succ (m : ℕ) : ⟪evenCosBasis (m + 1), w⟫_ℂ =
      ⟪evenCosBasis (m + 1), katoTeven (evenCosBasis 0)⟫_ℂ := by
    have horth_m : ⟪evenCosBasis (m + 1), evenCosBasis 0⟫_ℂ = 0 := by
      simpa [show m + 1 ≠ 0 by omega] using
        orthonormal_iff_ite.1 evenCosBasis.orthonormal (m + 1) 0
    dsimp only [w]
    rw [inner_sub_right, inner_smul_right, horth_m, mul_zero, sub_zero]
  have hpars : ‖w‖ ^ 2 = ∑' m : ℕ, ‖⟪evenCosBasis (m + 1), katoTeven (evenCosBasis 0)⟫_ℂ‖ ^ 2 := by
    rw [← evenCosBasis.tsum_norm_sq_inner w,
      (evenCosBasis.summable_norm_sq_inner w).tsum_eq_zero_add, hw_zero, norm_zero,
      zero_pow two_ne_zero, zero_add]
    simp_rw [hw_succ]
  obtain ⟨hdelta_sum, hdelta_le⟩ := tsum_katoDelta_sq_le
  have hterm_le (m : ℕ) :
      ‖⟪evenCosBasis (m + 1), katoTeven (evenCosBasis 0)⟫_ℂ‖ ^ 2 ≤
        (1 / Real.pi ^ 2) * katoDelta (m + 1) ^ 2 := by
    have hb := norm_inner_evenCosBasis_katoTeven_zero_le (n := m + 1) (by omega)
    have hnonneg : 0 ≤ (1 / Real.pi) * katoDelta (m + 1) :=
      mul_nonneg (one_div_nonneg.2 Real.pi_pos.le) (katoDelta_nonneg (by omega))
    have hsq := mul_le_mul hb hb (norm_nonneg _) hnonneg
    calc ‖⟪evenCosBasis (m + 1), katoTeven (evenCosBasis 0)⟫_ℂ‖ ^ 2
        = ‖⟪evenCosBasis (m + 1), katoTeven (evenCosBasis 0)⟫_ℂ‖ *
            ‖⟪evenCosBasis (m + 1), katoTeven (evenCosBasis 0)⟫_ℂ‖ := sq _
      _ ≤ ((1 / Real.pi) * katoDelta (m + 1)) * ((1 / Real.pi) * katoDelta (m + 1)) := hsq
      _ = (1 / Real.pi ^ 2) * katoDelta (m + 1) ^ 2 := by ring
  have hw_sum_all : Summable (fun n : ℕ ↦ ‖⟪evenCosBasis n, w⟫_ℂ‖ ^ 2) :=
    evenCosBasis.summable_norm_sq_inner w
  have hw_sum : Summable (fun m : ℕ ↦ ‖⟪evenCosBasis (m + 1), katoTeven (evenCosBasis 0)⟫_ℂ‖ ^ 2) :=
    ((summable_nat_add_iff 1).2 hw_sum_all).congr fun m ↦ by rw [hw_succ]
  rw [hpars]
  calc ∑' m : ℕ, ‖⟪evenCosBasis (m + 1), katoTeven (evenCosBasis 0)⟫_ℂ‖ ^ 2
      ≤ ∑' m : ℕ, (1 / Real.pi ^ 2) * katoDelta (m + 1) ^ 2 :=
        hw_sum.tsum_le_tsum hterm_le (hdelta_sum.mul_left _)
    _ = (1 / Real.pi ^ 2) * ∑' m : ℕ, katoDelta (m + 1) ^ 2 := tsum_mul_left
    _ ≤ (1 / Real.pi ^ 2) * (katoDelta 1 ^ 2 + katoDelta 2 ^ 2 + katoDelta 3 * katoB 3) :=
        mul_le_mul_of_nonneg_left hdelta_le (one_div_nonneg.2 (sq_nonneg Real.pi))

/-- **Lemma (`lem:e0-residual`, numerical bound `eq:e0-residual`)**:
$\rho_0^2 = \|T_{\mathrm{even}} e_0 - a_0 e_0\|^2 < 0.0089$. -/
theorem norm_sq_katoTeven_apply_sub_lt :
    let a₀ := (⟪evenCosBasis 0, katoTeven (evenCosBasis 0)⟫_ℂ).re
    ‖katoTeven (evenCosBasis 0) - (a₀ : ℂ) • evenCosBasis 0‖ ^ 2 < (0.0089 : ℝ) := by
  dsimp only
  have hle := norm_sq_katoTeven_apply_sub_le
  dsimp only at hle
  rw [one_div] at hle
  have hd1_pos : 0 ≤ katoDelta 1 := katoDelta_nonneg (by omega)
  have hd2_pos : 0 ≤ katoDelta 2 := katoDelta_nonneg (by omega)
  have hd3_pos : 0 ≤ katoDelta 3 := katoDelta_nonneg (by omega)
  have hb3_pos : 0 ≤ katoB 3 := katoB_nonneg 3
  have hd1 := katoDelta_one_lt
  have hd2 := katoDelta_two_lt
  have hd3 := katoDelta_three_lt
  have hb3 := katoB_three_lt
  have hpi : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hnum : katoDelta 1 ^ 2 + katoDelta 2 ^ 2 + katoDelta 3 * katoB 3 <
      (0.268951 : ℝ) ^ 2 + (0.093723 : ℝ) ^ 2 + (0.044908 : ℝ) * (0.137327 : ℝ) := by
    nlinarith
  have hden : (3.14159 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hquot : (Real.pi ^ 2)⁻¹ * (katoDelta 1 ^ 2 + katoDelta 2 ^ 2 + katoDelta 3 * katoB 3) <
      ((0.268951 : ℝ) ^ 2 + (0.093723 : ℝ) ^ 2 + (0.044908 : ℝ) * (0.137327 : ℝ)) /
        (3.14159 : ℝ) ^ 2 := by
    rw [inv_mul_eq_div]
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) hden |>.trans'
      (div_lt_div_of_pos_right hnum (by positivity))
  norm_num at hquot
  linarith [hle, hquot]

/-- **Proposition (`prop:normbound`)**: $\|T_{\mathrm{even}}\| \le 0.64$. -/
theorem norm_katoTeven_le : ‖katoTeven‖ ≤ (0.64 : ℝ) := by
  let e0 : evenSubspace := evenCosBasis 0
  have he0_norm : ‖e0‖ = 1 := evenCosBasis.orthonormal.1 0
  have htr_res := opNorm_le_of_trace_residual isPositive_katoTeven isTraceClass_katoTeven he0_norm
  dsimp only at htr_res
  set a₀ : ℝ := (⟪e0, katoTeven e0⟫_ℂ).re
  set τ : ℝ := katoTeven.operatorTrace.re
  set ρ : ℝ := ‖(1 - InnerProductSpace.rankOne ℂ e0 e0) (katoTeven e0)‖
  have hproj : (1 - InnerProductSpace.rankOne ℂ e0 e0) (katoTeven e0) =
      katoTeven e0 - (a₀ : ℂ) • e0 := by
    have ha₀_eq : (a₀ : ℂ) = ⟪e0, katoTeven e0⟫_ℂ :=
      Complex.ext rfl ((Complex.ofReal_im a₀).trans (im_inner_evenCosBasis_katoTeven_zero 0).symm)
    simp only [sub_apply, one_apply_eq_self, InnerProductSpace.rankOne_apply, ← ha₀_eq]
  have hρ_sq : ρ ^ 2 < (0.0089 : ℝ) := by
    dsimp only [ρ]
    rw [hproj]
    exact norm_sq_katoTeven_apply_sub_lt
  have hτ_lt : τ < (0.725 : ℝ) := operatorTrace_katoTeven_lt
  obtain ⟨ha₀_lo, ha₀_hi⟩ := inner_evenCosBasis_zero_katoTeven_bounds
  let d : ℝ := 0.725 - τ
  have hd_pos : 0 < d := by dsimp only [d]; linarith
  let u : ℝ := 2 * 0.6234 - 0.725
  let S : ℝ := 0.55487
  have hdiff_pos : 0 < 2 * a₀ - τ := by linarith
  have hdiff_lt : 2 * a₀ - τ < u + d := by dsimp only [u, d]; linarith
  have hrad_lt : (2 * a₀ - τ) ^ 2 + 4 * ρ ^ 2 < (S + d) ^ 2 := by
    have hsq1 : (2 * a₀ - τ) ^ 2 < (u + d) ^ 2 := by nlinarith
    have hsq2 : (u + d) ^ 2 + 4 * 0.0089 < (S + d) ^ 2 := by
      dsimp only [u, S]
      nlinarith [hd_pos]
    dsimp only [u, S] at hsq1 hsq2 ⊢
    linarith [hsq1, hsq2, hρ_sq]
  have hsqrt_lt : Real.sqrt ((2 * a₀ - τ) ^ 2 + 4 * ρ ^ 2) < S + d :=
    Real.sqrt_lt' (by dsimp only [S]; linarith [hd_pos]) |>.2 hrad_lt
  have hbound_lt : (τ + Real.sqrt ((2 * a₀ - τ) ^ 2 + 4 * ρ ^ 2)) / 2 < (0.64 : ℝ) := by
    dsimp only [S, d] at hsqrt_lt
    linarith
  exact htr_res.trans hbound_lt.le

end NormBound

end Papers.arxiv_2608_07805
