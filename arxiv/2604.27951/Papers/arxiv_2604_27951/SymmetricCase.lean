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

public import Papers.arxiv_2604_27951.LaplaceFormula

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Explicit Symmetric Stationary Distribution ($(\mu_1, \mu_2, r_-, r_+) = (0, -1, 1, -1)$)

This module formalizes Proposition 3.7 and Remark 3.8 of Jules Flin,
*Stationary Distribution of Brownian Motion in the Half-Plane with Two-sided Reflections*
(`arXiv:2604.27951v2`), showing that for the symmetric parameter tuple
$(\mu_1, \mu_2, r_-, r_+) = (0, -1, 1, -1)$:

1. $\alpha = \frac{1}{2}$ and the corrected BVP coefficient evaluates identically to the constant
   $\widetilde{G}(t) \equiv -i$, simplifying Theorem 3.6 to
   $\phi_\pm(x) = \frac{1}{2\sqrt{1 \mp x}}$.
2. The explicit stationary density
   $$\pi(u, v) = \frac{1}{\sqrt{\pi}} \frac{\sqrt{\sqrt{u^2 + v^2} + v}}{\sqrt{u^2 + v^2}}
     \exp\bigl(-\sqrt{u^2 + v^2} - v\bigr)$$
   on $\mathbb{H}_+$ admits the polar form
   $$\pi(r\cos\theta, r\sin\theta) = \sqrt{\frac{2}{\pi r}}\cos\left(\frac{\theta}{2} -
     \frac{\pi}{4}\right)\exp\left(-2r\cos^2\left(\frac{\theta}{2} - \frac{\pi}{4}\right)\right).$$
3. Integrating $\pi(u, v)$ over $u \in \mathbb{R}$ recovers the exponential marginal density
   $2 e^{-2v}$ of one-dimensional reflected Brownian motion with drift $\mu_2 = -1$ (Remark 3.8),
   proving total probability mass $1$, evaluating the lateral Gamma Laplace transforms
   $\phi_\pm(x) = \frac{1}{2\sqrt{1 \mp x}}$, and verifying the kernel functional equation for the
   closed-form bivariate Laplace transform
   $\phi_{\mathrm{sym}}(x, y) = \bigl(\frac{1}{\sqrt{1-x}} + \frac{1}{\sqrt{1+x}}\bigr)
   \frac{1}{1 + \sqrt{1-x^2} - y}$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2604_27951

/-! ### 1. Parameter Evaluation and Constant $\widetilde{G}(t) \equiv -i$ -/

section SymmetricParameters

private lemma complex_sqrt_ofReal {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, Complex.ofReal_re,
    Complex.ofReal_im, le_rfl, ↓reduceIte, sub_self, Real.sqrt_zero, Complex.ofReal_zero,
    zero_div, one_mul, zero_mul, add_zero, add_self_div_two]

/-- The symmetric parameter tuple $(\mu_1, \mu_2, r_-, r_+) = (0, -1, 1, -1)$ satisfies the
positive recurrence condition. -/
theorem symmetric_isRecurrent : IsRecurrent (-1) 1 0 (-1) :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- For $(r_+, r_-) = (-1, 1)$, Varadhan--Williams' parameter is $\alpha = \frac{1}{2}$. -/
theorem symmetric_vwAlpha : vwAlpha (-1) 1 = 1 / 2 := by
  rw [vwAlpha_def]
  simp only [Real.arctan_neg, Real.arctan_one]
  field_simp [Real.pi_ne_zero]
  ring

/-- For $(\mu_1, \mu_2, r_-, r_+) = (0, -1, 1, -1)$, $G(t) = \frac{1 + it}{\sqrt{1 + t^2}}$. -/
theorem symmetric_bvpCoeffG_eq (t : ℝ) :
    bvpCoeffG (-1) 1 0 (-1) t =
      ((1 : ℂ) + Complex.I * (t : ℂ)) / ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) := by
  by_cases ht : t = 0
  · subst ht; rw [bvpCoeffG_def]; simp
  · have hsq_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq_ne : ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsq_pos.ne'
    rw [bvpCoeffG_def, boundaryPolyNeg_def, boundaryPolyPos_def, kernelRootNeg_def]
    simp only [ite_eq_right ht]
    have harg : (-(1 : ℂ)) ^ 2 - 2 * (0 : ℂ) * (Complex.I * t) - (Complex.I * t) ^ 2 =
        ((1 + t ^ 2 : ℝ) : ℂ) := by
      calc (-(1 : ℂ)) ^ 2 - 2 * (0 : ℂ) * (Complex.I * t) - (Complex.I * t) ^ 2
        _ = 1 - Complex.I ^ 2 * (t : ℂ) ^ 2 := by ring
        _ = 1 - (-1) * (t : ℂ) ^ 2 := by rw [Complex.I_sq]
        _ = ((1 + t ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hdelta : Complex.sqrt ((-(1 : ℂ)) ^ 2 - 2 * (0 : ℂ) * (Complex.I * t) -
        (Complex.I * t) ^ 2) = ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) := by
      rw [harg, complex_sqrt_ofReal (by positivity)]
    push_cast
    rw [hdelta]
    have hden_ne : (-1 : ℂ) * (Complex.I * (t : ℂ)) + (-(-1 : ℂ) -
        ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      have hgt : 1 < Real.sqrt (1 + t ^ 2) :=
        Real.lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_ne_zero ht])
      linarith
    rw [← neg_div, div_eq_div_iff hden_ne hsq_ne]
    have hsq_sq : ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    calc -((1 : ℂ) * (Complex.I * (t : ℂ)) + (-(-1 : ℂ) - ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ))) *
            ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)
      _ = ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) ^ 2 -
            ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) * (1 + Complex.I * (t : ℂ)) := by ring
      _ = ((1 + t ^ 2 : ℝ) : ℂ) -
            ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) * (1 + Complex.I * (t : ℂ)) := by rw [hsq_sq]
      _ = ((1 : ℂ) + Complex.I * (t : ℂ)) *
            ((-1 : ℂ) * (Complex.I * (t : ℂ)) +
              (-(-1 : ℂ) - ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ))) := by
          push_cast
          calc 1 + (t : ℂ) ^ 2 - ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) * (1 + Complex.I * (t : ℂ))
            _ = 1 - Complex.I ^ 2 * (t : ℂ) ^ 2 -
                  ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) * (1 + Complex.I * (t : ℂ)) := by
                rw [Complex.I_sq]; ring
            _ = ((1 : ℂ) + Complex.I * (t : ℂ)) *
                  ((-1 : ℂ) * (Complex.I * (t : ℂ)) +
                    (-(-1 : ℂ) - ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ))) := by
                ring

/-- For $(\mu_1, \mu_2, r_-, r_+) = (0, -1, 1, -1)$, the corrected boundary coefficient
$\widetilde{G}(t) = \varepsilon_{1/2}(t) G(t)$ is identically constant and equal to $-i$
(`main.tex`, line 460). -/
theorem symmetric_correctedCoeffGTilde_eq (t : ℝ) :
    correctedCoeffGTilde (-1) 1 0 (-1) t = -Complex.I := by
  have hsqrt_eq : Real.sqrt (1 + t ^ 2) = (Real.cos (Real.arctan t))⁻¹ := by
    rw [Real.cos_arctan, one_div, inv_inv]
  have hG_polar : bvpCoeffG (-1) 1 0 (-1) t =
      Complex.exp (((Real.arctan t : ℝ) : ℂ) * Complex.I) := by
    rw [symmetric_bvpCoeffG_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_arctan, Real.sin_arctan, hsqrt_eq]
    push_cast
    ring
  rw [correctedCoeffGTilde_def, correctionFactor_def]
  rw [symmetric_vwAlpha, hG_polar, ← Complex.exp_add]
  have hexp_arg : (Complex.I * ((1 / 2 - 1 : ℝ) : ℂ)) * ((2 * Real.arctan t + Real.pi : ℝ) : ℂ) +
      ((Real.arctan t : ℝ) : ℂ) * Complex.I =
      ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp_arg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- The continuous determination $\log \widetilde{G}(t)$ is identically constant and equal to
$-i\frac{\pi}{2}$ in the symmetric case. -/
theorem symmetric_continuousLogGTilde_eq (t : ℝ) :
    continuousLogGTilde (-1) 1 0 (-1) t = -((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
  have h0 : continuousLogGTilde (-1) 1 0 (-1) 0 = -((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    rw [continuousLogGTilde_def, correctionFactorArg_def]
    rw [symmetric_vwAlpha, (bvpCoeffG_zero symmetric_isRecurrent).1, Real.arctan_zero]
    have harg1 : (-(((0 : ℝ) - 1 * (-1 : ℝ)) / (0 - (-1 : ℝ) * (-1 : ℝ)) : ℝ) : ℂ) = 1 := by
      push_cast; norm_num
    rw [harg1]
    simp
    ring
  let diff : ℝ → ℂ := fun s ↦
    continuousLogGTilde (-1) 1 0 (-1) s - (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I)
  have hexp_one : ∀ s : ℝ, Complex.exp (diff s) = 1 := by
    intro s
    dsimp [diff]
    rw [Complex.exp_sub, exp_continuousLogGTilde symmetric_isRecurrent s,
      symmetric_correctedCoeffGTilde_eq s]
    have hexp_val : Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      have h1 : -((Real.pi / 2 : ℝ) : ℂ) * Complex.I =
          ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [hexp_val, div_self (neg_ne_zero.mpr Complex.I_ne_zero)]
  have hexists_int : ∀ s : ℝ, ∃ k : ℤ, diff s = 2 * Real.pi * Complex.I * (k : ℂ) := by
    intro s
    have h1 := Complex.exp_eq_exp_iff_exists_int.mp ((hexp_one s).trans Complex.exp_zero.symm)
    obtain ⟨n, hn⟩ := h1
    refine ⟨n, ?_⟩
    linear_combination hn
  let kFn : ℝ → ℤ := fun s ↦ (hexists_int s).choose
  have hk_spec : ∀ s : ℝ, diff s = 2 * Real.pi * Complex.I * (kFn s : ℂ) := fun s ↦
    (hexists_int s).choose_spec
  have hcont_diff : Continuous diff :=
    (continuous_continuousLogGTilde symmetric_isRecurrent).sub continuous_const
  have hk_cont : Continuous kFn := by
    rw [continuous_iff_continuousAt]
    intro s₀
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousAt_iff.mp hcont_diff.continuousAt (2 * Real.pi) (by positivity)
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨δ, hδ, fun s hs ↦ ?_⟩
    have hnorm : ‖diff s - diff s₀‖ < 2 * Real.pi := by
      simpa [dist_eq_norm] using hball hs
    rw [hk_spec s, hk_spec s₀, ← mul_sub, ← Int.cast_sub, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_I, mul_one, Complex.norm_intCast] at hnorm
    have hlt : |(kFn s - kFn s₀ : ℝ)| < 1 :=
      lt_of_mul_lt_mul_left (by simpa [mul_one] using hnorm) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have hdiff_zero : kFn s - kFn s₀ = 0 := by
      have habs : -(1 : ℝ) < (kFn s - kFn s₀ : ℝ) ∧ (kFn s - kFn s₀ : ℝ) < 1 := abs_lt.mp hlt
      have h1 : (-1 : ℤ) < kFn s - kFn s₀ := by exact_mod_cast habs.1
      have h2 : kFn s - kFn s₀ < (1 : ℤ) := by exact_mod_cast habs.2
      omega
    have hk_eq : kFn s = kFn s₀ := sub_eq_zero.mp hdiff_zero
    simpa [hk_eq] using hε
  have hk_const : ∀ s : ℝ, kFn s = kFn 0 := fun s ↦
    IsPreconnected.constant isPreconnected_univ hk_cont.continuousOn (mem_univ s) (mem_univ 0)
  have hdiff0 : diff 0 = 0 := by simp [diff, h0]
  have hk0 : kFn 0 = 0 := by
    have h1 := hk_spec 0
    rw [hdiff0] at h1
    have hmul : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact Int.cast_injective (mul_left_cancel₀ hmul (by simpa using h1.symm))
  have hdiff_s : diff t = 0 := by rw [hk_spec t, hk_const t, hk0]; simp
  exact sub_eq_zero.mp hdiff_s

end SymmetricParameters

/-! ### 2. Explicit Stationary Density, Polar Form, and Marginal Check (Proposition 3.7) -/

section SymmetricDensity

/-- Explicit stationary density $\pi(u, v)$ on $\mathbb{H}_+$ for
$(\mu_1, \mu_2, r_-, r_+) = (0, -1, 1, -1)$ (Proposition 3.7, line 454):
$$\pi(u, v) = \frac{1}{\sqrt{\pi}} \frac{\sqrt{\sqrt{u^2 + v^2} + v}}{\sqrt{u^2 + v^2}}
\exp\bigl(-\sqrt{u^2 + v^2} - v\bigr) \quad (v > 0).$$ -/
def symmetricDensity (u v : ℝ) : ℝ :=
  if 0 < v then
    (Real.sqrt Real.pi)⁻¹ *
      (Real.sqrt (Real.sqrt (u ^ 2 + v ^ 2) + v) / Real.sqrt (u ^ 2 + v ^ 2)) *
      Real.exp (-Real.sqrt (u ^ 2 + v ^ 2) - v)
  else 0

/-- Explicit lateral density $\pi_\pm(u) = \frac{1}{2\sqrt{\pi}} \frac{e^{-|u|}}{\sqrt{|u|}}$
(`main.tex`, line 465). -/
def symmetricLateralDensity (u : ℝ) : ℝ :=
  if u = 0 then 0 else (2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-|u|) / Real.sqrt |u|

lemma symmetricDensity_def (u v : ℝ) :
    symmetricDensity u v =
      if 0 < v then
        (Real.sqrt Real.pi)⁻¹ *
          (Real.sqrt (Real.sqrt (u ^ 2 + v ^ 2) + v) / Real.sqrt (u ^ 2 + v ^ 2)) *
          Real.exp (-Real.sqrt (u ^ 2 + v ^ 2) - v)
      else 0 := by rfl

lemma symmetricLateralDensity_def (u : ℝ) :
    symmetricLateralDensity u =
      if u = 0 then 0 else (2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-|u|) / Real.sqrt |u| := by rfl

/-- Nonnegativity of `symmetricDensity` everywhere on $\mathbb{R}^2$. -/
theorem symmetricDensity_nonneg (u v : ℝ) : 0 ≤ symmetricDensity u v := by
  unfold symmetricDensity
  split_ifs with hv
  · positivity
  · exact le_rfl

/-- Proposition 3.7 (polar form, line 456): for $r > 0$ and $\theta \in (0, \pi)$,
$$\pi(r\cos\theta, r\sin\theta) = \sqrt{\frac{2}{\pi r}}
\cos\left(\frac{\theta}{2} - \frac{\pi}{4}\right)
\exp\left(-2r\cos^2\left(\frac{\theta}{2} - \frac{\pi}{4}\right)\right).$$ -/
theorem symmetricDensity_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) :
    symmetricDensity (r * Real.cos θ) (r * Real.sin θ) =
      Real.sqrt (2 / (Real.pi * r)) * Real.cos (θ / 2 - Real.pi / 4) *
        Real.exp (-2 * r * Real.cos (θ / 2 - Real.pi / 4) ^ 2) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hv_pos : 0 < r * Real.sin θ := mul_pos hr hsin_pos
  have hrad : Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
    have h1 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = r ^ 2 := mul_one _
    rw [h1, Real.sqrt_sq hr.le]
  have hhalf_angle : 1 + Real.sin θ = 2 * Real.cos (θ / 2 - Real.pi / 4) ^ 2 := by
    have hcos_shift : Real.cos (θ - Real.pi / 2) = Real.sin θ := Real.cos_sub_pi_div_two θ
    have hdouble : Real.cos (θ - Real.pi / 2) = 2 * Real.cos (θ / 2 - Real.pi / 4) ^ 2 - 1 := by
      have h1 := Real.cos_two_mul (θ / 2 - Real.pi / 4)
      have h2 : 2 * (θ / 2 - Real.pi / 4) = θ - Real.pi / 2 := by ring
      rw [h2] at h1
      exact h1
    linarith
  have hcos_half_pos : 0 < Real.cos (θ / 2 - Real.pi / 4) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> linarith [hθ.1, hθ.2]
  have hsqrt_num : Real.sqrt (r + r * Real.sin θ) =
      Real.sqrt 2 * Real.sqrt r * Real.cos (θ / 2 - Real.pi / 4) := by
    have h1 : r + r * Real.sin θ =
        (Real.sqrt 2 * Real.sqrt r * Real.cos (θ / 2 - Real.pi / 4)) ^ 2 := by
      calc r + r * Real.sin θ
        _ = r * (1 + Real.sin θ) := by ring
        _ = r * (2 * Real.cos (θ / 2 - Real.pi / 4) ^ 2) := by rw [hhalf_angle]
        _ = 2 * r * Real.cos (θ / 2 - Real.pi / 4) ^ 2 := by ring
        _ = (Real.sqrt 2) ^ 2 * (Real.sqrt r) ^ 2 * Real.cos (θ / 2 - Real.pi / 4) ^ 2 := by
            rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hr.le]
        _ = (Real.sqrt 2 * Real.sqrt r * Real.cos (θ / 2 - Real.pi / 4)) ^ 2 := by ring
    rw [h1, Real.sqrt_sq (by positivity)]
  have hexp_eq : -r - r * Real.sin θ = -2 * r * Real.cos (θ / 2 - Real.pi / 4) ^ 2 := by
    calc -r - r * Real.sin θ
      _ = -r * (1 + Real.sin θ) := by ring
      _ = -r * (2 * Real.cos (θ / 2 - Real.pi / 4) ^ 2) := by rw [hhalf_angle]
      _ = -2 * r * Real.cos (θ / 2 - Real.pi / 4) ^ 2 := by ring
  unfold symmetricDensity
  rw [ite_eq_left hv_pos, hrad, hsqrt_num, hexp_eq]
  congr 1
  rw [Real.sqrt_div (by norm_num), Real.sqrt_mul Real.pi_pos.le]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hr).ne']
  rw [Real.sq_sqrt hr.le]
  ring

private lemma integral_Ioi_exp_neg_div_sqrt :
    ∫ s in Ioi (0 : ℝ), Real.exp (-s) / Real.sqrt s = Real.sqrt Real.pi := by
  have hgam : Real.Gamma (1 / 2) = ∫ s in Ioi (0 : ℝ), Real.exp (-s) * s ^ ((1 / 2 : ℝ) - 1) :=
    Real.Gamma_eq_integral (by norm_num)
  rw [Real.Gamma_one_half_eq] at hgam
  rw [hgam]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hs.le,
    ← Real.sqrt_eq_rpow, div_eq_mul_inv]

private lemma setIntegral_Ioi_sub_right (h : ℝ → ℝ) (v : ℝ) :
    ∫ t in Ioi v, h (t - v) = ∫ s in Ioi (0 : ℝ), h s := by
  have hpre : (fun t : ℝ ↦ t + (-v)) ⁻¹' Ioi (0 : ℝ) = Ioi v := by
    ext t; simp [sub_eq_add_neg]
  have hmp := (measurePreserving_add_right volume (-v)).setIntegral_preimage_emb
    (measurableEmbedding_addRight (-v)) h (Ioi (0 : ℝ))
  rw [hpre] at hmp
  simpa [sub_eq_add_neg] using hmp

private lemma symmetricDensity_slice_integrable {v : ℝ} (hv : 0 < v) :
    Integrable (fun u : ℝ ↦ symmetricDensity u v) := by
  let φ : ℝ → ℝ := fun u ↦ Real.sqrt (u ^ 2 + v ^ 2)
  let φ' : ℝ → ℝ := fun u ↦ u / Real.sqrt (u ^ 2 + v ^ 2)
  have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' u) (Ioi 0) u := by
    intro u (hu : 0 < u)
    have hpos : 0 < u ^ 2 + v ^ 2 := by positivity
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 + v ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const (v ^ 2)
    have hsq := (Real.hasDerivAt_sqrt hpos.ne').comp u hd
    refine hsq.hasDerivWithinAt.congr_deriv ?_
    dsimp [φ']
    field_simp [hpos.ne']
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := by
    intro x (hx : 0 < x) y (hy : 0 < y) hxy
    have h1 := congrArg (fun s : ℝ ↦ s ^ 2) hxy
    dsimp [φ] at h1
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h1
    nlinarith
  have hφ_image : φ '' Ioi (0 : ℝ) = Ioi v := by
    ext t
    simp only [mem_image, mem_Ioi, φ]
    constructor
    · rintro ⟨u, hu, rfl⟩
      calc v = Real.sqrt (v ^ 2) := (Real.sqrt_sq hv.le).symm
        _ < Real.sqrt (u ^ 2 + v ^ 2) :=
            Real.sqrt_lt_sqrt (sq_nonneg v) (by nlinarith [sq_pos_of_pos hu])
    · intro ht
      refine ⟨Real.sqrt (t ^ 2 - v ^ 2), Real.sqrt_pos.mpr (by nlinarith), ?_⟩
      rw [Real.sq_sqrt (by nlinarith), sub_add_cancel, Real.sqrt_sq (lt_trans hv ht).le]
  let g : ℝ → ℝ := fun t ↦
    (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (t + v) / Real.sqrt (t ^ 2 - v ^ 2)) * Real.exp (-t - v)
  have heven : ∀ u : ℝ, symmetricDensity (-u) v = symmetricDensity u v := fun u ↦ by
    simp [symmetricDensity]
  have h_half_int : IntegrableOn (fun u ↦ symmetricDensity u v) (Ioi (0 : ℝ)) := by
    have hpos_int : IntegrableOn (fun u ↦ |φ' u| • g (φ u)) (Ioi (0 : ℝ)) := by
      rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj,
        hφ_image]
      have hg_int : IntegrableOn (fun t ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-2 * v) *
          (Real.exp (-(t - v)) / Real.sqrt (t - v))) (Ioi v) := by
        have hgam_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * s ^ ((1 / 2 : ℝ) - 1))
            (Ioi (0 : ℝ)) := Real.GammaIntegral_convergent (by norm_num)
        have hgam_int' : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) / Real.sqrt s)
            (Ioi (0 : ℝ)) := by
          refine hgam_int.congr_fun (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
          dsimp only
          rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hs.le,
            ← Real.sqrt_eq_rpow, div_eq_mul_inv]
        have hpre : (fun t : ℝ ↦ t + (-v)) ⁻¹' Ioi (0 : ℝ) = Ioi v := by
          ext t; simp [sub_eq_add_neg]
        have hshift :=
          (measurePreserving_add_right volume (-v)).integrableOn_comp_preimage
            (measurableEmbedding_addRight (-v)) (s := Ioi (0 : ℝ))
            (f := fun s : ℝ ↦ Real.exp (-s) / Real.sqrt s)
        rw [hpre] at hshift
        exact (hshift.mpr hgam_int').const_mul ((Real.sqrt Real.pi)⁻¹ * Real.exp (-2 * v))
      refine hg_int.congr_fun (fun t (ht : v < t) ↦ ?_) measurableSet_Ioi
      have htv_pos : 0 < t - v := sub_pos.mpr ht
      have htpv_pos : 0 < t + v := by linarith
      have hfactor : Real.sqrt (t ^ 2 - v ^ 2) = Real.sqrt (t + v) * Real.sqrt (t - v) := by
        rw [← Real.sqrt_mul htpv_pos.le]; congr 1; ring
      dsimp [g]
      have hexp_split : Real.exp (-t - v) = Real.exp (-2 * v) * Real.exp (-(t - v)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hfactor, hexp_split]
      field_simp [(Real.sqrt_pos.mpr htpv_pos).ne', (Real.sqrt_pos.mpr htv_pos).ne']
    exact hpos_int.congr_fun (fun u (hu : 0 < u) ↦ by
      dsimp only
      have hpos : 0 < Real.sqrt (u ^ 2 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hφ'_pos : 0 < φ' u := div_pos hu hpos
      have hsq_u : Real.sqrt (Real.sqrt (u ^ 2 + v ^ 2) ^ 2 - v ^ 2) = u := by
        rw [Real.sq_sqrt (by positivity), add_sub_cancel_right, Real.sqrt_sq hu.le]
      rw [smul_eq_mul, abs_of_pos hφ'_pos]
      simp only [symmetricDensity, ite_eq_left hv, g, φ, φ', hsq_u]
      field_simp [hpos.ne', hu.ne']) measurableSet_Ioi
  have h_neg_int : IntegrableOn (fun u ↦ symmetricDensity u v) (Iic (0 : ℝ)) := by
    have hpre : Neg.neg ⁻¹' Ici (0 : ℝ) = Iic (0 : ℝ) := by ext u; simp
    have hcomp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      measurableEmbedding_neg (s := Ici (0 : ℝ)) (f := fun u ↦ symmetricDensity u v)
    rw [hpre] at hcomp
    have heq_fn : (fun u ↦ symmetricDensity u v) =
        (fun u ↦ symmetricDensity u v) ∘ Neg.neg := funext fun u ↦ (heven u).symm
    rw [heq_fn, hcomp, IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact h_half_int
  rw [← integrableOn_univ, ← union_compl_self (Iic (0 : ℝ)), compl_Iic]
  exact h_neg_int.union h_half_int

/-- Remark 3.8 (lines 491--495): integrating $\pi(u, v)$ over $u \in \mathbb{R}$ yields the
exponential marginal density $2 e^{-2v}$ ($v > 0$) of a one-dimensional reflected Brownian motion
with drift $\mu_2 = -1$. -/
theorem symmetricDensity_marginal_v {v : ℝ} (hv : 0 < v) :
    ∫ u : ℝ, symmetricDensity u v = 2 * Real.exp (-2 * v) := by
  let φ : ℝ → ℝ := fun u ↦ Real.sqrt (u ^ 2 + v ^ 2)
  let φ' : ℝ → ℝ := fun u ↦ u / Real.sqrt (u ^ 2 + v ^ 2)
  have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' u) (Ioi 0) u := by
    intro u (hu : 0 < u)
    have hpos : 0 < u ^ 2 + v ^ 2 := by positivity
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 + v ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const (v ^ 2)
    have hsq := (Real.hasDerivAt_sqrt hpos.ne').comp u hd
    refine hsq.hasDerivWithinAt.congr_deriv ?_
    dsimp [φ']
    field_simp [hpos.ne']
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := by
    intro x (hx : 0 < x) y (hy : 0 < y) hxy
    have h1 := congrArg (fun s : ℝ ↦ s ^ 2) hxy
    dsimp [φ] at h1
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h1
    nlinarith
  have hφ_image : φ '' Ioi (0 : ℝ) = Ioi v := by
    ext t
    simp only [mem_image, mem_Ioi, φ]
    constructor
    · rintro ⟨u, hu, rfl⟩
      calc v = Real.sqrt (v ^ 2) := (Real.sqrt_sq hv.le).symm
        _ < Real.sqrt (u ^ 2 + v ^ 2) :=
            Real.sqrt_lt_sqrt (sq_nonneg v) (by nlinarith [sq_pos_of_pos hu])
    · intro ht
      refine ⟨Real.sqrt (t ^ 2 - v ^ 2), Real.sqrt_pos.mpr (by nlinarith), ?_⟩
      rw [Real.sq_sqrt (by nlinarith), sub_add_cancel, Real.sqrt_sq (lt_trans hv ht).le]
  let g : ℝ → ℝ := fun t ↦
    (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (t + v) / Real.sqrt (t ^ 2 - v ^ 2)) * Real.exp (-t - v)
  have h_half_eq : ∫ u in Ioi (0 : ℝ), symmetricDensity u v = Real.exp (-2 * v) := by
    have h1 : ∫ u in Ioi (0 : ℝ), symmetricDensity u v =
        ∫ u in Ioi (0 : ℝ), |φ' u| • g (φ u) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      have hpos : 0 < Real.sqrt (u ^ 2 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hφ'_pos : 0 < φ' u := div_pos hu hpos
      have hsq_u : Real.sqrt (Real.sqrt (u ^ 2 + v ^ 2) ^ 2 - v ^ 2) = u := by
        rw [Real.sq_sqrt (by positivity), add_sub_cancel_right, Real.sqrt_sq hu.le]
      rw [smul_eq_mul, abs_of_pos hφ'_pos]
      simp only [symmetricDensity, ite_eq_left hv, g, φ, φ', hsq_u]
      field_simp [hpos.ne', hu.ne']
    rw [h1, ← integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj,
      hφ_image]
    have h2 : ∫ t in Ioi v, g t =
        ∫ t in Ioi v, (Real.sqrt Real.pi)⁻¹ * Real.exp (-2 * v) *
          (Real.exp (-(t - v)) / Real.sqrt (t - v)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : v < t) ↦ ?_
      have htv_pos : 0 < t - v := sub_pos.mpr ht
      have htpv_pos : 0 < t + v := by linarith
      have hfactor : Real.sqrt (t ^ 2 - v ^ 2) = Real.sqrt (t + v) * Real.sqrt (t - v) := by
        rw [← Real.sqrt_mul htpv_pos.le]; congr 1; ring
      dsimp [g]
      have hexp_split : Real.exp (-t - v) = Real.exp (-2 * v) * Real.exp (-(t - v)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hfactor, hexp_split]
      field_simp [(Real.sqrt_pos.mpr htpv_pos).ne', (Real.sqrt_pos.mpr htv_pos).ne']
    rw [h2, integral_const_mul, setIntegral_Ioi_sub_right (fun s ↦ Real.exp (-s) / Real.sqrt s) v,
      integral_Ioi_exp_neg_div_sqrt]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi_ne]
  have heven : ∀ u : ℝ, symmetricDensity (-u) v = symmetricDensity u v := by
    intro u; simp [symmetricDensity]
  have h_neg_half_eq : ∫ u in Iic (0 : ℝ), symmetricDensity u v = Real.exp (-2 * v) := by
    have hmp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (measurableEmbedding_neg) (fun u ↦ symmetricDensity u v) (Ici (0 : ℝ))
    have hpre : Neg.neg ⁻¹' Ici (0 : ℝ) = Iic (0 : ℝ) := by
      ext u; simp
    rw [hpre] at hmp
    rw [setIntegral_congr_fun measurableSet_Iic fun u _ ↦ (heven u).symm, hmp,
      integral_Ici_eq_integral_Ioi]
    exact h_half_eq
  rw [← integral_add_compl measurableSet_Iic, compl_Iic, h_neg_half_eq, h_half_eq]
  · ring
  · exact symmetricDensity_slice_integrable hv

/-- The explicit symmetric stationary density $\pi(u, v)$ is Lebesgue integrable on
$\mathbb{R}^2$. -/
theorem symmetricDensity_integrable :
    Integrable (fun p : ℝ × ℝ ↦ symmetricDensity p.1 p.2) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ symmetricDensity p.1 p.2) := by
    unfold symmetricDensity
    refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
    fun_prop
  have hgam1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * s ^ ((1 : ℝ) - 1)) (Ioi (0 : ℝ)) :=
      Real.GammaIntegral_convergent (by norm_num)
    exact h1.congr_fun (fun s _ ↦ by simp) measurableSet_Ioi
  have hexp2_int : IntegrableOn (fun v : ℝ ↦ 2 * Real.exp (-2 * v)) (Ioi (0 : ℝ)) := by
    have h_img : (fun v : ℝ ↦ 2 * v) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext s
      simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨v, hv, rfl⟩; linarith
      · intro hs; refine ⟨s / 2, by linarith, by ring⟩
    have h_deriv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun v : ℝ ↦ 2 * v) 2 (Ioi 0) v := by
      intro v _
      have hd : HasDerivAt (fun v : ℝ ↦ 2 * v) 2 v := by
        simpa using (hasDerivAt_id v).const_mul (2 : ℝ)
      exact hd.hasDerivWithinAt
    have h_inj : InjOn (fun v : ℝ ↦ 2 * v) (Ioi (0 : ℝ)) := fun u _ v _ h ↦ by linarith
    have h_pull :=
      (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi h_deriv h_inj
        (fun s : ℝ ↦ Real.exp (-s))).mp (h_img.symm ▸ hgam1)
    refine h_pull.congr_fun (fun v _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have hv_int : Integrable (fun v : ℝ ↦ ∫ u : ℝ, symmetricDensity u v) := by
    have h_eq : (fun v : ℝ ↦ ∫ u : ℝ, symmetricDensity u v) =
        indicator (Ioi (0 : ℝ)) (fun v : ℝ ↦ 2 * Real.exp (-2 * v)) := by
      ext v
      by_cases hv : 0 < v
      · simp [hv, symmetricDensity_marginal_v hv]
      · simp [hv, symmetricDensity]
    rw [h_eq, integrable_indicator_iff measurableSet_Ioi]
    exact hexp2_int
  rw [Measure.volume_eq_prod, integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun v ↦ ?_, ?_⟩
  · by_cases hv : 0 < v
    · exact symmetricDensity_slice_integrable hv
    · have h0 : (fun u : ℝ ↦ symmetricDensity u v) = fun _ ↦ 0 := by
        ext u; simp [symmetricDensity, hv]
      rw [h0]
      exact integrable_zero _ _ _
  · refine hv_int.congr (Eventually.of_forall fun v ↦ ?_)
    simp_rw [Real.norm_of_nonneg (symmetricDensity_nonneg _ v)]

/-- The explicit symmetric stationary density $\pi(u, v)$ has total probability mass $1$ on
$\mathbb{R}^2$ (and hence defines a probability measure on $\mathbb{H}_+$). -/
theorem symmetricDensity_integral_one :
    ∫ p : ℝ × ℝ, symmetricDensity p.1 p.2 = 1 := by
  have hint := symmetricDensity_integrable
  rw [Measure.volume_eq_prod, integral_prod _ hint, MeasureTheory.integral_integral_swap hint]
  simp only
  have h_eq : (fun v : ℝ ↦ ∫ u : ℝ, symmetricDensity u v) =
      indicator (Ioi (0 : ℝ)) (fun v : ℝ ↦ 2 * Real.exp (-2 * v)) := by
    ext v
    by_cases hv : 0 < v
    · simp [hv, symmetricDensity_marginal_v hv]
    · simp [hv, symmetricDensity]
  rw [h_eq, integral_indicator measurableSet_Ioi]
  have h_img : (fun v : ℝ ↦ 2 * v) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨v, hv, rfl⟩; linarith
    · intro hs; refine ⟨s / 2, by linarith, by ring⟩
  have h_deriv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun v : ℝ ↦ 2 * v) 2 (Ioi 0) v := by
    intro v _
    have hd : HasDerivAt (fun v : ℝ ↦ 2 * v) 2 v := by
      simpa using (hasDerivAt_id v).const_mul (2 : ℝ)
    exact hd.hasDerivWithinAt
  have h_inj : InjOn (fun v : ℝ ↦ 2 * v) (Ioi (0 : ℝ)) := fun u _ v _ h ↦ by linarith
  have h_cv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi h_deriv h_inj
    (fun s : ℝ ↦ Real.exp (-s))
  rw [h_img] at h_cv
  have h_gam_val : ∫ s in Ioi (0 : ℝ), Real.exp (-s) = 1 := by
    have h1 := Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1)
    rw [Real.Gamma_one] at h1
    symm
    refine h1.trans (setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp)
  rw [h_gam_val] at h_cv
  symm
  refine h_cv.trans (setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_)
  rw [smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring_nf

/-- Explicit stationary probability measure $\boldsymbol{\pi}(du, dv) = \pi(u, v)\,du\,dv$ on
$\mathbb{R}^2$ (supported on $\mathbb{H}_+$) for $(\mu_1, \mu_2, r_-, r_+) = (0, -1, 1, -1)$. -/
def symmetricStationaryMeasure : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p ↦ ENNReal.ofReal (symmetricDensity p.1 p.2))

lemma symmetricStationaryMeasure_def :
    symmetricStationaryMeasure =
      volume.withDensity (fun p ↦ ENNReal.ofReal (symmetricDensity p.1 p.2)) := by rfl

instance instIsProbabilityMeasureSymmetricStationaryMeasure :
    IsProbabilityMeasure symmetricStationaryMeasure where
  measure_univ := by
    rw [symmetricStationaryMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (f := fun p : ℝ × ℝ ↦ symmetricDensity p.1 p.2)
        symmetricDensity_integrable (Eventually.of_forall fun p ↦ symmetricDensity_nonneg p.1 p.2),
      symmetricDensity_integral_one, ENNReal.ofReal_one]

/-- `symmetricStationaryMeasure` is concentrated almost everywhere on $\mathbb{H}_+$. -/
theorem symmetricStationaryMeasure_ae_upperHalfPlane2D :
    ∀ᵐ p ∂symmetricStationaryMeasure, p ∈ upperHalfPlane2D := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (symmetricDensity p.1 p.2)) := by
    refine Measurable.ennreal_ofReal ?_
    unfold symmetricDensity
    refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
    fun_prop
  rw [symmetricStationaryMeasure, ae_withDensity_iff hmeas]
  refine Eventually.of_forall fun p hp ↦ ?_
  by_contra hnot
  have hv : ¬ (0 < p.2) := not_lt.mpr (not_le.mp hnot).le
  have h0 : symmetricDensity p.1 p.2 = 0 := by simp [symmetricDensity, hv]
  rw [h0, ENNReal.ofReal_zero] at hp
  exact hp rfl

end SymmetricDensity

/-! ### 3. Evaluation of Theorem 3.6 and Closed-Form Functional Equation -/

section SymmetricLaplace

private lemma complex_sqrt_sq (z : ℂ) : (Complex.sqrt z) ^ 2 = z := by
  have hnorm_ge : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have ha_nonneg : 0 ≤ (‖z‖ + z.re) / 2 := by linarith [(abs_le.mp hnorm_ge).1]
  have hb_nonneg : 0 ≤ (‖z‖ - z.re) / 2 := by linarith [(abs_le.mp hnorm_ge).2]
  have ha2 : (Real.sqrt ((‖z‖ + z.re) / 2)) ^ 2 = (‖z‖ + z.re) / 2 := Real.sq_sqrt ha_nonneg
  have hb2 : (Real.sqrt ((‖z‖ - z.re) / 2)) ^ 2 = (‖z‖ - z.re) / 2 := Real.sq_sqrt hb_nonneg
  have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hab2 : (2 * Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2)) ^ 2 = z.im ^ 2 := by
    calc (2 * Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2)) ^ 2
      _ = 4 * (Real.sqrt ((‖z‖ + z.re) / 2)) ^ 2 * (Real.sqrt ((‖z‖ - z.re) / 2)) ^ 2 := by ring
      _ = 4 * ((‖z‖ + z.re) / 2) * ((‖z‖ - z.re) / 2) := by rw [ha2, hb2]
      _ = ‖z‖ ^ 2 - z.re ^ 2 := by ring
      _ = z.im ^ 2 := by linarith
  have hab_abs : 2 * Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2) = |z.im| := by
    rw [← Real.sqrt_sq (by positivity :
          0 ≤ 2 * Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2)),
      hab2, Real.sqrt_sq_eq_abs]
  rw [Complex.sqrt_eq_real_add_ite]
  split_ifs with him
  · have hab : 2 * Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2) = z.im :=
      hab_abs.trans (abs_of_nonneg him)
    calc (↑(Real.sqrt ((‖z‖ + z.re) / 2)) + 1 * ↑(Real.sqrt ((‖z‖ - z.re) / 2)) * Complex.I) ^ 2
      _ = ↑((Real.sqrt ((‖z‖ + z.re) / 2)) ^ 2) +
          ↑(2 * Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2)) * Complex.I +
          ↑((Real.sqrt ((‖z‖ - z.re) / 2)) ^ 2) * Complex.I ^ 2 := by push_cast; ring
      _ = ↑((‖z‖ + z.re) / 2) + ↑z.im * Complex.I + ↑((‖z‖ - z.re) / 2) * (-1) := by
          rw [ha2, hb2, hab, Complex.I_sq]
      _ = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by push_cast; ring
      _ = z := Complex.re_add_im z
  · have hab : 2 * Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2) = -z.im :=
      hab_abs.trans (abs_of_neg (not_le.mp him))
    calc (↑(Real.sqrt ((‖z‖ + z.re) / 2)) +
          -1 * ↑(Real.sqrt ((‖z‖ - z.re) / 2)) * Complex.I) ^ 2
      _ = ↑((Real.sqrt ((‖z‖ + z.re) / 2)) ^ 2) -
          ↑(2 * Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2)) * Complex.I +
          ↑((Real.sqrt ((‖z‖ - z.re) / 2)) ^ 2) * Complex.I ^ 2 := by push_cast; ring
      _ = ↑((‖z‖ + z.re) / 2) - ↑(-z.im) * Complex.I + ↑((‖z‖ - z.re) / 2) * (-1) := by
          rw [ha2, hb2, hab, Complex.I_sq]
      _ = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by push_cast; ring
      _ = z := Complex.re_add_im z

private lemma complex_sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  intro h0
  apply hz
  rw [← complex_sqrt_sq z, h0]
  ring

private lemma cpow_half_mul_of_arg_lt {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (harg : -Real.pi < a.arg + b.arg ∧ a.arg + b.arg < Real.pi) :
    (a * b) ^ ((1 / 2 : ℝ) : ℂ) = a ^ ((1 / 2 : ℝ) : ℂ) * b ^ ((1 / 2 : ℝ) : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha hb),
    Complex.cpow_def_of_ne_zero ha, Complex.cpow_def_of_ne_zero hb,
    Complex.log_mul ha hb ⟨harg.1, harg.2.le⟩, add_mul, Complex.exp_add]

private lemma cpow_half_eq_sqrt_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.sqrt z = z ^ ((1 / 2 : ℝ) : ℂ) := by
  have hzne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  set w : ℂ := z ^ ((1 / 2 : ℝ) : ℂ)
  have hw_sq : w ^ 2 = z := by
    dsimp [w]
    rw [Complex.cpow_def_of_ne_zero hzne, sq, ← Complex.exp_add]
    have h1 : Complex.log z * ((1 / 2 : ℝ) : ℂ) + Complex.log z * ((1 / 2 : ℝ) : ℂ) =
        Complex.log z := by push_cast; ring
    rw [h1, Complex.exp_log hzne]
  have hw_re : 0 < w.re := by
    dsimp [w]
    rw [Complex.cpow_def_of_ne_zero hzne, Complex.exp_re]
    have him : (Complex.log z * ((1 / 2 : ℝ) : ℂ)).im = z.arg / 2 := by
      simp [Complex.log_im]; ring
    rw [him]
    have harg_lt : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
    have hcos_pos : 0 < Real.cos (z.arg / 2) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;>
        linarith [(abs_lt.mp harg_lt).1, (abs_lt.mp harg_lt).2]
    exact mul_pos (Real.exp_pos _) hcos_pos
  have hsq_re : 0 ≤ (Complex.sqrt z).re := by
    rw [Complex.sqrt_eq_real_add_ite]
    split_ifs <;>
      simp only [add_re, ofReal_re, ofReal_im, mul_re, I_re, I_im, mul_zero, zero_mul, neg_re,
        one_mul, neg_mul, sub_self, neg_zero, add_zero] <;>
      exact Real.sqrt_nonneg _
  have hsum_ne : Complex.sqrt z + w ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [add_re, zero_re] at hre
    linarith
  have hdiff : (Complex.sqrt z - w) * (Complex.sqrt z + w) = 0 := by
    calc (Complex.sqrt z - w) * (Complex.sqrt z + w)
      _ = (Complex.sqrt z) ^ 2 - w ^ 2 := by ring
      _ = z - z := by rw [complex_sqrt_sq, hw_sq]
      _ = 0 := sub_self z
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsum_ne)

private lemma complex_I_cpow_half :
    Complex.I ^ ((1 / 2 : ℝ) : ℂ) = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I]
  congr 1
  push_cast
  ring

private lemma symmetric_logGTildeLimit_eq :
    logGTildeLimit (-1) 1 = -((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
  have h1 := tendsto_continuousLogGTilde_atTop symmetric_isRecurrent
  have h2 : Tendsto (continuousLogGTilde (-1) 1 0 (-1)) atTop
      (𝓝 (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) :=
    tendsto_const_nhds.congr fun t ↦ (symmetric_continuousLogGTilde_eq t).symm
  exact (tendsto_nhds_unique h2 h1).symm

private lemma symmetric_canonicalLogCauchy_pos_im {z : ℂ} (hz : 0 < z.im) :
    canonicalLogCauchy (-1) 1 0 (-1) z = -((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
  rw [canonicalLogCauchy_def, cauchyTransform_def]
  have hzero : ∀ τ : ℝ, continuousLogGTilde (-1) 1 0 (-1) τ - logGTildeLimit (-1) 1 = 0 := by
    intro τ
    rw [symmetric_continuousLogGTilde_eq, symmetric_logGTildeLimit_eq, sub_self]
  simp_rw [hzero]
  simp [hz, symmetric_logGTildeLimit_eq]
  ring

private lemma symmetric_canonicalLogCauchy_neg_im {z : ℂ} (hz : z.im < 0) :
    canonicalLogCauchy (-1) 1 0 (-1) z = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
  rw [canonicalLogCauchy_def, cauchyTransform_def]
  have hzero : ∀ τ : ℝ, continuousLogGTilde (-1) 1 0 (-1) τ - logGTildeLimit (-1) 1 = 0 := by
    intro τ
    rw [symmetric_continuousLogGTilde_eq, symmetric_logGTildeLimit_eq, sub_self]
  simp_rw [hzero]
  simp [not_lt.mpr hz.le, hz, symmetric_logGTildeLimit_eq]
  ring

private lemma symmetric_canonicalLogCauchyPos_zero :
    canonicalLogCauchyPos (-1) 1 0 (-1) 0 = -((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
  rw [canonicalLogCauchyPos_def, cauchyPrincipalValue_def]
  have hzero : ∀ τ : ℝ, continuousLogGTilde (-1) 1 0 (-1) τ -
      continuousLogGTilde (-1) 1 0 (-1) 0 = 0 := by
    intro τ
    rw [symmetric_continuousLogGTilde_eq, symmetric_continuousLogGTilde_eq, sub_self]
  simp_rw [hzero]
  simp [symmetric_continuousLogGTilde_eq, symmetric_logGTildeLimit_eq]
  ring

/-- Evaluating Theorem 3.6 (a) at $(\mu_1, \mu_2, r_-, r_+) = (0, -1, 1, -1)$ gives the
closed-form lateral Laplace transforms $\phi_\pm(x) = \frac{1}{2\sqrt{1 \mp x}}$
(Equation (17)). -/
theorem symmetric_explicit_laplace
    {πMeasure : Measure (ℝ × ℝ)} [IsProbabilityMeasure πMeasure]
    {πPos πNeg : Measure ℝ} [IsFiniteMeasure πPos] [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis)
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis)
    (hbar : IsBasicAdjointMeasureTriple (-1) 1 0 (-1) πMeasure πPos πNeg) :
    (∀ x : ℂ, x.re < 0 → lateralLaplacePos πPos x = 1 / (2 * Complex.sqrt (1 - x))) ∧
    (∀ x : ℂ, 0 < x.re → lateralLaplaceNeg πNeg x = 1 / (2 * Complex.sqrt (1 + x))) := by
  obtain ⟨c, ⟨hc_val, hpos, hneg⟩, _⟩ :=
    explicit_laplace_off_imag symmetric_isRecurrent hsupp hsuppPos hsuppNeg hbar
  have halpha : (1 - vwAlpha (-1) 1 : ℝ) = 1 / 2 := by
    rw [symmetric_vwAlpha]; norm_num
  have hc_simp : c = (1 / 2 : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [hc_val, halpha, complex_I_cpow_half]
    rw [canonicalBvpSolutionPos_def, symmetric_canonicalLogCauchyPos_zero]
    have hmass : (((0 - (-1 : ℝ) * 1) / (1 - (-1 : ℝ)) : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      push_cast; norm_num
    rw [hmass, div_eq_mul_inv, ← Complex.exp_neg]
    have hneg_arg : -(-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
        ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by ring
    rw [hneg_arg, mul_assoc, mul_left_comm, ← Complex.exp_add]
    have hsum_arg : ((Real.pi / 4 : ℝ) : ℂ) * Complex.I + ((Real.pi / 4 : ℝ) : ℂ) * Complex.I =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hsum_arg]
  have hexp_quarter_add : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hexp_neg_quarter_add : Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h1mx_re : 0 < (1 - x).re := by simp only [sub_re, one_re]; linarith
    have h1mx_ne : 1 - x ≠ 0 := fun h0 ↦ by simp [h0] at h1mx_re
    have h1mx_arg : (1 - x).arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1mx_re))
    have hI_arg : Complex.I.arg = Real.pi / 2 := Complex.arg_I
    have hprod_eq : -Complex.I * (x - 1) = Complex.I * (1 - x) := by ring
    have hpow_split : (-Complex.I * (x - 1)) ^ ((1 / 2 : ℝ) : ℂ) =
        Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * Complex.sqrt (1 - x) := by
      rw [hprod_eq, cpow_half_mul_of_arg_lt Complex.I_ne_zero h1mx_ne
        ⟨by linarith [Real.pi_pos, h1mx_arg.1], by linarith [h1mx_arg.2]⟩,
        complex_I_cpow_half, ← cpow_half_eq_sqrt_of_re_pos h1mx_re]
    have hzim : 0 < (-Complex.I * x).im := by simp [hx]
    have hsol : canonicalBvpSolution (-1) 1 0 (-1) (-Complex.I * x) =
        Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
      rw [canonicalBvpSolution_def, symmetric_canonicalLogCauchy_pos_im hzim]
    rw [hpos x hx, halpha, hc_simp, hpow_split, hsol]
    have hsqrt_ne : Complex.sqrt (1 - x) ≠ 0 := complex_sqrt_ne_zero h1mx_ne
    have hinv_exp : (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I))⁻¹ =
        Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_neg]; congr 1; ring
    have hexp_cancel : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      have : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + -((Real.pi / 2 : ℝ) : ℂ) * Complex.I = 0 := by
        ring
      rw [this, Complex.exp_zero]
    rw [mul_inv, hinv_exp]
    calc (1 / 2 : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * (Complex.sqrt (1 - x))⁻¹) *
          Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I)
      _ = (1 / 2 : ℂ) * (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I))) *
            (Complex.sqrt (1 - x))⁻¹ := by ring
      _ = (1 / 2 : ℂ) * (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) *
            (Complex.sqrt (1 - x))⁻¹ := by rw [hexp_neg_quarter_add]
      _ = (1 / 2 : ℂ) * 1 * (Complex.sqrt (1 - x))⁻¹ := by rw [hexp_cancel]
      _ = 1 / (2 * Complex.sqrt (1 - x)) := by field_simp [hsqrt_ne]
  · have h1px_re : 0 < (1 + x).re := by simp only [add_re, one_re]; linarith
    have h1px_ne : 1 + x ≠ 0 := fun h0 ↦ by simp [h0] at h1px_re
    have h1px_arg : (1 + x).arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1px_re))
    have hnegI_arg : (-Complex.I).arg = -(Real.pi / 2) := Complex.arg_neg_I
    have hprod_eq : -Complex.I * (x + 1) = (-Complex.I) * (1 + x) := by ring
    have hnegI_pow : (-Complex.I) ^ ((1 / 2 : ℝ) : ℂ) =
        Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I]
      congr 1; push_cast; ring
    have hpow_split : (-Complex.I * (x + 1)) ^ ((1 / 2 : ℝ) : ℂ) =
        Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * Complex.sqrt (1 + x) := by
      rw [hprod_eq, cpow_half_mul_of_arg_lt (neg_ne_zero.mpr Complex.I_ne_zero) h1px_ne
        ⟨by linarith [h1px_arg.1], by linarith [Real.pi_pos, h1px_arg.2]⟩,
        hnegI_pow, ← cpow_half_eq_sqrt_of_re_pos h1px_re]
    have hzim : (-Complex.I * x).im < 0 := by simp [hx]
    have hsol : canonicalBvpSolution (-1) 1 0 (-1) (-Complex.I * x) =
        Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
      rw [canonicalBvpSolution_def, symmetric_canonicalLogCauchy_neg_im hzim]
    have hexp_pi : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_pi_mul_I]
    rw [hneg x hx, halpha, hc_simp, hexp_pi, hpow_split, hsol]
    have hsqrt_ne : Complex.sqrt (1 + x) ≠ 0 := complex_sqrt_ne_zero h1px_ne
    have hphase_eq : (-1 * (Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
        Complex.sqrt (1 + x)))⁻¹ =
        -(Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * (Complex.sqrt (1 + x))⁻¹) := by
      rw [neg_one_mul, inv_neg, mul_inv, ← Complex.exp_neg]
      have : -(-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
          ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by ring
      rw [this]
    have hexp_pi_prod : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -1 := by
      rw [← Complex.exp_add]
      have : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I =
          (Real.pi : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_pi_mul_I]
    rw [hphase_eq]
    calc (1 / 2 : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
          -(Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * (Complex.sqrt (1 + x))⁻¹) *
          Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)
      _ = -(1 / 2 : ℂ) * (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I))) *
            (Complex.sqrt (1 + x))⁻¹ := by ring
      _ = -(1 / 2 : ℂ) * (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) *
            (Complex.sqrt (1 + x))⁻¹ := by rw [hexp_quarter_add]
      _ = -(1 / 2 : ℂ) * (-1) * (Complex.sqrt (1 + x))⁻¹ := by rw [hexp_pi_prod]
      _ = 1 / (2 * Complex.sqrt (1 + x)) := by field_simp [hsqrt_ne]

/-- Real Laplace transform of the explicit lateral density $\pi_+(u) = \frac{1}{2\sqrt{\pi}}
\frac{e^{-u}}{\sqrt{u}}$ ($u > 0$) for $x < 1$: $\int_0^\infty \pi_+(u) e^{xu}\,du =
\frac{1}{2\sqrt{1-x}}$. -/
theorem symmetricLateralDensity_laplace_pos {x : ℝ} (hx : x < 1) :
    ∫ u in Ioi (0 : ℝ), symmetricLateralDensity u * Real.exp (x * u) =
      1 / (2 * Real.sqrt (1 - x)) := by
  have hc : 0 < 1 - x := sub_pos.mpr hx
  have hrew : ∫ u in Ioi (0 : ℝ), symmetricLateralDensity u * Real.exp (x * u) =
      (2 * Real.sqrt Real.pi)⁻¹ *
        ∫ u in Ioi (0 : ℝ), Real.exp (-((1 - x) * u)) / Real.sqrt u := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    simp only [symmetricLateralDensity, ite_eq_right hu.ne', abs_of_pos hu]
    have hexp : Real.exp (-u) * Real.exp (x * u) = Real.exp (-((1 - x) * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-u) / Real.sqrt u * Real.exp (x * u)
      _ = (2 * Real.sqrt Real.pi)⁻¹ * ((Real.exp (-u) * Real.exp (x * u)) / Real.sqrt u) := by ring
      _ = (2 * Real.sqrt Real.pi)⁻¹ * (Real.exp (-((1 - x) * u)) / Real.sqrt u) := by rw [hexp]
  have hscale : ∫ s in Ioi (0 : ℝ), Real.exp (-s) / Real.sqrt s =
      (1 - x) * ∫ u in Ioi (0 : ℝ), Real.exp (-((1 - x) * u)) / Real.sqrt ((1 - x) * u) := by
    have h_img : (fun u : ℝ ↦ (1 - x) * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext s
      simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact mul_pos hc hu
      · intro hs
        refine ⟨s / (1 - x), div_pos hs hc, mul_div_cancel₀ s hc.ne'⟩
    have h_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ ↦ (1 - x) * u) (1 - x)
        (Ioi 0) u := by
      intro u _
      have hd : HasDerivAt (fun u : ℝ ↦ (1 - x) * u) (1 - x) u := by
        simpa using (hasDerivAt_id u).const_mul (1 - x)
      exact hd.hasDerivWithinAt
    have h_inj : InjOn (fun u : ℝ ↦ (1 - x) * u) (Ioi (0 : ℝ)) := fun u _ v _ h ↦
      mul_left_cancel₀ hc.ne' h
    have h_cv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi h_deriv h_inj
      (fun s : ℝ ↦ Real.exp (-s) / Real.sqrt s)
    rw [h_img] at h_cv
    rw [h_cv, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [smul_eq_mul, abs_of_pos hc]
  have hsub : ∫ u in Ioi (0 : ℝ), Real.exp (-((1 - x) * u)) / Real.sqrt u =
      (Real.sqrt (1 - x))⁻¹ * ∫ s in Ioi (0 : ℝ), Real.exp (-s) / Real.sqrt s := by
    have h1 : ∫ u in Ioi (0 : ℝ), Real.exp (-((1 - x) * u)) / Real.sqrt u =
        (Real.sqrt (1 - x)) *
          ∫ u in Ioi (0 : ℝ), Real.exp (-((1 - x) * u)) / Real.sqrt ((1 - x) * u) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      rw [Real.sqrt_mul hc.le]
      field_simp [(Real.sqrt_pos.mpr hc).ne', (Real.sqrt_pos.mpr hu).ne']
    rw [h1, hscale]
    field_simp [(Real.sqrt_pos.mpr hc).ne']
    rw [Real.sq_sqrt hc.le]
  rw [hrew, hsub, integral_Ioi_exp_neg_div_sqrt]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hc_ne : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  field_simp [hpi_ne, hc_ne]

/-- Real Laplace transform of the explicit lateral density $\pi_-(u) = \frac{1}{2\sqrt{\pi}}
\frac{e^{u}}{\sqrt{-u}}$ ($u < 0$) for $x > -1$: $\int_{-\infty}^0 \pi_-(u) e^{xu}\,du =
\frac{1}{2\sqrt{1+x}}$. -/
theorem symmetricLateralDensity_laplace_neg {x : ℝ} (hx : -1 < x) :
    ∫ u in Iio (0 : ℝ), symmetricLateralDensity u * Real.exp (x * u) =
      1 / (2 * Real.sqrt (1 + x)) := by
  have hmp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    measurableEmbedding_neg (fun u ↦ symmetricLateralDensity u * Real.exp ((-x) * u)) (Ioi (0 : ℝ))
  have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext u; simp
  rw [hpre] at hmp
  have heq : ∫ u in Iio (0 : ℝ), symmetricLateralDensity u * Real.exp (x * u) =
      ∫ u in Iio (0 : ℝ), symmetricLateralDensity (-u) * Real.exp ((-x) * (-u)) := by
    refine setIntegral_congr_fun measurableSet_Iio fun u _ ↦ ?_
    simp [symmetricLateralDensity, neg_mul, mul_neg]
  rw [heq, hmp, symmetricLateralDensity_laplace_pos (by linarith : -x < 1), sub_neg_eq_add]

/-- Closed-form bivariate Laplace transform (`arXiv:2604.27951v2`, Equation (18)):
$$\phi_{\mathrm{sym}}(x, y) = \left(\frac{1}{\sqrt{1 - x}} + \frac{1}{\sqrt{1 + x}}\right)
\frac{1}{1 + \sqrt{1 - x^2} - y}.$$ -/
def symmetricClosedFormLaplace (x y : ℂ) : ℂ :=
  (1 / Complex.sqrt (1 - x) + 1 / Complex.sqrt (1 + x)) /
    (1 + Complex.sqrt (1 - x ^ 2) - y)

lemma symmetricClosedFormLaplace_def (x y : ℂ) :
    symmetricClosedFormLaplace x y =
      (1 / Complex.sqrt (1 - x) + 1 / Complex.sqrt (1 + x)) /
        (1 + Complex.sqrt (1 - x ^ 2) - y) := by rfl

/-- Verification that the closed-form Laplace transforms
$\phi_\pm(x) = \frac{1}{2\sqrt{1 \mp x}}$ and $\phi_{\mathrm{sym}}(x, y)$ satisfy the kernel
functional equation for all $x = it$ ($t \in \mathbb{R}$) and $y \in \mathbb{C}$
with $\mathrm{Re}(y) \le 0$. -/
theorem symmetricClosedFormLaplace_satisfies_fe (t : ℝ) {y : ℂ} (hy : y.re ≤ 0) :
    kernelPoly 0 (-1) (Complex.I * t) y * symmetricClosedFormLaplace (Complex.I * t) y +
      boundaryPolyPos (-1) (Complex.I * t) y * (1 / (2 * Complex.sqrt (1 - Complex.I * t))) +
      boundaryPolyNeg 1 (Complex.I * t) y * (1 / (2 * Complex.sqrt (1 + Complex.I * t))) = 0 := by
  have ht2 : 0 < 1 + t ^ 2 := by positivity
  have h1mt_re : 0 < (1 - Complex.I * (t : ℂ)).re := by simp
  have h1pt_re : 0 < (1 + Complex.I * (t : ℂ)).re := by simp
  have h1mt_ne : 1 - Complex.I * (t : ℂ) ≠ 0 := fun h0 ↦ by simp [h0] at h1mt_re
  have h1pt_ne : 1 + Complex.I * (t : ℂ) ≠ 0 := fun h0 ↦ by simp [h0] at h1pt_re
  have h1mt_arg : (1 - Complex.I * (t : ℂ)).arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1mt_re))
  have h1pt_arg : (1 + Complex.I * (t : ℂ)).arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1pt_re))
  have harg_sum : -Real.pi < (1 - Complex.I * (t : ℂ)).arg + (1 + Complex.I * (t : ℂ)).arg ∧
      (1 - Complex.I * (t : ℂ)).arg + (1 + Complex.I * (t : ℂ)).arg < Real.pi :=
    ⟨by linarith [h1mt_arg.1, h1pt_arg.1], by linarith [h1mt_arg.2, h1pt_arg.2]⟩
  have hprod_arg : (1 - Complex.I * (t : ℂ)) * (1 + Complex.I * (t : ℂ)) =
      1 - (Complex.I * (t : ℂ)) ^ 2 := by ring
  have hprod_re : 0 < ((1 - Complex.I * (t : ℂ)) * (1 + Complex.I * (t : ℂ))).re := by
    rw [hprod_arg]
    have h1 : (1 : ℂ) - (Complex.I * (t : ℂ)) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) := by
      calc (1 : ℂ) - (Complex.I * (t : ℂ)) ^ 2
        _ = 1 - Complex.I ^ 2 * (t : ℂ) ^ 2 := by ring
        _ = 1 - (-1) * (t : ℂ) ^ 2 := by rw [Complex.I_sq]
        _ = ((1 + t ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.ofReal_re]
    exact ht2
  set sPos : ℂ := Complex.sqrt (1 - Complex.I * (t : ℂ))
  set sNeg : ℂ := Complex.sqrt (1 + Complex.I * (t : ℂ))
  have hsPos_ne : sPos ≠ 0 := complex_sqrt_ne_zero h1mt_ne
  have hsNeg_ne : sNeg ≠ 0 := complex_sqrt_ne_zero h1pt_ne
  have hsPos_sq : sPos ^ 2 = 1 - Complex.I * (t : ℂ) := complex_sqrt_sq _
  have hsNeg_sq : sNeg ^ 2 = 1 + Complex.I * (t : ℂ) := complex_sqrt_sq _
  have hsProd : Complex.sqrt (1 - (Complex.I * (t : ℂ)) ^ 2) = sPos * sNeg := by
    rw [← hprod_arg, cpow_half_eq_sqrt_of_re_pos hprod_re,
      cpow_half_mul_of_arg_lt h1mt_ne h1pt_ne harg_sum,
      ← cpow_half_eq_sqrt_of_re_pos h1mt_re, ← cpow_half_eq_sqrt_of_re_pos h1pt_re]
  have hsProd_sq : (sPos * sNeg) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, hsPos_sq, hsNeg_sq]
    calc (1 - Complex.I * (t : ℂ)) * (1 + Complex.I * (t : ℂ))
      _ = 1 - Complex.I ^ 2 * (t : ℂ) ^ 2 := by ring
      _ = 1 - (-1) * (t : ℂ) ^ 2 := by rw [Complex.I_sq]
      _ = ((1 + t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hden_ne : 1 + sPos * sNeg - y ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have hsq_real : sPos * sNeg = ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) := by
      rw [← hsProd]
      have harg : 1 - (Complex.I * (t : ℂ)) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) := by
        calc (1 : ℂ) - (Complex.I * (t : ℂ)) ^ 2
          _ = 1 - Complex.I ^ 2 * (t : ℂ) ^ 2 := by ring
          _ = 1 - (-1) * (t : ℂ) ^ 2 := by rw [Complex.I_sq]
          _ = ((1 + t ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [harg, complex_sqrt_ofReal ht2.le]
    rw [hsq_real] at hre
    simp only [sub_re, add_re, one_re, ofReal_re, zero_re] at hre
    have hpos_r : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr ht2
    linarith
  have hK_factor : kernelPoly 0 (-1) (Complex.I * t) y =
      -(1 / 2 : ℂ) * (1 + sPos * sNeg - y) * (y - 1 + sPos * sNeg) := by
    rw [kernelPoly_def]
    simp only [ofReal_zero, zero_mul, add_zero, ofReal_neg, ofReal_one]
    have h1 : ((Complex.I * (t : ℂ)) ^ 2 + y ^ 2) = y ^ 2 - ((1 + t ^ 2 : ℝ) : ℂ) + 1 := by
      push_cast
      calc (Complex.I * (t : ℂ)) ^ 2 + y ^ 2
        _ = Complex.I ^ 2 * (t : ℂ) ^ 2 + y ^ 2 := by ring
        _ = (-1) * (t : ℂ) ^ 2 + y ^ 2 := by rw [Complex.I_sq]
        _ = y ^ 2 - (1 + (t : ℂ) ^ 2) + 1 := by ring
    calc (1 / 2 : ℂ) * ((Complex.I * (t : ℂ)) ^ 2 + y ^ 2) + -1 * y
      _ = (1 / 2 : ℂ) * (y ^ 2 - ((1 + t ^ 2 : ℝ) : ℂ) + 1) - y := by rw [h1]; ring
      _ = (1 / 2 : ℂ) * (y ^ 2 - (sPos * sNeg) ^ 2 + 1) - y := by rw [hsProd_sq]
      _ = -(1 / 2 : ℂ) * (1 + sPos * sNeg - y) * (y - 1 + sPos * sNeg) := by ring
  have hkPos_eq : boundaryPolyPos (-1) (Complex.I * t) y = (y - 1) + sPos ^ 2 := by
    rw [boundaryPolyPos_def]
    simp only [ofReal_neg, ofReal_one]
    rw [hsPos_sq]; ring
  have hkNeg_eq : boundaryPolyNeg 1 (Complex.I * t) y = (y - 1) + sNeg ^ 2 := by
    rw [boundaryPolyNeg_def]
    simp only [ofReal_one]
    rw [hsNeg_sq]; ring
  simp only [symmetricClosedFormLaplace, hsProd]
  rw [hK_factor, hkPos_eq, hkNeg_eq]
  change -(1 / 2 : ℂ) * (1 + sPos * sNeg - y) * (y - 1 + sPos * sNeg) *
      ((1 / sPos + 1 / sNeg) / (1 + sPos * sNeg - y)) +
    ((y - 1) + sPos ^ 2) * (1 / (2 * sPos)) +
    ((y - 1) + sNeg ^ 2) * (1 / (2 * sNeg)) = 0
  field_simp [hden_ne, hsPos_ne, hsNeg_ne]
  ring

end SymmetricLaplace

end Papers.arxiv_2604_27951
