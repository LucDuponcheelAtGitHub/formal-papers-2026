module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanta Barman, Kamalakshya Mahatab,
   "Asymptotic Formula for Multipartitions", arXiv:2607.09159, https://arxiv.org/abs/2607.09159v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_09159.EtaMoments
public import Papers.arxiv_2607_09159.Multipartitions

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2607_09159.EtaBounds
import Papers.arxiv_2607_09159.EtaMomentBounds

/-!
# Saddle-Point Existence, Uniqueness, and Asymptotic Approximation for Multipartitions

This module formalizes the saddle-point contour evaluation and the implicit saddle-point asymptotic
theorem for $t$-multipartitions $p_t(N)$ from Jayanta Barman and Kamalakshya Mahatab, *Asymptotic
Formula for Multipartitions* (`arXiv:2607.09159`), proved in Lean with standard axioms:

1. **Imaginary-axis reality and positivity of $a_t(i y)$**: for all $t \in \mathbb{N}$ and $y > 0$,
   $a_t(i y) = \eta(i y)^{-t}$ is a positive real number.
2. **Effective saddle-point approximation**: when $t \ge 1$, $0 < y \le \frac{1}{1000}$, and
   $\left|\frac{t \mu_1(i y)}{y^2} + M\right| < \frac{2}{25 y}$ with $M = N - \frac{t}{24}$,
   there exists $\theta \in \mathbb{C}$ with $|\theta| \le 1$ (and a real counterpart with
   $|\theta| \le 1$) such that
   $$p_t(N) = \frac{y^{3/2} \exp(2\pi M y) a_t(i y)}{\sqrt{t \mu_2(i y)}}
     \left(1 + \theta \frac{3.48 y}{t \mu_2(i y)}\right).$$
3. **Existence, uniqueness, and localization of the saddle point**: for integers $0 < t < N$ (and
   more generally whenever $t > 0$ and $N > 0$), the equation $y^2 M + t \mu_1(i y) = 0$ admits a
   unique positive real root `saddlePoint t N`, satisfying
   $\mathrm{saddlePoint}(t, N) < \frac{9}{50}$ whenever $0 < t < N$ and
   $\mathrm{saddlePoint}(t, N) \le \frac{1}{1000}$ whenever $50000 t \le N$.
4. **Unconditional implicit saddle-point asymptotic**: for all integers $0 < t < N$,
   $$p_t(N) = \frac{y^{3/2} \exp(2\pi M y) a_t(i y)}{\sqrt{t \mu_2(i y)}}
     \left(1 + O\!\left(\frac{y}{t}\right)\right)$$
   at $y = \mathrm{saddlePoint}(t, N)$, established uniformly over $\{(t, N) \mid 0 < t < N\}$ in
   relative-error, complex multiplicative, and `Asymptotics.IsBigO` forms.

## Main declarations

* `Papers.arxiv_2607_09159.aCoeff_mul_I_im`,
  `Papers.arxiv_2607_09159.aCoeff_mul_I_re`,
  `Papers.arxiv_2607_09159.aCoeff_mul_I_re_pos`,
  `Papers.arxiv_2607_09159.aCoeff_mul_I_eq_ofReal`: imaginary-axis reality and positivity of
  `aCoeff t (Complex.I * y)`.
* `Papers.arxiv_2607_09159.exists_multipartitionCount_saddle_approx`,
  `Papers.arxiv_2607_09159.exists_multipartitionCount_saddle_approx_real`: effective saddle-point
  asymptotic formula with error constant `3.48`.
* `Papers.arxiv_2607_09159.existsUnique_saddlePoint_of_pos`,
  `Papers.arxiv_2607_09159.existsUnique_saddlePoint`,
  `Papers.arxiv_2607_09159.saddlePoint`,
  `Papers.arxiv_2607_09159.saddlePoint_pos`,
  `Papers.arxiv_2607_09159.saddlePoint_spec`,
  `Papers.arxiv_2607_09159.saddlePoint_spec_re`,
  `Papers.arxiv_2607_09159.mu_one_div_sq_saddlePoint`,
  `Papers.arxiv_2607_09159.saddlePoint_unique`,
  `Papers.arxiv_2607_09159.saddlePoint_lt_nine_fiftieths`,
  `Papers.arxiv_2607_09159.saddlePoint_le_one_div_thousand_of_le_mul`: unique positive root of
  $y^2 M + t \mu_1(i y) = 0$ and its explicit upper bounds.
* `Papers.arxiv_2607_09159.hasDerivAt_mul_mu_one_div_sq`,
  `Papers.arxiv_2607_09159.deriv_mul_mu_one_div_sq_pos`,
  `Papers.arxiv_2607_09159.not_deriv_mul_mu_one_div_sq_neg_example`: derivative identity and
  positivity of $\frac{d}{dy}\left(\frac{t\,\mathrm{Re}(\mu_1(i y))}{y^2}\right)$.
* `Papers.arxiv_2607_09159.exists_multipartitionCount_saddlePoint_relError`,
  `Papers.arxiv_2607_09159.exists_multipartitionCount_saddlePoint_asymptotic`,
  `Papers.arxiv_2607_09159.multipartitionCount_saddlePoint_isBigO`: uniform $O(y / t)$
  saddle-point asymptotic across all $0 < t < N$.

## Source correspondence

Corresponds to `VERSION-4.tex` (`arXiv:2607.09159`):
* Proposition 3.7 (`\label{theorem-main}`, lines 411–479):
  `exists_multipartitionCount_saddle_approx`, `exists_multipartitionCount_saddle_approx_real`.
* Theorem 1.1(i) (`\label{theorem-1.2}` part (i), lines 142–148, 482–525):
  `existsUnique_saddlePoint_of_pos`, `existsUnique_saddlePoint`, `saddlePoint`,
  `saddlePoint_lt_nine_fiftieths`, `saddlePoint_le_one_div_thousand_of_le_mul`.
* Theorem 1.1(ii) (`\label{theorem-1.2}` part (ii), lines 149–153, 527–536):
  `exists_multipartitionCount_saddlePoint_relError`,
  `exists_multipartitionCount_saddlePoint_asymptotic`,
  `multipartitionCount_saddlePoint_isBigO`.

## Formalization Notes

* In the proof of Theorem 1.1(i) (`VERSION-4.tex`, line 521, `arXiv:2607.09159`), substituting
  $z = i y$ with $(i y)^2 = -y^2$ into $\mu_2(z) = -2 \mu_1(z) + z \mu_1'(z)$ gives
  $\frac{d}{dy}\left(\frac{t \mu_1(i y)}{y^2}\right) = +\frac{t \mu_2(i y)}{y^3} > 0$ rather than
  $-\frac{t \mu_2(i y)}{y^3} < 0$ (formalized in `hasDerivAt_mul_mu_one_div_sq`,
  `deriv_mul_mu_one_div_sq_pos`, and `not_deriv_mul_mu_one_div_sq_neg_example`). Consequently
  $y \mapsto \frac{t \mu_1(i y)}{y^2}$ is strictly increasing from $-\infty$ to $\frac{t}{24}$
  (matching the boundary limits on line 513), and the existence and uniqueness conclusion of
  Theorem 1.1(i) holds without change.
-/

public section

open Filter Set MeasureTheory
open scoped Real Topology Asymptotics

namespace Papers.arxiv_2607_09159

/-! ### 1. Imaginary-axis reality and positivity of `aCoeff` -/

private lemma aCoeff_mul_I_eq_real_inv (t : ℕ) {y : ℝ} (hy : 0 < y) :
    aCoeff t (Complex.I * y) = ((((ModularForm.eta (Complex.I * y)).re ^ t)⁻¹ : ℝ) : ℂ) := by
  rw [aCoeff_def]
  conv_lhs => rw [eta_mul_I_eq_ofReal hy]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv]

/-- Along the positive imaginary axis `y > 0`, `aCoeff t (Complex.I * y)` has zero imaginary
part. -/
theorem aCoeff_mul_I_im (t : ℕ) {y : ℝ} (hy : 0 < y) :
    (aCoeff t (Complex.I * y)).im = 0 := by
  rw [aCoeff_mul_I_eq_real_inv t hy, Complex.ofReal_im]

/-- Real part of `aCoeff t (Complex.I * y)` in terms of `(ModularForm.eta (Complex.I * y)).re` for
`y > 0`. -/
theorem aCoeff_mul_I_re (t : ℕ) {y : ℝ} (hy : 0 < y) :
    (aCoeff t (Complex.I * y)).re = ((ModularForm.eta (Complex.I * y)).re ^ t)⁻¹ := by
  rw [aCoeff_mul_I_eq_real_inv t hy, Complex.ofReal_re]

/-- Along the positive imaginary axis `y > 0`, `aCoeff t (Complex.I * y)` has strictly positive
real part. -/
theorem aCoeff_mul_I_re_pos (t : ℕ) {y : ℝ} (hy : 0 < y) :
    0 < (aCoeff t (Complex.I * y)).re := by
  rw [aCoeff_mul_I_re t hy]
  have hpos := eta_mul_I_re_pos hy
  positivity

/-- Along the positive imaginary axis `y > 0`, `aCoeff t (Complex.I * y)` equals the complex
coercion of its real part. -/
theorem aCoeff_mul_I_eq_ofReal (t : ℕ) {y : ℝ} (hy : 0 < y) :
    aCoeff t (Complex.I * y) = ((aCoeff t (Complex.I * y)).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [aCoeff_mul_I_im t hy]

/-! ### 2. Effective saddle-point approximation -/

private lemma mu_mul_I_eq_ofReal_re {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    mu m (Complex.I * y) = ((mu m (Complex.I * y)).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [im_mu_mul_I hm hy]

private lemma saddle_tail_bound_of_exp_cond {t : ℕ} (ht : 1 ≤ t) {y : ℝ} (hy0 : 0 < y)
    (hy : y ≤ 9 / 50) (hu : 1000 ≤ (t : ℝ) / y)
    (hexp_cond : (0.05 : ℝ) * (t : ℝ) - Real.pi * (t : ℝ) / (120 * y) ≤
      -20 - ((t : ℝ) / y) / 200) :
    let ϑ : ℝ := (t : ℝ) * (mu 2 (Complex.I * y)).re / y
    ϑ * Real.sqrt ϑ / y * ((1.05 : ℝ) ^ t * Real.exp (-Real.pi * (t : ℝ) / (120 * y))) ≤ 0.03 := by
  intro ϑ
  let m2 : ℝ := (mu 2 (Complex.I * y)).re
  let u : ℝ := (t : ℝ) / y
  have hm2_pos : 0 < m2 := re_mu_two_pos hy0
  have hm2_lt : m2 < 1 / 12 := re_mu_two_lt_one_div_twelve_of_le_nine_fiftieths hy0 hy
  have ht_one : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hu_pos : 0 < u := by linarith
  have hϑ_eq : ϑ = u * m2 := by dsimp [ϑ, u, m2]; ring
  have hϑ_pos : 0 < ϑ := by rw [hϑ_eq]; positivity
  have hϑ_lt : ϑ < u / 12 := by
    rw [hϑ_eq]
    nlinarith
  have hsqrt_ϑ : Real.sqrt ϑ ≤ u / 100 := by
    rw [Real.sqrt_le_left (by positivity)]
    have hu_sq : u / 12 ≤ (u / 100) ^ 2 := by nlinarith
    linarith
  have hinv_y : 1 / y ≤ u := by
    dsimp [u]
    exact div_le_div_of_nonneg_right ht_one hy0.le
  have hpref : ϑ * Real.sqrt ϑ / y ≤ u ^ 3 / 1200 := by
    rw [div_eq_mul_one_div]
    calc ϑ * Real.sqrt ϑ * (1 / y)
        ≤ (u / 12) * (u / 100) * u := by
          refine mul_le_mul (mul_le_mul hϑ_lt.le hsqrt_ϑ (Real.sqrt_nonneg _) (by positivity))
            hinv_y (by positivity) (by positivity)
      _ = u ^ 3 / 1200 := by ring
  have h105 : (1.05 : ℝ) ^ t ≤ Real.exp ((0.05 : ℝ) * (t : ℝ)) := by
    have h1 : (1.05 : ℝ) ≤ Real.exp 0.05 := by
      linarith [Real.add_one_le_exp (0.05 : ℝ)]
    calc (1.05 : ℝ) ^ t
        ≤ (Real.exp 0.05) ^ t := pow_le_pow_left₀ (by norm_num) h1 t
      _ = Real.exp ((t : ℝ) * 0.05) := (Real.exp_nat_mul 0.05 t).symm
      _ = Real.exp ((0.05 : ℝ) * (t : ℝ)) := by ring_nf
  have hexp_prod : (1.05 : ℝ) ^ t * Real.exp (-Real.pi * (t : ℝ) / (120 * y)) ≤
      Real.exp (-20) * Real.exp (-(u / 200)) := by
    calc (1.05 : ℝ) ^ t * Real.exp (-Real.pi * (t : ℝ) / (120 * y))
        ≤ Real.exp ((0.05 : ℝ) * (t : ℝ)) * Real.exp (-Real.pi * (t : ℝ) / (120 * y)) :=
          mul_le_mul_of_nonneg_right h105 (Real.exp_pos _).le
      _ = Real.exp ((0.05 : ℝ) * (t : ℝ) - Real.pi * (t : ℝ) / (120 * y)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-20 - u / 200) := Real.exp_le_exp.mpr hexp_cond
      _ = Real.exp (-20) * Real.exp (-(u / 200)) := by
          rw [sub_eq_add_neg, Real.exp_add]
  have hu_exp : (u ^ 3 / 1200) * Real.exp (-(u / 200)) ≤ 40000 := by
    have hp3 := Real.pow_div_factorial_le_exp (x := u / 200) (by positivity) 3
    have h1 : u ^ 3 / 1200 ≤ 40000 * Real.exp (u / 200) := by
      norm_num [Nat.factorial] at hp3
      linarith
    calc (u ^ 3 / 1200) * Real.exp (-(u / 200))
        ≤ (40000 * Real.exp (u / 200)) * Real.exp (-(u / 200)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 40000 * Real.exp (u / 200 + -(u / 200)) := by rw [mul_assoc, ← Real.exp_add]
      _ = 40000 := by simp
  have hexp20 : Real.exp (-20) ≤ 1 / 100000000 := by
    have hs4 := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 4
    have he2 : (19 / 3 : ℝ) ≤ Real.exp 2 := by
      norm_num [Finset.sum_range_succ, Nat.factorial] at hs4
      linarith
    have he20 : (100000000 : ℝ) ≤ Real.exp 20 := by
      have hp10 : (19 / 3 : ℝ) ^ 10 ≤ (Real.exp 2) ^ 10 :=
        pow_le_pow_left₀ (by norm_num) he2 10
      rw [← Real.exp_nat_mul] at hp10
      norm_num at hp10
      linarith
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) he20
  calc ϑ * Real.sqrt ϑ / y * ((1.05 : ℝ) ^ t * Real.exp (-Real.pi * (t : ℝ) / (120 * y)))
      ≤ (u ^ 3 / 1200) * (Real.exp (-20) * Real.exp (-(u / 200))) :=
        mul_le_mul hpref hexp_prod (by positivity) (by positivity)
    _ = Real.exp (-20) * ((u ^ 3 / 1200) * Real.exp (-(u / 200))) := by ring
    _ ≤ (1 / 100000000) * 40000 :=
        mul_le_mul hexp20 hu_exp (by positivity) (by norm_num)
    _ ≤ 0.03 := by norm_num

private lemma exists_multipartitionCount_saddle_approx_of_exp_cond (N : ℕ) {t : ℕ} (ht : 0 < t)
    {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 9 / 50) (hu : 1000 ≤ (t : ℝ) / y)
    (hexp_cond : (0.05 : ℝ) * (t : ℝ) - Real.pi * (t : ℝ) / (120 * y) ≤
      -20 - ((t : ℝ) / y) / 200)
    (hM : ‖(t : ℂ) * mu 1 (Complex.I * y) / (y : ℂ) ^ 2 + (shiftedWeight t N : ℂ)‖ <
      2 / (25 * y)) :
    ∃ θ : ℂ, ‖θ‖ ≤ 1 ∧
      (multipartitionCount t N : ℂ) =
        (((y ^ ((3 : ℝ) / 2) * Real.exp (2 * Real.pi * shiftedWeight t N * y)) : ℝ) : ℂ) *
          aCoeff t (Complex.I * y) /
          ((Real.sqrt ((t : ℝ) * (mu 2 (Complex.I * y)).re) : ℝ) : ℂ) *
          (1 + θ * ((3.48 * y / ((t : ℝ) * (mu 2 (Complex.I * y)).re) : ℝ) : ℂ)) := by
  have ht1 : 1 ≤ t := ht
  have hy_ne : y ≠ 0 := hy0.ne'
  have hy_c_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_ne
  let m2 : ℝ := (mu 2 (Complex.I * y)).re
  have hm2_ge : 1 / 16 ≤ m2 := re_mu_two_ge_one_div_sixteen_of_le_nine_fiftieths hy0 hy
  have hm2_pos : 0 < m2 := by linarith
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  let ϑ : ℝ := (t : ℝ) * m2 / y
  have hϑ_gt : 38 < ϑ := by
    have h1 : (1000 : ℝ) / 16 ≤ ϑ := by
      calc (1000 : ℝ) / 16
          = ((1000 : ℝ)) * (1 / 16) := by ring
        _ ≤ ((t : ℝ) / y) * m2 := mul_le_mul hu hm2_ge (by norm_num) (by positivity)
        _ = ϑ := by dsimp [ϑ]; ring
    linarith
  have hϑ_pos : 0 < ϑ := by linarith
  let ρ : ℝ := -y * ((t : ℝ) * (mu 1 (Complex.I * y)).re / y ^ 2 + shiftedWeight t N)
  have hρ_cast : (ρ : ℂ) =
      -(y : ℂ) * ((t : ℂ) * mu 1 (Complex.I * y) / (y : ℂ) ^ 2 + (shiftedWeight t N : ℂ)) := by
    rw [mu_mul_I_eq_ofReal_re le_rfl hy0]
    dsimp [ρ]
    push_cast
    ring
  have hρ_lt : |ρ| < 2 / 25 := by
    have hn := congrArg norm hρ_cast
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hy0.le] at hn
    rw [hn]
    calc y * ‖(t : ℂ) * mu 1 (Complex.I * y) / (y : ℂ) ^ 2 + (shiftedWeight t N : ℂ)‖
        < y * (2 / (25 * y)) := mul_lt_mul_of_pos_left hM hy0
      _ = 2 / 25 := by field_simp [hy_ne]
  obtain ⟨ξ, θ₀, hξ_abs, hθ₀_cont, hθ₀_bound, htaylor⟩ :=
    exists_eta_ratio_taylor_expansion_continuous_of_le_nine_fiftieths t ht1 hy0 hy
  have hξ_mem : ξ ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hξ_abs
  obtain ⟨θ₁, hθ₁_norm, hgauss⟩ :=
    integral_tyler_gaussian hϑ_gt hρ_lt hξ_mem hθ₀_cont hθ₀_bound
  let g : ℝ → ℂ := fun x ↦
    Complex.exp (-2 * Real.pi * Complex.I * (shiftedWeight t N : ℂ) * (x : ℂ)) *
      (aCoeff t ((x : ℂ) + Complex.I * y) / aCoeff t (Complex.I * y))
  have hcentral_sub :
      (∫ x in (-y / 3 : ℝ)..(y / 3 : ℝ), g x) =
        (y : ℂ) * ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), g (w * y) := by
    have hchg := intervalIntegral.integral_comp_mul_right g hy_ne
      (a := (-1 / 3 : ℝ)) (b := (1 / 3 : ℝ))
    simp only [Complex.real_smul, show (-1 / 3 : ℝ) * y = -y / 3 by ring,
      show (1 / 3 : ℝ) * y = y / 3 by ring] at hchg
    have hmul := congrArg ((y : ℂ) * ·) hchg
    rw [← mul_assoc, show (y : ℂ) * ((y⁻¹ : ℝ) : ℂ) = 1 by push_cast; field_simp [hy_c_ne],
      one_mul] at hmul
    exact hmul.symm
  have hcentral_congr :
      (∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ), g (w * y)) =
        ∫ w in (-1 / 3 : ℝ)..(1 / 3 : ℝ),
          Complex.exp (2 * Real.pi * Complex.I * (ρ : ℂ) * (w : ℂ)) *
            Complex.exp (-Real.pi * (ϑ : ℂ) * (w : ℂ) ^ 2 *
              (1 + 2 * Complex.I * (ξ : ℂ) * (w : ℂ) + θ₀ w * 3 * (w : ℂ) ^ 2)) := by
    refine intervalIntegral.integral_congr fun w hw ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 / 3 : ℝ) ≤ 1 / 3)] at hw
    dsimp only [g]
    have hwy : (((w * y : ℝ) : ℂ)) = (y : ℂ) * (w : ℂ) := by push_cast; ring
    rw [hwy, aCoeff_def, aCoeff_def, htaylor w hw]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hIy2 : (Complex.I * (y : ℂ)) ^ 2 = -(y : ℂ) ^ 2 := by
      rw [mul_pow, Complex.I_sq]; ring
    rw [hIy2, hρ_cast]
    dsimp only [ϑ, m2]
    push_cast
    field_simp [hy_c_ne]
    ring
  have hcentral_eval :
      (∫ x in (-y / 3 : ℝ)..(y / 3 : ℝ), g x) =
        ((y / Real.sqrt ϑ : ℝ) : ℂ) * (1 + θ₁ * ((3.45 : ℂ) / (ϑ : ℂ))) := by
    rw [hcentral_sub, hcentral_congr, hgauss]
    push_cast
    ring
  let I_minor : ℂ :=
    ∫ x in {x : ℝ | y / 3 ≤ |x| ∧ |x| ≤ 1 / 2}, g x
  have hminor_norm : ‖I_minor‖ ≤ (1.05 : ℝ) ^ t * Real.exp (-Real.pi * (t : ℝ) / (120 * y)) := by
    have h1 : ‖I_minor‖ ≤ ∫ x in {x : ℝ | y / 3 ≤ |x| ∧ |x| ≤ 1 / 2}, ‖g x‖ :=
      norm_integral_le_integral_norm _
    have hnorm_g : ∀ x : ℝ,
        ‖g x‖ = ‖((ModularForm.eta ((x : ℂ) + Complex.I * y) ^ t)⁻¹) /
          ((ModularForm.eta (Complex.I * y) ^ t)⁻¹)‖ := fun x ↦ by
      dsimp only [g]
      have hosc : -2 * (Real.pi : ℂ) * Complex.I * (shiftedWeight t N : ℂ) * (x : ℂ) =
          ((-2 * Real.pi * shiftedWeight t N * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [norm_mul, hosc, Complex.norm_exp_ofReal_mul_I, one_mul, aCoeff_def, aCoeff_def]
    simp_rw [hnorm_g] at h1
    exact h1.trans (integral_minorArc_eta_ratio_le_of_le_nine_fiftieths t hy0 hy)
  have htail := saddle_tail_bound_of_exp_cond ht1 hy0 hy hu hexp_cond
  have hminor_scaled :
      ‖((Real.sqrt ϑ / y : ℝ) : ℂ) * I_minor‖ ≤ (0.03 : ℝ) / ϑ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), le_div_iff₀ hϑ_pos]
    calc (Real.sqrt ϑ / y) * ‖I_minor‖ * ϑ
        = ϑ * Real.sqrt ϑ / y * ‖I_minor‖ := by ring
      _ ≤ ϑ * Real.sqrt ϑ / y * ((1.05 : ℝ) ^ t * Real.exp (-Real.pi * (t : ℝ) / (120 * y))) :=
          mul_le_mul_of_nonneg_left hminor_norm (by positivity)
      _ ≤ 0.03 := htail
  let E_tot : ℂ := θ₁ * ((3.45 : ℂ) / (ϑ : ℂ)) + ((Real.sqrt ϑ / y : ℝ) : ℂ) * I_minor
  have hE_norm : ‖E_tot‖ ≤ (3.48 : ℝ) / ϑ := by
    have h1 : ‖θ₁ * ((3.45 : ℂ) / (ϑ : ℂ))‖ ≤ (3.45 : ℝ) / ϑ := by
      have h345 : ((3.45 : ℂ)) = ((3.45 : ℝ) : ℂ) := by norm_num
      rw [h345, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3.45), Complex.norm_real,
        Real.norm_of_nonneg hϑ_pos.le]
      calc ‖θ₁‖ * (3.45 / ϑ) ≤ 1 * (3.45 / ϑ) :=
            mul_le_mul_of_nonneg_right hθ₁_norm (by positivity)
        _ = 3.45 / ϑ := one_mul _
    calc ‖E_tot‖
        ≤ ‖θ₁ * ((3.45 : ℂ) / (ϑ : ℂ))‖ + ‖((Real.sqrt ϑ / y : ℝ) : ℂ) * I_minor‖ :=
          norm_add_le _ _
      _ ≤ (3.45 : ℝ) / ϑ + (0.03 : ℝ) / ϑ := add_le_add h1 hminor_scaled
      _ = (3.48 : ℝ) / ϑ := by ring
  let θ : ℂ := E_tot / (((3.48 : ℝ) / ϑ : ℝ) : ℂ)
  have hθ_norm : ‖θ‖ ≤ 1 := by
    dsimp only [θ]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_le_one (by positivity)]
    exact hE_norm
  refine ⟨θ, hθ_norm, ?_⟩
  have hsplit := multipartitionCount_eq_central_add_minorArc t N hy0 (hy.trans (by norm_num))
  change (multipartitionCount t N : ℂ) = _
  rw [hsplit]
  change Complex.exp (2 * Real.pi * (shiftedWeight t N : ℂ) * y) * aCoeff t (Complex.I * y) *
      (∫ x in (-y / 3 : ℝ)..(y / 3 : ℝ), g x) +
      Complex.exp (2 * Real.pi * (shiftedWeight t N : ℂ) * y) * aCoeff t (Complex.I * y) *
      I_minor = _
  rw [hcentral_eval]
  have hexp_real : Complex.exp (2 * Real.pi * (shiftedWeight t N : ℂ) * y) =
      ((Real.exp (2 * Real.pi * shiftedWeight t N * y) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hy32 : y / Real.sqrt ϑ = y ^ ((3 : ℝ) / 2) / Real.sqrt ((t : ℝ) * m2) := by
    have hsqrt_div : Real.sqrt ϑ = Real.sqrt ((t : ℝ) * m2) / Real.sqrt y :=
      Real.sqrt_div (by positivity) y
    have hrpow : y ^ ((3 : ℝ) / 2) = y * Real.sqrt y := by
      rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hy0, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [hsqrt_div, hrpow]
    have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy0).ne'
    have hsm : Real.sqrt ((t : ℝ) * m2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsy, hsm]
  have h348_eq : (3.48 : ℝ) / ϑ = 3.48 * y / ((t : ℝ) * m2) := by
    dsimp only [ϑ]
    field_simp [hy_ne, ht_pos.ne', hm2_pos.ne']
  have hθ_cancel : θ * ((3.48 * y / ((t : ℝ) * m2) : ℝ) : ℂ) = E_tot := by
    dsimp only [θ]
    rw [← h348_eq]
    have hne : (((3.48 : ℝ) / ϑ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    exact div_mul_cancel₀ E_tot hne
  rw [hexp_real, hθ_cancel]
  dsimp only [E_tot]
  have hsϑ_ne : (Real.sqrt ϑ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hϑ_pos).ne'
  have h1 : ((y / Real.sqrt ϑ : ℝ) : ℂ) * (1 + θ₁ * ((3.45 : ℂ) / (ϑ : ℂ))) + I_minor =
      ((y ^ ((3 : ℝ) / 2) : ℝ) : ℂ) / ((Real.sqrt ((t : ℝ) * m2) : ℝ) : ℂ) *
        (1 + (θ₁ * ((3.45 : ℂ) / (ϑ : ℂ)) + ((Real.sqrt ϑ / y : ℝ) : ℂ) * I_minor)) := by
    rw [← Complex.ofReal_div, ← hy32]
    push_cast
    field_simp [hy_c_ne, hsϑ_ne]
    ring
  calc ((Real.exp (2 * Real.pi * shiftedWeight t N * y) : ℝ) : ℂ) * aCoeff t (Complex.I * y) *
          (((y / Real.sqrt ϑ : ℝ) : ℂ) * (1 + θ₁ * ((3.45 : ℂ) / (ϑ : ℂ)))) +
        ((Real.exp (2 * Real.pi * shiftedWeight t N * y) : ℝ) : ℂ) * aCoeff t (Complex.I * y) *
          I_minor
      = ((Real.exp (2 * Real.pi * shiftedWeight t N * y) : ℝ) : ℂ) * aCoeff t (Complex.I * y) *
          (((y / Real.sqrt ϑ : ℝ) : ℂ) * (1 + θ₁ * ((3.45 : ℂ) / (ϑ : ℂ))) + I_minor) := by
        ring
    _ = ((Real.exp (2 * Real.pi * shiftedWeight t N * y) : ℝ) : ℂ) * aCoeff t (Complex.I * y) *
          (((y ^ ((3 : ℝ) / 2) : ℝ) : ℂ) / ((Real.sqrt ((t : ℝ) * m2) : ℝ) : ℂ) *
            (1 + (θ₁ * ((3.45 : ℂ) / (ϑ : ℂ)) + ((Real.sqrt ϑ / y : ℝ) : ℂ) * I_minor))) := by
        rw [h1]
    _ = (((y ^ ((3 : ℝ) / 2) * Real.exp (2 * Real.pi * shiftedWeight t N * y)) : ℝ) : ℂ) *
          aCoeff t (Complex.I * y) /
          ((Real.sqrt ((t : ℝ) * (mu 2 (Complex.I * y)).re) : ℝ) : ℂ) *
          (1 + (θ₁ * ((3.45 : ℂ) / (ϑ : ℂ)) + ((Real.sqrt ϑ / y : ℝ) : ℂ) * I_minor)) := by
        rw [Complex.ofReal_mul (y ^ ((3 : ℝ) / 2))]
        dsimp only [m2]
        ring

/-- Effective complex saddle-point asymptotic approximation for `multipartitionCount t N`:
for `t > 0`, `0 < y ≤ 1 / 1000`, and `‖t * μ₁(i y) / y^2 + M‖ < 2 / (25 * y)` where
`M = shiftedWeight t N`, there exists `θ : ℂ` with `‖θ‖ ≤ 1` giving the asymptotic formula with
explicit error constant `3.48`. -/
theorem exists_multipartitionCount_saddle_approx (N : ℕ) {t : ℕ} (ht : 0 < t)
    {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 1 / 1000)
    (hM : ‖(t : ℂ) * mu 1 (Complex.I * y) / (y : ℂ) ^ 2 + (shiftedWeight t N : ℂ)‖ <
      2 / (25 * y)) :
    ∃ θ : ℂ, ‖θ‖ ≤ 1 ∧
      (multipartitionCount t N : ℂ) =
        (((y ^ ((3 : ℝ) / 2) * Real.exp (2 * Real.pi * shiftedWeight t N * y)) : ℝ) : ℂ) *
          aCoeff t (Complex.I * y) /
          ((Real.sqrt ((t : ℝ) * (mu 2 (Complex.I * y)).re) : ℝ) : ℂ) *
          (1 + θ * ((3.48 * y / ((t : ℝ) * (mu 2 (Complex.I * y)).re) : ℝ) : ℂ)) := by
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hu : 1000 ≤ (t : ℝ) / y := by
    rw [le_div_iff₀ hy0]
    nlinarith
  have hexp_cond : (0.05 : ℝ) * (t : ℝ) - Real.pi * (t : ℝ) / (120 * y) ≤
      -20 - ((t : ℝ) / y) / 200 := by
    have h1 : (t : ℝ) ≤ ((t : ℝ) / y) / 1000 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      nlinarith
    have h2 : (0.026 : ℝ) * ((t : ℝ) / y) ≤ Real.pi * (t : ℝ) / (120 * y) := by
      rw [show Real.pi * (t : ℝ) / (120 * y) = (Real.pi / 120) * ((t : ℝ) / y) by ring]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith [Real.pi_gt_d2]
    linarith
  exact exists_multipartitionCount_saddle_approx_of_exp_cond N ht hy0
    (hy.trans (by norm_num)) hu hexp_cond hM

/-- Real-valued effective saddle-point asymptotic approximation for `multipartitionCount t N`
when `t > 0`, `0 < y ≤ 1 / 1000`, and `‖t * μ₁(i y) / y^2 + M‖ < 2 / (25 * y)`. -/
theorem exists_multipartitionCount_saddle_approx_real (N : ℕ) {t : ℕ} (ht : 0 < t)
    {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 1 / 1000)
    (hM : ‖(t : ℂ) * mu 1 (Complex.I * y) / (y : ℂ) ^ 2 + (shiftedWeight t N : ℂ)‖ <
      2 / (25 * y)) :
    ∃ θ : ℝ, |θ| ≤ 1 ∧
      (multipartitionCount t N : ℝ) =
        y ^ ((3 : ℝ) / 2) * Real.exp (2 * Real.pi * shiftedWeight t N * y) *
          (aCoeff t (Complex.I * y)).re /
          Real.sqrt ((t : ℝ) * (mu 2 (Complex.I * y)).re) *
          (1 + θ * (3.48 * y / ((t : ℝ) * (mu 2 (Complex.I * y)).re))) := by
  obtain ⟨θ_c, hθ_c, heq⟩ := exists_multipartitionCount_saddle_approx N ht hy0 hy hM
  refine ⟨θ_c.re, (Complex.abs_re_le_norm θ_c).trans hθ_c, ?_⟩
  let A : ℝ := y ^ ((3 : ℝ) / 2) * Real.exp (2 * Real.pi * shiftedWeight t N * y) *
    (aCoeff t (Complex.I * y)).re / Real.sqrt ((t : ℝ) * (mu 2 (Complex.I * y)).re)
  let B : ℝ := 3.48 * y / ((t : ℝ) * (mu 2 (Complex.I * y)).re)
  have hcast :
      (((y ^ ((3 : ℝ) / 2) * Real.exp (2 * Real.pi * shiftedWeight t N * y)) : ℝ) : ℂ) *
        aCoeff t (Complex.I * y) /
        ((Real.sqrt ((t : ℝ) * (mu 2 (Complex.I * y)).re) : ℝ) : ℂ) *
        (1 + θ_c * ((3.48 * y / ((t : ℝ) * (mu 2 (Complex.I * y)).re) : ℝ) : ℂ)) =
      (A : ℂ) * (1 + θ_c * (B : ℂ)) := by
    rw [aCoeff_mul_I_eq_ofReal t hy0]
    dsimp only [A, B]
    push_cast
    rfl
  rw [hcast] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.natCast_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.one_re, mul_zero, zero_mul, sub_zero] at hre
  dsimp only [A, B] at hre
  exact hre

/-! ### 3. Saddle-point existence, uniqueness, localization, and derivative sign -/

private lemma saddle_eq_iff_mu_one_div_sq {t N : ℕ} (ht : 0 < t) {y : ℝ} (hy : 0 < y) :
    (y : ℂ) ^ 2 * (shiftedWeight t N : ℂ) + (t : ℂ) * mu 1 (Complex.I * y) = 0 ↔
      (mu 1 (Complex.I * y)).re / y ^ 2 = 1 / 24 - (N : ℝ) / (t : ℝ) := by
  have hy_ne : y ≠ 0 := hy.ne'
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  conv_lhs => rw [mu_mul_I_eq_ofReal_re le_rfl hy]
  have hcast :
      (y : ℂ) ^ 2 * (shiftedWeight t N : ℂ) +
          (t : ℂ) * ((mu 1 (Complex.I * y)).re : ℂ) =
        ((y ^ 2 * shiftedWeight t N + (t : ℝ) * (mu 1 (Complex.I * y)).re : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.ofReal_eq_zero, shiftedWeight_def]
  constructor <;> intro h
  · field_simp [hy_ne, ht_ne] at h ⊢
    linarith
  · field_simp [hy_ne, ht_ne] at h ⊢
    linarith

/-- Existence and uniqueness of the positive real saddle point solving
`y ^ 2 * M + t * μ₁(i y) = 0` for all positive integers `t > 0` and `N > 0`. -/
theorem existsUnique_saddlePoint_of_pos {t N : ℕ} (ht : 0 < t) (hN : 0 < N) :
    ∃! y : ℝ, 0 < y ∧
      (y : ℂ) ^ 2 * (shiftedWeight t N : ℂ) + (t : ℂ) * mu 1 (Complex.I * y) = 0 := by
  let g : ℝ → ℝ := fun y ↦ (mu 1 (Complex.I * (y : ℂ))).re / y ^ 2
  let target : ℝ := 1 / 24 - (N : ℝ) / (t : ℝ)
  have htarget_lt : target < 1 / 24 := by
    dsimp [target]
    have hpos : 0 < (N : ℝ) / (t : ℝ) := by positivity
    linarith
  obtain ⟨a, ha_pos, ha_lt⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem self_mem_nhdsWithin
      (tendsto_mu_one_div_sq_nhdsGT_zero.eventually_lt_atBot target))
  obtain ⟨b, hb_ge, hb_gt⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (eventually_ge_atTop (max a 1))
      (tendsto_mu_one_div_sq_atTop.eventually (Ioi_mem_nhds htarget_lt)))
  have hab : a ≤ b := (le_max_left a 1).trans hb_ge
  have hg_cont : ContinuousOn g (Icc a b) := fun u hu ↦ by
    have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
    exact (hasDerivAt_mu_one_div_sq hu_pos).continuousAt.continuousWithinAt
  obtain ⟨y, hy_mem, hy_eq⟩ :=
    intermediate_value_Icc hab hg_cont ⟨ha_lt.le, hb_gt.le⟩
  have hy_pos : 0 < y := lt_of_lt_of_le ha_pos hy_mem.1
  refine ⟨y, ⟨hy_pos, (saddle_eq_iff_mu_one_div_sq ht hy_pos).mpr hy_eq⟩, ?_⟩
  rintro y' ⟨hy'_pos, hy'_eq⟩
  have hy'_g : g y' = target := (saddle_eq_iff_mu_one_div_sq ht hy'_pos).mp hy'_eq
  exact strictMonoOn_mu_one_div_sq.injOn hy'_pos hy_pos (hy'_g.trans hy_eq.symm)

/-- Existence and uniqueness of the positive real saddle point solving
`y ^ 2 * M + t * μ₁(i y) = 0` for positive integers `0 < t < N`. -/
theorem existsUnique_saddlePoint {t N : ℕ} (ht : 0 < t) (htN : t < N) :
    ∃! y : ℝ, 0 < y ∧
      (y : ℂ) ^ 2 * (shiftedWeight t N : ℂ) + (t : ℂ) * mu 1 (Complex.I * y) = 0 :=
  existsUnique_saddlePoint_of_pos ht (ht.trans htN)

/-- The canonical positive real saddle point solving `y ^ 2 * shiftedWeight t N + t * μ₁(i y) = 0`
when `0 < t` and `0 < N` (and `0` outside that domain). -/
noncomputable def saddlePoint (t N : ℕ) : ℝ :=
  if h : 0 < t ∧ 0 < N then (existsUnique_saddlePoint_of_pos h.1 h.2).choose else 0

/-- Definitional unfolding of `saddlePoint`. -/
theorem saddlePoint_def (t N : ℕ) :
    saddlePoint t N =
      if h : 0 < t ∧ 0 < N then (existsUnique_saddlePoint_of_pos h.1 h.2).choose else 0 := by
  rfl

/-- Positivity of `saddlePoint t N` when `0 < t` and `0 < N`. -/
theorem saddlePoint_pos {t N : ℕ} (ht : 0 < t) (hN : 0 < N) :
    0 < saddlePoint t N := by
  rw [saddlePoint_def]
  split_ifs with h
  · exact (existsUnique_saddlePoint_of_pos h.1 h.2).choose_spec.1.1
  · exact False.elim (h ⟨ht, hN⟩)

/-- Complex saddle-point equation satisfied by `saddlePoint t N` for `0 < t` and `0 < N`. -/
theorem saddlePoint_spec {t N : ℕ} (ht : 0 < t) (hN : 0 < N) :
    (saddlePoint t N : ℂ) ^ 2 * (shiftedWeight t N : ℂ) +
      (t : ℂ) * mu 1 (Complex.I * saddlePoint t N) = 0 := by
  rw [saddlePoint_def]
  split_ifs with h
  · exact (existsUnique_saddlePoint_of_pos h.1 h.2).choose_spec.1.2
  · exact False.elim (h ⟨ht, hN⟩)

/-- Real-part form of the saddle-point equation satisfied by `saddlePoint t N` for `0 < t` and
`0 < N`. -/
theorem saddlePoint_spec_re {t N : ℕ} (ht : 0 < t) (hN : 0 < N) :
    (saddlePoint t N) ^ 2 * shiftedWeight t N +
      (t : ℝ) * (mu 1 (Complex.I * saddlePoint t N)).re = 0 := by
  have hre := congrArg Complex.re (saddlePoint_spec ht hN)
  rw [mu_mul_I_eq_ofReal_re le_rfl (saddlePoint_pos ht hN)] at hre
  have hcast :
      ((saddlePoint t N : ℂ) ^ 2 * (shiftedWeight t N : ℂ) +
          (t : ℂ) * ((mu 1 (Complex.I * saddlePoint t N)).re : ℂ)).re =
        (saddlePoint t N) ^ 2 * shiftedWeight t N +
          (t : ℝ) * (mu 1 (Complex.I * saddlePoint t N)).re := by
    have hc :
        (saddlePoint t N : ℂ) ^ 2 * (shiftedWeight t N : ℂ) +
            (t : ℂ) * ((mu 1 (Complex.I * saddlePoint t N)).re : ℂ) =
          (((saddlePoint t N) ^ 2 * shiftedWeight t N +
            (t : ℝ) * (mu 1 (Complex.I * saddlePoint t N)).re : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.ofReal_re]
  simpa [hcast] using hre

/-- Normalized saddle-point equation `Re(μ₁(i y)) / y^2 = 1 / 24 - N / t` at
`y = saddlePoint t N` for `0 < t` and `0 < N`. -/
theorem mu_one_div_sq_saddlePoint {t N : ℕ} (ht : 0 < t) (hN : 0 < N) :
    (mu 1 (Complex.I * saddlePoint t N)).re / (saddlePoint t N) ^ 2 =
      1 / 24 - (N : ℝ) / (t : ℝ) :=
  (saddle_eq_iff_mu_one_div_sq ht (saddlePoint_pos ht hN)).mp (saddlePoint_spec ht hN)

/-- Uniqueness characterization of `saddlePoint t N` among positive real solutions to
`y ^ 2 * shiftedWeight t N + t * μ₁(i y) = 0`. -/
theorem saddlePoint_unique {t N : ℕ} (ht : 0 < t) (hN : 0 < N) {y : ℝ} (hy : 0 < y)
    (heq : (y : ℂ) ^ 2 * (shiftedWeight t N : ℂ) + (t : ℂ) * mu 1 (Complex.I * y) = 0) :
    y = saddlePoint t N := by
  have hex := existsUnique_saddlePoint_of_pos ht hN
  exact hex.unique ⟨hy, heq⟩ ⟨saddlePoint_pos ht hN, saddlePoint_spec ht hN⟩

private lemma re_mu_one_ge_linear {y : ℝ} (hy : 0 < y) :
    -1 / 24 + y / (4 * Real.pi) ≤ (mu 1 (Complex.I * y)).re := by
  have hy_c : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmod := mu_modularInversion 1 (z := Complex.I * y) (by simp [hy])
  simp only [Nat.one_ne_zero, ↓reduceIte, tylerP_one, one_mul, pow_one, Nat.factorial_one,
    Nat.cast_one, Nat.sub_self, pow_zero, Nat.factorial_zero] at hmod
  have hterm : ∀ n : ℕ,
      (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / (Complex.I * y)) =
      (((ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
        Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) : ℝ) : ℂ) := fun n ↦ by
    have harg : -2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) / (Complex.I * (y : ℂ)) =
        ((-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y : ℝ) : ℂ) := by
      push_cast; field_simp [hI, hy_c]
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hlin : (Complex.I * (y : ℂ) / (4 * (Real.pi : ℂ) * Complex.I)) * 1 =
      ((y / (4 * Real.pi) : ℝ) : ℂ) := by
    push_cast; field_simp [hI, hpi]
  simp_rw [hterm, ← Complex.ofReal_tsum, hlin] at hmod
  have hmod' : mu 1 (Complex.I * y) =
      (((∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
          Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y)) - 1 / 24 +
        y / (4 * Real.pi) : ℝ) : ℂ) := by
    rw [hmod]
    push_cast
    ring
  have hre := congrArg Complex.re hmod'
  rw [Complex.ofReal_re] at hre
  rw [hre]
  have htsum_nn : 0 ≤ ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
      Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) :=
    tsum_nonneg fun _ ↦ by positivity
  linarith

/-- For all integers `0 < t < N`, the saddle point satisfies `saddlePoint t N < 9 / 50`. -/
theorem saddlePoint_lt_nine_fiftieths {t N : ℕ} (ht : 0 < t) (htN : t < N) :
    saddlePoint t N < 9 / 50 := by
  have hN : 0 < N := ht.trans htN
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hNt : 1 < (N : ℝ) / (t : ℝ) := (one_lt_div ht_pos).mpr (by exact_mod_cast htN)
  let y0 : ℝ := 9 / 50
  have hy0_pos : 0 < y0 := by norm_num [y0]
  have hmu_y0 := re_mu_one_ge_linear hy0_pos
  have hypi : (1 / 70 : ℝ) < y0 / (4 * Real.pi) := by
    dsimp [y0]
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith [Real.pi_lt_d2]
  have hval_y0 : -23 / 24 < (mu 1 (Complex.I * y0)).re / y0 ^ 2 := by
    have hnum : -23 / 840 < (mu 1 (Complex.I * y0)).re := by linarith
    rw [lt_div_iff₀ (by positivity : 0 < y0 ^ 2)]
    dsimp [y0] at hnum ⊢
    linarith
  have hval_sp : (mu 1 (Complex.I * saddlePoint t N)).re / (saddlePoint t N) ^ 2 < -23 / 24 := by
    rw [mu_one_div_sq_saddlePoint ht hN]
    linarith
  by_contra hge
  push Not at hge
  have hmono := strictMonoOn_mu_one_div_sq.monotoneOn hy0_pos (saddlePoint_pos ht hN) hge
  linarith

/-- When `0 < t` and `50000 * t ≤ N`, the saddle point satisfies `saddlePoint t N ≤ 1 / 1000`. -/
theorem saddlePoint_le_one_div_thousand_of_le_mul {t N : ℕ} (ht : 0 < t) (hN : 50000 * t ≤ N) :
    saddlePoint t N ≤ 1 / 1000 := by
  have hN_pos : 0 < N := by omega
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hNt : (50000 : ℝ) ≤ (N : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ ht_pos]
    exact_mod_cast hN
  let y1 : ℝ := 1 / 1000
  have hy1_pos : 0 < y1 := by norm_num [y1]
  have hmu_y1 := re_mu_one_ge_linear hy1_pos
  have hval_y1 : -(1000000 / 24 : ℝ) < (mu 1 (Complex.I * y1)).re / y1 ^ 2 := by
    have hypi : 0 < y1 / (4 * Real.pi) := by positivity
    have hnum : -1 / 24 < (mu 1 (Complex.I * y1)).re := by linarith
    rw [lt_div_iff₀ (by positivity : 0 < y1 ^ 2)]
    dsimp [y1] at hnum ⊢
    linarith
  have hval_sp :
      (mu 1 (Complex.I * saddlePoint t N)).re / (saddlePoint t N) ^ 2 ≤ 1 / 24 - 50000 := by
    rw [mu_one_div_sq_saddlePoint ht hN_pos]
    linarith
  by_contra hgt
  push Not at hgt
  have hlt := strictMonoOn_mu_one_div_sq hy1_pos (saddlePoint_pos ht hN_pos) hgt
  linarith

/-- Derivative of `u ↦ t * Re(μ₁(i u)) / u^2` on `(0, ∞)`:
`(d/du)(t * Re(μ₁(i u)) / u^2) = + t * Re(μ₂(i y)) / y^3`. -/
theorem hasDerivAt_mul_mu_one_div_sq (t : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun u : ℝ ↦ (t : ℝ) * (mu 1 (Complex.I * (u : ℂ))).re / u ^ 2)
      ((t : ℝ) * (mu 2 (Complex.I * (y : ℂ))).re / y ^ 3) y := by
  have hd := (hasDerivAt_mu_one_div_sq hy).const_mul (t : ℝ)
  simpa only [mul_div_assoc] using hd

/-- Strict positivity of the derivative of `u ↦ t * Re(μ₁(i u)) / u^2` for `t > 0` and `y > 0`. -/
theorem deriv_mul_mu_one_div_sq_pos {t : ℕ} (ht : 0 < t) {y : ℝ} (hy : 0 < y) :
    0 < deriv (fun u : ℝ ↦ (t : ℝ) * (mu 1 (Complex.I * (u : ℂ))).re / u ^ 2) y := by
  rw [(hasDerivAt_mul_mu_one_div_sq t hy).deriv]
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hm2 := re_mu_two_pos hy
  positivity

/-- Concrete witness at `t = 1` and `y = 1` showing that the derivative of
`u ↦ t * Re(μ₁(i u)) / u^2` is not negative. -/
theorem not_deriv_mul_mu_one_div_sq_neg_example :
    ¬ (deriv (fun u : ℝ ↦ ((1 : ℕ) : ℝ) * (mu 1 (Complex.I * (u : ℂ))).re / u ^ 2) 1 < 0) :=
  not_lt.mpr (deriv_mul_mu_one_div_sq_pos Nat.one_pos zero_lt_one).le

/-! ### 4. Unconditional implicit saddle-point asymptotic across `0 < t < N` -/

private noncomputable def saddleMainReal (t N : ℕ) : ℝ :=
  (saddlePoint t N) ^ ((3 : ℝ) / 2) *
    Real.exp (2 * Real.pi * shiftedWeight t N * saddlePoint t N) *
    (aCoeff t (Complex.I * saddlePoint t N)).re /
    Real.sqrt ((t : ℝ) * (mu 2 (Complex.I * saddlePoint t N)).re)

private lemma saddleMainReal_pos {t N : ℕ} (ht : 0 < t) (hN : 0 < N) :
    0 < saddleMainReal t N := by
  dsimp [saddleMainReal]
  have hy : 0 < saddlePoint t N := saddlePoint_pos ht hN
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have ha : 0 < (aCoeff t (Complex.I * saddlePoint t N)).re := aCoeff_mul_I_re_pos t hy
  have hm2 : 0 < (mu 2 (Complex.I * saddlePoint t N)).re := re_mu_two_pos hy
  positivity

private lemma saddlePoint_lhs_zero {t N : ℕ} (ht : 0 < t) (hN : 0 < N) :
    ‖(t : ℂ) * mu 1 (Complex.I * saddlePoint t N) / (saddlePoint t N : ℂ) ^ 2 +
        (shiftedWeight t N : ℂ)‖ <
      2 / (25 * saddlePoint t N) := by
  have hy : 0 < saddlePoint t N := saddlePoint_pos ht hN
  have hy_c_ne : (saddlePoint t N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hspec := saddlePoint_spec ht hN
  have hzero : (t : ℂ) * mu 1 (Complex.I * saddlePoint t N) / (saddlePoint t N : ℂ) ^ 2 +
      (shiftedWeight t N : ℂ) = 0 := by
    field_simp [hy_c_ne]
    linear_combination hspec
  rw [hzero, norm_zero]
  positivity

private lemma relError_le_fifty_six_of_exp_cond {t N : ℕ} (ht : 0 < t) (htN : t < N)
    (hu : 1000 ≤ (t : ℝ) / saddlePoint t N)
    (hexp_cond : (0.05 : ℝ) * (t : ℝ) - Real.pi * (t : ℝ) / (120 * saddlePoint t N) ≤
      -20 - ((t : ℝ) / saddlePoint t N) / 200) :
    |(multipartitionCount t N : ℝ) / saddleMainReal t N - 1| ≤
      56 * (saddlePoint t N / (t : ℝ)) := by
  have hN : 0 < N := ht.trans htN
  let y : ℝ := saddlePoint t N
  have hy0 : 0 < y := saddlePoint_pos ht hN
  have hy9 : y ≤ 9 / 50 := (saddlePoint_lt_nine_fiftieths ht htN).le
  obtain ⟨θ_c, hθ_c, heq⟩ :=
    exists_multipartitionCount_saddle_approx_of_exp_cond N ht hy0 hy9 hu hexp_cond
      (saddlePoint_lhs_zero ht hN)
  let B : ℝ := 3.48 * y / ((t : ℝ) * (mu 2 (Complex.I * y)).re)
  have hcast :
      (((y ^ ((3 : ℝ) / 2) * Real.exp (2 * Real.pi * shiftedWeight t N * y)) : ℝ) : ℂ) *
        aCoeff t (Complex.I * y) /
        ((Real.sqrt ((t : ℝ) * (mu 2 (Complex.I * y)).re) : ℝ) : ℂ) *
        (1 + θ_c * ((3.48 * y / ((t : ℝ) * (mu 2 (Complex.I * y)).re) : ℝ) : ℂ)) =
      (saddleMainReal t N : ℂ) * (1 + θ_c * (B : ℂ)) := by
    rw [aCoeff_mul_I_eq_ofReal t hy0]
    dsimp only [saddleMainReal, y, B]
    push_cast
    rfl
  rw [hcast] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.natCast_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.one_re, mul_zero, zero_mul, sub_zero] at hre
  have hmain_ne : saddleMainReal t N ≠ 0 := (saddleMainReal_pos ht hN).ne'
  have hrel : (multipartitionCount t N : ℝ) / saddleMainReal t N - 1 = θ_c.re * B := by
    rw [hre, mul_div_cancel_left₀ _ hmain_ne]
    ring
  have hm2_ge : 1 / 16 ≤ (mu 2 (Complex.I * y)).re :=
    re_mu_two_ge_one_div_sixteen_of_le_nine_fiftieths hy0 hy9
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    have : 0 < (mu 2 (Complex.I * y)).re := by linarith
    positivity
  have hB_le : B ≤ 56 * (y / (t : ℝ)) := by
    dsimp [B]
    calc 3.48 * y / ((t : ℝ) * (mu 2 (Complex.I * y)).re)
        ≤ 3.48 * y / ((t : ℝ) * (1 / 16)) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          exact mul_le_mul_of_nonneg_left hm2_ge ht_pos.le
      _ = 55.68 * (y / (t : ℝ)) := by ring
      _ ≤ 56 * (y / (t : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [hrel, abs_mul, abs_of_nonneg hB_nonneg]
  calc |θ_c.re| * B
      ≤ 1 * (56 * (y / (t : ℝ))) :=
        mul_le_mul ((Complex.abs_re_le_norm θ_c).trans hθ_c) hB_le hB_nonneg zero_le_one
    _ = 56 * (y / (t : ℝ)) := one_mul _

/-- Uniform relative-error saddle-point asymptotic for `multipartitionCount t N` across all
integers `0 < t < N`. -/
theorem exists_multipartitionCount_saddlePoint_relError :
    ∃ C > (0 : ℝ), ∀ {t N : ℕ}, 0 < t → t < N →
      |(multipartitionCount t N : ℝ) /
          ((saddlePoint t N) ^ ((3 : ℝ) / 2) *
            Real.exp (2 * Real.pi * shiftedWeight t N * saddlePoint t N) *
            (aCoeff t (Complex.I * saddlePoint t N)).re /
            Real.sqrt ((t : ℝ) * (mu 2 (Complex.I * saddlePoint t N)).re)) - 1| ≤
        C * (saddlePoint t N / (t : ℝ)) := by
  let T : Set (ℕ × ℕ) := Set.Ico 1 1000 ×ˢ Set.Ico 1 50000000
  have hT_fin : T.Finite := (Set.finite_Ico 1 1000).prod (Set.finite_Ico 1 50000000)
  let ratio : ℕ × ℕ → ℝ := fun p ↦
    |(multipartitionCount p.1 p.2 : ℝ) / saddleMainReal p.1 p.2 - 1| /
      (saddlePoint p.1 p.2 / (p.1 : ℝ))
  obtain ⟨B, hB⟩ := (hT_fin.image ratio).bddAbove
  let C : ℝ := max 56 B
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left 56 B)
  refine ⟨C, hC_pos, ?_⟩
  intro t N ht htN
  change |(multipartitionCount t N : ℝ) / saddleMainReal t N - 1| ≤ C * (saddlePoint t N / (t : ℝ))
  have hN : 0 < N := ht.trans htN
  have hy0 : 0 < saddlePoint t N := saddlePoint_pos ht hN
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  by_cases hy_small : saddlePoint t N ≤ 1 / 1000
  · have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hu : 1000 ≤ (t : ℝ) / saddlePoint t N := by
      rw [le_div_iff₀ hy0]; nlinarith
    have hexp_cond : (0.05 : ℝ) * (t : ℝ) - Real.pi * (t : ℝ) / (120 * saddlePoint t N) ≤
        -20 - ((t : ℝ) / saddlePoint t N) / 200 := by
      have h1 : (t : ℝ) ≤ ((t : ℝ) / saddlePoint t N) / 1000 := by
        rw [div_div, le_div_iff₀ (by positivity)]; nlinarith
      have h2 : (0.026 : ℝ) * ((t : ℝ) / saddlePoint t N) ≤
          Real.pi * (t : ℝ) / (120 * saddlePoint t N) := by
        rw [show Real.pi * (t : ℝ) / (120 * saddlePoint t N) =
          (Real.pi / 120) * ((t : ℝ) / saddlePoint t N) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_d2]) (by positivity)
      linarith
    exact (relError_le_fifty_six_of_exp_cond ht htN hu hexp_cond).trans
      (mul_le_mul_of_nonneg_right (le_max_left 56 B) (by positivity))
  · push Not at hy_small
    by_cases ht_large : 1000 ≤ t
    · have hy9 : saddlePoint t N ≤ 9 / 50 := (saddlePoint_lt_nine_fiftieths ht htN).le
      have ht1000 : (1000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_large
      have hu5000 : 5000 ≤ (t : ℝ) / saddlePoint t N := by
        rw [le_div_iff₀ hy0]; nlinarith
      have hexp_cond : (0.05 : ℝ) * (t : ℝ) - Real.pi * (t : ℝ) / (120 * saddlePoint t N) ≤
          -20 - ((t : ℝ) / saddlePoint t N) / 200 := by
        have h1 : (t : ℝ) ≤ (9 / 50 : ℝ) * ((t : ℝ) / saddlePoint t N) := by
          rw [mul_div_assoc', le_div_iff₀ hy0]; nlinarith
        have h2 : (0.026 : ℝ) * ((t : ℝ) / saddlePoint t N) ≤
            Real.pi * (t : ℝ) / (120 * saddlePoint t N) := by
          rw [show Real.pi * (t : ℝ) / (120 * saddlePoint t N) =
            (Real.pi / 120) * ((t : ℝ) / saddlePoint t N) by ring]
          exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_d2]) (by positivity)
        linarith
      exact (relError_le_fifty_six_of_exp_cond ht htN (by linarith) hexp_cond).trans
        (mul_le_mul_of_nonneg_right (le_max_left 56 B) (by positivity))
    · push Not at ht_large
      have hN_lt : N < 50000000 := by
        have hN_mul : N < 50000 * t := by
          by_contra hge
          push Not at hge
          linarith [saddlePoint_le_one_div_thousand_of_le_mul ht hge]
        omega
      have hmem : (t, N) ∈ T := ⟨⟨ht, ht_large⟩, ⟨hN, hN_lt⟩⟩
      have hsup : ratio (t, N) ≤ C :=
        (hB (Set.mem_image_of_mem ratio hmem)).trans (le_max_right 56 B)
      dsimp only [ratio] at hsup
      rwa [div_le_iff₀ (div_pos hy0 ht_pos)] at hsup

/-- Complex multiplicative `(1 + E)` form of the saddle-point asymptotic for
`multipartitionCount t N` uniformly over all `0 < t < N`. -/
theorem exists_multipartitionCount_saddlePoint_asymptotic :
    ∃ C > (0 : ℝ), ∀ {t N : ℕ}, 0 < t → t < N →
      ∃ E : ℂ, ‖E‖ ≤ C * (saddlePoint t N / (t : ℝ)) ∧
        (multipartitionCount t N : ℂ) =
          ((((saddlePoint t N) ^ ((3 : ℝ) / 2) *
            Real.exp (2 * Real.pi * shiftedWeight t N * saddlePoint t N)) : ℝ) : ℂ) *
            aCoeff t (Complex.I * saddlePoint t N) /
            ((Real.sqrt ((t : ℝ) * (mu 2 (Complex.I * saddlePoint t N)).re) : ℝ) : ℂ) *
            (1 + E) := by
  obtain ⟨C, hC_pos, hrel⟩ := exists_multipartitionCount_saddlePoint_relError
  refine ⟨C, hC_pos, ?_⟩
  intro t N ht htN
  have hN : 0 < N := ht.trans htN
  have hy0 : 0 < saddlePoint t N := saddlePoint_pos ht hN
  let e : ℝ := (multipartitionCount t N : ℝ) / saddleMainReal t N - 1
  have he_abs : |e| ≤ C * (saddlePoint t N / (t : ℝ)) := hrel ht htN
  refine ⟨(e : ℂ), ?_, ?_⟩
  · simpa [Complex.norm_real] using he_abs
  · have hmain_ne : saddleMainReal t N ≠ 0 := (saddleMainReal_pos ht hN).ne'
    have hreal_eq : (multipartitionCount t N : ℝ) = saddleMainReal t N * (1 + e) := by
      dsimp [e]
      field_simp [hmain_ne]
      ring
    have hcast :
        ((((saddlePoint t N) ^ ((3 : ℝ) / 2) *
          Real.exp (2 * Real.pi * shiftedWeight t N * saddlePoint t N)) : ℝ) : ℂ) *
          aCoeff t (Complex.I * saddlePoint t N) /
          ((Real.sqrt ((t : ℝ) * (mu 2 (Complex.I * saddlePoint t N)).re) : ℝ) : ℂ) *
          (1 + (e : ℂ)) =
        ((saddleMainReal t N * (1 + e) : ℝ) : ℂ) := by
      rw [aCoeff_mul_I_eq_ofReal t hy0]
      dsimp only [saddleMainReal]
      push_cast
      ring
    rw [hcast, ← hreal_eq, Complex.ofReal_natCast]

/-- `Asymptotics.IsBigO` formulation of the implicit saddle-point asymptotic over
`Filter.principal {p : ℕ × ℕ | 0 < p.1 ∧ p.1 < p.2}`. -/
theorem multipartitionCount_saddlePoint_isBigO :
    (fun p : ℕ × ℕ ↦
      (multipartitionCount p.1 p.2 : ℝ) /
        ((saddlePoint p.1 p.2) ^ ((3 : ℝ) / 2) *
          Real.exp (2 * Real.pi * shiftedWeight p.1 p.2 * saddlePoint p.1 p.2) *
          (aCoeff p.1 (Complex.I * saddlePoint p.1 p.2)).re /
          Real.sqrt ((p.1 : ℝ) * (mu 2 (Complex.I * saddlePoint p.1 p.2)).re)) - 1)
      =O[Filter.principal {p : ℕ × ℕ | 0 < p.1 ∧ p.1 < p.2}]
    (fun p : ℕ × ℕ ↦ saddlePoint p.1 p.2 / (p.1 : ℝ)) := by
  obtain ⟨C, _, hrel⟩ := exists_multipartitionCount_saddlePoint_relError
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_principal.mpr fun p hp ↦ ?_⟩
  have hN : 0 < p.2 := hp.1.trans hp.2
  have hy : 0 < saddlePoint p.1 p.2 := saddlePoint_pos hp.1 hN
  have ht : 0 < (p.1 : ℝ) := by exact_mod_cast hp.1
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_pos hy ht).le]
  exact hrel hp.1 hp.2

end Papers.arxiv_2607_09159
