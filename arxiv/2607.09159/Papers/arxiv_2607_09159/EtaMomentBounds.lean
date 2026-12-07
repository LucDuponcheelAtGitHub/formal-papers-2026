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

public import Papers.arxiv_2607_09159.EtaMoments

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Moment Ratio Bounds and Horizontal Taylor Expansion of Dedekind's Eta Function

This file establishes the imaginary-axis reality, positivity, monotonicity, and boundary limits
of Tyler's moment functions $\mu_m(i y)$ on $(0, \infty)$, the uniform moment bounds
$\mathrm{Re}(\mu_2(i y)) \ge 1/16$, $|\mu_3(i y)/\mu_2(i y)| < 6$, and
$|\mu_4(x + i y)/\mu_2(i y)| < 36$ for $|x| < y/3$ and $0 < y \le 1/10$, and the fourth-order
horizontal Taylor expansion of $(\eta(y w + i y)^t)^{-1} / (\eta(i y)^t)^{-1}$ on $[-1/3, 1/3]$.

## Main declarations

* `Papers.arxiv_2607_09159.im_mu_mul_I`: $\mathrm{Im}(\mu_m(i y)) = 0$ for all $m \ge 1$ and
  $y > 0$.
* `Papers.arxiv_2607_09159.re_mu_two_pos`,
  `Papers.arxiv_2607_09159.re_mu_two_ge_one_div_sixteen_of_le_nine_fiftieths`,
  `Papers.arxiv_2607_09159.re_mu_two_ge_one_div_sixteen`,
  `Papers.arxiv_2607_09159.re_mu_two_lt_one_div_twelve_of_le_nine_fiftieths`,
  `Papers.arxiv_2607_09159.re_mu_two_lt_one_div_twelve`: positivity and two-sided bounds on
  $\mathrm{Re}(\mu_2(i y))$.
* `Papers.arxiv_2607_09159.hasDerivAt_mu_one_div_sq`,
  `Papers.arxiv_2607_09159.strictMonoOn_mu_one_div_sq`,
  `Papers.arxiv_2607_09159.tendsto_mu_one_div_sq_atTop`,
  `Papers.arxiv_2607_09159.tendsto_mu_one_div_sq_nhdsGT_zero`: derivative, strict monotonicity,
  and boundary limits of $y \mapsto \mathrm{Re}(\mu_1(i y)) / y^2$ on $(0, \infty)$.
* `Papers.arxiv_2607_09159.norm_mu_three_div_mu_two_lt`,
  `Papers.arxiv_2607_09159.norm_mu_four_div_mu_two_lt`: uniform bounds
  $|\mu_3(i y)/\mu_2(i y)| < 6$ and $|\mu_4(x + i y)/\mu_2(i y)| < 36$.
* `Papers.arxiv_2607_09159.exists_eta_ratio_taylor_expansion_continuous_of_le_nine_fiftieths`,
  `Papers.arxiv_2607_09159.exists_eta_ratio_taylor_expansion_continuous`,
  `Papers.arxiv_2607_09159.exists_eta_ratio_taylor_expansion`: fourth-order horizontal Taylor
  expansion of $(\eta(y w + i y)^t)^{-1} / (\eta(i y)^t)^{-1}$ on $[-1/3, 1/3]$.

## Source correspondence

* Lemma 3.6 (`\label{lemma-mu234}`, lines 370–409):
  `re_mu_two_ge_one_div_sixteen_of_le_nine_fiftieths`, `re_mu_two_ge_one_div_sixteen`,
  `norm_mu_three_div_mu_two_lt`, `norm_mu_four_div_mu_two_lt`.
* Equation `\label{eq-tayfinal}` (lines 222–237, 433–437):
  `exists_eta_ratio_taylor_expansion_continuous_of_le_nine_fiftieths`,
  `exists_eta_ratio_taylor_expansion_continuous`, `exists_eta_ratio_taylor_expansion`.
* Proof of Theorem 1.1(i)–(ii) (lines 463, 503–524):
  `re_mu_two_lt_one_div_twelve_of_le_nine_fiftieths`, `re_mu_two_lt_one_div_twelve`,
  `hasDerivAt_mu_one_div_sq`, `strictMonoOn_mu_one_div_sq`, `tendsto_mu_one_div_sq_atTop`,
  `tendsto_mu_one_div_sq_nhdsGT_zero`.

## Formalization Notes

* In the proof of Theorem 1.1(i) (`VERSION-4.tex`, line 521, `arXiv:2607.09159`), substituting
  $z = i y$ with $(i y)^2 = -y^2$ into $\mu_2(z) = -2 \mu_1(z) + z \mu_1'(z)$ yields
  $\frac{d}{dy}\left(\frac{t \mu_1(i y)}{y^2}\right) = +\frac{t \mu_2(i y)}{y^3} > 0$ rather than
  $-\frac{t \mu_2(i y)}{y^3} < 0$; accordingly $y \mapsto \frac{t \mu_1(i y)}{y^2}$ is strictly
  increasing from $-\infty$ to $\frac{t}{24}$ (consistent with the limits on line 513), and the
  uniqueness conclusion of Theorem 1.1(i) holds unchanged.
-/

public section

open Filter Set Function Complex
open scoped Real Topology Interval Nat ArithmeticFunction.sigma

namespace Papers.arxiv_2607_09159

private lemma isOpen_upperHalfPlane : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma im_I_mul_pos {y : ℝ} (hy : 0 < y) : 0 < (Complex.I * (y : ℂ)).im := by
  simpa using hy

/-! ### 1. Imaginary-axis formulas, reality, and saddle-point monotonicity -/

private lemma mu_mul_I_qExpansion_real (m : ℕ) (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    mu m (Complex.I * (y : ℂ)) =
      (((if m = 1 then y ^ 2 / 24 else 0) +
        (-1 : ℝ) ^ m * ∑' n : ℕ, y ^ (m + 1) *
          (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ (m - 1) *
          (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
          Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) : ℝ) : ℂ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 1 k, mu_qExpansion (k + 1) (im_I_mul_pos hy)]
  have hexp_z : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
  rw [hexp_z, Nat.add_sub_cancel]
  have hterm : ∀ n : ℕ,
      (Complex.I * (y : ℂ)) ^ (k + 1 + 1) *
        (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ)) ^ (k : ℤ) *
        (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (Complex.I * (y : ℂ))) =
      (((-1 : ℝ) ^ (k + 1) * (y ^ (k + 1 + 1) *
        (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ k *
        (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
        Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y)) : ℝ) : ℂ) := by
    intro n
    rw [zpow_natCast]
    have hIpow : Complex.I ^ (k + 1 + 1) * Complex.I ^ k = (((-1 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
      rw [← pow_add, show k + 1 + 1 + k = 2 * (k + 1) by omega, pow_mul, Complex.I_sq]
      push_cast; ring
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (Complex.I * (y : ℂ))) =
        ((Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      calc 2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) * (Complex.I * (y : ℂ))
          = 2 * (Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ) * (y : ℂ) * (Complex.I * Complex.I) := by ring
        _ = ((-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y : ℝ) : ℂ) := by
          rw [Complex.I_mul_I]; push_cast; ring
    calc (Complex.I * (y : ℂ)) ^ (k + 1 + 1) *
          (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ)) ^ k *
          (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (Complex.I * (y : ℂ)))
        = (Complex.I ^ (k + 1 + 1) * Complex.I ^ k) * (y : ℂ) ^ (k + 1 + 1) *
          (2 * (Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ k *
          (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (Complex.I * (y : ℂ))) := by
            ring
      _ = _ := by rw [hIpow, hexp]; push_cast; ring
  have htsum :
      (∑' n : ℕ, (Complex.I * (y : ℂ)) ^ (k + 1 + 1) *
        (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ)) ^ (k : ℤ) *
        (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (Complex.I * (y : ℂ)))) =
      (((-1 : ℝ) ^ (k + 1) * ∑' n : ℕ, y ^ (k + 1 + 1) *
        (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ k *
        (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
        Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) : ℝ) : ℂ) := by
    simp_rw [hterm, ← Complex.ofReal_tsum, tsum_mul_left]
  rw [htsum]
  rcases k with _ | k
  · simp only [zero_add, le_refl, ↓reduceIte, mul_pow, Complex.I_sq]
    push_cast; ring
  · have hnot : ¬ (k + 1 + 1 ≤ 1) := by omega
    have hne : k + 1 + 1 ≠ 1 := by omega
    simp only [hnot, hne, ↓reduceIte]
    push_cast; ring

/-- For every $m \ge 1$ and $y > 0$, $\mu_m(i y)$ is real-valued ($\mathrm{Im}(\mu_m(i y)) = 0$). -/
theorem im_mu_mul_I {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    (mu m (Complex.I * (y : ℂ))).im = 0 := by
  rw [mu_mul_I_qExpansion_real m hm hy, Complex.ofReal_im]

private lemma eq_ofReal_re_of_im_zero {z : ℂ} (h : z.im = 0) : ((z.re : ℝ) : ℂ) = z :=
  Complex.ext (by simp) (by simp [h])

private lemma norm_eq_abs_re_of_im_zero {z : ℂ} (h : z.im = 0) : ‖z‖ = |z.re| := by
  have h1 := congrArg norm (eq_ofReal_re_of_im_zero h)
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  exact h1.symm

private lemma mu_mul_I_modular_real (m : ℕ) (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    (mu m (Complex.I * (y : ℂ))).re =
      (∑' n : ℕ, ((tylerP m ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y : ℝ) : ℂ)).re) *
        (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
        Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y)) +
      ((-1 : ℝ) ^ m * (m.factorial : ℝ)) / 24 +
      (y / (4 * Real.pi)) * ((-1 : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)) := by
  have hm0 : m ≠ 0 := by omega
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  rw [mu_modularInversion m (im_I_mul_pos hy)]
  simp only [hm0, ↓reduceIte]
  have harg1 : ∀ n : ℕ,
      2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) / (Complex.I * (y : ℂ)) =
      ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y : ℝ) : ℂ) := by
    intro n
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast
    field_simp [hI, hy0]
  have harg2 : ∀ n : ℕ,
      -2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) / (Complex.I * (y : ℂ)) =
      ((-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y : ℝ) : ℂ) := by
    intro n
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast
    field_simp [hI, hy0]
  have hlin :
      (Complex.I * (y : ℂ) / (4 * Real.pi * Complex.I)) *
        ((-1 : ℂ) ^ (m - 1) * ((m - 1).factorial : ℂ)) =
      (((y / (4 * Real.pi)) * ((-1 : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)) : ℝ) : ℂ) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp [hI, hpi]
  have hcst :
      ((-1 : ℂ) ^ m * (m.factorial : ℂ)) / 24 =
      ((((-1 : ℝ) ^ m * (m.factorial : ℝ)) / 24 : ℝ) : ℂ) := by
    push_cast; ring
  have hsumm : Summable fun n : ℕ ↦
      tylerP m (((2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y : ℝ) : ℂ)) *
        (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
        Complex.exp (((-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y : ℝ) : ℂ)) := by
    let r : ℝ := Real.exp (-Real.pi / y)
    have hr : ‖r‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (neg_lt_zero.2 Real.pi_pos) hy
    let P := tylerPoly m
    let C := P.sum fun k a ↦ ‖a‖ * (2 * Real.pi / y) ^ k
    have hmaj : Summable fun n : ℕ ↦
        C * (((n + 1 : ℕ) : ℝ) ^ (P.natDegree + 2) * r ^ (n + 1)) := by
      refine Summable.mul_left _ ?_
      refine ((summable_nat_add_iff 1).2
        (summable_norm_pow_mul_geometric_of_norm_lt_one (P.natDegree + 2) hr)).congr fun n ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
    refine Summable.of_norm_bounded hmaj fun n ↦ ?_
    rw [tylerP_def]
    simp only [hm0, ↓reduceIte, norm_mul, Complex.norm_natCast, ← Complex.ofReal_exp,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hP_le : ‖P.eval (((2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y : ℝ) : ℂ))‖ ≤
        C * ((n + 1 : ℕ) : ℝ) ^ P.natDegree := by
      rw [Polynomial.eval_eq_sum_range]
      calc ‖∑ i ∈ Finset.range (P.natDegree + 1),
              P.coeff i * (((2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y : ℝ) : ℂ)) ^ i‖
          ≤ ∑ i ∈ Finset.range (P.natDegree + 1),
              ‖P.coeff i * (((2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y : ℝ) : ℂ)) ^ i‖ :=
            norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1),
              (‖P.coeff i‖ * (2 * Real.pi / y) ^ i) * ((n + 1 : ℕ) : ℝ) ^ P.natDegree := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
              show 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y =
                (2 * Real.pi / y) * ((n + 1 : ℕ) : ℝ) by ring, mul_pow]
            have hpow : (((n + 1 : ℕ) : ℝ)) ^ i ≤ ((n + 1 : ℕ) : ℝ) ^ P.natDegree :=
              pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos n) hi_le
            calc ‖P.coeff i‖ * ((2 * Real.pi / y) ^ i * ((n + 1 : ℕ) : ℝ) ^ i)
                ≤ ‖P.coeff i‖ * ((2 * Real.pi / y) ^ i * ((n + 1 : ℕ) : ℝ) ^ P.natDegree) := by
                  gcongr
              _ = (‖P.coeff i‖ * (2 * Real.pi / y) ^ i) * ((n + 1 : ℕ) : ℝ) ^ P.natDegree := by
                  ring
        _ = C * ((n + 1 : ℕ) : ℝ) ^ P.natDegree := by
            have hsum_C : ∑ i ∈ Finset.range (P.natDegree + 1),
                ‖P.coeff i‖ * (2 * Real.pi / y) ^ i = C := by
              dsimp [C]
              exact (Polynomial.sum_over_range' P (f := fun k a ↦ ‖a‖ * (2 * Real.pi / y) ^ k)
                (n := P.natDegree + 1) (fun k ↦ by simp) (by omega)).symm
            rw [← Finset.sum_mul, hsum_C]
    have hsig : (ArithmeticFunction.sigma 1 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ 1 (n + 1)).trans_eq (by ring)
    have hexp : Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) ≤ r ^ (n + 1) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have hpos : 0 ≤ Real.pi * ((n + 1 : ℕ) : ℝ) / y := by positivity
      have heq : ((n + 1 : ℕ) : ℝ) * (-Real.pi / y) -
          (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) = Real.pi * ((n + 1 : ℕ) : ℝ) / y := by ring
      linarith
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ by positivity
    calc ‖P.eval (((2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y : ℝ) : ℂ))‖ *
          (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
          Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y)
        ≤ (C * ((n + 1 : ℕ) : ℝ) ^ P.natDegree) * ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1) := by
          gcongr
      _ = C * (((n + 1 : ℕ) : ℝ) ^ (P.natDegree + 2) * r ^ (n + 1)) := by
          rw [pow_add]; ring
  simp_rw [harg1, harg2, hlin, hcst]
  rw [Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re,
    Complex.re_tsum hsumm]
  congr 2
  refine tsum_congr fun n ↦ ?_
  let r_n : ℝ := (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
    Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y)
  have hcast_n : ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
      Complex.exp (((-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y : ℝ) : ℂ))) = (r_n : ℂ) := by
    dsimp [r_n]
    rw [← Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [mul_assoc, hcast_n]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, r_n]
  ring

private lemma summable_q_series_real (k : ℕ) {y : ℝ} (hy : 0 < y) :
    Summable fun n : ℕ ↦
      y ^ (k + 2) * (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ k *
        (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
        Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) := by
  let r : ℝ := Real.exp (-2 * Real.pi * y)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  let c : ℝ := y ^ (k + 2) * (2 * Real.pi) ^ k
  have hmaj : Summable fun n : ℕ ↦ c * (((n + 1 : ℕ) : ℝ) ^ (k + 2) * r ^ (n + 1)) := by
    refine Summable.mul_left _ ?_
    refine ((summable_nat_add_iff 1).2
      (summable_norm_pow_mul_geometric_of_norm_lt_one (k + 2) hr)).congr fun n ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hmaj
  have hsig : (ArithmeticFunction.sigma 1 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ 1 (n + 1)).trans_eq (by ring)
  have hexp : Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) = r ^ (n + 1) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp, mul_pow]
  calc y ^ (k + 2) * ((2 * Real.pi) ^ k * ((n + 1 : ℕ) : ℝ) ^ k) *
        (ArithmeticFunction.sigma 1 (n + 1) : ℝ) * r ^ (n + 1)
      ≤ y ^ (k + 2) * ((2 * Real.pi) ^ k * ((n + 1 : ℕ) : ℝ) ^ k) *
        ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1) := by gcongr
    _ = c * (((n + 1 : ℕ) : ℝ) ^ (k + 2) * r ^ (n + 1)) := by simp only [c, pow_add]; ring

/-- For every $y > 0$, $\mathrm{Re}(\mu_2(i y)) > 0$. -/
theorem re_mu_two_pos {y : ℝ} (hy : 0 < y) :
    0 < (mu 2 (Complex.I * (y : ℂ))).re := by
  have hq := congrArg Complex.re (mu_mul_I_qExpansion_real 2 (by omega) hy)
  simp only [Complex.ofReal_re, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, zero_add,
    even_two.neg_one_pow, one_mul] at hq
  rw [hq]
  have hS := summable_q_series_real 1 hy
  have hterm0 : 0 < y ^ 3 * (2 * Real.pi * ((0 + 1 : ℕ) : ℝ)) ^ 1 *
      (ArithmeticFunction.sigma 1 (0 + 1) : ℝ) *
      Real.exp (-2 * Real.pi * ((0 + 1 : ℕ) : ℝ) * y) := by
    have hsig1 : 0 < (ArithmeticFunction.sigma 1 1 : ℝ) := by
      have : ArithmeticFunction.sigma 1 1 = 1 := by decide
      simp [this]
    positivity
  exact lt_of_lt_of_le hterm0 (hS.le_tsum 0 fun k _ ↦ by positivity)

/-- Derivative of $y \mapsto \mathrm{Re}(\mu_1(i y)) / y^2$ on $(0, \infty)$:
$\frac{d}{dy}\left(\frac{\mathrm{Re}(\mu_1(i y))}{y^2}\right) =
\frac{\mathrm{Re}(\mu_2(i y))}{y^3}$. -/
theorem hasDerivAt_mu_one_div_sq {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun u : ℝ ↦ (mu 1 (Complex.I * (u : ℂ))).re / u ^ 2)
      ((mu 2 (Complex.I * (y : ℂ))).re / y ^ 3) y := by
  have hy_ne : y ≠ 0 := hy.ne'
  have hd_emb : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I y := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I
  have hd_mu1_c : HasDerivAt (mu 1) (deriv (mu 1) (Complex.I * (y : ℂ)))
      (Complex.I * (y : ℂ)) :=
    ((differentiableOn_mu 1).differentiableAt
      (isOpen_upperHalfPlane.mem_nhds (im_I_mul_pos hy))).hasDerivAt
  have hd_comp_c : HasDerivAt (fun u : ℝ ↦ mu 1 (Complex.I * (u : ℂ)))
      (Complex.I * deriv (mu 1) (Complex.I * (y : ℂ))) y := by
    have hs := HasDerivAt.scomp (𝕜 := ℝ) y hd_mu1_c hd_emb
    simpa only [Function.comp_def, smul_eq_mul] using hs
  have hd_re : HasDerivAt (fun u : ℝ ↦ (mu 1 (Complex.I * (u : ℂ))).re)
      (Complex.I * deriv (mu 1) (Complex.I * (y : ℂ))).re y :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hd_comp_c)
  have hrec := mu_succ_eq (im_I_mul_pos hy) 1
  have hderiv_re : (Complex.I * deriv (mu 1) (Complex.I * (y : ℂ))).re =
      ((mu 2 (Complex.I * (y : ℂ))).re + 2 * (mu 1 (Complex.I * (y : ℂ))).re) / y := by
    have hmul : (Complex.I * (y : ℂ)) * deriv (mu 1) (Complex.I * (y : ℂ)) =
        mu 2 (Complex.I * (y : ℂ)) + 2 * mu 1 (Complex.I * (y : ℂ)) := by
      push_cast at hrec
      linear_combination -hrec
    have hmul' : (Complex.I * deriv (mu 1) (Complex.I * (y : ℂ))) * (y : ℂ) =
        mu 2 (Complex.I * (y : ℂ)) + 2 * mu 1 (Complex.I * (y : ℂ)) := by
      linear_combination hmul
    have hre_eq := congrArg Complex.re hmul'
    have hmul_re : ((Complex.I * deriv (mu 1) (Complex.I * (y : ℂ))) * (y : ℂ)).re =
        (Complex.I * deriv (mu 1) (Complex.I * (y : ℂ))).re * y := by
      simp [Complex.mul_re]
    rw [hmul_re, Complex.add_re] at hre_eq
    have h2_re : (2 * mu 1 (Complex.I * (y : ℂ))).re = 2 * (mu 1 (Complex.I * (y : ℂ))).re := by
      simp [Complex.mul_re]
    rw [h2_re] at hre_eq
    field_simp [hy_ne]
    linear_combination hre_eq
  rw [hderiv_re] at hd_re
  have hd_sq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * y ^ 1) y := hasDerivAt_pow 2 y
  refine (hd_re.div hd_sq (pow_ne_zero 2 hy_ne)).congr_deriv ?_
  field_simp [hy_ne]
  ring

/-- The function $y \mapsto \mathrm{Re}(\mu_1(i y)) / y^2$ is strictly increasing on
$(0, \infty)$. -/
theorem strictMonoOn_mu_one_div_sq :
    StrictMonoOn (fun y : ℝ ↦ (mu 1 (Complex.I * (y : ℂ))).re / y ^ 2) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro y hy
    exact (hasDerivAt_mu_one_div_sq hy).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ioi] at hy
    rw [(hasDerivAt_mu_one_div_sq hy).deriv]
    exact div_pos (re_mu_two_pos hy) (pow_pos hy 3)

/-- Limit at $+\infty$: $\lim_{y \to \infty} \mathrm{Re}(\mu_1(i y)) / y^2 = \frac{1}{24}$. -/
theorem tendsto_mu_one_div_sq_atTop :
    Tendsto (fun y : ℝ ↦ (mu 1 (Complex.I * (y : ℂ))).re / y ^ 2) atTop (𝓝 (1 / 24)) := by
  have hm : Summable fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-Real.pi) ^ (n + 1) := by
    have hr : ‖Real.exp (-Real.pi)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
      linarith [Real.pi_pos]
    refine ((summable_nat_add_iff 1).2
      (summable_norm_pow_mul_geometric_of_norm_lt_one 2 hr)).congr fun n ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
  let C : ℝ := ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-Real.pi) ^ (n + 1)
  have hrem0 : Tendsto (fun y : ℝ ↦ ∑' n : ℕ,
      (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
        Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun y : ℝ ↦ Real.exp (-Real.pi * y) * C)
      (Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ by positivity) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      have hy0 : 0 < y := by linarith
      have hS : Summable fun n : ℕ ↦
          (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
            Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) := by
        have hS0 := (summable_q_series_real 0 hy0).mul_left (1 / y ^ 2)
        refine hS0.congr fun n ↦ ?_
        field_simp [hy0.ne']
      change _ ≤ Real.exp (-Real.pi * y) *
        ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-Real.pi) ^ (n + 1)
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hS (hm.mul_left (Real.exp (-Real.pi * y)))
      have hsig : (ArithmeticFunction.sigma 1 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ 1 (n + 1)).trans_eq (by ring)
      have hexp : Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) ≤
          Real.exp (-Real.pi * y) * Real.exp (-Real.pi) ^ (n + 1) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        have hprod : 0 ≤ (((n + 1 : ℕ) : ℝ) * y - y) +
            (((n + 1 : ℕ) : ℝ) * y - ((n + 1 : ℕ) : ℝ)) :=
          add_nonneg (by nlinarith) (by nlinarith)
        nlinarith [Real.pi_pos]
      calc (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
            Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y)
          ≤ ((n + 1 : ℕ) : ℝ) ^ 2 *
            (Real.exp (-Real.pi * y) * Real.exp (-Real.pi) ^ (n + 1)) := by gcongr
        _ = Real.exp (-Real.pi * y) *
            (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi) ^ (n + 1)) := by ring
    · have hexp0 : Tendsto (fun y : ℝ ↦ Real.exp (-Real.pi * y)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 Real.pi_pos) tendsto_id)
      simpa using hexp0.mul_const C
  have hev : (fun y : ℝ ↦ (mu 1 (Complex.I * (y : ℂ))).re / y ^ 2) =ᶠ[atTop]
      fun y : ℝ ↦ (1 / 24 : ℝ) - ∑' n : ℕ,
        (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
          Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hq := congrArg Complex.re (mu_mul_I_qExpansion_real 1 le_rfl hy)
    simp only [Complex.ofReal_re, ↓reduceIte, pow_one, neg_one_mul, Nat.sub_self, pow_zero] at hq
    rw [hq]
    have hfactor : (∑' n : ℕ, y ^ (1 + 1) * 1 * (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
        Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y)) =
        y ^ 2 * ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
          Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun _ ↦ by ring
    rw [hfactor]
    field_simp [hy.ne']
    ring
  refine Tendsto.congr' hev.symm ?_
  simpa using tendsto_const_nhds.sub hrem0

private lemma nat_sq_le_four_pow : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (4 : ℝ) ^ n
  | 0 => by norm_num
  | m + 1 => by
      have ih := nat_sq_le_four_pow m
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hc : (((m + 1 + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hp1 : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      rw [hc, pow_succ (4 : ℝ) m]
      nlinarith

private lemma nat_pow_le_four_pow (k : ℕ) (hk : k ≤ 2) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ k ≤ 4 * (4 : ℝ) ^ n :=
  (pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos n) hk).trans (nat_sq_le_four_pow n)

/-- Right-hand limit at $0$: $\lim_{y \to 0^+} \mathrm{Re}(\mu_1(i y)) / y^2 = -\infty$. -/
theorem tendsto_mu_one_div_sq_nhdsGT_zero :
    Tendsto (fun y : ℝ ↦ (mu 1 (Complex.I * (y : ℂ))).re / y ^ 2) (𝓝[>] 0) atBot := by
  have hS_le : ∀ {y : ℝ}, 0 < y → y ≤ 1 →
      (∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
        Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y)) ≤ 1 / 50 := by
    intro y hy hy1
    let r : ℝ := Real.exp (-2 * Real.pi)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr_bound : r ≤ 1 / 240 := by
      have h2pi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.quadratic_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num)]
      have hexp6 : (240 : ℝ) ≤ Real.exp 6 := by
        have hp : (5 / 2 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) hexp1 6
        rw [← Real.exp_nat_mul] at hp
        norm_num at hp
        linarith
      have hexp2pi : (240 : ℝ) ≤ Real.exp (2 * Real.pi) :=
        hexp6.trans (Real.exp_le_exp.mpr h2pi)
      have hr_inv : r = (Real.exp (2 * Real.pi))⁻¹ := by
        dsimp [r]
        rw [neg_mul, Real.exp_neg]
      rw [hr_inv, one_div]
      exact inv_anti₀ (by norm_num) hexp2pi
    have h4r_lt : 4 * r < 1 := by linarith
    have hgeom : Summable fun n : ℕ ↦ (4 * r) * (4 * r) ^ n :=
      (summable_geometric_of_lt_one (by positivity) h4r_lt).mul_left (4 * r)
    have hterm_le : ∀ n : ℕ,
        (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
          Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) ≤ (4 * r) * (4 * r) ^ n := by
      intro n
      have hsig : (ArithmeticFunction.sigma 1 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ 1 (n + 1)).trans_eq (by ring)
      have hexp : Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) ≤ r ^ (n + 1) := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        have hdiv : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / y :=
          le_div_self (by positivity) hy hy1
        have hm := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 2 * Real.pi by positivity)
        have hlhs : -2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y =
            -(2 * Real.pi * (((n + 1 : ℕ) : ℝ) / y)) := by ring
        have hrhs : ((n + 1 : ℕ) : ℝ) * (-2 * Real.pi) =
            -(2 * Real.pi * ((n + 1 : ℕ) : ℝ)) := by ring
        linarith
      calc (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
            Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y)
          ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1) :=
            mul_le_mul hsig hexp (by positivity) (by positivity)
        _ ≤ (4 * (4 : ℝ) ^ n) * r ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (nat_pow_le_four_pow 2 le_rfl n) (pow_nonneg hr0 _)
        _ = (4 * r) * (4 * r) ^ n := by rw [pow_succ', mul_pow]; ring
    have hsumm_y := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hgeom
    have htsum1 := Summable.tsum_le_tsum hterm_le hsumm_y hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h4r_lt,
      ← div_eq_mul_inv] at htsum1
    refine htsum1.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hinv_top : Tendsto (fun y : ℝ ↦ y ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Tendsto (fun y : ℝ ↦ y ^ 2) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 2)) :=
        (continuous_pow 2).continuousAt.tendsto
      simpa using hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      exact pow_pos hy 2
  have hbot : Tendsto (fun y : ℝ ↦ (-1 / 100 : ℝ) * (y ^ 2)⁻¹) (𝓝[>] 0) atBot :=
    Tendsto.const_mul_atTop_of_neg (by norm_num) (tendsto_inv_nhdsGT_zero.comp hinv_top)
  refine tendsto_atBot_mono' (𝓝[>] 0) ?_ hbot
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 10)] with y ⟨hy0, hy10⟩
  have hmod := mu_mul_I_modular_real 1 le_rfl hy0
  simp only [tylerP_one, Complex.one_re, one_mul, pow_one, Nat.factorial_one, Nat.cast_one,
    Nat.sub_self, pow_zero, Nat.factorial_zero] at hmod
  have hnum_neg : (mu 1 (Complex.I * (y : ℂ))).re ≤ -1 / 100 := by
    rw [hmod]
    have hS := hS_le hy0 (by linarith)
    have hypi : y / (4 * Real.pi) ≤ 1 / 120 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_gt_three]
    linarith
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hnum_neg (inv_nonneg.2 (sq_nonneg y))

/-! ### 2. Moment ratio bounds (Lemma 3.6) -/

/-- Lower bound $\mathrm{Re}(\mu_2(i y)) \ge \frac{1}{16}$ for $0 < y \le \frac{9}{50}$. -/
theorem re_mu_two_ge_one_div_sixteen_of_le_nine_fiftieths {y : ℝ} (hy0 : 0 < y)
    (hy : y ≤ 9 / 50) :
    1 / 16 ≤ (mu 2 (Complex.I * (y : ℂ))).re := by
  have hmod := mu_mul_I_modular_real 2 (by omega) hy0
  have hterm : ∀ n : ℕ,
      (tylerP 2 (((2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y : ℝ) : ℂ))).re =
        2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y - 2 := by
    intro n
    rw [tylerP_two]
    simp
  simp_rw [hterm] at hmod
  have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
  have hf1 : (Nat.factorial (2 - 1) : ℝ) = 1 := by norm_num [Nat.factorial]
  rw [hf2, hf1, show (-1 : ℝ) ^ 2 = 1 by norm_num,
    show (-1 : ℝ) ^ (2 - 1) = -1 by norm_num] at hmod
  rw [hmod]
  have htsum_nonneg : 0 ≤ ∑' n : ℕ,
      (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y - 2) *
        (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
        Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) := by
    refine tsum_nonneg fun n ↦ ?_
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hdiv : 2 ≤ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y := by
      rw [le_div_iff₀ hy0]
      nlinarith [Real.pi_gt_three]
    exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (Real.exp_pos _).le
  have hypi : y / (4 * Real.pi) ≤ 3 / 200 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_gt_three]
  linarith

/-- Lower bound $\mathrm{Re}(\mu_2(i y)) \ge \frac{1}{16}$ for $0 < y \le \frac{1}{10}$. -/
theorem re_mu_two_ge_one_div_sixteen {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 1 / 10) :
    1 / 16 ≤ (mu 2 (Complex.I * (y : ℂ))).re :=
  re_mu_two_ge_one_div_sixteen_of_le_nine_fiftieths hy0 (hy.trans (by norm_num))

/-- Upper bound $\mathrm{Re}(\mu_2(i y)) < \frac{1}{12}$ for $0 < y \le \frac{9}{50}$. -/
theorem re_mu_two_lt_one_div_twelve_of_le_nine_fiftieths {y : ℝ} (hy0 : 0 < y)
    (hy : y ≤ 9 / 50) :
    (mu 2 (Complex.I * (y : ℂ))).re < 1 / 12 := by
  have hmod := mu_mul_I_modular_real 2 (by omega) hy0
  have hterm : ∀ n : ℕ,
      (tylerP 2 (((2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y : ℝ) : ℂ))).re =
        2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y - 2 := by
    intro n
    rw [tylerP_two]
    simp
  simp_rw [hterm] at hmod
  have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
  have hf1 : (Nat.factorial (2 - 1) : ℝ) = 1 := by norm_num [Nat.factorial]
  rw [hf2, hf1, show (-1 : ℝ) ^ 2 = 1 by norm_num,
    show (-1 : ℝ) ^ (2 - 1) = -1 by norm_num] at hmod
  rw [hmod]
  let r : ℝ := Real.exp (-Real.pi / y)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hpy : 17 ≤ Real.pi / y := by
    rw [le_div_iff₀ hy0]
    nlinarith [Real.pi_gt_d2]
  have hr_bound : r ≤ 1 / 10000 := by
    have hexp : (10000 : ℝ) ≤ Real.exp (Real.pi / y) := by
      have hp5 := Real.pow_div_factorial_le_exp (x := Real.pi / y) (by positivity) 5
      have h17 : (17 : ℝ) ^ 5 ≤ (Real.pi / y) ^ 5 := pow_le_pow_left₀ (by norm_num) hpy 5
      norm_num [Nat.factorial] at hp5 h17
      linarith
    have hr_inv : r = (Real.exp (Real.pi / y))⁻¹ := by
      dsimp [r]
      rw [neg_div, Real.exp_neg]
    rw [hr_inv, one_div]
    exact inv_anti₀ (by norm_num) hexp
  have h4r_lt : 4 * r < 1 := by linarith
  have hgeom : Summable fun n : ℕ ↦ (9 * y * r) * (4 * r) ^ n :=
    (summable_geometric_of_lt_one (by positivity) h4r_lt).mul_left (9 * y * r)
  have hterm_le : ∀ n : ℕ,
      (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y - 2) *
        (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
        Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) ≤ (9 * y * r) * (4 * r) ^ n := by
    intro n
    let u : ℝ := Real.pi * ((n + 1 : ℕ) : ℝ) / y
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hu_pos : 0 < u := by positivity
    have hpow3 : u ^ 3 / 6 ≤ Real.exp u := by
      have hp := Real.pow_div_factorial_le_exp (x := u) hu_pos.le 3
      norm_num [Nat.factorial] at hp
      exact hp
    have hu_sq : (1 / y) ^ 2 ≤ u ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      dsimp [u]
      rw [div_le_div_iff_of_pos_right hy0]
      nlinarith [Real.pi_gt_three]
    have h2u_le : 2 * u ≤ 12 * y ^ 2 * Real.exp u := by
      have h1 : 2 * u * (1 / y) ^ 2 ≤ 2 * u ^ 3 := by
        calc 2 * u * (1 / y) ^ 2 ≤ 2 * u * u ^ 2 :=
              mul_le_mul_of_nonneg_left hu_sq (by positivity)
          _ = 2 * u ^ 3 := by ring
      have h2 : 2 * u ^ 3 ≤ 12 * Real.exp u := by linarith
      have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg y)
      have hy_cancel : 2 * u * (1 / y) ^ 2 * y ^ 2 = 2 * u := by
        field_simp [hy0.ne']
      linarith
    have hexp_u : 2 * u * Real.exp (-2 * u) ≤ 12 * y ^ 2 * r ^ (n + 1) := by
      have hm := mul_le_mul_of_nonneg_right h2u_le (Real.exp_pos (-2 * u)).le
      have hr_eq : Real.exp u * Real.exp (-2 * u) = r ^ (n + 1) := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]
        dsimp [u, r]
        congr 1; ring
      calc 2 * u * Real.exp (-2 * u)
          ≤ 12 * y ^ 2 * Real.exp u * Real.exp (-2 * u) := hm
        _ = 12 * y ^ 2 * r ^ (n + 1) := by rw [mul_assoc, hr_eq]
    have hsig : (ArithmeticFunction.sigma 1 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ 1 (n + 1)).trans_eq (by ring)
    have hnonneg_fac : 0 ≤ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y - 2 := by
      have : 2 ≤ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y := by
        rw [le_div_iff₀ hy0]; nlinarith [Real.pi_gt_three]
      linarith
    have hsub_le : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y - 2 ≤ 2 * u := by
      have h2u_eq : 2 * u = 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y := by dsimp [u]; ring
      linarith
    have hexp_eq : Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) = Real.exp (-2 * u) := by
      dsimp [u]; congr 1; ring
    have hy_small : 48 * y ^ 2 ≤ 9 * y := by nlinarith
    calc (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y - 2) *
          (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
          Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y)
        ≤ (2 * u * Real.exp (-2 * u)) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
          rw [hexp_eq]
          calc (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y - 2) *
                (ArithmeticFunction.sigma 1 (n + 1) : ℝ) * Real.exp (-2 * u)
              ≤ (2 * u) * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * u) := by gcongr
            _ = (2 * u * Real.exp (-2 * u)) * ((n + 1 : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ (12 * y ^ 2 * r ^ (n + 1)) * (4 * (4 : ℝ) ^ n) :=
          mul_le_mul hexp_u (nat_pow_le_four_pow 2 le_rfl n) (by positivity) (by positivity)
      _ = (48 * y ^ 2) * (r * (4 * r) ^ n) := by rw [pow_succ', mul_pow]; ring
      _ ≤ (9 * y) * (r * (4 * r) ^ n) :=
          mul_le_mul_of_nonneg_right hy_small (by positivity)
      _ = (9 * y * r) * (4 * r) ^ n := by ring
  have hnonneg_all : ∀ n : ℕ, 0 ≤
      (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y - 2) *
        (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
        Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) := by
    intro n
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have : 2 ≤ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y := by
      rw [le_div_iff₀ hy0]; nlinarith [Real.pi_gt_three]
    exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (Real.exp_pos _).le
  have hsumm := Summable.of_nonneg_of_le hnonneg_all hterm_le hgeom
  have htsum_le := Summable.tsum_le_tsum hterm_le hsumm hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h4r_lt,
    ← div_eq_mul_inv] at htsum_le
  have hser_lt : 9 * y * r / (1 - 4 * r) < y / (4 * Real.pi) := by
    rw [div_lt_div_iff₀ (by linarith) (by positivity)]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hcoef : 9 * r * (4 * Real.pi) < 1 - 4 * r := by nlinarith
    have hm := mul_lt_mul_of_pos_left hcoef hy0
    linarith
  linarith

/-- Upper bound $\mathrm{Re}(\mu_2(i y)) < \frac{1}{12}$ for $0 < y \le \frac{1}{1000}$. -/
theorem re_mu_two_lt_one_div_twelve {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 1 / 1000) :
    (mu 2 (Complex.I * (y : ℂ))).re < 1 / 12 :=
  re_mu_two_lt_one_div_twelve_of_le_nine_fiftieths hy0 (hy.trans (by norm_num))

private lemma norm_mu_three_mul_I_lt {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 9 / 50) :
    ‖mu 3 (Complex.I * (y : ℂ))‖ < 1 / 4 := by
  rw [norm_eq_abs_re_of_im_zero (im_mu_mul_I (by omega) hy0)]
  have hq := congrArg Complex.re (mu_mul_I_qExpansion_real 3 (by omega) hy0)
  have hre_nonpos : (mu 3 (Complex.I * (y : ℂ))).re ≤ 0 := by
    simp only [Complex.ofReal_re, show (3 : ℕ) ≠ 1 by omega, ↓reduceIte, zero_add,
      show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_mul] at hq
    rw [hq, neg_nonpos]
    exact tsum_nonneg fun n ↦ by positivity
  have hmod := mu_mul_I_modular_real 3 (by omega) hy0
  have hterm : ∀ n : ℕ,
      (tylerP 3 (((2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y : ℝ) : ℂ))).re =
        (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) ^ 2 -
          6 * (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) + 6 := by
    intro n
    let s : ℝ := 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y
    change (tylerP 3 (s : ℂ)).re = s ^ 2 - 6 * s + 6
    have hp : tylerP 3 (s : ℂ) = ((s ^ 2 - 6 * s + 6 : ℝ) : ℂ) := by
      rw [tylerP_three]; push_cast; ring
    rw [hp, Complex.ofReal_re]
  simp_rw [hterm] at hmod
  have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  have hfac2 : (Nat.factorial (3 - 1) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hfac3, hfac2, show (-1 : ℝ) ^ 3 = -1 by norm_num,
    show (-1 : ℝ) ^ (3 - 1) = 1 by norm_num] at hmod
  have htsum_nonneg : 0 ≤ ∑' n : ℕ,
      ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) ^ 2 -
        6 * (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) + 6) *
        (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
        Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) := by
    refine tsum_nonneg fun n ↦ ?_
    let s : ℝ := 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hs6 : 6 ≤ s := by
      dsimp [s]; rw [le_div_iff₀ hy0]; nlinarith [Real.pi_gt_three]
    have hpoly_pos : 0 ≤ s ^ 2 - 6 * s + 6 := by nlinarith
    exact mul_nonneg (mul_nonneg hpoly_pos (by positivity)) (Real.exp_pos _).le
  have hre_gt : -1 / 4 < (mu 3 (Complex.I * (y : ℂ))).re := by
    rw [hmod]
    have hypi : 0 < y / (4 * Real.pi) := by positivity
    linarith
  rw [abs_of_nonpos hre_nonpos]
  linarith

private lemma norm_mu_three_div_mu_two_lt_of_le_nine_fiftieths {y : ℝ} (hy0 : 0 < y)
    (hy : y ≤ 9 / 50) :
    ‖mu 3 (Complex.I * (y : ℂ)) / mu 2 (Complex.I * (y : ℂ))‖ < 6 := by
  have hmu2_ge := re_mu_two_ge_one_div_sixteen_of_le_nine_fiftieths hy0 hy
  have hmu2_norm : (1 / 16 : ℝ) ≤ ‖mu 2 (Complex.I * (y : ℂ))‖ := by
    rw [norm_eq_abs_re_of_im_zero (im_mu_mul_I (by omega) hy0),
      abs_of_nonneg (by linarith)]
    exact hmu2_ge
  have hmu3_lt := norm_mu_three_mul_I_lt hy0 hy
  rw [norm_div, div_lt_iff₀ (by linarith)]
  linarith

/-- Uniform third-to-second moment ratio bound $|\mu_3(i y) / \mu_2(i y)| < 6$ for
$0 < y \le \frac{1}{10}$. -/
theorem norm_mu_three_div_mu_two_lt {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 1 / 10) :
    ‖mu 3 (Complex.I * (y : ℂ)) / mu 2 (Complex.I * (y : ℂ))‖ < 6 :=
  norm_mu_three_div_mu_two_lt_of_le_nine_fiftieths hy0 (hy.trans (by norm_num))

private lemma norm_mu_four_lt_two {x y : ℝ} (hy0 : 0 < y) (hy : y ≤ 9 / 50)
    (hx : |x| < y / 3) :
    ‖mu 4 ((x : ℂ) + Complex.I * (y : ℂ))‖ < 2 := by
  let z : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
  have hz_im : z.im = y := by simp [z]
  have hz_re : z.re = x := by simp [z]
  have hz_pos : 0 < z.im := by rw [hz_im]; exact hy0
  have hnsq_lt : Complex.normSq z < (10 / 9 : ℝ) * y ^ 2 := by
    rw [Complex.normSq_apply, hz_re, hz_im]
    obtain ⟨hx1, hx2⟩ := abs_lt.mp hx
    nlinarith
  have hnsq_pos : 0 < Complex.normSq z := by
    rw [Complex.normSq_apply, hz_re, hz_im]
    nlinarith [sq_nonneg x]
  have hnorm_z_ge : y ≤ ‖z‖ := by
    calc y = z.im := hz_im.symm
      _ ≤ ‖z‖ := Complex.im_le_norm z
  have hnorm_z_le : ‖z‖ ≤ 2 * y := by
    have h1 : ‖z‖ ^ 2 ≤ (2 * y) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1
  rw [mu_modularInversion 4 hz_pos]
  simp only [show (4 : ℕ) ≠ 0 by omega, ↓reduceIte]
  have hfac4 : (Nat.factorial 4 : ℂ) = 24 := by norm_num [Nat.factorial]
  have hfac3 : (Nat.factorial (4 - 1) : ℂ) = 6 := by norm_num [Nat.factorial]
  have hc4 : ((-1 : ℂ) ^ 4 * (Nat.factorial 4 : ℂ)) / 24 = 1 := by
    rw [hfac4]; norm_num
  rw [hc4, hfac3, show (-1 : ℂ) ^ (4 - 1) = -1 by norm_num]
  let r : ℝ := Real.exp (-13)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr_bound : r ≤ 1 / 2000 := by
    have hexp13 : (2000 : ℝ) ≤ Real.exp 13 := by
      have hp := Real.pow_div_factorial_le_exp (x := (13 : ℝ)) (by norm_num) 6
      norm_num [Nat.factorial] at hp
      linarith
    rw [show r = (Real.exp 13)⁻¹ from Real.exp_neg 13, one_div]
    exact inv_anti₀ (by norm_num) hexp13
  have h4r_lt : 4 * r < 1 := by linarith
  have hgeom : Summable fun n : ℕ ↦ (800 * r) * (4 * r) ^ n :=
    (summable_geometric_of_lt_one (by positivity) h4r_lt).mul_left (800 * r)
  have hterm_le : ∀ n : ℕ,
      ‖tylerP 4 (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z) *
        (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z)‖ ≤
      (800 * r) * (4 * r) ^ n := by
    intro n
    let u : ℝ := 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hu_ge : 33 ≤ u := by
      dsimp [u]; rw [le_div_iff₀ hy0]; nlinarith [Real.pi_gt_three]
    have hs_norm : ‖2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z‖ ≤ u := by
      have hnum : ‖(2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) : ℂ)‖ =
          2 * Real.pi * ((n + 1 : ℕ) : ℝ) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast]
      rw [norm_div, hnum]
      exact div_le_div_of_nonneg_left (by positivity) hy0 hnorm_z_ge
    have hP4 : ‖tylerP 4 (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z)‖ ≤ 2 * u ^ 3 := by
      let s := 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z
      rw [tylerP_four]
      have h1 : ‖s ^ 3 - 12 * s ^ 2 + 36 * s - 24‖ ≤
          ‖s‖ ^ 3 + 12 * ‖s‖ ^ 2 + 36 * ‖s‖ + 24 := by
        calc ‖s ^ 3 - 12 * s ^ 2 + 36 * s - 24‖
            ≤ ‖s ^ 3 - 12 * s ^ 2 + 36 * s‖ + ‖(24 : ℂ)‖ := norm_sub_le _ _
          _ ≤ ‖s ^ 3 - 12 * s ^ 2‖ + ‖36 * s‖ + ‖(24 : ℂ)‖ := by
              gcongr; exact norm_add_le _ _
          _ ≤ ‖s ^ 3‖ + ‖12 * s ^ 2‖ + ‖36 * s‖ + ‖(24 : ℂ)‖ := by
              gcongr; exact norm_sub_le _ _
          _ = ‖s‖ ^ 3 + 12 * ‖s‖ ^ 2 + 36 * ‖s‖ + 24 := by
              simp [norm_pow]
      have hs1 : ‖s‖ ≤ u := hs_norm
      have hs2 : ‖s‖ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (norm_nonneg s) hs1 2
      have hs3 : ‖s‖ ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (norm_nonneg s) hs1 3
      have hu2 : 1089 ≤ u ^ 2 := by nlinarith
      have hu3 : 35937 ≤ u ^ 3 := by nlinarith
      have hu_poly : u ^ 3 + 12 * u ^ 2 + 36 * u + 24 ≤ 2 * u ^ 3 := by
        have h12 : 12 * u ^ 2 ≤ (12 / 33 : ℝ) * u ^ 3 := by
          have : 33 * u ^ 2 ≤ u * u ^ 2 := mul_le_mul_of_nonneg_right hu_ge (sq_nonneg u)
          linarith
        have h36 : 36 * u ≤ (1 / 10 : ℝ) * u ^ 3 := by nlinarith
        have h24 : (24 : ℝ) ≤ (1 / 10 : ℝ) * u ^ 3 := by linarith
        linarith
      linarith
    have hexp_norm : ‖Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z)‖ ≤
        Real.exp (-9 * u / 10) := by
      rw [Complex.norm_exp, Real.exp_le_exp]
      have hre_div : (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z).re =
          -(2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y / Complex.normSq z) := by
        rw [Complex.div_re]
        simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im, hz_re, hz_im]
        ring
      rw [hre_div]
      have hfrac : (9 / 10 : ℝ) * u ≤ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y / Complex.normSq z := by
        dsimp [u]
        rw [le_div_iff₀ hnsq_pos]
        have hmul := mul_le_mul_of_nonneg_left hnsq_lt.le
          (show 0 ≤ (9 / 10 : ℝ) * (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) by positivity)
        have hcancel : (9 / 10 : ℝ) * (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) *
            ((10 / 9 : ℝ) * y ^ 2) = 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y := by
          field_simp [hy0.ne']
        linarith
      linarith
    have hu_exp : 2 * u ^ 3 * Real.exp (-9 * u / 10) ≤ 200 * r ^ (n + 1) := by
      have hp3 := Real.pow_div_factorial_le_exp (x := u / 2) (by positivity) 3
      have hexp_half : u ^ 3 / 48 ≤ Real.exp (u / 2) := by
        norm_num [Nat.factorial] at hp3
        linarith
      have h1 : 2 * u ^ 3 ≤ 96 * Real.exp (u / 2) := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-9 * u / 10)).le
      have h3 : 96 * Real.exp (u / 2) * Real.exp (-9 * u / 10) =
          96 * Real.exp (-2 * u / 5) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have h4 : Real.exp (-2 * u / 5) ≤ r ^ (n + 1) := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        dsimp [u]
        have hpy : 13 ≤ (4 / 5 : ℝ) * (Real.pi / y) := by
          rw [mul_div_assoc', le_div_iff₀ hy0]
          nlinarith [Real.pi_gt_three]
        have hrew : -2 * (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / y) / 5 =
            -(((4 / 5 : ℝ) * (Real.pi / y)) * ((n + 1 : ℕ) : ℝ)) := by ring
        rw [hrew]
        nlinarith
      calc 2 * u ^ 3 * Real.exp (-9 * u / 10)
          ≤ 96 * Real.exp (-2 * u / 5) := h2.trans_eq h3
        _ ≤ 96 * r ^ (n + 1) := mul_le_mul_of_nonneg_left h4 (by norm_num)
        _ ≤ 200 * r ^ (n + 1) := by nlinarith [pow_nonneg hr0 (n + 1)]
    have hsig : (ArithmeticFunction.sigma 1 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ 1 (n + 1)).trans_eq (by ring)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    calc ‖tylerP 4 (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z)‖ *
          (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
          ‖Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z)‖
        ≤ (2 * u ^ 3 * Real.exp (-9 * u / 10)) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
          calc ‖tylerP 4 (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z)‖ *
                (ArithmeticFunction.sigma 1 (n + 1) : ℝ) *
                ‖Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z)‖
              ≤ (2 * u ^ 3) * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-9 * u / 10) := by gcongr
            _ = (2 * u ^ 3 * Real.exp (-9 * u / 10)) * ((n + 1 : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ (200 * r ^ (n + 1)) * (4 * (4 : ℝ) ^ n) :=
          mul_le_mul hu_exp (nat_pow_le_four_pow 2 le_rfl n) (by positivity) (by positivity)
      _ = (800 * r) * (4 * r) ^ n := by rw [pow_succ', mul_pow]; ring
  have hsumm_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom
  have htsum_norm : ‖∑' n : ℕ,
      tylerP 4 (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z) *
        (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z)‖ ≤ 1 / 2 := by
    refine (norm_tsum_le_tsum_norm hsumm_norm).trans ?_
    refine (Summable.tsum_le_tsum hterm_le hsumm_norm hgeom).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h4r_lt, ← div_eq_mul_inv]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hlin_norm : ‖(z / (4 * Real.pi * Complex.I)) * ((-1 : ℂ) * 6)‖ < 1 / 2 := by
    have h4pi_norm : ‖(4 * Real.pi * Complex.I : ℂ)‖ = 4 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have h6_norm : ‖((-1 : ℂ) * 6)‖ = 6 := by norm_num
    rw [norm_mul, norm_div, h4pi_norm, h6_norm, div_mul_eq_mul_div,
      div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_gt_three]
  calc ‖(∑' n : ℕ, tylerP 4 (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z) *
          (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z)) + 1 +
          (z / (4 * Real.pi * Complex.I)) * ((-1 : ℂ) * 6)‖
      ≤ ‖∑' n : ℕ, tylerP 4 (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z) *
          (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) / z)‖ + ‖(1 : ℂ)‖ +
          ‖(z / (4 * Real.pi * Complex.I)) * ((-1 : ℂ) * 6)‖ := by
        exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ < 1 / 2 + 1 + 1 / 2 := by rw [norm_one]; linarith
    _ = 2 := by norm_num

private lemma norm_mu_four_div_mu_two_lt_of_le_nine_fiftieths {x y : ℝ} (hy0 : 0 < y)
    (hy : y ≤ 9 / 50) (hx : |x| < y / 3) :
    ‖mu 4 ((x : ℂ) + Complex.I * (y : ℂ)) / mu 2 (Complex.I * (y : ℂ))‖ < 36 := by
  have hmu2_ge := re_mu_two_ge_one_div_sixteen_of_le_nine_fiftieths hy0 hy
  have hmu2_norm : (1 / 16 : ℝ) ≤ ‖mu 2 (Complex.I * (y : ℂ))‖ := by
    rw [norm_eq_abs_re_of_im_zero (im_mu_mul_I (by omega) hy0),
      abs_of_nonneg (by linarith)]
    exact hmu2_ge
  have hmu4_lt := norm_mu_four_lt_two hy0 hy hx
  rw [norm_div, div_lt_iff₀ (by linarith)]
  linarith

/-- Uniform fourth-to-second moment ratio bound $|\mu_4(x + i y) / \mu_2(i y)| < 36$ for
$|x| < y/3$ and $0 < y \le \frac{1}{10}$. -/
theorem norm_mu_four_div_mu_two_lt {x y : ℝ} (hy0 : 0 < y) (hy : y ≤ 1 / 10)
    (hx : |x| < y / 3) :
    ‖mu 4 ((x : ℂ) + Complex.I * (y : ℂ)) / mu 2 (Complex.I * (y : ℂ))‖ < 36 :=
  norm_mu_four_div_mu_two_lt_of_le_nine_fiftieths hy0 (hy.trans (by norm_num)) hx

/-! ### 3. Fourth-order horizontal Taylor expansion of $\eta(y w + i y)^{-t} / \eta(i y)^{-t}$ -/

private lemma iteratedDeriv_logEta_horiz {y : ℝ} (hy0 : 0 < y) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ logEta ((u : ℂ) + Complex.I * (y : ℂ))) x =
      iteratedDeriv k logEta ((x : ℂ) + Complex.I * (y : ℂ)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hcd : ContDiffOn ℂ ⊤ logEta {z : ℂ | 0 < z.im} :=
      differentiableOn_logEta.contDiffOn isOpen_upperHalfPlane
    have hdiff_k : DifferentiableOn ℂ (iteratedDeriv k logEta) {z : ℂ | 0 < z.im} :=
      (hcd.differentiableOn_iteratedDerivWithin (by simp)
        isOpen_upperHalfPlane.uniqueDiffOn).congr
        (iteratedDerivWithin_of_isOpen isOpen_upperHalfPlane).symm
    have hz_mem : (x : ℂ) + Complex.I * (y : ℂ) ∈ {z : ℂ | 0 < z.im} := by simp [hy0]
    have hd_c : HasDerivAt (iteratedDeriv k logEta)
        (deriv (iteratedDeriv k logEta) ((x : ℂ) + Complex.I * (y : ℂ)))
        ((x : ℂ) + Complex.I * (y : ℂ)) :=
      (hdiff_k.differentiableAt (isOpen_upperHalfPlane.mem_nhds hz_mem)).hasDerivAt
    have hd_emb : HasDerivAt (fun u : ℝ ↦ (u : ℂ) + Complex.I * (y : ℂ)) 1 x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (Complex.I * (y : ℂ))
    have hd_comp : HasDerivAt (fun u : ℝ ↦ iteratedDeriv k logEta ((u : ℂ) + Complex.I * (y : ℂ)))
        (deriv (iteratedDeriv k logEta) ((x : ℂ) + Complex.I * (y : ℂ))) x := by
      have hs := HasDerivAt.scomp (𝕜 := ℝ) x hd_c hd_emb
      simpa only [Function.comp_def, one_smul] using hs
    have heq : iteratedDeriv k (fun v : ℝ ↦ logEta ((v : ℂ) + Complex.I * (y : ℂ))) =
        fun u : ℝ ↦ iteratedDeriv k logEta ((u : ℂ) + Complex.I * (y : ℂ)) := by
      ext u; exact ih u
    rw [heq]
    exact hd_comp.deriv

private lemma contDiff_logEta_horiz {y : ℝ} (hy0 : 0 < y) (n : ℕ) :
    ContDiff ℝ n (fun u : ℝ ↦ logEta ((u : ℂ) + Complex.I * (y : ℂ))) := by
  have hcd_c : ContDiffOn ℂ n logEta {z : ℂ | 0 < z.im} :=
    differentiableOn_logEta.contDiffOn isOpen_upperHalfPlane
  have hemb : ContDiff ℝ n (fun u : ℝ ↦ (u : ℂ) + Complex.I * (y : ℂ)) :=
    Complex.ofRealCLM.contDiff.add contDiff_const
  exact (hcd_c.restrict_scalars ℝ).comp_contDiff hemb fun u ↦ by simp [hy0]

private lemma iteratedDeriv_logEta_eq_mu {z : ℂ} (hz : 0 < z.im) (m : ℕ) :
    iteratedDeriv m logEta z = -(2 * Real.pi * Complex.I / z ^ (m + 1)) * mu m z := by
  have hz0 : z ≠ 0 := by intro h0; simp [h0] at hz
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
  rw [mu_def]
  field_simp [hz0, hpi]

/-- Uniform fourth-order horizontal Taylor expansion of the Dedekind eta ratio
$(\eta(y w + i y)^t)^{-1} / (\eta(i y)^t)^{-1}$ on $[-1/3, 1/3]$ for $0 < y \le 9/50$, with a
continuous remainder function $\theta : \mathbb{R} \to \mathbb{C}$ satisfying $\|\theta(w)\| \le 1$
on $[-1/3, 1/3]$. -/
theorem exists_eta_ratio_taylor_expansion_continuous_of_le_nine_fiftieths (t : ℕ) (ht : 1 ≤ t)
    {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 9 / 50) :
    ∃ ξ : ℝ, ∃ θ : ℝ → ℂ, |ξ| < 1 ∧ ContinuousOn θ (Icc (-1 / 3 : ℝ) (1 / 3)) ∧
      (∀ w ∈ Icc (-1 / 3 : ℝ) (1 / 3), ‖θ w‖ ≤ 1) ∧
      ∀ w ∈ Icc (-1 / 3 : ℝ) (1 / 3),
        (ModularForm.eta ((y * w : ℂ) + Complex.I * (y : ℂ)) ^ t)⁻¹ /
          (ModularForm.eta (Complex.I * (y : ℂ)) ^ t)⁻¹ =
        Complex.exp
          (2 * Real.pi * Complex.I * (t : ℂ) * (y * w : ℂ) *
              (mu 1 (Complex.I * (y : ℂ)) / (Complex.I * (y : ℂ)) ^ 2) -
            Real.pi * (((t : ℝ) * (mu 2 (Complex.I * (y : ℂ))).re / y : ℝ) : ℂ) *
              (w : ℂ) ^ 2 * (1 + 2 * Complex.I * (ξ : ℂ) * (w : ℂ) + 3 * θ w * (w : ℂ) ^ 2)) := by
  have hy_ne : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy0.ne'
  let ξ : ℝ := -((mu 3 (Complex.I * (y : ℂ))).re / (6 * (mu 2 (Complex.I * (y : ℂ))).re))
  have hmu2_pos := re_mu_two_pos hy0
  have hξ_abs : |ξ| < 1 := by
    dsimp [ξ]
    rw [abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_of_pos hmu2_pos]
    have hrat := norm_mu_three_div_mu_two_lt_of_le_nine_fiftieths hy0 hy
    rw [norm_div, norm_eq_abs_re_of_im_zero (im_mu_mul_I (by omega) hy0),
      norm_eq_abs_re_of_im_zero (im_mu_mul_I (by omega) hy0), abs_of_pos hmu2_pos] at hrat
    rw [div_lt_one (by positivity)]
    rw [div_lt_iff₀ hmu2_pos] at hrat
    linarith
  let f : ℝ → ℂ := fun u ↦ logEta ((u : ℂ) + Complex.I * (y : ℂ))
  have hf_cd : ContDiff ℝ 4 f := contDiff_logEta_horiz hy0 4
  have hf4_cont : Continuous (iteratedDeriv 4 f) :=
    hf_cd.continuous_iteratedDeriv 4 le_rfl
  let K : ℝ → ℝ → ℂ := fun w s ↦
    (((1 - s) ^ 3 / 6 : ℝ) : ℂ) * iteratedDeriv 4 f (s * (y * w))
  have hK_cont : Continuous (Function.uncurry K) := by
    dsimp [Function.uncurry, K]
    fun_prop
  let I_rem : ℝ → ℂ := fun w ↦ ∫ s in (0 : ℝ)..1, K w s
  have hI_cont : Continuous I_rem :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK_cont 0 1
  let c_denom : ℂ := -3 * Real.pi * (((t : ℝ) * (mu 2 (Complex.I * (y : ℂ))).re / y : ℝ) : ℂ)
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hc_denom_ne : c_denom ≠ 0 := by
    dsimp [c_denom]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.2 Real.pi_ne_zero))
      (ofReal_ne_zero.2 (by positivity))
  let θ : ℝ → ℂ := fun w ↦ (-(t : ℂ) * (y : ℂ) ^ 4 * I_rem w) / c_denom
  have hθ_cont : Continuous θ := hI_cont.const_mul (-(t : ℂ) * (y : ℂ) ^ 4) |>.div_const c_denom
  let C4 : ℝ := 2 * Real.pi * (36 * (mu 2 (Complex.I * (y : ℂ))).re) / y ^ 5
  have hθ_bound : ∀ w ∈ Icc (-1 / 3 : ℝ) (1 / 3), ‖θ w‖ ≤ 1 := by
    intro w hw
    have hw_abs : |w| ≤ 1 / 3 := abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
    have hK_ae : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Ι (0 : ℝ) 1)),
        ‖K w s‖ ≤ (C4 / 6) * (1 - s) ^ 3 := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [MeasureTheory.volume.ae_ne 1] with s hs1 hsIoc
      rw [uIoc_of_le zero_le_one] at hsIoc
      have hs_lt1 : s < 1 := lt_of_le_of_ne hsIoc.2 hs1
      have hs_pos : 0 < s := hsIoc.1
      have hs_sub : 0 ≤ 1 - s := by linarith
      have hsu_abs : |s * (y * w)| < y / 3 := by
        rw [abs_mul, abs_mul, abs_of_pos hs_pos, abs_of_pos hy0]
        by_cases hw0 : w = 0
        · subst hw0; simp only [abs_zero, mul_zero]; positivity
        · have hw_pos : 0 < |w| := abs_pos.mpr hw0
          calc s * (y * |w|) < 1 * (y * |w|) :=
                mul_lt_mul_of_pos_right hs_lt1 (mul_pos hy0 hw_pos)
            _ ≤ y / 3 := by linarith [mul_le_mul_of_nonneg_left hw_abs hy0.le]
      dsimp [K]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        iteratedDeriv_logEta_horiz hy0 4 (s * (y * w))]
      have hz_s : 0 < (((s * (y * w) : ℝ) : ℂ) + Complex.I * (y : ℂ)).im := by simp [hy0]
      rw [iteratedDeriv_logEta_eq_mu hz_s 4]
      have hnorm_z : y ≤ ‖((s * (y * w) : ℝ) : ℂ) + Complex.I * (y : ℂ)‖ := by
        calc y = (((s * (y * w) : ℝ) : ℂ) + Complex.I * (y : ℂ)).im := by simp
          _ ≤ ‖((s * (y * w) : ℝ) : ℂ) + Complex.I * (y : ℂ)‖ := Complex.im_le_norm _
      have hmu4 := norm_mu_four_div_mu_two_lt_of_le_nine_fiftieths hy0 hy hsu_abs
      rw [norm_div, norm_eq_abs_re_of_im_zero (im_mu_mul_I (by omega) hy0),
        abs_of_pos hmu2_pos, div_lt_iff₀ hmu2_pos] at hmu4
      have h2pi_norm : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      rw [norm_mul, norm_neg, norm_div, h2pi_norm, norm_pow]
      have hpow5 : y ^ 5 ≤ ‖((s * (y * w) : ℝ) : ℂ) + Complex.I * (y : ℂ)‖ ^ 5 :=
        pow_le_pow_left₀ hy0.le hnorm_z 5
      have hf4_le : (2 * Real.pi / ‖((s * (y * w) : ℝ) : ℂ) + Complex.I * (y : ℂ)‖ ^ 5) *
          ‖mu 4 (((s * (y * w) : ℝ) : ℂ) + Complex.I * (y : ℂ))‖ ≤ C4 := by
        calc (2 * Real.pi / ‖((s * (y * w) : ℝ) : ℂ) + Complex.I * (y : ℂ)‖ ^ 5) *
              ‖mu 4 (((s * (y * w) : ℝ) : ℂ) + Complex.I * (y : ℂ))‖
            ≤ (2 * Real.pi / y ^ 5) * (36 * (mu 2 (Complex.I * (y : ℂ))).re) := by
              refine mul_le_mul ?_ hmu4.le (norm_nonneg _) (by positivity)
              exact div_le_div_of_nonneg_left (by positivity) (pow_pos hy0 5) hpow5
          _ = C4 := by dsimp [C4]; ring
      calc ((1 - s) ^ 3 / 6) *
            ((2 * Real.pi / ‖((s * (y * w) : ℝ) : ℂ) + Complex.I * (y : ℂ)‖ ^ 5) *
              ‖mu 4 (((s * (y * w) : ℝ) : ℂ) + Complex.I * (y : ℂ))‖)
          ≤ ((1 - s) ^ 3 / 6) * C4 :=
            mul_le_mul_of_nonneg_left hf4_le (by positivity)
        _ = (C4 / 6) * (1 - s) ^ 3 := by ring
    have hint_g : IntervalIntegrable (fun s : ℝ ↦ (C4 / 6) * (1 - s) ^ 3)
        MeasureTheory.volume 0 1 :=
      ((continuous_const.sub continuous_id).pow 3 |>.const_mul (C4 / 6)).intervalIntegrable 0 1
    have hI_norm : ‖I_rem w‖ ≤ C4 / 24 := by
      have h1 := intervalIntegral.norm_integral_le_abs_of_norm_le hK_ae hint_g
      have h2 : |∫ s in (0 : ℝ)..1, (C4 / 6) * (1 - s) ^ 3| = C4 / 24 := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun v ↦ v ^ 3) 1,
          sub_self, sub_zero, integral_pow]
        have hval : ((1 : ℝ) ^ (3 + 1) - (0 : ℝ) ^ (3 + 1)) / (((3 : ℕ) : ℝ) + 1) = 1 / 4 := by
          ring
        rw [hval, abs_of_nonneg (show 0 ≤ (C4 / 6) * (1 / 4) by dsimp [C4]; positivity)]
        ring
      exact h1.trans_eq h2
    dsimp [θ, c_denom]
    have hc_norm : ‖(-3 : ℂ) * (Real.pi : ℂ) *
        (((t : ℝ) * (mu 2 (Complex.I * (y : ℂ))).re / y : ℝ) : ℂ)‖ =
        3 * Real.pi * ((t : ℝ) * (mu 2 (Complex.I * (y : ℂ))).re / y) := by
      rw [norm_mul, norm_mul, show ‖(-3 : ℂ)‖ = 3 by norm_num, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [norm_div, hc_norm, norm_mul, norm_mul, norm_neg, Complex.norm_natCast, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hy0.le, div_le_one (by positivity)]
    calc (t : ℝ) * y ^ 4 * ‖I_rem w‖
        ≤ (t : ℝ) * y ^ 4 * (C4 / 24) :=
          mul_le_mul_of_nonneg_left hI_norm (by positivity)
      _ = 3 * Real.pi * ((t : ℝ) * (mu 2 (Complex.I * (y : ℂ))).re / y) := by
          dsimp [C4]; field_simp [hy0.ne']; ring
  refine ⟨ξ, θ, hξ_abs, hθ_cont.continuousOn, hθ_bound, ?_⟩
  intro w hw
  by_cases hw0 : w = 0
  · subst hw0
    have heta_ne : (ModularForm.eta (Complex.I * (y : ℂ)) ^ t)⁻¹ ≠ 0 :=
      inv_ne_zero (pow_ne_zero t (ModularForm.eta_ne_zero (im_I_mul_pos hy0)))
    simp [heta_ne]
  · let x : ℝ := y * w
    have hx_ne : x ≠ 0 := mul_ne_zero hy0.ne' hw0
    have hcd4 : ContDiffOn ℝ (3 + 1 : ℕ) f (uIcc 0 x) := hf_cd.contDiffOn
    have hud : UniqueDiffOn ℝ (uIcc 0 x) := uniqueDiffOn_uIcc hx_ne.symm
    have hit0 : ∀ k ≤ 4, ∀ u ∈ uIcc 0 x,
        iteratedDerivWithin k f (uIcc 0 x) u = iteratedDeriv k f u := by
      intro k hk u hu
      exact iteratedDerivWithin_eq_iteratedDeriv hud
        ((hf_cd.of_le (by exact_mod_cast hk)).contDiffAt) hu
    have hR_int : f x - taylorWithinEval f 3 (uIcc 0 x) 0 x =
        (x : ℂ) ^ 4 * I_rem w := by
      rw [taylor_integral_remainder hcd4]
      have hfac3_eq : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
      have hcongr : ∫ u in (0 : ℝ)..x,
          ((x - u) ^ 3 / (Nat.factorial 3 : ℝ)) • iteratedDerivWithin (3 + 1) f (uIcc 0 x) u =
          ∫ u in (0 : ℝ)..x, (((x - u) ^ 3 / 6 : ℝ) : ℂ) * iteratedDeriv 4 f u := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        change ((x - u) ^ 3 / (Nat.factorial 3 : ℝ)) • iteratedDerivWithin 4 f (uIcc 0 x) u = _
        rw [hit0 4 le_rfl u hu, Complex.real_smul, hfac3_eq]
      rw [hcongr]
      have hchg := intervalIntegral.integral_comp_mul_right
        (fun u : ℝ ↦ (((x - u) ^ 3 / 6 : ℝ) : ℂ) * iteratedDeriv 4 f u) hx_ne (a := 0) (b := 1)
      simp only [zero_mul, one_mul, Complex.real_smul] at hchg
      have hscale : (x : ℂ) ^ 4 * I_rem w =
          (x : ℂ) * ∫ s in (0 : ℝ)..1,
            (((x - s * x) ^ 3 / 6 : ℝ) : ℂ) * iteratedDeriv 4 f (s * x) := by
        dsimp [I_rem, K, x]
        rw [show ((y * w : ℝ) : ℂ) ^ 4 = ((y * w : ℝ) : ℂ) * ((y * w : ℝ) : ℂ) ^ 3 by ring,
          mul_assoc, ← intervalIntegral.integral_const_mul]
        congr 1
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        push_cast; ring
      rw [hscale, hchg]
      have hx_c_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx_ne
      push_cast
      field_simp [hx_c_ne]
    have h0_mem : (0 : ℝ) ∈ uIcc 0 x := left_mem_uIcc
    have htaylor_eval : taylorWithinEval f 3 (uIcc 0 x) 0 x =
        logEta (Complex.I * (y : ℂ)) +
          (x : ℂ) * iteratedDeriv 1 logEta (Complex.I * (y : ℂ)) +
          ((x : ℂ) ^ 2 / 2) * iteratedDeriv 2 logEta (Complex.I * (y : ℂ)) +
          ((x : ℂ) ^ 3 / 6) * iteratedDeriv 3 logEta (Complex.I * (y : ℂ)) := by
      simp only [taylorWithinEval_succ, taylor_within_zero_eval, sub_zero, Complex.real_smul]
      rw [hit0 1 (by omega) 0 h0_mem, hit0 2 (by omega) 0 h0_mem, hit0 3 (by omega) 0 h0_mem,
        iteratedDeriv_logEta_horiz hy0 1 0, iteratedDeriv_logEta_horiz hy0 2 0,
        iteratedDeriv_logEta_horiz hy0 3 0]
      simp only [f, Complex.ofReal_zero, zero_add, Nat.factorial]
      push_cast
      ring
    have hz_x : 0 < (((y * w : ℂ) + Complex.I * (y : ℂ))).im := by
      have : ((y * w : ℂ) + Complex.I * (y : ℂ)) = ((y * w : ℝ) : ℂ) + Complex.I * (y : ℂ) := by
        push_cast; rfl
      rw [this]; simp [hy0]
    have heta_z : (ModularForm.eta ((y * w : ℂ) + Complex.I * (y : ℂ)) ^ t)⁻¹ =
        Complex.exp (-(t : ℂ) * logEta ((x : ℂ) + Complex.I * (y : ℂ))) := by
      have hx_cast : ((x : ℂ) + Complex.I * (y : ℂ)) = (y * w : ℂ) + Complex.I * (y : ℂ) := by
        dsimp [x]; push_cast; rfl
      rw [hx_cast, ← cexp_logEta hz_x, ← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1; ring
    have heta_iy : (ModularForm.eta (Complex.I * (y : ℂ)) ^ t)⁻¹ =
        Complex.exp (-(t : ℂ) * logEta (Complex.I * (y : ℂ))) := by
      rw [← cexp_logEta (im_I_mul_pos hy0), ← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1; ring
    rw [heta_z, heta_iy, ← Complex.exp_sub]
    congr 1
    have hf_decomp : logEta ((x : ℂ) + Complex.I * (y : ℂ)) - logEta (Complex.I * (y : ℂ)) =
        (x : ℂ) * iteratedDeriv 1 logEta (Complex.I * (y : ℂ)) +
        ((x : ℂ) ^ 2 / 2) * iteratedDeriv 2 logEta (Complex.I * (y : ℂ)) +
        ((x : ℂ) ^ 3 / 6) * iteratedDeriv 3 logEta (Complex.I * (y : ℂ)) +
        (x : ℂ) ^ 4 * I_rem w := by
      have : f x - taylorWithinEval f 3 (uIcc 0 x) 0 x = (x : ℂ) ^ 4 * I_rem w := hR_int
      dsimp [f] at this
      rw [htaylor_eval] at this
      linear_combination this
    have hsub_eq : -(t : ℂ) * logEta ((x : ℂ) + Complex.I * (y : ℂ)) -
        (-(t : ℂ) * logEta (Complex.I * (y : ℂ))) =
        -(t : ℂ) * (logEta ((x : ℂ) + Complex.I * (y : ℂ)) - logEta (Complex.I * (y : ℂ))) := by
      ring
    rw [hsub_eq, hf_decomp, iteratedDeriv_logEta_eq_mu (im_I_mul_pos hy0) 1,
      iteratedDeriv_logEta_eq_mu (im_I_mul_pos hy0) 2,
      iteratedDeriv_logEta_eq_mu (im_I_mul_pos hy0) 3]
    let m1 : ℂ := mu 1 (Complex.I * (y : ℂ))
    let m2 : ℝ := (mu 2 (Complex.I * (y : ℂ))).re
    let m3 : ℝ := (mu 3 (Complex.I * (y : ℂ))).re
    have hmu1_eq : mu 1 (Complex.I * (y : ℂ)) = m1 := rfl
    have hmu2_real : mu 2 (Complex.I * (y : ℂ)) = (m2 : ℂ) :=
      (eq_ofReal_re_of_im_zero (im_mu_mul_I (by omega) hy0)).symm
    have hmu3_real : mu 3 (Complex.I * (y : ℂ)) = (m3 : ℂ) :=
      (eq_ofReal_re_of_im_zero (im_mu_mul_I (by omega) hy0)).symm
    have hx_def : (x : ℂ) = (y : ℂ) * (w : ℂ) := by dsimp [x]; push_cast; rfl
    have hR_eq : -(t : ℂ) * ((x : ℂ) ^ 4 * I_rem w) = θ w * c_denom * (w : ℂ) ^ 4 := by
      rw [hx_def, mul_pow]
      dsimp [θ]
      have h1 : (-(t : ℂ) * (y : ℂ) ^ 4 * I_rem w / c_denom) * c_denom =
          -(t : ℂ) * (y : ℂ) ^ 4 * I_rem w := div_mul_cancel₀ _ hc_denom_ne
      linear_combination (w : ℂ) ^ 4 * h1.symm
    have hIy2 : (Complex.I * (y : ℂ)) ^ 2 = -(y : ℂ) ^ 2 := by
      rw [mul_pow, Complex.I_sq]; ring
    have hIy3 : (Complex.I * (y : ℂ)) ^ 3 = -Complex.I * (y : ℂ) ^ 3 := by
      rw [mul_pow, pow_three, Complex.I_mul_I]; ring
    have hIy4 : (Complex.I * (y : ℂ)) ^ 4 = (y : ℂ) ^ 4 := by
      rw [mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul Complex.I, Complex.I_sq]; ring
    have hm2_ne : (m2 : ℂ) ≠ 0 := ofReal_ne_zero.2 hmu2_pos.ne'
    have hξ_def : (ξ : ℂ) = -((m3 : ℂ) / (6 * (m2 : ℂ))) := by
      dsimp [ξ, m2, m3]; push_cast; rfl
    have hc_denom_eq : c_denom = -3 * (Real.pi : ℂ) * ((t : ℂ) * (m2 : ℂ) / (y : ℂ)) := by
      dsimp [c_denom, m2]; push_cast; ring
    calc -(t : ℂ) *
          ((x : ℂ) * (-(2 * Real.pi * Complex.I / (Complex.I * (y : ℂ)) ^ 2) *
              mu 1 (Complex.I * (y : ℂ))) +
            ((x : ℂ) ^ 2 / 2) * (-(2 * Real.pi * Complex.I / (Complex.I * (y : ℂ)) ^ 3) *
              mu 2 (Complex.I * (y : ℂ))) +
            ((x : ℂ) ^ 3 / 6) * (-(2 * Real.pi * Complex.I / (Complex.I * (y : ℂ)) ^ 4) *
              mu 3 (Complex.I * (y : ℂ))) + (x : ℂ) ^ 4 * I_rem w)
        = -(t : ℂ) *
            ((x : ℂ) * (-(2 * Real.pi * Complex.I / (Complex.I * (y : ℂ)) ^ 2) *
                mu 1 (Complex.I * (y : ℂ))) +
              ((x : ℂ) ^ 2 / 2) * (-(2 * Real.pi * Complex.I / (Complex.I * (y : ℂ)) ^ 3) *
                mu 2 (Complex.I * (y : ℂ))) +
              ((x : ℂ) ^ 3 / 6) * (-(2 * Real.pi * Complex.I / (Complex.I * (y : ℂ)) ^ 4) *
                mu 3 (Complex.I * (y : ℂ)))) + (-(t : ℂ) * ((x : ℂ) ^ 4 * I_rem w)) := by ring
      _ = 2 * Real.pi * Complex.I * (t : ℂ) * (y * w : ℂ) *
            (m1 / (Complex.I * (y : ℂ)) ^ 2) -
          Real.pi * (((t : ℝ) * m2 / y : ℝ) : ℂ) *
            (w : ℂ) ^ 2 * (1 + 2 * Complex.I * (ξ : ℂ) * (w : ℂ) + 3 * θ w * (w : ℂ) ^ 2) := by
          rw [hR_eq, hc_denom_eq, hmu1_eq, hmu2_real, hmu3_real, hIy2, hIy3, hIy4, hx_def, hξ_def]
          push_cast
          have hI : Complex.I ≠ 0 := Complex.I_ne_zero
          have hd_ne : (12 : ℂ) * Complex.I * (y : ℂ) ^ 4 * (m2 : ℂ) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hI) (pow_ne_zero 4 hy_ne)) hm2_ne
          apply mul_left_cancel₀ hd_ne
          calc (12 * Complex.I * (y : ℂ) ^ 4 * (m2 : ℂ)) *
                (-((t : ℂ)) * ((y : ℂ) * (w : ℂ) *
                    (-(2 * (Real.pi : ℂ) * Complex.I / -(y : ℂ) ^ 2) * m1) +
                  ((y : ℂ) * (w : ℂ)) ^ 2 / 2 *
                    (-(2 * (Real.pi : ℂ) * Complex.I / (-Complex.I * (y : ℂ) ^ 3)) * (m2 : ℂ)) +
                  ((y : ℂ) * (w : ℂ)) ^ 3 / 6 *
                    (-(2 * (Real.pi : ℂ) * Complex.I / (y : ℂ) ^ 4) * (m3 : ℂ))) +
                  θ w * (-3 * (Real.pi : ℂ) * ((t : ℂ) * (m2 : ℂ) / (y : ℂ))) * (w : ℂ) ^ 4)
              = -(24 * (Real.pi : ℂ) * (t : ℂ) * (y : ℂ) ^ 3 * (w : ℂ) * (m2 : ℂ) * m1 *
                  Complex.I ^ 2) -
                12 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ) ^ 3 * (w : ℂ) ^ 2 *
                  (m2 : ℂ) ^ 2 +
                4 * (Real.pi : ℂ) * (t : ℂ) * (y : ℂ) ^ 3 * (w : ℂ) ^ 3 * (m2 : ℂ) * (m3 : ℂ) *
                  Complex.I ^ 2 -
                36 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ) ^ 3 * (w : ℂ) ^ 4 *
                  (m2 : ℂ) ^ 2 * θ w := by
                field_simp [hy_ne, hI, hm2_ne]
                ring
            _ = (12 * Complex.I * (y : ℂ) ^ 4 * (m2 : ℂ)) *
                (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * ((y : ℂ) * (w : ℂ)) *
                    (m1 / -(y : ℂ) ^ 2) -
                  (Real.pi : ℂ) * ((t : ℂ) * (m2 : ℂ) / (y : ℂ)) * (w : ℂ) ^ 2 *
                    (1 + 2 * Complex.I * -((m3 : ℂ) / (6 * (m2 : ℂ))) * (w : ℂ) +
                      3 * θ w * (w : ℂ) ^ 2)) := by
                field_simp [hy_ne, hI, hm2_ne]
                ring

/-- Uniform fourth-order horizontal Taylor expansion of the Dedekind eta ratio
$(\eta(y w + i y)^t)^{-1} / (\eta(i y)^t)^{-1}$ on $[-1/3, 1/3]$ with a continuous remainder
function $\theta : \mathbb{R} \to \mathbb{C}$ satisfying $\|\theta(w)\| \le 1$ on $[-1/3, 1/3]$. -/
theorem exists_eta_ratio_taylor_expansion_continuous (t : ℕ) (ht : 1 ≤ t) {y : ℝ} (hy0 : 0 < y)
    (hy : y ≤ 1 / 10) :
    ∃ ξ : ℝ, ∃ θ : ℝ → ℂ, |ξ| < 1 ∧ ContinuousOn θ (Icc (-1 / 3 : ℝ) (1 / 3)) ∧
      (∀ w ∈ Icc (-1 / 3 : ℝ) (1 / 3), ‖θ w‖ ≤ 1) ∧
      ∀ w ∈ Icc (-1 / 3 : ℝ) (1 / 3),
        (ModularForm.eta ((y * w : ℂ) + Complex.I * (y : ℂ)) ^ t)⁻¹ /
          (ModularForm.eta (Complex.I * (y : ℂ)) ^ t)⁻¹ =
        Complex.exp
          (2 * Real.pi * Complex.I * (t : ℂ) * (y * w : ℂ) *
              (mu 1 (Complex.I * (y : ℂ)) / (Complex.I * (y : ℂ)) ^ 2) -
            Real.pi * (((t : ℝ) * (mu 2 (Complex.I * (y : ℂ))).re / y : ℝ) : ℂ) *
              (w : ℂ) ^ 2 * (1 + 2 * Complex.I * (ξ : ℂ) * (w : ℂ) + 3 * θ w * (w : ℂ) ^ 2)) :=
  exists_eta_ratio_taylor_expansion_continuous_of_le_nine_fiftieths t ht hy0
    (hy.trans (by norm_num))

/-- Pointwise fourth-order horizontal Taylor expansion of the Dedekind eta ratio
$(\eta(y w + i y)^t)^{-1} / (\eta(i y)^t)^{-1}$ for $t \ge 1$, $0 < y \le 1/10$, and
$w \in [-1/3, 1/3]$. -/
theorem exists_eta_ratio_taylor_expansion (t : ℕ) (ht : 1 ≤ t) {y : ℝ} (hy0 : 0 < y)
    (hy : y ≤ 1 / 10) {w : ℝ} (hw : |w| ≤ 1 / 3) :
    ∃ ξ : ℝ, ∃ θ : ℂ, |ξ| < 1 ∧ ‖θ‖ ≤ 1 ∧
      (ModularForm.eta ((y * w : ℂ) + Complex.I * (y : ℂ)) ^ t)⁻¹ /
        (ModularForm.eta (Complex.I * (y : ℂ)) ^ t)⁻¹ =
      Complex.exp
        (2 * Real.pi * Complex.I * (t : ℂ) * (y * w : ℂ) *
            (mu 1 (Complex.I * (y : ℂ)) / (Complex.I * (y : ℂ)) ^ 2) -
          Real.pi * (((t : ℝ) * (mu 2 (Complex.I * (y : ℂ))).re / y : ℝ) : ℂ) *
            (w : ℂ) ^ 2 * (1 + 2 * Complex.I * (ξ : ℂ) * (w : ℂ) + 3 * θ * (w : ℂ) ^ 2)) := by
  obtain ⟨ξ, θ, hξ, _, hθ, heq⟩ := exists_eta_ratio_taylor_expansion_continuous t ht hy0 hy
  have hw_mem : w ∈ Icc (-1 / 3 : ℝ) (1 / 3) := by
    obtain ⟨h1, h2⟩ := abs_le.mp hw
    exact ⟨by linarith, h2⟩
  exact ⟨ξ, θ w, hξ, hθ w hw_mem, heq w hw_mem⟩

end Papers.arxiv_2607_09159
