module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Dmitrishin, Daniel Gray, Alexander
   Stokolos, "Reciprocal Polynomials with Zeros on the Unit Circle and Derivatives of Chebyshev
   Polynomials of the Second Kind", arXiv:2602.19132, https://arxiv.org/abs/2602.19132. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19132.MainIdentities

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Chebyshev-II Expansions of Chebyshev-II Derivatives ($s$ General and $s = 1, 2, 3$)

This module formalizes the first half of Section 6 ("Representation of derivatives of the
Chebyshev polynomial of the second kind in terms of Chebyshev polynomials of the second kind")
and the closing abstract display formula of Dmitrishin, Gray, and Stokolos, *Reciprocal Polynomials
with Zeros on the Unit Circle and Derivatives of Chebyshev Polynomials of the Second Kind*
(`arXiv:2602.19132v1`), in Lean with standard axioms:

1. **General Chebyshev-II expansion of $(1 - z^2)^s U_N^{(s)}(z)$**: polynomial identities over
   `ℝ[X]` and `ℂ[X]` in both binomial and factorial forms, together with pointwise rational
   identities over `ℂ` (`z^2 ≠ 1`) and `ℝ` (`x^2 ≠ 1`) proved from the antisymmetric Joukowsky
   multiplier identity via half-angle unit-circle evaluation.
2. **Low-order derivative specializations ($s = 1, 2, 3$)**: closed-form polynomial and pointwise
   rational identities expressing $U_N'(z)$, $U_N''(z)$, and $U_N^{(3)}(z)$ as $(1 - z^2)^{-s}$
   times explicit linear combinations of shifted Chebyshev polynomials of the second kind.

## Main declarations

* `Papers.arxiv_2602_19132.one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU`,
  `Papers.arxiv_2602_19132.one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU_complex`,
  `Papers.arxiv_2602_19132.one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU_factorial`,
  `Papers.arxiv_2602_19132.eval_iterate_derivative_chebyshevU_eq_div_one_sub_sq_pow`,
  `Papers.arxiv_2602_19132.eval_real_iterate_derivative_chebyshevU_eq_div_one_sub_sq_pow`
* `Papers.arxiv_2602_19132.two_mul_one_sub_X_sq_mul_derivative_chebyshevU`,
  `Papers.arxiv_2602_19132.eval_derivative_chebyshevU_eq_div_one_sub_sq`,
  `Papers.arxiv_2602_19132.four_mul_one_sub_X_sq_sq_mul_second_derivative_chebyshevU`,
  `Papers.arxiv_2602_19132.eval_second_derivative_chebyshevU_eq_div_one_sub_sq_sq`,
  `Papers.arxiv_2602_19132.eight_mul_one_sub_X_sq_cube_mul_third_derivative_chebyshevU`,
  `Papers.arxiv_2602_19132.eval_third_derivative_chebyshevU_eq_div_one_sub_sq_cube`

## Source correspondence

* `main.tex` (`arXiv:2602.19132v1`), Abstract (line 53) and
  Section 6 (lines 585–646):
  - `\label{thm5}`, Eq. `\label{eqn10}`, line 622, and Abstract line 53 (lines 589–624):
    `one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU`,
    `one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU_complex`,
    `one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU_factorial`,
    `eval_iterate_derivative_chebyshevU_eq_div_one_sub_sq_pow`,
    `eval_real_iterate_derivative_chebyshevU_eq_div_one_sub_sq_pow`.
  - Specializations 1–3 ($s = 1, 2, 3$, lines 628–645):
    `two_mul_one_sub_X_sq_mul_derivative_chebyshevU`,
    `two_mul_one_sub_X_sq_mul_derivative_chebyshevU_complex`,
    `eval_derivative_chebyshevU_eq_div_one_sub_sq`,
    `eval_real_derivative_chebyshevU_eq_div_one_sub_sq`,
    `four_mul_one_sub_X_sq_sq_mul_second_derivative_chebyshevU`,
    `four_mul_one_sub_X_sq_sq_mul_second_derivative_chebyshevU_complex`,
    `eval_second_derivative_chebyshevU_eq_div_one_sub_sq_sq`,
    `eval_real_second_derivative_chebyshevU_eq_div_one_sub_sq_sq`,
    `eight_mul_one_sub_X_sq_cube_mul_third_derivative_chebyshevU`,
    `eight_mul_one_sub_X_sq_cube_mul_third_derivative_chebyshevU_complex`,
    `eval_third_derivative_chebyshevU_eq_div_one_sub_sq_cube`,
    `eval_real_third_derivative_chebyshevU_eq_div_one_sub_sq_cube`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_19132

open Finset Polynomial
open scoped Nat Polynomial

/-! ### 1. General Chebyshev-II Expansion of $(1 - X^2)^s U_N^{(s)}(X)$ -/

private lemma cast_fac_ne_zero_real (n : ℕ) : ((n ! : ℕ) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private lemma map_iterate_derivative_ofReal (k : ℕ) (p : ℝ[X]) :
    Polynomial.map (algebraMap ℝ ℂ) (Polynomial.derivative^[k] p) =
      Polynomial.derivative^[k] (p.map (algebraMap ℝ ℂ)) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, ← Polynomial.derivative_map, ← Function.iterate_succ_apply]

private lemma eval_map_ofReal_eq (P : ℝ[X]) (x : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [eval_add, hp, hq]
  | monomial n a => simp [eval_monomial, Complex.coe_algebraMap]

private lemma poly_eq_of_eval_cos_eq_on_Ioo {P Q : ℝ[X]}
    (h : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, P.eval (Real.cos θ) = Q.eval (Real.cos θ)) :
    P = Q := by
  by_contra hne
  have hdiff : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsub : Real.cos '' Set.Ioo (0 : ℝ) Real.pi ⊆ ↑(P - Q).roots.toFinset := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hdiff, IsRoot.def, eval_sub, h θ hθ,
      sub_self]
  have hinj : Set.InjOn Real.cos (Set.Ioo 0 Real.pi) :=
    (Real.strictAntiOn_cos.mono Set.Ioo_subset_Icc_self).injOn
  exact ((Set.Ioo_infinite Real.pi_pos).image hinj)
    ((P - Q).roots.toFinset.finite_toSet.subset hsub)

private lemma one_sub_X_pow_mul_chebyshevDerivJoukowsky {N s : ℕ} (hs : s ≤ N) :
    C ((2 : ℝ)⁻¹ ^ s / (s ! : ℝ)) * (1 - X) ^ (2 * s + 1) * chebyshevDerivJoukowsky N s =
      ∑ j ∈ Finset.range (s + 1),
        C ((-1 : ℝ) ^ j * (((N - j).choose (N - s) * (N + s + 1).choose j : ℕ) : ℝ)) *
          (X ^ j - X ^ (N + s + 1 - j)) := by
  have hch : (N.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hs).ne'
  have hcN : (N.choose s : ℝ) * (s ! : ℝ) * ((N - s)! : ℝ) = (N ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hs
  have hmul := congrArg (fun P : ℝ[X] ↦ C (N.choose s : ℝ) * P)
    (one_sub_X_pow_mul_normalizedJoukowskyPoly hs)
  rw [normalizedJoukowskyPoly_def,
    show C (N.choose s : ℝ) *
        ((1 - X) ^ (2 * s + 1) *
          (C ((2 : ℝ)⁻¹ ^ s * (((N - s)! : ℝ) / (N ! : ℝ))) * chebyshevDerivJoukowsky N s)) =
      C ((N.choose s : ℝ) * ((2 : ℝ)⁻¹ ^ s * (((N - s)! : ℝ) / (N ! : ℝ)))) *
        (1 - X) ^ (2 * s + 1) * chebyshevDerivJoukowsky N s by simp only [C_mul]; ring] at hmul
  conv_rhs at hmul => rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hch, C_1, one_mul]
  have hconst : (N.choose s : ℝ) * ((2 : ℝ)⁻¹ ^ s * (((N - s)! : ℝ) / (N ! : ℝ))) =
      (2 : ℝ)⁻¹ ^ s / (s ! : ℝ) := by
    field_simp [cast_fac_ne_zero_real]; rw [← hcN]; ring
  rw [hconst] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2; push_cast; ring

private lemma one_sub_exp_two_mul_I (θ : ℝ) :
    (1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I) ^ 2 =
      -2 * Complex.I * (Real.sin θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [Complex.exp_ofReal_mul_I]
  set c : ℂ := (Real.cos θ : ℂ)
  set sn : ℂ := (Real.sin θ : ℂ)
  have hcs : c ^ 2 + sn ^ 2 = 1 := by
    dsimp only [c, sn]
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  calc (1 : ℂ) - (c + sn * Complex.I) ^ 2
      = (c ^ 2 + sn ^ 2) - (c ^ 2 + 2 * c * sn * Complex.I + sn ^ 2 * Complex.I ^ 2) := by
        rw [hcs]; ring
    _ = 2 * sn ^ 2 - 2 * c * sn * Complex.I := by rw [Complex.I_sq]; ring
    _ = -2 * Complex.I * sn * (c + sn * Complex.I) := by
        calc 2 * sn ^ 2 - 2 * c * sn * Complex.I
            = -2 * sn ^ 2 * Complex.I ^ 2 - 2 * c * sn * Complex.I := by rw [Complex.I_sq]; ring
          _ = -2 * Complex.I * sn * (c + sn * Complex.I) := by ring

private lemma one_sub_exp_two_mul_I_pow (θ : ℝ) (s : ℕ) :
    ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I) ^ 2) ^ (2 * s + 1) =
      (-2 * Complex.I * (Real.sin θ : ℂ)) *
        ((-4 : ℂ) ^ s * (1 - (Real.cos θ : ℂ) ^ 2) ^ s) *
        Complex.exp ((θ : ℂ) * Complex.I) ^ (2 * s + 1) := by
  have hbase : (-2 * Complex.I * (Real.sin θ : ℂ)) ^ 2 = -4 * (1 - (Real.cos θ : ℂ) ^ 2) := by
    have hsin : (Real.sin θ : ℂ) ^ 2 = 1 - (Real.cos θ : ℂ) ^ 2 := by
      exact_mod_cast Real.sin_sq θ
    calc (-2 * Complex.I * (Real.sin θ : ℂ)) ^ 2
        = 4 * Complex.I ^ 2 * (Real.sin θ : ℂ) ^ 2 := by ring
      _ = -4 * (1 - (Real.cos θ : ℂ) ^ 2) := by rw [Complex.I_sq, hsin]; ring
  rw [one_sub_exp_two_mul_I, mul_pow, pow_succ', pow_mul, hbase, mul_pow]

private lemma exp_sq_pow_sub_exp_sq_pow {N s j : ℕ} (hs : s ≤ N) (hj : j ≤ s) (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I) ^ 2) ^ j -
        (Complex.exp ((θ : ℂ) * Complex.I) ^ 2) ^ (N + s + 1 - j) =
      (-2 * Complex.I * (Real.sin θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ^ (N + s + 1)) *
        (((Polynomial.Chebyshev.U ℝ ((N + s - 2 * j : ℕ) : ℤ)).eval (Real.cos θ) : ℝ) : ℂ) := by
  set w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set m : ℕ := N + s - 2 * j
  have hm1 : 2 * j + (m + 1) = N + s + 1 := by omega
  have hm2 : 2 * (N + s + 1 - j) = (N + s + 1) + (m + 1) := by omega
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have h1 : (w ^ 2) ^ j = w ^ (N + s + 1) * (w⁻¹) ^ (m + 1) := by
    rw [← pow_mul, ← hm1, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hw0, one_pow, mul_one]
  have h2 : (w ^ 2) ^ (N + s + 1 - j) = w ^ (N + s + 1) * w ^ (m + 1) := by
    rw [← pow_mul, hm2, pow_add]
  have hdiff : (w⁻¹) ^ (m + 1) - w ^ (m + 1) =
      -2 * Complex.I * (Real.sin ((((m : ℤ) + 1) : ℝ) * θ) : ℂ) := by
    have hwm : w ^ (m + 1) =
        (Real.cos ((((m : ℤ) + 1) : ℝ) * θ) : ℂ) +
          (Real.sin ((((m : ℤ) + 1) : ℝ) * θ) : ℂ) * Complex.I := by
      dsimp only [w]
      rw [← Complex.exp_nat_mul,
        show ((m + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
          (((((m : ℤ) + 1) : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I]
    have hwinv : (w⁻¹) ^ (m + 1) =
        (Real.cos ((((m : ℤ) + 1) : ℝ) * θ) : ℂ) -
          (Real.sin ((((m : ℤ) + 1) : ℝ) * θ) : ℂ) * Complex.I := by
      dsimp only [w]
      rw [← Complex.exp_neg, ← Complex.exp_nat_mul,
        show ((m + 1 : ℕ) : ℂ) * -((θ : ℂ) * Complex.I) =
          ((-((((m : ℤ) + 1) : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hwm, hwinv]; ring
  have hU : Real.sin ((((m : ℤ) + 1) : ℝ) * θ) =
      (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos θ) * Real.sin θ :=
    (Polynomial.Chebyshev.U_real_cos θ (m : ℤ)).symm
  rw [h1, h2, ← mul_sub, hdiff, hU]
  push_cast; ring

/-- **Chebyshev-II Expansion of Derivatives of Chebyshev-II Polynomials**: for `s ≤ N`,
$$\frac{2^s}{s!} (1 - X^2)^s U_N^{(s)}(X)
  = (-1)^s \sum_{j = 0}^s (-1)^j \binom{N - j}{N - s} \binom{N + s + 1}{j} U_{N + s - 2j}(X).$$ -/
theorem one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU {N s : ℕ} (hs : s ≤ N) :
    C ((2 : ℝ) ^ s / (s ! : ℝ)) * (1 - X ^ 2) ^ s *
        Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ)) =
      C ((-1 : ℝ) ^ s) *
        ∑ j ∈ Finset.range (s + 1),
          C ((-1 : ℝ) ^ j * (((N - j).choose (N - s) * (N + s + 1).choose j : ℕ) : ℝ)) *
            Polynomial.Chebyshev.U ℝ ((N + s - 2 * j : ℕ) : ℤ) := by
  refine poly_eq_of_eval_cos_eq_on_Ioo fun θ hθ ↦ ?_
  set w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hfac_ne : -2 * Complex.I * (Real.sin θ : ℂ) * w ^ (N + s + 1) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) ?_)
      (pow_ne_zero _ hw0)
    exact Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  have hw_arg : (w + w⁻¹) / 2 = (Real.cos θ : ℂ) := by
    have hinv : w⁻¹ = Complex.exp (-(θ : ℂ) * Complex.I) := by
      dsimp only [w]; rw [← Complex.exp_neg, neg_mul]
    rw [hinv, ← Complex.cos, Complex.ofReal_cos]
  have hevU : (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (N : ℤ))).eval
        (Real.cos θ : ℂ) =
      (((Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).eval (Real.cos θ) : ℝ) :
        ℂ) := by
    rw [← Polynomial.Chebyshev.map_U (algebraMap ℝ ℂ), ← map_iterate_derivative_ofReal,
      eval_map_ofReal_eq]
  have haev := congrArg (aeval (w ^ 2)) (one_sub_X_pow_mul_chebyshevDerivJoukowsky hs)
  simp only [map_mul, map_sub, map_pow, map_one, map_sum, aeval_C, aeval_X, Complex.coe_algebraMap,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast,
    Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_ofNat] at haev
  rw [eval_sq_chebyshevDerivJoukowsky hs hw0, hw_arg, hevU, one_sub_exp_two_mul_I_pow] at haev
  have hlhs : ((2 : ℂ)⁻¹ ^ s / (s ! : ℂ)) *
        ((-2 * Complex.I * (Real.sin θ : ℂ)) *
          ((-4 : ℂ) ^ s * (1 - (Real.cos θ : ℂ) ^ 2) ^ s) * w ^ (2 * s + 1)) *
        (w ^ (N - s) *
          (((Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).eval
            (Real.cos θ) : ℝ) : ℂ)) =
      (-2 * Complex.I * (Real.sin θ : ℂ) * w ^ (N + s + 1)) *
        ((-1 : ℂ) ^ s * ((2 : ℂ) ^ s / (s ! : ℂ)) * (1 - (Real.cos θ : ℂ) ^ 2) ^ s *
          (((Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).eval
            (Real.cos θ) : ℝ) : ℂ)) := by
    have hw_exp : w ^ (2 * s + 1) * w ^ (N - s) = w ^ (N + s + 1) := by
      rw [← pow_add, show 2 * s + 1 + (N - s) = N + s + 1 by omega]
    have hpow2 : (2⁻¹ : ℂ) ^ s * (-4 : ℂ) ^ s = (-1 : ℂ) ^ s * (2 : ℂ) ^ s := by
      rw [← mul_pow, ← mul_pow]; norm_num
    calc ((2⁻¹ : ℂ) ^ s / (s ! : ℂ)) *
            ((-2 * Complex.I * (Real.sin θ : ℂ)) *
              ((-4 : ℂ) ^ s * (1 - (Real.cos θ : ℂ) ^ 2) ^ s) * w ^ (2 * s + 1)) *
            (w ^ (N - s) *
              (((Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).eval
                (Real.cos θ) : ℝ) : ℂ))
        = (-2 * Complex.I * (Real.sin θ : ℂ) * (w ^ (2 * s + 1) * w ^ (N - s))) *
            (((2⁻¹ : ℂ) ^ s * (-4 : ℂ) ^ s) / (s ! : ℂ) * (1 - (Real.cos θ : ℂ) ^ 2) ^ s *
              (((Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).eval
                (Real.cos θ) : ℝ) : ℂ)) := by ring
      _ = (-2 * Complex.I * (Real.sin θ : ℂ) * w ^ (N + s + 1)) *
            ((-1 : ℂ) ^ s * ((2 : ℂ) ^ s / (s ! : ℂ)) * (1 - (Real.cos θ : ℂ) ^ 2) ^ s *
              (((Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).eval
                (Real.cos θ) : ℝ) : ℂ)) := by rw [hw_exp, hpow2]; ring
  have hrhs : ∑ x ∈ Finset.range (s + 1),
        (-1 : ℂ) ^ x * (((N - x).choose (N - s) * (N + s + 1).choose x : ℕ) : ℂ) *
          ((w ^ 2) ^ x - (w ^ 2) ^ (N + s + 1 - x)) =
      (-2 * Complex.I * (Real.sin θ : ℂ) * w ^ (N + s + 1)) *
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℂ) ^ j * (((N - j).choose (N - s) * (N + s + 1).choose j : ℕ) : ℂ) *
            (((Polynomial.Chebyshev.U ℝ ((N + s - 2 * j : ℕ) : ℤ)).eval (Real.cos θ) : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [exp_sq_pow_sub_exp_sq_pow hs (by omega : j ≤ s) θ]
    ring
  rw [hlhs, hrhs] at haev
  have hcancel := mul_left_cancel₀ hfac_ne haev
  have hsign : (-1 : ℂ) ^ s * (-1 : ℂ) ^ s = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hcancel' : ((2 : ℂ) ^ s / (s ! : ℂ)) * (1 - (Real.cos θ : ℂ) ^ 2) ^ s *
        (((Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).eval
          (Real.cos θ) : ℝ) : ℂ) =
      (-1 : ℂ) ^ s *
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℂ) ^ j * (((N - j).choose (N - s) * (N + s + 1).choose j : ℕ) : ℂ) *
            (((Polynomial.Chebyshev.U ℝ ((N + s - 2 * j : ℕ) : ℤ)).eval (Real.cos θ) : ℝ) : ℂ) := by
    linear_combination (-1 : ℂ) ^ s * hcancel -
      (((2 : ℂ) ^ s / (s ! : ℂ)) * (1 - (Real.cos θ : ℂ) ^ 2) ^ s *
        (((Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).eval
          (Real.cos θ) : ℝ) : ℂ)) * hsign
  apply Complex.ofReal_injective
  simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C, eval_finsetSum,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_sum,
    Complex.ofReal_neg]
  exact hcancel'

/-- Complex polynomial version of the Chebyshev-II expansion of `U_N^{(s)}` (`s ≤ N`). -/
theorem one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU_complex {N s : ℕ} (hs : s ≤ N) :
    C ((2 : ℂ) ^ s / (s ! : ℂ)) * (1 - X ^ 2) ^ s *
        Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (N : ℤ)) =
      C ((-1 : ℂ) ^ s) *
        ∑ j ∈ Finset.range (s + 1),
          C ((-1 : ℂ) ^ j * (((N - j).choose (N - s) * (N + s + 1).choose j : ℕ) : ℂ)) *
            Polynomial.Chebyshev.U ℂ ((N + s - 2 * j : ℕ) : ℤ) := by
  have h := congrArg (Polynomial.map (algebraMap ℝ ℂ))
    (one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU hs)
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_sum, map_iterate_derivative_ofReal,
    Polynomial.Chebyshev.map_U, Complex.coe_algebraMap] at h
  push_cast at h ⊢
  exact h

private lemma factorial_coeff_chebyshevU_expansion {N s j : ℕ} (hs : s ≤ N) (hj : j ≤ s) :
    ((s ! : ℝ) / (2 : ℝ) ^ s) * (-1 : ℝ) ^ s * (-1 : ℝ) ^ j *
        (((N - j).choose (N - s) * (N + s + 1).choose j : ℕ) : ℝ) =
      (-1 : ℝ) ^ s * (2 : ℝ)⁻¹ ^ s *
        ((((s ! * (N + s + 1)! : ℕ) : ℝ) / (((N - s)! : ℕ) : ℝ))) * (-1 : ℝ) ^ j *
        ((((N - j)! : ℕ) : ℝ) / (((j ! * (s - j)! * (N + s + 1 - j)! : ℕ) : ℝ))) := by
  have h2 : (2 : ℝ) ^ s ≠ 0 := pow_ne_zero _ two_ne_zero
  have hf1 := Nat.choose_mul_factorial_mul_factorial (by omega : N - s ≤ N - j)
  rw [show N - j - (N - s) = s - j by omega] at hf1
  have hc1 : (((N - j).choose (N - s) : ℝ) * (((N - s)! : ℕ) : ℝ) * (((s - j)! : ℕ) : ℝ)) =
      (((N - j)! : ℕ) : ℝ) := by exact_mod_cast hf1
  have hc2 : (((N + s + 1).choose j : ℝ) * ((j ! : ℕ) : ℝ) * (((N + s + 1 - j)! : ℕ) : ℝ)) =
      (((N + s + 1)! : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ N + s + 1)
  rw [inv_pow]
  push_cast
  field_simp [cast_fac_ne_zero_real, h2]
  rw [← hc1, ← hc2]
  ring

/-- Factorial polynomial form of the Chebyshev-II expansion of `(1 - X^2)^s U_N^{(s)}(X)`
(`s ≤ N`). -/
theorem one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU_factorial {N s : ℕ} (hs : s ≤ N) :
    (1 - X ^ 2) ^ s * Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ)) =
      C ((-1 : ℝ) ^ s * (2 : ℝ)⁻¹ ^ s *
          ((((s ! * (N + s + 1)! : ℕ) : ℝ) / (((N - s)! : ℕ) : ℝ)))) *
        ∑ j ∈ Finset.range (s + 1),
          C ((-1 : ℝ) ^ j *
              ((((N - j)! : ℕ) : ℝ) / (((j ! * (s - j)! * (N + s + 1 - j)! : ℕ) : ℝ)))) *
            Polynomial.Chebyshev.U ℝ ((N + s - 2 * j : ℕ) : ℤ) := by
  have h2 : (2 : ℝ) ^ s ≠ 0 := pow_ne_zero _ two_ne_zero
  have hmul := congrArg (fun P : ℝ[X] ↦ C ((s ! : ℝ) / (2 : ℝ) ^ s) * P)
    (one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU hs)
  have hcancel : ((s ! : ℝ) / (2 : ℝ) ^ s) * ((2 : ℝ) ^ s / (s ! : ℝ)) = 1 := by
    field_simp [cast_fac_ne_zero_real s, h2]
  have hlhs : C ((s ! : ℝ) / (2 : ℝ) ^ s) *
      (C ((2 : ℝ) ^ s / (s ! : ℝ)) * (1 - X ^ 2) ^ s *
        Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))) =
      (1 - X ^ 2) ^ s * Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ)) := by
    rw [← mul_assoc, ← mul_assoc, ← C_mul, hcancel, C_1, one_mul]
  rw [hlhs, ← mul_assoc, ← C_mul, Finset.mul_sum] at hmul
  rw [hmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  simp only [← mul_assoc, ← C_mul]
  congr 2
  exact factorial_coeff_chebyshevU_expansion (j := j) hs (Nat.lt_succ_iff.mp hj)

/-- **Pointwise Rational Chebyshev-II Expansion of $U_N^{(s)}(z)$ over `ℂ`**: for `s ≤ N` and
`z : ℂ` with `z ^ 2 ≠ 1`,
$$U_N^{(s)}(z) = (-1)^s 2^{-s} \frac{s! (N + s + 1)!}{(N - s)!} \frac{1}{(1 - z^2)^s}
  \sum_{j = 0}^s (-1)^j \frac{(N - j)!}{j! (s - j)! (N + s + 1 - j)!} U_{N + s - 2j}(z).$$ -/
theorem eval_iterate_derivative_chebyshevU_eq_div_one_sub_sq_pow {N s : ℕ} (hs : s ≤ N)
    {z : ℂ} (hz : z ^ 2 ≠ 1) :
    (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (N : ℤ))).eval z =
      (-1 : ℂ) ^ s * (2 : ℂ)⁻¹ ^ s *
        ((((s ! * (N + s + 1)! : ℕ) : ℂ) / (((N - s)! : ℕ) : ℂ))) *
        (1 / (1 - z ^ 2) ^ s) *
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℂ) ^ j *
            ((((N - j)! : ℕ) : ℂ) / (((j ! * (s - j)! * (N + s + 1 - j)! : ℕ) : ℂ))) *
            (Polynomial.Chebyshev.U ℂ ((N + s - 2 * j : ℕ) : ℤ)).eval z := by
  have h1z : (1 - z ^ 2) ^ s ≠ 0 := pow_ne_zero s (sub_ne_zero.mpr hz.symm)
  have hmap := congrArg (fun P : ℝ[X] ↦ (P.map (algebraMap ℝ ℂ)).eval z)
    (one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU_factorial hs)
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_sum, map_iterate_derivative_ofReal,
    Polynomial.Chebyshev.map_U, Complex.coe_algebraMap, eval_mul, eval_pow, eval_sub, eval_one,
    eval_X, eval_C, eval_finsetSum] at hmap
  apply mul_left_cancel₀ h1z
  push_cast at hmap ⊢
  rw [hmap]
  field_simp [h1z]

/-- Pointwise rational Chebyshev-II expansion of `U_N^{(s)}(x)` over `ℝ` (`s ≤ N`, `x ^ 2 ≠ 1`). -/
theorem eval_real_iterate_derivative_chebyshevU_eq_div_one_sub_sq_pow {N s : ℕ} (hs : s ≤ N)
    {x : ℝ} (hx : x ^ 2 ≠ 1) :
    (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).eval x =
      (-1 : ℝ) ^ s * (2 : ℝ)⁻¹ ^ s *
        ((((s ! * (N + s + 1)! : ℕ) : ℝ) / (((N - s)! : ℕ) : ℝ))) *
        (1 / (1 - x ^ 2) ^ s) *
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ j *
            ((((N - j)! : ℕ) : ℝ) / (((j ! * (s - j)! * (N + s + 1 - j)! : ℕ) : ℝ))) *
            (Polynomial.Chebyshev.U ℝ ((N + s - 2 * j : ℕ) : ℤ)).eval x := by
  have h1x : (1 - x ^ 2) ^ s ≠ 0 := pow_ne_zero s (sub_ne_zero.mpr hx.symm)
  have hev := congrArg (Polynomial.eval x)
    (one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU_factorial hs)
  simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C, eval_finsetSum] at hev
  apply mul_left_cancel₀ h1x
  rw [hev]
  field_simp [h1x]

/-! ### 2. Low-Order Derivative Specializations ($s = 1, 2, 3$) -/

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num [Nat.choose]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hf := Nat.choose_mul_factorial_mul_factorial hn
    have hfac : (2 + k)! = (2 + k) * (2 + k - 1) * (2 + k - 2)! := by
      rw [show 2 + k - 1 = k + 1 by omega, show 2 + k - 2 = k by omega,
        show 2 + k = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [show 2! = 2 by decide, hfac] at hf
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _)
      (by linarith : (2 * (2 + k).choose 2) * (2 + k - 2)! = ((2 + k) * (2 + k - 1)) * (2 + k - 2)!)

private lemma six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  rcases lt_or_ge n 3 with hn | hn
  · interval_cases n <;> norm_num [Nat.choose]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hf := Nat.choose_mul_factorial_mul_factorial hn
    have hfac : (3 + k)! = (3 + k) * (3 + k - 1) * (3 + k - 2) * (3 + k - 3)! := by
      rw [show 3 + k - 1 = k + 2 by omega, show 3 + k - 2 = k + 1 by omega,
        show 3 + k - 3 = k by omega, show 3 + k = (k + 2) + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [show 3! = 6 by decide, hfac] at hf
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _)
      (by linarith : (6 * (3 + k).choose 3) * (3 + k - 3)! =
        ((3 + k) * (3 + k - 1) * (3 + k - 2)) * (3 + k - 3)!)

/-- First-derivative Chebyshev-II identity (`s = 1`, `1 ≤ N`) in `ℝ[X]`:
$$2 (1 - X^2) U_N'(X) = (N + 2) U_{N - 1}(X) - N U_{N + 1}(X).$$ -/
theorem two_mul_one_sub_X_sq_mul_derivative_chebyshevU {N : ℕ} (hN : 1 ≤ N) :
    2 * (1 - X ^ 2) * (Polynomial.Chebyshev.U ℝ (N : ℤ)).derivative =
      C ((N + 2 : ℕ) : ℝ) * Polynomial.Chebyshev.U ℝ ((N - 1 : ℕ) : ℤ) -
        C (N : ℝ) * Polynomial.Chebyshev.U ℝ ((N + 1 : ℕ) : ℤ) := by
  have h := one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU (s := 1) hN
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, Function.iterate_one, pow_zero,
    Nat.sub_zero, Nat.choose_zero_right, mul_one, mul_zero, one_mul, Nat.choose_self,
    Nat.choose_one_right] at h
  rw [← Nat.choose_symm (by omega : N - 1 ≤ N), show N - (N - 1) = 1 by omega,
    Nat.choose_one_right, show N + 1 + 1 = N + 2 by omega, show N + 1 - 2 = N - 1 by omega,
    C_ofNat] at h
  simp only [C_neg, C_1, C_mul] at h
  linear_combination h

/-- Complex polynomial version of the `s = 1` Chebyshev-II derivative identity (`1 ≤ N`). -/
theorem two_mul_one_sub_X_sq_mul_derivative_chebyshevU_complex {N : ℕ} (hN : 1 ≤ N) :
    2 * (1 - X ^ 2) * (Polynomial.Chebyshev.U ℂ (N : ℤ)).derivative =
      C ((N + 2 : ℕ) : ℂ) * Polynomial.Chebyshev.U ℂ ((N - 1 : ℕ) : ℤ) -
        C (N : ℂ) * Polynomial.Chebyshev.U ℂ ((N + 1 : ℕ) : ℤ) := by
  have h := congrArg (Polynomial.map (algebraMap ℝ ℂ))
    (two_mul_one_sub_X_sq_mul_derivative_chebyshevU hN)
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_ofNat, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, ← Polynomial.derivative_map,
    Polynomial.Chebyshev.map_U, Complex.coe_algebraMap] at h
  push_cast at h ⊢
  exact h

/-- Pointwise rational form of the `s = 1` Chebyshev-II derivative identity over `ℂ`
(`1 ≤ N`, `z ^ 2 ≠ 1`):
$$U_N'(z) = \frac{1}{2} \frac{1}{1 - z^2} \big((N + 2) U_{N - 1}(z) - N U_{N + 1}(z)\big).$$ -/
theorem eval_derivative_chebyshevU_eq_div_one_sub_sq {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hz : z ^ 2 ≠ 1) :
    (Polynomial.Chebyshev.U ℂ (N : ℤ)).derivative.eval z =
      (1 / 2 : ℂ) * (1 / (1 - z ^ 2)) *
        (((N + 2 : ℕ) : ℂ) * (Polynomial.Chebyshev.U ℂ ((N - 1 : ℕ) : ℤ)).eval z -
          (N : ℂ) * (Polynomial.Chebyshev.U ℂ ((N + 1 : ℕ) : ℤ)).eval z) := by
  have h1z : (2 : ℂ) * (1 - z ^ 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (sub_ne_zero.mpr hz.symm)
  have hev := congrArg (Polynomial.eval z)
    (two_mul_one_sub_X_sq_mul_derivative_chebyshevU_complex hN)
  simp only [eval_mul, eval_sub, eval_ofNat, eval_one, eval_pow, eval_X, eval_C] at hev
  apply mul_left_cancel₀ h1z
  rw [hev]
  field_simp [sub_ne_zero.mpr hz.symm]

/-- Pointwise rational form of the `s = 1` Chebyshev-II derivative identity over `ℝ`
(`1 ≤ N`, `x ^ 2 ≠ 1`). -/
theorem eval_real_derivative_chebyshevU_eq_div_one_sub_sq {N : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (hx : x ^ 2 ≠ 1) :
    (Polynomial.Chebyshev.U ℝ (N : ℤ)).derivative.eval x =
      (1 / 2 : ℝ) * (1 / (1 - x ^ 2)) *
        (((N + 2 : ℕ) : ℝ) * (Polynomial.Chebyshev.U ℝ ((N - 1 : ℕ) : ℤ)).eval x -
          (N : ℝ) * (Polynomial.Chebyshev.U ℝ ((N + 1 : ℕ) : ℤ)).eval x) := by
  have h1x : (2 : ℝ) * (1 - x ^ 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx.symm)
  have hev := congrArg (Polynomial.eval x)
    (two_mul_one_sub_X_sq_mul_derivative_chebyshevU hN)
  simp only [eval_mul, eval_sub, eval_ofNat, eval_one, eval_pow, eval_X, eval_C] at hev
  apply mul_left_cancel₀ h1x
  rw [hev]
  field_simp [sub_ne_zero.mpr hx.symm]

/-- Second-derivative Chebyshev-II identity (`s = 2`, `2 ≤ N`) in `ℝ[X]`:
$$4 (1 - X^2)^2 U_N''(X)
  = (N + 3)(N + 2) U_{N - 2}(X) - 2 (N + 3)(N - 1) U_N(X) + N (N - 1) U_{N + 2}(X).$$ -/
theorem four_mul_one_sub_X_sq_sq_mul_second_derivative_chebyshevU {N : ℕ} (hN : 2 ≤ N) :
    4 * (1 - X ^ 2) ^ 2 * Polynomial.derivative^[2] (Polynomial.Chebyshev.U ℝ (N : ℤ)) =
      C (((N + 3) * (N + 2) : ℕ) : ℝ) * Polynomial.Chebyshev.U ℝ ((N - 2 : ℕ) : ℤ) -
        C ((2 * (N + 3) * (N - 1) : ℕ) : ℝ) * Polynomial.Chebyshev.U ℝ (N : ℤ) +
        C ((N * (N - 1) : ℕ) : ℝ) * Polynomial.Chebyshev.U ℝ ((N + 2 : ℕ) : ℤ) := by
  have h := congrArg (fun P : ℝ[X] ↦ (2 : ℝ[X]) * P)
    (one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU (s := 2) hN)
  rw [show 2 ! = 2 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  have hc0 : 2 * (N.choose (N - 2) * (N + 3).choose 0) = N * (N - 1) := by
    rw [Nat.choose_zero_right, mul_one, ← Nat.choose_symm (by omega : N - 2 ≤ N),
      show N - (N - 2) = 2 by omega, two_mul_choose_two]
  have hc1 : 2 * ((N - 1).choose (N - 2) * (N + 3).choose 1) = 2 * (N + 3) * (N - 1) := by
    rw [Nat.choose_one_right, ← Nat.choose_symm (by omega : N - 2 ≤ N - 1),
      show N - 1 - (N - 2) = 1 by omega, Nat.choose_one_right]; ring
  have hc2 : 2 * ((N - 2).choose (N - 2) * (N + 3).choose 2) = (N + 3) * (N + 2) := by
    rw [Nat.choose_self, one_mul, two_mul_choose_two, show N + 3 - 1 = N + 2 by omega]
  have hlhs : (2 : ℝ[X]) * (C ((2 : ℝ) ^ 2 / ((2 : ℕ) : ℝ)) * (1 - X ^ 2) ^ 2 *
        Polynomial.derivative^[2] (Polynomial.Chebyshev.U ℝ (N : ℤ))) =
      4 * (1 - X ^ 2) ^ 2 * Polynomial.derivative^[2] (Polynomial.Chebyshev.U ℝ (N : ℤ)) := by
    rw [show (2 : ℝ) ^ 2 / ((2 : ℕ) : ℝ) = 2 by norm_num, C_ofNat]; ring
  rw [hlhs, show (-1 : ℝ) ^ 2 = 1 by norm_num, C_1, one_mul, mul_add, mul_add,
    show N + 2 + 1 = N + 3 by omega, show N + 2 - 2 * 1 = N by omega,
    show N + 2 - 2 * 2 = N - 2 by omega] at h
  simp only [mul_zero, Nat.sub_zero] at h
  have ht0 : (2 : ℝ[X]) *
      (C ((-1 : ℝ) ^ 0 * ((N.choose (N - 2) * (N + 3).choose 0 : ℕ) : ℝ)) *
        Polynomial.Chebyshev.U ℝ ((N + 2 : ℕ) : ℤ)) =
      C ((N * (N - 1) : ℕ) : ℝ) * Polynomial.Chebyshev.U ℝ ((N + 2 : ℕ) : ℤ) := by
    rw [← hc0]; push_cast; simp only [pow_zero, one_mul, C_mul, C_ofNat]; ring
  have ht1 : (2 : ℝ[X]) *
      (C ((-1 : ℝ) ^ 1 * (((N - 1).choose (N - 2) * (N + 3).choose 1 : ℕ) : ℝ)) *
        Polynomial.Chebyshev.U ℝ ((N : ℕ) : ℤ)) =
      -C ((2 * (N + 3) * (N - 1) : ℕ) : ℝ) * Polynomial.Chebyshev.U ℝ (N : ℤ) := by
    rw [← hc1]; push_cast; simp only [pow_one, C_neg, C_1, C_mul, C_ofNat]; ring
  have ht2 : (2 : ℝ[X]) *
      (C ((1 : ℝ) * (((N - 2).choose (N - 2) * (N + 3).choose 2 : ℕ) : ℝ)) *
        Polynomial.Chebyshev.U ℝ ((N - 2 : ℕ) : ℤ)) =
      C (((N + 3) * (N + 2) : ℕ) : ℝ) * Polynomial.Chebyshev.U ℝ ((N - 2 : ℕ) : ℤ) := by
    rw [← hc2]; push_cast; simp only [one_mul, C_mul, C_ofNat]; ring
  rw [ht0, ht1, ht2] at h
  linear_combination h

/-- Complex polynomial version of the `s = 2` Chebyshev-II derivative identity (`2 ≤ N`). -/
theorem four_mul_one_sub_X_sq_sq_mul_second_derivative_chebyshevU_complex {N : ℕ} (hN : 2 ≤ N) :
    4 * (1 - X ^ 2) ^ 2 * Polynomial.derivative^[2] (Polynomial.Chebyshev.U ℂ (N : ℤ)) =
      C (((N + 3) * (N + 2) : ℕ) : ℂ) * Polynomial.Chebyshev.U ℂ ((N - 2 : ℕ) : ℤ) -
        C ((2 * (N + 3) * (N - 1) : ℕ) : ℂ) * Polynomial.Chebyshev.U ℂ (N : ℤ) +
        C ((N * (N - 1) : ℕ) : ℂ) * Polynomial.Chebyshev.U ℂ ((N + 2 : ℕ) : ℤ) := by
  have h := congrArg (Polynomial.map (algebraMap ℝ ℂ))
    (four_mul_one_sub_X_sq_sq_mul_second_derivative_chebyshevU hN)
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_ofNat,
    Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    map_iterate_derivative_ofReal, Polynomial.Chebyshev.map_U, Complex.coe_algebraMap] at h
  push_cast at h ⊢
  exact h

/-- Pointwise rational form of the `s = 2` Chebyshev-II derivative identity over `ℂ`
(`2 ≤ N`, `z ^ 2 ≠ 1`):
$$U_N''(z) = \frac{1}{4} \frac{1}{(1 - z^2)^2} \Big((N + 3)(N + 2) U_{N - 2}(z)
  - 2 (N + 3)(N - 1) U_N(z) + N (N - 1) U_{N + 2}(z)\Big).$$ -/
theorem eval_second_derivative_chebyshevU_eq_div_one_sub_sq_sq {N : ℕ} (hN : 2 ≤ N) {z : ℂ}
    (hz : z ^ 2 ≠ 1) :
    (Polynomial.derivative^[2] (Polynomial.Chebyshev.U ℂ (N : ℤ))).eval z =
      (1 / 4 : ℂ) * (1 / (1 - z ^ 2) ^ 2) *
        ((((N + 3) * (N + 2) : ℕ) : ℂ) * (Polynomial.Chebyshev.U ℂ ((N - 2 : ℕ) : ℤ)).eval z -
          ((2 * (N + 3) * (N - 1) : ℕ) : ℂ) * (Polynomial.Chebyshev.U ℂ (N : ℤ)).eval z +
          ((N * (N - 1) : ℕ) : ℂ) * (Polynomial.Chebyshev.U ℂ ((N + 2 : ℕ) : ℤ)).eval z) := by
  have h1z : (1 - z ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hz.symm)
  have h4z : (4 : ℂ) * (1 - z ^ 2) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) h1z
  have hev := congrArg (Polynomial.eval z)
    (four_mul_one_sub_X_sq_sq_mul_second_derivative_chebyshevU_complex hN)
  simp only [eval_mul, eval_add, eval_sub, eval_ofNat, eval_one, eval_pow, eval_X, eval_C] at hev
  apply mul_left_cancel₀ h4z
  rw [hev]
  field_simp [h1z]

/-- Pointwise rational form of the `s = 2` Chebyshev-II derivative identity over `ℝ`
(`2 ≤ N`, `x ^ 2 ≠ 1`). -/
theorem eval_real_second_derivative_chebyshevU_eq_div_one_sub_sq_sq {N : ℕ} (hN : 2 ≤ N) {x : ℝ}
    (hx : x ^ 2 ≠ 1) :
    (Polynomial.derivative^[2] (Polynomial.Chebyshev.U ℝ (N : ℤ))).eval x =
      (1 / 4 : ℝ) * (1 / (1 - x ^ 2) ^ 2) *
        ((((N + 3) * (N + 2) : ℕ) : ℝ) * (Polynomial.Chebyshev.U ℝ ((N - 2 : ℕ) : ℤ)).eval x -
          ((2 * (N + 3) * (N - 1) : ℕ) : ℝ) * (Polynomial.Chebyshev.U ℝ (N : ℤ)).eval x +
          ((N * (N - 1) : ℕ) : ℝ) * (Polynomial.Chebyshev.U ℝ ((N + 2 : ℕ) : ℤ)).eval x) := by
  have h1x : (1 - x ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx.symm)
  have h4x : (4 : ℝ) * (1 - x ^ 2) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) h1x
  have hev := congrArg (Polynomial.eval x)
    (four_mul_one_sub_X_sq_sq_mul_second_derivative_chebyshevU hN)
  simp only [eval_mul, eval_add, eval_sub, eval_ofNat, eval_one, eval_pow, eval_X, eval_C] at hev
  apply mul_left_cancel₀ h4x
  rw [hev]
  field_simp [h1x]

/-- Third-derivative Chebyshev-II identity (`s = 3`, `3 ≤ N`) in `ℝ[X]`:
$$8 (1 - X^2)^3 U_N^{(3)}(X)
  = (N + 2)(N + 3)(N + 4) U_{N - 3}(X) - 3 (N - 2)(N + 3)(N + 4) U_{N - 1}(X)
    + 3 (N - 2)(N - 1)(N + 4) U_{N + 1}(X) - (N - 2)(N - 1) N U_{N + 3}(X).$$ -/
theorem eight_mul_one_sub_X_sq_cube_mul_third_derivative_chebyshevU {N : ℕ} (hN : 3 ≤ N) :
    8 * (1 - X ^ 2) ^ 3 * Polynomial.derivative^[3] (Polynomial.Chebyshev.U ℝ (N : ℤ)) =
      C (((N + 2) * (N + 3) * (N + 4) : ℕ) : ℝ) * Polynomial.Chebyshev.U ℝ ((N - 3 : ℕ) : ℤ) -
        C ((3 * (N - 2) * (N + 3) * (N + 4) : ℕ) : ℝ) *
          Polynomial.Chebyshev.U ℝ ((N - 1 : ℕ) : ℤ) +
        C ((3 * (N - 2) * (N - 1) * (N + 4) : ℕ) : ℝ) *
          Polynomial.Chebyshev.U ℝ ((N + 1 : ℕ) : ℤ) -
        C (((N - 2) * (N - 1) * N : ℕ) : ℝ) * Polynomial.Chebyshev.U ℝ ((N + 3 : ℕ) : ℤ) := by
  have h := congrArg (fun P : ℝ[X] ↦ (6 : ℝ[X]) * P)
    (one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU (s := 3) hN)
  rw [show 3 ! = 6 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at h
  have hc0 : 6 * (N.choose (N - 3) * (N + 4).choose 0) = (N - 2) * (N - 1) * N := by
    rw [Nat.choose_zero_right, mul_one, ← Nat.choose_symm (by omega : N - 3 ≤ N),
      show N - (N - 3) = 3 by omega, six_mul_choose_three]; ring
  have hc1 : 6 * ((N - 1).choose (N - 3) * (N + 4).choose 1) =
      3 * (N - 2) * (N - 1) * (N + 4) := by
    rw [Nat.choose_one_right, ← Nat.choose_symm (by omega : N - 3 ≤ N - 1),
      show N - 1 - (N - 3) = 2 by omega]
    have h2 := two_mul_choose_two (N - 1)
    rw [show N - 1 - 1 = N - 2 by omega] at h2
    calc 6 * ((N - 1).choose 2 * (N + 4))
        = 3 * (2 * (N - 1).choose 2) * (N + 4) := by ring
      _ = 3 * (N - 2) * (N - 1) * (N + 4) := by rw [h2]; ring
  have hc2 : 6 * ((N - 2).choose (N - 3) * (N + 4).choose 2) =
      3 * (N - 2) * (N + 3) * (N + 4) := by
    rw [← Nat.choose_symm (by omega : N - 3 ≤ N - 2), show N - 2 - (N - 3) = 1 by omega,
      Nat.choose_one_right]
    have h2 := two_mul_choose_two (N + 4)
    rw [show N + 4 - 1 = N + 3 by omega] at h2
    calc 6 * ((N - 2) * (N + 4).choose 2)
        = 3 * (N - 2) * (2 * (N + 4).choose 2) := by ring
      _ = 3 * (N - 2) * (N + 3) * (N + 4) := by rw [h2]; ring
  have hc3 : 6 * ((N - 3).choose (N - 3) * (N + 4).choose 3) =
      (N + 2) * (N + 3) * (N + 4) := by
    rw [Nat.choose_self, one_mul, six_mul_choose_three, show N + 4 - 1 = N + 3 by omega,
      show N + 4 - 2 = N + 2 by omega]; ring
  have hlhs : (6 : ℝ[X]) * (C ((2 : ℝ) ^ 3 / ((6 : ℕ) : ℝ)) * (1 - X ^ 2) ^ 3 *
        Polynomial.derivative^[3] (Polynomial.Chebyshev.U ℝ (N : ℤ))) =
      8 * (1 - X ^ 2) ^ 3 * Polynomial.derivative^[3] (Polynomial.Chebyshev.U ℝ (N : ℤ)) := by
    rw [show (6 : ℝ[X]) * (C ((2 : ℝ) ^ 3 / ((6 : ℕ) : ℝ)) * (1 - X ^ 2) ^ 3 *
        Polynomial.derivative^[3] (Polynomial.Chebyshev.U ℝ (N : ℤ))) =
      (C (6 : ℝ) * C ((2 : ℝ) ^ 3 / ((6 : ℕ) : ℝ))) * (1 - X ^ 2) ^ 3 *
        Polynomial.derivative^[3] (Polynomial.Chebyshev.U ℝ (N : ℤ)) by
      rw [C_ofNat]; ring]
    rw [← C_mul, show (6 : ℝ) * ((2 : ℝ) ^ 3 / ((6 : ℕ) : ℝ)) = 8 by norm_num, C_ofNat]
  have ht0 : (6 : ℝ[X]) *
      (C ((-1 : ℝ) ^ 0 * ((N.choose (N - 3) * (N + 4).choose 0 : ℕ) : ℝ)) *
        Polynomial.Chebyshev.U ℝ ((N + 3 : ℕ) : ℤ)) =
      C (((N - 2) * (N - 1) * N : ℕ) : ℝ) * Polynomial.Chebyshev.U ℝ ((N + 3 : ℕ) : ℤ) := by
    rw [← hc0]; push_cast; simp only [pow_zero, one_mul, C_mul, C_ofNat]; ring
  have ht1 : (6 : ℝ[X]) *
      (C ((-1 : ℝ) ^ 1 * (((N - 1).choose (N - 3) * (N + 4).choose 1 : ℕ) : ℝ)) *
        Polynomial.Chebyshev.U ℝ ((N + 1 : ℕ) : ℤ)) =
      -C ((3 * (N - 2) * (N - 1) * (N + 4) : ℕ) : ℝ) *
        Polynomial.Chebyshev.U ℝ ((N + 1 : ℕ) : ℤ) := by
    rw [← hc1]; push_cast; simp only [pow_one, C_neg, C_1, C_mul, C_ofNat]; ring
  have ht2 : (6 : ℝ[X]) *
      (C ((-1 : ℝ) ^ 2 * (((N - 2).choose (N - 3) * (N + 4).choose 2 : ℕ) : ℝ)) *
        Polynomial.Chebyshev.U ℝ ((N - 1 : ℕ) : ℤ)) =
      C ((3 * (N - 2) * (N + 3) * (N + 4) : ℕ) : ℝ) *
        Polynomial.Chebyshev.U ℝ ((N - 1 : ℕ) : ℤ) := by
    rw [← hc2, show (-1 : ℝ) ^ 2 = 1 by norm_num]; push_cast
    simp only [one_mul, C_mul, C_ofNat]; ring
  have ht3 : (6 : ℝ[X]) *
      (C ((-1 : ℝ) * (((N - 3).choose (N - 3) * (N + 4).choose 3 : ℕ) : ℝ)) *
        Polynomial.Chebyshev.U ℝ ((N - 3 : ℕ) : ℤ)) =
      -C (((N + 2) * (N + 3) * (N + 4) : ℕ) : ℝ) *
        Polynomial.Chebyshev.U ℝ ((N - 3 : ℕ) : ℤ) := by
    rw [← hc3]; push_cast; simp only [C_neg, C_1, C_mul, C_ofNat]; ring
  rw [hlhs, show (-1 : ℝ) ^ 3 = -1 by norm_num, C_neg, C_1, show N + 3 + 1 = N + 4 by omega,
    show N + 3 - 2 * 1 = N + 1 by omega, show N + 3 - 2 * 2 = N - 1 by omega,
    show N + 3 - 2 * 3 = N - 3 by omega] at h
  simp only [mul_zero, Nat.sub_zero] at h
  have hneg : ∀ a b c d : ℝ[X], (6 : ℝ[X]) * (-1 * (a + b + c + d)) =
      -(((6 : ℝ[X]) * a) + ((6 : ℝ[X]) * b) + ((6 : ℝ[X]) * c) + ((6 : ℝ[X]) * d)) := by
    intro a b c d; ring
  rw [hneg, ht0, ht1, ht2, ht3] at h
  linear_combination h

/-- Complex polynomial version of the `s = 3` Chebyshev-II derivative identity (`3 ≤ N`). -/
theorem eight_mul_one_sub_X_sq_cube_mul_third_derivative_chebyshevU_complex {N : ℕ}
    (hN : 3 ≤ N) :
    8 * (1 - X ^ 2) ^ 3 * Polynomial.derivative^[3] (Polynomial.Chebyshev.U ℂ (N : ℤ)) =
      C (((N + 2) * (N + 3) * (N + 4) : ℕ) : ℂ) * Polynomial.Chebyshev.U ℂ ((N - 3 : ℕ) : ℤ) -
        C ((3 * (N - 2) * (N + 3) * (N + 4) : ℕ) : ℂ) *
          Polynomial.Chebyshev.U ℂ ((N - 1 : ℕ) : ℤ) +
        C ((3 * (N - 2) * (N - 1) * (N + 4) : ℕ) : ℂ) *
          Polynomial.Chebyshev.U ℂ ((N + 1 : ℕ) : ℤ) -
        C (((N - 2) * (N - 1) * N : ℕ) : ℂ) * Polynomial.Chebyshev.U ℂ ((N + 3 : ℕ) : ℤ) := by
  have h := congrArg (Polynomial.map (algebraMap ℝ ℂ))
    (eight_mul_one_sub_X_sq_cube_mul_third_derivative_chebyshevU hN)
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_ofNat,
    Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    map_iterate_derivative_ofReal, Polynomial.Chebyshev.map_U, Complex.coe_algebraMap] at h
  push_cast at h ⊢
  exact h

/-- Pointwise rational form of the `s = 3` Chebyshev-II derivative identity over `ℂ`
(`3 ≤ N`, `z ^ 2 ≠ 1`):
$$U_N^{(3)}(z) = \frac{1}{8} \frac{1}{(1 - z^2)^3} \Big((N + 2)(N + 3)(N + 4) U_{N - 3}(z)
  - 3 (N - 2)(N + 3)(N + 4) U_{N - 1}(z) + 3 (N - 2)(N - 1)(N + 4) U_{N + 1}(z)
  - (N - 2)(N - 1) N U_{N + 3}(z)\Big).$$ -/
theorem eval_third_derivative_chebyshevU_eq_div_one_sub_sq_cube {N : ℕ} (hN : 3 ≤ N) {z : ℂ}
    (hz : z ^ 2 ≠ 1) :
    (Polynomial.derivative^[3] (Polynomial.Chebyshev.U ℂ (N : ℤ))).eval z =
      (1 / 8 : ℂ) * (1 / (1 - z ^ 2) ^ 3) *
        ((((N + 2) * (N + 3) * (N + 4) : ℕ) : ℂ) *
            (Polynomial.Chebyshev.U ℂ ((N - 3 : ℕ) : ℤ)).eval z -
          ((3 * (N - 2) * (N + 3) * (N + 4) : ℕ) : ℂ) *
            (Polynomial.Chebyshev.U ℂ ((N - 1 : ℕ) : ℤ)).eval z +
          ((3 * (N - 2) * (N - 1) * (N + 4) : ℕ) : ℂ) *
            (Polynomial.Chebyshev.U ℂ ((N + 1 : ℕ) : ℤ)).eval z -
          (((N - 2) * (N - 1) * N : ℕ) : ℂ) *
            (Polynomial.Chebyshev.U ℂ ((N + 3 : ℕ) : ℤ)).eval z) := by
  have h1z : (1 - z ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 (sub_ne_zero.mpr hz.symm)
  have h8z : (8 : ℂ) * (1 - z ^ 2) ^ 3 ≠ 0 := mul_ne_zero (by norm_num) h1z
  have hev := congrArg (Polynomial.eval z)
    (eight_mul_one_sub_X_sq_cube_mul_third_derivative_chebyshevU_complex hN)
  simp only [eval_mul, eval_add, eval_sub, eval_ofNat, eval_one, eval_pow, eval_X, eval_C] at hev
  apply mul_left_cancel₀ h8z
  rw [hev]
  field_simp [h1z]

/-- Pointwise rational form of the `s = 3` Chebyshev-II derivative identity over `ℝ`
(`3 ≤ N`, `x ^ 2 ≠ 1`). -/
theorem eval_real_third_derivative_chebyshevU_eq_div_one_sub_sq_cube {N : ℕ} (hN : 3 ≤ N) {x : ℝ}
    (hx : x ^ 2 ≠ 1) :
    (Polynomial.derivative^[3] (Polynomial.Chebyshev.U ℝ (N : ℤ))).eval x =
      (1 / 8 : ℝ) * (1 / (1 - x ^ 2) ^ 3) *
        ((((N + 2) * (N + 3) * (N + 4) : ℕ) : ℝ) *
            (Polynomial.Chebyshev.U ℝ ((N - 3 : ℕ) : ℤ)).eval x -
          ((3 * (N - 2) * (N + 3) * (N + 4) : ℕ) : ℝ) *
            (Polynomial.Chebyshev.U ℝ ((N - 1 : ℕ) : ℤ)).eval x +
          ((3 * (N - 2) * (N - 1) * (N + 4) : ℕ) : ℝ) *
            (Polynomial.Chebyshev.U ℝ ((N + 1 : ℕ) : ℤ)).eval x -
          (((N - 2) * (N - 1) * N : ℕ) : ℝ) *
            (Polynomial.Chebyshev.U ℝ ((N + 3 : ℕ) : ℤ)).eval x) := by
  have h1x : (1 - x ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 (sub_ne_zero.mpr hx.symm)
  have h8x : (8 : ℝ) * (1 - x ^ 2) ^ 3 ≠ 0 := mul_ne_zero (by norm_num) h1x
  have hev := congrArg (Polynomial.eval x)
    (eight_mul_one_sub_X_sq_cube_mul_third_derivative_chebyshevU hN)
  simp only [eval_mul, eval_add, eval_sub, eval_ofNat, eval_one, eval_pow, eval_X, eval_C] at hev
  apply mul_left_cancel₀ h8x
  rw [hev]
  field_simp [h1x]

end Papers.arxiv_2602_19132
