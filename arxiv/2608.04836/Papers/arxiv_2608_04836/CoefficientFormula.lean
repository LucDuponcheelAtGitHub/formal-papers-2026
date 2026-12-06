module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Otten, Nam Nguyen, Thomas Watts,
   "Preservation of Positive-Definiteness by Bernstein Operators on the Circle",
   arXiv:2608.04836, https://arxiv.org/abs/2608.04836v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04836.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Endpoint Formula, Reflection Symmetry, and Explicit Cosine Coefficients of $Q_{n,m}$

Formalizes Section 2.2 and Section 2.3 of Otten, Nguyen, and Watts (`arXiv:2608.04836v1`):

- `Papers.arxiv_2608_04836.rescaledCosineCoeff_polynomial_eq`: the endpoint integration-by-parts
  formula expressing $\widehat{P}_k$ for any
  polynomial $P$ of degree $\le n$ in terms of odd derivatives at $0$ and $1$.
- `Papers.arxiv_2608_04836.QFun_one_sub` and
  `Papers.arxiv_2608_04836.iterate_derivative_QPoly_eval_one`: reflection symmetry
  $Q_{n,m}(1 - t) = (-1)^m Q_{n,m}(t)$ and $Q_{n,m}^{(r)}(1) = (-1)^{m+r} Q_{n,m}^{(r)}(0)$.
- `Papers.arxiv_2608_04836.rescaledCosineCoeff_QFun_eq_zero_of_odd` and
  `Papers.arxiv_2608_04836.rescaledCosineCoeff_QFun_eq_sum`: parity vanishing and the explicit
  finite-sum formula.
- `Papers.arxiv_2608_04836.rescaledCosineCoeff_QFun_zero_of_ne_one`,
  `Papers.arxiv_2608_04836.rescaledCosineCoeff_QFun_zero_of_le`, and
  `Papers.arxiv_2608_04836.rescaledCosineCoeff_QFun_zero_nonneg`: the zero Fourier mode
  $\widehat{Q}_{n,m}(0)$.

## Source correspondence

* `main.tex` (`arXiv:2608.04836v1`):
  - `\label{lem:endpoint}`: `rescaledCosineCoeff_polynomial_eq`.
  - `\label{lem:reflect}`: `QFun_one_sub`, `iterate_derivative_QPoly_eval_one`.
  - `\label{prop:explicit}`: `rescaledCosineCoeff_QFun_eq_zero_of_odd`,
    `rescaledCosineCoeff_QFun_eq_sum`.
  - `\label{prop:k0}`: `rescaledCosineCoeff_QFun_zero_of_ne_one`,
    `rescaledCosineCoeff_QFun_zero_of_le`, `rescaledCosineCoeff_QFun_zero_nonneg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_04836

open scoped Polynomial Real
open Complex MeasureTheory Polynomial Set

/-! ### Endpoint formula -/

private lemma integral_cos_k_pi_mul_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * t) = 0 := by
  have hk0 : (k : ℝ) * Real.pi ≠ 0 := by
    have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    positivity [Real.pi_pos]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * s) / ((k : ℝ) * Real.pi))
        (Real.cos ((k : ℝ) * Real.pi * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * Real.pi * s) ((k : ℝ) * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul ((k : ℝ) * Real.pi)
    have h2 := (Real.hasDerivAt_sin ((k : ℝ) * Real.pi * t)).comp t h1
    simpa [mul_div_cancel_right₀ _ hk0] using h2.div_const ((k : ℝ) * Real.pi)
  have hcont_cos : Continuous fun x : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * x) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_cos.intervalIntegrable 0 1)]
  simp [Real.sin_nat_mul_pi]

private lemma rescaledCosineCoeff_polynomial_step (P : ℝ[X]) {k : ℕ} (hk : 1 ≤ k) :
    rescaledCosineCoeff (fun t ↦ P.eval t) k =
      2 * (((-1 : ℝ) ^ k * (Polynomial.derivative P).eval 1 -
          (Polynomial.derivative P).eval 0) / ((k : ℝ) * Real.pi) ^ 2) -
        (1 / ((k : ℝ) * Real.pi) ^ 2) *
          rescaledCosineCoeff
            (fun t ↦ (Polynomial.derivative (Polynomial.derivative P)).eval t) k := by
  set lam : ℝ := (k : ℝ) * Real.pi
  have hlam : lam ≠ 0 := by
    have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    positivity [Real.pi_pos]
  have hcos1 : Real.cos lam = (-1 : ℝ) ^ k := Real.cos_nat_mul_pi k
  have hsin1 : Real.sin lam = 0 := Real.sin_nat_mul_pi k
  have hP_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ P.eval s) ((Polynomial.derivative P).eval t) t :=
    fun t _ ↦ P.hasDerivAt t
  have hsin_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.sin (lam * s) / lam) (Real.cos (lam * t)) t := by
    intro t _
    have h1 := ((hasDerivAt_id t).const_mul lam)
    have h2 := (Real.hasDerivAt_sin (lam * t)).comp t h1
    simpa [mul_div_cancel_right₀ _ hlam] using h2.div_const lam
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hP_deriv hsin_deriv
    ((Polynomial.derivative P).continuous.intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos (lam * x)).intervalIntegrable 0 1)
  simp only [mul_zero, Real.sin_zero, zero_div, mul_one, hsin1, sub_zero, mul_zero] at hibp1
  have hP'_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (Polynomial.derivative P).eval s)
        ((Polynomial.derivative (Polynomial.derivative P)).eval t) t :=
    fun t _ ↦ (Polynomial.derivative P).hasDerivAt t
  have hcos_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -Real.cos (lam * s) / lam) (Real.sin (lam * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    have h2 := ((Real.hasDerivAt_cos (lam * t)).comp t h1).neg
    simpa [neg_div, mul_div_cancel_right₀ _ hlam] using h2.div_const lam
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hP'_deriv hcos_deriv
    ((Polynomial.derivative (Polynomial.derivative P)).continuous.intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.sin (lam * x)).intervalIntegrable 0 1)
  simp only [mul_zero, Real.cos_zero, mul_one, hcos1] at hibp2
  have hmul1 : ∫ x in (0 : ℝ)..1, (Polynomial.derivative P).eval x * (Real.sin (lam * x) / lam) =
      (1 / lam) * ∫ x in (0 : ℝ)..1, (Polynomial.derivative P).eval x * Real.sin (lam * x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have hmul2 : ∫ t in (0 : ℝ)..1,
      (Polynomial.derivative (Polynomial.derivative P)).eval t * (-Real.cos (lam * t) / lam) =
      -(1 / lam) * ∫ t in (0 : ℝ)..1,
        (Polynomial.derivative (Polynomial.derivative P)).eval t * Real.cos (lam * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hmul1] at hibp1
  rw [hmul2] at hibp2
  rw [rescaledCosineCoeff_def, rescaledCosineCoeff_def]
  change 2 * ∫ t in (0 : ℝ)..1, P.eval t * Real.cos (lam * t) =
    2 * (((-1 : ℝ) ^ k * (Polynomial.derivative P).eval 1 -
      (Polynomial.derivative P).eval 0) / lam ^ 2) -
    (1 / lam ^ 2) * (2 * ∫ t in (0 : ℝ)..1,
      (Polynomial.derivative (Polynomial.derivative P)).eval t * Real.cos (lam * t))
  rw [hibp1, hibp2]
  field_simp [hlam]
  ring

/-- **Endpoint formula**: if $P \in \mathbb{R}[X]$
satisfies $\deg P \le n$, then for every $k \ge 1$,
$\widehat{P}_k = 2 \sum_{r=0}^{\lceil n/2 \rceil - 1} (-1)^r
\frac{(-1)^k P^{(2r+1)}(1) - P^{(2r+1)}(0)}{(k\pi)^{2r+2}}$. -/
theorem rescaledCosineCoeff_polynomial_eq {n : ℕ} {P : ℝ[X]} (hP : P.degree ≤ n)
    {k : ℕ} (hk : 1 ≤ k) :
    rescaledCosineCoeff (fun t ↦ P.eval t) k =
      2 * ∑ r ∈ Finset.range ((n + 1) / 2), (-1 : ℝ) ^ r *
        (((-1 : ℝ) ^ k * (Polynomial.derivative^[2 * r + 1] P).eval 1 -
          (Polynomial.derivative^[2 * r + 1] P).eval 0) / ((k : ℝ) * Real.pi) ^ (2 * r + 2)) := by
  induction n using Nat.strongRecOn generalizing P with
  | ind n ih =>
    match n with
    | 0 =>
      rw [Nat.cast_zero, Polynomial.degree_le_zero_iff] at hP
      rw [hP, rescaledCosineCoeff_def]
      simp only [Nat.zero_add, Polynomial.eval_C, intervalIntegral.integral_const_mul,
        integral_cos_k_pi_mul_eq_zero hk]
      norm_num
    | 1 =>
      have hdeg2 : Polynomial.derivative (Polynomial.derivative P) = 0 := by
        have h1 : (Polynomial.derivative P).degree ≤ (0 : ℕ) := by
          rcases eq_or_ne P 0 with rfl | hne
          · simp
          · exact Order.le_of_lt_succ ((Polynomial.degree_derivative_lt hne).trans_le hP)
        rw [Nat.cast_zero, Polynomial.degree_le_zero_iff] at h1
        rw [h1, Polynomial.derivative_C]
      rw [rescaledCosineCoeff_polynomial_step P hk, hdeg2]
      simp [rescaledCosineCoeff_def]
    | m + 2 =>
      have hdeg_dd : (Polynomial.derivative (Polynomial.derivative P)).degree ≤ m := by
        rcases eq_or_ne P 0 with rfl | hne
        · simp
        · have h1_le : (Polynomial.derivative P).degree ≤ ((m + 1 : ℕ) : WithBot ℕ) :=
            Order.le_of_lt_succ ((Polynomial.degree_derivative_lt hne).trans_le hP)
          rcases eq_or_ne (Polynomial.derivative P) 0 with h0 | hne1
          · simp [h0]
          · exact Order.le_of_lt_succ ((Polynomial.degree_derivative_lt hne1).trans_le h1_le)
      rw [rescaledCosineCoeff_polynomial_step P hk, ih m (by omega) hdeg_dd]
      have hceil : (m + 2 + 1) / 2 = (m + 1) / 2 + 1 := by omega
      rw [hceil, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, mul_zero, zero_add, Function.iterate_one]
      have hlam : ((k : ℝ) * Real.pi) ≠ 0 := by
        have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        positivity [Real.pi_pos]
      rw [mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      have hterm_eq : ∀ r ∈ Finset.range ((m + 1) / 2),
          1 / ((k : ℝ) * Real.pi) ^ 2 * 2 * ((-1 : ℝ) ^ r *
            (((-1 : ℝ) ^ k * (Polynomial.derivative^[2 * r + 1]
              (Polynomial.derivative (Polynomial.derivative P))).eval 1 -
              (Polynomial.derivative^[2 * r + 1]
              (Polynomial.derivative (Polynomial.derivative P))).eval 0) /
              ((k : ℝ) * Real.pi) ^ (2 * r + 2))) =
          -(2 * ((-1 : ℝ) ^ (r + 1) *
            (((-1 : ℝ) ^ k * (Polynomial.derivative^[2 * (r + 1) + 1] P).eval 1 -
              (Polynomial.derivative^[2 * (r + 1) + 1] P).eval 0) /
              ((k : ℝ) * Real.pi) ^ (2 * (r + 1) + 2)))) := by
        intro r _
        have hiter : Polynomial.derivative^[2 * r + 1]
            (Polynomial.derivative (Polynomial.derivative P)) =
            Polynomial.derivative^[2 * (r + 1) + 1] P := by
          change Polynomial.derivative^[2 * r + 1] (Polynomial.derivative^[2] P) = _
          rw [← Function.iterate_add_apply]
          congr 1
        rw [hiter, pow_succ (-1 : ℝ) r, show 2 * (r + 1) + 2 = (2 * r + 2) + 2 by omega,
          pow_add]
        field_simp [hlam]
        ring
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_neg_distrib]
      ring

/-! ### Reflection symmetry -/

private lemma QPoly_comp_one_sub {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    (QPoly n m).comp (1 - X) = Polynomial.C ((-1 : ℝ) ^ m) * QPoly n m := by
  rw [QPoly_def, Polynomial.sum_comp, Finset.mul_sum]
  refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_range] at hj₁ hj₂
    omega
  · intro r hr
    rw [Finset.mem_range] at hr
    refine ⟨n - r, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp hj
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.sub_comp, Polynomial.one_comp, sub_sub_cancel, Nat.sub_sub_self hj_le,
      Nat.choose_symm hj_le]
    have hcos : Real.cos ((m : ℝ) * Real.pi * ((n - j : ℕ) : ℝ) / (n : ℝ)) =
        (-1 : ℝ) ^ m * Real.cos ((m : ℝ) * Real.pi * (j : ℝ) / (n : ℝ)) := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hj_le]
      have harg : (m : ℝ) * Real.pi * ((n : ℝ) - (j : ℝ)) / (n : ℝ) =
          (m : ℝ) * Real.pi - (m : ℝ) * Real.pi * (j : ℝ) / (n : ℝ) := by
        field_simp [hn_ne]
      rw [harg, Real.cos_sub, Real.cos_int_mul_pi, Real.sin_int_mul_pi]
      ring
    have hneg1_sq : Polynomial.C ((-1 : ℝ) ^ m) ^ 2 = 1 := by
      rw [← map_pow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        neg_one_sq, one_zpow, map_one]
    rw [hcos]
    simp only [map_mul]
    calc Polynomial.C (n.choose j : ℝ) *
          Polynomial.C (Real.cos ((m : ℝ) * Real.pi * (j : ℝ) / (n : ℝ))) *
          (1 - X) ^ j * X ^ (n - j)
        = Polynomial.C (n.choose j : ℝ) *
            Polynomial.C (Real.cos ((m : ℝ) * Real.pi * (j : ℝ) / (n : ℝ))) *
            (1 - X) ^ j * X ^ (n - j) * (Polynomial.C ((-1 : ℝ) ^ m) ^ 2) := by
          rw [hneg1_sq, mul_one]
      _ = _ := by ring

/-- **Reflection symmetry** (`\label{lem:reflect}`, function identity):
$Q_{n,m}(1 - t) = (-1)^m Q_{n,m}(t)$ for all $n \ge 1$, $m \in \mathbb{Z}$, and
$t \in \mathbb{R}$. -/
theorem QFun_one_sub {n : ℕ} (hn : 1 ≤ n) (m : ℤ) (t : ℝ) :
    QFun n m (1 - t) = (-1 : ℝ) ^ m * QFun n m t := by
  have h := congrArg (fun p : ℝ[X] ↦ p.eval t) (QPoly_comp_one_sub hn m)
  simpa [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, QPoly_eval] using h

private lemma iterate_derivative_comp_one_sub (P : ℝ[X]) (r : ℕ) :
    (Polynomial.derivative^[r] P).comp (1 - X) =
      Polynomial.C ((-1 : ℝ) ^ r) * Polynomial.derivative^[r] (P.comp (1 - X)) := by
  induction r generalizing P with
  | zero => simp
  | succ r ih =>
    have h1 : Polynomial.derivative (P.comp (1 - X)) =
        -(Polynomial.derivative P).comp (1 - X) := by
      rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X]
      simp
    rw [Function.iterate_succ_apply, ih (Polynomial.derivative P),
      Function.iterate_succ_apply, h1]
    have hiter_neg : ∀ (s : ℕ) (Q : ℝ[X]),
        Polynomial.derivative^[s] (-Q) = -Polynomial.derivative^[s] Q := by
      intro s Q
      induction s with
      | zero => rfl
      | succ s ihs => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihs,
          Polynomial.derivative_neg]
    rw [hiter_neg, pow_succ, map_mul, map_neg, map_one]
    ring

/-- **Reflection symmetry** (`\label{lem:reflect}`, derivative boundary identity):
$Q_{n,m}^{(r)}(1) = (-1)^{m + r} Q_{n,m}^{(r)}(0)$ for all $n \ge 1$, $m \in \mathbb{Z}$,
and $r \in \mathbb{N}$. -/
theorem iterate_derivative_QPoly_eval_one {n : ℕ} (hn : 1 ≤ n) (m : ℤ) (r : ℕ) :
    (Polynomial.derivative^[r] (QPoly n m)).eval 1 =
      (-1 : ℝ) ^ (m + (r : ℤ)) * (Polynomial.derivative^[r] (QPoly n m)).eval 0 := by
  have hcomp := iterate_derivative_comp_one_sub (QPoly n m) r
  rw [QPoly_comp_one_sub hn] at hcomp
  have hiter_mul : ∀ s : ℕ, Polynomial.derivative^[s] (Polynomial.C ((-1 : ℝ) ^ m) * QPoly n m) =
      Polynomial.C ((-1 : ℝ) ^ m) * Polynomial.derivative^[s] (QPoly n m) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        Polynomial.derivative_C_mul]
  rw [hiter_mul r] at hcomp
  have hev := congrArg (fun p : ℝ[X] ↦ p.eval 0) hcomp
  simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    sub_zero, Polynomial.eval_mul, Polynomial.eval_C] at hev
  rw [hev, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]
  ring

/-! ### Explicit coefficient formula -/

private lemma iterate_derivative_QPoly_eval_zero (n : ℕ) (m : ℤ) {r : ℕ} (hr : r ≤ n) :
    (Polynomial.derivative^[r] (QPoly n m)).eval 0 =
      ((n.factorial / (n - r).factorial : ℕ) : ℝ) *
        ((Complex.exp (Complex.I * (m : ℝ) * Real.pi / (n : ℝ)) - 1) ^ r).re := by
  set ζ : ℂ := Complex.exp (Complex.I * (m : ℝ) * Real.pi / (n : ℝ))
  let PComplex : ℂ[X] := (Polynomial.C (1 : ℂ) + Polynomial.C (ζ - 1) * X) ^ n
  have hP_eval : ∀ t : ℝ, (PComplex.eval (t : ℂ)).re = (QPoly n m).eval t := by
    intro t
    rw [QPoly_eval, QFun_eq_re_pow]
    simp only [PComplex, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X]
    congr 2
    dsimp only [ζ]
    ring
  have coeff_finset_sum_C : ∀ (s : Finset ℕ) (f : ℕ → ℂ[X]) (k : ℕ),
      (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
    intro s f k
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha _ => simp [Finset.sum_insert ha]
  have coeff_finset_sum_R : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]) (k : ℕ),
      (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
    intro s f k
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha _ => simp [Finset.sum_insert ha]
  have hcoeff_r : (QPoly n m).coeff r = (n.choose r : ℝ) * ((ζ - 1) ^ r).re := by
    have hPComplex_coeff : (PComplex.coeff r).re = (n.choose r : ℝ) * ((ζ - 1) ^ r).re := by
      have hbin : PComplex = (Polynomial.C (ζ - 1) * X + Polynomial.C (1 : ℂ)) ^ n := by
        dsimp only [PComplex]; ring
      rw [hbin, add_pow]
      have hterm : ∀ b : ℕ,
          ((Polynomial.C (ζ - 1) * X) ^ b * (Polynomial.C (1 : ℂ)) ^ (n - b) *
            (n.choose b : ℂ[X])).coeff r =
          if b = r then (ζ - 1) ^ r * (n.choose r : ℂ) else 0 := by
        intro b
        have hpoly : (Polynomial.C (ζ - 1) * X) ^ b * (Polynomial.C (1 : ℂ)) ^ (n - b) *
            (n.choose b : ℂ[X]) =
            Polynomial.C ((ζ - 1) ^ b * (n.choose b : ℂ)) * X ^ b := by
          simp only [mul_pow, ← Polynomial.C_pow, one_pow, map_one, mul_one, map_mul,
            map_natCast]
          ring
        rw [hpoly, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hbr : b = r
        · subst hbr; simp
        · have hrb : r ≠ b := Ne.symm hbr
          simp [hbr, hrb]
      rw [coeff_finset_sum_C]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' (Finset.range (n + 1)) r]
      simp only [Finset.mem_range.mpr (Nat.lt_succ_of_le hr), ↓reduceIte,
        mul_comm ((ζ - 1) ^ r), ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    rw [← hPComplex_coeff]
    have hQ_alt : QPoly n m =
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((n.choose k : ℝ) * ((ζ - 1) ^ k).re) * X ^ k := by
      refine Polynomial.funext fun t ↦ ?_
      rw [← hP_eval t]
      have hbin2 : PComplex =
          ∑ k ∈ Finset.range (n + 1),
            Polynomial.C ((n.choose k : ℂ) * (ζ - 1) ^ k) * X ^ k := by
        have hbin : PComplex = (Polynomial.C (ζ - 1) * X + Polynomial.C (1 : ℂ)) ^ n := by
          dsimp only [PComplex]; ring
        rw [hbin, add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [mul_pow, ← Polynomial.C_pow, one_pow, map_one, mul_one, map_mul, map_natCast]
        ring
      rw [hbin2, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        ← Complex.ofReal_pow, ← Complex.ofReal_natCast, Complex.re_mul_ofReal,
        Complex.re_ofReal_mul]
    rw [hQ_alt, coeff_finset_sum_R]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range (n + 1)) r]
    simp only [Finset.mem_range.mpr (Nat.lt_succ_of_le hr), ↓reduceIte]
    exact hPComplex_coeff.symm
  have hderiv0 : (Polynomial.derivative^[r] (QPoly n m)).eval 0 =
      (r.factorial : ℝ) * (QPoly n m).coeff r := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add]
    simp [Nat.descFactorial_self]
  rw [hderiv0, hcoeff_r, ← mul_assoc]
  congr 1
  have hfac : r.factorial * n.choose r = n.factorial / (n - r).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hr
    have hpos : 0 < (n - r).factorial := Nat.factorial_pos _
    exact Nat.eq_div_of_mul_eq_left hpos.ne' (by linarith)
  exact_mod_cast hfac

private lemma re_zeta_sub_one_odd_pow (n : ℕ) (m : ℤ) (j : ℕ) :
    ((Complex.exp (Complex.I * (m : ℝ) * Real.pi / (n : ℝ)) - 1) ^ (2 * j + 1)).re =
      (-1 : ℝ) ^ (j + 1) *
        (2 * Real.sin ((m : ℝ) * Real.pi / (2 * (n : ℝ)))) ^ (2 * j + 1) *
        Real.sin (((2 * j + 1 : ℕ) : ℝ) * ((m : ℝ) * Real.pi / (2 * (n : ℝ)))) := by
  set θ : ℝ := (m : ℝ) * Real.pi / (2 * (n : ℝ))
  have hzeta_sub : Complex.exp (Complex.I * (m : ℝ) * Real.pi / (n : ℝ)) - 1 =
      2 * Complex.I * Complex.exp ((θ : ℂ) * Complex.I) * Real.sin θ := by
    have h2θ : Complex.I * (m : ℝ) * Real.pi / (n : ℝ) = (2 * (θ : ℂ)) * Complex.I := by
      dsimp only [θ]; push_cast; ring
    rw [h2θ, show (2 * (θ : ℂ)) * Complex.I = (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I by ring,
      Complex.exp_add]
    have hneg : Complex.exp (-(θ : ℂ) * Complex.I) = Real.cos θ - Real.sin θ * Complex.I := by
      rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hprod1 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    have hsplit : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) - 1 =
        Complex.exp ((θ : ℂ) * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I)) := by
      rw [mul_sub, hprod1]
    rw [hsplit, Complex.exp_ofReal_mul_I, hneg]
    ring
  rw [hzeta_sub]
  have hpow : (2 * Complex.I * Complex.exp ((θ : ℂ) * Complex.I) * Real.sin θ) ^ (2 * j + 1) =
      (((2 * Real.sin θ) ^ (2 * j + 1) : ℝ) : ℂ) *
        (Complex.I ^ (2 * j + 1) *
          Complex.exp (((((2 * j + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_pow, mul_pow, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring
  have hI_pow : Complex.I ^ (2 * j + 1) = (((-1 : ℝ) ^ j : ℝ) : ℂ) * Complex.I := by
    rw [pow_succ, pow_mul, Complex.I_sq]
    push_cast
    ring
  rw [hpow, hI_pow, Complex.exp_ofReal_mul_I]
  have hre_part : ((((-1 : ℝ) ^ j : ℝ) : ℂ) * Complex.I *
      ((Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ) : ℂ) +
        (Real.sin (((2 * j + 1 : ℕ) : ℝ) * θ) : ℂ) * Complex.I)).re =
      (-1 : ℝ) ^ (j + 1) * Real.sin (((2 * j + 1 : ℕ) : ℝ) * θ) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im]
    rw [pow_succ (-1 : ℝ) j]
    ring
  rw [Complex.re_ofReal_mul, hre_part]
  ring

/-- **Explicit coefficient formula — parity vanishing**:
for $n \ge 1$, $m \in \mathbb{Z}$, and $k \ge 1$, $\widehat{Q}_{n,m}(k) = 0$ whenever
$k + m$ is odd. -/
theorem rescaledCosineCoeff_QFun_eq_zero_of_odd {n : ℕ} (hn : 1 ≤ n) (m : ℤ) {k : ℕ}
    (hk : 1 ≤ k) (hodd : ¬ Even ((k : ℤ) + m)) :
    rescaledCosineCoeff (QFun n m) k = 0 := by
  have hQ : QFun n m = fun t ↦ (QPoly n m).eval t := funext fun t ↦ (QPoly_eval n m t).symm
  rw [hQ, rescaledCosineCoeff_polynomial_eq (degree_QPoly_le n m) hk, mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [iterate_derivative_QPoly_eval_one hn]
  have hparity : (-1 : ℝ) ^ (k : ℤ) * (-1 : ℝ) ^ (m + ((2 * r + 1 : ℕ) : ℤ)) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have hexp_even : Even ((k : ℤ) + (m + ((2 * r + 1 : ℕ) : ℤ))) := by
      have hnot : Odd ((k : ℤ) + m) := Int.not_even_iff_odd.mp hodd
      rcases hnot with ⟨q, hq⟩
      refine ⟨q + (r : ℤ) + 1, ?_⟩
      omega
    exact hexp_even.neg_one_zpow
  have hnum : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (m + ((2 * r + 1 : ℕ) : ℤ)) *
      (Polynomial.derivative^[2 * r + 1] (QPoly n m)).eval 0) -
      (Polynomial.derivative^[2 * r + 1] (QPoly n m)).eval 0 = 0 := by
    calc (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (m + ((2 * r + 1 : ℕ) : ℤ)) *
          (Polynomial.derivative^[2 * r + 1] (QPoly n m)).eval 0) -
          (Polynomial.derivative^[2 * r + 1] (QPoly n m)).eval 0
        = ((-1 : ℝ) ^ (k : ℤ) * (-1 : ℝ) ^ (m + ((2 * r + 1 : ℕ) : ℤ))) *
            (Polynomial.derivative^[2 * r + 1] (QPoly n m)).eval 0 -
            (Polynomial.derivative^[2 * r + 1] (QPoly n m)).eval 0 := by
          rw [zpow_natCast]; ring
      _ = 0 := by rw [hparity]; ring
  rw [hnum, zero_div, mul_zero]

/-- **Explicit coefficient formula — parity-compatible modes**: for $n \ge 1$, $m \in
\mathbb{Z}$, and $k \ge 1$ with $k + m$ even,
setting $\theta := m\pi / (2n)$,
$\widehat{Q}_{n,m}(k) = 4 n! \sum_{r=0}^{\lceil n/2 \rceil - 1}
\frac{(2\sin\theta)^{2r+1} \sin((2r+1)\theta)}{(n - 2r - 1)! (k\pi)^{2r+2}}$. -/
theorem rescaledCosineCoeff_QFun_eq_sum {n : ℕ} (hn : 1 ≤ n) (m : ℤ) {k : ℕ} (hk : 1 ≤ k)
    (heven : Even ((k : ℤ) + m)) :
    let θ : ℝ := (m : ℝ) * Real.pi / (2 * (n : ℝ))
    rescaledCosineCoeff (QFun n m) k =
      4 * (n.factorial : ℝ) *
        ∑ r ∈ Finset.range ((n + 1) / 2),
          ((2 * Real.sin θ) ^ (2 * r + 1) * Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ)) /
            (((n - (2 * r + 1)).factorial : ℝ) * ((k : ℝ) * Real.pi) ^ (2 * r + 2)) := by
  intro θ
  have hQ : QFun n m = fun t ↦ (QPoly n m).eval t := funext fun t ↦ (QPoly_eval n m t).symm
  rw [hQ, rescaledCosineCoeff_polynomial_eq (degree_QPoly_le n m) hk, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have h2r_le : 2 * r + 1 ≤ n := by omega
  rw [iterate_derivative_QPoly_eval_one hn, iterate_derivative_QPoly_eval_zero n m h2r_le]
  have hparity : (-1 : ℝ) ^ (k : ℤ) * (-1 : ℝ) ^ (m + ((2 * r + 1 : ℕ) : ℤ)) = -1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have hexp_odd : Odd ((k : ℤ) + (m + ((2 * r + 1 : ℕ) : ℤ))) := by
      rcases heven with ⟨q, hq⟩
      refine ⟨q + (r : ℤ), ?_⟩
      omega
    exact hexp_odd.neg_one_zpow
  have hdvd : (n - (2 * r + 1)).factorial ∣ n.factorial :=
    Nat.factorial_dvd_factorial (Nat.sub_le n (2 * r + 1))
  have hfac_cast : ((n.factorial / (n - (2 * r + 1)).factorial : ℕ) : ℝ) =
      (n.factorial : ℝ) / ((n - (2 * r + 1)).factorial : ℝ) :=
    Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [hfac_cast, re_zeta_sub_one_odd_pow n m r]
  have hsign : (-1 : ℝ) ^ r * ((-1 : ℝ) ^ (r + 1)) = -1 := by
    have hsq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨r, rfl⟩
    rw [pow_succ (-1 : ℝ) r, ← mul_assoc, hsq, one_mul]
  have hnum : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (m + ((2 * r + 1 : ℕ) : ℤ)) *
      ((n.factorial : ℝ) / ((n - (2 * r + 1)).factorial : ℝ) *
        ((-1 : ℝ) ^ (r + 1) * (2 * Real.sin θ) ^ (2 * r + 1) *
          Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ)))) -
      (n.factorial : ℝ) / ((n - (2 * r + 1)).factorial : ℝ) *
        ((-1 : ℝ) ^ (r + 1) * (2 * Real.sin θ) ^ (2 * r + 1) *
          Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ)) =
      -2 * ((n.factorial : ℝ) / ((n - (2 * r + 1)).factorial : ℝ) *
        ((-1 : ℝ) ^ (r + 1) * (2 * Real.sin θ) ^ (2 * r + 1) *
          Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ))) := by
    have h1 : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (m + ((2 * r + 1 : ℕ) : ℤ)) *
        ((n.factorial : ℝ) / ((n - (2 * r + 1)).factorial : ℝ) *
          ((-1 : ℝ) ^ (r + 1) * (2 * Real.sin θ) ^ (2 * r + 1) *
            Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ)))) =
        ((-1 : ℝ) ^ (k : ℤ) * (-1 : ℝ) ^ (m + ((2 * r + 1 : ℕ) : ℤ))) *
          ((n.factorial : ℝ) / ((n - (2 * r + 1)).factorial : ℝ) *
            ((-1 : ℝ) ^ (r + 1) * (2 * Real.sin θ) ^ (2 * r + 1) *
              Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ))) := by
      rw [zpow_natCast]; ring
    rw [h1, hparity]
    ring
  rw [hnum]
  have hdenom_ne : ((n - (2 * r + 1)).factorial : ℝ) * ((k : ℝ) * Real.pi) ^ (2 * r + 2) ≠ 0 := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hfac_pos : (0 : ℝ) < ((n - (2 * r + 1)).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity [Real.pi_pos]
  calc 2 * ((-1 : ℝ) ^ r *
        (-2 * ((n.factorial : ℝ) / ((n - (2 * r + 1)).factorial : ℝ) *
          ((-1 : ℝ) ^ (r + 1) * (2 * Real.sin θ) ^ (2 * r + 1) *
            Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ))) /
          ((k : ℝ) * Real.pi) ^ (2 * r + 2)))
      = -4 * (((-1 : ℝ) ^ r * (-1 : ℝ) ^ (r + 1)) * (n.factorial : ℝ) *
          (2 * Real.sin θ) ^ (2 * r + 1) * Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ)) /
          (((n - (2 * r + 1)).factorial : ℝ) * ((k : ℝ) * Real.pi) ^ (2 * r + 2)) := by
        field_simp [hdenom_ne]
        ring
    _ = 4 * (n.factorial : ℝ) *
          (((2 * Real.sin θ) ^ (2 * r + 1) * Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ)) /
            (((n - (2 * r + 1)).factorial : ℝ) * ((k : ℝ) * Real.pi) ^ (2 * r + 2))) := by
        rw [hsign]
        ring

/-! ### The zero Fourier mode -/

/-- **Zero Fourier mode — general formula**:
for every $n \ge 1$ and $m \in \mathbb{Z}$, with $\zeta = e^{im\pi/n}$,
$\widehat{Q}_{n,m}(0) = 2$ if $\zeta = 1$, and
$\widehat{Q}_{n,m}(0) = 2 \mathrm{Re}\!\left(\frac{\zeta^{n+1}-1}{(n+1)(\zeta-1)}\right)$
if $\zeta \ne 1$. -/
theorem rescaledCosineCoeff_QFun_zero_of_ne_one (n : ℕ) (m : ℤ)
    (hzeta : Complex.exp (Complex.I * (m : ℝ) * Real.pi / (n : ℝ)) ≠ 1) :
    let ζ : ℂ := Complex.exp (Complex.I * (m : ℝ) * Real.pi / (n : ℝ))
    rescaledCosineCoeff (QFun n m) 0 =
      2 * ((ζ ^ (n + 1) - 1) / (((n : ℂ) + 1) * (ζ - 1))).re := by
  intro ζ
  rw [rescaledCosineCoeff_def]
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      QFun n m t = ((1 - (t : ℂ) + (t : ℂ) * ζ) ^ n).re :=
    fun t _ ↦ QFun_eq_re_pow n m t
  rw [intervalIntegral.integral_congr hcongr]
  have hint_c : ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) + (t : ℂ) * ζ) ^ n =
      (ζ ^ (n + 1) - 1) / (((n : ℂ) + 1) * (ζ - 1)) := by
    have hζ1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr hzeta
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt
          (fun s : ℝ ↦ (1 - (s : ℂ) + (s : ℂ) * ζ) ^ (n + 1) / (((n : ℂ) + 1) * (ζ - 1)))
          ((1 - (t : ℂ) + (t : ℂ) * ζ) ^ n) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - (s : ℂ) + (s : ℂ) * ζ) (ζ - 1) t := by
        convert (h1.const_sub (1 : ℂ)).add (h1.mul_const ζ) using 1
        ring
      convert (hlin.pow (n + 1)).div_const (((n : ℂ) + 1) * (ζ - 1)) using 1
      push_cast
      field_simp [hζ1, hn1]
    have hcont_c : Continuous fun x : ℝ ↦ (1 - (x : ℂ) + (x : ℂ) * ζ) ^ n := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_c.intervalIntegrable 0 1)]
    simp only [Complex.ofReal_one, sub_self, zero_add, one_mul, Complex.ofReal_zero, sub_zero,
      zero_mul, add_zero, one_pow]
    ring
  have hcont_c2 : Continuous fun x : ℝ ↦ (1 - (x : ℂ) + (x : ℂ) * ζ) ^ n := by fun_prop
  have hint_re : (∫ t in (0 : ℝ)..1, ((1 - (t : ℂ) + (t : ℂ) * ζ) ^ n).re) =
      (∫ t in (0 : ℝ)..1, (1 - (t : ℂ) + (t : ℂ) * ζ) ^ n).re :=
    Complex.reCLM.intervalIntegral_comp_comm (hcont_c2.intervalIntegrable 0 1)
  rw [hint_re, hint_c]

/-- **Zero Fourier mode — reduced range $0 \le m \le n$**:
$\widehat{Q}_{n,m}(0) = 2$ if $m = 0$, $\frac{2}{n+1}$ if $1 \le m \le n$ is even, and $0$ if
$1 \le m \le n$ is odd. -/
theorem rescaledCosineCoeff_QFun_zero_of_le {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : m ≤ n) :
    rescaledCosineCoeff (QFun n m) 0 =
      if m = 0 then 2 else if Even m then 2 / ((n : ℝ) + 1) else 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  split_ifs with hm0 hmeven
  · subst hm0
    rw [rescaledCosineCoeff_def]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
    have h1 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, QFun n 0 t = 1 := by
      intro t _
      rw [QFun_eq_re_pow]
      simp
    rw [intervalIntegral.integral_congr h1]
    simp
  · set ζ : ℂ := Complex.exp (Complex.I * ((m : ℤ) : ℝ) * Real.pi / (n : ℝ))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have harg : Complex.I * ((m : ℤ) : ℝ) * Real.pi / (n : ℝ) =
          ((((m : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [harg] at hk
      have him := congrArg Complex.im hk
      have him' : (m : ℝ) * Real.pi / (n : ℝ) = (k : ℝ) * (2 * Real.pi) := by
        simpa [Complex.mul_im, Complex.mul_re] using him
      have hm_pi : (m : ℝ) * Real.pi = (2 * (k : ℝ) * (n : ℝ)) * Real.pi := by
        have h1 : ((m : ℝ) * Real.pi / (n : ℝ)) * (n : ℝ) = ((k : ℝ) * (2 * Real.pi)) * (n : ℝ) :=
          congrArg (· * (n : ℝ)) him'
        rw [div_mul_cancel₀ _ hn_pos.ne'] at h1
        linarith
      have hm_eq : (m : ℝ) = 2 * (k : ℝ) * (n : ℝ) := mul_right_cancel₀ Real.pi_ne_zero hm_pi
      have hm_int : (m : ℤ) = 2 * k * (n : ℤ) := by exact_mod_cast hm_eq
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hk_pos : 0 < k := by nlinarith
      have : (n : ℤ) < (m : ℤ) := by nlinarith
      omega
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hζn : ζ ^ n = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      rcases hmeven with ⟨q, hq⟩
      have hq' : m = 2 * q := by omega
      have harg : (n : ℂ) * (Complex.I * ((m : ℤ) : ℝ) * Real.pi / (n : ℝ)) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hq']
        push_cast
        field_simp [hnC]
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [rescaledCosineCoeff_QFun_zero_of_ne_one n (m : ℤ) hζ_ne]
    have hpow_succ : ζ ^ (n + 1) = ζ := by rw [pow_succ, hζn, one_mul]
    rw [hpow_succ]
    have hζ1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ_ne
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hfrac : (ζ - 1) / (((n : ℂ) + 1) * (ζ - 1)) = 1 / ((n : ℂ) + 1) := by
      field_simp [hζ1, hn1]
    rw [hfrac]
    have hreal : (1 / ((n : ℂ) + 1)).re = 1 / ((n : ℝ) + 1) := by
      have : (1 / ((n : ℂ) + 1)) = (((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [hreal]
    ring
  · set ζ : ℂ := Complex.exp (Complex.I * ((m : ℤ) : ℝ) * Real.pi / (n : ℝ))
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hζn : ζ ^ n = -1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hodd_m : Odd m := Nat.not_even_iff_odd.mp hmeven
      rcases hodd_m with ⟨q, rfl⟩
      have harg : (n : ℂ) * (Complex.I * (((2 * q + 1 : ℕ) : ℤ) : ℝ) * Real.pi / (n : ℝ)) =
          (q : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
        push_cast
        field_simp [hnC]
      rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow,
        one_mul, Complex.exp_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have hpow1 := congrArg (· ^ n) h1
      rw [one_pow, hζn] at hpow1
      norm_num at hpow1
    rw [rescaledCosineCoeff_QFun_zero_of_ne_one n (m : ℤ) hζ_ne]
    have hpow_succ : ζ ^ (n + 1) = -ζ := by rw [pow_succ, hζn]; ring
    rw [hpow_succ]
    have hnorm : Complex.normSq ζ = 1 := by
      dsimp only [ζ]
      have harg : Complex.I * ((m : ℤ) : ℝ) * Real.pi / (n : ℝ) =
          ((((m : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I, Complex.normSq_add_mul_I]
      exact Real.cos_sq_add_sin_sq _
    have hpure_im : ((ζ + 1) / (ζ - 1)).re = 0 := by
      rw [Complex.div_re, Complex.add_re, Complex.sub_re, Complex.one_re,
        Complex.add_im, Complex.sub_im, Complex.one_im]
      have hre_sq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
        simpa [Complex.normSq_apply, sq] using hnorm
      have hnum_zero : (ζ.re + 1) * (ζ.re - 1) + (ζ.im + 0) * (ζ.im - 0) = 0 := by
        linarith
      rw [← add_div, hnum_zero, zero_div]
    have hfrac : (-ζ - 1) / (((n : ℂ) + 1) * (ζ - 1)) =
        ((-(1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * ((ζ + 1) / (ζ - 1)) := by
      have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hζ1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ_ne
      push_cast
      field_simp [hn1, hζ1]
      ring
    rw [hfrac, Complex.re_ofReal_mul, hpure_im, mul_zero, mul_zero]

/-- Nonnegativity of the zero Fourier mode $\widehat{Q}_{n,m}(0) \ge 0$ for $0 \le m \le n$. -/
theorem rescaledCosineCoeff_QFun_zero_nonneg {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : m ≤ n) :
    0 ≤ rescaledCosineCoeff (QFun n m) 0 := by
  rw [rescaledCosineCoeff_QFun_zero_of_le hn hm]
  split_ifs <;> positivity

end Papers.arxiv_2608_04836
