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

public import Papers.arxiv_2602_19132.JoukowskyLift

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Main Identities, Chebyshev Expansions, and Extremal Factorizations

This module formalizes Section 3 ("Main Results") of Dmitrishin, Gray, and Stokolos,
*Reciprocal Polynomials with Zeros on the Unit Circle and Derivatives of Chebyshev Polynomials of
the Second Kind* (`arXiv:2602.19132v2`), in Lean with standard axioms:

1. **Binomial formula for the Joukowsky lift**: `chebyshevDerivJoukowsky_eq_sum_choose` and
   `eval_sq_chebyshevDerivJoukowsky_eq_sum_choose`.
2. **Chebyshev-$T$/$U$ expansions**: `iterate_derivative_chebyshevU_eq_sum_chebyshevT`,
   `sum_choose_mul_chebyshevU_sub_one_eq_zero`, `iterate_derivative_chebyshevU_eq_sum_chebyshevU`,
   `iterate_derivative_chebyshevU_eq_neg_sum_chebyshevU_sub_two`, `chebyshevDerivTheta`, and
   `iterate_derivative_chebyshevU_eq_theta_add_sum`.
3. **Normalized symmetric reciprocal polynomial $F_{N, s}(z)$**: `normalizedJoukowskyPoly`, unit
   constant term, monicity, degree, reciprocity, unit-circle roots, and quadratic factorization.
4. **Antisymmetric multiplier identity, convolution coefficients, and extremal factorization**:
   `one_sub_X_pow_mul_sum_factorial_eq`, `one_sub_X_pow_mul_normalizedJoukowskyPoly`, `convCoeffA`,
   `convCoeffA_eq`, `convCoeffA_eq_zero_of_mem_Ioo`, `extremalGamma`, `extremalAntisymmetricPoly`,
   `extremalAntisymmetricPoly_eq_prod`, and `allRootsOnUnitCircle_extremalAntisymmetricPoly`.
5. **Closed-form specializations ($s = 0, 1, 2, 3, N - 2, N - 1$)**: explicit expansions, product
   factorizations, and sharp repairs/counterexamples for the two items under *Source discrepancies*.

## Main declarations

* `Papers.arxiv_2602_19132.chebyshevDerivJoukowsky_eq_sum_choose`,
  `Papers.arxiv_2602_19132.iterate_derivative_chebyshevU_eq_sum_chebyshevT`,
  `Papers.arxiv_2602_19132.iterate_derivative_chebyshevU_eq_sum_chebyshevU`,
  `Papers.arxiv_2602_19132.iterate_derivative_chebyshevU_eq_theta_add_sum`
* `Papers.arxiv_2602_19132.normalizedJoukowskyPoly`,
  `Papers.arxiv_2602_19132.normalizedJoukowskyPoly_eq_prod`,
  `Papers.arxiv_2602_19132.one_sub_X_pow_mul_normalizedJoukowskyPoly`,
  `Papers.arxiv_2602_19132.convCoeffA`, `Papers.arxiv_2602_19132.convCoeffA_eq`
* `Papers.arxiv_2602_19132.extremalGamma`,
  `Papers.arxiv_2602_19132.extremalAntisymmetricPoly`,
  `Papers.arxiv_2602_19132.extremalAntisymmetricPoly_eq_prod`,
  `Papers.arxiv_2602_19132.allRootsOnUnitCircle_extremalAntisymmetricPoly`

## Source correspondence

* `main.tex` (`arXiv:2602.19132v2`), Section 3 (lines 203–415) and
  Abstract (lines 38–46): `\label{thm2}` & Eq. `\label{cheby-der-eqn3}` (lines 204–243);
  Chebyshev-$T$/$U$ expansions (lines 245–282); $F_{N, s}(z)$ and examples 1–6 (lines 285–357);
  `\label{thm3}`, Eqs. `\label{eqn6}`–`\label{eq7}`, Remark, and `\label{cor:1}` (lines 361–415).

## Formalization Notes

* **Section 3, item 5 (`main.tex` line 354, `arXiv:2602.19132v2`)**: writes
  $F_{N, N - 2}(z) = (1 + z)^2$, whereas for $2 \le N$,
  $F_{N, N - 2}(z) = 1 + \frac{2(N - 1)}{N} z + z^2 \ne (1 + z)^2$ (e.g.,
  $F_{2, 0}(z) = 1 + z + z^2$). Formalized in `normalizedJoukowskyPoly_sub_two`,
  `normalizedJoukowskyPoly_sub_two_ne_one_add_X_sq`, and `normalizedJoukowskyPoly_two_zero`.
* **Abstract (`main.tex` lines 38, 40–41, `arXiv:2602.19132v2`)**: writes
  $\binom{s}{j}\binom{N + s + 1}{j}^{-1}$ in place of the body's
  $\binom{s}{j}\binom{N + s + 1}{j}\binom{N}{j}^{-1}$. At
  $N = 1, s = 1$, this gives $1 - z^3 - \frac{1}{3}(z - z^2) \ne (1 - z)^3$; formalized in
  `abstract_display_formula_ne_extremal`.
-/

@[expose] public section

namespace Papers.arxiv_2602_19132

open Finset Polynomial
open scoped Nat Polynomial

/-! ### 1. Binomial Power-Basis Formula for the Half-Angle Joukowsky Lift -/

private lemma aeval_real_eq_eval' (x : ℝ) (P : ℝ[X]) : aeval x P = P.eval x := by
  rw [aeval_def, Algebra.algebraMap_self, eval₂_id]

private lemma cast_fac_ne_zero (n : ℕ) : ((n ! : ℕ) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private lemma factorial_eq_mul_pred {n : ℕ} (hn : 1 ≤ n) : n ! = n * (n - 1)! := by
  cases n with
  | zero => omega
  | succ m => exact Nat.factorial_succ m

private lemma poly_eq_of_eval_eq_on_Ioi {P Q : ℝ[X]}
    (h : ∀ t : ℝ, 0 < t → P.eval t = Q.eval t) : P = Q := by
  by_contra hne
  have hdiff : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsub : Set.Ioi (0 : ℝ) ⊆ ↑(P - Q).roots.toFinset := fun t ht ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hdiff, IsRoot.def, eval_sub, h t ht,
      sub_self]
  exact (Set.Ioi_infinite (0 : ℝ)) ((P - Q).roots.toFinset.finite_toSet.subset hsub)

private lemma mul_sub_one_chebyshevDerivJoukowsky_succ {N s : ℕ} (hs : s + 1 ≤ N) :
    (X - 1) * chebyshevDerivJoukowsky N (s + 1) =
      4 * X * (chebyshevDerivJoukowsky N s).derivative -
        C (2 * ((N - s : ℕ) : ℝ)) * chebyshevDerivJoukowsky N s := by
  have hs0 : s ≤ N := Nat.le_of_succ_le hs
  refine poly_eq_of_eval_eq_on_Ioi fun t ht ↦ ?_
  set w := Real.sqrt t
  have hw_pos : 0 < w := Real.sqrt_pos.mpr ht
  have hw0 : w ≠ 0 := hw_pos.ne'
  have hw_sq : w ^ 2 = t := Real.sq_sqrt ht.le
  set Ps := chebyshevDerivJoukowsky N s
  set Ps1 := chebyshevDerivJoukowsky N (s + 1)
  set Qs := Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))
  have hQderiv : Qs.derivative =
      Polynomial.derivative^[s + 1] (Polynomial.Chebyshev.U ℝ (N : ℤ)) := by
    rw [Function.iterate_succ_apply']
  have heval_s : ∀ u : ℝ, u ≠ 0 → Ps.eval (u ^ 2) = u ^ (N - s) * Qs.eval ((u + u⁻¹) / 2) := by
    intro u hu
    let _ : Invertible u := invertibleOfNonzero hu
    have h := aeval_sq_chebyshevDerivJoukowsky (A := ℝ) hs0 u
    have harg : (2⁻¹ : ℝ) • (u + ⅟u) = (u + u⁻¹) / 2 := by
      rw [invOf_eq_inv, smul_eq_mul]; ring
    rwa [aeval_real_eq_eval', aeval_real_eq_eval', harg] at h
  have heval_s1 : Ps1.eval (w ^ 2) = w ^ (N - (s + 1)) * Qs.derivative.eval ((w + w⁻¹) / 2) := by
    let _ : Invertible w := invertibleOfNonzero hw0
    have h := aeval_sq_chebyshevDerivJoukowsky (A := ℝ) hs w
    have harg : (2⁻¹ : ℝ) • (w + ⅟w) = (w + w⁻¹) / 2 := by
      rw [invOf_eq_inv, smul_eq_mul]; ring
    rw [aeval_real_eq_eval', aeval_real_eq_eval', harg, ← hQderiv] at h
    exact h
  have hderiv_lhs : HasDerivAt (fun u : ℝ ↦ Ps.eval (u ^ 2))
      (Ps.derivative.eval (w ^ 2) * (2 * w)) w := by
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * w) w := by simpa using hasDerivAt_pow 2 w
    change HasDerivAt ((fun x : ℝ ↦ Ps.eval x) ∘ fun u : ℝ ↦ u ^ 2)
      (Ps.derivative.eval (w ^ 2) * (2 * w)) w
    exact (Ps.hasDerivAt (w ^ 2)).comp w hpow
  have hderiv_phi : HasDerivAt (fun u : ℝ ↦ (u + u⁻¹) / 2) ((1 - (w ^ 2)⁻¹) / 2) w := by
    simpa [sub_eq_add_neg] using
      (HasDerivAt.add (hasDerivAt_id' w) (hasDerivAt_inv hw0)).div_const 2
  have hderiv_comp : HasDerivAt (fun u : ℝ ↦ Qs.eval ((u + u⁻¹) / 2))
      (Qs.derivative.eval ((w + w⁻¹) / 2) * ((1 - (w ^ 2)⁻¹) / 2)) w := by
    change HasDerivAt ((fun x : ℝ ↦ Qs.eval x) ∘ fun u : ℝ ↦ (u + u⁻¹) / 2)
      (Qs.derivative.eval ((w + w⁻¹) / 2) * ((1 - (w ^ 2)⁻¹) / 2)) w
    exact (Qs.hasDerivAt ((w + w⁻¹) / 2)).comp w hderiv_phi
  have hderiv_rhs : HasDerivAt (fun u : ℝ ↦ u ^ (N - s) * Qs.eval ((u + u⁻¹) / 2))
      (((N - s : ℕ) : ℝ) * w ^ (N - s - 1) * Qs.eval ((w + w⁻¹) / 2) +
        w ^ (N - s) * (Qs.derivative.eval ((w + w⁻¹) / 2) * ((1 - (w ^ 2)⁻¹) / 2))) w :=
    HasDerivAt.mul (hasDerivAt_pow (N - s) w) hderiv_comp
  have hev : (fun u : ℝ ↦ Ps.eval (u ^ 2)) =ᶠ[nhds w]
      (fun u : ℝ ↦ u ^ (N - s) * Qs.eval ((u + u⁻¹) / 2)) := by
    filter_upwards [lt_mem_nhds hw_pos] with u hu; exact heval_s u hu.ne'
  have h_eq := (hderiv_lhs.congr_of_eventuallyEq hev.symm).unique hderiv_rhs
  have hw_pow : w * w ^ (N - (s + 1)) = w ^ (N - s) := by
    rw [← pow_succ', show N - (s + 1) + 1 = N - s by omega]
  rw [show N - s - 1 = N - (s + 1) by omega] at h_eq
  have h2w : 4 * w ^ 2 * Ps.derivative.eval (w ^ 2) =
      2 * ((N - s : ℕ) : ℝ) * (w ^ (N - s) * Qs.eval ((w + w⁻¹) / 2)) +
        (w ^ 2 - 1) * (w ^ (N - (s + 1)) * Qs.derivative.eval ((w + w⁻¹) / 2)) := by
    have hmul := congrArg (fun v : ℝ ↦ 2 * w * v) h_eq
    have hstep1 : 2 * w * (((N - s : ℕ) : ℝ) * w ^ (N - (s + 1)) * Qs.eval ((w + w⁻¹) / 2)) =
        2 * ((N - s : ℕ) : ℝ) * (w ^ (N - s) * Qs.eval ((w + w⁻¹) / 2)) := by rw [← hw_pow]; ring
    have hstep2 : 2 * w * (w ^ (N - s) *
          (Qs.derivative.eval ((w + w⁻¹) / 2) * ((1 - (w ^ 2)⁻¹) / 2))) =
        (w ^ 2 - 1) * (w ^ (N - (s + 1)) * Qs.derivative.eval ((w + w⁻¹) / 2)) := by
      rw [← hw_pow]; field_simp [hw0]
    linarith [hmul, hstep1, hstep2]
  rw [← heval_s w hw0, ← heval_s1] at h2w
  rw [← hw_sq]
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_ofNat, eval_C]; linarith

private lemma succ_mul_choose_succ_eq (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  by_cases hk : k ≤ n
  · have hf1 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hk)
    have hf2 := Nat.choose_mul_factorial_mul_factorial hk
    rw [Nat.succ_sub_succ_eq_sub, Nat.factorial_succ k, Nat.factorial_succ n, ← hf2] at hf1
    have h3 : ((k + 1) * (n + 1).choose (k + 1)) * (k ! * (n - k)!) =
        ((n + 1) * n.choose k) * (k ! * (n - k)!) := by
      calc ((k + 1) * (n + 1).choose (k + 1)) * (k ! * (n - k)!)
          = (n + 1).choose (k + 1) * ((k + 1) * k !) * (n - k)! := by ring
        _ = (n + 1) * (n.choose k * k ! * (n - k)!) := hf1
        _ = ((n + 1) * n.choose k) * (k ! * (n - k)!) := by ring
    exact Nat.eq_of_mul_eq_mul_right (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) h3
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
      mul_zero, mul_zero]

private lemma choose_prod_recurrence_same (N s j : ℕ) :
    (s + 1) ^ 2 * ((N - j).choose (s + 1) * (s + 1 + j).choose (s + 1)) =
      (N - j - s) * (j + s + 1) * ((N - j).choose s * (s + j).choose s) := by
  have h1 : (s + 1) * (N - j).choose (s + 1) = (N - j - s) * (N - j).choose s := by
    by_cases hle : s + 1 ≤ N - j
    · have hf1 := Nat.choose_mul_factorial_mul_factorial hle
      have hf2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_succ_le hle)
      have hsub : N - j - s = (N - j - (s + 1)) + 1 := by omega
      rw [Nat.factorial_succ s] at hf1; rw [hsub, Nat.factorial_succ] at hf2
      have h3 : ((s + 1) * (N - j).choose (s + 1)) * (s ! * (N - j - (s + 1))!) =
          ((N - j - (s + 1) + 1) * (N - j).choose s) * (s ! * (N - j - (s + 1))!) := by linarith
      rw [← hsub] at h3
      exact Nat.eq_of_mul_eq_mul_right (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) h3
    · simp [Nat.choose_eq_zero_of_lt (by omega : N - j < s + 1), show N - j - s = 0 by omega]
  have h2 : (s + 1) * (s + 1 + j).choose (s + 1) = (j + s + 1) * (s + j).choose s := by
    simpa [show s + 1 + j = s + j + 1 by omega, show j + s + 1 = s + j + 1 by omega] using
      succ_mul_choose_succ_eq (s + j) s
  calc (s + 1) ^ 2 * ((N - j).choose (s + 1) * (s + 1 + j).choose (s + 1))
      = ((s + 1) * (N - j).choose (s + 1)) * ((s + 1) * (s + 1 + j).choose (s + 1)) := by ring
    _ = ((N - j - s) * (N - j).choose s) * ((j + s + 1) * (s + j).choose s) := by rw [h1, h2]
    _ = (N - j - s) * (j + s + 1) * ((N - j).choose s * (s + j).choose s) := by ring

private lemma choose_prod_recurrence_shift {N s j : ℕ} (hj : j < N) :
    (s + 1) ^ 2 * ((N - j).choose (s + 1) * (s + 1 + j).choose (s + 1)) =
      (j + 1) * (N - j) * ((N - (j + 1)).choose s * (s + (j + 1)).choose s) := by
  have h1 : (s + 1) * (N - j).choose (s + 1) = (N - j) * (N - (j + 1)).choose s := by
    simpa [show N - (j + 1) + 1 = N - j by omega] using succ_mul_choose_succ_eq (N - (j + 1)) s
  have h2 : (s + 1) * (s + 1 + j).choose (s + 1) = (j + 1) * (s + (j + 1)).choose s := by
    have hf1 := Nat.choose_mul_factorial_mul_factorial (by omega : s + 1 ≤ s + 1 + j)
    have hf2 := Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ s + (j + 1))
    have hsum : s + (j + 1) = s + 1 + j := by omega
    rw [show s + 1 + j - (s + 1) = j by omega, Nat.factorial_succ s] at hf1
    rw [show s + (j + 1) - s = j + 1 by omega, hsum, Nat.factorial_succ j] at hf2
    rw [hsum]
    exact Nat.eq_of_mul_eq_mul_right (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (by linarith : ((s + 1) * (s + 1 + j).choose (s + 1)) * (s ! * j !) =
        ((j + 1) * (s + 1 + j).choose s) * (s ! * j !))
  calc (s + 1) ^ 2 * ((N - j).choose (s + 1) * (s + 1 + j).choose (s + 1))
      = ((s + 1) * (N - j).choose (s + 1)) * ((s + 1) * (s + 1 + j).choose (s + 1)) := by ring
    _ = ((N - j) * (N - (j + 1)).choose s) * ((j + 1) * (s + (j + 1)).choose s) := by rw [h1, h2]
    _ = (j + 1) * (N - j) * ((N - (j + 1)).choose s * (s + (j + 1)).choose s) := by ring

private noncomputable def chooseJoukowskySum (N s : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (N - s + 1),
    C (((N - j).choose s * (s + j).choose s : ℕ) : ℝ) * X ^ j

private lemma mul_sub_one_chooseJoukowskySum_succ {N s : ℕ} (hs : s + 1 ≤ N) :
    (X - 1) * C ((s + 1 : ℕ) : ℝ) * chooseJoukowskySum N (s + 1) =
      2 * X * (chooseJoukowskySum N s).derivative -
        C ((N - s : ℕ) : ℝ) * chooseJoukowskySum N s := by
  have hs0 : s ≤ N := Nat.le_of_succ_le hs
  apply mul_left_cancel₀ (C_ne_zero.mpr (by positivity : ((s + 1 : ℕ) : ℝ) ≠ 0))
  have hlhs : C ((s + 1 : ℕ) : ℝ) *
        ((X - 1) * C ((s + 1 : ℕ) : ℝ) * chooseJoukowskySum N (s + 1)) =
      (X - 1) * ∑ j ∈ Finset.range (N - (s + 1) + 1),
        C (((s + 1) ^ 2 * ((N - j).choose (s + 1) * (s + 1 + j).choose (s + 1)) : ℕ) : ℝ) *
          X ^ j := by
    rw [chooseJoukowskySum, show C ((s + 1 : ℕ) : ℝ) *
        ((X - 1) * C ((s + 1 : ℕ) : ℝ) * _) =
      (X - 1) * (C (((s + 1) ^ 2 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (N - (s + 1) + 1),
          C (((N - j).choose (s + 1) * (s + 1 + j).choose (s + 1) : ℕ) : ℝ) * X ^ j) by
      push_cast; simp only [C_pow, C_add, C_1]; ring, Finset.mul_sum]
    exact congrArg ((X - 1) * ·)
      (Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, ← C_mul, ← Nat.cast_mul])
  have hpart1 : X * ∑ j ∈ Finset.range (N - (s + 1) + 1),
        C (((s + 1) ^ 2 * ((N - j).choose (s + 1) * (s + 1 + j).choose (s + 1)) : ℕ) : ℝ) *
          X ^ j =
      ∑ k ∈ Finset.range (N - s + 1),
        C ((k * (N - k + 1) * ((N - k).choose s * (s + k).choose s) : ℕ) : ℝ) * X ^ k := by
    rw [Finset.mul_sum]
    conv_rhs => rw [show N - s + 1 = (N - (s + 1) + 1) + 1 by omega, Finset.sum_range_succ']
    have hzero : C ((0 * (N - 0 + 1) * ((N - 0).choose s * (s + 0).choose s) : ℕ) : ℝ) *
        (X : ℝ[X]) ^ 0 = 0 := by simp
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [show N - (j + 1) + 1 = N - j by omega,
      choose_prod_recurrence_shift (s := s) (by omega : j < N), pow_succ']; ring
  have hpart2 : ∑ j ∈ Finset.range (N - (s + 1) + 1),
        C (((s + 1) ^ 2 * ((N - j).choose (s + 1) * (s + 1 + j).choose (s + 1)) : ℕ) : ℝ) *
          X ^ j =
      ∑ k ∈ Finset.range (N - s + 1),
        C (((N - k - s) * (k + s + 1) * ((N - k).choose s * (s + k).choose s) : ℕ) : ℝ) *
          X ^ k := by
    conv_rhs => rw [show N - s + 1 = (N - (s + 1) + 1) + 1 by omega, Finset.sum_range_succ]
    rw [show N - (N - (s + 1) + 1) - s = 0 by omega, zero_mul, zero_mul, Nat.cast_zero, C_0,
      zero_mul, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [choose_prod_recurrence_same]
  have hderiv : 2 * X * (chooseJoukowskySum N s).derivative =
      ∑ k ∈ Finset.range (N - s + 1),
        C (2 * (k : ℝ) * (((N - k).choose s * (s + k).choose s : ℕ) : ℝ)) * X ^ k := by
    rw [chooseJoukowskySum, derivative_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with
    | zero => simp
    | succ m =>
      rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel]
      push_cast; simp only [C_mul, C_ofNat, C_add, C_1]; rw [pow_succ' X m]; ring
  rw [hlhs, sub_mul, one_mul, hpart1, hpart2, ← Finset.sum_sub_distrib, mul_sub, hderiv,
    chooseJoukowskySum, Finset.mul_sum, ← mul_assoc, ← C_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  simp only [← mul_assoc, ← C_mul, ← sub_mul, ← C_sub]
  congr 2; push_cast
  rw [Nat.cast_sub (by omega : s ≤ N - k), Nat.cast_sub (by omega : k ≤ N), Nat.cast_sub hs0]
  ring

/-- **Binomial Power-Basis Formula for the Joukowsky Lift**: for `s ≤ N`,
$$z^{(N - s)/2} U_N^{(s)}\!\left(\frac{1}{2}(z^{1/2} + z^{-1/2})\right)
  = 2^s s! \sum_{j = 0}^{N - s} \binom{N - j}{s} \binom{s + j}{s} z^j.$$ -/
theorem chebyshevDerivJoukowsky_eq_sum_choose {N s : ℕ} (hs : s ≤ N) :
    chebyshevDerivJoukowsky N s =
      C ((2 : ℝ) ^ s * (s ! : ℝ)) *
        ∑ j ∈ Finset.range (N - s + 1),
          C (((N - j).choose s * (s + j).choose s : ℕ) : ℝ) * X ^ j := by
  change chebyshevDerivJoukowsky N s = C ((2 : ℝ) ^ s * (s ! : ℝ)) * chooseJoukowskySum N s
  induction s with
  | zero => rw [chebyshevDerivJoukowsky_zero, chooseJoukowskySum]; simp
  | succ s ih =>
    have hX1 : (X - 1 : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
    apply mul_left_cancel₀ hX1
    rw [mul_sub_one_chebyshevDerivJoukowsky_succ hs, ih (Nat.le_of_succ_le hs), derivative_C_mul]
    have hrec := congrArg (fun P : ℝ[X] ↦ C ((2 : ℝ) ^ (s + 1) * (s ! : ℝ)) * P)
      (mul_sub_one_chooseJoukowskySum_succ hs)
    have hlhs_eq : C ((2 : ℝ) ^ (s + 1) * (s ! : ℝ)) *
          ((X - 1) * C ((s + 1 : ℕ) : ℝ) * chooseJoukowskySum N (s + 1)) =
        (X - 1) * (C ((2 : ℝ) ^ (s + 1) * ((s + 1)! : ℝ)) *
          chooseJoukowskySum N (s + 1)) := by
      rw [Nat.factorial_succ]; push_cast; simp only [C_mul, C_pow, C_ofNat, C_add, C_1]; ring
    have hrhs_eq : C ((2 : ℝ) ^ (s + 1) * (s ! : ℝ)) *
          (2 * X * (chooseJoukowskySum N s).derivative -
            C ((N - s : ℕ) : ℝ) * chooseJoukowskySum N s) =
        4 * X * (C ((2 : ℝ) ^ s * (s ! : ℝ)) * (chooseJoukowskySum N s).derivative) -
          C (2 * ((N - s : ℕ) : ℝ)) * (C ((2 : ℝ) ^ s * (s ! : ℝ)) * chooseJoukowskySum N s) := by
      rw [pow_succ (2 : ℝ) s]; simp only [C_mul, C_ofNat]; ring
    rw [hlhs_eq, hrhs_eq] at hrec; exact hrec.symm

/-- Coefficient formula for `chebyshevDerivJoukowsky N s` (`s ≤ N`, `j ≤ N - s`). -/
theorem coeff_chebyshevDerivJoukowsky {N s j : ℕ} (hs : s ≤ N) (hj : j ≤ N - s) :
    (chebyshevDerivJoukowsky N s).coeff j =
      (2 : ℝ) ^ s * (s ! : ℝ) * (((N - j).choose s * (s + j).choose s : ℕ) : ℝ) := by
  rw [chebyshevDerivJoukowsky_eq_sum_choose hs, coeff_C_mul, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · intro i _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Complex half-angle evaluation form of the binomial Joukowsky formula (`s ≤ N`, `w ≠ 0`). -/
theorem eval_sq_chebyshevDerivJoukowsky_eq_sum_choose {N s : ℕ} (hs : s ≤ N) {w : ℂ}
    (hw : w ≠ 0) :
    w ^ (N - s) *
        (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (N : ℤ))).eval ((w + w⁻¹) / 2) =
      (2 : ℂ) ^ s * (s ! : ℂ) *
        ∑ j ∈ Finset.range (N - s + 1),
          (((N - j).choose s * (s + j).choose s : ℕ) : ℂ) * (w ^ 2) ^ j := by
  rw [← eval_sq_chebyshevDerivJoukowsky hs hw, chebyshevDerivJoukowsky_eq_sum_choose hs]
  simp only [map_mul, map_sum, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap]
  push_cast; rfl

/-! ### 2. Chebyshev-$T$ and Chebyshev-$U$ Expansions of $U_N^{(s)}$ -/

private lemma map_iterate_derivative_complex (k : ℕ) (p : ℝ[X]) :
    Polynomial.map (algebraMap ℝ ℂ) (Polynomial.derivative^[k] p) =
      Polynomial.derivative^[k] (p.map (algebraMap ℝ ℂ)) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, ← Polynomial.derivative_map, ← Function.iterate_succ_apply]

private lemma eval_map_ofReal (P : ℝ[X]) (x : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((Polynomial.eval x P : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [eval_add, hp, hq]
  | monomial n a => simp [eval_monomial, Complex.coe_algebraMap]

private lemma poly_eq_of_eval_cos_eq {P Q : ℝ[X]}
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) Real.pi, P.eval (Real.cos t) = Q.eval (Real.cos t)) :
    P = Q := by
  by_contra hne
  have hdiff : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsub : Real.cos '' Set.Ioo (0 : ℝ) Real.pi ⊆ ↑(P - Q).roots.toFinset := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hdiff, IsRoot.def, eval_sub, h t ht,
      sub_self]
  have hinj : Set.InjOn Real.cos (Set.Ioo 0 Real.pi) :=
    (Real.strictAntiOn_cos.mono Set.Ioo_subset_Icc_self).injOn
  exact ((Set.Ioo_infinite Real.pi_pos).image hinj)
    ((P - Q).roots.toFinset.finite_toSet.subset hsub)

/-- Expansion of the `s`-th derivative `U_N^{(s)}` (`s ≤ N`) in Chebyshev polynomials of the first
kind over `ℝ`:
$$U_N^{(s)}(x) = 2^s s! \sum_{j = 0}^{N - s} \binom{N - j}{s} \binom{s + j}{s}
  T_{N - s - 2j}(x).$$ -/
theorem iterate_derivative_chebyshevU_eq_sum_chebyshevT {N s : ℕ} (hs : s ≤ N) :
    Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ)) =
      C ((2 : ℝ) ^ s * (s ! : ℝ)) *
        ∑ j ∈ Finset.range (N - s + 1),
          C (((N - j).choose s * (s + j).choose s : ℕ) : ℝ) *
            Polynomial.Chebyshev.T ℝ ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ)) := by
  refine poly_eq_of_eval_cos_eq fun t ht ↦ ?_
  set w : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  have hw_arg : (w + w⁻¹) / 2 = (Real.cos t : ℂ) := by
    have hinv : w⁻¹ = Complex.exp (-(t : ℂ) * Complex.I) := by
      dsimp only [w]; rw [← Complex.exp_neg, neg_mul]
    rw [hinv, ← Complex.cos, Complex.ofReal_cos]
  have hevC : (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (N : ℤ))).eval
        ((Real.cos t : ℂ)) =
      (((Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).eval (Real.cos t) : ℝ) :
        ℂ) := by
    rw [← Polynomial.Chebyshev.map_U (algebraMap ℝ ℂ), ← map_iterate_derivative_complex,
      eval_map_ofReal]
  have hid := eval_sq_chebyshevDerivJoukowsky_eq_sum_choose hs (Complex.exp_ne_zero _ : w ≠ 0)
  rw [hw_arg, hevC] at hid
  have hw_pow : w ^ (N - s) = Complex.exp (((N - s : ℕ) : ℂ) * (t : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; ring_nf
  have hw_sq_pow : ∀ j : ℕ, (w ^ 2) ^ j = Complex.exp ((2 * (j : ℂ)) * (t : ℂ) * Complex.I) := by
    intro j; rw [← pow_mul, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have hmul := congrArg
    (fun z : ℂ ↦ Complex.exp (-(((N - s : ℕ) : ℂ) * (t : ℂ) * Complex.I)) * z) hid
  have hlhs : Complex.exp (-(((N - s : ℕ) : ℂ) * (t : ℂ) * Complex.I)) *
      (w ^ (N - s) *
        (((Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).eval
          (Real.cos t) : ℝ) : ℂ)) =
      (((Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).eval
        (Real.cos t) : ℝ) : ℂ) := by
    rw [hw_pow, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have hrhs : Complex.exp (-(((N - s : ℕ) : ℂ) * (t : ℂ) * Complex.I)) *
      ((2 : ℂ) ^ s * (s ! : ℂ) *
        ∑ j ∈ Finset.range (N - s + 1),
          (((N - j).choose s * (s + j).choose s : ℕ) : ℂ) * (w ^ 2) ^ j) =
      (2 : ℂ) ^ s * (s ! : ℂ) *
        ∑ j ∈ Finset.range (N - s + 1),
          (((N - j).choose s * (s + j).choose s : ℕ) : ℂ) *
            Complex.exp ((((2 * (j : ℤ) - ((N : ℤ) - (s : ℤ)) : ℤ) : ℝ) : ℂ) * Complex.I *
              (t : ℂ)) := by
    rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, hw_sq_pow j, ← Complex.exp_add]
    congr 2; rw [Nat.cast_sub hs]; push_cast; ring
  rw [hlhs, hrhs] at hmul
  have hre := congrArg Complex.re hmul
  rw [Complex.ofReal_re] at hre
  rw [hre, show (2 : ℂ) ^ s * (s ! : ℂ) = (((2 : ℝ) ^ s * (s ! : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_sum]
  simp only [eval_mul, eval_C, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp_arg : (((2 * (j : ℤ) - ((N : ℤ) - (s : ℤ)) : ℤ) : ℝ) : ℂ) * Complex.I * (t : ℂ) =
      ((((2 * (j : ℤ) - ((N : ℤ) - (s : ℤ)) : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [show (((N - j).choose s * (s + j).choose s : ℕ) : ℂ) =
      ((((N - j).choose s * (s + j).choose s : ℕ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, hexp_arg, Complex.exp_ofReal_mul_I_re, Polynomial.Chebyshev.T_real_cos]
  congr 1
  rw [show ((2 * (j : ℤ) - ((N : ℤ) - (s : ℤ)) : ℤ) : ℝ) * t =
      -((((N : ℤ) - (s : ℤ) - 2 * (j : ℤ)) : ℝ) * t) by push_cast; ring, Real.cos_neg]
  push_cast; rfl

/-- Complex specialization of the Chebyshev-$T$ derivative expansion (`s ≤ N`). -/
theorem iterate_derivative_chebyshevU_eq_sum_chebyshevT_complex {N s : ℕ} (hs : s ≤ N) :
    Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (N : ℤ)) =
      C ((2 : ℂ) ^ s * (s ! : ℂ)) *
        ∑ j ∈ Finset.range (N - s + 1),
          C (((N - j).choose s * (s + j).choose s : ℕ) : ℂ) *
            Polynomial.Chebyshev.T ℂ ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ)) := by
  have h := congrArg (Polynomial.map (algebraMap ℝ ℂ))
    (iterate_derivative_chebyshevU_eq_sum_chebyshevT hs)
  rw [map_iterate_derivative_complex, Polynomial.Chebyshev.map_U] at h
  rw [h]
  simp only [Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_C, Polynomial.Chebyshev.map_T,
    Complex.coe_algebraMap]
  push_cast; rfl

/-- Antisymmetric reflection vanishing identity (`s ≤ N`) over any commutative ring `R`:
$$\sum_{j = 0}^{N - s} \binom{N - j}{s} \binom{s + j}{s} U_{N - s - 2j - 1}(X) = 0.$$ -/
theorem sum_choose_mul_chebyshevU_sub_one_eq_zero (R : Type*) [CommRing R] {N s : ℕ}
    (hs : s ≤ N) :
    ∑ j ∈ Finset.range (N - s + 1),
        (((N - j).choose s * (s + j).choose s : ℕ) : R[X]) *
          Polynomial.Chebyshev.U R ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ) - 1) = 0 := by
  suffices hZ : ∑ j ∈ Finset.range (N - s + 1),
      (((N - j).choose s * (s + j).choose s : ℕ) : ℤ[X]) *
        Polynomial.Chebyshev.U ℤ ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ) - 1) = 0 by
    simpa [Polynomial.map_sum, Polynomial.map_mul, Polynomial.Chebyshev.map_U] using
      congrArg (Polynomial.map (Int.castRingHom R)) hZ
  set S : ℤ[X] := ∑ j ∈ Finset.range (N - s + 1),
    (((N - j).choose s * (s + j).choose s : ℕ) : ℤ[X]) *
      Polynomial.Chebyshev.U ℤ ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ) - 1)
  have hrefl : S = -S := by
    dsimp only [S]
    conv_lhs => rw [← Finset.sum_range_reflect]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [show N - (N - s + 1 - 1 - j) = s + j by omega,
      show s + (N - s + 1 - 1 - j) = N - j by omega, mul_comm ((s + j).choose s),
      show (N : ℤ) - (s : ℤ) - 2 * ((N - s + 1 - 1 - j : ℕ) : ℤ) - 1 =
        -((N : ℤ) - (s : ℤ) - 2 * (j : ℤ)) - 1 by omega,
      Polynomial.Chebyshev.U_neg_sub_one, mul_neg]
  exact (mul_eq_zero.mp (by linear_combination hrefl : (2 : ℤ[X]) * S = 0)).resolve_left
    (two_ne_zero' ℤ[X])

private lemma sum_choose_mul_chebyshevU_sub_two_eq_neg (R : Type*) [CommRing R] {N s : ℕ}
    (hs : s ≤ N) :
    ∑ j ∈ Finset.range (N - s + 1),
        (((N - j).choose s * (s + j).choose s : ℕ) : R[X]) *
          Polynomial.Chebyshev.U R ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ) - 2) =
      -∑ j ∈ Finset.range (N - s + 1),
        (((N - j).choose s * (s + j).choose s : ℕ) : R[X]) *
          Polynomial.Chebyshev.U R ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ)) := by
  conv_lhs => rw [← Finset.sum_range_reflect]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [show N - (N - s + 1 - 1 - j) = s + j by omega,
    show s + (N - s + 1 - 1 - j) = N - j by omega, mul_comm ((s + j).choose s),
    show (N : ℤ) - (s : ℤ) - 2 * ((N - s + 1 - 1 - j : ℕ) : ℤ) - 2 =
      -((N : ℤ) - (s : ℤ) - 2 * (j : ℤ)) - 2 by omega,
    Polynomial.Chebyshev.U_neg_sub_two, mul_neg]

/-- Full-range signed Chebyshev-$U$ expansion of `U_N^{(s)}` (`s ≤ N`):
$$U_N^{(s)}(x) = 2^s s! \sum_{j = 0}^{N - s} \binom{N - j}{s} \binom{s + j}{s}
  U_{N - s - 2j}(x).$$ -/
theorem iterate_derivative_chebyshevU_eq_sum_chebyshevU {N s : ℕ} (hs : s ≤ N) :
    Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ)) =
      C ((2 : ℝ) ^ s * (s ! : ℝ)) *
        ∑ j ∈ Finset.range (N - s + 1),
          C (((N - j).choose s * (s + j).choose s : ℕ) : ℝ) *
            Polynomial.Chebyshev.U ℝ ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ)) := by
  rw [iterate_derivative_chebyshevU_eq_sum_chebyshevT hs]
  congr 1
  apply mul_left_cancel₀ (two_ne_zero' ℝ[X])
  rw [Finset.mul_sum]
  have hstep : ∀ j : ℕ,
      (2 : ℝ[X]) * (C (((N - j).choose s * (s + j).choose s : ℕ) : ℝ) *
          Polynomial.Chebyshev.T ℝ ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ))) =
        (((N - j).choose s * (s + j).choose s : ℕ) : ℝ[X]) *
          Polynomial.Chebyshev.U ℝ ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ)) -
        (((N - j).choose s * (s + j).choose s : ℕ) : ℝ[X]) *
          Polynomial.Chebyshev.U ℝ ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ) - 2) := fun j ↦ by
    have hTU := Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℝ
      ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ) - 2)
    rw [show (N : ℤ) - (s : ℤ) - 2 * (j : ℤ) - 2 + 2 =
      (N : ℤ) - (s : ℤ) - 2 * (j : ℤ) by omega] at hTU
    rw [C_eq_natCast]
    linear_combination (((N - j).choose s * (s + j).choose s : ℕ) : ℝ[X]) * hTU
  simp_rw [hstep]
  rw [Finset.sum_sub_distrib, sum_choose_mul_chebyshevU_sub_two_eq_neg ℝ hs, sub_neg_eq_add,
    ← two_mul]
  simp_rw [C_eq_natCast]

/-- Shifted signed Chebyshev-$U$ expansion of `U_N^{(s)}` (`s ≤ N`):
$$U_N^{(s)}(x) = -2^s s! \sum_{j = 0}^{N - s} \binom{N - j}{s} \binom{s + j}{s}
  U_{N - s - 2j - 2}(x).$$ -/
theorem iterate_derivative_chebyshevU_eq_neg_sum_chebyshevU_sub_two {N s : ℕ} (hs : s ≤ N) :
    Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ)) =
      -(C ((2 : ℝ) ^ s * (s ! : ℝ)) *
        ∑ j ∈ Finset.range (N - s + 1),
          C (((N - j).choose s * (s + j).choose s : ℕ) : ℝ) *
            Polynomial.Chebyshev.U ℝ ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ) - 2)) := by
  rw [iterate_derivative_chebyshevU_eq_sum_chebyshevU hs]
  have h := sum_choose_mul_chebyshevU_sub_two_eq_neg ℝ hs
  simp_rw [← C_eq_natCast] at h
  rw [h, mul_neg, neg_neg]

/-- The parity correction constant $\Theta_{N, s}$ in the folded Chebyshev-$U$ expansion of
`U_N^{(s)}`: zero when `N - s` is odd, and
$-2^s s! \binom{(N + s)/2}{(N - s)/2}^2$ when `N - s` is even. -/
noncomputable def chebyshevDerivTheta (N s : ℕ) : ℝ :=
  if Odd (N - s) then 0
  else -(2 : ℝ) ^ s * (s ! : ℝ) * (((N + s) / 2).choose ((N - s) / 2) : ℝ) ^ 2

/-- Definitional unfolding of `chebyshevDerivTheta`. -/
theorem chebyshevDerivTheta_def (N s : ℕ) :
    chebyshevDerivTheta N s =
      if Odd (N - s) then 0
      else -(2 : ℝ) ^ s * (s ! : ℝ) * (((N + s) / 2).choose ((N - s) / 2) : ℝ) ^ 2 :=
  rfl

private lemma sum_range_reflect_chebyshevT {N s m k : ℕ} (hs : s ≤ N) (hmk : m + k = N - s) :
    ∑ x ∈ Finset.range k,
        C (((N - (m + 1 + x)).choose s * (s + (m + 1 + x)).choose s : ℕ) : ℝ) *
          Polynomial.Chebyshev.T ℝ ((N : ℤ) - (s : ℤ) - 2 * ((m + 1 + x : ℕ) : ℤ)) =
      ∑ j ∈ Finset.range k,
        C (((N - j).choose s * (s + j).choose s : ℕ) : ℝ) *
          Polynomial.Chebyshev.T ℝ ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ)) := by
  conv_lhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [show N - (m + 1 + (k - 1 - j)) = s + j by omega,
    show s + (m + 1 + (k - 1 - j)) = N - j by omega, mul_comm ((s + j).choose s),
    show (N : ℤ) - (s : ℤ) - 2 * ((m + 1 + (k - 1 - j) : ℕ) : ℤ) =
      -((N : ℤ) - (s : ℤ) - 2 * (j : ℤ)) by omega, Polynomial.Chebyshev.T_neg]

/-- Folded Chebyshev-$U$ difference expansion of `U_N^{(s)}` (`s ≤ N`):
$$U_N^{(s)}(x) = \Theta_{N, s} + 2^s s! \sum_{j = 0}^{\lfloor (N - s)/2 \rfloor}
  \binom{N - j}{s} \binom{s + j}{s}
  \big(U_{N - s - 2j}(x) - U_{N - s - 2j - 2}(x)\big).$$ -/
theorem iterate_derivative_chebyshevU_eq_theta_add_sum {N s : ℕ} (hs : s ≤ N) :
    Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ)) =
      C (chebyshevDerivTheta N s) +
        C ((2 : ℝ) ^ s * (s ! : ℝ)) *
          ∑ j ∈ Finset.range ((N - s) / 2 + 1),
            C (((N - j).choose s * (s + j).choose s : ℕ) : ℝ) *
              (Polynomial.Chebyshev.U ℝ ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ)) -
                Polynomial.Chebyshev.U ℝ ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ) - 2)) := by
  rw [iterate_derivative_chebyshevU_eq_sum_chebyshevT hs]
  have hdiff_eq : ∀ j : ℕ,
      Polynomial.Chebyshev.U ℝ ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ)) -
        Polynomial.Chebyshev.U ℝ ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ) - 2) =
      2 * Polynomial.Chebyshev.T ℝ ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ)) := fun j ↦ by
    simpa [show (N : ℤ) - (s : ℤ) - 2 * (j : ℤ) - 2 + 2 =
      (N : ℤ) - (s : ℤ) - 2 * (j : ℤ) by omega] using
      (Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℝ
        ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ) - 2)).symm
  simp_rw [hdiff_eq]
  have hsum2 : ∀ k : ℕ, ∑ j ∈ Finset.range k,
        C (((N - j).choose s * (s + j).choose s : ℕ) : ℝ) *
          (2 * Polynomial.Chebyshev.T ℝ ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ))) =
      2 * ∑ j ∈ Finset.range k,
        C (((N - j).choose s * (s + j).choose s : ℕ) : ℝ) *
          Polynomial.Chebyshev.T ℝ ((N : ℤ) - (s : ℤ) - 2 * (j : ℤ)) := fun k ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rcases Nat.even_or_odd (N - s) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hnot : ¬Odd (N - s) := Nat.not_odd_iff_even.mpr ⟨m, hm⟩
    have hchoose_symm : ((N + s) / 2).choose s = ((N + s) / 2).choose m := by
      rw [← Nat.choose_symm (by omega : s ≤ (N + s) / 2)]; congr 1; omega
    rw [chebyshevDerivTheta_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      show (N - s) / 2 = m by omega, show N - s + 1 = (m + 1) + m by omega,
      Finset.sum_range_add, Finset.sum_range_succ,
      sum_range_reflect_chebyshevT hs (by omega : m + m = N - s), Finset.sum_range_succ,
      show (N : ℤ) - (s : ℤ) - 2 * (m : ℤ) = 0 by omega, Polynomial.Chebyshev.T_zero,
      show N - m = (N + s) / 2 by omega, show s + m = (N + s) / 2 by omega, hchoose_symm, hsum2 m]
    push_cast; simp only [C_neg, C_mul, C_pow, C_ofNat]; ring
  · have hodd : Odd (N - s) := ⟨m, hm⟩
    rw [chebyshevDerivTheta_def, ite_eq_left_iff.mpr fun h ↦ absurd hodd h, C_0, zero_add,
      show (N - s) / 2 = m by omega, show N - s + 1 = (m + 1) + (m + 1) by omega,
      Finset.sum_range_add, sum_range_reflect_chebyshevT hs (by omega : m + (m + 1) = N - s),
      hsum2 (m + 1)]
    ring

/-! ### 3. Normalized Symmetric Reciprocal Polynomial $F_{N, s}(z)$ -/

/-- Normalized half-angle Joukowsky polynomial
$$F_{N, s}(z) = 2^{-s} \frac{(N - s)!}{N!} z^{(N - s)/2}
  U_N^{(s)}\!\left(\frac{1}{2}(z^{1/2} + z^{-1/2})\right)$$
whose constant term equals `1` for `s ≤ N`. -/
noncomputable def normalizedJoukowskyPoly (N s : ℕ) : ℝ[X] :=
  C ((2 : ℝ)⁻¹ ^ s * (((N - s)! : ℝ) / (N ! : ℝ))) * chebyshevDerivJoukowsky N s

/-- Definitional unfolding of `normalizedJoukowskyPoly`. -/
theorem normalizedJoukowskyPoly_def (N s : ℕ) :
    normalizedJoukowskyPoly N s =
      C ((2 : ℝ)⁻¹ ^ s * (((N - s)! : ℝ) / (N ! : ℝ))) * chebyshevDerivJoukowsky N s :=
  rfl

private lemma normFactor_ne_zero (N s : ℕ) :
    (2 : ℝ)⁻¹ ^ s * (((N - s)! : ℝ) / (N ! : ℝ)) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num))
    (div_ne_zero (cast_fac_ne_zero _) (cast_fac_ne_zero _))

private lemma normFactor_mul_lead (N s : ℕ) :
    ((2 : ℝ)⁻¹ ^ s * (((N - s)! : ℝ) / (N ! : ℝ))) *
      ((2 : ℝ) ^ s * (N ! : ℝ) / ((N - s)! : ℝ)) = 1 := by
  have h2 : (2 : ℝ) ^ s ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [inv_pow]; field_simp [cast_fac_ne_zero, h2]

private lemma normFactor_mul_two_pow_factorial {N s : ℕ} (hs : s ≤ N) :
    ((2 : ℝ)⁻¹ ^ s * (((N - s)! : ℝ) / (N ! : ℝ))) * ((2 : ℝ) ^ s * (s ! : ℝ)) =
      (N.choose s : ℝ)⁻¹ := by
  have hch : (N.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hs).ne'
  have h2 : (2 : ℝ) ^ s ≠ 0 := pow_ne_zero _ two_ne_zero
  have hfac : (N.choose s : ℝ) * (s ! : ℝ) * ((N - s)! : ℝ) = (N ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hs
  rw [inv_pow]; field_simp [cast_fac_ne_zero, hch, h2]; linarith

/-- For `s ≤ N`, `F_{N, s}(0) = 1`. -/
@[simp, grind =]
theorem eval_zero_normalizedJoukowskyPoly {N s : ℕ} (hs : s ≤ N) :
    (normalizedJoukowskyPoly N s).eval 0 = 1 := by
  rw [normalizedJoukowskyPoly_def, eval_mul, eval_C, eval_zero_chebyshevDerivJoukowsky hs,
    normFactor_mul_lead]

/-- At `s = N`, `F_{N, N}(z) = 1`. -/
@[simp, grind =]
theorem normalizedJoukowskyPoly_self (N : ℕ) : normalizedJoukowskyPoly N N = 1 := by
  rw [normalizedJoukowskyPoly_def, chebyshevDerivJoukowsky_self, ← C_mul]
  have h := normFactor_mul_lead N N
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one] at h ⊢
  rw [h, C_1]

/-- Exact degree `(normalizedJoukowskyPoly N s).natDegree = N - s` for `s ≤ N`. -/
theorem natDegree_normalizedJoukowskyPoly {N s : ℕ} (hs : s ≤ N) :
    (normalizedJoukowskyPoly N s).natDegree = N - s := by
  rw [normalizedJoukowskyPoly_def, natDegree_C_mul (normFactor_ne_zero N s),
    natDegree_chebyshevDerivJoukowsky hs]

/-- For `s ≤ N`, `normalizedJoukowskyPoly N s` is monic. -/
theorem monic_normalizedJoukowskyPoly {N s : ℕ} (hs : s ≤ N) :
    (normalizedJoukowskyPoly N s).Monic := by
  rw [Monic.def, normalizedJoukowskyPoly_def, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_chebyshevDerivJoukowsky hs, normFactor_mul_lead]

/-- For `s ≤ N`, `normalizedJoukowskyPoly N s` is self-reciprocal. -/
theorem isSelfReciprocal_normalizedJoukowskyPoly {N s : ℕ} (hs : s ≤ N) :
    (normalizedJoukowskyPoly N s).IsSelfReciprocal := by
  rw [Polynomial.isSelfReciprocal_iff, normalizedJoukowskyPoly_def, reverse_mul_of_domain,
    reverse_C, reverse_chebyshevDerivJoukowsky hs]

/-- All complex zeros of `normalizedJoukowskyPoly N s` (`s ≤ N`) lie on the unit circle. -/
theorem allRootsOnUnitCircle_normalizedJoukowskyPoly {N s : ℕ} (hs : s ≤ N) :
    AllRootsOnUnitCircle (normalizedJoukowskyPoly N s) :=
  AllRootsOnUnitCircle.C_mul (normFactor_ne_zero N s)
    (allRootsOnUnitCircle_chebyshevDerivJoukowsky hs)

/-- Binomial power-basis expansion of `normalizedJoukowskyPoly N s` (`s ≤ N`):
$$F_{N, s}(z) = \binom{N}{s}^{-1} \sum_{j = 0}^{N - s}
  \binom{N - j}{s} \binom{s + j}{s} z^j.$$ -/
theorem normalizedJoukowskyPoly_eq_sum_choose {N s : ℕ} (hs : s ≤ N) :
    normalizedJoukowskyPoly N s =
      C ((N.choose s : ℝ)⁻¹) *
        ∑ j ∈ Finset.range (N - s + 1),
          C (((N - j).choose s * (s + j).choose s : ℕ) : ℝ) * X ^ j := by
  rw [normalizedJoukowskyPoly_def, chebyshevDerivJoukowsky_eq_sum_choose hs, ← mul_assoc, ← C_mul,
    normFactor_mul_two_pow_factorial hs]

/-- Positive-zero unit-circle quadratic factorization of `normalizedJoukowskyPoly N s` (`s ≤ N`). -/
theorem normalizedJoukowskyPoly_eq_prod {N s : ℕ} (hs : s ≤ N) :
    normalizedJoukowskyPoly N s =
      (if Odd (N - s) then 1 + X else 1) *
        ∏ j : Fin ((N - s) / 2),
          (X ^ 2 + 1 + 2 * X * C (1 - 2 * chebyshevDerivPosRoot N s j ^ 2)) := by
  rw [normalizedJoukowskyPoly_def, chebyshevDerivJoukowsky_eq_prod hs, ← mul_assoc, ← mul_assoc,
    ← C_mul, normFactor_mul_lead, C_1, one_mul]

/-! ### 4. Antisymmetric Multiplier Identity, Convolution Coefficients, and Extremals -/

private noncomputable def factorialJoukowskySum (N s : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (N - s + 1),
    C ((((N - j)! * (j + s)! : ℕ) : ℝ) / ((j ! * (N - j - s)! : ℕ) : ℝ)) * X ^ j

private lemma factorialJoukowskySum_eq_mul_chooseJoukowskySum {N s : ℕ} (hs : s ≤ N) :
    factorialJoukowskySum N s = C ((s ! : ℝ) ^ 2) * chooseJoukowskySum N s := by
  rw [factorialJoukowskySum, chooseJoukowskySum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [← mul_assoc, ← C_mul]
  congr 2
  have hf1 := Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ N - j)
  have hf2 := Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ s + j)
  rw [show s + j - s = j by omega] at hf2
  rw [← show s + j = j + s by omega]
  have hc1 : (((N - j).choose s : ℝ) * (s ! : ℝ) * ((N - j - s)! : ℝ)) = ((N - j)! : ℝ) := by
    exact_mod_cast hf1
  have hc2 : (((s + j).choose s : ℝ) * (s ! : ℝ) * (j ! : ℝ)) = ((s + j)! : ℝ) := by
    exact_mod_cast hf2
  have hden : ((j ! * (N - j - s)! : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  rw [div_eq_iff hden]
  push_cast
  rw [← hc1, ← hc2]
  ring

private lemma one_sub_X_mul_geom_sum (N : ℕ) :
    (1 - X : ℝ[X]) * ∑ j ∈ Finset.range (N + 1), X ^ j = 1 - X ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ X (n + 1)]; ring

private noncomputable def eq7LHS (N s : ℕ) : ℝ[X] :=
  (1 - X) ^ (2 * s + 1) * factorialJoukowskySum N s

private noncomputable def eq7DiffOp (N s : ℕ) (P : ℝ[X]) : ℝ[X] :=
  2 * X * (1 - X) * P.derivative +
    (C ((N + 3 * s + 2 : ℕ) : ℝ) * X - C ((N - s : ℕ) : ℝ)) * P

private lemma eq7LHS_succ {N s : ℕ} (hs : s + 1 ≤ N) :
    eq7LHS N (s + 1) = -C ((s + 1 : ℕ) : ℝ) * eq7DiffOp N s (eq7LHS N s) := by
  have hs0 : s ≤ N := Nat.le_of_succ_le hs
  have hG_rec : (1 - X) * factorialJoukowskySum N (s + 1) =
      -C ((s + 1 : ℕ) : ℝ) *
        (2 * X * (factorialJoukowskySum N s).derivative -
          C ((N - s : ℕ) : ℝ) * factorialJoukowskySum N s) := by
    rw [factorialJoukowskySum_eq_mul_chooseJoukowskySum hs,
      factorialJoukowskySum_eq_mul_chooseJoukowskySum hs0, derivative_C_mul]
    have hm := congrArg (fun P : ℝ[X] ↦ -C ((s ! : ℝ) ^ 2 * ((s + 1 : ℕ) : ℝ)) * P)
      (mul_sub_one_chooseJoukowskySum_succ hs)
    have hl : -C ((s ! : ℝ) ^ 2 * ((s + 1 : ℕ) : ℝ)) *
          ((X - 1) * C ((s + 1 : ℕ) : ℝ) * chooseJoukowskySum N (s + 1)) =
        (1 - X) * (C (((s + 1)! : ℝ) ^ 2) * chooseJoukowskySum N (s + 1)) := by
      rw [Nat.factorial_succ]; push_cast; simp only [C_mul, C_pow, C_add, C_1]; ring
    have hr : -C ((s ! : ℝ) ^ 2 * ((s + 1 : ℕ) : ℝ)) *
          (2 * X * (chooseJoukowskySum N s).derivative -
            C ((N - s : ℕ) : ℝ) * chooseJoukowskySum N s) =
        -C ((s + 1 : ℕ) : ℝ) *
          (2 * X * (C ((s ! : ℝ) ^ 2) * (chooseJoukowskySum N s).derivative) -
            C ((N - s : ℕ) : ℝ) * (C ((s ! : ℝ) ^ 2) * chooseJoukowskySum N s)) := by
      simp only [C_mul]; ring
    rw [hl, hr] at hm
    exact hm
  have hpow_deriv : ((1 - X : ℝ[X]) ^ (2 * s + 1)).derivative =
      -C ((2 * s + 1 : ℕ) : ℝ) * (1 - X) ^ (2 * s) := by
    rw [derivative_pow, show 2 * s + 1 - 1 = 2 * s by omega, derivative_sub, derivative_one,
      derivative_X, zero_sub]; ring
  have hH_deriv : (1 - X) * (eq7LHS N s).derivative =
      -C ((2 * s + 1 : ℕ) : ℝ) * eq7LHS N s +
        (1 - X) ^ (2 * s + 2) * (factorialJoukowskySum N s).derivative := by
    rw [eq7LHS, derivative_mul, hpow_deriv]
    have hp1 : (1 - X : ℝ[X]) * (1 - X) ^ (2 * s) = (1 - X) ^ (2 * s + 1) :=
      (pow_succ' (1 - X) (2 * s)).symm
    have hp2 : (1 - X : ℝ[X]) * (1 - X) ^ (2 * s + 1) = (1 - X) ^ (2 * s + 2) :=
      (pow_succ' (1 - X) (2 * s + 1)).symm
    linear_combination -C ((2 * s + 1 : ℕ) : ℝ) * factorialJoukowskySum N s * hp1 +
      (factorialJoukowskySum N s).derivative * hp2
  have hLHS1 : eq7LHS N (s + 1) =
      (1 - X) ^ (2 * s + 2) * ((1 - X) * factorialJoukowskySum N (s + 1)) := by
    rw [eq7LHS, show 2 * (s + 1) + 1 = (2 * s + 2) + 1 by omega, pow_succ]; ring
  have h1X_H : (1 - X) ^ (2 * s + 2) * factorialJoukowskySum N s = (1 - X) * eq7LHS N s := by
    rw [eq7LHS, pow_succ' (1 - X) (2 * s + 1)]; ring
  have hsub_d : (1 - X) ^ (2 * s + 2) * (factorialJoukowskySum N s).derivative =
      (1 - X) * (eq7LHS N s).derivative + C ((2 * s + 1 : ℕ) : ℝ) * eq7LHS N s := by
    linear_combination -hH_deriv
  have hcast_coeff : C ((N + 3 * s + 2 : ℕ) : ℝ) =
      2 * C ((2 * s + 1 : ℕ) : ℝ) + C ((N - s : ℕ) : ℝ) := by
    rw [← C_ofNat, ← C_mul, ← C_add]
    exact congrArg C (by exact_mod_cast (show 2 * (2 * s + 1) + (N - s) = N + 3 * s + 2 by
      omega).symm)
  rw [hLHS1, hG_rec, show (1 - X) ^ (2 * s + 2) *
      (-C ((s + 1 : ℕ) : ℝ) *
        (2 * X * (factorialJoukowskySum N s).derivative -
          C ((N - s : ℕ) : ℝ) * factorialJoukowskySum N s)) =
    -C ((s + 1 : ℕ) : ℝ) *
      (2 * X * ((1 - X) ^ (2 * s + 2) * (factorialJoukowskySum N s).derivative) -
        C ((N - s : ℕ) : ℝ) * ((1 - X) ^ (2 * s + 2) * factorialJoukowskySum N s)) by ring,
    h1X_H, hsub_d, eq7DiffOp, hcast_coeff]; ring

private lemma eq7DiffOp_sum {ι : Type*} (N s : ℕ) (S : Finset ι) (f : ι → ℝ[X]) :
    eq7DiffOp N s (∑ i ∈ S, f i) = ∑ i ∈ S, eq7DiffOp N s (f i) := by
  rw [eq7DiffOp, derivative_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; rfl

private lemma eq7DiffOp_C_mul (N s : ℕ) (c : ℝ) (P : ℝ[X]) :
    eq7DiffOp N s (C c * P) = C c * eq7DiffOp N s P := by
  rw [eq7DiffOp, eq7DiffOp, derivative_C_mul]; ring

private lemma eq7DiffOp_X_pow (N s k : ℕ) :
    eq7DiffOp N s (X ^ k) =
      C (2 * (k : ℝ) - ((N - s : ℕ) : ℝ)) * X ^ k +
        C (((N + 3 * s + 2 : ℕ) : ℝ) - 2 * (k : ℝ)) * X ^ (k + 1) := by
  rw [eq7DiffOp]
  cases k with
  | zero =>
    simp only [pow_zero, derivative_one, mul_zero, zero_add, Nat.cast_zero, sub_zero, zero_sub,
      C_neg, pow_one, mul_one]; ring
  | succ m =>
    rw [derivative_X_pow, Nat.add_sub_cancel]
    have h1 : (2 * X * (1 - X)) * (C ((m + 1 : ℕ) : ℝ) * X ^ m) =
        C (2 * ((m + 1 : ℕ) : ℝ)) * X ^ (m + 1) -
          C (2 * ((m + 1 : ℕ) : ℝ)) * X ^ (m + 1 + 1) := by
      simp only [C_mul, C_ofNat]; rw [pow_succ' X (m + 1), pow_succ' X m]; ring
    rw [h1]; simp only [C_sub, C_mul, C_ofNat]; rw [pow_succ' X (m + 1)]; ring

private lemma eq7DiffOp_pair {N s j : ℕ} (hs : s ≤ N) (hj : j ≤ s) :
    eq7DiffOp N s (X ^ j - X ^ (N + s + 1 - j)) =
      C (2 * (j : ℝ) - ((N - s : ℕ) : ℝ)) * (X ^ j - X ^ (N + (s + 1) + 1 - j)) +
        C (((N + 3 * s + 2 : ℕ) : ℝ) - 2 * (j : ℝ)) *
          (X ^ (j + 1) - X ^ (N + (s + 1) + 1 - (j + 1))) := by
  have hsub : eq7DiffOp N s (X ^ j - X ^ (N + s + 1 - j)) =
      eq7DiffOp N s (X ^ j) - eq7DiffOp N s (X ^ (N + s + 1 - j)) := by
    simp only [eq7DiffOp, derivative_sub]; ring
  rw [hsub, eq7DiffOp_X_pow, eq7DiffOp_X_pow,
    show N + s + 1 - j + 1 = N + (s + 1) + 1 - j by omega,
    show N + (s + 1) + 1 - (j + 1) = N + s + 1 - j by omega,
    show 2 * ((N + s + 1 - j : ℕ) : ℝ) - ((N - s : ℕ) : ℝ) =
      ((N + 3 * s + 2 : ℕ) : ℝ) - 2 * (j : ℝ) by
      rw [Nat.cast_sub (by omega : j ≤ N + s + 1), Nat.cast_sub hs]; push_cast; ring,
    show ((N + 3 * s + 2 : ℕ) : ℝ) - 2 * ((N + s + 1 - j : ℕ) : ℝ) =
      2 * (j : ℝ) - ((N - s : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : j ≤ N + s + 1), Nat.cast_sub hs]; push_cast; ring]; ring

private noncomputable def eq7Coeff (N s j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j *
    (((s ! * s ! * (N + s + 1)! * (N - j)! : ℕ) : ℝ) /
      ((N - s)! * j ! * (s - j)! * (N + s + 1 - j)! : ℕ))

private noncomputable def eq7RHS (N s : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (s + 1), C (eq7Coeff N s j) * (X ^ j - X ^ (N + s + 1 - j))

private lemma eq7RHS_succ {N s : ℕ} (hs : s + 1 ≤ N) :
    -C ((s + 1 : ℕ) : ℝ) * eq7DiffOp N s (eq7RHS N s) = eq7RHS N (s + 1) := by
  have hs0 : s ≤ N := Nat.le_of_succ_le hs
  rw [eq7RHS, eq7DiffOp_sum]
  have hneg_mul : -C ((s + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (s + 1),
        eq7DiffOp N s (C (eq7Coeff N s i) * (X ^ i - X ^ (N + s + 1 - i))) =
      ∑ j ∈ Finset.range (s + 1),
        (C (-((s + 1 : ℕ) : ℝ) * eq7Coeff N s j * (2 * (j : ℝ) - ((N - s : ℕ) : ℝ))) *
            (X ^ j - X ^ (N + (s + 1) + 1 - j)) +
          C (-((s + 1 : ℕ) : ℝ) * eq7Coeff N s j *
              (((N + 3 * s + 2 : ℕ) : ℝ) - 2 * (j : ℝ))) *
            (X ^ (j + 1) - X ^ (N + (s + 1) + 1 - (j + 1)))) := by
    rw [← neg_one_mul, mul_assoc, Finset.mul_sum, ← neg_one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [eq7DiffOp_C_mul, eq7DiffOp_pair hs0 (by omega)]; simp only [C_neg, C_mul]; ring
  rw [hneg_mul, Finset.sum_add_distrib, Finset.sum_range_succ' _ s, Finset.sum_range_succ _ s,
    eq7RHS, Finset.sum_range_succ _ (s + 1), Finset.sum_range_succ' _ s]
  have hs1_fac : ((s + 1)! : ℕ) = (s + 1) * s ! := Nat.factorial_succ s
  have hNs1_fac : ((N + (s + 1) + 1)! : ℕ) = (N + s + 2) * (N + s + 1)! := by
    rw [show N + (s + 1) + 1 = (N + s + 1) + 1 by omega, Nat.factorial_succ]
  have hNs_fac : ((N - s)! : ℕ) = (N - s) * (N - (s + 1))! := by
    rw [factorial_eq_mul_pred (by omega), show N - s - 1 = N - (s + 1) by omega]
  have hj0 : -((s + 1 : ℕ) : ℝ) * eq7Coeff N s 0 * (2 * ((0 : ℕ) : ℝ) - ((N - s : ℕ) : ℝ)) =
      eq7Coeff N (s + 1) 0 := by
    simp only [eq7Coeff, pow_zero, one_mul, Nat.sub_zero, Nat.factorial_zero, mul_one,
      Nat.cast_zero]
    have hNs0_ne : ((N - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hs1_ne : ((s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hM2_ne : ((N + s + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hNs_fac, hs1_fac, hNs1_fac]; push_cast
    field_simp [cast_fac_ne_zero, hNs0_ne, hs1_ne, hM2_ne]; ring
  have htop : -((s + 1 : ℕ) : ℝ) * eq7Coeff N s s *
        (((N + 3 * s + 2 : ℕ) : ℝ) - 2 * (s : ℝ)) =
      eq7Coeff N (s + 1) (s + 1) := by
    simp only [eq7Coeff, Nat.sub_self, Nat.factorial_zero, mul_one]
    have hs1_ne : ((s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show N + s + 1 - s = N + 1 by omega, show N + (s + 1) + 1 - (s + 1) = N + 1 by omega,
      hs1_fac, hNs1_fac, show (-1 : ℝ) ^ (s + 1) = -((-1 : ℝ) ^ s) by rw [pow_succ]; ring,
      show ((N + 3 * s + 2 : ℕ) : ℝ) - 2 * (s : ℝ) = ((N + s + 2 : ℕ) : ℝ) by push_cast; ring]
    push_cast; field_simp [cast_fac_ne_zero, hs1_ne]
  have hmid : ∀ k ∈ Finset.range s,
      -((s + 1 : ℕ) : ℝ) * eq7Coeff N s (k + 1) * (2 * ((k + 1 : ℕ) : ℝ) - ((N - s : ℕ) : ℝ)) +
        (-((s + 1 : ℕ) : ℝ) * eq7Coeff N s k * (((N + 3 * s + 2 : ℕ) : ℝ) - 2 * (k : ℝ))) =
      eq7Coeff N (s + 1) (k + 1) := by
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [eq7Coeff]
    have hsk_fac : ((s - k)! : ℕ) = (s - k) * (s - (k + 1))! := by
      rw [factorial_eq_mul_pred (by omega), show s - k - 1 = s - (k + 1) by omega]
    have hNk_fac : ((N - k)! : ℕ) = (N - k) * (N - (k + 1))! := by
      rw [factorial_eq_mul_pred (by omega), show N - k - 1 = N - (k + 1) by omega]
    have hMk_fac : ((N + s + 1 - k)! : ℕ) = (N + s + 1 - k) * (N + s + 1 - (k + 1))! := by
      rw [factorial_eq_mul_pred (by omega), show N + s + 1 - k - 1 = N + s + 1 - (k + 1) by omega]
    have hd5 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hd6 : ((s - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd7 : ((N - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd8 : ((N + s + 1 - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) by rw [pow_succ]; ring,
      show s + 1 - (k + 1) = s - k by omega,
      show N + (s + 1) + 1 - (k + 1) = N + s + 1 - k by omega,
      Nat.factorial_succ k, hsk_fac, hNk_fac, hNs_fac, hs1_fac, hNs1_fac, hMk_fac]
    push_cast; field_simp [cast_fac_ne_zero, hd5, hd6, hd7, hd8]
    rw [Nat.cast_sub (by omega : k ≤ s), Nat.cast_sub (by omega : k ≤ N),
      Nat.cast_sub hs0, Nat.cast_sub (by omega : k ≤ N + s + 1)]; push_cast; ring
  rw [hj0, htop]
  have hsum_mid : (∑ k ∈ Finset.range s,
        C (-((s + 1 : ℕ) : ℝ) * eq7Coeff N s (k + 1) *
            (2 * ((k + 1 : ℕ) : ℝ) - ((N - s : ℕ) : ℝ))) *
          (X ^ (k + 1) - X ^ (N + (s + 1) + 1 - (k + 1)))) +
      (∑ j ∈ Finset.range s,
        C (-((s + 1 : ℕ) : ℝ) * eq7Coeff N s j *
            (((N + 3 * s + 2 : ℕ) : ℝ) - 2 * (j : ℝ))) *
          (X ^ (j + 1) - X ^ (N + (s + 1) + 1 - (j + 1)))) =
      ∑ k ∈ Finset.range s,
        C (eq7Coeff N (s + 1) (k + 1)) *
          (X ^ (k + 1) - X ^ (N + (s + 1) + 1 - (k + 1))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [← add_mul, ← C_add, hmid k hk]
  linear_combination hsum_mid

/-- Factorial multiplier identity (`s ≤ N`):
$$(1 - z)^{2s + 1} \sum_{j = 0}^{N - s} \frac{(N - j)! (j + s)!}{j! (N - j - s)!} z^j
  = \frac{s! s! (N + s + 1)!}{(N - s)!} \sum_{j = 0}^{s} (-1)^j
      \frac{(N - j)!}{j! (s - j)! (N + s + 1 - j)!}
      \big(z^j - z^{N + s + 1 - j}\big).$$ -/
theorem one_sub_X_pow_mul_sum_factorial_eq {N s : ℕ} (hs : s ≤ N) :
    (1 - X) ^ (2 * s + 1) *
        ∑ j ∈ Finset.range (N - s + 1),
          C ((((N - j)! * (j + s)! : ℕ) : ℝ) / ((j ! * (N - j - s)! : ℕ) : ℝ)) * X ^ j =
      C (((s ! * s ! * (N + s + 1)! : ℕ) : ℝ) / ((N - s)! : ℝ)) *
        ∑ j ∈ Finset.range (s + 1),
          C ((-1 : ℝ) ^ j *
              (((N - j)! : ℝ) / ((j ! * (s - j)! * (N + s + 1 - j)! : ℕ) : ℝ))) *
            (X ^ j - X ^ (N + s + 1 - j)) := by
  have heq : eq7LHS N s = eq7RHS N s := by
    induction s with
    | zero =>
      dsimp only [eq7LHS, factorialJoukowskySum, eq7RHS, eq7Coeff]
      simp only [mul_zero, zero_add, add_zero, pow_one, Nat.sub_zero, Finset.range_one,
        Finset.sum_singleton, pow_zero, Nat.factorial_zero, mul_one, one_mul]
      have hdiv1 : ∀ j : ℕ, ((((N - j)! * j ! : ℕ) : ℝ) / ((j ! * (N - j)! : ℕ) : ℝ)) = 1 :=
        fun j ↦ by
          rw [mul_comm (N - j)!]
          exact div_self (Nat.cast_ne_zero.mpr
            (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)))
      have hdiv2 : ((((N + 1)! * N ! : ℕ) : ℝ) / ((N ! * (N + 1)! : ℕ) : ℝ)) = 1 := by
        rw [mul_comm (N + 1)!]
        exact div_self (Nat.cast_ne_zero.mpr
          (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)))
      simp_rw [hdiv1, C_1, one_mul]
      rw [hdiv2, C_1, one_mul, one_sub_X_mul_geom_sum]
    | succ s ih => rw [eq7LHS_succ hs, ih (Nat.le_of_succ_le hs), eq7RHS_succ hs]
  change eq7LHS N s = _
  rw [heq, eq7RHS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, ← C_mul]; congr 2; dsimp only [eq7Coeff]; push_cast; ring

/-- **Antisymmetric Multiplier Identity for $F_{N, s}$**: for `s ≤ N`,
$$(1 - z)^{2s + 1} F_{N, s}(z) = \binom{N}{s}^{-1} \sum_{j = 0}^{s} (-1)^j
  \binom{N + s + 1}{j} \binom{N - j}{N - s} \big(z^j - z^{N + s + 1 - j}\big).$$ -/
theorem one_sub_X_pow_mul_normalizedJoukowskyPoly {N s : ℕ} (hs : s ≤ N) :
    (1 - X) ^ (2 * s + 1) * normalizedJoukowskyPoly N s =
      C ((N.choose s : ℝ)⁻¹) *
        ∑ j ∈ Finset.range (s + 1),
          C ((-1 : ℝ) ^ j * ((N + s + 1).choose j : ℝ) * ((N - j).choose (N - s) : ℝ)) *
            (X ^ j - X ^ (N + s + 1 - j)) := by
  have hch : (N.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hs).ne'
  have hcN : (N.choose s : ℝ) * (s ! : ℝ) * ((N - s)! : ℝ) = (N ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hs
  have hF : normalizedJoukowskyPoly N s =
      C (((N - s)! : ℝ) / ((N ! * s ! : ℕ) : ℝ)) * factorialJoukowskySum N s := by
    rw [normalizedJoukowskyPoly_eq_sum_choose hs,
      factorialJoukowskySum_eq_mul_chooseJoukowskySum hs, ← mul_assoc, ← C_mul]
    congr 2; push_cast; field_simp [cast_fac_ne_zero, hch]; linarith
  rw [hF, show (1 - X) ^ (2 * s + 1) * (C _ * factorialJoukowskySum N s) =
      C (((N - s)! : ℝ) / ((N ! * s ! : ℕ) : ℝ)) *
        ((1 - X) ^ (2 * s + 1) * factorialJoukowskySum N s) by ring,
    factorialJoukowskySum, one_sub_X_pow_mul_sum_factorial_eq hs, ← mul_assoc, ← C_mul,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  simp only [← mul_assoc, ← C_mul]; congr 2
  have hfNj := Nat.choose_mul_factorial_mul_factorial (by omega : N - s ≤ N - j)
  rw [show N - j - (N - s) = s - j by omega] at hfNj
  have hcM : (((N + s + 1).choose j : ℝ) * (j ! : ℝ) * ((N + s + 1 - j)! : ℝ)) =
      (((N + s + 1)! : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ N + s + 1)
  have hcNj : (((N - j).choose (N - s) : ℝ) * ((N - s)! : ℝ) * ((s - j)! : ℝ)) =
      (((N - j)! : ℕ) : ℝ) := by exact_mod_cast hfNj
  push_cast; field_simp [cast_fac_ne_zero, hch]; rw [← hcN, ← hcM, ← hcNj]; ring

/-- The `z^p` convolution coefficient `A_p` of
$(1 - z)^{2s + 1} \sum_{j = 0}^{N - s} \frac{(N - j)!(j + s)!}{j!(N - j - s)!} z^j$. -/
noncomputable def convCoeffA (N s p : ℕ) : ℝ :=
  ((1 - X) ^ (2 * s + 1) *
    ∑ j ∈ Finset.range (N - s + 1),
      C ((((N - j)! * (j + s)! : ℕ) : ℝ) / ((j ! * (N - j - s)! : ℕ) : ℝ)) * X ^ j).coeff p

/-- Definitional unfolding of `convCoeffA`. -/
theorem convCoeffA_def (N s p : ℕ) :
    convCoeffA N s p =
      ((1 - X) ^ (2 * s + 1) *
        ∑ j ∈ Finset.range (N - s + 1),
          C ((((N - j)! * (j + s)! : ℕ) : ℝ) / ((j ! * (N - j - s)! : ℕ) : ℝ)) * X ^ j).coeff p :=
  rfl

private lemma coeff_one_sub_X_pow (m k : ℕ) :
    ((1 - X : ℝ[X]) ^ m).coeff k = (-1 : ℝ) ^ k * (m.choose k : ℝ) := by
  induction m generalizing k with
  | zero => cases k <;> simp [coeff_one]
  | succ m ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub]
    cases k with
    | zero => simp [ih 0]
    | succ k =>
      rw [coeff_mul_X, ih (k + 1), ih k, Nat.choose_succ_succ, pow_succ (-1 : ℝ) k]
      push_cast; ring

private lemma coeff_mul_X_pow_eq (P : ℝ[X]) (j p : ℕ) :
    (P * X ^ j).coeff p = if j ≤ p then P.coeff (p - j) else 0 := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    cases p with
    | zero => simp
    | succ p =>
      rw [coeff_mul_X, ih p]
      simp [show (j + 1 ≤ p + 1) ↔ (j ≤ p) by omega, show p + 1 - (j + 1) = p - j by omega]

/-- Explicit binomial convolution sum representation of `convCoeffA N s p`. -/
theorem convCoeffA_eq_sum_choose (N s p : ℕ) :
    convCoeffA N s p =
      ∑ j ∈ Finset.range (N - s + 1),
        if j ≤ p then
          (-1 : ℝ) ^ (p - j) *
            ((((N - j)! * (j + s)! : ℕ) : ℝ) / ((j ! * (N - j - s)! : ℕ) : ℝ)) *
            ((2 * s + 1).choose (p - j) : ℝ)
        else 0 := by
  rw [convCoeffA_def, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (1 - X) ^ (2 * s + 1) *
      (C ((((N - j)! * (j + s)! : ℕ) : ℝ) / ((j ! * (N - j - s)! : ℕ) : ℝ)) * X ^ j) =
    C ((((N - j)! * (j + s)! : ℕ) : ℝ) / ((j ! * (N - j - s)! : ℕ) : ℝ)) *
      ((1 - X) ^ (2 * s + 1) * X ^ j) by ring, coeff_C_mul, coeff_mul_X_pow_eq]
  split_ifs
  · rw [coeff_one_sub_X_pow]; ring
  · ring

/-- Explicit factorial convolution sum representation of `convCoeffA N s p` over its active index
support `{j ≤ N - s | j ≤ p ∧ p ≤ 2s + 1 + j}`. -/
theorem convCoeffA_eq_sum_factorial (N s p : ℕ) :
    convCoeffA N s p =
      ∑ j ∈ (Finset.range (N - s + 1)).filter (fun j ↦ j ≤ p ∧ p ≤ 2 * s + 1 + j),
        (-1 : ℝ) ^ (p - j) *
          ((((N - j)! * (j + s)! * (2 * s + 1)! : ℕ) : ℝ) /
            ((j ! * (N - j - s)! * (p - j)! * (2 * s + 1 + j - p)! : ℕ) : ℝ)) := by
  rw [convCoeffA_eq_sum_choose, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjp : j ≤ p
  · by_cases hp2 : p ≤ 2 * s + 1 + j
    · have hcond : j ≤ p ∧ p ≤ 2 * s + 1 + j := ⟨hjp, hp2⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hjp h, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      have hf := Nat.choose_mul_factorial_mul_factorial (by omega : p - j ≤ 2 * s + 1)
      rw [show 2 * s + 1 - (p - j) = 2 * s + 1 + j - p by omega] at hf
      have hc : (((2 * s + 1).choose (p - j) : ℝ) * ((p - j)! : ℝ) *
          ((2 * s + 1 + j - p)! : ℝ)) = (((2 * s + 1)! : ℕ) : ℝ) := by exact_mod_cast hf
      push_cast; field_simp [cast_fac_ne_zero]; rw [← hc]
    · have hnot : ¬(j ≤ p ∧ p ≤ 2 * s + 1 + j) := fun h ↦ hp2 h.2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hjp h, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
        Nat.choose_eq_zero_of_lt (by omega : 2 * s + 1 < p - j)]; simp
  · have hnot : ¬(j ≤ p ∧ p ≤ 2 * s + 1 + j) := fun h ↦ hjp h.1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjp, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

private lemma convCoeffA_eq_coeff_antisymmetric {N s p : ℕ} (hs : s ≤ N) :
    convCoeffA N s p =
      (antisymmetricReciprocalPoly N s fun j ↦
        (((s ! * s ! * (N + s + 1)! * (N - j)! : ℕ) : ℝ) /
          ((j ! * (N - s)! * (s - j)! * (N + s + 1 - j)! : ℕ) : ℝ))).coeff p := by
  rw [convCoeffA_def, one_sub_X_pow_mul_sum_factorial_eq hs, Finset.mul_sum,
    antisymmetricReciprocalPoly_def]
  refine congrArg (fun P : ℝ[X] ↦ P.coeff p) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [← mul_assoc, ← C_mul]
  congr 2; push_cast; ring

/-- Closed-form factorial evaluation of `convCoeffA N s p` for `p ≤ s ≤ N`:
$$A_p = (-1)^p \frac{s! s! (N + s + 1)! (N - p)!}{p! (N - s)! (s - p)! (N + s + 1 - p)!}.$$ -/
theorem convCoeffA_eq {N s p : ℕ} (hs : s ≤ N) (hp : p ≤ s) :
    convCoeffA N s p =
      (-1 : ℝ) ^ p *
        (((s ! * s ! * (N + s + 1)! * (N - p)! : ℕ) : ℝ) /
          ((p ! * (N - s)! * (s - p)! * (N + s + 1 - p)! : ℕ) : ℝ)) := by
  rw [convCoeffA_eq_coeff_antisymmetric hs, coeff_antisymmetricReciprocalPoly_low hs _ hp]

/-- Middle-gap vanishing of `convCoeffA N s p`: for `s ≤ N` and `s < p < N + 1`, `A_p = 0`. -/
theorem convCoeffA_eq_zero_of_mem_Ioo {N s p : ℕ} (hs : s ≤ N) (hp1 : s < p) (hp2 : p < N + 1) :
    convCoeffA N s p = 0 := by
  rw [convCoeffA_eq_coeff_antisymmetric hs, coeff_antisymmetricReciprocalPoly_mid _ hp1 hp2]

/-- Binomial reciprocity identity (`j ≤ s ≤ N`):
$\binom{s}{j} \binom{N}{j}^{-1} = \binom{N}{s}^{-1} \binom{N - j}{N - s}$. -/
theorem choose_mul_choose_inv_eq {N s j : ℕ} (hs : s ≤ N) (hj : j ≤ s) :
    (s.choose j : ℝ) * ((N.choose j : ℝ))⁻¹ =
      ((N.choose s : ℝ))⁻¹ * ((N - j).choose (N - s) : ℝ) := by
  have hc1 : (s.choose j : ℝ) * (j ! : ℝ) * ((s - j)! : ℝ) = (s ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hc2 : (N.choose j : ℝ) * (j ! : ℝ) * ((N - j)! : ℝ) = (N ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (hj.trans hs)
  have hc3 : (N.choose s : ℝ) * (s ! : ℝ) * ((N - s)! : ℝ) = (N ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hs
  have hf4 := Nat.choose_mul_factorial_mul_factorial (by omega : N - s ≤ N - j)
  rw [show N - j - (N - s) = s - j by omega] at hf4
  have hc4 : ((N - j).choose (N - s) : ℝ) * ((N - s)! : ℝ) * ((s - j)! : ℝ) = ((N - j)! : ℝ) := by
    exact_mod_cast hf4
  have hNj_ne : (N.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (hj.trans hs)).ne'
  have hNs_ne : (N.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hs).ne'
  field_simp [hNj_ne, hNs_ne]
  apply mul_right_cancel₀
    (mul_ne_zero (mul_ne_zero (cast_fac_ne_zero j) (cast_fac_ne_zero (s - j)))
      (cast_fac_ne_zero (N - s)))
  calc (s.choose j : ℝ) * (N.choose s : ℝ) * ((j ! : ℝ) * ((s - j)! : ℝ) * ((N - s)! : ℝ))
      = (N.choose s : ℝ) * ((s.choose j : ℝ) * (j ! : ℝ) * ((s - j)! : ℝ)) * ((N - s)! : ℝ) := by
          ring
    _ = (N ! : ℝ) := by rw [hc1, hc3]
    _ = (N.choose j : ℝ) * (j ! : ℝ) *
          (((N - j).choose (N - s) : ℝ) * ((N - s)! : ℝ) * ((s - j)! : ℝ)) := by rw [← hc2, ← hc4]
    _ = (N.choose j : ℝ) * ((N - j).choose (N - s) : ℝ) *
          ((j ! : ℝ) * ((s - j)! : ℝ) * ((N - s)! : ℝ)) := by ring

/-- Extremal coefficient $\gamma_j = \binom{s}{j} \binom{N + s + 1}{j} \binom{N}{j}^{-1}$. -/
noncomputable def extremalGamma (N s j : ℕ) : ℝ :=
  (s.choose j : ℝ) * ((N + s + 1).choose j : ℝ) / (N.choose j : ℝ)

/-- Definitional unfolding of `extremalGamma`. -/
theorem extremalGamma_def (N s j : ℕ) :
    extremalGamma N s j = (s.choose j : ℝ) * ((N + s + 1).choose j : ℝ) / (N.choose j : ℝ) := rfl

/-- Leading normalization `extremalGamma N s 0 = 1`. -/
@[simp, grind =]
theorem extremalGamma_zero (N s : ℕ) : extremalGamma N s 0 = 1 := by simp [extremalGamma_def]

/-- Extremal antisymmetric reciprocal polynomial
$P_{N, s}^{\mathrm{ext}}(z) = \sum_{j = 0}^s (-1)^j \gamma_j (z^j - z^{N + s + 1 - j})$. -/
noncomputable def extremalAntisymmetricPoly (N s : ℕ) : ℝ[X] :=
  antisymmetricReciprocalPoly N s (extremalGamma N s)

/-- Definitional unfolding of `extremalAntisymmetricPoly`. -/
theorem extremalAntisymmetricPoly_def (N s : ℕ) :
    extremalAntisymmetricPoly N s = antisymmetricReciprocalPoly N s (extremalGamma N s) := rfl

/-- `extremalAntisymmetricPoly N s` has exact degree `N + s + 1`. -/
@[simp]
theorem natDegree_extremalAntisymmetricPoly (N s : ℕ) :
    (extremalAntisymmetricPoly N s).natDegree = N + s + 1 :=
  natDegree_antisymmetricReciprocalPoly N s (extremalGamma_zero N s)

/-- `extremalAntisymmetricPoly N s` is antisymmetric reciprocal. -/
theorem isAntisymmetricReciprocal_extremalAntisymmetricPoly (N s : ℕ) :
    IsAntisymmetricReciprocal (extremalAntisymmetricPoly N s) :=
  isAntisymmetricReciprocal_antisymmetricReciprocalPoly N s (extremalGamma_zero N s)

/-- Factorization of `extremalAntisymmetricPoly N s` (`s ≤ N`) as $(1 - z)^{2s + 1} F_{N, s}(z)$. -/
theorem extremalAntisymmetricPoly_eq_mul_normalizedJoukowskyPoly {N s : ℕ} (hs : s ≤ N) :
    extremalAntisymmetricPoly N s = (1 - X) ^ (2 * s + 1) * normalizedJoukowskyPoly N s := by
  rw [extremalAntisymmetricPoly_def, antisymmetricReciprocalPoly_def,
    one_sub_X_pow_mul_normalizedJoukowskyPoly hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [← mul_assoc, ← C_mul]; congr 2; rw [extremalGamma_def]
  have hid := choose_mul_choose_inv_eq hs (by omega : j ≤ s)
  calc (-1 : ℝ) ^ j * ((s.choose j : ℝ) * ((N + s + 1).choose j : ℝ) / (N.choose j : ℝ))
      = (-1 : ℝ) ^ j * ((N + s + 1).choose j : ℝ) * ((s.choose j : ℝ) * ((N.choose j : ℝ))⁻¹) := by
          ring
    _ = (N.choose s : ℝ)⁻¹ *
          ((-1 : ℝ) ^ j * ((N + s + 1).choose j : ℝ) * ((N - j).choose (N - s) : ℝ)) := by
          rw [hid]; ring

/-- **Extremal Antisymmetric Polynomial Factorization**: for `s ≤ N`,
$$P_{N, s}^{\mathrm{ext}}(z) = (1 - z)^{2s + 1}
  \prod_{j = 1}^{\lfloor (N - s)/2 \rfloor} \big(z^2 + 1 + 2z(1 - 2\nu_j^2)\big)
  \cdot \begin{cases} 1 + z, & N - s \text{ odd}, \\ 1, & N - s \text{ even}. \end{cases}$$ -/
theorem extremalAntisymmetricPoly_eq_prod {N s : ℕ} (hs : s ≤ N) :
    extremalAntisymmetricPoly N s =
      (1 - X) ^ (2 * s + 1) *
        (∏ j : Fin ((N - s) / 2),
          (X ^ 2 + 1 + 2 * X * C (1 - 2 * chebyshevDerivPosRoot N s j ^ 2))) *
        (if Odd (N - s) then 1 + X else 1) := by
  rw [extremalAntisymmetricPoly_eq_mul_normalizedJoukowskyPoly hs,
    normalizedJoukowskyPoly_eq_prod hs]; ring

/-- All complex zeros of `extremalAntisymmetricPoly N s` (`s ≤ N`) lie on the unit circle. -/
theorem allRootsOnUnitCircle_extremalAntisymmetricPoly {N s : ℕ} (hs : s ≤ N) :
    AllRootsOnUnitCircle (extremalAntisymmetricPoly N s) := by
  rw [extremalAntisymmetricPoly_eq_mul_normalizedJoukowskyPoly hs]
  exact (allRootsOnUnitCircle_one_sub_X_pow (2 * s + 1)).mul
    (allRootsOnUnitCircle_normalizedJoukowskyPoly hs)

/-- At `N = 1, s = 1`, `extremalAntisymmetricPoly 1 1 = (1 - X) ^ 3`. -/
theorem extremalAntisymmetricPoly_one_one : extremalAntisymmetricPoly 1 1 = (1 - X) ^ 3 := by
  rw [extremalAntisymmetricPoly_eq_mul_normalizedJoukowskyPoly (le_refl 1),
    normalizedJoukowskyPoly_self, mul_one]

/-- Counterexample witnessing the typographical discrepancy in the Abstract (`N = 1, s = 1`):
$\binom{s}{j}\binom{N + s + 1}{j}^{-1}$ gives $1 - X^3 - \frac{1}{3}(X - X^2) \ne (1 - X)^3$. -/
theorem abstract_display_formula_ne_extremal :
    antisymmetricReciprocalPoly 1 1
        (fun j ↦ (Nat.choose 1 j : ℝ) * (((Nat.choose 3 j : ℝ))⁻¹)) ≠ (1 - X) ^ 3 := by
  intro heq
  have hc := congrArg (fun P : ℝ[X] ↦ P.coeff 1) heq
  rw [coeff_antisymmetricReciprocalPoly_low (le_refl 1) _ (le_refl 1),
    coeff_one_sub_X_pow 3 1] at hc
  norm_num at hc

/-! ### 5. Low-Order and Near-Top Specializations ($s = 0, 1, 2, 3, N - 2, N - 1$) -/

/-- For `s = 0`, $F_{N, 0}(z) = \sum_{j = 0}^N z^j$. -/
theorem normalizedJoukowskyPoly_zero (N : ℕ) :
    normalizedJoukowskyPoly N 0 = ∑ j ∈ Finset.range (N + 1), X ^ j := by
  rw [normalizedJoukowskyPoly_def, chebyshevDerivJoukowsky_zero]
  simp [div_self (cast_fac_ne_zero N)]

/-- Geometric multiplier identity for $F_{N, 0}$: $(1 - z) F_{N, 0}(z) = 1 - z^{N + 1}$. -/
theorem one_sub_X_mul_normalizedJoukowskyPoly_zero (N : ℕ) :
    (1 - X) * normalizedJoukowskyPoly N 0 = 1 - X ^ (N + 1) := by
  rw [normalizedJoukowskyPoly_zero, one_sub_X_mul_geom_sum]

/-- Positive-zero unit-circle factorization of $1 - z^{N + 1}$ via the positive zeros of $U_N$. -/
theorem one_sub_X_pow_succ_eq_prod (N : ℕ) :
    1 - X ^ (N + 1) =
      (1 - X) * (if Odd N then 1 + X else 1) *
        ∏ j : Fin (N / 2),
          (X ^ 2 + 1 + 2 * X * C (1 - 2 * chebyshevDerivPosRoot N 0 j ^ 2)) := by
  rw [← one_sub_X_mul_normalizedJoukowskyPoly_zero N,
    normalizedJoukowskyPoly_eq_prod (Nat.zero_le N)]
  exact (mul_assoc _ _ _).symm

private lemma choose_two_cast (m : ℕ) :
    (m.choose 2 : ℝ) = ((m * (m - 1) : ℕ) : ℝ) / 2 := by
  by_cases hm : 2 ≤ m
  · have hf := Nat.choose_mul_factorial_mul_factorial hm
    have hfac : m ! = m * (m - 1) * (m - 2)! := by
      rw [factorial_eq_mul_pred (by omega), factorial_eq_mul_pred (by omega),
        show m - 1 - 1 = m - 2 by omega]; ring
    rw [show (2 ! : ℕ) = 2 from rfl, hfac] at hf
    have hc : (2 : ℝ) * (m.choose 2 : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (m - 2)) (by linarith)
    linarith
  · interval_cases m <;> simp

private lemma choose_three_cast (m : ℕ) :
    (m.choose 3 : ℝ) = ((m * (m - 1) * (m - 2) : ℕ) : ℝ) / 6 := by
  by_cases hm : 3 ≤ m
  · have hf := Nat.choose_mul_factorial_mul_factorial hm
    have hfac : m ! = m * (m - 1) * (m - 2) * (m - 3)! := by
      rw [factorial_eq_mul_pred (by omega), factorial_eq_mul_pred (by omega),
        show m - 1 - 1 = m - 2 by omega, factorial_eq_mul_pred (by omega),
        show m - 2 - 1 = m - 3 by omega]; ring
    rw [show (3 ! : ℕ) = 6 from rfl, hfac] at hf
    have hc : (6 : ℝ) * (m.choose 3 : ℝ) = ((m * (m - 1) * (m - 2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (m - 3)) (by linarith)
    linarith
  · interval_cases m <;> norm_num [Nat.choose]

/-- Multiplier expansion for $s = 1$ (`1 ≤ N`):
$(1 - z)^3 F_{N, 1}(z) = 1 - z^{N + 2} - \frac{N + 2}{N}(z - z^{N + 1})$. -/
theorem one_sub_X_cubed_mul_normalizedJoukowskyPoly_one {N : ℕ} (hN : 1 ≤ N) :
    (1 - X) ^ 3 * normalizedJoukowskyPoly N 1 =
      1 - X ^ (N + 2) - C (((N + 2 : ℕ) : ℝ) / (N : ℝ)) * (X - X ^ (N + 1)) := by
  have h := (extremalAntisymmetricPoly_eq_mul_normalizedJoukowskyPoly hN).symm
  rw [show 2 * 1 + 1 = 3 from rfl] at h
  rw [h, extremalAntisymmetricPoly_def, antisymmetricReciprocalPoly_def,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [extremalGamma_def, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    Nat.cast_one, mul_one, one_mul, div_one, pow_zero, pow_one, neg_one_mul, C_1, C_neg,
    Nat.sub_zero]
  rw [show N + 1 + 1 = N + 2 from rfl, show N + 2 - 1 = N + 1 from rfl]; ring

/-- Positive-zero product factorization for $s = 1$ (`1 ≤ N`). -/
theorem one_sub_X_cubed_mul_normalizedJoukowskyPoly_one_eq_prod {N : ℕ} (hN : 1 ≤ N) :
    1 - X ^ (N + 2) - C (((N + 2 : ℕ) : ℝ) / (N : ℝ)) * (X - X ^ (N + 1)) =
      (1 - X) ^ 3 * (if Even N then 1 + X else 1) *
        ∏ j : Fin ((N - 1) / 2),
          (X ^ 2 + 1 + 2 * X * C (1 - 2 * chebyshevDerivPosRoot N 1 j ^ 2)) := by
  rw [← one_sub_X_cubed_mul_normalizedJoukowskyPoly_one hN, normalizedJoukowskyPoly_eq_prod hN]
  have hpar : Odd (N - 1) ↔ Even N := by
    rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨fun _ ↦ ⟨m, rfl⟩, fun _ ↦ ⟨m - 1, by omega⟩⟩
    · exact ⟨fun ⟨k, hk⟩ ↦ by omega, fun ⟨k, hk⟩ ↦ by omega⟩
  simp only [hpar]; ring

/-- Multiplier expansion for $s = 2$ (`2 ≤ N`):
$(1 - z)^5 F_{N, 2}(z) = 1 - z^{N + 3} - \frac{2(N + 3)}{N}(z - z^{N + 2})
  + \frac{(N + 2)(N + 3)}{N(N - 1)}(z^2 - z^{N + 1})$. -/
theorem one_sub_X_pow_five_mul_normalizedJoukowskyPoly_two {N : ℕ} (hN : 2 ≤ N) :
    (1 - X) ^ 5 * normalizedJoukowskyPoly N 2 =
      1 - X ^ (N + 3) - C (2 * ((N + 3 : ℕ) : ℝ) / (N : ℝ)) * (X - X ^ (N + 2)) +
        C ((((N + 2) * (N + 3) : ℕ) : ℝ) / ((N * (N - 1) : ℕ) : ℝ)) * (X ^ 2 - X ^ (N + 1)) := by
  have h := (extremalAntisymmetricPoly_eq_mul_normalizedJoukowskyPoly hN).symm
  rw [show 2 * 2 + 1 = 5 from rfl] at h
  rw [h, extremalAntisymmetricPoly_def, antisymmetricReciprocalPoly_def,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hg1 : extremalGamma N 2 1 = 2 * ((N + 3 : ℕ) : ℝ) / (N : ℝ) := by
    simp [extremalGamma_def, show N + 2 + 1 = N + 3 by omega]
  have hg2 : extremalGamma N 2 2 = (((N + 2) * (N + 3) : ℕ) : ℝ) / ((N * (N - 1) : ℕ) : ℝ) := by
    rw [extremalGamma_def, Nat.choose_self, Nat.cast_one, one_mul,
      show N + 2 + 1 = N + 3 by omega, choose_two_cast (N + 3), choose_two_cast N,
      show N + 3 - 1 = N + 2 by omega]
    have hden : ((N * (N - 1) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
    field_simp [hden]; push_cast; ring
  rw [extremalGamma_zero, hg1, hg2]
  simp only [pow_zero, pow_one, neg_one_sq, neg_one_mul, one_mul, mul_one, C_1, C_neg, Nat.sub_zero]
  rw [show N + 2 + 1 = N + 3 from rfl, show N + 3 - 1 = N + 2 from rfl,
    show N + 3 - 2 = N + 1 from rfl]; ring

/-- Positive-zero product factorization for $s = 2$ (`2 ≤ N`). -/
theorem one_sub_X_pow_five_mul_normalizedJoukowskyPoly_two_eq_prod {N : ℕ} (hN : 2 ≤ N) :
    1 - X ^ (N + 3) - C (2 * ((N + 3 : ℕ) : ℝ) / (N : ℝ)) * (X - X ^ (N + 2)) +
        C ((((N + 2) * (N + 3) : ℕ) : ℝ) / ((N * (N - 1) : ℕ) : ℝ)) * (X ^ 2 - X ^ (N + 1)) =
      (1 - X) ^ 5 * (if Odd N then 1 + X else 1) *
        ∏ j : Fin ((N - 2) / 2),
          (X ^ 2 + 1 + 2 * X * C (1 - 2 * chebyshevDerivPosRoot N 2 j ^ 2)) := by
  rw [← one_sub_X_pow_five_mul_normalizedJoukowskyPoly_two hN, normalizedJoukowskyPoly_eq_prod hN]
  have hpar : Odd (N - 2) ↔ Odd N := by
    rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨fun ⟨k, hk⟩ ↦ by omega, fun ⟨k, hk⟩ ↦ by omega⟩
    · exact ⟨fun _ ↦ ⟨m, rfl⟩, fun _ ↦ ⟨m - 1, by omega⟩⟩
  simp only [hpar]; ring

/-- Multiplier expansion for $s = 3$ (`3 ≤ N`):
$(1 - z)^7 F_{N, 3}(z) = 1 - z^{N + 4} - \frac{3(N + 4)}{N}(z - z^{N + 3})
  + \frac{3(N + 3)(N + 4)}{(N - 1)N}(z^2 - z^{N + 2})
  - \frac{(N + 2)(N + 3)(N + 4)}{(N - 2)(N - 1)N}(z^3 - z^{N + 1})$. -/
theorem one_sub_X_pow_seven_mul_normalizedJoukowskyPoly_three {N : ℕ} (hN : 3 ≤ N) :
    (1 - X) ^ 7 * normalizedJoukowskyPoly N 3 =
      1 - X ^ (N + 4) - C (3 * ((N + 4 : ℕ) : ℝ) / (N : ℝ)) * (X - X ^ (N + 3)) +
        C (3 * (((N + 3) * (N + 4) : ℕ) : ℝ) / (((N - 1) * N : ℕ) : ℝ)) * (X ^ 2 - X ^ (N + 2)) -
        C ((((N + 2) * (N + 3) * (N + 4) : ℕ) : ℝ) / (((N - 2) * (N - 1) * N : ℕ) : ℝ)) *
          (X ^ 3 - X ^ (N + 1)) := by
  have h := (extremalAntisymmetricPoly_eq_mul_normalizedJoukowskyPoly hN).symm
  rw [show 2 * 3 + 1 = 7 from rfl] at h
  rw [h, extremalAntisymmetricPoly_def, antisymmetricReciprocalPoly_def,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hg1 : extremalGamma N 3 1 = 3 * ((N + 4 : ℕ) : ℝ) / (N : ℝ) := by
    simp [extremalGamma_def, show N + 3 + 1 = N + 4 by omega]
  have hg2 : extremalGamma N 3 2 =
      3 * (((N + 3) * (N + 4) : ℕ) : ℝ) / (((N - 1) * N : ℕ) : ℝ) := by
    rw [extremalGamma_def, show (Nat.choose 3 2 : ℝ) = 3 by norm_num,
      show N + 3 + 1 = N + 4 by omega, choose_two_cast (N + 4), choose_two_cast N,
      show N + 4 - 1 = N + 3 by omega]
    have hd1 : ((N * (N - 1) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
    have hd2 : (((N - 1) * N : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
    field_simp [hd1, hd2]; push_cast; ring
  have hg3 : extremalGamma N 3 3 =
      ((((N + 2) * (N + 3) * (N + 4) : ℕ) : ℝ) / (((N - 2) * (N - 1) * N : ℕ) : ℝ)) := by
    rw [extremalGamma_def, Nat.choose_self, Nat.cast_one, one_mul,
      show N + 3 + 1 = N + 4 by omega, choose_three_cast (N + 4), choose_three_cast N,
      show N + 4 - 1 = N + 3 by omega, show N + 4 - 2 = N + 2 by omega]
    have hd1 : ((N * (N - 1) * (N - 2) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega))
    have hd2 : (((N - 2) * (N - 1) * N : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega))
    field_simp [hd1, hd2]; push_cast; ring
  rw [extremalGamma_zero, hg1, hg2, hg3, show (-1 : ℝ) ^ 3 = -1 by norm_num]
  simp only [pow_zero, pow_one, neg_one_sq, neg_one_mul, one_mul, mul_one, C_1, C_neg, Nat.sub_zero]
  rw [show N + 3 + 1 = N + 4 from rfl, show N + 4 - 1 = N + 3 from rfl,
    show N + 4 - 2 = N + 2 from rfl, show N + 4 - 3 = N + 1 from rfl]; ring

/-- Positive-zero product factorization for $s = 3$ (`3 ≤ N`). -/
theorem one_sub_X_pow_seven_mul_normalizedJoukowskyPoly_three_eq_prod {N : ℕ} (hN : 3 ≤ N) :
    1 - X ^ (N + 4) - C (3 * ((N + 4 : ℕ) : ℝ) / (N : ℝ)) * (X - X ^ (N + 3)) +
        C (3 * (((N + 3) * (N + 4) : ℕ) : ℝ) / (((N - 1) * N : ℕ) : ℝ)) * (X ^ 2 - X ^ (N + 2)) -
        C ((((N + 2) * (N + 3) * (N + 4) : ℕ) : ℝ) / (((N - 2) * (N - 1) * N : ℕ) : ℝ)) *
          (X ^ 3 - X ^ (N + 1)) =
      (1 - X) ^ 7 * (if Even N then 1 + X else 1) *
        ∏ j : Fin ((N - 3) / 2),
          (X ^ 2 + 1 + 2 * X * C (1 - 2 * chebyshevDerivPosRoot N 3 j ^ 2)) := by
  rw [← one_sub_X_pow_seven_mul_normalizedJoukowskyPoly_three hN,
    normalizedJoukowskyPoly_eq_prod hN]
  have hpar : Odd (N - 3) ↔ Even N := by
    rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨fun _ ↦ ⟨m, rfl⟩, fun _ ↦ ⟨m - 2, by omega⟩⟩
    · exact ⟨fun ⟨k, hk⟩ ↦ by omega, fun ⟨k, hk⟩ ↦ by omega⟩
  simp only [hpar]; ring

/-- Sharp closed-form quadratic formula for $s = N - 2$ (`2 ≤ N`):
$F_{N, N - 2}(z) = 1 + \frac{2(N - 1)}{N} z + z^2$. -/
theorem normalizedJoukowskyPoly_sub_two {N : ℕ} (hN : 2 ≤ N) :
    normalizedJoukowskyPoly N (N - 2) =
      1 + C (2 * ((N - 1 : ℕ) : ℝ) / (N : ℝ)) * X + X ^ 2 := by
  rw [normalizedJoukowskyPoly_eq_sum_choose (Nat.sub_le N 2),
    show N - (N - 2) + 1 = 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have hsymN : N.choose (N - 2) = N.choose 2 := by
    rw [← Nat.choose_symm (Nat.sub_le N 2), show N - (N - 2) = 2 by omega]
  have hsym1 : (N - 1).choose (N - 2) = N - 1 := by
    rw [← Nat.choose_symm (by omega : N - 2 ≤ N - 1), show N - 1 - (N - 2) = 1 by omega,
      Nat.choose_one_right]
  rw [Nat.sub_zero, add_zero, show N - 2 + 1 = N - 1 by omega, show N - 2 + 2 = N by omega,
    Nat.choose_self, hsymN, hsym1, mul_one, one_mul]
  have hch_ne : (N.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hN).ne'
  have hmid : (N.choose 2 : ℝ)⁻¹ * (((N - 1) * (N - 1) : ℕ) : ℝ) =
      2 * ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [choose_two_cast N, inv_div]
    push_cast; field_simp [hN0, hN1]
  simp only [mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hch_ne, hmid, C_1, one_mul,
    pow_zero, pow_one]

/-- Concrete witness at $N = 2$: $F_{2, 0}(z) = 1 + z + z^2$. -/
theorem normalizedJoukowskyPoly_two_zero : normalizedJoukowskyPoly 2 0 = 1 + X + X ^ 2 := by
  have h := normalizedJoukowskyPoly_sub_two (le_refl 2); norm_num at h; exact h

/-- Disproof of the unadjusted formula $F_{N, N - 2}(z) = (1 + z)^2$ for every `2 ≤ N`. -/
theorem normalizedJoukowskyPoly_sub_two_ne_one_add_X_sq {N : ℕ} (hN : 2 ≤ N) :
    normalizedJoukowskyPoly N (N - 2) ≠ (1 + X) ^ 2 := by
  intro heq
  have hc := congrArg (fun P : ℝ[X] ↦ P.coeff 1) heq
  rw [normalizedJoukowskyPoly_sub_two hN, show (1 + X : ℝ[X]) ^ 2 = 1 + 2 * X + X ^ 2 by ring] at hc
  simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow, coeff_X, coeff_ofNat_mul] at hc
  norm_num at hc
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_iff hN0, Nat.cast_sub (by omega : 1 ≤ N)] at hc; push_cast at hc; linarith

/-- Linear formula for $s = N - 1$ (`1 ≤ N`): $F_{N, N - 1}(z) = 1 + z$. -/
theorem normalizedJoukowskyPoly_sub_one {N : ℕ} (hN : 1 ≤ N) :
    normalizedJoukowskyPoly N (N - 1) = 1 + X := by
  rw [normalizedJoukowskyPoly_eq_sum_choose (Nat.sub_le N 1),
    show N - (N - 1) + 1 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one,
    Nat.sub_zero, add_zero, show N - 1 + 1 = N by omega, Nat.choose_self, mul_one, one_mul]
  have hch_ne : (N.choose (N - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le N 1)).ne'
  simp only [mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hch_ne, C_1, one_mul,
    pow_zero, pow_one]

end Papers.arxiv_2602_19132
