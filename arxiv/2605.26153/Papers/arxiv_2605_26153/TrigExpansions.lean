module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atiratch Laoharenoo, Chanatip
   Sujsuntinukul, "Convergence criteria for Frullani-type integrals involving differences of
   cosines", arXiv:2605.26153 (v2), https://arxiv.org/abs/2605.26153. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26153.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Trigonometric Power-Reduction Identities and Product-to-Sum Expansions

This module formalizes the trigonometric power-reduction identities and product-to-sum
decompositions used to analyze `(cos (α x) - cos (β x)) ^ p` and `(sin (α x) - sin (β x)) ^ p`
in `arXiv:2605.26153v2` (Section 3.2.2, Lemma 4.1 (`long`), and Lemma 6.1 (`lem6.1`)).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2605_26153

/-! ### Complex exponential helpers for trigonometric power reduction -/

private lemma real_mul_sum {ι : Type*} {s : Finset ι} {a : ℝ} {f : ι → ℝ} :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := Finset.mul_sum s f a

private lemma real_sum_mul {ι : Type*} {s : Finset ι} {f : ι → ℝ} {a : ℝ} :
    (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a := Finset.sum_mul s f a

private lemma real_sum_add {ι : Type*} {s : Finset ι} {f g : ι → ℝ} :
    (∑ i ∈ s, (f i + g i)) = (∑ i ∈ s, f i) + ∑ i ∈ s, g i := Finset.sum_add_distrib

private lemma cplx_mul_sum {ι : Type*} {s : Finset ι} {a : ℂ} {f : ι → ℂ} :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := Finset.mul_sum s f a

private lemma exp_mul_I_pm_pair (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I ∧
    Complex.exp (-(x : ℂ) * Complex.I) = (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I :=
  ⟨by simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (x : ℂ),
   by simpa [Complex.ofReal_cos, Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
     using Complex.exp_mul_I ((-x : ℝ) : ℂ)⟩

private lemma exp_mul_I_add_exp_neg_mul_I (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-(x : ℂ) * Complex.I) =
      ((2 * Real.cos x : ℝ) : ℂ) := by
  rw [(exp_mul_I_pm_pair x).1, (exp_mul_I_pm_pair x).2]; push_cast; ring

private lemma exp_mul_I_sub_exp_neg_mul_I (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I) =
      ((2 * Real.sin x : ℝ) : ℂ) * Complex.I := by
  rw [(exp_mul_I_pm_pair x).1, (exp_mul_I_pm_pair x).2]; push_cast; ring

private lemma exp_mul_I_pow_mul_neg_pow {m k : ℕ} (hk : k ≤ m) (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) ^ (m - k) * Complex.exp (-(x : ℂ) * Complex.I) ^ k =
      Complex.exp (((((m - 2 * k : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; rw [Nat.cast_sub hk]; push_cast; ring

private lemma exp_mul_I_shift_pow_mul_neg_pow {m k : ℕ} (hk : k ≤ m) (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) *
      (Complex.exp ((x : ℂ) * Complex.I) ^ (m - k) * Complex.exp (-(x : ℂ) * Complex.I) ^ k) =
      Complex.exp (((((m + 1 - 2 * k : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
  rw [exp_mul_I_pow_mul_neg_pow hk x, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma two_mul_cos_pow_eq_full_sum (n : ℕ) (x : ℝ) :
    (2 * Real.cos x) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * Real.cos (((n - 2 * k : ℤ) : ℝ) * x) := by
  have h1 : (((2 * Real.cos x) ^ n : ℝ) : ℂ) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℂ) *
          Complex.exp (((((n - 2 * k : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_pow, ← exp_mul_I_add_exp_neg_mul_I x, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← exp_mul_I_pow_mul_neg_pow hle x]; ring
  have hre := congrArg Complex.re h1
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  refine hre.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hc : (Nat.choose n k : ℂ) = ((Nat.choose n k : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

private lemma choose_mul_cos_symm_of_add {n a b : ℕ} (hab : a + b = n) (x : ℝ) :
    (Nat.choose n a : ℝ) * Real.cos (((n - 2 * a : ℤ) : ℝ) * x) =
      (Nat.choose n b : ℝ) * Real.cos (((n - 2 * b : ℤ) : ℝ) * x) := by
  subst hab
  rw [← Nat.choose_symm (Nat.le_add_right a b), Nat.add_sub_cancel_left]
  congr 1
  have hneg : ((((a + b : ℕ) - 2 * a : ℤ) : ℝ) * x) = -((((a + b : ℕ) - 2 * b : ℤ) : ℝ) * x) := by
    push_cast; ring
  rw [hneg, Real.cos_neg]

/-! ### Power-reduction and product-to-sum identities (Section 3.2.2 and Lemma 4.1) -/

/-- **Power-reduction formula for odd powers of cosine** (Section 3.2.2):
for odd `n`, `cos^n x = (1 / 2^{n-1}) ∑_{k=0}^{(n-1)/2} binom(n, k) cos((n - 2k) x)`. -/
theorem cos_pow_eq_sum_odd {n : ℕ} (hn : Odd n) (x : ℝ) :
    Real.cos x ^ n = (1 / (2 : ℝ) ^ (n - 1)) *
      ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
        (Nat.choose n k : ℝ) * Real.cos (((n - 2 * k : ℤ) : ℝ) * x) := by
  rcases hn with ⟨m, rfl⟩
  rw [show 2 * m + 1 - 1 = 2 * m by omega, Nat.mul_div_cancel_left m two_pos]
  have hfull := two_mul_cos_pow_eq_full_sum (2 * m + 1) x
  rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, Finset.sum_range_add] at hfull
  have hsymm :
      (∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) ((m + 1) + k) : ℝ) *
        Real.cos (((2 * m + 1 - 2 * ((m + 1) + k) : ℤ) : ℝ) * x)) =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) k : ℝ) *
        Real.cos (((2 * m + 1 - 2 * k : ℤ) : ℝ) * x) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact choose_mul_cos_symm_of_add (by omega) x
  have hfull' : (2 * Real.cos x) ^ (2 * m + 1) =
      (∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) k : ℝ) *
        Real.cos (((2 * m + 1 - 2 * k : ℤ) : ℝ) * x)) +
      ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) k : ℝ) *
        Real.cos (((2 * m + 1 - 2 * k : ℤ) : ℝ) * x) := hfull.trans (congrArg _ hsymm)
  rw [← two_mul, mul_pow, pow_succ (2 : ℝ) (2 * m)] at hfull'
  have h2ne : (2 : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp at hfull' ⊢; simp_rw [mul_comm x]; push_cast at hfull' ⊢; linarith

/-- **Power-reduction formula for even powers of cosine** (Section 3.2.2): for even `n`,
`cos^n x = (1 / 2^n) binom(n, n/2) + (1 / 2^{n-1}) ∑_{k=0}^{(n-2)/2} binom(n, k) cos((n - 2k) x)`.
-/
theorem cos_pow_eq_sum_even {n : ℕ} (hn : Even n) (x : ℝ) :
    Real.cos x ^ n = (1 / (2 : ℝ) ^ n) * (Nat.choose n (n / 2) : ℝ) +
      (if n = 0 then 0 else (1 / (2 : ℝ) ^ (n - 1)) *
        ∑ k ∈ Finset.range ((n - 2) / 2 + 1),
          (Nat.choose n k : ℝ) * Real.cos (((n - 2 * k : ℤ) : ℝ) * x)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
  obtain ⟨k₀, rfl⟩ := hn; obtain ⟨m, rfl⟩ : ∃ m, k₀ = m + 1 := ⟨k₀ - 1, by omega⟩
  rw [show m + 1 + (m + 1) = 2 * (m + 1) by omega]
  have hfull := two_mul_cos_pow_eq_full_sum (2 * (m + 1)) x
  rw [show 2 * (m + 1) + 1 = ((m + 1) + 1) + (m + 1) by omega,
    Finset.sum_range_add, Finset.sum_range_succ] at hfull
  have hsymm :
      (∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * (m + 1)) ((m + 1) + 1 + k) : ℝ) *
        Real.cos (((2 * (m + 1) - 2 * ((m + 1) + 1 + k) : ℤ) : ℝ) * x)) =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * (m + 1)) k : ℝ) *
        Real.cos (((2 * (m + 1) - 2 * k : ℤ) : ℝ) * x) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact choose_mul_cos_symm_of_add (by omega) x
  have hmid : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) *
      Real.cos (((2 * (m + 1) - 2 * (m + 1) : ℤ) : ℝ) * x) =
      (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) := by simp
  have hfull' : (2 * Real.cos x) ^ (2 * (m + 1)) =
      (∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * (m + 1)) k : ℝ) *
        Real.cos (((2 * (m + 1) - 2 * k : ℤ) : ℝ) * x)) +
      (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) +
      ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * (m + 1)) k : ℝ) *
        Real.cos (((2 * (m + 1) - 2 * k : ℤ) : ℝ) * x) := by
    rw [hfull]; congr 1; exact congrArg _ hmid
  rw [show 2 * (m + 1) / 2 = m + 1 by omega, show (2 * (m + 1) - 2) / 2 = m by omega,
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
    show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ' (2 : ℝ) (2 * m + 1)]
  rw [mul_pow, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ' (2 : ℝ) (2 * m + 1)]
    at hfull'
  have h2ne : (2 : ℝ) ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp at hfull' ⊢; push_cast at hfull' ⊢
  have hsum_eq : ∑ k ∈ Finset.range (m + 1),
      ↑((2 * m + 1 + 1).choose k) * Real.cos ((2 * ((m : ℝ) + 1) - 2 * (k : ℝ)) * x) =
      ∑ k ∈ Finset.range (m + 1),
        ↑((2 * m + 1 + 1).choose k) * Real.cos (x * (2 * (m : ℝ) + 1 + 1 - 2 * (k : ℝ))) :=
    Finset.sum_congr rfl fun k _ ↦ by congr 2; ring
  have hsum_eq2 : ∑ k ∈ Finset.range (m + 1),
      ↑((2 * m + 1 + 1).choose k) * Real.cos (x * (2 * ((m : ℝ) + 1) - 2 * (k : ℝ))) =
      ∑ k ∈ Finset.range (m + 1),
        ↑((2 * m + 1 + 1).choose k) * Real.cos (x * (2 * (m : ℝ) + 1 + 1 - 2 * (k : ℝ))) :=
    Finset.sum_congr rfl fun k _ ↦ by congr 2; ring
  rw [hsum_eq, hsum_eq2] at hfull'; linarith

/-- **Lemma 4.1 (`long`), Part 1**: For `1 ≤ n`,
`cos^n x = (1 / 2^{n-1}) ∑_{k=0}^{n-1} binom(n - 1, k) cos((n - 2k) x)`. -/
theorem cos_pow_eq_sum_pred {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Real.cos x ^ n = (1 / (2 : ℝ) ^ (n - 1)) *
      ∑ k ∈ Finset.range n,
        (Nat.choose (n - 1) k : ℝ) * Real.cos (((n - 2 * k : ℤ) : ℝ) * x) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : Complex.exp ((x : ℂ) * Complex.I) * (((2 * Real.cos x) ^ m : ℝ) : ℂ) =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℂ) *
        Complex.exp (((((m + 1 - 2 * k : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_pow, ← exp_mul_I_add_exp_neg_mul_I x, add_comm, add_pow, cplx_mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← exp_mul_I_shift_pow_mul_neg_pow hle x]; ring
  have hre := congrArg Complex.re h1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    Complex.natCast_im, mul_zero, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,
    Complex.re_sum] at hre
  rw [mul_pow] at hre; simp only [Nat.add_sub_cancel]; rw [pow_succ']
  have h2ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp at hre ⊢; simp_rw [mul_comm x]; push_cast at hre ⊢; linarith

/-- **Lemma 4.1 (`long`), Part 2**: For `1 ≤ n` and `n' : ℕ`,
`cos^n x cos^{n'} y = (1 / 2^{n+n'-1}) ∑_{l=0}^{n-1} ∑_{m=0}^{n'} binom(n - 1, l) binom(n', m)
cos((n - 2l) x + (n' - 2m) y)`. -/
theorem cos_pow_mul_cos_pow_pred {n n' : ℕ} (hn : 1 ≤ n) (x y : ℝ) :
    Real.cos x ^ n * Real.cos y ^ n' = (1 / (2 : ℝ) ^ (n + n' - 1)) *
      ∑ l ∈ Finset.range n, ∑ m ∈ Finset.range (n' + 1),
        (Nat.choose (n - 1) l : ℝ) * (Nat.choose n' m : ℝ) *
          Real.cos (((n - 2 * l : ℤ) : ℝ) * x + ((n' - 2 * m : ℤ) : ℝ) * y) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  have h1 : Complex.exp ((x : ℂ) * Complex.I) *
      ((((2 * Real.cos x) ^ r * (2 * Real.cos y) ^ n' : ℝ)) : ℂ) =
      ∑ l ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (n' + 1),
        (Nat.choose r l : ℂ) * (Nat.choose n' m : ℂ) *
          Complex.exp (((((r + 1 - 2 * l : ℤ) : ℝ) * x +
            ((n' - 2 * m : ℤ) : ℝ) * y : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
      ← exp_mul_I_add_exp_neg_mul_I x, ← exp_mul_I_add_exp_neg_mul_I y,
      add_comm (Complex.exp ((x : ℂ) * Complex.I)), add_comm (Complex.exp ((y : ℂ) * Complex.I)),
      add_pow, add_pow]
    rw [← mul_assoc (Complex.exp ((x : ℂ) * Complex.I)),
      cplx_mul_sum (s := Finset.range (r + 1)), Finset.sum_mul (s := Finset.range (r + 1))]
    refine Finset.sum_congr (M := ℂ) rfl fun l hl ↦ ?_
    have hle_l : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [cplx_mul_sum]
    refine Finset.sum_congr (M := ℂ) rfl fun m hm ↦ ?_
    have hle_m : m ≤ n' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    calc Complex.exp ((x : ℂ) * Complex.I) *
          (Complex.exp (-(x : ℂ) * Complex.I) ^ l *
            Complex.exp ((x : ℂ) * Complex.I) ^ (r - l) * (Nat.choose r l : ℂ)) *
          (Complex.exp (-(y : ℂ) * Complex.I) ^ m *
            Complex.exp ((y : ℂ) * Complex.I) ^ (n' - m) * (Nat.choose n' m : ℂ))
      _ = (Nat.choose r l : ℂ) * (Nat.choose n' m : ℂ) *
            ((Complex.exp ((x : ℂ) * Complex.I) * (Complex.exp ((x : ℂ) * Complex.I) ^ (r - l) *
                Complex.exp (-(x : ℂ) * Complex.I) ^ l)) *
              (Complex.exp ((y : ℂ) * Complex.I) ^ (n' - m) *
                Complex.exp (-(y : ℂ) * Complex.I) ^ m)) := by ring
      _ = (Nat.choose r l : ℂ) * (Nat.choose n' m : ℂ) *
            Complex.exp (((((r + 1 - 2 * l : ℤ) : ℝ) * x +
              ((n' - 2 * m : ℤ) : ℝ) * y : ℝ) : ℂ) * Complex.I) := by
          rw [exp_mul_I_shift_pow_mul_neg_pow hle_l x, exp_mul_I_pow_mul_neg_pow hle_m y,
            ← Complex.exp_add]; congr 2; push_cast; ring
  have hre := congrArg Complex.re h1
  simp only [Complex.re_sum] at hre
  have hre_term : ∀ l m : ℕ, ((Nat.choose r l : ℂ) * (Nat.choose n' m : ℂ) *
      Complex.exp (((((r + 1 - 2 * l : ℤ) : ℝ) * x +
        ((n' - 2 * m : ℤ) : ℝ) * y : ℝ) : ℂ) * Complex.I)).re =
      (Nat.choose r l : ℝ) * (Nat.choose n' m : ℝ) *
        Real.cos (((r + 1 - 2 * l : ℤ) : ℝ) * x + ((n' - 2 * m : ℤ) : ℝ) * y) := fun l m ↦ by
    have hc : (Nat.choose r l : ℂ) * (Nat.choose n' m : ℂ) =
        (((Nat.choose r l : ℝ) * (Nat.choose n' m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.exp_ofReal_mul_I_re] at hre
  simp_rw [hre_term] at hre; rw [mul_pow, mul_pow] at hre
  rw [show r + 1 + n' - 1 = r + n' by omega, pow_add, pow_succ']
  have h2ne : (2 : ℝ) ^ r * (2 : ℝ) ^ n' ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero)
  field_simp at hre ⊢; simp_rw [mul_comm x, mul_comm y]; push_cast at hre ⊢; linear_combination hre

/-! ### Even/odd product-to-sum expansion (Section 3.2.2, Eqs. 3.1--3.3) -/

/-- Frequency `ω⁺_{n, n', m, l}(x, y) = (n - 2m) x + (n' - 2l) y`. -/
def omegaPlus (n n' m l : ℕ) (x y : ℝ) : ℝ :=
  ((n - 2 * m : ℤ) : ℝ) * x + ((n' - 2 * l : ℤ) : ℝ) * y

/-- Frequency `ω⁻_{n, n', m, l}(x, y) = (n - 2m) x - (n' - 2l) y`. -/
def omegaMinus (n n' m l : ℕ) (x y : ℝ) : ℝ :=
  ((n - 2 * m : ℤ) : ℝ) * x - ((n' - 2 * l : ℤ) : ℝ) * y

lemma omegaPlus_def (n n' m l : ℕ) (x y : ℝ) :
    omegaPlus n n' m l x y = ((n - 2 * m : ℤ) : ℝ) * x + ((n' - 2 * l : ℤ) : ℝ) * y := rfl

lemma omegaMinus_def (n n' m l : ℕ) (x y : ℝ) :
    omegaMinus n n' m l x y = ((n - 2 * m : ℤ) : ℝ) * x - ((n' - 2 * l : ℤ) : ℝ) * y := rfl

/-- Single-variable frequency `ω_{n, l}(x) = (n - 2l) x`. -/
def omegaSingle (n l : ℕ) (x : ℝ) : ℝ := ((n - 2 * l : ℤ) : ℝ) * x

/-- Trinomial product `ξ_{k, a, b} = binom(p, k) binom(p - k, a) binom(k, b)`. -/
def xiCoeff (p k a b : ℕ) : ℝ :=
  (Nat.choose p k : ℝ) * (Nat.choose (p - k) a : ℝ) * (Nat.choose k b : ℝ)

/-- Product-to-sum identity for `cos^n x cos^{n'} y` when `n ≥ 2` is even and `n'` is odd
(Section 3.2.2, line 353). -/
theorem cos_pow_mul_cos_pow_even_odd {n n' : ℕ} (hn : Even n) (hn0 : 2 ≤ n) (hn' : Odd n')
    (x y : ℝ) :
    Real.cos x ^ n * Real.cos y ^ n' =
      (1 / (2 : ℝ) ^ (n + n' - 1)) *
        ∑ m ∈ Finset.range ((n - 2) / 2 + 1), ∑ l ∈ Finset.range ((n' - 1) / 2 + 1),
          (Nat.choose n m : ℝ) * (Nat.choose n' l : ℝ) *
            (Real.cos (omegaPlus n n' m l x y) + Real.cos (omegaMinus n n' m l x y)) +
      (1 / (2 : ℝ) ^ (n + n' - 1)) *
        ∑ l ∈ Finset.range ((n' - 1) / 2 + 1),
          (Nat.choose n (n / 2) : ℝ) * (Nat.choose n' l : ℝ) * Real.cos (omegaSingle n' l y) := by
  have hn_ne : n ≠ 0 := by omega
  have hn'_pos : 1 ≤ n' := hn'.pos
  rw [cos_pow_eq_sum_even hn x, ite_eq_right_iff.mpr fun h ↦ absurd h hn_ne,
    cos_pow_eq_sum_odd hn' y]
  have hprod : ∀ A B : ℝ, Real.cos A * Real.cos B =
      (1 / 2 : ℝ) * (Real.cos (A + B) + Real.cos (A - B)) := fun A B ↦ by
    rw [Real.cos_add, Real.cos_sub]; ring
  have hpow : (2 : ℝ) ^ (n + n' - 1) = (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (n' - 1) * 2 ∧
      (2 : ℝ) ^ (n + n' - 1) = (2 : ℝ) ^ n * (2 : ℝ) ^ (n' - 1) :=
    ⟨by rw [show n + n' - 1 = (n - 1) + (n' - 1) + 1 by omega, pow_succ, pow_add],
     by rw [show n + n' - 1 = n + (n' - 1) by omega, pow_add]⟩
  rw [add_mul, add_comm ((1 / (2 : ℝ) ^ n * (Nat.choose n (n / 2) : ℝ)) * _)]; congr 1
  · rw [hpow.1]; conv_rhs => arg 2; rw [Finset.sum_comm]
    simp only [real_mul_sum, real_sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    have hcos := hprod (((n - 2 * m : ℤ) : ℝ) * x) (((n' - 2 * l : ℤ) : ℝ) * y)
    simp only [omegaPlus, omegaMinus]
    calc (1 / (2 : ℝ) ^ (n - 1)) * ((Nat.choose n m : ℝ) * Real.cos (((n - 2 * m : ℤ) : ℝ) * x)) *
          ((1 / (2 : ℝ) ^ (n' - 1)) * ((Nat.choose n' l : ℝ) *
            Real.cos (((n' - 2 * l : ℤ) : ℝ) * y)))
      _ = ((1 / (2 : ℝ) ^ (n - 1)) * (Nat.choose n m : ℝ)) *
            ((1 / (2 : ℝ) ^ (n' - 1)) * (Nat.choose n' l : ℝ)) *
            (Real.cos (((n - 2 * m : ℤ) : ℝ) * x) *
              Real.cos (((n' - 2 * l : ℤ) : ℝ) * y)) := by ring
      _ = (1 / ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (n' - 1) * 2)) *
            ((Nat.choose n m : ℝ) * (Nat.choose n' l : ℝ) *
              (Real.cos (((n - 2 * m : ℤ) : ℝ) * x + ((n' - 2 * l : ℤ) : ℝ) * y) +
                Real.cos (((n - 2 * m : ℤ) : ℝ) * x - ((n' - 2 * l : ℤ) : ℝ) * y))) := by
          rw [hcos]; ring
  · rw [hpow.2]; simp only [real_mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by simp only [omegaSingle]; ring

/-- Even-`k` component `𝓙₁(x)` of `(cos (α x) - cos (β x)) ^ p` for odd `p ≥ 3`
(Section 3.2.2, with uniform `1 / 2^{p-1}` prefactor and single `binom(k, k/2)` factor). -/
noncomputable def j1Sum (p : ℕ) (α β x : ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ (p - 1)) *
    ∑ k ∈ (Finset.Icc 2 (p - 1)).filter Even,
      ∑ m ∈ Finset.range ((k - 2) / 2 + 1), ∑ l ∈ Finset.range ((p - k - 1) / 2 + 1),
        xiCoeff p k l m * (Real.cos (omegaPlus k (p - k) m l (β * x) (α * x)) +
          Real.cos (omegaMinus k (p - k) m l (β * x) (α * x))) +
  (1 / (2 : ℝ) ^ (p - 1)) *
    ∑ k ∈ (Finset.Icc 0 (p - 1)).filter Even, ∑ l ∈ Finset.range ((p - k - 1) / 2 + 1),
      xiCoeff p k l (k / 2) * Real.cos (omegaSingle (p - k) l (α * x))

/-- Odd-`k` component `𝓙₂(x)` of `(cos (α x) - cos (β x)) ^ p` for odd `p ≥ 3`
(Section 3.2.2, with uniform `1 / 2^{p-1}` prefactor). -/
noncomputable def j2Sum (p : ℕ) (α β x : ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ (p - 1)) *
    ∑ k ∈ (Finset.Icc 1 (p - 2)).filter Odd,
      ∑ m ∈ Finset.range ((p - k - 2) / 2 + 1), ∑ l ∈ Finset.range ((k - 1) / 2 + 1),
        xiCoeff p k m l * (Real.cos (omegaPlus (p - k) k m l (α * x) (β * x)) +
          Real.cos (omegaMinus (p - k) k m l (α * x) (β * x))) +
  (1 / (2 : ℝ) ^ (p - 1)) *
    ∑ k ∈ (Finset.Icc 1 p).filter Odd, ∑ l ∈ Finset.range ((k - 1) / 2 + 1),
      xiCoeff p k ((p - k) / 2) l * Real.cos (omegaSingle k l (β * x))

/-- **Equation (3.3)** (Section 3.2.2): for odd `p ≥ 3`,
`(cos (α x) - cos (β x)) ^ p = 𝓙₁(x) - 𝓙₂(x)`. -/
theorem cosDiff_pow_eq_j1Sum_sub_j2Sum {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) (α β x : ℝ) :
    (Real.cos (α * x) - Real.cos (β * x)) ^ p = j1Sum p α β x - j2Sum p α β x := by
  have hj1 : j1Sum p α β x = ∑ k ∈ (Finset.Icc 0 (p - 1)).filter Even,
      (Nat.choose p k : ℝ) * Real.cos (α * x) ^ (p - k) * Real.cos (β * x) ^ k := by
    have hsplit : (Finset.Icc 0 (p - 1)).filter Even =
        insert 0 ((Finset.Icc 2 (p - 1)).filter Even) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      refine ⟨fun ⟨⟨_, hkp⟩, hev⟩ ↦ ?_, ?_⟩
      · rcases eq_or_ne k 0 with rfl | _
        · exact Or.inl rfl
        · obtain ⟨r, rfl⟩ := hev; exact Or.inr ⟨⟨by omega, hkp⟩, ⟨r, rfl⟩⟩
      · rintro (rfl | ⟨⟨hk2, hkp⟩, hev⟩)
        · exact ⟨⟨le_rfl, by omega⟩, Even.zero⟩
        · exact ⟨⟨by omega, hkp⟩, hev⟩
    have h0_not_mem : (0 : ℕ) ∉ (Finset.Icc 2 (p - 1)).filter Even := by simp
    unfold j1Sum; rw [hsplit, Finset.sum_insert h0_not_mem, Finset.sum_insert h0_not_mem, mul_add]
    have hzero : (1 / (2 : ℝ) ^ (p - 1)) * ∑ l ∈ Finset.range ((p - 0 - 1) / 2 + 1),
          xiCoeff p 0 l (0 / 2) * Real.cos (omegaSingle (p - 0) l (α * x)) =
        (Nat.choose p 0 : ℝ) * Real.cos (α * x) ^ (p - 0) * Real.cos (β * x) ^ 0 := by
      simp only [Nat.sub_zero, Nat.zero_div, xiCoeff, Nat.choose_zero_right, Nat.choose_self,
        Nat.cast_one, one_mul, mul_one, pow_zero, omegaSingle]
      rw [cos_pow_eq_sum_odd hp (α * x)]
    rw [hzero, add_left_comm, ← mul_add, ← real_sum_add, real_mul_sum]; congr 1
    refine Finset.sum_congr (M := ℝ) rfl fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    have hpk_odd : Odd (p - k) := by
      rcases hp with ⟨a, ha⟩; rcases hk.2 with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
    have hprod := cos_pow_mul_cos_pow_even_odd hk.2 hk.1.1 hpk_odd (β * x) (α * x)
    rw [show k + (p - k) - 1 = p - 1 by omega] at hprod
    have hmul := congrArg (fun z ↦ (Nat.choose p k : ℝ) * z) hprod
    rw [mul_add] at hmul
    have hlhs : (Nat.choose p k : ℝ) * (Real.cos (β * x) ^ k * Real.cos (α * x) ^ (p - k)) =
        (Nat.choose p k : ℝ) * Real.cos (α * x) ^ (p - k) * Real.cos (β * x) ^ k := by ring
    rw [hlhs] at hmul; rw [hmul, mul_add]; congr 1
    · simp only [real_mul_sum]; refine Finset.sum_congr (M := ℝ) rfl fun m _ ↦
        Finset.sum_congr (M := ℝ) rfl fun l _ ↦ by simp only [xiCoeff]; ring
    · simp only [real_mul_sum]
      refine Finset.sum_congr (M := ℝ) rfl fun l _ ↦ by simp only [xiCoeff]; ring
  have hj2 : j2Sum p α β x = ∑ k ∈ (Finset.Icc 1 p).filter Odd,
      (Nat.choose p k : ℝ) * Real.cos (α * x) ^ (p - k) * Real.cos (β * x) ^ k := by
    have hsplit : (Finset.Icc 1 p).filter Odd =
        insert p ((Finset.Icc 1 (p - 2)).filter Odd) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      refine ⟨fun ⟨⟨hk1, hkp⟩, hodd⟩ ↦ ?_, ?_⟩
      · rcases eq_or_ne k p with rfl | _
        · exact Or.inl rfl
        · rcases hp with ⟨a, ha⟩; rcases hodd with ⟨b, hb⟩
          exact Or.inr ⟨⟨hk1, by omega⟩, ⟨b, hb⟩⟩
      · rintro (rfl | ⟨⟨hk1, hkp⟩, hodd⟩)
        · exact ⟨⟨by omega, le_rfl⟩, hp⟩
        · exact ⟨⟨hk1, by omega⟩, hodd⟩
    have hp_not_mem : p ∉ (Finset.Icc 1 (p - 2)).filter Odd := by simp; omega
    unfold j2Sum; rw [hsplit, Finset.sum_insert hp_not_mem, Finset.sum_insert hp_not_mem, mul_add]
    have htop : (1 / (2 : ℝ) ^ (p - 1)) * ∑ l ∈ Finset.range ((p - 1) / 2 + 1),
          xiCoeff p p ((p - p) / 2) l * Real.cos (omegaSingle p l (β * x)) =
        (Nat.choose p p : ℝ) * Real.cos (α * x) ^ (p - p) * Real.cos (β * x) ^ p := by
      rw [Nat.sub_self, Nat.zero_div]
      simp only [xiCoeff, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero,
        mul_one, omegaSingle]
      rw [cos_pow_eq_sum_odd hp (β * x)]
    rw [htop, add_left_comm, ← mul_add, ← real_sum_add, real_mul_sum]; congr 1
    refine Finset.sum_congr (M := ℝ) rfl fun k hk ↦ ?_
    have hk_mem := Finset.mem_filter.mp hk; have hk_icc := Finset.mem_Icc.mp hk_mem.1
    have hpk_even : Even (p - k) := by
      rcases hp with ⟨a, ha⟩; rcases hk_mem.2 with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
    have hprod := cos_pow_mul_cos_pow_even_odd hpk_even (by omega) hk_mem.2 (α * x) (β * x)
    rw [show (p - k) + k - 1 = p - 1 by omega] at hprod
    have hmul := congrArg (fun z ↦ (Nat.choose p k : ℝ) * z) hprod
    rw [mul_add, ← mul_assoc] at hmul; rw [hmul, mul_add]; congr 1
    · simp only [real_mul_sum]; refine Finset.sum_congr (M := ℝ) rfl fun m _ ↦
        Finset.sum_congr (M := ℝ) rfl fun l _ ↦ by simp only [xiCoeff]; ring
    · simp only [real_mul_sum]
      refine Finset.sum_congr (M := ℝ) rfl fun l _ ↦ by simp only [xiCoeff]; ring
  rw [hj1, hj2]
  have hbinom : (Real.cos (α * x) - Real.cos (β * x)) ^ p = ∑ k ∈ Finset.range (p + 1),
      (-1 : ℝ) ^ k *
        ((Nat.choose p k : ℝ) * Real.cos (α * x) ^ (p - k) * Real.cos (β * x) ^ k) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [neg_eq_neg_one_mul, mul_pow]; ring
  rw [hbinom, ← Finset.sum_filter_add_sum_filter_not (Finset.range (p + 1)) Even, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]; congr 1
  · have hfilt1 : (Finset.range (p + 1)).filter Even = (Finset.Icc 0 (p - 1)).filter Even := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, zero_le, true_and]
      refine ⟨fun ⟨hkp, hev⟩ ↦ ?_, fun ⟨hkp, hev⟩ ↦ ⟨by omega, hev⟩⟩
      rcases hp with ⟨a, ha⟩; rcases hev with ⟨b, hb⟩; exact ⟨by omega, ⟨b, hb⟩⟩
    rw [hfilt1]
    refine Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2.neg_one_pow, one_mul]
  · have hfilt2 : (Finset.range (p + 1)).filter (fun k ↦ ¬Even k) =
        (Finset.Icc 1 p).filter Odd := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.not_even_iff_odd]
      exact ⟨fun ⟨hkp, ho⟩ ↦ ⟨⟨ho.pos, Nat.lt_succ_iff.mp hkp⟩, ho⟩,
        fun ⟨⟨_, hkp⟩, ho⟩ ↦ ⟨Nat.lt_succ_iff.mpr hkp, ho⟩⟩
    rw [hfilt2]
    refine Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2.neg_one_pow]; ring

/-- Counterexample to the literal prefactors printed in the display equations following
Equation (3.3) (`main.tex:376, 382`, `arXiv:2605.26153v2`): at `p = 3`, `α = 1`, `β = 0`, `x = 0`,
`(cos(1 * 0) - cos(0 * 0)) ^ 3 = 0`, whereas replacing the uniform `1 / 2^{p-1}` prefactor by
`(1 / 2^{p-k-1}) * xiCoeff p k l (k / 2) * choose k (k / 2)` in `𝓙₁` and
`(1 / 2^{k-1}) * xiCoeff p k ((p - k) / 2) l` in `𝓙₂` evaluates to `6 ≠ 0`. -/
theorem j1Sum_j2Sum_source_prefactor_counterexample :
    let j1Lit : ℝ :=
      (1 / (2 : ℝ) ^ (3 - 1)) *
        ∑ k ∈ (Finset.Icc 2 (3 - 1)).filter Even,
          ∑ m ∈ Finset.range ((k - 2) / 2 + 1), ∑ l ∈ Finset.range ((3 - k - 1) / 2 + 1),
            xiCoeff 3 k l m * (Real.cos (omegaPlus k (3 - k) m l (0 * 0) (1 * 0)) +
              Real.cos (omegaMinus k (3 - k) m l (0 * 0) (1 * 0))) +
      ∑ k ∈ (Finset.Icc 0 (3 - 1)).filter Even,
        (1 / (2 : ℝ) ^ (3 - k - 1)) * ∑ l ∈ Finset.range ((3 - k - 1) / 2 + 1),
          xiCoeff 3 k l (k / 2) * (Nat.choose k (k / 2) : ℝ) *
            Real.cos (omegaSingle (3 - k) l (1 * 0))
    let j2Lit : ℝ :=
      (1 / (2 : ℝ) ^ (3 - 1)) *
        ∑ k ∈ (Finset.Icc 1 (3 - 2)).filter Odd,
          ∑ m ∈ Finset.range ((3 - k - 2) / 2 + 1), ∑ l ∈ Finset.range ((k - 1) / 2 + 1),
            xiCoeff 3 k m l * (Real.cos (omegaPlus (3 - k) k m l (1 * 0) (0 * 0)) +
              Real.cos (omegaMinus (3 - k) k m l (1 * 0) (0 * 0))) +
      ∑ k ∈ (Finset.Icc 1 3).filter Odd,
        (1 / (2 : ℝ) ^ (k - 1)) * ∑ l ∈ Finset.range ((k - 1) / 2 + 1),
          xiCoeff 3 k ((3 - k) / 2) l * Real.cos (omegaSingle k l (0 * 0))
    (Real.cos ((1 : ℝ) * 0) - Real.cos ((0 : ℝ) * 0)) ^ 3 = 0 ∧ j1Lit - j2Lit = 6 := by
  refine ⟨by simp, ?_⟩
  have hIcc02 : (Finset.Icc 0 2).filter Even = {0, 2} := by decide
  have hIcc22 : (Finset.Icc 2 2).filter Even = {2} := by decide
  have hIcc11 : (Finset.Icc 1 1).filter Odd = {1} := by decide
  have hIcc13 : (Finset.Icc 1 3).filter Odd = {1, 3} := by decide
  simp only [Nat.reduceSub, Nat.reduceDiv, Finset.range_one, Finset.sum_singleton,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hIcc02, hIcc22, hIcc11, hIcc13,
    Finset.mem_singleton, OfNat.zero_ne_ofNat, not_false_eq_true, Finset.sum_insert,
    show (1 : ℕ) ≠ 3 by decide, mul_zero, omegaPlus_def, omegaMinus_def, omegaSingle, add_zero,
    sub_zero, Real.cos_zero, xiCoeff, Nat.choose]
  norm_num

/-! ### Lemma 4.1 (`long`): Index set `Ω`, coefficients `Λ`, frequencies `χ`, and `Ω̃` -/

/-- Index set `Ω₁ = {(k, l, m) : 0 ≤ k ≤ p - 1, 0 ≤ l ≤ p - k - 1, 0 ≤ m ≤ k}`. -/
def omegaSet1 (p : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range p).biUnion fun k ↦ (Finset.range (p - k)).biUnion fun l ↦
    (Finset.range (k + 1)).image fun m ↦ (k, l, m)

/-- Boundary index set `Ω₂ = {(p, l, 0) : 0 ≤ l ≤ p - 1}`. -/
def omegaSet2 (p : ℕ) : Finset (ℕ × ℕ × ℕ) := (Finset.range p).image fun l ↦ (p, l, 0)

/-- Full index set `Ω = Ω₁ ∪ Ω₂` in Lemma 4.1. -/
def omegaSet (p : ℕ) : Finset (ℕ × ℕ × ℕ) := omegaSet1 p ∪ omegaSet2 p

/-- Coefficient `Λ_{k, l, m}` of Lemma 4.1 (lines 601--604). -/
noncomputable def lambdaCoeff (p : ℕ) (r : ℕ × ℕ × ℕ) : ℝ :=
  if r.1 < p then
    ((-1 : ℝ) ^ r.1 / (2 : ℝ) ^ (p - 1)) *
      (Nat.choose p r.1 : ℝ) * (Nat.choose (p - r.1 - 1) r.2.1 : ℝ) * (Nat.choose r.1 r.2.2 : ℝ)
  else ((-1 : ℝ) ^ p / (2 : ℝ) ^ (p - 1)) * (Nat.choose (p - 1) r.2.1 : ℝ)

/-- Frequency function `χ_{k, l, m}(x)` of Lemma 4.1 (lines 608--611). -/
def chiFreq (α β : ℝ) (p : ℕ) (r : ℕ × ℕ × ℕ) (x : ℝ) : ℝ :=
  if r.1 < p then ((p - r.1 - 2 * r.2.1 : ℤ) : ℝ) * α * x + ((r.1 - 2 * r.2.2 : ℤ) : ℝ) * β * x
  else ((p - 2 * r.2.1 : ℤ) : ℝ) * β * x

/-- Nonzero-frequency subset `Ω̃ = {r ∈ Ω : χ_r(1) ≠ 0}`. -/
noncomputable def tildeOmega (α β : ℝ) (p : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (omegaSet p).filter fun r ↦ chiFreq α β p r 1 ≠ 0

lemma omegaSet_def (p : ℕ) : omegaSet p = omegaSet1 p ∪ omegaSet2 p := rfl

lemma lambdaCoeff_def (p : ℕ) (r : ℕ × ℕ × ℕ) :
    lambdaCoeff p r =
      if r.1 < p then
        ((-1 : ℝ) ^ r.1 / (2 : ℝ) ^ (p - 1)) *
          (Nat.choose p r.1 : ℝ) * (Nat.choose (p - r.1 - 1) r.2.1 : ℝ) * (Nat.choose r.1 r.2.2 : ℝ)
      else ((-1 : ℝ) ^ p / (2 : ℝ) ^ (p - 1)) * (Nat.choose (p - 1) r.2.1 : ℝ) := rfl

lemma chiFreq_def (α β : ℝ) (p : ℕ) (r : ℕ × ℕ × ℕ) (x : ℝ) :
    chiFreq α β p r x =
      if r.1 < p then ((p - r.1 - 2 * r.2.1 : ℤ) : ℝ) * α * x + ((r.1 - 2 * r.2.2 : ℤ) : ℝ) * β * x
      else ((p - 2 * r.2.1 : ℤ) : ℝ) * β * x := rfl

lemma tildeOmega_def (α β : ℝ) (p : ℕ) :
    tildeOmega α β p = (omegaSet p).filter fun r ↦ chiFreq α β p r 1 ≠ 0 := rfl

lemma mem_omegaSet1 {p : ℕ} {r : ℕ × ℕ × ℕ} :
    r ∈ omegaSet1 p ↔ r.1 < p ∧ r.2.1 < p - r.1 ∧ r.2.2 ≤ r.1 := by
  rcases r with ⟨k, l, m⟩
  simp only [omegaSet1, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
  refine ⟨fun ⟨_, hk', _, hl', _, hm', h1, h2, h3⟩ ↦ ?_,
    fun ⟨hk, hl, hm⟩ ↦ ⟨k, hk, l, hl, m, Nat.lt_succ_iff.mpr hm, rfl, rfl, rfl⟩⟩
  subst h1 h2 h3; exact ⟨hk', hl', Nat.lt_succ_iff.mp hm'⟩

lemma mem_omegaSet2 {p : ℕ} {r : ℕ × ℕ × ℕ} :
    r ∈ omegaSet2 p ↔ r.1 = p ∧ r.2.1 < p ∧ r.2.2 = 0 := by
  rcases r with ⟨k, l, m⟩
  simp only [omegaSet2, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  refine ⟨fun ⟨_, hl', h1, h2, h3⟩ ↦ ?_, fun ⟨rfl, hl, rfl⟩ ↦ ⟨l, hl, rfl, rfl, rfl⟩⟩
  subst h1 h2 h3; exact ⟨rfl, hl', rfl⟩

lemma disjoint_omegaSet1_omegaSet2 (p : ℕ) : Disjoint (omegaSet1 p) (omegaSet2 p) := by
  rw [Finset.disjoint_left]; intro r hr1 hr2
  have hlt := (mem_omegaSet1.mp hr1).1; have heq := (mem_omegaSet2.mp hr2).1; omega

/-- Linearity of `χ_r(x)` in `x`: `χ_r(x) = χ_r(1) * x`. -/
lemma chiFreq_eq_mul_one (α β : ℝ) (p : ℕ) (r : ℕ × ℕ × ℕ) (x : ℝ) :
    chiFreq α β p r x = chiFreq α β p r 1 * x := by unfold chiFreq; split_ifs <;> ring

/-- **Lemma 4.1 (`long`)**: For `1 ≤ p`,
`(cos (α x) - cos (β x)) ^ p = ∑_{r ∈ Ω} Λ_r cos(χ_r(x))`. -/
theorem cosDiff_pow_eq_sum_omega {p : ℕ} (hp : 1 ≤ p) (α β x : ℝ) :
    (Real.cos (α * x) - Real.cos (β * x)) ^ p =
      ∑ r ∈ omegaSet p, lambdaCoeff p r * Real.cos (chiFreq α β p r x) := by
  have hbinom : (Real.cos (α * x) - Real.cos (β * x)) ^ p =
      (∑ k ∈ Finset.range p, (-1 : ℝ) ^ k * (Nat.choose p k : ℝ) *
        (Real.cos (α * x) ^ (p - k) * Real.cos (β * x) ^ k)) +
      (-1 : ℝ) ^ p * Real.cos (β * x) ^ p := by
    rw [sub_eq_add_neg, add_comm, add_pow, Finset.sum_range_succ]; congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ by rw [neg_eq_neg_one_mul, mul_pow]; ring
    · rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
        neg_eq_neg_one_mul, mul_pow]
  have hsum1 : (∑ k ∈ Finset.range p, (-1 : ℝ) ^ k * (Nat.choose p k : ℝ) *
        (Real.cos (α * x) ^ (p - k) * Real.cos (β * x) ^ k)) =
      ∑ r ∈ omegaSet1 p, lambdaCoeff p r * Real.cos (chiFreq α β p r x) := by
    unfold omegaSet1; rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkp : k < p := Finset.mem_range.mp hk
      rw [Finset.sum_biUnion]
      · have hprod := cos_pow_mul_cos_pow_pred (n := p - k) (n' := k) (by omega) (α * x) (β * x)
        rw [show p - k + k - 1 = p - 1 by omega] at hprod; rw [hprod]; simp only [real_mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [lambdaCoeff, chiFreq, ite_eq_left_iff.mpr fun h ↦ absurd hkp h]
        have harg : (((p - k : ℕ) - 2 * l : ℤ) : ℝ) * (α * x) + ((k - 2 * m : ℤ) : ℝ) * (β * x) =
            ((p - k - 2 * l : ℤ) : ℝ) * α * x + ((k - 2 * m : ℤ) : ℝ) * β * x := by
          push_cast [Nat.cast_sub hkp.le]; ring
        rw [harg]; ring
      · intro l₁ _ l₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro r hr1 hr2
        rcases Finset.mem_image.mp hr1 with ⟨m₁, _, rfl⟩
        rcases Finset.mem_image.mp hr2 with ⟨m₂, _, h⟩
        exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
    · intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro r hr1 hr2
      rcases Finset.mem_biUnion.mp hr1 with ⟨l₁, _, h1⟩
      rcases Finset.mem_biUnion.mp hr2 with ⟨l₂, _, h2⟩
      rcases Finset.mem_image.mp h1 with ⟨m₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨m₂, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have hsum2 : (-1 : ℝ) ^ p * Real.cos (β * x) ^ p =
      ∑ r ∈ omegaSet2 p, lambdaCoeff p r * Real.cos (chiFreq α β p r x) := by
    unfold omegaSet2
    rw [cos_pow_eq_sum_pred hp (β * x),
      Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1)]
    simp only [real_mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [lambdaCoeff, chiFreq, lt_irrefl, ↓reduceIte]
    have harg : ((p - 2 * l : ℤ) : ℝ) * (β * x) = ((p - 2 * l : ℤ) : ℝ) * β * x := by ring
    rw [harg]; ring
  rw [hbinom, hsum1, hsum2, omegaSet, Finset.sum_union (disjoint_omegaSet1_omegaSet2 p)]

/-! ### Lemma 6.1 (`lem6.1`): Power-reduction identities for sine -/

private lemma complex_I_pow_even (m : ℕ) : Complex.I ^ (2 * m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
  rw [pow_mul, Complex.I_sq]; push_cast; rfl

private lemma complex_I_pow_odd (m : ℕ) :
    Complex.I ^ (2 * m + 1) = (((-1 : ℝ) ^ m : ℝ) : ℂ) * Complex.I := by
  rw [pow_succ, complex_I_pow_even]

private lemma neg_one_pow_add_two_mul (a b : ℕ) : (-1 : ℝ) ^ (a + 2 * b) = (-1 : ℝ) ^ a := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma sin_pow_complex_expansion (k : ℕ) (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) * (((2 * Real.sin x : ℝ) : ℂ) * Complex.I) ^ k =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ j * (Nat.choose k j : ℂ) *
        Complex.exp (((((k + 1 - 2 * j : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
  rw [← exp_mul_I_sub_exp_neg_mul_I x, sub_eq_add_neg, add_comm, add_pow, cplx_mul_sum]
  refine Finset.sum_congr (M := ℂ) rfl fun j hj ↦ ?_
  have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [neg_eq_neg_one_mul, mul_pow]
  calc Complex.exp ((x : ℂ) * Complex.I) *
        ((-1 : ℂ) ^ j * Complex.exp (-(x : ℂ) * Complex.I) ^ j *
          Complex.exp ((x : ℂ) * Complex.I) ^ (k - j) * (Nat.choose k j : ℂ))
    _ = (-1 : ℂ) ^ j * (Nat.choose k j : ℂ) * (Complex.exp ((x : ℂ) * Complex.I) *
          (Complex.exp ((x : ℂ) * Complex.I) ^ (k - j) *
            Complex.exp (-(x : ℂ) * Complex.I) ^ j)) := by ring
    _ = (-1 : ℂ) ^ j * (Nat.choose k j : ℂ) *
          Complex.exp (((((k + 1 - 2 * j : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
        rw [exp_mul_I_shift_pow_mul_neg_pow hle x]

/-- **Lemma 6.1 (`lem6.1`), Part 1**: For odd `n`,
`sin^n x = ((-1)^{n(n+1)/2 + 1} / 2^{n-1}) ∑_{k=0}^{n-1} (-1)^k binom(n - 1, k) sin((n - 2k) x)`. -/
theorem sin_pow_eq_sum_odd {n : ℕ} (hn : Odd n) (x : ℝ) :
    Real.sin x ^ n = ((-1 : ℝ) ^ (n * (n + 1) / 2 + 1) / (2 : ℝ) ^ (n - 1)) *
      ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k * (Nat.choose (n - 1) k : ℝ) * Real.sin (((n - 2 * k : ℤ) : ℝ) * x) := by
  rcases hn with ⟨m, rfl⟩
  have h1 := sin_pow_complex_expansion (2 * m) x
  have hcast_odd : ∀ j : ℕ, (((2 * m : ℕ) + 1 - 2 * j : ℤ) : ℝ) = ((2 * m + 1 - 2 * j : ℤ) : ℝ) :=
    fun j ↦ by push_cast; ring
  simp_rw [hcast_odd] at h1
  rw [mul_pow, complex_I_pow_even, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at h1
  have him := congrArg Complex.im h1; simp only [Complex.im_sum] at him
  have him_term : ∀ k : ℕ, ((-1 : ℂ) ^ k * (Nat.choose (2 * m) k : ℂ) *
      Complex.exp (((((2 * m + 1 - 2 * k : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I)).im =
      (-1 : ℝ) ^ k * (Nat.choose (2 * m) k : ℝ) *
        Real.sin (((2 * m + 1 - 2 * k : ℤ) : ℝ) * x) := fun k ↦ by
    have hc : (-1 : ℂ) ^ k * (Nat.choose (2 * m) k : ℂ) =
        (((-1 : ℝ) ^ k * (Nat.choose (2 * m) k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    Complex.exp_ofReal_mul_I_im] at him
  simp_rw [him_term] at him
  have hexp_eq : (2 * m + 1) * (2 * m + 1 + 1) / 2 + 1 = m + 2 * (m ^ 2 + m + 1) := by
    calc (2 * m + 1) * (2 * m + 1 + 1) / 2 + 1
      _ = 2 * ((2 * m + 1) * (m + 1)) / 2 + 1 := by ring_nf
      _ = (2 * m + 1) * (m + 1) + 1 := by rw [Nat.mul_div_cancel_left _ two_pos]
      _ = m + 2 * (m ^ 2 + m + 1) := by ring
  rw [hexp_eq, neg_one_pow_add_two_mul, Nat.add_sub_cancel]; rw [mul_pow] at him
  have h2ne : (2 : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hm1_sq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  field_simp at him ⊢; simp_rw [mul_comm x]
  calc (2 : ℝ) ^ (2 * m) * Real.sin x ^ (2 * m + 1)
    _ = (Real.sin x * (2 : ℝ) ^ (2 * m) * Real.sin x ^ (2 * m)) *
          ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) := by rw [hm1_sq]; ring
    _ = (-1 : ℝ) ^ m *
          (Real.sin x * (2 : ℝ) ^ (2 * m) * Real.sin x ^ (2 * m) * (-1 : ℝ) ^ m) := by ring
    _ = (-1 : ℝ) ^ m * ∑ k ∈ Finset.range (2 * m + 1),
          (-1 : ℝ) ^ k * (Nat.choose (2 * m) k : ℝ) *
            Real.sin (((2 * m + 1 - 2 * k : ℤ) : ℝ) * x) := by rw [him]

/-- **Lemma 6.1 (`lem6.1`), Part 2**: For even `n ≥ 1`,
`sin^n x = ((-1)^{n(n+1)/2} / 2^{n-1}) ∑_{k=0}^{n-1} (-1)^k binom(n - 1, k) cos((n - 2k) x)`. -/
theorem sin_pow_eq_sum_even {n : ℕ} (hn : Even n) (hn0 : 1 ≤ n) (x : ℝ) :
    Real.sin x ^ n = ((-1 : ℝ) ^ (n * (n + 1) / 2) / (2 : ℝ) ^ (n - 1)) *
      ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k * (Nat.choose (n - 1) k : ℝ) * Real.cos (((n - 2 * k : ℤ) : ℝ) * x) := by
  obtain ⟨k₀, rfl⟩ := hn; obtain ⟨m, rfl⟩ : ∃ m, k₀ = m + 1 := ⟨k₀ - 1, by omega⟩
  have h1 := sin_pow_complex_expansion (2 * m + 1) x
  have hcast_even :
      ∀ j : ℕ, (((2 * m + 1 : ℕ) + 1 - 2 * j : ℤ) : ℝ) = ((2 * m + 1 + 1 - 2 * j : ℤ) : ℝ) :=
    fun j ↦ by push_cast; ring
  simp_rw [hcast_even] at h1
  have h1' : Complex.exp ((x : ℂ) * Complex.I) *
      ((((2 * Real.sin x) ^ (2 * m + 1) * (-1 : ℝ) ^ m : ℝ) : ℂ) * Complex.I) =
      ∑ k ∈ Finset.range (2 * m + 1 + 1), (-1 : ℂ) ^ k * (Nat.choose (2 * m + 1) k : ℂ) *
        Complex.exp (((((2 * m + 1 + 1 - 2 * k : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, complex_I_pow_odd] at h1; rw [← h1, ← Complex.ofReal_pow]; push_cast; ring
  have hre := congrArg Complex.re h1'; simp only [Complex.re_sum] at hre
  have hre_term : ∀ k : ℕ, ((-1 : ℂ) ^ k * (Nat.choose (2 * m + 1) k : ℂ) *
      Complex.exp (((((2 * m + 1 + 1 - 2 * k : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I)).re =
      (-1 : ℝ) ^ k * (Nat.choose (2 * m + 1) k : ℝ) *
        Real.cos (((2 * m + 1 + 1 - 2 * k : ℤ) : ℝ) * x) := fun k ↦ by
    have hc : (-1 : ℂ) ^ k * (Nat.choose (2 * m + 1) k : ℂ) =
        (((-1 : ℝ) ^ k * (Nat.choose (2 * m + 1) k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  simp_rw [hre_term] at hre
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, add_zero, Complex.I_re, Complex.I_im, mul_one, zero_sub,
    Complex.exp_ofReal_mul_I_im] at hre
  have hexp_eq : (2 * m + 1 + 1) * (2 * m + 1 + 1 + 1) / 2 = (m + 1) + 2 * (m + 1) ^ 2 := by
    calc (2 * m + 1 + 1) * (2 * m + 1 + 1 + 1) / 2
      _ = 2 * ((m + 1) * (2 * m + 3)) / 2 := by ring_nf
      _ = (m + 1) * (2 * m + 3) := Nat.mul_div_cancel_left _ two_pos
      _ = (m + 1) + 2 * (m + 1) ^ 2 := by ring
  rw [show m + 1 + (m + 1) = 2 * m + 1 + 1 by omega, hexp_eq, neg_one_pow_add_two_mul,
    show 2 * m + 1 + 1 - 1 = 2 * m + 1 by omega]
  rw [mul_pow] at hre
  have h2ne : (2 : ℝ) ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hm1_sq : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  field_simp at hre ⊢; simp_rw [mul_comm x]
  calc (2 : ℝ) ^ (2 * m + 1) * Real.sin x ^ (2 * m + 1 + 1)
    _ = (Real.sin x * (2 : ℝ) ^ (2 * m + 1) * Real.sin x ^ (2 * m + 1)) *
          ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)) := by rw [hm1_sq, pow_succ']; ring
    _ = (-1 : ℝ) ^ (m + 1) *
          -(Real.sin x * 2 ^ (2 * m + 1) * Real.sin x ^ (2 * m + 1) * (-1 : ℝ) ^ m) := by
        rw [pow_succ (-1 : ℝ) m]; ring
    _ = (-1 : ℝ) ^ (m + 1) * ∑ k ∈ Finset.range (2 * m + 1 + 1),
          (-1 : ℝ) ^ k * (Nat.choose (2 * m + 1) k : ℝ) *
            Real.cos (((2 * m + 1 + 1 - 2 * k : ℤ) : ℝ) * x) := by rw [hre]

/-! ### Finite cosine and sine polynomial representations (Eqs. 3.1, 6.1, 6.2) -/

private def IsCosPoly (f : ℝ → ℝ) : Prop :=
  ∃ (t : ℕ) (a : Fin (t + 1) → ℝ) (d : Fin (t + 1) → ℝ),
    d 0 = 0 ∧ (∀ i : Fin t, d i.succ ≠ 0) ∧ Function.Injective d ∧
      ∀ x : ℝ, f x = ∑ i : Fin (t + 1), a i * Real.cos (d i * x)

private def IsSinPoly (f : ℝ → ℝ) : Prop :=
  ∃ (t : ℕ) (a : Fin t → ℝ) (d : Fin t → ℝ),
    (∀ i : Fin t, d i ≠ 0) ∧ Function.Injective d ∧
      ∀ x : ℝ, f x = ∑ i : Fin t, a i * Real.sin (d i * x)

private lemma sum_split_abs_freq {ι : Type*} (S : Finset ι) (ω : ι → ℝ) (g : ι → ℝ) :
    ∑ j ∈ S, g j = (∑ j ∈ S.filter (fun j ↦ ω j = 0), g j) +
      ∑ u ∈ (S.image fun j ↦ |ω j|).filter (· ≠ 0),
        ∑ j ∈ S.filter (fun j ↦ |ω j| = u), g j := by
  classical
  let F : Finset ℝ := (S.image fun j ↦ |ω j|).filter (· ≠ 0)
  have hpart : S = S.filter (fun j ↦ ω j = 0) ∪
      F.biUnion (fun u ↦ S.filter (fun j ↦ |ω j| = u)) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, F]
    refine ⟨fun hj ↦ ?_, by rintro (⟨hj, _⟩ | ⟨_, _, hj, _⟩) <;> exact hj⟩
    rcases eq_or_ne (ω j) 0 with h0 | hne
    · exact Or.inl ⟨hj, h0⟩
    · exact Or.inr ⟨|ω j|, ⟨⟨j, hj, rfl⟩, abs_ne_zero.mpr hne⟩, hj, rfl⟩
  have hdisj0 : Disjoint (S.filter (fun j ↦ ω j = 0))
      (F.biUnion (fun u ↦ S.filter (fun j ↦ |ω j| = u))) := by
    rw [Finset.disjoint_left]; intro j hj0 hjF
    rcases Finset.mem_biUnion.mp hjF with ⟨u, huF, hju⟩
    have h0 := (Finset.mem_filter.mp hj0).2; have hu := (Finset.mem_filter.mp hju).2
    simp [h0] at hu; exact (Finset.mem_filter.mp huF).2 hu.symm
  have hdisjF : ∀ u₁ ∈ F, ∀ u₂ ∈ F, u₁ ≠ u₂ →
      Disjoint (S.filter (fun j ↦ |ω j| = u₁)) (S.filter (fun j ↦ |ω j| = u₂)) := by
    intro u₁ _ u₂ _ hne; rw [Finset.disjoint_left]; intro j hj1 hj2
    exact hne ((Finset.mem_filter.mp hj1).2.symm.trans (Finset.mem_filter.mp hj2).2)
  conv_lhs => rw [hpart, Finset.sum_union hdisj0, Finset.sum_biUnion hdisjF]

private lemma isCosPoly_of_finset {ι : Type*} (S : Finset ι) (c : ι → ℝ) (ω : ι → ℝ) :
    IsCosPoly (fun x ↦ ∑ j ∈ S, c j * Real.cos (ω j * x)) := by
  classical
  let F : Finset ℝ := (S.image fun j ↦ |ω j|).filter (· ≠ 0)
  let e : F ≃ Fin F.card := F.equivFin
  let d : Fin (F.card + 1) → ℝ := Fin.cases 0 (fun i ↦ (e.symm i : ℝ))
  let a : Fin (F.card + 1) → ℝ := Fin.cases
    (∑ j ∈ S.filter (fun j ↦ ω j = 0), c j)
    (fun i ↦ ∑ j ∈ S.filter (fun j ↦ |ω j| = (e.symm i : ℝ)), c j)
  refine ⟨F.card, a, d, rfl, fun i ↦ (Finset.mem_filter.mp (e.symm i).2).2, ?_, fun x ↦ ?_⟩
  · intro i j hij
    cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => rfl
      | succ j' => simp only [d, Fin.cases_zero, Fin.cases_succ] at hij
                   exact absurd hij.symm (Finset.mem_filter.mp (e.symm j').2).2
    | succ i' => cases j using Fin.cases with
      | zero => simp only [d, Fin.cases_zero, Fin.cases_succ] at hij
                exact absurd hij (Finset.mem_filter.mp (e.symm i').2).2
      | succ j' => simp only [d, Fin.cases_succ] at hij
                   exact congrArg Fin.succ (e.symm.injective (Subtype.ext hij))
  · rw [Fin.sum_univ_succ]
    have hcos_abs : ∀ j : ι, Real.cos (ω j * x) = Real.cos (|ω j| * x) := fun j ↦ by
      rcases le_total 0 (ω j) with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h, neg_mul]
    simp_rw [hcos_abs]; rw [sum_split_abs_freq S ω (fun j ↦ c j * Real.cos (|ω j| * x))]; congr 1
    · simp only [a, d, Fin.cases_zero, zero_mul, Real.cos_zero, mul_one]
      refine Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]; simp
    · rw [← Finset.sum_coe_sort F, ← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [a, d, Fin.cases_succ, real_sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]

private lemma isSinPoly_of_finset {ι : Type*} (S : Finset ι) (c : ι → ℝ) (ω : ι → ℝ) :
    IsSinPoly (fun x ↦ ∑ j ∈ S, c j * Real.sin (ω j * x)) := by
  classical
  let F : Finset ℝ := (S.image fun j ↦ |ω j|).filter (· ≠ 0)
  let e : F ≃ Fin F.card := F.equivFin
  let d : Fin F.card → ℝ := fun i ↦ (e.symm i : ℝ)
  let a : Fin F.card → ℝ := fun i ↦
    ∑ j ∈ S.filter (fun j ↦ |ω j| = (e.symm i : ℝ)), c j * Real.sign (ω j)
  refine ⟨F.card, a, d, fun i ↦ (Finset.mem_filter.mp (e.symm i).2).2,
    fun _ _ h ↦ e.symm.injective (Subtype.ext h), fun x ↦ ?_⟩
  have hsin_abs : ∀ j : ι,
      c j * Real.sin (ω j * x) = (c j * Real.sign (ω j)) * Real.sin (|ω j| * x) := fun j ↦ by
    rcases lt_trichotomy (ω j) 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h, neg_mul, Real.sin_neg]; ring
    · rw [h]; simp
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  simp_rw [hsin_abs]
  rw [sum_split_abs_freq S ω (fun j ↦ (c j * Real.sign (ω j)) * Real.sin (|ω j| * x))]
  have hzero : ∑ j ∈ S.filter (fun j ↦ ω j = 0),
      c j * Real.sign (ω j) * Real.sin (|ω j| * x) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  rw [hzero, zero_add, ← Finset.sum_coe_sort F, ← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [a, d, real_sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]

private lemma isCosPoly_const (c : ℝ) : IsCosPoly (fun _ ↦ c) :=
  ⟨0, fun _ ↦ c, fun _ ↦ 0, rfl, fun i ↦ Fin.elim0 i, fun i j _ ↦ by ext; omega, fun _ ↦ by simp⟩

private lemma sum_prod_bool_eq {n₁ n₂ : ℕ} (u : Fin n₁ → ℝ) (v : Fin n₂ → ℝ)
    (T : (Fin n₁ × Fin n₂) × Bool → ℝ)
    (hpair : ∀ i j, u i * v j = T ((i, j), true) + T ((i, j), false)) :
    (∑ i : Fin n₁, u i) * (∑ j : Fin n₂, v j) =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset ((Fin n₁ × Fin n₂) × Bool)), T p := by
  rw [real_sum_mul, Finset.sum_product, ← Finset.univ_product_univ, Finset.sum_product]
  simp only [Fintype.sum_bool]
  refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
  rw [real_mul_sum]; refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ hpair i j

private lemma isCosPoly_mul_isCosPoly {f g : ℝ → ℝ} (hf : IsCosPoly f) (hg : IsCosPoly g) :
    IsCosPoly (fun x ↦ f x * g x) := by
  rcases hf with ⟨t₁, a₁, d₁, _, _, _, hf_eq⟩; rcases hg with ⟨t₂, a₂, d₂, _, _, _, hg_eq⟩
  let S : Finset ((Fin (t₁ + 1) × Fin (t₂ + 1)) × Bool) := Finset.univ ×ˢ Finset.univ
  let c : (Fin (t₁ + 1) × Fin (t₂ + 1)) × Bool → ℝ := fun p ↦ (a₁ p.1.1 * a₂ p.1.2) / 2
  let ω : (Fin (t₁ + 1) × Fin (t₂ + 1)) × Bool → ℝ := fun p ↦
    if p.2 then d₁ p.1.1 + d₂ p.1.2 else d₁ p.1.1 - d₂ p.1.2
  have heq : (fun x ↦ f x * g x) = fun x ↦ ∑ p ∈ S, c p * Real.cos (ω p * x) := by
    ext x; rw [hf_eq x, hg_eq x]; refine sum_prod_bool_eq _ _ _ fun i j ↦ ?_
    have hcos : Real.cos (d₁ i * x) * Real.cos (d₂ j * x) =
        (Real.cos ((d₁ i + d₂ j) * x) + Real.cos ((d₁ i - d₂ j) * x)) / 2 := by
      rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
    simp only [c, ω, ↓reduceIte, Bool.false_eq_true]
    calc a₁ i * Real.cos (d₁ i * x) * (a₂ j * Real.cos (d₂ j * x))
      _ = (a₁ i * a₂ j) * (Real.cos (d₁ i * x) * Real.cos (d₂ j * x)) := by ring
      _ = a₁ i * a₂ j / 2 * Real.cos ((d₁ i + d₂ j) * x) +
            a₁ i * a₂ j / 2 * Real.cos ((d₁ i - d₂ j) * x) := by rw [hcos]; ring
  rw [heq]; exact isCosPoly_of_finset S c ω

private lemma isSinPoly_mul_isSinPoly {f g : ℝ → ℝ} (hf : IsSinPoly f) (hg : IsSinPoly g) :
    IsCosPoly (fun x ↦ f x * g x) := by
  rcases hf with ⟨t₁, a₁, d₁, _, _, hf_eq⟩; rcases hg with ⟨t₂, a₂, d₂, _, _, hg_eq⟩
  let S : Finset ((Fin t₁ × Fin t₂) × Bool) := Finset.univ ×ˢ Finset.univ
  let c : (Fin t₁ × Fin t₂) × Bool → ℝ := fun p ↦
    if p.2 then (a₁ p.1.1 * a₂ p.1.2) / 2 else -(a₁ p.1.1 * a₂ p.1.2) / 2
  let ω : (Fin t₁ × Fin t₂) × Bool → ℝ := fun p ↦
    if p.2 then d₁ p.1.1 - d₂ p.1.2 else d₁ p.1.1 + d₂ p.1.2
  have heq : (fun x ↦ f x * g x) = fun x ↦ ∑ p ∈ S, c p * Real.cos (ω p * x) := by
    ext x; rw [hf_eq x, hg_eq x]; refine sum_prod_bool_eq _ _ _ fun i j ↦ ?_
    have hsin : Real.sin (d₁ i * x) * Real.sin (d₂ j * x) =
        (Real.cos ((d₁ i - d₂ j) * x) - Real.cos ((d₁ i + d₂ j) * x)) / 2 := by
      rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
    simp only [c, ω, ↓reduceIte, Bool.false_eq_true]
    calc a₁ i * Real.sin (d₁ i * x) * (a₂ j * Real.sin (d₂ j * x))
      _ = (a₁ i * a₂ j) * (Real.sin (d₁ i * x) * Real.sin (d₂ j * x)) := by ring
      _ = a₁ i * a₂ j / 2 * Real.cos ((d₁ i - d₂ j) * x) +
            -(a₁ i * a₂ j) / 2 * Real.cos ((d₁ i + d₂ j) * x) := by rw [hsin]; ring
  rw [heq]; exact isCosPoly_of_finset S c ω

private lemma isSinPoly_mul_isCosPoly {f g : ℝ → ℝ} (hf : IsSinPoly f) (hg : IsCosPoly g) :
    IsSinPoly (fun x ↦ f x * g x) := by
  rcases hf with ⟨t₁, a₁, d₁, _, _, hf_eq⟩; rcases hg with ⟨t₂, a₂, d₂, _, _, _, hg_eq⟩
  let S : Finset ((Fin t₁ × Fin (t₂ + 1)) × Bool) := Finset.univ ×ˢ Finset.univ
  let c : (Fin t₁ × Fin (t₂ + 1)) × Bool → ℝ := fun p ↦ (a₁ p.1.1 * a₂ p.1.2) / 2
  let ω : (Fin t₁ × Fin (t₂ + 1)) × Bool → ℝ := fun p ↦
    if p.2 then d₁ p.1.1 + d₂ p.1.2 else d₁ p.1.1 - d₂ p.1.2
  have heq : (fun x ↦ f x * g x) = fun x ↦ ∑ p ∈ S, c p * Real.sin (ω p * x) := by
    ext x; rw [hf_eq x, hg_eq x]; refine sum_prod_bool_eq _ _ _ fun i j ↦ ?_
    have hsc : Real.sin (d₁ i * x) * Real.cos (d₂ j * x) =
        (Real.sin ((d₁ i + d₂ j) * x) + Real.sin ((d₁ i - d₂ j) * x)) / 2 := by
      rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]; ring
    simp only [c, ω, ↓reduceIte, Bool.false_eq_true]
    calc a₁ i * Real.sin (d₁ i * x) * (a₂ j * Real.cos (d₂ j * x))
      _ = (a₁ i * a₂ j) * (Real.sin (d₁ i * x) * Real.cos (d₂ j * x)) := by ring
      _ = a₁ i * a₂ j / 2 * Real.sin ((d₁ i + d₂ j) * x) +
            a₁ i * a₂ j / 2 * Real.sin ((d₁ i - d₂ j) * x) := by rw [hsc]; ring
  rw [heq]; exact isSinPoly_of_finset S c ω

/-- **Cosine polynomial representation of `(cos (α x) - cos (β x)) ^ p`**
(Equation 3.1): every power `(cos (α x) - cos (β x)) ^ p` is a finite cosine
polynomial `a₀ + ∑_{i=1}^t aᵢ cos(dᵢ x)` with distinct nonzero frequencies `dᵢ`. -/
theorem exists_cos_poly_cosDiff_pow (p : ℕ) (α β : ℝ) :
    ∃ (t : ℕ) (a : Fin (t + 1) → ℝ) (d : Fin (t + 1) → ℝ),
      d 0 = 0 ∧ (∀ i : Fin t, d i.succ ≠ 0) ∧ Function.Injective d ∧
        ∀ x : ℝ, (Real.cos (α * x) - Real.cos (β * x)) ^ p =
          ∑ i : Fin (t + 1), a i * Real.cos (d i * x) := by
  have hbase : IsCosPoly (fun x ↦ Real.cos (α * x) - Real.cos (β * x)) := by
    have heq : (fun x ↦ Real.cos (α * x) - Real.cos (β * x)) = fun x ↦
        ∑ b ∈ (Finset.univ : Finset Bool), (if b then (1 : ℝ) else -1) *
          Real.cos ((if b then α else β) * x) := by ext x; simp [sub_eq_add_neg]
    rw [heq]; exact isCosPoly_of_finset Finset.univ _ _
  have hpow : ∀ n : ℕ, IsCosPoly (fun x ↦ (Real.cos (α * x) - Real.cos (β * x)) ^ n) := by
    intro n; induction n with
    | zero =>
      have h0 : (fun x : ℝ ↦ (Real.cos (α * x) - Real.cos (β * x)) ^ 0) = fun _ ↦ 1 := by
        ext x; simp
      rw [h0]; exact isCosPoly_const 1
    | succ n ih =>
      have hs : (fun x : ℝ ↦ (Real.cos (α * x) - Real.cos (β * x)) ^ (n + 1)) = fun x ↦
          (Real.cos (α * x) - Real.cos (β * x)) ^ n *
            (Real.cos (α * x) - Real.cos (β * x)) := by ext x; rw [pow_succ]
      rw [hs]; exact isCosPoly_mul_isCosPoly ih hbase
  exact hpow p

private lemma isCosPoly_and_isSinPoly_sinDiff_pow (p : ℕ) (α β : ℝ) :
    (Even p → IsCosPoly (fun x ↦ (Real.sin (α * x) - Real.sin (β * x)) ^ p)) ∧
    (Odd p → IsSinPoly (fun x ↦ (Real.sin (α * x) - Real.sin (β * x)) ^ p)) := by
  have hbase : IsSinPoly (fun x ↦ Real.sin (α * x) - Real.sin (β * x)) := by
    have heq : (fun x ↦ Real.sin (α * x) - Real.sin (β * x)) = fun x ↦
        ∑ b ∈ (Finset.univ : Finset Bool), (if b then (1 : ℝ) else -1) *
          Real.sin ((if b then α else β) * x) := by ext x; simp [sub_eq_add_neg]
    rw [heq]; exact isSinPoly_of_finset Finset.univ _ _
  induction p with
  | zero =>
    refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by decide)⟩
    have h0 : (fun x : ℝ ↦ (Real.sin (α * x) - Real.sin (β * x)) ^ 0) = fun _ ↦ 1 := by
      ext x; simp
    rw [h0]; exact isCosPoly_const 1
  | succ p ih =>
    refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
    · have hp_odd : Odd p := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
      have hs : (fun x : ℝ ↦ (Real.sin (α * x) - Real.sin (β * x)) ^ (p + 1)) = fun x ↦
          (Real.sin (α * x) - Real.sin (β * x)) ^ p *
            (Real.sin (α * x) - Real.sin (β * x)) := by ext x; rw [pow_succ]
      rw [hs]; exact isSinPoly_mul_isSinPoly (ih.2 hp_odd) hbase
    · have hp_even : Even p := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      have hs : (fun x : ℝ ↦ (Real.sin (α * x) - Real.sin (β * x)) ^ (p + 1)) = fun x ↦
          (Real.sin (α * x) - Real.sin (β * x)) *
            (Real.sin (α * x) - Real.sin (β * x)) ^ p := by ext x; rw [pow_succ']
      rw [hs]; exact isSinPoly_mul_isCosPoly hbase (ih.1 hp_even)

/-- **Cosine polynomial representation of even powers `(sin (α x) - sin (β x)) ^ p`**
(Equation 6.2): for even `p`, `(sin (α x) - sin (β x)) ^ p = b₀ + ∑_{i=1}^t bᵢ cos(eᵢ x)` with
distinct nonzero frequencies `eᵢ`. -/
theorem exists_cos_poly_sinDiff_pow_even {p : ℕ} (hp : Even p) (α β : ℝ) :
    ∃ (t : ℕ) (b : Fin (t + 1) → ℝ) (e : Fin (t + 1) → ℝ),
      e 0 = 0 ∧ (∀ i : Fin t, e i.succ ≠ 0) ∧ Function.Injective e ∧
        ∀ x : ℝ, (Real.sin (α * x) - Real.sin (β * x)) ^ p =
          ∑ i : Fin (t + 1), b i * Real.cos (e i * x) :=
  (isCosPoly_and_isSinPoly_sinDiff_pow p α β).1 hp

/-- **Sine polynomial representation of odd powers `(sin (α x) - sin (β x)) ^ p`**
(Equation 6.1): for odd `p`, `(sin (α x) - sin (β x)) ^ p = ∑_{i=1}^t aᵢ sin(dᵢ x)` with
distinct nonzero frequencies `dᵢ`. -/
theorem exists_sin_poly_sinDiff_pow_odd {p : ℕ} (hp : Odd p) (α β : ℝ) :
    ∃ (t : ℕ) (a : Fin t → ℝ) (d : Fin t → ℝ),
      (∀ i : Fin t, d i ≠ 0) ∧ Function.Injective d ∧
        ∀ x : ℝ, (Real.sin (α * x) - Real.sin (β * x)) ^ p =
          ∑ i : Fin t, a i * Real.sin (d i * x) :=
  (isCosPoly_and_isSinPoly_sinDiff_pow p α β).2 hp

end Papers.arxiv_2605_26153
