module

/- Source paper attribution (adapted work):
   Adapted from: Yufei Bai, "The irrationality measure of arctan(1/2) is at most 8.585166",
   arXiv:2608.19782 (v1), https://arxiv.org/abs/2608.19782v1. Copyright (c) 2026 Yufei Bai,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2608_19782.CyclotomicDivisibility
public import Papers.arxiv_2608_19782.IntegralAsymptotics
public import Papers.arxiv_2608_19782.TaylorShift

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Reduced-LCM Polynomial, Higher-Pole, and Linear-Form Integrality

This module combines the shifted Taylor $2$-adic bound from `TaylorShift`, the prime-cancelled
reduced-LCM bounds from `CyclotomicDivisibility`, and the explicit pole integrals from
`IntegralAsymptotics` to establish Lemmas 5 and 6 and Proposition 1 from lines 319--364 of
Yufei Bai, *The irrationality measure of $\arctan(1/2)$ is at most $8.585166$*
(`arXiv:2608.19782v1`).

## Main declarations

- `Papers.arxiv_2608_19782.exists_int_seventeen_mul_reducedLcm_mul_quotPoly_integral`:
  second shifted-expansion inclusion
  $17 L_n \cdot i \int_{-1-4i}^{-1+4i} P_n(z)\,dz \in 34^{-4n} \mathbb{Z}$.
- `Papers.arxiv_2608_19782.exists_int_two_zpow_mul_reducedLcm_mul_quotPoly_integral`:
  Lemma 5, $2^{-3n} L_n \cdot i \int_{-1-4i}^{-1+4i} P_n(z)\,dz \in \mathbb{Z}$.
- `Papers.arxiv_2608_19782.exists_int_scaled_reducedLcm_mul_higher_poles_integral`:
  Lemma 6, $2^{-3n+1} 5^n 17^2 L_n \cdot i \int_{-1-4i}^{-1+4i}
  \sum_{j=1}^{3n} A_j(n)\bigl((17+z)^{-j-1} + (17-z)^{-j-1}\bigr)\,dz \in \mathbb{Z}$.
- `Papers.arxiv_2608_19782.linearFormScale`, `Papers.arxiv_2608_19782.scaledApproxConstA`,
  `Papers.arxiv_2608_19782.scaledApproxCoeffB`,
  `Papers.arxiv_2608_19782.exists_int_linear_form_realTestIntegral`,
  `Papers.arxiv_2608_19782.linearFormScale_mul_realTestIntegral_eq`:
  Proposition 1, $2^{-3n+1} 5^n 17^2 L_n (-i I_n) = a'_n + b'_n \arctan(1/2) \in
  \mathbb{Z} + \mathbb{Z}\arctan(1/2)$.

## Source correspondence

- `main.tex`, lines 319--339, Lemma 5:
  `exists_int_seventeen_mul_reducedLcm_mul_quotPoly_integral`,
  `exists_int_two_zpow_mul_reducedLcm_mul_quotPoly_integral`.
- `main.tex`, lines 343--350, Lemma 6:
  `exists_int_scaled_reducedLcm_mul_higher_poles_integral`.
- `main.tex`, lines 352--364, Proposition 1:
  `linearFormScale`, `scaledApproxConstA`, `scaledApproxCoeffB`,
  `exists_int_linear_form_realTestIntegral`, `linearFormScale_mul_realTestIntegral_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_19782

open Complex MeasureTheory Polynomial

/-! ### Helper lemmas for rational denominators and Gaussian-integer imaginary parts -/

private lemma rat_den_dvd_of_mul_eq_int {q : ℚ} {a m : ℤ} (h : (a : ℚ) * q = (m : ℚ)) :
    (q.den : ℤ) ∣ a := by
  have h1 : ((a * q.num : ℤ) : ℚ) = ((m * (q.den : ℤ) : ℤ) : ℚ) := by
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    push_cast
    calc (a : ℚ) * (q.num : ℚ) = (a : ℚ) * (q * (q.den : ℚ)) := by rw [Rat.mul_den_eq_num]
      _ = ((a : ℚ) * q) * (q.den : ℚ) := by ring
      _ = (m : ℚ) * (q.den : ℚ) := by rw [h]
  have hint : a * q.num = m * (q.den : ℤ) := Int.cast_injective h1
  have hdvd : (q.den : ℤ) ∣ q.num * a := by
    rw [mul_comm]; exact ⟨m, hint.trans (mul_comm _ _)⟩
  have hdvd' : (q.den : ℤ) ∣ (q.num.natAbs : ℤ) * a := by
    have habs : (((q.num * a).natAbs : ℕ) : ℤ) = (q.num.natAbs : ℤ) * (a.natAbs : ℤ) := by
      exact_mod_cast Int.natAbs_mul q.num a
    have h1 : (q.den : ℤ) ∣ ((q.num * a).natAbs : ℤ) := Int.dvd_natAbs.mpr hdvd
    rw [habs] at h1
    exact dvd_trans h1 (mul_dvd_mul_left _ (Int.natAbs_dvd.mpr dvd_rfl))
  exact q.reduced.symm.isCoprime.dvd_of_dvd_mul_left hdvd'

private lemma exists_int_of_coprime_mul_eq_int {q : ℚ} {a b m₁ m₂ : ℤ}
    (hcop : IsCoprime a b) (ha : (a : ℚ) * q = (m₁ : ℚ)) (hb : (b : ℚ) * q = (m₂ : ℚ)) :
    ∃ m : ℤ, (m : ℚ) = q := by
  have hda : (q.den : ℤ) ∣ a := rat_den_dvd_of_mul_eq_int ha
  have hdb : (q.den : ℤ) ∣ b := rat_den_dvd_of_mul_eq_int hb
  rcases hcop with ⟨u, v, huv⟩
  have hd1 : (q.den : ℤ) ∣ 1 := by
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right hda u) (dvd_mul_of_dvd_right hdb v)
  have hden1 : q.den = 1 := Int.ofNat_dvd_left.mp hd1 |> Nat.eq_one_of_dvd_one
  refine ⟨q.num, ?_⟩
  have hnd := Rat.num_div_den q
  rw [hden1, Nat.cast_one, div_one] at hnd
  exact hnd

private lemma mul_I_gaussianInt_sub_star_eq_int (z : GaussianInt) :
    Complex.I * ((z : ℂ) - ((star z : GaussianInt) : ℂ)) = ((-2 * z.im : ℤ) : ℂ) := by
  rw [GaussianInt.toComplex_def', GaussianInt.toComplex_def']
  change Complex.I * (((z.re : ℂ) + (z.im : ℂ) * Complex.I) -
    ((z.re : ℂ) + ((-z.im : ℤ) : ℂ) * Complex.I)) = ((-2 * z.im : ℤ) : ℂ)
  push_cast
  calc Complex.I * (((z.re : ℂ) + (z.im : ℂ) * Complex.I) -
        ((z.re : ℂ) + -(z.im : ℂ) * Complex.I))
      = 2 * (z.im : ℂ) * Complex.I ^ 2 := by ring
    _ = -2 * (z.im : ℂ) := by rw [Complex.I_sq]; ring

private lemma segmentIntegral_add_seventeen_pow (k : ℕ) :
    Complex.I * segmentIntegral (fun z ↦ (z + 17) ^ k)
      (-1 - 4 * Complex.I) (-1 + 4 * Complex.I) =
      Complex.I * ((16 + 4 * Complex.I) ^ (k + 1) - (16 - 4 * Complex.I) ^ (k + 1)) /
        ((k : ℂ) + 1) := by
  rw [segmentIntegral_def]
  have hk_ne : ((k : ℂ) + 1) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [add_re, natCast_re, one_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlin : (fun t : ℝ ↦ ((-1 + 4 * Complex.I) - (-1 - 4 * Complex.I)) *
        (((1 - (t : ℂ)) * (-1 - 4 * Complex.I) + (t : ℂ) * (-1 + 4 * Complex.I)) + 17) ^ k) =
      fun t : ℝ ↦ (8 * Complex.I) * ((16 - 4 * Complex.I) + (t : ℂ) * (8 * Complex.I)) ^ k := by
    ext t; congr 1 <;> ring
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun u : ℝ ↦ ((16 - 4 * Complex.I) + (u : ℂ) * (8 * Complex.I)) ^ (k + 1) /
          ((k : ℂ) + 1))
        ((8 * Complex.I) * ((16 - 4 * Complex.I) + (t : ℂ) * (8 * Complex.I)) ^ k) t := by
    intro t _
    have hu : HasDerivAt (fun u : ℝ ↦ (16 - 4 * Complex.I) + (u : ℂ) * (8 * Complex.I))
        (8 * Complex.I) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt.mul_const (8 * Complex.I)).const_add
        (16 - 4 * Complex.I)
    have hp := (hasDerivAt_pow (k + 1) _).scomp t hu
    have hdiv := hp.div_const ((k : ℂ) + 1)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hdiv
    refine hdiv.congr_deriv ?_
    field_simp [hk_ne]; ring
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (8 * Complex.I) * ((16 - 4 * Complex.I) + (t : ℂ) * (8 * Complex.I)) ^ k)
      volume 0 1 := by
    have hcont : Continuous
        (fun t : ℝ ↦ (8 * Complex.I) * ((16 - 4 * Complex.I) + (t : ℂ) * (8 * Complex.I)) ^ k) :=
      by fun_prop
    exact hcont.intervalIntegrable 0 1
  rw [hlin, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  push_cast
  have h1 : (16 - 4 * Complex.I) + 1 * (8 * Complex.I) = 16 + 4 * Complex.I := by ring
  have h0 : (16 - 4 * Complex.I) + 0 * (8 * Complex.I) = 16 - 4 * Complex.I := by ring
  rw [h1, h0]; ring

private lemma exists_int_mul_I_sub_sixteen_four_I_pow (k : ℕ) :
    ∃ c : ℤ, (c : ℂ) =
      Complex.I * ((16 + 4 * Complex.I) ^ k - (16 - 4 * Complex.I) ^ k) := by
  let w : GaussianInt := ⟨16, 4⟩
  have hw1 : (w : ℂ) = 16 + 4 * Complex.I := by
    rw [GaussianInt.toComplex_def']; simp
  have hw2 : ((star w : GaussianInt) : ℂ) = 16 - 4 * Complex.I := by
    rw [GaussianInt.toComplex_def']; change ((16 : ℤ) : ℂ) + ((-4 : ℤ) : ℂ) * Complex.I = _
    push_cast; ring
  refine ⟨-2 * (w ^ k).im, ?_⟩
  rw [← mul_I_gaussianInt_sub_star_eq_int (w ^ k), map_pow, star_pow, map_pow, hw1, hw2]

private lemma choose_pred_mul_eq {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ((j + k - 1).choose j : ℚ) / (k : ℚ) = ((j + k - 1).choose (j - 1) : ℚ) / (j : ℚ) := by
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_div_iff hk0 hj0]
  norm_cast
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hidx : j' + 1 + (k' + 1) - 1 = (j' + k') + 1 := by omega
  have hsub : (j' + k') + 1 - j' = k' + 1 := by omega
  rw [hidx, Nat.add_one_sub_one]
  have h1 := Nat.add_one_mul_choose_eq (j' + k') j'
  have h2 := Nat.choose_mul_succ_eq (j' + k') j'
  rw [hsub] at h2
  linarith

private lemma neg_I_mul_conj_pow_sub (a b : ℚ) (m : ℕ) :
    -Complex.I * (((a : ℂ) + (b : ℂ) * Complex.I) ^ m -
      ((a : ℂ) - (b : ℂ) * Complex.I) ^ m) =
      ((∑ k ∈ Finset.range (m + 1),
        if k % 2 = 1 then
          2 * (-1 : ℚ) ^ (k / 2) * (m.choose k : ℚ) * a ^ (m - k) * b ^ k
        else 0 : ℚ) : ℂ) := by
  rw [show (a : ℂ) + (b : ℂ) * I = (b : ℂ) * I + (a : ℂ) by ring,
    show (a : ℂ) - (b : ℂ) * I = (-(b : ℂ) * I) + (a : ℂ) by ring,
    add_pow, add_pow, ← Finset.sum_sub_distrib, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
  · have hev : (-(b : ℂ) * I) ^ (2 * l) = ((b : ℂ) * I) ^ (2 * l) := by
      rw [pow_mul, pow_mul, show (-(b : ℂ) * I) ^ 2 = ((b : ℂ) * I) ^ 2 by ring]
    rw [hev]; simp
  · have hmod : (2 * l + 1) % 2 = 1 := by omega
    have hdiv : (2 * l + 1) / 2 = l := by omega
    have hIl : I ^ (2 * l + 1) = (-1 : ℂ) ^ l * I := by
      rw [pow_add, pow_mul, Complex.I_sq, pow_one]
    have hp1 : ((b : ℂ) * I) ^ (2 * l + 1) = (b : ℂ) ^ (2 * l + 1) * (-1 : ℂ) ^ l * I := by
      rw [mul_pow, hIl]; ring
    have hp2 : (-(b : ℂ) * I) ^ (2 * l + 1) = -((b : ℂ) ^ (2 * l + 1) * (-1 : ℂ) ^ l * I) := by
      rw [show -(b : ℂ) * I = (-1 : ℂ) * ((b : ℂ) * I) by ring, mul_pow,
        show (-1 : ℂ) ^ (2 * l + 1) = -1 by rw [pow_add, pow_mul]; norm_num, hp1]; ring
    rw [ite_eq_left_iff.mpr (fun hne ↦ (hne hmod).elim), hdiv, hp1, hp2]
    push_cast
    calc
      -I * (((b : ℂ) ^ (2 * l + 1) * (-1) ^ l * I) * (a : ℂ) ^ (m - (2 * l + 1)) *
          ((m.choose (2 * l + 1) : ℕ) : ℂ) -
        (-((b : ℂ) ^ (2 * l + 1) * (-1) ^ l * I)) * (a : ℂ) ^ (m - (2 * l + 1)) *
          ((m.choose (2 * l + 1) : ℕ) : ℂ))
          = -2 * I ^ 2 * (-1 : ℂ) ^ l * ((m.choose (2 * l + 1) : ℕ) : ℂ) *
              (a : ℂ) ^ (m - (2 * l + 1)) * (b : ℂ) ^ (2 * l + 1) := by ring
      _ = 2 * (-1 : ℂ) ^ l * ((m.choose (2 * l + 1) : ℕ) : ℂ) *
            (a : ℂ) ^ (m - (2 * l + 1)) * (b : ℂ) ^ (2 * l + 1) := by rw [Complex.I_sq]; ring

private lemma mul_I_segmentIntegral_higher_poles_rat {j : ℕ} (hj : 1 ≤ j) :
    Complex.I * segmentIntegral
      (fun z ↦ 1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1))
      (-1 - 4 * Complex.I) (-1 + 4 * Complex.I) =
      ((-(1 / (j : ℚ) *
        ((∑ k ∈ Finset.range (j + 1),
            if k % 2 = 1 then
              2 * (-1 : ℚ) ^ (k / 2) * (j.choose k : ℚ) * 4 ^ (j - k)
            else 0) / 68 ^ j +
          (∑ k ∈ Finset.range (j + 1),
            if k % 2 = 1 then
              2 * (-1 : ℚ) ^ (k / 2) * (j.choose k : ℚ) * 9 ^ (j - k) * 2 ^ k
            else 0) / 170 ^ j)) : ℚ) : ℂ) := by
  have h0 : -Complex.I * segmentIntegral
      (fun z ↦ 1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1))
      (-1 - 4 * Complex.I) (-1 + 4 * Complex.I) =
      ((1 / (j : ℚ) *
        ((∑ k ∈ Finset.range (j + 1),
            if k % 2 = 1 then
              2 * (-1 : ℚ) ^ (k / 2) * (j.choose k : ℚ) * 4 ^ (j - k)
            else 0) / 68 ^ j +
          (∑ k ∈ Finset.range (j + 1),
            if k % 2 = 1 then
              2 * (-1 : ℚ) ^ (k / 2) * (j.choose k : ℚ) * 9 ^ (j - k) * 2 ^ k
            else 0) / 170 ^ j) : ℚ) : ℂ) := by
    rw [show -Complex.I * segmentIntegral
          (fun z ↦ 1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1))
          (-1 - 4 * Complex.I) (-1 + 4 * Complex.I) =
        -(Complex.I * segmentIntegral
          (fun z ↦ 1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1))
          (-1 - 4 * Complex.I) (-1 + 4 * Complex.I)) by ring,
      mul_I_segmentIntegral_higher_poles hj]
    have h16m : (1 : ℂ) / (16 - 4 * I) ^ j = (4 + I) ^ j / (68 : ℂ) ^ j := by
      rw [one_div, ← inv_pow, ← div_pow]; congr 1
      have hne : (16 : ℂ) - 4 * I ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; norm_num at this
      rw [eq_div_iff (by norm_num : (68 : ℂ) ≠ 0), inv_mul_eq_iff_eq_mul₀ hne, mul_comm]
      calc (68 : ℂ) = 64 - 4 * (-1) := by norm_num
        _ = 64 - 4 * I ^ 2 := by rw [Complex.I_sq]
        _ = (4 + I) * (16 - 4 * I) := by ring
    have h16p : (1 : ℂ) / (16 + 4 * I) ^ j = (4 - I) ^ j / (68 : ℂ) ^ j := by
      rw [one_div, ← inv_pow, ← div_pow]; congr 1
      have hne : (16 : ℂ) + 4 * I ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; norm_num at this
      rw [eq_div_iff (by norm_num : (68 : ℂ) ≠ 0), inv_mul_eq_iff_eq_mul₀ hne, mul_comm]
      calc (68 : ℂ) = 64 - 4 * (-1) := by norm_num
        _ = 64 - 4 * I ^ 2 := by rw [Complex.I_sq]
        _ = (4 - I) * (16 + 4 * I) := by ring
    have h18p : (1 : ℂ) / (18 + 4 * I) ^ j = (9 - 2 * I) ^ j / (170 : ℂ) ^ j := by
      rw [one_div, ← inv_pow, ← div_pow]; congr 1
      have hne : (18 : ℂ) + 4 * I ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; norm_num at this
      rw [eq_div_iff (by norm_num : (170 : ℂ) ≠ 0), inv_mul_eq_iff_eq_mul₀ hne, mul_comm]
      calc (170 : ℂ) = 162 - 8 * (-1) := by norm_num
        _ = 162 - 8 * I ^ 2 := by rw [Complex.I_sq]
        _ = (9 - 2 * I) * (18 + 4 * I) := by ring
    have h18m : (1 : ℂ) / (18 - 4 * I) ^ j = (9 + 2 * I) ^ j / (170 : ℂ) ^ j := by
      rw [one_div, ← inv_pow, ← div_pow]; congr 1
      have hne : (18 : ℂ) - 4 * I ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; norm_num at this
      rw [eq_div_iff (by norm_num : (170 : ℂ) ≠ 0), inv_mul_eq_iff_eq_mul₀ hne, mul_comm]
      calc (170 : ℂ) = 162 - 8 * (-1) := by norm_num
        _ = 162 - 8 * I ^ 2 := by rw [Complex.I_sq]
        _ = (9 + 2 * I) * (18 - 4 * I) := by ring
    rw [h16m, h16p, h18p, h18m]
    have hc4 := neg_I_mul_conj_pow_sub 4 1 j
    have hc9 := neg_I_mul_conj_pow_sub 9 2 j
    push_cast at hc4 hc9
    rw [show -(I / (j : ℂ) * ((4 + I) ^ j / 68 ^ j - (4 - I) ^ j / 68 ^ j -
          (9 - 2 * I) ^ j / 170 ^ j + (9 + 2 * I) ^ j / 170 ^ j)) =
        1 / (j : ℂ) * ((-I * ((4 + 1 * I) ^ j - (4 - 1 * I) ^ j)) / 68 ^ j +
          (-I * ((9 + 2 * I) ^ j - (9 - 2 * I) ^ j)) / 170 ^ j) by ring,
      hc4, hc9]
    push_cast; simp only [one_pow, mul_one]
  have hneg := congrArg (-·) h0
  simpa using hneg

private lemma higherPoleTerm_intervalIntegrable (n j : ℕ) :
    IntervalIntegrable
      (fun t : ℝ ↦ (coeffA n (j : ℤ) : ℂ) *
        (1 / (17 + ((1 - (t : ℂ)) * (-1 - 4 * Complex.I) + (t : ℂ) * (-1 + 4 * Complex.I))) ^
            (j + 1) +
          1 / (17 - ((1 - (t : ℂ)) * (-1 - 4 * Complex.I) + (t : ℂ) * (-1 + 4 * Complex.I))) ^
            (j + 1))) volume 0 1 := by
  have h17p : ∀ t : ℝ,
      17 + ((1 - (t : ℂ)) * (-1 - 4 * Complex.I) + (t : ℂ) * (-1 + 4 * Complex.I)) ≠ 0 := by
    intro t h0; have hre := congrArg Complex.re h0; simp at hre; linarith
  have h17m : ∀ t : ℝ,
      17 - ((1 - (t : ℂ)) * (-1 - 4 * Complex.I) + (t : ℂ) * (-1 + 4 * Complex.I)) ≠ 0 := by
    intro t h0; have hre := congrArg Complex.re h0; simp at hre; linarith
  refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one <|
    continuousOn_const.mul (ContinuousOn.add
      (ContinuousOn.div continuousOn_const (by fun_prop) fun t _ ↦ pow_ne_zero _ (h17p t))
      (ContinuousOn.div continuousOn_const (by fun_prop) fun t _ ↦ pow_ne_zero _ (h17m t)))

private lemma testIntegral_eq_quotPoly_add_poles (n : ℕ) :
    testIntegral n =
      segmentIntegral (fun z ↦ Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n))
        (-1 - 4 * Complex.I) (-1 + 4 * Complex.I) +
      (segmentIntegral (fun z ↦ (coeffA n 0 : ℂ) * (1 / (17 + z) + 1 / (17 - z)))
          (-1 - 4 * Complex.I) (-1 + 4 * Complex.I) +
        segmentIntegral
          (fun z ↦ ∑ j ∈ Finset.Icc 1 (3 * n),
            (coeffA n (j : ℤ) : ℂ) * (1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1)))
          (-1 - 4 * Complex.I) (-1 + 4 * Complex.I)) := by
  let a : ℂ := -1 - 4 * Complex.I
  let b : ℂ := -1 + 4 * Complex.I
  have h17p : ∀ t : ℝ, 17 + ((1 - (t : ℂ)) * a + (t : ℂ) * b) ≠ 0 := by
    intro t h0; have hre := congrArg Complex.re h0; simp [a, b] at hre; linarith
  have h17m : ∀ t : ℝ, 17 - ((1 - (t : ℂ)) * a + (t : ℂ) * b) ≠ 0 := by
    intro t h0; have hre := congrArg Complex.re h0; simp [a, b] at hre; linarith
  have hpoly_int : IntervalIntegrable
      (fun t : ℝ ↦ Polynomial.eval₂ (Int.castRingHom ℂ)
        ((1 - (t : ℂ)) * a + (t : ℂ) * b) (quotPoly n)) volume 0 1 := by
    have hcont : Continuous (fun t : ℝ ↦ Polynomial.eval₂ (Int.castRingHom ℂ)
        ((1 - (t : ℂ)) * a + (t : ℂ) * b) (quotPoly n)) := by
      simp only [Polynomial.eval₂_eq_sum_range]
      fun_prop
    exact hcont.intervalIntegrable 0 1
  have h0_int : IntervalIntegrable
      (fun t : ℝ ↦ (coeffA n 0 : ℂ) *
        (1 / (17 + ((1 - (t : ℂ)) * a + (t : ℂ) * b)) +
          1 / (17 - ((1 - (t : ℂ)) * a + (t : ℂ) * b)))) volume 0 1 := by
    simpa [a, b] using higherPoleTerm_intervalIntegrable n 0
  have hhi_int : IntervalIntegrable
      (fun t : ℝ ↦ ∑ j ∈ Finset.Icc 1 (3 * n), (coeffA n (j : ℤ) : ℂ) *
        (1 / (17 + ((1 - (t : ℂ)) * a + (t : ℂ) * b)) ^ (j + 1) +
          1 / (17 - ((1 - (t : ℂ)) * a + (t : ℂ) * b)) ^ (j + 1))) volume 0 1 := by
    have hfn : (fun t : ℝ ↦ ∑ j ∈ Finset.Icc 1 (3 * n), (coeffA n (j : ℤ) : ℂ) *
        (1 / (17 + ((1 - (t : ℂ)) * a + (t : ℂ) * b)) ^ (j + 1) +
          1 / (17 - ((1 - (t : ℂ)) * a + (t : ℂ) * b)) ^ (j + 1))) =
        ∑ j ∈ Finset.Icc 1 (3 * n), fun t : ℝ ↦ (coeffA n (j : ℤ) : ℂ) *
          (1 / (17 + ((1 - (t : ℂ)) * a + (t : ℂ) * b)) ^ (j + 1) +
            1 / (17 - ((1 - (t : ℂ)) * a + (t : ℂ) * b)) ^ (j + 1)) := by ext t; simp
    exact hfn ▸ IntervalIntegrable.sum _ fun j _ ↦ higherPoleTerm_intervalIntegrable n j
  rw [testIntegral_def, show (-1 - 4 * Complex.I : ℂ) = a from rfl,
    show (-1 + 4 * Complex.I : ℂ) = b from rfl]
  have hsplit : segmentIntegral (integrandR n) a b =
      segmentIntegral
        (fun z ↦ Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n) +
          ((coeffA n 0 : ℂ) * (1 / (17 + z) + 1 / (17 - z)) +
            ∑ j ∈ Finset.Icc 1 (3 * n),
              (coeffA n (j : ℤ) : ℂ) *
                (1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1)))) a b := by
    rw [segmentIntegral_def, segmentIntegral_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [integrandR_eq_partial_fractions n (h17p t) (h17m t)]
    have hrange : Finset.range (3 * n + 1) = insert 0 (Finset.Icc 1 (3 * n)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, zero_add, pow_one, div_eq_mul_inv, one_mul]
    rw [← mul_add]; congr 3
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, segmentIntegral_add hpoly_int (h0_int.add hhi_int),
    segmentIntegral_add h0_int hhi_int]

private lemma mul_I_segmentIntegral_quotPoly_eq_rat (n : ℕ) :
    ∃ Q_rat : ℚ,
      Complex.I * segmentIntegral
        (fun z ↦ Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n))
        (-1 - 4 * Complex.I) (-1 + 4 * Complex.I) = (Q_rat : ℂ) := by
  let a : ℂ := -1 - 4 * Complex.I
  let b : ℂ := -1 + 4 * Complex.I
  have hcongr : testIntegral n =
      segmentIntegral (fun z ↦ Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n)) a b +
      (segmentIntegral (fun z ↦ (coeffA n 0 : ℂ) * (1 / (17 + z) + 1 / (17 - z))) a b +
        segmentIntegral
          (fun z ↦ ∑ j ∈ Finset.Icc 1 (3 * n),
            (coeffA n (j : ℤ) : ℂ) * (1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1))) a b) :=
    testIntegral_eq_quotPoly_add_poles n
  have hhi_rat : ∀ j ∈ Finset.Icc 1 (3 * n), ∃ r_j : ℚ,
      Complex.I * segmentIntegral
        (fun z ↦ (coeffA n (j : ℤ) : ℂ) *
          (1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1))) a b = (r_j : ℂ) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    let S₁ : ℤ := ∑ k ∈ Finset.range (j + 1),
      if k % 2 = 1 then 2 * (-1 : ℤ) ^ (k / 2) * (j.choose k : ℤ) * 4 ^ (j - k) else 0
    let S₂ : ℤ := ∑ k ∈ Finset.range (j + 1),
      if k % 2 = 1 then 2 * (-1 : ℤ) ^ (k / 2) * (j.choose k : ℤ) * 9 ^ (j - k) * 2 ^ k else 0
    refine ⟨coeffA n (j : ℤ) * (-(1 / (j : ℚ) * ((S₁ : ℚ) / 68 ^ j + (S₂ : ℚ) / 170 ^ j))), ?_⟩
    have h1 := mul_I_segmentIntegral_higher_poles_rat hj.1
    have hcomm : Complex.I *
        ((coeffA n (j : ℤ) : ℂ) *
          segmentIntegral (fun z ↦ 1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1)) a b) =
        (coeffA n (j : ℤ) : ℂ) *
          (Complex.I *
            segmentIntegral (fun z ↦ 1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1))
              (-1 - 4 * Complex.I) (-1 + 4 * Complex.I)) := by ring
    rw [segmentIntegral_const_mul, hcomm, h1]
    dsimp [S₁, S₂]; push_cast; rfl
  choose r_j hr_j using fun j (hj : j ∈ Finset.Icc 1 (3 * n)) ↦ hhi_rat j hj
  refine ⟨-(ratPartA n + ∑ j ∈ (Finset.Icc 1 (3 * n)).attach, r_j j.1 j.2), ?_⟩
  have h1 := neg_I_mul_testIntegral_eq_realTestIntegral n
  rw [realTestIntegral_eq_ratPartA_add_arctanCoeffB, hcongr] at h1
  have hj0 : -Complex.I *
      segmentIntegral (fun z ↦ (coeffA n 0 : ℂ) * (1 / (17 + z) + 1 / (17 - z))) a b =
      ((arctanCoeffB n : ℝ) * Real.arctan (1 / 2) : ℂ) := by
    rw [segmentIntegral_const_mul, segmentIntegral_simple_poles, arctanCoeffB_def]
    push_cast
    calc -Complex.I * ((coeffA n 0 : ℂ) * (2 * Complex.I * (Real.arctan (1 / 2) : ℂ)))
        = -2 * Complex.I ^ 2 * (coeffA n 0 : ℂ) * (Real.arctan (1 / 2) : ℂ) := by ring
      _ = 2 * (coeffA n 0 : ℂ) * (Real.arctan (1 / 2) : ℂ) := by rw [Complex.I_sq]; ring
  have hhi_sum : Complex.I * segmentIntegral
      (fun z ↦ ∑ j ∈ Finset.Icc 1 (3 * n),
        (coeffA n (j : ℤ) : ℂ) * (1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1))) a b =
      ∑ j ∈ (Finset.Icc 1 (3 * n)).attach, (r_j j.1 j.2 : ℂ) := by
    rw [segmentIntegral_finset_sum _ _ (fun j _ ↦ higherPoleTerm_intervalIntegrable n j),
      Finset.mul_sum, ← Finset.sum_attach (Finset.Icc 1 (3 * n))]
    refine Finset.sum_congr rfl fun j _ ↦ hr_j j.1 j.2
  push_cast at h1 ⊢
  linear_combination -h1 + hj0 - hhi_sum

/-! ### Lemma 5: Second shifted-expansion inclusion and reduced-LCM polynomial integrality -/

/-- Second shifted-expansion inclusion for the polynomial quotient integral:
for every $n \in \mathbb{N}$,
$17 L_n \cdot i \int_{-1-4i}^{-1+4i} P_n(z)\,dz \in 34^{-4n} \mathbb{Z}$. -/
theorem exists_int_seventeen_mul_reducedLcm_mul_quotPoly_integral (n : ℕ) :
    ∃ m : ℤ, (34 : ℂ) ^ (-4 * (n : ℤ)) * (m : ℂ) =
      17 * (reducedLcm n : ℂ) * Complex.I *
        segmentIntegral (fun z ↦ Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n))
          (-1 - 4 * Complex.I) (-1 + 4 * Complex.I) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨0, ?_⟩; simp
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have heval : (fun z : ℂ ↦ Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n)) =
      fun z : ℂ ↦ ∑ k ∈ Finset.Icc 1 (4 * n - 1),
        ((coeffA n (-(k : ℤ)) : ℂ) -
          ∑ j ∈ Finset.range (3 * n + 1),
            (((j + k - 1).choose j : ℕ) : ℂ) * (coeffA n (j : ℤ) : ℂ) / (34 : ℂ) ^ (j + k)) *
          (z + 17) ^ (k - 1) := funext (quotPoly_eval_eq_shifted_sum n)
  have hint : ∀ k ∈ Finset.Icc 1 (4 * n - 1),
      IntervalIntegrable
        (fun t : ℝ ↦
          ((coeffA n (-(k : ℤ)) : ℂ) -
            ∑ j ∈ Finset.range (3 * n + 1),
              (((j + k - 1).choose j : ℕ) : ℂ) * (coeffA n (j : ℤ) : ℂ) / (34 : ℂ) ^ (j + k)) *
            (((1 - (t : ℂ)) * (-1 - 4 * Complex.I) + (t : ℂ) * (-1 + 4 * Complex.I)) + 17) ^
              (k - 1)) volume 0 1 :=
    fun k _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hterm : ∀ k ∈ Finset.Icc 1 (4 * n - 1),
      ∃ m_k : ℤ,
        (m_k : ℚ) = 17 * (reducedLcm n : ℚ) * (34 : ℚ) ^ (4 * n) *
          ((coeffA n (-(k : ℤ)) -
            ∑ j ∈ Finset.range (3 * n + 1),
              ((j + k - 1).choose j : ℚ) * coeffA n (j : ℤ) / (34 : ℚ) ^ (j + k)) / (k : ℚ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_split : (34 : ℚ) ^ (4 * n) = (34 : ℚ) ^ (4 * n - k) * (34 : ℚ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    obtain ⟨m_neg, hm_neg⟩ := exists_int_seventeen_mul_reducedLcm_coeffA_div n
      (j := -(k : ℤ)) (by omega) (by omega) (by omega)
    have ht1 : ∃ a₁ : ℤ, (a₁ : ℚ) =
        17 * (reducedLcm n : ℚ) * (34 : ℚ) ^ (4 * n) * (coeffA n (-(k : ℤ)) / (k : ℚ)) := by
      refine ⟨-((34 ^ (4 * n - k) : ℕ) : ℤ) * m_neg, ?_⟩
      rw [hpow_split]; push_cast at hm_neg ⊢
      rw [neg_neg, zpow_natCast] at hm_neg
      rw [hm_neg]; field_simp [hk_ne]
    obtain ⟨m_zero, hm_zero⟩ := exists_int_seventeen_mul_inv_phiProd_coeffA_zero hn
    have hk_dvd : k ∣ lcmFourN n :=
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩)
    rcases hk_dvd with ⟨q_k, hq_k⟩
    have hphi_ne : (phiProd n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (phiProd_ne_zero n)
    have hred_div_k : (reducedLcm n : ℚ) / (k : ℚ) = (q_k : ℚ) * (phiProd n : ℚ)⁻¹ := by
      have hprod : (phiProd n : ℚ) * (reducedLcm n : ℚ) = (k : ℚ) * (q_k : ℚ) := by
        exact_mod_cast (phiProd_mul_reducedLcm n).trans hq_k
      field_simp [hk_ne, hphi_ne]; linarith
    have ht0 : ∃ a₀ : ℤ, (a₀ : ℚ) =
        17 * (reducedLcm n : ℚ) * (34 : ℚ) ^ (4 * n) * (coeffA n 0 / ((k : ℚ) * (34 : ℚ) ^ k)) := by
      refine ⟨((34 ^ (4 * n - k) * q_k : ℕ) : ℤ) * m_zero, ?_⟩
      rw [hpow_split]; push_cast at hm_zero ⊢
      have h34k_ne : (34 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      calc (34 : ℚ) ^ (4 * n - k) * (q_k : ℚ) * (m_zero : ℚ)
          = (34 : ℚ) ^ (4 * n - k) * ((q_k : ℚ) * (phiProd n : ℚ)⁻¹) * (17 * coeffA n 0) := by
            rw [hm_zero]; ring
        _ = (34 : ℚ) ^ (4 * n - k) * ((reducedLcm n : ℚ) / (k : ℚ)) * (17 * coeffA n 0) := by
            rw [hred_div_k]
        _ = 17 * (reducedLcm n : ℚ) * ((34 : ℚ) ^ (4 * n - k) * (34 : ℚ) ^ k) *
              (coeffA n 0 / ((k : ℚ) * (34 : ℚ) ^ k)) := by
            field_simp [hk_ne, h34k_ne]
    have hpos_j : ∀ j ∈ Finset.Icc 1 (3 * n), ∃ b_j : ℤ, (b_j : ℚ) =
        17 * (reducedLcm n : ℚ) * (34 : ℚ) ^ (4 * n) *
          (((j + k - 1).choose j : ℚ) * coeffA n (j : ℤ) / ((k : ℚ) * (34 : ℚ) ^ (j + k))) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      obtain ⟨m_j, hm_j⟩ := exists_int_seventeen_mul_reducedLcm_coeffA_div n
        (j := (j : ℤ)) (by omega) (by omega) (by omega)
      refine ⟨((34 ^ (4 * n - k) * (j + k - 1).choose (j - 1) : ℕ) : ℤ) * m_j, ?_⟩
      rw [hpow_split, pow_add]; push_cast at hm_j ⊢
      have hj_ne : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h34j_ne : (34 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
      have h34k_ne : (34 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      have hch := choose_pred_mul_eq hj.1 hk.1
      rw [hm_j, zpow_neg, zpow_natCast]
      calc (34 : ℚ) ^ (4 * n - k) * ((j + k - 1).choose (j - 1) : ℚ) *
            (17 * (reducedLcm n : ℚ) * (((34 : ℚ) ^ j)⁻¹ * coeffA n (j : ℤ) / (j : ℚ)))
          = 17 * (reducedLcm n : ℚ) * (34 : ℚ) ^ (4 * n - k) *
              (((j + k - 1).choose (j - 1) : ℚ) / (j : ℚ)) *
              (coeffA n (j : ℤ) / (34 : ℚ) ^ j) := by ring
        _ = 17 * (reducedLcm n : ℚ) * (34 : ℚ) ^ (4 * n - k) *
              (((j + k - 1).choose j : ℚ) / (k : ℚ)) *
              (coeffA n (j : ℤ) / (34 : ℚ) ^ j) := by rw [← hch]
        _ = 17 * (reducedLcm n : ℚ) * ((34 : ℚ) ^ (4 * n - k) * (34 : ℚ) ^ k) *
              (((j + k - 1).choose j : ℚ) * coeffA n (j : ℤ) /
                ((k : ℚ) * ((34 : ℚ) ^ j * (34 : ℚ) ^ k))) := by
            field_simp [hk_ne, hj_ne, h34j_ne, h34k_ne]
    choose b_j hb_j using fun j (hj : j ∈ Finset.Icc 1 (3 * n)) ↦ hpos_j j hj
    obtain ⟨a₁, ha₁⟩ := ht1
    obtain ⟨a₀, ha₀⟩ := ht0
    refine ⟨a₁ - a₀ - ∑ j ∈ (Finset.Icc 1 (3 * n)).attach, b_j j.1 j.2, ?_⟩
    have hrange : Finset.range (3 * n + 1) = insert 0 (Finset.Icc 1 (3 * n)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), zero_add, Nat.choose_zero_right, Nat.cast_one,
      one_mul, sub_div, add_div, Finset.sum_div, ← Finset.sum_attach (Finset.Icc 1 (3 * n))]
    push_cast
    rw [ha₁, ha₀, Finset.sum_congr rfl fun j _ ↦ hb_j j.1 j.2, mul_sub, mul_add, Finset.mul_sum]
    ring
  choose m_k hm_k using fun k (hk : k ∈ Finset.Icc 1 (4 * n - 1)) ↦ hterm k hk
  choose c_k hc_k using exists_int_mul_I_sub_sixteen_four_I_pow
  refine ⟨∑ k ∈ (Finset.Icc 1 (4 * n - 1)).attach, m_k k.1 k.2 * c_k k.1, ?_⟩
  rw [heval, segmentIntegral_finset_sum _ _ hint, mul_assoc (17 * (reducedLcm n : ℂ)),
    Finset.mul_sum, ← Finset.sum_attach (Finset.Icc 1 (4 * n - 1))]
  have h34_ne : (34 : ℂ) ^ (4 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [show -4 * (n : ℤ) = -((4 * n : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
    inv_mul_eq_iff_eq_mul₀ h34_ne]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk' := Finset.mem_Icc.mp k.2
  have hk_c_ne : (k.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_c : ((m_k k.1 k.2 : ℤ) : ℂ) =
      17 * (reducedLcm n : ℂ) * (34 : ℂ) ^ (4 * n) *
        (((coeffA n (-(k.1 : ℤ)) : ℂ) -
          ∑ j ∈ Finset.range (3 * n + 1),
            (((j + k.1 - 1).choose j : ℕ) : ℂ) * (coeffA n (j : ℤ) : ℂ) /
              (34 : ℂ) ^ (j + k.1)) / (k.1 : ℂ)) := by exact_mod_cast hm_k k.1 k.2
  rw [segmentIntegral_const_mul,
    show Complex.I *
        (((coeffA n (-(k.1 : ℤ)) : ℂ) -
            ∑ j ∈ Finset.range (3 * n + 1),
              (((j + k.1 - 1).choose j : ℕ) : ℂ) * (coeffA n (j : ℤ) : ℂ) /
                (34 : ℂ) ^ (j + k.1)) *
          segmentIntegral (fun z ↦ (z + 17) ^ (k.1 - 1))
            (-1 - 4 * Complex.I) (-1 + 4 * Complex.I)) =
      ((coeffA n (-(k.1 : ℤ)) : ℂ) -
          ∑ j ∈ Finset.range (3 * n + 1),
            (((j + k.1 - 1).choose j : ℕ) : ℂ) * (coeffA n (j : ℤ) : ℂ) /
              (34 : ℂ) ^ (j + k.1)) *
        (Complex.I *
          segmentIntegral (fun z ↦ (z + 17) ^ (k.1 - 1))
            (-1 - 4 * Complex.I) (-1 + 4 * Complex.I)) by ring,
    segmentIntegral_add_seventeen_pow, Nat.sub_add_cancel hk'.1, Nat.cast_sub hk'.1, Nat.cast_one,
    sub_add_cancel, ← hc_k k.1, hm_c]
  field_simp [hk_c_ne]

/-- **Lemma 5** (`main.tex`, lines 319--339): for every $n \in \mathbb{N}$,
$2^{-3n} L_n \cdot i \int_{-1-4i}^{-1+4i} P_n(z)\,dz \in \mathbb{Z}$. -/
theorem exists_int_two_zpow_mul_reducedLcm_mul_quotPoly_integral (n : ℕ) :
    ∃ m : ℤ, (m : ℂ) = (2 : ℂ) ^ (-3 * (n : ℤ)) * (reducedLcm n : ℂ) * Complex.I *
      segmentIntegral (fun z ↦ Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n))
        (-1 - 4 * Complex.I) (-1 + 4 * Complex.I) := by
  obtain ⟨Q_rat, hQ_eq⟩ := mul_I_segmentIntegral_quotPoly_eq_rat n
  obtain ⟨γ, hγ⟩ := exists_gaussianInt_lcmFourN_mul_quotPoly_integral n
  have hγ_re : ((γ.re : ℤ) : ℚ) = (2 : ℚ) ^ (-3 * (n : ℤ)) * (lcmFourN n : ℚ) * Q_rat := by
    have hre := congrArg Complex.re hγ
    rw [mul_assoc ((2 : ℂ) ^ (-3 * (n : ℤ)) * (lcmFourN n : ℂ)), hQ_eq,
      GaussianInt.toComplex_def'] at hre
    have hcast : ((2 : ℂ) ^ (-3 * (n : ℤ)) * (lcmFourN n : ℂ) * (Q_rat : ℂ)) =
        (((2 : ℚ) ^ (-3 * (n : ℤ)) * (lcmFourN n : ℚ) * Q_rat : ℚ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ratCast_re] at hre
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, Complex.intCast_im, sub_zero, add_zero] at hre
    exact_mod_cast hre
  obtain ⟨m₂, hm₂⟩ := exists_int_seventeen_mul_reducedLcm_mul_quotPoly_integral n
  have hm₂_rat : (34 : ℚ) ^ (-4 * (n : ℤ)) * (m₂ : ℚ) =
      17 * (reducedLcm n : ℚ) * Q_rat := by
    rw [mul_assoc (17 * (reducedLcm n : ℂ)), hQ_eq] at hm₂
    have hcast : ((34 : ℂ) ^ (-4 * (n : ℤ)) * (m₂ : ℂ)) =
        (((34 : ℚ) ^ (-4 * (n : ℤ)) * (m₂ : ℚ) : ℚ) : ℂ) := by push_cast; rfl
    have hcast2 : (17 * (reducedLcm n : ℂ) * (Q_rat : ℂ)) =
        ((17 * (reducedLcm n : ℚ) * Q_rat : ℚ) : ℂ) := by push_cast; rfl
    rw [hcast, hcast2] at hm₂
    have hq := Rat.cast_injective (α := ℂ) hm₂
    exact_mod_cast hq
  have hX_phi : ((phiProd n : ℤ) : ℚ) * ((reducedLcm n : ℚ) * Q_rat) =
      (2 : ℚ) ^ (3 * n) * (γ.re : ℚ) := by
    have hprod : (lcmFourN n : ℚ) = (phiProd n : ℚ) * (reducedLcm n : ℚ) := by
      exact_mod_cast (phiProd_mul_reducedLcm n).symm
    have h2_ne : (2 : ℚ) ^ (3 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpow : (2 : ℚ) ^ (-3 * (n : ℤ)) = ((2 : ℚ) ^ (3 * n))⁻¹ := by
      rw [show -3 * (n : ℤ) = -((3 * n : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    rw [hprod, hpow] at hγ_re
    push_cast; field_simp [h2_ne] at hγ_re ⊢; linarith
  have hX_34 : (((17 * 34 ^ (4 * n) : ℕ) : ℤ) : ℚ) * ((reducedLcm n : ℚ) * Q_rat) = (m₂ : ℚ) := by
    have h34_ne : (34 : ℚ) ^ (4 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpow : (34 : ℚ) ^ (-4 * (n : ℤ)) = ((34 : ℚ) ^ (4 * n))⁻¹ := by
      rw [show -4 * (n : ℤ) = -((4 * n : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    rw [hpow] at hm₂_rat
    push_cast; field_simp [h34_ne] at hm₂_rat ⊢; linarith
  have hcop_phi_34 : IsCoprime ((phiProd n : ℕ) : ℤ) (((17 * 34 ^ (4 * n) : ℕ) : ℤ)) :=
    ((coprime_phiProd_seventeen n).mul_right
      ((coprime_phiProd_thirty_four n).pow_right (4 * n))).isCoprime
  have hX_phi_int : ((phiProd n : ℤ) : ℚ) * ((reducedLcm n : ℚ) * Q_rat) =
      ((((2 ^ (3 * n) : ℕ) : ℤ) * γ.re : ℤ) : ℚ) := by
    push_cast; exact hX_phi
  obtain ⟨x_int, hx_int⟩ := exists_int_of_coprime_mul_eq_int hcop_phi_34 hX_phi_int hX_34
  have hhint : (phiProd n : ℤ) * x_int = ((2 ^ (3 * n) : ℕ) : ℤ) * γ.re := by
    apply Int.cast_injective (α := ℚ)
    push_cast; rw [hx_int]; exact hX_phi
  have hcop_phi_2 : IsCoprime ((phiProd n : ℕ) : ℤ) (((2 ^ (3 * n) : ℕ) : ℤ)) :=
    ((coprime_phiProd_two n).pow_right (3 * n)).isCoprime
  have hdvd2 : (((2 ^ (3 * n) : ℕ) : ℤ)) ∣ x_int :=
    hcop_phi_2.symm.dvd_of_dvd_mul_left ⟨γ.re, hhint⟩
  rcases hdvd2 with ⟨m, rfl⟩
  refine ⟨m, ?_⟩
  rw [mul_assoc ((2 : ℂ) ^ (-3 * (n : ℤ)) * (reducedLcm n : ℂ)), hQ_eq]
  have h2_ne : (2 : ℚ) ^ (3 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow : (2 : ℚ) ^ (-3 * (n : ℤ)) = ((2 : ℚ) ^ (3 * n))⁻¹ := by
    rw [show -3 * (n : ℤ) = -((3 * n : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have hq : (m : ℚ) = (2 : ℚ) ^ (-3 * (n : ℤ)) * ((reducedLcm n : ℚ) * Q_rat) := by
    rw [hpow, ← hx_int]; push_cast; field_simp [h2_ne]
  have hq_c := congrArg (Rat.cast (K := ℂ)) hq
  push_cast at hq_c
  rw [mul_assoc]
  exact hq_c

/-! ### Lemma 6: Higher-pole integral integrality -/

private lemma exists_coprime_two_five_seventeen_factor (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∃ m j₀ : ℕ, j = m * j₀ ∧ m.Coprime (phiProd n) ∧
      IsCoprime (j₀ : ℤ) (2 * 5 * 17 : ℤ) := by
  let a := j.factorization 2
  let b := j.factorization 5
  let c := j.factorization 17
  let m := 2 ^ a * 5 ^ b * 17 ^ c
  have hj0_ne : j ≠ 0 := by omega
  have h2_dvd : 2 ^ a ∣ j := Nat.ordProj_dvd j 2
  have h5_dvd : 5 ^ b ∣ j := Nat.ordProj_dvd j 5
  have h17_dvd : 17 ^ c ∣ j := Nat.ordProj_dvd j 17
  have h25 : (2 ^ a).Coprime (5 ^ b) := (by decide : Nat.Coprime 2 5).pow a b
  have h25_dvd : 2 ^ a * 5 ^ b ∣ j := h25.mul_dvd_of_dvd_of_dvd h2_dvd h5_dvd
  have h2517 : (2 ^ a * 5 ^ b).Coprime (17 ^ c) :=
    ((by decide : Nat.Coprime 2 17).pow a c).mul_left ((by decide : Nat.Coprime 5 17).pow b c)
  have hm_dvd : m ∣ j := h2517.mul_dvd_of_dvd_of_dvd h25_dvd h17_dvd
  refine ⟨m, j / m, (Nat.mul_div_cancel' hm_dvd).symm, ?_, ?_⟩
  · change (2 ^ a * 5 ^ b * 17 ^ c).Coprime (phiProd n)
    exact ((((coprime_phiProd_two n).pow_right a).mul_right
      ((coprime_phiProd_five n).pow_right b)).mul_right
        ((coprime_phiProd_seventeen n).pow_right c)).symm
  · have hndvd2 : ¬ 2 ∣ j / m := by
      intro hd
      obtain ⟨q, hq⟩ := hd
      refine Nat.pow_succ_factorization_not_dvd hj0_ne Nat.prime_two ⟨5 ^ b * 17 ^ c * q, ?_⟩
      calc j = m * (j / m) := (Nat.mul_div_cancel' hm_dvd).symm
        _ = (2 ^ a * 5 ^ b * 17 ^ c) * (2 * q) := by rw [hq]
        _ = 2 ^ (a + 1) * (5 ^ b * 17 ^ c * q) := by rw [pow_succ]; ring
    have hndvd5 : ¬ 5 ∣ j / m := by
      intro hd
      obtain ⟨q, hq⟩ := hd
      refine Nat.pow_succ_factorization_not_dvd hj0_ne (by decide : Nat.Prime 5)
        ⟨2 ^ a * 17 ^ c * q, ?_⟩
      calc j = m * (j / m) := (Nat.mul_div_cancel' hm_dvd).symm
        _ = (2 ^ a * 5 ^ b * 17 ^ c) * (5 * q) := by rw [hq]
        _ = 5 ^ (b + 1) * (2 ^ a * 17 ^ c * q) := by rw [pow_succ]; ring
    have hndvd17 : ¬ 17 ∣ j / m := by
      intro hd
      obtain ⟨q, hq⟩ := hd
      refine Nat.pow_succ_factorization_not_dvd hj0_ne (by decide : Nat.Prime 17)
        ⟨2 ^ a * 5 ^ b * q, ?_⟩
      calc j = m * (j / m) := (Nat.mul_div_cancel' hm_dvd).symm
        _ = (2 ^ a * 5 ^ b * 17 ^ c) * (17 * q) := by rw [hq]
        _ = 17 ^ (c + 1) * (2 ^ a * 5 ^ b * q) := by rw [pow_succ]; ring
    have hc2 : (j / m).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd2).symm
    have hc5 : (j / m).Coprime 5 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hndvd5).symm
    have hc17 : (j / m).Coprime 17 :=
      ((by decide : Nat.Prime 17).coprime_iff_not_dvd.mpr hndvd17).symm
    exact_mod_cast ((hc2.mul_right hc5).mul_right hc17).isCoprime

/-- **Lemma 6** (`main.tex`, lines 343--350): for every $n \in \mathbb{N}$,
$2^{-3n+1} 5^n 17^2 L_n \cdot i \int_{-1-4i}^{-1+4i}
\sum_{j=1}^{3n} A_j(n)\bigl((17+z)^{-j-1} + (17-z)^{-j-1}\bigr)\,dz \in \mathbb{Z}$. -/
theorem exists_int_scaled_reducedLcm_mul_higher_poles_integral (n : ℕ) :
    ∃ m : ℤ, (m : ℂ) =
      (2 : ℂ) ^ (-3 * (n : ℤ) + 1) * (5 : ℂ) ^ n * 17 ^ 2 * (reducedLcm n : ℂ) * Complex.I *
        segmentIntegral
          (fun z ↦ ∑ j ∈ Finset.Icc 1 (3 * n),
            (coeffA n (j : ℤ) : ℂ) * (1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1)))
          (-1 - 4 * Complex.I) (-1 + 4 * Complex.I) := by
  let a : ℂ := -1 - 4 * Complex.I
  let b : ℂ := -1 + 4 * Complex.I
  have hterm : ∀ j ∈ Finset.Icc 1 (3 * n),
      ∃ m_j : ℤ, (m_j : ℂ) =
        (2 : ℂ) ^ (-3 * (n : ℤ) + 1) * (5 : ℂ) ^ n * 17 ^ 2 * (reducedLcm n : ℂ) *
          (coeffA n (j : ℤ) : ℂ) *
          (Complex.I * segmentIntegral
            (fun z ↦ 1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1)) a b) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    let S₁ : ℤ := ∑ k ∈ Finset.range (j + 1),
      if k % 2 = 1 then 2 * (-1 : ℤ) ^ (k / 2) * (j.choose k : ℤ) * 4 ^ (j - k) else 0
    let S₂ : ℤ := ∑ k ∈ Finset.range (j + 1),
      if k % 2 = 1 then 2 * (-1 : ℤ) ^ (k / 2) * (j.choose k : ℤ) * 9 ^ (j - k) * 2 ^ k else 0
    have hpole : Complex.I * segmentIntegral
        (fun z ↦ 1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1)) a b =
        ((-(1 / (j : ℚ) * ((S₁ : ℚ) / 68 ^ j + (S₂ : ℚ) / 170 ^ j)) : ℚ) : ℂ) := by
      have h1 := mul_I_segmentIntegral_higher_poles_rat hj.1
      have ha_eq : a = -1 - 4 * Complex.I := rfl
      have hb_eq : b = -1 + 4 * Complex.I := rfl
      rw [ha_eq, hb_eq, h1]
      dsimp [S₁, S₂]; push_cast; rfl
    let T : ℚ := (2 : ℚ) ^ (-3 * (n : ℤ) + 1) * (5 : ℚ) ^ n * 17 ^ 2 * (reducedLcm n : ℚ) *
      coeffA n (j : ℤ) * (-(1 / (j : ℚ) * ((S₁ : ℚ) / 68 ^ j + (S₂ : ℚ) / 170 ^ j)))
    obtain ⟨m_fac, j₀, hj_eq, hm_cop_phi, hj₀_cop⟩ :=
      exists_coprime_two_five_seventeen_factor n hj.1
    have hm_dvd_lcm : m_fac ∣ phiProd n * reducedLcm n := by
      rw [phiProd_mul_reducedLcm]
      exact dvd_trans ⟨j₀, hj_eq⟩
        (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩))
    rcases hm_cop_phi.dvd_of_dvd_mul_left hm_dvd_lcm with ⟨L', hL'⟩
    obtain ⟨M_j, hM_j⟩ := exists_int_coeffA_scaled n hj.2
    have hj_ne : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h68_ne : (68 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
    have h170_ne : (170 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
    have h68_eq : (68 : ℚ) ^ j = (2 : ℚ) ^ (2 * j) * (17 : ℚ) ^ j := by
      rw [show (68 : ℚ) = 2 ^ 2 * 17 by norm_num, mul_pow, ← pow_mul]
    have h170_eq : (170 : ℚ) ^ j = (2 : ℚ) ^ j * (5 : ℚ) ^ j * (17 : ℚ) ^ j := by
      rw [show (170 : ℚ) = 2 * 5 * 17 by norm_num, mul_pow, mul_pow]
    have h_j₀_T : ((j₀ : ℤ) : ℚ) * T =
        ((-(17 * (L' : ℤ) * M_j * ((5 ^ j : ℕ) * S₁ + (2 ^ j : ℕ) * S₂)) : ℤ) : ℚ) := by
      have hA_eq : coeffA n (j : ℤ) =
          (2 : ℚ) ^ (3 * (n : ℤ) + 2 * (j : ℤ) - 1) * (5 : ℚ) ^ (-(n : ℤ) + (j : ℤ)) *
            (17 : ℚ) ^ (-1 + (j : ℤ)) * (M_j : ℚ) := by
        have hden_ne : (2 : ℚ) ^ (3 * (n : ℤ) + 2 * (j : ℤ) - 1) *
            (5 : ℚ) ^ (-(n : ℤ) + (j : ℤ)) * (17 : ℚ) ^ (-1 + (j : ℤ)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num)))
            (zpow_ne_zero _ (by norm_num))
        rw [hM_j, ← mul_assoc, mul_inv_cancel₀ hden_ne, one_mul]
      have hj_cast : (j : ℚ) = (m_fac : ℚ) * (j₀ : ℚ) := by exact_mod_cast hj_eq
      have hL_cast : (reducedLcm n : ℚ) = (m_fac : ℚ) * (L' : ℚ) := by exact_mod_cast hL'
      have hm_ne : (m_fac : ℚ) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hj_cast; exact hj_ne hj_cast
      have h2_id : (2 : ℚ) ^ (-3 * (n : ℤ) + 1) * (2 : ℚ) ^ (3 * (n : ℤ) + 2 * (j : ℤ) - 1) =
          (2 : ℚ) ^ (2 * j) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
          show (-3 * (n : ℤ) + 1) + (3 * (n : ℤ) + 2 * (j : ℤ) - 1) = ((2 * j : ℕ) : ℤ) by omega,
          zpow_natCast]
      have h5_id : (5 : ℚ) ^ n * (5 : ℚ) ^ (-(n : ℤ) + (j : ℤ)) = (5 : ℚ) ^ j := by
        rw [← zpow_natCast (5 : ℚ) n, ← zpow_add₀ (by norm_num : (5 : ℚ) ≠ 0),
          show (n : ℤ) + (-(n : ℤ) + (j : ℤ)) = (j : ℤ) by omega, zpow_natCast]
      have h17_id : (17 : ℚ) ^ 2 * (17 : ℚ) ^ (-1 + (j : ℤ)) = 17 * (17 : ℚ) ^ j := by
        rw [← zpow_natCast (17 : ℚ) 2, ← zpow_add₀ (by norm_num : (17 : ℚ) ≠ 0),
          show ((2 : ℕ) : ℤ) + (-1 + (j : ℤ)) = (j : ℤ) + 1 by omega, zpow_add₀ (by norm_num),
          zpow_natCast, zpow_one]; ring
      dsimp [T]
      rw [hA_eq, hj_cast, hL_cast]
      have hpref : (2 : ℚ) ^ (-3 * (n : ℤ) + 1) * (5 : ℚ) ^ n * 17 ^ 2 *
          ((m_fac : ℚ) * (L' : ℚ)) *
          ((2 : ℚ) ^ (3 * (n : ℤ) + 2 * (j : ℤ) - 1) * (5 : ℚ) ^ (-(n : ℤ) + (j : ℤ)) *
            (17 : ℚ) ^ (-1 + (j : ℤ)) * (M_j : ℚ)) =
          (m_fac : ℚ) * (L' : ℚ) * (M_j : ℚ) *
            ((2 : ℚ) ^ (-3 * (n : ℤ) + 1) * (2 : ℚ) ^ (3 * (n : ℤ) + 2 * (j : ℤ) - 1)) *
            ((5 : ℚ) ^ n * (5 : ℚ) ^ (-(n : ℤ) + (j : ℤ))) *
            ((17 : ℚ) ^ 2 * (17 : ℚ) ^ (-1 + (j : ℤ))) := by ring
      rw [hpref, h2_id, h5_id, h17_id, h68_eq, h170_eq]
      have h2j_ne : (2 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
      have h22j_ne : (2 : ℚ) ^ (2 * j) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h5j_ne : (5 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
      have h17j_ne : (17 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
      have hj₀_ne : (j₀ : ℚ) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hj_cast; exact hj_ne hj_cast
      push_cast
      field_simp [hm_ne, hj₀_ne, h2j_ne, h22j_ne, h5j_ne, h17j_ne]
      ring
    obtain ⟨C_j, hC_j⟩ := exists_int_seventeen_mul_reducedLcm_coeffA_div n
      (j := (j : ℤ)) (by omega) (by omega) (by omega)
    let B_pow : ℕ := 2 ^ (3 * n + j - 1) * 5 ^ j * 17 ^ (j + 1)
    have h_B_T : ((B_pow : ℕ) : ℤ) * (T : ℚ) =
        ((-(C_j * ((5 ^ (n + j) * 17 ^ (j + 2) : ℕ) * S₁ +
          (2 ^ j * 5 ^ n * 17 ^ (j + 2) : ℕ) * S₂)) : ℤ) : ℚ) := by
      have hC_eq : 17 * (reducedLcm n : ℚ) * (coeffA n (j : ℤ) / (j : ℚ)) =
          (34 : ℚ) ^ j * (C_j : ℚ) := by
        have h34_ne : (34 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
        rw [hC_j, zpow_neg, zpow_natCast]; push_cast; field_simp [h34_ne]
      have h34_eq : (34 : ℚ) ^ j = (2 : ℚ) ^ j * (17 : ℚ) ^ j := by
        rw [show (34 : ℚ) = 2 * 17 by norm_num, mul_pow]
      have h2_id : (2 : ℚ) ^ (3 * n + j - 1) * (2 : ℚ) ^ (-3 * (n : ℤ) + 1) * (2 : ℚ) ^ j =
          (2 : ℚ) ^ (2 * j) := by
        rw [← zpow_natCast (2 : ℚ) (3 * n + j - 1), ← zpow_natCast (2 : ℚ) j,
          ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
          show ((3 * n + j - 1 : ℕ) : ℤ) + (-3 * (n : ℤ) + 1) + (j : ℤ) =
            ((2 * j : ℕ) : ℤ) by omega, zpow_natCast]
      have h17_id : (17 : ℚ) ^ (j + 1) * 17 * (17 : ℚ) ^ j = 17 ^ 2 * (17 : ℚ) ^ (2 * j) := by
        calc (17 : ℚ) ^ (j + 1) * 17 * (17 : ℚ) ^ j
            = 17 ^ 2 * ((17 : ℚ) ^ j * (17 : ℚ) ^ j) := by rw [pow_succ]; ring
          _ = 17 ^ 2 * (17 : ℚ) ^ (2 * j) := by rw [← pow_add, show j + j = 2 * j by omega]
      dsimp [T, B_pow]; push_cast
      have hrearr : (2 : ℚ) ^ (3 * n + j - 1) * (5 : ℚ) ^ j * (17 : ℚ) ^ (j + 1) *
          ((2 : ℚ) ^ (-3 * (n : ℤ) + 1) * (5 : ℚ) ^ n * 17 ^ 2 * (reducedLcm n : ℚ) *
            coeffA n (j : ℤ) * (-(1 / (j : ℚ) * ((S₁ : ℚ) / 68 ^ j + (S₂ : ℚ) / 170 ^ j)))) =
          -(17 * (reducedLcm n : ℚ) * (coeffA n (j : ℤ) / (j : ℚ))) *
            (2 : ℚ) ^ (3 * n + j - 1) * (2 : ℚ) ^ (-3 * (n : ℤ) + 1) *
            (5 : ℚ) ^ (n + j) * (17 : ℚ) ^ (j + 1) * 17 *
            ((S₁ : ℚ) / 68 ^ j + (S₂ : ℚ) / 170 ^ j) := by
        rw [pow_add (5 : ℚ) n j]; ring
      rw [hrearr, hC_eq, h34_eq]
      have hrearr2 : -((2 : ℚ) ^ j * (17 : ℚ) ^ j * (C_j : ℚ)) *
          (2 : ℚ) ^ (3 * n + j - 1) * (2 : ℚ) ^ (-3 * (n : ℤ) + 1) *
          (5 : ℚ) ^ (n + j) * (17 : ℚ) ^ (j + 1) * 17 *
          ((S₁ : ℚ) / 68 ^ j + (S₂ : ℚ) / 170 ^ j) =
          -(C_j : ℚ) *
            ((2 : ℚ) ^ (3 * n + j - 1) * (2 : ℚ) ^ (-3 * (n : ℤ) + 1) * (2 : ℚ) ^ j) *
            ((17 : ℚ) ^ (j + 1) * 17 * (17 : ℚ) ^ j) *
            (5 : ℚ) ^ n * (5 : ℚ) ^ j * ((S₁ : ℚ) / 68 ^ j + (S₂ : ℚ) / 170 ^ j) := by
        rw [pow_add (5 : ℚ) n j]; ring
      rw [hrearr2, h2_id, h17_id, h68_eq, h170_eq]
      have h2j_ne : (2 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
      have h5j_ne : (5 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
      have h17j_ne : (17 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
      have hpow17 : (17 : ℚ) ^ (2 * j) = (17 : ℚ) ^ j * (17 : ℚ) ^ j := by
        rw [← pow_add, show j + j = 2 * j by omega]
      have hpow2 : (2 : ℚ) ^ (2 * j) = (2 : ℚ) ^ j * (2 : ℚ) ^ j := by
        rw [← pow_add, show j + j = 2 * j by omega]
      have hpow17_2 : (17 : ℚ) ^ (j + 2) = 17 ^ 2 * (17 : ℚ) ^ j := by
        rw [pow_add]; ring
      rw [hpow17, hpow2, pow_add (5 : ℚ) n j, hpow17_2]
      field_simp [h2j_ne, h5j_ne, h17j_ne]
    have hcop_j₀_B : IsCoprime (j₀ : ℤ) ((B_pow : ℕ) : ℤ) := by
      have h1 : IsCoprime (j₀ : ℤ) (2 : ℤ) :=
        hj₀_cop.of_mul_right_left.of_mul_right_left
      have h2 : IsCoprime (j₀ : ℤ) (5 : ℤ) :=
        hj₀_cop.of_mul_right_left.of_mul_right_right
      have h3 : IsCoprime (j₀ : ℤ) (17 : ℤ) :=
        hj₀_cop.of_mul_right_right
      dsimp [B_pow]
      exact ((h1.pow_right : IsCoprime (j₀ : ℤ) ((2 : ℤ) ^ (3 * n + j - 1))).mul_right
        (h2.pow_right : IsCoprime (j₀ : ℤ) ((5 : ℤ) ^ j))).mul_right
        (h3.pow_right : IsCoprime (j₀ : ℤ) ((17 : ℤ) ^ (j + 1)))
    obtain ⟨m_j, hm_j⟩ := exists_int_of_coprime_mul_eq_int hcop_j₀_B h_j₀_T h_B_T
    refine ⟨m_j, ?_⟩
    rw [hpole]
    have hcast : ((T : ℚ) : ℂ) =
        (2 : ℂ) ^ (-3 * (n : ℤ) + 1) * (5 : ℂ) ^ n * 17 ^ 2 * (reducedLcm n : ℂ) *
          (coeffA n (j : ℤ) : ℂ) *
          ((-(1 / (j : ℚ) * ((S₁ : ℚ) / 68 ^ j + (S₂ : ℚ) / 170 ^ j)) : ℚ) : ℂ) := by
      dsimp [T]; push_cast; rfl
    rw [← hcast, ← hm_j]; push_cast; rfl
  choose m_j hm_j using fun j (hj : j ∈ Finset.Icc 1 (3 * n)) ↦ hterm j hj
  refine ⟨∑ j ∈ (Finset.Icc 1 (3 * n)).attach, m_j j.1 j.2, ?_⟩
  rw [segmentIntegral_finset_sum _ _ (fun j _ ↦ higherPoleTerm_intervalIntegrable n j),
    mul_assoc ((2 : ℂ) ^ (-3 * (n : ℤ) + 1) * (5 : ℂ) ^ n * 17 ^ 2 * (reducedLcm n : ℂ)),
    Finset.mul_sum, ← Finset.sum_attach (Finset.Icc 1 (3 * n)), Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [segmentIntegral_const_mul, hm_j j.1 j.2]; ring

/-! ### Proposition 1: Integer linear forms $2^{-3n+1} 5^n 17^2 L_n (-i I_n)$ -/

/-- The rational scaling factor $2^{-3n+1} 5^n 17^2 L_n$ clearing the denominators of
$I'_n = -i I_n = a_n + b_n \arctan(1/2)$. -/
@[expose]
noncomputable def linearFormScale (n : ℕ) : ℚ :=
  (2 : ℚ) ^ (-3 * (n : ℤ) + 1) * (5 : ℚ) ^ n * 17 ^ 2 * (reducedLcm n : ℚ)

theorem linearFormScale_def (n : ℕ) :
    linearFormScale n =
      (2 : ℚ) ^ (-3 * (n : ℤ) + 1) * (5 : ℚ) ^ n * 17 ^ 2 * (reducedLcm n : ℚ) := rfl

theorem linearFormScale_pos (n : ℕ) : 0 < linearFormScale n := by
  rw [linearFormScale_def]
  have h1 : (0 : ℚ) < (2 : ℚ) ^ (-3 * (n : ℤ) + 1) := zpow_pos (by norm_num) _
  have h2 : (0 : ℚ) < (5 : ℚ) ^ n := pow_pos (by norm_num) _
  have h3 : (0 : ℚ) < (reducedLcm n : ℚ) := Nat.cast_pos.mpr (reducedLcm_pos n)
  positivity

/-- Integrality of the scaled rational part $a'_n = 2^{-3n+1} 5^n 17^2 L_n a_n \in \mathbb{Z}$. -/
theorem exists_int_linearFormScale_mul_ratPartA (n : ℕ) :
    ∃ a' : ℤ, (a' : ℚ) = linearFormScale n * ratPartA n := by
  obtain ⟨m_poly, hm_poly⟩ := exists_int_two_zpow_mul_reducedLcm_mul_quotPoly_integral n
  obtain ⟨m_hi, hm_hi⟩ := exists_int_scaled_reducedLcm_mul_higher_poles_integral n
  let a : ℂ := -1 - 4 * Complex.I
  let b : ℂ := -1 + 4 * Complex.I
  have hcongr : testIntegral n =
      segmentIntegral (fun z ↦ Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n)) a b +
      (segmentIntegral (fun z ↦ (coeffA n 0 : ℂ) * (1 / (17 + z) + 1 / (17 - z))) a b +
        segmentIntegral
          (fun z ↦ ∑ j ∈ Finset.Icc 1 (3 * n),
            (coeffA n (j : ℤ) : ℂ) * (1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1))) a b) :=
    testIntegral_eq_quotPoly_add_poles n
  have hrat_c : ((ratPartA n : ℚ) : ℂ) =
      -(Complex.I * segmentIntegral
        (fun z ↦ Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n)) a b) +
      -(Complex.I * segmentIntegral
        (fun z ↦ ∑ j ∈ Finset.Icc 1 (3 * n),
          (coeffA n (j : ℤ) : ℂ) * (1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1))) a b) := by
    have h1 := neg_I_mul_testIntegral_eq_realTestIntegral n
    rw [realTestIntegral_eq_ratPartA_add_arctanCoeffB, hcongr] at h1
    have hj0 : -Complex.I *
        segmentIntegral (fun z ↦ (coeffA n 0 : ℂ) * (1 / (17 + z) + 1 / (17 - z))) a b =
        ((arctanCoeffB n : ℝ) * Real.arctan (1 / 2) : ℂ) := by
      rw [segmentIntegral_const_mul, segmentIntegral_simple_poles, arctanCoeffB_def]
      push_cast
      calc -Complex.I * ((coeffA n 0 : ℂ) * (2 * Complex.I * (Real.arctan (1 / 2) : ℂ)))
          = -2 * Complex.I ^ 2 * (coeffA n 0 : ℂ) * (Real.arctan (1 / 2) : ℂ) := by ring
        _ = 2 * (coeffA n 0 : ℂ) * (Real.arctan (1 / 2) : ℂ) := by rw [Complex.I_sq]; ring
    push_cast at h1 ⊢
    linear_combination -h1 + hj0
  refine ⟨-((2 * (5 ^ n : ℕ) * 17 ^ 2 : ℕ) : ℤ) * m_poly - m_hi, ?_⟩
  apply Rat.cast_injective (α := ℂ)
  push_cast
  rw [linearFormScale_def, hrat_c]
  push_cast
  have h2_split : (2 : ℂ) ^ (-3 * (n : ℤ) + 1) = 2 * (2 : ℂ) ^ (-3 * (n : ℤ)) := by
    rw [zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_one]; ring
  have hm_poly' : (2 * (5 : ℂ) ^ n * 289) * (m_poly : ℂ) =
      (2 : ℂ) * (5 : ℂ) ^ n * 17 ^ 2 *
        ((2 : ℂ) ^ (-3 * (n : ℤ)) * (reducedLcm n : ℂ) * Complex.I *
          segmentIntegral (fun z ↦ Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n)) a b) := by
    rw [hm_poly]; ring
  calc -(2 * (5 : ℂ) ^ n * 289) * (m_poly : ℂ) - (m_hi : ℂ)
      = -((2 : ℂ) * (5 : ℂ) ^ n * 17 ^ 2 *
          ((2 : ℂ) ^ (-3 * (n : ℤ)) * (reducedLcm n : ℂ) * Complex.I *
            segmentIntegral (fun z ↦ Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n)) a b)) -
          ((2 : ℂ) ^ (-3 * (n : ℤ) + 1) * (5 : ℂ) ^ n * 17 ^ 2 * (reducedLcm n : ℂ) * Complex.I *
            segmentIntegral
              (fun z ↦ ∑ j ∈ Finset.Icc 1 (3 * n),
                (coeffA n (j : ℤ) : ℂ) *
                  (1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1))) a b) := by
          rw [neg_mul, hm_poly', hm_hi]
    _ = ((2 : ℂ) ^ (-3 * (n : ℤ) + 1) * (5 : ℂ) ^ n * 17 ^ 2 * (reducedLcm n : ℂ)) *
          (-(Complex.I * segmentIntegral
              (fun z ↦ Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n)) a b) +
            -(Complex.I * segmentIntegral
              (fun z ↦ ∑ j ∈ Finset.Icc 1 (3 * n),
                (coeffA n (j : ℤ) : ℂ) *
                  (1 / (17 + z) ^ (j + 1) + 1 / (17 - z) ^ (j + 1))) a b)) := by
          rw [h2_split]; ring

/-- Integrality of the scaled $\arctan(1/2)$ coefficient
$b'_n = 2^{-3n+1} 5^n 17^2 L_n b_n \in \mathbb{Z}$. -/
theorem exists_int_linearFormScale_mul_arctanCoeffB (n : ℕ) :
    ∃ b' : ℤ, (b' : ℚ) = linearFormScale n * arctanCoeffB n := by
  obtain ⟨m₀, hm₀⟩ := exists_int_scaled_reducedLcm_coeffA_zero n
  refine ⟨2 * m₀, ?_⟩
  rw [linearFormScale_def, arctanCoeffB_def]; push_cast; rw [hm₀]; ring

/-- Integer constant term $a'_n \in \mathbb{Z}$ in
$2^{-3n+1} 5^n 17^2 L_n (-i I_n) = a'_n + b'_n \arctan(1/2)$. -/
noncomputable def scaledApproxConstA (n : ℕ) : ℤ :=
  (exists_int_linearFormScale_mul_ratPartA n).choose

theorem scaledApproxConstA_spec (n : ℕ) :
    (scaledApproxConstA n : ℚ) = linearFormScale n * ratPartA n :=
  (exists_int_linearFormScale_mul_ratPartA n).choose_spec

/-- Integer coefficient $b'_n \in \mathbb{Z}$ multiplying $\arctan(1/2)$ in
$2^{-3n+1} 5^n 17^2 L_n (-i I_n) = a'_n + b'_n \arctan(1/2)$. -/
noncomputable def scaledApproxCoeffB (n : ℕ) : ℤ :=
  (exists_int_linearFormScale_mul_arctanCoeffB n).choose

theorem scaledApproxCoeffB_spec (n : ℕ) :
    (scaledApproxCoeffB n : ℚ) = linearFormScale n * arctanCoeffB n :=
  (exists_int_linearFormScale_mul_arctanCoeffB n).choose_spec

/-- Explicit linear-form identity for `scaledApproxConstA` and `scaledApproxCoeffB`. -/
theorem linearFormScale_mul_realTestIntegral_eq (n : ℕ) :
    (linearFormScale n : ℝ) * realTestIntegral n =
      (scaledApproxConstA n : ℝ) + (scaledApproxCoeffB n : ℝ) * Real.arctan (1 / 2) := by
  have ha : (scaledApproxConstA n : ℝ) = (linearFormScale n : ℝ) * (ratPartA n : ℝ) := by
    exact_mod_cast scaledApproxConstA_spec n
  have hb : (scaledApproxCoeffB n : ℝ) = (linearFormScale n : ℝ) * (arctanCoeffB n : ℝ) := by
    exact_mod_cast scaledApproxCoeffB_spec n
  rw [ha, hb, realTestIntegral_eq_ratPartA_add_arctanCoeffB n]
  ring

/-- **Proposition 1** (`main.tex`, lines 363--364): for every $n \in \mathbb{N}$,
$2^{-3n+1} 5^n 17^2 L_n \times (-i I_n) \in \mathbb{Z} + \mathbb{Z}\arctan(1/2)$. -/
theorem exists_int_linear_form_realTestIntegral (n : ℕ) :
    ∃ a' b' : ℤ,
      ((2 : ℝ) ^ (-3 * (n : ℤ) + 1) * (5 : ℝ) ^ n * 17 ^ 2 * (reducedLcm n : ℝ)) *
        realTestIntegral n = (a' : ℝ) + (b' : ℝ) * Real.arctan (1 / 2) := by
  refine ⟨scaledApproxConstA n, scaledApproxCoeffB n, ?_⟩
  have hscale : ((linearFormScale n : ℚ) : ℝ) =
      (2 : ℝ) ^ (-3 * (n : ℤ) + 1) * (5 : ℝ) ^ n * 17 ^ 2 * (reducedLcm n : ℝ) := by
    rw [linearFormScale_def]; push_cast; rfl
  rw [← hscale]
  exact linearFormScale_mul_realTestIntegral_eq n

end Papers.arxiv_2608_19782
