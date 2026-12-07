module

/- Source paper attribution (adapted work):
   Adapted from: Yufei Bai, "The irrationality measure of arctan(1/2) is at most 8.585166",
   arXiv:2608.19782 (v1), https://arxiv.org/abs/2608.19782v1. Copyright (c) 2026 Yufei Bai,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2608_19782.PartialFractions
public import Papers.arxiv_2608_19782.PrimeFactorSet

import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# Prime-Factor Divisibility of Laurent Coefficients and Reduced-LCM Integrality

This module formalizes the quadratic-binomial representation of the Laurent coefficients $A_j(n)$,
their $p$-adic divisibility for primes $p \in \mathcal{P}_n$ dividing $j$, and the resulting
reduced-LCM integrality bounds from lines 178--266 (and line 352) of Yufei Bai, *The irrationality
measure of $\arctan(1/2)$ is at most $8.585166$* (`arXiv:2608.19782v1`).

## Main declarations

- `Papers.arxiv_2608_19782.binomSumZ`, `Papers.arxiv_2608_19782.binomProdTHat`,
  `Papers.arxiv_2608_19782.coeffA_eq_sum_binomProdTHat`: the hypergeometric-type integer sum
  $Z(n, m, j)$, the weighted binomial product $\hat{T}(n, n_1, n_2, j)$, and the quadratic
  expansion of $A_j(n)$ over $\mathbb{C}$.
- `Papers.arxiv_2608_19782.dvd_binomProdTHat_of_mem_primeSet`,
  `Papers.arxiv_2608_19782.coprime_den_coeffA_of_mem_primeSet`,
  `Papers.arxiv_2608_19782.dvd_num_coeffA_of_mem_primeSet`: divisibility $p \mid \hat{T}$,
  $p$-adic integrality, and numerator divisibility $A_j(n) \equiv 0 \pmod{p}$ for
  $p \in \mathcal{P}_n$ dividing $j \in \{-4n + 1, \dots, 3n\}$, together with concrete $n = 12$
  benchmark divisibility
  (`Papers.arxiv_2608_19782.dvd_num_coeffA_twelve_nineteen_and_twenty_three`).
- `Papers.arxiv_2608_19782.exists_int_seventeen_zpow_coeffA_div_prime`,
  `Papers.arxiv_2608_19782.exists_int_seventeen_mul_reducedLcm_coeffA_div`: prime-cancelled
  $34$-adic integrality $34^{-j} \cdot 17 A_j(n) / p \in \mathbb{Z}$ and reduced-LCM integrality
  $17 L_n \cdot 34^{-j} A_j(n) / j \in \mathbb{Z}$ for nonzero $j \in \{-4n, \dots, 3n\}$.
- `Papers.arxiv_2608_19782.not_exists_int_inv_phiProd_mul_coeffA_zero_one`,
  `Papers.arxiv_2608_19782.not_exists_int_inv_phiProd_mul_coeffA_zero_zero`,
  `Papers.arxiv_2608_19782.not_exists_int_seventeen_mul_inv_phiProd_coeffA_zero_zero`:
  counterexamples refuting unscaled $\Phi_n^{-1} A_0(n) \in \mathbb{Z}$ at $n = 1, 0$ and showing
  sharpness of $n \ge 1$ for $17 \Phi_n^{-1} A_0(n) \in \mathbb{Z}$.
- `Papers.arxiv_2608_19782.exists_int_seventeen_mul_inv_phiProd_coeffA_zero`,
  `Papers.arxiv_2608_19782.exists_int_scaled_inv_phiProd_coeffA_zero`,
  `Papers.arxiv_2608_19782.exists_int_scaled_reducedLcm_coeffA_zero`: sharp repaired $j = 0$
  integrality theorems with $\Phi_n^{-1}$ and $L_n$.

## Source correspondence

`main.tex` (`arXiv:2608.19782v1`):
- Quadratic binomial expansion (lines 183--196, line 190): `binomSumZ`, `binomProdTHat`,
  `coeffA_eq_sum_binomProdTHat`.
- Lemma 2 (lines 178--235): `dvd_binomProdTHat_of_mem_primeSet`,
  `coprime_den_coeffA_of_mem_primeSet`, `dvd_num_coeffA_of_mem_primeSet`.
- Lemma 3 arithmetic part and $(\star\star\star)$ (Eq. (21), lines 241--266) and simple
  pole scaling (line 352): `exists_int_seventeen_zpow_coeffA_div_prime`,
  `exists_int_seventeen_mul_reducedLcm_coeffA_div`,
  `not_exists_int_inv_phiProd_mul_coeffA_zero_one`,
  `not_exists_int_inv_phiProd_mul_coeffA_zero_zero`,
  `exists_int_seventeen_mul_inv_phiProd_coeffA_zero`,
  `exists_int_scaled_inv_phiProd_coeffA_zero`,
  `exists_int_scaled_reducedLcm_coeffA_zero`.

## Formalization Notes

1. **Unscaled $j = 0$ claim $\Phi_n^{-1} \times A_0 \in \mathbb{Z}$ (`main.tex`, lines 248, 265)**:
   The source states $\Phi_n^{-1} \times A_0 \in \mathbb{Z}$ after deducing $p \mid A_0$
   ($p$-adically) for every $p \in \mathcal{P}_n$. However, $A_0(n) \in \mathbb{Q}$ can carry prime
   factors of $34$ in its reduced denominator: at $n = 1$, $\Phi_1 = 1$ and
   $A_0(1) = -293248 / 17 \notin \mathbb{Z}$
   (`not_exists_int_inv_phiProd_mul_coeffA_zero_one`), while at $n = 0$, $\Phi_0 = 1$ and
   $A_0(0) = 1 / 34 \notin \mathbb{Z}$ (`not_exists_int_inv_phiProd_mul_coeffA_zero_zero`).
   Because $\gcd(\Phi_n, 34) = 1$, clearing the residual denominator yields the sharp repaired
   integrality statements $17 \Phi_n^{-1} A_0(n) \in \mathbb{Z}$ for all $n \ge 1$
   (`exists_int_seventeen_mul_inv_phiProd_coeffA_zero`) and
   $2^{-3n+1} 5^n 17 \Phi_n^{-1} A_0(n) \in \mathbb{Z}$ for all $n \ge 0$
   (`exists_int_scaled_inv_phiProd_coeffA_zero`), leaving the downstream simple-pole integrality
   $2^{-3n+1} 5^n 17^2 L_n A_0(n) \in \mathbb{Z}$ on line 352
   (`exists_int_scaled_reducedLcm_coeffA_zero`) unaffected.
2. **Formalization note on negative exponents in Lemma 2 (`main.tex`, lines 210--214)**:
   In the source's hypergeometric rewrite, the factorial-ratio expression displays
   $(4n - 2n_1 - 2n_2 - j)!$, where $4n - 2(n_1 + n_2) - j$ can be negative for admissible indices
   (for instance $n = 12, p = 19, n_1 = 1, n_2 = 24, j = 0$, giving $-2$). Here
   `dvd_binomProdTHat_of_mem_primeSet` establishes the generating-function identity directly in
   $\mathbb{Z}\llbracket X \rrbracket$ via `PowerSeries.binomialSeries` for all integer values of
   $4n - 2(n_1 + n_2) - j$.
-/

public section

namespace Papers.arxiv_2608_19782

open Complex Polynomial

/-! ### Hypergeometric binomial sum $Z(n, m, j)$, $\hat{T}$, and quadratic expansion -/

/-- The terminating hypergeometric-type integer binomial sum
$Z(n, m, j) = \sum_{n_0 = 0}^{3n - j} (-2)^{n_0} \binom{2n + 2m}{n_0} \binom{6n - j - n_0}{3n}$
for $j \le 3n$, and $0$ for $j > 3n$. -/
@[expose]
def binomSumZ (n m : ℕ) (j : ℤ) : ℤ :=
  if 3 * (n : ℤ) < j then 0
  else ∑ n₀ ∈ Finset.range ((3 * (n : ℤ) - j).toNat + 1),
    (-2 : ℤ) ^ n₀ * ((2 * n + 2 * m).choose n₀ : ℤ) *
      ((3 * n + ((3 * (n : ℤ) - j).toNat - n₀)).choose (3 * n) : ℤ)

/-- Definitional formula for `binomSumZ`. -/
theorem binomSumZ_def (n m : ℕ) (j : ℤ) :
    binomSumZ n m j =
      if 3 * (n : ℤ) < j then 0
      else ∑ n₀ ∈ Finset.range ((3 * (n : ℤ) - j).toNat + 1),
        (-2 : ℤ) ^ n₀ * ((2 * n + 2 * m).choose n₀ : ℤ) *
          ((3 * n + ((3 * (n : ℤ) - j).toNat - n₀)).choose (3 * n) : ℤ) := rfl

@[simp, grind =]
theorem binomSumZ_of_gt {n m : ℕ} {j : ℤ} (hj : 3 * (n : ℤ) < j) : binomSumZ n m j = 0 := by
  simp [binomSumZ_def, hj]

/-- Summation formula for `binomSumZ n m j` whenever $j \le 3n$. -/
theorem binomSumZ_of_le {n m : ℕ} {j : ℤ} (hj : j ≤ 3 * (n : ℤ)) :
    binomSumZ n m j =
      ∑ n₀ ∈ Finset.range ((3 * (n : ℤ) - j).toNat + 1),
        (-2 : ℤ) ^ n₀ * ((2 * n + 2 * m).choose n₀ : ℤ) *
          ((3 * n + ((3 * (n : ℤ) - j).toNat - n₀)).choose (3 * n) : ℤ) := by
  simp [binomSumZ_def, not_lt.mpr hj]

/-- The weighted integer binomial product
$\hat{T}(n, n_1, n_2, j) = \binom{2n}{n_1} \binom{2n}{n_2} Z(n, n_1 + n_2, j)$. -/
@[expose]
def binomProdTHat (n n₁ n₂ : ℕ) (j : ℤ) : ℤ :=
  ((2 * n).choose n₁ : ℤ) * ((2 * n).choose n₂ : ℤ) * binomSumZ n (n₁ + n₂) j

/-- Definitional formula for `binomProdTHat`. -/
theorem binomProdTHat_def (n n₁ n₂ : ℕ) (j : ℤ) :
    binomProdTHat n n₁ n₂ j =
      ((2 * n).choose n₁ : ℤ) * ((2 * n).choose n₂ : ℤ) * binomSumZ n (n₁ + n₂) j := rfl

@[simp, grind =]
theorem binomProdTHat_of_gt {n n₁ n₂ : ℕ} {j : ℤ} (hj : 3 * (n : ℤ) < j) :
    binomProdTHat n n₁ n₂ j = 0 := by simp [binomProdTHat_def, hj]

private lemma coeff_one_add_C_mul_X_pow {R : Type*} [CommRing R] (c : R) (N k : ℕ) :
    ((1 + C c * X : R[X]) ^ N).coeff k = c ^ k * (N.choose k : R) := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have hterm : ∀ m ∈ Finset.range (N + 1),
      ((C c * X) ^ m * (1 : R[X]) ^ (N - m) * (N.choose m : R[X])).coeff k =
        if m = k then c ^ m * (N.choose m : R) else 0 := fun m _ ↦ by
    rw [one_pow, mul_one, mul_pow, ← C_pow, ← C_eq_natCast, mul_right_comm, ← C_mul,
      coeff_C_mul_X_pow]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [hmk, Ne.symm hmk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (N + 1)) k]
  split_ifs with hk
  · rfl
  · rw [Finset.mem_range, not_lt] at hk; simp [Nat.choose_eq_zero_of_lt hk]

private lemma coeff_X_sub_seventeen_even_pow (M k : ℕ) :
    (((X - 17 : ℂ[X]) ^ (2 * M)).coeff k) =
      (17 : ℂ) ^ (2 * M) * (-2 : ℂ) ^ k * (34 : ℂ) ^ (-(k : ℤ)) * ((2 * M).choose k : ℂ) := by
  have heven : (X - 17 : ℂ[X]) ^ (2 * M) = (17 - X : ℂ[X]) ^ (2 * M) := by
    rw [pow_mul, pow_mul]; congr 1; ring
  have hfac : (17 - X : ℂ[X]) = C (17 : ℂ) * (1 + C (-2 / 34 : ℂ) * X) := by
    rw [mul_add, mul_one, ← mul_assoc, ← C_mul, show (17 : ℂ) * (-2 / 34) = -1 by norm_num,
      map_neg, map_one, neg_one_mul, ← sub_eq_add_neg, map_ofNat]
  rw [heven, hfac, mul_pow, ← C_pow, coeff_C_mul, coeff_one_add_C_mul_X_pow]
  have h34 : (-2 / 34 : ℂ) ^ k = (-2 : ℂ) ^ k * (34 : ℂ) ^ (-(k : ℤ)) := by
    rw [div_pow, div_eq_mul_inv, zpow_neg, zpow_natCast]
  rw [h34]; ring

private lemma quad_factor_pow_eq_sum (α : ℂ) (N : ℕ) :
    (X ^ 2 + C α : ℂ[X]) ^ N =
      ∑ k ∈ Finset.range (N + 1), C ((N.choose k : ℂ) * α ^ (N - k)) * X ^ (2 * k) := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← pow_mul, mul_comm 2 k, ← C_pow, ← C_eq_natCast, mul_assoc, ← C_mul,
    mul_comm (α ^ (N - k)), mul_comm (X ^ (k * 2))]

private lemma coeff_shifted_numPoly_quad (n k : ℕ) :
    (((numPoly n).map (Int.castRingHom ℂ)).comp (X - 17)).coeff k =
      ∑ n₁ ∈ Finset.range (2 * n + 1), ∑ n₂ ∈ Finset.range (2 * n + 1),
        ((2 * n).choose n₁ : ℂ) * ((2 * n).choose n₂ : ℂ) *
          (15 - 8 * Complex.I) ^ (2 * n - n₁) * (15 + 8 * Complex.I) ^ (2 * n - n₂) *
          (17 : ℂ) ^ (2 * n + 2 * n₁ + 2 * n₂) * (-2 : ℂ) ^ k * (34 : ℂ) ^ (-(k : ℤ)) *
          ((2 * n + 2 * (n₁ + n₂)).choose k : ℂ) := by
  have hc1 : (15 - 8 * C I : ℂ[X]) = C (15 - 8 * I) := by simp only [map_sub, map_mul, map_ofNat]
  have hc2 : (15 + 8 * C I : ℂ[X]) = C (15 + 8 * I) := by simp only [map_add, map_mul, map_ofNat]
  have hexp : (numPoly n).map (Int.castRingHom ℂ) =
      ∑ n₁ ∈ Finset.range (2 * n + 1), ∑ n₂ ∈ Finset.range (2 * n + 1),
        C (((2 * n).choose n₁ : ℂ) * ((2 * n).choose n₂ : ℂ) *
            (15 - 8 * I) ^ (2 * n - n₁) * (15 + 8 * I) ^ (2 * n - n₂)) *
          X ^ (2 * (n + n₁ + n₂)) := by
    rw [map_numPoly_quad_complex, hc1, hc2, quad_factor_pow_eq_sum, quad_factor_pow_eq_sum,
      mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
    simp only [C_mul]
    rw [show 2 * (n + n₁ + n₂) = 2 * n + 2 * n₁ + 2 * n₂ by omega, pow_add, pow_add]; ring
  rw [hexp, sum_comp, finsetSum_coeff]
  refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
  rw [sum_comp, finsetSum_coeff]
  refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
  rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, coeff_X_sub_seventeen_even_pow,
    show 2 * (n + n₁ + n₂) = 2 * n + 2 * n₁ + 2 * n₂ by omega,
    show 2 * n + 2 * (n₁ + n₂) = 2 * n + 2 * n₁ + 2 * n₂ by omega]; ring

/-- Quadratic-binomial expansion of the Laurent coefficient $A_j(n)$ over $\mathbb{C}$ in terms of
$\hat{T}(n, n_1, n_2, j)$ for $j \le 3n$. -/
theorem coeffA_eq_sum_binomProdTHat (n : ℕ) {j : ℤ} (hj : j ≤ 3 * (n : ℤ)) :
    (coeffA n j : ℂ) =
      ∑ n₁ ∈ Finset.range (2 * n + 1), ∑ n₂ ∈ Finset.range (2 * n + 1),
        (15 - 8 * Complex.I) ^ (2 * n - n₁) * (15 + 8 * Complex.I) ^ (2 * n - n₂) *
          (17 : ℂ) ^ (2 * n + 2 * n₁ + 2 * n₂) * (34 : ℂ) ^ (-(6 * (n : ℤ) - j) - 1) *
          (binomProdTHat n n₁ n₂ j : ℂ) := by
  have hmap : (((numPoly n).map (Int.castRingHom ℚ)).comp (X - 17)).map (algebraMap ℚ ℂ) =
      ((numPoly n).map (Int.castRingHom ℂ)).comp (X - 17) := by
    rw [Polynomial.map_comp, Polynomial.map_map,
      show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ by ext x; simp]; simp
  have hcast : ∀ k : ℕ,
      ((((numPoly n).map (Int.castRingHom ℚ)).comp (X - 17)).coeff k : ℂ) =
        (((numPoly n).map (Int.castRingHom ℂ)).comp (X - 17)).coeff k := fun k ↦ by
    rw [← hmap, coeff_map]; rfl
  rw [coeffA_of_le hj]
  set K : ℕ := (3 * (n : ℤ) - j).toNat
  have hK_int : (K : ℤ) = 3 * (n : ℤ) - j := Int.toNat_of_nonneg (by omega)
  push_cast
  simp_rw [hcast]
  rw [← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  have hswap :
      (∑ n₀ ∈ Finset.range (K + 1),
          (((numPoly n).map (Int.castRingHom ℂ)).comp (X - 17)).coeff (K - (K - n₀)) *
            ((3 * n + (K - n₀)).choose (K - n₀) : ℂ) / (34 : ℂ) ^ (3 * n + 1 + (K - n₀))) =
        ∑ n₁ ∈ Finset.range (2 * n + 1), ∑ n₂ ∈ Finset.range (2 * n + 1),
          ∑ n₀ ∈ Finset.range (K + 1),
            (15 - 8 * I) ^ (2 * n - n₁) * (15 + 8 * I) ^ (2 * n - n₂) *
              (17 : ℂ) ^ (2 * n + 2 * n₁ + 2 * n₂) * (34 : ℂ) ^ (-(6 * (n : ℤ) - j) - 1) *
              (((2 * n).choose n₁ : ℂ) * ((2 * n).choose n₂ : ℂ) *
                ((-2 : ℂ) ^ n₀ * ((2 * n + 2 * (n₁ + n₂)).choose n₀ : ℂ) *
                  ((3 * n + (K - n₀)).choose (3 * n) : ℂ))) := by
    trans (∑ n₀ ∈ Finset.range (K + 1),
        ∑ n₁ ∈ Finset.range (2 * n + 1), ∑ n₂ ∈ Finset.range (2 * n + 1),
          (15 - 8 * I) ^ (2 * n - n₁) * (15 + 8 * I) ^ (2 * n - n₂) *
            (17 : ℂ) ^ (2 * n + 2 * n₁ + 2 * n₂) * (34 : ℂ) ^ (-(6 * (n : ℤ) - j) - 1) *
            (((2 * n).choose n₁ : ℂ) * ((2 * n).choose n₂ : ℂ) *
              ((-2 : ℂ) ^ n₀ * ((2 * n + 2 * (n₁ + n₂)).choose n₀ : ℂ) *
                ((3 * n + (K - n₀)).choose (3 * n) : ℂ))))
    · refine Finset.sum_congr rfl fun n₀ hn₀ ↦ ?_
      rw [Finset.mem_range] at hn₀
      rw [show K - (K - n₀) = n₀ by omega, coeff_shifted_numPoly_quad,
        Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
      have hsymm : (3 * n + (K - n₀)).choose (K - n₀) = (3 * n + (K - n₀)).choose (3 * n) :=
        Nat.choose_symm_add.symm
      have h34_ne : (34 : ℂ) ≠ 0 := by norm_num
      have hpow34 : (34 : ℂ) ^ (-(n₀ : ℤ)) / (34 : ℂ) ^ (3 * n + 1 + (K - n₀)) =
          (34 : ℂ) ^ (-(6 * (n : ℤ) - j) - 1) := by
        rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ h34_ne]; congr 1; omega
      rw [hsymm, show ∀ a b c : ℂ, a * (34 : ℂ) ^ (-(n₀ : ℤ)) * b * c /
            (34 : ℂ) ^ (3 * n + 1 + (K - n₀)) =
          a * b * c * ((34 : ℂ) ^ (-(n₀ : ℤ)) / (34 : ℂ) ^ (3 * n + 1 + (K - n₀))) from
        fun _ _ _ ↦ by ring, hpow34]; ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
  rw [binomProdTHat_def, binomSumZ_of_le hj]
  push_cast; simp only [K, Finset.mul_sum, mul_assoc]

/-! ### Exact Gaussian-integer real-part formula for $34^{6n - j + 1} A_j(n)$ -/

private def g15m : GaussianInt := ⟨15, -8⟩
private def g15p : GaussianInt := ⟨15, 8⟩

private lemma toComplex_g15m : (g15m : ℂ) = 15 - 8 * Complex.I := by
  simp only [g15m, GaussianInt.toComplex_def']; push_cast; ring

private lemma toComplex_g15p : (g15p : ℂ) = 15 + 8 * Complex.I := by
  simp only [g15p, GaussianInt.toComplex_def']; push_cast; ring

private def gaussianReHom : GaussianInt →+ ℤ where
  toFun z := z.re
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma gaussianInt_re_mul_intCast (z : GaussianInt) (k : ℤ) :
    (z * (k : GaussianInt)).re = z.re * k := by
  change (z * ⟨k, 0⟩).re = z.re * k; simp [Zsqrtd.re_mul]

private lemma thirty_four_pow_mul_coeffA_eq_int (n : ℕ) {j : ℤ} (hj : j ≤ 3 * (n : ℤ)) :
    (34 : ℚ) ^ (6 * (n : ℤ) - j + 1).toNat * coeffA n j =
      ((∑ n₁ ∈ Finset.range (2 * n + 1), ∑ n₂ ∈ Finset.range (2 * n + 1),
          (g15m ^ (2 * n - n₁) * g15p ^ (2 * n - n₂)).re *
            (17 : ℤ) ^ (2 * n + 2 * n₁ + 2 * n₂) * binomProdTHat n n₁ n₂ j : ℤ) : ℚ) := by
  let E : ℕ := (6 * (n : ℤ) - j + 1).toNat
  have hE : (E : ℤ) = 6 * (n : ℤ) - j + 1 := Int.toNat_of_nonneg (by omega)
  let Z : GaussianInt :=
    ∑ n₁ ∈ Finset.range (2 * n + 1), ∑ n₂ ∈ Finset.range (2 * n + 1),
      (g15m ^ (2 * n - n₁) * g15p ^ (2 * n - n₂)) *
        (((17 : ℤ) ^ (2 * n + 2 * n₁ + 2 * n₂) * binomProdTHat n n₁ n₂ j : ℤ) : GaussianInt)
  have hZ_complex : (Z : ℂ) = (((34 : ℚ) ^ E * coeffA n j : ℚ) : ℂ) := by
    push_cast
    rw [coeffA_eq_sum_binomProdTHat n hj, Finset.mul_sum]
    simp only [Z, map_sum]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
    simp only [map_mul, map_pow, map_intCast, toComplex_g15m, toComplex_g15p]; push_cast
    have h34_ne : (34 : ℂ) ≠ 0 := by norm_num
    have h34_cancel : (34 : ℂ) ^ E * (34 : ℂ) ^ (-(6 * (n : ℤ) - j) - 1) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ h34_ne,
        show (E : ℤ) + (-(6 * (n : ℤ) - j) - 1) = 0 by omega, zpow_zero]
    linear_combination
      (15 - 8 * I) ^ (2 * n - n₁) * (15 + 8 * I) ^ (2 * n - n₂) *
        (17 : ℂ) ^ (2 * n + 2 * n₁ + 2 * n₂) * (binomProdTHat n n₁ n₂ j : ℂ) * h34_cancel.symm
  have hre_rat : ((Z.re : ℤ) : ℚ) = (34 : ℚ) ^ E * coeffA n j := by
    have hre := congrArg Complex.re hZ_complex
    rw [← GaussianInt.intCast_re, Complex.ratCast_re] at hre
    exact Rat.cast_injective (α := ℝ) (by simpa using hre)
  have hZ_re : Z.re =
      ∑ n₁ ∈ Finset.range (2 * n + 1), ∑ n₂ ∈ Finset.range (2 * n + 1),
        (g15m ^ (2 * n - n₁) * g15p ^ (2 * n - n₂)).re *
          (17 : ℤ) ^ (2 * n + 2 * n₁ + 2 * n₂) * binomProdTHat n n₁ n₂ j := by
    change gaussianReHom Z = _; simp only [Z, map_sum]
    refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
    change ((g15m ^ (2 * n - n₁) * g15p ^ (2 * n - n₂)) *
      (((17 : ℤ) ^ (2 * n + 2 * n₁ + 2 * n₂) *
        binomProdTHat n n₁ n₂ j : ℤ) : GaussianInt)).re = _
    rw [gaussianInt_re_mul_intCast]; ring
  rw [← hZ_re, hre_rat]

/-! ### Generating-function and Frobenius proof of $p \mid \hat{T}(n, n_1, n_2, j)$ -/

private lemma sum_neg_two_pow_choose_eq_coeff_binomialSeries (M D : ℕ) :
    ∀ K : ℕ,
      (∑ n₀ ∈ Finset.range (K + 1),
          (-2 : ℤ) ^ n₀ * (M.choose n₀ : ℤ) * ((D + (K - n₀)).choose D : ℤ)) =
        PowerSeries.coeff K
          ((1 - PowerSeries.X : PowerSeries ℤ) ^ M *
            PowerSeries.binomialSeries ℤ ((D : ℤ) + (K : ℤ) - (M : ℤ))) := by
  induction M with
  | zero =>
    intro K; rw [Finset.sum_eq_single 0]
    · simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, tsub_zero, Nat.cast_zero]
      rw [show (D : ℤ) + (K : ℤ) = ((D + K : ℕ) : ℤ) by push_cast; rfl,
        PowerSeries.binomialSeries_coeff, Ring.choose_natCast, smul_eq_mul, mul_one,
        Nat.choose_symm_add]
    · intro n₀ _ hn₀; rcases n₀ with _ | n₀; · contradiction
      simp
    · simp
  | succ M ih =>
    intro K; rcases K with _ | K
    · rw [PowerSeries.coeff_zero_eq_constantCoeff]; simp
    · have hlhs :
          (∑ n₀ ∈ Finset.range (K + 1 + 1),
              (-2 : ℤ) ^ n₀ * ((M + 1).choose n₀ : ℤ) * ((D + (K + 1 - n₀)).choose D : ℤ)) =
            (∑ n₀ ∈ Finset.range (K + 1 + 1),
                (-2 : ℤ) ^ n₀ * (M.choose n₀ : ℤ) * ((D + (K + 1 - n₀)).choose D : ℤ)) -
              2 * ∑ n₀ ∈ Finset.range (K + 1),
                (-2 : ℤ) ^ n₀ * (M.choose n₀ : ℤ) * ((D + (K - n₀)).choose D : ℤ) := by
        rw [Finset.sum_range_succ' _ (K + 1), Finset.sum_range_succ' _ (K + 1), Finset.mul_sum]
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, tsub_zero,
          Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add]
        have hsplit :
            (∑ m ∈ Finset.range (K + 1),
                (-2 : ℤ) ^ (m + 1) * ((M.choose m : ℤ) + (M.choose (m + 1) : ℤ)) *
                  ((D + (K - m)).choose D : ℤ)) =
              (∑ m ∈ Finset.range (K + 1),
                  (-2 : ℤ) ^ (m + 1) * (M.choose (m + 1) : ℤ) * ((D + (K - m)).choose D : ℤ)) -
                ∑ m ∈ Finset.range (K + 1),
                  2 * ((-2 : ℤ) ^ m * (M.choose m : ℤ) * ((D + (K - m)).choose D : ℤ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [pow_succ']; ring
        linarith
      let E : ℤ := (D : ℤ) + (K : ℤ) - (M : ℤ)
      have hE1 : (D : ℤ) + ((K + 1 : ℕ) : ℤ) - ((M + 1 : ℕ) : ℤ) = E := by omega
      have hE2 : (D : ℤ) + ((K + 1 : ℕ) : ℤ) - (M : ℤ) = E + 1 := by omega
      have hbin1 : PowerSeries.binomialSeries ℤ (E + 1) =
          (1 + PowerSeries.X : PowerSeries ℤ) * PowerSeries.binomialSeries ℤ E := by
        rw [add_comm, PowerSeries.binomialSeries_add,
          show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, PowerSeries.binomialSeries_nat, pow_one]
      have hXmul : ∀ ψ : PowerSeries ℤ,
          PowerSeries.coeff (K + 1) (PowerSeries.X * ψ) = PowerSeries.coeff K ψ := fun _ ↦ by simp
      have hrhs :
          PowerSeries.coeff (K + 1)
              ((1 - PowerSeries.X : PowerSeries ℤ) ^ M * PowerSeries.binomialSeries ℤ (E + 1)) -
            2 * PowerSeries.coeff K
              ((1 - PowerSeries.X : PowerSeries ℤ) ^ M * PowerSeries.binomialSeries ℤ E) =
            PowerSeries.coeff (K + 1)
              ((1 - PowerSeries.X : PowerSeries ℤ) ^ (M + 1) * PowerSeries.binomialSeries ℤ E) := by
        rw [hbin1, ← hXmul ((1 - PowerSeries.X : PowerSeries ℤ) ^ M *
            PowerSeries.binomialSeries ℤ E), ← PowerSeries.coeff_C_mul, ← map_sub]
        congr 1; rw [map_ofNat PowerSeries.C 2, pow_succ]; ring
      rw [hlhs, ih (K + 1), ih K, hE1, hE2, hrhs]

private lemma map_intCast_binomialSeries (p : ℕ) (E : ℤ) :
    PowerSeries.map (Int.castRingHom (ZMod p)) (PowerSeries.binomialSeries ℤ E) =
      PowerSeries.binomialSeries (ZMod p) E := by
  ext k; simp [PowerSeries.binomialSeries_coeff]

private lemma binomSumZ_zmod_eq_coeff_poly {n m p : ℕ} [Fact p.Prime] {j : ℤ}
    (hj_hi : j ≤ 3 * (n : ℤ)) (hK : (3 * (n : ℤ) - j).toNat < p ^ 2)
    (hE₂ : 0 ≤ 4 * (n : ℤ) - 2 * (m : ℤ) - j + (p : ℤ) ^ 2) :
    (binomSumZ n m j : ZMod p) =
      ((1 - X : (ZMod p)[X]) ^ (2 * n + 2 * m) *
        (1 + X : (ZMod p)[X]) ^
          (4 * (n : ℤ) - 2 * (m : ℤ) - j + (p : ℤ) ^ 2).toNat).coeff
        (3 * (n : ℤ) - j).toNat := by
  let K : ℕ := (3 * (n : ℤ) - j).toNat
  let E₂ : ℤ := 4 * (n : ℤ) - 2 * (m : ℤ) - j
  let E₂' : ℕ := (E₂ + (p : ℤ) ^ 2).toNat
  have hK_int : (K : ℤ) = 3 * (n : ℤ) - j := Int.toNat_of_nonneg (by omega)
  have hE₂_eq : ((3 * n : ℕ) : ℤ) + (K : ℤ) - ((2 * n + 2 * m : ℕ) : ℤ) = E₂ := by
    dsimp only [E₂]; omega
  have hE₂'_int : (E₂' : ℤ) = E₂ + ((p ^ 2 : ℕ) : ℤ) := by
    dsimp only [E₂']; rw [Nat.cast_pow]; exact Int.toNat_of_nonneg hE₂
  rw [binomSumZ_of_le hj_hi,
    sum_neg_two_pow_choose_eq_coeff_binomialSeries (2 * n + 2 * m) (3 * n) K, hE₂_eq]
  have hmap_coeff :
      ((PowerSeries.coeff K ((1 - PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 2 * m) *
          PowerSeries.binomialSeries ℤ E₂) : ℤ) : ZMod p) =
        PowerSeries.coeff K ((1 - PowerSeries.X : PowerSeries (ZMod p)) ^ (2 * n + 2 * m) *
          PowerSeries.binomialSeries (ZMod p) E₂) := by
    have hm := PowerSeries.coeff_map (Int.castRingHom (ZMod p)) K
      ((1 - PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 2 * m) * PowerSeries.binomialSeries ℤ E₂)
    simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.map_X,
      map_intCast_binomialSeries] at hm
    exact hm.symm
  rw [hmap_coeff]
  have hfrob_p2 : (1 + PowerSeries.X : PowerSeries (ZMod p)) ^ (p ^ 2) =
      1 + (PowerSeries.X : PowerSeries (ZMod p)) ^ (p ^ 2) := by
    have hp_poly : ((1 + X : (ZMod p)[X]) ^ (p ^ 2)) = 1 + X ^ (p ^ 2) := by
      rw [add_pow_char_pow, one_pow]
    simpa using congrArg Polynomial.toPowerSeries hp_poly
  let φ : PowerSeries (ZMod p) :=
    (1 - PowerSeries.X) ^ (2 * n + 2 * m) * PowerSeries.binomialSeries (ZMod p) E₂
  have hshift : PowerSeries.coeff K φ =
      PowerSeries.coeff K (φ * (1 + (PowerSeries.X : PowerSeries (ZMod p)) ^ (p ^ 2))) := by
    rw [mul_add, mul_one, map_add, mul_comm φ, PowerSeries.coeff_X_pow_mul',
      ite_eq_right (not_le_of_gt hK), add_zero]
  have hmul_bin : φ * (1 + (PowerSeries.X : PowerSeries (ZMod p)) ^ (p ^ 2)) =
      (1 - PowerSeries.X) ^ (2 * n + 2 * m) * (1 + PowerSeries.X) ^ E₂' := by
    rw [← hfrob_p2, ← PowerSeries.binomialSeries_nat (R := ℤ) (p ^ 2), mul_assoc,
      ← PowerSeries.binomialSeries_add, ← hE₂'_int, PowerSeries.binomialSeries_nat]
  have hpoly_ps : ((1 - PowerSeries.X : PowerSeries (ZMod p)) ^ (2 * n + 2 * m) *
        (1 + PowerSeries.X : PowerSeries (ZMod p)) ^ E₂') =
      (((1 - X : (ZMod p)[X]) ^ (2 * n + 2 * m) * (1 + X : (ZMod p)[X]) ^ E₂').toPowerSeries) := by
    simp
  rw [show PowerSeries.coeff K ((1 - PowerSeries.X : PowerSeries (ZMod p)) ^ (2 * n + 2 * m) *
        PowerSeries.binomialSeries (ZMod p) E₂) = PowerSeries.coeff K φ from rfl,
    hshift, hmul_bin, hpoly_ps, Polynomial.coeff_coe]

private lemma natDegree_one_sub_X_pow_le (m : ℕ) : ((1 - X : ℤ[X]) ^ m).natDegree ≤ m := by
  have hd1 : (1 - X : ℤ[X]).natDegree ≤ 1 := by compute_degree!
  exact natDegree_pow_le.trans ((Nat.mul_le_mul_left m hd1).trans (by omega))

private lemma natDegree_one_add_X_pow_le (m : ℕ) : ((1 + X : ℤ[X]) ^ m).natDegree ≤ m := by
  have hd1 : (1 + X : ℤ[X]).natDegree ≤ 1 := by compute_degree!
  exact natDegree_pow_le.trans ((Nat.mul_le_mul_left m hd1).trans (by omega))

private lemma natDegree_one_sub_pow_mul_one_add_pow_le (a b : ℕ) :
    ((1 - X : ℤ[X]) ^ a * (1 + X : ℤ[X]) ^ b).natDegree ≤ a + b :=
  natDegree_mul_le.trans (Nat.add_le_add (natDegree_one_sub_X_pow_le a)
    (natDegree_one_add_X_pow_le b))

private lemma coeff_frobenius_one_sub_mul_one_add {p E₁ E₂' K : ℕ} [Fact p.Prime]
    (h0 : ((1 - X : ℤ[X]) ^ (E₁ % p) * (1 + X : ℤ[X]) ^ (E₂' % p)).coeff (K % p) = 0)
    (h1 : ((1 - X : ℤ[X]) ^ (E₁ % p) * (1 + X : ℤ[X]) ^ (E₂' % p)).coeff (K % p + p) = 0) :
    ((1 - X : (ZMod p)[X]) ^ E₁ * (1 + X : (ZMod p)[X]) ^ E₂').coeff K = 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  set P : ℤ[X] := (1 - X) ^ (E₁ % p) * (1 + X) ^ (E₂' % p)
  have hP_deg : P.natDegree < 2 * p := by
    have hlt1 : E₁ % p < p := Nat.mod_lt _ hp_pos
    have hlt2 : E₂' % p < p := Nat.mod_lt _ hp_pos
    exact (natDegree_one_sub_pow_mul_one_add_pow_le (E₁ % p) (E₂' % p)).trans_lt (by omega)
  have hsub_p : (1 - X : (ZMod p)[X]) ^ p = 1 - X ^ p := by
    rw [sub_pow_char (1 : (ZMod p)[X]) X, one_pow]
  have hadd_p : (1 + X : (ZMod p)[X]) ^ p = 1 + X ^ p := by
    rw [add_pow_char (1 : (ZMod p)[X]) X, one_pow]
  have hf1 : (1 - X : (ZMod p)[X]) ^ E₁ =
      expand (ZMod p) p ((1 - X) ^ (E₁ / p)) * (1 - X) ^ (E₁ % p) := by
    conv_lhs => rw [← Nat.mod_add_div E₁ p, Nat.add_comm (E₁ % p), pow_add, pow_mul, hsub_p]
    rw [map_pow, expand_eq_comp_X_pow, sub_comp, one_comp, X_comp]
  have hf2 : (1 + X : (ZMod p)[X]) ^ E₂' =
      expand (ZMod p) p ((1 + X) ^ (E₂' / p)) * (1 + X) ^ (E₂' % p) := by
    conv_lhs => rw [← Nat.mod_add_div E₂' p, Nat.add_comm (E₂' % p), pow_add, pow_mul, hadd_p]
    rw [map_pow, expand_eq_comp_X_pow, add_comp, one_comp, X_comp]
  have hP_map : P.map (Int.castRingHom (ZMod p)) =
      (1 - X : (ZMod p)[X]) ^ (E₁ % p) * (1 + X : (ZMod p)[X]) ^ (E₂' % p) := by simp [P]
  have hprod : (1 - X : (ZMod p)[X]) ^ E₁ * (1 + X : (ZMod p)[X]) ^ E₂' =
      expand (ZMod p) p ((1 - X) ^ (E₁ / p) * (1 + X) ^ (E₂' / p)) *
        P.map (Int.castRingHom (ZMod p)) := by rw [hf1, hf2, map_mul, hP_map]; ring
  rw [hprod, coeff_mul]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [coeff_expand hp_pos, coeff_map]
  split_ifs with hdvd
  · rcases hdvd with ⟨q, hq⟩
    have hm_mod : ij.2 % p = K % p := by rw [← hij, hq, Nat.mul_add_mod_self_left]
    have hm_div : ij.2 = p * (ij.2 / p) + ij.2 % p := (Nat.div_add_mod ij.2 p).symm
    have hP_zero : P.coeff ij.2 = 0 := by
      rcases hq₂ : ij.2 / p with _ | _ | q₂
      · rw [hm_div, hq₂, mul_zero, zero_add, hm_mod]; exact h0
      · rw [hm_div, hq₂, zero_add, mul_one, add_comm, hm_mod]; exact h1
      · have hge : 2 * p ≤ ij.2 := by
          rw [hm_div, hq₂, mul_comm 2 p]
          exact le_trans (Nat.mul_le_mul_left p (Nat.le_add_left 2 q₂)) (Nat.le_add_right _ _)
        exact P.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hP_deg hge)
    simp [hP_zero]
  · simp

private lemma reflect_one_sub_X_pow :
    ∀ A : ℕ, reflect A ((1 - X : ℤ[X]) ^ A) = (X - 1 : ℤ[X]) ^ A
  | 0 => by simp
  | A + 1 => by
    have hd1 : (1 - X : ℤ[X]).natDegree ≤ 1 := by compute_degree!
    have hr1 : reflect 1 (1 - X : ℤ[X]) = X - 1 := by
      rw [sub_eq_add_neg, reflect_add, reflect_one, pow_one,
        show (-X : ℤ[X]) = C (-1) * X by simp, reflect_C_mul, reflect_one_X]
      simp [sub_eq_add_neg]
    rw [pow_succ, reflect_mul _ _ (natDegree_one_sub_X_pow_le A) hd1,
      reflect_one_sub_X_pow A, hr1, ← pow_succ]

private lemma reflect_one_add_X_pow :
    ∀ B : ℕ, reflect B ((1 + X : ℤ[X]) ^ B) = (1 + X : ℤ[X]) ^ B
  | 0 => by simp
  | B + 1 => by
    have hd1 : (1 + X : ℤ[X]).natDegree ≤ 1 := by compute_degree!
    have hr1 : reflect 1 (1 + X : ℤ[X]) = 1 + X := by
      rw [reflect_add, reflect_one, pow_one, reflect_one_X, add_comm]
    rw [pow_succ, reflect_mul _ _ (natDegree_one_add_X_pow_le B) hd1,
      reflect_one_add_X_pow B, hr1, ← pow_succ]

private lemma coeff_mid_one_sub_pow_mul_one_add_pow_eq_zero {A B C : ℕ}
    (hAB : A + B = 2 * C) (hA : Odd A) :
    ((1 - X : ℤ[X]) ^ A * (1 + X : ℤ[X]) ^ B).coeff C = 0 := by
  let P : ℤ[X] := (1 - X) ^ A * (1 + X) ^ B
  have href : reflect (2 * C) P = -P := by
    rw [← hAB, reflect_mul _ _ (natDegree_one_sub_X_pow_le A) (natDegree_one_add_X_pow_le B),
      reflect_one_sub_X_pow, reflect_one_add_X_pow,
      show (X - 1 : ℤ[X]) = (-1 : ℤ[X]) * (1 - X) by ring, mul_pow, hA.neg_one_pow]; ring
  have hcoeff := congrArg (fun q : ℤ[X] ↦ q.coeff C) href
  rw [coeff_reflect, revAt_le (by omega : C ≤ 2 * C), show 2 * C - C = C by omega,
    coeff_neg] at hcoeff
  change P.coeff C = 0; linarith

private lemma mod_eq_sub_mul {x p q : ℕ} (hlo : p * q ≤ x) (hhi : x - p * q < p) :
    x % p = x - p * q := by
  conv_lhs => rw [show x = (x - p * q) + p * q by omega]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hhi]

private lemma mod_le_two_mul_mod_sub_of_not_dvd_choose {n p m : ℕ} [Fact p.Prime]
    (hp2 : 2 < p) (hp_lo : p ≤ 2 * (n % p)) (hp_hi : 3 * (n % p) < 2 * p)
    (hndvd : ¬ p ∣ (2 * n).choose m) :
    m % p ≤ 2 * (n % p) - p := by
  have h2n_mod : (2 * n) % p = 2 * (n % p) - p := by
    rw [Nat.mul_mod, Nat.mod_eq_of_lt hp2, mod_eq_sub_mul (q := 1) (by omega) (by omega), mul_one]
  by_contra hgt; rw [not_le] at hgt
  have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * n) (k := m) (p := p)
  rw [h2n_mod, Nat.choose_eq_zero_of_lt hgt, zero_mul] at hlucas
  exact hndvd (Nat.dvd_of_mod_eq_zero hlucas)

/-- For any prime $p \in \mathcal{P}_n$, indices $n_1, n_2 \le 2n$, and integer
$j \in \{-4n + 1, \dots, 3n\}$ divisible by $p$, $p$ divides $\hat{T}(n, n_1, n_2, j)$. -/
theorem dvd_binomProdTHat_of_mem_primeSet {n p n₁ n₂ : ℕ} {j : ℤ}
    (hp : p ∈ primeSet n) (hn₁ : n₁ ≤ 2 * n) (hn₂ : n₂ ≤ 2 * n)
    (hj_lo : -4 * (n : ℤ) + 1 ≤ j) (hj_hi : j ≤ 3 * (n : ℤ)) (hpj : (p : ℤ) ∣ j) :
    (p : ℤ) ∣ binomProdTHat n n₁ n₂ j := by
  obtain ⟨hpr, h17, h10, hlo, hhi⟩ := mem_primeSet_iff_nat.mp hp
  have : Fact p.Prime := ⟨hpr⟩
  rw [binomProdTHat_def]
  by_cases hd1 : p ∣ (2 * n).choose n₁
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd1) _) _
  by_cases hd2 : p ∣ (2 * n).choose n₂
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd2) _) _
  refine dvd_mul_of_dvd_right ?_ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let r : ℕ := n % p; let r₁ : ℕ := n₁ % p; let r₂ : ℕ := n₂ % p
  have hr_lt : r < p := Nat.mod_lt n hpr.pos
  have hp_odd : p % 2 = 1 := hpr.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hr_strict : p + 1 ≤ 2 * r := by omega
  have hr₁ : r₁ ≤ 2 * r - p := mod_le_two_mul_mod_sub_of_not_dvd_choose (by omega) hlo hhi hd1
  have hr₂ : r₂ ≤ 2 * r - p := mod_le_two_mul_mod_sub_of_not_dvd_choose (by omega) hlo hhi hd2
  have hn_pos : 1 ≤ n := by
    by_contra hn0; have : n = 0 := by omega
    subst this; simp [r] at hr_strict
  let K : ℕ := (3 * (n : ℤ) - j).toNat
  have hK_lt : K < p ^ 2 := by
    have hK_int : (K : ℤ) = 3 * (n : ℤ) - j := Int.toNat_of_nonneg (by omega)
    have h10_int : 10 * (n : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast h10
    omega
  let E₂ : ℤ := 4 * (n : ℤ) - 2 * ((n₁ + n₂ : ℕ) : ℤ) - j
  have hE₂_nn : 0 ≤ E₂ + (p : ℤ) ^ 2 := by
    have h10_int : 10 * (n : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast h10
    dsimp only [E₂]; omega
  rw [binomSumZ_zmod_eq_coeff_poly hj_hi hK_lt hE₂_nn]
  let E₁ : ℕ := 2 * n + 2 * (n₁ + n₂)
  let E₂' : ℕ := (E₂ + (p : ℤ) ^ 2).toNat
  let S₁ : ℕ := 2 * r + 2 * r₁ + 2 * r₂
  let S₂ : ℕ := 4 * r - 2 * r₁ - 2 * r₂
  let C : ℕ := 3 * r - p
  have hE₁_mod : E₁ % p = S₁ % p := by
    dsimp only [E₁, S₁, r, r₁, r₂]
    conv_lhs => rw [← Nat.div_add_mod n p, ← Nat.div_add_mod n₁ p, ← Nat.div_add_mod n₂ p]
    rw [show 2 * (p * (n / p) + n % p) + 2 * (p * (n₁ / p) + n₁ % p + (p * (n₂ / p) + n₂ % p)) =
      (2 * (n % p) + 2 * (n₁ % p) + 2 * (n₂ % p)) +
        p * (2 * (n / p) + 2 * (n₁ / p) + 2 * (n₂ / p)) by ring, Nat.add_mul_mod_self_left]
  have hE₂'_mod : E₂' % p = S₂ % p := by
    have hE₂'_int : (E₂' : ℤ) = E₂ + (p : ℤ) ^ 2 := Int.toNat_of_nonneg hE₂_nn
    have hS₂_int : (S₂ : ℤ) = 4 * (r : ℤ) - 2 * (r₁ : ℤ) - 2 * (r₂ : ℤ) := by
      dsimp only [S₂]; omega
    rcases hpj with ⟨qj, hqj⟩
    have hn_div : (n : ℤ) = (p : ℤ) * ((n / p : ℕ) : ℤ) + (r : ℤ) := by
      exact_mod_cast (Nat.div_add_mod n p).symm
    have hn₁_div : (n₁ : ℤ) = (p : ℤ) * ((n₁ / p : ℕ) : ℤ) + (r₁ : ℤ) := by
      exact_mod_cast (Nat.div_add_mod n₁ p).symm
    have hn₂_div : (n₂ : ℤ) = (p : ℤ) * ((n₂ / p : ℕ) : ℤ) + (r₂ : ℤ) := by
      exact_mod_cast (Nat.div_add_mod n₂ p).symm
    have hmod_int : (E₂' : ℤ) % (p : ℤ) = (S₂ : ℤ) % (p : ℤ) := by
      rw [hE₂'_int, hS₂_int]; dsimp only [E₂]; push_cast
      rw [hn_div, hn₁_div, hn₂_div, hqj,
        show 4 * ((p : ℤ) * ((n / p : ℕ) : ℤ) + (r : ℤ)) -
            2 * ((p : ℤ) * ((n₁ / p : ℕ) : ℤ) + (r₁ : ℤ) +
              ((p : ℤ) * ((n₂ / p : ℕ) : ℤ) + (r₂ : ℤ))) - (p : ℤ) * qj + (p : ℤ) ^ 2 =
          (4 * (r : ℤ) - 2 * (r₁ : ℤ) - 2 * (r₂ : ℤ)) +
            (p : ℤ) * (4 * ((n / p : ℕ) : ℤ) - 2 * ((n₁ / p : ℕ) : ℤ) -
              2 * ((n₂ / p : ℕ) : ℤ) - qj + p) by ring, Int.add_mul_emod_self_left]
    exact_mod_cast hmod_int
  have hK_mod : K % p = C := by
    have hK_int : (K : ℤ) = 3 * (n : ℤ) - j := Int.toNat_of_nonneg (by omega)
    rcases hpj with ⟨qj, hqj⟩
    have hn_div : (n : ℤ) = (p : ℤ) * ((n / p : ℕ) : ℤ) + (r : ℤ) := by
      exact_mod_cast (Nat.div_add_mod n p).symm
    have hC_int : (C : ℤ) = 3 * (r : ℤ) - (p : ℤ) := by dsimp only [C, r]; omega
    have hC_lt : (C : ℤ) < (p : ℤ) := by dsimp only [C, r]; omega
    have hmod_int : (K : ℤ) % (p : ℤ) = (C : ℤ) := by
      rw [hK_int, hn_div, hqj,
        show 3 * ((p : ℤ) * ((n / p : ℕ) : ℤ) + (r : ℤ)) - (p : ℤ) * qj =
          (C : ℤ) + (p : ℤ) * (3 * ((n / p : ℕ) : ℤ) - qj + 1) by rw [hC_int]; ring,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Nat.cast_nonneg C) hC_lt]
    exact_mod_cast hmod_int
  have hcases : S₁ % p + S₂ % p < C ∨ (S₁ % p + S₂ % p = 2 * C ∧ Odd (S₁ % p)) := by
    by_cases hbig : 2 * p ≤ S₁ ∨ 2 * p ≤ S₂
    · left
      rcases hbig with hS1 | hS2
      · rw [mod_eq_sub_mul (q := 2) (by dsimp only [S₁]; omega) (by dsimp only [S₁]; omega),
          mod_eq_sub_mul (q := 1) (by dsimp only [S₂]; omega)
            (by dsimp only [S₁, S₂] at hS1 ⊢; omega)]
        dsimp only [S₁, S₂, C] at hS1 ⊢; omega
      · rw [mod_eq_sub_mul (q := 1) (by dsimp only [S₁]; omega)
            (by dsimp only [S₁, S₂] at hS2 ⊢; omega),
          mod_eq_sub_mul (q := 2) (by dsimp only [S₂]; omega) (by dsimp only [S₂]; omega)]
        dsimp only [S₁, S₂, C] at hS2 ⊢; omega
    · right; push Not at hbig
      have h1 : S₁ % p = S₁ - p * 1 :=
        mod_eq_sub_mul (q := 1) (by dsimp only [S₁]; omega) (by omega)
      have h2 : S₂ % p = S₂ - p * 1 :=
        mod_eq_sub_mul (q := 1) (by dsimp only [S₂]; omega) (by omega)
      rw [h1, h2, Nat.odd_iff]
      dsimp only [S₁, S₂, C]; omega
  refine coeff_frobenius_one_sub_mul_one_add ?_ ?_
  all_goals rw [hE₁_mod, hE₂'_mod, hK_mod]
  · rcases hcases with hlt | ⟨hAB, hOdd⟩
    · exact coeff_eq_zero_of_natDegree_lt
        ((natDegree_one_sub_pow_mul_one_add_pow_le _ _).trans_lt hlt)
    · exact coeff_mid_one_sub_pow_mul_one_add_pow_eq_zero hAB hOdd
  · have hlt_Cp : S₁ % p + S₂ % p < C + p := by
      rcases hcases with h | ⟨h, _⟩ <;> (dsimp only [C, r] at h ⊢; omega)
    exact coeff_eq_zero_of_natDegree_lt
      ((natDegree_one_sub_pow_mul_one_add_pow_le _ _).trans_lt hlt_Cp)

/-! ### Prime divisibility and $p$-adic integrality of $A_j(n)$ -/

private lemma coprime_thirty_four_of_mem_primeSet {n p : ℕ} (hp : p ∈ primeSet n) :
    p.Coprime 34 := by
  obtain ⟨hpr, h17, _, _, _⟩ := mem_primeSet_iff_nat.mp hp
  have hp2 : p.Coprime 2 := hpr.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hp17 : p.Coprime 17 := hpr.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) h17)
  simpa using hp2.mul_right hp17

private lemma int_mul_num_eq_mul_den_of_rat {q : ℚ} {a b : ℤ} (h : (a : ℚ) * q = (b : ℚ)) :
    a * q.num = b * (q.den : ℤ) := by
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : (a : ℚ) * (q.num : ℚ) = (b : ℚ) * (q.den : ℚ) := by
    rw [← Rat.num_div_den q, ← mul_div_assoc, div_eq_iff hden] at h; exact h
  exact_mod_cast h1

/-- Every prime $p \in \mathcal{P}_n$ is coprime to the reduced denominator of $A_j(n)$ for every
integer $j$. -/
theorem coprime_den_coeffA_of_mem_primeSet {n p : ℕ} {j : ℤ} (hp : p ∈ primeSet n) :
    p.Coprime (coeffA n j).den := by
  by_cases hj : 3 * (n : ℤ) < j
  · simp [coeffA_of_gt hj]
  push Not at hj
  let E : ℕ := (6 * (n : ℤ) - j + 1).toNat
  let M : ℤ :=
    ∑ n₁ ∈ Finset.range (2 * n + 1), ∑ n₂ ∈ Finset.range (2 * n + 1),
      (g15m ^ (2 * n - n₁) * g15p ^ (2 * n - n₂)).re *
        (17 : ℤ) ^ (2 * n + 2 * n₁ + 2 * n₂) * binomProdTHat n n₁ n₂ j
  have hM : (((34 ^ E : ℕ) : ℤ) : ℚ) * coeffA n j = (M : ℚ) := by
    rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
    exact thirty_four_pow_mul_coeffA_eq_int n hj
  have hmul_int := int_mul_num_eq_mul_den_of_rat hM
  have hdvd_nat : (coeffA n j).den ∣ 34 ^ E * (coeffA n j).num.natAbs := by
    have habs := congrArg Int.natAbs hmul_int
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at habs
    exact ⟨M.natAbs, habs.trans (mul_comm _ _)⟩
  have hden_dvd : (coeffA n j).den ∣ 34 ^ E :=
    (coeffA n j).reduced.symm.dvd_of_dvd_mul_right hdvd_nat
  exact ((coprime_thirty_four_of_mem_primeSet hp).pow_right E).coprime_dvd_right hden_dvd

/-- For any prime $p \in \mathcal{P}_n$ and integer $j \in \{-4n + 1, \dots, 3n\}$ divisible by
$p$, $p$ divides the reduced numerator of $A_j(n)$. -/
theorem dvd_num_coeffA_of_mem_primeSet {n p : ℕ} {j : ℤ}
    (hp : p ∈ primeSet n) (hj_lo : -4 * (n : ℤ) + 1 ≤ j)
    (hj_hi : j ≤ 3 * (n : ℤ)) (hpj : (p : ℤ) ∣ j) :
    (p : ℤ) ∣ (coeffA n j).num := by
  let E : ℕ := (6 * (n : ℤ) - j + 1).toNat
  let M : ℤ :=
    ∑ n₁ ∈ Finset.range (2 * n + 1), ∑ n₂ ∈ Finset.range (2 * n + 1),
      (g15m ^ (2 * n - n₁) * g15p ^ (2 * n - n₂)).re *
        (17 : ℤ) ^ (2 * n + 2 * n₁ + 2 * n₂) * binomProdTHat n n₁ n₂ j
  have hp_dvd_M : (p : ℤ) ∣ M := by
    refine Finset.dvd_sum fun n₁ hn₁ ↦ Finset.dvd_sum fun n₂ hn₂ ↦ ?_
    rw [Finset.mem_range] at hn₁ hn₂
    exact dvd_mul_of_dvd_right
      (dvd_binomProdTHat_of_mem_primeSet hp (by omega) (by omega) hj_lo hj_hi hpj) _
  have hM : (((34 ^ E : ℕ) : ℤ) : ℚ) * coeffA n j = (M : ℚ) := by
    rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
    exact thirty_four_pow_mul_coeffA_eq_int n hj_hi
  have hmul_int := int_mul_num_eq_mul_den_of_rat hM
  have hp_dvd_prod : (p : ℤ) ∣ ((34 ^ E : ℕ) : ℤ) * (coeffA n j).num := by
    rw [hmul_int]; exact dvd_mul_of_dvd_left hp_dvd_M _
  have hcop : IsCoprime (p : ℤ) ((34 ^ E : ℕ) : ℤ) :=
    ((coprime_thirty_four_of_mem_primeSet hp).pow_right E).isCoprime
  exact hcop.dvd_of_dvd_mul_left hp_dvd_prod

/-- Concrete intended-domain divisibility benchmark at $n = 12$ (where
$\mathcal{P}_{12} = \{19, 23\}$): $19 \mid \mathrm{num}(A_{19}(12))$ and
$23 \mid \mathrm{num}(A_{-23}(12))$. -/
theorem dvd_num_coeffA_twelve_nineteen_and_twenty_three :
    (19 : ℤ) ∣ (coeffA 12 19).num ∧ (23 : ℤ) ∣ (coeffA 12 (-23)).num := by
  have h19 : 19 ∈ primeSet 12 := by rw [primeSet_twelve]; simp
  have h23 : 23 ∈ primeSet 12 := by rw [primeSet_twelve]; simp
  exact ⟨dvd_num_coeffA_of_mem_primeSet h19 (by omega) (by omega) (dvd_refl _),
    dvd_num_coeffA_of_mem_primeSet h23 (by omega) (by omega) ⟨-1, by norm_num⟩⟩

/-! ### Prime-cancelled $34$-adic integrality, reduced-LCM bounds, and repaired $j = 0$ theorems -/

/-- Prime-cancelled $34$-adic integrality: for $n \ge 1$, $p \in \mathcal{P}_n$, and
$j \in \{-4n + 1, \dots, 3n\}$ divisible by $p$, $34^{-j} \cdot 17 A_j(n) / p \in \mathbb{Z}$. -/
theorem exists_int_seventeen_zpow_coeffA_div_prime {n p : ℕ} {j : ℤ}
    (hn : 1 ≤ n) (hp : p ∈ primeSet n) (hj_lo : -4 * (n : ℤ) + 1 ≤ j)
    (hj_hi : j ≤ 3 * (n : ℤ)) (hpj : (p : ℤ) ∣ j) :
    ∃ m : ℤ, (m : ℚ) = (34 : ℚ) ^ (-j) * 17 * coeffA n j / (p : ℚ) := by
  obtain ⟨M, hM⟩ := exists_int_seventeen_mul_zpow_coeffA hn hj_hi
  have hp_num : (p : ℤ) ∣ (coeffA n j).num :=
    dvd_num_coeffA_of_mem_primeSet hp hj_lo hj_hi hpj
  have hp_den : p.Coprime (coeffA n j).den := coprime_den_coeffA_of_mem_primeSet hp
  have hp_dvd_M : (p : ℤ) ∣ M := by
    by_cases hj0 : j ≤ 0
    · let k : ℕ := (-j).toNat
      have hk : -j = (k : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      have hrat : (((17 * 34 ^ k : ℕ) : ℤ) : ℚ) * coeffA n j = (M : ℚ) := by
        have h1 : (M : ℚ) = 17 * (34 : ℚ) ^ k * coeffA n j := by rw [hM, hk, zpow_natCast]
        push_cast; linarith
      have hint := int_mul_num_eq_mul_den_of_rat hrat
      have hdvd : (p : ℤ) ∣ M * ((coeffA n j).den : ℤ) := by
        rw [← hint]; exact dvd_mul_of_dvd_right hp_num _
      exact hp_den.isCoprime.dvd_of_dvd_mul_right hdvd
    · push Not at hj0
      let k : ℕ := j.toNat
      have hk : j = (k : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      have h34_ne : (34 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      have hrat : ((17 : ℤ) : ℚ) * coeffA n j = ((((34 ^ k : ℕ) : ℤ) * M : ℤ) : ℚ) := by
        have h1 : (M : ℚ) = 17 * ((34 : ℚ) ^ k)⁻¹ * coeffA n j := by
          rw [hM, hk, zpow_neg, zpow_natCast]
        push_cast; field_simp [h34_ne] at h1; linarith
      have hint := int_mul_num_eq_mul_den_of_rat hrat
      have hdvd : (p : ℤ) ∣ (((34 ^ k * (coeffA n j).den : ℕ) : ℤ)) * M := by
        have hmul_assoc : (((34 ^ k * (coeffA n j).den : ℕ) : ℤ)) * M =
            (((34 ^ k : ℕ) : ℤ) * M) * ((coeffA n j).den : ℤ) := by push_cast; ring
        rw [hmul_assoc, ← hint]; exact dvd_mul_of_dvd_right hp_num _
      have hcop : IsCoprime (p : ℤ) ((34 ^ k * (coeffA n j).den : ℕ) : ℤ) :=
        (((coprime_thirty_four_of_mem_primeSet hp).pow_right k).mul_right hp_den).isCoprime
      exact hcop.dvd_of_dvd_mul_left hdvd
  rcases hp_dvd_M with ⟨m, rfl⟩
  refine ⟨m, ?_⟩
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mem_primeSet_iff_nat.mp hp).1.ne_zero
  push_cast at hM ⊢; rw [eq_div_iff hp_ne]; linarith

/-- Reduced-LCM integrality of the Laurent coefficients: for every $n \in \mathbb{N}$ and every
nonzero integer $j \in \{-4n, \dots, 3n\}$, $17 L_n \cdot 34^{-j} A_j(n) / j \in \mathbb{Z}$. -/
theorem exists_int_seventeen_mul_reducedLcm_coeffA_div (n : ℕ) {j : ℤ}
    (hj_lo : -4 * (n : ℤ) ≤ j) (hj_hi : j ≤ 3 * (n : ℤ)) (hj0 : j ≠ 0) :
    ∃ m : ℤ, (m : ℚ) = 17 * (reducedLcm n : ℚ) * ((34 : ℚ) ^ (-j) * coeffA n j / (j : ℚ)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exfalso; omega
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hj_abs : |j| ≤ 4 * (n : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  have hj_ne : (j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hj0
  by_cases hex : ∃ p ∈ primeSet n, (p : ℤ) ∣ j
  · obtain ⟨p, hp, hpj⟩ := hex
    have hj_ne_neg4 : j ≠ -4 * (n : ℤ) := fun heq ↦
      not_dvd_neg_four_mul hp (by simpa [heq] using hpj)
    obtain ⟨m₁, hm₁⟩ := exists_int_eq_reducedLcm_div_div_of_mem_primeSet hp hj0 hj_abs hpj
    obtain ⟨m₂, hm₂⟩ :=
      exists_int_seventeen_zpow_coeffA_div_prime hn hp (by omega) hj_hi hpj
    refine ⟨m₁ * m₂, ?_⟩
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mem_primeSet_iff_nat.mp hp).1.ne_zero
    push_cast; rw [hm₁, hm₂]; field_simp [hp_ne, hj_ne]
  · push Not at hex
    have hcop_phi : j.natAbs.Coprime (phiProd n) := by
      rw [phiProd_def]
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      refine ((mem_primeSet_iff_nat.mp hp).1.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
      exact hex p hp (Int.natCast_dvd.mpr hdvd)
    have hdvd_lcm : j.natAbs ∣ phiProd n * reducedLcm n := by
      rw [phiProd_mul_reducedLcm, ← Int.natCast_dvd_natCast, Int.natAbs_dvd]
      exact int_dvd_lcmFourN hj0 hj_abs
    have hdvd_red : j ∣ (reducedLcm n : ℤ) :=
      Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr (hcop_phi.dvd_of_dvd_mul_left hdvd_lcm))
    rcases hdvd_red with ⟨m₁, hm₁⟩
    obtain ⟨m₂, hm₂⟩ := exists_int_seventeen_mul_zpow_coeffA hn hj_hi
    refine ⟨m₁ * m₂, ?_⟩
    have hm₁_rat : (reducedLcm n : ℚ) = (j : ℚ) * (m₁ : ℚ) := by exact_mod_cast hm₁
    push_cast; rw [hm₂, hm₁_rat]; field_simp [hj_ne]

/-- Counterexample at $n = 1$ to the unscaled claim $\Phi_n^{-1} A_0(n) \in \mathbb{Z}$:
$\Phi_1^{-1} A_0(1) = -293248 / 17 \notin \mathbb{Z}$. -/
theorem not_exists_int_inv_phiProd_mul_coeffA_zero_one :
    ¬ ∃ m : ℤ, (m : ℚ) = (phiProd 1 : ℚ)⁻¹ * coeffA 1 0 := by
  rintro ⟨m, hm⟩
  rw [phiProd_one, coeffA_one_zero] at hm
  have h17_rat : ((17 * m : ℤ) : ℚ) = ((-293248 : ℤ) : ℚ) := by push_cast; linarith
  have := Int.cast_injective h17_rat; omega

/-- Counterexample at $n = 0$ to the unscaled claim $\Phi_n^{-1} A_0(n) \in \mathbb{Z}$:
$\Phi_0^{-1} A_0(0) = 1 / 34 \notin \mathbb{Z}$. -/
theorem not_exists_int_inv_phiProd_mul_coeffA_zero_zero :
    ¬ ∃ m : ℤ, (m : ℚ) = (phiProd 0 : ℚ)⁻¹ * coeffA 0 0 := by
  rintro ⟨m, hm⟩
  rw [phiProd_zero, coeffA_zero_zero] at hm
  have h34_rat : ((34 * m : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith
  have := Int.cast_injective h34_rat; omega

/-- Sharpness of $1 \le n$ in `exists_int_seventeen_mul_inv_phiProd_coeffA_zero`: at $n = 0$,
$17 \Phi_0^{-1} A_0(0) = 1 / 2 \notin \mathbb{Z}$. -/
theorem not_exists_int_seventeen_mul_inv_phiProd_coeffA_zero_zero :
    ¬ ∃ m : ℤ, (m : ℚ) = 17 * (phiProd 0 : ℚ)⁻¹ * coeffA 0 0 := by
  rintro ⟨m, hm⟩
  rw [phiProd_zero, coeffA_zero_zero] at hm
  have h2_rat : ((2 * m : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith
  have := Int.cast_injective h2_rat; omega

/-- Repaired $j = 0$ prime-product integrality for $n \ge 1$:
$17 \Phi_n^{-1} A_0(n) \in \mathbb{Z}$. -/
theorem exists_int_seventeen_mul_inv_phiProd_coeffA_zero {n : ℕ} (hn : 1 ≤ n) :
    ∃ m : ℤ, (m : ℚ) = 17 * (phiProd n : ℚ)⁻¹ * coeffA n 0 := by
  obtain ⟨M, hM⟩ := exists_int_seventeen_mul_zpow_coeffA hn (by omega : (0 : ℤ) ≤ 3 * (n : ℤ))
  simp only [neg_zero, zpow_zero, mul_one] at hM
  have hint := int_mul_num_eq_mul_den_of_rat (q := coeffA n 0) (a := 17) (b := M)
    (by simpa using hM.symm)
  have hphi_dvd : (phiProd n : ℤ) ∣ M := by
    rw [int_phiProd_dvd_iff]
    intro p hp
    have hp_num : (p : ℤ) ∣ (coeffA n 0).num :=
      dvd_num_coeffA_of_mem_primeSet hp (by omega) (by omega) (dvd_zero _)
    have hp_prod : (p : ℤ) ∣ M * ((coeffA n 0).den : ℤ) := by
      rw [← hint]; exact dvd_mul_of_dvd_right hp_num _
    exact (coprime_den_coeffA_of_mem_primeSet hp).isCoprime.dvd_of_dvd_mul_right hp_prod
  rcases hphi_dvd with ⟨m, rfl⟩
  refine ⟨m, ?_⟩
  have hphi_ne : (phiProd n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (phiProd_ne_zero n)
  push_cast at hM ⊢; field_simp [hphi_ne]; linarith

/-- Repaired $j = 0$ prime-product integrality with full $(2, 5, 17)$ scaling, valid for every
$n \in \mathbb{N}$: $2^{-3n+1} 5^n 17 \Phi_n^{-1} A_0(n) \in \mathbb{Z}$. -/
theorem exists_int_scaled_inv_phiProd_coeffA_zero (n : ℕ) :
    ∃ m : ℤ, (m : ℚ) =
      (2 : ℚ) ^ (-3 * (n : ℤ) + 1) * (5 : ℚ) ^ n * 17 * (phiProd n : ℚ)⁻¹ * coeffA n 0 := by
  obtain ⟨M, hM⟩ := exists_int_coeffA_scaled n (Nat.zero_le (3 * n))
  have hscale : (((2 : ℚ) ^ (3 * (n : ℤ) + 2 * (0 : ℤ) - 1) *
        (5 : ℚ) ^ (-(n : ℤ) + (0 : ℤ)) * (17 : ℚ) ^ (-1 + (0 : ℤ)))⁻¹) =
      (2 : ℚ) ^ (-3 * (n : ℤ) + 1) * (5 : ℚ) ^ n * 17 := by
    simp only [mul_zero, add_zero, mul_inv_rev, ← zpow_neg, neg_neg, zpow_one, zpow_natCast]
    rw [show -(3 * (n : ℤ) - 1) = -3 * (n : ℤ) + 1 by omega]; ring
  rw [Nat.cast_zero, hscale] at hM
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨M, ?_⟩; rw [hM, phiProd_zero]; norm_num
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    obtain ⟨m₁, hm₁⟩ := exists_int_seventeen_mul_inv_phiProd_coeffA_zero hn
    have hphi_ne : (phiProd n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (phiProd_ne_zero n)
    have h17_eq : 17 * coeffA n 0 = (phiProd n : ℚ) * (m₁ : ℚ) := by
      have h1 := congrArg ((phiProd n : ℚ) * ·) hm₁
      field_simp [hphi_ne] at h1; linarith
    let e : ℕ := 3 * n - 1
    have he : (-3 * (n : ℤ) + 1) = -(e : ℤ) := by dsimp only [e]; omega
    have h2_ne : (2 : ℚ) ^ e ≠ 0 := pow_ne_zero _ (by norm_num)
    have hrat : ((((2 ^ e : ℕ) : ℤ) * M : ℤ) : ℚ) =
        ((((5 ^ n * phiProd n : ℕ) : ℤ) * m₁ : ℤ) : ℚ) := by
      have hM' : (M : ℚ) = ((2 : ℚ) ^ e)⁻¹ * (5 : ℚ) ^ n * (17 * coeffA n 0) := by
        rw [hM, he, zpow_neg, zpow_natCast]; ring
      rw [h17_eq] at hM'; push_cast; field_simp [h2_ne] at hM'; linarith
    have hint : ((2 ^ e : ℕ) : ℤ) * M = ((5 ^ n * phiProd n : ℕ) : ℤ) * m₁ :=
      Int.cast_injective hrat
    have hdvd : (phiProd n : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) * M := by
      rw [hint, Nat.cast_mul, mul_assoc]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hcop : IsCoprime (phiProd n : ℤ) ((2 ^ e : ℕ) : ℤ) :=
      ((coprime_phiProd_two n).pow_right e).isCoprime
    rcases hcop.dvd_of_dvd_mul_left hdvd with ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast at hM ⊢; field_simp [hphi_ne]; linarith

/-- Scaled reduced-LCM integrality of the simple-pole residue coefficient $A_0(n)$ for every
$n \in \mathbb{N}$: $2^{-3n+1} 5^n 17^2 L_n A_0(n) \in \mathbb{Z}$. -/
theorem exists_int_scaled_reducedLcm_coeffA_zero (n : ℕ) :
    ∃ m : ℤ, (m : ℚ) =
      (2 : ℚ) ^ (-3 * (n : ℤ) + 1) * (5 : ℚ) ^ n * 17 ^ 2 * (reducedLcm n : ℚ) * coeffA n 0 := by
  obtain ⟨m₀, hm₀⟩ := exists_int_scaled_inv_phiProd_coeffA_zero n
  refine ⟨17 * (lcmFourN n : ℤ) * m₀, ?_⟩
  rw [← lcmFourN_div_phiProd_rat n]; push_cast; rw [hm₀, div_eq_mul_inv]; ring

end Papers.arxiv_2608_19782
