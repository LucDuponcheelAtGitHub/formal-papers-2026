module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Le Lan, "Series for $1/\pi$ arising
   from Cauchy product", arXiv:2604.03327, https://arxiv.org/abs/2604.03327. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03327.Defs

/-!
# Proof of Lemma 1 via Zeilberger's Telescoping Recurrence

Formalizes Section 2, Lemma 1 (Eq. (2.1)) of Roman Le Lan, *Series for $1/\pi$ arising from
Cauchy product* (`arXiv:2604.03327v2`), proving that for every integer $n \ge 0$,
$$108^n \sum_{k=0}^n \binom{-1/3}{k}\binom{-1/6}{k}\binom{-1/3}{n-k}\binom{-1/6}{n-k}
  = \binom{2n}{n}^2 \binom{3n}{n},$$
together with the Pochhammer conversion
$$\frac{1}{108^n}\binom{2n}{n}^2\binom{3n}{n}
  = \frac{(1/2)_n (1/3)_n (2/3)_n}{n!^3}.$$

## Main declarations

* `Papers.arxiv_2604_03327.zeilberger_recurrence_lemma_one`: the first-order recurrence
  $(n + 1)^3 u_{n+1} - 6(3n + 2)(2n + 1)(3n + 1) u_n = 0$ for
  $u_n = 108^n \mathrm{diagonalBinomCoeff}(n)$.
* `Papers.arxiv_2604_03327.lemma_one`: Lemma 1 (Eq. (2.1)) over $\mathbb{Q}$.
* `Papers.arxiv_2604_03327.lemma_one_real`: Lemma 1 (Eq. (2.1)) over $\mathbb{R}$.
* `Papers.arxiv_2604_03327.central_binom_div_108_pow_eq_pochhammer`: conversion between
  $108^{-n} \binom{2n}{n}^2 \binom{3n}{n}$ and $(1/2)_n (1/3)_n (2/3)_n / n!^3$.

## Source correspondence

Source: `arXiv:2604.03327v2`:
* Lemma 1, Eq. (2.1) (Section 2): `Papers.arxiv_2604_03327.lemma_one`,
  `Papers.arxiv_2604_03327.lemma_one_real`,
  `Papers.arxiv_2604_03327.zeilberger_recurrence_lemma_one`.
* Section 3 (Pochhammer display in the proof of Theorem 1):
  `Papers.arxiv_2604_03327.central_binom_div_108_pow_eq_pochhammer`.
-/

@[expose] public section

namespace Papers.arxiv_2604_03327

open Finset Polynomial
open scoped Nat

/-! ### Zeilberger Telescoping Certificate for Lemma 1 -/

/-- Summand `f₁(n, k) = 108^n * C(-1/3, k) * C(-1/6, k) * C(-1/3, n - k) * C(-1/6, n - k)`
(supported on `k ≤ n`). -/
private noncomputable def summandOne (n k : ℕ) : ℚ :=
  if k ≤ n then
    (108 : ℚ) ^ n * Ring.choose (-1 / 3 : ℚ) k * Ring.choose (-1 / 6 : ℚ) k *
      Ring.choose (-1 / 3 : ℚ) (n - k) * Ring.choose (-1 / 6 : ℚ) (n - k)
  else 0

/-- Zeilberger companion certificate `G₁(n, k)` for `summandOne`. -/
private noncomputable def certOne (n k : ℕ) : ℚ :=
  if k = 0 ∨ n + 1 < k then 0
  else
    6 * (2 * (k : ℚ) - 3 * (n : ℚ) - 3) * 18 * (108 : ℚ) ^ n *
      (-1 / 3 - ((k - 1 : ℕ) : ℚ)) * (-1 / 6 - ((k - 1 : ℕ) : ℚ)) *
      Ring.choose (-1 / 3 : ℚ) (k - 1) * Ring.choose (-1 / 6 : ℚ) (k - 1) *
      Ring.choose (-1 / 3 : ℚ) (n + 1 - k) * Ring.choose (-1 / 6 : ℚ) (n + 1 - k)

private lemma certOne_zero (n : ℕ) : certOne n 0 = 0 := by
  simp [certOne]

private lemma certOne_add_two (n : ℕ) : certOne n (n + 2) = 0 := by
  simp [certOne]

private lemma zeilberger_pointwise_lemma_one (n k : ℕ) (hk : k ≤ n + 1) :
    ((n : ℚ) + 1) ^ 3 * summandOne (n + 1) k -
      6 * (3 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) * (3 * (n : ℚ) + 1) * summandOne n k =
    certOne n (k + 1) - certOne n k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rcases n with _ | n
    · simp [summandOne, certOne]
      norm_num
    · have hs1 : summandOne (n + 2) 0 =
          (108 : ℚ) ^ (n + 2) * Ring.choose (-1 / 3 : ℚ) (n + 2) *
            Ring.choose (-1 / 6 : ℚ) (n + 2) := by
        simp [summandOne]
      have hs0 : summandOne (n + 1) 0 =
          (108 : ℚ) ^ (n + 1) * Ring.choose (-1 / 3 : ℚ) (n + 1) *
            Ring.choose (-1 / 6 : ℚ) (n + 1) := by
        simp [summandOne]
      have hc1 : certOne (n + 1) 1 =
          6 * (2 * (1 : ℚ) - 3 * ((n + 1 : ℕ) : ℚ) - 3) * 18 * (108 : ℚ) ^ (n + 1) *
            (-1 / 3) * (-1 / 6) *
            Ring.choose (-1 / 3 : ℚ) (n + 1) * Ring.choose (-1 / 6 : ℚ) (n + 1) := by
        simp [certOne]
      rw [hs1, hs0, hc1, certOne_zero,
        rat_choose_succ (-1 / 3 : ℚ) (n + 1), rat_choose_succ (-1 / 6 : ℚ) (n + 1), pow_succ]
      have hn2 : ((n + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hn2]
      ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk0
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hmn
    · have hs1 : summandOne (m + 1) (m + 1) =
          (108 : ℚ) ^ (m + 1) * Ring.choose (-1 / 3 : ℚ) (m + 1) *
            Ring.choose (-1 / 6 : ℚ) (m + 1) := by
        simp [summandOne]
      have hs0 : summandOne m (m + 1) = 0 := by simp [summandOne]
      have hc2 : certOne m (m + 2) = 0 := by simp [certOne]
      have hc1 : certOne m (m + 1) =
          6 * (2 * ((m + 1 : ℕ) : ℚ) - 3 * (m : ℚ) - 3) * 18 * (108 : ℚ) ^ m *
            (-1 / 3 - (m : ℚ)) * (-1 / 6 - (m : ℚ)) *
            Ring.choose (-1 / 3 : ℚ) m * Ring.choose (-1 / 6 : ℚ) m := by
        simp [certOne]
      rw [hs1, hs0, hc2, hc1,
        rat_choose_succ (-1 / 3 : ℚ) m, rat_choose_succ (-1 / 6 : ℚ) m, pow_succ]
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hm1]
      ring
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hmn
      have hs1 : summandOne (m + r + 2) (m + 1) =
          (108 : ℚ) ^ (m + r + 2) * Ring.choose (-1 / 3 : ℚ) (m + 1) *
            Ring.choose (-1 / 6 : ℚ) (m + 1) *
            Ring.choose (-1 / 3 : ℚ) (r + 1) * Ring.choose (-1 / 6 : ℚ) (r + 1) := by
        have hle : m + 1 ≤ m + r + 2 := by omega
        have hsub : m + r + 2 - (m + 1) = r + 1 := by omega
        simp [summandOne, hle, hsub]
      have hs0 : summandOne (m + r + 1) (m + 1) =
          (108 : ℚ) ^ (m + r + 1) * Ring.choose (-1 / 3 : ℚ) (m + 1) *
            Ring.choose (-1 / 6 : ℚ) (m + 1) *
            Ring.choose (-1 / 3 : ℚ) r * Ring.choose (-1 / 6 : ℚ) r := by
        have hle : m + 1 ≤ m + r + 1 := by omega
        have hsub : m + r + 1 - (m + 1) = r := by omega
        simp [summandOne, hle, hsub]
      have hc2 : certOne (m + r + 1) (m + 2) =
          6 * (2 * ((m + 2 : ℕ) : ℚ) - 3 * ((m + r + 1 : ℕ) : ℚ) - 3) * 18 *
            (108 : ℚ) ^ (m + r + 1) *
            (-1 / 3 - ((m + 1 : ℕ) : ℚ)) * (-1 / 6 - ((m + 1 : ℕ) : ℚ)) *
            Ring.choose (-1 / 3 : ℚ) (m + 1) * Ring.choose (-1 / 6 : ℚ) (m + 1) *
            Ring.choose (-1 / 3 : ℚ) r * Ring.choose (-1 / 6 : ℚ) r := by
        have hsub : m + r + 1 + 1 - (m + 2) = r := by omega
        simp [certOne, hsub]
      have hc1 : certOne (m + r + 1) (m + 1) =
          6 * (2 * ((m + 1 : ℕ) : ℚ) - 3 * ((m + r + 1 : ℕ) : ℚ) - 3) * 18 *
            (108 : ℚ) ^ (m + r + 1) *
            (-1 / 3 - (m : ℚ)) * (-1 / 6 - (m : ℚ)) *
            Ring.choose (-1 / 3 : ℚ) m * Ring.choose (-1 / 6 : ℚ) m *
            Ring.choose (-1 / 3 : ℚ) (r + 1) * Ring.choose (-1 / 6 : ℚ) (r + 1) := by
        have hsub : m + r + 1 + 1 - (m + 1) = r + 1 := by omega
        simp [certOne, hsub]
        omega
      rw [hs1, hs0, hc2, hc1, pow_succ,
        rat_choose_succ (-1 / 3 : ℚ) m, rat_choose_succ (-1 / 6 : ℚ) m,
        rat_choose_succ (-1 / 3 : ℚ) r, rat_choose_succ (-1 / 6 : ℚ) r]
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hr1 : ((r : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hm1, hr1]
      ring

/-- **Zeilberger recurrence for Lemma 1** (Section 2, line 88 of `arXiv:2604.03327`):
for `u_n = 108^n * diagonalBinomCoeff n`,
`(n + 1)^3 * u_{n + 1} - 6 * (3n + 2) * (2n + 1) * (3n + 1) * u_n = 0`. -/
theorem zeilberger_recurrence_lemma_one (n : ℕ) :
    ((n : ℚ) + 1) ^ 3 * ((108 : ℚ) ^ (n + 1) * diagonalBinomCoeff (n + 1)) -
      6 * (3 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) * (3 * (n : ℚ) + 1) *
        ((108 : ℚ) ^ n * diagonalBinomCoeff n) = 0 := by
  have hsum :
      ∑ k ∈ Finset.range (n + 2),
        (((n : ℚ) + 1) ^ 3 * summandOne (n + 1) k -
          6 * (3 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) * (3 * (n : ℚ) + 1) * summandOne n k) = 0 := by
    calc
      ∑ k ∈ Finset.range (n + 2),
          (((n : ℚ) + 1) ^ 3 * summandOne (n + 1) k -
            6 * (3 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) * (3 * (n : ℚ) + 1) * summandOne n k)
        = ∑ k ∈ Finset.range (n + 2), (certOne n (k + 1) - certOne n k) :=
          Finset.sum_congr rfl fun k hk ↦
            zeilberger_pointwise_lemma_one n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = certOne n (n + 2) - certOne n 0 := Finset.sum_range_sub (certOne n) (n + 2)
      _ = 0 := by rw [certOne_add_two, certOne_zero, sub_self]
  have hs_next : ∑ k ∈ Finset.range (n + 2), summandOne (n + 1) k =
      (108 : ℚ) ^ (n + 1) * diagonalBinomCoeff (n + 1) := by
    rw [diagonalBinomCoeff_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [summandOne, hkn, ↓reduceIte]
    ring
  have hs_curr : ∑ k ∈ Finset.range (n + 2), summandOne n k =
      (108 : ℚ) ^ n * diagonalBinomCoeff n := by
    rw [Finset.sum_range_succ, show summandOne n (n + 1) = 0 by simp [summandOne], add_zero,
      diagonalBinomCoeff_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [summandOne, hkn, ↓reduceIte]
    ring
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs_next, hs_curr] at hsum
  exact hsum

/-! ### Recurrence for $\binom{2n}{n}^2 \binom{3n}{n}$ and Proof of Lemma 1 -/

private lemma central_binom_two_mul_succ (n : ℕ) :
    (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) = 2 * (2 * n + 1) * Nat.choose (2 * n) n := by
  have h1 : Nat.choose (2 * (n + 1)) (n + 1) * (n + 1)! * (n + 1)! = (2 * (n + 1))! := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * (n + 1)) (k := n + 1) (by omega)
    rwa [show 2 * (n + 1) - (n + 1) = n + 1 by omega] at h
  have h0 : Nat.choose (2 * n) n * n ! * n ! = (2 * n)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    rwa [show 2 * n - n = n by omega] at h
  have hfac2 : (2 * (n + 1))! = (2 * n + 2) * (2 * n + 1) * (2 * n)! := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hpos : 0 < (n + 1)! * n ! := Nat.mul_pos (n + 1).factorial_pos n.factorial_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) * ((n + 1)! * n !)
      = Nat.choose (2 * (n + 1)) (n + 1) * (n + 1)! * ((n + 1) * n !) := by ring
    _ = Nat.choose (2 * (n + 1)) (n + 1) * (n + 1)! * (n + 1)! := by rw [← Nat.factorial_succ]
    _ = (2 * (n + 1))! := h1
    _ = (2 * n + 2) * (2 * n + 1) * (2 * n)! := hfac2
    _ = 2 * (2 * n + 1) * (n + 1) * (2 * n)! := by ring
    _ = 2 * (2 * n + 1) * (n + 1) * (Nat.choose (2 * n) n * n ! * n !) := by rw [h0]
    _ = 2 * (2 * n + 1) * Nat.choose (2 * n) n * (((n + 1) * n !) * n !) := by ring
    _ = 2 * (2 * n + 1) * Nat.choose (2 * n) n * ((n + 1)! * n !) := by rw [← Nat.factorial_succ]

private lemma central_binom_three_mul_succ (n : ℕ) :
    2 * (n + 1) * (2 * n + 1) * Nat.choose (3 * (n + 1)) (n + 1) =
      3 * (3 * n + 1) * (3 * n + 2) * Nat.choose (3 * n) n := by
  have h1 : Nat.choose (3 * (n + 1)) (n + 1) * (n + 1)! * (2 * n + 2)! = (3 * (n + 1))! := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 3 * (n + 1)) (k := n + 1) (by omega)
    rwa [show 3 * (n + 1) - (n + 1) = 2 * n + 2 by omega] at h
  have h0 : Nat.choose (3 * n) n * n ! * (2 * n)! = (3 * n)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 3 * n) (k := n) (by omega)
    rwa [show 3 * n - n = 2 * n by omega] at h
  have hfac3 : (3 * (n + 1))! = (3 * n + 3) * (3 * n + 2) * (3 * n + 1) * (3 * n)! := by
    rw [show 3 * (n + 1) = (3 * n + 2) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ]
    ring
  have hfac2 : (2 * n + 2)! = (2 * n + 2) * (2 * n + 1) * (2 * n)! := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hpos : 0 < (n + 1)! * (2 * n + 2)! :=
    Nat.mul_pos (n + 1).factorial_pos (2 * n + 2).factorial_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    2 * (n + 1) * (2 * n + 1) * Nat.choose (3 * (n + 1)) (n + 1) * ((n + 1)! * (2 * n + 2)!)
      = 2 * (n + 1) * (2 * n + 1) *
          (Nat.choose (3 * (n + 1)) (n + 1) * (n + 1)! * (2 * n + 2)!) := by ring
    _ = 2 * (n + 1) * (2 * n + 1) * (3 * (n + 1))! := by rw [h1]
    _ = 2 * (n + 1) * (2 * n + 1) * ((3 * n + 3) * (3 * n + 2) * (3 * n + 1) * (3 * n)!) := by
          rw [hfac3]
    _ = 3 * (3 * n + 1) * (3 * n + 2) * ((n + 1) * ((2 * n + 2) * (2 * n + 1) * (3 * n)!)) := by
          ring
    _ = 3 * (3 * n + 1) * (3 * n + 2) *
          ((n + 1) * ((2 * n + 2) * (2 * n + 1) * (Nat.choose (3 * n) n * n ! * (2 * n)!))) := by
          rw [h0]
    _ = 3 * (3 * n + 1) * (3 * n + 2) * Nat.choose (3 * n) n *
          (((n + 1) * n !) * ((2 * n + 2) * (2 * n + 1) * (2 * n)!)) := by ring
    _ = 3 * (3 * n + 1) * (3 * n + 2) * Nat.choose (3 * n) n * ((n + 1)! * (2 * n + 2)!) := by
          rw [← Nat.factorial_succ, ← hfac2]

private lemma central_binom_product_recurrence (n : ℕ) :
    ((n : ℚ) + 1) ^ 3 *
      ((Nat.choose (2 * (n + 1)) (n + 1) : ℚ) ^ 2 * (Nat.choose (3 * (n + 1)) (n + 1) : ℚ)) =
    6 * (3 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) * (3 * (n : ℚ) + 1) *
      ((Nat.choose (2 * n) n : ℚ) ^ 2 * (Nat.choose (3 * n) n : ℚ)) := by
  have h2 : ((n : ℚ) + 1) * (Nat.choose (2 * (n + 1)) (n + 1) : ℚ) =
      2 * (2 * (n : ℚ) + 1) * (Nat.choose (2 * n) n : ℚ) := by
    exact_mod_cast central_binom_two_mul_succ n
  have h3 : 2 * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) * (Nat.choose (3 * (n + 1)) (n + 1) : ℚ) =
      3 * (3 * (n : ℚ) + 1) * (3 * (n : ℚ) + 2) * (Nat.choose (3 * n) n : ℚ) := by
    exact_mod_cast central_binom_three_mul_succ n
  have h2n1 : 2 * (2 * (n : ℚ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ h2n1
  calc
    2 * (2 * (n : ℚ) + 1) *
        (((n : ℚ) + 1) ^ 3 *
          ((Nat.choose (2 * (n + 1)) (n + 1) : ℚ) ^ 2 * (Nat.choose (3 * (n + 1)) (n + 1) : ℚ)))
      = (((n : ℚ) + 1) * (Nat.choose (2 * (n + 1)) (n + 1) : ℚ)) ^ 2 *
          (2 * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) * (Nat.choose (3 * (n + 1)) (n + 1) : ℚ)) := by
          ring
    _ = (2 * (2 * (n : ℚ) + 1) * (Nat.choose (2 * n) n : ℚ)) ^ 2 *
          (3 * (3 * (n : ℚ) + 1) * (3 * (n : ℚ) + 2) * (Nat.choose (3 * n) n : ℚ)) := by
          rw [h2, h3]
    _ = 2 * (2 * (n : ℚ) + 1) *
          (6 * (3 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) * (3 * (n : ℚ) + 1) *
            ((Nat.choose (2 * n) n : ℚ) ^ 2 * (Nat.choose (3 * n) n : ℚ))) := by
          ring

/-- **Lemma 1** (Eq. (2.1), Section 2 of `arXiv:2604.03327`) over `ℚ`:
for every `n : ℕ`, `108^n * diagonalBinomCoeff n = C(2n, n)^2 * C(3n, n)`. -/
theorem lemma_one (n : ℕ) :
    (108 : ℚ) ^ n * diagonalBinomCoeff n =
      (Nat.choose (2 * n) n : ℚ) ^ 2 * (Nat.choose (3 * n) n : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn1 : ((n : ℚ) + 1) ^ 3 ≠ 0 := by positivity
    apply mul_left_cancel₀ hn1
    have hrec := zeilberger_recurrence_lemma_one n
    have hrhs := central_binom_product_recurrence n
    rw [ih] at hrec
    linarith

/-- **Lemma 1** (Eq. (2.1), Section 2 of `arXiv:2604.03327`) over `ℝ`:
for every `n : ℕ`, `108^n * (diagonalBinomCoeff n : ℝ) = C(2n, n)^2 * C(3n, n)`. -/
theorem lemma_one_real (n : ℕ) :
    (108 : ℝ) ^ n * (diagonalBinomCoeff n : ℝ) =
      (Nat.choose (2 * n) n : ℝ) ^ 2 * (Nat.choose (3 * n) n : ℝ) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (lemma_one n)
  push_cast at h
  exact h

/-! ### Pochhammer Conversion for Section 3 -/

/-- Conversion between `C(2n, n)^2 * C(3n, n) / 108^n` and
`(1/2)_n * (1/3)_n * (2/3)_n / n!^3` (Section 3, Pochhammer display in the proof of Theorem 1). -/
theorem central_binom_div_108_pow_eq_pochhammer (n : ℕ) :
    ((Nat.choose (2 * n) n : ℝ) ^ 2 * (Nat.choose (3 * n) n : ℝ)) / (108 : ℝ) ^ n =
      (ascPochhammer ℝ n).eval (1 / 2) * (ascPochhammer ℝ n).eval (1 / 3) *
        (ascPochhammer ℝ n).eval (2 / 3) / ((n ! : ℝ) ^ 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec := congrArg (Rat.cast : ℚ → ℝ) (central_binom_product_recurrence n)
    push_cast at hrec
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hfact : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have h108 : (108 : ℝ) ^ n ≠ 0 := by positivity
    have hstep :
        ((Nat.choose (2 * (n + 1)) (n + 1) : ℝ) ^ 2 *
          (Nat.choose (3 * (n + 1)) (n + 1) : ℝ)) / (108 : ℝ) ^ (n + 1) =
        (((n : ℝ) + 1 / 2) * ((n : ℝ) + 1 / 3) * ((n : ℝ) + 2 / 3) / ((n : ℝ) + 1) ^ 3) *
          (((Nat.choose (2 * n) n : ℝ) ^ 2 * (Nat.choose (3 * n) n : ℝ)) / (108 : ℝ) ^ n) := by
      have hdiv :
          ((Nat.choose (2 * (n + 1)) (n + 1) : ℝ) ^ 2 *
            (Nat.choose (3 * (n + 1)) (n + 1) : ℝ)) =
          (6 * (3 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * (3 * (n : ℝ) + 1) *
            ((Nat.choose (2 * n) n : ℝ) ^ 2 * (Nat.choose (3 * n) n : ℝ))) /
            ((n : ℝ) + 1) ^ 3 := by
        rw [eq_div_iff (pow_ne_zero 3 hn1)]
        linarith
      rw [hdiv, pow_succ (108 : ℝ) n]
      field_simp [hn1, h108]
      ring
    rw [hstep, ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hn1, hfact]
    ring

end Papers.arxiv_2604_03327
