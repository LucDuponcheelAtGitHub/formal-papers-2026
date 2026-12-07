module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Wenqiang Xu, "Escaping Chaos in Random
   Multiplicative Functions", arXiv:2605.21737v2, https://arxiv.org/abs/2605.21737v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SmoothNumbers.Rankin
public import Mathlib.Data.Multiset.AddSub

import PaperLib.NumberTheory.ArithmeticFunction.DivisorOrder
import Mathlib.Data.List.Permutation

/-!
# Smooth Factorizations, Multiplicative Pair Quadruples, and Divisor Bounds

This module formalizes the smooth-number counting, diagonal prime-shell decay, multiplicative
energy quadruple structure, and divisor-bound cardinality estimates used in Section 2 of
Max Wenqiang Xu, "Escaping Chaos in Random Multiplicative Functions" (arXiv:2605.21737v2):

1. **Smooth factorization bijection and diagonal Rankin decay**:
   For a prime $p$, the shell `maxPrimeFacShell N p` of integers $n \in [2, N]$ with greatest prime
   factor $p$ bijects via $m \mapsto p m$ with $p$-smooth positive integers up to $N / p$. Combining
   the trivial tail bound $|S| \le N / p$ for large $p \ge K$ with Rankin's estimate for small
   $p < K$ yields $\sum_{p \le N} |\mathrm{shell}(N, p)|^2 / N^2 \to 0$ as $N \to \infty$, and
   likewise for distinct pairs in $[2, N]^2$ sharing their greatest prime factor.
2. **Multiplicative energy quadruples**:
   Definitions and nested-sum identities for the quadruple sets `crossTuples N`, `lindTuples N`,
   `crossDiagTuples N`, `crossOffTuples N`, and `lindOffTuples N`, proof that all coordinates of
   `crossTuples N` are at least $2$, characterization of `crossDiagTuples N` via equality of pairs
   $\{n_1, n_2\} = \{m_1, m_2\}$, and $o(N^2)$ decay of `(crossDiagTuples N).card`.
3. **Collision structure, pairing rigidity, and subpolynomial divisor bounds**:
   Trichotomy for `crossOffTuples N` (four distinct entries, or $n_1 = n_2$ with three distinct
   values, or $m_1 = m_2$ with three distinct values), pairing rigidity under
   `IsPairedQuadruples` (multiset equality with multiplicity $\le 24$ in the 4-distinct case, and
   support inclusion with multiplicity $\le 81$ in the 3-distinct case), and subpolynomial
   cardinality bounds $O_\varepsilon(N^{2 + \varepsilon})$ and $O_\varepsilon(N^{1 + \varepsilon})$
   via the maximal order of the divisor function.

## Main declarations

- `maxPrimeFacShell`, `card_maxPrimeFacShell_eq_smoothUpToReal`,
  `tendsto_sum_sq_card_maxPrimeFacShell_div_sq`, `sum_card_maxPrimeFacShell_sq_eq`,
  `card_maxPrimeFac_pairs_ne_div_sq_tendsto_zero`
- `crossTuples`, `lindTuples`, `crossDiagTuples`, `crossOffTuples`, `lindOffTuples`,
  `two_le_of_mem_crossTuples`, `mem_crossDiagTuples_iff_set_eq`,
  `mem_lindTuples_of_mem_crossDiagTuples`, `sum_crossTuples_eq_nested`,
  `sum_lindTuples_eq_nested`, `card_crossDiagTuples_le`, `tendsto_card_crossDiagTuples_div_sq`
- `tupleMultiset`, `crossOffTuples_distinct_dichotomy`, `IsPairedQuadruples`,
  `paired_of_nodup_eq_multiset`, `card_filter_multiset_eq_le`, `paired_of_card_three_subset`,
  `card_crossOffTuples_fourDistinct_le`, `card_crossOffTuples_threeDistinct_le`

## Source correspondence

Corresponds to Section 2 (Proof of Theorem 2: multiplicative-energy sums, diagonal prime-shell
estimates, collision-type dichotomy, and divisor-bound counts) of arXiv:2605.21737v2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_21737

/-! ### Smooth Factorization Shells and Diagonal Rankin Decay -/

section SmoothPrimeShells

/-- The finite set of integers $n \in [2, N]$ whose greatest prime factor equals $p$. -/
def maxPrimeFacShell (N p : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter fun n ↦ n.maxPrimeFac = p

/-- Explicit definition of `maxPrimeFacShell`. -/
theorem maxPrimeFacShell_def (N p : ℕ) :
    maxPrimeFacShell N p = (Finset.Icc 2 N).filter fun n ↦ n.maxPrimeFac = p := by
  rfl

/-- Membership characterization for `maxPrimeFacShell`: `n ∈ maxPrimeFacShell N p` if and only
if `2 ≤ n ≤ N` and `n.maxPrimeFac = p`. -/
@[simp, grind =]
theorem mem_maxPrimeFacShell {N p n : ℕ} :
    n ∈ maxPrimeFacShell N p ↔ 2 ≤ n ∧ n ≤ N ∧ n.maxPrimeFac = p := by
  simp [maxPrimeFacShell, and_assoc]

/-- Smooth factorization bijection: for any prime `p` and bound `N`, the map `m ↦ p * m` gives
a bijection from `Nat.smoothUpToReal ((N : ℝ) / p) p` onto `maxPrimeFacShell N p`, so their
cardinalities coincide. -/
theorem card_maxPrimeFacShell_eq_smoothUpToReal {N p : ℕ} (hp : p.Prime) :
    (maxPrimeFacShell N p).card = (Nat.smoothUpToReal ((N : ℝ) / p) p).card := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  symm
  refine Finset.card_bij (fun m _ ↦ p * m) (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ ?_)
    (fun n hn ↦ ?_)
  · rw [Nat.mem_smoothUpToReal_iff_maxPrimeFac_le hp1] at hm
    rcases hm with ⟨hm1, hmN, hmp⟩
    have hm_le_p : m.maxPrimeFac ≤ p := by exact_mod_cast hmp
    have hpm_le_N : p * m ≤ N := by
      have hreal : (p : ℝ) * m ≤ N := by
        simpa [mul_comm] using (le_div_iff₀ hp_pos).mp hmN
      exact_mod_cast hreal
    rw [mem_maxPrimeFacShell]
    refine ⟨?_, hpm_le_N, ?_⟩
    · have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    · rw [Nat.maxPrimeFac_mul hp.ne_zero (by omega), hp.maxPrimeFac_eq_self, max_eq_left hm_le_p]
  · exact Nat.mul_left_cancel hp.pos h
  · rw [mem_maxPrimeFacShell] at hn
    rcases hn with ⟨hn2, hnN, hnp⟩
    have hpdvd : p ∣ n := hnp ▸ Nat.maxPrimeFac_dvd
    refine ⟨n / p, ?_, Nat.mul_div_cancel' hpdvd⟩
    rw [Nat.mem_smoothUpToReal_iff_maxPrimeFac_le hp1]
    have hmul_eq : p * (n / p) = n := Nat.mul_div_cancel' hpdvd
    have hm1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp.pos
    have hm_le : ((n / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
      rw [le_div_iff₀ hp_pos, mul_comm]
      exact_mod_cast (hmul_eq.le.trans hnN)
    have hmp : (n / p).maxPrimeFac ≤ p := by
      rcases eq_or_ne (n / p) 1 with h1 | hne1
      · rw [h1, Nat.maxPrimeFac_one]
        exact hp.one_lt.le
      · have hm_gt : 1 < n / p := by omega
        have hq_prime : (n / p).maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt hm_gt
        have hq_dvd : (n / p).maxPrimeFac ∣ n :=
          (Nat.maxPrimeFac_dvd).trans (Nat.div_dvd_of_dvd hpdvd)
        exact (Nat.le_maxPrimeFac (by omega) hq_prime hq_dvd).trans hnp.le
    exact ⟨hm1, hm_le, by exact_mod_cast hmp⟩

/-- Trivial quotient upper bound: for any prime `p`, `(maxPrimeFacShell N p).card ≤ N / p`. -/
theorem card_maxPrimeFacShell_le_div {N p : ℕ} (hp : p.Prime) :
    (maxPrimeFacShell N p).card ≤ N / p := by
  have hsub : Nat.smoothUpToReal ((N : ℝ) / p) p ⊆ Finset.Icc 1 (N / p) := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    intro m hm
    rw [Nat.mem_smoothUpToReal_iff_maxPrimeFac_le hp1] at hm
    rw [Finset.mem_Icc]
    refine ⟨hm.1, ?_⟩
    have hreal : (m : ℝ) * p ≤ N := (le_div_iff₀ hp_pos).mp hm.2.1
    have hnat : m * p ≤ N := by exact_mod_cast hreal
    exact (Nat.le_div_iff_mul_le hp.pos).mpr hnat
  calc
    (maxPrimeFacShell N p).card = (Nat.smoothUpToReal ((N : ℝ) / p) p).card :=
      card_maxPrimeFacShell_eq_smoothUpToReal hp
    _ ≤ (Finset.Icc 1 (N / p)).card := Finset.card_le_card hsub
    _ = N / p := by simp

/-- Real-valued quotient bound `((maxPrimeFacShell N p).card : ℝ) ≤ (N : ℝ) / p` for prime `p`. -/
theorem card_maxPrimeFacShell_cast_le {N p : ℕ} (hp : p.Prime) :
    ((maxPrimeFacShell N p).card : ℝ) ≤ (N : ℝ) / p := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hle : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
    rw [le_div_iff₀ hp_pos]
    exact_mod_cast Nat.div_mul_le_self N p
  exact (Nat.cast_le.mpr (card_maxPrimeFacShell_le_div hp)).trans hle

private lemma sum_Ico_sub_eq (a b : ℕ) (g : ℕ → ℝ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (g (k + 1) - g k) = g b - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

private lemma sum_primesLE_filter_ge_inv_sq_le (K N : ℕ) (hK : 2 ≤ K) :
    ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬ p < K), 1 / (p : ℝ) ^ 2 ≤
      1 / ((K - 1 : ℕ) : ℝ) := by
  have hK1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < K - 1)
  by_cases hKN : N < K
  · have hfilt : (Nat.primesLE N).filter (fun p ↦ ¬ p < K) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hpN, _⟩, hpK⟩
      omega
    rw [hfilt, Finset.sum_empty]
    positivity
  · have hK1N : K - 1 ≤ N := by omega
    let g : ℕ → ℝ := fun m ↦ -(1 / (m : ℝ))
    have himg : ((Nat.primesLE N).filter (fun p ↦ ¬ p < K)).image (· - 1) ⊆
        Finset.Ico (K - 1) N := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
      rw [Finset.mem_filter, Nat.mem_primesLE] at hp
      rw [Finset.mem_Ico]
      omega
    have hsum_img :
        ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬ p < K), 1 / (p : ℝ) ^ 2 =
          ∑ m ∈ ((Nat.primesLE N).filter (fun p ↦ ¬ p < K)).image (· - 1),
            1 / (((m + 1 : ℕ) : ℝ) ^ 2) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_filter] at hp
        have hp1 : 1 ≤ p := by omega
        rw [Nat.sub_add_cancel hp1]
      · intro p₁ hp₁ p₂ hp₂ hEq
        dsimp only at hEq
        rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
        have hp₁K : K ≤ p₁ := Nat.le_of_not_lt hp₁.2
        have hp₂K : K ≤ p₂ := Nat.le_of_not_lt hp₂.2
        omega
    have hbij : ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬ p < K), 1 / (p : ℝ) ^ 2 ≤
        ∑ m ∈ Finset.Ico (K - 1) N, 1 / (((m + 1 : ℕ) : ℝ) ^ 2) := by
      rw [hsum_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ ↦ by positivity)
    have hstep : ∑ m ∈ Finset.Ico (K - 1) N, 1 / (((m + 1 : ℕ) : ℝ) ^ 2) ≤
        ∑ m ∈ Finset.Ico (K - 1) N, (g (m + 1) - g m) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hdiff : g (m + 1) - g m = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
        dsimp [g]
        field_simp [hm_pos.ne', hm1_pos.ne']
        push_cast
        ring
      rw [hdiff]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      rw [sq]
      exact mul_le_mul_of_nonneg_right hle hm1_pos.le
    calc
      ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬ p < K), 1 / (p : ℝ) ^ 2
        ≤ ∑ m ∈ Finset.Ico (K - 1) N, 1 / (((m + 1 : ℕ) : ℝ) ^ 2) := hbij
      _ ≤ ∑ m ∈ Finset.Ico (K - 1) N, (g (m + 1) - g m) := hstep
      _ = g N - g (K - 1) := sum_Ico_sub_eq (K - 1) N g hK1N
      _ = 1 / ((K - 1 : ℕ) : ℝ) - 1 / (N : ℝ) := by dsimp [g]; ring
      _ ≤ 1 / ((K - 1 : ℕ) : ℝ) := by
        have hNnn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
        linarith

private lemma sum_primesLE_lt_sq_card_le (K N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ (Nat.primesLE N).filter (· < K), ((maxPrimeFacShell N p).card : ℝ) ^ 2 ≤
      (K : ℝ) * (∏ q ∈ Nat.primesLE K, (1 - (q : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) ^ 2 * (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  set CK : ℝ := ∏ q ∈ Nat.primesLE K, (1 - (q : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  have hCK_nn : 0 ≤ CK := Finset.prod_nonneg fun q hq ↦ by
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).two_le
    have hq_lt : (q : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
    exact (inv_pos.mpr (by linarith)).le
  have hterm : ∀ p ∈ (Nat.primesLE N).filter (· < K),
      ((maxPrimeFacShell N p).card : ℝ) ^ 2 ≤ CK ^ 2 * (N : ℝ) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp.1
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp_prime.one_lt.le
    have hp_pos : (0 : ℝ) < p := by linarith
    have hrankin := Nat.card_smoothUpToReal_le (div_nonneg hN_pos.le hp_pos.le) hp_pos.le
      (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Nat.floor_natCast] at hrankin
    have hrpow_le : ((N : ℝ) / p) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (div_nonneg hN_pos.le hp_pos.le) (div_le_self hN_pos.le hp1) (by norm_num)
    have hprod_nn : 0 ≤ ∏ q ∈ Nat.primesLE p, (1 - (q : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
      Finset.prod_nonneg fun q hq ↦ by
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).two_le
        have hq_lt : (q : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
        exact (inv_pos.mpr (by linarith)).le
    have hprod_le : ∏ q ∈ Nat.primesLE p, (1 - (q : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ CK := by
      refine Finset.prod_le_prod_of_subset_of_one_le₀ (Nat.primesLE_mono hp.2.le)
        (fun q hq ↦ ?_) (fun q hq _ ↦ ?_)
      · have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).two_le
        have hq_lt : (q : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
        exact (inv_pos.mpr (by linarith)).le
      · have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).two_le
        have hq_pos : 0 < (q : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
        have hq_lt : (q : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
        exact (one_le_inv₀ (by linarith)).mpr (by linarith)
    have hcard_le : ((maxPrimeFacShell N p).card : ℝ) ≤ CK * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [card_maxPrimeFacShell_eq_smoothUpToReal hp_prime]
      calc
        ((Nat.smoothUpToReal ((N : ℝ) / p) p).card : ℝ)
          ≤ ((N : ℝ) / p) ^ (1 / 2 : ℝ) *
              ∏ q ∈ Nat.primesLE p, (1 - (q : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := hrankin
        _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * CK :=
            mul_le_mul hrpow_le hprod_le hprod_nn (by positivity)
        _ = CK * (N : ℝ) ^ (1 / 2 : ℝ) := mul_comm _ _
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le 2
    have hN_sq : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
      norm_num
    rwa [mul_pow, hN_sq] at hsq
  have hcard_le_K : ((Nat.primesLE N).filter (· < K)).card ≤ K := by
    have hsub : (Nat.primesLE N).filter (· < K) ⊆ Finset.range K :=
      fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hsub
  calc
    ∑ p ∈ (Nat.primesLE N).filter (· < K), ((maxPrimeFacShell N p).card : ℝ) ^ 2
      ≤ ∑ _p ∈ (Nat.primesLE N).filter (· < K), (CK ^ 2 * (N : ℝ)) := Finset.sum_le_sum hterm
    _ = (((Nat.primesLE N).filter (· < K)).card : ℝ) * (CK ^ 2 * (N : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K : ℝ) * (CK ^ 2 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le_K) (by positivity)
    _ = (K : ℝ) * CK ^ 2 * (N : ℝ) := by ring

private lemma sum_primesLE_ge_sq_card_div_le (K N : ℕ) (hK : 2 ≤ K) (hN : 1 ≤ N) :
    (∑ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬ p < K),
        ((maxPrimeFacShell N p).card : ℝ) ^ 2) / (N : ℝ) ^ 2 ≤
      1 / ((K - 1 : ℕ) : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum_le : ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬ p < K),
      ((maxPrimeFacShell N p).card : ℝ) ^ 2 ≤
      (N : ℝ) ^ 2 * ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬ p < K), 1 / (p : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp.1
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _)
      (card_maxPrimeFacShell_cast_le (N := N) hp_prime) 2
    have hdiv_sq : ((N : ℝ) / p) ^ 2 = (N : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) := by ring
    exact hsq.trans_eq hdiv_sq
  calc
    (∑ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬ p < K),
        ((maxPrimeFacShell N p).card : ℝ) ^ 2) / (N : ℝ) ^ 2
      ≤ ((N : ℝ) ^ 2 * ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬ p < K), 1 / (p : ℝ) ^ 2) /
          (N : ℝ) ^ 2 := by gcongr
    _ = ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬ p < K), 1 / (p : ℝ) ^ 2 := by
        field_simp [hN_pos.ne']
    _ ≤ 1 / ((K - 1 : ℕ) : ℝ) := sum_primesLE_filter_ge_inv_sq_le K N hK

/-- Rankin $o(N^2)$ bound for the diagonal prime-shell sum:
$\frac{1}{N^2} \sum_{p \le N} |\mathrm{maxPrimeFacShell}(N, p)|^2 \to 0$ as $N \to \infty$. -/
theorem tendsto_sum_sq_card_maxPrimeFacShell_div_sq :
    Filter.Tendsto
      (fun N : ℕ ↦ (∑ p ∈ Nat.primesLE N, ((maxPrimeFacShell N p).card : ℝ) ^ 2) / (N : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  let K : ℕ := max (m + 1) 1 + 1
  have hK2 : 2 ≤ K := by dsimp [K]; omega
  have hK1_lt : 1 / ((K - 1 : ℕ) : ℝ) < ε / 2 := by
    have hle : m + 1 ≤ K - 1 := by dsimp [K]; omega
    have h1 : 1 / ((K - 1 : ℕ) : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hle)
    exact h1.trans_lt (by simpa using hm)
  let CK : ℝ := ∏ q ∈ Nat.primesLE K, (1 - (q : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((K : ℝ) * CK ^ 2 / (ε / 2))
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
  have hN_gt : (K : ℝ) * CK ^ 2 / (ε / 2) < N :=
    hN₀.trans_le (by exact_mod_cast (le_max_left N₀ 1).trans hN)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hsplit : ∑ p ∈ Nat.primesLE N, ((maxPrimeFacShell N p).card : ℝ) ^ 2 =
      ∑ p ∈ (Nat.primesLE N).filter (· < K), ((maxPrimeFacShell N p).card : ℝ) ^ 2 +
        ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬ p < K),
          ((maxPrimeFacShell N p).card : ℝ) ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not (Nat.primesLE N) (· < K) _).symm
  have hsmall_div : (∑ p ∈ (Nat.primesLE N).filter (· < K),
      ((maxPrimeFacShell N p).card : ℝ) ^ 2) / (N : ℝ) ^ 2 < ε / 2 := by
    have h1 := div_le_div_of_nonneg_right (sum_primesLE_lt_sq_card_le K N hN1)
      (sq_nonneg (N : ℝ))
    have h2 : ((K : ℝ) * CK ^ 2 * (N : ℝ)) / (N : ℝ) ^ 2 = (K : ℝ) * CK ^ 2 / (N : ℝ) := by
      field_simp [hN_pos.ne']
    have h3 : (K : ℝ) * CK ^ 2 / (N : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hN_pos]
      have hlt := (div_lt_iff₀ (half_pos hε)).mp hN_gt
      linarith
    exact (h1.trans_eq h2).trans_lt h3
  have hlarge_div : (∑ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬ p < K),
      ((maxPrimeFacShell N p).card : ℝ) ^ 2) / (N : ℝ) ^ 2 < ε / 2 :=
    (sum_primesLE_ge_sq_card_div_le K N hK2 hN1).trans_lt hK1_lt
  have hnn : 0 ≤ (∑ p ∈ Nat.primesLE N, ((maxPrimeFacShell N p).card : ℝ) ^ 2) / (N : ℝ) ^ 2 :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, hsplit, add_div]
  linarith

/-- Decomposition of pairs `(x, y) ∈ [2, N]^2` with `x.maxPrimeFac = y.maxPrimeFac` into prime
shells `maxPrimeFacShell N p ×ˢ maxPrimeFacShell N p`. -/
theorem sum_card_maxPrimeFacShell_sq_eq (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, ((maxPrimeFacShell N p).card : ℝ) ^ 2 =
      (((Finset.Icc 2 N ×ˢ Finset.Icc 2 N).filter
        (fun xy ↦ xy.1.maxPrimeFac = xy.2.maxPrimeFac)).card : ℝ) := by
  have hpart : (Finset.Icc 2 N ×ˢ Finset.Icc 2 N).filter
      (fun xy ↦ xy.1.maxPrimeFac = xy.2.maxPrimeFac) =
      (Nat.primesLE N).biUnion (fun p ↦ maxPrimeFacShell N p ×ˢ maxPrimeFacShell N p) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_biUnion,
      mem_maxPrimeFacShell, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨hx2, hxN⟩, ⟨hy2, hyN⟩⟩, hxy⟩
      refine ⟨x.maxPrimeFac, ⟨?_, ?_⟩, ⟨hx2, hxN, rfl⟩, ⟨hy2, hyN, hxy.symm⟩⟩
      · exact Nat.maxPrimeFac_le.trans hxN
      · exact Nat.prime_maxPrimeFac_of_one_lt (by omega)
    · rintro ⟨p, _, ⟨hx2, hxN, hxp⟩, ⟨hy2, hyN, hyp⟩⟩
      exact ⟨⟨⟨hx2, hxN⟩, ⟨hy2, hyN⟩⟩, hxp.trans hyp.symm⟩
  have hdisj : Set.PairwiseDisjoint (Nat.primesLE N : Set ℕ)
      fun p ↦ maxPrimeFacShell N p ×ˢ maxPrimeFacShell N p := by
    intro p _ q _ hpq
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hxp hxq
    rw [Finset.mem_product, mem_maxPrimeFacShell] at hxp hxq
    exact hpq (hxp.1.2.2.symm.trans hxq.1.2.2)
  have hnat : ∑ p ∈ Nat.primesLE N, (maxPrimeFacShell N p).card ^ 2 =
      ((Finset.Icc 2 N ×ˢ Finset.Icc 2 N).filter
        (fun xy ↦ xy.1.maxPrimeFac = xy.2.maxPrimeFac)).card := by
    rw [hpart, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.card_product, sq]
  exact_mod_cast hnat

/-- The proportion of distinct pairs `(x, y) ∈ [2, N]^2` sharing the same greatest prime factor
tends to `0` as `N → ∞`. -/
theorem card_maxPrimeFac_pairs_ne_div_sq_tendsto_zero :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 2 N ×ˢ Finset.Icc 2 N).filter
          (fun xy ↦ xy.1 ≠ xy.2 ∧ xy.1.maxPrimeFac = xy.2.maxPrimeFac)).card : ℝ) /
          (N : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_sum_sq_card_maxPrimeFacShell_div_sq (fun N ↦ by positivity) fun N ↦ ?_
  rw [sum_card_maxPrimeFacShell_sq_eq]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun xy hxy ↦ ?_))
    (by positivity)
  rw [Finset.mem_filter] at hxy ⊢
  exact ⟨hxy.1, hxy.2.2⟩

end SmoothPrimeShells

/-! ### Multiplicative Energy Quadruples and Diagonal Energy Decay -/

section MultiplicativeQuadruples

/-- The finite set `crossTuples N` of multiplicative quadruples `((n₁, n₂), (m₁, m₂))` in
`[1, N]^4` satisfying `n₁ * n₂ = m₁ * m₂`, `m₁ ≠ n₁`, `m₂ ≠ n₂`, `m₁.maxPrimeFac = n₁.maxPrimeFac`,
and `m₂.maxPrimeFac = n₂.maxPrimeFac`. -/
def crossTuples (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter fun t ↦
    t.1.1 * t.1.2 = t.2.1 * t.2.2 ∧ t.2.1 ≠ t.1.1 ∧ t.2.2 ≠ t.1.2 ∧
      t.2.1.maxPrimeFac = t.1.1.maxPrimeFac ∧ t.2.2.maxPrimeFac = t.1.2.maxPrimeFac

/-- Explicit definition of `crossTuples`. -/
theorem crossTuples_def (N : ℕ) :
    crossTuples N =
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter fun t ↦
        t.1.1 * t.1.2 = t.2.1 * t.2.2 ∧ t.2.1 ≠ t.1.1 ∧ t.2.2 ≠ t.1.2 ∧
          t.2.1.maxPrimeFac = t.1.1.maxPrimeFac ∧ t.2.2.maxPrimeFac = t.1.2.maxPrimeFac := by
  rfl

/-- Membership characterization for `crossTuples`. -/
@[simp, grind =]
theorem mem_crossTuples {N : ℕ} {t : (ℕ × ℕ) × (ℕ × ℕ)} :
    t ∈ crossTuples N ↔
      (1 ≤ t.1.1 ∧ t.1.1 ≤ N) ∧ (1 ≤ t.1.2 ∧ t.1.2 ≤ N) ∧
      (1 ≤ t.2.1 ∧ t.2.1 ≤ N) ∧ (1 ≤ t.2.2 ∧ t.2.2 ≤ N) ∧
      t.1.1 * t.1.2 = t.2.1 * t.2.2 ∧ t.2.1 ≠ t.1.1 ∧ t.2.2 ≠ t.1.2 ∧
      t.2.1.maxPrimeFac = t.1.1.maxPrimeFac ∧ t.2.2.maxPrimeFac = t.1.2.maxPrimeFac := by
  simp [crossTuples, and_assoc]

/-- The Lindeberg subcollection `lindTuples N` of `crossTuples N` where additionally
`n₁.maxPrimeFac = n₂.maxPrimeFac`. -/
def lindTuples (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (crossTuples N).filter fun t ↦ t.1.1.maxPrimeFac = t.1.2.maxPrimeFac

/-- Explicit definition of `lindTuples`. -/
theorem lindTuples_def (N : ℕ) :
    lindTuples N = (crossTuples N).filter fun t ↦ t.1.1.maxPrimeFac = t.1.2.maxPrimeFac := by
  rfl

/-- Membership characterization for `lindTuples`. -/
@[grind =]
theorem mem_lindTuples {N : ℕ} {t : (ℕ × ℕ) × (ℕ × ℕ)} :
    t ∈ lindTuples N ↔ t ∈ crossTuples N ∧ t.1.1.maxPrimeFac = t.1.2.maxPrimeFac := by
  simp [lindTuples]

/-- The diagonal subcollection `crossDiagTuples N` of `crossTuples N` where `m₁ = n₂` and
`m₂ = n₁`. -/
def crossDiagTuples (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (crossTuples N).filter fun t ↦ t.2.1 = t.1.2 ∧ t.2.2 = t.1.1

/-- Explicit definition of `crossDiagTuples`. -/
theorem crossDiagTuples_def (N : ℕ) :
    crossDiagTuples N = (crossTuples N).filter fun t ↦ t.2.1 = t.1.2 ∧ t.2.2 = t.1.1 := by
  rfl

/-- Membership characterization for `crossDiagTuples`. -/
@[grind =]
theorem mem_crossDiagTuples {N : ℕ} {t : (ℕ × ℕ) × (ℕ × ℕ)} :
    t ∈ crossDiagTuples N ↔ t ∈ crossTuples N ∧ t.2.1 = t.1.2 ∧ t.2.2 = t.1.1 := by
  simp [crossDiagTuples]

/-- The off-diagonal subcollection `crossOffTuples N` of `crossTuples N` where
`¬ (m₁ = n₂ ∧ m₂ = n₁)`. -/
def crossOffTuples (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (crossTuples N).filter fun t ↦ ¬ (t.2.1 = t.1.2 ∧ t.2.2 = t.1.1)

/-- Explicit definition of `crossOffTuples`. -/
theorem crossOffTuples_def (N : ℕ) :
    crossOffTuples N = (crossTuples N).filter fun t ↦ ¬ (t.2.1 = t.1.2 ∧ t.2.2 = t.1.1) := by
  rfl

/-- Membership characterization for `crossOffTuples`. -/
@[grind =]
theorem mem_crossOffTuples {N : ℕ} {t : (ℕ × ℕ) × (ℕ × ℕ)} :
    t ∈ crossOffTuples N ↔ t ∈ crossTuples N ∧ ¬ (t.2.1 = t.1.2 ∧ t.2.2 = t.1.1) := by
  simp [crossOffTuples]

/-- The off-diagonal Lindeberg subcollection `lindOffTuples N` of `lindTuples N` where
`¬ (m₁ = n₂ ∧ m₂ = n₁)`. -/
def lindOffTuples (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (lindTuples N).filter fun t ↦ ¬ (t.2.1 = t.1.2 ∧ t.2.2 = t.1.1)

/-- Explicit definition of `lindOffTuples`. -/
theorem lindOffTuples_def (N : ℕ) :
    lindOffTuples N = (lindTuples N).filter fun t ↦ ¬ (t.2.1 = t.1.2 ∧ t.2.2 = t.1.1) := by
  rfl

/-- Membership characterization for `lindOffTuples`. -/
@[grind =]
theorem mem_lindOffTuples {N : ℕ} {t : (ℕ × ℕ) × (ℕ × ℕ)} :
    t ∈ lindOffTuples N ↔ t ∈ lindTuples N ∧ ¬ (t.2.1 = t.1.2 ∧ t.2.2 = t.1.1) := by
  simp [lindOffTuples]

/-- Inclusion of `lindTuples N` in `crossTuples N`. -/
theorem lindTuples_subset_crossTuples (N : ℕ) : lindTuples N ⊆ crossTuples N :=
  Finset.filter_subset _ _

/-- Inclusion of `lindOffTuples N` in `crossOffTuples N`. -/
theorem lindOffTuples_subset_crossOffTuples (N : ℕ) : lindOffTuples N ⊆ crossOffTuples N := by
  intro t ht
  rw [mem_lindOffTuples, mem_lindTuples] at ht
  exact mem_crossOffTuples.mpr ⟨ht.1.1, ht.2⟩

/-- Disjointness of `crossDiagTuples N` and `crossOffTuples N`. -/
theorem crossDiagTuples_disjoint_crossOffTuples (N : ℕ) :
    Disjoint (crossDiagTuples N) (crossOffTuples N) := by
  rw [Finset.disjoint_left]
  intro t h1 h2
  rw [mem_crossDiagTuples] at h1
  rw [mem_crossOffTuples] at h2
  exact h2.2 h1.2

/-- Partition of `crossTuples N` into `crossDiagTuples N` and `crossOffTuples N`. -/
theorem crossDiagTuples_union_crossOffTuples (N : ℕ) :
    crossDiagTuples N ∪ crossOffTuples N = crossTuples N := by
  ext t
  simp only [Finset.mem_union, mem_crossDiagTuples, mem_crossOffTuples]
  tauto

/-- Every coordinate of a quadruple in `crossTuples N` is at least `2`, because `Nat.maxPrimeFac 1`
equals `1` whereas `m ≠ n` with `m.maxPrimeFac = n.maxPrimeFac` forces both factors to exceed
`1`. -/
theorem two_le_of_mem_crossTuples {N : ℕ} {t : (ℕ × ℕ) × (ℕ × ℕ)} (ht : t ∈ crossTuples N) :
    2 ≤ t.1.1 ∧ 2 ≤ t.1.2 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2 := by
  rw [mem_crossTuples] at ht
  rcases ht with ⟨⟨h11, _⟩, ⟨h12, _⟩, ⟨h21, _⟩, ⟨h22, _⟩, _, hne1, hne2, hmp1, hmp2⟩
  have two_le_pair : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → b ≠ a → b.maxPrimeFac = a.maxPrimeFac →
      2 ≤ a ∧ 2 ≤ b := by
    intro a b ha hb hne hmp
    have ha1 : 1 < a := by
      by_contra! ha_le
      have ha_eq : a = 1 := by omega
      have hb_not_gt : ¬ 1 < b.maxPrimeFac := by
        rw [hmp, ha_eq, Nat.maxPrimeFac_one]
        omega
      rw [Nat.one_lt_maxPrimeFac_iff] at hb_not_gt
      have hb_eq : b = 1 := by omega
      exact hne (hb_eq.trans ha_eq.symm)
    have hb1 : 1 < b := by
      rw [← Nat.one_lt_maxPrimeFac_iff, hmp, Nat.one_lt_maxPrimeFac_iff]
      exact ha1
    exact ⟨ha1, hb1⟩
  have p1 := two_le_pair h11 h21 hne1 hmp1
  have p2 := two_le_pair h12 h22 hne2 hmp2
  exact ⟨p1.1, p2.1, p1.2, p2.2⟩

/-- For `t ∈ crossTuples N`, the diagonal condition `(m₁ = n₂ ∧ m₂ = n₁)` holds if and only if
the unordered pairs `{n₁, n₂}` and `{m₁, m₂}` coincide. -/
theorem mem_crossDiagTuples_iff_set_eq {N : ℕ} {t : (ℕ × ℕ) × (ℕ × ℕ)} (ht : t ∈ crossTuples N) :
    (t.2.1 = t.1.2 ∧ t.2.2 = t.1.1) ↔ ({t.1.1, t.1.2} : Finset ℕ) = {t.2.1, t.2.2} := by
  rw [mem_crossTuples] at ht
  rcases ht with ⟨_, _, _, _, _, hne1, hne2, _⟩
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2, Finset.pair_comm]
  · intro hset
    have h21 : t.2.1 ∈ ({t.1.1, t.1.2} : Finset ℕ) := by
      rw [hset]
      simp
    have h22 : t.2.2 ∈ ({t.1.1, t.1.2} : Finset ℕ) := by
      rw [hset]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h21 h22
    rcases h21 with h | h
    · exact absurd h hne1
    · rcases h22 with h' | h'
      · exact ⟨h, h'⟩
      · exact absurd h' hne2

/-- Every diagonal quadruple `t ∈ crossDiagTuples N` automatically belongs to `lindTuples N`. -/
theorem mem_lindTuples_of_mem_crossDiagTuples {N : ℕ} {t : (ℕ × ℕ) × (ℕ × ℕ)}
    (ht : t ∈ crossDiagTuples N) : t ∈ lindTuples N := by
  rw [mem_crossDiagTuples] at ht
  rw [mem_lindTuples]
  refine ⟨ht.1, ?_⟩
  have hm := (mem_crossTuples.mp ht.1).2.2.2.2.2.2.2.1
  rw [ht.2.1] at hm
  exact hm.symm

/-- Inclusion of `crossDiagTuples N` in `lindTuples N`. -/
theorem crossDiagTuples_subset_lindTuples (N : ℕ) : crossDiagTuples N ⊆ lindTuples N :=
  fun _ ht ↦ mem_lindTuples_of_mem_crossDiagTuples ht

/-- Equivalence between sums over `crossTuples N` and nested sums over `Finset.Icc 1 N`. -/
theorem sum_crossTuples_eq_nested {β : Type*} [AddCommMonoid β] (N : ℕ)
    (f : (ℕ × ℕ) × (ℕ × ℕ) → β) :
    ∑ t ∈ crossTuples N, f t =
      ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N,
        ∑ m₁ ∈ Finset.Icc 1 N, ∑ m₂ ∈ Finset.Icc 1 N,
          if n₁ * n₂ = m₁ * m₂ ∧ m₁ ≠ n₁ ∧ m₂ ≠ n₂ ∧
              m₁.maxPrimeFac = n₁.maxPrimeFac ∧ m₂.maxPrimeFac = n₂.maxPrimeFac
            then f ((n₁, n₂), (m₁, m₂)) else 0 := by
  classical
  rw [crossTuples_def, Finset.sum_filter, Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
  rw [Finset.sum_product]

/-- Equivalence between sums over `lindTuples N` and nested sums over `Finset.Icc 1 N`. -/
theorem sum_lindTuples_eq_nested {β : Type*} [AddCommMonoid β] (N : ℕ)
    (f : (ℕ × ℕ) × (ℕ × ℕ) → β) :
    ∑ t ∈ lindTuples N, f t =
      ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N,
        ∑ m₁ ∈ Finset.Icc 1 N, ∑ m₂ ∈ Finset.Icc 1 N,
          if n₁ * n₂ = m₁ * m₂ ∧ m₁ ≠ n₁ ∧ m₂ ≠ n₂ ∧
              m₁.maxPrimeFac = n₁.maxPrimeFac ∧ m₂.maxPrimeFac = n₂.maxPrimeFac ∧
              n₁.maxPrimeFac = n₂.maxPrimeFac
            then f ((n₁, n₂), (m₁, m₂)) else 0 := by
  classical
  have hflt : lindTuples N =
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter
        fun t ↦ t.1.1 * t.1.2 = t.2.1 * t.2.2 ∧ t.2.1 ≠ t.1.1 ∧ t.2.2 ≠ t.1.2 ∧
          t.2.1.maxPrimeFac = t.1.1.maxPrimeFac ∧ t.2.2.maxPrimeFac = t.1.2.maxPrimeFac ∧
          t.1.1.maxPrimeFac = t.1.2.maxPrimeFac := by
    ext t
    simp only [mem_lindTuples, mem_crossTuples, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc]
    tauto
  rw [hflt, Finset.sum_filter, Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
  rw [Finset.sum_product]

/-- The cardinality of `crossDiagTuples N` is bounded above by the diagonal prime-shell sum
$\sum_{p \le N} |\mathrm{maxPrimeFacShell}(N, p)|^2$. -/
theorem card_crossDiagTuples_le (N : ℕ) :
    ((crossDiagTuples N).card : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, ((maxPrimeFacShell N p).card : ℝ) ^ 2 := by
  rw [sum_card_maxPrimeFacShell_sq_eq]
  have hnat : (crossDiagTuples N).card ≤
      ((Finset.Icc 2 N ×ˢ Finset.Icc 2 N).filter
        (fun xy ↦ xy.1.maxPrimeFac = xy.2.maxPrimeFac)).card := by
    refine Finset.card_le_card_of_injOn (fun t ↦ t.1) (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
    · rw [Finset.mem_coe, mem_crossDiagTuples] at ht
      have h2 := two_le_of_mem_crossTuples ht.1
      have hct := mem_crossTuples.mp ht.1
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      refine ⟨⟨⟨h2.1, hct.1.2⟩, ⟨h2.2.1, hct.2.1.2⟩⟩, ?_⟩
      have hm := hct.2.2.2.2.2.2.2.1
      rw [ht.2.1] at hm
      exact hm.symm
    · rw [Finset.mem_coe, mem_crossDiagTuples] at ht₁ ht₂
      dsimp only at h
      ext
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
      · exact ht₁.2.1.trans ((congrArg Prod.snd h).trans ht₂.2.1.symm)
      · exact ht₁.2.2.trans ((congrArg Prod.fst h).trans ht₂.2.2.symm)
  exact_mod_cast hnat

/-- The diagonal quadruple density `(crossDiagTuples N).card / N^2` tends to `0` as `N → ∞`. -/
theorem tendsto_card_crossDiagTuples_div_sq :
    Filter.Tendsto (fun N : ℕ ↦ ((crossDiagTuples N).card : ℝ) / (N : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_sum_sq_card_maxPrimeFacShell_div_sq (fun N ↦ by positivity) fun N ↦ ?_
  exact div_le_div_of_nonneg_right (card_crossDiagTuples_le N) (by positivity)

end MultiplicativeQuadruples

/-! ### Collision Structure, Pairing Rigidity, and Divisor Bounds -/

section CollisionAndDivisorBounds

/-- The 4-element multiset `{n₁, n₂, m₁, m₂}` associated to a quadruple
`t = ((n₁, n₂), (m₁, m₂))`. -/
def tupleMultiset (t : (ℕ × ℕ) × (ℕ × ℕ)) : Multiset ℕ :=
  {t.1.1, t.1.2, t.2.1, t.2.2}

/-- Explicit definition of `tupleMultiset`. -/
theorem tupleMultiset_def (t : (ℕ × ℕ) × (ℕ × ℕ)) :
    tupleMultiset t = {t.1.1, t.1.2, t.2.1, t.2.2} := by
  rfl

/-- Cardinality of `tupleMultiset t` is always `4`. -/
@[simp]
theorem card_tupleMultiset (t : (ℕ × ℕ) × (ℕ × ℕ)) : (tupleMultiset t).card = 4 := by
  simp [tupleMultiset]

/-- Membership characterization for `tupleMultiset`. -/
@[simp, grind =]
theorem mem_tupleMultiset {t : (ℕ × ℕ) × (ℕ × ℕ)} {x : ℕ} :
    x ∈ tupleMultiset t ↔ x = t.1.1 ∨ x = t.1.2 ∨ x = t.2.1 ∨ x = t.2.2 := by
  simp [tupleMultiset]

/-- Exact multiplicity formula for `tupleMultiset t`. -/
theorem count_tupleMultiset (t : (ℕ × ℕ) × (ℕ × ℕ)) (x : ℕ) :
    (tupleMultiset t).count x =
      (if x = t.1.1 then 1 else 0) + (if x = t.1.2 then 1 else 0) +
        (if x = t.2.1 then 1 else 0) + (if x = t.2.2 then 1 else 0) := by
  simp only [tupleMultiset, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring

/-- Collision-structure trichotomy for `crossOffTuples N`: every `t ∈ crossOffTuples N` falls into
one of three disjoint structural types:
(a) all four entries `n₁, n₂, m₁, m₂` are pairwise distinct (`Nodup`, support size `4`);
(b) `n₁ = n₂` and `n₁, m₁, m₂` are pairwise distinct (support size `3`);
(c) `m₁ = m₂` and `n₁, n₂, m₁` are pairwise distinct (support size `3`). -/
theorem crossOffTuples_distinct_dichotomy {N : ℕ} {t : (ℕ × ℕ) × (ℕ × ℕ)}
    (ht : t ∈ crossOffTuples N) :
    ((tupleMultiset t).Nodup ∧ (tupleMultiset t).toFinset.card = 4) ∨
      (t.1.1 = t.1.2 ∧ t.1.1 ≠ t.2.1 ∧ t.1.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        (tupleMultiset t).toFinset.card = 3) ∨
      (t.2.1 = t.2.2 ∧ t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2.1 ∧ t.1.2 ≠ t.2.1 ∧
        (tupleMultiset t).toFinset.card = 3) := by
  classical
  rw [mem_crossOffTuples, mem_crossTuples] at ht
  rcases ht with ⟨⟨⟨h11, _⟩, ⟨h12, _⟩, ⟨h21, _⟩, ⟨h22, _⟩, hmul, hne1, hne2, _⟩, hoff⟩
  have h11_ne_22 : t.1.1 ≠ t.2.2 := by
    intro heq
    have hmul' : t.1.1 * t.1.2 = t.2.1 * t.1.1 := by simpa [heq] using hmul
    have h12_eq : t.1.2 = t.2.1 := Nat.mul_left_cancel h11 (by linarith)
    exact hoff ⟨h12_eq.symm, heq.symm⟩
  have h12_ne_21 : t.1.2 ≠ t.2.1 := by
    intro heq
    have hmul' : t.1.1 * t.1.2 = t.1.2 * t.2.2 := by simpa [heq] using hmul
    have h11_eq : t.1.1 = t.2.2 := Nat.mul_left_cancel h12 (by linarith)
    exact hoff ⟨heq.symm, h11_eq.symm⟩
  have not_both_eq : ¬ (t.1.1 = t.1.2 ∧ t.2.1 = t.2.2) := by
    rintro ⟨hn, hm⟩
    have hsq : t.1.1 * t.1.1 = t.2.1 * t.2.1 := by simpa [hn, hm] using hmul
    rcases lt_trichotomy t.1.1 t.2.1 with h | h | h
    · nlinarith
    · exact hne1 h.symm
    · nlinarith
  by_cases hn : t.1.1 = t.1.2
  · right
    left
    have hm : t.2.1 ≠ t.2.2 := fun hm_eq ↦ not_both_eq ⟨hn, hm_eq⟩
    refine ⟨hn, hne1.symm, h11_ne_22, hm, ?_⟩
    have htofin : (tupleMultiset t).toFinset = {t.1.1, t.2.1, t.2.2} := by
      ext x
      simp only [Multiset.mem_toFinset, mem_tupleMultiset, Finset.mem_insert, Finset.mem_singleton]
      rw [hn]
      tauto
    rw [htofin, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hm]
    · simp [hne1.symm, h11_ne_22]
  · by_cases hm : t.2.1 = t.2.2
    · right
      right
      refine ⟨hm, hn, hne1.symm, h12_ne_21, ?_⟩
      have htofin : (tupleMultiset t).toFinset = {t.1.1, t.1.2, t.2.1} := by
        ext x
        simp only [Multiset.mem_toFinset, mem_tupleMultiset, Finset.mem_insert,
          Finset.mem_singleton]
        rw [hm]
        tauto
      rw [htofin, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h12_ne_21]
      · simp [hn, hne1.symm]
    · left
      have hnodup : (tupleMultiset t).Nodup := by
        rw [tupleMultiset_def, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
          Multiset.insert_eq_cons]
        simp [hn, hne1.symm, h11_ne_22, h12_ne_21, hne2.symm, hm]
      refine ⟨hnodup, ?_⟩
      rw [Multiset.toFinset_card_of_nodup hnodup, card_tupleMultiset]

/-- Two quadruples `t₁` and `t₂` are *paired* if no integer occurs with multiplicity `1` in the
combined 8-element multiset `tupleMultiset t₁ + tupleMultiset t₂`. -/
def IsPairedQuadruples (t₁ t₂ : (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  ∀ x, (tupleMultiset t₁ + tupleMultiset t₂).count x ≠ 1

/-- Explicit definition of `IsPairedQuadruples`. -/
theorem isPairedQuadruples_def (t₁ t₂ : (ℕ × ℕ) × (ℕ × ℕ)) :
    IsPairedQuadruples t₁ t₂ = ∀ x, (tupleMultiset t₁ + tupleMultiset t₂).count x ≠ 1 := by
  rfl

/-- Equivalence characterization of `IsPairedQuadruples`. -/
@[grind =]
theorem isPairedQuadruples_iff {t₁ t₂ : (ℕ × ℕ) × (ℕ × ℕ)} :
    IsPairedQuadruples t₁ t₂ ↔ ∀ x, (tupleMultiset t₁ + tupleMultiset t₂).count x ≠ 1 := by
  rfl

/-- Decidability of `IsPairedQuadruples t₁`. -/
instance instDecidablePredIsPairedQuadruples (t₁ : (ℕ × ℕ) × (ℕ × ℕ)) :
    DecidablePred (IsPairedQuadruples t₁) := fun t₂ ↦
  decidable_of_iff
    (∀ x ∈ (tupleMultiset t₁ + tupleMultiset t₂).toFinset,
      (tupleMultiset t₁ + tupleMultiset t₂).count x ≠ 1)
    (by
      refine ⟨fun h x ↦ ?_, fun h x _ ↦ h x⟩
      by_cases hx : x ∈ tupleMultiset t₁ + tupleMultiset t₂
      · exact h x (Multiset.mem_toFinset.mpr hx)
      · rw [Multiset.count_eq_zero_of_notMem hx]
        omega)

/-- Symmetry of `IsPairedQuadruples`. -/
theorem IsPairedQuadruples.symm {t₁ t₂ : (ℕ × ℕ) × (ℕ × ℕ)} (h : IsPairedQuadruples t₁ t₂) :
    IsPairedQuadruples t₂ t₁ := by
  intro x
  rw [add_comm]
  exact h x

/-- Pairing rigidity in the 4-distinct case: if `(tupleMultiset t₁).Nodup` and
`IsPairedQuadruples t₁ t₂`, then `tupleMultiset t₂ = tupleMultiset t₁` and the combined support
has cardinality `4`. -/
theorem paired_of_nodup_eq_multiset {t₁ t₂ : (ℕ × ℕ) × (ℕ × ℕ)}
    (hnd : (tupleMultiset t₁).Nodup) (hp : IsPairedQuadruples t₁ t₂) :
    tupleMultiset t₂ = tupleMultiset t₁ ∧
      (tupleMultiset t₁ + tupleMultiset t₂).toFinset.card = 4 := by
  classical
  have hle : tupleMultiset t₁ ≤ tupleMultiset t₂ := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ tupleMultiset t₁
    · have hc1 : (tupleMultiset t₁).count x = 1 := Multiset.count_eq_one_of_mem hnd hx
      have hsum := hp x
      rw [Multiset.count_add, hc1] at hsum
      omega
    · rw [Multiset.count_eq_zero_of_notMem hx]
      exact Nat.zero_le _
  have heq : tupleMultiset t₂ = tupleMultiset t₁ :=
    (Multiset.eq_of_le_of_card_le hle (by simp)).symm
  refine ⟨heq, ?_⟩
  have htofin : (tupleMultiset t₁ + tupleMultiset t₂).toFinset = (tupleMultiset t₁).toFinset := by
    ext x
    simp [heq]
  rw [htofin, Multiset.toFinset_card_of_nodup hnd, card_tupleMultiset]

/-- At most `24` quadruples `t₂ ∈ crossOffTuples N` can have the same multiset as a fixed
quadruple `t₁`. -/
theorem card_filter_multiset_eq_le (N : ℕ) (t₁ : (ℕ × ℕ) × (ℕ × ℕ)) :
    ((crossOffTuples N).filter (fun t₂ ↦ tupleMultiset t₂ = tupleMultiset t₁)).card ≤ 24 := by
  classical
  let L : List ℕ := [t₁.1.1, t₁.1.2, t₁.2.1, t₁.2.2]
  let φ : (ℕ × ℕ) × (ℕ × ℕ) → List ℕ := fun t ↦ [t.1.1, t.1.2, t.2.1, t.2.2]
  have hcard_le : ((crossOffTuples N).filter (fun t₂ ↦ tupleMultiset t₂ = tupleMultiset t₁)).card ≤
      L.permutations.toFinset.card := by
    refine Finset.card_le_card_of_injOn φ (fun t₂ ht₂ ↦ ?_) (fun a _ b _ hab ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at ht₂
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_permutations, ← Multiset.coe_eq_coe]
      have hφ : (φ t₂ : Multiset ℕ) = tupleMultiset t₂ := rfl
      have hL : (L : Multiset ℕ) = tupleMultiset t₁ := rfl
      rw [hφ, hL]
      exact ht₂.2
    · rcases a with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
      rcases b with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
      simp only [φ, List.cons.injEq] at hab
      rcases hab with ⟨rfl, rfl, rfl, rfl, _⟩
      rfl
  have hperm_card : L.permutations.toFinset.card ≤ 24 := by
    have hlen : L.length = 4 := rfl
    calc
      L.permutations.toFinset.card ≤ L.permutations.length := List.toFinset_card_le _
      _ = L.length.factorial := List.length_permutations L
      _ = 24 := by rw [hlen]; norm_num
  exact hcard_le.trans hperm_card

/-- Pairing rigidity bound in the 4-distinct case: for a fixed quadruple `t₁` with
`(tupleMultiset t₁).Nodup`, at most `24` quadruples `t₂ ∈ crossOffTuples N` are paired with
`t₁`. -/
theorem card_filter_paired_of_nodup_le (N : ℕ) {t₁ : (ℕ × ℕ) × (ℕ × ℕ)}
    (hnd : (tupleMultiset t₁).Nodup) :
    ((crossOffTuples N).filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂)).card ≤ 24 := by
  have hsub : (crossOffTuples N).filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂) ⊆
      (crossOffTuples N).filter (fun t₂ ↦ tupleMultiset t₂ = tupleMultiset t₁) := by
    intro t₂ ht₂
    rw [Finset.mem_filter] at ht₂ ⊢
    exact ⟨ht₂.1, (paired_of_nodup_eq_multiset hnd ht₂.2).1⟩
  exact (Finset.card_le_card hsub).trans (card_filter_multiset_eq_le N t₁)

private lemma exists_triple_rep_of_card_three {N : ℕ} {t : (ℕ × ℕ) × (ℕ × ℕ)}
    (ht : t ∈ crossOffTuples N) (hcard : (tupleMultiset t).toFinset.card = 3) :
    ∃ r a b : ℕ, a ≠ b ∧ a ≠ r ∧ b ≠ r ∧
      (tupleMultiset t).count a = 1 ∧ (tupleMultiset t).count b = 1 ∧
      r ∈ tupleMultiset t ∧ r * r = a * b ∧
      (∀ x ∈ tupleMultiset t, x ≠ r → x = a ∨ x = b) ∧
      (∀ x, 2 ≤ (tupleMultiset t).count x → x = r) := by
  have hmul : t.1.1 * t.1.2 = t.2.1 * t.2.2 :=
    (mem_crossTuples.mp (mem_crossOffTuples.mp ht).1).2.2.2.2.1
  rcases crossOffTuples_distinct_dichotomy ht with
    ⟨_, hc4⟩ | ⟨hn, h121, h122, h2122, _⟩ | ⟨hm, h1112, h121, h221, _⟩
  · omega
  · refine ⟨t.1.1, t.2.1, t.2.2, h2122, h121.symm, h122.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [count_tupleMultiset, hn]
      split_ifs <;> omega
    · simp only [count_tupleMultiset, hn]
      split_ifs <;> omega
    · simp
    · simpa [hn] using hmul
    · intro x hx hxr
      rw [mem_tupleMultiset] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> tauto
    · intro x hx
      rw [count_tupleMultiset, hn] at hx
      by_contra hxr
      split_ifs at hx <;> omega
  · refine ⟨t.2.1, t.1.1, t.1.2, h1112, h121, h221, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [count_tupleMultiset, hm]
      split_ifs <;> omega
    · simp only [count_tupleMultiset, hm]
      split_ifs <;> omega
    · simp
    · simpa [hm] using hmul.symm
    · intro x hx hxr
      rw [mem_tupleMultiset] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> tauto
    · intro x hx
      rw [count_tupleMultiset, hm] at hx
      by_contra hxr
      split_ifs at hx <;> omega

/-- Pairing rigidity in the 3-distinct case: if `t₁, t₂ ∈ crossOffTuples N` with
`(tupleMultiset t₁).toFinset.card = 3` and `IsPairedQuadruples t₁ t₂`, then every coordinate of
`t₂` already lies in `(tupleMultiset t₁).toFinset`. -/
theorem paired_of_card_three_subset {N : ℕ} {t₁ t₂ : (ℕ × ℕ) × (ℕ × ℕ)}
    (ht₁ : t₁ ∈ crossOffTuples N) (hcard : (tupleMultiset t₁).toFinset.card = 3)
    (ht₂ : t₂ ∈ crossOffTuples N) (hp : IsPairedQuadruples t₁ t₂) :
    (tupleMultiset t₂).toFinset ⊆ (tupleMultiset t₁).toFinset := by
  classical
  obtain ⟨r, a, b, hab, _, _, hca, hcb, hr_mem, hmul₁, _, _⟩ :=
    exists_triple_rep_of_card_three ht₁ hcard
  have ha_t1 : a ∈ tupleMultiset t₁ := Multiset.count_ne_zero.mp (by omega)
  have hb_t1 : b ∈ tupleMultiset t₁ := Multiset.count_ne_zero.mp (by omega)
  have ha_mem : a ∈ tupleMultiset t₂ := by
    have hsum := hp a
    rw [Multiset.count_add, hca] at hsum
    rw [← Multiset.one_le_count_iff_mem]
    omega
  have hb_mem : b ∈ tupleMultiset t₂ := by
    have hsum := hp b
    rw [Multiset.count_add, hcb] at hsum
    rw [← Multiset.one_le_count_iff_mem]
    omega
  intro k hk
  rw [Multiset.mem_toFinset] at hk ⊢
  by_contra hk_not
  have hck2 : 2 ≤ (tupleMultiset t₂).count k := by
    have h1 : 1 ≤ (tupleMultiset t₂).count k := Multiset.one_le_count_iff_mem.mpr hk
    have h0 : (tupleMultiset t₁).count k = 0 := Multiset.count_eq_zero_of_notMem hk_not
    have hsum := hp k
    rw [Multiset.count_add, h0, zero_add] at hsum
    omega
  have hcard₂ : (tupleMultiset t₂).toFinset.card = 3 := by
    rcases crossOffTuples_distinct_dichotomy ht₂ with ⟨hnd₂, _⟩ | h3 | h3
    · have hle1 : (tupleMultiset t₂).count k ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnd₂ k
      omega
    · exact h3.2.2.2.2
    · exact h3.2.2.2.2
  obtain ⟨s, c, d, _, _, _, _, _, _, hmul₂, hmem₂, hrep₂⟩ :=
    exists_triple_rep_of_card_three ht₂ hcard₂
  have hks : k = s := hrep₂ k hck2
  have has : a ≠ s := fun h ↦ hk_not (hks ▸ h ▸ ha_t1)
  have hbs : b ≠ s := fun h ↦ hk_not (hks ▸ h ▸ hb_t1)
  have hacd := hmem₂ a ha_mem has
  have hbcd := hmem₂ b hb_mem hbs
  have hcd_eq : c * d = a * b := by
    rcases hacd with ha_c | ha_d <;> rcases hbcd with hb_c | hb_d
    · exact absurd (ha_c.trans hb_c.symm) hab
    · rw [ha_c, hb_d]
    · rw [ha_d, hb_c, mul_comm]
    · exact absurd (ha_d.trans hb_d.symm) hab
  have hsq : s * s = r * r := hmul₂.trans (hcd_eq.trans hmul₁.symm)
  have hsr : s = r := by
    rcases lt_trichotomy s r with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  exact hk_not (hks ▸ hsr ▸ hr_mem)

/-- In the 3-distinct paired case, the combined support
`(tupleMultiset t₁ + tupleMultiset t₂).toFinset` equals `(tupleMultiset t₁).toFinset` and has
cardinality `3`. -/
theorem toFinset_add_eq_of_paired_card_three {N : ℕ} {t₁ t₂ : (ℕ × ℕ) × (ℕ × ℕ)}
    (ht₁ : t₁ ∈ crossOffTuples N) (hcard : (tupleMultiset t₁).toFinset.card = 3)
    (ht₂ : t₂ ∈ crossOffTuples N) (hp : IsPairedQuadruples t₁ t₂) :
    (tupleMultiset t₁ + tupleMultiset t₂).toFinset = (tupleMultiset t₁).toFinset ∧
      (tupleMultiset t₁ + tupleMultiset t₂).toFinset.card = 3 := by
  classical
  have hsub := paired_of_card_three_subset ht₁ hcard ht₂ hp
  have hunion : (tupleMultiset t₁ + tupleMultiset t₂).toFinset = (tupleMultiset t₁).toFinset := by
    rw [Multiset.toFinset_add, Finset.union_eq_left.mpr hsub]
  exact ⟨hunion, hunion ▸ hcard⟩

/-- Pairing rigidity bound in the 3-distinct case: for a fixed quadruple `t₁ ∈ crossOffTuples N`
with `(tupleMultiset t₁).toFinset.card = 3`, at most `81` quadruples `t₂ ∈ crossOffTuples N` are
paired with `t₁`. -/
theorem card_filter_paired_of_card_three_le {N : ℕ} {t₁ : (ℕ × ℕ) × (ℕ × ℕ)}
    (ht₁ : t₁ ∈ crossOffTuples N) (hcard : (tupleMultiset t₁).toFinset.card = 3) :
    ((crossOffTuples N).filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂)).card ≤ 81 := by
  classical
  let S := (tupleMultiset t₁).toFinset
  have hsub : (crossOffTuples N).filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂) ⊆
      (S ×ˢ S) ×ˢ (S ×ˢ S) := by
    intro t₂ ht₂
    rw [Finset.mem_filter] at ht₂
    have hts := paired_of_card_three_subset ht₁ hcard ht₂.1 ht₂.2
    have hmem : ∀ x, x ∈ tupleMultiset t₂ → x ∈ S := fun x hx ↦
      hts (Multiset.mem_toFinset.mpr hx)
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_product]
    exact ⟨⟨hmem _ (by simp), hmem _ (by simp)⟩, ⟨hmem _ (by simp), hmem _ (by simp)⟩⟩
  calc
    ((crossOffTuples N).filter (fun t₂ ↦ IsPairedQuadruples t₁ t₂)).card
      ≤ ((S ×ˢ S) ×ˢ (S ×ˢ S)).card := Finset.card_le_card hsub
    _ = 81 := by simp only [Finset.card_product, S, hcard]

private lemma exists_divisor_bound_all {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C * (k : ℝ) ^ (ε / 2) := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Nat.eventually_card_divisors_le_rpow (half_pos hε))
  let C : ℝ := max (M : ℝ) 1
  refine ⟨C, by positivity, fun k hk ↦ ?_⟩
  by_cases hMk : M ≤ k
  · have h1 : (1 : ℝ) ≤ C := le_max_right _ _
    have hk_pow : 0 ≤ (k : ℝ) ^ (ε / 2) := by positivity
    calc
      (k.divisors.card : ℝ) ≤ (k : ℝ) ^ (ε / 2) := hM k hMk
      _ = 1 * (k : ℝ) ^ (ε / 2) := (one_mul _).symm
      _ ≤ C * (k : ℝ) ^ (ε / 2) := mul_le_mul_of_nonneg_right h1 hk_pow
  · have hkM : k < M := by omega
    have hcard_le_k : k.divisors.card ≤ k := by
      have hsub : k.divisors ⊆ Finset.Icc 1 k := fun d hd ↦
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
      simpa using Finset.card_le_card hsub
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpow_ge : (1 : ℝ) ≤ (k : ℝ) ^ (ε / 2) := Real.one_le_rpow hk1 (by positivity)
    have hM_le_C : (M : ℝ) ≤ C := le_max_left _ _
    calc
      (k.divisors.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard_le_k
      _ ≤ (M : ℝ) := by exact_mod_cast hkM.le
      _ ≤ C := hM_le_C
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (k : ℝ) ^ (ε / 2) := mul_le_mul_of_nonneg_left hpow_ge (by positivity)

private lemma rpow_half_le_of_le_sq {k N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hN : 1 ≤ N) (hle : k ≤ N ^ 2) :
    (k : ℝ) ^ (ε / 2) ≤ (N : ℝ) ^ ε := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hcast : (k : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    exact_mod_cast hle
  calc
    (k : ℝ) ^ (ε / 2) ≤ ((N : ℝ) ^ (2 : ℝ)) ^ (ε / 2) :=
        Real.rpow_le_rpow (by positivity) hcast (by positivity)
    _ = (N : ℝ) ^ ((2 : ℝ) * (ε / 2)) := (Real.rpow_mul hN_pos.le _ _).symm
    _ = (N : ℝ) ^ ε := by congr 1; ring

/-- Subpolynomial divisor-bound cardinality estimate for the 4-distinct off-diagonal quadruples:
for every `ε > 0`, there exists `C > 0` such that for all `N ≥ 1`,
`((crossOffTuples N).filter (fun t ↦ (tupleMultiset t).Nodup)).card ≤ C * N ^ (2 + ε)`. -/
theorem card_crossOffTuples_fourDistinct_le :
    ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      (((crossOffTuples N).filter (fun t ↦ (tupleMultiset t).Nodup)).card : ℝ) ≤
        C * (N : ℝ) ^ (2 + ε) := by
  intro ε hε
  obtain ⟨C, hC_pos, hdiv⟩ := exists_divisor_bound_all hε
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  let S : Finset (Σ _ : ℕ × ℕ, ℕ) :=
    (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).sigma (fun p ↦ (p.1 * p.2).divisors)
  have hcard_nat : ((crossOffTuples N).filter (fun t ↦ (tupleMultiset t).Nodup)).card ≤
      ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (p.1 * p.2).divisors.card := by
    calc
      ((crossOffTuples N).filter (fun t ↦ (tupleMultiset t).Nodup)).card
        ≤ (crossTuples N).card := Finset.card_le_card fun t ht ↦
            (mem_crossOffTuples.mp (Finset.mem_filter.mp ht).1).1
      _ ≤ S.card := by
          refine Finset.card_le_card_of_injOn (fun t ↦ ⟨t.1, t.2.1⟩)
            (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
          · rw [Finset.mem_coe, mem_crossTuples] at ht
            rcases ht with ⟨⟨h11, h11N⟩, ⟨h12, h12N⟩, _, _, hmul, _⟩
            rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Finset.mem_Icc,
              Finset.mem_Icc, Nat.mem_divisors]
            exact ⟨⟨⟨h11, h11N⟩, ⟨h12, h12N⟩⟩, ⟨⟨t.2.2, hmul⟩,
              mul_ne_zero (Nat.ne_of_gt h11) (Nat.ne_of_gt h12)⟩⟩
          · rw [Finset.mem_coe, mem_crossTuples] at ht₁ ht₂
            rcases Sigma.ext_iff.mp h with ⟨hp, hm⟩
            dsimp only at hp hm
            have hm_eq : t₁.2.1 = t₂.2.1 := eq_of_heq hm
            have h1 : t₁.1.1 = t₂.1.1 := congrArg Prod.fst hp
            have h2 : t₁.1.2 = t₂.1.2 := congrArg Prod.snd hp
            have hm2_eq : t₁.2.2 = t₂.2.2 := by
              have hmul1 := ht₁.2.2.2.2.1
              have hmul2 := ht₂.2.2.2.2.1
              have hpos : 0 < t₁.2.1 := ht₁.2.2.1.1
              exact Nat.mul_left_cancel hpos (by rw [← hmul1, h1, h2, hmul2, hm_eq])
            ext <;> assumption
      _ = ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (p.1 * p.2).divisors.card :=
          Finset.card_sigma _ _
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm : ∀ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      ((p.1 * p.2).divisors.card : ℝ) ≤ C * (N : ℝ) ^ ε := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    have hp1 : 1 ≤ p.1 * p.2 := Nat.mul_pos hp.1.1 hp.2.1
    have hpN2 : p.1 * p.2 ≤ N ^ 2 := by
      have := Nat.mul_le_mul hp.1.2 hp.2.2
      simpa [sq] using this
    exact (hdiv (p.1 * p.2) hp1).trans
      (mul_le_mul_of_nonneg_left (rpow_half_le_of_le_sq hε.le hN hpN2) hC_pos.le)
  have hN2 : (N : ℝ) ^ (2 : ℕ) = (N : ℝ) ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast (N : ℝ) 2]
    norm_num
  calc
    (((crossOffTuples N).filter (fun t ↦ (tupleMultiset t).Nodup)).card : ℝ)
      ≤ ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, ((p.1 * p.2).divisors.card : ℝ) := by
          exact_mod_cast hcard_nat
    _ ≤ ∑ _p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, C * (N : ℝ) ^ ε := Finset.sum_le_sum hterm
    _ = ((N : ℝ) ^ (2 : ℕ)) * (C * (N : ℝ) ^ ε) := by
          simp only [Finset.sum_const, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul, Nat.cast_mul, sq]
    _ = C * ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ ε) := by rw [hN2]; ring
    _ = C * (N : ℝ) ^ (2 + ε) := by rw [← Real.rpow_add hN_pos]

/-- Subpolynomial divisor-bound cardinality estimate for the 3-distinct off-diagonal quadruples:
for every `ε > 0`, there exists `C > 0` such that for all `N ≥ 1`,
`((crossOffTuples N).filter (fun t ↦ ¬ (tupleMultiset t).Nodup)).card ≤ C * N ^ (1 + ε)`. -/
theorem card_crossOffTuples_threeDistinct_le :
    ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      (((crossOffTuples N).filter (fun t ↦ ¬ (tupleMultiset t).Nodup)).card : ℝ) ≤
        C * (N : ℝ) ^ (1 + ε) := by
  intro ε hε
  obtain ⟨C₀, hC₀_pos, hdiv⟩ := exists_divisor_bound_all hε
  refine ⟨2 * C₀, by positivity, fun N hN ↦ ?_⟩
  let A : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := (crossOffTuples N).filter (fun t ↦ t.1.1 = t.1.2)
  let B : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := (crossOffTuples N).filter (fun t ↦ t.2.1 = t.2.2)
  have hsub : (crossOffTuples N).filter (fun t ↦ ¬ (tupleMultiset t).Nodup) ⊆ A ∪ B := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases crossOffTuples_distinct_dichotomy ht.1 with ⟨hnd, _⟩ | h3 | h3
    · exact absurd hnd ht.2
    · exact Or.inl ⟨ht.1, h3.1⟩
    · exact Or.inr ⟨ht.1, h3.1⟩
  have hA_le : A.card ≤ ∑ n ∈ Finset.Icc 1 N, (n * n).divisors.card := by
    let S : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 N).sigma (fun n ↦ (n * n).divisors)
    calc
      A.card ≤ S.card := by
          refine Finset.card_le_card_of_injOn (fun t ↦ ⟨t.1.1, t.2.1⟩)
            (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
          · rw [Finset.mem_coe, Finset.mem_filter, mem_crossOffTuples, mem_crossTuples] at ht
            rcases ht with ⟨⟨⟨⟨h11, h11N⟩, _, _, _, hmul, _⟩, _⟩, heq⟩
            rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
            exact ⟨⟨h11, h11N⟩, ⟨⟨t.2.2, by simpa [heq] using hmul⟩,
              mul_ne_zero (Nat.ne_of_gt h11) (Nat.ne_of_gt h11)⟩⟩
          · rw [Finset.mem_coe, Finset.mem_filter, mem_crossOffTuples, mem_crossTuples] at ht₁ ht₂
            rcases Sigma.ext_iff.mp h with ⟨hn1, hm1⟩
            dsimp only at hn1 hm1
            have hm1_eq : t₁.2.1 = t₂.2.1 := eq_of_heq hm1
            have hn2_eq : t₁.1.2 = t₂.1.2 := ht₁.2.symm.trans (hn1.trans ht₂.2)
            have hm2_eq : t₁.2.2 = t₂.2.2 := by
              have hmul1 := ht₁.1.1.2.2.2.2.1
              have hmul2 := ht₂.1.1.2.2.2.2.1
              have hpos : 0 < t₁.2.1 := ht₁.1.1.2.2.1.1
              exact Nat.mul_left_cancel hpos (by rw [← hmul1, hn1, hn2_eq, hmul2, hm1_eq])
            ext <;> assumption
      _ = ∑ n ∈ Finset.Icc 1 N, (n * n).divisors.card := Finset.card_sigma _ _
  have hB_le : B.card ≤ ∑ m ∈ Finset.Icc 1 N, (m * m).divisors.card := by
    let S : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 N).sigma (fun m ↦ (m * m).divisors)
    calc
      B.card ≤ S.card := by
          refine Finset.card_le_card_of_injOn (fun t ↦ ⟨t.2.1, t.1.1⟩)
            (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
          · rw [Finset.mem_coe, Finset.mem_filter, mem_crossOffTuples, mem_crossTuples] at ht
            rcases ht with ⟨⟨⟨_, _, ⟨h21, h21N⟩, _, hmul, _⟩, _⟩, heq⟩
            rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
            exact ⟨⟨h21, h21N⟩, ⟨⟨t.1.2, by simpa [heq] using hmul.symm⟩,
              mul_ne_zero (Nat.ne_of_gt h21) (Nat.ne_of_gt h21)⟩⟩
          · rw [Finset.mem_coe, Finset.mem_filter, mem_crossOffTuples, mem_crossTuples] at ht₁ ht₂
            rcases Sigma.ext_iff.mp h with ⟨hm1, hn1⟩
            dsimp only at hm1 hn1
            have hn1_eq : t₁.1.1 = t₂.1.1 := eq_of_heq hn1
            have hm2_eq : t₁.2.2 = t₂.2.2 := ht₁.2.symm.trans (hm1.trans ht₂.2)
            have hn2_eq : t₁.1.2 = t₂.1.2 := by
              have hmul1 := ht₁.1.1.2.2.2.2.1
              have hmul2 := ht₂.1.1.2.2.2.2.1
              have hpos : 0 < t₁.1.1 := ht₁.1.1.1.1
              exact Nat.mul_left_cancel hpos (by rw [hmul1, hm1, hm2_eq, ← hmul2, hn1_eq])
            ext <;> assumption
      _ = ∑ m ∈ Finset.Icc 1 N, (m * m).divisors.card := Finset.card_sigma _ _
  have hcard_nat : ((crossOffTuples N).filter (fun t ↦ ¬ (tupleMultiset t).Nodup)).card ≤
      2 * ∑ n ∈ Finset.Icc 1 N, (n * n).divisors.card := by
    calc
      ((crossOffTuples N).filter (fun t ↦ ¬ (tupleMultiset t).Nodup)).card
        ≤ (A ∪ B).card := Finset.card_le_card hsub
      _ ≤ A.card + B.card := Finset.card_union_le A B
      _ ≤ 2 * ∑ n ∈ Finset.Icc 1 N, (n * n).divisors.card := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm : ∀ n ∈ Finset.Icc 1 N, ((n * n).divisors.card : ℝ) ≤ C₀ * (N : ℝ) ^ ε := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn1 : 1 ≤ n * n := Nat.mul_pos hn.1 hn.1
    have hnN2 : n * n ≤ N ^ 2 := by
      have := Nat.mul_le_mul hn.2 hn.2
      simpa [sq] using this
    exact (hdiv (n * n) hn1).trans
      (mul_le_mul_of_nonneg_left (rpow_half_le_of_le_sq hε.le hN hnN2) hC₀_pos.le)
  calc
    (((crossOffTuples N).filter (fun t ↦ ¬ (tupleMultiset t).Nodup)).card : ℝ)
      ≤ 2 * ∑ n ∈ Finset.Icc 1 N, ((n * n).divisors.card : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ 2 * ∑ _n ∈ Finset.Icc 1 N, C₀ * (N : ℝ) ^ ε := by
        gcongr with n hn
        exact hterm n hn
    _ = (2 * C₀) * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ε) := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          Real.rpow_one]
        ring
    _ = (2 * C₀) * (N : ℝ) ^ (1 + ε) := by rw [← Real.rpow_add hN_pos]

end CollisionAndDivisorBounds

end Papers.arxiv_2605_21737
