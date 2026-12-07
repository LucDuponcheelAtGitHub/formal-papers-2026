module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marat V. Burnashev, "On the exact decoding
   error probability exponent of the random coding on BSC", arXiv:2605.19991 (v1),
   https://arxiv.org/abs/2605.19991. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19991.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum

/-!
# Non-Asymptotic Binomial and Channel Noise Entropy Bounds

This module establishes elementary, non-asymptotic two-sided bounds for binomial coefficients,
the symmetric binomial cumulative tail $F_n(k) = 2^{-n} \sum_{j=0}^k \binom{n}{j}$, multi-codeword
collision probabilities $1 - (1 - x)^m$, and the $\mathrm{BSC}(p)$ noise weight distribution
$\binom{n}{k} p^k (1 - p)^{n - k}$ in terms of binary entropy $h(b)$ and $f_1(p, b)$.

## Main declarations

* `choose_mul_rpow_le_one`, `choose_le_exp_binEntropy`: upper bounds on $\binom{n}{k}$ via
  $e^{n h(k/n)}$.
* `one_le_add_one_mul_choose_mul_rpow`, `exp_binEntropy_div_le_choose`: lower bounds on
  $\binom{n}{k}$ via $e^{n h(k/n)} / (n + 1)$.
* `halfBinomTail`: the symmetric binomial cumulative tail $2^{-n} \sum_{j=0}^k \binom{n}{j}$,
  with bounds `halfBinomTail_nonneg`, `halfBinomTail_le_one`, `halfBinomTail_mono`,
  `halfBinomTail_ge_half_of_half_le`, `halfBinomTail_le_exp_binEntropy`, and
  `exp_binEntropy_le_halfBinomTail`.
* `one_sub_one_sub_pow_le_min`, `half_min_le_one_sub_one_sub_pow`: non-asymptotic union-bound
  sandwich $\frac{1}{2} \min(1, mx) \leq 1 - (1 - x)^m \leq \min(1, mx)$ for $x \in [0, 1]$.
* `choose_mul_pow_le_exp_fOne`, `exp_fOne_div_le_choose_mul_pow`: two-sided non-asymptotic
  bounds for BSC noise weights in terms of $f_1(p, k/n)$.

## Source correspondence

* `halfBinomTail_le_exp_binEntropy`, `exp_binEntropy_le_halfBinomTail`: Section II,
  Eq. (22) (`RandomCod5e.tex:352`, `arXiv:2605.19991v1`).
* `one_sub_one_sub_pow_le_min`, `half_min_le_one_sub_one_sub_pow`: Section II, Eq. (23).
* `choose_mul_pow_le_exp_fOne`, `exp_fOne_div_le_choose_mul_pow`: Section II,
  Eqs. (24)–(25).
-/

public section

namespace Papers.arxiv_2605_19991

open Real

/-! ### Elementary Binomial Coefficient Entropy Bounds -/

private def binomTerm (n : ℕ) (b : ℝ) (j : ℕ) : ℝ :=
  (n.choose j : ℝ) * b ^ j * (1 - b) ^ (n - j)

private lemma binomTerm_nonneg {n : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (j : ℕ) :
    0 ≤ binomTerm n b j :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb0 j))
    (pow_nonneg (sub_nonneg.mpr hb1) (n - j))

private lemma sum_range_binomTerm (n : ℕ) (b : ℝ) :
    ∑ j ∈ Finset.range (n + 1), binomTerm n b j = 1 := by
  have h := add_pow b (1 - b) n
  have h1 : b + (1 - b) = 1 := by ring
  rw [h1, one_pow] at h
  symm
  calc
    (1 : ℝ) = ∑ j ∈ Finset.range (n + 1), b ^ j * (1 - b) ^ (n - j) * (n.choose j : ℝ) := h
    _ = ∑ j ∈ Finset.range (n + 1), binomTerm n b j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [binomTerm]
      ring

private lemma binomTerm_le_succ {n k j : ℕ} (hn : 0 < n) (hk : k ≤ n) (hjk : j < k) :
    binomTerm n ((k : ℝ) / (n : ℝ)) j ≤ binomTerm n ((k : ℝ) / (n : ℝ)) (j + 1) := by
  set b : ℝ := (k : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb0 : 0 ≤ b := div_nonneg (Nat.cast_nonneg k) hn_pos.le
  have hb1 : b ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hjn : j + 1 ≤ n := le_trans (Nat.succ_le_of_lt hjk) hk
  have hsub : n - j = (n - (j + 1)) + 1 := by omega
  have hchoose_nat : ((n.choose (j + 1) * (j + 1) : ℕ) : ℝ) = ((n.choose j * (n - j) : ℕ) : ℝ) :=
    by exact_mod_cast Nat.choose_succ_right_eq n j
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_sub (le_of_lt (lt_of_lt_of_le hjk hk))] at hchoose_nat
  have h_lhs : ((j : ℝ) + 1) * binomTerm n b j =
      (n.choose j : ℝ) * b ^ j * (1 - b) ^ (n - (j + 1)) * (((j : ℝ) + 1) * (1 - b)) := by
    dsimp [binomTerm]
    rw [hsub, pow_succ]
    ring
  have h_rhs : ((j : ℝ) + 1) * binomTerm n b (j + 1) =
      (n.choose j : ℝ) * b ^ j * (1 - b) ^ (n - (j + 1)) * (((n : ℝ) - (j : ℝ)) * b) := by
    dsimp [binomTerm]
    rw [pow_succ]
    calc
      ((j : ℝ) + 1) * ((n.choose (j + 1) : ℝ) * (b ^ j * b) * (1 - b) ^ (n - (j + 1))) =
          ((n.choose (j + 1) : ℝ) * ((j : ℝ) + 1)) * b ^ j * b * (1 - b) ^ (n - (j + 1)) := by
        ring
      _ = ((n.choose j : ℝ) * ((n : ℝ) - (j : ℝ))) * b ^ j * b * (1 - b) ^ (n - (j + 1)) := by
        rw [hchoose_nat]
      _ = (n.choose j : ℝ) * b ^ j * (1 - b) ^ (n - (j + 1)) * (((n : ℝ) - (j : ℝ)) * b) := by
        ring
  have hcoeff : ((j : ℝ) + 1) * (1 - b) ≤ ((n : ℝ) - (j : ℝ)) * b := by
    have hnb : (n : ℝ) * b = (k : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
    have hjk_real : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hdiff : (n : ℝ) * (((n : ℝ) - (j : ℝ)) * b - ((j : ℝ) + 1) * (1 - b)) =
        (n : ℝ) * ((k : ℝ) - ((j : ℝ) + 1)) + (k : ℝ) := by
      calc
        (n : ℝ) * (((n : ℝ) - (j : ℝ)) * b - ((j : ℝ) + 1) * (1 - b)) =
            ((n : ℝ) - (j : ℝ)) * ((n : ℝ) * b) - ((j : ℝ) + 1) * ((n : ℝ) - (n : ℝ) * b) := by
          ring
        _ = ((n : ℝ) - (j : ℝ)) * (k : ℝ) - ((j : ℝ) + 1) * ((n : ℝ) - (k : ℝ)) := by rw [hnb]
        _ = (n : ℝ) * ((k : ℝ) - ((j : ℝ) + 1)) + (k : ℝ) := by ring
    have hprod_pos :
        0 < (n : ℝ) * (((n : ℝ) - (j : ℝ)) * b - ((j : ℝ) + 1) * (1 - b)) := by
      rw [hdiff]
      nlinarith
    have hsub_pos : 0 < ((n : ℝ) - (j : ℝ)) * b - ((j : ℝ) + 1) * (1 - b) :=
      pos_of_mul_pos_right hprod_pos hn_pos.le
    linarith
  have hbase : 0 ≤ (n.choose j : ℝ) * b ^ j * (1 - b) ^ (n - (j + 1)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb0 j))
      (pow_nonneg (sub_nonneg.mpr hb1) _)
  have hmul : ((j : ℝ) + 1) * binomTerm n b j ≤ ((j : ℝ) + 1) * binomTerm n b (j + 1) := by
    rw [h_lhs, h_rhs]
    exact mul_le_mul_of_nonneg_left hcoeff hbase
  exact le_of_mul_le_mul_left hmul hj1_pos

private lemma binomTerm_succ_le {n k j : ℕ} (hn : 0 < n) (hkj : k ≤ j) (hjn : j < n) :
    binomTerm n ((k : ℝ) / (n : ℝ)) (j + 1) ≤ binomTerm n ((k : ℝ) / (n : ℝ)) j := by
  set b : ℝ := (k : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk : k ≤ n := le_trans hkj (le_of_lt hjn)
  have hb0 : 0 ≤ b := div_nonneg (Nat.cast_nonneg k) hn_pos.le
  have hb1 : b ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hsub : n - j = (n - (j + 1)) + 1 := by omega
  have hchoose_nat : ((n.choose (j + 1) * (j + 1) : ℕ) : ℝ) = ((n.choose j * (n - j) : ℕ) : ℝ) :=
    by exact_mod_cast Nat.choose_succ_right_eq n j
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_sub (le_of_lt hjn)] at hchoose_nat
  have h_lhs : ((j : ℝ) + 1) * binomTerm n b j =
      (n.choose j : ℝ) * b ^ j * (1 - b) ^ (n - (j + 1)) * (((j : ℝ) + 1) * (1 - b)) := by
    dsimp [binomTerm]
    rw [hsub, pow_succ]
    ring
  have h_rhs : ((j : ℝ) + 1) * binomTerm n b (j + 1) =
      (n.choose j : ℝ) * b ^ j * (1 - b) ^ (n - (j + 1)) * (((n : ℝ) - (j : ℝ)) * b) := by
    dsimp [binomTerm]
    rw [pow_succ]
    calc
      ((j : ℝ) + 1) * ((n.choose (j + 1) : ℝ) * (b ^ j * b) * (1 - b) ^ (n - (j + 1))) =
          ((n.choose (j + 1) : ℝ) * ((j : ℝ) + 1)) * b ^ j * b * (1 - b) ^ (n - (j + 1)) := by
        ring
      _ = ((n.choose j : ℝ) * ((n : ℝ) - (j : ℝ))) * b ^ j * b * (1 - b) ^ (n - (j + 1)) := by
        rw [hchoose_nat]
      _ = (n.choose j : ℝ) * b ^ j * (1 - b) ^ (n - (j + 1)) * (((n : ℝ) - (j : ℝ)) * b) := by
        ring
  have hcoeff : ((n : ℝ) - (j : ℝ)) * b ≤ ((j : ℝ) + 1) * (1 - b) := by
    have hnb : (n : ℝ) * b = (k : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
    have hkj_real : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hkj
    have hkn_real : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (lt_of_le_of_lt hkj hjn)
    have hdiff : (n : ℝ) * (((j : ℝ) + 1) * (1 - b) - ((n : ℝ) - (j : ℝ)) * b) =
        (n : ℝ) * ((j : ℝ) - (k : ℝ)) + ((n : ℝ) - (k : ℝ)) := by
      calc
        (n : ℝ) * (((j : ℝ) + 1) * (1 - b) - ((n : ℝ) - (j : ℝ)) * b) =
            ((j : ℝ) + 1) * ((n : ℝ) - (n : ℝ) * b) - ((n : ℝ) - (j : ℝ)) * ((n : ℝ) * b) := by
          ring
        _ = ((j : ℝ) + 1) * ((n : ℝ) - (k : ℝ)) - ((n : ℝ) - (j : ℝ)) * (k : ℝ) := by rw [hnb]
        _ = (n : ℝ) * ((j : ℝ) - (k : ℝ)) + ((n : ℝ) - (k : ℝ)) := by ring
    have hprod_pos :
        0 < (n : ℝ) * (((j : ℝ) + 1) * (1 - b) - ((n : ℝ) - (j : ℝ)) * b) := by
      rw [hdiff]
      nlinarith
    have hsub_pos : 0 < ((j : ℝ) + 1) * (1 - b) - ((n : ℝ) - (j : ℝ)) * b :=
      pos_of_mul_pos_right hprod_pos hn_pos.le
    linarith
  have hbase : 0 ≤ (n.choose j : ℝ) * b ^ j * (1 - b) ^ (n - (j + 1)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb0 j))
      (pow_nonneg (sub_nonneg.mpr hb1) _)
  have hmul : ((j : ℝ) + 1) * binomTerm n b (j + 1) ≤ ((j : ℝ) + 1) * binomTerm n b j := by
    rw [h_lhs, h_rhs]
    exact mul_le_mul_of_nonneg_left hcoeff hbase
  exact le_of_mul_le_mul_left hmul hj1_pos

private lemma binomTerm_le_of_le_left {n k j m : ℕ} (hn : 0 < n) (hk : k ≤ n) (hjm : j ≤ m)
    (hmk : m ≤ k) :
    binomTerm n ((k : ℝ) / (n : ℝ)) j ≤ binomTerm n ((k : ℝ) / (n : ℝ)) m := by
  induction m, hjm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hjm ih =>
    exact le_trans (ih (by omega)) (binomTerm_le_succ hn hk (by omega))

private lemma binomTerm_le_self {n k j : ℕ} (hn : 0 < n) (hk : k ≤ n) (hj : j ≤ n) :
    binomTerm n ((k : ℝ) / (n : ℝ)) j ≤ binomTerm n ((k : ℝ) / (n : ℝ)) k := by
  rcases le_total j k with hjk | hkj
  · exact binomTerm_le_of_le_left hn hk hjk le_rfl
  · induction j, hkj using Nat.le_induction with
    | base => exact le_rfl
    | succ m hkm ih =>
      exact le_trans (binomTerm_succ_le hn hkm (by omega)) (ih (by omega))

private lemma pow_mul_one_sub_pow_eq_exp_neg_binEntropy {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) =
      Real.exp (-(n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [Real.binEntropy_zero]
  · rcases eq_or_lt_of_le hk with hkn_eq | hkn
    · subst hkn_eq
      have hdiv : (k : ℝ) / (k : ℝ) = 1 := div_self hn_pos.ne'
      rw [hdiv, Nat.sub_self, pow_zero, one_pow, mul_one, Real.binEntropy_one, mul_zero,
        Real.exp_zero]
    · set b : ℝ := (k : ℝ) / (n : ℝ)
      have hb0 : 0 < b := div_pos (Nat.cast_pos.mpr hk_pos) hn_pos
      have hb1 : b < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hkn)
      have h1b : 0 < 1 - b := sub_pos.mpr hb1
      have hpos : 0 < b ^ k * (1 - b) ^ (n - k) :=
        mul_pos (pow_pos hb0 k) (pow_pos h1b (n - k))
      have hnb : (n : ℝ) * b = (k : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
      have hn1b : (n : ℝ) * (1 - b) = ((n - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk]
        linarith
      have hlog : Real.log (b ^ k * (1 - b) ^ (n - k)) = -(n : ℝ) * Real.binEntropy b := by
        rw [Real.log_mul (pow_ne_zero k hb0.ne') (pow_ne_zero (n - k) h1b.ne'),
          Real.log_pow, Real.log_pow, ← hnb, ← hn1b,
          Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        dsimp [Real.negMulLog]
        ring
      rw [← Real.exp_log hpos, hlog]

/-- Single binomial term bound $\binom{n}{k} (k/n)^k (1 - k/n)^{n - k} \leq 1$. -/
theorem choose_mul_rpow_le_one {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) ≤ 1 := by
  set b : ℝ := (k : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb0 : 0 ≤ b := div_nonneg (Nat.cast_nonneg k) hn_pos.le
  have hb1 : b ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)
  have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  calc
    (n.choose k : ℝ) * b ^ k * (1 - b) ^ (n - k) = binomTerm n b k := rfl
    _ ≤ ∑ j ∈ Finset.range (n + 1), binomTerm n b j :=
      Finset.single_le_sum (fun j _ ↦ binomTerm_nonneg hb0 hb1 j) hk_mem
    _ = 1 := sum_range_binomTerm n b

/-- Upper bound $\binom{n}{k} \leq \exp(n h(k/n))$ for $0 < n$ and $k \leq n$. -/
theorem choose_le_exp_binEntropy {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (n.choose k : ℝ) ≤ Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ))) := by
  set b : ℝ := (k : ℝ) / (n : ℝ)
  have h1 := choose_mul_rpow_le_one hn hk
  rw [mul_assoc, pow_mul_one_sub_pow_eq_exp_neg_binEntropy hn hk] at h1
  have hexp_pos : 0 < Real.exp ((n : ℝ) * Real.binEntropy b) := Real.exp_pos _
  have hmul : (n.choose k : ℝ) * Real.exp (-(n : ℝ) * Real.binEntropy b) *
      Real.exp ((n : ℝ) * Real.binEntropy b) ≤ 1 * Real.exp ((n : ℝ) * Real.binEntropy b) :=
    mul_le_mul_of_nonneg_right h1 hexp_pos.le
  rw [mul_assoc, ← Real.exp_add] at hmul
  have hzero : -(n : ℝ) * Real.binEntropy b + (n : ℝ) * Real.binEntropy b = 0 := by ring
  simpa [hzero] using hmul

/-- Lower bound $1 \leq (n + 1) \binom{n}{k} (k/n)^k (1 - k/n)^{n - k}$ for $0 < n$ and
$k \leq n$. -/
theorem one_le_add_one_mul_choose_mul_rpow {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    1 ≤ ((n : ℝ) + 1) *
      ((n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k)) := by
  set b : ℝ := (k : ℝ) / (n : ℝ)
  have hle : ∑ j ∈ Finset.range (n + 1), binomTerm n b j ≤
      (Finset.range (n + 1)).card • binomTerm n b k :=
    Finset.sum_le_card_nsmul (Finset.range (n + 1)) (binomTerm n b) (binomTerm n b k)
      fun j hj ↦ binomTerm_le_self hn hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [sum_range_binomTerm, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hle
  exact hle

/-- Lower bound $\exp(n h(k/n)) / (n + 1) \leq \binom{n}{k}$ for $0 < n$ and $k \leq n$. -/
theorem exp_binEntropy_div_le_choose {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ))) / ((n : ℝ) + 1) ≤
      (n.choose k : ℝ) := by
  set b : ℝ := (k : ℝ) / (n : ℝ)
  have h1 := one_le_add_one_mul_choose_mul_rpow hn hk
  rw [mul_assoc ((n.choose k : ℝ)), pow_mul_one_sub_pow_eq_exp_neg_binEntropy hn hk] at h1
  have hexp_pos : 0 < Real.exp ((n : ℝ) * Real.binEntropy b) := Real.exp_pos _
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmul : 1 * Real.exp ((n : ℝ) * Real.binEntropy b) ≤
      (((n : ℝ) + 1) * ((n.choose k : ℝ) * Real.exp (-(n : ℝ) * Real.binEntropy b))) *
        Real.exp ((n : ℝ) * Real.binEntropy b) :=
    mul_le_mul_of_nonneg_right h1 hexp_pos.le
  have hzero : -(n : ℝ) * Real.binEntropy b + (n : ℝ) * Real.binEntropy b = 0 := by ring
  have hsimpl : (((n : ℝ) + 1) * ((n.choose k : ℝ) * Real.exp (-(n : ℝ) * Real.binEntropy b))) *
      Real.exp ((n : ℝ) * Real.binEntropy b) = ((n : ℝ) + 1) * (n.choose k : ℝ) := by
    calc
      (((n : ℝ) + 1) * ((n.choose k : ℝ) * Real.exp (-(n : ℝ) * Real.binEntropy b))) *
          Real.exp ((n : ℝ) * Real.binEntropy b) =
          ((n : ℝ) + 1) * (n.choose k : ℝ) *
            Real.exp (-(n : ℝ) * Real.binEntropy b + (n : ℝ) * Real.binEntropy b) := by
        rw [Real.exp_add]; ring
      _ = ((n : ℝ) + 1) * (n.choose k : ℝ) := by rw [hzero, Real.exp_zero, mul_one]
  rw [one_mul, hsimpl] at hmul
  rw [div_le_iff₀ hn1_pos]
  linarith

/-! ### Symmetric Binomial Cumulative Tail -/

/-- Symmetric binomial cumulative tail $F_n(k) = 2^{-n} \sum_{j=0}^k \binom{n}{j}$. -/
noncomputable def halfBinomTail (n k : ℕ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)

/-- Definitional unfolding of `halfBinomTail`. -/
lemma halfBinomTail_def (n k : ℕ) :
    halfBinomTail n k = ((2 : ℝ) ^ n)⁻¹ * ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) := by
  unfold halfBinomTail; rfl

/-- `halfBinomTail n k` is nonnegative. -/
theorem halfBinomTail_nonneg (n k : ℕ) : 0 ≤ halfBinomTail n k := by
  rw [halfBinomTail_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _)

private lemma halfBinomTail_eq_one_of_le {n k : ℕ} (hnk : n ≤ k) : halfBinomTail n k = 1 := by
  rw [halfBinomTail_def]
  have hsub : Finset.range (n + 1) ⊆ Finset.range (k + 1) :=
    Finset.range_mono (Nat.succ_le_succ hnk)
  have hsum : ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) := by
    symm
    refine Finset.sum_subset hsub fun j _ hj_not ↦ ?_
    have hlt : n < j := by
      rw [Finset.mem_range] at hj_not
      omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  have hpow : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hsum, hpow, inv_mul_cancel₀ (by positivity)]

/-- `halfBinomTail n k` is at most `1`. -/
theorem halfBinomTail_le_one (n k : ℕ) : halfBinomTail n k ≤ 1 := by
  rcases le_total k n with hkn | hnk
  · rw [halfBinomTail_def]
    have hsub : Finset.range (k + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (Nat.succ_le_succ hkn)
    have hle : ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) ≤
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ Nat.cast_nonneg _
    have hpow : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    calc
      ((2 : ℝ) ^ n)⁻¹ * ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) ≤
          ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n) := by
        rw [← hpow]
        exact mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  · rw [halfBinomTail_eq_one_of_le hnk]

/-- `halfBinomTail n` is monotone non-decreasing in the threshold `k`. -/
theorem halfBinomTail_mono {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    halfBinomTail n k₁ ≤ halfBinomTail n k₂ := by
  rw [halfBinomTail_def, halfBinomTail_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hk))
    fun j _ _ ↦ Nat.cast_nonneg _

/-- By symmetry of binomial coefficients, $F_n(k) \geq 1/2$ whenever $n \leq 2k$. -/
theorem halfBinomTail_ge_half_of_half_le {n k : ℕ} (hk : n ≤ 2 * k) :
    (1 / 2 : ℝ) ≤ halfBinomTail n k := by
  rcases le_total n k with hnk | hkn
  · rw [halfBinomTail_eq_one_of_le hnk]
    norm_num
  · have hnat : 2 ^ n ≤ 2 * ∑ j ∈ Finset.range (k + 1), n.choose j := by
      have hsplit : ∑ j ∈ Finset.range (n + 1), n.choose j =
          (∑ j ∈ Finset.range (k + 1), n.choose j) +
            ∑ j ∈ Finset.Ico (k + 1) (n + 1), n.choose j :=
        (Finset.sum_range_add_sum_Ico (fun j ↦ n.choose j) (Nat.succ_le_succ hkn)).symm
      have hupper : ∑ j ∈ Finset.Ico (k + 1) (n + 1), n.choose j ≤
          ∑ j ∈ Finset.range (k + 1), n.choose j := by
        have hrew : ∑ j ∈ Finset.Ico (k + 1) (n + 1), n.choose j =
            ∑ j ∈ Finset.Ico (k + 1) (n + 1), n.choose (n - j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
          exact (Nat.choose_symm hjn).symm
        rw [hrew]
        refine Finset.sum_le_sum_of_injOn (fun j ↦ n - j) ?_ ?_ (fun _ _ ↦ le_rfl)
          (fun _ _ _ ↦ Nat.zero_le _)
        · intro j₁ hj₁ j₂ hj₂ heq
          dsimp only at heq
          have hj₁n : j₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj₁).2
          have hj₂n : j₂ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj₂).2
          omega
        · intro i hi
          rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
          rcases Finset.mem_Ico.mp hj with ⟨hj1, hj2⟩
          rw [Finset.mem_range]
          omega
      rw [← Nat.sum_range_choose n, hsplit]
      omega
    have hreal : (2 : ℝ) ^ n ≤ 2 * ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) := by
      exact_mod_cast hnat
    rw [halfBinomTail_def]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc
      (1 : ℝ) = ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n := (inv_mul_cancel₀ hpow_pos.ne').symm
      _ ≤ ((2 : ℝ) ^ n)⁻¹ * (2 * ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) :=
        mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hpow_pos.le)
      _ = ((2 : ℝ) ^ n)⁻¹ * (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) * 2 := by ring

private lemma choose_le_of_le_of_two_mul_le {n j k : ℕ} (hjk : j ≤ k) (hk : 2 * k ≤ n) :
    n.choose j ≤ n.choose k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ m hjm ih =>
    have hlt_half : m < n / 2 := by omega
    exact le_trans (ih (by omega)) (Nat.choose_le_succ_of_lt_half_left hlt_half)

/-- Upper bound $F_n(k) \leq (n + 1) 2^{-n} \exp(n h(k/n))$ for $0 < n$ and $2k \leq n$. -/
theorem halfBinomTail_le_exp_binEntropy {n k : ℕ} (hn : 0 < n) (hk : 2 * k ≤ n) :
    halfBinomTail n k ≤
      ((n : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n * Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ))) := by
  have hkn : k ≤ n := by omega
  have hsum_le : ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) ≤
      ((n : ℝ) + 1) * (n.choose k : ℝ) := by
    have h1 : ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) ≤
        (Finset.range (k + 1)).card • (n.choose k : ℝ) :=
      Finset.sum_le_card_nsmul (Finset.range (k + 1)) (fun j ↦ (n.choose j : ℝ)) (n.choose k : ℝ)
        fun j hj ↦ Nat.cast_le.mpr
          (choose_le_of_le_of_two_mul_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hk)
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h1
    have hk1_le : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkn
    exact le_trans h1 (mul_le_mul_of_nonneg_right hk1_le (Nat.cast_nonneg _))
  rw [halfBinomTail_def, ← inv_pow]
  calc
    (2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) ≤
        (2 : ℝ)⁻¹ ^ n * (((n : ℝ) + 1) * (n.choose k : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (2 : ℝ)⁻¹ ^ n * (((n : ℝ) + 1) *
          Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (choose_le_exp_binEntropy hn hkn) (by positivity))
        (by positivity)
    _ = ((n : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n *
          Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ))) := by ring

/-- Lower bound $2^{-n} \exp(n h(k/n)) / (n + 1) \leq F_n(k)$ for $0 < n$ and $k \leq n$. -/
theorem exp_binEntropy_le_halfBinomTail {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (2 : ℝ)⁻¹ ^ n * Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ))) / ((n : ℝ) + 1) ≤
      halfBinomTail n k := by
  have hk_mem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  have hsingle : (n.choose k : ℝ) ≤ ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) :=
    Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg _) hk_mem
  rw [halfBinomTail_def, ← inv_pow]
  calc
    (2 : ℝ)⁻¹ ^ n * Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ))) / ((n : ℝ) + 1) =
        (2 : ℝ)⁻¹ ^ n * (Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ))) /
          ((n : ℝ) + 1)) := by ring
    _ ≤ (2 : ℝ)⁻¹ ^ n * (n.choose k : ℝ) :=
      mul_le_mul_of_nonneg_left (exp_binEntropy_div_le_choose hn hk) (by positivity)
    _ ≤ (2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) :=
      mul_le_mul_of_nonneg_left hsingle (by positivity)

/-! ### Multi-Codeword Collision Probability Bounds -/

private lemma one_sub_pow_ge_one_sub_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
    have hquad : 1 - ((m : ℝ) + 1) * x ≤ (1 - (m : ℝ) * x) * (1 - x) := by
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hxsq : 0 ≤ (m : ℝ) * (x * x) := mul_nonneg hm_nonneg (mul_nonneg hx0 hx0)
      linarith [show (1 - (m : ℝ) * x) * (1 - x) =
        1 - ((m : ℝ) + 1) * x + (m : ℝ) * (x * x) by ring]
    exact le_trans hquad hmul

private lemma one_add_mul_le_one_add_pow {x : ℝ} (hx0 : 0 ≤ x) (m : ℕ) :
    1 + (m : ℝ) * x ≤ (1 + x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul : (1 + (m : ℝ) * x) * (1 + x) ≤ (1 + x) ^ m * (1 + x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hquad : 1 + ((m : ℝ) + 1) * x ≤ (1 + (m : ℝ) * x) * (1 + x) := by
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hxsq : 0 ≤ (m : ℝ) * (x * x) := mul_nonneg hm_nonneg (mul_nonneg hx0 hx0)
      linarith [show (1 + (m : ℝ) * x) * (1 + x) =
        1 + ((m : ℝ) + 1) * x + (m : ℝ) * (x * x) by ring]
    exact le_trans hquad hmul

/-- Upper bound $1 - (1 - x)^m \leq \min(1, mx)$ for $x \in [0, 1]$ and $m \in \mathbb{N}$. -/
theorem one_sub_one_sub_pow_le_min {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (1 - x) ^ m ≤ min 1 ((m : ℝ) * x) := by
  refine le_min ?_ ?_
  · have hpow : 0 ≤ (1 - x) ^ m := pow_nonneg (sub_nonneg.mpr hx1) m
    linarith
  · linarith [one_sub_pow_ge_one_sub_mul hx0 hx1 m]

/-- Lower bound $\frac{1}{2} \min(1, mx) \leq 1 - (1 - x)^m$ for $x \in [0, 1]$ and
$m \in \mathbb{N}$. -/
theorem half_min_le_one_sub_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    (1 / 2 : ℝ) * min 1 ((m : ℝ) * x) ≤ 1 - (1 - x) ^ m := by
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hden_pos : 0 < 1 + (m : ℝ) * x := by positivity
  have h1x_nonneg : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have h1x2_nonneg : 0 ≤ 1 - x ^ 2 := by nlinarith
  have h1x2_le_one : 1 - x ^ 2 ≤ 1 := by nlinarith
  have hprod_le : (1 - x) ^ m * (1 + (m : ℝ) * x) ≤ 1 := by
    calc
      (1 - x) ^ m * (1 + (m : ℝ) * x) ≤ (1 - x) ^ m * (1 + x) ^ m :=
        mul_le_mul_of_nonneg_left (one_add_mul_le_one_add_pow hx0 m) (pow_nonneg h1x_nonneg m)
      _ = ((1 - x) * (1 + x)) ^ m := (mul_pow (1 - x) (1 + x) m).symm
      _ = (1 - x ^ 2) ^ m := by ring
      _ ≤ 1 ^ m := pow_le_pow_left₀ h1x2_nonneg h1x2_le_one m
      _ = 1 := one_pow m
  have hpow_le : (1 - x) ^ m ≤ 1 / (1 + (m : ℝ) * x) :=
    (le_div_iff₀ hden_pos).mpr hprod_le
  have hlower : ((m : ℝ) * x) / (1 + (m : ℝ) * x) ≤ 1 - (1 - x) ^ m := by
    have heq : 1 - 1 / (1 + (m : ℝ) * x) = ((m : ℝ) * x) / (1 + (m : ℝ) * x) := by
      field_simp [hden_pos.ne']
      ring
    linarith
  rcases le_total ((m : ℝ) * x) 1 with hmx_le | hmx_ge
  · calc
      (1 / 2 : ℝ) * min 1 ((m : ℝ) * x) ≤ (1 / 2 : ℝ) * ((m : ℝ) * x) :=
        mul_le_mul_of_nonneg_left (min_le_right 1 _) (by norm_num)
      _ = ((m : ℝ) * x) / 2 := by ring
      _ ≤ ((m : ℝ) * x) / (1 + (m : ℝ) * x) := by
        rw [div_le_div_iff₀ (by norm_num) hden_pos]
        nlinarith [mul_nonneg hm_nonneg hx0]
      _ ≤ 1 - (1 - x) ^ m := hlower
  · calc
      (1 / 2 : ℝ) * min 1 ((m : ℝ) * x) ≤ (1 / 2 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (min_le_left 1 _) (by norm_num)
      _ = 1 / 2 := mul_one _
      _ ≤ ((m : ℝ) * x) / (1 + (m : ℝ) * x) := by
        rw [div_le_div_iff₀ (by norm_num) hden_pos]
        linarith
      _ ≤ 1 - (1 - x) ^ m := hlower

/-! ### BSC Noise Weight Distribution Bounds -/

private lemma exp_nat_mul_fOne_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n k : ℕ}
    (hn : 0 < n) (hk : k ≤ n) :
    Real.exp ((n : ℝ) * fOne p ((k : ℝ) / (n : ℝ))) =
      Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ))) * p ^ k * (1 - p) ^ (n - k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hnb : (n : ℝ) * ((k : ℝ) / (n : ℝ)) = (k : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
  have harg : (n : ℝ) * fOne p ((k : ℝ) / (n : ℝ)) =
      (n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ)) +
        (k : ℝ) * Real.log p + ((n - k : ℕ) : ℝ) * Real.log (1 - p) := by
    rw [fOne_def, Real.log_div hp0.ne' h1p.ne', Nat.cast_sub hk]
    calc
      (n : ℝ) * (Real.log (1 - p) + Real.binEntropy ((k : ℝ) / (n : ℝ)) +
          ((k : ℝ) / (n : ℝ)) * (Real.log p - Real.log (1 - p))) =
          (n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ)) +
            ((n : ℝ) * ((k : ℝ) / (n : ℝ))) * (Real.log p - Real.log (1 - p)) +
            (n : ℝ) * Real.log (1 - p) := by ring
      _ = (n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ)) +
            (k : ℝ) * (Real.log p - Real.log (1 - p)) + (n : ℝ) * Real.log (1 - p) := by rw [hnb]
      _ = (n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ)) +
            (k : ℝ) * Real.log p + ((n : ℝ) - (k : ℝ)) * Real.log (1 - p) := by ring
  rw [harg, Real.exp_add, Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hp0 k),
    ← Real.log_pow, Real.exp_log (pow_pos h1p (n - k))]

/-- Upper bound $\binom{n}{k} p^k (1 - p)^{n - k} \leq \exp(n f_1(p, k/n))$ for $0 < p < 1$,
$0 < n$, and $k \leq n$. -/
theorem choose_mul_pow_le_exp_fOne {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n k : ℕ}
    (hn : 0 < n) (hk : k ≤ n) :
    (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤
      Real.exp ((n : ℝ) * fOne p ((k : ℝ) / (n : ℝ))) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [exp_nat_mul_fOne_eq hp0 hp1 hn hk]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (choose_le_exp_binEntropy hn hk) (pow_nonneg hp0.le k))
    (pow_nonneg h1p.le (n - k))

/-- Lower bound $\exp(n f_1(p, k/n)) / (n + 1) \leq \binom{n}{k} p^k (1 - p)^{n - k}$ for
$0 < p < 1$, $0 < n$, and $k \leq n$. -/
theorem exp_fOne_div_le_choose_mul_pow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n k : ℕ}
    (hn : 0 < n) (hk : k ≤ n) :
    Real.exp ((n : ℝ) * fOne p ((k : ℝ) / (n : ℝ))) / ((n : ℝ) + 1) ≤
      (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [exp_nat_mul_fOne_eq hp0 hp1 hn hk, mul_div_right_comm, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (exp_binEntropy_div_le_choose hn hk) (pow_nonneg hp0.le k))
    (pow_nonneg h1p.le (n - k))

end Papers.arxiv_2605_19991

end
