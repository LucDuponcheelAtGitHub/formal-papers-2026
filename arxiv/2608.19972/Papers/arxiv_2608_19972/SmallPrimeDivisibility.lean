module

/- Source paper attribution (adapted work):
   Adapted from: Aimin Guo, "Exceptional sets for compositions involving Euler's
   function, the sum-of-divisors function and Dedekind's function", arXiv:2608.19972,
   https://arxiv.org/abs/2608.19972. Copyright (c) 2026 Aimin Guo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import PaperLib.NumberTheory.LSeries.Classical

import PaperLib.NumberTheory.Sieve.PrimeAvoidance
import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Small-Prime Divisibility Criteria and Sieve Bounds for Totient, Dedekind Psi, and Divisor Sums

Develops pointwise prime-divisor divisibility criteria and quantitative analytic sieve bounds for
small prime-power divisors of `Nat.totient`, `ArithmeticFunction.dedekindPsi`, and
`ArithmeticFunction.sigma 1`:

1. **Pointwise Prime-Divisor Divisibility Criteria**: divisibility of `n.totient` by factors of
   `p - 1`, and of `dedekindPsi n` and `sigma 1 n` (assuming `¬ p ^ 2 ∣ n`) by factors of `p + 1`,
   together with concrete evaluations and sharpness witnesses at `n = 7` and `n = 9`.
2. **Prime Non-Divisibility Sieve Bounds (Dixit--Bhattacharjee)**: uniform bounds
   `≤ C * x * (log₂ x / log x) ^ (1 / (p - 1))` for `{n ∈ [1, ⌊x⌋₊] : p ∤ ψ(n)}` and
   `{n ∈ [1, ⌊x⌋₊] : p ∤ σ₁(n)}` across all primes `p` and `Real.exp (p : ℝ) ≤ x`, with exact
   counts at `p = 2, x = 8`.
3. **Uniform Small-Prime-Power Divisibility (`φ(n)`, `ψ(n)`, `σ(n)`)**: outside an exceptional set
   of size `≤ C * (x / (log₃ x) ^ 2)`, every `n ∈ [1, ⌊x⌋₊]` satisfies `p ^ a ∣ φ(n)`,
   `p ^ a ∣ ψ(n)`, and `p ^ a ∣ σ₁(n)` simultaneously for all prime powers
   `p ^ a < c * (log₂ x / log₃ x)` (in both `∃ E ⊆ Finset.Icc 1 ⌊x⌋₊` and `Nat.card` forms, plus
   pair specializations and an exceptional witness at `n = 1`).

## Main declarations

- `Papers.arxiv_2608_19972.dvd_totient_of_prime_dvd_of_dvd_sub_one`,
  `Papers.arxiv_2608_19972.two_dvd_totient_seven`.
- `Papers.arxiv_2608_19972.dvd_dedekindPsi_of_prime_dvd_of_dvd_add_one`,
  `Papers.arxiv_2608_19972.dvd_sigma_one_of_prime_dvd_of_not_sq_dvd`,
  `Papers.arxiv_2608_19972.two_dvd_dedekindPsi_nine`, `Papers.arxiv_2608_19972.sigma_one_nine`,
  `Papers.arxiv_2608_19972.not_two_dvd_sigma_one_nine`.
- `Papers.arxiv_2608_19972.exists_const_card_filter_not_dvd_dedekindPsi_le`,
  `Papers.arxiv_2608_19972.exists_const_card_filter_not_dvd_sigma_one_le`,
  `Papers.arxiv_2608_19972.card_filter_Icc_eight_not_two_dvd_dedekindPsi`,
  `Papers.arxiv_2608_19972.card_filter_Icc_eight_not_two_dvd_sigma_one`.
- `exists_finset_card_Icc_not_primePow_dvd_totient_dedekindPsi_sigma_one_le`,
  `Papers.arxiv_2608_19972.natCard_Icc_not_primePow_dvd_totient_dedekindPsi_sigma_one_le`,
  `Papers.arxiv_2608_19972.exists_finset_card_Icc_not_primePow_dvd_totient_and_dedekindPsi_le`,
  `Papers.arxiv_2608_19972.exists_finset_card_Icc_not_primePow_dvd_totient_and_sigma_one_le`,
  `Papers.arxiv_2608_19972.natCard_Icc_not_primePow_dvd_totient_and_dedekindPsi_le`,
  `Papers.arxiv_2608_19972.natCard_Icc_not_primePow_dvd_totient_and_sigma_one_le`,
  `Papers.arxiv_2608_19972.one_mem_of_not_primePow_dvd_sigma_one`,
  `Papers.arxiv_2608_19972.one_mem_of_not_primePow_dvd_totient_dedekindPsi_sigma_one`,
  `Papers.arxiv_2608_19972.two_lt_threshold_witness`.

## Source correspondence

- `main.tex` (`arXiv:2608.19972v2`):
  - Section 2 (`\label{main1-lemma}`, line 410):
    `dvd_dedekindPsi_of_prime_dvd_of_dvd_add_one`,
    `exists_const_card_filter_not_dvd_dedekindPsi_le`,
    `card_filter_Icc_eight_not_two_dvd_dedekindPsi`.
  - Section 5 (`S_p(x)`, line 1650): `dvd_sigma_one_of_prime_dvd_of_not_sq_dvd`,
    `exists_const_card_filter_not_dvd_sigma_one_le`,
    `card_filter_Icc_eight_not_two_dvd_sigma_one`,
    `sigma_one_nine`, `not_two_dvd_sigma_one_nine`.
  - Section 2 (`\label{div-lemma}`, `\label{div-lemma1}`):
    `dvd_totient_of_prime_dvd_of_dvd_sub_one`, `two_dvd_totient_seven`,
    `two_dvd_dedekindPsi_nine`,
    `exists_finset_card_Icc_not_primePow_dvd_totient_dedekindPsi_sigma_one_le`,
    `natCard_Icc_not_primePow_dvd_totient_dedekindPsi_sigma_one_le`,
    `exists_finset_card_Icc_not_primePow_dvd_totient_and_dedekindPsi_le`,
    `exists_finset_card_Icc_not_primePow_dvd_totient_and_sigma_one_le`,
    `natCard_Icc_not_primePow_dvd_totient_and_dedekindPsi_le`,
    `natCard_Icc_not_primePow_dvd_totient_and_sigma_one_le`,
    `one_mem_of_not_primePow_dvd_sigma_one`,
    `one_mem_of_not_primePow_dvd_totient_dedekindPsi_sigma_one`,
    `two_lt_threshold_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2608_19972

/-! ### Section 1: Pointwise Prime-Divisor Divisibility Criteria -/

section PointwiseCriteria

/-- If `p` is prime, `p ∣ n`, and `d ∣ p - 1`, then `d ∣ n.totient`. -/
theorem dvd_totient_of_prime_dvd_of_dvd_sub_one {p d n : ℕ} (hp : p.Prime)
    (hpn : p ∣ n) (hd : d ∣ p - 1) : d ∣ n.totient :=
  hd.trans (Nat.totient_prime hp ▸ Nat.totient_dvd_of_dvd hpn)

/-- Concrete positive witness for `dvd_totient_of_prime_dvd_of_dvd_sub_one` at `n = 7`. -/
theorem two_dvd_totient_seven : 2 ∣ (7 : ℕ).totient :=
  dvd_totient_of_prime_dvd_of_dvd_sub_one (by decide) (dvd_refl 7) (by decide)

/-- If `p` is prime, `p ∣ n`, and `d ∣ p + 1`, then `d ∣ ArithmeticFunction.dedekindPsi n`. -/
theorem dvd_dedekindPsi_of_prime_dvd_of_dvd_add_one {p d n : ℕ} (hp : p.Prime)
    (hpn : p ∣ n) (hd : d ∣ p + 1) : d ∣ ArithmeticFunction.dedekindPsi n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hmul : ArithmeticFunction.dedekindPsi n =
      ArithmeticFunction.dedekindPsi (p ^ n.factorization p) *
        ArithmeticFunction.dedekindPsi (ordCompl[p] n) := by
    have hcop := (Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
    exact ArithmeticFunction.isMultiplicative_dedekindPsi.map_mul_of_coprime hcop
  have hk : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hn hpn
  have hpsi_pow : ArithmeticFunction.dedekindPsi (p ^ n.factorization p) =
      p ^ (n.factorization p - 1) * (p + 1) := by
    rw [ArithmeticFunction.dedekindPsi_apply_prime_pow hp hk]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n.factorization p ≠ 0)
    rw [hm, Nat.add_sub_cancel, pow_succ]; ring
  rw [hmul, hpsi_pow] at *
  exact hd.trans (dvd_mul_of_dvd_left (dvd_mul_left (p + 1) _) _)

/-- If `p` is prime, `p ∣ n`, `¬ p ^ 2 ∣ n`, and `d ∣ p + 1`, then
`d ∣ ArithmeticFunction.sigma 1 n`. -/
theorem dvd_sigma_one_of_prime_dvd_of_not_sq_dvd {p d n : ℕ} (hp : p.Prime)
    (hpn : p ∣ n) (hp2n : ¬ p ^ 2 ∣ n) (hd : d ∣ p + 1) : d ∣ ArithmeticFunction.sigma 1 n := by
  have hn : n ≠ 0 := by rintro rfl; exact hp2n (dvd_zero _)
  have hfac1 : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hn hpn
  have hfac2 : ¬ 2 ≤ n.factorization p := by rwa [← hp.pow_dvd_iff_le_factorization hn]
  have hfac : n.factorization p = 1 := by omega
  have hmul : ArithmeticFunction.sigma 1 n =
      ArithmeticFunction.sigma 1 (p ^ n.factorization p) *
        ArithmeticFunction.sigma 1 (ordCompl[p] n) := by
    have hcop := (Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hsig_p : ArithmeticFunction.sigma 1 (p ^ n.factorization p) = p + 1 := by
    rw [hfac, pow_one]
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      ArithmeticFunction.sigma_one_apply_prime_pow hp (i := 1)
  exact hd.trans (by rw [hmul, hsig_p]; exact dvd_mul_right _ _)

/-- Concrete positive witness for `dvd_dedekindPsi_of_prime_dvd_of_dvd_add_one`
at `n = 9 = 3 ^ 2`. -/
theorem two_dvd_dedekindPsi_nine : 2 ∣ ArithmeticFunction.dedekindPsi 9 :=
  dvd_dedekindPsi_of_prime_dvd_of_dvd_add_one Nat.prime_three (by decide) (by decide)

/-- Exact evaluation `ArithmeticFunction.sigma 1 9 = 13`. -/
theorem sigma_one_nine : ArithmeticFunction.sigma 1 9 = 13 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three (i := 2)
  norm_num [Finset.sum_range_succ] at h; exact h

/-- Sharpness witness for `dvd_sigma_one_of_prime_dvd_of_not_sq_dvd`:
at `p = 3`, `n = 9`, and `d = 2`, we have `3 ∣ 9` and `2 ∣ 3 + 1`, yet
`¬ 2 ∣ ArithmeticFunction.sigma 1 9` (since `ArithmeticFunction.sigma 1 9 = 13`), demonstrating
that `¬ p ^ 2 ∣ n` is essential. -/
theorem not_two_dvd_sigma_one_nine : ¬ 2 ∣ ArithmeticFunction.sigma 1 9 := by
  rw [sigma_one_nine]; decide

end PointwiseCriteria

/-! ### Common Sieve and Analytic Helpers -/

section Helpers

private lemma modEq_one_dvd_sub_one {d r : ℕ} (hr : 1 ≤ r) (h : (r : ℤ) ≡ 1 [ZMOD (d : ℤ)]) :
    d ∣ r - 1 := by
  have hdvd : (d : ℤ) ∣ (r : ℤ) - 1 := h.symm.dvd
  exact_mod_cast (by rwa [Nat.cast_sub hr, Nat.cast_one] : (d : ℤ) ∣ ((r - 1 : ℕ) : ℤ))

private lemma modEq_neg_one_dvd_add_one {d r : ℕ} (h : (r : ℤ) ≡ -1 [ZMOD (d : ℤ)]) :
    d ∣ r + 1 := by
  have hdvd : (d : ℤ) ∣ (r : ℤ) - (-1) := h.symm.dvd
  have hcast : ((r + 1 : ℕ) : ℤ) = (r : ℤ) - (-1) := by push_cast; ring
  exact_mod_cast (hcast ▸ hdvd : (d : ℤ) ∣ ((r + 1 : ℕ) : ℤ))

private lemma card_filter_Icc_dvd_le (N d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 N).filter (d ∣ ·)).card ≤ N / d := by
  refine (Finset.card_le_card (show (Finset.Icc 1 N).filter (d ∣ ·) ⊆
    (Finset.Icc 1 (N / d)).image (d * ·) from fun k hk ↦ ?_)).trans
    (Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]))
  rcases Finset.mem_filter.mp hk with ⟨hkI, j, rfl⟩
  rcases Finset.mem_Icc.mp hkI with ⟨h1, hN⟩
  refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
  · rcases eq_or_ne j 0 with rfl | _ <;> [simp at h1; omega]
  · exact (Nat.le_div_iff_mul_le hd).mpr (mul_comm d j ▸ hN)

private lemma sum_Icc_inv_sq_le_inv {M N : ℕ} (hM : 1 ≤ M) :
    ∑ q ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  rcases lt_or_ge N (M + 1) with hlt | hle
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hstep : ∀ q : ℕ, 2 ≤ q →
        (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ) := by
      intro q hq
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
      have hqp : (0 : ℝ) < q := by linarith
      have hq1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
      have hq1p : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
      have hdiff : 1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ) =
          1 / (((q - 1 : ℕ) : ℝ) * (q : ℝ)) := by
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
        field_simp [hqp.ne', hq1_ne]; ring
      rw [hdiff]
      refine one_div_le_one_div_of_le (mul_pos hq1p hqp) ?_
      rw [sq, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; nlinarith
    have htele : ∀ K : ℕ, M + 1 ≤ K →
        ∑ q ∈ Finset.Icc (M + 1) K, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / (M : ℝ) - 1 / (K : ℝ) := by
      intro K hK; induction K, hK using Nat.le_induction with
      | base => rw [Finset.Icc_self, Finset.sum_singleton]; simpa using hstep (M + 1) (by omega)
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hsk := hstep (k + 1) (by omega); rw [Nat.add_sub_cancel] at hsk; linarith
    have hKp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    linarith [htele N hle, show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

private lemma card_filter_Icc_sq_dvd_le {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 ≤ x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ ∃ q ∈ Finset.Icc (M + 1) ⌊x⌋₊, q ^ 2 ∣ n)).card : ℝ) ≤ x / (M : ℝ) := by
  have hsub : (Finset.Icc 1 ⌊x⌋₊).filter
      (fun n ↦ ∃ q ∈ Finset.Icc (M + 1) ⌊x⌋₊, q ^ 2 ∣ n) ⊆
      (Finset.Icc (M + 1) ⌊x⌋₊).biUnion
        (fun q ↦ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ q ^ 2 ∣ n)) := fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hnI, q, hq, hdvd⟩
    exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hnI, hdvd⟩⟩
  refine (Nat.cast_le (α := ℝ).mpr ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans
    ?_
  rw [Nat.cast_sum]
  calc ∑ q ∈ Finset.Icc (M + 1) ⌊x⌋₊,
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ q ^ 2 ∣ n)).card : ℝ)
      ≤ ∑ q ∈ Finset.Icc (M + 1) ⌊x⌋₊, x / (q : ℝ) ^ 2 := Finset.sum_le_sum fun q hq ↦ by
        have hqp : 0 < q ^ 2 := pow_pos (by have := (Finset.mem_Icc.mp hq).1; omega) 2
        have hqpR : (0 : ℝ) < (q : ℝ) ^ 2 := by exact_mod_cast hqp
        have hd2 : ((((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ q ^ 2 ∣ n)).card : ℝ)) ≤
            (⌊x⌋₊ : ℝ) / (q : ℝ) ^ 2 := by
          rw [le_div_iff₀ hqpR]
          exact_mod_cast (Nat.mul_le_mul_right (q ^ 2)
            (card_filter_Icc_dvd_le ⌊x⌋₊ (q ^ 2) hqp)).trans (Nat.div_mul_le_self ⌊x⌋₊ (q ^ 2))
        exact hd2.trans (div_le_div_of_nonneg_right (Nat.floor_le hx) hqpR.le)
    _ = x * ∑ q ∈ Finset.Icc (M + 1) ⌊x⌋₊, (1 : ℝ) / (q : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
    _ ≤ x * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_inv hM) hx
    _ = x / (M : ℝ) := by ring

private lemma natCard_Icc_eq_filter_card {P : ℕ → Prop} [DecidablePred P] (x : ℝ) :
    Nat.card {n : ℕ // n ∈ Finset.Icc 1 ⌊x⌋₊ ∧ P n} =
      ((Finset.Icc 1 ⌊x⌋₊).filter P).card := by
  rw [← Fintype.card_coe ((Finset.Icc 1 ⌊x⌋₊).filter P), ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)

private lemma natCard_Icc_le_of_finset {P : ℕ → Prop} {x : ℝ} {E : Finset ℕ}
    (hE : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, n ∉ E → P n) :
    Nat.card {n : ℕ // n ∈ Finset.Icc 1 ⌊x⌋₊ ∧ ¬ P n} ≤ E.card := by
  classical
  have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ P n) ⊆ E := fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnot⟩
    exact by_contra fun hmem ↦ hnot (hE n hnI hmem)
  rw [natCard_Icc_eq_filter_card]; exact Finset.card_le_card hsub

private lemma sum_primesLE_indicator_eq_filter {d : ℕ} {a : ℤ} {x : ℝ} (hx : 0 ≤ x)
    (P : ℕ → Prop) [DecidablePred P] :
    ∑ q ∈ Nat.primesLE ⌊x⌋₊,
        ({q : ℕ | q.Prime ∧ P q ∧ (q : ℤ) ≡ a [ZMOD (d : ℤ)]}).indicator
          (fun q ↦ (1 : ℝ) / (q : ℝ)) q =
      ∑ q ∈ (Nat.primesMod d a x).filter P, (1 / (q : ℝ)) := by
  classical
  simp_rw [Set.indicator_apply]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext q
  simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primesMod_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨hqx, hqp⟩, _, hPq, hqm⟩ ↦ ⟨⟨hqp, (Nat.le_floor_iff hx).mp hqx, hqm⟩, hPq⟩,
    fun ⟨⟨hqp, hqx, hqm⟩, hPq⟩ ↦ ⟨⟨Nat.le_floor hqx, hqp⟩, hqp, hPq, hqm⟩⟩

end Helpers

/-! ### Section 2: Prime Non-Divisibility Sieve Bounds (Dixit--Bhattacharjee) -/

section DixitBhattacharjee

private lemma exp_two_gt_three : (3 : ℝ) < Real.exp 2 := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  nlinarith

private lemma exp_two_lt_7_4 : Real.exp 2 < 7.4 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  nlinarith

private lemma prime_non_dvd_small_x_bound {p : ℕ} (hp : p.Prime) {x : ℝ}
    (hx_lo : Real.exp (p : ℝ) ≤ x) (hx_hi : x ≤ Real.exp (Real.exp (p : ℝ))) :
    x ≤ 11 * x * (Real.log (Real.log x) / Real.log x) ^ (1 / ((p : ℝ) - 1)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hexpp_pos : 0 < Real.exp (p : ℝ) := Real.exp_pos (p : ℝ)
  have hx_pos : 0 < x := hexpp_pos.trans_le hx_lo
  have hlogx_ge_p : (p : ℝ) ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log hexpp_pos hx_lo
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogx_le : Real.log x ≤ Real.exp (p : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log hx_pos hx_hi
  have hllx_ge : Real.log 2 ≤ Real.log (Real.log x) :=
    Real.log_le_log zero_lt_two (hp2.trans hlogx_ge_p)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hrpow_mono :
      (Real.log 2 / Real.exp (p : ℝ)) ^ (1 / ((p : ℝ) - 1)) ≤
        (Real.log (Real.log x) / Real.log x) ^ (1 / ((p : ℝ) - 1)) :=
    Real.rpow_le_rpow (by positivity)
      (div_le_div₀ (hlog2_pos.le.trans hllx_ge) hllx_ge hlogx_pos hlogx_le) (by positivity)
  have hrpow_split :
      (Real.log 2 / Real.exp (p : ℝ)) ^ (1 / ((p : ℝ) - 1)) =
        (Real.log 2) ^ (1 / ((p : ℝ) - 1)) * Real.exp (-(p : ℝ) / ((p : ℝ) - 1)) := by
    rw [Real.div_rpow hlog2_pos.le hexpp_pos.le, div_eq_mul_inv]
    congr 1
    rw [← Real.rpow_neg hexpp_pos.le, Real.rpow_def_of_pos hexpp_pos, Real.log_exp]
    congr 1; ring
  have hlog2_rpow : Real.log 2 ≤ (Real.log 2) ^ (1 / ((p : ℝ) - 1)) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hlog2_pos hlog2_le1
      (div_le_one_of_le₀ (by linarith) hp1_pos.le : 1 / ((p : ℝ) - 1) ≤ 1)
  have hexp_rpow : Real.exp (-2) ≤ Real.exp (-(p : ℝ) / ((p : ℝ) - 1)) :=
    Real.exp_le_exp.mpr (by rw [neg_div, neg_le_neg_iff, div_le_iff₀ hp1_pos]; linarith)
  have hnum : (1 : ℝ) ≤ 11 * (Real.log 2 * Real.exp (-2)) := by
    have hlog2_gt : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    rw [Real.exp_neg, ← div_eq_mul_inv, show 11 * (Real.log 2 / Real.exp 2) =
      (11 * Real.log 2) / Real.exp 2 by ring, one_le_div (Real.exp_pos 2)]
    linarith [exp_two_lt_7_4]
  have hprod : Real.log 2 * Real.exp (-2) ≤
      (Real.log (Real.log x) / Real.log x) ^ (1 / ((p : ℝ) - 1)) :=
    (mul_le_mul hlog2_rpow hexp_rpow (Real.exp_pos _).le (by positivity)).trans
      (hrpow_split.symm.le.trans hrpow_mono)
  nlinarith

private lemma small_x_filter_le (P : ℕ → Prop) [DecidablePred P] {p : ℕ} (hp : p.Prime)
    {x C : ℝ} (hC : 11 ≤ C) (hx_lo : Real.exp (p : ℝ) ≤ x)
    (hx_hi : x ≤ Real.exp (Real.exp (p : ℝ))) :
    (((Finset.Icc 1 ⌊x⌋₊).filter P).card : ℝ) ≤
      C * x * (Real.log (Real.log x) / Real.log x) ^ (1 / ((p : ℝ) - 1)) := by
  have hx_pos : 0 < x := (Real.exp_pos (p : ℝ)).trans_le hx_lo
  have hlogx_ge : (p : ℝ) ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_lo
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hrpow_nn : 0 ≤ (Real.log (Real.log x) / Real.log x) ^ (1 / ((p : ℝ) - 1)) :=
    Real.rpow_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (by linarith)) _
  have hc : ((Finset.Icc 1 ⌊x⌋₊).filter P).card ≤ ⌊x⌋₊ :=
    (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
  exact ((Nat.cast_le.mpr hc).trans (Nat.floor_le hx_pos.le)).trans
    ((prime_non_dvd_small_x_bound hp hx_lo hx_hi).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hx_pos.le) hrpow_nn))

private lemma prime_non_dvd_avoidance_bound (C_sw : ℝ)
    (hSW : ∀ (d : ℕ), 1 ≤ d → ∀ (a : ℤ), IsCoprime a (d : ℤ) →
      ∀ (y x : ℝ), 3 ≤ y → y ≤ x → (d : ℝ) ≤ (Real.log y) ^ (1 : ℝ) →
        |(∑ p ∈ (Nat.primesMod d a x).filter (fun p : ℕ ↦ y < (p : ℝ)), (1 / (p : ℝ))) -
            (Real.log (Real.log x) - Real.log (Real.log y)) / (d.totient : ℝ)| ≤
          C_sw / ((d.totient : ℝ) * (Real.log y) ^ (1 : ℝ)))
    {p : ℕ} (hp : p.Prime) {x : ℝ} (hx_gt : Real.exp (Real.exp (p : ℝ)) < x) :
    let K : Set ℕ :=
      {q : ℕ | q.Prime ∧ (Real.log x < (q : ℝ) ∧ (q : ℝ) ≤ x) ∧ (q : ℤ) ≡ -1 [ZMOD (p : ℤ)]}
    (∀ q ∈ K, q.Prime) ∧
      (Nat.card {n : ℕ // n ∈ Finset.Icc 1 ⌊x⌋₊ ∧ ∀ q ∈ K, ¬ q ∣ n} : ℝ) ≤
        (25 * Real.exp 24 * Real.exp (C_sw / 2)) * x *
          (Real.log (Real.log x) / Real.log x) ^ (1 / ((p : ℝ) - 1)) := by
  intro K
  refine ⟨fun _ hq ↦ hq.1, ?_⟩
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hexpp_pos : 0 < Real.exp (p : ℝ) := Real.exp_pos (p : ℝ)
  have hx_pos : 0 < x := (Real.exp_pos _).trans hx_gt
  have hx1 : 1 ≤ x := (Real.one_le_exp hexpp_pos.le).trans hx_gt.le
  have hlogx_gt : Real.exp (p : ℝ) < Real.log x := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hx_gt
  have hlogx_3 : 3 ≤ Real.log x :=
    (exp_two_gt_three.le.trans (Real.exp_le_exp.mpr hp2)).trans hlogx_gt.le
  have hlogx_pos : 0 < Real.log x := by linarith
  have hllx_gt : (p : ℝ) < Real.log (Real.log x) := by
    simpa [Real.log_exp] using Real.log_lt_log hexpp_pos hlogx_gt
  have hllx_pos : 0 < Real.log (Real.log x) := by linarith
  have hsw := hSW p hp.one_le (-1) ⟨-1, 0, by ring⟩ (Real.log x) x hlogx_3
    (by linarith [Real.log_le_sub_one_of_pos hx_pos]) (by simpa [Real.rpow_one] using hllx_gt.le)
  rw [Real.rpow_one, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one] at hsw
  have herr_le : C_sw / (((p : ℝ) - 1) * Real.log (Real.log x)) ≤ C_sw / 2 := by
    have hC_nn : 0 ≤ C_sw := (div_nonneg_iff.mp ((abs_nonneg _).trans hsw)).elim
      (fun h ↦ h.1) (fun h ↦ by linarith [mul_pos hp1_pos hllx_pos])
    exact div_le_div_of_nonneg_left hC_nn zero_lt_two (by nlinarith)
  have hsum_eq :
      ∑ q ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun q ↦ (1 : ℝ) / (q : ℝ)) q =
        ∑ q ∈ (Nat.primesMod p (-1) x).filter (fun q : ℕ ↦ Real.log x < (q : ℝ)),
          (1 / (q : ℝ)) := by
    classical
    rw [sum_primesLE_indicator_eq_filter hx_pos.le (fun q : ℕ ↦ Real.log x < (q : ℝ) ∧ (q : ℝ) ≤ x)]
    refine Finset.sum_congr (Finset.ext fun q ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, Nat.mem_primesMod_iff]
    exact ⟨fun ⟨hq, h1, _⟩ ↦ ⟨hq, h1⟩, fun ⟨hq, h1⟩ ↦ ⟨hq, h1, hq.2.1⟩⟩
  have hsum_ge :
      (Real.log (Real.log x) - Real.log (Real.log (Real.log x))) / ((p : ℝ) - 1) - C_sw / 2 ≤
        ∑ q ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun q ↦ (1 : ℝ) / (q : ℝ)) q := by
    rw [hsum_eq]; linarith [(abs_le.mp hsw).1]
  have hexp_le :
      Real.exp (-∑ q ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun q ↦ (1 : ℝ) / (q : ℝ)) q) ≤
        Real.exp (C_sw / 2) *
          (Real.log (Real.log x) / Real.log x) ^ (1 / ((p : ℝ) - 1)) := by
    have hneg : -(Real.log (Real.log x) - Real.log (Real.log (Real.log x))) / ((p : ℝ) - 1) =
        -((Real.log (Real.log x) - Real.log (Real.log (Real.log x))) / ((p : ℝ) - 1)) :=
      neg_div _ _
    have hlog_eq : -(Real.log (Real.log x) - Real.log (Real.log (Real.log x))) / ((p : ℝ) - 1) =
        Real.log (Real.log (Real.log x) / Real.log x) * (1 / ((p : ℝ) - 1)) := by
      rw [Real.log_div hllx_pos.ne' hlogx_pos.ne']; ring
    calc Real.exp (-∑ q ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun q ↦ (1 : ℝ) / (q : ℝ)) q)
        ≤ Real.exp (C_sw / 2 +
            -(Real.log (Real.log x) - Real.log (Real.log (Real.log x))) / ((p : ℝ) - 1)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (C_sw / 2) *
            Real.exp (Real.log (Real.log (Real.log x) / Real.log x) * (1 / ((p : ℝ) - 1))) := by
          rw [Real.exp_add, hlog_eq]
      _ = Real.exp (C_sw / 2) *
            (Real.log (Real.log x) / Real.log x) ^ (1 / ((p : ℝ) - 1)) := by
          rw [Real.rpow_def_of_pos (div_pos hllx_pos hlogx_pos)]
  refine (Nat.natCard_Icc_not_dvd_le K (fun _ hq ↦ hq.1) hx1).trans ?_
  calc (25 * Real.exp 24) * x *
          Real.exp (-∑ q ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun q ↦ (1 : ℝ) / (q : ℝ)) q)
      ≤ (25 * Real.exp 24) * x *
          (Real.exp (C_sw / 2) * (Real.log (Real.log x) / Real.log x) ^ (1 / ((p : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (25 * Real.exp 24 * Real.exp (C_sw / 2)) * x *
          (Real.log (Real.log x) / Real.log x) ^ (1 / ((p : ℝ) - 1)) := by ring

/-- Dixit--Bhattacharjee prime non-divisibility sieve bound for `ArithmeticFunction.dedekindPsi`:
there exists `C > 0` such that for every prime `p` and every real `x ≥ exp p`,
`# {n ∈ [1, ⌊x⌋₊] : p ∤ ψ(n)} ≤ C * x * (log₂ x / log x) ^ (1 / (p - 1))`. -/
theorem exists_const_card_filter_not_dvd_dedekindPsi_le :
    ∃ C > 0, ∀ (p : ℕ), p.Prime → ∀ (x : ℝ), Real.exp (p : ℝ) ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ p ∣ ArithmeticFunction.dedekindPsi n)).card : ℝ) ≤
        C * x * (Real.log (Real.log x) / Real.log x) ^ (1 / ((p : ℝ) - 1)) := by
  classical
  obtain ⟨C_sw, hC_sw, hSW⟩ := Nat.exists_abs_sum_inv_primesMod_filter_gt_sub_le 1 1 zero_lt_one
  refine ⟨max 11 (25 * Real.exp 24 * Real.exp (C_sw / 2)), by positivity, fun p hp x hx ↦ ?_⟩
  rcases le_or_gt x (Real.exp (Real.exp (p : ℝ))) with hx_le | hx_gt
  · exact small_x_filter_le (fun n ↦ ¬ p ∣ ArithmeticFunction.dedekindPsi n) hp
      (le_max_left _ _) hx hx_le
  · let K : Set ℕ :=
      {q : ℕ | q.Prime ∧ (Real.log x < (q : ℝ) ∧ (q : ℝ) ≤ x) ∧ (q : ℤ) ≡ -1 [ZMOD (p : ℤ)]}
    obtain ⟨_, hbd⟩ := prime_non_dvd_avoidance_bound C_sw hSW hp hx_gt
    have hsub :
        ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ p ∣ ArithmeticFunction.dedekindPsi n)).card ≤
          Nat.card {n : ℕ // n ∈ Finset.Icc 1 ⌊x⌋₊ ∧ ∀ q ∈ K, ¬ q ∣ n} := by
      rw [natCard_Icc_eq_filter_card]
      refine Finset.card_le_card fun n hn ↦ ?_
      rcases Finset.mem_filter.mp hn with ⟨hnI, hndvd⟩
      exact Finset.mem_filter.mpr ⟨hnI, fun q hq hqn ↦ hndvd
        (dvd_dedekindPsi_of_prime_dvd_of_dvd_add_one hq.1 hqn (modEq_neg_one_dvd_add_one hq.2.2))⟩
    have hx_pos : 0 < x := (Real.exp_pos (p : ℝ)).trans_le hx
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hlogx_2 : 2 ≤ Real.log x := hp2.trans
      (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx)
    have hrpow_nn : 0 ≤ (Real.log (Real.log x) / Real.log x) ^ (1 / ((p : ℝ) - 1)) :=
      Real.rpow_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (by linarith)) _
    exact ((Nat.cast_le.mpr hsub).trans hbd).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hx_pos.le) hrpow_nn)

/-- Dixit--Bhattacharjee prime non-divisibility sieve bound for `ArithmeticFunction.sigma 1`:
there exists `C > 0` such that for every prime `p` and every real `x ≥ exp p`,
`# {n ∈ [1, ⌊x⌋₊] : p ∤ σ₁(n)} ≤ C * x * (log₂ x / log x) ^ (1 / (p - 1))`. -/
theorem exists_const_card_filter_not_dvd_sigma_one_le :
    ∃ C > 0, ∀ (p : ℕ), p.Prime → ∀ (x : ℝ), Real.exp (p : ℝ) ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ p ∣ ArithmeticFunction.sigma 1 n)).card : ℝ) ≤
        C * x * (Real.log (Real.log x) / Real.log x) ^ (1 / ((p : ℝ) - 1)) := by
  classical
  obtain ⟨C_sw, hC_sw, hSW⟩ := Nat.exists_abs_sum_inv_primesMod_filter_gt_sub_le 1 1 zero_lt_one
  refine ⟨max 11 (25 * Real.exp 24 * Real.exp (C_sw / 2) + 2), by positivity, fun p hp x hx ↦ ?_⟩
  rcases le_or_gt x (Real.exp (Real.exp (p : ℝ))) with hx_le | hx_gt
  · exact small_x_filter_le (fun n ↦ ¬ p ∣ ArithmeticFunction.sigma 1 n) hp
      (le_max_left _ _) hx hx_le
  · have hx_pos : 0 < x := (Real.exp_pos (p : ℝ)).trans_le hx
    let K : Set ℕ :=
      {q : ℕ | q.Prime ∧ (Real.log x < (q : ℝ) ∧ (q : ℝ) ≤ x) ∧ (q : ℤ) ≡ -1 [ZMOD (p : ℤ)]}
    obtain ⟨_, hbd_avoid⟩ := prime_non_dvd_avoidance_bound C_sw hSW hp hx_gt
    let M : ℕ := ⌊Real.log x⌋₊
    let A := (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ∀ q ∈ K, ¬ q ∣ n)
    let B := (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ∃ q ∈ Finset.Icc (M + 1) ⌊x⌋₊, q ^ 2 ∣ n)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hlogx_gt : Real.exp (p : ℝ) < Real.log x := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hx_gt
    have hlogx_3 : 3 ≤ Real.log x :=
      (exp_two_gt_three.le.trans (Real.exp_le_exp.mpr hp2)).trans hlogx_gt.le
    have hsub :
        (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ p ∣ ArithmeticFunction.sigma 1 n) ⊆ A ∪ B := by
      intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnI, hndvd⟩
      by_cases hA : ∀ q ∈ K, ¬ q ∣ n
      · exact Finset.mem_union_left B (Finset.mem_filter.mpr ⟨hnI, hA⟩)
      · push Not at hA; rcases hA with ⟨q, hqK, hqn⟩
        have hq2n : q ^ 2 ∣ n := by_contra fun hnsq ↦ hndvd
          (dvd_sigma_one_of_prime_dvd_of_not_sq_dvd hqK.1 hqn hnsq
            (modEq_neg_one_dvd_add_one hqK.2.2))
        exact Finset.mem_union_right A (Finset.mem_filter.mpr ⟨hnI, q, Finset.mem_Icc.mpr
          ⟨Nat.succ_le_of_lt ((Nat.floor_lt (by linarith)).mpr hqK.2.1.1),
            Nat.le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp hnI).1 hqn) (Finset.mem_Icc.mp hnI).2⟩,
          hq2n⟩)
    have hM3 : 3 ≤ M := Nat.le_floor hlogx_3
    have hM1 : 1 ≤ M := by omega
    have hMp : (0 : ℝ) < M := by exact_mod_cast hM1
    have hlogx_le_2M : Real.log x ≤ 2 * (M : ℝ) := by
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
      linarith [Nat.lt_floor_add_one (Real.log x)]
    have hllx_gt : (p : ℝ) < Real.log (Real.log x) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (p : ℝ)) hlogx_gt
    have hllx_le_logx : Real.log (Real.log x) ≤ Real.log x := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log x)]
    have hratio_pos : 0 < Real.log (Real.log x) / Real.log x := div_pos (by linarith) (by linarith)
    have hinv_le_rpow : 1 / Real.log x ≤
        (Real.log (Real.log x) / Real.log x) ^ (1 / ((p : ℝ) - 1)) := by
      have h1 : 1 / Real.log x ≤ Real.log (Real.log x) / Real.log x :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      have h2 := Real.rpow_le_rpow_of_exponent_ge hratio_pos
        (div_le_one_of_le₀ hllx_le_logx (by linarith))
        (div_le_one_of_le₀ (by linarith) (by linarith) : 1 / ((p : ℝ) - 1) ≤ 1)
      rw [Real.rpow_one] at h2; exact h1.trans h2
    have hB_bd : (B.card : ℝ) ≤
        2 * x * (Real.log (Real.log x) / Real.log x) ^ (1 / ((p : ℝ) - 1)) := by
      calc (B.card : ℝ) ≤ x / (M : ℝ) := card_filter_Icc_sq_dvd_le hM1 hx_pos.le
        _ ≤ 2 * x / Real.log x := by rw [div_le_div_iff₀ hMp (by linarith)]; nlinarith
        _ = 2 * x * (1 / Real.log x) := by ring
        _ ≤ 2 * x * (Real.log (Real.log x) / Real.log x) ^ (1 / ((p : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hinv_le_rpow (by positivity)
    have hA_bd : (A.card : ℝ) ≤ (25 * Real.exp 24 * Real.exp (C_sw / 2)) * x *
        (Real.log (Real.log x) / Real.log x) ^ (1 / ((p : ℝ) - 1)) := by
      rwa [← natCard_Icc_eq_filter_card]
    have hcard_union :
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ p ∣ ArithmeticFunction.sigma 1 n)).card : ℝ) ≤
        (A.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
    calc (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ p ∣ ArithmeticFunction.sigma 1 n)).card : ℝ)
        ≤ (A.card : ℝ) + (B.card : ℝ) := hcard_union
      _ ≤ (25 * Real.exp 24 * Real.exp (C_sw / 2) + 2) * x *
            (Real.log (Real.log x) / Real.log x) ^ (1 / ((p : ℝ) - 1)) := by linarith
      _ ≤ max 11 (25 * Real.exp 24 * Real.exp (C_sw / 2) + 2) * x *
            (Real.log (Real.log x) / Real.log x) ^ (1 / ((p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hx_pos.le)
            (Real.rpow_nonneg hratio_pos.le _)

/-- Concrete witness for `exists_const_card_filter_not_dvd_dedekindPsi_le` at
`p = 2` and `x = 8` (where `exp 2 ≤ 8`): only `1` and `2` in `[1, 8]` have odd `dedekindPsi`. -/
theorem card_filter_Icc_eight_not_two_dvd_dedekindPsi :
    ((Finset.Icc 1 ⌊(8 : ℝ)⌋₊).filter
      (fun n ↦ ¬ 2 ∣ ArithmeticFunction.dedekindPsi n)).card = 2 := by
  rw [show ⌊(8 : ℝ)⌋₊ = 8 by norm_num]
  have h1 : ¬ 2 ∣ ArithmeticFunction.dedekindPsi 1 := by
    rw [ArithmeticFunction.isMultiplicative_dedekindPsi.map_one]; decide
  have h2 : ¬ 2 ∣ ArithmeticFunction.dedekindPsi 2 := by
    rw [ArithmeticFunction.dedekindPsi_apply_prime Nat.prime_two]; decide
  have h4 : 2 ∣ ArithmeticFunction.dedekindPsi 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
      ArithmeticFunction.dedekindPsi_apply_prime_pow Nat.prime_two (by decide)]
    decide
  have h8 : 2 ∣ ArithmeticFunction.dedekindPsi 8 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num,
      ArithmeticFunction.dedekindPsi_apply_prime_pow Nat.prime_two (by decide)]
    decide
  have h3 := dvd_dedekindPsi_of_prime_dvd_of_dvd_add_one Nat.prime_three (by decide : 3 ∣ 3)
    (by decide : 2 ∣ 3 + 1)
  have h5 := dvd_dedekindPsi_of_prime_dvd_of_dvd_add_one (p := 5) (by decide) (by decide : 5 ∣ 5)
    (by decide : 2 ∣ 5 + 1)
  have h6 := dvd_dedekindPsi_of_prime_dvd_of_dvd_add_one Nat.prime_three (by decide : 3 ∣ 6)
    (by decide : 2 ∣ 3 + 1)
  have h7 := dvd_dedekindPsi_of_prime_dvd_of_dvd_add_one (p := 7) (by decide) (by decide : 7 ∣ 7)
    (by decide : 2 ∣ 7 + 1)
  have heq : (Finset.Icc 1 8).filter (fun n ↦ ¬ 2 ∣ ArithmeticFunction.dedekindPsi n) = {1, 2} := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨⟨hn1, hn8⟩, hnd⟩ ↦ by interval_cases n <;> simp_all,
      by rintro (rfl | rfl) <;> simp_all⟩
  rw [heq]; decide

/-- Concrete witness for `exists_const_card_filter_not_dvd_sigma_one_le` at
`p = 2` and `x = 8` (where `exp 2 ≤ 8`): `{1, 2, 4, 8}` have odd `sigma 1`. -/
theorem card_filter_Icc_eight_not_two_dvd_sigma_one :
    ((Finset.Icc 1 ⌊(8 : ℝ)⌋₊).filter (fun n ↦ ¬ 2 ∣ ArithmeticFunction.sigma 1 n)).card = 4 := by
  rw [show ⌊(8 : ℝ)⌋₊ = 8 by norm_num]; decide

end DixitBhattacharjee

/-! ### Section 3: Uniform Small-Prime-Power Divisibility (`φ(n)`, `ψ(n)`, `σ(n)`) -/

section UniformSmallPrimePowerDivisibility

private lemma exp_exp_one_lt_thirty_six : Real.exp (Real.exp 1) < 36 := by
  have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 := Real.exp_lt_exp.mpr h1
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  nlinarith [pow_nonneg h0 2]

private lemma log_chain_of_exp3_le {L₀ x : ℝ} (hL₀ : 1 ≤ L₀)
    (hx : Real.exp (Real.exp (Real.exp L₀)) ≤ x) :
    Real.exp (Real.exp 1) ≤ x ∧ Real.exp L₀ ≤ Real.log (Real.log x) ∧
      L₀ ≤ Real.log (Real.log (Real.log x)) ∧ Real.log (Real.log x) ≤ Real.log x := by
  have hlogx_ge : Real.exp (Real.exp L₀) ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  have hllx_ge : Real.exp L₀ ≤ Real.log (Real.log x) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogx_ge
  have hlllx_ge : L₀ ≤ Real.log (Real.log (Real.log x)) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hllx_ge
  exact ⟨(Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hL₀)).trans
      ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp L₀]))).trans
        hx),
    hllx_ge, hlllx_ge,
    by linarith [Real.log_le_sub_one_of_pos ((Real.exp_pos _).trans_le hlogx_ge)]⟩

private lemma sum_inv_primesMod_filter_gt_max_ge (C_sw : ℝ) (hC_sw : 0 < C_sw)
    (hSW : ∀ (d : ℕ), 1 ≤ d → ∀ (a : ℤ), IsCoprime a (d : ℤ) →
      ∀ (x : ℝ), Real.exp (Real.exp 1) ≤ x → (d : ℝ) ≤ (Real.log x) ^ (1 : ℝ) →
        |(∑ p ∈ (Nat.primesMod d a x).filter (fun p ↦ d < p), (1 / (p : ℝ))) -
            Real.log (Real.log x) / (d.totient : ℝ)| ≤
          C_sw * (1 + Real.log (d : ℝ)) / (d.totient : ℝ))
    {x : ℝ} (hx : Real.exp (Real.exp (Real.exp (max 6 (4 * (2 * C_sw + 218))))) ≤ x)
    {d : ℕ} (hd2 : 2 ≤ d)
    (hd_lt : (d : ℝ) < (1 / 8) * (Real.log (Real.log x) / Real.log (Real.log (Real.log x))))
    {a₀ : ℤ} (ha₀ : IsCoprime a₀ (d : ℤ)) :
    4 * Real.log (Real.log (Real.log x)) <
      ∑ r ∈ (Nat.primesMod d a₀ x).filter
        (fun r ↦ max d ⌊(Real.log (Real.log (Real.log x))) ^ 2⌋₊ < r), (1 / (r : ℝ)) := by
  let L₀ := max 6 (4 * (2 * C_sw + 218))
  have hL₀6 : 6 ≤ L₀ := le_max_left _ _
  obtain ⟨hexp1_le_x, hllx_ge, hlllx_ge, hllx_le_logx⟩ :=
    log_chain_of_exp3_le (by linarith : 1 ≤ L₀) hx
  let U := Real.log (Real.log x); let L := Real.log U; let M := ⌊L ^ 2⌋₊
  have hL6 : 6 ≤ L := hL₀6.trans hlllx_ge
  have hLC : 4 * (2 * C_sw + 218) ≤ L := (le_max_right _ _).trans hlllx_ge
  have hL_pos : 0 < L := by linarith
  have hU_pos : 0 < U := (Real.exp_pos 6).trans_le ((Real.exp_le_exp.mpr hL₀6).trans hllx_ge)
  have hU_ge_L2 : L ^ 2 / 2 ≤ U := by
    have h1 := Real.pow_div_factorial_le_exp L hL_pos.le 2
    rw [Real.exp_log hU_pos] at h1; norm_num [Nat.factorial] at h1; exact h1
  have hM36 : 36 ≤ M := Nat.le_floor (by nlinarith : (36 : ℝ) ≤ L ^ 2)
  have hM1 : 1 ≤ M := by omega
  have hexp1_le_M : Real.exp (Real.exp 1) ≤ (M : ℝ) :=
    exp_exp_one_lt_thirty_six.le.trans (by exact_mod_cast hM36)
  have hd_le_U : (d : ℝ) ≤ U := hd_lt.le.trans
    (by rw [mul_div_assoc', div_le_iff₀ hL_pos]; nlinarith)
  have hsw := hSW d (by omega) a₀ ha₀ x hexp1_le_x
    (by simpa [Real.rpow_one] using hd_le_U.trans hllx_le_logx)
  have hbt := Nat.sum_inv_primesMod_gt_le (by omega : 1 ≤ d) a₀ hexp1_le_M
  have hsub : (Nat.primesMod d a₀ x).filter (fun r ↦ d < r) ⊆
      (Nat.primesMod d a₀ x).filter (fun r ↦ max d M < r) ∪
        (Nat.primesMod d a₀ (M : ℝ)).filter (fun r ↦ d < r) := fun r hr ↦ by
    rcases Finset.mem_filter.mp hr with ⟨hrMod, hdr⟩
    by_cases hMr : M < r
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrMod, max_lt hdr hMr⟩)
    · rcases Nat.mem_primesMod_iff.mp hrMod with ⟨hrp, _, hrm⟩
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primesMod_iff.mpr ⟨hrp, by exact_mod_cast (not_lt.mp hMr), hrm⟩, hdr⟩)
  have hsum_split : ∑ r ∈ (Nat.primesMod d a₀ x).filter (fun r ↦ d < r), (1 / (r : ℝ)) ≤
      ∑ r ∈ (Nat.primesMod d a₀ x).filter (fun r ↦ max d M < r), (1 / (r : ℝ)) +
        ∑ r ∈ (Nat.primesMod d a₀ (M : ℝ)).filter (fun r ↦ d < r), (1 / (r : ℝ)) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r : ℕ ↦ (1 : ℝ) / (r : ℝ)) hsub
      fun _ _ _ ↦ by positivity
    have h2 := Finset.sum_union_inter
      (s₁ := (Nat.primesMod d a₀ x).filter (fun r ↦ max d M < r))
      (s₂ := (Nat.primesMod d a₀ (M : ℝ)).filter (fun r ↦ d < r)) (f := fun r ↦ (1 : ℝ) / (r : ℝ))
    have h3 : 0 ≤ ∑ r ∈ (Nat.primesMod d a₀ x).filter (fun r ↦ max d M < r) ∩
        (Nat.primesMod d a₀ (M : ℝ)).filter (fun r ↦ d < r), (1 : ℝ) / (r : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have htp : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have htot_le_d : (d.totient : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
  have hlogd_le_L : Real.log (d : ℝ) ≤ L :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) hd_le_U
  have hllM_le_2L : Real.log (Real.log (M : ℝ)) ≤ 2 * L := by
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
    have hlogM_pos : 0 < Real.log (M : ℝ) := by
      have : (3 : ℝ) ≤ M := by exact_mod_cast (by omega : 3 ≤ M)
      linarith [Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans this),
        Real.log_exp (1 : ℝ)]
    have h1 : Real.log (Real.log (M : ℝ)) ≤ Real.log (M : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hlogM_pos]
    have h2 : Real.log (M : ℝ) ≤ Real.log (L ^ 2) :=
      Real.log_le_log hM_pos (Nat.floor_le (by positivity))
    have h3 : Real.log (L ^ 2) = 2 * Real.log L := by simp
    linarith [Real.log_le_sub_one_of_pos hL_pos]
  have herr_sum : C_sw * (1 + Real.log (d : ℝ)) + 109 * Real.log (Real.log (M : ℝ)) ≤ U / 2 := by
    have h1 : C_sw * (1 + Real.log (d : ℝ)) + 109 * Real.log (Real.log (M : ℝ)) ≤
        (2 * C_sw + 218) * L := by
      have : 1 + Real.log (d : ℝ) ≤ 2 * L := by linarith
      nlinarith
    nlinarith
  have hdiff_ge : (U / 2) / (d.totient : ℝ) ≤
      ∑ r ∈ (Nat.primesMod d a₀ x).filter (fun r ↦ max d M < r), (1 / (r : ℝ)) := by
    have hsw1 := (abs_le.mp hsw).1
    have hsub_le : (U / 2) / (d.totient : ℝ) ≤
        (U - (C_sw * (1 + Real.log (d : ℝ)) + 109 * Real.log (Real.log (M : ℝ)))) /
          (d.totient : ℝ) := div_le_div_of_nonneg_right (by linarith) htp.le
    linarith [show (U - (C_sw * (1 + Real.log (d : ℝ)) + 109 * Real.log (Real.log (M : ℝ)))) /
      (d.totient : ℝ) = U / (d.totient : ℝ) -
        (C_sw * (1 + Real.log (d : ℝ)) / (d.totient : ℝ) +
          109 * (Real.log (Real.log (M : ℝ)) / (d.totient : ℝ))) by ring]
  have h4L_lt : 4 * L < (U / 2) / (d : ℝ) := by
    rw [lt_div_iff₀ (by exact_mod_cast (by omega : 0 < d))]
    rw [mul_div_assoc', lt_div_iff₀ hL_pos] at hd_lt; linarith
  exact (h4L_lt.trans_le (div_le_div_of_nonneg_left (by positivity) htp htot_le_d)).trans_le
    hdiff_ge

private lemma card_avoidance_biUnion_le (C_sw : ℝ) (hC_sw : 0 < C_sw)
    (hSW : ∀ (d : ℕ), 1 ≤ d → ∀ (a : ℤ), IsCoprime a (d : ℤ) →
      ∀ (x : ℝ), Real.exp (Real.exp 1) ≤ x → (d : ℝ) ≤ (Real.log x) ^ (1 : ℝ) →
        |(∑ p ∈ (Nat.primesMod d a x).filter (fun p ↦ d < p), (1 / (p : ℝ))) -
            Real.log (Real.log x) / (d.totient : ℝ)| ≤
          C_sw * (1 + Real.log (d : ℝ)) / (d.totient : ℝ))
    {x : ℝ} (hx : Real.exp (Real.exp (Real.exp (max 6 (4 * (2 * C_sw + 218))))) ≤ x)
    (D : Finset ℕ) (A : ℕ → ℤ → Finset ℕ)
    (hD_sub : ∀ d ∈ D, 2 ≤ d ∧
      (d : ℝ) < (1 / 8) * (Real.log (Real.log x) / Real.log (Real.log (Real.log x))))
    (hD_card : (D.card : ℝ) ≤ Real.log (Real.log x))
    (hA_sub : ∀ d a₀ n, n ∈ A d a₀ → n ∈ Finset.Icc 1 ⌊x⌋₊ ∧
      ∀ r : ℕ, r.Prime → max d ⌊(Real.log (Real.log (Real.log x))) ^ 2⌋₊ < r →
        (r : ℤ) ≡ a₀ [ZMOD (d : ℤ)] → ¬ r ∣ n) :
    ((D.biUnion (fun d ↦ A d 1 ∪ A d (-1))).card : ℝ) ≤
      (50 * Real.exp 24) * (x / (Real.log (Real.log (Real.log x))) ^ 2) := by
  classical
  let L₀ : ℝ := max 6 (4 * (2 * C_sw + 218)); let U := Real.log (Real.log x)
  let L := Real.log U; let M := ⌊L ^ 2⌋₊
  have hL₀6 : 6 ≤ L₀ := le_max_left _ _
  obtain ⟨hexp1_le_x, hllx_ge, hlllx_ge, _⟩ := log_chain_of_exp3_le (by linarith : 1 ≤ L₀) hx
  have hx1 : 1 ≤ x := (Real.one_le_exp (Real.exp_pos 1).le).trans hexp1_le_x
  have hL6 : 6 ≤ L := hL₀6.trans hlllx_ge
  have hL_pos : 0 < L := by linarith
  have hU_ge_exp6 : Real.exp 6 ≤ U := (Real.exp_le_exp.mpr hL₀6).trans hllx_ge
  have hU_pos : 0 < U := (Real.exp_pos 6).trans_le hU_ge_exp6
  have hU_ge1 : 1 ≤ U := (Real.one_le_exp (by norm_num)).trans hU_ge_exp6
  have hA_bd : ∀ d ∈ D, ∀ (a₀ : ℤ), IsCoprime a₀ (d : ℤ) →
      ((A d a₀).card : ℝ) ≤ (25 * Real.exp 24) * x / U ^ 4 := fun d hdD a₀ ha₀ ↦ by
    let K : Set ℕ := {r : ℕ | r.Prime ∧ max d M < r ∧ (r : ℤ) ≡ a₀ [ZMOD (d : ℤ)]}
    have hA_le : (A d a₀).card ≤ Nat.card {n : ℕ // n ∈ Finset.Icc 1 ⌊x⌋₊ ∧ ∀ r ∈ K, ¬ r ∣ n} := by
      rw [natCard_Icc_eq_filter_card]
      exact Finset.card_le_card fun n hn ↦
        let h := hA_sub d a₀ n hn; Finset.mem_filter.mpr ⟨h.1, fun r hr ↦ h.2 r hr.1 hr.2.1 hr.2.2⟩
    have hpp := (Nat.cast_le (α := ℝ).mpr hA_le).trans
      (Nat.natCard_Icc_not_dvd_le K (fun _ hr ↦ hr.1) hx1)
    have hsum_eq : ∑ r ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun r ↦ (1 : ℝ) / (r : ℝ)) r =
        ∑ r ∈ (Nat.primesMod d a₀ x).filter (fun r ↦ max d M < r), (1 / (r : ℝ)) :=
      sum_primesLE_indicator_eq_filter (by linarith : 0 ≤ x) (fun r ↦ max d M < r)
    have hsum_gt :=
      sum_inv_primesMod_filter_gt_max_ge C_sw hC_sw hSW hx (hD_sub d hdD).1 (hD_sub d hdD).2 ha₀
    have hexp_le :
        Real.exp (-∑ r ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun r ↦ (1 : ℝ) / (r : ℝ)) r) ≤
          1 / U ^ 4 := by
      calc Real.exp (-∑ r ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun r ↦ (1 : ℝ) / (r : ℝ)) r)
          ≤ Real.exp (-(4 * L)) := Real.exp_le_exp.mpr (by linarith [hsum_eq ▸ hsum_gt])
        _ = 1 / U ^ 4 := by
            rw [Real.exp_neg, ← one_div]; congr 1
            rw [show (4 : ℝ) * L = ((4 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul,
              Real.exp_log hU_pos]
    calc ((A d a₀).card : ℝ)
        ≤ (25 * Real.exp 24) * x *
            Real.exp (-∑ r ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun r ↦ (1 : ℝ) / (r : ℝ)) r) := hpp
      _ ≤ (25 * Real.exp 24) * x * (1 / U ^ 4) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (25 * Real.exp 24) * x / U ^ 4 := by ring
  have hc_sum : ((D.biUnion (fun d ↦ A d 1 ∪ A d (-1))).card : ℝ) ≤
      ∑ d ∈ D, (((A d 1).card : ℝ) + ((A d (-1)).card : ℝ)) := by
    exact_mod_cast (Finset.card_biUnion_le (s := D) (t := fun d ↦ A d 1 ∪ A d (-1))).trans
      (Finset.sum_le_sum fun d _ ↦ Finset.card_union_le _ _)
  have hterm_bd : ∑ d ∈ D, (((A d 1).card : ℝ) + ((A d (-1)).card : ℝ)) ≤
      (D.card : ℝ) * ((50 * Real.exp 24) * x / U ^ 4) := by
    calc ∑ d ∈ D, (((A d 1).card : ℝ) + ((A d (-1)).card : ℝ))
        ≤ ∑ _d ∈ D, ((50 * Real.exp 24) * x / U ^ 4) := Finset.sum_le_sum fun d hd ↦
          (_root_.add_le_add (hA_bd d hd 1 isCoprime_one_left)
            (hA_bd d hd (-1) ⟨-1, 0, by ring⟩)).trans_eq (by ring)
      _ = (D.card : ℝ) * ((50 * Real.exp 24) * x / U ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hU3_ge : L ^ 2 ≤ U ^ 3 := by
    have hL3 : L ^ 3 / 6 ≤ U := by
      have h := Real.pow_div_factorial_le_exp L hL_pos.le 3
      rw [Real.exp_log hU_pos] at h; norm_num [Nat.factorial] at h; exact h
    have hU2 : 1 ≤ U ^ 2 := by nlinarith
    nlinarith
  calc ((D.biUnion (fun d ↦ A d 1 ∪ A d (-1))).card : ℝ)
      ≤ (D.card : ℝ) * ((50 * Real.exp 24) * x / U ^ 4) := hc_sum.trans hterm_bd
    _ ≤ U * ((50 * Real.exp 24) * x / U ^ 4) := mul_le_mul_of_nonneg_right hD_card (by positivity)
    _ = (50 * Real.exp 24) * x / U ^ 3 := by field_simp [hU_pos.ne']
    _ ≤ (50 * Real.exp 24) * x / L ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hU3_ge
    _ = (50 * Real.exp 24) * (x / L ^ 2) := by ring

/-- Joint uniform small-prime-power divisibility for `Nat.totient`,
`ArithmeticFunction.dedekindPsi`, and `ArithmeticFunction.sigma 1` on `[1, ⌊x⌋₊]`: there exist
constants `c > 0`, `C > 0`, and `X₀ > exp (exp (exp 1))` such that for all `x ≥ X₀`, outside an
exceptional finset `E ⊆ Finset.Icc 1 ⌊x⌋₊` of cardinality `≤ C * (x / (log₃ x) ^ 2)`, every
`n ∈ [1, ⌊x⌋₊] \ E` satisfies `p ^ a ∣ φ(n)`, `p ^ a ∣ ψ(n)`, and `p ^ a ∣ σ₁(n)` simultaneously
for all prime powers `p ^ a < c * (log₂ x / log₃ x)`. -/
theorem exists_finset_card_Icc_not_primePow_dvd_totient_dedekindPsi_sigma_one_le :
    ∃ c > 0, ∃ C > 0, ∃ X₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) < X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        ∃ E ⊆ Finset.Icc 1 ⌊x⌋₊,
          (E.card : ℝ) ≤ C * (x / (Real.log (Real.log (Real.log x))) ^ 2) ∧
          ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, n ∉ E →
            ∀ (p a : ℕ), p.Prime →
              (p ^ a : ℝ) < c * (Real.log (Real.log x) / Real.log (Real.log (Real.log x))) →
              p ^ a ∣ n.totient ∧ p ^ a ∣ ArithmeticFunction.dedekindPsi n ∧
                p ^ a ∣ ArithmeticFunction.sigma 1 n := by
  classical
  obtain ⟨C_sw, hC_sw, hSW⟩ := Nat.exists_abs_sum_inv_primesMod_gt_sub_le 1 zero_lt_one
  let L₀ : ℝ := max 6 (4 * (2 * C_sw + 218)); let X₀ : ℝ := Real.exp (Real.exp (Real.exp L₀))
  have hL₀6 : 6 ≤ L₀ := le_max_left _ _
  have hX₀_gt : Real.exp (Real.exp (Real.exp 1)) < X₀ :=
    Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by linarith)))
  refine ⟨1 / 8, by norm_num, 50 * Real.exp 24 + 2, by positivity, X₀, hX₀_gt, fun x hx ↦ ?_⟩
  obtain ⟨hexp1_le_x, hllx_ge, hlllx_ge, _⟩ := log_chain_of_exp3_le (by linarith) hx
  have hx0 : 0 ≤ x := (Real.exp_pos _).le.trans hexp1_le_x
  let U := Real.log (Real.log x); let L := Real.log U; let M := ⌊L ^ 2⌋₊
  have hL6 : 6 ≤ L := hL₀6.trans hlllx_ge
  have hL_pos : 0 < L := by linarith
  have hU_pos : 0 < U := (Real.exp_pos 6).trans_le ((Real.exp_le_exp.mpr hL₀6).trans hllx_ge)
  have hM1 : 1 ≤ M := by have : 36 ≤ M := Nat.le_floor (by nlinarith : (36 : ℝ) ≤ L ^ 2); omega
  let D : Finset ℕ := (Finset.Icc 2 ⌊U⌋₊).filter (fun d ↦ (d : ℝ) < (1 / 8) * (U / L))
  let K (d : ℕ) (a₀ : ℤ) : Set ℕ :=
    {r : ℕ | r.Prime ∧ max d M < r ∧ (r : ℤ) ≡ a₀ [ZMOD (d : ℤ)]}
  let A (d : ℕ) (a₀ : ℤ) : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ∀ r ∈ K d a₀, ¬ r ∣ n)
  let S_sq : Finset ℕ :=
    (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ∃ r ∈ Finset.Icc (M + 1) ⌊x⌋₊, r ^ 2 ∣ n)
  let E : Finset ℕ := S_sq ∪ D.biUnion (fun d ↦ A d 1 ∪ A d (-1))
  refine ⟨E, ?_, ?_, ?_⟩
  · intro n hn; rcases Finset.mem_union.mp hn with hn_sq | hn_bi
    · exact (Finset.mem_filter.mp hn_sq).1
    · rcases Finset.mem_biUnion.mp hn_bi with ⟨d, _, hd⟩
      rcases Finset.mem_union.mp hd with h1 | hm1
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp hm1).1
  · have hD_sub : ∀ d ∈ D, 2 ≤ d ∧ (d : ℝ) < (1 / 8) * (U / L) := fun d hd ↦
      ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1, (Finset.mem_filter.mp hd).2⟩
    have hD_card : (D.card : ℝ) ≤ U := by
      have hc := (Finset.card_filter_le (Finset.Icc 2 ⌊U⌋₊)
        (fun d ↦ (d : ℝ) < (1 / 8) * (U / L))).trans (by rw [Nat.card_Icc]; omega :
          (Finset.Icc 2 ⌊U⌋₊).card ≤ ⌊U⌋₊)
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hU_pos.le)
    have hA_sub : ∀ d a₀ n, n ∈ A d a₀ → n ∈ Finset.Icc 1 ⌊x⌋₊ ∧
        ∀ r : ℕ, r.Prime → max d M < r → (r : ℤ) ≡ a₀ [ZMOD (d : ℤ)] → ¬ r ∣ n :=
      fun d a₀ n hn ↦ let hf := Finset.mem_filter.mp hn
      ⟨hf.1, fun r hrp hrmax hrmod ↦ hf.2 r ⟨hrp, hrmax, hrmod⟩⟩
    have hbi_bd := card_avoidance_biUnion_le C_sw hC_sw hSW hx D A hD_sub hD_card hA_sub
    have hsq_bd : (S_sq.card : ℝ) ≤ 2 * (x / L ^ 2) := by
      have hM_ge : L ^ 2 / 2 ≤ (M : ℝ) := by
        have hlt := Nat.lt_floor_add_one (L ^ 2)
        have hL2_36 : 36 ≤ L ^ 2 := by nlinarith
        linarith
      calc (S_sq.card : ℝ) ≤ x / (M : ℝ) := card_filter_Icc_sq_dvd_le hM1 hx0
        _ ≤ x / (L ^ 2 / 2) := div_le_div_of_nonneg_left hx0 (by positivity) hM_ge
        _ = 2 * (x / L ^ 2) := by ring
    have hE_union : (E.card : ℝ) ≤
        (S_sq.card : ℝ) + ((D.biUnion (fun d ↦ A d 1 ∪ A d (-1))).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    linarith
  · intro n hnI hnE p a hp hpa
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    have hd2 : 2 ≤ p ^ a := hp.two_le.trans (Nat.le_self_pow ha0 p)
    have hpa_le_U : ((p ^ a : ℕ) : ℝ) ≤ U := by
      rw [Nat.cast_pow]; exact hpa.le.trans (by rw [mul_div_assoc', div_le_iff₀ hL_pos]; nlinarith)
    have hdD : p ^ a ∈ D :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd2, Nat.le_floor hpa_le_U⟩, by simpa using hpa⟩
    have hex1 : ∃ r₁ ∈ K (p ^ a) 1, r₁ ∣ n := by_contra fun hnone ↦ by
      push Not at hnone; exact hnE (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p ^ a, hdD, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, hnone⟩)⟩))
    have hexm1 : ∃ r₂ ∈ K (p ^ a) (-1), r₂ ∣ n := by_contra fun hnone ↦ by
      push Not at hnone; exact hnE (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p ^ a, hdD, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, hnone⟩)⟩))
    rcases hex1 with ⟨r₁, hr₁K, hr₁n⟩
    rcases hexm1 with ⟨r₂, hr₂K, hr₂n⟩
    have hr₂_not_sq : ¬ r₂ ^ 2 ∣ n := fun hsq ↦ hnE (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hnI, r₂, Finset.mem_Icc.mpr
        ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (le_max_right _ _) hr₂K.2.1),
          Nat.le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp hnI).1 hr₂n) (Finset.mem_Icc.mp hnI).2⟩,
        hsq⟩))
    exact ⟨dvd_totient_of_prime_dvd_of_dvd_sub_one hr₁K.1 hr₁n
        (modEq_one_dvd_sub_one hr₁K.1.one_le hr₁K.2.2),
      dvd_dedekindPsi_of_prime_dvd_of_dvd_add_one hr₂K.1 hr₂n
        (modEq_neg_one_dvd_add_one hr₂K.2.2),
      dvd_sigma_one_of_prime_dvd_of_not_sq_dvd hr₂K.1 hr₂n hr₂_not_sq
        (modEq_neg_one_dvd_add_one hr₂K.2.2)⟩

/-- `Nat.card` (`DecidablePred`-free) form of
`exists_finset_card_Icc_not_primePow_dvd_totient_dedekindPsi_sigma_one_le`. -/
theorem natCard_Icc_not_primePow_dvd_totient_dedekindPsi_sigma_one_le :
    ∃ c > 0, ∃ C > 0, ∃ X₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) < X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        (Nat.card {n : ℕ // n ∈ Finset.Icc 1 ⌊x⌋₊ ∧
          ¬ ∀ (p a : ℕ), p.Prime →
            (p ^ a : ℝ) < c * (Real.log (Real.log x) / Real.log (Real.log (Real.log x))) →
            p ^ a ∣ n.totient ∧ p ^ a ∣ ArithmeticFunction.dedekindPsi n ∧
              p ^ a ∣ ArithmeticFunction.sigma 1 n} : ℝ) ≤
          C * (x / (Real.log (Real.log (Real.log x))) ^ 2) := by
  obtain ⟨c, hc, C, hC, X₀, hX₀, hmain⟩ :=
    exists_finset_card_Icc_not_primePow_dvd_totient_dedekindPsi_sigma_one_le
  exact ⟨c, hc, C, hC, X₀, hX₀, fun x hx ↦ let ⟨E, _, hEc, hEd⟩ := hmain x hx
    (Nat.cast_le.mpr (natCard_Icc_le_of_finset fun n hnI hnE ↦ hEd n hnI hnE)).trans hEc⟩

/-- Pair specialization (`Nat.totient` and `ArithmeticFunction.dedekindPsi`) of
`exists_finset_card_Icc_not_primePow_dvd_totient_dedekindPsi_sigma_one_le`. -/
theorem exists_finset_card_Icc_not_primePow_dvd_totient_and_dedekindPsi_le :
    ∃ c > 0, ∃ C > 0, ∃ X₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) < X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        ∃ E ⊆ Finset.Icc 1 ⌊x⌋₊,
          (E.card : ℝ) ≤ C * (x / (Real.log (Real.log (Real.log x))) ^ 2) ∧
          ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, n ∉ E →
            ∀ (p a : ℕ), p.Prime →
              (p ^ a : ℝ) < c * (Real.log (Real.log x) / Real.log (Real.log (Real.log x))) →
              p ^ a ∣ n.totient ∧ p ^ a ∣ ArithmeticFunction.dedekindPsi n := by
  obtain ⟨c, hc, C, hC, X₀, hX₀, hmain⟩ :=
    exists_finset_card_Icc_not_primePow_dvd_totient_dedekindPsi_sigma_one_le
  exact ⟨c, hc, C, hC, X₀, hX₀, fun x hx ↦ let ⟨E, hEs, hEc, hEd⟩ := hmain x hx
    ⟨E, hEs, hEc, fun n hnI hnE p a hp hpa ↦
      ⟨(hEd n hnI hnE p a hp hpa).1, (hEd n hnI hnE p a hp hpa).2.1⟩⟩⟩

/-- Pair specialization (`Nat.totient` and `ArithmeticFunction.sigma 1`) of
`exists_finset_card_Icc_not_primePow_dvd_totient_dedekindPsi_sigma_one_le`. -/
theorem exists_finset_card_Icc_not_primePow_dvd_totient_and_sigma_one_le :
    ∃ c > 0, ∃ C > 0, ∃ X₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) < X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        ∃ E ⊆ Finset.Icc 1 ⌊x⌋₊,
          (E.card : ℝ) ≤ C * (x / (Real.log (Real.log (Real.log x))) ^ 2) ∧
          ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, n ∉ E →
            ∀ (p a : ℕ), p.Prime →
              (p ^ a : ℝ) < c * (Real.log (Real.log x) / Real.log (Real.log (Real.log x))) →
              p ^ a ∣ n.totient ∧ p ^ a ∣ ArithmeticFunction.sigma 1 n := by
  obtain ⟨c, hc, C, hC, X₀, hX₀, hmain⟩ :=
    exists_finset_card_Icc_not_primePow_dvd_totient_dedekindPsi_sigma_one_le
  exact ⟨c, hc, C, hC, X₀, hX₀, fun x hx ↦ let ⟨E, hEs, hEc, hEd⟩ := hmain x hx
    ⟨E, hEs, hEc, fun n hnI hnE p a hp hpa ↦
      ⟨(hEd n hnI hnE p a hp hpa).1, (hEd n hnI hnE p a hp hpa).2.2⟩⟩⟩

/-- `Nat.card` (`DecidablePred`-free) pair specialization for `Nat.totient` and
`ArithmeticFunction.dedekindPsi`. -/
theorem natCard_Icc_not_primePow_dvd_totient_and_dedekindPsi_le :
    ∃ c > 0, ∃ C > 0, ∃ X₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) < X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        (Nat.card {n : ℕ // n ∈ Finset.Icc 1 ⌊x⌋₊ ∧
          ¬ ∀ (p a : ℕ), p.Prime →
            (p ^ a : ℝ) < c * (Real.log (Real.log x) / Real.log (Real.log (Real.log x))) →
            p ^ a ∣ n.totient ∧ p ^ a ∣ ArithmeticFunction.dedekindPsi n} : ℝ) ≤
          C * (x / (Real.log (Real.log (Real.log x))) ^ 2) := by
  obtain ⟨c, hc, C, hC, X₀, hX₀, hmain⟩ :=
    exists_finset_card_Icc_not_primePow_dvd_totient_and_dedekindPsi_le
  exact ⟨c, hc, C, hC, X₀, hX₀, fun x hx ↦ let ⟨E, _, hEc, hEd⟩ := hmain x hx
    (Nat.cast_le.mpr (natCard_Icc_le_of_finset fun n hnI hnE ↦ hEd n hnI hnE)).trans hEc⟩

/-- `Nat.card` (`DecidablePred`-free) pair specialization for `Nat.totient` and
`ArithmeticFunction.sigma 1`. -/
theorem natCard_Icc_not_primePow_dvd_totient_and_sigma_one_le :
    ∃ c > 0, ∃ C > 0, ∃ X₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) < X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        (Nat.card {n : ℕ // n ∈ Finset.Icc 1 ⌊x⌋₊ ∧
          ¬ ∀ (p a : ℕ), p.Prime →
            (p ^ a : ℝ) < c * (Real.log (Real.log x) / Real.log (Real.log (Real.log x))) →
            p ^ a ∣ n.totient ∧ p ^ a ∣ ArithmeticFunction.sigma 1 n} : ℝ) ≤
          C * (x / (Real.log (Real.log (Real.log x))) ^ 2) := by
  obtain ⟨c, hc, C, hC, X₀, hX₀, hmain⟩ :=
    exists_finset_card_Icc_not_primePow_dvd_totient_and_sigma_one_le
  exact ⟨c, hc, C, hC, X₀, hX₀, fun x hx ↦ let ⟨E, _, hEc, hEd⟩ := hmain x hx
    (Nat.cast_le.mpr (natCard_Icc_le_of_finset fun n hnI hnE ↦ hEd n hnI hnE)).trans hEc⟩

/-- Exceptional-set witness at `n = 1` for `ArithmeticFunction.sigma 1`: whenever `1 ≤ x` and the
small-prime-power threshold exceeds `2`, `1` must belong to any exceptional finset `E` outside
which all small prime powers divide `sigma 1 n`, since `sigma 1 1 = 1` is odd. -/
theorem one_mem_of_not_primePow_dvd_sigma_one {c x : ℝ} (hx : 1 ≤ x)
    (hthr : 2 < c * (Real.log (Real.log x) / Real.log (Real.log (Real.log x))))
    {E : Finset ℕ}
    (hE : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, n ∉ E →
      ∀ (p a : ℕ), p.Prime →
        (p ^ a : ℝ) < c * (Real.log (Real.log x) / Real.log (Real.log (Real.log x))) →
        p ^ a ∣ ArithmeticFunction.sigma 1 n) : 1 ∈ E := by
  by_contra h1E
  have h2dvd := hE 1 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_pos.mpr hx⟩) h1E 2 1 Nat.prime_two
    (by simpa using hthr)
  simp at h2dvd

/-- Exceptional-set witness at `n = 1` for the joint small-prime-power divisibility statement:
whenever `1 ≤ x` and the threshold exceeds `2`, `1 ∈ E`. -/
theorem one_mem_of_not_primePow_dvd_totient_dedekindPsi_sigma_one {c x : ℝ} (hx : 1 ≤ x)
    (hthr : 2 < c * (Real.log (Real.log x) / Real.log (Real.log (Real.log x))))
    {E : Finset ℕ}
    (hE : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, n ∉ E →
      ∀ (p a : ℕ), p.Prime →
        (p ^ a : ℝ) < c * (Real.log (Real.log x) / Real.log (Real.log (Real.log x))) →
        p ^ a ∣ n.totient ∧ p ^ a ∣ ArithmeticFunction.dedekindPsi n ∧
          p ^ a ∣ ArithmeticFunction.sigma 1 n) : 1 ∈ E :=
  one_mem_of_not_primePow_dvd_sigma_one hx hthr fun n hnI hnE p a hp hpa ↦
    (hE n hnI hnE p a hp hpa).2.2

/-- Non-vacuity witness showing that the threshold hypothesis `2 < (1 / 8) * (log₂ x / log₃ x)`
holds explicitly at `x = Real.exp (Real.exp (Real.exp 8))`. -/
theorem two_lt_threshold_witness :
    let x : ℝ := Real.exp (Real.exp (Real.exp 8))
    1 ≤ x ∧ 2 < (1 / 8 : ℝ) * (Real.log (Real.log x) / Real.log (Real.log (Real.log x))) := by
  intro x
  have hexp8_ge : (2 : ℝ) ^ 8 ≤ Real.exp 8 := by
    have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact h8 ▸ pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 8
  have hllx : Real.log (Real.log x) = Real.exp 8 := by dsimp [x]; rw [Real.log_exp, Real.log_exp]
  refine ⟨Real.one_le_exp (Real.exp_pos _).le, ?_⟩
  rw [hllx, Real.log_exp]; linarith [show (256 : ℝ) ≤ (2 : ℝ) ^ 8 by norm_num]

end UniformSmallPrimePowerDivisibility

end Papers.arxiv_2608_19972
