module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, Alexandru Zaharescu, Dirk
   Zeindler, "On the exponential sum over squarefree integers", arXiv:2609.03961v1,
   https://arxiv.org/abs/2609.03961. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03961.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2609_03961.AuxiliaryLemmas

/-!
# The Square-Sieve Estimate

This module formalizes Section 3 (`sec:sieve`, Proposition `prop:sieve`) of Nicolas Robles,
Alexandru Zaharescu, and Dirk Zeindler, *On the exponential sum over squarefree integers*
(`arXiv:2609.03961v1`) in Lean with standard axioms.

Given a rational approximation $\alpha = b/r + \beta$ with $(b, r) = 1$, $Q < r \le N/Q$, and
$|\beta| \le Q/(rN)$ where $2 \le Q \le N^{1/2}/64$, and a dyadic range $N/Q \le D^2 \le Q^2$ with
$M = N/D^2$ and $C_0 \log(2N) \le P \le N^{1/2}$, Proposition `exists_squareSieve_bound` bounds
$$
  \sum_{D < d \le 2D} \min\!\left(M, \frac{1}{2\|\alpha d^2\|}\right)
  \le C L^4 \left(\frac{N}{P r} + \frac{r}{P} + \frac{D^2}{P} + P M\right)
$$
with $L = \log(2N)$, using:
1. the prime-divisor sieve weight $\kappa(k) = A^{-2} |\sum_{p \in \mathcal{P}} (\tfrac{k}{p})|^2$
   on $\mathcal{P} = \{p \text{ prime} : P < p \le 2P,\ p \nmid r\}$;
2. the finite Fejér majorant $G_M(x)$ of degree $H \le M/2 < r$;
3. the spacing bound on the diagonal $p = p'$, Pólya--Vinogradov on the zero frequency $h = 0$
   with $p \ne p'$, and discrete Abel summation + completion modulo $p p' r$ together with the
   prime-divisor triple-counting bound $R(\ell) \le (\log \ell / \log P)^2$ on the nonzero
   off-diagonal frequencies.

## Main declarations

- `Papers.arxiv_2609_03961.sievePrimeSet`: the prime set $\mathcal{P}$ of odd primes in
  $(P, 2P]$ not dividing $r$.
- `Papers.arxiv_2609_03961.sieveWeight`: the quadratic sieve weight $\kappa(k)$.
- `Papers.arxiv_2609_03961.exists_squareSieve_bound`: Proposition `prop:sieve` (`eq:sieve-bound`).

## Source correspondence

- `squarefree_rzz_arxiv.tex` (Section 3, `sec:sieve`):
  - `eq:A-lower`: `sievePrimeSet_card_ge`.
  - `eq:kappa`, `eq:kappa-square`: `sieveWeight`, `sieveWeight_sq_ge`.
  - `eq:Y-to-Z`, `eq:expanded`: `sieve_sum_le_majorant`.
  - `eq:diag-final`: `sieve_diag_bound`.
  - `eq:off-zero`: `sieve_offDiag_zero_bound`.
  - `eq:T-completed`, `eq:R-bound`, `eq:ell-count`: `sieve_offDiag_nonzero_single_bound`,
    `sieve_triple_count_bound`, `sieve_offDiag_nonzero_bound`.
  - `prop:sieve` (`eq:sieve-bound`): `exists_squareSieve_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03961

/-! ### Prime-set and sieve-weight definitions -/

/-- Prime set $\mathcal{P} = \{p \text{ prime} : P < p \le 2P,\ p \nmid r\}$ used in the
square-sieve weight. -/
@[expose] noncomputable def sievePrimeSet (P : ℝ) (r : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter (fun p ↦ p.Prime ∧ ¬ p ∣ r)

/-- Definitional equality for `sievePrimeSet`. -/
theorem sievePrimeSet_def (P : ℝ) (r : ℕ) :
    sievePrimeSet P r = (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter (fun p ↦ p.Prime ∧ ¬ p ∣ r) := rfl

/-- Quadratic square-sieve weight $\kappa(k) = |\mathcal{P}|^{-2}
\left|\sum_{p \in \mathcal{P}} (\frac{k}{p})\right|^2$. -/
@[expose] noncomputable def sieveWeight (P : ℝ) (r : ℕ) (k : ℤ) : ℝ :=
  (1 / ((sievePrimeSet P r).card : ℝ) ^ 2) *
    (∑ p ∈ sievePrimeSet P r, (jacobiSym k p : ℝ)) ^ 2

/-- Definitional equality for `sieveWeight`. -/
theorem sieveWeight_def (P : ℝ) (r : ℕ) (k : ℤ) :
    sieveWeight P r k = (1 / ((sievePrimeSet P r).card : ℝ) ^ 2) *
      (∑ p ∈ sievePrimeSet P r, (jacobiSym k p : ℝ)) ^ 2 := rfl

/-- Nonnegativity of `sieveWeight`. -/
theorem sieveWeight_nonneg (P : ℝ) (r : ℕ) (k : ℤ) : 0 ≤ sieveWeight P r k := by
  rw [sieveWeight_def]; positivity

/-! ### Elementary prime-divisor, harmonic, and Abel-summation helpers -/

private lemma card_primes_gt_dvd_le {S : Finset ℕ} {P : ℝ} {n : ℕ}
    (hP1 : 1 < P) (hn : 1 ≤ n) (hprime : ∀ p ∈ S, p.Prime)
    (hgt : ∀ p ∈ S, P < (p : ℝ)) (hdvd : ∀ p ∈ S, p ∣ n) :
    (S.card : ℝ) * Real.log P ≤ Real.log n := by
  have hprod_le : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.mpr (Nat.le_of_dvd hn (Finset.prod_primes_dvd n
      (fun p hp ↦ Nat.prime_iff.mp (hprime p hp)) hdvd))
  have hpow_le : P ^ S.card ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, ← Finset.prod_const (b := P) (s := S)]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by linarith only [hP1]) fun p hp ↦ (hgt p hp).le
  have hlog := Real.log_le_log (by positivity : 0 < P ^ S.card) (hpow_le.trans hprod_le)
  simpa [Real.log_pow] using hlog

private lemma sum_Icc_one_div_le_one_add_log (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (max 1 K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rcases eq_or_lt_of_le (Nat.zero_le K) with rfl | hk1
    · norm_num
    · have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hk1
      have hstep : (1 : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ Real.log ((K + 1 : ℕ) : ℝ) - Real.log K := by
        have hinv := Real.one_sub_inv_le_log_of_pos
          (div_pos (Nat.cast_pos.mpr (Nat.succ_pos K)) hK_pos)
        rw [Real.log_div (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)) hK_pos.ne', inv_div] at hinv
        have hsub : (1 : ℝ) - (K : ℝ) / ((K + 1 : ℕ) : ℝ) = 1 / ((K + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith only [hinv, hsub]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1),
        max_eq_right (by exact_mod_cast (by omega : 1 ≤ K + 1) : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ))]
      rw [max_eq_right (by exact_mod_cast hk1 : (1 : ℝ) ≤ K)] at ih
      linarith only [ih, hstep]

private lemma sum_abs_inv_Icc_filter_ne_zero_le (K : ℕ) :
    ∑ s ∈ (Finset.Icc (-(K : ℤ)) K).filter (· ≠ 0), (1 / |(s : ℝ)|) ≤
      2 * (1 + Real.log (max 1 K)) := by
  have hsplit : (Finset.Icc (-(K : ℤ)) K).filter (· ≠ 0) =
      Finset.Icc (1 : ℤ) K ∪ Finset.Icc (-(K : ℤ)) (-1) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) K) (Finset.Icc (-(K : ℤ)) (-1)) := by
    rw [Finset.disjoint_left]; intro s hs1 hs2; simp only [Finset.mem_Icc] at hs1 hs2; omega
  have hpos_eq : ∑ s ∈ Finset.Icc (1 : ℤ) K, (1 / |(s : ℝ)|) =
      ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) :=
    Finset.sum_nbij' Int.toNat (Nat.cast : ℕ → ℤ)
      (fun s hs ↦ by rw [Finset.mem_Icc] at hs ⊢; omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun s hs ↦ by rw [Finset.mem_Icc] at hs; exact Int.toNat_of_nonneg (by omega))
      (fun k _ ↦ Int.toNat_natCast k)
      fun s hs ↦ by
        rw [Finset.mem_Icc] at hs
        have hs0 : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 0 ≤ s)
        have hcast : (s : ℝ) = ((s.toNat : ℕ) : ℝ) := by
          exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
        rw [abs_of_nonneg hs0, hcast]
  have hneg_eq : ∑ s ∈ Finset.Icc (-(K : ℤ)) (-1), (1 / |(s : ℝ)|) =
      ∑ s ∈ Finset.Icc (1 : ℤ) K, (1 / |(s : ℝ)|) :=
    Finset.sum_nbij' Neg.neg Neg.neg
      (fun s hs ↦ by rw [Finset.mem_Icc] at hs ⊢; omega)
      (fun s hs ↦ by rw [Finset.mem_Icc] at hs ⊢; omega)
      (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _) (fun _ _ ↦ by simp)
  rw [hsplit, Finset.sum_union hdisj, hneg_eq, hpos_eq]
  linarith [sum_Icc_one_div_le_one_add_log K]

private lemma abel_summation_Icc_complex {a b : ℕ} (hab : a + 1 ≤ b) (f g : ℕ → ℂ) :
    ∑ k ∈ Finset.Icc (a + 1) b, f k * g k =
      (∑ j ∈ Finset.Icc (a + 1) b, f j) * g b +
        ∑ k ∈ Finset.Ico (a + 1) b, (∑ j ∈ Finset.Icc (a + 1) k, f j) * (g k - g (k + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hle ih =>
    have hIcc : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico (a + 1) (b + 1) = insert b (Finset.Ico (a + 1) b) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih,
      hIco, Finset.sum_insert (by simp)]; ring

private lemma exists_const_mul_logScale_le_sqrt (C₀ : ℝ) (hC₀ : 0 < C₀) (B : ℝ) :
    ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → B ≤ C₀ * logScale N ∧ C₀ * logScale N ≤ Real.sqrt N := by
  refine ⟨max 2 (max (Real.exp (B / C₀) / 2) (512 * C₀ ^ 4)), le_max_left _ _, fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN_exp : Real.exp (B / C₀) / 2 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_pow : 512 * C₀ ^ 4 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  refine ⟨?_, ?_⟩
  · have hlog := Real.log_le_log (Real.exp_pos _) (by linarith : Real.exp (B / C₀) ≤ 2 * N)
    rw [Real.log_exp, ← logScale_def] at hlog
    exact (div_le_iff₀ hC₀).mp hlog |>.trans_eq (mul_comm _ _)
  · set u : ℝ := Real.sqrt (Real.sqrt (2 * N))
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
    have hu4 : u ^ 4 = 2 * N := by
      calc u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (2 * N)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = 2 * N := Real.sq_sqrt (by linarith)
    have hlog_u : logScale N ≤ 4 * u := by
      rw [logScale_def, ← hu4, Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos hu_pos]
    have h4C0_pow : (4 * C₀ * u) ^ 4 ≤ (Real.sqrt N) ^ 4 := by
      have hsqrt2 : (Real.sqrt N) ^ 4 = N ^ 2 := by
        calc (Real.sqrt N) ^ 4 = ((Real.sqrt N) ^ 2) ^ 2 := by ring
          _ = N ^ 2 := by rw [Real.sq_sqrt (by linarith)]
      calc (4 * C₀ * u) ^ 4 = 256 * C₀ ^ 4 * u ^ 4 := by ring
        _ = (512 * C₀ ^ 4) * N := by rw [hu4]; ring
        _ ≤ N * N := mul_le_mul_of_nonneg_right hN_pow (by linarith)
        _ = (Real.sqrt N) ^ 4 := by rw [hsqrt2, sq]
    have hle : 4 * C₀ * u ≤ Real.sqrt N :=
      (pow_le_pow_iff_left₀ (by positivity) (Real.sqrt_nonneg _) (by norm_num : 4 ≠ 0)).mp h4C0_pow
    exact (mul_le_mul_of_nonneg_left hlog_u hC₀.le).trans (by linarith)

/-! ### Prime-set lower bound and sieve-weight lower bound (`eq:A-lower`, `eq:kappa-square`) -/

private lemma sievePrimeSet_card_ge {c y₀ P N : ℝ} {r : ℕ} (hc : 0 < c)
    (hprimes : ∀ y : ℝ, y₀ ≤ y →
      c * y / Real.log y ≤ (((Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime).card : ℝ))
    (hy₀P : y₀ ≤ P) (hP3 : 3 ≤ P) (hP_log : (8 / c) * logScale N ≤ P) (hPN : P ≤ N)
    (hr1 : 1 ≤ r) (hrN : (r : ℝ) ≤ N) :
    (c / 2) * P / Real.log P ≤ ((sievePrimeSet P r).card : ℝ) ∧
      4 * logScale N / Real.log P ≤ ((sievePrimeSet P r).card : ℝ) := by
  set Qp : Finset ℕ := (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter Nat.Prime
  set Rp : Finset ℕ := Qp.filter (fun p ↦ p ∣ r)
  have hP1 : 1 < P := by linarith
  have hlogP_pos : 0 < Real.log P := Real.log_pos hP1
  have hcard_split : Qp.card = (sievePrimeSet P r).card + Rp.card := by
    have hsieve : sievePrimeSet P r = Qp.filter (fun p ↦ ¬ p ∣ r) := by
      ext p; simp only [sievePrimeSet_def, Qp, Finset.mem_filter, and_assoc]
    rw [hsieve, add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := Qp) (p := fun p ↦ p ∣ r)).symm
  have hRp_le : (Rp.card : ℝ) * Real.log P ≤ logScale N := by
    have h1 := card_primes_gt_dvd_le (S := Rp) hP1 hr1
      (fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
      (fun p hp ↦ Nat.lt_of_floor_lt
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2)
    rw [logScale_def]
    exact h1.trans (Real.log_le_log (Nat.cast_pos.mpr hr1) (hrN.trans (by linarith)))
  have hRp_div : (Rp.card : ℝ) ≤ logScale N / Real.log P := (le_div_iff₀ hlogP_pos).mpr hRp_le
  have hQp_ge := hprimes P hy₀P
  have hcP : logScale N ≤ (c / 8) * P := by
    calc logScale N = (c / 8) * ((8 / c) * logScale N) := by field_simp [hc.ne']
      _ ≤ (c / 8) * P := mul_le_mul_of_nonneg_left hP_log (by positivity)
  have hA1 : (c / 2) * P / Real.log P ≤ ((sievePrimeSet P r).card : ℝ) := by
    have hcP8 : (c / 8) * P ≤ (c / 2) * P := by nlinarith
    have hsub : (c / 2) * P ≤ c * P - logScale N := by linarith
    calc (c / 2) * P / Real.log P ≤ (c * P - logScale N) / Real.log P :=
          div_le_div_of_nonneg_right hsub hlogP_pos.le
      _ = c * P / Real.log P - logScale N / Real.log P := sub_div _ _ _
      _ ≤ (Qp.card : ℝ) - (Rp.card : ℝ) := sub_le_sub hQp_ge hRp_div
      _ = ((sievePrimeSet P r).card : ℝ) := by
          have : (Qp.card : ℝ) = ((sievePrimeSet P r).card : ℝ) + (Rp.card : ℝ) := by
            exact_mod_cast hcard_split
          linarith
  have hA2 : 4 * logScale N / Real.log P ≤ ((sievePrimeSet P r).card : ℝ) := by
    have h4 : 4 * logScale N ≤ (c / 2) * P := by
      calc 4 * logScale N = (c / 2) * ((8 / c) * logScale N) := by field_simp [hc.ne']; ring
        _ ≤ (c / 2) * P := mul_le_mul_of_nonneg_left hP_log (by positivity)
    exact (div_le_div_of_nonneg_right h4 hlogP_pos.le).trans hA1
  exact ⟨hA1, hA2⟩

private lemma sieveWeight_sq_ge {P N : ℝ} {r d : ℕ} (hP3 : 3 ≤ P) (hPN : P ≤ N)
    (hA_lb : 4 * logScale N / Real.log P ≤ ((sievePrimeSet P r).card : ℝ))
    (hd1 : 1 ≤ d) (hdN : (d : ℝ) ≤ N) :
    (1 / 4 : ℝ) ≤ sieveWeight P r ((d : ℤ) ^ 2) := by
  have hP1 : 1 < P := by linarith only [hP3]
  have hlogP_pos : 0 < Real.log P := Real.log_pos hP1
  have hlogP_le : Real.log P ≤ logScale N := by
    rw [logScale_def]
    exact Real.log_le_log (by linarith only [hP3]) (by linarith only [hPN, hP3])
  have hA_ge4 : (4 : ℝ) ≤ ((sievePrimeSet P r).card : ℝ) := by
    calc (4 : ℝ) = 4 * Real.log P / Real.log P := by field_simp [hlogP_pos.ne']
      _ ≤ 4 * logScale N / Real.log P :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogP_le (by norm_num))
            hlogP_pos.le
      _ ≤ ((sievePrimeSet P r).card : ℝ) := hA_lb
  set Dp : Finset ℕ := (sievePrimeSet P r).filter (fun p ↦ p ∣ d)
  have hDp_le : (Dp.card : ℝ) * Real.log P ≤ logScale N := by
    have h1 := card_primes_gt_dvd_le (S := Dp) hP1 hd1
      (fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1)
      (fun p hp ↦ Nat.lt_of_floor_lt
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2)
    rw [logScale_def]
    exact h1.trans (Real.log_le_log (Nat.cast_pos.mpr hd1) (by linarith only [hdN, hd1]))
  have hDp_le_A : (Dp.card : ℝ) ≤ ((sievePrimeSet P r).card : ℝ) / 2 := by
    have hdiv := (le_div_iff₀ hlogP_pos).mpr hDp_le
    have hA_lb' : 4 * (logScale N / Real.log P) ≤ ((sievePrimeSet P r).card : ℝ) := by
      simpa [mul_div_assoc] using hA_lb
    linarith only [hdiv, hA_lb']
  have hjacobi : ∀ p ∈ sievePrimeSet P r,
      (jacobiSym ((d : ℤ) ^ 2) p : ℝ) = if p ∣ d then 0 else 1 := fun p hp ↦ by
    have hp_mem := Finset.mem_filter.mp hp
    have hp_prime : p.Prime := hp_mem.2.1
    by_cases hpd : p ∣ d
    · rw [ite_eq_left hpd]
      have hcast : jacobiSym ((d : ℤ) ^ 2) p = 0 :=
        jacobiSym.eq_zero_iff.mpr ⟨hp_prime.ne_zero, by
          rw [← Int.natCast_pow, Int.gcd_natCast_natCast]
          exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hp_prime.one_lt
            (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hp_prime.pos)
              (Nat.dvd_gcd (hpd.trans (dvd_pow_self d two_ne_zero)) dvd_rfl)))⟩
      exact_mod_cast hcast
    · rw [ite_eq_right hpd]
      have hcop : Nat.Coprime d p := (hp_prime.coprime_iff_not_dvd.mpr hpd).symm
      have hjac_ne : jacobiSym (d : ℤ) p ≠ 0 := by
        rw [ne_eq, jacobiSym.eq_zero_iff]
        rintro ⟨_, hg⟩
        rw [Int.gcd_natCast_natCast, hcop.gcd_eq_one] at hg
        exact hg rfl
      have hsq1 : jacobiSym ((d : ℤ) ^ 2) p = 1 := by
        rw [sq, jacobiSym.mul_left]
        rcases jacobiSym.trichotomy (d : ℤ) p with h0 | h1 | hneg1
        · exact absurd h0 hjac_ne
        · simp [h1]
        · simp [hneg1]
      exact_mod_cast hsq1
  have hsum_eq : ∑ p ∈ sievePrimeSet P r, (jacobiSym ((d : ℤ) ^ 2) p : ℝ) =
      ((sievePrimeSet P r).card : ℝ) - (Dp.card : ℝ) := by
    rw [Finset.sum_congr rfl hjacobi]
    have hcard_eq : (sievePrimeSet P r).card =
        ((sievePrimeSet P r).filter (fun p ↦ ¬ p ∣ d)).card + Dp.card := by
      rw [add_comm]
      exact (Finset.card_filter_add_card_filter_not (s := sievePrimeSet P r)
        (p := fun p ↦ p ∣ d)).symm
    have hsum_ite : ∑ p ∈ sievePrimeSet P r, (if p ∣ d then (0 : ℝ) else 1) =
        (((sievePrimeSet P r).filter (fun p ↦ ¬ p ∣ d)).card : ℝ) := by
      simp [Finset.sum_ite, Finset.filter_not]
    rw [hsum_ite]
    have hcardR : ((sievePrimeSet P r).card : ℝ) =
        (((sievePrimeSet P r).filter (fun p ↦ ¬ p ∣ d)).card : ℝ) + (Dp.card : ℝ) := by
      exact_mod_cast hcard_eq
    linarith only [hcardR]
  have hsum_lb : ((sievePrimeSet P r).card : ℝ) / 2 ≤
      ∑ p ∈ sievePrimeSet P r, (jacobiSym ((d : ℤ) ^ 2) p : ℝ) := by
    rw [hsum_eq]; linarith only [hDp_le_A]
  have hA_pos : (0 : ℝ) < ((sievePrimeSet P r).card : ℝ) := by linarith only [hA_ge4]
  rw [sieveWeight_def]
  calc (1 / 4 : ℝ) = (1 / ((sievePrimeSet P r).card : ℝ) ^ 2) *
          (((sievePrimeSet P r).card : ℝ) / 2) ^ 2 := by field_simp [hA_pos.ne']; ring
    _ ≤ (1 / ((sievePrimeSet P r).card : ℝ) ^ 2) *
          (∑ p ∈ sievePrimeSet P r, (jacobiSym ((d : ℤ) ^ 2) p : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum_lb 2) (by positivity)

/-! ### Reduction to the smoothed quadratic sum (`eq:Y-to-Z`) -/

private lemma sieve_sum_le_majorant_aux {D M P : ℝ} {r : ℕ}
    (G : ℝ → ℝ) (hG_nn : ∀ x, 0 ≤ G x)
    (hG_maj : ∀ x, (if Real.distInt x = 0 then M else min M (1 / (2 * Real.distInt x))) ≤ G x)
    (hkappa : ∀ d ∈ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊, (1 / 4 : ℝ) ≤ sieveWeight P r ((d : ℤ) ^ 2))
    (α : ℝ) :
    ∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊, halfDistCap M (α * (d : ℝ) ^ 2) ≤
      4 * ∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊, sieveWeight P r ((d : ℤ) ^ 2) * G (α * (d : ℝ) ^ 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  have hmaj : halfDistCap M (α * (d : ℝ) ^ 2) ≤ G (α * (d : ℝ) ^ 2) := by
    rw [halfDistCap_def]
    simpa only [one_div] using hG_maj (α * (d : ℝ) ^ 2)
  have hkd := hkappa d hd
  have hG0 := hG_nn (α * (d : ℝ) ^ 2)
  calc halfDistCap M (α * (d : ℝ) ^ 2) ≤ G (α * (d : ℝ) ^ 2) := hmaj
    _ = 4 * ((1 / 4 : ℝ) * G (α * (d : ℝ) ^ 2)) := by ring
    _ ≤ 4 * (sieveWeight P r ((d : ℤ) ^ 2) * G (α * (d : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkd hG0) (by norm_num)

private lemma sieve_sum_le_majorant {D M P : ℝ} {r : ℕ} (hD : 0 < D)
    (G : ℝ → ℝ) (hG_nn : ∀ x, 0 ≤ G x)
    (hG_maj : ∀ x, (if Real.distInt x = 0 then M else min M (1 / (2 * Real.distInt x))) ≤ G x)
    (hkappa : ∀ d ∈ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊, (1 / 4 : ℝ) ≤ sieveWeight P r ((d : ℤ) ^ 2))
    (α : ℝ) :
    ∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊, halfDistCap M (α * (d : ℝ) ^ 2) ≤
      4 * ∑ k ∈ Finset.Ioc ⌊D ^ 2⌋₊ ⌊4 * D ^ 2⌋₊, sieveWeight P r k * G (α * k) := by
  refine (sieve_sum_le_majorant_aux G hG_nn hG_maj hkappa α).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hinj : Set.InjOn (fun d : ℕ ↦ d ^ 2) (Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊ : Set ℕ) :=
    fun d₁ _ d₂ _ hsq ↦ Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq
  have himg_sub : (Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊).image (fun d ↦ d ^ 2) ⊆
      Finset.Ioc ⌊D ^ 2⌋₊ ⌊4 * D ^ 2⌋₊ := fun k hk ↦ by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_Ioc] at hd ⊢
    have hd_lo : D < (d : ℝ) := (Nat.floor_lt hD.le).mp hd.1
    have hd_hi : (d : ℝ) ≤ 2 * D := (Nat.le_floor_iff (by linarith only [hD])).mp hd.2
    have hsq_lo : D ^ 2 < ((d ^ 2 : ℕ) : ℝ) := by push_cast; nlinarith only [hD, hd_lo]
    have hsq_hi : ((d ^ 2 : ℕ) : ℝ) ≤ 4 * D ^ 2 := by push_cast; nlinarith only [hD, hd_hi]
    exact ⟨(Nat.floor_lt (sq_nonneg D)).mpr hsq_lo, Nat.le_floor hsq_hi⟩
  have heq_img :
      ∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊, sieveWeight P r ((d : ℤ) ^ 2) * G (α * (d : ℝ) ^ 2) =
        ∑ k ∈ (Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊).image (fun d : ℕ ↦ d ^ 2),
          sieveWeight P r (k : ℤ) * G (α * (k : ℝ)) := by
    rw [Finset.sum_image (f := fun k : ℕ ↦ sieveWeight P r (k : ℤ) * G (α * (k : ℝ))) hinj]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [Nat.cast_pow]
  rw [heq_img]
  exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun k _ _ ↦
    mul_nonneg (sieveWeight_nonneg _ _ _) (hG_nn _)

/-! ### Diagonal bound (`eq:diag-final`) -/

private lemma sieve_diag_bound {N Q D : ℝ} {b : ℤ} {r H : ℕ} {α β : ℝ}
    {c : ℤ → ℝ} {G : ℝ → ℝ}
    (hQ2 : 2 ≤ Q) (hrQ : Q < (r : ℝ)) (hrNQ : (r : ℝ) ≤ N / Q)
    (hα : α = (b : ℝ) / r + β) (hβ : |β| ≤ Q / ((r : ℝ) * N)) (hcop : IsCoprime b (r : ℤ))
    (hD2_lo : N / Q ≤ D ^ 2) (hD2_ge1 : 1 ≤ D ^ 2)
    (hN2 : 2 ≤ N) (hH_le : (H : ℝ) ≤ (N / D ^ 2) / 2)
    (hc_sym : ∀ h, c (-h) = c h)
    (hc_bd : ∀ h, 0 ≤ c h ∧ c h ≤ 12 * logScale N)
    (hG_sum : ∀ x, (G x : ℂ) = ∑ h ∈ Finset.Icc (-(H : ℤ)) H,
      (c h : ℂ) * CircleMethod.stdExp ((h : ℝ) * x))
    (hG_nn : ∀ x, 0 ≤ G x) :
    ∑ k ∈ Finset.Ioc ⌊D ^ 2⌋₊ ⌊4 * D ^ 2⌋₊, G (α * k) ≤
      1152 * logScale N ^ 2 * (N / r + D ^ 2 + r) +
        48 * logScale N * D ^ 2 := by
  set I_k : Finset ℕ := Finset.Ioc ⌊D ^ 2⌋₊ ⌊4 * D ^ 2⌋₊
  have hI_card : (I_k.card : ℝ) ≤ 4 * D ^ 2 := by
    rw [Nat.card_Ioc]
    have hhi : (⌊4 * D ^ 2⌋₊ : ℝ) ≤ 4 * D ^ 2 := Nat.floor_le (by positivity)
    have hlo : D ^ 2 - 1 < (⌊D ^ 2⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hle : ⌊D ^ 2⌋₊ ≤ ⌊4 * D ^ 2⌋₊ := Nat.floor_mono (by linarith only [hD2_ge1])
    rw [Nat.cast_sub hle]
    linarith only [hhi, hlo]
  have h1K : 1 ≤ 4 * D ^ 2 := by linarith only [hD2_ge1]
  have hG_norm_eq : ∑ k ∈ I_k, G (α * k) = ‖∑ k ∈ I_k, (G (α * k) : ℂ)‖ := by
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ hG_nn _)]
  have hexpand : ∑ k ∈ I_k, (G (α * k) : ℂ) =
      (c 0 : ℂ) * (I_k.card : ℂ) +
        ∑ h ∈ Finset.Icc 1 H, (c h : ℂ) *
          (∑ k ∈ I_k, CircleMethod.stdExp ((α * h) * (k : ℝ)) +
            ∑ k ∈ I_k, CircleMethod.stdExp ((α * (-h : ℤ)) * (k : ℝ))) := by
    simp_rw [hG_sum, Finset.sum_comm (s := I_k)]
    have hsplit : Finset.Icc (-(H : ℤ)) H =
        insert 0 (Finset.Icc (1 : ℤ) H ∪ Finset.Icc (-(H : ℤ)) (-1)) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
    have h0_nmem : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) H ∪ Finset.Icc (-(H : ℤ)) (-1) := by
      simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc (1 : ℤ) H) (Finset.Icc (-(H : ℤ)) (-1)) := by
      rw [Finset.disjoint_left]; intro h h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hterm_zero : ∑ k ∈ I_k, (c 0 : ℂ) * CircleMethod.stdExp (((0 : ℤ) : ℝ) * (α * k)) =
        (c 0 : ℂ) * (I_k.card : ℂ) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hneg_sum :
        ∑ h ∈ Finset.Icc (-(H : ℤ)) (-1),
            ∑ k ∈ I_k, (c h : ℂ) * CircleMethod.stdExp ((h : ℝ) * (α * k)) =
          ∑ h ∈ Finset.Icc 1 H,
            (c h : ℂ) * ∑ k ∈ I_k, CircleMethod.stdExp ((α * (-h : ℤ)) * (k : ℝ)) := by
      refine Finset.sum_nbij' (fun h : ℤ ↦ (-h).toNat) (fun h : ℕ ↦ -(h : ℤ))
        (fun h hh ↦ by rw [Finset.mem_Icc] at hh ⊢; omega)
        (fun h hh ↦ by rw [Finset.mem_Icc] at hh ⊢; omega)
        (fun h hh ↦ by rw [Finset.mem_Icc] at hh; omega)
        (fun _ _ ↦ by omega) fun h hh ↦ ?_
      rw [Finset.mem_Icc] at hh
      have hneg : h = -((-h).toNat : ℤ) := by omega
      have hch : c h = c (((-h).toNat : ℕ) : ℤ) := by
        calc c h = c (-((-h).toNat : ℤ)) := by rw [← hneg]
          _ = c (((-h).toNat : ℕ) : ℤ) := hc_sym _
      rw [← Finset.mul_sum, hch]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by
        congr 1; push_cast
        have hcast : (h : ℝ) = -(((-h).toNat : ℕ) : ℝ) := by exact_mod_cast hneg
        rw [hcast]; ring
    have hpos_sum :
        ∑ h ∈ Finset.Icc (1 : ℤ) H,
            ∑ k ∈ I_k, (c h : ℂ) * CircleMethod.stdExp ((h : ℝ) * (α * k)) =
          ∑ h ∈ Finset.Icc 1 H,
            (c h : ℂ) * ∑ k ∈ I_k, CircleMethod.stdExp ((α * h) * (k : ℝ)) :=
      Finset.sum_nbij' Int.toNat (Nat.cast : ℕ → ℤ)
        (fun h hh ↦ by rw [Finset.mem_Icc] at hh ⊢; omega)
        (fun h hh ↦ by rw [Finset.mem_Icc] at hh ⊢; omega)
        (fun h hh ↦ by rw [Finset.mem_Icc] at hh; exact Int.toNat_of_nonneg (by omega))
        (fun h _ ↦ Int.toNat_natCast h)
        fun h hh ↦ by
          rw [Finset.mem_Icc] at hh; rw [← Finset.mul_sum]
          have hcastZ : h = (h.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
          have hcast : (h : ℝ) = ((h.toNat : ℕ) : ℝ) := by exact_mod_cast hcastZ
          rw [← hcastZ]; congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1; rw [hcast]; ring
    rw [hsplit, Finset.sum_insert h0_nmem, Finset.sum_union hdisj, hterm_zero, hpos_sum, hneg_sum,
      ← add_assoc, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun h _ ↦ by ring
  have hlogN_nn : 0 ≤ logScale N := (logScale_pos (by linarith only [hN2])).le
  have hnorm_bd : ‖∑ k ∈ I_k, (G (α * k) : ℂ)‖ ≤
      12 * logScale N * (4 * D ^ 2) +
        2 * (12 * logScale N) * ∑ h ∈ Finset.Icc 1 H,
          (if Real.distInt (α * h) = 0 then 4 * D ^ 2
           else min (4 * D ^ 2) (1 / (2 * Real.distInt (α * h)))) := by
    rw [hexpand]
    have hc0 : ‖(c 0 : ℂ) * (I_k.card : ℂ)‖ ≤ 12 * logScale N * (4 * D ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc_bd 0).1,
        Complex.norm_natCast]
      exact mul_le_mul (hc_bd 0).2 hI_card (Nat.cast_nonneg _)
        (mul_nonneg (by norm_num) hlogN_nn)
    have hsum_bd : ‖∑ h ∈ Finset.Icc 1 H, (c h : ℂ) *
          (∑ k ∈ I_k, CircleMethod.stdExp ((α * h) * (k : ℝ)) +
            ∑ k ∈ I_k, CircleMethod.stdExp ((α * (-h : ℤ)) * (k : ℝ)))‖ ≤
        2 * (12 * logScale N) * ∑ h ∈ Finset.Icc 1 H,
          (if Real.distInt (α * h) = 0 then 4 * D ^ 2
           else min (4 * D ^ 2) (1 / (2 * Real.distInt (α * h)))) := by
      calc ‖_‖ ≤ ∑ h ∈ Finset.Icc 1 H, ‖(c h : ℂ) *
              (∑ k ∈ I_k, CircleMethod.stdExp ((α * h) * (k : ℝ)) +
                ∑ k ∈ I_k, CircleMethod.stdExp ((α * (-h : ℤ)) * (k : ℝ)))‖ := norm_sum_le _ _
        _ ≤ ∑ h ∈ Finset.Icc 1 H, (12 * logScale N) *
              (2 * (if Real.distInt (α * h) = 0 then 4 * D ^ 2
                    else min (4 * D ^ 2) (1 / (2 * Real.distInt (α * h))))) := by
            refine Finset.sum_le_sum fun h _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc_bd h).1]
            have h1 := norm_sum_nat_Ioc_stdExp_le_min_inv_two_distInt h1K (α * h)
              ⌊D ^ 2⌋₊ ⌊4 * D ^ 2⌋₊ hI_card
            have h2 := norm_sum_nat_Ioc_stdExp_le_min_inv_two_distInt h1K (α * (-h : ℤ))
              ⌊D ^ 2⌋₊ ⌊4 * D ^ 2⌋₊ hI_card
            have hdist_neg : Real.distInt (α * (-h : ℤ)) = Real.distInt (α * h) := by
              rw [show α * ((-h : ℤ) : ℝ) = -(α * h) by push_cast; ring, Real.distInt_neg]
            rw [hdist_neg] at h2
            have htri : ‖∑ k ∈ I_k, CircleMethod.stdExp ((α * h) * (k : ℝ)) +
                  ∑ k ∈ I_k, CircleMethod.stdExp ((α * (-h : ℤ)) * (k : ℝ))‖ ≤
                2 * (if Real.distInt (α * h) = 0 then 4 * D ^ 2
                  else min (4 * D ^ 2) (1 / (2 * Real.distInt (α * h)))) := by
              have h12 := (norm_add_le _ _).trans (add_le_add h1 h2)
              linarith only [h12]
            exact mul_le_mul (hc_bd h).2 htri (norm_nonneg _)
              (mul_nonneg (by norm_num) hlogN_nn)
        _ = 2 * (12 * logScale N) * ∑ h ∈ Finset.Icc 1 H, _ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ by ring
    exact (norm_add_le _ _).trans (add_le_add hc0 hsum_bd)
  rw [hG_norm_eq]
  refine hnorm_bd.trans ?_
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) < r := by linarith only [hQ2, hrQ]
    exact_mod_cast Nat.succ_le_of_lt
      (show 0 < r by exact_mod_cast (by linarith only [this] : (0 : ℝ) < r))
  by_cases hH0 : H = 0
  · subst hH0
    simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 1 > 0), Finset.sum_empty,
      mul_zero, add_zero]
    have hrhs_nn : 0 ≤ 1152 * logScale N ^ 2 * (N / r + D ^ 2 + r) := by positivity
    linarith only [hrhs_nn]
  · have hH1 : 1 ≤ H := Nat.pos_of_ne_zero hH0
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
    have hQ_pos : 0 < Q := by linarith only [hQ2]
    have hβ_le : |β| ≤ 1 / (r : ℝ) ^ 2 := hβ.trans <| by
      rw [div_le_div_iff₀ (mul_pos hr_pos (by linarith only [hN2])) (sq_pos_of_pos hr_pos)]
      have hQN_le : Q * r ≤ N := by
        have h1 : (r : ℝ) * Q ≤ N := (le_div_iff₀ hQ_pos).mp hrNQ
        linarith only [h1]
      calc Q * (r : ℝ) ^ 2 = (Q * r) * r := by ring
        _ ≤ N * r := mul_le_mul_of_nonneg_right hQN_le hr_pos.le
        _ = 1 * ((r : ℝ) * N) := by ring
    have hspac := sum_min_inv_two_distInt_le (by exact_mod_cast hH1 : (1 : ℝ) ≤ H) h1K b hr1
      hcop hα hβ_le
    rw [Nat.floor_natCast] at hspac
    have hD_ne : D ≠ 0 := by intro hD0; subst hD0; norm_num at hD2_ge1
    have hHM_div : (H : ℝ) * (4 * D ^ 2) / r ≤ 2 * (N / r) := by
      have hH4 : (H : ℝ) * (4 * D ^ 2) ≤ 2 * N := by
        calc (H : ℝ) * (4 * D ^ 2) ≤ ((N / D ^ 2) / 2) * (4 * D ^ 2) :=
              mul_le_mul_of_nonneg_right hH_le (by positivity)
          _ = 2 * N := by field_simp [hD_ne]; ring
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hH4 hr_pos.le
    have hH_le_r : (H : ℝ) ≤ r := by
      have hM_le_Q : N / D ^ 2 ≤ Q := (div_le_iff₀ (by linarith only [hD2_ge1])).mpr
        (((div_le_iff₀ hQ_pos).mp hD2_lo).trans_eq (mul_comm _ _))
      linarith only [hH_le, hM_le_Q, hrQ, hQ2]
    have hlog2r : Real.log (2 * r) ≤ logScale N := by
      rw [logScale_def]
      refine Real.log_le_log (by positivity) ?_
      have hrN : (r : ℝ) ≤ N :=
        hrNQ.trans (div_le_self (by linarith only [hN2]) (by linarith only [hQ2]))
      linarith only [hrN]
    have hspac2 : ∑ h ∈ Finset.Icc 1 H,
          (if Real.distInt (α * h) = 0 then 4 * D ^ 2
           else min (4 * D ^ 2) (1 / (2 * Real.distInt (α * h)))) ≤
        12 * 4 * (N / r + D ^ 2 + r) * logScale N := by
      have hterm : (H : ℝ) * (4 * D ^ 2) / r + H + 4 * D ^ 2 + r ≤ 4 * (N / r + D ^ 2 + r) := by
        have hN_nn : 0 ≤ N / r := by positivity
        linarith only [hHM_div, hH_le_r, hN_nn, hD2_ge1]
      have hlog2r_nn : 0 ≤ Real.log (2 * r) :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * r))).le
      calc _ ≤ 12 * ((H : ℝ) * (4 * D ^ 2) / r + H + 4 * D ^ 2 + r) * Real.log (2 * r) := hspac
        _ ≤ 12 * (4 * (N / r + D ^ 2 + r)) * logScale N :=
            mul_le_mul (mul_le_mul_of_nonneg_left hterm (by norm_num)) hlog2r hlog2r_nn
              (by positivity)
        _ = 12 * 4 * (N / r + D ^ 2 + r) * logScale N := by ring
    have hadd_term : 2 * (12 * logScale N) * ∑ h ∈ Finset.Icc 1 H,
          (if Real.distInt (α * h) = 0 then 4 * D ^ 2
           else min (4 * D ^ 2) (1 / (2 * Real.distInt (α * h)))) ≤
        2 * (12 * logScale N) * (12 * 4 * (N / r + D ^ 2 + r) * logScale N) :=
      mul_le_mul_of_nonneg_left hspac2
        (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hlogN_nn))
    calc 12 * logScale N * (4 * D ^ 2) + 2 * (12 * logScale N) * ∑ h ∈ Finset.Icc 1 H, _
        ≤ 12 * logScale N * (4 * D ^ 2) +
            2 * (12 * logScale N) * (12 * 4 * (N / r + D ^ 2 + r) * logScale N) :=
          add_le_add (le_refl _) hadd_term
      _ = 1152 * logScale N ^ 2 * (N / r + D ^ 2 + r) + 48 * logScale N * D ^ 2 := by ring

/-! ### Off-diagonal zero-frequency bound (`eq:off-zero`) -/

private lemma sieve_offDiag_zero_bound {N P : ℝ} {r : ℕ} {D : ℝ} {c : ℤ → ℝ}
    (hN2 : 2 ≤ N) (hP3 : 3 ≤ P) (hPN : P ≤ Real.sqrt N)
    (hc0 : 0 ≤ c 0 ∧ c 0 ≤ 12 * logScale N) (hA_pos : 0 < (sievePrimeSet P r).card) :
    ‖(4 * (c 0 : ℂ) / ((sievePrimeSet P r).card : ℂ) ^ 2) *
        ∑ pp ∈ (sievePrimeSet P r ×ˢ sievePrimeSet P r).filter (fun q ↦ q.1 ≠ q.2),
          ∑ k ∈ Finset.Ioc ⌊D ^ 2⌋₊ ⌊4 * D ^ 2⌋₊, (quadProdChar pp.1 pp.2 k : ℂ)‖ ≤
      1536 * P * logScale N ^ 2 := by
  have hlogN_nn : 0 ≤ logScale N := (logScale_pos (by linarith only [hN2])).le
  have hP_pos : 0 < P := by linarith only [hP3]
  set PP : Finset (ℕ × ℕ) := (sievePrimeSet P r ×ˢ sievePrimeSet P r).filter (fun q ↦ q.1 ≠ q.2)
  set I_k : Finset ℕ := Finset.Ioc ⌊D ^ 2⌋₊ ⌊4 * D ^ 2⌋₊
  have hcard_le : PP.card ≤ (sievePrimeSet P r).card ^ 2 :=
    (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_product, sq])
  have hinner : ∀ pp ∈ PP,
      ‖∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ)‖ ≤ 16 * P * logScale N := fun pp hpp ↦ by
    have hpp' := Finset.mem_filter.mp hpp
    have hmem := Finset.mem_product.mp hpp'.1
    have hp_mem := Finset.mem_filter.mp hmem.1
    have hp'_mem := Finset.mem_filter.mp hmem.2
    have hp : pp.1.Prime := hp_mem.2.1; have hp' : pp.2.Prime := hp'_mem.2.1
    have : Fact pp.1.Prime := ⟨hp⟩; have : Fact pp.2.Prime := ⟨hp'⟩
    have hp_gt : P < (pp.1 : ℝ) := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hp_mem.1).1
    have hp'_gt : P < (pp.2 : ℝ) := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hp'_mem.1).1
    have hp_le : (pp.1 : ℝ) ≤ 2 * P :=
      (Nat.le_floor_iff (by linarith only [hP3])).mp (Finset.mem_Ioc.mp hp_mem.1).2
    have hp'_le : (pp.2 : ℝ) ≤ 2 * P :=
      (Nat.le_floor_iff (by linarith only [hP3])).mp (Finset.mem_Ioc.mp hp'_mem.1).2
    have hodd : Odd pp.1 := hp.odd_of_ne_two fun h2 ↦ by
      have hp1_2 : (pp.1 : ℝ) = 2 := by exact_mod_cast h2
      linarith only [hP3, hp_gt, hp1_2]
    have hodd' : Odd pp.2 := hp'.odd_of_ne_two fun h2 ↦ by
      have hp2_2 : (pp.2 : ℝ) = 2 := by exact_mod_cast h2
      linarith only [hP3, hp'_gt, hp2_2]
    have hI_bij : ∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ) =
        ∑ k ∈ Finset.Icc ((⌊D ^ 2⌋₊ + 1 : ℕ) : ℤ) (⌊4 * D ^ 2⌋₊ : ℤ),
          ((legendreSym pp.1 k * legendreSym pp.2 k : ℤ) : ℂ) := by
      refine Finset.sum_nbij' (Nat.cast : ℕ → ℤ) Int.toNat
        (fun k hk ↦ by rw [Finset.mem_Ioc] at hk; rw [Finset.mem_Icc]; omega)
        (fun z hz ↦ by rw [Finset.mem_Icc] at hz; rw [Finset.mem_Ioc]; omega)
        (fun k _ ↦ Int.toNat_natCast k)
        (fun z hz ↦ by rw [Finset.mem_Icc] at hz; exact Int.toNat_of_nonneg (by omega))
        fun k _ ↦ by have := quadProdChar_eq_legendreSym pp.1 pp.2 (k : ℤ); exact_mod_cast this
    rw [hI_bij]
    have hpv := norm_sum_Icc_legendre_prod_le hodd hodd' hpp'.2
      ((⌊D ^ 2⌋₊ + 1 : ℕ) : ℤ) (⌊4 * D ^ 2⌋₊ : ℤ)
    have hsqrt_le : Real.sqrt (pp.1 * pp.2 : ℕ) ≤ 2 * P := by
      rw [← Real.sqrt_sq (by linarith only [hP_pos] : 0 ≤ 2 * P)]
      exact Real.sqrt_le_sqrt (by push_cast; nlinarith only [hp_le, hp'_le, hp_gt, hp'_gt, hP_pos])
    have hlog_le : Real.log (pp.1 * pp.2 : ℕ) ≤ 2 * logScale N := by
      have hprod_le : ((pp.1 * pp.2 : ℕ) : ℝ) ≤ (2 * N) ^ 2 := by
        have hPN2 : P ^ 2 ≤ N :=
          (pow_le_pow_left₀ hP_pos.le hPN 2).trans_eq (Real.sq_sqrt (by linarith only [hN2]))
        have h1 : ((pp.1 * pp.2 : ℕ) : ℝ) ≤ (2 * P) * (2 * P) := by
          push_cast; nlinarith only [hp_le, hp'_le, hP_pos]
        nlinarith only [h1, hPN2, hN2]
      have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hp.pos hp'.pos)) hprod_le
      rw [Real.log_pow, ← logScale_def] at hlog; simpa using hlog
    have hlog_nn : 0 ≤ Real.log (pp.1 * pp.2 : ℕ) :=
      Real.log_nonneg (by exact_mod_cast Nat.mul_pos hp.pos hp'.pos)
    have hprod_le : 4 * Real.sqrt (pp.1 * pp.2 : ℕ) * Real.log (pp.1 * pp.2 : ℕ) ≤
        4 * (2 * P) * (2 * logScale N) := by gcongr
    exact hpv.trans (hprod_le.trans_eq (by ring))
  have hA_ne : ((sievePrimeSet P r).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA_pos.ne'
  have hcardR : (PP.card : ℝ) ≤ ((sievePrimeSet P r).card : ℝ) ^ 2 := by exact_mod_cast hcard_le
  have h16_nn : 0 ≤ 16 * P * logScale N := mul_nonneg (mul_nonneg (by norm_num) hP_pos.le) hlogN_nn
  have hnorm_sum : ‖∑ pp ∈ PP, ∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ)‖ ≤
      ((sievePrimeSet P r).card : ℝ) ^ 2 * (16 * P * logScale N) :=
    calc ‖∑ pp ∈ PP, ∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ)‖
        ≤ ∑ pp ∈ PP, ‖∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _pp ∈ PP, (16 * P * logScale N) := Finset.sum_le_sum hinner
      _ = (PP.card : ℝ) * (16 * P * logScale N) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((sievePrimeSet P r).card : ℝ) ^ 2 * (16 * P * logScale N) :=
          mul_le_mul_of_nonneg_right hcardR h16_nn
  have hpref : 4 * c 0 / ((sievePrimeSet P r).card : ℝ) ^ 2 ≤
      4 * (12 * logScale N) / ((sievePrimeSet P r).card : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by linarith only [hc0.2]) (sq_nonneg _)
  have hpref_nn : 0 ≤ 4 * (12 * logScale N) / ((sievePrimeSet P r).card : ℝ) ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hlogN_nn)) (sq_nonneg _)
  calc ‖(4 * (c 0 : ℂ) / ((sievePrimeSet P r).card : ℂ) ^ 2) *
          ∑ pp ∈ PP, ∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ)‖
      = (4 * c 0 / ((sievePrimeSet P r).card : ℝ) ^ 2) *
          ‖∑ pp ∈ PP, ∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ)‖ := by
        rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hc0.1, norm_pow, Complex.norm_natCast]
    _ ≤ (4 * (12 * logScale N) / ((sievePrimeSet P r).card : ℝ) ^ 2) *
          (((sievePrimeSet P r).card : ℝ) ^ 2 * (16 * P * logScale N)) :=
        mul_le_mul hpref hnorm_sum (norm_nonneg _) hpref_nn
    _ = 768 * P * logScale N ^ 2 := by field_simp [hA_ne]; ring
    _ ≤ 1536 * P * logScale N ^ 2 := by
        have : 0 ≤ P * logScale N ^ 2 := mul_nonneg hP_pos.le (sq_nonneg _)
        linarith only [this]

/-! ### Off-diagonal nonzero-frequency bounds (`eq:T-completed`, `eq:R-bound`, `eq:ell-count`) -/

private lemma sieve_offDiag_nonzero_single_bound {N Q D P : ℝ} {b : ℤ} {r H p p' h : ℕ}
    {α β : ℝ} (hP3 : 3 ≤ P) (hQ2 : 2 ≤ Q) (hrQ : Q < (r : ℝ))
    (hα : α = (b : ℝ) / r + β) (hβ : |β| ≤ Q / ((r : ℝ) * N)) (hcop : IsCoprime b (r : ℤ))
    (hD2_lo : N / Q ≤ D ^ 2) (hD2_ge1 : 1 ≤ D ^ 2) (hH_le : (H : ℝ) ≤ (N / D ^ 2) / 2)
    (hp_mem : p ∈ sievePrimeSet P r) (hp'_mem : p' ∈ sievePrimeSet P r) (hpp' : p ≠ p')
    (hh1 : 1 ≤ h) (hhH : h ≤ H) :
    ‖∑ k ∈ Finset.Ioc ⌊D ^ 2⌋₊ ⌊4 * D ^ 2⌋₊,
        (quadProdChar p p' k : ℂ) * CircleMethod.stdExp (α * h * k)‖ ≤
      (1 + 4 * Real.pi) * (r : ℝ) * P *
        ∑ s ∈ (Finset.Icc (-(⌊2 * P ^ 2 * r⌋₊ : ℤ)) ⌊2 * P ^ 2 * r⌋₊).filter
            (fun s ↦ s ≠ 0 ∧ (r : ℤ) ∣ s + b * ((h * p * p' : ℕ) : ℤ)),
          (1 / |(s : ℝ)|) := by
  have hP_pos : 0 < P := by linarith
  have hp_f := Finset.mem_filter.mp hp_mem
  have hp'_f := Finset.mem_filter.mp hp'_mem
  have hp : p.Prime := hp_f.2.1; have hp' : p'.Prime := hp'_f.2.1
  have : Fact p.Prime := ⟨hp⟩; have : Fact p'.Prime := ⟨hp'⟩
  have hp_gt : P < (p : ℝ) := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hp_f.1).1
  have hp'_gt : P < (p' : ℝ) := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hp'_f.1).1
  have hp_le : (p : ℝ) ≤ 2 * P :=
    (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hp_f.1).2
  have hp'_le : (p' : ℝ) ≤ 2 * P :=
    (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hp'_f.1).2
  have hodd : Odd p := hp.odd_of_ne_two fun h2 ↦ by subst h2; norm_num at hp_gt; linarith
  have hodd' : Odd p' := hp'.odd_of_ne_two fun h2 ↦ by subst h2; norm_num at hp'_gt; linarith
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) < r := by linarith
    exact_mod_cast Nat.succ_le_of_lt (show 0 < r by exact_mod_cast (by linarith : (0 : ℝ) < r))
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hmr : Nat.Coprime (p * p') r :=
    (hp.coprime_iff_not_dvd.mpr hp_f.2.2).mul_left (hp'.coprime_iff_not_dvd.mpr hp'_f.2.2)
  have hM_le_Q : N / D ^ 2 ≤ Q := (div_le_iff₀ (by linarith)).mpr
    (((div_le_iff₀ (by linarith : 0 < Q)).mp hD2_lo).trans_eq (mul_comm _ _))
  have hh_lt_r : h < r := by
    have hhR : (h : ℝ) < r := calc
      (h : ℝ) ≤ H := by exact_mod_cast hhH
      _ ≤ (N / D ^ 2) / 2 := hH_le
      _ ≤ Q / 2 := by linarith
      _ < r := by linarith
    exact_mod_cast hhR
  set a : ℕ := ⌊D ^ 2⌋₊; set b_end : ℕ := ⌊4 * D ^ 2⌋₊
  set S_big : Finset ℤ := (Finset.Icc (-(⌊2 * P ^ 2 * r⌋₊ : ℤ)) ⌊2 * P ^ 2 * r⌋₊).filter
    (fun s ↦ s ≠ 0 ∧ (r : ℤ) ∣ s + b * ((h * p * p' : ℕ) : ℤ))
  by_cases hne : b_end ≤ a
  · rw [Finset.Ioc_eq_empty_of_le hne, Finset.sum_empty, norm_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  · have hab : a + 1 ≤ b_end := by omega
    rw [show Finset.Ioc a b_end = Finset.Icc (a + 1) b_end by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega]
    set f : ℕ → ℂ := fun k ↦
      (quadProdChar p p' k : ℂ) * CircleMethod.stdExp ((b : ℝ) * (h : ℤ) * k / r)
    set g : ℕ → ℂ := fun k ↦ CircleMethod.stdExp (β * (h : ℝ) * k)
    have hfg : ∀ k : ℕ, (quadProdChar p p' k : ℂ) * CircleMethod.stdExp (α * h * k) = f k * g k :=
      fun k ↦ by
        dsimp [f, g]; rw [mul_assoc (quadProdChar p p' k : ℂ), ← CircleMethod.stdExp_add]; congr 2
        rw [hα, add_mul, add_mul]; push_cast; ring
    rw [Finset.sum_congr rfl fun k _ ↦ hfg k, abel_summation_Icc_complex hab f g]
    have hS_bd : ∀ m : ℕ, ‖∑ j ∈ Finset.Icc (a + 1) m, f j‖ ≤
        (r : ℝ) * P * ∑ s ∈ S_big, (1 / |(s : ℝ)|) := fun m ↦ by
      have hbij : ∑ j ∈ Finset.Icc (a + 1) m, f j =
          ∑ k ∈ Finset.Icc ((a + 1 : ℕ) : ℤ) (m : ℤ),
            ((legendreSym p k * legendreSym p' k : ℤ) : ℂ) *
              CircleMethod.stdExp ((b : ℝ) * (h : ℤ) * k / r) :=
        Finset.sum_nbij' (Nat.cast : ℕ → ℤ) Int.toNat
          (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
          (fun z hz ↦ by rw [Finset.mem_Icc] at hz ⊢; omega)
          (fun j _ ↦ Int.toNat_natCast j)
          (fun z hz ↦ by rw [Finset.mem_Icc] at hz; exact Int.toNat_of_nonneg (by omega))
          fun j _ ↦ by
            dsimp [f]; rw [← quadProdChar_eq_legendreSym p p' (j : ℤ)]; push_cast; rfl
      rw [hbij]
      have hcomp := norm_sum_Icc_legendre_prod_mul_stdExp_le hodd hodd' hpp' hr1 b hmr hcop
        (h := (h : ℤ)) (by simpa using hh1) (by simpa using hh_lt_r) ((a + 1 : ℕ) : ℤ) (m : ℤ)
      have hsub : (Finset.Icc (-((((p * p' * r) / 2 : ℕ) : ℤ)))
            ((((p * p' * r) / 2 : ℕ) : ℤ))).filter
            (fun s ↦ s ≠ 0 ∧ (r : ℤ) ∣ s + b * (h : ℤ) * ((p * p' : ℕ) : ℤ)) ⊆ S_big := by
        intro s hs; rw [Finset.mem_filter, Finset.mem_Icc] at hs ⊢
        have hlen : (p * p' * r) / 2 ≤ ⌊2 * P ^ 2 * r⌋₊ := by
          refine Nat.le_floor ?_
          have h1 : ((p * p' * r / 2 : ℕ) : ℝ) ≤ ((p * p' * r : ℕ) : ℝ) / 2 := by
            have hnat : 2 * (p * p' * r / 2) ≤ p * p' * r := by omega
            have hreal : (2 : ℝ) * ((p * p' * r / 2 : ℕ) : ℝ) ≤ ((p * p' * r : ℕ) : ℝ) := by
              exact_mod_cast hnat
            linarith only [hreal]
          have h2 : ((p * p' * r : ℕ) : ℝ) / 2 ≤ 2 * P ^ 2 * r := by
            push_cast
            have hpp_le : (p : ℝ) * (p' : ℝ) ≤ 4 * P ^ 2 := by
              nlinarith only [hp_le, hp'_le, hP_pos]
            nlinarith only [hpp_le, hr_pos]
          exact h1.trans h2
        refine ⟨⟨by omega, by omega⟩, hs.2.1, ?_⟩
        simpa [mul_assoc, Nat.cast_mul] using hs.2.2
      have hsqrt_le : Real.sqrt (p * p' : ℕ) ≤ 2 * P := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * P)]
        exact Real.sqrt_le_sqrt (by push_cast; nlinarith)
      calc _ ≤ (1 / 2 : ℝ) * (r : ℝ) * Real.sqrt (p * p' : ℕ) *
                ∑ s ∈ (Finset.Icc (-((((p * p' * r) / 2 : ℕ) : ℤ)))
                    ((((p * p' * r) / 2 : ℕ) : ℤ))).filter _, (1 / |(s : ℝ)|) := hcomp
        _ ≤ (1 / 2 : ℝ) * (r : ℝ) * (2 * P) * ∑ s ∈ S_big, (1 / |(s : ℝ)|) := by
            refine mul_le_mul (by gcongr)
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = (r : ℝ) * P * ∑ s ∈ S_big, (1 / |(s : ℝ)|) := by ring
    set B_sum : ℝ := (r : ℝ) * P * ∑ s ∈ S_big, (1 / |(s : ℝ)|)
    have hB_nn : 0 ≤ B_sum := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have h1 : ‖(∑ j ∈ Finset.Icc (a + 1) b_end, f j) * g b_end‖ ≤ B_sum := by
      rw [norm_mul, show ‖g b_end‖ = 1 from CircleMethod.norm_stdExp _, mul_one]; exact hS_bd b_end
    have hIco_card : ((Finset.Ico (a + 1) b_end).card : ℝ) ≤ 4 * D ^ 2 := by
      rw [Nat.card_Ico]
      exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
    have hβhD : |β| * (h : ℝ) * (4 * D ^ 2) ≤ 2 * Q / r := by
      have hD2_pos : 0 < D ^ 2 := by linarith only [hD2_ge1]
      have hD_ne : D ≠ 0 := by intro hD0; subst hD0; norm_num at hD2_ge1
      have hH1R : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hh1.trans hhH
      have hND2_ge2 : 2 ≤ N / D ^ 2 := by linarith only [hH1R, hH_le]
      have hN_pos : 0 < N := by
        have hmul : 2 * D ^ 2 ≤ N := (le_div_iff₀ hD2_pos).mp hND2_ge2
        linarith only [hmul, hD2_pos]
      calc |β| * (h : ℝ) * (4 * D ^ 2)
          ≤ (Q / ((r : ℝ) * N)) * ((N / D ^ 2) / 2) * (4 * D ^ 2) := by
            gcongr; exact (by exact_mod_cast hhH : (h : ℝ) ≤ H).trans hH_le
        _ = 2 * Q / r := by field_simp [hr_pos.ne', hN_pos.ne', hD_ne]; ring
    have h2 : ‖∑ k ∈ Finset.Ico (a + 1) b_end,
          (∑ j ∈ Finset.Icc (a + 1) k, f j) * (g k - g (k + 1))‖ ≤
        4 * Real.pi * B_sum := by
      calc ‖_‖ ≤ ∑ k ∈ Finset.Ico (a + 1) b_end,
              ‖(∑ j ∈ Finset.Icc (a + 1) k, f j) * (g k - g (k + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Ico (a + 1) b_end, B_sum * (2 * Real.pi * (|β| * h)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_; rw [norm_mul]
            have hlip := CircleMethod.norm_stdExp_sub_stdExp_le (β * (h : ℝ) * k)
              (β * (h : ℝ) * ((k + 1 : ℕ) : ℝ))
            have hdiff : |β * (h : ℝ) * k - β * (h : ℝ) * ((k + 1 : ℕ) : ℝ)| = |β| * h := by
              rw [show β * (h : ℝ) * k - β * (h : ℝ) * ((k + 1 : ℕ) : ℝ) = -(β * (h : ℝ)) by
                push_cast; ring, abs_neg, abs_mul,
                abs_of_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
            rw [hdiff] at hlip
            exact mul_le_mul (hS_bd k) hlip (norm_nonneg _) hB_nn
        _ = B_sum * (2 * Real.pi * (((Finset.Ico (a + 1) b_end).card : ℝ) * (|β| * h))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ B_sum * (2 * Real.pi * (2 * Q / r)) := by
            gcongr
            calc ((Finset.Ico (a + 1) b_end).card : ℝ) * (|β| * h)
                ≤ (4 * D ^ 2) * (|β| * h) := mul_le_mul_of_nonneg_right hIco_card (by positivity)
              _ = |β| * h * (4 * D ^ 2) := by ring
              _ ≤ 2 * Q / r := hβhD
        _ ≤ B_sum * (2 * Real.pi * 2) := by
            gcongr; exact (div_le_iff₀ hr_pos).mpr (by linarith)
        _ = 4 * Real.pi * B_sum := by ring
    exact (norm_add_le _ _).trans (by linarith)

private lemma sieve_triple_count_bound {N Q D P : ℝ} {b : ℤ} {r H : ℕ} (s : ℤ)
    (hN2 : 2 ≤ N) (hP3 : 3 ≤ P) (hPN : P ≤ Real.sqrt N) (hQ2 : 2 ≤ Q)
    (hQN : Q ≤ Real.sqrt N / 64) (hD2_lo : N / Q ≤ D ^ 2) (hD2_ge1 : 1 ≤ D ^ 2)
    (hr1 : 1 ≤ r) (hcop : IsCoprime b (r : ℤ)) (hH_le : (H : ℝ) ≤ (N / D ^ 2) / 2) :
    ((( (sievePrimeSet P r ×ˢ sievePrimeSet P r).filter (fun q ↦ q.1 ≠ q.2) ×ˢ
        Finset.Icc 1 H ).filter
        (fun t ↦ (r : ℤ) ∣ s + b * ((t.2 * t.1.1 * t.1.2 : ℕ) : ℤ))).card : ℝ) ≤
      (4 * logScale N ^ 2 / Real.log P ^ 2) * (1 + 2 * P ^ 2 * (N / D ^ 2) / r) := by
  have hP1 : 1 < P := by linarith
  have hlogP_pos : 0 < Real.log P := Real.log_pos hP1
  set M : ℝ := N / D ^ 2
  set T_s : Finset ((ℕ × ℕ) × ℕ) :=
    ((sievePrimeSet P r ×ˢ sievePrimeSet P r).filter (fun q ↦ q.1 ≠ q.2) ×ˢ Finset.Icc 1 H).filter
      (fun t ↦ (r : ℤ) ∣ s + b * ((t.2 * t.1.1 * t.1.2 : ℕ) : ℤ))
  set L_s : Finset ℕ := (Finset.Icc 1 ⌊2 * P ^ 2 * M⌋₊).filter (fun ℓ ↦ (r : ℤ) ∣ s + b * (ℓ : ℤ))
  have hmaps : ∀ t ∈ T_s, t.2 * t.1.1 * t.1.2 ∈ L_s := fun t ht ↦ by
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at ht
    obtain ⟨⟨⟨⟨hp1, hp2⟩, _⟩, hh1, hhH⟩, hdvd⟩ := ht
    have hp1_f := Finset.mem_filter.mp hp1; have hp2_f := Finset.mem_filter.mp hp2
    have hp1_pos : 1 ≤ t.1.1 := Nat.succ_le_of_lt hp1_f.2.1.pos
    have hp2_pos : 1 ≤ t.1.2 := Nat.succ_le_of_lt hp2_f.2.1.pos
    have hp1_le : (t.1.1 : ℝ) ≤ 2 * P := (Nat.le_floor_iff (by linarith)).mp
      (Finset.mem_Ioc.mp hp1_f.1).2
    have hp2_le : (t.1.2 : ℝ) ≤ 2 * P := (Nat.le_floor_iff (by linarith)).mp
      (Finset.mem_Ioc.mp hp2_f.1).2
    have hprod_le : ((t.2 * t.1.1 * t.1.2 : ℕ) : ℝ) ≤ 2 * P ^ 2 * M := by
      push_cast; have hhR : (t.2 : ℝ) ≤ M / 2 := (Nat.cast_le.mpr hhH).trans hH_le
      calc (t.2 : ℝ) * t.1.1 * t.1.2 ≤ (M / 2) * (2 * P) * (2 * P) := by gcongr
        _ = 2 * P ^ 2 * M := by ring
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.mul_pos (Nat.mul_pos hh1 hp1_pos) hp2_pos, Nat.le_floor hprod_le⟩, hdvd⟩
  have hfib : (T_s.card : ℝ) = ∑ ℓ ∈ L_s,
      ((T_s.filter (fun t ↦ t.2 * t.1.1 * t.1.2 = ℓ)).card : ℝ) := by
    norm_cast; rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by rw [Finset.card_eq_sum_ones]
  have hR_bd : ∀ ℓ ∈ L_s, ((T_s.filter (fun t ↦ t.2 * t.1.1 * t.1.2 = ℓ)).card : ℝ) ≤
      4 * logScale N ^ 2 / Real.log P ^ 2 := fun ℓ hℓ ↦ by
    have hℓ_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1
    set Dpℓ : Finset ℕ := (sievePrimeSet P r).filter (fun p ↦ p ∣ ℓ)
    have hcard_le : (T_s.filter (fun t ↦ t.2 * t.1.1 * t.1.2 = ℓ)).card ≤ Dpℓ.card ^ 2 := by
      rw [sq, ← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun t ↦ t.1) (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
          Finset.mem_filter, Finset.mem_product] at ht
        obtain ⟨⟨⟨⟨⟨hp1, hp2⟩, _⟩, _⟩, _⟩, heqℓ⟩ := ht
        exact Finset.mem_coe.mpr <| Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hp1, ⟨t.2 * t.1.2, by rw [← heqℓ]; ring⟩⟩,
           Finset.mem_filter.mpr ⟨hp2, ⟨t.2 * t.1.1, by rw [← heqℓ, mul_comm]⟩⟩⟩
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
          Finset.mem_filter, Finset.mem_product] at ht₁ ht₂
        have hp1_pos : 0 < t₁.1.1 := (Finset.mem_filter.mp ht₁.1.1.1.1.1).2.1.pos
        have hp2_pos : 0 < t₁.1.2 := (Finset.mem_filter.mp ht₁.1.1.1.1.2).2.1.pos
        dsimp only at heq
        have hmul_eq : t₁.2 * (t₁.1.1 * t₁.1.2) = t₂.2 * (t₁.1.1 * t₁.1.2) := by
          calc t₁.2 * (t₁.1.1 * t₁.1.2) = t₁.2 * t₁.1.1 * t₁.1.2 := by ring
            _ = ℓ := ht₁.2
            _ = t₂.2 * t₂.1.1 * t₂.1.2 := ht₂.2.symm
            _ = t₂.2 * (t₁.1.1 * t₁.1.2) := by rw [← heq]; ring
        exact Prod.ext heq (Nat.mul_right_cancel (Nat.mul_pos hp1_pos hp2_pos) hmul_eq)
    have hDpℓ_le : (Dpℓ.card : ℝ) * Real.log P ≤ 2 * logScale N := by
      have h1 := card_primes_gt_dvd_le (S := Dpℓ) hP1 hℓ_Icc.1
        (fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1)
        (fun p hp ↦ Nat.lt_of_floor_lt
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1)
        (fun p hp ↦ (Finset.mem_filter.mp hp).2)
      have hℓ_le : (ℓ : ℝ) ≤ (2 * N) ^ 2 := by
        have hM_le_Q : M ≤ Q := (div_le_iff₀ (by linarith only [hD2_ge1])).mpr
          (((div_le_iff₀ (by linarith only [hQ2] : 0 < Q)).mp hD2_lo).trans_eq (mul_comm _ _))
        have hPN2 : P ^ 2 ≤ N := (pow_le_pow_left₀ (by linarith only [hP3]) hPN 2).trans_eq
          (Real.sq_sqrt (by linarith only [hN2]))
        have hsqN : Real.sqrt N ≤ N :=
          Real.sqrt_le_iff.mpr ⟨by linarith only [hN2], by nlinarith only [hN2]⟩
        have hQN2 : Q ≤ N := by
          have h1 : Real.sqrt N / 64 ≤ Real.sqrt N := by linarith only [Real.sqrt_nonneg N]
          linarith only [hQN, h1, hsqN]
        calc (ℓ : ℝ) ≤ 2 * P ^ 2 * M := (Nat.le_floor_iff (by positivity)).mp hℓ_Icc.2
          _ ≤ 2 * N * Q := by gcongr
          _ ≤ 2 * N * N := by gcongr
          _ ≤ 4 * N ^ 2 := by nlinarith only [hN2]
          _ = (2 * N) ^ 2 := by ring
      have hlog := Real.log_le_log (Nat.cast_pos.mpr hℓ_Icc.1) hℓ_le
      rw [Real.log_pow, ← logScale_def] at hlog; simpa using h1.trans hlog
    have hDpℓ_div : (Dpℓ.card : ℝ) ≤ 2 * logScale N / Real.log P :=
      (le_div_iff₀ hlogP_pos).mpr hDpℓ_le
    calc ((T_s.filter (fun t ↦ t.2 * t.1.1 * t.1.2 = ℓ)).card : ℝ)
        ≤ (Dpℓ.card : ℝ) ^ 2 := by exact_mod_cast hcard_le
      _ ≤ (2 * logScale N / Real.log P) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hDpℓ_div 2
      _ = 4 * logScale N ^ 2 / Real.log P ^ 2 := by ring
  have hLs_bd : (L_s.card : ℝ) ≤ 1 + 2 * P ^ 2 * M / r := by
    by_cases hne : L_s.Nonempty
    · set ℓ₀ : ℕ := L_s.min' hne
      have hℓ₀_mem := Finset.mem_filter.mp (L_s.min'_mem hne)
      have hcard_nat : L_s.card ≤ ⌊2 * P ^ 2 * M⌋₊ / r + 1 := by
        rw [← Finset.card_range (⌊2 * P ^ 2 * M⌋₊ / r + 1)]
        refine Finset.card_le_card_of_injOn (fun ℓ ↦ (ℓ - ℓ₀) / r) (fun ℓ hℓ ↦ ?_)
          (fun ℓ₁ hℓ₁ ↦ fun ℓ₂ hℓ₂ heq ↦ ?_)
        · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hℓ
          rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
          exact Nat.div_le_div_right ((Nat.sub_le _ _).trans hℓ.1.2)
        · rw [Finset.mem_coe] at hℓ₁ hℓ₂
          have h1_le : ℓ₀ ≤ ℓ₁ := L_s.min'_le ℓ₁ hℓ₁; have h2_le : ℓ₀ ≤ ℓ₂ := L_s.min'_le ℓ₂ hℓ₂
          have hdvd_sub : ∀ {ℓ}, ℓ ∈ L_s → ℓ₀ ≤ ℓ → r ∣ ℓ - ℓ₀ := fun {ℓ} hℓ hle ↦ by
            have hdvdZ : (r : ℤ) ∣ b * ((ℓ : ℤ) - (ℓ₀ : ℤ)) := by
              rw [show b * ((ℓ : ℤ) - (ℓ₀ : ℤ)) = (s + b * (ℓ : ℤ)) - (s + b * (ℓ₀ : ℤ)) by ring]
              exact dvd_sub (Finset.mem_filter.mp hℓ).2 hℓ₀_mem.2
            have hrZ : (r : ℤ) ∣ ((ℓ - ℓ₀ : ℕ) : ℤ) := by
              rw [Nat.cast_sub hle]; exact hcop.symm.dvd_of_dvd_mul_left hdvdZ
            exact_mod_cast Int.natCast_dvd_natCast.mp hrZ
          dsimp only at heq
          have hsub_eq : ℓ₁ - ℓ₀ = ℓ₂ - ℓ₀ := by
            calc ℓ₁ - ℓ₀ = r * ((ℓ₁ - ℓ₀) / r) := (Nat.mul_div_cancel' (hdvd_sub hℓ₁ h1_le)).symm
              _ = r * ((ℓ₂ - ℓ₀) / r) := by rw [heq]
              _ = ℓ₂ - ℓ₀ := Nat.mul_div_cancel' (hdvd_sub hℓ₂ h2_le)
          omega
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
      calc (L_s.card : ℝ) ≤ (⌊2 * P ^ 2 * M⌋₊ / r : ℕ) + 1 := by exact_mod_cast hcard_nat
        _ ≤ (⌊2 * P ^ 2 * M⌋₊ : ℝ) / r + 1 := by gcongr; exact Nat.cast_div_le
        _ ≤ (2 * P ^ 2 * M) / r + 1 := by gcongr; exact Nat.floor_le (by positivity)
        _ = 1 + 2 * P ^ 2 * M / r := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp only [hne, Finset.card_empty, Nat.cast_zero]; positivity
  calc (T_s.card : ℝ) = ∑ ℓ ∈ L_s, ((T_s.filter (fun t ↦ t.2 * t.1.1 * t.1.2 = ℓ)).card : ℝ) := hfib
    _ ≤ ∑ _ℓ ∈ L_s, (4 * logScale N ^ 2 / Real.log P ^ 2) := Finset.sum_le_sum hR_bd
    _ = (L_s.card : ℝ) * (4 * logScale N ^ 2 / Real.log P ^ 2) := by simp
    _ ≤ (1 + 2 * P ^ 2 * M / r) * (4 * logScale N ^ 2 / Real.log P ^ 2) :=
        mul_le_mul_of_nonneg_right hLs_bd (by positivity)
    _ = (4 * logScale N ^ 2 / Real.log P ^ 2) * (1 + 2 * P ^ 2 * M / r) := by ring

private lemma sieve_offDiag_nonzero_bound {c N Q D P : ℝ} {b : ℤ} {r H : ℕ} {α β : ℝ}
    {c_h : ℤ → ℝ} (hc : 0 < c)
    (hN2 : 2 ≤ N) (hP3 : 3 ≤ P) (hPN : P ≤ Real.sqrt N) (hQ2 : 2 ≤ Q)
    (hQN : Q ≤ Real.sqrt N / 64) (hrQ : Q < (r : ℝ)) (hrNQ : (r : ℝ) ≤ N / Q)
    (hα : α = (b : ℝ) / r + β) (hβ : |β| ≤ Q / ((r : ℝ) * N)) (hcop : IsCoprime b (r : ℤ))
    (hD2_lo : N / Q ≤ D ^ 2) (hD2_ge1 : 1 ≤ D ^ 2) (hH_le : (H : ℝ) ≤ (N / D ^ 2) / 2)
    (hA_lb : (c / 2) * P / Real.log P ≤ ((sievePrimeSet P r).card : ℝ))
    (hc_sym : ∀ h, c_h (-h) = c_h h)
    (hc_bd : ∀ h, 0 ≤ c_h h ∧ c_h h ≤ 12 * logScale N) :
    ‖(4 / ((sievePrimeSet P r).card : ℂ) ^ 2) *
        ∑ pp ∈ (sievePrimeSet P r ×ˢ sievePrimeSet P r).filter (fun q ↦ q.1 ≠ q.2),
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (· ≠ 0),
            (c_h h : ℂ) * ∑ k ∈ Finset.Ioc ⌊D ^ 2⌋₊ ⌊4 * D ^ 2⌋₊,
              (quadProdChar pp.1 pp.2 k : ℂ) * CircleMethod.stdExp ((h : ℝ) * (α * k))‖ ≤
      (18432 * (1 + 4 * Real.pi) / c ^ 2) * logScale N ^ 4 *
        ((r : ℝ) / P + P * (N / D ^ 2)) := by
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) < r := by linarith
    exact_mod_cast Nat.succ_le_of_lt (show 0 < r by exact_mod_cast (by linarith : (0 : ℝ) < r))
  have hP_pos : 0 < P := by linarith
  have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith)
  have hA_pos : (0 : ℝ) < (sievePrimeSet P r).card :=
    lt_of_lt_of_le (by positivity) hA_lb
  set PP : Finset (ℕ × ℕ) := (sievePrimeSet P r ×ˢ sievePrimeSet P r).filter (fun q ↦ q.1 ≠ q.2)
  set I_k : Finset ℕ := Finset.Ioc ⌊D ^ 2⌋₊ ⌊4 * D ^ 2⌋₊
  have hT_sym : ∀ pp ∈ PP, ‖∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (· ≠ 0),
      (c_h h : ℂ) * ∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ) *
        CircleMethod.stdExp ((h : ℝ) * (α * k))‖ ≤
      2 * (12 * logScale N) * ∑ h ∈ Finset.Icc 1 H,
        ‖∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ) * CircleMethod.stdExp (α * h * k)‖ := by
    intro pp _
    have hsplit : (Finset.Icc (-(H : ℤ)) H).filter (· ≠ 0) =
        Finset.Icc (1 : ℤ) H ∪ Finset.Icc (-(H : ℤ)) (-1) := by
      ext h; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (1 : ℤ) H) (Finset.Icc (-(H : ℤ)) (-1)) := by
      rw [Finset.disjoint_left]; intro h h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hpos_sum : ∑ h ∈ Finset.Icc (1 : ℤ) H, (c_h h : ℂ) * ∑ k ∈ I_k,
          (quadProdChar pp.1 pp.2 k : ℂ) * CircleMethod.stdExp ((h : ℝ) * (α * k)) =
        ∑ h ∈ Finset.Icc 1 H, (c_h h : ℂ) * ∑ k ∈ I_k,
          (quadProdChar pp.1 pp.2 k : ℂ) * CircleMethod.stdExp (α * h * k) :=
      Finset.sum_nbij' Int.toNat (Nat.cast : ℕ → ℤ)
        (fun h hh ↦ by rw [Finset.mem_Icc] at hh ⊢; omega)
        (fun h hh ↦ by rw [Finset.mem_Icc] at hh ⊢; omega)
        (fun h hh ↦ by rw [Finset.mem_Icc] at hh; exact Int.toNat_of_nonneg (by omega))
        (fun h _ ↦ Int.toNat_natCast h)
        fun h hh ↦ by
          rw [Finset.mem_Icc] at hh
          have hcastZ : h = (h.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
          have hcast : (h : ℝ) = ((h.toNat : ℕ) : ℝ) := by exact_mod_cast hcastZ
          rw [← hcastZ]; congr 1
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [hcast]; congr 1; exact congrArg CircleMethod.stdExp (by ring)
    have hneg_sum : ∑ h ∈ Finset.Icc (-(H : ℤ)) (-1), (c_h h : ℂ) * ∑ k ∈ I_k,
          (quadProdChar pp.1 pp.2 k : ℂ) * CircleMethod.stdExp ((h : ℝ) * (α * k)) =
        ∑ h ∈ Finset.Icc 1 H, (c_h h : ℂ) * ∑ k ∈ I_k,
          (quadProdChar pp.1 pp.2 k : ℂ) * CircleMethod.stdExp (-(α * h * k)) := by
      refine Finset.sum_nbij' (fun h : ℤ ↦ (-h).toNat) (fun h : ℕ ↦ -(h : ℤ))
        (fun h hh ↦ by rw [Finset.mem_Icc] at hh ⊢; omega)
        (fun h hh ↦ by rw [Finset.mem_Icc] at hh ⊢; omega)
        (fun h hh ↦ by rw [Finset.mem_Icc] at hh; omega)
        (fun _ _ ↦ by omega) fun h hh ↦ ?_
      rw [Finset.mem_Icc] at hh
      have hneg : h = -((-h).toNat : ℤ) := by omega
      have hch : c_h h = c_h (((-h).toNat : ℕ) : ℤ) := by
        calc c_h h = c_h (-((-h).toNat : ℤ)) := by rw [← hneg]
          _ = c_h (((-h).toNat : ℕ) : ℤ) := hc_sym _
      rw [hch]; congr 1
      have hcast : (h : ℝ) = -(((-h).toNat : ℕ) : ℝ) := by exact_mod_cast hneg
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [hcast]; congr 1; exact congrArg CircleMethod.stdExp (by ring)
    rw [hsplit, Finset.sum_union hdisj, hpos_sum, hneg_sum, ← Finset.sum_add_distrib]
    calc ‖∑ h ∈ Finset.Icc 1 H, _‖ ≤ ∑ h ∈ Finset.Icc 1 H, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ Finset.Icc 1 H, (2 * (12 * logScale N)) *
            ‖∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ) * CircleMethod.stdExp (α * h * k)‖ := by
          refine Finset.sum_le_sum fun h _ ↦ ?_
          have hconj : ∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ) *
                CircleMethod.stdExp (-(α * h * k)) =
              star (∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ) *
                CircleMethod.stdExp (α * h * k)) := by
            rw [star_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [star_mul, CircleMethod.star_stdExp, star_intCast, mul_comm]
          have hnorm_conj : ‖∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ) *
                CircleMethod.stdExp (-(α * h * k))‖ =
              ‖∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ) * CircleMethod.stdExp (α * h * k)‖ := by
            rw [hconj, norm_star]
          calc ‖(c_h h : ℂ) * ∑ k ∈ I_k, _ + (c_h h : ℂ) * ∑ k ∈ I_k, _‖
              ≤ ‖(c_h h : ℂ) * ∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ) *
                    CircleMethod.stdExp (α * h * k)‖ +
                  ‖(c_h h : ℂ) * ∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ) *
                    CircleMethod.stdExp (-(α * h * k))‖ := norm_add_le _ _
            _ = 2 * c_h h * ‖∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ) *
                    CircleMethod.stdExp (α * h * k)‖ := by
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (hc_bd h).1, hnorm_conj]; ring
            _ ≤ (2 * (12 * logScale N)) * ‖∑ k ∈ I_k, _‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hc_bd h).2 (by norm_num)) (norm_nonneg _)
      _ = 2 * (12 * logScale N) * ∑ h ∈ Finset.Icc 1 H,
            ‖∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ) * CircleMethod.stdExp (α * h * k)‖ := by
          rw [Finset.mul_sum]
  set S_all : Finset ℤ := (Finset.Icc (-(⌊2 * P ^ 2 * r⌋₊ : ℤ)) ⌊2 * P ^ 2 * r⌋₊).filter (· ≠ 0)
  set T_set : Finset ((ℕ × ℕ) × ℕ) := PP ×ˢ Finset.Icc 1 H
  have htriple_sum :
      ∑ pp ∈ PP, ∑ h ∈ Finset.Icc 1 H,
          ‖∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ) * CircleMethod.stdExp (α * h * k)‖ ≤
        (1 + 4 * Real.pi) * (r : ℝ) * P *
          ∑ s ∈ S_all, (1 / |(s : ℝ)|) *
            ((T_set.filter
              (fun t ↦ (r : ℤ) ∣ s + b * ((t.2 * t.1.1 * t.1.2 : ℕ) : ℤ))).card : ℝ) := by
    calc ∑ pp ∈ PP, ∑ h ∈ Finset.Icc 1 H, _
        ≤ ∑ pp ∈ PP, ∑ h ∈ Finset.Icc 1 H,
            ((1 + 4 * Real.pi) * (r : ℝ) * P *
              ∑ s ∈ S_all, if (r : ℤ) ∣ s + b * ((h * pp.1 * pp.2 : ℕ) : ℤ)
                then (1 / |(s : ℝ)|) else 0) := by
          refine Finset.sum_le_sum fun pp hpp ↦ Finset.sum_le_sum fun h hh ↦ ?_
          have hpp_f := Finset.mem_filter.mp hpp
          have hpp_m := Finset.mem_product.mp hpp_f.1
          have hh_m := Finset.mem_Icc.mp hh
          have hs := sieve_offDiag_nonzero_single_bound hP3 hQ2 hrQ hα hβ hcop hD2_lo hD2_ge1
            hH_le hpp_m.1 hpp_m.2 hpp_f.2 hh_m.1 hh_m.2
          refine hs.trans_eq ?_
          congr 1; dsimp only [S_all]; rw [← Finset.sum_filter, Finset.filter_filter]
      _ = (1 + 4 * Real.pi) * (r : ℝ) * P *
            ∑ t ∈ T_set, ∑ s ∈ S_all,
              (if (r : ℤ) ∣ s + b * ((t.2 * t.1.1 * t.1.2 : ℕ) : ℤ)
                then (1 / |(s : ℝ)|) else 0) := by
          simp_rw [← Finset.mul_sum]; rw [← Finset.sum_product']
      _ = (1 + 4 * Real.pi) * (r : ℝ) * P *
            ∑ s ∈ S_all, (1 / |(s : ℝ)|) *
              ((T_set.filter
                (fun t ↦ (r : ℤ) ∣ s + b * ((t.2 * t.1.1 * t.1.2 : ℕ) : ℤ))).card : ℝ) := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hS_all_bd : ∑ s ∈ S_all, (1 / |(s : ℝ)|) ≤ 6 * logScale N := by
    have hlog_ge1 : 1 ≤ logScale N := one_le_logScale hN2
    have hK_le : (max 1 (⌊2 * P ^ 2 * r⌋₊ : ℝ)) ≤ (2 * N) ^ 2 := by
      have hPN2 : P ^ 2 ≤ N :=
        (pow_le_pow_left₀ hP_pos.le hPN 2).trans_eq (Real.sq_sqrt (by linarith only [hN2]))
      have hrN : (r : ℝ) ≤ N :=
        hrNQ.trans (div_le_self (by linarith only [hN2]) (by linarith only [hQ2]))
      refine max_le (by nlinarith only [hN2]) ((Nat.floor_le (by positivity)).trans ?_)
      calc 2 * P ^ 2 * (r : ℝ) ≤ 2 * N * N := by gcongr
        _ ≤ 4 * N ^ 2 := by nlinarith only [hN2]
        _ = (2 * N) ^ 2 := by ring
    have hlogK := Real.log_le_log (by positivity) hK_le
    rw [Real.log_pow, ← logScale_def] at hlogK
    have hK2 : Real.log (max 1 (⌊2 * P ^ 2 * r⌋₊ : ℝ)) ≤ 2 * logScale N := by
      simpa using hlogK
    calc ∑ s ∈ S_all, (1 / |(s : ℝ)|) ≤ 2 * (1 + Real.log (max 1 ⌊2 * P ^ 2 * r⌋₊)) :=
          sum_abs_inv_Icc_filter_ne_zero_le _
      _ ≤ 2 * (1 + 2 * logScale N) := by linarith only [hK2]
      _ ≤ 6 * logScale N := by linarith only [hlog_ge1]
  have hS_total :
      ∑ s ∈ S_all, (1 / |(s : ℝ)|) *
          ((T_set.filter (fun t ↦ (r : ℤ) ∣ s + b * ((t.2 * t.1.1 * t.1.2 : ℕ) : ℤ))).card : ℝ) ≤
        (24 * logScale N ^ 3 / Real.log P ^ 2) * (1 + 2 * P ^ 2 * (N / D ^ 2) / r) := by
    calc ∑ s ∈ S_all, _ ≤ ∑ s ∈ S_all, (1 / |(s : ℝ)|) *
            ((4 * logScale N ^ 2 / Real.log P ^ 2) * (1 + 2 * P ^ 2 * (N / D ^ 2) / r)) := by
          refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sieve_triple_count_bound s hN2 hP3 hPN hQ2 hQN hD2_lo hD2_ge1 hr1 hcop hH_le
      _ = (∑ s ∈ S_all, (1 / |(s : ℝ)|)) *
            ((4 * logScale N ^ 2 / Real.log P ^ 2) * (1 + 2 * P ^ 2 * (N / D ^ 2) / r)) := by
          rw [← Finset.sum_mul]
      _ ≤ (6 * logScale N) *
            ((4 * logScale N ^ 2 / Real.log P ^ 2) * (1 + 2 * P ^ 2 * (N / D ^ 2) / r)) :=
          mul_le_mul_of_nonneg_right hS_all_bd (by positivity)
      _ = (24 * logScale N ^ 3 / Real.log P ^ 2) * (1 + 2 * P ^ 2 * (N / D ^ 2) / r) := by ring
  have hA_sq_inv : (1 / ((sievePrimeSet P r).card : ℝ) ^ 2) * (1 / Real.log P ^ 2) ≤
      (4 / c ^ 2) / P ^ 2 := by
    have hinvA : 1 / ((sievePrimeSet P r).card : ℝ) ≤ (2 / c) * (Real.log P / P) := by
      have h1 : (c / 2) * P ≤ ((sievePrimeSet P r).card : ℝ) * Real.log P :=
        (div_le_iff₀ hlogP_pos).mp hA_lb
      rw [div_mul_div_comm, div_le_div_iff₀ hA_pos (by positivity)]
      calc 1 * (c * P) = 2 * ((c / 2) * P) := by ring
        _ ≤ 2 * (((sievePrimeSet P r).card : ℝ) * Real.log P) := by gcongr
        _ = (2 * Real.log P) * ((sievePrimeSet P r).card : ℝ) := by ring
    have hsq := pow_le_pow_left₀ (by positivity) hinvA 2
    calc (1 / ((sievePrimeSet P r).card : ℝ) ^ 2) * (1 / Real.log P ^ 2)
        = (1 / ((sievePrimeSet P r).card : ℝ)) ^ 2 * (1 / Real.log P ^ 2) := by ring
      _ ≤ ((2 / c) * (Real.log P / P)) ^ 2 * (1 / Real.log P ^ 2) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = (4 / c ^ 2) / P ^ 2 := by
          field_simp [hc.ne', hlogP_pos.ne', hP_pos.ne']; ring
  have hlogN_nn : 0 ≤ logScale N := (logScale_pos (by linarith only [hN2])).le
  calc ‖(4 / ((sievePrimeSet P r).card : ℂ) ^ 2) *
          ∑ pp ∈ PP, ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (· ≠ 0),
            (c_h h : ℂ) * ∑ k ∈ I_k,
              (quadProdChar pp.1 pp.2 k : ℂ) * CircleMethod.stdExp ((h : ℝ) * (α * k))‖
      = (4 / ((sievePrimeSet P r).card : ℝ) ^ 2) * ‖∑ pp ∈ PP, _‖ := by
        rw [norm_mul, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
    _ ≤ (4 / ((sievePrimeSet P r).card : ℝ) ^ 2) *
          (24 * logScale N * (1 + 4 * Real.pi) * (r : ℝ) * P *
            ((24 * logScale N ^ 3 / Real.log P ^ 2) * (1 + 2 * P ^ 2 * (N / D ^ 2) / r))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ‖∑ pp ∈ PP, _‖ ≤ ∑ pp ∈ PP, ‖_‖ := norm_sum_le _ _
          _ ≤ ∑ pp ∈ PP, (2 * (12 * logScale N) * ∑ h ∈ Finset.Icc 1 H,
                ‖∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ) *
                  CircleMethod.stdExp (α * h * k)‖) := Finset.sum_le_sum hT_sym
          _ = 24 * logScale N * ∑ pp ∈ PP, ∑ h ∈ Finset.Icc 1 H,
                ‖∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ) *
                  CircleMethod.stdExp (α * h * k)‖ := by
              rw [← Finset.mul_sum]; ring
          _ ≤ 24 * logScale N * ((1 + 4 * Real.pi) * (r : ℝ) * P *
                ((24 * logScale N ^ 3 / Real.log P ^ 2) * (1 + 2 * P ^ 2 * (N / D ^ 2) / r))) := by
              gcongr
              exact htriple_sum.trans (mul_le_mul_of_nonneg_left hS_total (by positivity))
          _ = 24 * logScale N * (1 + 4 * Real.pi) * (r : ℝ) * P *
                ((24 * logScale N ^ 3 / Real.log P ^ 2) * (1 + 2 * P ^ 2 * (N / D ^ 2) / r)) := by
              ring
    _ = 2304 * (1 + 4 * Real.pi) * logScale N ^ 4 * ((r : ℝ) * P) *
          ((1 / ((sievePrimeSet P r).card : ℝ) ^ 2) * (1 / Real.log P ^ 2)) *
          (1 + 2 * P ^ 2 * (N / D ^ 2) / r) := by ring
    _ ≤ 2304 * (1 + 4 * Real.pi) * logScale N ^ 4 * ((r : ℝ) * P) *
          ((4 / c ^ 2) / P ^ 2) * (1 + 2 * P ^ 2 * (N / D ^ 2) / r) := by
        gcongr
    _ = (9216 * (1 + 4 * Real.pi) / c ^ 2) * logScale N ^ 4 *
          ((r : ℝ) / P + 2 * P * (N / D ^ 2)) := by
        have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
        field_simp [hc.ne', hP_pos.ne', hr_pos.ne']; ring
    _ ≤ (9216 * (1 + 4 * Real.pi) / c ^ 2) * logScale N ^ 4 *
          (2 * ((r : ℝ) / P + P * (N / D ^ 2))) := by
        gcongr; linarith [show (0 : ℝ) ≤ (r : ℝ) / P by positivity]
    _ = (18432 * (1 + 4 * Real.pi) / c ^ 2) * logScale N ^ 4 *
          ((r : ℝ) / P + P * (N / D ^ 2)) := by
        ring

/-! ### Main square-sieve proposition (`prop:sieve`) -/

/-- **Square-sieve proposition**: there exist absolute constants $C_0 \ge 1$, $N_0 \ge 2$, and
$C > 0$ such that whenever $N \ge N_0$, $2 \le Q \le N^{1/2} / 64$, $\alpha = b/r + \beta$ with
$(b, r) = 1$, $Q < r \le N / Q$, $|\beta| \le Q / (r N)$, $N / Q \le D^2 \le Q^2$ with
$M = N / D^2$, and $C_0 L \le P \le N^{1/2}$ ($L = \log(2N)$),
$$
  \sum_{D < d \le 2D} \min\!\left(M, \frac{1}{2\|\alpha d^2\|}\right)
  \le C L^4 \left(\frac{N}{P r} + \frac{r}{P} + \frac{D^2}{P} + P M\right).
$$ -/
theorem exists_squareSieve_bound :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {N Q D P : ℝ} {b : ℤ} {r : ℕ} {α β : ℝ},
        N₀ ≤ N → 2 ≤ Q → Q ≤ Real.sqrt N / 64 →
        IsCoprime b (r : ℤ) → Q < (r : ℝ) → (r : ℝ) ≤ N / Q →
        α = (b : ℝ) / r + β → |β| ≤ Q / ((r : ℝ) * N) →
        N / Q ≤ D ^ 2 → D ^ 2 ≤ Q ^ 2 → C₀ * logScale N ≤ P → P ≤ Real.sqrt N →
        ∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊, halfDistCap (N / D ^ 2) (α * (d : ℝ) ^ 2) ≤
          C * logScale N ^ 4 * (N / (P * (r : ℝ)) + (r : ℝ) / P + D ^ 2 / P + P * (N / D ^ 2)) := by
  obtain ⟨c, hc, y₀, hy₀, hprimes⟩ := exists_card_primes_Ioc_two_mul_ge
  set C₀ : ℝ := max 1 (8 / c)
  have hC₀1 : 1 ≤ C₀ := le_max_left _ _
  have hC₀_pos : 0 < C₀ := by linarith
  obtain ⟨N₀, hN₀2, hN₀_prop⟩ := exists_const_mul_logScale_le_sqrt C₀ hC₀_pos (max y₀ 3)
  set C_diag : ℝ := 4 * (2 / c) * (1152 + 48)
  set C_zero : ℝ := 4 * 1536
  set C_off : ℝ := 4 * (18432 * (1 + 4 * Real.pi) / c ^ 2)
  refine ⟨C₀, hC₀1, N₀, hN₀2, C_diag + C_zero + C_off, by positivity, ?_⟩
  intro N Q D P b r α β hN hQ2 hQN hcop hrQ hrNQ hα hβ hD2_lo hD2_hi hPC₀ hPN
  have hN2 : 2 ≤ N := hN₀2.trans hN
  have hL1 : 1 ≤ logScale N := one_le_logScale hN2
  have hB_le : max y₀ 3 ≤ C₀ * logScale N := (hN₀_prop N hN).1
  have hy₀P : y₀ ≤ P := (le_max_left y₀ 3).trans (hB_le.trans hPC₀)
  have hP3 : 3 ≤ P := (le_max_right y₀ 3).trans (hB_le.trans hPC₀)
  have hP_pos : 0 < P := by linarith only [hP3]
  have hP_log : (8 / c) * logScale N ≤ P := by
    calc (8 / c) * logScale N ≤ C₀ * logScale N :=
          mul_le_mul_of_nonneg_right (le_max_right 1 (8 / c)) (by linarith only [hL1])
      _ ≤ P := hPC₀
  have hr1 : 1 ≤ r := by
    have h1r : (1 : ℝ) < r := by linarith only [hQ2, hrQ]
    exact_mod_cast Nat.succ_le_of_lt
      (show 0 < r by exact_mod_cast (by linarith only [h1r] : (0 : ℝ) < r))
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hrN : (r : ℝ) ≤ N :=
    hrNQ.trans (div_le_self (by linarith only [hN2]) (by linarith only [hQ2]))
  have hQ_pos : 0 < Q := by linarith only [hQ2]
  have hsqrtN_ge : 128 ≤ Real.sqrt N := by linarith only [hQ2, hQN]
  have hD2_ge1 : 1 ≤ D ^ 2 := by
    have h1 : 128 ≤ N / Q := by
      have : Q * 128 ≤ Real.sqrt N * 2 := by nlinarith only [hQ2, hQN, hsqrtN_ge]
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith only [hN2])
      rw [le_div_iff₀ hQ_pos]
      nlinarith only [this, hsq, hsqrtN_ge, hQ_pos]
    linarith only [h1, hD2_lo]
  have hM_ge1 : 1 ≤ N / D ^ 2 := by
    rw [one_le_div (by linarith only [hD2_ge1])]
    have hQ2_le : Q ^ 2 ≤ N := by
      have h64 : (64 * Q) ^ 2 ≤ N :=
        (pow_le_pow_left₀ (by positivity)
          (by linarith only [hQN] : 64 * Q ≤ Real.sqrt N) 2).trans_eq
          (Real.sq_sqrt (by linarith only [hN2]))
      nlinarith only [h64, hQ_pos]
    exact hD2_hi.trans hQ2_le
  by_cases hD0 : D ≤ 0
  · rw [Nat.floor_of_nonpos hD0, Nat.floor_of_nonpos (by linarith only [hD0]),
      Finset.Ioc_self, Finset.sum_empty]
    positivity
  · have hD_pos : 0 < D := lt_of_not_ge hD0
    have hsqrtN_le_N : Real.sqrt N ≤ N :=
      Real.sqrt_le_iff.mpr ⟨by linarith only [hN2], by nlinarith only [hN2]⟩
    have hPN_N : P ≤ N := hPN.trans hsqrtN_le_N
    have ⟨hA_lb1, hA_lb2⟩ := sievePrimeSet_card_ge hc hprimes hy₀P hP3 hP_log hPN_N hr1 hrN
    have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith only [hP3])
    have hA_pos : 0 < (sievePrimeSet P r).card := by
      have hpos : (0 : ℝ) < (sievePrimeSet P r).card :=
        lt_of_lt_of_le (div_pos (mul_pos (half_pos hc) hP_pos) hlogP_pos) hA_lb1
      exact_mod_cast hpos
    have hkappa : ∀ d ∈ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊,
        (1 / 4 : ℝ) ≤ sieveWeight P r ((d : ℤ) ^ 2) := fun d hd ↦ by
      rw [Finset.mem_Ioc] at hd
      have hd1 : 1 ≤ d := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hd.1)
      have hd_le_2D : (d : ℝ) ≤ 2 * D := (Nat.le_floor_iff (by linarith only [hD_pos])).mp hd.2
      have hD_le_Q : D ≤ Q := by nlinarith only [hD2_hi, hQ_pos, hD_pos]
      have hdN : (d : ℝ) ≤ N := by linarith only [hd_le_2D, hD_le_Q, hQN, hsqrtN_le_N]
      exact sieveWeight_sq_ge hP3 hPN_N hA_lb2 hd1 hdN
    obtain ⟨H, c_h, G, hH_le, hc_sym, hc_orig, hG_sum, hG_nn, hG_maj⟩ :=
      exists_trigPoly_majorant hM_ge1
    have hM_le_N : N / D ^ 2 ≤ N := div_le_self (by linarith only [hN2]) hD2_ge1
    have hlogM_le : Real.log (2 * (N / D ^ 2)) ≤ logScale N := by
      rw [logScale_def]
      exact Real.log_le_log (by linarith only [hM_ge1]) (by linarith only [hM_le_N])
    have hc_bd : ∀ h, 0 ≤ c_h h ∧ c_h h ≤ 12 * logScale N := fun h ↦
      ⟨(hc_orig h).1, (hc_orig h).2.trans (mul_le_mul_of_nonneg_left hlogM_le (by norm_num))⟩
    have hstep1 := sieve_sum_le_majorant hD_pos G hG_nn hG_maj hkappa α
    set I_k : Finset ℕ := Finset.Ioc ⌊D ^ 2⌋₊ ⌊4 * D ^ 2⌋₊
    set PP_diag : Finset (ℕ × ℕ) :=
      (sievePrimeSet P r ×ˢ sievePrimeSet P r).filter (fun q ↦ q.1 = q.2)
    set PP_off : Finset (ℕ × ℕ) :=
      (sievePrimeSet P r ×ˢ sievePrimeSet P r).filter (fun q ↦ q.1 ≠ q.2)
    have hdecomp :
        4 * ∑ k ∈ I_k, sieveWeight P r k * G (α * k) =
          (4 / ((sievePrimeSet P r).card : ℝ) ^ 2) *
            ∑ pp ∈ PP_diag, ∑ k ∈ I_k,
              (jacobiSym k pp.1 : ℝ) * (jacobiSym k pp.2 : ℝ) * G (α * k) +
          (4 / ((sievePrimeSet P r).card : ℝ) ^ 2) *
            ∑ pp ∈ PP_off, ∑ k ∈ I_k,
              (quadProdChar pp.1 pp.2 k : ℝ) * G (α * k) := by
      have hexp : ∀ k ∈ I_k, sieveWeight P r k * G (α * k) =
          (1 / ((sievePrimeSet P r).card : ℝ) ^ 2) *
            ∑ pp ∈ sievePrimeSet P r ×ˢ sievePrimeSet P r,
              (jacobiSym k pp.1 : ℝ) * (jacobiSym k pp.2 : ℝ) * G (α * k) := fun k _ ↦ by
        rw [sieveWeight_def, sq (∑ p ∈ sievePrimeSet P r, (jacobiSym k p : ℝ)),
          Finset.sum_mul_sum, mul_assoc]
        congr 1; simp_rw [Finset.sum_mul]
        rw [← Finset.sum_product'
          (f := fun p p' ↦ (jacobiSym k p : ℝ) * (jacobiSym k p' : ℝ) * G (α * k))]
      rw [Finset.sum_congr rfl hexp, ← Finset.mul_sum, Finset.sum_comm (s := I_k)]
      have hpart :
          ∑ pp ∈ sievePrimeSet P r ×ˢ sievePrimeSet P r,
              ∑ k ∈ I_k, (jacobiSym k pp.1 : ℝ) * (jacobiSym k pp.2 : ℝ) * G (α * k) =
            ∑ pp ∈ PP_diag, ∑ k ∈ I_k,
                (jacobiSym k pp.1 : ℝ) * (jacobiSym k pp.2 : ℝ) * G (α * k) +
            ∑ pp ∈ PP_off, ∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℝ) * G (α * k) := by
        have hsp := Finset.sum_filter_add_sum_filter_not (sievePrimeSet P r ×ˢ sievePrimeSet P r)
          (fun q ↦ q.1 = q.2)
          (f := fun pp ↦ ∑ k ∈ I_k, (jacobiSym k pp.1 : ℝ) * (jacobiSym k pp.2 : ℝ) * G (α * k))
        rw [← hsp]; congr 1
        refine Finset.sum_congr rfl fun pp _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [quadProdChar_def]; push_cast; rfl
      rw [hpart]; ring
    have hdiag_bd :
        (4 / ((sievePrimeSet P r).card : ℝ) ^ 2) *
            ∑ pp ∈ PP_diag, ∑ k ∈ I_k,
              (jacobiSym k pp.1 : ℝ) * (jacobiSym k pp.2 : ℝ) * G (α * k) ≤
          C_diag * logScale N ^ 4 * (N / (P * r) + r / P + D ^ 2 / P) := by
      have hdiag_le : ∑ pp ∈ PP_diag, ∑ k ∈ I_k,
            (jacobiSym k pp.1 : ℝ) * (jacobiSym k pp.2 : ℝ) * G (α * k) ≤
          ((sievePrimeSet P r).card : ℝ) * ∑ k ∈ I_k, G (α * k) := by
        have hterm : ∀ pp ∈ PP_diag, ∑ k ∈ I_k,
              (jacobiSym k pp.1 : ℝ) * (jacobiSym k pp.2 : ℝ) * G (α * k) ≤
            ∑ k ∈ I_k, G (α * k) := fun pp hpp ↦ by
          rw [Finset.mem_filter] at hpp; refine Finset.sum_le_sum fun k _ ↦ ?_; rw [hpp.2]
          have hsq1 : (jacobiSym (k : ℤ) pp.2 : ℝ) * (jacobiSym (k : ℤ) pp.2 : ℝ) ≤ 1 := by
            rcases jacobiSym.trichotomy (k : ℤ) pp.2 with h | h | h <;> simp [h]
          exact mul_le_of_le_one_left (hG_nn _) hsq1
        have hcard_diag : (sievePrimeSet P r).card = PP_diag.card := by
          refine Finset.card_bij (fun p _ ↦ (p, p))
            (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hp⟩, rfl⟩)
            (fun _ _ _ _ heq ↦ (Prod.ext_iff.mp heq).1) (fun pp hpp ↦ ?_)
          rw [Finset.mem_filter, Finset.mem_product] at hpp
          exact ⟨pp.1, hpp.1.1, Prod.ext rfl hpp.2⟩
        calc ∑ pp ∈ PP_diag, _ ≤ ∑ _pp ∈ PP_diag, ∑ k ∈ I_k, G (α * k) := Finset.sum_le_sum hterm
          _ = (PP_diag.card : ℝ) * ∑ k ∈ I_k, G (α * k) := by simp
          _ = ((sievePrimeSet P r).card : ℝ) * ∑ k ∈ I_k, G (α * k) := by rw [← hcard_diag]
      have hG_bd := sieve_diag_bound hQ2 hrQ hrNQ hα hβ hcop hD2_lo hD2_ge1 hN2 hH_le
        hc_sym hc_bd hG_sum hG_nn
      have hA_inv : 1 / ((sievePrimeSet P r).card : ℝ) ≤ (2 / c) * (logScale N / P) := by
        have hlogP_le : Real.log P ≤ logScale N := by
          rw [logScale_def]
          exact Real.log_le_log (by linarith only [hP_pos]) (by linarith only [hPN_N, hP_pos])
        have hA_posR : (0 : ℝ) < (sievePrimeSet P r).card := by exact_mod_cast hA_pos
        have hA_prod : (c / 2) * P ≤ ((sievePrimeSet P r).card : ℝ) * Real.log P :=
          (div_le_iff₀ hlogP_pos).mp hA_lb1
        rw [div_mul_div_comm, div_le_div_iff₀ hA_posR (by positivity)]
        calc 1 * (c * P) = 2 * ((c / 2) * P) := by ring
          _ ≤ 2 * (((sievePrimeSet P r).card : ℝ) * Real.log P) := by gcongr
          _ ≤ 2 * (((sievePrimeSet P r).card : ℝ) * logScale N) := by gcongr
          _ = (2 * logScale N) * ((sievePrimeSet P r).card : ℝ) := by ring
      have hA_ne : ((sievePrimeSet P r).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA_pos.ne'
      have hG_bd2 : ∑ k ∈ I_k, G (α * k) ≤
          (1152 + 48) * logScale N ^ 2 * (N / r + D ^ 2 + r) := by
        have hL_le : logScale N ≤ logScale N ^ 2 := by nlinarith only [hL1]
        have hD_le : D ^ 2 ≤ N / r + D ^ 2 + r := by
          have : 0 ≤ N / r := by positivity
          linarith only [this, hr_pos]
        have h1 : 48 * logScale N * D ^ 2 ≤ 48 * logScale N ^ 2 * (N / r + D ^ 2 + r) :=
          calc 48 * logScale N * D ^ 2 ≤ 48 * logScale N ^ 2 * D ^ 2 := by gcongr
            _ ≤ 48 * logScale N ^ 2 * (N / r + D ^ 2 + r) := by gcongr
        linarith only [hG_bd, h1]
      calc (4 / ((sievePrimeSet P r).card : ℝ) ^ 2) * ∑ pp ∈ PP_diag, _
          ≤ (4 / ((sievePrimeSet P r).card : ℝ) ^ 2) *
              (((sievePrimeSet P r).card : ℝ) * ∑ k ∈ I_k, G (α * k)) :=
            mul_le_mul_of_nonneg_left hdiag_le (by positivity)
        _ = 4 * (1 / ((sievePrimeSet P r).card : ℝ)) * ∑ k ∈ I_k, G (α * k) := by
            rw [sq, div_eq_mul_inv, mul_inv, mul_assoc (4 : ℝ),
              mul_assoc ((sievePrimeSet P r).card : ℝ)⁻¹, inv_mul_cancel_left₀ hA_ne]; ring
        _ ≤ 4 * ((2 / c) * (logScale N / P)) *
              ((1152 + 48) * logScale N ^ 2 * (N / r + D ^ 2 + r)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hA_inv (by norm_num)) hG_bd2
              (Finset.sum_nonneg fun _ _ ↦ hG_nn _) (by positivity)
        _ = C_diag * logScale N ^ 3 * (N / (P * r) + r / P + D ^ 2 / P) := by
            dsimp [C_diag]; field_simp [hc.ne', hP_pos.ne', hr_pos.ne']; ring
        _ ≤ C_diag * logScale N ^ 4 * (N / (P * r) + r / P + D ^ 2 / P) := by
            have hL34 : logScale N ^ 3 ≤ logScale N ^ 4 := by
              have : 0 ≤ logScale N ^ 3 := by positivity
              nlinarith only [hL1, this]
            gcongr
    have hoff_eq :
        (((4 / ((sievePrimeSet P r).card : ℝ) ^ 2) *
            ∑ pp ∈ PP_off, ∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℝ) * G (α * k) : ℝ) : ℂ) =
          (4 * (c_h 0 : ℂ) / ((sievePrimeSet P r).card : ℂ) ^ 2) *
            ∑ pp ∈ PP_off, ∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ) +
          (4 / ((sievePrimeSet P r).card : ℂ) ^ 2) *
            ∑ pp ∈ PP_off, ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (· ≠ 0),
              (c_h h : ℂ) * ∑ k ∈ I_k,
                (quadProdChar pp.1 pp.2 k : ℂ) * CircleMethod.stdExp ((h : ℝ) * (α * k)) := by
      have hG_split : ∀ pp ∈ PP_off,
          ∑ k ∈ I_k, ((quadProdChar pp.1 pp.2 k : ℂ) * (G (α * k) : ℂ)) =
            (c_h 0 : ℂ) * ∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ) +
              ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (· ≠ 0),
                (c_h h : ℂ) * ∑ k ∈ I_k,
                  (quadProdChar pp.1 pp.2 k : ℂ) * CircleMethod.stdExp ((h : ℝ) * (α * k)) := by
        intro pp _
        let term : ℤ → ℂ := fun h ↦ (c_h h : ℂ) *
          ∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℂ) * CircleMethod.stdExp ((h : ℝ) * (α * k))
        have hstep_sum :
            ∑ k ∈ I_k, ((quadProdChar pp.1 pp.2 k : ℂ) * (G (α * k) : ℂ)) =
              ∑ h ∈ Finset.Icc (-(H : ℤ)) H, term h := by
          simp_rw [hG_sum, Finset.mul_sum, Finset.sum_comm (s := I_k)]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          dsimp [term]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) H := by simp only [Finset.mem_Icc]; omega
        have herase : (Finset.Icc (-(H : ℤ)) H).erase 0 =
            (Finset.Icc (-(H : ℤ)) H).filter (· ≠ 0) := by
          ext h; simp only [Finset.mem_erase, Finset.mem_filter, ne_eq]; tauto
        rw [hstep_sum, ← Finset.add_sum_erase (Finset.Icc (-(H : ℤ)) H) term h0_mem, herase]
        simp [term]
      push_cast
      rw [Finset.sum_congr rfl hG_split, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]; ring
    have hoff_bd :
        (4 / ((sievePrimeSet P r).card : ℝ) ^ 2) *
            ∑ pp ∈ PP_off, ∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℝ) * G (α * k) ≤
          (C_zero + C_off) * logScale N ^ 4 * (r / P + P * (N / D ^ 2)) := by
      have hnorm_eq :
          (4 / ((sievePrimeSet P r).card : ℝ) ^ 2) *
              ∑ pp ∈ PP_off, ∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℝ) * G (α * k) ≤
            ‖(((4 / ((sievePrimeSet P r).card : ℝ) ^ 2) *
              ∑ pp ∈ PP_off, ∑ k ∈ I_k, (quadProdChar pp.1 pp.2 k : ℝ) * G (α * k) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
      have hzero := sieve_offDiag_zero_bound (D := D) hN2 hP3 hPN (hc_bd 0) hA_pos
      have hnonzero := sieve_offDiag_nonzero_bound hc hN2 hP3 hPN hQ2 hQN hrQ hrNQ hα hβ
        hcop hD2_lo hD2_ge1 hH_le hA_lb1 hc_sym hc_bd
      have hzero' : 1536 * P * logScale N ^ 2 ≤ C_zero * logScale N ^ 4 * (P * (N / D ^ 2)) := by
        have hL24 : logScale N ^ 2 ≤ logScale N ^ 4 := by
          have h1L2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
          have hL2_nn : 0 ≤ logScale N ^ 2 := by positivity
          calc logScale N ^ 2 ≤ logScale N ^ 2 * logScale N ^ 2 :=
                le_mul_of_one_le_right hL2_nn h1L2
            _ = logScale N ^ 4 := by ring
        have hP_le_PM : P ≤ P * (N / D ^ 2) := le_mul_of_one_le_right hP_pos.le hM_ge1
        calc 1536 * P * logScale N ^ 2 ≤ 1536 * (P * (N / D ^ 2)) * logScale N ^ 4 := by gcongr
          _ ≤ C_zero * logScale N ^ 4 * (P * (N / D ^ 2)) := by
              dsimp [C_zero]; linarith [show 0 ≤ logScale N ^ 4 * (P * (N / D ^ 2)) by positivity]
      have hnonzero' : (18432 * (1 + 4 * Real.pi) / c ^ 2) * logScale N ^ 4 *
            (r / P + P * (N / D ^ 2)) ≤ C_off * logScale N ^ 4 * (r / P + P * (N / D ^ 2)) := by
        dsimp [C_off]; rw [mul_assoc 4, mul_assoc 4]
        exact le_mul_of_one_le_left (by positivity) (by norm_num)
      have hzero'' : C_zero * logScale N ^ 4 * (P * (N / D ^ 2)) ≤
          C_zero * logScale N ^ 4 * (r / P + P * (N / D ^ 2)) := by
        gcongr; linarith [show (0 : ℝ) ≤ r / P by positivity]
      calc _ ≤ ‖(_ : ℂ)‖ := hnorm_eq
        _ ≤ ‖(4 * (c_h 0 : ℂ) / ((sievePrimeSet P r).card : ℂ) ^ 2) * _‖ +
              ‖(4 / ((sievePrimeSet P r).card : ℂ) ^ 2) * _‖ := by
            rw [hoff_eq]; exact norm_add_le _ _
        _ ≤ 1536 * P * logScale N ^ 2 +
              (18432 * (1 + 4 * Real.pi) / c ^ 2) * logScale N ^ 4 * (r / P + P * (N / D ^ 2)) :=
            add_le_add hzero hnonzero
        _ ≤ C_zero * logScale N ^ 4 * (r / P + P * (N / D ^ 2)) +
              C_off * logScale N ^ 4 * (r / P + P * (N / D ^ 2)) :=
            add_le_add (hzero'.trans hzero'') hnonzero'
        _ = (C_zero + C_off) * logScale N ^ 4 * (r / P + P * (N / D ^ 2)) := by ring
    have hdiag_ext : C_diag * logScale N ^ 4 * (N / (P * r) + r / P + D ^ 2 / P) ≤
        C_diag * logScale N ^ 4 * (N / (P * r) + r / P + D ^ 2 / P + P * (N / D ^ 2)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    have hoff_ext : (C_zero + C_off) * logScale N ^ 4 * (r / P + P * (N / D ^ 2)) ≤
        (C_zero + C_off) * logScale N ^ 4 *
          (N / (P * r) + r / P + D ^ 2 / P + P * (N / D ^ 2)) := by
      have h1 : 0 ≤ N / (P * r) := by positivity
      have h2 : 0 ≤ D ^ 2 / P := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by positivity)
    calc ∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊, halfDistCap (N / D ^ 2) (α * (d : ℝ) ^ 2)
        ≤ 4 * ∑ k ∈ I_k, sieveWeight P r k * G (α * k) := hstep1
      _ = (4 / ((sievePrimeSet P r).card : ℝ) ^ 2) * ∑ pp ∈ PP_diag, _ +
            (4 / ((sievePrimeSet P r).card : ℝ) ^ 2) * ∑ pp ∈ PP_off, _ := hdecomp
      _ ≤ C_diag * logScale N ^ 4 * (N / (P * r) + r / P + D ^ 2 / P + P * (N / D ^ 2)) +
            (C_zero + C_off) * logScale N ^ 4 *
              (N / (P * r) + r / P + D ^ 2 / P + P * (N / D ^ 2)) :=
          add_le_add (hdiag_bd.trans hdiag_ext) (hoff_bd.trans hoff_ext)
      _ = (C_diag + C_zero + C_off) * logScale N ^ 4 *
            (N / (P * r) + r / P + D ^ 2 / P + P * (N / D ^ 2)) := by ring

end Papers.arxiv_2609_03961
