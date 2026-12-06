module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Wenqiang Xu, "Escaping Chaos in Random
   Multiplicative Functions", arXiv:2605.21737, https://arxiv.org/abs/2605.21737. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21737.Defs
public import Papers.arxiv_2605_21737.PrimeShells

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors

/-!
# Smooth-Number Divisor Bounds and Same-Shell Four-Tuple Counting

This module establishes analytic number theory bounds for same-shell multiplicative four-tuples in
Max Wenqiang Xu's *Escaping Chaos in Random Multiplicative Functions* (`arXiv:2605.21737`):

1. Elementary divisor-sum and inverse-square tail bounds:
   - `sum_inv_sq_Icc_le`: $\sum_{n=M+1}^N \frac{1}{n^2} \le \frac{1}{M}$ for $M \ge 1$.
   - `sum_card_divisors_Icc_le`: $\sum_{n=1}^N d(n) \le N (1 + \log N)$ for $N \ge 1$.
2. Finite-product Rankin bound for smooth numbers weighted by $d(n)$:
   - `sum_divisors_smooth_le`: for $N \ge 1$, $M \ge 2$, $\sigma \in [3/4, 1)$ with
     $M^{1 - \sigma} \le 2$,
     $\sum_{\substack{1 \le n \le N \\ P^+(n) \le M}} d(n) \le N^\sigma \exp(16 (1 + \log M))$.
3. Prime-shell size and Soundararajan–Xu four-tuple counting bounds:
   - `eventually_primeShell_card_le`: eventually $|S(N, j)| \le N \exp(-(\log N)^{1/3} / 2)$
     uniformly in $j$.
   - `eventually_sameShellLind_count_le`: eventually the same-shell 4-tuple count
     `sameShellLindCount N` is at most $2 N^2 \exp(-(\log N)^{1/3} / 2)$.

## Main declarations

- `Papers.arxiv_2605_21737.sum_inv_sq_Icc_le`
- `Papers.arxiv_2605_21737.sum_card_divisors_Icc_le`
- `Papers.arxiv_2605_21737.sum_divisors_smooth_le`
- `Papers.arxiv_2605_21737.eventually_primeShell_card_le`
- `Papers.arxiv_2605_21737.sameShellLindCount`
- `Papers.arxiv_2605_21737.eventually_sameShellLind_count_le`

## Source correspondence

Corresponds to Section 2 (Proof of Theorem 2: Soundararajan–Xu same-shell four-tuple counting
bound cited for `\label{eqn: concentration 2}`, `main.tex:272-276`) of `arXiv:2605.21737`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter Real SteinhausMultiplicative
open scoped BigOperators Topology

namespace Papers.arxiv_2605_21737

/-! ### 1. Telescoping and Divisor Sum Bounds -/

/-- Elementary telescoping bound $\sum_{n=M+1}^N \frac{1}{n^2} \le \frac{1}{M}$ for $M \ge 1$.
-/
theorem sum_inv_sq_Icc_le {M N : ℕ} (hM : 1 ≤ M) :
    (∑ n ∈ Finset.Icc (M + 1) N, ((n : ℝ) ^ 2)⁻¹) ≤ (M : ℝ)⁻¹ := by
  by_cases hMN : N < M + 1
  · have h_empty : Finset.Icc (M + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h_empty, Finset.sum_empty]
    positivity
  · have hle_N : M + 1 ≤ N := by omega
    have hstep : ∀ n ∈ Finset.Icc (M + 1) N,
        ((n : ℝ) ^ 2)⁻¹ ≤ ((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ := fun n hn ↦ by
      have hn1 : M + 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn2 : 2 ≤ n := by omega
      have h_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hn_pos : (0 : ℝ) < n := by positivity
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
      rw [h_eq, inv_sub_inv hn1_pos.ne' hn_pos.ne']
      have hnum : (n : ℝ) - ((n : ℝ) - 1) = 1 := by ring
      rw [hnum, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc ∑ n ∈ Finset.Icc (M + 1) N, ((n : ℝ) ^ 2)⁻¹
        ≤ ∑ n ∈ Finset.Icc (M + 1) N, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) :=
          Finset.sum_le_sum hstep
      _ = (M : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
          clear hstep hMN
          induction N, hle_N using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            rw [Finset.sum_Icc_succ_top (by omega), ih]
            simp only [Nat.add_sub_cancel]
            ring
      _ ≤ (M : ℝ)⁻¹ := sub_le_self _ (by positivity)

/-- Elementary Dirichlet bound $\sum_{n=1}^N d(n) \le N (1 + \log N)$ for $N \ge 1$. -/
theorem sum_card_divisors_Icc_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)) ≤ (N : ℝ) * (1 + Real.log N) := by
  have hswap : (∑ n ∈ Finset.Icc 1 N, n.divisors.card) =
      ∑ d ∈ Finset.Icc 1 N, ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n)).card := by
    have hcard : ∀ n ∈ Finset.Icc 1 N,
        n.divisors.card = ∑ d ∈ Finset.Icc 1 N, if d ∣ n then 1 else 0 := fun n hn ↦ by
      have hn_pos : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hfilt : (Finset.Icc 1 N).filter (fun d ↦ d ∣ n) = n.divisors := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        refine ⟨fun ⟨⟨_, _⟩, hd⟩ ↦ ⟨hd, by omega⟩, fun ⟨hd, _⟩ ↦ ⟨⟨?_, ?_⟩, hd⟩⟩
        · exact Nat.pos_of_dvd_of_pos hd (by omega)
        · exact (Nat.le_of_dvd (by omega) hd).trans (Finset.mem_Icc.mp hn).2
      rw [← hfilt, Finset.card_filter]
    rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.card_filter]
  have hswap_real : (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)) =
      ∑ d ∈ Finset.Icc 1 N, (((Finset.Icc 1 N).filter (fun n ↦ d ∣ n)).card : ℝ) := by
    exact_mod_cast hswap
  rw [hswap_real]
  have hmult_le : ∀ d ∈ Finset.Icc 1 N,
      (((Finset.Icc 1 N).filter (fun n ↦ d ∣ n)).card : ℝ) ≤ (N : ℝ) / d := fun d hd ↦ by
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have him : (Finset.Icc 1 N).filter (fun n ↦ d ∣ n) ⊆
        (Finset.Icc 1 (N / d)).image (fun k ↦ d * k) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn.2 with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this
        omega
      have hk_le : k ≤ N / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith [hn.1.2])
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk_le⟩, rfl⟩
    have hcard_le : ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n)).card ≤ N / d :=
      (Finset.card_le_card him).trans (Finset.card_image_le.trans (by
        rw [Nat.card_Icc, Nat.add_sub_cancel]))
    have hreal : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self N d
    exact (Nat.cast_le.mpr hcard_le).trans hreal
  have hinv_le : (∑ d ∈ Finset.Icc 1 N, (d : ℝ)⁻¹) ≤ 1 + Real.log N :=
    (Nat.sum_Icc_inv_le_log_add_one hN).trans_eq (add_comm _ _)
  calc ∑ d ∈ Finset.Icc 1 N, (((Finset.Icc 1 N).filter (fun n ↦ d ∣ n)).card : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 N, (N : ℝ) / d := Finset.sum_le_sum hmult_le
    _ = (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (d : ℝ)⁻¹ := by
        simp_rw [div_eq_mul_inv, Finset.mul_sum]
    _ ≤ (N : ℝ) * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)

/-! ### 2. Finite-Product Rankin Smooth-Number Bound -/

private lemma prod_rpow_eq_rpow_prod {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (r : ℝ) :
    (∏ i ∈ s, g i) ^ r = ∏ i ∈ s, (g i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hg i (Finset.mem_insert_self i s))
        (Finset.prod_nonneg fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

private lemma sum_succ_mul_pow_le_inv_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ e ∈ Finset.range (N + 1), ((e + 1 : ℕ) : ℝ) * r ^ e) ≤ (1 - r)⁻¹ ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h_step1 : (1 - r) * (∑ e ∈ Finset.range (N + 1), ((e + 1 : ℕ) : ℝ) * r ^ e) ≤
      ∑ e ∈ Finset.range (N + 1), r ^ e := by
    have h_diff : (1 - r) * (∑ e ∈ Finset.range (N + 1), ((e + 1 : ℕ) : ℝ) * r ^ e) =
        (∑ e ∈ Finset.range (N + 1), r ^ e) - ((N + 1 : ℕ) : ℝ) * r ^ (N + 1) := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun e ↦ r ^ e) (n := k + 1),
          mul_add, ih]
        push_cast
        ring
    rw [h_diff]
    have hnn : 0 ≤ ((N + 1 : ℕ) : ℝ) * r ^ (N + 1) := by positivity
    linarith
  have h_geom : (∑ e ∈ Finset.range (N + 1), r ^ e) ≤ (1 - r)⁻¹ := by
    rw [geom_sum_eq hr1.ne]
    have hnum : 1 - r ^ (N + 1) ≤ 1 := by
      have := pow_nonneg hr0 (N + 1)
      linarith
    calc (r ^ (N + 1) - 1) / (r - 1)
        = (1 - r ^ (N + 1)) / (1 - r) := by
          rw [← neg_div_neg_eq]; ring_nf
      _ ≤ 1 / (1 - r) := by gcongr
      _ = (1 - r)⁻¹ := one_div _
  calc ∑ e ∈ Finset.range (N + 1), ((e + 1 : ℕ) : ℝ) * r ^ e
      = (1 - r)⁻¹ * ((1 - r) * ∑ e ∈ Finset.range (N + 1), ((e + 1 : ℕ) : ℝ) * r ^ e) := by
        field_simp [h1r.ne']
    _ ≤ (1 - r)⁻¹ * ∑ e ∈ Finset.range (N + 1), r ^ e :=
        mul_le_mul_of_nonneg_left h_step1 (inv_nonneg.mpr h1r.le)
    _ ≤ (1 - r)⁻¹ * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left h_geom (inv_nonneg.mpr h1r.le)
    _ = (1 - r)⁻¹ ^ 2 := by rw [sq]

/-- Rankin smooth-number divisor bound: for $N \ge 1$, $M \ge 2$, and $\sigma \in [3/4, 1)$
with $(M : \mathbb{R})^{1 - \sigma} \le 2$,
$$\sum_{\substack{1 \le n \le N \\ P^+(n) \le M}} d(n) \le
  N^\sigma \exp\bigl(16 (1 + \log M)\bigr).$$ -/
theorem sum_divisors_smooth_le {N M : ℕ} (hN : 1 ≤ N) (hM : 2 ≤ M) {σ : ℝ}
    (hσ_lo : 3 / 4 ≤ σ) (hσ_hi : σ < 1) (hMσ : (M : ℝ) ^ (1 - σ) ≤ 2) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n.maxPrimeFac ≤ M), (n.divisors.card : ℝ)) ≤
      (N : ℝ) ^ σ * Real.exp (16 * (1 + Real.log M)) := by
  classical
  let S := (Finset.Icc 1 N).filter (fun n ↦ n.maxPrimeFac ≤ M)
  let P := (Finset.Icc 2 M).filter Nat.Prime
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h_n_le : ∀ n ∈ S, (n.divisors.card : ℝ) ≤ (N : ℝ) ^ σ *
      ((n.divisors.card : ℝ) * (n : ℝ) ^ (-σ)) := fun n hn ↦ by
    have hn_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hpow : (1 : ℝ) ≤ (N : ℝ) ^ σ * (n : ℝ) ^ (-σ) := by
      rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, ← Real.div_rpow hN_pos.le hn_pos.le]
      exact Real.one_le_rpow ((one_le_div hn_pos).mpr (by exact_mod_cast hn_icc.2)) (by linarith)
    calc (n.divisors.card : ℝ) = (n.divisors.card : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n.divisors.card : ℝ) * ((N : ℝ) ^ σ * (n : ℝ) ^ (-σ)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (N : ℝ) ^ σ * ((n.divisors.card : ℝ) * (n : ℝ) ^ (-σ)) := by ring
  have hsum_le : ∑ n ∈ S, (n.divisors.card : ℝ) ≤
      (N : ℝ) ^ σ * ∑ n ∈ S, (n.divisors.card : ℝ) * (n : ℝ) ^ (-σ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum h_n_le
  let F : ℕ → (P → Fin (N + 1)) := fun n p ↦
    ⟨min (n.factorization p.1) N, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hfac_zero_of_gt : ∀ n ∈ S, ∀ p : ℕ, M < p → n.factorization p = 0 := fun n hn p hpM ↦ by
    have hn_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hn_mp := (Finset.mem_filter.mp hn).2
    by_cases hp : p.Prime
    · by_contra h0
      have hdvd : p ∣ n :=
        (hp.dvd_iff_one_le_factorization (by omega)).mpr (Nat.one_le_iff_ne_zero.mpr h0)
      have := Nat.le_maxPrimeFac (by omega) hp hdvd
      omega
    · exact Nat.factorization_eq_zero_of_not_prime n hp
  have hfac_le_N : ∀ n ∈ S, ∀ p : ℕ, n.factorization p ≤ N := fun n hn p ↦ by
    have hn_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    by_cases hp : p.Prime
    · have hpow_le : p ^ n.factorization p ≤ n :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
      have h1 : n.factorization p < p ^ n.factorization p := Nat.lt_pow_self hp.one_lt
      linarith [hpow_le, h1, hn_icc.2]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; omega
  have hF_inj : Set.InjOn F (S : Set ℕ) := by
    intro a ha b hb hab
    have ha_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have hb_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    refine Nat.factorization_inj (Nat.ne_of_gt ha_icc.1) (Nat.ne_of_gt hb_icc.1) ?_
    ext p
    by_cases hp : p.Prime
    · by_cases hpM : p ≤ M
      · have hp_mem : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hpM⟩, hp⟩
        have h_eq := congrArg (fun g : P → Fin (N + 1) ↦ (g ⟨p, hp_mem⟩).1) hab
        dsimp only [F] at h_eq
        rwa [min_eq_left (hfac_le_N a ha p), min_eq_left (hfac_le_N b hb p)] at h_eq
      · rw [hfac_zero_of_gt a ha p (lt_of_not_ge hpM), hfac_zero_of_gt b hb p (lt_of_not_ge hpM)]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  let term : P → Fin (N + 1) → ℝ := fun p e ↦
    ((e.1 + 1 : ℕ) : ℝ) * ((p.1 : ℝ) ^ (-σ)) ^ e.1
  have h_prod_eq : ∀ n ∈ S,
      (n.divisors.card : ℝ) * (n : ℝ) ^ (-σ) = ∏ p : P, term p (F n p) := fun n hn ↦ by
    have hn_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hn_mp := (Finset.mem_filter.mp hn).2
    have hsub : n.primeFactors ⊆ P := fun p hp ↦ by
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      have hp_le : p ≤ M := (Nat.le_maxPrimeFac (by omega) hp_prime hp_dvd).trans hn_mp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.two_le, hp_le⟩, hp_prime⟩
    have hdiv : (n.divisors.card : ℝ) = ∏ p : P, (((F n p).1 + 1 : ℕ) : ℝ) := by
      rw [Nat.card_divisors (by omega : n ≠ 0), Nat.cast_prod]
      have hprod_P : (∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ)) =
          ∏ p ∈ P, ((n.factorization p + 1 : ℕ) : ℝ) := by
        refine Finset.prod_subset hsub fun p hp hp_not ↦ ?_
        have h0 : n.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ hp_not)
        simp [h0]
      rw [hprod_P, ← Finset.prod_coe_sort P fun p ↦ ((n.factorization p + 1 : ℕ) : ℝ)]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      dsimp only [F]
      rw [min_eq_left (hfac_le_N n hn p.1)]
    have hn_eq_prod : n = ∏ p ∈ P, p ^ n.factorization p := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)]
      rw [Finsupp.prod, Nat.support_factorization]
      exact Finset.prod_subset hsub fun p _ hp_not ↦ by
        have h0 : n.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ hp_not)
        simp [h0]
    have hrpow : (n : ℝ) ^ (-σ) = ∏ p : P, ((p.1 : ℝ) ^ (-σ)) ^ (F n p).1 := by
      conv_lhs => rw [hn_eq_prod]
      rw [Nat.cast_prod, prod_rpow_eq_rpow_prod _ _ (fun _ _ ↦ by positivity),
        ← Finset.prod_coe_sort P fun p ↦ ((p ^ n.factorization p : ℕ) : ℝ) ^ (-σ)]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      dsimp only [F]
      rw [min_eq_left (hfac_le_N n hn p.1), Nat.cast_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), mul_comm ((n.factorization p.1 : ℕ) : ℝ) (-σ),
        Real.rpow_mul_natCast (by positivity)]
    rw [hdiv, hrpow, ← Finset.prod_mul_distrib]
  have hsum_prod_le : ∑ n ∈ S, (n.divisors.card : ℝ) * (n : ℝ) ^ (-σ) ≤
      ∏ p : P, ∑ e : Fin (N + 1), term p e := by
    calc ∑ n ∈ S, (n.divisors.card : ℝ) * (n : ℝ) ^ (-σ)
        = ∑ n ∈ S, ∏ p : P, term p (F n p) := Finset.sum_congr rfl h_prod_eq
      _ = ∑ g ∈ S.image F, ∏ p : P, term p (g p) :=
          (Finset.sum_image (f := fun g : P → Fin (N + 1) ↦ ∏ p : P, term p (g p))
            fun a ha b hb h ↦ hF_inj ha hb h).symm
      _ ≤ ∑ g ∈ (Finset.univ : Finset (P → Fin (N + 1))), ∏ p : P, term p (g p) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
            Finset.prod_nonneg fun _ _ ↦ by dsimp [term]; positivity
      _ = ∏ p : P, ∑ e : Fin (N + 1), term p e := (Fintype.prod_sum term).symm
  have hfac_bound : ∀ p : P, ∑ e : Fin (N + 1), term p e ≤
      Real.exp (16 * (p.1 : ℝ)⁻¹) := fun p ↦ by
    have hp_prime : p.1.Prime := (Finset.mem_filter.mp p.2).2
    have hp_le : p.1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp p.2).1).2
    have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp_prime.two_le
    let r : ℝ := (p.1 : ℝ) ^ (-σ)
    have hr0 : 0 ≤ r := by positivity
    have hr_le : r ≤ 2 * (p.1 : ℝ)⁻¹ := by
      dsimp only [r]
      have hp_pos : (0 : ℝ) < p.1 := by positivity
      have h_eq : (p.1 : ℝ) ^ (-σ) = (p.1 : ℝ) ^ (1 - σ) * (p.1 : ℝ)⁻¹ := by
        rw [Real.rpow_sub hp_pos, Real.rpow_one, div_eq_mul_inv, Real.rpow_neg hp_pos.le]
        field_simp [hp_pos.ne']
      have hp_le_M : (p.1 : ℝ) ≤ M := by exact_mod_cast hp_le
      have hp_rpow : (p.1 : ℝ) ^ (1 - σ) ≤ (M : ℝ) ^ (1 - σ) :=
        Real.rpow_le_rpow (by positivity) hp_le_M (by linarith)
      calc (p.1 : ℝ) ^ (-σ)
          = (p.1 : ℝ) ^ (1 - σ) * (p.1 : ℝ)⁻¹ := h_eq
        _ ≤ (M : ℝ) ^ (1 - σ) * (p.1 : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hp_rpow (by positivity)
        _ ≤ 2 * (p.1 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hMσ (by positivity)
    have hr_lt_34 : r < 3 / 4 := by
      have hr_pow : r ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
        dsimp only [r]
        calc (p.1 : ℝ) ^ (-σ)
            ≤ (p.1 : ℝ) ^ (-(3 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
      have h2_lt : (2 : ℝ) ^ (-(3 / 4 : ℝ)) < 3 / 4 := by
        have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
        rw [← Real.rpow_lt_rpow_iff hpos2 (by norm_num) (by norm_num : (0 : ℝ) < 4),
          ← Real.rpow_mul (by norm_num)]
        norm_num
      exact lt_of_le_of_lt hr_pow h2_lt
    have hsum_fin : ∑ e : Fin (N + 1), term p e =
        ∑ e ∈ Finset.range (N + 1), ((e + 1 : ℕ) : ℝ) * r ^ e := by
      rw [← Fin.sum_univ_eq_sum_range]
    have h1r_pos : 0 < 1 - r := by linarith
    have hinv_le : (1 - r)⁻¹ ≤ Real.exp (4 * r) := by
      have hexp := Real.add_one_le_exp (4 * r)
      have h_lin : (1 - r)⁻¹ ≤ 1 + 4 * r := by
        rw [inv_eq_one_div, div_le_iff₀ h1r_pos]
        nlinarith [sq_nonneg r]
      linarith
    calc ∑ e : Fin (N + 1), term p e
        ≤ (1 - r)⁻¹ ^ 2 := hsum_fin ▸ sum_succ_mul_pow_le_inv_sq hr0 (by linarith) N
      _ ≤ (Real.exp (4 * r)) ^ 2 := pow_le_pow_left₀ (by positivity) hinv_le 2
      _ = Real.exp (8 * r) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (16 * (p.1 : ℝ)⁻¹) := Real.exp_le_exp.mpr (by linarith)
  have hprod_exp : (∏ p : P, ∑ e : Fin (N + 1), term p e) ≤
      Real.exp (16 * (1 + Real.log M)) := by
    calc ∏ p : P, ∑ e : Fin (N + 1), term p e
        ≤ ∏ p : P, Real.exp (16 * (p.1 : ℝ)⁻¹) :=
          Finset.prod_le_prod₀
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by dsimp only [term]; positivity)
            fun p _ ↦ hfac_bound p
      _ = Real.exp (16 * ∑ p : P, (p.1 : ℝ)⁻¹) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]
      _ ≤ Real.exp (16 * ∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          rw [Finset.sum_coe_sort P fun p ↦ (p : ℝ)⁻¹]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
          intro p hp
          have hp_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
          exact Finset.mem_Icc.mpr ⟨by omega, hp_icc.2⟩
      _ ≤ Real.exp (16 * (1 + Real.log M)) := by
          gcongr
          exact (Nat.sum_Icc_inv_le_log_add_one (by omega)).trans_eq (add_comm _ _)
  calc ∑ n ∈ S, (n.divisors.card : ℝ)
      ≤ (N : ℝ) ^ σ * ∑ n ∈ S, (n.divisors.card : ℝ) * (n : ℝ) ^ (-σ) := hsum_le
    _ ≤ (N : ℝ) ^ σ * ∏ p : P, ∑ e : Fin (N + 1), term p e :=
        mul_le_mul_of_nonneg_left hsum_prod_le (by positivity)
    _ ≤ (N : ℝ) ^ σ * Real.exp (16 * (1 + Real.log M)) :=
        mul_le_mul_of_nonneg_left hprod_exp (by positivity)

/-! ### 3. Asymptotic Prime-Shell Size and Same-Shell Four-Tuple Bounds -/

private lemma two_le_of_maxPrimeFac_eq_of_ne_aux {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hne : x ≠ y) (hmp : x.maxPrimeFac = y.maxPrimeFac) : 2 ≤ x ∧ 2 ≤ y := by
  refine ⟨?_, ?_⟩ <;> by_contra hlt <;> push Not at hlt
  · have hx1 : x = 1 := by omega
    subst hx1
    rw [Nat.maxPrimeFac_one] at hmp
    have hy1 : ¬ 1 < y := fun h ↦ by
      have := Nat.one_lt_maxPrimeFac_iff.mpr h
      omega
    exact hne (by omega)
  · have hy1 : y = 1 := by omega
    subst hy1
    rw [Nat.maxPrimeFac_one] at hmp
    have hx1 : ¬ 1 < x := fun h ↦ by
      have := Nat.one_lt_maxPrimeFac_iff.mpr h
      omega
    exact hne (by omega)

private lemma eventually_smooth_rankin_decay :
    ∀ᶠ N : ℕ in atTop,
      let Y : ℝ := Real.exp ((Real.log N) ^ (1 / 3 : ℝ))
      let M : ℕ := ⌊Y⌋₊
      let σ : ℝ := 1 - (2 * Real.log Y)⁻¹
      1 ≤ N ∧ 2 ≤ M ∧ (Y / 2 ≤ M) ∧ 3 / 4 ≤ σ ∧ σ < 1 ∧ (M : ℝ) ^ (1 - σ) ≤ 2 ∧
        (N : ℝ) ^ σ * Real.exp (16 * (1 + Real.log M)) ≤
          (N : ℝ) * Real.exp (-((Real.log N) ^ (1 / 3 : ℝ)) / 2) ∧
        (1 + Real.log N) ^ 2 * Real.exp (-((Real.log N) ^ (1 / 3 : ℝ)) / 2) ≤ 1 ∧
        (N : ℝ) ^ 2 * (1 + Real.log N) ^ 2 * (2 / Y) ≤
          (N : ℝ) ^ 2 * Real.exp (-((Real.log N) ^ (1 / 3 : ℝ)) / 2) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL13 : Tendsto (fun N : ℕ ↦ (Real.log N) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hlog
  have hY : Tendsto (fun N : ℕ ↦ Real.exp ((Real.log N) ^ (1 / 3 : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp hL13
  have hdom : ∀ᶠ N : ℕ in atTop,
      (1 / 2 : ℝ) * (Real.log N) ^ (2 / 3 : ℝ) - 16 * (1 + (Real.log N) ^ (1 / 3 : ℝ)) ≥
        (Real.log N) ^ (1 / 3 : ℝ) / 2 := by
    filter_upwards [eventually_ge_atTop 3, hL13.eventually_ge_atTop 40] with N hN3 hL
    have hnn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hL23 : (Real.log N) ^ (2 / 3 : ℝ) = ((Real.log N) ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
      norm_num
    rw [hL23]
    nlinarith
  have hlog_poly : Tendsto
      (fun N : ℕ ↦ (1 + Real.log N) ^ 2 * Real.exp (-((Real.log N) ^ (1 / 3 : ℝ)) / 2))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (1 + x ^ 3) ^ 2 / Real.exp (x / 2)) atTop (𝓝 0) := by
      have hpoly : Tendsto (fun t : ℝ ↦ (1 + (2 * t) ^ 3) ^ 2 / Real.exp t) atTop (𝓝 0) := by
        have h6 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6
        have hle : ∀ᶠ t : ℝ in atTop,
            ‖(1 + (2 * t) ^ 3) ^ 2 / Real.exp t‖ ≤ 128 * (t ^ 6 * Real.exp (-t)) := by
          filter_upwards [eventually_ge_atTop 1] with t ht
          have hexp_pos : 0 < Real.exp t := Real.exp_pos t
          rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv, ← Real.exp_neg]
          have h12 : 1 + (2 * t) ^ 3 ≤ 9 * t ^ 3 := by
            have ht3 : 1 ≤ t ^ 3 := one_le_pow₀ ht
            linarith
          calc (1 + (2 * t) ^ 3) ^ 2 * Real.exp (-t)
              ≤ (9 * t ^ 3) ^ 2 * Real.exp (-t) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h12 2)
                  (Real.exp_pos (-t)).le
            _ = 81 * (t ^ 6 * Real.exp (-t)) := by ring
            _ ≤ 128 * (t ^ 6 * Real.exp (-t)) := by
                gcongr; norm_num
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
          (Eventually.of_forall fun _ ↦ norm_nonneg _) hle ?_)
        simpa using h6.const_mul 128
      have hhalf : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * x) atTop atTop :=
        tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      exact (hpoly.comp hhalf).congr fun x ↦ by
        dsimp only [Function.comp_def, id_eq]
        ring_nf
    have hcomp := h1.comp hL13
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with N hN3
    have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hcube : ((Real.log N) ^ (1 / 3 : ℝ)) ^ 3 = Real.log N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_nn]
      norm_num
    dsimp only [Function.comp_def]
    rw [hcube, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  have hlog_half : ∀ᶠ N : ℕ in atTop,
      2 * (1 + Real.log N) ^ 2 * Real.exp (-((Real.log N) ^ (1 / 3 : ℝ)) / 2) ≤ 1 := by
    have h2_tend : Tendsto (fun N : ℕ ↦
        2 * ((1 + Real.log N) ^ 2 * Real.exp (-((Real.log N) ^ (1 / 3 : ℝ)) / 2)))
        atTop (𝓝 0) := by simpa using hlog_poly.const_mul 2
    filter_upwards [h2_tend.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with N hN
    linarith
  filter_upwards [eventually_ge_atTop 100, hL13.eventually_ge_atTop 40,
    hY.eventually_ge_atTop 10, hdom, hlog_half] with N hN100 hL40 hY10 hdom_N hhalf_N
  dsimp only
  set L : ℝ := (Real.log N) ^ (1 / 3 : ℝ)
  set Y : ℝ := Real.exp L
  set M : ℕ := ⌊Y⌋₊
  set σ : ℝ := 1 - (2 * Real.log Y)⁻¹
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL_pos : 0 < L := by linarith
  have hlogY : Real.log Y = L := Real.log_exp L
  have hM2 : 2 ≤ M := Nat.le_floor (by exact_mod_cast (by linarith : (2 : ℝ) ≤ Y))
  have hM_le_Y : (M : ℝ) ≤ Y := Nat.floor_le (by positivity)
  have hY_lt_M1 : Y < (M : ℝ) + 1 := Nat.lt_floor_add_one Y
  have hY_le_2M : Y / 2 ≤ M := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    linarith
  have hσ_lo : 3 / 4 ≤ σ := by
    dsimp only [σ]
    rw [hlogY]
    have : (2 * L)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hσ_hi : σ < 1 := by
    dsimp only [σ]
    rw [hlogY]
    have : 0 < (2 * L)⁻¹ := by positivity
    linarith
  have hMσ : (M : ℝ) ^ (1 - σ) ≤ 2 := by
    have h1σ : 1 - σ = (2 * L)⁻¹ := by dsimp only [σ]; rw [hlogY]; ring
    have hMY : (M : ℝ) ^ (1 - σ) ≤ Y ^ (1 - σ) :=
      Real.rpow_le_rpow (by positivity) hM_le_Y (by linarith)
    have hY_pow : Y ^ (1 - σ) = Real.exp (1 / 2) := by
      rw [h1σ]
      dsimp only [Y]
      rw [← Real.exp_mul]
      congr 1
      field_simp [hL_pos.ne']
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have := Real.exp_one_lt_d9
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact hMY.trans (hY_pow ▸ hexp_half)
  have hrankin_decay : (N : ℝ) ^ σ * Real.exp (16 * (1 + Real.log M)) ≤
      (N : ℝ) * Real.exp (-L / 2) := by
    have hNσ : (N : ℝ) ^ σ = (N : ℝ) * Real.exp (-(1 / 2 : ℝ) * (Real.log N) ^ (2 / 3 : ℝ)) := by
      dsimp only [σ]
      rw [hlogY, Real.rpow_sub hN_pos, Real.rpow_one, div_eq_mul_inv, Real.rpow_def_of_pos hN_pos]
      congr 1
      rw [← Real.exp_neg]
      congr 1
      have h23 : Real.log N * (2 * L)⁻¹ = (1 / 2 : ℝ) * (Real.log N) ^ (2 / 3 : ℝ) := by
        have h1 : Real.log N = L ^ 3 := by
          dsimp only [L]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]
          norm_num
        have h2 : (Real.log N) ^ (2 / 3 : ℝ) = L ^ 2 := by
          dsimp only [L]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]
          norm_num
        rw [h2, h1]
        field_simp [hL_pos.ne']
      rw [h23]
      ring
    have hlogM_le : Real.log M ≤ L := by
      rw [← hlogY]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) hM_le_Y
    rw [hNσ, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hN_pos.le
    linarith
  have hlog_le_1 : (1 + Real.log N) ^ 2 * Real.exp (-L / 2) ≤ 1 := by
    have : 0 ≤ (1 + Real.log N) ^ 2 * Real.exp (-L / 2) := by positivity
    linarith
  have hY_decay : (N : ℝ) ^ 2 * (1 + Real.log N) ^ 2 * (2 / Y) ≤
      (N : ℝ) ^ 2 * Real.exp (-L / 2) := by
    have h2Y : (2 / Y : ℝ) =
        2 * Real.exp (-L / 2) * Real.exp (-L / 2) := by
      dsimp only [Y]
      rw [div_eq_mul_inv, ← Real.exp_neg]
      have hexp_eq : Real.exp (-L) = Real.exp (-L / 2) * Real.exp (-L / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_eq]; ring
    rw [h2Y]
    have h_assoc : (N : ℝ) ^ 2 * (1 + Real.log N) ^ 2 *
        (2 * Real.exp (-L / 2) * Real.exp (-L / 2)) =
        (N : ℝ) ^ 2 * Real.exp (-L / 2) *
          (2 * (1 + Real.log N) ^ 2 * Real.exp (-L / 2)) := by ring
    rw [h_assoc]
    exact mul_le_of_le_one_right (by positivity) hhalf_N
  exact ⟨hN100.trans' (by omega), hM2, hY_le_2M, hσ_lo, hσ_hi, hMσ, hrankin_decay,
    hlog_le_1, hY_decay⟩

/-- For $N$ sufficiently large, every prime shell $S(N, j)$ has cardinality at most
$N \exp(-(\log N)^{1/3} / 2)$. -/
theorem eventually_primeShell_card_le :
    ∀ᶠ N : ℕ in atTop, ∀ j : ℕ,
      ((primeShell N j).card : ℝ) ≤
        (N : ℝ) * Real.exp (-((Real.log N) ^ (1 / 3 : ℝ)) / 2) := by
  filter_upwards [eventually_smooth_rankin_decay] with N hN j
  rcases hN with ⟨hN1, hM2, hY2M, hσ_lo, hσ_hi, hMσ, hrankin, _, hY_decay⟩
  set L : ℝ := (Real.log N) ^ (1 / 3 : ℝ)
  set Y : ℝ := Real.exp L
  set M : ℕ := ⌊Y⌋₊
  set σ : ℝ := 1 - (2 * Real.log Y)⁻¹
  by_cases hp : nthPrime j ≤ M
  · have hsub : primeShell N j ⊆ (Finset.Icc 1 N).filter (fun n ↦ n.maxPrimeFac ≤ M) := by
      intro n hn
      rw [mem_primeShell] at hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hn.2.1⟩, hn.2.2 ▸ hp⟩
    have hle_sum : ((primeShell N j).card : ℝ) ≤
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n.maxPrimeFac ≤ M), (n.divisors.card : ℝ) := by
      have h1 : ∀ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n.maxPrimeFac ≤ M),
          (1 : ℝ) ≤ (n.divisors.card : ℝ) := fun n hn ↦ by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩)
      calc ((primeShell N j).card : ℝ)
          ≤ (((Finset.Icc 1 N).filter (fun n ↦ n.maxPrimeFac ≤ M)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ = ∑ _ ∈ (Finset.Icc 1 N).filter (fun n ↦ n.maxPrimeFac ≤ M), (1 : ℝ) := by simp
        _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n.maxPrimeFac ≤ M), (n.divisors.card : ℝ) :=
            Finset.sum_le_sum h1
    exact hle_sum.trans ((sum_divisors_smooth_le hN1 hM2 hσ_lo hσ_hi hMσ).trans hrankin)
  · have hpM : M < nthPrime j := lt_of_not_ge hp
    have him : primeShell N j ⊆
        (Finset.Icc 1 (N / nthPrime j)).image (fun k ↦ nthPrime j * k) := by
      intro n hn
      rw [mem_primeShell] at hn
      have hdvd : nthPrime j ∣ n := hn.2.2 ▸ Nat.maxPrimeFac_dvd
      rcases hdvd with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this
        simp at hn
      have hk_le : k ≤ N / nthPrime j :=
        (Nat.le_div_iff_mul_le (prime_nthPrime j).pos).mpr (by linarith [hn.2.1])
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk_le⟩, rfl⟩
    have hcard_le : (primeShell N j).card ≤ N / nthPrime j :=
      (Finset.card_le_card him).trans (Finset.card_image_le.trans (by
        rw [Nat.card_Icc, Nat.add_sub_cancel]))
    have hreal : ((primeShell N j).card : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
      have hp_pos : (0 : ℝ) < nthPrime j := by exact_mod_cast (prime_nthPrime j).pos
      have hM_pos : (0 : ℝ) < M := by positivity
      have hM_le_p : (M : ℝ) ≤ nthPrime j := by exact_mod_cast hpM.le
      have hdiv_le : ((N / nthPrime j : ℕ) : ℝ) ≤ (N : ℝ) / nthPrime j := by
        rw [le_div_iff₀ hp_pos]; exact_mod_cast Nat.div_mul_le_self N (nthPrime j)
      calc ((primeShell N j).card : ℝ)
          ≤ ((N / nthPrime j : ℕ) : ℝ) := Nat.cast_le.mpr hcard_le
        _ ≤ (N : ℝ) / nthPrime j := hdiv_le
        _ ≤ (N : ℝ) / M := by gcongr
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hlog_ge1 : (1 : ℝ) ≤ (1 + Real.log N) ^ 2 := by
      have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
      nlinarith
    have hM_inv : (M : ℝ)⁻¹ ≤ 2 / Y := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc ((primeShell N j).card : ℝ)
        ≤ (N : ℝ) / (M : ℝ) := hreal
      _ = (N : ℝ) * (M : ℝ)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (N : ℝ) * (2 / Y) := mul_le_mul_of_nonneg_left hM_inv hN_pos.le
      _ = ((N : ℝ) ^ 2 * 1 * (2 / Y)) / N := by field_simp [hN_pos.ne']
      _ ≤ ((N : ℝ) ^ 2 * (1 + Real.log N) ^ 2 * (2 / Y)) / N := by gcongr
      _ ≤ ((N : ℝ) ^ 2 * Real.exp (-L / 2)) / N := by gcongr
      _ = (N : ℝ) * Real.exp (-L / 2) := by field_simp [hN_pos.ne']

/-- Number of 4-tuples $(a_1, a_2, b_1, b_2) \in [1, N]^4$ with $a_1 a_2 = b_1 b_2$, $b_1 \ne a_1$,
$b_2 \ne a_2$, and $P^+(a_1) = P^+(a_2) = P^+(b_1) = P^+(b_2)$. -/
def sameShellLindCount (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N))).filter
    (fun q : ℕ × ℕ × ℕ × ℕ ↦
      q.1 * q.2.1 = q.2.2.1 * q.2.2.2 ∧ q.2.2.1 ≠ q.1 ∧ q.2.2.2 ≠ q.2.1 ∧
        q.2.2.1.maxPrimeFac = q.1.maxPrimeFac ∧
        q.1.maxPrimeFac = q.2.2.2.maxPrimeFac ∧
        q.2.2.2.maxPrimeFac = q.2.1.maxPrimeFac)).card

/-- Definitional unfolding of `sameShellLindCount`. -/
theorem sameShellLindCount_def (N : ℕ) :
    sameShellLindCount N =
      ((Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N))).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦
          q.1 * q.2.1 = q.2.2.1 * q.2.2.2 ∧ q.2.2.1 ≠ q.1 ∧ q.2.2.2 ≠ q.2.1 ∧
            q.2.2.1.maxPrimeFac = q.1.maxPrimeFac ∧
            q.1.maxPrimeFac = q.2.2.2.maxPrimeFac ∧
            q.2.2.2.maxPrimeFac = q.2.1.maxPrimeFac)).card := by
  rfl

/-- Soundararajan–Xu counting bound (`[SoundXu, eq. (1.1)]`): for $N$ sufficiently large,
`sameShellLindCount N ≤ 2 * N^2 * exp(-(log N)^{1/3} / 2)`. -/
theorem eventually_sameShellLind_count_le :
    ∀ᶠ N : ℕ in atTop,
      (sameShellLindCount N : ℝ) ≤
        2 * (N : ℝ) ^ 2 * Real.exp (-((Real.log N) ^ (1 / 3 : ℝ)) / 2) := by
  classical
  filter_upwards [eventually_smooth_rankin_decay] with N hN
  rcases hN with ⟨hN1, hM2, hY2M, hσ_lo, hσ_hi, hMσ, hrankin, hlog_le_1, hY_decay⟩
  set L : ℝ := (Real.log N) ^ (1 / 3 : ℝ)
  set Y : ℝ := Real.exp L
  set M : ℕ := ⌊Y⌋₊
  set σ : ℝ := 1 - (2 * Real.log Y)⁻¹
  let Q := Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N))
  let F := Q.filter (fun q : ℕ × ℕ × ℕ × ℕ ↦
    q.1 * q.2.1 = q.2.2.1 * q.2.2.2 ∧ q.2.2.1 ≠ q.1 ∧ q.2.2.2 ≠ q.2.1 ∧
      q.2.2.1.maxPrimeFac = q.1.maxPrimeFac ∧
      q.1.maxPrimeFac = q.2.2.2.maxPrimeFac ∧
      q.2.2.2.maxPrimeFac = q.2.1.maxPrimeFac)
  let F_lo := F.filter (fun q ↦ q.1.maxPrimeFac ≤ M)
  let F_hi := F.filter (fun q ↦ M < q.1.maxPrimeFac)
  have hsplit : (sameShellLindCount N : ℝ) ≤ (F_lo.card : ℝ) + (F_hi.card : ℝ) := by
    have hsub : F ⊆ F_lo ∪ F_hi := fun q hq ↦ by
      by_cases hqM : q.1.maxPrimeFac ≤ M
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hqM⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, lt_of_not_ge hqM⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le F_lo F_hi)
  let S := (Finset.Icc 1 N).filter (fun n ↦ n.maxPrimeFac ≤ M)
  have h_prod_count : ∀ (T : Finset ℕ) (hT : ∀ n ∈ T, 1 ≤ n),
      ∀ (G : Finset (ℕ × ℕ × ℕ × ℕ)),
      (∀ q ∈ G, q.1 ∈ T ∧ q.2.1 ∈ T ∧ q.1 * q.2.1 = q.2.2.1 * q.2.2.2) →
      (G.card : ℝ) ≤ (∑ n ∈ T, (n.divisors.card : ℝ)) ^ 2 := by
    intro T hT G hG
    let φ : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun q ↦ (q.1, q.2.1, q.2.2.1)
    have hφ_inj : Set.InjOn φ (G : Set (ℕ × ℕ × ℕ × ℕ)) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h1 := (hG q₁ hq₁).2.2
      have h2 := (hG q₂ hq₂).2.2
      have hq1_eq : q₁.1 = q₂.1 := congrArg (fun p ↦ p.1) heq
      have hq21_eq : q₁.2.1 = q₂.2.1 := congrArg (fun p ↦ p.2.1) heq
      have hq221_eq : q₁.2.2.1 = q₂.2.2.1 := congrArg (fun p ↦ p.2.2) heq
      have hprod_eq : q₁.2.2.1 * q₁.2.2.2 = q₁.2.2.1 * q₂.2.2.2 := by
        rw [← h1, hq1_eq, hq21_eq, h2, hq221_eq]
      have hpos : 0 < q₁.2.2.1 := by
        by_contra h0
        have h0' : q₁.2.2.1 = 0 := by omega
        rw [h0', zero_mul] at h1
        have ha1 := hT q₁.1 (hG q₁ hq₁).1
        have ha2 := hT q₁.2.1 (hG q₁ hq₁).2.1
        nlinarith
      have hq222_eq : q₁.2.2.2 = q₂.2.2.2 := Nat.eq_of_mul_eq_mul_left hpos hprod_eq
      ext <;> assumption
    let B := (T ×ˢ T).biUnion fun p ↦ (p.1 * p.2).divisors.image fun d ↦ (p.1, p.2, d)
    have him : G.image φ ⊆ B := by
      intro t ht
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hq1, hq21, hmul⟩ := hG q hq
      have h1 : 1 ≤ q.1 := hT q.1 hq1
      have h2 : 1 ≤ q.2.1 := hT q.2.1 hq21
      refine Finset.mem_biUnion.mpr ⟨(q.1, q.2.1), Finset.mem_product.mpr ⟨hq1, hq21⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨q.2.2.1, Nat.mem_divisors.mpr ⟨⟨q.2.2.2, hmul⟩, by positivity⟩,
        rfl⟩
    have hcard : G.card ≤ ∑ p ∈ T ×ˢ T, (p.1 * p.2).divisors.card := by
      calc G.card = (G.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
        _ ≤ B.card := Finset.card_le_card him
        _ ≤ ∑ p ∈ T ×ˢ T, ((p.1 * p.2).divisors.image fun d ↦ (p.1, p.2, d)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ p ∈ T ×ˢ T, (p.1 * p.2).divisors.card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    have hcast : (G.card : ℝ) ≤ ∑ a₁ ∈ T, ∑ a₂ ∈ T, ((a₁ * a₂).divisors.card : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hcard
      rw [Nat.cast_sum, Finset.sum_product] at this
      exact_mod_cast this
    calc (G.card : ℝ)
        ≤ ∑ a₁ ∈ T, ∑ a₂ ∈ T, ((a₁ * a₂).divisors.card : ℝ) := hcast
      _ ≤ ∑ a₁ ∈ T, ∑ a₂ ∈ T, (a₁.divisors.card : ℝ) * (a₂.divisors.card : ℝ) := by
          refine Finset.sum_le_sum fun a₁ _ ↦ Finset.sum_le_sum fun a₂ _ ↦ ?_
          exact_mod_cast Nat.card_divisors_mul_le a₁ a₂
      _ = (∑ n ∈ T, (n.divisors.card : ℝ)) ^ 2 := by
          rw [sq]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hFlo_le : (F_lo.card : ℝ) ≤ (N : ℝ) ^ 2 * Real.exp (-L / 2) := by
    have hS_pos : ∀ n ∈ S, 1 ≤ n := fun n hn ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hFlo_mem : ∀ q ∈ F_lo, q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.1 * q.2.1 = q.2.2.1 * q.2.2.2 := by
      intro q hq
      rw [Finset.mem_filter] at hq
      rcases hq with ⟨hqF, hq1M⟩
      rw [Finset.mem_filter] at hqF
      rcases hqF with ⟨hqQ, ⟨hmul, _, _, hmp1, hmp2, hmp3⟩⟩
      simp only [Q, Finset.mem_product, Finset.mem_Icc] at hqQ
      have ha1 : q.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hqQ.1, hq1M⟩
      have ha2 : q.2.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hqQ.2.1,
        by linarith [hmp2, hmp3]⟩
      exact ⟨ha1, ha2, hmul⟩
    have hsum_S : ∑ n ∈ S, (n.divisors.card : ℝ) ≤ (N : ℝ) * Real.exp (-L / 2) :=
      (sum_divisors_smooth_le hN1 hM2 hσ_lo hσ_hi hMσ).trans hrankin
    have hexp_le1 : Real.exp (-L / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ L := by
        dsimp only [L]
        exact Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hN1)) _
      linarith)
    calc (F_lo.card : ℝ)
        ≤ (∑ n ∈ S, (n.divisors.card : ℝ)) ^ 2 := h_prod_count S hS_pos F_lo hFlo_mem
      _ ≤ ((N : ℝ) * Real.exp (-L / 2)) ^ 2 := pow_le_pow_left₀
          (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_S 2
      _ = (N : ℝ) ^ 2 * Real.exp (-L / 2) * Real.exp (-L / 2) := by ring
      _ ≤ (N : ℝ) ^ 2 * Real.exp (-L / 2) := mul_le_of_le_one_right (by positivity) hexp_le1
  have hFhi_le : (F_hi.card : ℝ) ≤ (N : ℝ) ^ 2 * Real.exp (-L / 2) := by
    let P_hi := Finset.Icc (M + 1) N
    have him : F_hi ⊆ P_hi.biUnion fun p ↦
        (Finset.Icc 1 (N / p) ×ˢ (Finset.Icc 1 (N / p) ×ˢ
          (Finset.Icc 1 (N / p) ×ˢ Finset.Icc 1 (N / p)))).filter
          (fun x : ℕ × ℕ × ℕ × ℕ ↦ x.1 * x.2.1 = x.2.2.1 * x.2.2.2) |>.image
          fun x ↦ (p * x.1, p * x.2.1, p * x.2.2.1, p * x.2.2.2) := by
      intro q hq
      rw [Finset.mem_filter] at hq
      rcases hq with ⟨hqF, hqM⟩
      rw [Finset.mem_filter] at hqF
      rcases hqF with ⟨hqQ, ⟨hmul, hne1, hne2, hmp1, hmp2, hmp3⟩⟩
      simp only [Q, Finset.mem_product, Finset.mem_Icc] at hqQ
      set p := q.1.maxPrimeFac
      have hp_mem : p ∈ P_hi := Finset.mem_Icc.mpr ⟨hqM, Nat.maxPrimeFac_le.trans hqQ.1.2⟩
      have h2_all : 2 ≤ q.1 ∧ 2 ≤ q.2.1 ∧ 2 ≤ q.2.2.1 ∧ 2 ≤ q.2.2.2 := by
        have h1 := two_le_of_maxPrimeFac_eq_of_ne_aux hqQ.2.2.1.1 hqQ.1.1 hne1 hmp1
        have h2 := two_le_of_maxPrimeFac_eq_of_ne_aux hqQ.2.2.2.1 hqQ.2.1.1 hne2 hmp3
        exact ⟨h1.2, h2.2, h1.1, h2.1⟩
      have hp_prime : p.Prime := Nat.prime_maxPrimeFac_of_one_lt h2_all.1
      have hd1 : p ∣ q.1 := Nat.maxPrimeFac_dvd
      have hd2 : p ∣ q.2.1 := hmp2 ▸ hmp3 ▸ Nat.maxPrimeFac_dvd
      have hd3 : p ∣ q.2.2.1 := hmp1 ▸ Nat.maxPrimeFac_dvd
      have hd4 : p ∣ q.2.2.2 := hmp2 ▸ Nat.maxPrimeFac_dvd
      rcases hd1 with ⟨x₁, hx₁⟩
      rcases hd2 with ⟨x₂, hx₂⟩
      rcases hd3 with ⟨y₁, hy₁⟩
      rcases hd4 with ⟨y₂, hy₂⟩
      have hx₁_icc : x₁ ∈ Finset.Icc 1 (N / p) := Finset.mem_Icc.mpr ⟨by
        rcases Nat.eq_zero_or_pos x₁ with rfl | hpos
        · simp at hx₁; linarith [hqQ.1.1, hx₁]
        · exact hpos,
        (Nat.le_div_iff_mul_le hp_prime.pos).mpr (by linarith [hqQ.1.2, hx₁])⟩
      have hx₂_icc : x₂ ∈ Finset.Icc 1 (N / p) := Finset.mem_Icc.mpr ⟨by
        rcases Nat.eq_zero_or_pos x₂ with rfl | hpos
        · simp at hx₂; linarith [hqQ.2.1.1, hx₂]
        · exact hpos,
        (Nat.le_div_iff_mul_le hp_prime.pos).mpr (by linarith [hqQ.2.1.2, hx₂])⟩
      have hy₁_icc : y₁ ∈ Finset.Icc 1 (N / p) := Finset.mem_Icc.mpr ⟨by
        rcases Nat.eq_zero_or_pos y₁ with rfl | hpos
        · simp at hy₁; linarith [hqQ.2.2.1.1, hy₁]
        · exact hpos,
        (Nat.le_div_iff_mul_le hp_prime.pos).mpr (by linarith [hqQ.2.2.1.2, hy₁])⟩
      have hy₂_icc : y₂ ∈ Finset.Icc 1 (N / p) := Finset.mem_Icc.mpr ⟨by
        rcases Nat.eq_zero_or_pos y₂ with rfl | hpos
        · simp at hy₂; linarith [hqQ.2.2.2.1, hy₂]
        · exact hpos,
        (Nat.le_div_iff_mul_le hp_prime.pos).mpr (by linarith [hqQ.2.2.2.2, hy₂])⟩
      have hx_mul : x₁ * x₂ = y₁ * y₂ := by
        have hp2_pos : 0 < p * p := Nat.mul_pos hp_prime.pos hp_prime.pos
        apply Nat.eq_of_mul_eq_mul_left hp2_pos
        calc (p * p) * (x₁ * x₂) = (p * x₁) * (p * x₂) := by ring
          _ = q.1 * q.2.1 := by rw [← hx₁, ← hx₂]
          _ = q.2.2.1 * q.2.2.2 := hmul
          _ = (p * y₁) * (p * y₂) := by rw [← hy₁, ← hy₂]
          _ = (p * p) * (y₁ * y₂) := by ring
      refine Finset.mem_biUnion.mpr ⟨p, hp_mem, Finset.mem_image.mpr ⟨(x₁, x₂, y₁, y₂), ?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hx₁_icc, Finset.mem_product.mpr ⟨hx₂_icc, Finset.mem_product.mpr ⟨hy₁_icc, hy₂_icc⟩⟩⟩,
          hx_mul⟩
      · ext <;> simp [hx₁, hx₂, hy₁, hy₂]
    have hcard_hi : (F_hi.card : ℝ) ≤
        ∑ p ∈ P_hi,
          (((Finset.Icc 1 (N / p) ×ˢ (Finset.Icc 1 (N / p) ×ˢ
            (Finset.Icc 1 (N / p) ×ˢ Finset.Icc 1 (N / p)))).filter
            (fun x : ℕ × ℕ × ℕ × ℕ ↦ x.1 * x.2.1 = x.2.2.1 * x.2.2.2)).card : ℝ) := by
      have h1 : F_hi.card ≤ ∑ p ∈ P_hi,
          (((Finset.Icc 1 (N / p) ×ˢ (Finset.Icc 1 (N / p) ×ˢ
            (Finset.Icc 1 (N / p) ×ˢ Finset.Icc 1 (N / p)))).filter
            (fun x : ℕ × ℕ × ℕ × ℕ ↦ x.1 * x.2.1 = x.2.2.1 * x.2.2.2)).image
            fun x ↦ (p * x.1, p * x.2.1, p * x.2.2.1, p * x.2.2.2)).card :=
        (Finset.card_le_card him).trans Finset.card_biUnion_le
      have h2 : F_hi.card ≤ ∑ p ∈ P_hi,
          ((Finset.Icc 1 (N / p) ×ˢ (Finset.Icc 1 (N / p) ×ˢ
            (Finset.Icc 1 (N / p) ×ˢ Finset.Icc 1 (N / p)))).filter
            (fun x : ℕ × ℕ × ℕ × ℕ ↦ x.1 * x.2.1 = x.2.2.1 * x.2.2.2)).card :=
        h1.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
      exact_mod_cast h2
    have hterm_le : ∀ p ∈ P_hi,
        (((Finset.Icc 1 (N / p) ×ˢ (Finset.Icc 1 (N / p) ×ˢ
          (Finset.Icc 1 (N / p) ×ˢ Finset.Icc 1 (N / p)))).filter
          (fun x : ℕ × ℕ × ℕ × ℕ ↦ x.1 * x.2.1 = x.2.2.1 * x.2.2.2)).card : ℝ) ≤
          ((N : ℝ) / p) ^ 2 * (1 + Real.log N) ^ 2 := fun p hp ↦ by
      have hp_icc := Finset.mem_Icc.mp hp
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      by_cases hNp : 1 ≤ N / p
      · have hGp := h_prod_count (Finset.Icc 1 (N / p)) (fun n hn ↦ (Finset.mem_Icc.mp hn).1)
          ((Finset.Icc 1 (N / p) ×ˢ (Finset.Icc 1 (N / p) ×ˢ
            (Finset.Icc 1 (N / p) ×ˢ Finset.Icc 1 (N / p)))).filter
            (fun x : ℕ × ℕ × ℕ × ℕ ↦ x.1 * x.2.1 = x.2.2.1 * x.2.2.2))
          fun x hx ↦ by
            rw [Finset.mem_filter] at hx
            simp only [Finset.mem_product] at hx
            exact ⟨hx.1.1, hx.1.2.1, hx.2⟩
        have hNp_real : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
          rw [le_div_iff₀ hp_pos]; exact_mod_cast Nat.div_mul_le_self N p
        have hlog_Np : Real.log ((N / p : ℕ) : ℝ) ≤ Real.log N :=
          Real.log_le_log (by exact_mod_cast hNp) (by exact_mod_cast Nat.div_le_self N p)
        have hsum_Np : ∑ n ∈ Finset.Icc 1 (N / p), (n.divisors.card : ℝ) ≤
            ((N : ℝ) / p) * (1 + Real.log N) :=
          (sum_card_divisors_Icc_le hNp).trans
            (mul_le_mul hNp_real (by linarith) (by
              have : 0 ≤ Real.log ((N / p : ℕ) : ℝ) :=
                Real.log_nonneg (by exact_mod_cast hNp)
              linarith) (by positivity))
        calc (((Finset.Icc 1 (N / p) ×ˢ (Finset.Icc 1 (N / p) ×ˢ
              (Finset.Icc 1 (N / p) ×ˢ Finset.Icc 1 (N / p)))).filter
              (fun x : ℕ × ℕ × ℕ × ℕ ↦ x.1 * x.2.1 = x.2.2.1 * x.2.2.2)).card : ℝ)
            ≤ (∑ n ∈ Finset.Icc 1 (N / p), (n.divisors.card : ℝ)) ^ 2 := hGp
          _ ≤ (((N : ℝ) / p) * (1 + Real.log N)) ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_Np 2
          _ = ((N : ℝ) / p) ^ 2 * (1 + Real.log N) ^ 2 := by ring
      · have hNp0 : N / p = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (not_le.mp hNp))
        rw [hNp0, show Finset.Icc 1 0 = ∅ from rfl]
        simp only [Finset.product_empty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
        positivity
    have hM_inv : (M : ℝ)⁻¹ ≤ 2 / Y := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc (F_hi.card : ℝ)
        ≤ ∑ p ∈ P_hi, ((N : ℝ) / p) ^ 2 * (1 + Real.log N) ^ 2 :=
          hcard_hi.trans (Finset.sum_le_sum hterm_le)
      _ = (N : ℝ) ^ 2 * (1 + Real.log N) ^ 2 * ∑ p ∈ P_hi, ((p : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ (N : ℝ) ^ 2 * (1 + Real.log N) ^ 2 * (M : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le (by omega)) (by positivity)
      _ ≤ (N : ℝ) ^ 2 * (1 + Real.log N) ^ 2 * (2 / Y) :=
          mul_le_mul_of_nonneg_left hM_inv (by positivity)
      _ ≤ (N : ℝ) ^ 2 * Real.exp (-L / 2) := hY_decay
  linarith

end Papers.arxiv_2605_21737

end
