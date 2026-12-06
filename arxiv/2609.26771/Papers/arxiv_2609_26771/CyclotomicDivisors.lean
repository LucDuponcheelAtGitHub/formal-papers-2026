module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Kogler, "The Odlyzko-Poonen
   Conjecture on Irreducibility of Random Polynomials", arXiv:2609.26771,
   https://arxiv.org/abs/2609.26771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Papers.arxiv_2609_26771.Defs

import PaperLib.Algebra.Polynomial.SelfReciprocal
import PaperLib.Analysis.SpecialFunctions.StirlingExpansion
import PaperLib.NumberTheory.Cyclotomic.TernaryHeight
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Log
import Papers.arxiv_2609_26771.FlipAndReciprocalTail
import TauCeti.Data.Nat.Choose.Central
import TauCeti.Data.Nat.Totient

/-!
# Cyclotomic Divisors and Exact Probability Asymptotics at `-1`

This module formalizes the cyclotomic-divisor estimate (Equation (3.2)), the exact
combinatorial formulas for $\mathbb{P}(P_n(-1) = 0)$, and the Stirling asymptotic expansion for
$\mathbb{P}(P_n(-1) = 0)$ in Constantin Kogler's *"The Odlyzko--Poonen conjecture on
irreducibility of random polynomials"* (`arXiv:2609.26771v2`).

## Main declarations

* `Papers.arxiv_2609_26771.prob_cyclotomic_totient_ge_two_isBigO`: upper bound
  $\mathbb{P}(\exists k : \varphi(k) \ge 2,\, \Phi_k \mid P_n) = O(n^{-1})$.
* `Papers.arxiv_2609_26771.eval_neg_one_eq_zero_iff_cyclotomic_two_dvd`: equivalence
  $P(-1) = 0 \iff \Phi_2 \mid P$ over $\mathbb{Z}[X]$.
* `Papers.arxiv_2609_26771.prob_eval_neg_one_odd`,
  `Papers.arxiv_2609_26771.prob_eval_neg_one_even`: exact binomial probabilities
  $\mathbb{P}(P_{2m+1}(-1) = 0) = 2^{-2m}\binom{2m}{m}$ and
  $\mathbb{P}(P_{2m}(-1) = 0) = 2^{-(2m-1)}\binom{2m-1}{m+1}$ for $m \ge 1$.
* `Papers.arxiv_2609_26771.prob_eval_neg_one_sub_sqrt_isBigO`,
  `Papers.arxiv_2609_26771.prob_eval_neg_one_sub_sqrt_isBigO_inv`: Stirling asymptotic
  $\mathbb{P}(P_n(-1) = 0) = \sqrt{2 / (\pi n)} + O(n^{-3/2})$ and its $O(n^{-1})$ corollary.

## Source correspondence

* `sections/reciprocal-factors-and-sharp-rate.tex:205-210` (Equation (3.2)):
  `Papers.arxiv_2609_26771.prob_cyclotomic_totient_ge_two_isBigO`.
* `sections/reciprocal-factors-and-sharp-rate.tex:211-212`:
  `Papers.arxiv_2609_26771.eval_neg_one_eq_zero_iff_cyclotomic_two_dvd`.
* `sections/reciprocal-factors-and-sharp-rate.tex:217`:
  `Papers.arxiv_2609_26771.prob_eval_neg_one_odd`,
  `Papers.arxiv_2609_26771.prob_eval_neg_one_even`.
* `sections/reciprocal-factors-and-sharp-rate.tex:218-219`:
  `Papers.arxiv_2609_26771.prob_eval_neg_one_sub_sqrt_isBigO`,
  `Papers.arxiv_2609_26771.prob_eval_neg_one_sub_sqrt_isBigO_inv`.
-/

public section

namespace Papers.arxiv_2609_26771

open Asymptotics Filter Polynomial ProbabilityTheory MeasureTheory
open scoped BigOperators

section CyclotomicBound

private noncomputable def zeroOnePoly (n : ℕ) (S : Finset ℕ) : ℤ[X] :=
  1 + (∑ j ∈ S, X ^ j) + X ^ n

private lemma coeff_zeroOnePoly {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hS : S ⊆ Finset.Ioo 0 n) (k : ℕ) :
    (zeroOnePoly n S).coeff k =
      if k = 0 then 1 else if k = n then 1 else if k ∈ S then 1 else 0 := by
  classical
  simp only [zeroOnePoly, coeff_add, coeff_one, coeff_X_pow, finsetSum_coeff]
  have h0 : 0 ∉ S := fun h ↦ by have := (Finset.mem_Ioo.mp (hS h)).1; omega
  have hnS : n ∉ S := fun h ↦ by have := (Finset.mem_Ioo.mp (hS h)).2; omega
  have hsum : (∑ x ∈ S, (if k = x then (1 : ℤ) else 0)) = if k ∈ S then 1 else 0 := by
    split_ifs with hk
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj.symm]
      · exact fun h ↦ absurd hk h
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hkj : k ≠ j := fun h ↦ hk (h ▸ hj)
      simp [hkj]
  rw [hsum]
  by_cases hk0 : k = 0
  · subst hk0
    have hn0 : n ≠ 0 := by omega
    simp [hn0.symm, h0]
  · by_cases hkn : k = n
    · subst hkn; simp [hk0, hnS]
    · simp [hk0, hkn]

private lemma coeff_zeroOnePoly_of_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hS : S ⊆ Finset.Ioo 0 n) {j : ℕ} (hj : j ∈ Finset.Ioo 0 n) :
    (zeroOnePoly n S).coeff j = if j ∈ S then 1 else 0 := by
  have hj_mem := Finset.mem_Ioo.mp hj
  have hj0 : j ≠ 0 := by omega
  have hjn : j ≠ n := by omega
  rw [coeff_zeroOnePoly hn hS j]
  simp only [hj0, ↓reduceIte, hjn]

private lemma filter_coeff_one_zeroOnePoly {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hS : S ⊆ Finset.Ioo 0 n) :
    (Finset.Ioo 0 n).filter (fun j ↦ (zeroOnePoly n S).coeff j = 1) = S := by
  ext j
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hjI, hc⟩
    rw [coeff_zeroOnePoly_of_mem_Ioo hn hS hjI] at hc
    by_contra hjS
    simp [hjS] at hc
  · intro hjS
    have hjI := hS hjS
    refine ⟨hjI, ?_⟩
    rw [coeff_zeroOnePoly_of_mem_Ioo hn hS hjI]
    simp [hjS]

private lemma zeroOnePoly_mem_polyFinset {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hS : S ⊆ Finset.Ioo 0 n) : zeroOnePoly n S ∈ polyFinset n := by
  rw [polyFinset_def, ite_eq_left_of_eq_true _ _ (eq_true hn), Finset.mem_image]
  exact ⟨S, Finset.mem_powerset.mpr hS, rfl⟩

private lemma mem_polyFinset_exists_subset {n : ℕ} (hn : 1 ≤ n) {P : ℤ[X]}
    (hP : P ∈ polyFinset n) :
    ∃ S ∈ (Finset.Ioo 0 n).powerset, zeroOnePoly n S = P := by
  rw [polyFinset_def, ite_eq_left_of_eq_true _ _ (eq_true hn), Finset.mem_image] at hP
  exact hP

private lemma card_polyFinset_filter_eq_powerset_filter {n : ℕ} (hn : 1 ≤ n)
    (Ppred : ℤ[X] → Prop) [DecidablePred Ppred]
    [DecidablePred (fun S : Finset ℕ ↦ Ppred (zeroOnePoly n S))] :
    ((polyFinset n).filter Ppred).card =
      ((Finset.Ioo 0 n).powerset.filter (fun S ↦ Ppred (zeroOnePoly n S))).card := by
  let I := Finset.Ioo 0 n
  refine Finset.card_bij (fun P _ ↦ I.filter (fun j ↦ P.coeff j = 1)) ?_ ?_ ?_
  · intro P hP
    rw [Finset.mem_filter] at hP
    obtain ⟨S, hS, rfl⟩ := mem_polyFinset_exists_subset hn hP.1
    rw [Finset.mem_powerset] at hS
    rw [filter_coeff_one_zeroOnePoly hn hS, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hS, hP.2⟩
  · intro P₁ hP₁ P₂ hP₂ heq
    rw [Finset.mem_filter] at hP₁ hP₂
    obtain ⟨S₁, hS₁, rfl⟩ := mem_polyFinset_exists_subset hn hP₁.1
    obtain ⟨S₂, hS₂, rfl⟩ := mem_polyFinset_exists_subset hn hP₂.1
    rw [Finset.mem_powerset] at hS₁ hS₂
    rw [filter_coeff_one_zeroOnePoly hn hS₁, filter_coeff_one_zeroOnePoly hn hS₂] at heq
    rw [heq]
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    exact ⟨zeroOnePoly n S, Finset.mem_filter.mpr ⟨zeroOnePoly_mem_polyFinset hn hS.1, hS.2⟩,
      filter_coeff_one_zeroOnePoly hn hS.1⟩

private lemma prime_pow_le_totient_sq {p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : 1 ≤ e) :
    p ^ e ≤ ((p ^ e).totient) ^ 2 := by
  rw [Nat.totient_prime_pow hp he, mul_pow, ← pow_mul]
  rcases eq_or_lt_of_le he with rfl | he2
  · simp only [Nat.sub_self, zero_mul, pow_zero, pow_one, one_mul]
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
    rw [show k + 3 - 1 = k + 2 by omega]
    nlinarith
  · have hpow : p ^ e ≤ p ^ ((e - 1) * 2) := Nat.pow_le_pow_right hp.pos (by omega)
    have hpm : 1 ≤ (p - 1) ^ 2 := by
      have hp1 : 1 ≤ p - 1 := by omega
      nlinarith
    exact le_mul_of_le_of_one_le hpow hpm

private lemma odd_le_totient_sq {m : ℕ} (hm : Odd m) : m ≤ m.totient ^ 2 := by
  induction m using Nat.strong_induction_on with | _ m ih
  rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm1
  · obtain rfl : m = 0 := by omega
    exact absurd hm (by decide)
  · simp
  · let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ m := Nat.minFac_dvd m
    have hp2 : p ≠ 2 := fun hp2 ↦
      Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr (hp2 ▸ hpm))
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    obtain ⟨e, q, hndvd, hmeq⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) p hp.ne_one
    have he1 : 1 ≤ e := by
      by_contra! he0
      obtain rfl : e = 0 := by omega
      rw [pow_zero, one_mul] at hmeq
      exact hndvd (hmeq ▸ hpm)
    have hq_pos : 0 < q := by
      by_contra! hq0
      obtain rfl : q = 0 := by omega
      rw [mul_zero] at hmeq; omega
    have hq_odd : Odd q := by rw [hmeq] at hm; exact (Nat.odd_mul.mp hm).2
    have hq_lt : q < m := by
      have hpe : 3 ≤ p ^ e := le_trans hp3 (Nat.le_self_pow (by omega) p)
      calc q < 3 * q := by omega
        _ ≤ p ^ e * q := Nat.mul_le_mul_right q hpe
        _ = m := hmeq.symm
    have hcop : (p ^ e).Coprime q :=
      Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr hndvd)
    rw [hmeq, Nat.totient_mul hcop, mul_pow]
    exact Nat.mul_le_mul (prime_pow_le_totient_sq hp hp3 he1) (ih q hq_lt hq_odd)

private lemma le_two_mul_totient_sq {k : ℕ} (hk : 1 ≤ k) : k ≤ 2 * k.totient ^ 2 := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
  have hm_le : m ≤ m.totient ^ 2 := odd_le_totient_sq hm
  have hcop : (2 ^ a).Coprime m :=
    Nat.Coprime.pow_left a (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2m ↦
      Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr h2m))
  rw [Nat.totient_mul hcop, mul_pow]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [pow_zero, Nat.totient_one, one_pow, one_mul]; omega
  · have h2a : (2 ^ a).totient = 2 ^ (a - 1) := by
      rw [Nat.totient_prime_pow Nat.prime_two ha]; simp
    have h2a_le : 2 ^ a ≤ 2 * (2 ^ a).totient ^ 2 := by
      rw [h2a]
      have h1 : 1 ≤ 2 ^ (a - 1) := Nat.one_le_pow _ _ (by omega)
      have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
      nlinarith
    exact (Nat.mul_le_mul h2a_le hm_le).trans_eq (by ring)

private lemma two_le_totient_of_three_le {k : ℕ} (hk : 3 ≤ k) : 2 ≤ k.totient := by
  have hpos : 0 < k.totient := Nat.totient_pos.mpr (by omega)
  have hne1 : k.totient ≠ 1 := fun h ↦ by
    rcases Nat.totient_eq_one_iff.mp h with rfl | rfl <;> omega
  omega

private noncomputable def residueSum (k n r : ℕ) (P : ℤ[X]) : ℤ :=
  ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ j % k = r), P.coeff j

private noncomputable def residuePoly (k n : ℕ) (P : ℤ[X]) : ℤ[X] :=
  ∑ r ∈ Finset.range k, C (residueSum k n r P) * X ^ r

private lemma cyclotomic_dvd_X_pow_sub_X_mod (k j : ℕ) :
    Polynomial.cyclotomic k ℤ ∣ (X ^ j - X ^ (j % k) : ℤ[X]) := by
  have hdvd : Polynomial.cyclotomic k ℤ ∣ ((X ^ k) ^ (j / k) - 1 : ℤ[X]) :=
    (Polynomial.cyclotomic.dvd_X_pow_sub_one k ℤ).trans
      (sub_one_dvd_pow_sub_one (X ^ k : ℤ[X]) (j / k))
  have heq : (X ^ j - X ^ (j % k) : ℤ[X]) = X ^ (j % k) * ((X ^ k) ^ (j / k) - 1) := by
    rw [mul_sub, mul_one, ← pow_mul, ← pow_add, Nat.add_comm (j % k), Nat.div_add_mod]
  rw [heq]
  exact dvd_mul_of_dvd_right hdvd _

private lemma cyclotomic_dvd_sub_residuePoly {k n : ℕ} (hk : 1 ≤ k) {P : ℤ[X]}
    (hdeg : P.natDegree ≤ n) :
    Polynomial.cyclotomic k ℤ ∣ P - residuePoly k n P := by
  have hPsum : P = ∑ j ∈ Finset.range (n + 1), C (P.coeff j) * X ^ j := by
    rw [← Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hdeg)]
  have hRsum :
      residuePoly k n P = ∑ j ∈ Finset.range (n + 1), C (P.coeff j) * X ^ (j % k) := by
    rw [residuePoly]
    have hmap : ∀ j ∈ Finset.range (n + 1), j % k ∈ Finset.range k := fun j _ ↦
      Finset.mem_range.mpr (Nat.mod_lt j hk)
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun j ↦ C (P.coeff j) * X ^ (j % k))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [residueSum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(Finset.mem_filter.mp hj).2]
  have hsub :
      P - residuePoly k n P =
        ∑ j ∈ Finset.range (n + 1), C (P.coeff j) * (X ^ j - X ^ (j % k)) := by
    rw [hRsum]
    conv_lhs => arg 1; rw [hPsum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsub]
  exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (cyclotomic_dvd_X_pow_sub_X_mod k j) _

private lemma coeff_residuePoly {k n r : ℕ} (hr : r < k) (P : ℤ[X]) :
    (residuePoly k n P).coeff r = residueSum k n r P := by
  rw [residuePoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single r]
  · simp
  · intro i _ hir; simp [hir.symm]
  · intro hnot; exact absurd (Finset.mem_range.mpr hr) hnot

private lemma residuePoly_eq_of_agree_ge {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    {P₁ P₂ : ℤ[X]} (hP₁ : P₁ ∈ polyFinset n) (hP₂ : P₂ ∈ polyFinset n)
    (hdvd₁ : Polynomial.cyclotomic k ℤ ∣ P₁) (hdvd₂ : Polynomial.cyclotomic k ℤ ∣ P₂)
    (hagree : ∀ j ∈ (Finset.Ioo 0 n).filter (fun j ↦ k.totient ≤ j % k),
      P₁.coeff j = P₂.coeff j) :
    residuePoly k n P₁ = residuePoly k n P₂ := by
  have hk1 : 1 ≤ k := by omega
  have hP₁set : P₁ ∈ polySet n := by rw [polySet_def, Finset.mem_coe]; exact hP₁
  have hP₂set : P₂ ∈ polySet n := by rw [polySet_def, Finset.mem_coe]; exact hP₂
  have hR₁ : Polynomial.cyclotomic k ℤ ∣ residuePoly k n P₁ := by
    simpa using dvd_sub hdvd₁
      (cyclotomic_dvd_sub_residuePoly hk1 (natDegree_of_mem_polySet hn hP₁set).le)
  have hR₂ : Polynomial.cyclotomic k ℤ ∣ residuePoly k n P₂ := by
    simpa using dvd_sub hdvd₂
      (cyclotomic_dvd_sub_residuePoly hk1 (natDegree_of_mem_polySet hn hP₂set).le)
  have hRdiff := dvd_sub hR₁ hR₂
  have hk_tot := two_le_totient_of_three_le hk
  have hS_eq : ∀ r, k.totient ≤ r → r < k →
      residueSum k n r P₁ = residueSum k n r P₂ := by
    intro r hr_ge hr_lt
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hj
    by_cases hj0 : j = 0
    · rw [hj0, Nat.zero_mod] at hj; omega
    · by_cases hjn : j = n
      · subst hjn
        have h1 := (mem_polySet_iff hn).mp hP₁set
        have h2 := (mem_polySet_iff hn).mp hP₂set
        have hc1 : P₁.coeff j = 1 := by rw [← h1.1]; exact h1.2.1.leadingCoeff
        have hc2 : P₂.coeff j = 1 := by rw [← h2.1]; exact h2.2.1.leadingCoeff
        rw [hc1, hc2]
      · exact hagree j (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩)
  by_contra hne
  have hdiff_ne : residuePoly k n P₁ - residuePoly k n P₂ ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_ge : k.totient ≤ (residuePoly k n P₁ - residuePoly k n P₂).natDegree := by
    rw [← Polynomial.natDegree_cyclotomic k ℤ]
    exact Polynomial.natDegree_le_of_dvd hRdiff hdiff_ne
  have hcoeff_zero : ∀ j, k.totient ≤ j →
      (residuePoly k n P₁ - residuePoly k n P₂).coeff j = 0 := by
    intro j hj
    rw [coeff_sub, sub_eq_zero]
    by_cases hjk : j < k
    · rw [coeff_residuePoly hjk, coeff_residuePoly hjk, hS_eq j hj hjk]
    · have hcoeff0 : ∀ P : ℤ[X], (residuePoly k n P).coeff j = 0 := fun P ↦ by
        rw [residuePoly, finsetSum_coeff]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrk : r < k := Finset.mem_range.mp hr
        rw [coeff_C_mul_X_pow]
        split_ifs <;> first | rfl | omega
      rw [hcoeff0 P₁, hcoeff0 P₂]
  exact leadingCoeff_ne_zero.mpr hdiff_ne (hcoeff_zero _ hdeg_ge)

private lemma cyclotomic_dvd_fiber_card_eq {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    {S₁ S₂ : Finset ℕ} (hS₁ : S₁ ⊆ Finset.Ioo 0 n) (hS₂ : S₂ ⊆ Finset.Ioo 0 n)
    (hdvd₁ : Polynomial.cyclotomic k ℤ ∣ zeroOnePoly n S₁)
    (hdvd₂ : Polynomial.cyclotomic k ℤ ∣ zeroOnePoly n S₂)
    (hagree : S₁ ∩ (Finset.Ioo 0 n).filter (fun j ↦ k.totient ≤ j % k) =
      S₂ ∩ (Finset.Ioo 0 n).filter (fun j ↦ k.totient ≤ j % k)) :
    ∀ r < k.totient,
      (S₁ ∩ (Finset.Ioo 0 n).filter (fun j ↦ j % k = r)).card =
        (S₂ ∩ (Finset.Ioo 0 n).filter (fun j ↦ j % k = r)).card := by
  have hP₁ := zeroOnePoly_mem_polyFinset hn hS₁
  have hP₂ := zeroOnePoly_mem_polyFinset hn hS₂
  have hagree_coeff :
      ∀ j ∈ (Finset.Ioo 0 n).filter (fun j ↦ k.totient ≤ j % k),
        (zeroOnePoly n S₁).coeff j = (zeroOnePoly n S₂).coeff j := by
    intro j hj
    have hjI := (Finset.mem_filter.mp hj).1
    rw [coeff_zeroOnePoly_of_mem_Ioo hn hS₁ hjI, coeff_zeroOnePoly_of_mem_Ioo hn hS₂ hjI]
    have hmem_iff : j ∈ S₁ ↔ j ∈ S₂ := by
      have h1 : j ∈ S₁ ∩ (Finset.Ioo 0 n).filter (fun x ↦ k.totient ≤ x % k) ↔
          j ∈ S₂ ∩ (Finset.Ioo 0 n).filter (fun x ↦ k.totient ≤ x % k) := by rw [hagree]
      simpa [hj] using h1
    by_cases hs1 : j ∈ S₁
    · have hs2 : j ∈ S₂ := hmem_iff.mp hs1
      simp only [hs1, hs2, ↓reduceIte]
    · have hs2 : j ∉ S₂ := fun h ↦ hs1 (hmem_iff.mpr h)
      simp only [hs1, hs2, ↓reduceIte]
  have hReq := residuePoly_eq_of_agree_ge hk hn hP₁ hP₂ hdvd₁ hdvd₂ hagree_coeff
  intro r hr
  have hrk : r < k := lt_trans hr (Nat.totient_lt k (by omega))
  have hSeq : residueSum k n r (zeroOnePoly n S₁) = residueSum k n r (zeroOnePoly n S₂) := by
    rw [← coeff_residuePoly hrk, ← coeff_residuePoly hrk, hReq]
  have hsplit : ∀ S : Finset ℕ, S ⊆ Finset.Ioo 0 n →
      residueSum k n r (zeroOnePoly n S) =
        (if 0 % k = r then (1 : ℤ) else 0) + (if n % k = r then (1 : ℤ) else 0) +
          ((S ∩ (Finset.Ioo 0 n).filter (fun j ↦ j % k = r)).card : ℤ) := by
    intro S hS
    rw [residueSum, Finset.sum_filter, Finset.sum_range_succ]
    have hrange : Finset.range n = insert 0 (Finset.Ioo 0 n) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
    have h0not : 0 ∉ Finset.Ioo 0 n := by simp
    rw [hrange, Finset.sum_insert h0not]
    have hc0 : (zeroOnePoly n S).coeff 0 = 1 := by rw [coeff_zeroOnePoly hn hS 0]; simp
    have hcn : (zeroOnePoly n S).coeff n = 1 := by
      rw [coeff_zeroOnePoly hn hS n]; split_ifs <;> first | rfl | omega
    rw [hc0, hcn]
    have hsum_Ioo :
        (∑ j ∈ Finset.Ioo 0 n, if j % k = r then (zeroOnePoly n S).coeff j else 0) =
          ((S ∩ (Finset.Ioo 0 n).filter (fun j ↦ j % k = r)).card : ℤ) := by
      have heq :
          (∑ j ∈ Finset.Ioo 0 n, if j % k = r then (zeroOnePoly n S).coeff j else 0) =
            ∑ j ∈ Finset.Ioo 0 n, if j ∈ S ∧ j % k = r then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [coeff_zeroOnePoly_of_mem_Ioo hn hS hj]
        split_ifs <;> first | rfl | (exfalso; tauto)
      rw [heq, Finset.sum_boole]
      congr 2
      ext j
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Ioo]
      tauto
    rw [hsum_Ioo]
    ring
  rw [hsplit S₁ hS₁, hsplit S₂ hS₂] at hSeq
  omega

private lemma residue_bucket_card_ge {k n r : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hr : r < k) :
    (n - 1) / k ≤ ((Finset.Ioo 0 n).filter (fun j ↦ j % k = r)).card := by
  let M := (n - 1) / k
  let B := (Finset.Ioo 0 n).filter (fun j ↦ j % k = r)
  rcases eq_or_ne r 0 with rfl | hr0
  · let f : Fin M → ℕ := fun q ↦ (q.1 + 1) * k
    have hf_mem : ∀ q : Fin M, f q ∈ B := fun q ↦ by
      rw [Finset.mem_filter, Finset.mem_Ioo]
      have hmul : (q.1 + 1) * k ≤ M * k := Nat.mul_le_mul_right k q.2
      have hMk : M * k ≤ n - 1 := Nat.div_mul_le_self (n - 1) k
      have hpos : 0 < (q.1 + 1) * k := Nat.mul_pos (Nat.succ_pos _) hk
      dsimp [f]
      refine ⟨⟨hpos, by omega⟩, by simp⟩
    have hf_inj : Function.Injective f := fun q₁ q₂ h ↦
      Fin.ext (by have := Nat.eq_of_mul_eq_mul_right hk h; omega)
    calc M = (Finset.univ : Finset (Fin M)).card := (Finset.card_fin M).symm
      _ = ((Finset.univ : Finset (Fin M)).image f).card :=
          (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ B.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun q _ ↦ hf_mem q)
  · let f : Fin M → ℕ := fun q ↦ q.1 * k + r
    have hf_mem : ∀ q : Fin M, f q ∈ B := fun q ↦ by
      rw [Finset.mem_filter, Finset.mem_Ioo]
      have hM : 1 ≤ M := Nat.one_le_of_lt q.2
      have hmul : q.1 * k ≤ (M - 1) * k := Nat.mul_le_mul_right k (Nat.le_pred_of_lt q.2)
      have hMk : M * k ≤ n - 1 := Nat.div_mul_le_self (n - 1) k
      have hadd : (M - 1) * k + k = M * k := by
        calc (M - 1) * k + k = (M - 1 + 1) * k := by ring
          _ = M * k := by rw [Nat.sub_add_cancel hM]
      have hlt : q.1 * k + r < n := by omega
      dsimp [f]
      refine ⟨⟨by omega, hlt⟩, ?_⟩
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
    have hf_inj : Function.Injective f := fun q₁ q₂ h ↦ by
      have h2 : q₁.1 * k = q₂.1 * k := by dsimp [f] at h; omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hk h2)
    calc M = (Finset.univ : Finset (Fin M)).card := (Finset.card_fin M).symm
      _ = ((Finset.univ : Finset (Fin M)).image f).card :=
          (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ B.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun q _ ↦ hf_mem q)

private lemma inv_residue_bucket_card_succ_le {k n r : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hr : r < k) :
    (((((Finset.Ioo 0 n).filter (fun j ↦ j % k = r)).card : ℝ) + 1)⁻¹) ≤
      2 * (k : ℝ) / (n : ℝ) := by
  have hge := residue_bucket_card_ge hk (by omega : 1 ≤ n) hr
  have hlt : n - 1 < k * ((n - 1) / k + 1) := by
    have := Nat.div_add_mod (n - 1) k
    have hmod : (n - 1) % k < k := Nat.mod_lt _ hk
    nlinarith
  have hmul_le : k * ((n - 1) / k + 1) ≤
      k * (((Finset.Ioo 0 n).filter (fun j ↦ j % k = r)).card + 1) :=
    Nat.mul_le_mul_left k (Nat.succ_le_succ hge)
  have hn_lt : n ≤ 2 * k * (((Finset.Ioo 0 n).filter (fun j ↦ j % k = r)).card + 1) := by
    have h2 : n ≤ 2 * (n - 1) := by omega
    nlinarith
  have hn_real :
      (n : ℝ) ≤ 2 * (k : ℝ) *
        ((((Finset.Ioo 0 n).filter (fun j ↦ j % k = r)).card : ℝ) + 1) := by
    exact_mod_cast hn_lt
  have hpos_b :
      (0 : ℝ) < (((Finset.Ioo 0 n).filter (fun j ↦ j % k = r)).card : ℝ) + 1 := by positivity
  have hpos_n : (0 : ℝ) < (n : ℝ) := by positivity
  rw [inv_eq_one_div, div_le_iff₀ hpos_b]
  calc (1 : ℝ) = (n : ℝ) / (n : ℝ) := (div_self hpos_n.ne').symm
    _ ≤ (2 * (k : ℝ) *
        ((((Finset.Ioo 0 n).filter (fun j ↦ j % k = r)).card : ℝ) + 1)) / (n : ℝ) :=
      div_le_div_of_nonneg_right hn_real hpos_n.le
    _ = 2 * (k : ℝ) / (n : ℝ) *
        ((((Finset.Ioo 0 n).filter (fun j ↦ j % k = r)).card : ℝ) + 1) := by ring

private lemma prob_cyclotomic_dvd_le {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    [DecidablePred (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P)] :
    (((polyFinset n).filter (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P)).card : ℝ) /
      (2 : ℝ) ^ (n - 1) ≤ (2 * (k : ℝ) / (n : ℝ)) ^ (k.totient / 2) := by
  classical
  have hn1 : 1 ≤ n := by omega
  let d := k.totient
  have hd_lt : d < k := Nat.totient_lt k (by omega)
  have hd_even : Even d := Nat.totient_even (by omega : 2 < k)
  let I := Finset.Ioo 0 n
  let B : ℕ → Finset ℕ := fun r ↦ I.filter (fun j ↦ j % k = r)
  let B_rest := I.filter (fun j ↦ d ≤ j % k)
  let G := I.powerset.filter (fun S ↦ Polynomial.cyclotomic k ℤ ∣ zeroOnePoly n S)
  have hcard_eq :
      ((polyFinset n).filter (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P)).card = G.card :=
    card_polyFinset_filter_eq_powerset_filter hn1 (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P)
  let prodMid : ℕ := ∏ r ∈ Finset.range d, (B r).card.choose ((B r).card / 2)
  have hfiber_le : ∀ U ∈ B_rest.powerset,
      (G.filter (fun S ↦ S ∩ B_rest = U)).card ≤ prodMid := by
    intro U _
    by_cases hne : (G.filter (fun S ↦ S ∩ B_rest = U)).Nonempty
    · obtain ⟨S₀, hS₀⟩ := hne
      let t : Fin d → ℕ := fun r ↦ (S₀ ∩ B r.1).card
      let target := Fintype.piFinset (fun r : Fin d ↦ (B r.1).powersetCard (t r))
      let mapFn : Finset ℕ → (Fin d → Finset ℕ) := fun S r ↦ S ∩ B r.1
      have hmaps : ∀ S ∈ G.filter (fun S ↦ S ∩ B_rest = U), mapFn S ∈ target := by
        intro S hS
        rw [Finset.mem_filter] at hS hS₀
        have hSI := Finset.mem_powerset.mp (Finset.mem_filter.mp hS.1).1
        have hS₀I := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₀.1).1
        have hSdvd := (Finset.mem_filter.mp hS.1).2
        have hS₀dvd := (Finset.mem_filter.mp hS₀.1).2
        rw [Fintype.mem_piFinset]
        intro r
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.inter_subset_right,
          cyclotomic_dvd_fiber_card_eq hk hn1 hSI hS₀I hSdvd hS₀dvd
            (hS.2.trans hS₀.2.symm) r.1 r.2⟩
      have hinj :
          Set.InjOn mapFn ((G.filter (fun S ↦ S ∩ B_rest = U)) : Set (Finset ℕ)) := by
        intro S₁ hS₁ S₂ hS₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
        have hS₁I := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁.1).1
        have hS₂I := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂.1).1
        have hagree : S₁ ∩ B_rest = S₂ ∩ B_rest := hS₁.2.trans hS₂.2.symm
        ext j
        constructor
        · intro hj
          by_cases hm : d ≤ j % k
          · have : j ∈ S₁ ∩ B_rest :=
              Finset.mem_inter.mpr ⟨hj, Finset.mem_filter.mpr ⟨hS₁I hj, hm⟩⟩
            rw [hagree] at this
            exact (Finset.mem_inter.mp this).1
          · let r : Fin d := ⟨j % k, by omega⟩
            have : j ∈ mapFn S₁ r :=
              Finset.mem_inter.mpr ⟨hj, Finset.mem_filter.mpr ⟨hS₁I hj, rfl⟩⟩
            rw [congr_fun heq r] at this
            exact (Finset.mem_inter.mp this).1
        · intro hj
          by_cases hm : d ≤ j % k
          · have : j ∈ S₂ ∩ B_rest :=
              Finset.mem_inter.mpr ⟨hj, Finset.mem_filter.mpr ⟨hS₂I hj, hm⟩⟩
            rw [← hagree] at this
            exact (Finset.mem_inter.mp this).1
          · let r : Fin d := ⟨j % k, by omega⟩
            have : j ∈ mapFn S₂ r :=
              Finset.mem_inter.mpr ⟨hj, Finset.mem_filter.mpr ⟨hS₂I hj, rfl⟩⟩
            rw [← congr_fun heq r] at this
            exact (Finset.mem_inter.mp this).1
      calc (G.filter (fun S ↦ S ∩ B_rest = U)).card
          = ((G.filter (fun S ↦ S ∩ B_rest = U)).image mapFn).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ target.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
        _ = ∏ r : Fin d, ((B r.1).powersetCard (t r)).card := Fintype.card_piFinset _
        _ = ∏ r : Fin d, (B r.1).card.choose (t r) :=
            Finset.prod_congr rfl fun r _ ↦ Finset.card_powersetCard _ _
        _ ≤ ∏ r : Fin d, (B r.1).card.choose ((B r.1).card / 2) :=
            Finset.prod_le_prod fun r _ ↦ Nat.choose_le_middle _ _
        _ = prodMid := (Finset.prod_range (fun r ↦ (B r).card.choose ((B r).card / 2))).symm
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      exact Nat.zero_le _
  have hG_sub : G ⊆ B_rest.powerset.biUnion (fun U ↦ G.filter (fun S ↦ S ∩ B_rest = U)) :=
    fun S hS ↦ Finset.mem_biUnion.mpr
      ⟨S ∩ B_rest, Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_filter.mpr ⟨hS, rfl⟩⟩
  have hG_le : G.card ≤ 2 ^ B_rest.card * prodMid := by
    calc G.card
        ≤ (B_rest.powerset.biUnion (fun U ↦ G.filter (fun S ↦ S ∩ B_rest = U))).card :=
          Finset.card_le_card hG_sub
      _ ≤ ∑ U ∈ B_rest.powerset, (G.filter (fun S ↦ S ∩ B_rest = U)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _U ∈ B_rest.powerset, prodMid := Finset.sum_le_sum hfiber_le
      _ = 2 ^ B_rest.card * prodMid := by rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul]
  have hI_part : I = B_rest ∪ (Finset.range d).biUnion B := by
    ext j
    simp only [I, B_rest, B, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_range]
    constructor
    · intro hj
      by_cases hm : d ≤ j % k
      · exact Or.inl ⟨hj, hm⟩
      · exact Or.inr ⟨j % k, by omega, hj, rfl⟩
    · rintro (⟨hj, _⟩ | ⟨_, _, hj, _⟩) <;> exact hj
  have hI_card : n - 1 = B_rest.card + ∑ r ∈ Finset.range d, (B r).card := by
    have h1 : I.card = n - 1 := by simp [I]
    have hdisj : Disjoint B_rest ((Finset.range d).biUnion B) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_filter] at hj1
      obtain ⟨r, hr, hjB⟩ := Finset.mem_biUnion.mp hj2
      rw [Finset.mem_range] at hr
      rw [Finset.mem_filter] at hjB
      omega
    have hdisjB : Set.PairwiseDisjoint (Finset.range d : Set ℕ) B := by
      intro r₁ _ r₂ _ hne
      change Disjoint (B r₁) (B r₂)
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_filter] at hj1 hj2
      exact hne (hj1.2.symm.trans hj2.2)
    rw [← h1, hI_part, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hdisjB]
  have hpow_split : (2 : ℝ) ^ (n - 1) =
      (2 : ℝ) ^ B_rest.card * ∏ r ∈ Finset.range d, (2 : ℝ) ^ (B r).card := by
    rw [hI_card, pow_add, Finset.prod_pow_eq_pow_sum]
  have hG_real : (G.card : ℝ) ≤
      (2 : ℝ) ^ B_rest.card *
        ∏ r ∈ Finset.range d, (((B r).card.choose ((B r).card / 2) : ℕ) : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hG_le
    push_cast [prodMid] at this
    exact this
  have h2rest_pos : (0 : ℝ) < (2 : ℝ) ^ B_rest.card := by positivity
  have hsqrt_bound :
      ∏ r ∈ Finset.range d, (((B r).card.choose ((B r).card / 2) : ℝ) / (2 : ℝ) ^ (B r).card) ≤
        (2 * (k : ℝ) / (n : ℝ)) ^ (d / 2) := by
    have hfactor : ∀ r ∈ Finset.range d,
        ((B r).card.choose ((B r).card / 2) : ℝ) / (2 : ℝ) ^ (B r).card ≤
          Real.sqrt (2 * (k : ℝ) / (n : ℝ)) := by
      intro r hr
      have hrk : r < k := lt_trans (Finset.mem_range.mp hr) hd_lt
      have hch := Nat.choose_middle_mul_sqrt_le_two_pow (B r).card
      have hsq_pos : (0 : ℝ) < Real.sqrt ((B r).card + 1) :=
        Real.sqrt_pos.mpr (Nat.cast_add_one_pos _)
      have h2B_pos : (0 : ℝ) < (2 : ℝ) ^ (B r).card := pow_pos (by norm_num) _
      have hstep1 :
          ((B r).card.choose ((B r).card / 2) : ℝ) / (2 : ℝ) ^ (B r).card ≤
            (Real.sqrt ((B r).card + 1))⁻¹ := by
        rw [div_le_iff₀ h2B_pos]
        calc ((B r).card.choose ((B r).card / 2) : ℝ)
            ≤ (2 : ℝ) ^ (B r).card / Real.sqrt ((B r).card + 1) :=
              (le_div_iff₀ hsq_pos).mpr hch
          _ = (Real.sqrt ((B r).card + 1))⁻¹ * (2 : ℝ) ^ (B r).card := by ring
      have hstep2 := Real.sqrt_le_sqrt (inv_residue_bucket_card_succ_le (by omega) hn hrk)
      rw [Real.sqrt_inv] at hstep2
      exact hstep1.trans hstep2
    have hprod_le :
        ∏ r ∈ Finset.range d,
            ((B r).card.choose ((B r).card / 2) : ℝ) / (2 : ℝ) ^ (B r).card ≤
          ∏ _r ∈ Finset.range d, Real.sqrt (2 * (k : ℝ) / (n : ℝ)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfactor
    have hd_eq : 2 * (d / 2) = d := Nat.two_mul_div_two_of_even hd_even
    calc ∏ r ∈ Finset.range d,
          ((B r).card.choose ((B r).card / 2) : ℝ) / (2 : ℝ) ^ (B r).card
        ≤ ∏ _r ∈ Finset.range d, Real.sqrt (2 * (k : ℝ) / (n : ℝ)) := hprod_le
      _ = (Real.sqrt (2 * (k : ℝ) / (n : ℝ))) ^ d := by
          rw [Finset.prod_const, Finset.card_range]
      _ = ((Real.sqrt (2 * (k : ℝ) / (n : ℝ))) ^ 2) ^ (d / 2) := by
          conv_lhs => rw [← hd_eq, pow_mul]
      _ = (2 * (k : ℝ) / (n : ℝ)) ^ (d / 2) := by
          rw [Real.sq_sqrt (by positivity)]
  calc (((polyFinset n).filter (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P)).card : ℝ) /
        (2 : ℝ) ^ (n - 1)
      = (G.card : ℝ) / (2 : ℝ) ^ (n - 1) := by rw [hcard_eq]
    _ ≤ ((2 : ℝ) ^ B_rest.card *
          ∏ r ∈ Finset.range d, (((B r).card.choose ((B r).card / 2) : ℕ) : ℝ)) /
          ((2 : ℝ) ^ B_rest.card * ∏ r ∈ Finset.range d, (2 : ℝ) ^ (B r).card) := by
        rw [← hpow_split]
        exact div_le_div_of_nonneg_right hG_real (by positivity)
    _ = (∏ r ∈ Finset.range d, (((B r).card.choose ((B r).card / 2) : ℕ) : ℝ)) /
          (∏ r ∈ Finset.range d, (2 : ℝ) ^ (B r).card) := by
        field_simp [h2rest_pos.ne']
    _ = ∏ r ∈ Finset.range d,
          ((B r).card.choose ((B r).card / 2) : ℝ) / (2 : ℝ) ^ (B r).card := by
        rw [Finset.prod_div_distrib]
    _ ≤ (2 * (k : ℝ) / (n : ℝ)) ^ (k.totient / 2) := hsqrt_bound

private lemma poly_bound_pow_two {m : ℕ} (hm : 60 ≤ m) :
    32 * (4 * m + 8) ^ 6 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 10 * (4 * (k + 1) + 8) ≤ 11 * (4 * k + 8) := by omega
    have hpow := Nat.pow_le_pow_left hstep 6
    have hmul :
        10 ^ 6 * (32 * (4 * (k + 1) + 8) ^ 6) ≤ 11 ^ 6 * (32 * (4 * k + 8) ^ 6) := by
      calc 10 ^ 6 * (32 * (4 * (k + 1) + 8) ^ 6)
          = 32 * (10 * (4 * (k + 1) + 8)) ^ 6 := by ring
        _ ≤ 32 * (11 * (4 * k + 8)) ^ 6 := Nat.mul_le_mul_left 32 hpow
        _ = 11 ^ 6 * (32 * (4 * k + 8) ^ 6) := by ring
    have hchain : 10 ^ 6 * (32 * (4 * (k + 1) + 8) ^ 6) ≤ 10 ^ 6 * 2 ^ (k + 1) := by
      calc 10 ^ 6 * (32 * (4 * (k + 1) + 8) ^ 6)
          ≤ 11 ^ 6 * (32 * (4 * k + 8) ^ 6) := hmul
        _ ≤ (2 * 10 ^ 6) * 2 ^ k := Nat.mul_le_mul (by norm_num) ih
        _ = 10 ^ 6 * 2 ^ (k + 1) := by rw [pow_succ']; ring
    exact Nat.le_of_mul_le_mul_left hchain (by norm_num)

private lemma nat_log_bound_of_ge {n : ℕ} (hn : 2 ^ 60 ≤ n) :
    32 * (4 * Nat.log 2 n + 8) ^ 6 ≤ n :=
  (poly_bound_pow_two (Nat.le_log_of_pow_le (by omega) hn)).trans
    (Nat.pow_log_le_self 2 (by omega))

private lemma tail_exp_le_inv {n : ℕ} (hn : 2 ≤ n) :
    8 * (2 : ℝ) ^ (-((4 * Nat.log 2 n + 8 : ℕ) : ℝ) / 2) ≤ (n : ℝ)⁻¹ := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hnat : 8 * n ≤ 2 ^ (2 * Nat.log 2 n + 4) := by
    have hsq : n ^ 2 < (2 ^ (Nat.log 2 n + 1)) ^ 2 := Nat.pow_lt_pow_left hlt (by omega)
    have h4 : 8 * n ≤ 4 * n ^ 2 := by nlinarith
    have hpow : 4 * (2 ^ (Nat.log 2 n + 1)) ^ 2 = 2 ^ (2 * Nat.log 2 n + 4) := by
      rw [← pow_mul]
      calc 4 * 2 ^ ((Nat.log 2 n + 1) * 2)
          = 2 ^ 2 * 2 ^ (2 * Nat.log 2 n + 2) := by ring_nf
        _ = 2 ^ (2 * Nat.log 2 n + 4) := by rw [← pow_add]; ring_nf
    omega
  have hreal : (8 : ℝ) * n ≤ (2 : ℝ) ^ (2 * Nat.log 2 n + 4) := by exact_mod_cast hnat
  have hexp :
      (2 : ℝ) ^ (-((4 * Nat.log 2 n + 8 : ℕ) : ℝ) / 2) =
        ((2 : ℝ) ^ (2 * Nat.log 2 n + 4))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    congr 1; push_cast; ring
  rw [hexp, ← div_eq_mul_inv]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * Nat.log 2 n + 4) := by positivity
  rw [div_le_iff₀ hpow_pos, ← div_eq_inv_mul, le_div_iff₀ hn_pos]
  linarith

/-- The probability that a random zero-one polynomial $P_n \in \mathcal{P}_n$ is divisible by
some cyclotomic polynomial $\Phi_k$ with $\varphi(k) \ge 2$ is $O(n^{-1})$. -/
theorem prob_cyclotomic_totient_ge_two_isBigO :
    (fun n : ℕ ↦ (ProbabilityTheory.uniformOn (polySet n)).real
      {P | ∃ k : ℕ, 2 ≤ k.totient ∧ Polynomial.cyclotomic k ℤ ∣ P}) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  classical
  refine IsBigO.of_bound 28 ?_
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 60)] with n hn
  have hn2 : 2 ≤ n := le_trans (by norm_num) hn
  have hn1 : 1 ≤ n := by omega
  have hL_bound := nat_log_bound_of_ge hn
  let L := 4 * Nat.log 2 n + 8
  have hL1 : 1 ≤ L := by omega
  let S : Set ℤ[X] := {P | ∃ k : ℕ, 2 ≤ k.totient ∧ Polynomial.cyclotomic k ℤ ∣ P}
  let Stail : Set ℤ[X] :=
    {P | ∃ H : ℤ[X], H.Monic ∧ H.IsSelfReciprocal ∧ H ∣ P ∧ L ≤ H.natDegree}
  let T2 : Finset ℕ := {3, 4, 6}
  let Tmid : Finset ℕ :=
    (Finset.Icc 3 (2 * L ^ 2)).filter (fun k ↦ 4 ≤ k.totient ∧ k.totient < L)
  have hsub :
      (polyFinset n).filter (· ∈ S) ⊆
        (polyFinset n).filter (· ∈ Stail) ∪
          T2.biUnion (fun k ↦ (polyFinset n).filter (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P)) ∪
          Tmid.biUnion
            (fun k ↦ (polyFinset n).filter (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P)) := by
    intro P hP
    rw [Finset.mem_filter] at hP
    rcases hP with ⟨hPmem, k, hk_tot, hk_dvd⟩
    have hk3 : 3 ≤ k := by
      by_contra! hk2
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
        simp_all [Nat.totient_zero, Nat.totient_one, Nat.totient_two]
    by_cases hkL : L ≤ k.totient
    · refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ?_)))
      refine Finset.mem_filter.mpr ⟨hPmem, Polynomial.cyclotomic k ℤ,
        Polynomial.cyclotomic.monic k ℤ, ?_, hk_dvd, ?_⟩
      · exact Polynomial.isSelfReciprocal_iff.mpr (Polynomial.reverse_cyclotomic_int (by omega))
      · rwa [Polynomial.natDegree_cyclotomic]
    · by_cases hk2 : k.totient = 2
      · refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ?_)))
        refine Finset.mem_biUnion.mpr ⟨k, ?_, Finset.mem_filter.mpr ⟨hPmem, hk_dvd⟩⟩
        rcases TauCeti.Nat.totient_le_two_iff.mp (by omega : k.totient ≤ 2) with
          rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [T2]
      · refine Finset.mem_union.mpr (Or.inr ?_)
        obtain ⟨t, ht⟩ := Nat.totient_even (by omega : 2 < k)
        have h4 : 4 ≤ k.totient := by omega
        have hk_le : k ≤ 2 * L ^ 2 :=
          (le_two_mul_totient_sq (by omega : 1 ≤ k)).trans
            (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))
        exact Finset.mem_biUnion.mpr ⟨k,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk3, hk_le⟩, h4, by omega⟩,
          Finset.mem_filter.mpr ⟨hPmem, hk_dvd⟩⟩
  have hcard_union :
      ((polyFinset n).filter (· ∈ S)).card ≤
        ((polyFinset n).filter (· ∈ Stail)).card +
          (∑ k ∈ T2, ((polyFinset n).filter (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P)).card) +
          (∑ k ∈ Tmid,
            ((polyFinset n).filter (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P)).card) := by
    calc ((polyFinset n).filter (· ∈ S)).card
        ≤ ((polyFinset n).filter (· ∈ Stail) ∪
            T2.biUnion (fun k ↦ (polyFinset n).filter (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P)) ∪
            Tmid.biUnion
              (fun k ↦ (polyFinset n).filter (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P))).card :=
          Finset.card_le_card hsub
      _ ≤ ((polyFinset n).filter (· ∈ Stail)).card +
            (T2.biUnion
              (fun k ↦ (polyFinset n).filter (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P))).card +
            (Tmid.biUnion
              (fun k ↦ (polyFinset n).filter (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P))).card :=
          le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ _ := Nat.add_le_add
          (Nat.add_le_add_left Finset.card_biUnion_le _) Finset.card_biUnion_le
  have htail_le :
      (((polyFinset n).filter (· ∈ Stail)).card : ℝ) / (2 : ℝ) ^ (n - 1) ≤ (n : ℝ)⁻¹ := by
    rw [← uniformOn_polySet_real hn1 Stail]
    exact (lem_reciprocal_degree hn1 hL1).trans (tail_exp_le_inv hn2)
  have hT2_le :
      (∑ k ∈ T2,
        (((polyFinset n).filter (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P)).card : ℝ) /
          (2 : ℝ) ^ (n - 1)) ≤ 26 * (n : ℝ)⁻¹ := by
    have h3 : (((polyFinset n).filter (fun P ↦ Polynomial.cyclotomic 3 ℤ ∣ P)).card : ℝ) /
        (2 : ℝ) ^ (n - 1) ≤ 2 * (3 : ℝ) / (n : ℝ) := by
      have h := prob_cyclotomic_dvd_le (k := 3) (by omega) hn2
      simpa [Nat.totient_prime (by decide : Nat.Prime 3)] using h
    have h4 : (((polyFinset n).filter (fun P ↦ Polynomial.cyclotomic 4 ℤ ∣ P)).card : ℝ) /
        (2 : ℝ) ^ (n - 1) ≤ 2 * (4 : ℝ) / (n : ℝ) := by
      have h := prob_cyclotomic_dvd_le (k := 4) (by omega) hn2
      simpa [show Nat.totient 4 / 2 = 1 by decide] using h
    have h6 : (((polyFinset n).filter (fun P ↦ Polynomial.cyclotomic 6 ℤ ∣ P)).card : ℝ) /
        (2 : ℝ) ^ (n - 1) ≤ 2 * (6 : ℝ) / (n : ℝ) := by
      have h := prob_cyclotomic_dvd_le (k := 6) (by omega) hn2
      simpa [show Nat.totient 6 / 2 = 1 by decide] using h
    dsimp only [T2]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have : 2 * (3 : ℝ) / (n : ℝ) + (2 * (4 : ℝ) / (n : ℝ) + 2 * (6 : ℝ) / (n : ℝ)) =
        26 * (n : ℝ)⁻¹ := by ring
    linarith
  have hTmid_le :
      (∑ k ∈ Tmid,
        (((polyFinset n).filter (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P)).card : ℝ) /
          (2 : ℝ) ^ (n - 1)) ≤ (n : ℝ)⁻¹ := by
    have h4L2_le_n : 4 * L ^ 2 ≤ n := by
      have hL8 : 8 ≤ L := by omega
      have hL4 : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L (by omega)
      calc 4 * L ^ 2 = 4 * L ^ 2 * 1 := by ring
        _ ≤ 32 * L ^ 2 * L ^ 4 := Nat.mul_le_mul (by omega) hL4
        _ = 32 * L ^ 6 := by ring
        _ ≤ n := hL_bound
    have hterm : ∀ k ∈ Tmid,
        (((polyFinset n).filter (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P)).card : ℝ) /
          (2 : ℝ) ^ (n - 1) ≤ (4 * (L : ℝ) ^ 2 / (n : ℝ)) ^ 2 := by
      intro k hk
      have hk_mem := Finset.mem_filter.mp hk
      have hk_range := Finset.mem_Icc.mp hk_mem.1
      have hd2 : 2 ≤ k.totient / 2 := by omega
      have h2k_le_4L2 : 2 * (k : ℝ) ≤ 4 * (L : ℝ) ^ 2 := by
        exact_mod_cast (by omega : 2 * k ≤ 4 * L ^ 2)
      have h4L2_real : 4 * (L : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast h4L2_le_n
      have hn_pos : (0 : ℝ) < n := by positivity
      have hbase_nonneg : 0 ≤ 2 * (k : ℝ) / (n : ℝ) := by positivity
      have hbase_le_one : 2 * (k : ℝ) / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
      have hpow_le : (2 * (k : ℝ) / (n : ℝ)) ^ (k.totient / 2) ≤ (2 * (k : ℝ) / (n : ℝ)) ^ 2 :=
        pow_le_pow_of_le_one hbase_nonneg hbase_le_one hd2
      have hsq_le : (2 * (k : ℝ) / (n : ℝ)) ^ 2 ≤ (4 * (L : ℝ) ^ 2 / (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hbase_nonneg (div_le_div_of_nonneg_right h2k_le_4L2 hn_pos.le) 2
      exact (prob_cyclotomic_dvd_le hk_range.1 hn2).trans (hpow_le.trans hsq_le)
    have hcardTmid : Tmid.card ≤ 2 * L ^ 2 :=
      (Finset.card_filter_le _ _).trans
        ((Finset.card_le_card (Finset.Icc_subset_Icc_left (by omega : 1 ≤ 3))).trans (by simp))
    have hL_real : (32 : ℝ) * (L : ℝ) ^ 6 ≤ (n : ℝ) := by exact_mod_cast hL_bound
    have hn_pos : (0 : ℝ) < n := by positivity
    calc ∑ k ∈ Tmid,
          (((polyFinset n).filter (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P)).card : ℝ) /
            (2 : ℝ) ^ (n - 1)
        ≤ ∑ _k ∈ Tmid, (4 * (L : ℝ) ^ 2 / (n : ℝ)) ^ 2 := Finset.sum_le_sum hterm
      _ = (Tmid.card : ℝ) * (4 * (L : ℝ) ^ 2 / (n : ℝ)) ^ 2 := by simp
      _ ≤ (2 * (L : ℝ) ^ 2) * (4 * (L : ℝ) ^ 2 / (n : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcardTmid) (by positivity)
      _ = (32 * (L : ℝ) ^ 6) / (n : ℝ) ^ 2 := by ring
      _ ≤ (n : ℝ) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hL_real (by positivity)
      _ = (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  rw [Real.norm_of_nonneg MeasureTheory.measureReal_nonneg, Real.norm_of_nonneg (by positivity),
    uniformOn_polySet_real hn1 S]
  have hcast :
      (((polyFinset n).filter (· ∈ S)).card : ℝ) ≤
        (((polyFinset n).filter (· ∈ Stail)).card : ℝ) +
          (∑ k ∈ T2,
            (((polyFinset n).filter (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P)).card : ℝ)) +
          (∑ k ∈ Tmid,
            (((polyFinset n).filter (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P)).card : ℝ)) := by
    have := (Nat.cast_le (α := ℝ)).mpr hcard_union
    push_cast at this
    exact this
  calc (((polyFinset n).filter (· ∈ S)).card : ℝ) / (2 : ℝ) ^ (n - 1)
      ≤ ((((polyFinset n).filter (· ∈ Stail)).card : ℝ) +
          (∑ k ∈ T2,
            (((polyFinset n).filter (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P)).card : ℝ)) +
          (∑ k ∈ Tmid,
            (((polyFinset n).filter (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P)).card : ℝ))) /
          (2 : ℝ) ^ (n - 1) := div_le_div_of_nonneg_right hcast h2n_pos.le
    _ = (((polyFinset n).filter (· ∈ Stail)).card : ℝ) / (2 : ℝ) ^ (n - 1) +
          (∑ k ∈ T2,
            (((polyFinset n).filter (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P)).card : ℝ) /
              (2 : ℝ) ^ (n - 1)) +
          (∑ k ∈ Tmid,
            (((polyFinset n).filter (fun P ↦ Polynomial.cyclotomic k ℤ ∣ P)).card : ℝ) /
              (2 : ℝ) ^ (n - 1)) := by
        simp only [add_div, Finset.sum_div]
    _ ≤ (n : ℝ)⁻¹ + 26 * (n : ℝ)⁻¹ + (n : ℝ)⁻¹ := by linarith
    _ = 28 * (n : ℝ)⁻¹ := by ring

end CyclotomicBound

section EvalNegOneExact

/-- A polynomial $P \in \mathbb{Z}[X]$ vanishes at $-1$ if and only if
$\Phi_2 = X + 1$ divides $P$. -/
theorem eval_neg_one_eq_zero_iff_cyclotomic_two_dvd (P : ℤ[X]) :
    P.eval (-1) = 0 ↔ Polynomial.cyclotomic 2 ℤ ∣ P := by
  rw [Polynomial.cyclotomic_two, show (X + 1 : ℤ[X]) = X - C (-1) by simp [sub_neg_eq_add],
    Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]

private lemma eval_neg_one_zeroOnePoly {n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Ioo 0 n) :
    let E := (Finset.Ioo 0 n).filter Even
    (zeroOnePoly n S).eval (-1) =
      1 + (-1 : ℤ) ^ n + ((S ∩ E).card : ℤ) - ((S \ E).card : ℤ) := by
  classical
  intro E
  have hsum : (∑ j ∈ S, (-1 : ℤ) ^ j) = ((S ∩ E).card : ℤ) - ((S \ E).card : ℤ) := by
    have hpart : S = (S ∩ E) ∪ (S \ E) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint (S ∩ E) (S \ E) :=
      disjoint_sdiff_self_right.mono_left Finset.inter_subset_right
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj]
    have heven : ∑ j ∈ S ∩ E, (-1 : ℤ) ^ j = ((S ∩ E).card : ℤ) := by
      have : ∀ j ∈ S ∩ E, (-1 : ℤ) ^ j = 1 := fun j hj ↦
        (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2.neg_one_pow
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_one]
    have hodd : ∑ j ∈ S \ E, (-1 : ℤ) ^ j = -((S \ E).card : ℤ) := by
      have : ∀ j ∈ S \ E, (-1 : ℤ) ^ j = -1 := fun j hj ↦ by
        have h1 := Finset.mem_sdiff.mp hj
        have hnotE : ¬ Even j := fun hev ↦ h1.2 (Finset.mem_filter.mpr ⟨hS h1.1, hev⟩)
        exact (Nat.not_even_iff_odd.mp hnotE).neg_one_pow
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    rw [heven, hodd, sub_eq_add_neg]
  simp only [zeroOnePoly, eval_add, eval_one, Polynomial.eval_finsetSum, eval_pow, eval_X]
  rw [hsum]
  ring

private lemma card_even_Ioo_odd (m : ℕ) :
    ((Finset.Ioo 0 (2 * m + 1)).filter Even).card = m := by
  let f : ℕ → ℕ := fun k ↦ 2 * k
  have heq : (Finset.Ioo 0 (2 * m + 1)).filter Even = (Finset.Icc 1 m).image f := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_image, Finset.mem_Icc, f]
    exact ⟨by rintro ⟨⟨_, _⟩, k, _⟩; exact ⟨k, ⟨by omega, by omega⟩, by omega⟩,
      by rintro ⟨k, ⟨_, _⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, k, by omega⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by dsimp [f] at h; omega)]
  simp

private lemma card_even_Ioo_even {m : ℕ} (hm : 1 ≤ m) :
    ((Finset.Ioo 0 (2 * m)).filter Even).card = m - 1 := by
  let f : ℕ → ℕ := fun k ↦ 2 * k
  have heq : (Finset.Ioo 0 (2 * m)).filter Even = (Finset.Icc 1 (m - 1)).image f := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_image, Finset.mem_Icc, f]
    exact ⟨by rintro ⟨⟨_, _⟩, k, _⟩; exact ⟨k, ⟨by omega, by omega⟩, by omega⟩,
      by rintro ⟨k, ⟨_, _⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, k, by omega⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by dsimp [f] at h; omega)]
  simp

private lemma card_symmDiff_eq {S E : Finset ℕ} :
    (symmDiff S E).card = (S \ E).card + (E \ S).card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1

private lemma card_polyFinset_eval_neg_one_eq_powersetCard {n k : ℕ} (hn : 1 ≤ n)
    (hiff : ∀ S ⊆ Finset.Ioo 0 n,
      (zeroOnePoly n S).eval (-1) = 0 ↔
        (symmDiff S ((Finset.Ioo 0 n).filter Even)).card = k) :
    ((polyFinset n).filter (fun P ↦ P.eval (-1) = 0)).card =
      ((Finset.Ioo 0 n).powersetCard k).card := by
  classical
  let I := Finset.Ioo 0 n
  let E := I.filter Even
  have hcard1 := card_polyFinset_filter_eq_powerset_filter hn (fun P ↦ P.eval (-1) = 0)
  have hcard2 :
      (I.powerset.filter (fun S ↦ (zeroOnePoly n S).eval (-1) = 0)).card =
        (I.powersetCard k).card := by
    refine Finset.card_bij (fun S _ ↦ symmDiff S E) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      rw [Finset.mem_powersetCard, Finset.symmDiff_def]
      exact ⟨Finset.union_subset (Finset.sdiff_subset.trans hS.1)
        (Finset.sdiff_subset.trans (Finset.filter_subset _ _)), (hiff S hS.1).mp hS.2⟩
    · intro S₁ _ S₂ _ heq
      have := congrArg (fun A ↦ symmDiff A E) heq
      simpa [symmDiff_symmDiff_cancel_right] using this
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hTE : symmDiff T E ⊆ I := by
        rw [Finset.symmDiff_def]
        exact Finset.union_subset (Finset.sdiff_subset.trans hT.1)
          (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
      refine ⟨symmDiff T E, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTE, ?_⟩,
        symmDiff_symmDiff_cancel_right (a := E) (b := T)⟩
      rw [hiff (symmDiff T E) hTE, symmDiff_symmDiff_cancel_right (a := E) (b := T)]
      exact hT.2
  exact hcard1.trans hcard2

/-- For $m \ge 1$, the uniform probability that $P_{2m+1}(-1) = 0$ equals
$2^{-2m} \binom{2m}{m}$. -/
theorem prob_eval_neg_one_odd {m : ℕ} (hm : 1 ≤ m) :
    (ProbabilityTheory.uniformOn (polySet (2 * m + 1))).real {P | P.eval (-1) = 0} =
      ((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m) := by
  classical
  have hn : 1 ≤ 2 * m + 1 := by omega
  rw [uniformOn_polySet_real hn {P | P.eval (-1) = 0}]
  have hiff : ∀ S ⊆ Finset.Ioo 0 (2 * m + 1),
      (zeroOnePoly (2 * m + 1) S).eval (-1) = 0 ↔
        (symmDiff S ((Finset.Ioo 0 (2 * m + 1)).filter Even)).card = m := by
    intro S hS
    set E := (Finset.Ioo 0 (2 * m + 1)).filter Even
    have hE : E.card = m := card_even_Ioo_odd m
    have hE_split : (S ∩ E).card + (E \ S).card = m := by
      rw [← hE, ← Finset.inter_comm E S, Finset.card_inter_add_card_sdiff]
    have heval := eval_neg_one_zeroOnePoly hS
    change (zeroOnePoly (2 * m + 1) S).eval (-1) =
      1 + (-1 : ℤ) ^ (2 * m + 1) + ((S ∩ E).card : ℤ) - ((S \ E).card : ℤ) at heval
    have hpow : (-1 : ℤ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    have heval' : (zeroOnePoly (2 * m + 1) S).eval (-1) =
        ((S ∩ E).card : ℤ) - ((S \ E).card : ℤ) := by
      rw [heval, hpow]
      ring
    rw [heval', card_symmDiff_eq]
    omega
  have hcard := card_polyFinset_eval_neg_one_eq_powersetCard hn hiff
  rw [Finset.card_powersetCard, Nat.card_Ioo] at hcard
  have hsub1 : (2 * m + 1) - 0 - 1 = 2 * m := by omega
  have hsub2 : (2 * m + 1) - 1 = 2 * m := by omega
  rw [hsub1] at hcard
  simp only [Set.mem_ofPred_eq] at *
  rw [hcard, hsub2]

/-- For $m \ge 1$, the uniform probability that $P_{2m}(-1) = 0$ equals
$2^{-(2m-1)} \binom{2m-1}{m+1}$. -/
theorem prob_eval_neg_one_even {m : ℕ} (hm : 1 ≤ m) :
    (ProbabilityTheory.uniformOn (polySet (2 * m))).real {P | P.eval (-1) = 0} =
      ((2 * m - 1).choose (m + 1) : ℝ) / (2 : ℝ) ^ (2 * m - 1) := by
  classical
  have hn : 1 ≤ 2 * m := by omega
  rw [uniformOn_polySet_real hn {P | P.eval (-1) = 0}]
  have hiff : ∀ S ⊆ Finset.Ioo 0 (2 * m),
      (zeroOnePoly (2 * m) S).eval (-1) = 0 ↔
        (symmDiff S ((Finset.Ioo 0 (2 * m)).filter Even)).card = m + 1 := by
    intro S hS
    set E := (Finset.Ioo 0 (2 * m)).filter Even
    have hE : E.card = m - 1 := card_even_Ioo_even hm
    have hE_split : (S ∩ E).card + (E \ S).card = m - 1 := by
      rw [← hE, ← Finset.inter_comm E S, Finset.card_inter_add_card_sdiff]
    have heval := eval_neg_one_zeroOnePoly hS
    change (zeroOnePoly (2 * m) S).eval (-1) =
      1 + (-1 : ℤ) ^ (2 * m) + ((S ∩ E).card : ℤ) - ((S \ E).card : ℤ) at heval
    have hpow : (-1 : ℤ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by omega⟩
    rw [heval, hpow, card_symmDiff_eq]
    omega
  have hcard := card_polyFinset_eval_neg_one_eq_powersetCard hn hiff
  rw [Finset.card_powersetCard, Nat.card_Ioo] at hcard
  have hsub1 : 2 * m - 0 - 1 = 2 * m - 1 := by omega
  rw [hsub1] at hcard
  simp only [Set.mem_ofPred_eq] at *
  rw [hcard]

end EvalNegOneExact

section StirlingAsymptotic

private lemma central_choose_div_pow_eq_stirling {m : ℕ} (hm : 1 ≤ m) :
    ((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m) =
      (1 / Real.sqrt (Real.pi * m)) *
        (Real.exp (Real.robbinsRem (2 * m)) / (Real.exp (Real.robbinsRem m)) ^ 2) := by
  have hnat : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    rwa [show 2 * m - m = m by omega] at this
  have hreal : ((2 * m).choose m : ℝ) * (m.factorial : ℝ) ^ 2 = ((2 * m).factorial : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at this; linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hfac_m := Real.factorial_eq_stirling_mul_exp_robbinsRem hm
  have hfac_2m := Real.factorial_eq_stirling_mul_exp_robbinsRem (by omega : 1 ≤ 2 * m)
  have hfac_m_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr m.factorial_pos
  have h2m_cast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  have hsqrt_2m : Real.sqrt (2 * Real.pi * ((2 * m : ℕ) : ℝ)) = 2 * Real.sqrt (Real.pi * m) := by
    rw [h2m_cast, show 2 * Real.pi * (2 * (m : ℝ)) = 2 ^ 2 * (Real.pi * m) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hsqrt_m_sq : (Real.sqrt (2 * Real.pi * m)) ^ 2 = 2 * Real.pi * m :=
    Real.sq_sqrt (by positivity)
  have hpow_2m : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) =
      (2 : ℝ) ^ (2 * m) * (((m : ℝ) / Real.exp 1) ^ m) ^ 2 := by
    rw [h2m_cast, mul_div_assoc, mul_pow]
    congr 1
    rw [mul_comm 2 m, pow_mul]
  have hchoose_eq : ((2 * m).choose m : ℝ) = ((2 * m).factorial : ℝ) / (m.factorial : ℝ) ^ 2 := by
    rw [← hreal]; field_simp [hfac_m_pos.ne']
  have hme_ne : ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
  have hexp_ne : Real.exp (Real.robbinsRem m) ≠ 0 := by positivity
  have hsqrt_ne : Real.sqrt (Real.pi * m) ≠ 0 := by positivity
  have hsq_pi : (Real.sqrt (Real.pi * m)) ^ 2 = Real.pi * m := Real.sq_sqrt (by positivity)
  rw [hchoose_eq, hfac_2m, hfac_m, hsqrt_2m, hpow_2m, mul_pow, mul_pow, hsqrt_m_sq]
  field_simp [hfac_m_pos.ne', hme_ne, hexp_ne, hsqrt_ne, Real.pi_ne_zero, hm_pos.ne']
  ring_nf
  rw [hsq_pi]

private lemma exp_robbinsRem_ratio_sub_one_abs_le {m : ℕ} (hm : 1 ≤ m) :
    |Real.exp (Real.robbinsRem (2 * m)) / (Real.exp (Real.robbinsRem m)) ^ 2 - 1| ≤
      1 / (2 * (m : ℝ)) := by
  have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hb_m := (abs_sub_le_iff.mp (Real.exp_robbinsRem_sub_abs_le hm))
  have hb_2m := (abs_sub_le_iff.mp (Real.exp_robbinsRem_sub_abs_le (by omega : 1 ≤ 2 * m)))
  have h2m_cast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  rw [h2m_cast] at hb_2m
  have hd1 : 1 / (72 * (m : ℝ) ^ 2) ≤ 1 / (12 * (m : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hd2 : 1 / (72 * (2 * (m : ℝ)) ^ 2) ≤ 1 / (12 * (2 * (m : ℝ))) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h1m_lo : 1 ≤ Real.exp (Real.robbinsRem m) := by linarith
  have h1m_hi : Real.exp (Real.robbinsRem m) ≤ 1 + 1 / (6 * (m : ℝ)) := by
    have : 1 / (12 * (m : ℝ)) + 1 / (12 * (m : ℝ)) = 1 / (6 * (m : ℝ)) := by ring
    linarith
  have hV_lo : 1 ≤ (Real.exp (Real.robbinsRem m)) ^ 2 := by nlinarith
  have hV_hi : (Real.exp (Real.robbinsRem m)) ^ 2 ≤ 1 + 1 / (2 * (m : ℝ)) := by
    have hsq := pow_le_pow_left₀ (by linarith) h1m_hi 2
    have h1 : 1 / (36 * (m : ℝ) ^ 2) ≤ 1 / (6 * (m : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h2 : (1 + 1 / (6 * (m : ℝ))) ^ 2 = 1 + 1 / (3 * (m : ℝ)) + 1 / (36 * (m : ℝ) ^ 2) := by
      ring
    have h3 : 1 / (3 * (m : ℝ)) + 1 / (6 * (m : ℝ)) = 1 / (2 * (m : ℝ)) := by ring
    linarith
  have hU_lo : 1 ≤ Real.exp (Real.robbinsRem (2 * m)) := by linarith
  have hU_hi : Real.exp (Real.robbinsRem (2 * m)) ≤ 1 + 1 / (2 * (m : ℝ)) := by
    have h1 : 1 / (12 * (2 * (m : ℝ))) + 1 / (12 * (2 * (m : ℝ))) ≤ 1 / (2 * (m : ℝ)) := by
      have : 1 / (12 * (2 * (m : ℝ))) + 1 / (12 * (2 * (m : ℝ))) = 1 / (12 * (m : ℝ)) := by ring
      have : 1 / (12 * (m : ℝ)) ≤ 1 / (2 * (m : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    linarith
  have hV_pos : 0 < (Real.exp (Real.robbinsRem m)) ^ 2 := by positivity
  have hratio_hi :
      Real.exp (Real.robbinsRem (2 * m)) / (Real.exp (Real.robbinsRem m)) ^ 2 ≤
        1 + 1 / (2 * (m : ℝ)) :=
    (div_le_div_of_nonneg_left (by linarith) zero_lt_one hV_lo).trans
      (by rw [div_one]; exact hU_hi)
  have hratio_lo :
      1 - 1 / (2 * (m : ℝ)) ≤
        Real.exp (Real.robbinsRem (2 * m)) / (Real.exp (Real.robbinsRem m)) ^ 2 := by
    have h1 : 1 - 1 / (2 * (m : ℝ)) ≤ 1 / (1 + 1 / (2 * (m : ℝ))) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (1 / (2 * (m : ℝ)))]
    have h2 : 1 / (1 + 1 / (2 * (m : ℝ))) ≤ 1 / (Real.exp (Real.robbinsRem m)) ^ 2 :=
      one_div_le_one_div_of_le hV_pos hV_hi
    have h3 : 1 / (Real.exp (Real.robbinsRem m)) ^ 2 ≤
        Real.exp (Real.robbinsRem (2 * m)) / (Real.exp (Real.robbinsRem m)) ^ 2 :=
      div_le_div_of_nonneg_right hU_lo hV_pos.le
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma central_choose_sub_sqrt_abs_le {m : ℕ} (hm : 1 ≤ m) :
    |((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m) - 1 / Real.sqrt (Real.pi * m)| ≤
      1 / ((m : ℝ) * Real.sqrt m) := by
  rw [central_choose_div_pow_eq_stirling hm]
  have hfact :
      (1 / Real.sqrt (Real.pi * m)) *
          (Real.exp (Real.robbinsRem (2 * m)) / (Real.exp (Real.robbinsRem m)) ^ 2) -
          1 / Real.sqrt (Real.pi * m) =
        (1 / Real.sqrt (Real.pi * m)) *
          (Real.exp (Real.robbinsRem (2 * m)) / (Real.exp (Real.robbinsRem m)) ^ 2 - 1) := by ring
  rw [hfact, abs_mul, abs_of_nonneg (by positivity)]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt_pi : 1 ≤ Real.sqrt Real.pi := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  have hinv_le : 1 / Real.sqrt (Real.pi * m) ≤ 1 / Real.sqrt m := by
    rw [Real.sqrt_mul Real.pi_pos.le m]
    exact one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_left (by positivity) hsqrt_pi)
  have hmul := mul_le_mul hinv_le (exp_robbinsRem_ratio_sub_one_abs_le hm)
    (abs_nonneg _) (by positivity)
  have hhalf : (1 / Real.sqrt m) * (1 / (2 * (m : ℝ))) ≤ 1 / ((m : ℝ) * Real.sqrt m) := by
    have : 1 / ((m : ℝ) * Real.sqrt m) = 2 * ((1 / Real.sqrt m) * (1 / (2 * (m : ℝ)))) := by
      field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']
    linarith [show (0 : ℝ) ≤ (1 / Real.sqrt m) * (1 / (2 * (m : ℝ))) by positivity]
  exact hmul.trans hhalf

private lemma choose_two_mul_sub_one_succ {m : ℕ} (hm : 1 ≤ m) :
    ((2 * m - 1).choose (m + 1) : ℝ) / (2 : ℝ) ^ (2 * m - 1) =
      ((m : ℝ) - 1) / ((m : ℝ) + 1) * (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · norm_num
  · have hnat1 : (2 * m - 1).choose (m + 1) * (m + 1).factorial * (m - 2).factorial =
        (2 * m - 1).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ 2 * m - 1)
      rwa [show 2 * m - 1 - (m + 1) = m - 2 by omega] at this
    have hnat2 : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
      rwa [show 2 * m - m = m by omega] at this
    have hfac2m : (2 * m).factorial = (2 * m) * (2 * m - 1).factorial := by
      have : 2 * m = (2 * m - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.factorial_succ, ← this]
    have hfacm1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
    have hfacm : m.factorial = m * (m - 1) * (m - 2).factorial := by
      have h1 : m = (m - 1) + 1 := by omega
      have h2 : m - 1 = (m - 2) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ, ← h1, h2, Nat.factorial_succ, ← h2]
      ring
    have hcross : 2 * (m + 1) * (2 * m - 1).choose (m + 1) = (m - 1) * (2 * m).choose m := by
      have hfpos : 0 < m * m.factorial * (m - 2).factorial :=
        Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos _)) (Nat.factorial_pos _)
      refine Nat.eq_of_mul_eq_mul_right hfpos ?_
      calc 2 * (m + 1) * (2 * m - 1).choose (m + 1) * (m * m.factorial * (m - 2).factorial)
          = 2 * m * ((2 * m - 1).choose (m + 1) *
              ((m + 1) * m.factorial) * (m - 2).factorial) := by ring
        _ = 2 * m * (2 * m - 1).factorial := by rw [← hfacm1, hnat1]
        _ = (2 * m).factorial := hfac2m.symm
        _ = (2 * m).choose m * m.factorial * m.factorial := hnat2.symm
        _ = (2 * m).choose m * m.factorial * (m * (m - 1) * (m - 2).factorial) := by
            conv_lhs => rhs; rw [hfacm]
        _ = (m - 1) * (2 * m).choose m * (m * m.factorial * (m - 2).factorial) := by ring
    have hcross_real :
        2 * ((m : ℝ) + 1) * ((2 * m - 1).choose (m + 1) : ℝ) =
          ((m : ℝ) - 1) * ((2 * m).choose m : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hcross
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at this
      exact this
    have h2_pow : (2 : ℝ) ^ (2 * m) = 2 * (2 : ℝ) ^ (2 * m - 1) := by
      have : 2 * m = (2 * m - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [h2_pow]
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hpow_ne : (2 : ℝ) ^ (2 * m - 1) ≠ 0 := by positivity
    field_simp [hm1_ne, hpow_ne]
    linarith

private lemma odd_sqrt_diff_abs_le {m : ℕ} (hm : 1 ≤ m) :
    |1 / Real.sqrt (Real.pi * m) - Real.sqrt (2 / (Real.pi * ((2 * m + 1 : ℕ) : ℝ)))| ≤
      1 / ((m : ℝ) * Real.sqrt m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_half_pos : (0 : ℝ) < (m : ℝ) + 1 / 2 := by linarith
  have h2m1_cast : ((2 * m + 1 : ℕ) : ℝ) = 2 * ((m : ℝ) + 1 / 2) := by push_cast; ring
  have hdiv_eq : 2 / (Real.pi * (2 * ((m : ℝ) + 1 / 2))) = 1 / (Real.pi * ((m : ℝ) + 1 / 2)) := by
    field_simp [Real.pi_ne_zero, hm_half_pos.ne']
  have hsqrt_eq :
      Real.sqrt (2 / (Real.pi * ((2 * m + 1 : ℕ) : ℝ))) =
        1 / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) := by
    rw [h2m1_cast, hdiv_eq, Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [hsqrt_eq]
  have hle : Real.sqrt (Real.pi * m) ≤ Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) :=
    Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
  rw [abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) hle))]
  have hs1 : Real.sqrt (Real.pi * m) ≠ 0 := by positivity
  have hs2 : Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) ≠ 0 := by positivity
  have hs3 : Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) + Real.sqrt (Real.pi * m) ≠ 0 := by
    positivity
  have hconj :
      (Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) - Real.sqrt (Real.pi * m)) *
        (Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) + Real.sqrt (Real.pi * m)) = Real.pi / 2 := by
    have h1 := Real.sq_sqrt (show 0 ≤ Real.pi * ((m : ℝ) + 1 / 2) by positivity)
    have h2 := Real.sq_sqrt (show 0 ≤ Real.pi * (m : ℝ) by positivity)
    nlinarith
  have hiden :
      1 / Real.sqrt (Real.pi * m) - 1 / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) =
        (Real.pi / 2) /
          (Real.sqrt (Real.pi * m) * Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) *
            (Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) + Real.sqrt (Real.pi * m))) := by
    rw [div_sub_div _ _ hs1 hs2,
      div_eq_div_iff (mul_ne_zero hs1 hs2) (mul_ne_zero (mul_ne_zero hs1 hs2) hs3)]
    linear_combination (Real.sqrt (Real.pi * m) * Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2))) * hconj
  have hden_ge :
      2 * (Real.pi * Real.sqrt Real.pi) * ((m : ℝ) * Real.sqrt m) ≤
        Real.sqrt (Real.pi * m) * Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) *
          (Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) + Real.sqrt (Real.pi * m)) := by
    have hmul1 : (Real.sqrt (Real.pi * m)) ^ 2 ≤
        Real.sqrt (Real.pi * m) * Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hle (by positivity)
    have hmul2 := mul_le_mul hmul1
      (by linarith :
        2 * Real.sqrt (Real.pi * m) ≤
          Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) + Real.sqrt (Real.pi * m))
      (by positivity) (by positivity)
    have hcube : (Real.sqrt (Real.pi * m)) ^ 3 =
        Real.pi * Real.sqrt Real.pi * ((m : ℝ) * Real.sqrt m) := by
      rw [Real.sqrt_mul Real.pi_pos.le m, mul_pow,
        show (Real.sqrt Real.pi) ^ 3 = Real.pi * Real.sqrt Real.pi by
          rw [pow_succ, Real.sq_sqrt Real.pi_pos.le],
        show (Real.sqrt m) ^ 3 = (m : ℝ) * Real.sqrt m by
          rw [pow_succ, Real.sq_sqrt hm_pos.le]]
    linarith [show 2 * (Real.sqrt (Real.pi * m)) ^ 3 =
      (Real.sqrt (Real.pi * m)) ^ 2 * (2 * Real.sqrt (Real.pi * m)) by ring]
  have hpi1 : 1 ≤ Real.sqrt Real.pi := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  rw [hiden]
  calc (Real.pi / 2) /
        (Real.sqrt (Real.pi * m) * Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) *
          (Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) + Real.sqrt (Real.pi * m)))
      ≤ (Real.pi / 2) / (2 * (Real.pi * Real.sqrt Real.pi) * ((m : ℝ) * Real.sqrt m)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = 1 / (4 * Real.sqrt Real.pi * ((m : ℝ) * Real.sqrt m)) := by
        field_simp [Real.pi_ne_zero]; ring
    _ ≤ 1 / ((m : ℝ) * Real.sqrt m) :=
        one_div_le_one_div_of_le (by positivity)
          (le_mul_of_one_le_left (by positivity) (by linarith))

private lemma rpow_neg_three_halves_eq {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(3 / 2 : ℝ)) = ((n : ℝ) * Real.sqrt n)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow]
  congr 1
  calc (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ ((1 : ℝ) + 1 / 2) := by norm_num
    _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_add hn_pos 1 (1 / 2)
    _ = (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]

/-- Second-order Stirling asymptotic expansion for $\mathbb{P}(P_n(-1) = 0)$:
$\mathbb{P}(P_n(-1) = 0) = \sqrt{2 / (\pi n)} + O(n^{-3/2})$. -/
theorem prob_eval_neg_one_sub_sqrt_isBigO :
    (fun n : ℕ ↦ (ProbabilityTheory.uniformOn (polySet n)).real {P | P.eval (-1) = 0} -
      Real.sqrt (2 / (Real.pi * (n : ℝ)))) =O[Filter.atTop]
      (fun n : ℕ ↦ ((n : ℝ) ^ (-(3 / 2 : ℝ)))) := by
  refine IsBigO.of_bound 12 ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
  have hn1 : 1 ≤ n := by omega
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), rpow_neg_three_halves_eq hn1]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [show m + m = 2 * m by ring, prob_eval_neg_one_even hm, choose_two_mul_sub_one_succ hm]
    have h2m_cast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    have hsqrt_even :
        Real.sqrt (2 / (Real.pi * ((2 * m : ℕ) : ℝ))) = 1 / Real.sqrt (Real.pi * m) := by
      rw [h2m_cast, show 2 / (Real.pi * (2 * (m : ℝ))) = 1 / (Real.pi * m) by ring,
        Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [hsqrt_even]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let A := ((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)
    let B := 1 / Real.sqrt (Real.pi * m)
    have hsplit : ((m : ℝ) - 1) / ((m : ℝ) + 1) * A - B =
        ((m : ℝ) - 1) / ((m : ℝ) + 1) * (A - B) + (-2 / ((m : ℝ) + 1)) * B := by
      field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
    have hcoef_le : |((m : ℝ) - 1) / ((m : ℝ) + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (m : ℝ) + 1), div_le_one (by positivity),
        abs_le]
      constructor <;> linarith
    have h2_le : |-2 / ((m : ℝ) + 1)| ≤ 2 / (m : ℝ) := by
      rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by positivity : 0 < (m : ℝ) + 1)]
      exact div_le_div_of_nonneg_left (by norm_num) hm_pos (by linarith)
    have hB_le : |B| ≤ 1 / Real.sqrt m := by
      dsimp [B]
      rw [abs_of_nonneg (by positivity), Real.sqrt_mul Real.pi_pos.le m]
      exact one_div_le_one_div_of_le (by positivity)
        (le_mul_of_one_le_left (by positivity)
          (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])))
    have htri : |((m : ℝ) - 1) / ((m : ℝ) + 1) * A - B| ≤ 3 / ((m : ℝ) * Real.sqrt m) := by
      calc |((m : ℝ) - 1) / ((m : ℝ) + 1) * A - B|
          = |((m : ℝ) - 1) / ((m : ℝ) + 1) * (A - B) + (-2 / ((m : ℝ) + 1)) * B| := by rw [hsplit]
        _ ≤ |((m : ℝ) - 1) / ((m : ℝ) + 1)| * |A - B| + |-2 / ((m : ℝ) + 1)| * |B| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ 1 * (1 / ((m : ℝ) * Real.sqrt m)) + (2 / (m : ℝ)) * (1 / Real.sqrt m) :=
            add_le_add (mul_le_mul hcoef_le (central_choose_sub_sqrt_abs_le hm)
              (abs_nonneg _) zero_le_one) (mul_le_mul h2_le hB_le (abs_nonneg _) (by positivity))
        _ = 3 / ((m : ℝ) * Real.sqrt m) := by ring
    have hcomp :
        3 / ((m : ℝ) * Real.sqrt m) ≤ 12 * (((2 * m : ℕ) : ℝ) * Real.sqrt (2 * m))⁻¹ := by
      rw [h2m_cast, ← one_div]
      have hsqrt_le : Real.sqrt (2 * (m : ℝ)) ≤ 2 * Real.sqrt m := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
        nlinarith [Real.sqrt_nonneg m]
      have hden : (2 * (m : ℝ)) * Real.sqrt (2 * (m : ℝ)) ≤ 4 * ((m : ℝ) * Real.sqrt m) := by
        nlinarith [mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 2 * (m : ℝ))]
      calc 3 / ((m : ℝ) * Real.sqrt m)
          = 12 * (1 / (4 * ((m : ℝ) * Real.sqrt m))) := by ring
        _ ≤ 12 * (1 / ((2 * (m : ℝ)) * Real.sqrt (2 * (m : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (one_div_le_one_div_of_le (by positivity) hden) (by norm_num)
    exact htri.trans (by simpa [h2m_cast] using hcomp)
  · have hm : 1 ≤ m := by omega
    rw [prob_eval_neg_one_odd hm]
    have htri :
        |((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m) -
            Real.sqrt (2 / (Real.pi * ((2 * m + 1 : ℕ) : ℝ)))| ≤
          2 / ((m : ℝ) * Real.sqrt m) := by
      calc |((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m) -
              Real.sqrt (2 / (Real.pi * ((2 * m + 1 : ℕ) : ℝ)))|
          ≤ |((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m) - 1 / Real.sqrt (Real.pi * m)| +
              |1 / Real.sqrt (Real.pi * m) -
                Real.sqrt (2 / (Real.pi * ((2 * m + 1 : ℕ) : ℝ)))| := by
            simpa [sub_add_sub_cancel] using abs_add_le
              (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m) - 1 / Real.sqrt (Real.pi * m))
              (1 / Real.sqrt (Real.pi * m) -
                Real.sqrt (2 / (Real.pi * ((2 * m + 1 : ℕ) : ℝ))))
        _ ≤ 1 / ((m : ℝ) * Real.sqrt m) + 1 / ((m : ℝ) * Real.sqrt m) :=
            add_le_add (central_choose_sub_sqrt_abs_le hm) (odd_sqrt_diff_abs_le hm)
        _ = 2 / ((m : ℝ) * Real.sqrt m) := by ring
    have h2m1_cast : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hsqrt_le : Real.sqrt (2 * (m : ℝ) + 1) ≤ 2 * Real.sqrt m := by
      calc Real.sqrt (2 * (m : ℝ) + 1) ≤ Real.sqrt (4 * (m : ℝ)) :=
            Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt m := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
    have hden :
        (2 * (m : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 1) ≤ 6 * ((m : ℝ) * Real.sqrt m) := by
      have := mul_le_mul (by linarith : 2 * (m : ℝ) + 1 ≤ 3 * m) hsqrt_le
        (by positivity) (by positivity)
      linarith
    have hcomp :
        2 / ((m : ℝ) * Real.sqrt m) ≤
          12 * (((2 * m + 1 : ℕ) : ℝ) * Real.sqrt (2 * m + 1))⁻¹ := by
      rw [h2m1_cast, ← one_div]
      calc 2 / ((m : ℝ) * Real.sqrt m)
          = 12 * (1 / (6 * ((m : ℝ) * Real.sqrt m))) := by ring
        _ ≤ 12 * (1 / ((2 * (m : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left
              (one_div_le_one_div_of_le (by positivity) hden) (by norm_num)
    exact htri.trans (by simpa [h2m1_cast] using hcomp)

/-- Corollary of the Stirling asymptotic:
$\mathbb{P}(P_n(-1) = 0) = \sqrt{2 / (\pi n)} + O(n^{-1})$. -/
theorem prob_eval_neg_one_sub_sqrt_isBigO_inv :
    (fun n : ℕ ↦ (ProbabilityTheory.uniformOn (polySet n)).real {P | P.eval (-1) = 0} -
      Real.sqrt (2 / (Real.pi * (n : ℝ)))) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  have hrpow :
      (fun n : ℕ ↦ ((n : ℝ) ^ (-(3 / 2 : ℝ)))) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      rpow_neg_three_halves_eq hn, one_mul]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsq1 : 1 ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
    exact inv_anti₀ hn_pos (le_mul_of_one_le_right hn_pos.le hsq1)
  exact prob_eval_neg_one_sub_sqrt_isBigO.trans hrpow

end StirlingAsymptotic

end Papers.arxiv_2609_26771
