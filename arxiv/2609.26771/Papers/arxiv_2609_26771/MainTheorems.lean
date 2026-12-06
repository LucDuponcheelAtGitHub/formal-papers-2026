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
public import Papers.arxiv_2609_26771.Defs
public import Papers.arxiv_2609_26771.ReciprocalFactor

import PaperLib.Algebra.Polynomial.SelfReciprocal
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.GaussLemma
import Papers.arxiv_2609_26771.CyclotomicDivisors
import Papers.arxiv_2609_26771.FlipAndReciprocalTail
import Papers.arxiv_2609_26771.Rigidity

/-!
# Main Theorems: Odlyzko--Poonen Conjecture and Irreducibility of the Noncyclotomic Part

This module establishes the main results of Constantin Kogler's *"The Odlyzko--Poonen conjecture on
irreducibility of random polynomials"* (`arXiv:2609.26771v2`).

## Main declarations

* `Papers.arxiv_2609_26771.eq_noncyclotomic`: super-polynomial decay
  $\mathbb{P}(P_n \text{ reducible over } \mathbb{Q} \text{ without cyclotomic divisor})
  = O_A(n^{-A})$ for every $A \in \mathbb{R}$.
* `Papers.arxiv_2609_26771.eq_asymptoticexpansion`: sharp asymptotic expansion
  $\mathbb{P}(P_n \text{ reducible over } \mathbb{Q}) = \sqrt{2 / (\pi n)} + O(n^{-1})$.
* `Papers.arxiv_2609_26771.thm_main`: unconditional proof of the Odlyzko--Poonen conjecture,
  $\mathbb{P}(P_n \text{ irreducible over } \mathbb{Q}) \to 1$ as $n \to \infty$.
* `Papers.arxiv_2609_26771.thm_irred_fac_one`: base case $n = 1$ ($\mathcal{P}_1 = \{\Phi_2\}$).
* `Papers.arxiv_2609_26771.thm_irred_fac`: irreducibility of the noncyclotomic part $I$ in
  $P_n = \Phi I$, both unconditionally ($n \ge 2$, probability $\ge 1 - C \exp(-c n / (\log n)^4)$)
  and with $\deg \Phi \le n^{\alpha}$ for fixed $0 < \alpha < 1$ ($n \ge 1$, probability
  $\ge 1 - C_{\alpha} e^{-c_{\alpha} n^{\alpha}}$).

## Source correspondence

* `sections/reciprocal-factors-and-sharp-rate.tex:200-203` (Equation (3.1)):
  `eq_noncyclotomic`.
* `sections/introduction.tex:17-26` (Theorem 1.1 / Equation (1.1)): `thm_main`,
  `eq_asymptoticexpansion`.
* `sections/introduction.tex:32-37` (Theorem 1.2): `thm_irred_fac`, with
  `thm_irred_fac_one` documenting the $n = 1$ boundary where $\log 1 = 0$.
-/

public section

namespace Papers.arxiv_2609_26771

open Asymptotics Filter Polynomial ProbabilityTheory MeasureTheory
open scoped BigOperators

section DecayHelpers

private lemma log_le_six_mul_rpow_sixth {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : Real.log ((n : ℝ) ^ (1 / 6 : ℝ)) ≤ (n : ℝ) ^ (1 / 6 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos _)
  have h2 : Real.log ((n : ℝ) ^ (1 / 6 : ℝ)) = (1 / 6 : ℝ) * Real.log (n : ℝ) :=
    Real.log_rpow hn_pos (1 / 6 : ℝ)
  linarith

private lemma log_le_two_mul_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hsq_pos
  have h2 : Real.log (Real.sqrt (n : ℝ)) = (1 / 2 : ℝ) * Real.log (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hn_pos]
  linarith

private lemma three_fourths_pow_le_exp (n : ℕ) :
    (3 / 4 : ℝ) ^ ((n - 1) / 4) ≤ Real.exp (1 / 4 : ℝ) * Real.exp (-(n : ℝ) / 16) := by
  have h34_exp : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) h34_exp ((n - 1) / 4)
  rw [← Real.exp_nat_mul] at h1
  have hexp_ge : (n : ℝ) / 16 - 1 / 4 ≤ (((n - 1) / 4 : ℕ) : ℝ) * (1 / 4 : ℝ) := by
    have hdiv : (n : ℝ) ≤ 4 * (((n - 1) / 4 : ℕ) : ℝ) + 4 := by
      exact_mod_cast (by omega : n ≤ 4 * ((n - 1) / 4) + 4)
    linarith
  have h2 : Real.exp ((((n - 1) / 4 : ℕ) : ℝ) * -(1 / 4 : ℝ)) ≤
      Real.exp (1 / 4 : ℝ) * Real.exp (-(n : ℝ) / 16) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  exact h1.trans h2

private lemma isBigO_three_fourths_pow_neg_rpow (A : ℝ) :
    (fun n : ℕ ↦ (3 / 4 : ℝ) ^ ((n - 1) / 4)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A)) := by
  let m : ℕ := Nat.ceil (max A 0) + 1
  let N₀ : ℕ := max 16 ((128 * m) ^ 2 + 1)
  refine IsBigO.of_bound (Real.exp (1 / 4 : ℝ)) ?_
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn16
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hm_ge : A ≤ (m : ℝ) :=
    (le_max_left A 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ (Nat.ceil _)))
  have hpow_le : (3 / 4 : ℝ) ^ ((n - 1) / 4) ≤ Real.exp (1 / 4 : ℝ) * Real.exp (-(n : ℝ) / 16) :=
    three_fourths_pow_le_exp n
  have hsqrt_bound : (m : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) / 16 := by
    have hbd : (128 * (m : ℝ)) ^ 2 ≤ (n : ℝ) := by
      have hbd0 : (((128 * m) ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) :=
        by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
      push_cast at hbd0
      exact hbd0
    have hsqrt_ge : 128 * (m : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 128 * (m : ℝ))]
      exact Real.sqrt_le_sqrt hbd
    have hn_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    calc (m : ℝ) * Real.log (n : ℝ)
        ≤ (m : ℝ) * (2 * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (log_le_two_mul_sqrt hn1) (by positivity)
      _ = (2 * (m : ℝ)) * Real.sqrt (n : ℝ) := by ring
      _ ≤ (Real.sqrt (n : ℝ) / 64) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = (Real.sqrt (n : ℝ)) ^ 2 / 64 := by ring
      _ = (n : ℝ) / 64 := by rw [hn_sq]
      _ ≤ (n : ℝ) / 16 := by linarith
  have hn_rpow_le : (n : ℝ) ^ A ≤ Real.exp ((n : ℝ) / 16) := by
    calc (n : ℝ) ^ A = Real.exp (A * Real.log (n : ℝ)) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm]
      _ ≤ Real.exp ((m : ℝ) * Real.log (n : ℝ)) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm_ge ?_)
          exact Real.log_nonneg (by exact_mod_cast hn1)
      _ ≤ Real.exp ((n : ℝ) / 16) := Real.exp_le_exp.mpr hsqrt_bound
  have hneg_le : Real.exp (-(n : ℝ) / 16) ≤ (n : ℝ) ^ (-A) := by
    rw [Real.rpow_neg hn_pos.le, show -(n : ℝ) / 16 = -((n : ℝ) / 16) by ring, Real.exp_neg]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos A) hn_rpow_le
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (3 / 4 : ℝ) ^ ((n - 1) / 4)
      ≤ Real.exp (1 / 4 : ℝ) * Real.exp (-(n : ℝ) / 16) := hpow_le
    _ ≤ Real.exp (1 / 4 : ℝ) * (n : ℝ) ^ (-A) :=
        mul_le_mul_of_nonneg_left hneg_le (Real.exp_pos _).le

private lemma isBigO_exp_neg_div_log_pow_four (c : ℝ) (hc : 0 < c) (A : ℝ) :
    (fun n : ℕ ↦ Real.exp (-(c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-A)) := by
  let m : ℕ := Nat.ceil (max A 0) + 1
  let K0 : ℕ := Nat.ceil ((m : ℝ) * 6 ^ 5 / c) + 1
  let N₀ : ℕ := max 2 (K0 ^ 6)
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hm_ge : A ≤ (m : ℝ) :=
    (le_max_left A 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ (Nat.ceil _)))
  have hK0_le : (m : ℝ) * 6 ^ 5 / c ≤ (K0 : ℝ) := by
    dsimp [K0]
    exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ (Nat.ceil _))
  have hK0_pow : (K0 : ℝ) ^ 6 ≤ (n : ℝ) := by
    exact_mod_cast le_trans (le_max_right _ _) hn
  have hK0_rpow : (K0 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hK0_pow (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_natCast (K0 : ℝ) 6, ← Real.rpow_mul (by positivity),
      show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    exact h
  have hsixth_ge : (m : ℝ) * 6 ^ 5 ≤ c * (n : ℝ) ^ (1 / 6 : ℝ) := by
    have h1 : (m : ℝ) * 6 ^ 5 ≤ c * (K0 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hK0_le hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    exact h1.trans (mul_le_mul_of_nonneg_left hK0_rpow hc.le)
  have hlog5 : (Real.log (n : ℝ)) ^ 5 ≤ 6 ^ 5 * (n : ℝ) ^ (5 / 6 : ℝ) := by
    have h := pow_le_pow_left₀ hlog_pos.le (log_le_six_mul_rpow_sixth hn1) 5
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 6 : ℝ)) 5, ← Real.rpow_mul hn_pos.le,
      show (1 / 6 : ℝ) * ((5 : ℕ) : ℝ) = 5 / 6 by norm_num] at h
    exact h
  have h56 : (n : ℝ) ^ (5 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  have hmain_exp : (m : ℝ) * (Real.log (n : ℝ)) ^ 5 ≤ c * (n : ℝ) := by
    calc (m : ℝ) * (Real.log (n : ℝ)) ^ 5
        ≤ (m : ℝ) * (6 ^ 5 * (n : ℝ) ^ (5 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog5 (by positivity)
      _ = ((m : ℝ) * 6 ^ 5) * (n : ℝ) ^ (5 / 6 : ℝ) := by ring
      _ ≤ (c * (n : ℝ) ^ (1 / 6 : ℝ)) * (n : ℝ) ^ (5 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_right hsixth_ge (by positivity)
      _ = c * ((n : ℝ) ^ (5 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) := by ring
      _ = c * (n : ℝ) := by rw [h56]
  have hdiv_le : (m : ℝ) * Real.log (n : ℝ) ≤ (c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4 := by
    rw [le_div_iff₀ (pow_pos hlog_pos 4)]
    have heq : (m : ℝ) * Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ 4 =
        (m : ℝ) * (Real.log (n : ℝ)) ^ 5 := by ring
    rwa [heq]
  have hn_rpow_le : (n : ℝ) ^ A ≤ Real.exp ((c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) := by
    calc (n : ℝ) ^ A = Real.exp (A * Real.log (n : ℝ)) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm]
      _ ≤ Real.exp ((m : ℝ) * Real.log (n : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm_ge hlog_pos.le)
      _ ≤ Real.exp ((c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) := Real.exp_le_exp.mpr hdiv_le
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
    Real.rpow_neg hn_pos.le, show -(c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4 =
      -((c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) by ring, Real.exp_neg]
  exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos A) hn_rpow_le

end DecayHelpers

section MainProofs

private lemma not_isCyclotomicProduct_of_no_cyclotomic_dvd {P H : ℤ[X]} (hH_pos : 0 < H.natDegree)
    (hHdvd : H ∣ P) (hno : ∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ P) :
    ¬ IsCyclotomicProduct H := by
  intro hH
  rcases (isCyclotomicProduct_def H).mp hH with ⟨S, hS, rfl⟩
  have hS_ne : S ≠ 0 := by
    rintro rfl
    simp at hH_pos
  obtain ⟨k, hkS⟩ := Multiset.exists_mem_of_ne_zero hS_ne
  have hkdvd : Polynomial.cyclotomic k ℤ ∣ (S.map (fun j ↦ Polynomial.cyclotomic j ℤ)).prod :=
    Multiset.dvd_prod (Multiset.mem_map.mpr ⟨k, hkS, rfl⟩)
  exact hno k (hS k hkS) (hkdvd.trans hHdvd)

/-- Super-polynomial decay for reducible polynomials without a cyclotomic divisor
(Equation (3.1)): for every $A \in \mathbb{R}$,
$\mathbb{P}(P_n \text{ is reducible over } \mathbb{Q} \text{ and has no cyclotomic divisor})
= O_A(n^{-A})$. -/
theorem eq_noncyclotomic (A : ℝ) :
    (fun n : ℕ ↦ (ProbabilityTheory.uniformOn (polySet n)).real
      {P | ¬ Irreducible (P.map (Int.castRingHom ℚ)) ∧
        ∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ P}) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-A)) := by
  classical
  obtain ⟨c, C, hc_pos, hC_pos, hrec⟩ := prop_reciprocal
  let E (n : ℕ) : Set ℤ[X] :=
    {P | ¬ Irreducible (P.map (Int.castRingHom ℚ)) ∧
      ∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ P}
  let E_twin (n : ℕ) : Set ℤ[X] :=
    {P | ∃ Q ∈ polySet n, Q ≠ P ∧ Q ≠ P.reverse ∧
      modFourReduce (Q * Q.reverse) = modFourReduce (P * P.reverse)}
  let E_rec : Set ℤ[X] :=
    {P | ∃ H : ℤ[X], H.Monic ∧ H.IsSelfReciprocal ∧ H ∣ P ∧ ¬ IsCyclotomicProduct H}
  have hsub : ∀ n : ℕ, 2 ≤ n →
      (ProbabilityTheory.uniformOn (polySet n)).real (E n) ≤
        8 * (3 / 4 : ℝ) ^ ((n - 1) / 4) +
          C * Real.exp (-(c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hcard_le : ((polyFinset n).filter (· ∈ E n)).card ≤
        ((polyFinset n).filter (· ∈ E_twin n)).card +
          ((polyFinset n).filter (· ∈ E_rec)).card := by
      refine (Finset.card_le_card (t := (polyFinset n).filter (· ∈ E_twin n) ∪
          (polyFinset n).filter (· ∈ E_rec)) fun P hP ↦ ?_).trans (Finset.card_union_le _ _)
      rw [Finset.mem_filter] at hP
      have hPset : P ∈ polySet n := (polySet_def n).symm ▸ Finset.mem_coe.mpr hP.1
      have hPmon : P.Monic := monic_of_mem_polySet hn1 hPset
      have hPdeg : 0 < P.natDegree := by rw [natDegree_of_mem_polySet hn1 hPset]; omega
      obtain ⟨U, V, hUmon, hVmon, hUdeg, hVdeg, hPUV⟩ :=
        (not_irreducible_map_rat_iff hPmon hPdeg).mp hP.2.1
      obtain ⟨_, _, hQmem, hQQ, _, _, hQ_iff⟩ :=
        lem_flip hn1 hPset hPUV hUmon hVmon hUdeg hVdeg
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hrec_uv : V.IsSelfReciprocal ∨ U.IsSelfReciprocal
      · right
        refine ⟨hP.1, ?_⟩
        rcases hrec_uv with hVsr | hUsr
        · exact ⟨V, hVmon, hVsr, ⟨U, by rw [hPUV, mul_comm]⟩,
            not_isCyclotomicProduct_of_no_cyclotomic_dvd hVdeg
              ⟨U, by rw [hPUV, mul_comm]⟩ hP.2.2⟩
        · exact ⟨U, hUmon, hUsr, ⟨V, hPUV⟩,
            not_isCyclotomicProduct_of_no_cyclotomic_dvd hUdeg ⟨V, hPUV⟩ hP.2.2⟩
      · left
        have hQ_ne : U * V.reverse ≠ P ∧ U * V.reverse ≠ P.reverse := by
          have h := mt hQ_iff.mp hrec_uv
          rwa [not_or] at h
        exact ⟨hP.1, U * V.reverse, hQmem, hQ_ne.1, hQ_ne.2, congrArg modFourReduce hQQ⟩
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    have hcast : (((polyFinset n).filter (· ∈ E n)).card : ℝ) ≤
        (((polyFinset n).filter (· ∈ E_twin n)).card : ℝ) +
          (((polyFinset n).filter (· ∈ E_rec)).card : ℝ) := by
      exact_mod_cast hcard_le
    calc (ProbabilityTheory.uniformOn (polySet n)).real (E n)
        = (((polyFinset n).filter (· ∈ E n)).card : ℝ) / (2 : ℝ) ^ (n - 1) :=
          uniformOn_polySet_real hn1 (E n)
      _ ≤ (((polyFinset n).filter (· ∈ E_twin n)).card : ℝ) / (2 : ℝ) ^ (n - 1) +
            (((polyFinset n).filter (· ∈ E_rec)).card : ℝ) / (2 : ℝ) ^ (n - 1) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right hcast hden_pos.le
      _ = (ProbabilityTheory.uniformOn (polySet n)).real (E_twin n) +
            (ProbabilityTheory.uniformOn (polySet n)).real E_rec := by
          rw [← uniformOn_polySet_real hn1 (E_twin n), ← uniformOn_polySet_real hn1 E_rec]
      _ ≤ 8 * (3 / 4 : ℝ) ^ ((n - 1) / 4) +
            C * Real.exp (-(c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) :=
          add_le_add (thm_rigidity hn1) (hrec n hn)
  have hsum_bigO :
      (fun n : ℕ ↦ 8 * (3 / 4 : ℝ) ^ ((n - 1) / 4) +
        C * Real.exp (-(c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-A)) :=
    ((isBigO_three_fourths_pow_neg_rpow A).const_mul_left 8).add
      ((isBigO_exp_neg_div_log_pow_four c hc_pos A).const_mul_left C)
  refine (IsBigO.of_bound 1 ?_).trans hsum_bigO
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [one_mul, Real.norm_of_nonneg MeasureTheory.measureReal_nonneg,
    Real.norm_of_nonneg (by positivity)]
  exact hsub n hn

private lemma not_irreducible_of_eval_neg_one_zero {n : ℕ} (hn : 2 ≤ n) {P : ℤ[X]}
    (hP : P ∈ polySet n) (heval : P.eval (-1) = 0) :
    ¬ Irreducible (P.map (Int.castRingHom ℚ)) := by
  have hn1 : 1 ≤ n := by omega
  have hPmon := monic_of_mem_polySet hn1 hP
  have hPdeg := natDegree_of_mem_polySet hn1 hP
  have hPdeg_pos : 0 < P.natDegree := by omega
  rw [not_irreducible_map_rat_iff hPmon hPdeg_pos]
  have hdvd : (X + 1 : ℤ[X]) ∣ P := by
    rw [← Polynomial.cyclotomic_two ℤ, ← eval_neg_one_eq_zero_iff_cyclotomic_two_dvd]
    exact heval
  obtain ⟨Q, hQ⟩ := hdvd
  have hX1 : (X + 1 : ℤ[X]).Monic := by simpa using Polynomial.monic_X_add_C (1 : ℤ)
  have hQmon : Q.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hQ
    rw [hPmon.leadingCoeff, Polynomial.leadingCoeff_mul, hX1.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hQdeg : 0 < Q.natDegree := by
    have hdeg := congrArg Polynomial.natDegree hQ
    rw [hPdeg, hX1.natDegree_mul' hQmon.ne_zero,
      show (X + 1 : ℤ[X]) = X + C 1 by simp, Polynomial.natDegree_X_add_C] at hdeg
    omega
  exact ⟨X + 1, Q, hX1, hQmon, by simp, hQdeg, hQ⟩

/-- Sharp asymptotic expansion for the reducibility probability (Equation (1.1)):
$$\mathbb{P}(P_n \text{ is reducible over } \mathbb{Q}) = \sqrt{\frac{2}{\pi n}} + O(n^{-1}).$$ -/
theorem eq_asymptoticexpansion :
    (fun n : ℕ ↦ (ProbabilityTheory.uniformOn (polySet n)).real
      {P | ¬ Irreducible (P.map (Int.castRingHom ℚ))} -
        Real.sqrt (2 / (Real.pi * (n : ℝ)))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  classical
  let R_set : Set ℤ[X] := {P | ¬ Irreducible (P.map (Int.castRingHom ℚ))}
  let E₁ : Set ℤ[X] := {P | P.eval (-1) = 0}
  let E₂ : Set ℤ[X] :=
    {P | ¬ Irreducible (P.map (Int.castRingHom ℚ)) ∧
      ∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ P}
  let E₃ : Set ℤ[X] := {P | ∃ k : ℕ, 2 ≤ k.totient ∧ Polynomial.cyclotomic k ℤ ∣ P}
  have hdiff_isBigO :
      (fun n : ℕ ↦ (ProbabilityTheory.uniformOn (polySet n)).real R_set -
        (ProbabilityTheory.uniformOn (polySet n)).real E₁) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    have hnoncyc1 :
        (fun n : ℕ ↦ (ProbabilityTheory.uniformOn (polySet n)).real E₂) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
      refine (eq_noncyclotomic 1).congr' EventuallyEq.rfl ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      simp [Real.rpow_neg_one]
    have hsum_bigO :
        (fun n : ℕ ↦ (ProbabilityTheory.uniformOn (polySet n)).real E₂ +
          (ProbabilityTheory.uniformOn (polySet n)).real E₃) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ)⁻¹) :=
      hnoncyc1.add prob_cyclotomic_totient_ge_two_isBigO
    refine (IsBigO.of_bound 1 ?_).trans hsum_bigO
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : 1 ≤ n := by omega
    have hsub1 : (polyFinset n).filter (· ∈ E₁) ⊆ (polyFinset n).filter (· ∈ R_set) := by
      intro P hP
      rw [Finset.mem_filter] at hP ⊢
      have hPset : P ∈ polySet n := (polySet_def n).symm ▸ Finset.mem_coe.mpr hP.1
      exact ⟨hP.1, not_irreducible_of_eval_neg_one_zero hn hPset hP.2⟩
    have hsub2 : (polyFinset n).filter (· ∈ R_set) ⊆
        (polyFinset n).filter (· ∈ E₁) ∪
          ((polyFinset n).filter (· ∈ E₂) ∪ (polyFinset n).filter (· ∈ E₃)) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      have hPset : P ∈ polySet n := (polySet_def n).symm ▸ Finset.mem_coe.mpr hP.1
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_filter]
      by_cases hno : ∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ P
      · exact Or.inr (Or.inl ⟨hP.1, hP.2, hno⟩)
      · push Not at hno
        obtain ⟨k, hk1, hkdvd⟩ := hno
        rcases eq_or_ne k 1 with rfl | hk_ne1
        · exfalso
          have heval1 : P.eval 1 = 0 := by
            obtain ⟨Q, hQ⟩ := hkdvd
            rw [hQ, Polynomial.cyclotomic_one, eval_mul, eval_sub, eval_X, eval_one, sub_self,
              zero_mul]
          exact (eval_one_pos_of_mem_polySet hn1 hPset).ne' heval1
        · rcases eq_or_ne k 2 with rfl | hk_ne2
          · left
            exact ⟨hP.1, (eval_neg_one_eq_zero_iff_cyclotomic_two_dvd P).mpr hkdvd⟩
          · right; right
            refine ⟨hP.1, k, ?_, hkdvd⟩
            have hkt_pos : 0 < k.totient := Nat.totient_pos.mpr (by omega)
            have hkt_ne1 : k.totient ≠ 1 := fun h ↦ by
              rcases Nat.totient_eq_one_iff.mp h with rfl | rfl <;> contradiction
            omega
    have hcard_lb : ((polyFinset n).filter (· ∈ E₁)).card ≤
        ((polyFinset n).filter (· ∈ R_set)).card := Finset.card_le_card hsub1
    have hcard_ub : ((polyFinset n).filter (· ∈ R_set)).card ≤
        ((polyFinset n).filter (· ∈ E₁)).card +
          (((polyFinset n).filter (· ∈ E₂)).card + ((polyFinset n).filter (· ∈ E₃)).card) :=
      (Finset.card_le_card hsub2).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    rw [uniformOn_polySet_real hn1 R_set, uniformOn_polySet_real hn1 E₁,
      uniformOn_polySet_real hn1 E₂, uniformOn_polySet_real hn1 E₃]
    have hlb : (((polyFinset n).filter (· ∈ E₁)).card : ℝ) / (2 : ℝ) ^ (n - 1) ≤
        (((polyFinset n).filter (· ∈ R_set)).card : ℝ) / (2 : ℝ) ^ (n - 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard_lb) hden_pos.le
    have hub : (((polyFinset n).filter (· ∈ R_set)).card : ℝ) / (2 : ℝ) ^ (n - 1) ≤
        (((polyFinset n).filter (· ∈ E₁)).card : ℝ) / (2 : ℝ) ^ (n - 1) +
          ((((polyFinset n).filter (· ∈ E₂)).card : ℝ) / (2 : ℝ) ^ (n - 1) +
            (((polyFinset n).filter (· ∈ E₃)).card : ℝ) / (2 : ℝ) ^ (n - 1)) := by
      have hcast : (((polyFinset n).filter (· ∈ R_set)).card : ℝ) ≤
          (((polyFinset n).filter (· ∈ E₁)).card : ℝ) +
            ((((polyFinset n).filter (· ∈ E₂)).card : ℝ) +
              (((polyFinset n).filter (· ∈ E₃)).card : ℝ)) := by exact_mod_cast hcard_ub
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right hcast hden_pos.le
    rw [one_mul, Real.norm_of_nonneg (sub_nonneg.mpr hlb), Real.norm_of_nonneg (by positivity)]
    linarith
  have hcomb := hdiff_isBigO.add prob_eval_neg_one_sub_sqrt_isBigO_inv
  refine hcomb.congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  ring

/-- The Odlyzko--Poonen conjecture (Theorem 1.1): as $n \to \infty$, a uniformly random
polynomial $P_n \in \mathcal{P}_n$ is irreducible over $\mathbb{Q}$ with probability tending to
$1$. -/
theorem thm_main :
    Tendsto (fun n : ℕ ↦ (ProbabilityTheory.uniformOn (polySet n)).real
      {P | Irreducible (P.map (Int.castRingHom ℚ))}) atTop (nhds 1) := by
  classical
  let I_set : Set ℤ[X] := {P | Irreducible (P.map (Int.castRingHom ℚ))}
  let R_set : Set ℤ[X] := {P | ¬ Irreducible (P.map (Int.castRingHom ℚ))}
  have hsqrt_tend : Tendsto (fun n : ℕ ↦ Real.sqrt (2 / (Real.pi * (n : ℝ)))) atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hdiv : Tendsto (fun n : ℕ ↦ (2 / Real.pi) * (n : ℝ)⁻¹) atTop (nhds 0) := by
      simpa using hinv.const_mul (2 / Real.pi)
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((2 / Real.pi) * (n : ℝ)⁻¹)) atTop
        (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hdiv
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n ↦ ?_
    ring_nf
  have hdiff_tend : Tendsto (fun n : ℕ ↦ (ProbabilityTheory.uniformOn (polySet n)).real R_set -
      Real.sqrt (2 / (Real.pi * (n : ℝ)))) atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    exact eq_asymptoticexpansion.trans_tendsto hinv
  have hR_tend : Tendsto (fun n : ℕ ↦ (ProbabilityTheory.uniformOn (polySet n)).real R_set)
      atTop (nhds 0) := by
    simpa using hdiff_tend.add hsqrt_tend
  have h1_sub : Tendsto (fun n : ℕ ↦ 1 - (ProbabilityTheory.uniformOn (polySet n)).real R_set)
      atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hR_tend
  rw [sub_zero] at h1_sub
  refine h1_sub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hadd : (ProbabilityTheory.uniformOn (polySet n)).real I_set +
      (ProbabilityTheory.uniformOn (polySet n)).real R_set = 1 := by
    rw [uniformOn_polySet_real hn I_set, uniformOn_polySet_real hn R_set, ← add_div]
    have hpart : ((polyFinset n).filter (· ∈ I_set)).card +
        ((polyFinset n).filter (· ∈ R_set)).card = (polyFinset n).card := by
      simpa [I_set, R_set] using
        Finset.card_filter_add_card_filter_not
          (s := polyFinset n) (p := fun P ↦ Irreducible (P.map (Int.castRingHom ℚ)))
    rw [← Nat.cast_add, hpart, card_polyFinset hn]
    have hne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    simp [hne]
  linarith

private lemma eval_one_cyclotomic_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < (Polynomial.cyclotomic k ℤ).eval 1 := by
  by_cases hp : ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ k = p ^ m
  · obtain ⟨p, m, hpp, hm, rfl⟩ := hp
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have : Fact p.Prime := ⟨hpp⟩
    have hev := Polynomial.eval_one_cyclotomic_prime_pow (R := ℤ) (p := p) j
    simpa [hev] using hpp.pos
  · have hnp : ∀ {p : ℕ}, p.Prime → ∀ m : ℕ, p ^ m ≠ k := fun {p} hpp m heq ↦ by
      rcases m with _ | m
      · simp at heq; omega
      · exact hp ⟨p, m + 1, hpp, Nat.succ_pos _, heq.symm⟩
    have hev := Polynomial.eval_one_cyclotomic_not_prime_pow (R := ℤ) hnp
    simp [hev]

private lemma exists_maximal_cyclotomic_factor {P : ℤ[X]} (hmon : P.Monic) (hpos : 0 < P.eval 1) :
    ∃ Φ I : ℤ[X], IsCyclotomicProduct Φ ∧ Φ.IsSelfReciprocal ∧ I.Monic ∧ P = Φ * I ∧
      ∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ I := by
  have hmain : ∀ d : ℕ, ∀ P : ℤ[X], P.natDegree ≤ d → P.Monic → 0 < P.eval 1 →
      ∃ Φ I : ℤ[X], IsCyclotomicProduct Φ ∧ I.Monic ∧ P = Φ * I ∧
        ∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ I := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro P hPdeg hPmon hPpos
      by_cases hno : ∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ P
      · exact ⟨1, P, isCyclotomicProduct_one, hPmon, (one_mul P).symm, hno⟩
      · push Not at hno
        obtain ⟨k, hk1, ⟨Q, hQ⟩⟩ := hno
        have hkne1 : k ≠ 1 := by
          rintro rfl
          have hev := congrArg (Polynomial.eval 1) hQ
          rw [eval_mul, Polynomial.cyclotomic_one, eval_sub, eval_X, eval_one, sub_self,
            zero_mul] at hev
          omega
        have hk2 : 2 ≤ k := by omega
        have hQmon : Q.Monic := by
          have hlc := congrArg Polynomial.leadingCoeff hQ
          rw [hPmon.leadingCoeff, Polynomial.leadingCoeff_mul,
            (Polynomial.cyclotomic.monic k ℤ).leadingCoeff, one_mul] at hlc
          exact hlc.symm
        have hQpos : 0 < Q.eval 1 := by
          have hev := congrArg (Polynomial.eval 1) hQ
          rw [eval_mul] at hev
          have hc_pos := eval_one_cyclotomic_pos hk2
          nlinarith
        have hck_deg : 0 < (Polynomial.cyclotomic k ℤ).natDegree := by
          rw [Polynomial.natDegree_cyclotomic]
          exact Nat.totient_pos.mpr (by omega)
        have hQdeg_lt : Q.natDegree < P.natDegree := by
          have hdeg := congrArg Polynomial.natDegree hQ
          rw [(Polynomial.cyclotomic.monic k ℤ).natDegree_mul' hQmon.ne_zero] at hdeg
          omega
        obtain ⟨Φ', I, hΦ', hImon, hQI, hIno⟩ :=
          ih Q.natDegree (lt_of_lt_of_le hQdeg_lt hPdeg) Q le_rfl hQmon hQpos
        refine ⟨Polynomial.cyclotomic k ℤ * Φ', I,
          (isCyclotomicProduct_cyclotomic hk1).mul hΦ', hImon, ?_, hIno⟩
        rw [hQ, hQI, mul_assoc]
  obtain ⟨Φ, I, hΦ, hImon, hPI, hIno⟩ := hmain P.natDegree P le_rfl hmon hpos
  have hΦ_eval : 0 < Φ.eval 1 := by
    rcases (isCyclotomicProduct_def Φ).mp hΦ with ⟨S, hS, rfl⟩
    rw [Polynomial.eval_multiset_prod]
    refine Multiset.prod_pos fun x hx ↦ ?_
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨k, hkS, rfl⟩ := Multiset.mem_map.mp hy
    have hkne1 : k ≠ 1 := by
      rintro rfl
      have h1dvd : Polynomial.cyclotomic 1 ℤ ∣ P := by
        rw [hPI]
        exact dvd_mul_of_dvd_left (Multiset.dvd_prod (Multiset.mem_map.mpr ⟨1, hkS, rfl⟩)) I
      obtain ⟨Q, hQ⟩ := h1dvd
      have hev := congrArg (Polynomial.eval 1) hQ
      rw [eval_mul, Polynomial.cyclotomic_one, eval_sub, eval_X, eval_one, sub_self,
        zero_mul] at hev
      omega
    exact eval_one_cyclotomic_pos (by have := hS k hkS; omega)
  exact ⟨Φ, I, hΦ, hΦ.isSelfReciprocal_of_eval_one_pos hΦ_eval, hImon, hPI, hIno⟩

private lemma good_event_implies_irred_fac {n L : ℕ} (hn : 1 ≤ n) (hLn : L ≤ n) {P : ℤ[X]}
    (hP : P ∈ polySet n)
    (hnot_twin : ¬ ∃ Q ∈ polySet n, Q ≠ P ∧ Q ≠ P.reverse ∧
      modFourReduce (Q * Q.reverse) = modFourReduce (P * P.reverse))
    (hnot_rec : ¬ ∃ H : ℤ[X], H.Monic ∧ H.IsSelfReciprocal ∧ H ∣ P ∧
      ¬ IsCyclotomicProduct H)
    (hnot_deg : ¬ ∃ H : ℤ[X], H.Monic ∧ H.IsSelfReciprocal ∧ H ∣ P ∧ L ≤ H.natDegree) :
    ∃ Φ I : ℤ[X], IsCyclotomicProduct Φ ∧ Irreducible I ∧
      (∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ I) ∧ P = Φ * I ∧ Φ.natDegree < L := by
  have hPmon := monic_of_mem_polySet hn hP
  have hPpos := eval_one_pos_of_mem_polySet hn hP
  obtain ⟨Φ, I, hΦ, hΦsr, hImon, hPI, hIno⟩ := exists_maximal_cyclotomic_factor hPmon hPpos
  have hΦ_lt : Φ.natDegree < L := by
    by_contra! hge
    exact hnot_deg ⟨Φ, hΦ.monic, hΦsr, ⟨I, hPI⟩, hge⟩
  have hPdeg := natDegree_of_mem_polySet hn hP
  have hIdeg : 0 < I.natDegree := by
    have hdeg := congrArg Polynomial.natDegree hPI
    rw [hΦ.monic.natDegree_mul' hImon.ne_zero] at hdeg
    omega
  have hI_irred : Irreducible I := by
    let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
    have hirr_iff := hImon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)
    simp only [algebraMap_int_eq] at hirr_iff
    rw [hirr_iff]
    by_contra hred
    obtain ⟨A, B, hAmon, hBmon, hAdeg, hBdeg, hIAB⟩ :=
      (not_irreducible_map_rat_iff hImon hIdeg).mp hred
    have hPAB : P = A * (Φ * B) := by rw [hPI, hIAB]; ring
    have hΦB_mon : (Φ * B).Monic := hΦ.monic.mul hBmon
    have hΦB_deg : 0 < (Φ * B).natDegree := by
      rw [hΦ.monic.natDegree_mul' hBmon.ne_zero]
      omega
    have hA_ncyc : ¬ IsCyclotomicProduct A :=
      not_isCyclotomicProduct_of_no_cyclotomic_dvd hAdeg ⟨B, hIAB⟩ hIno
    have hΦB_ncyc : ¬ IsCyclotomicProduct (Φ * B) := by
      intro hprod
      have hB_ncyc : ¬ IsCyclotomicProduct B :=
        not_isCyclotomicProduct_of_no_cyclotomic_dvd hBdeg ⟨A, by rw [hIAB, mul_comm]⟩ hIno
      obtain ⟨J, hJmon, hJirr, hJdvd, hJncyc⟩ :=
        exists_irreducible_noncyclotomic_dvd_of_not_isCyclotomicProduct hBmon hB_ncyc
      have hJ_dvd_ΦB : J ∣ Φ * B := hJdvd.trans (dvd_mul_left B Φ)
      rcases (isCyclotomicProduct_def (Φ * B)).mp hprod with ⟨S, hS, hΦB_eq⟩
      have hJ_dvd_prod : J ∣ (S.map (fun k ↦ Polynomial.cyclotomic k ℤ)).prod :=
        hΦB_eq ▸ hJ_dvd_ΦB
      have hJ_prime : Prime J := irreducible_iff_prime.mp hJirr
      have hJ_dvd_mem : ∃ p ∈ S.map (fun k ↦ Polynomial.cyclotomic k ℤ), J ∣ p := by
        clear hΦB_eq hPI hIAB hPAB
        induction S using Multiset.induction_on with
        | empty =>
          simp only [Multiset.map_zero, Multiset.prod_zero] at hJ_dvd_prod
          exact absurd hJ_dvd_prod hJ_prime.not_dvd_one
        | cons k S ih =>
          rw [Multiset.map_cons, Multiset.prod_cons] at hJ_dvd_prod
          rcases hJ_prime.dvd_or_dvd hJ_dvd_prod with h1 | h2
          · exact ⟨Polynomial.cyclotomic k ℤ,
              Multiset.mem_map.mpr ⟨k, Multiset.mem_cons_self _ _, rfl⟩, h1⟩
          · obtain ⟨p, hp, hJp⟩ := ih (fun j hj ↦ hS j (Multiset.mem_cons_of_mem hj)) h2
            rcases Multiset.mem_map.mp hp with ⟨j, hj, rfl⟩
            exact ⟨Polynomial.cyclotomic j ℤ,
              Multiset.mem_map.mpr ⟨j, Multiset.mem_cons_of_mem hj, rfl⟩, hJp⟩
      obtain ⟨p, hp, hJp⟩ := hJ_dvd_mem
      obtain ⟨k, hkS, rfl⟩ := Multiset.mem_map.mp hp
      have hck_irr := Polynomial.cyclotomic.irreducible (by have := hS k hkS; omega : 0 < k)
      rcases hJirr.associated_of_dvd hck_irr hJp with ⟨u, hu⟩
      have huc : (u : ℤ[X]) = 1 := by
        have hlc := congrArg Polynomial.leadingCoeff hu
        rw [Polynomial.leadingCoeff_mul, hJmon.leadingCoeff, one_mul,
          (Polynomial.cyclotomic.monic k ℤ).leadingCoeff] at hlc
        have huc' := Polynomial.eq_C_of_natDegree_eq_zero
          (Polynomial.natDegree_eq_zero_of_isUnit u.isUnit)
        have h0 : (u : ℤ[X]).coeff 0 = 1 := by
          rwa [Polynomial.leadingCoeff, Polynomial.natDegree_eq_zero_of_isUnit u.isUnit] at hlc
        rw [huc', h0, map_one]
      rw [huc, mul_one] at hu
      exact hJncyc k (hS k hkS) hu
    have hA_nsr : ¬ A.IsSelfReciprocal := fun hsr ↦
      hnot_rec ⟨A, hAmon, hsr, ⟨Φ * B, hPAB⟩, hA_ncyc⟩
    have hΦB_nsr : ¬ (Φ * B).IsSelfReciprocal := fun hsr ↦
      hnot_rec ⟨Φ * B, hΦB_mon, hsr, ⟨A, by rw [hPAB, mul_comm]⟩, hΦB_ncyc⟩
    obtain ⟨_, _, hQmem, hQQ, _, _, hQiff⟩ :=
      lem_flip hn hP hPAB hAmon hΦB_mon hAdeg hΦB_deg
    have hQne : A * (Φ * B).reverse ≠ P ∧ A * (Φ * B).reverse ≠ P.reverse := by
      have h := mt hQiff.mp (by push Not; exact ⟨hΦB_nsr, hA_nsr⟩)
      rwa [not_or] at h
    exact hnot_twin ⟨A * (Φ * B).reverse, hQmem, hQne.1, hQne.2, congrArg modFourReduce hQQ⟩
  exact ⟨Φ, I, hΦ, hI_irred, hIno, hPI, hΦ_lt⟩

/-- At $n = 1$, $\mathcal{P}_1 = \{X + 1\} = \{\Phi_2\}$ has no noncyclotomic factor, so the event
in `thm_irred_fac` has probability $0$ (recorded separately from the $n \ge 2$ bound dividing by
$(\log n)^4$). -/
theorem thm_irred_fac_one :
    (ProbabilityTheory.uniformOn (polySet 1)).real
      {P | ∃ Φ I : ℤ[X], IsCyclotomicProduct Φ ∧ Irreducible I ∧
        (∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ I) ∧ P = Φ * I} = 0 := by
  classical
  rw [uniformOn_polySet_real le_rfl]
  have hemp : ((polyFinset 1).filter (· ∈ {P : ℤ[X] | ∃ Φ I : ℤ[X],
      IsCyclotomicProduct Φ ∧ Irreducible I ∧
      (∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ I) ∧ P = Φ * I})) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro P hP
    rw [polyFinset_one, Finset.mem_singleton] at hP
    subst hP
    rintro ⟨Φ, I, hΦ, hIirr, hIno, hmul⟩
    have hirr2 : Irreducible (X + 1 : ℤ[X]) := by
      rw [← Polynomial.cyclotomic_two ℤ]
      exact Polynomial.cyclotomic.irreducible (by norm_num : 0 < 2)
    rcases hirr2.isUnit_or_isUnit hmul with hΦu | hIu
    · have hΦ1 : Φ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hΦ.monic
        (Polynomial.natDegree_eq_zero_of_isUnit hΦu)
      rw [hΦ1, one_mul] at hmul
      exact hIno 2 (by norm_num) (by rw [Polynomial.cyclotomic_two, ← hmul])
    · exact hIirr.not_isUnit hIu
  rw [hemp]; simp

private lemma irred_fac_complement_prob_le {n L : ℕ} (hn : 2 ≤ n) (hL : 1 ≤ L) (hLn : L ≤ n)
    {c₀ C₀ : ℝ} (hrec : (ProbabilityTheory.uniformOn (polySet n)).real
      {P | ∃ H : ℤ[X], H.Monic ∧ H.IsSelfReciprocal ∧ H ∣ P ∧ ¬ IsCyclotomicProduct H} ≤
      C₀ * Real.exp (-(c₀ * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4)) :
    1 - (8 * (3 / 4 : ℝ) ^ ((n - 1) / 4) +
        C₀ * Real.exp (-(c₀ * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) +
        8 * (2 : ℝ) ^ (-(L : ℝ) / 2)) ≤
      (ProbabilityTheory.uniformOn (polySet n)).real
        {P | ∃ Φ I : ℤ[X], IsCyclotomicProduct Φ ∧ Irreducible I ∧
          (∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ I) ∧ P = Φ * I ∧ Φ.natDegree < L} := by
  classical
  have hn1 : 1 ≤ n := by omega
  let G : Set ℤ[X] :=
    {P | ∃ Φ I : ℤ[X], IsCyclotomicProduct Φ ∧ Irreducible I ∧
      (∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ I) ∧ P = Φ * I ∧ Φ.natDegree < L}
  let B₁ : Set ℤ[X] :=
    {P | ∃ Q ∈ polySet n, Q ≠ P ∧ Q ≠ P.reverse ∧
      modFourReduce (Q * Q.reverse) = modFourReduce (P * P.reverse)}
  let B₂ : Set ℤ[X] :=
    {P | ∃ H : ℤ[X], H.Monic ∧ H.IsSelfReciprocal ∧ H ∣ P ∧ ¬ IsCyclotomicProduct H}
  let B₃ : Set ℤ[X] :=
    {P | ∃ H : ℤ[X], H.Monic ∧ H.IsSelfReciprocal ∧ H ∣ P ∧ L ≤ H.natDegree}
  have hcover : (polyFinset n).card ≤ ((polyFinset n).filter (· ∈ G)).card +
      (((polyFinset n).filter (· ∈ B₁)).card + ((polyFinset n).filter (· ∈ B₂)).card +
        ((polyFinset n).filter (· ∈ B₃)).card) := by
    have hsub : polyFinset n ⊆ (polyFinset n).filter (· ∈ G) ∪
        ((polyFinset n).filter (· ∈ B₁) ∪ (polyFinset n).filter (· ∈ B₂) ∪
          (polyFinset n).filter (· ∈ B₃)) := by
      intro P hP
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_filter,
        Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : P ∈ B₁
      · exact Or.inr (Or.inl (Or.inl ⟨hP, h1⟩))
      · by_cases h2 : P ∈ B₂
        · exact Or.inr (Or.inl (Or.inr ⟨hP, h2⟩))
        · by_cases h3 : P ∈ B₃
          · exact Or.inr (Or.inr ⟨hP, h3⟩)
          · have hPs : P ∈ polySet n := (polySet_def n).symm ▸ Finset.mem_coe.mpr hP
            exact Or.inl ⟨hP, good_event_implies_irred_fac hn1 hLn hPs h1 h2 h3⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := (Finset.card_union_le ((polyFinset n).filter (· ∈ B₁) ∪
      (polyFinset n).filter (· ∈ B₂)) ((polyFinset n).filter (· ∈ B₃))).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    omega
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have hcast : ((2 : ℝ) ^ (n - 1)) ≤ (((polyFinset n).filter (· ∈ G)).card : ℝ) +
      ((((polyFinset n).filter (· ∈ B₁)).card : ℝ) +
        (((polyFinset n).filter (· ∈ B₂)).card : ℝ) +
        (((polyFinset n).filter (· ∈ B₃)).card : ℝ)) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hcover
    rw [card_polyFinset hn1] at h
    push_cast at h
    exact h
  have hdiv : 1 ≤ (ProbabilityTheory.uniformOn (polySet n)).real G +
      ((ProbabilityTheory.uniformOn (polySet n)).real B₁ +
        (ProbabilityTheory.uniformOn (polySet n)).real B₂ +
        (ProbabilityTheory.uniformOn (polySet n)).real B₃) := by
    rw [uniformOn_polySet_real hn1 G, uniformOn_polySet_real hn1 B₁,
      uniformOn_polySet_real hn1 B₂, uniformOn_polySet_real hn1 B₃]
    have h := div_le_div_of_nonneg_right hcast hden_pos.le
    rw [div_self hden_pos.ne'] at h
    simpa [add_div] using h
  have hb1 : (ProbabilityTheory.uniformOn (polySet n)).real B₁ ≤
      8 * (3 / 4 : ℝ) ^ ((n - 1) / 4) := thm_rigidity hn1
  have hb3 : (ProbabilityTheory.uniformOn (polySet n)).real B₃ ≤
      8 * (2 : ℝ) ^ (-(L : ℝ) / 2) := lem_reciprocal_degree hn1 hL
  linarith

/-- Unbounded-degree irreducibility of the noncyclotomic part ($n \ge 2$). -/
theorem thm_irred_fac_unbounded :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      1 - C * Real.exp (-(c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) ≤
        (ProbabilityTheory.uniformOn (polySet n)).real
          {P | ∃ Φ I : ℤ[X], IsCyclotomicProduct Φ ∧ Irreducible I ∧
            (∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ I) ∧ P = Φ * I} := by
  obtain ⟨c₀, C₀, hc₀_pos, hC₀_pos, hrec⟩ := prop_reciprocal
  let c : ℝ := min c₀ (min (1 / 256 : ℝ) (Real.log 2 / 32))
  let C : ℝ := 8 * Real.exp (1 / 4 : ℝ) + C₀ + 8
  have hc_pos : 0 < c := lt_min hc₀_pos (lt_min (by norm_num) (by positivity))
  have hC_pos : 0 < C := by positivity
  refine ⟨c, C, hc_pos, hC_pos, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hL : 1 ≤ n := hn1
  have hsub_event :
      (ProbabilityTheory.uniformOn (polySet n)).real
          {P | ∃ Φ I : ℤ[X], IsCyclotomicProduct Φ ∧ Irreducible I ∧
            (∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ I) ∧ P = Φ * I ∧
            Φ.natDegree < n} ≤
        (ProbabilityTheory.uniformOn (polySet n)).real
          {P | ∃ Φ I : ℤ[X], IsCyclotomicProduct Φ ∧ Irreducible I ∧
            (∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ I) ∧ P = Φ * I} := by
    classical
    rw [uniformOn_polySet_real hn1, uniformOn_polySet_real hn1]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Nat.cast_le.mpr (Finset.card_le_card fun P hP ↦ ?_)
    rw [Finset.mem_filter] at hP ⊢
    rcases hP with ⟨hP1, Φ, I, hΦ, hI, hIno, hPI, _⟩
    exact ⟨hP1, Φ, I, hΦ, hI, hIno, hPI⟩
  have hmain_step := irred_fac_complement_prob_le hn hL le_rfl (hrec n hn)
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog4_pos : 0 < (Real.log (n : ℝ)) ^ 4 :=
    pow_pos (Real.log_pos (by exact_mod_cast hn)) 4
  have half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog4_16 : (1 / 16 : ℝ) ≤ (Real.log (n : ℝ)) ^ 4 := by
    calc (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.log 2) ^ 4 := pow_le_pow_left₀ (by norm_num) half_le_log_two 4
      _ ≤ (Real.log (n : ℝ)) ^ 4 := pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) hlog_ge 4
  have hinv_log4 : 1 / (Real.log (n : ℝ)) ^ 4 ≤ 16 := by
    rw [div_le_iff₀ hlog4_pos]
    linarith
  have h34_le : (3 / 4 : ℝ) ^ ((n - 1) / 4) ≤
      Real.exp (1 / 4 : ℝ) * Real.exp (-(c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) := by
    have hc_16 : c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4 ≤ (n : ℝ) / 16 := by
      have hc256 : c ≤ 1 / 256 := (min_le_right _ _).trans (min_le_left _ _)
      calc c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4
          = c * (n : ℝ) * (1 / (Real.log (n : ℝ)) ^ 4) := by ring
        _ ≤ (1 / 256 : ℝ) * (n : ℝ) * 16 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hc256 (by positivity))
              hinv_log4 (by positivity) (by positivity)
        _ = (n : ℝ) / 16 := by ring
    have hneg : -(n : ℝ) / 16 ≤ -(c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4 := by
      rw [neg_div, neg_div]
      linarith
    exact (three_fourths_pow_le_exp n).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) (Real.exp_pos _).le)
  have hrec_le : Real.exp (-(c₀ * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) ≤
      Real.exp (-(c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) := by
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hlog4_pos.le)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have h2_le : (2 : ℝ) ^ (-(n : ℝ) / 2) ≤
      Real.exp (-(c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.mpr ?_
    have hc_log : c ≤ Real.log 2 / 32 := (min_le_right _ _).trans (min_le_right _ _)
    have hle : c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4 ≤ Real.log 2 * (n : ℝ) / 2 := by
      calc c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4
          = c * (n : ℝ) * (1 / (Real.log (n : ℝ)) ^ 4) := by ring
        _ ≤ (Real.log 2 / 32) * (n : ℝ) * 16 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hc_log (by positivity))
              hinv_log4 (by positivity) (by positivity)
        _ = Real.log 2 * (n : ℝ) / 2 := by ring
    rw [show Real.log 2 * (-(n : ℝ) / 2) = -(Real.log 2 * (n : ℝ) / 2) by ring, neg_div]
    linarith
  have hsum_le : 8 * (3 / 4 : ℝ) ^ ((n - 1) / 4) +
      C₀ * Real.exp (-(c₀ * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) +
      8 * (2 : ℝ) ^ (-(n : ℝ) / 2) ≤
      C * Real.exp (-(c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) := by
    have h1 := mul_le_mul_of_nonneg_left h34_le (by norm_num : (0 : ℝ) ≤ 8)
    have h2 := mul_le_mul_of_nonneg_left hrec_le hC₀_pos.le
    have h3 := mul_le_mul_of_nonneg_left h2_le (by norm_num : (0 : ℝ) ≤ 8)
    dsimp [C]
    linarith
  calc 1 - C * Real.exp (-(c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4)
      ≤ 1 - (8 * (3 / 4 : ℝ) ^ ((n - 1) / 4) +
          C₀ * Real.exp (-(c₀ * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) +
          8 * (2 : ℝ) ^ (-(n : ℝ) / 2)) := sub_le_sub_left hsum_le 1
    _ ≤ _ := hmain_step.trans hsub_event

/-- Degree-bounded irreducibility of the noncyclotomic part: for every fixed $0 < \alpha < 1$,
there exist $c_{\alpha}, C_{\alpha} > 0$ such that for all $n \ge 1$, with probability at least
$1 - C_{\alpha} e^{-c_{\alpha} n^{\alpha}}$, $P_n$ admits $P_n = \Phi I$ with $\Phi$ a
cyclotomic product of degree $\le n^{\alpha}$ and $I \in \mathbb{Z}[X]$ irreducible and
noncyclotomic. -/
theorem thm_irred_fac_deg_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      1 - C * Real.exp (-c * (n : ℝ) ^ α) ≤
        (ProbabilityTheory.uniformOn (polySet n)).real
          {P | ∃ Φ I : ℤ[X], IsCyclotomicProduct Φ ∧ Irreducible I ∧
            (∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ I) ∧ P = Φ * I ∧
            (Φ.natDegree : ℝ) ≤ (n : ℝ) ^ α} := by
  obtain ⟨c₀, C₀, hc₀_pos, hC₀_pos, hrec⟩ := prop_reciprocal
  let δ : ℝ := (1 - α) / 4
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let c : ℝ := min (1 / 16 : ℝ) (min (c₀ * δ ^ 4) (Real.log 2 / 2))
  have hc_pos : 0 < c := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  let C_asymp : ℝ := 8 * Real.exp (1 / 4 : ℝ) + C₀ + 8
  have hCa_pos : 0 < C_asymp := by positivity
  let N₀ : ℕ := max 2 (Nat.ceil ((2 : ℝ) ^ (1 / (1 - α))) + 2)
  let C : ℝ := C_asymp + ∑ k ∈ Finset.Ico 1 N₀, Real.exp (c * (k : ℝ) ^ α)
  have hC_pos : 0 < C := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico 1 N₀, Real.exp (c * (k : ℝ) ^ α) :=
      Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    linarith
  have hC_ge : C_asymp ≤ C := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico 1 N₀, Real.exp (c * (k : ℝ) ^ α) :=
      Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    dsimp [C]; linarith
  refine ⟨c, C, hc_pos, hC_pos, fun n hn ↦ ?_⟩
  by_cases hn_large : N₀ ≤ n
  · have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn_large
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1n : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow h1n hα0.le
    have hpow_le_n : (n : ℝ) ^ α ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le h1n hα1.le).trans_eq (Real.rpow_one _)
    have h2_le_pow_1α : (2 : ℝ) ≤ (n : ℝ) ^ (1 - α) := by
      have hceil : (2 : ℝ) ^ (1 / (1 - α)) ≤ (n : ℝ) := by
        have h1 : (2 : ℝ) ^ (1 / (1 - α)) ≤ (Nat.ceil ((2 : ℝ) ^ (1 / (1 - α))) : ℝ) :=
          Nat.le_ceil _
        have h2 : Nat.ceil ((2 : ℝ) ^ (1 / (1 - α))) ≤ n :=
          le_trans (Nat.le_add_right _ 2) (le_trans (le_max_right _ _) hn_large)
        exact h1.trans (by exact_mod_cast h2)
      have h1α_pos : 0 < 1 - α := by linarith
      have hr := Real.rpow_le_rpow (by positivity) hceil h1α_pos.le
      rw [← Real.rpow_mul (by norm_num),
        show (1 / (1 - α)) * (1 - α) = 1 by field_simp [h1α_pos.ne'], Real.rpow_one] at hr
      exact hr
    have h2n_pow : 2 * (n : ℝ) ^ α ≤ (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h2_le_pow_1α (Real.rpow_pos_of_pos hn_pos α).le
      rw [← Real.rpow_add hn_pos] at hmul
      simpa [show (1 - α) + α = 1 by ring] using hmul
    let L : ℕ := Nat.floor ((n : ℝ) ^ α) + 1
    have hL1 : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
    have hL_ge : (n : ℝ) ^ α ≤ (L : ℝ) := by
      dsimp [L]; push_cast; exact (Nat.lt_floor_add_one _).le
    have hL_le_n : L ≤ n := by
      have hL_real : (L : ℝ) ≤ (n : ℝ) ^ α + 1 := by
        dsimp [L]; push_cast
        linarith [Nat.floor_le (by positivity : 0 ≤ (n : ℝ) ^ α)]
      have : (L : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    have hsub_event :
        (ProbabilityTheory.uniformOn (polySet n)).real
            {P | ∃ Φ I : ℤ[X], IsCyclotomicProduct Φ ∧ Irreducible I ∧
              (∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ I) ∧ P = Φ * I ∧
              Φ.natDegree < L} ≤
          (ProbabilityTheory.uniformOn (polySet n)).real
            {P | ∃ Φ I : ℤ[X], IsCyclotomicProduct Φ ∧ Irreducible I ∧
              (∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ I) ∧ P = Φ * I ∧
              (Φ.natDegree : ℝ) ≤ (n : ℝ) ^ α} := by
      classical
      rw [uniformOn_polySet_real hn, uniformOn_polySet_real hn]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine Nat.cast_le.mpr (Finset.card_le_card fun P hP ↦ ?_)
      rw [Finset.mem_filter] at hP ⊢
      rcases hP with ⟨hP1, Φ, I, hΦ, hI, hIno, hPI, hΦL⟩
      refine ⟨hP1, Φ, I, hΦ, hI, hIno, hPI, ?_⟩
      have hΦ_le : Φ.natDegree ≤ Nat.floor ((n : ℝ) ^ α) := by dsimp [L] at hΦL; omega
      exact (Nat.cast_le.mpr hΦ_le).trans (Nat.floor_le (by positivity))
    have hmain_step := irred_fac_complement_prob_le hn2 hL1 hL_le_n (hrec n hn2)
    have h34_le : (3 / 4 : ℝ) ^ ((n - 1) / 4) ≤
        Real.exp (1 / 4 : ℝ) * Real.exp (-c * (n : ℝ) ^ α) := by
      have hcn_le : c * (n : ℝ) ^ α ≤ (n : ℝ) / 16 := by
        calc c * (n : ℝ) ^ α ≤ (1 / 16 : ℝ) * (n : ℝ) :=
              mul_le_mul (min_le_left _ _) hpow_le_n (by positivity) (by positivity)
          _ = (n : ℝ) / 16 := by ring
      have hneg : -(n : ℝ) / 16 ≤ -c * (n : ℝ) ^ α := by
        rw [neg_div, neg_mul]
        linarith
      exact (three_fourths_pow_le_exp n).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) (Real.exp_pos _).le)
    have hrec_le : Real.exp (-(c₀ * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) ≤
        Real.exp (-c * (n : ℝ) ^ α) := by
      refine Real.exp_le_exp.mpr ?_
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      have hlog_bd : Real.log (n : ℝ) ≤ (1 / δ) * (n : ℝ) ^ δ := by
        have h1 : Real.log ((n : ℝ) ^ δ) ≤ (n : ℝ) ^ δ - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos δ)
        have h2 : Real.log ((n : ℝ) ^ δ) = δ * Real.log (n : ℝ) := Real.log_rpow hn_pos δ
        have h3 : δ * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by linarith
        calc Real.log (n : ℝ) = (1 / δ) * (δ * Real.log (n : ℝ)) := by field_simp [hδ_pos.ne']
          _ ≤ (1 / δ) * (n : ℝ) ^ δ := mul_le_mul_of_nonneg_left h3 (by positivity)
      have hlog4_bd : (Real.log (n : ℝ)) ^ 4 ≤ (1 / δ) ^ 4 * (n : ℝ) ^ (1 - α) := by
        have h := pow_le_pow_left₀ hlog_pos.le hlog_bd 4
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ δ) 4, ← Real.rpow_mul hn_pos.le,
          show δ * ((4 : ℕ) : ℝ) = 1 - α by dsimp [δ]; ring] at h
        exact h
      have hlog4_pos : 0 < (Real.log (n : ℝ)) ^ 4 := pow_pos hlog_pos 4
      have hc_le : c ≤ c₀ * δ ^ 4 := (min_le_right _ _).trans (min_le_left _ _)
      have hdiv_ge : c * (n : ℝ) ^ α ≤ (c₀ * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4 := by
        rw [le_div_iff₀ hlog4_pos]
        calc c * (n : ℝ) ^ α * (Real.log (n : ℝ)) ^ 4
            ≤ (c₀ * δ ^ 4) * (n : ℝ) ^ α * ((1 / δ) ^ 4 * (n : ℝ) ^ (1 - α)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hc_le (by positivity))
                hlog4_bd hlog4_pos.le (by positivity)
          _ = c₀ * ((n : ℝ) ^ α * (n : ℝ) ^ (1 - α)) * (δ ^ 4 * (1 / δ) ^ 4) := by ring
          _ = c₀ * (n : ℝ) := by
              rw [← Real.rpow_add hn_pos, show α + (1 - α) = 1 by ring, Real.rpow_one,
                show δ ^ 4 * (1 / δ) ^ 4 = (δ * (1 / δ)) ^ 4 by ring,
                mul_one_div_cancel hδ_pos.ne', one_pow, mul_one]
      rw [neg_div, neg_mul]
      linarith
    have h2_le : (2 : ℝ) ^ (-(L : ℝ) / 2) ≤ Real.exp (-c * (n : ℝ) ^ α) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.mpr ?_
      have hc_log : c ≤ Real.log 2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have h1 : c * (n : ℝ) ^ α ≤ (Real.log 2 / 2) * (L : ℝ) :=
        mul_le_mul hc_log hL_ge (by positivity) (div_nonneg hlog2_nn zero_le_two)
      rw [show Real.log 2 * (-(L : ℝ) / 2) = -(Real.log 2 / 2 * (L : ℝ)) by ring, neg_mul]
      linarith
    have hsum_le : 8 * (3 / 4 : ℝ) ^ ((n - 1) / 4) +
        C₀ * Real.exp (-(c₀ * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) +
        8 * (2 : ℝ) ^ (-(L : ℝ) / 2) ≤ C * Real.exp (-c * (n : ℝ) ^ α) := by
      have h1 := mul_le_mul_of_nonneg_left h34_le (by norm_num : (0 : ℝ) ≤ 8)
      have h2 := mul_le_mul_of_nonneg_left hrec_le hC₀_pos.le
      have h3 := mul_le_mul_of_nonneg_left h2_le (by norm_num : (0 : ℝ) ≤ 8)
      have h4 : C_asymp * Real.exp (-c * (n : ℝ) ^ α) ≤ C * Real.exp (-c * (n : ℝ) ^ α) :=
        mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le
      dsimp [C_asymp] at h4
      linarith
    calc 1 - C * Real.exp (-c * (n : ℝ) ^ α)
        ≤ 1 - (8 * (3 / 4 : ℝ) ^ ((n - 1) / 4) +
            C₀ * Real.exp (-(c₀ * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) +
            8 * (2 : ℝ) ^ (-(L : ℝ) / 2)) := sub_le_sub_left hsum_le 1
      _ ≤ _ := hmain_step.trans hsub_event
  · have hmem : n ∈ Finset.Ico 1 N₀ := Finset.mem_Ico.mpr ⟨hn, not_le.mp hn_large⟩
    have hexp_le : Real.exp (c * (n : ℝ) ^ α) ≤ C := by
      have hle := Finset.single_le_sum
        (f := fun k : ℕ ↦ Real.exp (c * (k : ℝ) ^ α))
        (fun _ _ ↦ (Real.exp_pos _).le) hmem
      dsimp [C]; linarith
    have h1_le : 1 ≤ C * Real.exp (-c * (n : ℝ) ^ α) := by
      calc (1 : ℝ) = Real.exp (c * (n : ℝ) ^ α) * Real.exp (-c * (n : ℝ) ^ α) := by
            rw [← Real.exp_add, show c * (n : ℝ) ^ α + -c * (n : ℝ) ^ α = 0 by ring, Real.exp_zero]
        _ ≤ C * Real.exp (-c * (n : ℝ) ^ α) :=
            mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
    exact (by linarith : 1 - C * Real.exp (-c * (n : ℝ) ^ α) ≤ 0).trans
      MeasureTheory.measureReal_nonneg

/-- Irreducibility of the noncyclotomic part (Theorem 1.2):
1. Unbounded $\deg \Phi$ ($n \ge 2$): with probability $\ge 1 - C \exp(-c n / (\log n)^4)$,
   $P_n$ factors as $\Phi I$ where $\Phi$ is a cyclotomic product and $I \in \mathbb{Z}[X]$ is
   irreducible and noncyclotomic (for $n = 1$, see `thm_irred_fac_one`).
2. Bounded $\deg \Phi$ ($0 < \alpha < 1$, $n \ge 1$): with probability
   $\ge 1 - C_{\alpha} e^{-c_{\alpha} n^{\alpha}}$, such a factorization exists with
   $\deg \Phi \le n^{\alpha}$. -/
theorem thm_irred_fac :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      1 - C * Real.exp (-(c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) ≤
        (ProbabilityTheory.uniformOn (polySet n)).real
          {P | ∃ Φ I : ℤ[X], IsCyclotomicProduct Φ ∧ Irreducible I ∧
            (∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ I) ∧ P = Φ * I}) ∧
    (∀ α : ℝ, 0 < α → α < 1 →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        1 - C * Real.exp (-c * (n : ℝ) ^ α) ≤
          (ProbabilityTheory.uniformOn (polySet n)).real
            {P | ∃ Φ I : ℤ[X], IsCyclotomicProduct Φ ∧ Irreducible I ∧
              (∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ I) ∧ P = Φ * I ∧
              (Φ.natDegree : ℝ) ≤ (n : ℝ) ^ α}) :=
  ⟨thm_irred_fac_unbounded, fun _ hα0 hα1 ↦ thm_irred_fac_deg_bound hα0 hα1⟩

end MainProofs

end Papers.arxiv_2609_26771
