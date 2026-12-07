module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Liangxun Li, "On a conjecture
   on Romanoff type sumsets", arXiv:2606.06118, https://arxiv.org/abs/2606.06118. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.LinearFormSieve

import Papers.arxiv_2606_06118.LinearFormSieveBound
import Papers.arxiv_2606_06118.MultiDivisor
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pairwise-Difference Euler Product Sieve Bound for Ordered $k$-Tuples

Specialization of the Halberstam–Richert linear-form sieve upper bound (`LinearFormSieveBound`) to
ordered $k$-tuples with AM–GM reduction to pairwise difference Euler products
(`Ding-Li.tex:599-628`) from Yuchen Ding and Liangxun Li, *On a conjecture on
Romanoff type sumsets* (`arXiv:2606.06118v2`).

## Main declarations

- `Papers.arxiv_2606_06118.orderedTuplePrimeShiftCount_le_sum_eulerProd`: specialized $k$-tuple
  prime-shift bound with AM–GM reduction to pairwise differences (`Ding-Li.tex:599-628`).

## Source correspondence

- `Ding-Li.tex`:
  - `Ding-Li.tex:599-628`: `orderedTuplePrimeShiftCount_le_sum_eulerProd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_06118

open Finset

section TupleSieveBound

/-- **Pairwise-difference Euler-product bound for $k$-tuple prime shifts**
(Ding–Li, `Ding-Li.tex:599-628`): for $k \ge 2$ and distinct integers
$a_0, \dots, a_{k-1} \ge 2$, the count of primes $p_1 \le x$ such that
$p_1 + (a_i - a_0) \in \mathbb{P}$ for all $1 \le i < k$ satisfies
$$\#\{p_1 \le x : p_1 + a_i - a_0 \in \mathbb{P},\ 1 \le i < k\} \le
  C_k \frac{x}{(\log x)^k}
  \sum_{0 \le h < s < k} \prod_{p \mid (a_s - a_h)} \Bigl(1 + \frac{B_k}{p}\Bigr),$$
where $C_k > 0$ and $B_k > 0$ depend only on $k$. -/
theorem orderedTuplePrimeShiftCount_le_sum_eulerProd (k : ℕ) (hk : 2 ≤ k) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ (a : Fin k → ℕ),
      Function.Injective a → (∀ i : Fin k, 2 ≤ a i) →
        ∀ x : ℝ, 2 ≤ x →
          (Int.primeLinearFormsCount (k - 1) (fun _ ↦ 1)
            (fun i : Fin (k - 1) ↦
              (a ⟨i.1 + 1, by omega⟩ : ℤ) - (a ⟨0, by omega⟩ : ℤ)) x : ℝ) ≤
            C * (x / (Real.log x) ^ k) *
              ∑ hs ∈ (Finset.univ ×ˢ Finset.univ).filter (fun hs : Fin k × Fin k ↦ hs.1 < hs.2),
                ∏ p ∈ ((a hs.2 : ℤ) - (a hs.1 : ℤ)).natAbs.primeFactors, (1 + B / (p : ℝ)) := by
  let pairs := (Finset.univ ×ˢ Finset.univ).filter (fun hs : Fin k × Fin k ↦ hs.1 < hs.2)
  have hpairs_pos : 0 < pairs.card := by
    refine Finset.card_pos.mpr ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [pairs]
  let M : ℕ := pairs.card
  let B : ℝ := (2 : ℝ) ^ (k * M) - 1
  have hB_pos : 0 < B := by
    dsimp [B]
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k * M) :=
      pow_le_pow_right₀ (by norm_num) (by nlinarith)
    linarith
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := primeLinearFormsCount_le_eulerProd_mul_div_log (k - 1)
  refine ⟨C₀ * (2 : ℝ) ^ k * (M : ℝ)⁻¹, B, by positivity, hB_pos, fun a hinj _ x hx ↦ ?_⟩
  let q : Fin (k - 1) → ℤ := fun _ ↦ 1
  let b : Fin (k - 1) → ℤ := fun i ↦ (a ⟨i.1 + 1, by omega⟩ : ℤ) - (a ⟨0, by omega⟩ : ℤ)
  have hb_ne0 : ∀ i : Fin (k - 1), b i ≠ 0 := by
    intro i h0
    have heq : a ⟨i.1 + 1, by omega⟩ = a ⟨0, by omega⟩ := by exact_mod_cast sub_eq_zero.mp h0
    have hfin := congrArg Fin.val (hinj heq)
    dsimp at hfin; omega
  have hE_ne0 : Int.linearFormDiscriminant (k - 1) q b ≠ 0 := by
    rw [Int.linearFormDiscriminant_def]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ one_ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun p _ ↦ ?_)
    dsimp [q, b]
    rw [one_mul, one_mul]
    intro h0
    have heqZ : (a ⟨p.1.2.1 + 1, by omega⟩ : ℤ) = (a ⟨p.1.1.1 + 1, by omega⟩ : ℤ) := by
      linarith
    have heq : a ⟨p.1.2.1 + 1, by omega⟩ = a ⟨p.1.1.1 + 1, by omega⟩ := Int.ofNat.inj heqZ
    have hfin := congrArg Fin.val (hinj heq)
    have hlt := p.2
    dsimp at hfin; omega
  let E_all : ℤ := ∏ hs ∈ pairs, ((a hs.2 : ℤ) - (a hs.1 : ℤ))
  have hE_all_ne0 : E_all ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro hs hhs
    have hlt : hs.1 < hs.2 := (Finset.mem_filter.mp hhs).2
    intro h0
    have heq : a hs.2 = a hs.1 := by exact_mod_cast sub_eq_zero.mp h0
    exact hlt.ne (hinj heq).symm
  have hE_pf_sub : (Int.linearFormDiscriminant (k - 1) q b).natAbs.primeFactors ⊆
      E_all.natAbs.primeFactors := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_int := Nat.prime_iff_prime_int.mp hp_pr
    have hdvd : (p : ℤ) ∣ Int.linearFormDiscriminant (k - 1) q b :=
      Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
    rw [Int.linearFormDiscriminant_def] at hdvd
    rcases hp_int.dvd_mul.mp hdvd with hq | hprod
    · obtain ⟨i, _, hp_qi⟩ := hp_int.exists_mem_finset_dvd hq
      dsimp [q] at hp_qi
      exact absurd (Int.ofNat_dvd.mp hp_qi) hp_pr.not_dvd_one
    · obtain ⟨⟨⟨i, j⟩, hij⟩, _, hp_ij⟩ := hp_int.exists_mem_finset_dvd hprod
      dsimp [q, b] at hp_ij
      rw [one_mul, one_mul, sub_sub_sub_cancel_right] at hp_ij
      let idx₁ : Fin k := ⟨i.1 + 1, by omega⟩
      let idx₂ : Fin k := ⟨j.1 + 1, by omega⟩
      have hmem_pairs : (idx₁, idx₂) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change idx₁.1 < idx₂.1; dsimp [idx₁, idx₂]; exact Nat.succ_lt_succ hij⟩
      have hdvd_all : (p : ℤ) ∣ E_all := by
        dsimp [idx₁, idx₂] at hmem_pairs
        exact hp_ij.trans
          (Finset.dvd_prod_of_mem (fun hs : Fin k × Fin k ↦ (a hs.2 : ℤ) - (a hs.1 : ℤ)) hmem_pairs)
      exact Nat.mem_primeFactors.mpr ⟨hp_pr, Int.natCast_dvd.mp hdvd_all,
        Int.natAbs_ne_zero.mpr hE_all_ne0⟩
  have hb_pf_sub : (∏ i : Fin (k - 1), b i).natAbs.primeFactors ⊆ E_all.natAbs.primeFactors := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_int := Nat.prime_iff_prime_int.mp hp_pr
    have hdvd : (p : ℤ) ∣ ∏ i : Fin (k - 1), b i :=
      Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨i, _, hp_i⟩ := hp_int.exists_mem_finset_dvd hdvd
    let idx₀ : Fin k := ⟨0, by omega⟩
    let idxᵢ : Fin k := ⟨i.1 + 1, by omega⟩
    have hmem_pairs : (idx₀, idxᵢ) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change idx₀.1 < idxᵢ.1; dsimp [idx₀, idxᵢ]; omega⟩
    have hdvd_all : (p : ℤ) ∣ E_all := by
      dsimp [idx₀, idxᵢ] at hmem_pairs
      exact hp_i.trans
        (Finset.dvd_prod_of_mem (fun hs : Fin k × Fin k ↦ (a hs.2 : ℤ) - (a hs.1 : ℤ)) hmem_pairs)
    exact Nat.mem_primeFactors.mpr ⟨hp_pr, Int.natCast_dvd.mp hdvd_all,
      Int.natAbs_ne_zero.mpr hE_all_ne0⟩
  have h1 := hC₀ hE_ne0 hb_ne0 x hx
  have hk_eq : k - 1 + 1 = k := by omega
  rw [hk_eq] at h1
  have heuler_le :
      (∏ p ∈ (Int.linearFormDiscriminant (k - 1) q b).natAbs.primeFactors,
        ((1 : ℝ) - 1 / (p : ℝ)) ^
          ((Int.linearFormSolutionCount (k - 1) q b p : ℤ) - ((k - 1 : ℕ) : ℤ))) *
      (∏ p ∈ (∏ i : Fin (k - 1), b i).natAbs.primeFactors,
        ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ)) ≤
      ∏ p ∈ E_all.natAbs.primeFactors, ((1 : ℝ) - 1 / (p : ℝ)) ^ (-(k : ℤ)) := by
    have h_one_sub_prop : ∀ p ∈ E_all.natAbs.primeFactors,
        0 < (1 : ℝ) - 1 / (p : ℝ) ∧ (1 : ℝ) - 1 / (p : ℝ) ≤ 1 := by
      intro p hp
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact ⟨by rw [sub_pos, div_lt_one (by linarith)]; linarith, sub_le_self 1 (by positivity)⟩
    have one_le_prod_real : ∀ {s : Finset ℕ} {g : ℕ → ℝ},
        (∀ p ∈ s, 1 ≤ g p) → 1 ≤ ∏ p ∈ s, g p := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact one_le_mul_of_one_le_of_one_le (hg a (Finset.mem_insert_self a s))
            (ih fun p hp ↦ hg p (Finset.mem_insert_of_mem hp))
    have prod_le_prod_real : ∀ {s : Finset ℕ} {f g : ℕ → ℝ},
        (∀ p ∈ s, 0 ≤ f p) → (∀ p ∈ s, f p ≤ g p) → ∏ p ∈ s, f p ≤ ∏ p ∈ s, g p := by
      intro s f g hf hfg
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
            (ih (fun p hp ↦ hf p (Finset.mem_insert_of_mem hp))
              (fun p hp ↦ hfg p (Finset.mem_insert_of_mem hp)))
            (Finset.prod_nonneg fun p hp ↦ hf p (Finset.mem_insert_of_mem hp))
            ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))
    have hprod_sub_one_le : ∀ {s₁ s₂ : Finset ℕ}, s₁ ⊆ s₂ →
        (∀ p ∈ s₂, (1 : ℝ) ≤ ((1 : ℝ) - 1 / (p : ℝ)) ^ (-((k - 1 : ℕ) : ℤ))) →
        (∏ p ∈ s₁, ((1 : ℝ) - 1 / (p : ℝ)) ^ (-((k - 1 : ℕ) : ℤ))) ≤
          ∏ p ∈ s₂, ((1 : ℝ) - 1 / (p : ℝ)) ^ (-((k - 1 : ℕ) : ℤ)) := by
      intro s₁ s₂ hsub hge1
      rw [← Finset.prod_sdiff hsub]
      have ha : 0 ≤ ∏ p ∈ s₁, ((1 : ℝ) - 1 / (p : ℝ)) ^ (-((k - 1 : ℕ) : ℤ)) :=
        Finset.prod_nonneg fun p hp ↦ zero_le_one.trans (hge1 p (hsub hp))
      have hb : 1 ≤ ∏ p ∈ s₂ \ s₁, ((1 : ℝ) - 1 / (p : ℝ)) ^ (-((k - 1 : ℕ) : ℤ)) :=
        one_le_prod_real fun p hp ↦ hge1 p (Finset.mem_sdiff.mp hp).1
      calc (∏ p ∈ s₁, ((1 : ℝ) - 1 / (p : ℝ)) ^ (-((k - 1 : ℕ) : ℤ)))
          = 1 * (∏ p ∈ s₁, ((1 : ℝ) - 1 / (p : ℝ)) ^ (-((k - 1 : ℕ) : ℤ))) := (one_mul _).symm
        _ ≤ (∏ p ∈ s₂ \ s₁, ((1 : ℝ) - 1 / (p : ℝ)) ^ (-((k - 1 : ℕ) : ℤ))) *
              (∏ p ∈ s₁, ((1 : ℝ) - 1 / (p : ℝ)) ^ (-((k - 1 : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_right hb ha
    have h1_prod :
        (∏ p ∈ (Int.linearFormDiscriminant (k - 1) q b).natAbs.primeFactors,
          ((1 : ℝ) - 1 / (p : ℝ)) ^
            ((Int.linearFormSolutionCount (k - 1) q b p : ℤ) - ((k - 1 : ℕ) : ℤ))) ≤
        ∏ p ∈ E_all.natAbs.primeFactors,
          ((1 : ℝ) - 1 / (p : ℝ)) ^ (-((k - 1 : ℕ) : ℤ)) := by
      calc (∏ p ∈ (Int.linearFormDiscriminant (k - 1) q b).natAbs.primeFactors,
              ((1 : ℝ) - 1 / (p : ℝ)) ^
                ((Int.linearFormSolutionCount (k - 1) q b p : ℤ) - ((k - 1 : ℕ) : ℤ)))
          ≤ ∏ p ∈ (Int.linearFormDiscriminant (k - 1) q b).natAbs.primeFactors,
              ((1 : ℝ) - 1 / (p : ℝ)) ^ (-((k - 1 : ℕ) : ℤ)) := by
            refine prod_le_prod_real (fun p hp ↦
              (zpow_pos (h_one_sub_prop p (hE_pf_sub hp)).1 _).le) (fun p hp ↦ ?_)
            rcases h_one_sub_prop p (hE_pf_sub hp) with ⟨hpos, hle1⟩
            exact zpow_le_zpow_right_of_le_one₀ hpos hle1 (by omega)
        _ ≤ ∏ p ∈ E_all.natAbs.primeFactors,
              ((1 : ℝ) - 1 / (p : ℝ)) ^ (-((k - 1 : ℕ) : ℤ)) := by
            refine hprod_sub_one_le hE_pf_sub fun p hp ↦ ?_
            rcases h_one_sub_prop p hp with ⟨hpos, hle1⟩
            exact one_le_zpow_of_nonpos₀ hpos hle1 (by omega)
    have h2_prod :
        (∏ p ∈ (∏ i : Fin (k - 1), b i).natAbs.primeFactors,
          ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ)) ≤
        ∏ p ∈ E_all.natAbs.primeFactors, ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ) := by
      rw [← Finset.prod_sdiff hb_pf_sub]
      have ha : 0 ≤ ∏ p ∈ (∏ i : Fin (k - 1), b i).natAbs.primeFactors,
          ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ) :=
        Finset.prod_nonneg fun p hp ↦ (zpow_pos (h_one_sub_prop p (hb_pf_sub hp)).1 _).le
      have hb : 1 ≤ ∏ p ∈ E_all.natAbs.primeFactors \ (∏ i : Fin (k - 1), b i).natAbs.primeFactors,
          ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ) :=
        one_le_prod_real fun p hp ↦ by
          rcases h_one_sub_prop p (Finset.mem_sdiff.mp hp).1 with ⟨hpos, hle1⟩
          exact one_le_zpow_of_nonpos₀ hpos hle1 (by omega)
      calc (∏ p ∈ (∏ i : Fin (k - 1), b i).natAbs.primeFactors,
              ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ))
          = 1 * (∏ p ∈ (∏ i : Fin (k - 1), b i).natAbs.primeFactors,
              ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ)) := (one_mul _).symm
        _ ≤ (∏ p ∈ E_all.natAbs.primeFactors \ (∏ i : Fin (k - 1), b i).natAbs.primeFactors,
              ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ)) *
              (∏ p ∈ (∏ i : Fin (k - 1), b i).natAbs.primeFactors,
              ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ)) :=
            mul_le_mul_of_nonneg_right hb ha
    calc (∏ p ∈ (Int.linearFormDiscriminant (k - 1) q b).natAbs.primeFactors,
            ((1 : ℝ) - 1 / (p : ℝ)) ^
              ((Int.linearFormSolutionCount (k - 1) q b p : ℤ) - ((k - 1 : ℕ) : ℤ))) *
          (∏ p ∈ (∏ i : Fin (k - 1), b i).natAbs.primeFactors,
            ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ))
        ≤ (∏ p ∈ E_all.natAbs.primeFactors,
            ((1 : ℝ) - 1 / (p : ℝ)) ^ (-((k - 1 : ℕ) : ℤ))) *
          (∏ p ∈ E_all.natAbs.primeFactors, ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ)) :=
          mul_le_mul h1_prod h2_prod
            (Finset.prod_nonneg fun p hp ↦ (zpow_pos (h_one_sub_prop p (hb_pf_sub hp)).1 _).le)
            (Finset.prod_nonneg fun p hp ↦ (zpow_pos (h_one_sub_prop p hp).1 _).le)
      _ = ∏ p ∈ E_all.natAbs.primeFactors,
            (((1 : ℝ) - 1 / (p : ℝ)) ^ (-((k - 1 : ℕ) : ℤ)) *
              ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ)) :=
          Finset.prod_mul_distrib.symm
      _ = ∏ p ∈ E_all.natAbs.primeFactors, ((1 : ℝ) - 1 / (p : ℝ)) ^ (-(k : ℤ)) := by
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          rcases h_one_sub_prop p hp with ⟨hpos, _⟩
          rw [← zpow_add₀ hpos.ne']
          congr 1; omega
  have heuler_pos_part :
      (∏ p ∈ E_all.natAbs.primeFactors, ((1 : ℝ) - 1 / (p : ℝ)) ^ (-(k : ℤ))) ≤
        (2 : ℝ) ^ k * ∏ hs ∈ pairs,
          (∏ p ∈ ((a hs.2 : ℤ) - (a hs.1 : ℤ)).natAbs.primeFactors,
            ((1 : ℝ) + 1 / (p : ℝ)) ^ k) := by
    have h1 := Finset.prod_one_sub_inv_zpow_neg_le (S := E_all.natAbs.primeFactors)
      (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le) k
    have hsub_union : E_all.natAbs.primeFactors ⊆
        pairs.biUnion (fun hs ↦ ((a hs.2 : ℤ) - (a hs.1 : ℤ)).natAbs.primeFactors) := by
      intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hdvd : (p : ℤ) ∣ E_all := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
      obtain ⟨hs, hhs, hp_hs⟩ :=
        (Nat.prime_iff_prime_int.mp hp_pr).exists_mem_finset_dvd hdvd
      have hhs_ne0 : ((a hs.2 : ℤ) - (a hs.1 : ℤ)) ≠ 0 := by
        have hlt : hs.1 < hs.2 := (Finset.mem_filter.mp hhs).2
        intro h0
        have heq : a hs.2 = a hs.1 := by exact_mod_cast sub_eq_zero.mp h0
        exact hlt.ne (hinj heq).symm
      exact Finset.mem_biUnion.mpr ⟨hs, hhs,
        Nat.mem_primeFactors.mpr ⟨hp_pr, Int.natCast_dvd.mp hp_hs, Int.natAbs_ne_zero.mpr hhs_ne0⟩⟩
    let g : ℕ → ℝ := fun p ↦ ((1 : ℝ) + 1 / (p : ℝ)) ^ k
    have hg_ge1 : ∀ p : ℕ, 1 ≤ g p := fun p ↦
      one_le_pow₀ (by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity])
    have hone_le_prod : ∀ S : Finset ℕ, 1 ≤ ∏ p ∈ S, g p := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S hnot ih =>
        rw [Finset.prod_insert hnot]
        exact one_le_mul_of_one_le_of_one_le (hg_ge1 a) ih
    have hprod_sub_set : ∀ {A B : Finset ℕ}, A ⊆ B → ∏ p ∈ A, g p ≤ ∏ p ∈ B, g p := by
      intro A B hAB
      rw [← Finset.prod_sdiff hAB]
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun p _ ↦ zero_le_one.trans (hg_ge1 p))
        (hone_le_prod (B \ A))
    have hprod_biUnion : ∀ (S : Finset (Fin k × Fin k)),
        ∏ p ∈ S.biUnion (fun hs ↦ ((a hs.2 : ℤ) - (a hs.1 : ℤ)).natAbs.primeFactors), g p ≤
          ∏ hs ∈ S, ∏ p ∈ ((a hs.2 : ℤ) - (a hs.1 : ℤ)).natAbs.primeFactors, g p := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert hs S hnot ih =>
        rw [Finset.biUnion_insert, Finset.prod_insert hnot]
        let Fhs := ((a hs.2 : ℤ) - (a hs.1 : ℤ)).natAbs.primeFactors
        let FU := S.biUnion (fun hs' ↦ ((a hs'.2 : ℤ) - (a hs'.1 : ℤ)).natAbs.primeFactors)
        have hunion : Fhs ∪ FU = Fhs ∪ (FU \ Fhs) := (Finset.union_sdiff_self_eq_union).symm
        calc ∏ p ∈ Fhs ∪ FU, g p
            = ∏ p ∈ Fhs ∪ (FU \ Fhs), g p := by rw [hunion]
          _ = (∏ p ∈ Fhs, g p) * ∏ p ∈ FU \ Fhs, g p :=
              Finset.prod_union Finset.disjoint_sdiff
          _ ≤ (∏ p ∈ Fhs, g p) * ∏ p ∈ FU, g p :=
              mul_le_mul_of_nonneg_left (hprod_sub_set Finset.sdiff_subset)
                (Finset.prod_nonneg fun p _ ↦ zero_le_one.trans (hg_ge1 p))
          _ ≤ (∏ p ∈ Fhs, g p) * ∏ hs' ∈ S,
                ∏ p ∈ ((a hs'.2 : ℤ) - (a hs'.1 : ℤ)).natAbs.primeFactors, g p :=
              mul_le_mul_of_nonneg_left ih
                (Finset.prod_nonneg fun p _ ↦ zero_le_one.trans (hg_ge1 p))
    have hprod_sub :
        (∏ p ∈ E_all.natAbs.primeFactors, ((1 : ℝ) + 1 / (p : ℝ)) ^ k) ≤
        ∏ hs ∈ pairs,
          (∏ p ∈ ((a hs.2 : ℤ) - (a hs.1 : ℤ)).natAbs.primeFactors, ((1 : ℝ) + 1 / (p : ℝ)) ^ k) :=
      (hprod_sub_set hsub_union).trans (hprod_biUnion pairs)
    exact h1.trans (mul_le_mul_of_nonneg_left hprod_sub (by positivity))
  have hamgm :
      (∏ hs ∈ pairs,
        (∏ p ∈ ((a hs.2 : ℤ) - (a hs.1 : ℤ)).natAbs.primeFactors, ((1 : ℝ) + 1 / (p : ℝ)) ^ k)) ≤
      ((M : ℝ)⁻¹) * ∑ hs ∈ pairs,
        ∏ p ∈ ((a hs.2 : ℤ) - (a hs.1 : ℤ)).natAbs.primeFactors, (1 + B / (p : ℝ)) := by
    have h1 := prod_le_inv_card_mul_sum_pow pairs hpairs_pos
      (fun hs ↦ ∏ p ∈ ((a hs.2 : ℤ) - (a hs.1 : ℤ)).natAbs.primeFactors,
        ((1 : ℝ) + 1 / (p : ℝ)) ^ k)
      (fun _ _ ↦ by positivity)
    refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun hs _ ↦ ?_) (by positivity))
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
    have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have ht1 : 1 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    rw [← pow_mul]
    simpa [B, M, div_eq_mul_inv, mul_comm] using
      one_add_pow_le_one_add_two_pow_sub_one_mul (by positivity) ht1 (k * M)
  have hpos_x : 0 ≤ x / (Real.log x) ^ k :=
    div_nonneg (by linarith) (pow_nonneg (Real.log_nonneg (by linarith)) k)
  calc (Int.primeLinearFormsCount (k - 1) (fun _ ↦ 1)
          (fun i : Fin (k - 1) ↦
            (a ⟨i.1 + 1, by omega⟩ : ℤ) - (a ⟨0, by omega⟩ : ℤ)) x : ℝ)
      ≤ C₀ *
          (∏ p ∈ (Int.linearFormDiscriminant (k - 1) q b).natAbs.primeFactors,
            ((1 : ℝ) - 1 / (p : ℝ)) ^
              ((Int.linearFormSolutionCount (k - 1) q b p : ℤ) - ((k - 1 : ℕ) : ℤ))) *
          (∏ p ∈ (∏ i : Fin (k - 1), b i).natAbs.primeFactors,
            ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ)) *
          (x / (Real.log x) ^ k) := h1
    _ ≤ C₀ *
          (∏ p ∈ E_all.natAbs.primeFactors, ((1 : ℝ) - 1 / (p : ℝ)) ^ (-(k : ℤ))) *
          (x / (Real.log x) ^ k) := by
        calc C₀ *
              (∏ p ∈ (Int.linearFormDiscriminant (k - 1) q b).natAbs.primeFactors,
                ((1 : ℝ) - 1 / (p : ℝ)) ^
                  ((Int.linearFormSolutionCount (k - 1) q b p : ℤ) - ((k - 1 : ℕ) : ℤ))) *
              (∏ p ∈ (∏ i : Fin (k - 1), b i).natAbs.primeFactors,
                ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ)) *
              (x / (Real.log x) ^ k)
            = C₀ *
                ((∏ p ∈ (Int.linearFormDiscriminant (k - 1) q b).natAbs.primeFactors,
                  ((1 : ℝ) - 1 / (p : ℝ)) ^
                    ((Int.linearFormSolutionCount (k - 1) q b p : ℤ) - ((k - 1 : ℕ) : ℤ))) *
                (∏ p ∈ (∏ i : Fin (k - 1), b i).natAbs.primeFactors,
                  ((1 : ℝ) - 1 / (p : ℝ)) ^ (-1 : ℤ))) *
                (x / (Real.log x) ^ k) := by ring
          _ ≤ C₀ *
                (∏ p ∈ E_all.natAbs.primeFactors, ((1 : ℝ) - 1 / (p : ℝ)) ^ (-(k : ℤ))) *
                (x / (Real.log x) ^ k) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left heuler_le hC₀_pos.le) hpos_x
    _ ≤ C₀ *
          ((2 : ℝ) ^ k * (((M : ℝ)⁻¹) * ∑ hs ∈ pairs,
            ∏ p ∈ ((a hs.2 : ℤ) - (a hs.1 : ℤ)).natAbs.primeFactors, (1 + B / (p : ℝ)))) *
          (x / (Real.log x) ^ k) := by
        have hcomb := heuler_pos_part.trans (mul_le_mul_of_nonneg_left hamgm (by positivity))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcomb hC₀_pos.le) hpos_x
    _ = C₀ * (2 : ℝ) ^ k * (M : ℝ)⁻¹ * (x / (Real.log x) ^ k) *
          ∑ hs ∈ pairs,
            ∏ p ∈ ((a hs.2 : ℤ) - (a hs.1 : ℤ)).natAbs.primeFactors, (1 + B / (p : ℝ)) := by ring

end TupleSieveBound

end Papers.arxiv_2606_06118
