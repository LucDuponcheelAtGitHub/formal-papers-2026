module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Schlitt, "Multiplication Tables for
   Integers with Restricted Prime Factors", arXiv:2603.19212v2, https://arxiv.org/abs/2603.19212.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19212.LowerBoundBlocks
public import Papers.arxiv_2603_19212.Propinquity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Squarefree

/-!
# Block Squarefree Divisor and Propinquity Sums (Lemmas 3.4, 3.5, and eq. (3.5))

Formalizes the lower bound for `∑_{a ∈ 𝒜(b)} τ(a) / a` (Lemma 3.4), the upper bound for
`∑_{a ∈ 𝒜(b)} W(a) / a` (Lemma 3.5), and the resulting Cauchy–Schwarz lower bound for
`∑_{a ∈ 𝒜(b)} L(a) / a` (eq. (3.5)) from Jeremy Schlitt, *Multiplication tables for integers
with restricted prime factors* (`arXiv:2603.19212v2`).

## Main declarations

- `Papers.arxiv_2603_19212.blockSquarefree_tau_lower_of_sq_bound`
- `Papers.arxiv_2603_19212.exists_blockSquarefree_tau_lower`
- `Papers.arxiv_2603_19212.blockSquarefree_closeDivisorPairs_upper`
- `Papers.arxiv_2603_19212.exists_blockSquarefree_closeDivisorPairs_upper`
- `Papers.arxiv_2603_19212.exists_blockSquarefree_divisorPropinquity_lower`

## Source correspondence

`MTP_arxiv_v1.tex` (`arXiv:2603.19212v2`):
- Lemma 3.4: `exists_blockSquarefree_tau_lower`,
  `blockSquarefree_tau_lower_of_sq_bound`
- Lemma 3.5: `exists_blockSquarefree_closeDivisorPairs_upper`,
  `blockSquarefree_closeDivisorPairs_upper`
- eq. (3.5): `exists_blockSquarefree_divisorPropinquity_lower`

## Formalization Notes

None (uses the repaired prime blocks from `LowerBoundBlocks.lean`).
-/

public section

namespace Papers.arxiv_2603_19212

open Set Finset

/-! ### Lemma 3.4: Lower Bound for `∑ τ(a) / a` -/

private lemma exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  have h2 : (Real.exp (2 * t))⁻¹ ≤ (1 + 2 * t)⁻¹ := inv_anti₀ (by linarith) h1
  rw [show (-2 * t : ℝ) = -(2 * t) by ring, Real.exp_neg]
  refine h2.trans ?_
  rw [inv_le_iff_one_le_mul₀' (by linarith)]
  nlinarith

private lemma factorial_mul_sum_powersetCard_ge {D : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ p ∈ D, 0 ≤ w p) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ p ∈ D, w p ≤ B) {b : ℕ}
    (hnonneg : 0 ≤ (∑ p ∈ D, w p) - (b : ℝ) * B) :
    ∀ m ≤ b, ((∑ p ∈ D, w p) - (b : ℝ) * B) ^ m ≤
      (m.factorial : ℝ) * ∑ S ∈ D.powersetCard m, ∏ p ∈ S, w p := by
  classical
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : ((m + 1 : ℕ) : ℝ) * ∑ T ∈ D.powersetCard (m + 1), ∏ p ∈ T, w p =
        ∑ S ∈ D.powersetCard m, (∏ p ∈ S, w p) * ∑ q ∈ D \ S, w q := by
      have h1 : ∑ S ∈ D.powersetCard m, (∏ p ∈ S, w p) * ∑ q ∈ D \ S, w q =
          ∑ x ∈ (D.powersetCard m).sigma (fun S ↦ D \ S), (∏ p ∈ x.1, w p) * w x.2 := by
        rw [Finset.sum_sigma]
        exact Finset.sum_congr rfl fun S _ ↦ Finset.mul_sum _ _ _
      have h2 : ((m + 1 : ℕ) : ℝ) * ∑ T ∈ D.powersetCard (m + 1), ∏ p ∈ T, w p =
          ∑ x ∈ (D.powersetCard (m + 1)).sigma (fun T ↦ T), ∏ p ∈ x.1, w p := by
        rw [Finset.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        dsimp only
        rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul]
      rw [h1, h2]
      refine (Finset.sum_nbij' (fun x ↦ ⟨insert x.2 x.1, x.2⟩) (fun y ↦ ⟨y.1.erase y.2, y.2⟩)
        ?_ ?_ ?_ ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hx ⊢
        refine ⟨⟨Finset.insert_subset hx.2.1 hx.1.1, ?_⟩, Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem hx.2.2, hx.1.2]
      · intro y hy
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hy ⊢
        refine ⟨⟨(Finset.erase_subset _ _).trans hy.1.1, ?_⟩, hy.1.1 hy.2,
          Finset.notMem_erase _ _⟩
        rw [Finset.card_erase_of_mem hy.2, hy.1.2]; omega
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_sdiff] at hx
        exact Sigma.ext (Finset.erase_insert hx.2.2) (heq_of_eq rfl)
      · intro y hy
        simp only [Finset.mem_sigma] at hy
        exact Sigma.ext (Finset.insert_erase hy.2) (heq_of_eq rfl)
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_sdiff] at hx
        rw [Finset.prod_insert hx.2.2, mul_comm]
    have hge : ((∑ p ∈ D, w p) - (b : ℝ) * B) * (∑ S ∈ D.powersetCard m, ∏ p ∈ S, w p) ≤
        ((m + 1 : ℕ) : ℝ) * ∑ T ∈ D.powersetCard (m + 1), ∏ p ∈ T, w p := by
      rw [hstep, Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS ↦ ?_
      obtain ⟨hSD, hScard⟩ := Finset.mem_powersetCard.mp hS
      have hprod_nn : 0 ≤ ∏ p ∈ S, w p := Finset.prod_nonneg fun p hp ↦ hw p (hSD hp)
      have hsub : (∑ p ∈ D, w p) - (b : ℝ) * B ≤ ∑ q ∈ D \ S, w q := by
        have hsum_S : ∑ q ∈ S, w q ≤ (b : ℝ) * B := by
          calc ∑ q ∈ S, w q ≤ ∑ _q ∈ S, B := Finset.sum_le_sum fun q hq ↦ hB q (hSD hq)
            _ = (m : ℝ) * B := by rw [Finset.sum_const, hScard, nsmul_eq_mul]
            _ ≤ (b : ℝ) * B := by
              have hmb : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.le_of_succ_le hm
              nlinarith
        have hdisj : ∑ q ∈ D, w q = (∑ q ∈ D \ S, w q) + ∑ q ∈ S, w q :=
          (Finset.sum_sdiff hSD).symm
        linarith
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hsub hprod_nn
    rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, pow_succ']
    calc ((∑ p ∈ D, w p) - (b : ℝ) * B) * ((∑ p ∈ D, w p) - (b : ℝ) * B) ^ m
        ≤ ((∑ p ∈ D, w p) - (b : ℝ) * B) *
            ((m.factorial : ℝ) * ∑ S ∈ D.powersetCard m, ∏ p ∈ S, w p) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm)) hnonneg
      _ = (m.factorial : ℝ) *
            (((∑ p ∈ D, w p) - (b : ℝ) * B) * ∑ S ∈ D.powersetCard m, ∏ p ∈ S, w p) := by
          ring
      _ ≤ (m.factorial : ℝ) *
            (((m + 1 : ℕ) : ℝ) * ∑ T ∈ D.powersetCard (m + 1), ∏ p ∈ T, w p) :=
          mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg _)
      _ = ((m + 1 : ℕ) : ℝ) *
            ((m.factorial : ℝ) * ∑ T ∈ D.powersetCard (m + 1), ∏ p ∈ T, w p) := by ring

private lemma sum_inv_blockSquarefreeSet_eq_prod {Q : Set ℕ} (hprime : ∀ p ∈ Q, p.Prime)
    (δ c : ℝ) (h : ℕ) (b : ℕ → ℕ) :
    ∑ a ∈ blockSquarefreeSet Q δ c h b, (1 : ℝ) / (a : ℝ) =
      ∏ j ∈ Finset.Icc 1 h,
        ∑ S ∈ (primeBlockFinset Q δ c j).powersetCard (b j), ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
  classical
  let F : Finset (∀ j : Finset.Icc 1 h, Finset ℕ) :=
    Fintype.piFinset fun j : Finset.Icc 1 h ↦ (primeBlockFinset Q δ c j.1).powersetCard (b j.1)
  have hprod : ∏ j ∈ Finset.Icc 1 h,
      ∑ S ∈ (primeBlockFinset Q δ c j).powersetCard (b j), ∏ p ∈ S, (1 : ℝ) / (p : ℝ) =
      ∑ f ∈ F, ∏ j : Finset.Icc 1 h, ∏ p ∈ f j, (1 : ℝ) / (p : ℝ) := by
    rw [← Finset.prod_coe_sort (Finset.Icc 1 h), Finset.prod_univ_sum]
  rw [hprod]
  refine (Finset.sum_nbij' (fun f ↦ ∏ j : Finset.Icc 1 h, ∏ p ∈ f j, p)
    (fun a j ↦ a.primeFactors ∩ primeBlockFinset Q δ c j.1) ?_ ?_ ?_ ?_ ?_).symm
  · intro f hf
    have hfj : ∀ j : Finset.Icc 1 h, f j ⊆ primeBlockFinset Q δ c j.1 ∧ (f j).card = b j.1 :=
      fun j ↦ Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf j)
    have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Finset.Icc 1 h)) f := fun i _ j _ hij ↦
      (pairwise_disjoint_primeBlockFinset Q δ c (fun h ↦ hij (Subtype.ext h))).mono
        (hfj i).1 (hfj j).1
    have hprod_eq : ∏ j : Finset.Icc 1 h, ∏ p ∈ f j, p =
        ∏ p ∈ Finset.univ.biUnion f, p := (Finset.prod_biUnion (by simpa using hdisj)).symm
    have hU_prime : ∀ p ∈ Finset.univ.biUnion f, p.Prime := fun p hp ↦ by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨j, hpj⟩
      have hmem := mem_primeBlockFinset_iff.mp ((hfj j).1 hpj)
      have hjne : j.1 ≠ 0 := by have := (Finset.mem_Icc.mp j.2).1; omega
      rcases Nat.exists_eq_succ_of_ne_zero hjne with ⟨j', hj'⟩
      rw [hj', mem_primeBlock_succ_iff] at hmem; exact hprime p hmem.1
    rw [mem_blockSquarefreeSet_iff hprime, hprod_eq]
    have hpf := primeFactors_prod_primes hU_prime
    refine ⟨?_, squarefree_prod_primes hU_prime, ?_, ?_⟩
    · rw [mem_restrictedInts_iff, hpf]
      refine ⟨Nat.succ_le_of_lt (Finset.prod_pos fun p hp ↦ (hU_prime p hp).pos), fun p hp ↦ ?_⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨j, hpj⟩
      have hmem := mem_primeBlockFinset_iff.mp ((hfj j).1 hpj)
      have hjne : j.1 ≠ 0 := by have := (Finset.mem_Icc.mp j.2).1; omega
      rcases Nat.exists_eq_succ_of_ne_zero hjne with ⟨j', hj'⟩
      rw [hj', mem_primeBlock_succ_iff] at hmem; exact hmem.1
    · rw [hpf]; intro p hp
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨j, hpj⟩
      exact ⟨j.1, j.2, mem_primeBlockFinset_iff.mp ((hfj j).1 hpj)⟩
    · rw [hpf]; intro j hj
      have hinter : (Finset.univ.biUnion f) ∩ primeBlockFinset Q δ c j = f ⟨j, hj⟩ := by
        ext p; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨i, hpi⟩, hpj⟩
          by_cases hij : i.1 = j
          · have : i = ⟨j, hj⟩ := Subtype.ext hij; rwa [← this]
          · exact absurd hpj (Finset.disjoint_left.mp
              (pairwise_disjoint_primeBlockFinset Q δ c hij) ((hfj i).1 hpi))
        · intro hp; exact ⟨⟨⟨j, hj⟩, hp⟩, (hfj ⟨j, hj⟩).1 hp⟩
      rw [hinter, (hfj ⟨j, hj⟩).2]
  · intro a ha
    have hmem := (mem_blockSquarefreeSet_iff hprime).mp ha
    exact Fintype.mem_piFinset.mpr fun j ↦
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hmem.2.2.2 j.1 j.2⟩
  · intro f hf
    have hfj : ∀ j : Finset.Icc 1 h, f j ⊆ primeBlockFinset Q δ c j.1 :=
      fun j ↦ (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf j)).1
    have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Finset.Icc 1 h)) f := fun i _ j _ hij ↦
      (pairwise_disjoint_primeBlockFinset Q δ c (fun h ↦ hij (Subtype.ext h))).mono (hfj i) (hfj j)
    have hU_prime : ∀ p ∈ Finset.univ.biUnion f, p.Prime := fun p hp ↦ by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨j, hpj⟩
      have hmem := mem_primeBlockFinset_iff.mp (hfj j hpj)
      have hjne : j.1 ≠ 0 := by have := (Finset.mem_Icc.mp j.2).1; omega
      rcases Nat.exists_eq_succ_of_ne_zero hjne with ⟨j', hj'⟩
      rw [hj', mem_primeBlock_succ_iff] at hmem; exact hprime p hmem.1
    funext j
    rw [← Finset.prod_biUnion (by simpa using hdisj), primeFactors_prod_primes hU_prime]
    ext p; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hpi⟩, hpj⟩
      by_cases hij : i = j
      · rwa [← hij]
      · exact absurd hpj (Finset.disjoint_left.mp
          (pairwise_disjoint_primeBlockFinset Q δ c (fun h ↦ hij (Subtype.ext h))) (hfj i hpi))
    · intro hp; exact ⟨⟨j, hp⟩, hfj j hp⟩
  · intro a ha
    obtain ⟨_, hsq, hcov, _⟩ := (mem_blockSquarefreeSet_iff hprime).mp ha
    have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Finset.Icc 1 h))
        (fun j : Finset.Icc 1 h ↦ a.primeFactors ∩ primeBlockFinset Q δ c j.1) :=
      fun i _ j _ hij ↦
        (pairwise_disjoint_primeBlockFinset Q δ c (fun h ↦ hij (Subtype.ext h))).mono
          Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.prod_biUnion (by simpa using hdisj)]
    have hunion : Finset.univ.biUnion (fun j : Finset.Icc 1 h ↦
        a.primeFactors ∩ primeBlockFinset Q δ c j.1) = a.primeFactors := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
        mem_primeBlockFinset_iff]
      exact ⟨fun ⟨_, hp, _⟩ ↦ hp, fun hp ↦ by
        obtain ⟨j, hj, hpj⟩ := hcov p hp; exact ⟨⟨j, hj⟩, hp, hpj⟩⟩
    rw [hunion, Nat.prod_primeFactors_of_squarefree hsq]
  · intro f _
    simp only [Nat.cast_prod, one_div, Finset.prod_inv_distrib]

/-- Quadratic-bound version of Lemma 3.4: uniformly over `M ≥ M₀(c, κ)` and block count vectors
satisfying `b j = 0` for `j < M` and `b j ≤ j ^ 2 + j` for `M ≤ j ≤ h`,
`exp (-2) * (2 δ log 2)^k / ∏ b_j! ≤ ∑_{a ∈ 𝒜(b)} τ(a) / a`. -/
theorem blockSquarefree_tau_lower_of_sq_bound {c κ : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1 / 10) (hκ : 2 ≤ κ) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ {Q : Set ℕ} {δ : ℝ}, HasPrimeDensity Q δ κ → c ≤ δ →
      ∀ (M h : ℕ) (b : ℕ → ℕ), M₀ ≤ M → M ≤ h → (∀ j < M, b j = 0) →
        (∀ j ∈ Finset.Icc M h, b j ≤ j ^ 2 + j) →
          let k := ∑ j ∈ Finset.Icc M h, b j
          Real.exp (-2) *
              ((2 * δ * Real.log 2) ^ k / ∏ j ∈ Finset.Icc M h, ((b j).factorial : ℝ)) ≤
            ∑ a ∈ blockSquarefreeSet Q δ c h b, ((a.divisors.card : ℝ) / (a : ℝ)) := by
  obtain ⟨R, hR_pos, hR⟩ := exists_log_lambdaSeq_bounds hc hc1 hκ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := 4 * 46656 * (2 : ℝ) ^ (6 + 6 * R) / (c * Real.log 2)
  set M₀ : ℕ := max 2 (Nat.ceil (2 * K))
  refine ⟨M₀, le_max_left _ _, fun {Q δ} hQ hcδ M h b hM₀ hMh hb0 hbsq ↦ ?_⟩
  have hδ : 0 < δ := hQ.2.1
  set k := ∑ j ∈ Finset.Icc M h, b j
  have hk_eq : ∑ j ∈ Finset.Icc 1 h, b j = k := by
    have hsub : Finset.Icc M h ⊆ Finset.Icc 1 h := Finset.Icc_subset_Icc_left (by omega)
    rw [← Finset.sum_subset hsub]
    intro j hj hjM
    exact hb0 j (by simp only [Finset.mem_Icc] at hj hjM; omega)
  have htau : ∑ a ∈ blockSquarefreeSet Q δ c h b, ((a.divisors.card : ℝ) / (a : ℝ)) =
      (2 : ℝ) ^ k * ∑ a ∈ blockSquarefreeSet Q δ c h b, (1 : ℝ) / (a : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hsq := squarefree_of_mem_blockSquarefreeSet hQ.1 ha
    have hcard := card_primeFactors_of_mem_blockSquarefreeSet hQ.1 ha
    have ha_eq : ∏ p ∈ a.primeFactors, p = a := Nat.prod_primeFactors_of_squarefree hsq
    have hdiv : a.divisors.card = 2 ^ k := by
      rw [← ha_eq, card_divisors_prod_primes (fun p hp ↦ Nat.prime_of_mem_primeFactors hp),
        hcard, hk_eq]
    rw [hdiv]; push_cast; ring
  rw [htau, sum_inv_blockSquarefreeSet_eq_prod hQ.1]
  have hprod_split : ∏ j ∈ Finset.Icc 1 h,
      ∑ S ∈ (primeBlockFinset Q δ c j).powersetCard (b j), ∏ p ∈ S, (1 : ℝ) / (p : ℝ) =
      ∏ j ∈ Finset.Icc M h,
        ∑ S ∈ (primeBlockFinset Q δ c j).powersetCard (b j), ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
    refine (Finset.prod_subset (Finset.Icc_subset_Icc_left (by omega)) fun j hj hjM ↦ ?_).symm
    have hbj : b j = 0 := hb0 j (by simp only [Finset.mem_Icc] at hj hjM; omega)
    rw [hbj]; simp
  rw [hprod_split]
  have hterm : ∀ j ∈ Finset.Icc M h,
      Real.exp (-((1 / 2 : ℝ) ^ j)) * ((δ * Real.log 2) ^ (b j) / ((b j).factorial : ℝ)) ≤
        ∑ S ∈ (primeBlockFinset Q δ c j).powersetCard (b j), ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
    intro j hj
    have hjM : M ≤ j := (Finset.mem_Icc.mp hj).1
    have hj2 : 2 ≤ j := by omega
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hlam_pos : 0 < lambdaSeq Q δ c j' := by linarith [one_point_nine_le_lambdaSeq Q δ c j']
    set eps : ℝ := ((b (j' + 1) + 1 : ℕ) : ℝ) / (δ * Real.log 2 * lambdaSeq Q δ c j')
    have hlog_lo : (2 : ℝ) ^ ((j' : ℝ) - R) ≤ Real.log (lambdaSeq Q δ c j') :=
      (hR hQ hcδ j' (by omega)).1
    set x : ℝ := (2 : ℝ) ^ ((j' : ℝ) - R)
    have hx_pos : 0 < x := Real.rpow_pos_of_pos two_pos _
    have hexp_x : x ^ 6 / 46656 ≤ lambdaSeq Q δ c j' := by
      have h1 : (x / 6) ^ 6 ≤ Real.exp x := by
        have ha : x / 6 ≤ Real.exp (x / 6) := by linarith [Real.add_one_le_exp (x / 6)]
        calc (x / 6) ^ 6 ≤ (Real.exp (x / 6)) ^ 6 := pow_le_pow_left₀ (by positivity) ha 6
          _ = Real.exp x := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have h2 : Real.exp x ≤ lambdaSeq Q δ c j' := by
        rw [← Real.exp_log hlam_pos]; exact Real.exp_le_exp.mpr hlog_lo
      have h3 : x ^ 6 / 46656 = (x / 6) ^ 6 := by ring
      linarith
    have hx6 : x ^ 6 = (64 : ℝ) ^ (j' + 1) * (2 : ℝ) ^ (-(6 + 6 * R)) := by
      have h1 : x ^ 6 = (2 : ℝ) ^ ((6 : ℝ) * ((j' : ℝ) - R)) := by
        dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; push_cast; ring_nf
      have h2 : (64 : ℝ) ^ (j' + 1) = (2 : ℝ) ^ ((6 : ℝ) * ((j' + 1 : ℕ) : ℝ)) := by
        rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, ← pow_mul, ← Real.rpow_natCast]
        push_cast; ring_nf
      rw [h1, h2, ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
    have hb_le : ((b (j' + 1) + 1 : ℕ) : ℝ) ≤ 2 * ((j' + 1 : ℕ) : ℝ) ^ 2 := by
      have hsq : b (j' + 1) ≤ (j' + 1) ^ 2 + (j' + 1) := hbsq (j' + 1) hj
      have h1 : b (j' + 1) + 1 ≤ 2 * (j' + 1) ^ 2 := by nlinarith
      exact_mod_cast h1
    have hpow16 : ((j' + 1 : ℕ) : ℝ) ^ 4 ≤ (16 : ℝ) ^ (j' + 1) := by
      have h2j : j' + 1 ≤ 2 ^ (j' + 1) := (Nat.lt_two_pow_self (n := j' + 1)).le
      have h2r : ((j' + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j' + 1) := by exact_mod_cast h2j
      calc ((j' + 1 : ℕ) : ℝ) ^ 4
          ≤ ((2 : ℝ) ^ (j' + 1)) ^ 4 := pow_le_pow_left₀ (by positivity) h2r 4
        _ = (16 : ℝ) ^ (j' + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hK_le : K ≤ (2 : ℝ) ^ (j' + 1) / 2 := by
      have hM0_le : 2 * K ≤ (M₀ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
      have hMj : (M₀ : ℝ) ≤ ((j' + 1 : ℕ) : ℝ) := by exact_mod_cast (hM₀.trans hjM)
      have h2j : ((j' + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j' + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := j' + 1)).le
      linarith
    have hprod_eps : ((b (j' + 1) + 1 : ℕ) : ℝ) * eps ≤ (1 / 2 : ℝ) ^ (j' + 1) / 2 := by
      have hnum : ((b (j' + 1) + 1 : ℕ) : ℝ) * ((b (j' + 1) + 1 : ℕ) : ℝ) ≤
          4 * (16 : ℝ) ^ (j' + 1) := by
        have h1 : ((b (j' + 1) + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * ((j' + 1 : ℕ) : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hb_le 2
        nlinarith [hpow16]
      have hden_lo : c * Real.log 2 * ((64 : ℝ) ^ (j' + 1) * (2 : ℝ) ^ (-(6 + 6 * R)) / 46656) ≤
          δ * Real.log 2 * lambdaSeq Q δ c j' := by
        have h1 : c * Real.log 2 ≤ δ * Real.log 2 := mul_le_mul_of_nonneg_right hcδ hlog2.le
        have h2 : (64 : ℝ) ^ (j' + 1) * (2 : ℝ) ^ (-(6 + 6 * R)) / 46656 ≤ lambdaSeq Q δ c j' := by
          rw [← hx6]; exact hexp_x
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have h1 : ((b (j' + 1) + 1 : ℕ) : ℝ) * eps =
          ((b (j' + 1) + 1 : ℕ) : ℝ) * ((b (j' + 1) + 1 : ℕ) : ℝ) /
            (δ * Real.log 2 * lambdaSeq Q δ c j') := by simp only [eps]; ring
      rw [h1]
      have h2 : ((b (j' + 1) + 1 : ℕ) : ℝ) * ((b (j' + 1) + 1 : ℕ) : ℝ) /
          (δ * Real.log 2 * lambdaSeq Q δ c j') ≤
          (4 * (16 : ℝ) ^ (j' + 1)) /
            (c * Real.log 2 * ((64 : ℝ) ^ (j' + 1) * (2 : ℝ) ^ (-(6 + 6 * R)) / 46656)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden_lo
      refine h2.trans ?_
      have heq_K : (4 * (16 : ℝ) ^ (j' + 1)) /
          (c * Real.log 2 * ((64 : ℝ) ^ (j' + 1) * (2 : ℝ) ^ (-(6 + 6 * R)) / 46656)) =
          K * ((1 / 4 : ℝ) ^ (j' + 1)) := by
        have hpow_div : (16 : ℝ) ^ (j' + 1) / (64 : ℝ) ^ (j' + 1) = (1 / 4 : ℝ) ^ (j' + 1) := by
          rw [← div_pow]; norm_num
        have h2neg : (2 : ℝ) ^ (-(6 + 6 * R)) = ((2 : ℝ) ^ (6 + 6 * R))⁻¹ :=
          Real.rpow_neg two_pos.le _
        dsimp only [K]; rw [h2neg, ← hpow_div]
        field_simp [hc.ne', hlog2.ne', (Real.rpow_pos_of_pos two_pos (6 + 6 * R)).ne']
      rw [heq_K]
      have h42 : (1 / 4 : ℝ) ^ (j' + 1) = ((2 : ℝ) ^ (j' + 1))⁻¹ * (1 / 2 : ℝ) ^ (j' + 1) := by
        rw [← inv_pow, ← mul_pow]; norm_num
      rw [h42]
      have hK_mul : K * ((2 : ℝ) ^ (j' + 1))⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (j' + 1)]
    have heps_nn : 0 ≤ eps := by positivity
    have heps_le : eps ≤ 1 / 2 := by
      have h1 : (1 : ℝ) ≤ ((b (j' + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      have h2 : (1 / 2 : ℝ) ^ (j' + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have hS_ge := primeRecipSumIn_block_ge hQ hc hc1 hcδ j'
    have hdiff_eq : (δ * Real.log 2) * (1 - eps) =
        (δ * Real.log 2 - 1 / lambdaSeq Q δ c j') -
          (b (j' + 1) : ℝ) * (1 / lambdaSeq Q δ c j') := by
      dsimp only [eps]; push_cast; field_simp [hδ.ne', hlog2.ne', hlam_pos.ne']; ring
    have hB : ∀ p ∈ primeBlockFinset Q δ c (j' + 1), (1 : ℝ) / (p : ℝ) ≤ 1 / lambdaSeq Q δ c j' :=
      fun p hp ↦ one_div_le_one_div_of_le hlam_pos ((mem_primeBlock_succ_iff.mp
        (mem_primeBlockFinset_iff.mp hp)).2.1.le)
    have hfac := factorial_mul_sum_powersetCard_ge (D := primeBlockFinset Q δ c (j' + 1))
      (w := fun p ↦ (1 : ℝ) / (p : ℝ)) (fun _ _ ↦ by positivity) (by positivity) hB
      (b := b (j' + 1))
      (by linarith [mul_nonneg (mul_pos hδ hlog2).le (by linarith : 0 ≤ 1 - eps)])
      (b (j' + 1)) le_rfl
    have hpow_ge : ((δ * Real.log 2) * (1 - eps)) ^ b (j' + 1) ≤
        ((b (j' + 1)).factorial : ℝ) *
          ∑ S ∈ (primeBlockFinset Q δ c (j' + 1)).powersetCard (b (j' + 1)),
            ∏ p ∈ S, (1 : ℝ) / (p : ℝ) :=
      (pow_le_pow_left₀ (mul_nonneg (mul_pos hδ hlog2).le (by linarith)) (by linarith) _).trans hfac
    have hexp_ge : Real.exp (-((1 / 2 : ℝ) ^ (j' + 1))) ≤ (1 - eps) ^ b (j' + 1) := by
      have h1 : Real.exp (-2 * eps) ≤ 1 - eps := exp_neg_two_mul_le_one_sub heps_nn heps_le
      calc Real.exp (-((1 / 2 : ℝ) ^ (j' + 1)))
          ≤ Real.exp (-((b (j' + 1) : ℝ) * (2 * eps))) := Real.exp_le_exp.mpr (by
            have hle : (b (j' + 1) : ℝ) ≤ ((b (j' + 1) + 1 : ℕ) : ℝ) := by push_cast; linarith
            nlinarith)
        _ = (Real.exp (-2 * eps)) ^ b (j' + 1) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 - eps) ^ b (j' + 1) := pow_le_pow_left₀ (Real.exp_pos _).le h1 _
    have hfac_pos : (0 : ℝ) < ((b (j' + 1)).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos _
    rw [mul_div_assoc', div_le_iff₀' hfac_pos]
    calc Real.exp (-((1 / 2 : ℝ) ^ (j' + 1))) * (δ * Real.log 2) ^ b (j' + 1)
        ≤ (1 - eps) ^ b (j' + 1) * (δ * Real.log 2) ^ b (j' + 1) :=
          mul_le_mul_of_nonneg_right hexp_ge (by positivity)
      _ = ((δ * Real.log 2) * (1 - eps)) ^ b (j' + 1) := by rw [mul_comm, ← mul_pow]
      _ ≤ _ := hpow_ge
  have hprod_ge : ∏ j ∈ Finset.Icc M h,
      (Real.exp (-((1 / 2 : ℝ) ^ j)) * ((δ * Real.log 2) ^ (b j) / ((b j).factorial : ℝ))) ≤
      ∏ j ∈ Finset.Icc M h,
        ∑ S ∈ (primeBlockFinset Q δ c j).powersetCard (b j), ∏ p ∈ S, (1 : ℝ) / (p : ℝ) :=
    Finset.prod_le_prod₀ (fun j _ ↦ by positivity) hterm
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum] at hprod_ge
  have hsum_half : ∑ j ∈ Finset.Icc M h, (1 / 2 : ℝ) ^ j ≤ 2 := by
    calc ∑ j ∈ Finset.Icc M h, (1 / 2 : ℝ) ^ j
        ≤ ∑ j ∈ Finset.range (h + 1), (1 / 2 : ℝ) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2))
            (fun _ _ _ ↦ by positivity)
      _ = 2 - 2 * (1 / 2 : ℝ) ^ (h + 1) := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]; ring
      _ ≤ 2 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (h + 1)]
  have hexp2 : Real.exp (-2) ≤ Real.exp (∑ j ∈ Finset.Icc M h, -((1 / 2 : ℝ) ^ j)) := by
    rw [Finset.sum_neg_distrib]; exact Real.exp_le_exp.mpr (by linarith)
  have hmul_pow : (2 : ℝ) ^ k * (Real.exp (-2) * ((δ * Real.log 2) ^ k /
      ∏ j ∈ Finset.Icc M h, ((b j).factorial : ℝ))) =
      Real.exp (-2) * ((2 * δ * Real.log 2) ^ k /
        ∏ j ∈ Finset.Icc M h, ((b j).factorial : ℝ)) := by
    rw [show (2 * δ * Real.log 2 : ℝ) = 2 * (δ * Real.log 2) by ring, mul_pow]; ring
  dsimp only
  rw [← hmul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_right hexp2 (by positivity)).trans hprod_ge

/-- **Lemma 3.4**: lower bound for `∑_{a ∈ 𝒜(b)} τ(a) / a` uniformly over
`M ≥ M₀(c, κ)` and block count vectors with `b_j = 0` for `j < M` and `b_j ≤ M j` for
`M ≤ j ≤ h`. -/
theorem exists_blockSquarefree_tau_lower {c κ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 10) (hκ : 2 ≤ κ) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M → ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {Q : Set ℕ} {δ : ℝ}, HasPrimeDensity Q δ κ → c ≤ δ →
        ∀ (h : ℕ) (b : ℕ → ℕ), M ≤ h → (∀ j < M, b j = 0) →
          (∀ j ∈ Finset.Icc M h, b j ≤ M * j) →
            let k := ∑ j ∈ Finset.Icc M h, b j
            C₁ * ((2 * δ * Real.log 2) ^ k / ∏ j ∈ Finset.Icc M h, ((b j).factorial : ℝ)) ≤
              ∑ a ∈ blockSquarefreeSet Q δ c h b, ((a.divisors.card : ℝ) / (a : ℝ)) := by
  obtain ⟨M₀, hM₀2, hbound⟩ := blockSquarefree_tau_lower_of_sq_bound hc hc1 hκ
  refine ⟨M₀, hM₀2, fun M hM ↦ ⟨Real.exp (-2), Real.exp_pos _,
    fun hQ hcδ h b hMh hb0 hbM ↦ hbound hQ hcδ M h b hM hMh hb0 fun j hj ↦ ?_⟩⟩
  have hjM : M ≤ j := (Finset.mem_Icc.mp hj).1
  exact (hbM j hj).trans (by nlinarith)

/-! ### Lemma 3.5: Upper Bound for `∑ W(a) / a` -/

private lemma sum_inv_primeBlock_Icc_four_mul_le {c κ : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1 / 10) (hκ : 2 ≤ κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Q : Set ℕ} {δ : ℝ}, HasPrimeDensity Q δ κ → c ≤ δ →
      ∀ {j : ℕ}, 2 ≤ j → ∀ {U : ℝ}, 0 < U →
        ∑ q ∈ (primeBlockFinset Q δ c j).filter (fun q : ℕ ↦ U ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 * U),
          (1 : ℝ) / (q : ℝ) ≤ K * (δ * Real.log 2) * (2 : ℝ) ^ (-(j : ℝ)) := by
  obtain ⟨R, _, hR⟩ := exists_log_lambdaSeq_bounds hc hc1 hκ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set C0 : ℝ := 1 + Real.log 4 + 2 * (2 * κ + (κ + 1) * Real.log 4 + (Real.log 4) ^ 2)
  set K : ℝ := C0 * (2 : ℝ) ^ (1 + R) / (c * Real.log 2)
  have hC0_pos : 0 < C0 := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  refine ⟨K, by positivity, fun {Q δ} hQ hcδ {j} hj {U} hU ↦ ?_⟩
  classical
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  set lam := lambdaSeq Q δ c j'
  have h2lam : 2 ≤ lam := by
    linarith [twenty_le_blockStart hc hc1, blockStart_le_lambdaSeq Q δ c j']
  have hlog_lam_pos : 0 < Real.log lam := Real.log_pos (one_lt_two.trans_le h2lam)
  have hlog_lam_half : (1 / 2 : ℝ) < Real.log lam :=
    hlog2_half.trans_le (Real.log_le_log two_pos h2lam)
  have h4bound : ∀ A : ℝ, lam ≤ A →
      primeRecipSumIn Q (4 * A) - primeRecipSumIn Q A ≤
        (Real.log 4 + 2 * (2 * κ + (κ + 1) * Real.log 4 + (Real.log 4) ^ 2)) / Real.log lam := by
    intro A hA
    have h2A : 2 ≤ A := h2lam.trans hA
    have hlogA : 0 < Real.log A := Real.log_pos (one_lt_two.trans_le h2A)
    have hlog_le : Real.log lam ≤ Real.log A := Real.log_le_log (by linarith) hA
    have h1 := (abs_le.mp (abs_sum_inv_primes_in_Ioc_four_mul_sub_le hQ h2A)).2
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hnum_le : 2 * κ + (κ + δ) * Real.log 4 + δ * (Real.log 4) ^ 2 ≤
        2 * κ + (κ + 1) * Real.log 4 + (Real.log 4) ^ 2 := by
      have hδ1 : δ ≤ 1 := hQ.2.2.1
      nlinarith [sq_nonneg (Real.log 4)]
    have hsq_le : (2 * κ + (κ + 1) * Real.log 4 + (Real.log 4) ^ 2) / (Real.log A) ^ 2 ≤
        2 * (2 * κ + (κ + 1) * Real.log 4 + (Real.log 4) ^ 2) / Real.log lam := by
      rw [sq (Real.log A), ← div_div]
      have hA_half : (1 / 2 : ℝ) < Real.log A := hlog_lam_half.trans_le hlog_le
      have hstep1 := div_le_div_of_nonneg_left (by positivity :
        0 ≤ 2 * κ + (κ + 1) * Real.log 4 + (Real.log 4) ^ 2) hlog_lam_pos hlog_le
      have hstep2 := div_le_div_of_nonneg_left (by positivity :
        0 ≤ (2 * κ + (κ + 1) * Real.log 4 + (Real.log 4) ^ 2) / Real.log lam)
        (by norm_num : (0 : ℝ) < 1 / 2) hA_half.le
      calc (2 * κ + (κ + 1) * Real.log 4 + (Real.log 4) ^ 2) / Real.log A / Real.log A
          ≤ (2 * κ + (κ + 1) * Real.log 4 + (Real.log 4) ^ 2) / Real.log lam / Real.log A :=
            div_le_div_of_nonneg_right hstep1 hlogA.le
        _ ≤ (2 * κ + (κ + 1) * Real.log 4 + (Real.log 4) ^ 2) / Real.log lam / (1 / 2) := hstep2
        _ = 2 * (2 * κ + (κ + 1) * Real.log 4 + (Real.log 4) ^ 2) / Real.log lam := by ring
    have hmain_le : δ * Real.log 4 / Real.log A ≤ Real.log 4 / Real.log lam := by
      calc δ * Real.log 4 / Real.log A ≤ Real.log 4 / Real.log A :=
            div_le_div_of_nonneg_right (by nlinarith [hQ.2.2.1]) hlogA.le
        _ ≤ Real.log 4 / Real.log lam := div_le_div_of_nonneg_left hlog4_nn hlog_lam_pos hlog_le
    have herr_le : (2 * κ + (κ + δ) * Real.log 4 + δ * (Real.log 4) ^ 2) / (Real.log A) ^ 2 ≤
        (2 * κ + (κ + 1) * Real.log 4 + (Real.log 4) ^ 2) / (Real.log A) ^ 2 :=
      div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
    rw [add_div]; linarith
  have hsum_le : ∑ q ∈ (primeBlockFinset Q δ c (j' + 1)).filter
      (fun q : ℕ ↦ U ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 * U), (1 : ℝ) / (q : ℝ) ≤ C0 / Real.log lam := by
    rcases le_or_gt U lam with hUlam | hlamU
    · have hsub : (primeBlockFinset Q δ c (j' + 1)).filter
          (fun q : ℕ ↦ U ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 * U) ⊆
          (Finset.Ioc ⌊lam⌋₊ ⌊4 * lam⌋₊).filter (· ∈ Q) := by
        intro q hq
        simp only [Finset.mem_filter, mem_primeBlockFinset_iff, mem_primeBlock_succ_iff,
          Finset.mem_Ioc] at hq ⊢
        rw [Nat.floor_lt (by linarith), Nat.le_floor_iff (by linarith)]
        exact ⟨⟨hq.1.2.1, by linarith⟩, hq.1.1⟩
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ)) (fun _ _ _ ↦ by positivity)
      rw [← primeRecipSumIn_sub_eq_sum_Ioc Q (by linarith : lam ≤ 4 * lam)] at h1
      have h2 := h4bound lam le_rfl
      have h3 : (0 : ℝ) ≤ 1 / Real.log lam := by positivity
      dsimp only [C0]; rw [show (1 + Real.log 4 + 2 * (2 * κ + (κ + 1) * Real.log 4 +
        (Real.log 4) ^ 2)) / Real.log lam = 1 / Real.log lam + (Real.log 4 +
          2 * (2 * κ + (κ + 1) * Real.log 4 + (Real.log 4) ^ 2)) / Real.log lam by ring]
      linarith
    · set S := (primeBlockFinset Q δ c (j' + 1)).filter
        (fun q : ℕ ↦ U ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 * U)
      have hsub : S ⊆ {⌊U⌋₊} ∪ (Finset.Ioc ⌊U⌋₊ ⌊4 * U⌋₊).filter (· ∈ Q) := by
        intro q hq
        simp only [S, Finset.mem_filter, mem_primeBlockFinset_iff, mem_primeBlock_succ_iff,
          Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc] at hq ⊢
        rw [Nat.floor_lt hU.le, Nat.le_floor_iff (by linarith)]
        rcases eq_or_lt_of_le hq.2.1 with hEq | hLt
        · left; rw [hEq, Nat.floor_natCast]
        · right; exact ⟨⟨hLt, hq.2.2⟩, hq.1.1⟩
      have hdisj : Disjoint ({⌊U⌋₊} : Finset ℕ) ((Finset.Ioc ⌊U⌋₊ ⌊4 * U⌋₊).filter (· ∈ Q)) := by
        simp
      have h1 : ∑ q ∈ S, (1 : ℝ) / (q : ℝ) ≤
          (1 : ℝ) / (⌊U⌋₊ : ℝ) + (primeRecipSumIn Q (4 * U) - primeRecipSumIn Q U) := by
        rw [primeRecipSumIn_sub_eq_sum_Ioc Q (by linarith : U ≤ 4 * U)]
        calc ∑ q ∈ S, (1 : ℝ) / (q : ℝ)
            ≤ ∑ q ∈ {⌊U⌋₊} ∪ (Finset.Ioc ⌊U⌋₊ ⌊4 * U⌋₊).filter (· ∈ Q), (1 : ℝ) / (q : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
          _ = (1 : ℝ) / (⌊U⌋₊ : ℝ) +
              ∑ q ∈ (Finset.Ioc ⌊U⌋₊ ⌊4 * U⌋₊).filter (· ∈ Q), (1 : ℝ) / (q : ℝ) := by
              rw [Finset.sum_union hdisj, Finset.sum_singleton]
      have hfl_ge : Real.log lam ≤ (⌊U⌋₊ : ℝ) := by
        have hlt : U - 1 < (⌊U⌋₊ : ℝ) := Nat.sub_one_lt_floor U
        have hlog_le : Real.log lam ≤ lam - 1 := Real.log_le_sub_one_of_pos (by linarith)
        linarith
      have hsing : (1 : ℝ) / (⌊U⌋₊ : ℝ) ≤ 1 / Real.log lam :=
        one_div_le_one_div_of_le hlog_lam_pos hfl_ge
      have h2 := h4bound U hlamU.le
      dsimp only [C0]; rw [show (1 + Real.log 4 + 2 * (2 * κ + (κ + 1) * Real.log 4 +
        (Real.log 4) ^ 2)) / Real.log lam = 1 / Real.log lam + (Real.log 4 +
          2 * (2 * κ + (κ + 1) * Real.log 4 + (Real.log 4) ^ 2)) / Real.log lam by ring]
      linarith
  refine hsum_le.trans ?_
  have hlog_lo : (2 : ℝ) ^ ((j' : ℝ) - R) ≤ Real.log lam := (hR hQ hcδ j' (by omega)).1
  have hinv : 1 / Real.log lam ≤ (2 : ℝ) ^ (1 + R) * (2 : ℝ) ^ (-((j' + 1 : ℕ) : ℝ)) := by
    have h1 := one_div_le_one_div_of_le (Real.rpow_pos_of_pos two_pos _) hlog_lo
    refine h1.trans_eq ?_
    rw [one_div, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos]
    congr 1; push_cast; ring
  have hδc : (1 : ℝ) ≤ (δ * Real.log 2) / (c * Real.log 2) := by
    rw [one_le_div (mul_pos hc hlog2)]; exact mul_le_mul_of_nonneg_right hcδ hlog2.le
  calc C0 / Real.log lam = C0 * (1 / Real.log lam) := by ring
    _ ≤ C0 * ((2 : ℝ) ^ (1 + R) * (2 : ℝ) ^ (-((j' + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hinv hC0_pos.le
    _ ≤ C0 * ((2 : ℝ) ^ (1 + R) * (2 : ℝ) ^ (-((j' + 1 : ℕ) : ℝ))) *
          ((δ * Real.log 2) / (c * Real.log 2)) :=
        le_mul_of_one_le_right (by positivity) hδc
    _ = K * (δ * Real.log 2) * (2 : ℝ) ^ (-((j' + 1 : ℕ) : ℝ)) := by dsimp only [K]; ring

private lemma card_symmDiff_max_eq_le {k : ℕ} (I : Fin k) :
    ((Finset.univ : Finset (Finset (Fin k) × Finset (Fin k))).filter fun p ↦
      ∃ h : (symmDiff p.1 p.2).Nonempty, (symmDiff p.1 p.2).max' h = I).card ≤ 2 ^ (k + I.1) := by
  classical
  let α := Finset {i : Fin k // i < I} × Finset {i : Fin k // i < I} × Bool ×
    Finset {i : Fin k // I < i}
  let φ : Finset (Fin k) × Finset (Fin k) → α := fun p ↦
    (Finset.univ.filter fun i ↦ i.1 ∈ p.1,
     Finset.univ.filter fun i ↦ i.1 ∈ p.2,
     decide (I ∈ p.1),
     Finset.univ.filter fun i ↦ i.1 ∈ p.1)
  have hinj : Set.InjOn φ ↑((Finset.univ : Finset (Finset (Fin k) × Finset (Fin k))).filter fun p ↦
      ∃ h : (symmDiff p.1 p.2).Nonempty, (symmDiff p.1 p.2).max' h = I) := by
    intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    obtain ⟨hpne, hpmax⟩ := hp
    obtain ⟨hqne, hqmax⟩ := hq
    have h1 : ∀ i : Fin k, i < I → (i ∈ p.1 ↔ i ∈ q.1) ∧ (i ∈ p.2 ↔ i ∈ q.2) := by
      intro i hi
      have heq1 := congrArg (fun x : α ↦ (⟨i, hi⟩ : {j : Fin k // j < I}) ∈ x.1) hpq
      have heq2 := congrArg (fun x : α ↦ (⟨i, hi⟩ : {j : Fin k // j < I}) ∈ x.2.1) hpq
      simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and] at heq1 heq2
      exact ⟨eq_iff_iff.mp heq1, eq_iff_iff.mp heq2⟩
    have hI1 : I ∈ p.1 ↔ I ∈ q.1 := by
      have := congrArg (fun x : α ↦ x.2.2.1) hpq
      simpa only [φ, decide_eq_decide] using this
    have hIp : I ∈ symmDiff p.1 p.2 := hpmax ▸ Finset.max'_mem _ hpne
    have hIq : I ∈ symmDiff q.1 q.2 := hqmax ▸ Finset.max'_mem _ hqne
    have hI2 : I ∈ p.2 ↔ I ∈ q.2 := by
      rw [Finset.mem_symmDiff] at hIp hIq; tauto
    have hgt : ∀ i : Fin k, I < i → (i ∈ p.1 ↔ i ∈ q.1) ∧ (i ∈ p.2 ↔ i ∈ q.2) := by
      intro i hi
      have heq := congrArg (fun x : α ↦ (⟨i, hi⟩ : {j : Fin k // I < j}) ∈ x.2.2.2) hpq
      simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and] at heq
      have hnotp : i ∉ symmDiff p.1 p.2 := fun hm ↦
        not_le.mpr hi (hpmax ▸ Finset.le_max' _ i hm)
      have hnotq : i ∉ symmDiff q.1 q.2 := fun hm ↦
        not_le.mpr hi (hqmax ▸ Finset.le_max' _ i hm)
      rw [Finset.mem_symmDiff] at hnotp hnotq
      have h1' : i ∈ p.1 ↔ i ∈ q.1 := eq_iff_iff.mp heq
      exact ⟨h1', by tauto⟩
    ext i <;> rcases lt_trichotomy i I with h | rfl | h
    · exact (h1 i h).1
    · exact hI1
    · exact (hgt i h).1
    · exact (h1 i h).2
    · exact hI2
    · exact (hgt i h).2
  have hcard_lt : Fintype.card {i : Fin k // i < I} = I.1 := by
    rw [Fintype.card_subtype]
    have heq : (Finset.univ.filter fun i : Fin k ↦ i < I) =
        (Finset.range I.1).attach.image fun x ↦ ⟨x.1, (Finset.mem_range.mp x.2).trans I.2⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.lt_def]
      exact ⟨fun h ↦ ⟨i.1, h, Fin.ext rfl⟩, by rintro ⟨n, hn, rfl⟩; exact hn⟩
    rw [heq, Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  have hcard_gt : Fintype.card {i : Fin k // I < i} = k - 1 - I.1 := by
    rw [Fintype.card_subtype]
    have hdisj1 : Disjoint (Finset.univ.filter fun i : Fin k ↦ i < I) {I} := by simp
    have hdisj2 : Disjoint ((Finset.univ.filter fun i : Fin k ↦ i < I) ∪ {I})
        (Finset.univ.filter fun i : Fin k ↦ I < i) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hi1 hi2
      rcases hi1 with h | rfl
      · exact lt_asymm h hi2
      · exact lt_irrefl _ hi2
    have hunion : ((Finset.univ.filter fun i : Fin k ↦ i < I) ∪ {I}) ∪
        (Finset.univ.filter fun i : Fin k ↦ I < i) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      rcases lt_trichotomy i I with h | rfl | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr h
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_singleton, Finset.card_fin] at htot
    rw [Fintype.card_subtype] at hcard_lt
    omega
  calc ((Finset.univ : Finset (Finset (Fin k) × Finset (Fin k))).filter fun p ↦
          ∃ h : (symmDiff p.1 p.2).Nonempty, (symmDiff p.1 p.2).max' h = I).card
      = (((Finset.univ : Finset (Finset (Fin k) × Finset (Fin k))).filter fun p ↦
          ∃ h : (symmDiff p.1 p.2).Nonempty, (symmDiff p.1 p.2).max' h = I).image φ).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card α := Finset.card_le_univ _
    _ = 2 ^ (k + I.1) := by
        simp only [α, Fintype.card_prod, Fintype.card_finset, Fintype.card_bool, hcard_lt, hcard_gt]
        rw [← pow_succ', ← pow_add, ← pow_add]
        congr 1; have := I.2; omega

/-- Unconditional upper bound for `∑_{a ∈ 𝒜(b)} W(a) / a` for any `2 ≤ M ≤ h` and any count vector
`b` vanishing below `M`. -/
theorem blockSquarefree_closeDivisorPairs_upper {c κ : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1 / 10) (hκ : 2 ≤ κ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {Q : Set ℕ} {δ : ℝ}, HasPrimeDensity Q δ κ → c ≤ δ →
      ∀ (M h : ℕ) (b : ℕ → ℕ), 2 ≤ M → M ≤ h → (∀ j < M, b j = 0) →
        let k := ∑ j ∈ Finset.Icc M h, b j
        ∑ a ∈ blockSquarefreeSet Q δ c h b, ((closeDivisorPairs a : ℝ) / (a : ℝ)) ≤
          C₂ * ((2 * δ * Real.log 2) ^ k / ∏ j ∈ Finset.Icc M h, ((b j).factorial : ℝ)) *
            (1 + ∑ j ∈ Finset.Icc M h,
              (2 : ℝ) ^ (-(j : ℝ) + ((∑ i ∈ Finset.Icc M j, b i : ℕ) : ℝ))) := by
  obtain ⟨K, hK_pos, hK⟩ := sum_inv_primeBlock_Icc_four_mul_le hc hc1 hκ
  refine ⟨max 1 K, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun {Q δ} hQ hcδ M h b hM2 hMh hb0 ↦ ?_⟩
  classical
  have hδ : 0 < δ := hQ.2.1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set k := ∑ j ∈ Finset.Icc M h, b j
  let kPref : ℕ → ℕ := fun j ↦ ∑ i ∈ Finset.Icc M j, b i
  have hkPref_h : kPref h = k := rfl
  let E : Fin k → ℕ := fun i ↦
    ((Finset.Icc M h).filter fun j ↦ i.1 < kPref j).min'
      ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hMh, le_rfl⟩, i.2⟩⟩
  have hE_mem : ∀ i : Fin k, E i ∈ Finset.Icc M h ∧ i.1 < kPref (E i) := fun i ↦
    Finset.mem_filter.mp (Finset.min'_mem _ _)
  have hE_eq_iff : ∀ (i : Fin k) (j : ℕ), j ∈ Finset.Icc M h →
      (E i = j ↔ kPref (j - 1) ≤ i.1 ∧ i.1 < kPref j) := by
    intro i j hj
    constructor
    · rintro rfl
      refine ⟨?_, (hE_mem i).2⟩
      by_cases hM : E i = M
      · rw [hM]; dsimp only [kPref]
        have : Finset.Icc M (M - 1) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [this, Finset.sum_empty]; exact Nat.zero_le _
      · by_contra hlt; push Not at hlt
        have hpred : E i - 1 ∈ (Finset.Icc M h).filter fun t ↦ i.1 < kPref t :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
            by have := (Finset.mem_Icc.mp hj).2; omega⟩, hlt⟩
        have hle : E i ≤ E i - 1 := Finset.min'_le _ (E i - 1) hpred
        have := (Finset.mem_Icc.mp hj).1; omega
    · rintro ⟨hlo, hhi⟩
      have hj_in : j ∈ (Finset.Icc M h).filter fun t ↦ i.1 < kPref t :=
        Finset.mem_filter.mpr ⟨hj, hhi⟩
      have hle : E i ≤ j := Finset.min'_le _ j hj_in
      by_contra hne
      have hlt : E i ≤ j - 1 := by omega
      have hmono : kPref (E i) ≤ kPref (j - 1) :=
        Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hlt)
      have := (hE_mem i).2; omega
  have hE_card : ∀ j ∈ Finset.Icc M h, (Finset.univ.filter fun i : Fin k ↦ E i = j).card = b j := by
    intro j hj
    have hbij : (Finset.univ.filter fun i : Fin k ↦ E i = j) =
        (Finset.Ico (kPref (j - 1)) (kPref j)).attach.image fun x ↦
          ⟨x.1, lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2
            (Finset.sum_le_sum_of_subset
              (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hj).2))⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_Ico, hE_eq_iff i j hj]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i.1, ⟨h1, h2⟩, Fin.ext rfl⟩, by rintro ⟨n, hn, rfl⟩; exact hn⟩
    rw [hbij, Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Nat.card_Ico]
    have hsplit : kPref j = kPref (j - 1) + b j := by
      dsimp only [kPref]
      have h1 : Finset.Icc M j = insert j (Finset.Icc M (j - 1)) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]
        have := (Finset.mem_Icc.mp hj).1; omega
      have hnotmem : j ∉ Finset.Icc M (j - 1) := by
        simp only [Finset.mem_Icc]
        have := (Finset.mem_Icc.mp hj).1; omega
      rw [h1, Finset.sum_insert hnotmem, add_comm]
    omega
  let TupleSet : Finset (Fin k → ℕ) :=
    Fintype.piFinset fun i : Fin k ↦ primeBlockFinset Q δ c (E i)
  let Fib : ℕ → Finset (Fin k → ℕ) := fun a ↦
    TupleSet.filter fun p ↦ Function.Injective p ∧ ∏ i : Fin k, p i = a
  set Pfac : ℕ := ∏ j ∈ Finset.Icc M h, (b j).factorial
  have hPfac_pos : (0 : ℝ) < (Pfac : ℝ) := by
    exact_mod_cast Finset.prod_pos fun j _ ↦ Nat.factorial_pos (b j)
  have hFib_card : ∀ a ∈ blockSquarefreeSet Q δ c h b, (Fib a).card = Pfac := by
    intro a ha
    obtain ⟨_, hsq, hcov, hcard⟩ := (mem_blockSquarefreeSet_iff hQ.1).mp ha
    let eType := ∀ j : Finset.Icc M h,
      ({i : Fin k // E i = j.1} ≃
        {q : ℕ // q ∈ a.primeFactors ∩ primeBlockFinset Q δ c j.1})
    have hcard_e : Fintype.card eType = Pfac := by
      rw [Fintype.card_pi, Finset.prod_coe_sort (Finset.Icc M h)
        (fun j ↦ Fintype.card ({i : Fin k // E i = j} ≃
          {q : ℕ // q ∈ a.primeFactors ∩ primeBlockFinset Q δ c j}))]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hc1 : Fintype.card {i : Fin k // E i = j} = b j := by
        rw [Fintype.card_subtype]; exact hE_card j hj
      have hc2 : Fintype.card {q : ℕ // q ∈ a.primeFactors ∩ primeBlockFinset Q δ c j} = b j := by
        rw [Fintype.card_coe]
        exact hcard j (Finset.Icc_subset_Icc_left (by omega) hj)
      have heq : Fintype.card ({i : Fin k // E i = j} ≃
          {q : ℕ // q ∈ a.primeFactors ∩ primeBlockFinset Q δ c j}) =
          Fintype.card (Equiv.Perm (Fin (b j))) :=
        Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq hc1)
          (Fintype.equivFinOfCardEq hc2))
      rw [heq, Fintype.card_perm, Fintype.card_fin]
    rw [← hcard_e]
    let toFun : eType → (Fin k → ℕ) := fun e i ↦ (e ⟨E i, (hE_mem i).1⟩ ⟨i, rfl⟩).1
    have hFib_eq : Fib a = Finset.univ.image toFun := by
      ext p; simp only [Fib, TupleSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hpT, hpinj, hprod⟩
        have hpf_p : a.primeFactors = Finset.univ.image p := by
          rw [← hprod, ← Finset.prod_image (f := fun q : ℕ ↦ q) (fun i _ j _ heq ↦ hpinj heq)]
          refine primeFactors_prod_primes fun q hq ↦ ?_
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
          have hiM : 1 ≤ E i := by have := (Finset.mem_Icc.mp (hE_mem i).1).1; omega
          obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : E i ≠ 0)
          have hmem := mem_primeBlockFinset_iff.mp (hpT i)
          rw [hj', mem_primeBlock_succ_iff] at hmem; exact hQ.1 _ hmem.1
        have hmap : ∀ j : Finset.Icc M h, ∀ i : {i : Fin k // E i = j.1},
            p i.1 ∈ a.primeFactors ∩ primeBlockFinset Q δ c j.1 := fun j i ↦
          Finset.mem_inter.mpr ⟨hpf_p ▸ Finset.mem_image_of_mem p (Finset.mem_univ _),
            by have := hpT i.1; rwa [i.2] at this⟩
        let f : ∀ j : Finset.Icc M h,
            {i : Fin k // E i = j.1} →
              {q : ℕ // q ∈ a.primeFactors ∩ primeBlockFinset Q δ c j.1} :=
          fun j i ↦ ⟨p i.1, hmap j i⟩
        have hf_bij : ∀ j : Finset.Icc M h, Function.Bijective (f j) := fun j ↦ by
          have hinj_j : Function.Injective (f j) := fun x y heq ↦
            Subtype.ext (hpinj (congrArg Subtype.val heq))
          refine (Fintype.bijective_iff_injective_and_card (f j)).mpr ⟨hinj_j, ?_⟩
          rw [Fintype.card_subtype, Fintype.card_coe, hE_card j.1 j.2,
            hcard j.1 (Finset.Icc_subset_Icc_left (by omega) j.2)]
        refine ⟨fun j ↦ Equiv.ofBijective (f j) (hf_bij j), ?_⟩
        funext i; rfl
      · rintro ⟨e, rfl⟩
        have hpT : ∀ i : Fin k, toFun e i ∈ primeBlockFinset Q δ c (E i) := fun i ↦
          (Finset.mem_inter.mp (e ⟨E i, (hE_mem i).1⟩ ⟨i, rfl⟩).2).2
        have hpinj : Function.Injective (toFun e) := fun i₁ i₂ heq ↦ by
          by_cases hEeq : E i₁ = E i₂
          · have hsub : (⟨E i₁, (hE_mem i₁).1⟩ : Finset.Icc M h) = ⟨E i₂, (hE_mem i₂).1⟩ :=
              Subtype.ext hEeq
            have hcongr : (e ⟨E i₁, (hE_mem i₁).1⟩ ⟨i₁, rfl⟩).1 =
                (e ⟨E i₂, (hE_mem i₂).1⟩ ⟨i₁, hEeq⟩).1 := by
              have haux : ∀ (j₁ j₂ : Finset.Icc M h) (x₁ : {i : Fin k // E i = j₁.1})
                  (x₂ : {i : Fin k // E i = j₂.1}), j₁ = j₂ → x₁.1 = x₂.1 →
                  (e j₁ x₁).1 = (e j₂ x₂).1 := by
                rintro _ _ ⟨_, _⟩ ⟨_, _⟩ rfl rfl; rfl
              exact haux _ _ _ _ hsub rfl
            have h1 : e ⟨E i₂, (hE_mem i₂).1⟩ ⟨i₁, hEeq⟩ =
                e ⟨E i₂, (hE_mem i₂).1⟩ ⟨i₂, rfl⟩ := Subtype.ext (hcongr.symm.trans heq)
            exact congrArg Subtype.val ((e ⟨E i₂, (hE_mem i₂).1⟩).injective h1)
          · exact absurd (hpT i₂) (Finset.disjoint_left.mp
              (pairwise_disjoint_primeBlockFinset Q δ c hEeq) (heq ▸ hpT i₁))
        refine ⟨hpT, hpinj, ?_⟩
        have himg : Finset.univ.image (toFun e) = a.primeFactors := by
          ext q; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩
            exact (Finset.mem_inter.mp (e ⟨E i, (hE_mem i).1⟩ ⟨i, rfl⟩).2).1
          · intro hq
            obtain ⟨j, hj, hqj⟩ := hcov q hq
            have hjM : M ≤ j := by
              by_contra hlt; push Not at hlt
              have h0 := hcard j hj
              rw [hb0 j hlt, Finset.card_eq_zero] at h0
              have : q ∈ a.primeFactors ∩ primeBlockFinset Q δ c j :=
                Finset.mem_inter.mpr ⟨hq, mem_primeBlockFinset_iff.mpr hqj⟩
              rw [h0] at this; exact Finset.notMem_empty q this
            have hjMh : j ∈ Finset.Icc M h := Finset.mem_Icc.mpr ⟨hjM, (Finset.mem_Icc.mp hj).2⟩
            set i := (e ⟨j, hjMh⟩).symm
              ⟨q, Finset.mem_inter.mpr ⟨hq, mem_primeBlockFinset_iff.mpr hqj⟩⟩
            refine ⟨i.1, ?_⟩
            dsimp only [toFun]
            have hsub : (⟨E i.1, (hE_mem i.1).1⟩ : Finset.Icc M h) = ⟨j, hjMh⟩ := Subtype.ext i.2
            have heq : (e ⟨E i.1, (hE_mem i.1).1⟩ ⟨i.1, rfl⟩).1 = (e ⟨j, hjMh⟩ i).1 := by
              have haux : ∀ (j₁ j₂ : Finset.Icc M h) (x₁ : {i : Fin k // E i = j₁.1})
                  (x₂ : {i : Fin k // E i = j₂.1}), j₁ = j₂ → x₁.1 = x₂.1 →
                  (e j₁ x₁).1 = (e j₂ x₂).1 := by
                rintro _ _ ⟨_, _⟩ ⟨_, _⟩ rfl rfl; rfl
              exact haux _ _ _ _ hsub rfl
            rw [heq]; simp [i]
        rw [← Finset.prod_image (f := fun q : ℕ ↦ q) (fun i _ j _ heq ↦ hpinj heq), himg,
          Nat.prod_primeFactors_of_squarefree hsq]
    have htoFun_inj : Function.Injective toFun := fun e₁ e₂ heq ↦ by
      funext j
      refine Equiv.ext fun i ↦ Subtype.ext ?_
      have hi := congrFun heq i.1
      dsimp only [toFun] at hi
      have hsub : (⟨E i.1, (hE_mem i.1).1⟩ : Finset.Icc M h) = j := Subtype.ext i.2
      have haux : ∀ (e : eType) (j₁ j₂ : Finset.Icc M h) (x₁ : {i : Fin k // E i = j₁.1})
          (x₂ : {i : Fin k // E i = j₂.1}), j₁ = j₂ → x₁.1 = x₂.1 →
          (e j₁ x₁).1 = (e j₂ x₂).1 := by
        rintro _ _ _ ⟨_, _⟩ ⟨_, _⟩ rfl rfl; rfl
      rw [← haux e₁ _ j ⟨i.1, rfl⟩ i hsub rfl, ← haux e₂ _ j ⟨i.1, rfl⟩ i hsub rfl]
      exact hi
    rw [hFib_eq, Finset.card_image_of_injective _ htoFun_inj, Finset.card_univ]
  let closeCond : (Fin k → ℕ) → Finset (Fin k) → Finset (Fin k) → Prop := fun p Y Z ↦
    |∑ i ∈ Y, Real.log (p i : ℝ) - ∑ i ∈ Z, Real.log (p i : ℝ)| ≤ Real.log 2
  have hW_eq : ∀ a ∈ blockSquarefreeSet Q δ c h b, ∀ p ∈ Fib a,
      (closeDivisorPairs a : ℝ) = ∑ Y : Finset (Fin k), ∑ Z : Finset (Fin k),
        if closeCond p Y Z then (1 : ℝ) else 0 := by
    intro a _ p hp
    simp only [Fib, TupleSet, Finset.mem_filter, Fintype.mem_piFinset] at hp
    obtain ⟨hpT, hpinj, hprod⟩ := hp
    have hp_prime : ∀ i : Fin k, (p i).Prime := fun i ↦ by
      have hiM : 1 ≤ E i := by have := (Finset.mem_Icc.mp (hE_mem i).1).1; omega
      obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : E i ≠ 0)
      have hmem := mem_primeBlockFinset_iff.mp (hpT i)
      rw [hj', mem_primeBlock_succ_iff] at hmem; exact hQ.1 _ hmem.1
    have hdiv_bij : ∀ d : ℕ, d ∈ a.divisors ↔ ∃ Y : Finset (Fin k), ∏ i ∈ Y, p i = d := by
      intro d
      constructor
      · intro hd
        have ha0 : a ≠ 0 := by
          rw [← hprod]; exact (Finset.prod_pos fun i _ ↦ (hp_prime i).pos).ne'
        have hd_dvd : d ∣ a := Nat.dvd_of_mem_divisors hd
        have hsq_a : Squarefree a := by
          rw [← hprod, ← Finset.prod_image (f := fun q : ℕ ↦ q) (fun i _ j _ heq ↦ hpinj heq)]
          exact squarefree_prod_primes fun q hq ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq; exact hp_prime i
        have hsq_d : Squarefree d := hsq_a.squarefree_of_dvd hd_dvd
        have hpf_sub : d.primeFactors ⊆ Finset.univ.image p := by
          have h1 := Nat.primeFactors_mono hd_dvd ha0
          rw [← hprod, ← Finset.prod_image (f := fun q : ℕ ↦ q) (fun i _ j _ heq ↦ hpinj heq),
            primeFactors_prod_primes (fun q hq ↦ by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq; exact hp_prime i)] at h1
          exact h1
        refine ⟨Finset.univ.filter fun i ↦ p i ∈ d.primeFactors, ?_⟩
        rw [← Finset.prod_image (f := fun q : ℕ ↦ q) (fun i _ j _ heq ↦ hpinj heq)]
        have himg :
            (Finset.univ.filter fun i ↦ p i ∈ d.primeFactors).image p = d.primeFactors := by
          ext q; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hq ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hpf_sub hq); exact ⟨i, hq, rfl⟩⟩
        rw [himg, Nat.prod_primeFactors_of_squarefree hsq_d]
      · rintro ⟨Y, rfl⟩
        have ha0 : a ≠ 0 := by
          rw [← hprod]; exact (Finset.prod_pos fun i _ ↦ (hp_prime i).pos).ne'
        exact Nat.mem_divisors.mpr ⟨hprod ▸ Finset.prod_dvd_prod_of_subset Y Finset.univ p
          (Finset.subset_univ Y), ha0⟩
    have hprod_inj : Function.Injective (fun Y : Finset (Fin k) ↦ ∏ i ∈ Y, p i) :=
      fun Y₁ Y₂ heq ↦ by
        dsimp only at heq
        have h1 : (∏ i ∈ Y₁, p i).primeFactors = Y₁.image p := by
          rw [← Finset.prod_image (f := fun q : ℕ ↦ q) (fun i _ j _ h ↦ hpinj h)]
          exact primeFactors_prod_primes fun q hq ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq; exact hp_prime i
        have h2 : (∏ i ∈ Y₂, p i).primeFactors = Y₂.image p := by
          rw [← Finset.prod_image (f := fun q : ℕ ↦ q) (fun i _ j _ h ↦ hpinj h)]
          exact primeFactors_prod_primes fun q hq ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq; exact hp_prime i
        have himg : Y₁.image p = Y₂.image p := by rw [← h1, ← h2, heq]
        ext i; exact ⟨fun hi ↦ by
          obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_image_of_mem p hi)
          rwa [hpinj hij] at hj, fun hi ↦ by
          obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_image_of_mem p hi)
          rwa [hpinj hij] at hj⟩
    have hlog_eq : ∀ Y Z : Finset (Fin k),
        Real.log (((∏ i ∈ Y, p i : ℕ) : ℝ) / ((∏ i ∈ Z, p i : ℕ) : ℝ)) =
          ∑ i ∈ Y, Real.log (p i : ℝ) - ∑ i ∈ Z, Real.log (p i : ℝ) := fun Y Z ↦ by
      have hY : (0 : ℝ) < ((∏ i ∈ Y, p i : ℕ) : ℝ) := by
        exact_mod_cast Finset.prod_pos fun i _ ↦ (hp_prime i).pos
      have hZ : (0 : ℝ) < ((∏ i ∈ Z, p i : ℕ) : ℝ) := by
        exact_mod_cast Finset.prod_pos fun i _ ↦ (hp_prime i).pos
      rw [Real.log_div hY.ne' hZ.ne', Nat.cast_prod, Nat.cast_prod,
        Real.log_prod (fun i _ ↦ by exact_mod_cast (hp_prime i).ne_zero),
        Real.log_prod (fun i _ ↦ by exact_mod_cast (hp_prime i).ne_zero)]
    have hcard_W : closeDivisorPairs a =
        ((Finset.univ : Finset (Finset (Fin k) × Finset (Fin k))).filter
          fun q ↦ closeCond p q.1 q.2).card := by
      rw [closeDivisorPairs_def, ← Set.ncard_coe_finset]
      have hset : ({x : ℕ × ℕ | x.1 ∈ a.divisors ∧ x.2 ∈ a.divisors ∧
          |Real.log ((x.1 : ℝ) / (x.2 : ℝ))| ≤ Real.log 2} : Set (ℕ × ℕ)) =
          (fun q : Finset (Fin k) × Finset (Fin k) ↦ (∏ i ∈ q.1, p i, ∏ i ∈ q.2, p i)) ''
            ↑((Finset.univ : Finset (Finset (Fin k) × Finset (Fin k))).filter
              fun q ↦ closeCond p q.1 q.2) := by
        ext ⟨d₁, d₂⟩
        simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and, Prod.exists, Prod.mk.injEq, hdiv_bij]
        constructor
        · rintro ⟨⟨Y, rfl⟩, ⟨Z, rfl⟩, hle⟩
          exact ⟨Y, Z, by simpa only [closeCond, hlog_eq] using hle, rfl, rfl⟩
        · rintro ⟨Y, Z, hle, rfl, rfl⟩
          exact ⟨⟨Y, rfl⟩, ⟨Z, rfl⟩, by simpa only [closeCond, hlog_eq] using hle⟩
      rw [hset, Set.ncard_image_of_injective _ (fun q₁ q₂ h ↦ by
        simp only [Prod.mk.injEq] at h; exact Prod.ext (hprod_inj h.1) (hprod_inj h.2))]
    rw [hcard_W, ← Finset.sum_product']
    simp
  have hmain : (Pfac : ℝ) *
      ∑ a ∈ blockSquarefreeSet Q δ c h b, ((closeDivisorPairs a : ℝ) / (a : ℝ)) ≤
      ∑ Y : Finset (Fin k), ∑ Z : Finset (Fin k),
        ∑ p ∈ TupleSet.filter (fun p ↦ closeCond p Y Z), ∏ i : Fin k, (1 : ℝ) / (p i : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (↑(blockSquarefreeSet Q δ c h b) : Set ℕ) Fib := by
      intro a₁ _ a₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    have hsub : (blockSquarefreeSet Q δ c h b).biUnion Fib ⊆ TupleSet :=
      Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _
    calc (Pfac : ℝ) * ∑ a ∈ blockSquarefreeSet Q δ c h b, ((closeDivisorPairs a : ℝ) / (a : ℝ))
        = ∑ a ∈ blockSquarefreeSet Q δ c h b,
            ∑ p ∈ Fib a, ((closeDivisorPairs a : ℝ) / ((∏ i : Fin k, p i : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hcongr : ∑ p ∈ Fib a, ((closeDivisorPairs a : ℝ) / ((∏ i : Fin k, p i : ℕ) : ℝ)) =
              ∑ _p ∈ Fib a, ((closeDivisorPairs a : ℝ) / (a : ℝ)) :=
            Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2.2]
          rw [hcongr, Finset.sum_const, hFib_card a ha, nsmul_eq_mul]
      _ = ∑ a ∈ blockSquarefreeSet Q δ c h b,
            ∑ p ∈ Fib a, ∑ Y : Finset (Fin k), ∑ Z : Finset (Fin k),
              if closeCond p Y Z then ∏ i : Fin k, (1 : ℝ) / (p i : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun p hp ↦ ?_
          rw [hW_eq a ha p hp, Finset.sum_div]
          refine Finset.sum_congr rfl fun Y _ ↦ by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun Z _ ↦ ?_
            split_ifs
            · simp only [Nat.cast_prod, one_div, Finset.prod_inv_distrib]
            · simp
      _ = ∑ p ∈ (blockSquarefreeSet Q δ c h b).biUnion Fib,
            ∑ Y : Finset (Fin k), ∑ Z : Finset (Fin k),
              if closeCond p Y Z then ∏ i : Fin k, (1 : ℝ) / (p i : ℝ) else 0 :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ p ∈ TupleSet, ∑ Y : Finset (Fin k), ∑ Z : Finset (Fin k),
            if closeCond p Y Z then ∏ i : Fin k, (1 : ℝ) / (p i : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun Y _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun Z _ ↦ by rw [Finset.sum_filter]
  have hblk_le : ∀ i : Fin k, ∑ q ∈ primeBlockFinset Q δ c (E i), (1 : ℝ) / (q : ℝ) ≤
      δ * Real.log 2 := fun i ↦ by
    have hiM : 1 ≤ E i := by have := (Finset.mem_Icc.mp (hE_mem i).1).1; omega
    obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : E i ≠ 0)
    rw [hj']; exact primeRecipSumIn_block_le hQ hc hc1 hcδ j'
  have hdiag : ∀ Y : Finset (Fin k),
      ∑ p ∈ TupleSet.filter (fun p ↦ closeCond p Y Y), ∏ i : Fin k, (1 : ℝ) / (p i : ℝ) ≤
        (δ * Real.log 2) ^ k := fun Y ↦ by
    calc ∑ p ∈ TupleSet.filter (fun p ↦ closeCond p Y Y), ∏ i : Fin k, (1 : ℝ) / (p i : ℝ)
        ≤ ∑ p ∈ TupleSet, ∏ i : Fin k, (1 : ℝ) / (p i : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = ∏ i : Fin k, ∑ q ∈ primeBlockFinset Q δ c (E i), (1 : ℝ) / (q : ℝ) := by
          dsimp only [TupleSet]
          exact (Finset.prod_univ_sum (t := fun i : Fin k ↦ primeBlockFinset Q δ c (E i))
            (f := fun _ q ↦ (1 : ℝ) / (q : ℝ))).symm
      _ ≤ ∏ _i : Fin k, (δ * Real.log 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
            fun i _ ↦ hblk_le i
      _ = (δ * Real.log 2) ^ k := by simp
  have hoff : ∀ (Y Z : Finset (Fin k)) (I : Fin k), I ∈ symmDiff Y Z →
      ∑ p ∈ TupleSet.filter (fun p ↦ closeCond p Y Z), ∏ i : Fin k, (1 : ℝ) / (p i : ℝ) ≤
        K * (δ * Real.log 2) ^ k * (2 : ℝ) ^ (-(E I : ℝ)) := by
    intro Y Z I hI
    let e := Equiv.piSplitAt I (fun _ : Fin k ↦ ℕ)
    let RestSet : Finset ({i : Fin k // i ≠ I} → ℕ) :=
      Fintype.piFinset fun i : {i : Fin k // i ≠ I} ↦ primeBlockFinset Q δ c (E i.1)
    have hsplit : ∑ p ∈ TupleSet.filter (fun p ↦ closeCond p Y Z),
          ∏ i : Fin k, (1 : ℝ) / (p i : ℝ) =
        ∑ r ∈ RestSet, (∏ i : {i : Fin k // i ≠ I}, (1 : ℝ) / (r i : ℝ)) *
          ∑ q ∈ (primeBlockFinset Q δ c (E I)).filter (fun q ↦ closeCond (e.symm (q, r)) Y Z),
            (1 : ℝ) / (q : ℝ) := by
      have h1 : ∑ r ∈ RestSet, (∏ i : {i : Fin k // i ≠ I}, (1 : ℝ) / (r i : ℝ)) *
          ∑ q ∈ (primeBlockFinset Q δ c (E I)).filter (fun q ↦ closeCond (e.symm (q, r)) Y Z),
            (1 : ℝ) / (q : ℝ) =
          ∑ x ∈ RestSet.sigma (fun r ↦ (primeBlockFinset Q δ c (E I)).filter
            (fun q ↦ closeCond (e.symm (q, r)) Y Z)),
            (∏ i : {i : Fin k // i ≠ I}, (1 : ℝ) / (x.1 i : ℝ)) * ((1 : ℝ) / (x.2 : ℝ)) := by
        rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
      rw [h1]
      refine Finset.sum_nbij' (fun p ↦ ⟨(e p).2, (e p).1⟩) (fun x ↦ e.symm (x.2, x.1))
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [TupleSet, RestSet, Finset.mem_filter, Fintype.mem_piFinset,
          Finset.mem_sigma] at hp ⊢
        refine ⟨fun i ↦ hp.1 i.1, hp.1 I, ?_⟩
        simpa [Equiv.symm_apply_apply] using hp.2
      · intro x hx
        simp only [TupleSet, RestSet, Finset.mem_filter, Fintype.mem_piFinset,
          Finset.mem_sigma] at hx ⊢
        refine ⟨fun i ↦ ?_, hx.2.2⟩
        by_cases hi : i = I
        · subst hi; simpa [e] using hx.2.1
        · simpa [e, hi] using hx.1 ⟨i, hi⟩
      · intro p _; exact e.symm_apply_apply p
      · intro x _; apply Sigma.ext <;> simp [e]
      · intro p _
        rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin k ↦ (1 : ℝ) / (p i : ℝ))
          (Finset.mem_univ I), mul_comm]
        congr 1
        exact Finset.prod_subtype (Finset.univ.erase I) (p := fun x : Fin k ↦ x ≠ I)
          (by simp) (fun i ↦ (1 : ℝ) / (p i : ℝ))
    rw [hsplit]
    have hinner : ∀ r ∈ RestSet,
        ∑ q ∈ (primeBlockFinset Q δ c (E I)).filter (fun q ↦ closeCond (e.symm (q, r)) Y Z),
          (1 : ℝ) / (q : ℝ) ≤ K * (δ * Real.log 2) * (2 : ℝ) ^ (-(E I : ℝ)) := by
      intro r _
      rw [Finset.mem_symmDiff] at hI
      let Sval : ℝ :=
        if I ∈ Y then (∑ i ∈ Z, Real.log (e.symm (1, r) i : ℝ)) -
            (∑ i ∈ Y.erase I, Real.log (e.symm (1, r) i : ℝ))
        else (∑ i ∈ Y, Real.log (e.symm (1, r) i : ℝ)) -
            (∑ i ∈ Z.erase I, Real.log (e.symm (1, r) i : ℝ))
      set U : ℝ := Real.exp (Sval - Real.log 2)
      have hsub : (primeBlockFinset Q δ c (E I)).filter (fun q ↦ closeCond (e.symm (q, r)) Y Z) ⊆
          (primeBlockFinset Q δ c (E I)).filter (fun q : ℕ ↦ U ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 * U) := by
        intro q hq
        simp only [Finset.mem_filter] at hq ⊢
        refine ⟨hq.1, ?_⟩
        have hq_pos : (0 : ℝ) < (q : ℝ) := by
          have hiM : 1 ≤ E I := by have := (Finset.mem_Icc.mp (hE_mem I).1).1; omega
          obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : E I ≠ 0)
          have hmem := mem_primeBlockFinset_iff.mp hq.1
          rw [hj', mem_primeBlock_succ_iff] at hmem
          exact_mod_cast (hQ.1 q hmem.1).pos
        have hlog_sub : |Real.log (q : ℝ) - Sval| ≤ Real.log 2 := by
          have hcc := hq.2
          dsimp only [closeCond] at hcc
          rcases hI with ⟨hIY, hIZ⟩ | ⟨hIZ, hIY⟩
          · have hS : Sval = (∑ i ∈ Z, Real.log (e.symm (q, r) i : ℝ)) -
                (∑ i ∈ Y.erase I, Real.log (e.symm (q, r) i : ℝ)) := by
              dsimp only [Sval]
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hIY h)]
              congr 1
              · exact Finset.sum_congr rfl fun i hi ↦ by
                  have hne : i ≠ I := fun h ↦ hIZ (h ▸ hi); simp [e, hne]
              · exact Finset.sum_congr rfl fun i hi ↦ by
                  have hne : i ≠ I := (Finset.mem_erase.mp hi).1; simp [e, hne]
            rw [← Finset.add_sum_erase Y _ hIY] at hcc
            have heq : e.symm (q, r) I = q := by simp [e]
            rw [heq] at hcc; rw [hS]
            simpa only [show Real.log (q : ℝ) +
                (∑ i ∈ Y.erase I, Real.log (e.symm (q, r) i : ℝ)) -
              ∑ i ∈ Z, Real.log (e.symm (q, r) i : ℝ) =
              Real.log (q : ℝ) - ((∑ i ∈ Z, Real.log (e.symm (q, r) i : ℝ)) -
                ∑ i ∈ Y.erase I, Real.log (e.symm (q, r) i : ℝ)) by ring] using hcc
          · have hS : Sval = (∑ i ∈ Y, Real.log (e.symm (q, r) i : ℝ)) -
                (∑ i ∈ Z.erase I, Real.log (e.symm (q, r) i : ℝ)) := by
              dsimp only [Sval]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hIY)]
              congr 1
              · exact Finset.sum_congr rfl fun i hi ↦ by
                  have hne : i ≠ I := fun h ↦ hIY (h ▸ hi); simp [e, hne]
              · exact Finset.sum_congr rfl fun i hi ↦ by
                  have hne : i ≠ I := (Finset.mem_erase.mp hi).1; simp [e, hne]
            rw [← Finset.add_sum_erase Z _ hIZ] at hcc
            have heq : e.symm (q, r) I = q := by simp [e]
            rw [heq] at hcc; rw [hS, abs_sub_comm]
            simpa only [show (∑ i ∈ Y, Real.log (e.symm (q, r) i : ℝ)) -
              (Real.log (q : ℝ) + ∑ i ∈ Z.erase I, Real.log (e.symm (q, r) i : ℝ)) =
              ((∑ i ∈ Y, Real.log (e.symm (q, r) i : ℝ)) -
                ∑ i ∈ Z.erase I, Real.log (e.symm (q, r) i : ℝ)) -
                  Real.log (q : ℝ) by ring] using hcc
        have hlo := (abs_le.mp hlog_sub).1
        have hhi := (abs_le.mp hlog_sub).2
        constructor
        · rw [← Real.exp_log hq_pos]; exact Real.exp_le_exp.mpr (by linarith)
        · have h4U : 4 * U = Real.exp (Sval + Real.log 2) := by
            dsimp only [U]
            rw [show Sval + Real.log 2 = Real.log 4 + (Sval - Real.log 2) by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring,
              Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
          rw [h4U, ← Real.exp_log hq_pos]; exact Real.exp_le_exp.mpr (by linarith)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
        (hK hQ hcδ (by have := (Finset.mem_Icc.mp (hE_mem I).1).1; omega) (Real.exp_pos _))
    calc ∑ r ∈ RestSet, (∏ i : {i : Fin k // i ≠ I}, (1 : ℝ) / (r i : ℝ)) *
            ∑ q ∈ (primeBlockFinset Q δ c (E I)).filter (fun q ↦ closeCond (e.symm (q, r)) Y Z),
              (1 : ℝ) / (q : ℝ)
        ≤ ∑ r ∈ RestSet, (∏ i : {i : Fin k // i ≠ I}, (1 : ℝ) / (r i : ℝ)) *
            (K * (δ * Real.log 2) * (2 : ℝ) ^ (-(E I : ℝ))) :=
          Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hinner r hr) (by positivity)
      _ = (∏ i : {i : Fin k // i ≠ I},
            ∑ q ∈ primeBlockFinset Q δ c (E i.1), (1 : ℝ) / (q : ℝ)) *
            (K * (δ * Real.log 2) * (2 : ℝ) ^ (-(E I : ℝ))) := by
          rw [← Finset.sum_mul]
          congr 1
          dsimp only [RestSet]
          exact (Finset.prod_univ_sum
            (t := fun i : {i : Fin k // i ≠ I} ↦ primeBlockFinset Q δ c (E i.1))
            (f := fun _ q ↦ (1 : ℝ) / (q : ℝ))).symm
      _ ≤ (∏ _i : {i : Fin k // i ≠ I}, (δ * Real.log 2)) *
            (K * (δ * Real.log 2) * (2 : ℝ) ^ (-(E I : ℝ))) :=
          mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun i _ ↦ hblk_le i.1)
            (by positivity)
      _ = K * (δ * Real.log 2) ^ k * (2 : ℝ) ^ (-(E I : ℝ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
            Fintype.card_subtype_eq, Fintype.card_fin]
          have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (Fin.pos I).ne'
          rw [show (δ * Real.log 2) ^ (k - 1) * (K * (δ * Real.log 2) * (2 : ℝ) ^ (-(E I : ℝ))) =
            K * ((δ * Real.log 2) ^ (k - 1) * (δ * Real.log 2)) * (2 : ℝ) ^ (-(E I : ℝ)) by ring,
            ← pow_succ, Nat.sub_add_cancel hk1]
  have hpair_sum : ∑ Y : Finset (Fin k), ∑ Z : Finset (Fin k),
      ∑ p ∈ TupleSet.filter (fun p ↦ closeCond p Y Z), ∏ i : Fin k, (1 : ℝ) / (p i : ℝ) ≤
      max 1 K * (2 * δ * Real.log 2) ^ k *
        (1 + ∑ j ∈ Finset.Icc M h, (2 : ℝ) ^ (-(j : ℝ) + (kPref j : ℝ))) := by
    let F : Finset (Fin k) × Finset (Fin k) → ℝ := fun q ↦
      ∑ p ∈ TupleSet.filter (fun p ↦ closeCond p q.1 q.2), ∏ i : Fin k, (1 : ℝ) / (p i : ℝ)
    rw [← Finset.sum_product', Finset.univ_product_univ]
    have hsplit_eq : ∑ q : Finset (Fin k) × Finset (Fin k), F q =
        (∑ q ∈ Finset.univ.filter (fun q : Finset (Fin k) × Finset (Fin k) ↦ q.1 = q.2), F q) +
        ∑ q ∈ Finset.univ.filter (fun q : Finset (Fin k) × Finset (Fin k) ↦ q.1 ≠ q.2), F q :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    change ∑ q : Finset (Fin k) × Finset (Fin k), F q ≤ _
    rw [hsplit_eq]
    have hdiag_tot : ∑ q ∈ Finset.univ.filter
        (fun q : Finset (Fin k) × Finset (Fin k) ↦ q.1 = q.2), F q ≤
        (2 * δ * Real.log 2) ^ k := by
      have hcard_d : (Finset.univ.filter
          (fun q : Finset (Fin k) × Finset (Fin k) ↦ q.1 = q.2)).card = 2 ^ k := by
        have hbij : Finset.univ.filter (fun q : Finset (Fin k) × Finset (Fin k) ↦ q.1 = q.2) =
            Finset.univ.image fun Y : Finset (Fin k) ↦ (Y, Y) := by
          ext ⟨Y, Z⟩; simp [eq_comm]
        rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
          Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      calc _ ≤ ∑ _q ∈ Finset.univ.filter (fun q : Finset (Fin k) × Finset (Fin k) ↦ q.1 = q.2),
              (δ * Real.log 2) ^ k := Finset.sum_le_sum fun q hq ↦ by
                dsimp only [F]; rw [(Finset.mem_filter.mp hq).2]; exact hdiag q.2
        _ = (2 * δ * Real.log 2) ^ k := by
            rw [Finset.sum_const, hcard_d, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
              ← mul_pow]; ring
    have hoff_tot : ∑ q ∈ Finset.univ.filter
        (fun q : Finset (Fin k) × Finset (Fin k) ↦ q.1 ≠ q.2), F q ≤
        K * (2 * δ * Real.log 2) ^ k *
          ∑ j ∈ Finset.Icc M h, (2 : ℝ) ^ (-(j : ℝ) + (kPref j : ℝ)) := by
      let part : Fin k → Finset (Finset (Fin k) × Finset (Fin k)) := fun I ↦
        Finset.univ.filter fun q ↦ ∃ h : (symmDiff q.1 q.2).Nonempty, (symmDiff q.1 q.2).max' h = I
      have hunion : Finset.univ.filter (fun q : Finset (Fin k) × Finset (Fin k) ↦ q.1 ≠ q.2) =
          Finset.univ.biUnion part := by
        ext q; simp only [part, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro hne
          have hsd : (symmDiff q.1 q.2).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro he
            exact hne (symmDiff_eq_bot.mp he)
          exact ⟨(symmDiff q.1 q.2).max' hsd, hsd, rfl⟩
        · rintro ⟨_, hsd, _⟩ hEq; rw [hEq] at hsd; simp at hsd
      have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin k)) part := fun I₁ _ I₂ _ hne ↦ by
        rw [Function.onFun, Finset.disjoint_left]; intro q h1 h2
        obtain ⟨h1', e1⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨h2', e2⟩ := (Finset.mem_filter.mp h2).2
        exact hne (e1.symm.trans e2)
      rw [hunion, Finset.sum_biUnion (by simpa using hdisj)]
      calc ∑ I : Fin k, ∑ q ∈ part I, F q
          ≤ ∑ I : Fin k, (2 : ℝ) ^ (k + I.1) *
              (K * (δ * Real.log 2) ^ k * (2 : ℝ) ^ (-(E I : ℝ))) := by
            refine Finset.sum_le_sum fun I _ ↦ ?_
            calc ∑ q ∈ part I, F q
                ≤ ∑ _q ∈ part I, K * (δ * Real.log 2) ^ k * (2 : ℝ) ^ (-(E I : ℝ)) :=
                  Finset.sum_le_sum fun q hq ↦ by
                    obtain ⟨hsd, hmax⟩ := (Finset.mem_filter.mp hq).2
                    exact hoff q.1 q.2 I (hmax ▸ Finset.max'_mem _ hsd)
              _ = ((part I).card : ℝ) * (K * (δ * Real.log 2) ^ k * (2 : ℝ) ^ (-(E I : ℝ))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 : ℝ) ^ (k + I.1) * (K * (δ * Real.log 2) ^ k * (2 : ℝ) ^ (-(E I : ℝ))) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact_mod_cast card_symmDiff_max_eq_le I
        _ = K * (2 * δ * Real.log 2) ^ k *
              ∑ I : Fin k, (2 : ℝ) ^ (I.1 : ℝ) * (2 : ℝ) ^ (-(E I : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            rw [pow_add, ← Real.rpow_natCast (2 : ℝ) I.1,
              show (2 * δ * Real.log 2 : ℝ) = 2 * (δ * Real.log 2) by ring, mul_pow]; ring
        _ ≤ K * (2 * δ * Real.log 2) ^ k *
              ∑ j ∈ Finset.Icc M h, (2 : ℝ) ^ (-(j : ℝ) + (kPref j : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Finset.sum_fiberwise_of_maps_to (fun I _ ↦ (hE_mem I).1)]
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have heq_f : ∑ I ∈ Finset.univ.filter (fun I : Fin k ↦ E I = j),
                (2 : ℝ) ^ (I.1 : ℝ) * (2 : ℝ) ^ (-(E I : ℝ)) =
                (2 : ℝ) ^ (-(j : ℝ)) * ∑ I ∈ Finset.univ.filter (fun I : Fin k ↦ E I = j),
                  (2 : ℝ) ^ I.1 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun I hI ↦ ?_
              rw [(Finset.mem_filter.mp hI).2, Real.rpow_natCast]; ring
            rw [heq_f, Real.rpow_add two_pos, Real.rpow_natCast]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hinj : Set.InjOn (fun I : Fin k ↦ I.1)
                ↑(Finset.univ.filter (fun I : Fin k ↦ E I = j)) := fun _ _ _ _ h ↦ Fin.ext h
            rw [← Finset.sum_image (f := fun n : ℕ ↦ (2 : ℝ) ^ n) hinj]
            have hsub :
                (Finset.univ.filter (fun I : Fin k ↦ E I = j)).image (fun I : Fin k ↦ I.1) ⊆
                Finset.range (kPref j) := fun n hn ↦ by
              obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hn
              exact Finset.mem_range.mpr ((hE_eq_iff I j hj).mp (Finset.mem_filter.mp hI).2).2
            calc _ ≤ ∑ n ∈ Finset.range (kPref j), (2 : ℝ) ^ n :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
              _ = (2 : ℝ) ^ (kPref j) - 1 := by
                  rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; ring
              _ ≤ (2 : ℝ) ^ (kPref j) := by linarith
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc M h, (2 : ℝ) ^ (-(j : ℝ) + (kPref j : ℝ)) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hpow_nn : 0 ≤ (2 * δ * Real.log 2) ^ k := by positivity
    have h1 : (2 * δ * Real.log 2) ^ k ≤ max 1 K * (2 * δ * Real.log 2) ^ k :=
      le_mul_of_one_le_left hpow_nn (le_max_left _ _)
    have h2 : K * (2 * δ * Real.log 2) ^ k *
        ∑ j ∈ Finset.Icc M h, (2 : ℝ) ^ (-(j : ℝ) + (kPref j : ℝ)) ≤
        max 1 K * (2 * δ * Real.log 2) ^ k *
          ∑ j ∈ Finset.Icc M h, (2 : ℝ) ^ (-(j : ℝ) + (kPref j : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow_nn) hsum_nn
    linarith
  have hdiv := (le_div_iff₀' hPfac_pos).mpr (hmain.trans hpair_sum)
  refine hdiv.trans_eq ?_
  have hPfac_eq : (Pfac : ℝ) = ∏ j ∈ Finset.Icc M h, ((b j).factorial : ℝ) := by
    dsimp only [Pfac]; push_cast; rfl
  rw [hPfac_eq]; ring

/-- **Lemma 3.5**: upper bound for `∑_{a ∈ 𝒜(b)} W(a) / a` uniformly over
`M ≥ M₀(c, κ)` and block count vectors with `b_j = 0` for `j < M` and `b_j ≤ M j` for
`M ≤ j ≤ h`. -/
theorem exists_blockSquarefree_closeDivisorPairs_upper {c κ : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1 / 10) (hκ : 2 ≤ κ) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M → ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {Q : Set ℕ} {δ : ℝ}, HasPrimeDensity Q δ κ → c ≤ δ →
        ∀ (h : ℕ) (b : ℕ → ℕ), M ≤ h → (∀ j < M, b j = 0) →
          (∀ j ∈ Finset.Icc M h, b j ≤ M * j) →
            let k := ∑ j ∈ Finset.Icc M h, b j
            ∑ a ∈ blockSquarefreeSet Q δ c h b, ((closeDivisorPairs a : ℝ) / (a : ℝ)) ≤
              C₂ * ((2 * δ * Real.log 2) ^ k / ∏ j ∈ Finset.Icc M h, ((b j).factorial : ℝ)) *
                (1 + ∑ j ∈ Finset.Icc M h,
                  (2 : ℝ) ^ (-(j : ℝ) + ((∑ i ∈ Finset.Icc M j, b i : ℕ) : ℝ))) := by
  obtain ⟨C₂, hC₂, hbound⟩ := blockSquarefree_closeDivisorPairs_upper hc hc1 hκ
  exact ⟨2, le_rfl, fun M hM ↦ ⟨C₂, hC₂, fun hQ hcδ h b hMh hb0 _ ↦
    hbound hQ hcδ M h b hM hMh hb0⟩⟩

/-! ### Equation (3.5): Cauchy–Schwarz Lower Bound for `∑ L(a) / a` -/

/-- **Equation (3.5)**: combining Lemmas 3.2, 3.4, and 3.5 yields a
uniform lower bound for `∑_{a ∈ 𝒜(b)} L(a) / a` whenever `M ≥ M₀(c, κ)`, `b_j = 0` for `j < M`,
and `b_j ≤ j ^ 2 + j` for `M ≤ j ≤ h`. -/
theorem exists_blockSquarefree_divisorPropinquity_lower {c κ : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1 / 10) (hκ : 2 ≤ κ) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ {Q : Set ℕ} {δ : ℝ}, HasPrimeDensity Q δ κ → c ≤ δ →
        ∀ (M h : ℕ) (b : ℕ → ℕ), M₀ ≤ M → M ≤ h → (∀ j < M, b j = 0) →
          (∀ j ∈ Finset.Icc M h, b j ≤ j ^ 2 + j) →
            let k := ∑ j ∈ Finset.Icc M h, b j
            C₃ * ((2 * δ * Real.log 2) ^ k / ∏ j ∈ Finset.Icc M h, ((b j).factorial : ℝ)) *
              (1 + ∑ j ∈ Finset.Icc M h,
                (2 : ℝ) ^ (-(j : ℝ) + ((∑ i ∈ Finset.Icc M j, b i : ℕ) : ℝ)))⁻¹ ≤
              ∑ a ∈ blockSquarefreeSet Q δ c h b, divisorPropinquity a / (a : ℝ) := by
  obtain ⟨M₀, hM₀2, htau⟩ := blockSquarefree_tau_lower_of_sq_bound hc hc1 hκ
  obtain ⟨C₂, hC₂, hW⟩ := blockSquarefree_closeDivisorPairs_upper hc hc1 hκ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨M₀, hM₀2, Real.log 2 * Real.exp (-4) / C₂, by positivity,
    fun {Q δ} hQ hcδ M h b hM₀ hMh hb0 hbsq ↦ ?_⟩
  set k := ∑ j ∈ Finset.Icc M h, b j
  set X : ℝ := (2 * δ * Real.log 2) ^ k / ∏ j ∈ Finset.Icc M h, ((b j).factorial : ℝ)
  set S : ℝ := 1 + ∑ j ∈ Finset.Icc M h,
    (2 : ℝ) ^ (-(j : ℝ) + ((∑ i ∈ Finset.Icc M j, b i : ℕ) : ℝ))
  set T : ℝ := ∑ a ∈ blockSquarefreeSet Q δ c h b, ((a.divisors.card : ℝ) / (a : ℝ))
  set W : ℝ := ∑ a ∈ blockSquarefreeSet Q δ c h b, ((closeDivisorPairs a : ℝ) / (a : ℝ))
  set L : ℝ := ∑ a ∈ blockSquarefreeSet Q δ c h b, divisorPropinquity a / (a : ℝ)
  have hδ : 0 < δ := hQ.2.1
  have hX_pos : 0 < X := by
    have hfac_pos : (0 : ℝ) < ∏ j ∈ Finset.Icc M h, ((b j).factorial : ℝ) :=
      Finset.prod_pos fun j _ ↦ by exact_mod_cast Nat.factorial_pos (b j)
    exact div_pos (by positivity) hfac_pos
  have hS_pos : 0 < S := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc M h,
        (2 : ℝ) ^ (-(j : ℝ) + ((∑ i ∈ Finset.Icc M j, b i : ℕ) : ℝ)) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun a _ ↦
    div_nonneg (divisorPropinquity_nonneg a) (Nat.cast_nonneg a)
  have hT_ge : Real.exp (-2) * X ≤ T := htau hQ hcδ M h b hM₀ hMh hb0 hbsq
  have hW_le : W ≤ C₂ * X * S := hW hQ hcδ M h b (hM₀2.trans hM₀) hMh hb0
  have hcs : Real.log 2 * T ^ 2 ≤ L * W :=
    cauchy_schwarz_divisorPropinquity_mul (blockSquarefreeSet Q δ c h b)
  have hchain : Real.log 2 * Real.exp (-4) * X ^ 2 ≤ L * (C₂ * X * S) := by
    have hexp4 : (Real.exp (-2)) ^ 2 = Real.exp (-4) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have hsq : Real.log 2 * (Real.exp (-2) * X) ^ 2 ≤ Real.log 2 * T ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hT_ge 2) hlog2.le
    have hLW : L * W ≤ L * (C₂ * X * S) := mul_le_mul_of_nonneg_left hW_le hL_nn
    calc Real.log 2 * Real.exp (-4) * X ^ 2
        = Real.log 2 * (Real.exp (-2) * X) ^ 2 := by rw [mul_pow, hexp4]; ring
      _ ≤ Real.log 2 * T ^ 2 := hsq
      _ ≤ L * W := hcs
      _ ≤ L * (C₂ * X * S) := hLW
  have hden_pos : 0 < C₂ * X * S := by positivity
  have hdiv := (div_le_iff₀ hden_pos).mpr hchain
  change Real.log 2 * Real.exp (-4) / C₂ * X * S⁻¹ ≤ L
  refine le_trans ?_ hdiv
  apply le_of_eq
  field_simp [hC₂.ne', hX_pos.ne', hS_pos.ne']

end Papers.arxiv_2603_19212
