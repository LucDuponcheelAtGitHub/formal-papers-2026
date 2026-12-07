module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25457.Survivors

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Powerset
import Papers.arxiv_2609_25457.PrimeEstimates

/-!
# Sharp Fixed-Dimension Uncovered-Point Survivor Counts

Formalizes the sharp uncovered-point rate in fixed dimension (`exists_survivors_sharp`) via
truncated Bonferroni inclusion-exclusion, Chinese remainder coset capacity bounds, elementary
symmetric tail estimates, and intermediate prime sieve bounds, together with cutoff-monotonicity
interpolation (`abs_uncoveredCount_sub_le_of_max_le`), from Section 3.2 of Francesco Cellarosi,
*Density of large holes among power-free lattice points* (`arXiv:2609.25457v2`,
`power_free_lattice_holes_v56.tex`), under standard Lean axioms.

## Main declarations

- `exists_survivors_sharp`: uniform $O_{d,r}(N / (\log N)^4)$ approximation of the truncated
  uncovered counts $U_Y, U_z$ and minimum uncovered count $K_{d,r,q}(R)$ by $K^0_{d,r,q}(R)$.
- `abs_uncoveredCount_sub_le_of_max_le`: monotonicity interpolation giving the same bound for
  every prime cutoff $u \in [Y, z]$.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{prop:survivors-sharp}` (`\label{eq:sharp-survivor-cutoffs}`, lines 1162–1385):
  `exists_survivors_sharp`, `abs_uncoveredCount_sub_le_of_max_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25457

open Filter Finset
open scoped BigOperators ENNReal Topology

/-! ### Truncated Bonferroni inequalities and elementary symmetric tails -/

section Bonferroni

private lemma alt_choose_sum_range {m : ℕ} (hm : 1 ≤ m) (L : ℕ) :
    (∑ k ∈ range (L + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ)) =
      (-1 : ℝ) ^ L * ((m - 1).choose L : ℝ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih]
    have hch : m.choose (L + 1) = (m - 1).choose L + (m - 1).choose (L + 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      exact Nat.choose_succ_succ (m - 1) L
    rw [hch, Nat.cast_add, pow_succ (-1 : ℝ)]
    ring

private lemma alt_choose_sum_Icc_sandwich (m j : ℕ) :
    let ind : ℝ := if m = 0 then 0 else 1
    (∑ k ∈ Icc 1 (2 * j), (-1 : ℝ) ^ (k + 1) * (m.choose k : ℝ)) ≤ ind ∧
      ind ≤ ∑ k ∈ Icc 1 (2 * j + 1), (-1 : ℝ) ^ (k + 1) * (m.choose k : ℝ) := by
  intro ind
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hzero (L : ℕ) :
        (∑ k ∈ Icc 1 L, (-1 : ℝ) ^ (k + 1) * (Nat.choose 0 k : ℝ)) = 0 :=
      sum_eq_zero fun k hk ↦ by rw [Nat.choose_eq_zero_of_lt (mem_Icc.mp hk).1]; simp
    simp [ind, hzero]
  · have hm0 : m ≠ 0 := hm.ne'
    have hrew (L : ℕ) : (∑ k ∈ Icc 1 L, (-1 : ℝ) ^ (k + 1) * (m.choose k : ℝ)) =
        1 - (-1 : ℝ) ^ L * ((m - 1).choose L : ℝ) := by
      have hsplit : range (L + 1) = insert 0 (Icc 1 L) := by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
      have h0 : (0 : ℕ) ∉ Icc 1 L := by simp
      have h := alt_choose_sum_range hm L
      rw [hsplit, sum_insert h0, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
      have hneg : (∑ k ∈ Icc 1 L, (-1 : ℝ) ^ (k + 1) * (m.choose k : ℝ)) =
          -(∑ k ∈ Icc 1 L, (-1 : ℝ) ^ k * (m.choose k : ℝ)) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
      linarith
    simp only [ind, hm0, ↓reduceIte, hrew]
    have heven : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
    have hodd : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_add, heven, pow_one, one_mul]
    rw [heven, hodd]
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) ((m - 1).choose (2 * j))],
      by linarith [Nat.cast_nonneg (α := ℝ) ((m - 1).choose (2 * j + 1))]⟩

private noncomputable def bonfTruncSum {α β : Type*} [DecidableEq α]
    (P : Finset α) (S : Finset β) (A : β → Finset α) (L : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 L, (-1 : ℝ) ^ (k + 1) *
    ∑ J ∈ S.powersetCard k, ((P.filter fun n ↦ ∀ p ∈ J, n ∈ A p).card : ℝ)

private lemma bonfTruncSum_eq_pointwise {α β : Type*} [DecidableEq α]
    (P : Finset α) (S : Finset β) (A : β → Finset α) (L : ℕ) :
    bonfTruncSum P S A L = ∑ n ∈ P, ∑ k ∈ Icc 1 L,
      (-1 : ℝ) ^ (k + 1) * (((S.filter fun p ↦ n ∈ A p).card).choose k : ℝ) := by
  rw [bonfTruncSum, sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  have hcard (J : Finset β) : ((P.filter fun n ↦ ∀ p ∈ J, n ∈ A p).card : ℝ) =
      ∑ n ∈ P, if ∀ p ∈ J, n ∈ A p then (1 : ℝ) else 0 := by
    rw [card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [hcard, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← mul_sum]
  congr 1
  have hfilt : (∑ J ∈ S.powersetCard k, if ∀ p ∈ J, n ∈ A p then (1 : ℝ) else 0) =
      (((S.filter fun p ↦ n ∈ A p).powersetCard k).card : ℝ) := by
    rw [← sum_filter, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext J
    simp only [mem_filter, mem_powersetCard, subset_iff]
    exact ⟨fun ⟨⟨hJS, hk⟩, hall⟩ ↦ ⟨fun p hp ↦ ⟨hJS hp, hall p hp⟩, hk⟩,
      fun ⟨hsub, hk⟩ ↦ ⟨⟨fun p hp ↦ (hsub hp).1, hk⟩, fun p hp ↦ (hsub hp).2⟩⟩
  rw [hfilt, card_powersetCard]

private lemma bonferroni_union_sandwich {α β : Type*} [DecidableEq α]
    (P : Finset α) (S : Finset β) (A : β → Finset α) (j : ℕ) :
    bonfTruncSum P S A (2 * j) ≤ ((P.filter fun n ↦ ∃ p ∈ S, n ∈ A p).card : ℝ) ∧
      ((P.filter fun n ↦ ∃ p ∈ S, n ∈ A p).card : ℝ) ≤ bonfTruncSum P S A (2 * j + 1) := by
  have hunion : ((P.filter fun n ↦ ∃ p ∈ S, n ∈ A p).card : ℝ) =
      ∑ n ∈ P, if (S.filter fun p ↦ n ∈ A p).card = 0 then (0 : ℝ) else 1 := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    by_cases hex : ∃ p ∈ S, n ∈ A p
    · have hne : (S.filter fun p ↦ n ∈ A p).Nonempty := by
        rcases hex with ⟨p, hpS, hpA⟩; exact ⟨p, mem_filter.mpr ⟨hpS, hpA⟩⟩
      simp [hex, hne.card_pos.ne']
    · have hemp : S.filter (fun p ↦ n ∈ A p) = ∅ := by
        rw [filter_eq_empty_iff]; push Not at hex; exact hex
      simp [hex, hemp]
  rw [hunion, bonfTruncSum_eq_pointwise, bonfTruncSum_eq_pointwise]
  exact ⟨sum_le_sum fun n _ ↦ (alt_choose_sum_Icc_sandwich _ j).1,
    sum_le_sum fun n _ ↦ (alt_choose_sum_Icc_sandwich _ j).2⟩

private noncomputable def elemSymmSum {β : Type*} (S : Finset β) (f : β → ℝ) (k : ℕ) : ℝ :=
  ∑ J ∈ S.powersetCard k, ∏ p ∈ J, f p

private lemma one_sub_prod_one_sub_eq_sum {β : Type*} (S : Finset β) (f : β → ℝ) :
    1 - ∏ p ∈ S, (1 - f p) =
      ∑ k ∈ Icc 1 S.card, (-1 : ℝ) ^ (k + 1) * elemSymmSum S f k := by
  classical
  have hprod := Finset.prod_sub (fun _ ↦ (1 : ℝ)) f S
  simp only [prod_const_one, mul_one] at hprod
  rw [S.powerset_card_biUnion, sum_biUnion] at hprod
  · have hsplit : range (S.card + 1) = insert 0 (Icc 1 S.card) := by
      ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
    have h0 : (0 : ℕ) ∉ Icc 1 S.card := by simp
    rw [hsplit, sum_insert h0] at hprod
    simp only [powersetCard_zero, sum_singleton, card_empty, pow_zero, prod_empty,
      mul_one] at hprod
    have hrest :
        (∑ x ∈ Icc 1 S.card, ∑ t ∈ S.powersetCard x, (-1 : ℝ) ^ t.card * ∏ i ∈ t, f i) =
        -(∑ k ∈ Icc 1 S.card, (-1 : ℝ) ^ (k + 1) * elemSymmSum S f k) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [elemSymmSum, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun J hJ ↦ ?_
      rw [(mem_powersetCard.mp hJ).2, pow_succ]; ring
    linarith
  · exact S.pairwise_disjoint_powersetCard.set_pairwise _

private lemma pow_add_mul_le_add_pow {S A : ℝ} (hS : 0 ≤ S) (hA : 0 ≤ A) (k : ℕ) :
    S ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * A * S ^ k ≤ (S + A) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprod := mul_le_mul_of_nonneg_right ih (add_nonneg hS hA)
    have hstep : S ^ (k + 1 + 1) + ((k + 1 + 1 : ℕ) : ℝ) * A * S ^ (k + 1) ≤
        (S ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * A * S ^ k) * (S + A) := by
      rw [pow_succ S (k + 1), pow_succ S k]
      push_cast
      have hnn : 0 ≤ ((k : ℝ) + 1) * A ^ 2 * S ^ k := by positivity
      linarith
    rw [pow_succ (S + A) (k + 1)]
    exact hstep.trans hprod

private lemma elemSymmSum_nonneg {β : Type*} (S : Finset β) {f : β → ℝ}
    (hf : ∀ p ∈ S, 0 ≤ f p) (k : ℕ) :
    0 ≤ elemSymmSum S f k :=
  sum_nonneg fun _ hJ ↦ prod_nonneg fun p hp ↦ hf p ((mem_powersetCard.mp hJ).1 hp)

private lemma elemSymmSum_le_pow_div_factorial {β : Type*} (S : Finset β) {f : β → ℝ}
    (hf : ∀ p ∈ S, 0 ≤ f p) :
    ∀ k : ℕ, elemSymmSum S f k ≤ (∑ p ∈ S, f p) ^ k / (k.factorial : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k
    rcases k with _ | k
    · simp [elemSymmSum]
    · have hemp : (∅ : Finset β).powersetCard (k + 1) = ∅ := by simp
      simp [elemSymmSum, hemp]
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (mem_insert_self a s)
    have hfs : ∀ p ∈ s, 0 ≤ f p := fun p hp ↦ hf p (mem_insert_of_mem hp)
    have hsum_nn : 0 ≤ ∑ p ∈ s, f p := sum_nonneg hfs
    intro k
    rcases k with _ | k
    · simp [elemSymmSum]
    · have hrec : elemSymmSum (insert a s) f (k + 1) =
          elemSymmSum s f (k + 1) + f a * elemSymmSum s f k := by
        rw [elemSymmSum, powersetCard_succ_insert ha, sum_union, sum_image]
        · rw [elemSymmSum, elemSymmSum, mul_sum]
          congr 1
          refine sum_congr rfl fun J hJ ↦ ?_
          have haJ : a ∉ J := fun h ↦ ha ((mem_powersetCard.mp hJ).1 h)
          rw [prod_insert haJ]
        · exact fun J₁ hJ₁ J₂ hJ₂ heq ↦ (Finset.insert_injOn_notMem a)
            (fun h ↦ ha ((mem_powersetCard.mp hJ₁).1 h))
            (fun h ↦ ha ((mem_powersetCard.mp hJ₂).1 h)) heq
        · rw [disjoint_left]
          rintro J hJ₁ hJ₂
          rcases mem_image.mp hJ₂ with ⟨K, _, rfl⟩
          exact ha ((mem_powersetCard.mp hJ₁).1 (mem_insert_self a K))
      rw [hrec, sum_insert ha]
      have ih1 := ih hfs (k + 1)
      have ih0 := ih hfs k
      have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
      have hfac_eq : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      calc elemSymmSum s f (k + 1) + f a * elemSymmSum s f k
          ≤ (∑ p ∈ s, f p) ^ (k + 1) / ((k + 1).factorial : ℝ) +
              f a * ((∑ p ∈ s, f p) ^ k / (k.factorial : ℝ)) :=
            add_le_add ih1 (mul_le_mul_of_nonneg_left ih0 hfa)
        _ = ((∑ p ∈ s, f p) ^ (k + 1) +
              ((k + 1 : ℕ) : ℝ) * f a * (∑ p ∈ s, f p) ^ k) / ((k + 1).factorial : ℝ) := by
            rw [hfac_eq]; field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']
        _ ≤ (f a + ∑ p ∈ s, f p) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            rw [add_comm (f a)]
            exact div_le_div_of_nonneg_right (pow_add_mul_le_add_pow hsum_nn hfa k) hfac_pos.le

private lemma factorial_mul_le_factorial_add (a b : ℕ) :
    a.factorial * b.factorial ≤ (a + b).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.factorial_succ b, show a + (b + 1) = (a + b) + 1 by omega,
      Nat.factorial_succ (a + b)]
    calc a.factorial * ((b + 1) * b.factorial)
        = (b + 1) * (a.factorial * b.factorial) := by ring
      _ ≤ (a + b + 1) * (a + b).factorial := Nat.mul_le_mul (by omega) ih

private lemma abs_trunc_elemSymmSum_sub_le {β : Type*} (S : Finset β) {f : β → ℝ}
    (hf : ∀ p ∈ S, 0 ≤ f p) {h m : ℕ} (hhm : h ≤ m) :
    let σ := ∑ p ∈ S, f p
    |(∑ k ∈ Icc 1 m, (-1 : ℝ) ^ (k + 1) * elemSymmSum S f k) - (1 - ∏ p ∈ S, (1 - f p))| ≤
      Real.exp σ * σ ^ (h + 1) / ((h + 1).factorial : ℝ) := by
  intro σ
  have hσ_nn : 0 ≤ σ := sum_nonneg hf
  rw [one_sub_prod_one_sub_eq_sum S f]
  rcases le_or_gt S.card m with hcard | hcard
  · have heq : (∑ k ∈ Icc 1 m, (-1 : ℝ) ^ (k + 1) * elemSymmSum S f k) =
        ∑ k ∈ Icc 1 S.card, (-1 : ℝ) ^ (k + 1) * elemSymmSum S f k := by
      symm
      refine sum_subset (Icc_subset_Icc_right hcard) fun k hk hnot ↦ ?_
      have hgt : S.card < k := by simp only [mem_Icc] at hk hnot; omega
      simp [elemSymmSum, powersetCard_eq_empty.mpr hgt]
    rw [heq, sub_self, abs_zero]
    positivity
  · have hsplit : Icc 1 S.card = Icc 1 m ∪ Icc (m + 1) S.card := by
      ext k; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 m) (Icc (m + 1) S.card) := by
      rw [disjoint_left]; intro k hk1 hk2; simp only [mem_Icc] at hk1 hk2; omega
    rw [hsplit, sum_union hdisj, sub_add_cancel_left, abs_neg]
    calc |∑ k ∈ Icc (m + 1) S.card, (-1 : ℝ) ^ (k + 1) * elemSymmSum S f k|
        ≤ ∑ k ∈ Icc (m + 1) S.card, |(-1 : ℝ) ^ (k + 1) * elemSymmSum S f k| :=
          abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Icc (m + 1) S.card, elemSymmSum S f k := by
          refine sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (elemSymmSum_nonneg S hf k)]
      _ ≤ ∑ k ∈ Icc (m + 1) S.card, σ ^ k / (k.factorial : ℝ) :=
          sum_le_sum fun k _ ↦ elemSymmSum_le_pow_div_factorial S hf k
      _ ≤ ∑ j ∈ range (S.card + 1),
            (σ ^ (h + 1) / ((h + 1).factorial : ℝ)) * (σ ^ j / (j.factorial : ℝ)) := by
          have hinj : (Icc (m + 1) S.card).image (fun k ↦ k - (h + 1)) ⊆ range (S.card + 1) := by
            intro j hj
            rcases mem_image.mp hj with ⟨k, hk, rfl⟩
            exact mem_range.mpr (by simp only [mem_Icc] at hk; omega)
          calc (∑ k ∈ Icc (m + 1) S.card, σ ^ k / (k.factorial : ℝ))
              ≤ ∑ k ∈ Icc (m + 1) S.card,
                  (σ ^ (h + 1) / ((h + 1).factorial : ℝ)) *
                    (σ ^ (k - (h + 1)) / ((k - (h + 1)).factorial : ℝ)) := by
                refine sum_le_sum fun k hk ↦ ?_
                have hkh : h + 1 ≤ k := by simp only [mem_Icc] at hk; omega
                let j := k - (h + 1)
                have hsub : k - (h + 1) = j := rfl
                have hkj : k = h + 1 + j := by omega
                rw [hsub, hkj, pow_add σ (h + 1) j, ← mul_div_mul_comm]
                refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
                exact_mod_cast factorial_mul_le_factorial_add (h + 1) j
            _ = ∑ j ∈ (Icc (m + 1) S.card).image (fun k ↦ k - (h + 1)),
                  (σ ^ (h + 1) / ((h + 1).factorial : ℝ)) * (σ ^ j / (j.factorial : ℝ)) := by
                rw [sum_image]
                intro k₁ hk₁ k₂ hk₂ heq
                dsimp only at heq
                simp only [mem_coe, mem_Icc] at hk₁ hk₂
                omega
            _ ≤ ∑ j ∈ range (S.card + 1),
                  (σ ^ (h + 1) / ((h + 1).factorial : ℝ)) * (σ ^ j / (j.factorial : ℝ)) :=
                sum_le_sum_of_subset_of_nonneg hinj fun _ _ _ ↦ by positivity
      _ = (σ ^ (h + 1) / ((h + 1).factorial : ℝ)) *
            ∑ j ∈ range (S.card + 1), σ ^ j / (j.factorial : ℝ) := by rw [← mul_sum]
      _ ≤ (σ ^ (h + 1) / ((h + 1).factorial : ℝ)) * Real.exp σ :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hσ_nn _) (by positivity)
      _ = Real.exp σ * σ ^ (h + 1) / ((h + 1).factorial : ℝ) := by ring

end Bonferroni

/-! ### Chinese remainder intersections and coset capacity discrepancy -/

section Discrepancy

private lemma exists_cosetWindow_eq_inter (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) (v : ModelSpace d r)
    (J : Finset Nat.Primes) :
    ∃ a : Fin d → ℤ,
      ((windowFinset d q R).filter fun n ↦
        ∀ p ∈ J, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) = v p) =
      cosetWindowFinset d q R (∏ p ∈ J, (p : ℕ) ^ r) a := by
  let M : ℕ := ∏ p ∈ J, (p : ℕ) ^ r
  have : NeZero M := ⟨(prod_primeSet_pos r J).ne'⟩
  let u : Fin d → ZMod M := (crtPrimeSetEquiv d r J).symm (fun p : J ↦ v p.1)
  let a : Fin d → ℤ := fun i ↦ ((u i).val : ℤ)
  refine ⟨a, ?_⟩
  ext n
  rw [cosetWindowFinset_def, mem_filter, mem_filter]
  refine and_congr_right fun _ ↦ ?_
  have ha_cast : (fun i : Fin d ↦ (a i : ZMod M)) = u := funext fun i ↦ by
    simp [a]
  constructor
  · intro hall
    have heq : crtPrimeSetEquiv d r J (fun i ↦ (n i : ZMod M)) = fun p : J ↦ v p.1 := by
      ext p i
      rw [crtPrimeSetEquiv_intCast]
      exact hall p.1 p.2 |> congrFun <| i
    have hnu : (fun i : Fin d ↦ (n i : ZMod M)) = u := by
      simpa [u] using congrArg (crtPrimeSetEquiv d r J).symm heq
    intro i
    rw [congrFun hnu i, congrFun ha_cast i]
  · intro hmod p hpJ
    have hnu : (fun i : Fin d ↦ (n i : ZMod M)) = u := by
      ext i; rw [hmod i, congrFun ha_cast i]
    ext i
    have h1 := crtPrimeSetEquiv_intCast (d := d) (r := r) (S := J) n ⟨p, hpJ⟩ i
    rw [hnu] at h1
    simpa [u] using h1.symm

private lemma exists_abs_inter_sub_windowCount_mul_le {d : ℕ} (hd : 1 ≤ d) (r : ℕ) :
    ∃ C_d : ℝ, 0 < C_d ∧ ∀ {q : ℝ≥0∞}, 1 ≤ q → ∀ {R : ℝ}, 1 ≤ R →
      ∀ (v : ModelSpace d r) (J : Finset Nat.Primes),
        |(((windowFinset d q R).filter fun n ↦
            ∀ p ∈ J, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) = v p).card : ℝ) -
          (windowCount d q R : ℝ) * ∏ p ∈ J, (((p : ℕ) : ℝ) ^ (d * r))⁻¹| ≤
          C_d * R ^ (d - 1) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_cosetWindow_card_sub_le hd
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_windowCount_sub_le hd
  refine ⟨2 * C₀ + C₁, by positivity, fun {q} hq {R} hR v J ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_cosetWindow_eq_inter d r q R v J
  rw [ha]
  let M : ℕ := ∏ p ∈ J, (p : ℕ) ^ r
  have hM_pos : 1 ≤ M := prod_primeSet_pos r J
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hprod_eq : ((M : ℝ) ^ d)⁻¹ = ∏ p ∈ J, (((p : ℕ) : ℝ) ^ (d * r))⁻¹ := by
    dsimp only [M]
    push_cast
    rw [← prod_pow, ← prod_inv_distrib]
    exact prod_congr rfl fun p _ ↦ by rw [← pow_mul, mul_comm r d]
  have hb1 := hC₀ q hq R hR0 M hM_pos a
  have hdiv_le : (R / (M : ℝ)) ^ (d - 1) ≤ R ^ (d - 1) :=
    pow_le_pow_left₀ (by positivity) (div_le_self hR0 hM_real) (d - 1)
  have h1pow : (1 : ℝ) ≤ R ^ (d - 1) := one_le_pow₀ hR
  have hb1' : |((cosetWindowFinset d q R M a).card : ℝ) -
      unitBallVol d q * R ^ d * ((M : ℝ) ^ d)⁻¹| ≤ 2 * C₀ * R ^ (d - 1) := by
    rw [← div_eq_mul_inv]
    calc |((cosetWindowFinset d q R M a).card : ℝ) - unitBallVol d q * R ^ d / (M : ℝ) ^ d|
        ≤ C₀ * ((R / (M : ℝ)) ^ (d - 1) + 1) := hb1
      _ ≤ C₀ * (R ^ (d - 1) + R ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add hdiv_le h1pow) hC₀_pos.le
      _ = 2 * C₀ * R ^ (d - 1) := by ring
  have hb2 := hC₁ q hq R hR
  have hMinv_nn : 0 ≤ ((M : ℝ) ^ d)⁻¹ := inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg M) d)
  have hMinv_le : ((M : ℝ) ^ d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hM_real)
  have hb2' : |(unitBallVol d q * R ^ d - (windowCount d q R : ℝ)) * ((M : ℝ) ^ d)⁻¹| ≤
      C₁ * R ^ (d - 1) := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg hMinv_nn]
    calc |(windowCount d q R : ℝ) - unitBallVol d q * R ^ d| * ((M : ℝ) ^ d)⁻¹
        ≤ (C₁ * R ^ (d - 1)) * 1 :=
          mul_le_mul hb2 hMinv_le hMinv_nn (by positivity)
      _ = C₁ * R ^ (d - 1) := mul_one _
  rw [← hprod_eq]
  have htri := abs_add_le
    (((cosetWindowFinset d q R M a).card : ℝ) - unitBallVol d q * R ^ d * ((M : ℝ) ^ d)⁻¹)
    ((unitBallVol d q * R ^ d - (windowCount d q R : ℝ)) * ((M : ℝ) ^ d)⁻¹)
  have hsum_eq :
      (((cosetWindowFinset d q R M a).card : ℝ) - unitBallVol d q * R ^ d * ((M : ℝ) ^ d)⁻¹) +
        (unitBallVol d q * R ^ d - (windowCount d q R : ℝ)) * ((M : ℝ) ^ d)⁻¹ =
      ((cosetWindowFinset d q R M a).card : ℝ) - (windowCount d q R : ℝ) * ((M : ℝ) ^ d)⁻¹ := by
    ring
  rw [hsum_eq] at htri
  linarith

end Discrepancy

/-! ### Prime-counting, Euler-product tail, and intermediate-prime helpers -/

section PrimeTailAndEuler

private lemma choose_le_pow : ∀ (m k : ℕ), m.choose k ≤ m ^ k
  | 0, 0 => by simp
  | 0, _ + 1 => by simp
  | _ + 1, 0 => by simp
  | 0 + 1, 0 + 1 => by simp
  | 0 + 1, _ + 1 + 1 => by rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
  | m + 1 + 1, k + 1 => by
    rw [Nat.choose_succ_succ, pow_succ']
    calc (m + 1).choose k + (m + 1).choose (k + 1)
        ≤ (m + 1) ^ k + (m + 1) ^ (k + 1) :=
          Nat.add_le_add (choose_le_pow (m + 1) k) (choose_le_pow (m + 1) (k + 1))
      _ = (m + 2) * (m + 1) ^ k := by rw [pow_succ']; ring
      _ ≤ (m + 2) * (m + 2) ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)

private lemma card_primesUpTo_le (M : ℕ) : (primesUpTo M).card ≤ M := by
  have hsub : (primesUpTo M).image (fun p : Nat.Primes ↦ (p : ℕ)) ⊆ Icc 1 M := by
    intro n hn
    rcases mem_image.mp hn with ⟨p, hp, rfl⟩
    exact mem_Icc.mpr ⟨p.prop.pos, mem_primesUpTo_iff.mp hp⟩
  calc (primesUpTo M).card
      = ((primesUpTo M).image (fun p : Nat.Primes ↦ (p : ℕ))).card :=
        (card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (Icc 1 M).card := card_le_card hsub
    _ = M := by rw [Nat.card_Icc]; omega

private lemma sum_primesUpTo_inv_eq (M : ℕ) :
    (∑ p ∈ primesUpTo M, ((p : ℕ) : ℝ)⁻¹) = ∑ n ∈ Nat.primesLE M, (n : ℝ)⁻¹ := by
  have himg : (primesUpTo M).image (fun p : Nat.Primes ↦ (p : ℕ)) = Nat.primesLE M := by
    ext n
    simp only [mem_image, mem_primesUpTo_iff, Nat.mem_primesLE]
    exact ⟨fun ⟨p, hp_le, heq⟩ ↦ heq ▸ ⟨hp_le, p.prop⟩,
      fun ⟨hn_le, hn_prime⟩ ↦ ⟨⟨n, hn_prime⟩, hn_le, rfl⟩⟩
  rw [← himg]
  exact (sum_image (f := fun n : ℕ ↦ (n : ℝ)⁻¹) (g := fun p : Nat.Primes ↦ (p : ℕ))
    (fun _ _ _ _ h ↦ Subtype.ext h)).symm

private lemma sum_prime_gt_pow_inv_le {m : ℕ} (hm : 2 ≤ m) {u : ℝ} (hu : 1 ≤ u)
    {S : Finset Nat.Primes} (hS : ∀ p ∈ S, u < ((p : ℕ) : ℝ)) :
    (∑ p ∈ S, (((p : ℕ) : ℝ) ^ m)⁻¹) ≤ 2 * u ^ (1 - (m : ℝ)) := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsum := summable_prime_gt_rpow_inv u (by linarith : (1 : ℝ) < (m : ℝ))
  have heq : (∑ p ∈ S, (((p : ℕ) : ℝ) ^ m)⁻¹) =
      ∑ p ∈ S, if u < ((p : ℕ) : ℝ) then (((p : ℕ) : ℝ) ^ (m : ℝ))⁻¹ else 0 := by
    refine sum_congr rfl fun p hp ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (hS p hp) h, Real.rpow_natCast]
  rw [heq]
  exact (hsum.sum_le_tsum S fun _ _ ↦ by split_ifs <;> positivity).trans
    (tsum_prime_gt_rpow_inv_le_two_mul hu hm_real)

private lemma sum_prime_pow_inv_le_two {m : ℕ} (hm : 2 ≤ m) (S : Finset Nat.Primes) :
    (∑ p ∈ S, (((p : ℕ) : ℝ) ^ m)⁻¹) ≤ 2 := by
  simpa using sum_prime_gt_pow_inv_le hm le_rfl (fun p _ ↦ by exact_mod_cast p.prop.one_lt)

private lemma prod_one_sub_bounds {β : Type*} (T : Finset β) {g : β → ℝ}
    (hg0 : ∀ p ∈ T, 0 ≤ g p) (hg1 : ∀ p ∈ T, g p ≤ 1) :
    0 ≤ ∏ p ∈ T, (1 - g p) ∧ ∏ p ∈ T, (1 - g p) ≤ 1 ∧
      1 - ∏ p ∈ T, (1 - g p) ≤ ∑ p ∈ T, g p := by
  refine ⟨prod_nonneg fun p hp ↦ sub_nonneg.mpr (hg1 p hp),
    prod_le_one₀ (fun p hp ↦ sub_nonneg.mpr (hg1 p hp))
      (fun p hp ↦ sub_le_self 1 (hg0 p hp)), ?_⟩
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hgt0 : ∀ p ∈ t, 0 ≤ g p := fun p hp ↦ hg0 p (mem_insert_of_mem hp)
    have hgt1 : ∀ p ∈ t, g p ≤ 1 := fun p hp ↦ hg1 p (mem_insert_of_mem hp)
    have hga0 : 0 ≤ g a := hg0 a (mem_insert_self a t)
    have hga1 : g a ≤ 1 := hg1 a (mem_insert_self a t)
    have hP_le : ∏ p ∈ t, (1 - g p) ≤ 1 :=
      prod_le_one₀ (fun p hp ↦ sub_nonneg.mpr (hgt1 p hp))
        (fun p hp ↦ sub_le_self 1 (hgt0 p hp))
    have hi := ih hgt0 hgt1
    rw [prod_insert ha, sum_insert ha]
    nlinarith

private lemma euler_prod_tail_bounds {s : ℕ} (hs : 2 ≤ s) {Y : ℝ} (hY : 1 ≤ Y) :
    let S := primesUpTo ⌊Y⌋₊
    0 ≤ (∏ p ∈ S, (1 - (((p : ℕ) : ℝ) ^ s)⁻¹)) - (zetaReal (s : ℝ))⁻¹ ∧
      (∏ p ∈ S, (1 - (((p : ℕ) : ℝ) ^ s)⁻¹)) - (zetaReal (s : ℝ))⁻¹ ≤
        2 * Y ^ (1 - (s : ℝ)) := by
  intro S
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  let g (p : Nat.Primes) : ℝ := (((p : ℕ) : ℝ) ^ s)⁻¹
  have hg0 (p : Nat.Primes) : 0 ≤ g p := by positivity
  have hg1 (p : Nat.Primes) : g p ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast p.prop.pos))
  have hprod := hasProd_inv_zetaReal (s := (s : ℝ)) (by linarith)
  rw [HasProd, SummationFilter.unconditional_filter] at hprod
  have hprod' : Tendsto (fun F : Finset Nat.Primes ↦ ∏ p ∈ F, (1 - g p))
      atTop (𝓝 (zetaReal (s : ℝ))⁻¹) := by
    refine hprod.congr fun F ↦ prod_congr rfl fun p _ ↦ ?_
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]
  let α : ℝ := ∏ p ∈ S, (1 - g p)
  have hα := prod_one_sub_bounds S (fun p _ ↦ hg0 p) (fun p _ ↦ hg1 p)
  have hev_lo : ∀ᶠ F : Finset Nat.Primes in atTop, ∏ p ∈ F, (1 - g p) ≤ α := by
    filter_upwards [eventually_ge_atTop S] with F hSF
    rw [← union_sdiff_of_subset hSF, prod_union disjoint_sdiff_self_right]
    have hT := prod_one_sub_bounds (F \ S) (fun p _ ↦ hg0 p) (fun p _ ↦ hg1 p)
    exact (mul_le_mul_of_nonneg_left hT.2.1 hα.1).trans_eq (mul_one α)
  have hev_hi : ∀ᶠ F : Finset Nat.Primes in atTop,
      α - ∏ p ∈ F, (1 - g p) ≤ 2 * Y ^ (1 - (s : ℝ)) := by
    filter_upwards [eventually_ge_atTop S] with F hSF
    rw [← union_sdiff_of_subset hSF, prod_union disjoint_sdiff_self_right]
    have hT := prod_one_sub_bounds (F \ S) (fun p _ ↦ hg0 p) (fun p _ ↦ hg1 p)
    have hgt : ∀ p ∈ F \ S, Y < ((p : ℕ) : ℝ) := fun p hp ↦
      lt_of_not_ge ((mem_primesUpTo_floor_iff p Y).not.mp (mem_sdiff.mp hp).2)
    calc α - α * ∏ p ∈ F \ S, (1 - g p)
        = α * (1 - ∏ p ∈ F \ S, (1 - g p)) := by ring
      _ ≤ 1 * (1 - ∏ p ∈ F \ S, (1 - g p)) :=
          mul_le_mul_of_nonneg_right hα.2.1 (sub_nonneg.mpr hT.2.1)
      _ ≤ ∑ p ∈ F \ S, g p := by rw [one_mul]; exact hT.2.2
      _ ≤ 2 * Y ^ (1 - (s : ℝ)) := sum_prime_gt_pow_inv_le hs hY hgt
  exact ⟨sub_nonneg.mpr (le_of_tendsto hprod' hev_lo),
    le_of_tendsto (tendsto_const_nhds.sub hprod') hev_hi⟩

private lemma uncovered_bonferroni_bound {d r : ℕ} {q : ℝ≥0∞} {R Y C_inter : ℝ}
    {v : ModelSpace d r} (hY1 : 1 ≤ Y) (hinter : ∀ J : Finset Nat.Primes,
      |(((windowFinset d q R).filter fun n ↦
          ∀ p ∈ J, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) = v p).card : ℝ) -
        (windowCount d q R : ℝ) * ∏ p ∈ J, (((p : ℕ) : ℝ) ^ (d * r))⁻¹| ≤
        C_inter * R ^ (d - 1))
    (hC_nn : 0 ≤ C_inter * R ^ (d - 1)) (j : ℕ) :
    let S := primesUpTo ⌊Y⌋₊
    let f : Nat.Primes → ℝ := fun p ↦ (((p : ℕ) : ℝ) ^ (d * r))⁻¹
    let σ := ∑ p ∈ S, f p
    let h := 2 * j
    |(uncoveredCount d r q R Y v : ℝ) - (windowCount d q R : ℝ) * ∏ p ∈ S, (1 - f p)| ≤
      C_inter * R ^ (d - 1) * (((h + 1 : ℕ) : ℝ) * Y ^ (h + 1)) +
        (windowCount d q R : ℝ) * (Real.exp σ * σ ^ (h + 1) / ((h + 1).factorial : ℝ)) := by
  intro S f σ h
  let P := windowFinset d q R
  let N : ℝ := (windowCount d q R : ℝ)
  let A : Nat.Primes → Finset (Fin d → ℤ) :=
    fun p ↦ P.filter fun n ↦ (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) = v p
  let U_cov := P.filter fun n ↦ ∃ p ∈ S, n ∈ A p
  have hpart : uncoveredCount d r q R Y v + U_cov.card = windowCount d q R := by
    rw [uncoveredCount_def, uncoveredFinset_def, windowCount_def]
    have hcongr : U_cov = P.filter
        (fun n ↦ ¬ ∀ p ∈ S, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠ v p) := by
      refine filter_congr fun n hn ↦ ?_
      simp only [A, mem_filter, hn, true_and, not_forall, not_ne_iff, exists_prop]
    rw [hcongr]
    exact card_filter_add_card_filter_not _
  have hN_sub : (uncoveredCount d r q R Y v : ℝ) = N - (U_cov.card : ℝ) := by
    have hcast : (uncoveredCount d r q R Y v : ℝ) + (U_cov.card : ℝ) = N := by
      dsimp only [N]
      exact_mod_cast hpart
    linarith
  have habs_eq : |(uncoveredCount d r q R Y v : ℝ) - N * ∏ p ∈ S, (1 - f p)| =
      |(U_cov.card : ℝ) - N * (1 - ∏ p ∈ S, (1 - f p))| := by
    rw [hN_sub, show N - (U_cov.card : ℝ) - N * ∏ p ∈ S, (1 - f p) =
      -((U_cov.card : ℝ) - N * (1 - ∏ p ∈ S, (1 - f p))) by ring, abs_neg]
  rw [habs_eq]
  have hY0 : 0 ≤ Y := zero_le_one.trans hY1
  have hScard_le : (S.card : ℝ) ≤ Y := by
    calc (S.card : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast card_primesUpTo_le ⌊Y⌋₊
      _ ≤ Y := Nat.floor_le hY0
  have hsum_choose : (∑ k ∈ Icc 1 (h + 1), (S.card.choose k : ℝ)) ≤
      ((h + 1 : ℕ) : ℝ) * Y ^ (h + 1) := by
    calc (∑ k ∈ Icc 1 (h + 1), (S.card.choose k : ℝ))
        ≤ ∑ _k ∈ Icc 1 (h + 1), Y ^ (h + 1) := by
          refine sum_le_sum fun k hk ↦ ?_
          have hk_le : k ≤ h + 1 := (mem_Icc.mp hk).2
          calc (S.card.choose k : ℝ)
              ≤ (S.card : ℝ) ^ k := by exact_mod_cast choose_le_pow S.card k
            _ ≤ Y ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hScard_le k
            _ ≤ Y ^ (h + 1) := pow_le_pow_right₀ hY1 hk_le
      _ = ((h + 1 : ℕ) : ℝ) * Y ^ (h + 1) := by
          rw [sum_const, Nat.card_Icc, show h + 1 + 1 - 1 = h + 1 by omega, nsmul_eq_mul]
  have htrunc (m : ℕ) (hhm : h ≤ m) (hmh : m ≤ h + 1) :
      |bonfTruncSum P S A m - N * (1 - ∏ p ∈ S, (1 - f p))| ≤
        C_inter * R ^ (d - 1) * (((h + 1 : ℕ) : ℝ) * Y ^ (h + 1)) +
          N * (Real.exp σ * σ ^ (h + 1) / ((h + 1).factorial : ℝ)) := by
    let B := N * ∑ k ∈ Icc 1 m, (-1 : ℝ) ^ (k + 1) * elemSymmSum S f k
    have hdiff1 : bonfTruncSum P S A m - B = ∑ k ∈ Icc 1 m, (-1 : ℝ) ^ (k + 1) *
        ∑ J ∈ S.powersetCard k, (((P.filter fun n ↦
          ∀ p ∈ J, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) = v p).card : ℝ) -
          N * ∏ p ∈ J, f p) := by
      simp only [bonfTruncSum, B, elemSymmSum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ ↦ sum_congr rfl fun J _ ↦ ?_
      have hfilt : (P.filter fun n ↦ ∀ p ∈ J, n ∈ A p) =
          P.filter fun n ↦ ∀ p ∈ J, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) = v p :=
        filter_congr fun n hn ↦ forall₂_congr fun p _ ↦ by simp [A, hn]
      rw [hfilt]; ring
    have hb1 : |bonfTruncSum P S A m - B| ≤
        C_inter * R ^ (d - 1) * (((h + 1 : ℕ) : ℝ) * Y ^ (h + 1)) := by
      rw [hdiff1]
      calc |∑ k ∈ Icc 1 m, (-1 : ℝ) ^ (k + 1) * ∑ J ∈ S.powersetCard k,
              (((P.filter fun n ↦
                ∀ p ∈ J, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) = v p).card : ℝ) -
                N * ∏ p ∈ J, f p)|
          ≤ ∑ k ∈ Icc 1 m, |(-1 : ℝ) ^ (k + 1) * ∑ J ∈ S.powersetCard k,
              (((P.filter fun n ↦
                ∀ p ∈ J, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) = v p).card : ℝ) -
                N * ∏ p ∈ J, f p)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Icc 1 m, (S.card.choose k : ℝ) * (C_inter * R ^ (d - 1)) := by
            refine sum_le_sum fun k _ ↦ ?_
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            refine (abs_sum_le_sum_abs _ _).trans ?_
            calc (∑ J ∈ S.powersetCard k,
                    |(((P.filter fun n ↦
                      ∀ p ∈ J, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) = v p).card : ℝ) -
                      N * ∏ p ∈ J, f p)|)
                ≤ ∑ _J ∈ S.powersetCard k, (C_inter * R ^ (d - 1)) :=
                  sum_le_sum fun J _ ↦ hinter J
              _ = (S.card.choose k : ℝ) * (C_inter * R ^ (d - 1)) := by
                  rw [sum_const, card_powersetCard, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Icc 1 (h + 1), (S.card.choose k : ℝ) * (C_inter * R ^ (d - 1)) :=
            sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hmh)
              fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) hC_nn
        _ = C_inter * R ^ (d - 1) * ∑ k ∈ Icc 1 (h + 1), (S.card.choose k : ℝ) := by
            rw [← sum_mul, mul_comm]
        _ ≤ C_inter * R ^ (d - 1) * (((h + 1 : ℕ) : ℝ) * Y ^ (h + 1)) :=
            mul_le_mul_of_nonneg_left hsum_choose hC_nn
    have hb2 : |B - N * (1 - ∏ p ∈ S, (1 - f p))| ≤
        N * (Real.exp σ * σ ^ (h + 1) / ((h + 1).factorial : ℝ)) := by
      rw [show B - N * (1 - ∏ p ∈ S, (1 - f p)) =
        N * ((∑ k ∈ Icc 1 m, (-1 : ℝ) ^ (k + 1) * elemSymmSum S f k) -
          (1 - ∏ p ∈ S, (1 - f p))) by ring, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (abs_trunc_elemSymmSum_sub_le S (fun _ _ ↦ by positivity) hhm) (Nat.cast_nonneg _)
    have htri := abs_sub_le (bonfTruncSum P S A m) B (N * (1 - ∏ p ∈ S, (1 - f p)))
    linarith
  have hsand := bonferroni_union_sandwich P S A j
  have hm0 := htrunc h le_rfl (Nat.le_succ h)
  have hm1 := htrunc (h + 1) (Nat.le_succ h) le_rfl
  rw [abs_le] at hm0 hm1 ⊢
  exact ⟨by linarith [hsand.1, hm0.1], by linarith [hsand.2, hm1.2]⟩

private lemma intermediate_primes_loss_le {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hdr : 2 ≤ d * r) {q : ℝ≥0∞} (hq : 1 ≤ q) {R Y z C_cap c_mert : ℝ}
    (hR0 : 0 ≤ R) (hY2 : 2 ≤ Y) (hYz : Y ≤ z) (hhz_log : 0 ≤ Real.log (Real.log z))
    (hC_cap_pos : 0 < C_cap) (hc_mert_pos : 0 < c_mert)
    (hcap : ∀ (m : ℕ), 1 ≤ m → ∀ (a : Fin d → ℤ),
      |((cosetWindowFinset d q R m a).card : ℝ) - unitBallVol d q * R ^ d / (m : ℝ) ^ d| ≤
        C_cap * ((R / (m : ℝ)) ^ (d - 1) + 1))
    (hmert : (∑ n ∈ Nat.primesLE ⌊z⌋₊, (n : ℝ)⁻¹) ≤ Real.log (Real.log z) + c_mert)
    (v : ModelSpace d r) :
    0 ≤ (uncoveredCount d r q R Y v : ℝ) - (uncoveredCount d r q R z v : ℝ) ∧
      (uncoveredCount d r q R Y v : ℝ) - (uncoveredCount d r q R z v : ℝ) ≤
        (2 : ℝ) ^ d * R ^ d * (2 * Y ^ (1 - ((d * r : ℕ) : ℝ))) +
          C_cap * (z + R ^ (d - 1) * (Real.log (Real.log z) + c_mert + 2)) + C_cap * z := by
  have hanti := uncoveredCount_anti_cutoff (d := d) (r := r) (q := q) (R := R) hYz v
  refine ⟨sub_nonneg.mpr (by exact_mod_cast hanti), ?_⟩
  let S_Y := primesUpTo ⌊Y⌋₊
  let S_z := primesUpTo ⌊z⌋₊
  let S_mid := S_z \ S_Y
  have hz0 : 0 ≤ z := ( by linarith : (0 : ℝ) ≤ Y).trans hYz
  let a_p (p : Nat.Primes) : Fin d → ℤ := fun i ↦ ((v p i).val : ℤ)
  have hsdiff_sub : uncoveredFinset d r q R Y v \ uncoveredFinset d r q R z v ⊆
      S_mid.biUnion (fun p ↦ cosetWindowFinset d q R ((p : ℕ) ^ r) (a_p p)) := by
    intro n hn
    rw [Finset.mem_sdiff, mem_uncoveredFinset_iff, mem_uncoveredFinset_iff] at hn
    have hnot : ¬ ∀ p ∈ S_z, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠ v p :=
      fun hall ↦ hn.2 ⟨hn.1.1, hall⟩
    push Not at hnot
    rcases hnot with ⟨p, hpz, heq⟩
    have hp_notY : p ∉ S_Y := fun hpY ↦ hn.1.2 p hpY heq
    rw [mem_biUnion]
    refine ⟨p, mem_sdiff.mpr ⟨hpz, hp_notY⟩, ?_⟩
    have : NeZero ((p : ℕ) ^ r) := ⟨pow_ne_zero r p.prop.ne_zero⟩
    rw [cosetWindowFinset_def, mem_filter]
    refine ⟨hn.1.1, fun i ↦ ?_⟩
    simp [a_p, congrFun heq i]
  have hcard_sdiff : (uncoveredCount d r q R Y v : ℝ) - (uncoveredCount d r q R z v : ℝ) ≤
      ∑ p ∈ S_mid, ((cosetWindowFinset d q R ((p : ℕ) ^ r) (a_p p)).card : ℝ) := by
    have hnat : uncoveredCount d r q R Y v - uncoveredCount d r q R z v ≤
        ∑ p ∈ S_mid, (cosetWindowFinset d q R ((p : ℕ) ^ r) (a_p p)).card := by
      rw [uncoveredCount_def, uncoveredCount_def,
        ← card_sdiff_of_subset (uncoveredFinset_anti_cutoff hYz v)]
      exact (card_le_card hsdiff_sub).trans card_biUnion_le
    rw [← Nat.cast_sub hanti]
    exact_mod_cast hnat
  have hterm_le (p : Nat.Primes) :
      ((cosetWindowFinset d q R ((p : ℕ) ^ r) (a_p p)).card : ℝ) ≤
        (2 : ℝ) ^ d * R ^ d * (((p : ℕ) : ℝ) ^ (d * r))⁻¹ +
          C_cap * R ^ (d - 1) * (((p : ℕ) : ℝ) ^ (r * (d - 1)))⁻¹ + C_cap := by
    have hm1 : 1 ≤ (p : ℕ) ^ r := one_le_pow₀ p.prop.pos
    have hb := (abs_le.mp (hcap ((p : ℕ) ^ r) hm1 (a_p p))).2
    have hvol := unitBallVol_le_two_pow d hq
    have hm_d : (((p : ℕ) ^ r : ℕ) : ℝ) ^ d = ((p : ℕ) : ℝ) ^ (d * r) := by
      rw [Nat.cast_pow, ← pow_mul, mul_comm r d]
    have hm_d1 : (R / (((p : ℕ) ^ r : ℕ) : ℝ)) ^ (d - 1) =
        R ^ (d - 1) * (((p : ℕ) : ℝ) ^ (r * (d - 1)))⁻¹ := by
      rw [div_pow, Nat.cast_pow, ← pow_mul, div_eq_mul_inv]
    have hmain : unitBallVol d q * R ^ d / (((p : ℕ) ^ r : ℕ) : ℝ) ^ d ≤
        (2 : ℝ) ^ d * R ^ d * (((p : ℕ) : ℝ) ^ (d * r))⁻¹ := by
      rw [hm_d, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hvol (pow_nonneg hR0 d)) (by positivity)
    rw [hm_d1] at hb
    linarith
  have hmid_card : (S_mid.card : ℝ) ≤ z := by
    calc (S_mid.card : ℝ) ≤ (S_z.card : ℝ) := by exact_mod_cast card_le_card sdiff_subset
      _ ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast card_primesUpTo_le ⌊z⌋₊
      _ ≤ z := Nat.floor_le hz0
  have hsum1 : (∑ p ∈ S_mid, (((p : ℕ) : ℝ) ^ (d * r))⁻¹) ≤
      2 * Y ^ (1 - ((d * r : ℕ) : ℝ)) := by
    refine sum_prime_gt_pow_inv_le hdr (by linarith) fun p hp ↦ ?_
    exact lt_of_not_ge ((mem_primesUpTo_floor_iff p Y).not.mp (mem_sdiff.mp hp).2)
  have hsum2 : R ^ (d - 1) * (∑ p ∈ S_mid, (((p : ℕ) : ℝ) ^ (r * (d - 1)))⁻¹) ≤
      z + R ^ (d - 1) * (Real.log (Real.log z) + c_mert + 2) := by
    have hcases : d = 1 ∨ (d = 2 ∧ r = 1) ∨ 2 ≤ r * (d - 1) := by
      rcases eq_or_lt_of_le hd with rfl | hd2
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le (show 2 ≤ d by omega) with rfl | hd3
        · rcases eq_or_lt_of_le hr with rfl | hr2
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr (by omega))
        · refine Or.inr (Or.inr ?_)
          calc 2 ≤ 1 * (d - 1) := by omega
            _ ≤ r * (d - 1) := Nat.mul_le_mul_right _ hr
    have hterm_nn : 0 ≤ R ^ (d - 1) * (Real.log (Real.log z) + c_mert + 2) :=
      mul_nonneg (pow_nonneg hR0 _) (by linarith)
    rcases hcases with rfl | ⟨rfl, rfl⟩ | hrd2
    · simp only [Nat.sub_self, mul_zero, pow_zero, inv_one, sum_const, nsmul_eq_mul, mul_one,
        one_mul]
      linarith
    · simp only [show 2 - 1 = 1 by rfl, mul_one, pow_one]
      have hle_z : (∑ p ∈ S_mid, ((p : ℕ) : ℝ)⁻¹) ≤ Real.log (Real.log z) + c_mert := by
        calc (∑ p ∈ S_mid, ((p : ℕ) : ℝ)⁻¹)
            ≤ ∑ p ∈ S_z, ((p : ℕ) : ℝ)⁻¹ :=
              sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ by positivity
          _ = ∑ n ∈ Nat.primesLE ⌊z⌋₊, (n : ℝ)⁻¹ := sum_primesUpTo_inv_eq ⌊z⌋₊
          _ ≤ Real.log (Real.log z) + c_mert := hmert
      have hmul := mul_le_mul_of_nonneg_left hle_z hR0
      linarith
    · have hle2 : (∑ p ∈ S_mid, (((p : ℕ) : ℝ) ^ (r * (d - 1)))⁻¹) ≤ 2 :=
        sum_prime_pow_inv_le_two hrd2 S_mid
      have hmul := mul_le_mul_of_nonneg_left hle2 (pow_nonneg hR0 (d - 1))
      linarith [hhz_log, mul_nonneg (pow_nonneg hR0 (d - 1)) (add_nonneg hhz_log hc_mert_pos.le)]
  calc (uncoveredCount d r q R Y v : ℝ) - (uncoveredCount d r q R z v : ℝ)
      ≤ ∑ p ∈ S_mid, ((cosetWindowFinset d q R ((p : ℕ) ^ r) (a_p p)).card : ℝ) := hcard_sdiff
    _ ≤ ∑ p ∈ S_mid, ((2 : ℝ) ^ d * R ^ d * (((p : ℕ) : ℝ) ^ (d * r))⁻¹ +
          C_cap * R ^ (d - 1) * (((p : ℕ) : ℝ) ^ (r * (d - 1)))⁻¹ + C_cap) :=
        sum_le_sum fun p _ ↦ hterm_le p
    _ = (2 : ℝ) ^ d * R ^ d * (∑ p ∈ S_mid, (((p : ℕ) : ℝ) ^ (d * r))⁻¹) +
          C_cap * (R ^ (d - 1) * ∑ p ∈ S_mid, (((p : ℕ) : ℝ) ^ (r * (d - 1)))⁻¹) +
          C_cap * (S_mid.card : ℝ) := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        ring
    _ ≤ (2 : ℝ) ^ d * R ^ d * (2 * Y ^ (1 - ((d * r : ℕ) : ℝ))) +
          C_cap * (z + R ^ (d - 1) * (Real.log (Real.log z) + c_mert + 2)) + C_cap * z := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_left hsum1 (by positivity)
        · exact mul_le_mul_of_nonneg_left hsum2 hC_cap_pos.le
        · exact mul_le_mul_of_nonneg_left hmid_card hC_cap_pos.le

end PrimeTailAndEuler

/-! ### Proposition `prop:survivors-sharp`: Fixed-dimension uncovered-point rate -/

section SurvivorsSharp

/-- Monotonicity interpolation: if $U_u$ is antitone in the cutoff $u$ and both endpoints $U_Y, U_z$
lie within $B$ of $K$, then $U_u$ lies within $B$ of $K$ for every $u \in [Y, z]$. -/
theorem abs_uncoveredCount_sub_le_of_max_le {d r : ℕ} {q : ℝ≥0∞} {R Y u z K B : ℝ}
    (hYu : Y ≤ u) (huz : u ≤ z) {v : ModelSpace d r}
    (hmax : max |(uncoveredCount d r q R Y v : ℝ) - K|
      |(uncoveredCount d r q R z v : ℝ) - K| ≤ B) :
    |(uncoveredCount d r q R u v : ℝ) - K| ≤ B := by
  have hY := abs_le.mp ((le_max_left _ _).trans hmax)
  have hz := abs_le.mp ((le_max_right _ _).trans hmax)
  have hlo : (uncoveredCount d r q R z v : ℝ) ≤ (uncoveredCount d r q R u v : ℝ) := by
    exact_mod_cast uncoveredCount_anti_cutoff huz v
  have hhi : (uncoveredCount d r q R u v : ℝ) ≤ (uncoveredCount d r q R Y v : ℝ) := by
    exact_mod_cast uncoveredCount_anti_cutoff hYu v
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sharp_discrepancy_term_le {d : ℕ} (hd : 1 ≤ d) {R T u C_inter : ℝ}
    (hR0 : 0 < R) (hT_pos : 0 < T)
    (hexp_T : Real.exp T = R) (hexp_u : Real.exp u = T)
    (hu_126 : 126 ≤ u) (hu_Cinter : 6 * C_inter ≤ u) (h : ℕ)
    (hh1_le : ((h + 1 : ℕ) : ℝ) ≤ 4 * u) :
    C_inter * R ^ (d - 1) * (((h + 1 : ℕ) : ℝ) * (T ^ 4) ^ (h + 1)) ≤ R ^ d / T ^ 4 := by
  have hu0 : 0 ≤ u := by linarith
  have hRd_eq : R ^ (d - 1) * R = R ^ d := by
    conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  have hY_pow : (T ^ 4) ^ (h + 1) ≤ Real.exp (16 * u ^ 2) := by
    rw [← hexp_u, ← pow_mul, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hcast : ((4 * (h + 1) : ℕ) : ℝ) = 4 * ((h + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    nlinarith [hh1_le, hu0]
  have hh1_exp : ((h + 1 : ℕ) : ℝ) ≤ Real.exp (2 * u ^ 2) := by
    calc ((h + 1 : ℕ) : ℝ) ≤ 4 * u := hh1_le
      _ ≤ 2 * u ^ 2 + 1 := by nlinarith [hu_126]
      _ ≤ Real.exp (2 * u ^ 2) := Real.add_one_le_exp _
  have hT4_exp : T ^ 4 ≤ Real.exp (2 * u ^ 2) := by
    rw [← hexp_u, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; nlinarith [hu_126])
  have hCi_exp : C_inter ≤ Real.exp C_inter :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp C_inter)
  have hu3_exp : C_inter + 20 * u ^ 2 ≤ T := by
    have hexp3 := Real.pow_div_factorial_le_exp u hu0 3
    rw [hexp_u, show (Nat.factorial 3 : ℝ) = 6 by norm_num] at hexp3
    have h6 : 6 * (C_inter + 20 * u ^ 2) ≤ u ^ 3 := by
      have h1 : 6 * C_inter + 120 * u ^ 2 ≤ 126 * u ^ 2 := by nlinarith [hu_126, hu_Cinter]
      have h2 : 126 * u ^ 2 ≤ u ^ 3 := by
        rw [show u ^ 3 = u * u ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hu_126 (sq_nonneg u)
      linarith
    linarith
  have hprod_le_R : C_inter * (((h + 1 : ℕ) : ℝ) * (T ^ 4) ^ (h + 1)) * T ^ 4 ≤ R := by
    calc C_inter * (((h + 1 : ℕ) : ℝ) * (T ^ 4) ^ (h + 1)) * T ^ 4
        ≤ Real.exp C_inter * (Real.exp (2 * u ^ 2) * Real.exp (16 * u ^ 2)) *
            Real.exp (2 * u ^ 2) := by
          refine mul_le_mul (mul_le_mul hCi_exp
            (mul_le_mul hh1_exp hY_pow (by positivity) (Real.exp_pos _).le)
            (by positivity) (Real.exp_pos _).le) hT4_exp (pow_nonneg hT_pos.le 4)
            (by positivity)
      _ = Real.exp (C_inter + 20 * u ^ 2) := by
          simp only [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp T := Real.exp_le_exp.mpr hu3_exp
      _ = R := hexp_T
  rw [le_div_iff₀ (pow_pos hT_pos 4)]
  calc C_inter * R ^ (d - 1) * (((h + 1 : ℕ) : ℝ) * (T ^ 4) ^ (h + 1)) * T ^ 4
      = R ^ (d - 1) * (C_inter * (((h + 1 : ℕ) : ℝ) * (T ^ 4) ^ (h + 1)) * T ^ 4) := by ring
    _ ≤ R ^ (d - 1) * R := mul_le_mul_of_nonneg_left hprod_le_R (pow_nonneg hR0.le _)
    _ = R ^ d := hRd_eq

private lemma sharp_bonf_tail_le {σ T u : ℝ} {h : ℕ}
    (hσ_nn : 0 ≤ σ) (hσ_le2 : σ ≤ 2) (hexp_u : Real.exp u = T)
    (hu_exp4 : Real.exp 4 ≤ u) (hh1_ge : 2 * u + 1 ≤ ((h + 1 : ℕ) : ℝ)) :
    Real.exp σ * σ ^ (h + 1) / ((h + 1).factorial : ℝ) ≤ 1 / T ^ 4 := by
  have hh1_pos : (0 : ℝ) < ((h + 1 : ℕ) : ℝ) := by positivity
  have hfac_ge : (((h + 1 : ℕ) : ℝ) / Real.exp 1) ^ (h + 1) ≤ ((h + 1).factorial : ℝ) := by
    have hexp := Real.pow_div_factorial_le_exp ((h + 1 : ℕ) : ℝ) hh1_pos.le (h + 1)
    have hexp1 : Real.exp ((h + 1 : ℕ) : ℝ) = (Real.exp 1) ^ (h + 1) := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexp1, div_le_iff₀ (by positivity)] at hexp
    rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) _)]
    exact hexp.trans_eq (mul_comm _ _)
  have hratio_le : σ / (((h + 1 : ℕ) : ℝ) / Real.exp 1) ≤ Real.exp (-3) := by
    rw [div_div_eq_mul_div, div_le_iff₀ hh1_pos, Real.exp_neg]
    have hh1_exp4 : 2 * Real.exp 4 ≤ ((h + 1 : ℕ) : ℝ) := by linarith
    have hexp4 : Real.exp 4 = Real.exp 1 * Real.exp 3 := by
      rw [← Real.exp_add]; norm_num
    have h1 : σ * Real.exp 1 ≤ 2 * Real.exp 1 :=
      mul_le_mul_of_nonneg_right hσ_le2 (Real.exp_pos 1).le
    have h2 : 2 * Real.exp 1 * Real.exp 3 ≤ ((h + 1 : ℕ) : ℝ) := by linarith
    have h3 : (Real.exp 3)⁻¹ * (2 * Real.exp 1 * Real.exp 3) ≤
        (Real.exp 3)⁻¹ * ((h + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (Real.exp_pos 3).le)
    have hcancel : (Real.exp 3)⁻¹ * (2 * Real.exp 1 * Real.exp 3) = 2 * Real.exp 1 := by
      field_simp [(Real.exp_pos 3).ne']
    linarith
  have hpow_le : σ ^ (h + 1) / ((h + 1).factorial : ℝ) ≤ Real.exp (-3 * ((h + 1 : ℕ) : ℝ)) := by
    calc σ ^ (h + 1) / ((h + 1).factorial : ℝ)
        ≤ σ ^ (h + 1) / ((((h + 1 : ℕ) : ℝ) / Real.exp 1) ^ (h + 1)) :=
          div_le_div_of_nonneg_left (pow_nonneg hσ_nn _) (by positivity) hfac_ge
      _ = (σ / (((h + 1 : ℕ) : ℝ) / Real.exp 1)) ^ (h + 1) := (div_pow _ _ _).symm
      _ ≤ (Real.exp (-3)) ^ (h + 1) :=
          pow_le_pow_left₀ (by positivity) hratio_le (h + 1)
      _ = Real.exp (-3 * ((h + 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  calc Real.exp σ * σ ^ (h + 1) / ((h + 1).factorial : ℝ)
      = Real.exp σ * (σ ^ (h + 1) / ((h + 1).factorial : ℝ)) := by ring
    _ ≤ Real.exp 2 * Real.exp (-3 * ((h + 1 : ℕ) : ℝ)) :=
        mul_le_mul (Real.exp_le_exp.mpr hσ_le2) hpow_le (by positivity) (Real.exp_pos 2).le
    _ = Real.exp (2 - 3 * ((h + 1 : ℕ) : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(4 * u)) := Real.exp_le_exp.mpr (by linarith [Real.exp_pos 4])
    _ = 1 / T ^ 4 := by
        rw [Real.exp_neg, one_div, ← hexp_u, ← Real.exp_nat_mul]
        congr 2

private lemma sharp_mertens_term_le {d : ℕ} (hd : 1 ≤ d) {R T z c_mert : ℝ}
    (hR0 : 0 < R) (hT3 : 3 ≤ T) (hc_mert_pos : 0 < c_mert)
    (hexp_T : Real.exp T = R) (hT_720 : 720 * (c_mert + 4) ≤ T)
    (hz_pos : 0 < z) (hz_le_R2 : z ≤ R ^ 2) (hlogz_ge1 : 1 ≤ Real.log z) :
    R ^ (d - 1) * (Real.log (Real.log z) + c_mert + 2) ≤ R ^ d / T ^ 4 := by
  have hT_pos : 0 < T := by linarith
  have hRd_eq : R ^ (d - 1) * R = R ^ d := by
    conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  have hlogR : Real.log R = T := by rw [← hexp_T, Real.log_exp]
  have hlogz_le : Real.log z ≤ 2 * T := by
    calc Real.log z ≤ Real.log (R ^ 2) := Real.log_le_log hz_pos hz_le_R2
      _ = 2 * T := by rw [Real.log_pow, hlogR]; push_cast; ring
  have hloglogz_le : Real.log (Real.log z) ≤ 2 * T :=
    (Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Real.log z)).trans (by linarith)
  have hmert_T5 : (Real.log (Real.log z) + c_mert + 2) * T ^ 4 ≤ R := by
    have hexp6 := Real.pow_div_factorial_le_exp T hT_pos.le 6
    rw [hexp_T, show (Nat.factorial 6 : ℝ) = 720 by norm_num] at hexp6
    have hlin : Real.log (Real.log z) + c_mert + 2 ≤ (c_mert + 4) * T := by
      nlinarith [hloglogz_le, hT3, hc_mert_pos]
    calc (Real.log (Real.log z) + c_mert + 2) * T ^ 4
        ≤ (c_mert + 4) * T * T ^ 4 := mul_le_mul_of_nonneg_right hlin (pow_nonneg hT_pos.le 4)
      _ = T ^ 5 * (720 * (c_mert + 4)) / 720 := by ring
      _ ≤ T ^ 5 * T / 720 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hT_720 (pow_nonneg hT_pos.le 5)) (by norm_num)
      _ = T ^ 6 / 720 := by ring
      _ ≤ R := hexp6
  rw [le_div_iff₀ (pow_pos hT_pos 4)]
  calc R ^ (d - 1) * (Real.log (Real.log z) + c_mert + 2) * T ^ 4
      = R ^ (d - 1) * ((Real.log (Real.log z) + c_mert + 2) * T ^ 4) := by ring
    _ ≤ R ^ (d - 1) * R := mul_le_mul_of_nonneg_left hmert_T5 (pow_nonneg hR0.le _)
    _ = R ^ d := hRd_eq

/-- Sharp fixed-dimension uncovered-point count: for $d, r \ge 1$ with
$s = dr \ge 2$, there exist $R_0^\sharp(d, r) \ge 3$ and $C_1^\sharp(d, r) > 0$ such that for
all $R \ge R_0^\sharp(d, r)$ and $1 \le q \le \infty$, putting $Y = (\log R)^4$,
$z = (2R)^{1/r}$, and $N = N_{d,q}(R)$, one has $2 \le Y \le z$,
$\max(|U_Y - K^0_{d,r,q}(R)|, |U_z - K^0_{d,r,q}(R)|) \le C_1^\sharp(d, r) N / (\log N)^4$
for every family $v \in \Omega_{d,r}$, and
$|K_{d,r,q}(R) - K^0_{d,r,q}(R)| \le C_1^\sharp(d, r) N / (\log N)^4$. -/
theorem exists_survivors_sharp {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hdr : 2 ≤ d * r) :
    ∃ (R₀ C₁ : ℝ), 3 ≤ R₀ ∧ 0 < C₁ ∧
      ∀ {R : ℝ}, R₀ ≤ R → ∀ {q : ℝ≥0∞}, 1 ≤ q →
        let Y : ℝ := (Real.log R) ^ 4
        let z : ℝ := (2 * R) ^ (1 / (r : ℝ))
        let N : ℝ := (windowCount d q R : ℝ)
        (2 ≤ Y ∧ Y ≤ z) ∧
          (∀ v : ModelSpace d r,
            max |(uncoveredCount d r q R Y v : ℝ) - K0Const d r q R|
              |(uncoveredCount d r q R z v : ℝ) - K0Const d r q R| ≤
              C₁ * N / (Real.log N) ^ 4) ∧
          |(minUncoveredCount d r q R : ℝ) - K0Const d r q R| ≤ C₁ * N / (Real.log N) ^ 4 := by
  obtain ⟨R₁, c_d, _C_win, hR₁, hc_d_pos, _, hasymp⟩ := exists_windowCount_asymp hd
  obtain ⟨C_inter, hC_inter_pos, hinter⟩ := exists_abs_inter_sub_windowCount_mul_le hd r
  obtain ⟨C_cap, hC_cap_pos, hcap⟩ := exists_abs_cosetWindow_card_sub_le hd
  obtain ⟨c_mert, hc_mert_pos, hmert⟩ := exists_mertensSecondSum_le_log_log_add
  let U₀ : ℝ := max 126 (max (6 * C_inter) (Real.exp 4))
  let T₀ : ℝ := max (Real.exp U₀)
    (max (720 * (c_mert + 4)) (2 * (((4 * r + 1).factorial : ℕ) : ℝ)))
  let R₀ : ℝ := max R₁ (Real.exp T₀)
  let C₁ : ℝ := ((1 + (2 : ℝ) ^ (d + 1) + 3 * C_cap) / c_d + 3) * (3 * (d : ℝ)) ^ 4
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hs_real : (2 : ℝ) ≤ ((d * r : ℕ) : ℝ) := by exact_mod_cast hdr
  refine ⟨R₀, C₁, hR₁.trans (le_max_left _ _), by positivity, fun {R} hR {q} hq ↦ ?_⟩
  intro Y z N
  have hR_ge_R₁ : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR3 : 3 ≤ R := hR₁.trans hR_ge_R₁
  have hR0 : 0 < R := by linarith
  have hR_expT₀ : Real.exp T₀ ≤ R := (le_max_right _ _).trans hR
  set T : ℝ := Real.log R
  have hT_ge_T₀ : T₀ ≤ T := by
    simpa [T] using Real.log_le_log (Real.exp_pos T₀) hR_expT₀
  have hT_expU₀ : Real.exp U₀ ≤ T := (le_max_left _ _).trans hT_ge_T₀
  have hT_720 : 720 * (c_mert + 4) ≤ T :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hT_ge_T₀)
  have hT_fac : 2 * (((4 * r + 1).factorial : ℕ) : ℝ) ≤ T :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hT_ge_T₀)
  have hT_pos : 0 < T := (Real.exp_pos U₀).trans_le hT_expU₀
  have hexp_T : Real.exp T = R := Real.exp_log hR0
  set u : ℝ := Real.log T
  have hu_ge_U₀ : U₀ ≤ u := by
    simpa [u] using Real.log_le_log (Real.exp_pos U₀) hT_expU₀
  have hu_126 : 126 ≤ u := (le_max_left _ _).trans hu_ge_U₀
  have hu_Cinter : 6 * C_inter ≤ u :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hu_ge_U₀)
  have hu_exp4 : Real.exp 4 ≤ u :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hu_ge_U₀)
  have hexp_u : Real.exp u = T := Real.exp_log hT_pos
  have hT_ge3 : 3 ≤ T := by linarith
  have hY_eq : Y = T ^ 4 := rfl
  have hY2 : 2 ≤ Y := by
    rw [hY_eq]
    calc (2 : ℝ) ≤ 3 ^ 4 := by norm_num
      _ ≤ T ^ 4 := pow_le_pow_left₀ (by norm_num) hT_ge3 4
  have h2T4r_le_R : 2 * T ^ (4 * r) ≤ R := by
    have hfac_pos : (0 : ℝ) < (((4 * r + 1).factorial : ℕ) : ℝ) := by positivity
    have hexp_le := Real.pow_div_factorial_le_exp T hT_pos.le (4 * r + 1)
    rw [hexp_T] at hexp_le
    calc 2 * T ^ (4 * r)
        = T ^ (4 * r) * (2 * (((4 * r + 1).factorial : ℕ) : ℝ)) /
            (((4 * r + 1).factorial : ℕ) : ℝ) := by field_simp [hfac_pos.ne']
      _ ≤ T ^ (4 * r) * T / (((4 * r + 1).factorial : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hT_fac (pow_nonneg hT_pos.le _)) hfac_pos.le
      _ = T ^ (4 * r + 1) / (((4 * r + 1).factorial : ℕ) : ℝ) := by rw [pow_succ _ (4 * r)]
      _ ≤ R := hexp_le
  have hz_pos : 0 < z := Real.rpow_pos_of_pos (by linarith) _
  have hzr_eq : z ^ r = 2 * R := by
    dsimp only [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div_mul_cancel hr_pos.ne',
      Real.rpow_one]
  have hYz : Y ≤ z := by
    have hpow : Y ^ r ≤ z ^ r := by
      rw [hY_eq, ← pow_mul, hzr_eq]
      linarith [pow_nonneg hT_pos.le (4 * r)]
    exact (pow_le_pow_iff_left₀ (by linarith) hz_pos.le (by omega : r ≠ 0)).mp hpow
  have hz_mul_le_Rd : z * T ^ 4 ≤ R ^ d := by
    have hpow : (z * T ^ 4) ^ r ≤ (R ^ d) ^ r := by
      rw [mul_pow, hzr_eq, ← pow_mul, ← pow_mul]
      have hR_pow : R * R ≤ R ^ (d * r) := by
        conv_rhs => rw [show d * r = 1 + (d * r - 1) by omega, pow_add, pow_one]
        exact mul_le_mul_of_nonneg_left
          (calc R = R ^ 1 := (pow_one R).symm
            _ ≤ R ^ (d * r - 1) := pow_le_pow_right₀ (by linarith) (by omega))
          hR0.le
      calc 2 * R * T ^ (4 * r) = R * (2 * T ^ (4 * r)) := by ring
        _ ≤ R * R := mul_le_mul_of_nonneg_left h2T4r_le_R hR0.le
        _ ≤ R ^ (d * r) := hR_pow
    exact (pow_le_pow_iff_left₀ (by positivity) (pow_nonneg hR0.le d) (by omega)).mp hpow
  have hz_le_Rd_div : z ≤ R ^ d / T ^ 4 := (le_div_iff₀ (pow_pos hT_pos 4)).mpr hz_mul_le_Rd
  let j : ℕ := ⌈u⌉₊
  let h : ℕ := 2 * j
  have hj_lt : (j : ℝ) < u + 1 := Nat.ceil_lt_add_one (by linarith)
  have hj_ge : u ≤ (j : ℝ) := Nat.le_ceil u
  have hh1_le : ((h + 1 : ℕ) : ℝ) ≤ 4 * u := by
    have : ((h + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by simp [h]
    linarith
  have hh1_ge : 2 * u + 1 ≤ ((h + 1 : ℕ) : ℝ) := by
    have : ((h + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by simp [h]
    linarith
  have hdisc_le : C_inter * R ^ (d - 1) * (((h + 1 : ℕ) : ℝ) * Y ^ (h + 1)) ≤
      R ^ d / T ^ 4 :=
    sharp_discrepancy_term_le hd hR0 hT_pos hexp_T hexp_u hu_126 hu_Cinter h hh1_le
  let S_Y := primesUpTo ⌊Y⌋₊
  let f : Nat.Primes → ℝ := fun p ↦ (((p : ℕ) : ℝ) ^ (d * r))⁻¹
  let σ : ℝ := ∑ p ∈ S_Y, f p
  have hσ_nn : 0 ≤ σ := sum_nonneg fun _ _ ↦ by positivity
  have hσ_le2 : σ ≤ 2 := sum_prime_pow_inv_le_two hdr S_Y
  have htail_le : Real.exp σ * σ ^ (h + 1) / ((h + 1).factorial : ℝ) ≤ 1 / T ^ 4 :=
    sharp_bonf_tail_le hσ_nn hσ_le2 hexp_u hu_exp4 hh1_ge
  have hz_le_R2 : z ≤ R ^ 2 := by
    have hr1 : 1 / (r : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hr) hr_pos.le
    calc z = (2 * R) ^ (1 / (r : ℝ)) := rfl
      _ ≤ (2 * R) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hr1
      _ = 2 * R := Real.rpow_one _
      _ ≤ R ^ 2 := by nlinarith [hR3]
  have hT_le_Y : T ≤ Y := by
    rw [hY_eq]
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 4 := pow_le_pow_right₀ (by linarith) (by omega)
  have hexp1_le_z : Real.exp 1 ≤ z :=
    (Real.exp_le_exp.mpr ((by norm_num : (1 : ℝ) ≤ 126).trans (le_max_left _ _))).trans
      (hT_expU₀.trans (hT_le_Y.trans hYz))
  have hlogz_ge1 : 1 ≤ Real.log z := by
    simpa using Real.log_le_log (Real.exp_pos 1) hexp1_le_z
  have hhz_log : 0 ≤ Real.log (Real.log z) := Real.log_nonneg hlogz_ge1
  have hmert_Rd : R ^ (d - 1) * (Real.log (Real.log z) + c_mert + 2) ≤ R ^ d / T ^ 4 :=
    sharp_mertens_term_le hd hR0 hT_ge3 hc_mert_pos hexp_T hT_720 hz_pos hz_le_R2 hlogz_ge1
  have hY1 : 1 ≤ Y := by linarith
  have hYrpow_le : Y ^ (1 - ((d * r : ℕ) : ℝ)) ≤ 1 / T ^ 4 := by
    calc Y ^ (1 - ((d * r : ℕ) : ℝ))
        ≤ Y ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      _ = 1 / T ^ 4 := by rw [hY_eq, Real.rpow_neg_one, one_div]
  obtain ⟨hc_lo, _, _, hlog_lo, hlog_hi⟩ := hasymp hR_ge_R₁ hq
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  have hlogN_pos : 0 < Real.log N := hT_pos.trans_le hlog_lo
  have hRd_le_N : R ^ d ≤ N / c_d := (le_div_iff₀ hc_d_pos).mpr (by linarith)
  have hinv_log : 1 / T ^ 4 ≤ (3 * (d : ℝ)) ^ 4 / (Real.log N) ^ 4 := by
    rw [le_div_iff₀ (pow_pos hlogN_pos 4)]
    have hpow_hi : (Real.log N) ^ 4 ≤ (3 * (d : ℝ)) ^ 4 * T ^ 4 := by
      calc (Real.log N) ^ 4 ≤ (3 * (d : ℝ) * T) ^ 4 := pow_le_pow_left₀ hlogN_pos.le hlog_hi 4
        _ = (3 * (d : ℝ)) ^ 4 * T ^ 4 := mul_pow _ _ 4
    calc 1 / T ^ 4 * (Real.log N) ^ 4
        ≤ 1 / T ^ 4 * ((3 * (d : ℝ)) ^ 4 * T ^ 4) :=
          mul_le_mul_of_nonneg_left hpow_hi (by positivity)
      _ = (3 * (d : ℝ)) ^ 4 := by field_simp [hT_pos.ne']
  have hbound_v (v : ModelSpace d r) :
      max |(uncoveredCount d r q R Y v : ℝ) - K0Const d r q R|
        |(uncoveredCount d r q R z v : ℝ) - K0Const d r q R| ≤ C₁ * N / (Real.log N) ^ 4 := by
    have hbonf := uncovered_bonferroni_bound (R := R) (v := v) hY1
      (fun J ↦ hinter hq (by linarith : 1 ≤ R) v J) (by positivity) j
    have heuler := euler_prod_tail_bounds hdr hY1
    have hUY_alpha : |(uncoveredCount d r q R Y v : ℝ) - N * ∏ p ∈ S_Y, (1 - f p)| ≤
        R ^ d / T ^ 4 + N / T ^ 4 := by
      have hN_tail : N * (Real.exp σ * σ ^ (h + 1) / ((h + 1).factorial : ℝ)) ≤ N / T ^ 4 := by
        calc N * (Real.exp σ * σ ^ (h + 1) / ((h + 1).factorial : ℝ))
            ≤ N * (1 / T ^ 4) := mul_le_mul_of_nonneg_left htail_le hN_nn
          _ = N / T ^ 4 := by ring
      exact hbonf.trans (add_le_add hdisc_le hN_tail)
    have halpha_K0 : |N * ∏ p ∈ S_Y, (1 - f p) - K0Const d r q R| ≤ 2 * N / T ^ 4 := by
      rw [K0Const_def, div_eq_mul_inv, ← mul_sub, abs_mul, abs_of_nonneg hN_nn,
        abs_of_nonneg heuler.1]
      calc N * ((∏ p ∈ S_Y, (1 - f p)) - (zetaReal ((d * r : ℕ) : ℝ))⁻¹)
          ≤ N * (2 * Y ^ (1 - ((d * r : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left heuler.2 hN_nn
        _ ≤ N * (2 * (1 / T ^ 4)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hYrpow_le zero_le_two) hN_nn
        _ = 2 * N / T ^ 4 := by ring
    have hUY_K0 : |(uncoveredCount d r q R Y v : ℝ) - K0Const d r q R| ≤
        R ^ d / T ^ 4 + 3 * N / T ^ 4 := by
      have htri := abs_sub_le (uncoveredCount d r q R Y v : ℝ) (N * ∏ p ∈ S_Y, (1 - f p))
        (K0Const d r q R)
      linarith [show N / T ^ 4 + 2 * N / T ^ 4 = 3 * N / T ^ 4 by ring]
    have hinterm := intermediate_primes_loss_le hd hr hdr hq hR0.le hY2 hYz hhz_log
      hC_cap_pos hc_mert_pos (fun m hm a ↦ hcap q hq R hR0.le m hm a)
      (hmert z (hY2.trans hYz)) v
    have hdiff_YZ : (uncoveredCount d r q R Y v : ℝ) - (uncoveredCount d r q R z v : ℝ) ≤
        ((2 : ℝ) ^ (d + 1) + 3 * C_cap) * (R ^ d / T ^ 4) := by
      have h1 : (2 : ℝ) ^ d * R ^ d * (2 * Y ^ (1 - ((d * r : ℕ) : ℝ))) ≤
          (2 : ℝ) ^ (d + 1) * (R ^ d / T ^ 4) := by
        calc (2 : ℝ) ^ d * R ^ d * (2 * Y ^ (1 - ((d * r : ℕ) : ℝ)))
            ≤ (2 : ℝ) ^ d * R ^ d * (2 * (1 / T ^ 4)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYrpow_le zero_le_two)
                (by positivity)
          _ = (2 : ℝ) ^ (d + 1) * (R ^ d / T ^ 4) := by rw [pow_succ]; ring
      have h2 : C_cap * (z + R ^ (d - 1) * (Real.log (Real.log z) + c_mert + 2)) ≤
          2 * C_cap * (R ^ d / T ^ 4) := by
        calc C_cap * (z + R ^ (d - 1) * (Real.log (Real.log z) + c_mert + 2))
            ≤ C_cap * (R ^ d / T ^ 4 + R ^ d / T ^ 4) :=
              mul_le_mul_of_nonneg_left (add_le_add hz_le_Rd_div hmert_Rd) hC_cap_pos.le
          _ = 2 * C_cap * (R ^ d / T ^ 4) := by ring
      have h3 : C_cap * z ≤ C_cap * (R ^ d / T ^ 4) :=
        mul_le_mul_of_nonneg_left hz_le_Rd_div hC_cap_pos.le
      linarith [hinterm.2]
    let E_R : ℝ := ((1 + (2 : ℝ) ^ (d + 1) + 3 * C_cap) * R ^ d + 3 * N) * (1 / T ^ 4)
    have hER_eq : E_R = R ^ d / T ^ 4 + ((2 : ℝ) ^ (d + 1) + 3 * C_cap) * (R ^ d / T ^ 4) +
        3 * N / T ^ 4 := by dsimp only [E_R]; ring
    have hUY_ER : |(uncoveredCount d r q R Y v : ℝ) - K0Const d r q R| ≤ E_R := by
      have hnn : 0 ≤ ((2 : ℝ) ^ (d + 1) + 3 * C_cap) * (R ^ d / T ^ 4) := by positivity
      linarith [hER_eq]
    have hUz_ER : |(uncoveredCount d r q R z v : ℝ) - K0Const d r q R| ≤ E_R := by
      have htri : |(uncoveredCount d r q R z v : ℝ) - K0Const d r q R| ≤
          |(uncoveredCount d r q R Y v : ℝ) - K0Const d r q R| +
            ((uncoveredCount d r q R Y v : ℝ) - (uncoveredCount d r q R z v : ℝ)) := by
        have h := abs_sub_le (uncoveredCount d r q R z v : ℝ)
          (uncoveredCount d r q R Y v : ℝ) (K0Const d r q R)
        rw [abs_sub_comm (uncoveredCount d r q R z v : ℝ) (uncoveredCount d r q R Y v : ℝ),
          abs_of_nonneg hinterm.1] at h
        linarith
      linarith [hER_eq]
    have hER_le : E_R ≤ C₁ * N / (Real.log N) ^ 4 := by
      have hcoef : (1 + (2 : ℝ) ^ (d + 1) + 3 * C_cap) * R ^ d + 3 * N ≤
          ((1 + (2 : ℝ) ^ (d + 1) + 3 * C_cap) / c_d + 3) * N := by
        have hmul := mul_le_mul_of_nonneg_left hRd_le_N
          (by positivity : 0 ≤ 1 + (2 : ℝ) ^ (d + 1) + 3 * C_cap)
        linarith [show (1 + (2 : ℝ) ^ (d + 1) + 3 * C_cap) * (N / c_d) =
          ((1 + (2 : ℝ) ^ (d + 1) + 3 * C_cap) / c_d) * N by ring]
      calc E_R ≤ (((1 + (2 : ℝ) ^ (d + 1) + 3 * C_cap) / c_d + 3) * N) *
              ((3 * (d : ℝ)) ^ 4 / (Real.log N) ^ 4) :=
            mul_le_mul hcoef hinv_log (by positivity) (by positivity)
        _ = C₁ * N / (Real.log N) ^ 4 := by dsimp only [C₁]; ring
    exact (max_le hUY_ER hUz_ER).trans hER_le
  refine ⟨⟨hY2, hYz⟩, hbound_v, ?_⟩
  obtain ⟨v₀, hv₀⟩ := exists_uncoveredCount_eq_minUncoveredCount d r q R
  rw [← hv₀]
  exact (le_max_right _ _).trans (hbound_v v₀)

end SurvivorsSharp

end Papers.arxiv_2609_25457
