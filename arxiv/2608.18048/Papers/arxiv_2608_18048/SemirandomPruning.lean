module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Andrew D. Lin, "An
   Approximate Cauchy-Schwarz Inequality and Improved Bounds for Sherali-Adams Refutation of
   Semirandom CSPs", arXiv:2608.18048v1, https://arxiv.org/abs/2608.18048. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18048.KikuchiMatrices
import Papers.arxiv_2608_18048.ReadKChernoff

/-!
# Semirandom Kikuchi Matrix Pruning (Lemma 4.13)

This module formalizes Lemma 4.13 of `arXiv:2608.18048v1` under standard
Lean axioms: given an odd-$k$ ($k \ge 3$) semirandom $k$-XOR instance with
$|\mathcal{H}| \ge n^{k/2 + \delta}$, a regular partition $P$, and the two degree-regularity
bounds, deterministically peeling the all-ones partitioned Kikuchi matrix $A'_P(\psi^{\mathbf{1}})$
at threshold $6 n^{3\delta/2}$ yields a principal submatrix $A(\psi)$ that with high probability
simultaneously satisfies:

1. Deleted $\ell_1$ mass $\le 30 n^{-\delta/2} \sum_{i,j}
|\mathcal{H}_i^{(j)}|(|\mathcal{H}_i^{(j)}| - 1)$,
2. At least $n^\delta$ nonzero entries in every surviving row,
3. At least $\frac{1}{3}$ as many nonzero entries in every surviving row as in
$A(\psi^{\mathbf{1}})$,
4. Entrywise bound $|A(\psi)_{u, v}| \le 4 k n^{\delta/4} \sqrt{\log n}$.

## Main declarations

- `partKikuchiSupportDeg`, `exists_semirandom_pruned_submatrix`.

## Source correspondence

- `main.tex` (`arXiv:2608.18048v1`):
  - Section 4.3 & Appendix A, Lemma 4.13 (lines 634–648, 755–763):
    `partKikuchiSupportDeg`, `exists_semirandom_pruned_submatrix`.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_18048

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-- Number of nonzero entries in row `u` of the zero-padded submatrix of `A'_P(ψ¹)` on `keep`
(the diagonal entry `M(ψ)_{u, u}` in the proof of Lemma 4.8). -/
def partKikuchiSupportDeg {n k : ℕ} [NeZero k] (H : Finset (Fin k → Fin n))
    (P : RegularPartition H) (keep : Finset (PairIdx n k)) (u : PairIdx n k) : ℕ :=
  (keep.filter fun v ↦
    zeroPadSubmatrix keep (partKikuchiMatrix H P (allOnesSigns H)) u v ≠ 0).card

/-- Definitional characterization of `partKikuchiSupportDeg`. -/
lemma partKikuchiSupportDeg_eq {n k : ℕ} [NeZero k] (H : Finset (Fin k → Fin n))
    (P : RegularPartition H) (keep : Finset (PairIdx n k)) (u : PairIdx n k) :
    partKikuchiSupportDeg H P keep u =
      (keep.filter fun v ↦
        zeroPadSubmatrix keep (partKikuchiMatrix H P (allOnesSigns H)) u v ≠ 0).card := by
  unfold partKikuchiSupportDeg; rfl

private lemma partKikuchi_slice_term_le_two {n k : ℕ} [NeZero k]
    (H : Finset (Fin k → Fin n)) (P : RegularPartition H) (u v : PairIdx n k) (i : Fin n) :
    (∑ j : Fin (P.numParts i),
      (zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple u.1 v.1 i) *
         zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple u.2 v.2 i) +
       zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple v.1 u.1 i) *
         zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple v.2 u.2 i))) ≤ 2 := by
  have h1 : (∑ j : Fin (P.numParts i),
      zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple u.1 v.1 i) *
        zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple u.2 v.2 i)) ≤ 1 := by
    by_cases hex : ∃ j₀ : Fin (P.numParts i), joinOddTuple u.1 v.1 i ∈ P.part i j₀
    · obtain ⟨j₀, hj₀⟩ := hex
      rw [Finset.sum_eq_single j₀]
      · simp only [zeroExtendSigns_def]; split_ifs <;> norm_num
      · intro j _ hne
        have hnot : joinOddTuple u.1 v.1 i ∉ P.part i j :=
          Finset.disjoint_left.mp (P.pairwiseDisjoint i (Set.mem_univ j₀) (Set.mem_univ j)
            (Ne.symm hne)) hj₀
        simp [zeroExtendSigns_def, hnot]
      · intro hm; exact absurd (Finset.mem_univ j₀) hm
    · push Not at hex
      rw [Finset.sum_eq_zero fun j _ ↦ by simp [zeroExtendSigns_def, hex j]]
      norm_num
  have h2 : (∑ j : Fin (P.numParts i),
      zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple v.1 u.1 i) *
        zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple v.2 u.2 i)) ≤ 1 := by
    by_cases hex : ∃ j₀ : Fin (P.numParts i), joinOddTuple v.1 u.1 i ∈ P.part i j₀
    · obtain ⟨j₀, hj₀⟩ := hex
      rw [Finset.sum_eq_single j₀]
      · simp only [zeroExtendSigns_def]; split_ifs <;> norm_num
      · intro j _ hne
        have hnot : joinOddTuple v.1 u.1 i ∉ P.part i j :=
          Finset.disjoint_left.mp (P.pairwiseDisjoint i (Set.mem_univ j₀) (Set.mem_univ j)
            (Ne.symm hne)) hj₀
        simp [zeroExtendSigns_def, hnot]
      · intro hm; exact absurd (Finset.mem_univ j₀) hm
    · push Not at hex
      rw [Finset.sum_eq_zero fun j _ ↦ by simp [zeroExtendSigns_def, hex j]]
      norm_num
  rw [Finset.sum_add_distrib]
  linarith

lemma partKikuchi_allOnes_entry_le {n k : ℕ} [NeZero k] (hk : Odd k)
    {H : Finset (Fin k → Fin n)} (P : RegularPartition H) {δ : ℝ}
    (hdeg2 : ∀ (S₁ T₁ : Fin ((k - 1) / 2) → Fin n),
      ((H.filter fun U ↦ ∃ i : Fin n, U = joinOddTuple S₁ T₁ i).card : ℝ) ≤
        (n : ℝ) ^ (δ / 2))
    (u v : PairIdx n k) :
    partKikuchiMatrix H P (allOnesSigns H) u v ≤ 2 * (n : ℝ) ^ (δ / 2) := by
  rw [partKikuchiMatrix_allOnes_eq, partKikuchiMatrix_apply]
  split_ifs
  · positivity
  · have hsum_le : ∀ (S₁ T₁ : Fin ((k - 1) / 2) → Fin n),
        (∑ i : Fin n, ∑ j : Fin (P.numParts i),
          zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple S₁ T₁ i) *
            zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple u.2 v.2 i)) ≤
        (n : ℝ) ^ (δ / 2) := fun S₁ T₁ ↦ by
      -- Only indices `i` with `joinOddTuple S₁ T₁ i ∈ H` contribute!
      have hsub : ∀ i : Fin n,
          (∑ j : Fin (P.numParts i),
            zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple S₁ T₁ i) *
              zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple u.2 v.2 i)) ≤
          if joinOddTuple S₁ T₁ i ∈ H then 1 else 0 := fun i ↦ by
        by_cases hmem : joinOddTuple S₁ T₁ i ∈ H
        · simp only [hmem, ↓reduceIte]
          by_cases hex : ∃ j₀ : Fin (P.numParts i), joinOddTuple S₁ T₁ i ∈ P.part i j₀
          · obtain ⟨j₀, hj₀⟩ := hex
            rw [Finset.sum_eq_single j₀]
            · simp only [zeroExtendSigns_def]; split_ifs <;> norm_num
            · intro j _ hne
              have hnot : joinOddTuple S₁ T₁ i ∉ P.part i j :=
                Finset.disjoint_left.mp (P.pairwiseDisjoint i (Set.mem_univ j₀) (Set.mem_univ j)
                  (Ne.symm hne)) hj₀
              simp [zeroExtendSigns_def, hnot]
            · intro hm; exact absurd (Finset.mem_univ j₀) hm
          · push Not at hex
            rw [Finset.sum_eq_zero fun j _ ↦ by simp [zeroExtendSigns_def, hex j]]
            norm_num
        · simp only [hmem, ↓reduceIte]
          refine le_of_eq (Finset.sum_eq_zero fun j _ ↦ ?_)
          have hnot : joinOddTuple S₁ T₁ i ∉ P.part i j := fun h ↦ hmem (P.part_subset i j h)
          simp [zeroExtendSigns_def, hnot]
      have hcard_eq : (Finset.univ.filter fun i : Fin n ↦ joinOddTuple S₁ T₁ i ∈ H).card =
          (H.filter fun U ↦ ∃ i : Fin n, U = joinOddTuple S₁ T₁ i).card := by
        refine Finset.card_bij (fun i _ ↦ joinOddTuple S₁ T₁ i) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, ⟨i, rfl⟩⟩
        · intro i₁ _ i₂ _ heq
          have h := congrArg (joinOddTupleEquiv hk).symm heq
          simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at h
          exact h.2.2
        · intro U hU
          obtain ⟨hUH, i, rfl⟩ := Finset.mem_filter.mp hU
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hUH⟩, rfl⟩
      calc (∑ i : Fin n, _)
          ≤ ∑ i : Fin n, (if joinOddTuple S₁ T₁ i ∈ H then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun i _ ↦ hsub i
        _ = ((Finset.univ.filter fun i : Fin n ↦ joinOddTuple S₁ T₁ i ∈ H).card : ℝ) := by
            simp
        _ = ((H.filter fun U ↦ ∃ i : Fin n, U = joinOddTuple S₁ T₁ i).card : ℝ) := by
            rw [hcard_eq]
        _ ≤ (n : ℝ) ^ (δ / 2) := hdeg2 S₁ T₁
    -- Apply symmetrically to the two terms of the sum:
    have hfirst := hsum_le u.1 v.1
    have hsecond : (∑ i : Fin n, ∑ j : Fin (P.numParts i),
        zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple v.1 u.1 i) *
          zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple v.2 u.2 i)) ≤
        (n : ℝ) ^ (δ / 2) := by
      have hsub : ∀ i : Fin n,
          (∑ j : Fin (P.numParts i),
            zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple v.1 u.1 i) *
              zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple v.2 u.2 i)) ≤
          if joinOddTuple v.1 u.1 i ∈ H then 1 else 0 := fun i ↦ by
        by_cases hmem : joinOddTuple v.1 u.1 i ∈ H
        · simp only [hmem, ↓reduceIte]
          by_cases hex : ∃ j₀ : Fin (P.numParts i), joinOddTuple v.1 u.1 i ∈ P.part i j₀
          · obtain ⟨j₀, hj₀⟩ := hex
            rw [Finset.sum_eq_single j₀]
            · simp only [zeroExtendSigns_def]; split_ifs <;> norm_num
            · intro j _ hne
              have hnot : joinOddTuple v.1 u.1 i ∉ P.part i j :=
                Finset.disjoint_left.mp (P.pairwiseDisjoint i (Set.mem_univ j₀) (Set.mem_univ j)
                  (Ne.symm hne)) hj₀
              simp [zeroExtendSigns_def, hnot]
            · intro hm; exact absurd (Finset.mem_univ j₀) hm
          · push Not at hex
            rw [Finset.sum_eq_zero fun j _ ↦ by simp [zeroExtendSigns_def, hex j]]
            norm_num
        · simp only [hmem, ↓reduceIte]
          refine le_of_eq (Finset.sum_eq_zero fun j _ ↦ ?_)
          have hnot : joinOddTuple v.1 u.1 i ∉ P.part i j := fun h ↦ hmem (P.part_subset i j h)
          simp [zeroExtendSigns_def, hnot]
      have hcard_eq : (Finset.univ.filter fun i : Fin n ↦ joinOddTuple v.1 u.1 i ∈ H).card =
          (H.filter fun U ↦ ∃ i : Fin n, U = joinOddTuple v.1 u.1 i).card := by
        refine Finset.card_bij (fun i _ ↦ joinOddTuple v.1 u.1 i) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, ⟨i, rfl⟩⟩
        · intro i₁ _ i₂ _ heq
          have h := congrArg (joinOddTupleEquiv hk).symm heq
          simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at h
          exact h.2.2
        · intro U hU
          obtain ⟨hUH, i, rfl⟩ := Finset.mem_filter.mp hU
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hUH⟩, rfl⟩
      calc (∑ i : Fin n, _)
          ≤ ∑ i : Fin n, (if joinOddTuple v.1 u.1 i ∈ H then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun i _ ↦ hsub i
        _ = ((Finset.univ.filter fun i : Fin n ↦ joinOddTuple v.1 u.1 i ∈ H).card : ℝ) := by
            simp
        _ = ((H.filter fun U ↦ ∃ i : Fin n, U = joinOddTuple v.1 u.1 i).card : ℝ) := by
            rw [hcard_eq]
        _ ≤ (n : ℝ) ^ (δ / 2) := hdeg2 v.1 u.1
    simp_rw [Finset.sum_add_distrib]
    linarith

private lemma sum_parts_choose_ge {n k : ℕ} [NeZero k] (hn : 0 < n) {H : Finset (Fin k → Fin n)}
    (P : RegularPartition H) {δ : ℝ} (hk3 : 3 ≤ k) (_hδ0 : 0 ≤ δ)
    (hH : (n : ℝ) ^ ((k : ℝ) / 2 + δ) ≤ (H.card : ℝ))
    (hn_half : (10 : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) + δ)) :
    (2 / 5 : ℝ) * (n : ℝ) ^ ((k - 1 : ℕ) + 2 * δ) ≤
      ∑ i : Fin n, ∑ j : Fin (P.numParts i),
        ((P.part i j).card : ℝ) * (((P.part i j).card : ℝ) - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsum_card :
      (∑ i : Fin n, ∑ j : Fin (P.numParts i), ((P.part i j).card : ℝ)) = (H.card : ℝ) := by
    have hnat : (∑ i : Fin n, ∑ j : Fin (P.numParts i), (P.part i j).card) = H.card := by
      simp_rw [P.sum_card_parts, sum_card_lastCoordSlice]
    exact_mod_cast hnat
  let N : ℕ := ∑ i : Fin n, P.numParts i
  have hN_le : (N : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast P.sum_numParts_le
  have hcs : (H.card : ℝ) ^ 2 ≤
      (N : ℝ) * ∑ i : Fin n, ∑ j : Fin (P.numParts i), ((P.part i j).card : ℝ) ^ 2 := by
    let s : Finset (Σ i : Fin n, Fin (P.numParts i)) := Finset.univ
    have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ ↦ (1 : ℝ))
      (fun p ↦ ((P.part p.1 p.2).card : ℝ))
    have hsq := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    simpa [s, N, Fintype.card_sigma, Fintype.sum_sigma, hsum_card] using hsq
  have hsum_sq_ge : (H.card : ℝ) ^ 2 / (2 * (n : ℝ)) ≤
      ∑ i : Fin n, ∑ j : Fin (P.numParts i), ((P.part i j).card : ℝ) ^ 2 := by
    by_cases hN0 : N = 0
    · have hH0 : (H.card : ℝ) = 0 := by
        have h0 : (N : ℝ) = 0 := by exact_mod_cast hN0
        rw [h0, zero_mul] at hcs
        nlinarith [sq_nonneg (H.card : ℝ)]
      rw [hH0, zero_pow two_ne_zero, zero_div]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      calc (H.card : ℝ) ^ 2 / (2 * (n : ℝ))
          ≤ (H.card : ℝ) ^ 2 / (N : ℝ) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hN_pos hN_le
        _ ≤ ∑ i : Fin n, ∑ j : Fin (P.numParts i), ((P.part i j).card : ℝ) ^ 2 :=
            (div_le_iff₀ hN_pos).mpr (by linarith)
  have hpair_eq :
      (∑ i : Fin n, ∑ j : Fin (P.numParts i),
          ((P.part i j).card : ℝ) * (((P.part i j).card : ℝ) - 1)) =
      (∑ i : Fin n, ∑ j : Fin (P.numParts i), ((P.part i j).card : ℝ) ^ 2) - (H.card : ℝ) := by
    simp_rw [mul_sub, mul_one, ← sq, Finset.sum_sub_distrib]
    rw [hsum_card]
  have hH_ge_10n : 10 * (n : ℝ) ≤ (H.card : ℝ) := by
    have hpow : (n : ℝ) ^ ((k : ℝ) / 2 + δ) =
        (n : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ ((1 / 2 : ℝ) + δ) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have h1_ge : (n : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) - 1) / 2) := by
      have hk1 : (1 : ℝ) ≤ ((k : ℝ) - 1) / 2 := by
        have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        linarith
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ (((k : ℝ) - 1) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hk1
    calc 10 * (n : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ ((1 / 2 : ℝ) + δ) := by
          nlinarith
      _ = (n : ℝ) ^ ((k : ℝ) / 2 + δ) := hpow.symm
      _ ≤ (H.card : ℝ) := hH
  have hH2_ge : (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) + 2 * δ) ≤ (H.card : ℝ) ^ 2 / (n : ℝ) := by
    have hsq : ((n : ℝ) ^ ((k : ℝ) / 2 + δ)) ^ 2 ≤ (H.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hH 2
    have hpow_sq : ((n : ℝ) ^ ((k : ℝ) / 2 + δ)) ^ 2 / (n : ℝ) =
        (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) + 2 * δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_sub_one hn_pos.ne']
      congr 1
      have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [hk_sub]; push_cast; ring
    rw [← hpow_sq]
    exact div_le_div_of_nonneg_right hsq hn_pos.le
  rw [hpair_eq]
  have hfrac : (2 / 5 : ℝ) * ((H.card : ℝ) ^ 2 / (n : ℝ)) ≤
      (H.card : ℝ) ^ 2 / (2 * (n : ℝ)) - (H.card : ℝ) := by
    have hmul : (H.card : ℝ) ≤ (1 / 10 : ℝ) * ((H.card : ℝ) ^ 2 / (n : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hn_pos]
      have := mul_le_mul_of_nonneg_right hH_ge_10n (Nat.cast_nonneg H.card)
      linarith
    have hhalf : (H.card : ℝ) ^ 2 / (2 * (n : ℝ)) = (1 / 2 : ℝ) * ((H.card : ℝ) ^ 2 / (n : ℝ)) := by
      ring
    linarith
  linarith [hsum_sq_ge, hfrac, hH2_ge]

private lemma semirandom_pruned_entry_tail {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {n k : ℕ} [NeZero k] (hk : Odd k) (hk3 : 3 ≤ k) (hn2 : 2 ≤ n)
    {H : Finset (Fin k → Fin n)} (P : RegularPartition H) {b : Ω → (Fin k → Fin n) → ℝ}
    (hSR : IsSemirandomKXOR P_meas H b) {δ : ℝ}
    (hdeg2 : ∀ (S₁ T₁ : Fin ((k - 1) / 2) → Fin n),
      ((H.filter fun U ↦ ∃ i : Fin n, U = joinOddTuple S₁ T₁ i).card : ℝ) ≤
        (n : ℝ) ^ (δ / 2))
    (keep : Finset (PairIdx n k)) :
    P_meas.real {ω | ¬ ∀ u v : PairIdx n k,
      |zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v| ≤
        4 * (k : ℝ) * (n : ℝ) ^ (δ / 4) * Real.sqrt (Real.log (n : ℝ))} ≤
      1 / (n : ℝ) ^ 2 := by
  classical
  obtain ⟨hProb, hIndep_b, hLaw_b⟩ := (isSemirandomKXOR_def P_meas H b).mp hSR
  have : IsProbabilityMeasure P_meas := hProb
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by positivity
  let A1 : Matrix (PairIdx n k) (PairIdx n k) ℝ := partKikuchiMatrix H P (allOnesSigns H)
  have hA1_entry : ∀ u v : PairIdx n k, A1 u v ≤ 2 * (n : ℝ) ^ (δ / 2) :=
    partKikuchi_allOnes_entry_le hk P hdeg2
  let t0 : ℝ := 4 * (k : ℝ) * (n : ℝ) ^ (δ / 4) * Real.sqrt (Real.log (n : ℝ))
  have hsub_u : {ω | ¬ ∀ u v : PairIdx n k,
        |zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v| ≤ t0} ⊆
      ⋃ p : PairIdx n k × PairIdx n k,
        {ω | t0 < |partKikuchiMatrix H P (b ω) p.1 p.2|} := by
    intro ω hω
    push Not at hω
    obtain ⟨u, v, huv⟩ := hω
    refine Set.mem_iUnion.mpr ⟨(u, v), ?_⟩
    dsimp only [Set.mem_ofPred_eq]
    have hle : |zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v| ≤
        |partKikuchiMatrix H P (b ω) u v| := by
      simp only [zeroPadSubmatrix_apply]; split_ifs <;> simp [abs_nonneg]
    linarith
  have hper_uv : ∀ u v : PairIdx n k,
      P_meas.real {ω | t0 < |partKikuchiMatrix H P (b ω) u v|} ≤ 1 / (n : ℝ) ^ (2 * k) := by
    intro u v
    by_cases hdiag : u.1 = u.2 ∧ v.1 = v.2
    · have h0 : ∀ ω, partKikuchiMatrix H P (b ω) u v = 0 := fun ω ↦ by
        simp [partKikuchiMatrix_apply, hdiag]
      have hmt : {ω | t0 < |partKikuchiMatrix H P (b ω) u v|} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, h0, abs_zero, Set.mem_empty_iff_false, iff_false,
          not_lt]; positivity
      rw [hmt, measureReal_empty]; positivity
    · -- Write `partKikuchiMatrix H P (b ω) u v = ∑ i : Fin n, X i ω` with independent `X i`.
      let X : Fin n → Ω → ℝ := fun i ω ↦
        ∑ j : Fin (P.numParts i),
          (zeroExtendSigns (P.part i j) (b ω) (joinOddTuple u.1 v.1 i) *
             zeroExtendSigns (P.part i j) (b ω) (joinOddTuple u.2 v.2 i) +
           zeroExtendSigns (P.part i j) (b ω) (joinOddTuple v.1 u.1 i) *
             zeroExtendSigns (P.part i j) (b ω) (joinOddTuple v.2 u.2 i))
      let a : Fin n → ℝ := fun i ↦
        ∑ j : Fin (P.numParts i),
          (zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple u.1 v.1 i) *
             zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple u.2 v.2 i) +
           zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple v.1 u.1 i) *
             zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple v.2 u.2 i))
      have hX_sum : ∀ ω, partKikuchiMatrix H P (b ω) u v = ∑ i : Fin n, X i ω := fun ω ↦ by
        simp [partKikuchiMatrix_apply, hdiag, X]
      have ha_sum : A1 u v = ∑ i : Fin n, a i := by
        simp [A1, partKikuchiMatrix_allOnes_eq, partKikuchiMatrix_apply, hdiag, a]
      have ha_Icc : ∀ i ∈ (Finset.univ : Finset (Fin n)), a i ∈ Set.Icc (0 : ℝ) 2 := fun i _ ↦
        ⟨Finset.sum_nonneg fun j _ ↦ by
            simp only [zeroExtendSigns_def]; split_ifs <;> norm_num,
         partKikuchi_slice_term_le_two H P u v i⟩
      have hblock : iIndepFun (fun i : Fin n ↦ fun ω ↦ X i ω) P_meas := by
        let S_i : Fin n → Finset ↥H := fun i ↦
          Finset.univ.filter fun U : ↥H ↦ lastCoord U.1 = i
        have hdisj : Pairwise fun i₁ i₂ : Fin n ↦ Disjoint (S_i i₁) (S_i i₂) := by
          intro i₁ i₂ hne
          refine Finset.disjoint_left.mpr fun U h₁ h₂ ↦ hne ?_
          exact ((Finset.mem_filter.mp h₁).2).symm.trans (Finset.mem_filter.mp h₂).2
        let φ_i : ∀ i : Fin n, (↥(S_i i) → ℝ) → ℝ := fun i f ↦
          ∑ j : Fin (P.numParts i),
            ((if h₁ : joinOddTuple u.1 v.1 i ∈ P.part i j then
                f ⟨⟨joinOddTuple u.1 v.1 i, P.part_subset i j h₁⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, lastCoord_joinOddTuple hk _ _ _⟩⟩
              else 0) *
             (if h₂ : joinOddTuple u.2 v.2 i ∈ P.part i j then
                f ⟨⟨joinOddTuple u.2 v.2 i, P.part_subset i j h₂⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, lastCoord_joinOddTuple hk _ _ _⟩⟩
              else 0) +
             (if h₃ : joinOddTuple v.1 u.1 i ∈ P.part i j then
                f ⟨⟨joinOddTuple v.1 u.1 i, P.part_subset i j h₃⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, lastCoord_joinOddTuple hk _ _ _⟩⟩
              else 0) *
             (if h₄ : joinOddTuple v.2 u.2 i ∈ P.part i j then
                f ⟨⟨joinOddTuple v.2 u.2 i, P.part_subset i j h₄⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, lastCoord_joinOddTuple hk _ _ _⟩⟩
              else 0))
        have hφ_meas : ∀ i : Fin n, Measurable (φ_i i) := fun i ↦
          Finset.measurable_sum Finset.univ fun j _ ↦ by
            have hm_dite : ∀ (p : Prop) [Decidable p] (g : p → (↥(S_i i) → ℝ) → ℝ),
                (∀ hp : p, Measurable (g hp)) →
                Measurable (fun f : ↥(S_i i) → ℝ ↦ if hp : p then g hp f else 0) :=
              fun p _ g hg ↦ by
                by_cases hp : p
                · simp only [hp, ↓reduceDIte]; exact hg hp
                · simp only [hp, ↓reduceDIte]; exact measurable_const
            exact ((hm_dite _ _ fun _ ↦ measurable_pi_apply _).mul
              (hm_dite _ _ fun _ ↦ measurable_pi_apply _)).add
              ((hm_dite _ _ fun _ ↦ measurable_pi_apply _).mul
              (hm_dite _ _ fun _ ↦ measurable_pi_apply _))
        have hX_eq : ∀ i : Fin n, X i = fun ω ↦ φ_i i (fun s ↦ b ω s.1.1) := fun i ↦ by
          funext ω
          dsimp only [X, φ_i]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [zeroExtendSigns_def]
        have hind_raw := iIndepFun_block_comp
          (fun U : ↥H ↦ (hLaw_b U.1 U.2).aemeasurable) hIndep_b S_i hdisj φ_i hφ_meas
        simpa [hX_eq] using hind_raw
      have hX_meas : ∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (X i) P_meas := fun i _ ↦ by
        dsimp only [X]
        have hsum := Finset.aemeasurable_sum (Finset.univ : Finset (Fin (P.numParts i)))
          fun j _ ↦ show AEMeasurable (fun ω ↦
              zeroExtendSigns (P.part i j) (b ω) (joinOddTuple u.1 v.1 i) *
                zeroExtendSigns (P.part i j) (b ω) (joinOddTuple u.2 v.2 i) +
              zeroExtendSigns (P.part i j) (b ω) (joinOddTuple v.1 u.1 i) *
                zeroExtendSigns (P.part i j) (b ω) (joinOddTuple v.2 u.2 i)) P_meas from by
            have hze : ∀ U : Fin k → Fin n,
                AEMeasurable (fun ω ↦ zeroExtendSigns (P.part i j) (b ω) U) P_meas := fun U ↦ by
              by_cases hU : U ∈ P.part i j
              · simpa [zeroExtendSigns_def, hU] using
                  (hLaw_b U (P.part_subset i j hU)).aemeasurable
              · simp only [zeroExtendSigns_def, hU, ↓reduceIte]
                exact aemeasurable_const
            exact ((hze _).mul (hze _)).add ((hze _).mul (hze _))
        convert hsum using 1; ext ω; simp
      have hX_bdd : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂P_meas, |X i ω| ≤ a i := by
        intro i _
        filter_upwards [(Filter.eventually_all_finset H).mpr fun U hU ↦ hSR.ae_eq_one_or_neg_one hU]
          with ω hω
        have hb_abs : ∀ U ∈ H, |b ω U| ≤ 1 := fun U hU ↦ by
          rcases hω U hU with h | h <;> simp [h]
        dsimp only [X, a]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · simp only [zeroExtendSigns_def]
          split_ifs with h₁ h₂
          · rw [abs_mul, mul_one]
            nlinarith [abs_nonneg (b ω (joinOddTuple u.1 v.1 i)),
              hb_abs _ (P.part_subset i j h₁), hb_abs _ (P.part_subset i j h₂)]
          · simp
          · simp
          · simp
        · simp only [zeroExtendSigns_def]
          split_ifs with h₁ h₂
          · rw [abs_mul, mul_one]
            nlinarith [abs_nonneg (b ω (joinOddTuple v.1 u.1 i)),
              hb_abs _ (P.part_subset i j h₁), hb_abs _ (P.part_subset i j h₂)]
          · simp
          · simp
          · simp
      have hX_mean : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, X i ω ∂P_meas = 0 := by
        intro i _
        have hne_fwd : joinOddTuple u.1 v.1 i ≠ joinOddTuple u.2 v.2 i := fun heq ↦ by
          have h := congrArg (joinOddTupleEquiv hk).symm heq
          simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at h
          exact hdiag ⟨h.1, h.2.1⟩
        have hne_rev : joinOddTuple v.1 u.1 i ≠ joinOddTuple v.2 u.2 i := fun heq ↦ by
          have h := congrArg (joinOddTupleEquiv hk).symm heq
          simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at h
          exact hdiag ⟨h.2.1, h.1⟩
        have hint_pair : ∀ (U₁ U₂ : Fin k → Fin n) (j : Fin (P.numParts i)),
            U₁ ≠ U₂ →
            Integrable (fun ω ↦ zeroExtendSigns (P.part i j) (b ω) U₁ *
              zeroExtendSigns (P.part i j) (b ω) U₂) P_meas ∧
            ∫ ω, zeroExtendSigns (P.part i j) (b ω) U₁ *
              zeroExtendSigns (P.part i j) (b ω) U₂ ∂P_meas = 0 := fun U₁ U₂ j hne ↦ by
          by_cases h1 : U₁ ∈ P.part i j
          · by_cases h2 : U₂ ∈ P.part i j
            · simp only [zeroExtendSigns_def, h1, h2, ↓reduceIte]
              have hlaw := hasLaw_rademacher_mul_of_ne hIndep_b
                (fun U : ↥H ↦ hLaw_b U.1 U.2)
                (u₁ := ⟨U₁, P.part_subset i j h1⟩) (u₂ := ⟨U₂, P.part_subset i j h2⟩)
                (by intro heq; exact hne (congrArg Subtype.val heq))
              have hint : Integrable (fun ω ↦ b ω U₁ * b ω U₂) P_meas := by
                refine Integrable.of_bound hlaw.aemeasurable.aestronglyMeasurable 1 ?_
                filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hlaw.map_eq]
                  with ω hω
                rcases hω with h | h <;> simp [h]
              have h0 : ∫ ω, b ω U₁ * b ω U₂ ∂P_meas = 0 := by
                rw [show (fun ω ↦ b ω U₁ * b ω U₂) = id ∘ (fun ω ↦ b ω U₁ * b ω U₂) from rfl,
                  hlaw.integral_comp aemeasurable_id.aestronglyMeasurable,
                  integral_rademacherMeasure]
                norm_num
              exact ⟨hint, h0⟩
            · simp [zeroExtendSigns_def, h2]
          · simp [zeroExtendSigns_def, h1]
        dsimp only [X]
        have hint_j : ∀ j : Fin (P.numParts i), Integrable (fun ω ↦
            zeroExtendSigns (P.part i j) (b ω) (joinOddTuple u.1 v.1 i) *
              zeroExtendSigns (P.part i j) (b ω) (joinOddTuple u.2 v.2 i) +
            zeroExtendSigns (P.part i j) (b ω) (joinOddTuple v.1 u.1 i) *
              zeroExtendSigns (P.part i j) (b ω) (joinOddTuple v.2 u.2 i)) P_meas := fun j ↦
          (hint_pair _ _ j hne_fwd).1.add (hint_pair _ _ j hne_rev).1
        rw [integral_finsetSum _ fun j _ ↦ hint_j j]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [integral_add (hint_pair _ _ j hne_fwd).1 (hint_pair _ _ j hne_rev).1,
          (hint_pair _ _ j hne_fwd).2, (hint_pair _ _ j hne_rev).2, add_zero]
      have hhoeff := measureReal_abs_sum_ge_le_of_indep_centered_abs_le_two
        (I := (Finset.univ : Finset (Fin n))) (X := X) (a := a)
        (hblock.precomp (g := (Subtype.val : ↥(Finset.univ : Finset (Fin n)) → Fin n))
          Subtype.val_injective)
        hX_meas ha_Icc hX_bdd hX_mean (t := t0) (by positivity)
      have hA_le : ∑ i : Fin n, a i ≤ 2 * (n : ℝ) ^ (δ / 2) := by
        rw [← ha_sum]; exact hA1_entry u v
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      have ht0_sq : t0 ^ 2 = 16 * (k : ℝ) ^ 2 * (n : ℝ) ^ (δ / 2) * Real.log (n : ℝ) := by
        dsimp only [t0]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlog_pos.le,
          ← Real.rpow_natCast ((n : ℝ) ^ (δ / 4)) 2, ← Real.rpow_mul hn_rpos.le,
          show δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 by push_cast; ring]
        ring
      have hsum_a_nn : 0 ≤ ∑ i : Fin n, a i :=
        Finset.sum_nonneg fun i _ ↦ (ha_Icc i (Finset.mem_univ i)).1
      rcases hsum_a_nn.eq_or_lt with hA0 | hA_pos
      · have ha_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ (ha_Icc i hi).1).mp hA0.symm
        have hX_zero : ∀ᵐ ω ∂P_meas, ∑ i : Fin n, X i ω = 0 := by
          filter_upwards [(Filter.eventually_all_finset (Finset.univ : Finset (Fin n))).mpr hX_bdd]
            with ω hω
          exact Finset.sum_eq_zero fun i _ ↦
            abs_nonpos_iff.mp (ha_zero i (Finset.mem_univ i) ▸ hω i (Finset.mem_univ i))
        have hzero_set : P_meas {ω | t0 < |partKikuchiMatrix H P (b ω) u v|} = 0 := by
          refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hX_zero)
          change ¬ ∑ i : Fin n, X i ω = 0
          intro hsum0
          dsimp only [Set.mem_ofPred_eq] at hω
          rw [hX_sum ω, hsum0, abs_zero] at hω
          linarith [show (0 : ℝ) ≤ t0 by positivity]
        rw [measureReal_def, hzero_set, ENNReal.toReal_zero]; positivity
      · have hexp_le : -t0 ^ 2 / (4 * ∑ i : Fin n, a i) ≤
            -((2 * k + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
          have h1 : -t0 ^ 2 / (4 * ∑ i : Fin n, a i) ≤
              -t0 ^ 2 / (4 * (2 * (n : ℝ) ^ (δ / 2))) := by
            simpa only [neg_div] using neg_le_neg
              (div_le_div_of_nonneg_left (sq_nonneg t0) (by positivity) (by linarith))
          have h2 : -t0 ^ 2 / (4 * (2 * (n : ℝ) ^ (δ / 2))) =
              -(2 * (k : ℝ) ^ 2) * Real.log (n : ℝ) := by
            rw [ht0_sq]; field_simp [(by positivity : (n : ℝ) ^ (δ / 2) ≠ 0)]; ring
          have h3 : (2 * k + 1 : ℕ) ≤ 2 * k ^ 2 := by nlinarith
          have h4 : -(2 * (k : ℝ) ^ 2) * Real.log (n : ℝ) ≤
              -((2 * k + 1 : ℕ) : ℝ) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right (neg_le_neg (by exact_mod_cast h3)) hlog_pos.le
          linarith
        have hexp_nat : Real.exp (-((2 * k + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) =
            ((n : ℝ) ^ (2 * k + 1))⁻¹ := by
          rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_rpos]
        calc P_meas.real {ω | t0 < |partKikuchiMatrix H P (b ω) u v|}
            ≤ P_meas.real {ω | t0 ≤ |∑ i : Fin n, X i ω|} :=
              measureReal_mono fun ω (hω : t0 < _) ↦ by
                change t0 ≤ |∑ i : Fin n, X i ω|
                rw [← hX_sum ω]; exact le_of_lt hω
          _ ≤ 2 * Real.exp (-t0 ^ 2 / (4 * ∑ i : Fin n, a i)) := hhoeff
          _ ≤ 2 * Real.exp (-((2 * k + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two
          _ = 2 / ((n : ℝ) ^ (2 * k) * (n : ℝ)) := by rw [hexp_nat, pow_succ, div_eq_mul_inv]
          _ ≤ (n : ℝ) / ((n : ℝ) ^ (2 * k) * (n : ℝ)) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hn2) (by positivity)
          _ = 1 / (n : ℝ) ^ (2 * k) := by field_simp [hn_rpos.ne']
  have hcard_prod : (Fintype.card (PairIdx n k × PairIdx n k) : ℝ) = (n : ℝ) ^ (2 * k - 2) := by
    have hc : Fintype.card (PairIdx n k) = n ^ (k - 1) := by
      rw [Fintype.card_congr (pairIdxEquivTuple hk), Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin]
    rw [Fintype.card_prod, hc, ← pow_add]
    have h2k : (k - 1) + (k - 1) = 2 * k - 2 := by omega
    rw [h2k]; exact_mod_cast rfl
  calc P_meas.real {ω | ¬ ∀ u v : PairIdx n k,
          |zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v| ≤ t0}
      ≤ P_meas.real (⋃ p : PairIdx n k × PairIdx n k,
          {ω | t0 < |partKikuchiMatrix H P (b ω) p.1 p.2|}) := measureReal_mono hsub_u
    _ ≤ ∑ p : PairIdx n k × PairIdx n k,
          P_meas.real {ω | t0 < |partKikuchiMatrix H P (b ω) p.1 p.2|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _p : PairIdx n k × PairIdx n k, (1 / (n : ℝ) ^ (2 * k)) :=
        Finset.sum_le_sum fun p _ ↦ hper_uv p.1 p.2
    _ = (n : ℝ) ^ (2 * k - 2) * (1 / (n : ℝ) ^ (2 * k)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_prod]
    _ = 1 / (n : ℝ) ^ 2 := by
        have hpow : (n : ℝ) ^ (2 * k) = (n : ℝ) ^ (2 * k - 2) * (n : ℝ) ^ 2 := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; field_simp [hn_rpos.ne']

private lemma semirandom_pruned_entry_zero_le_half {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} {n k : ℕ} [NeZero k] (hk : Odd k)
    {H : Finset (Fin k → Fin n)} (P : RegularPartition H) {b : Ω → (Fin k → Fin n) → ℝ}
    (hSR : IsSemirandomKXOR P_meas H b) (u_pt v : PairIdx n k)
    (hvA1 : partKikuchiMatrix H P (allOnesSigns H) u_pt v ≠ 0) :
    P_meas.real {ω | partKikuchiMatrix H P (b ω) u_pt v = 0} ≤ 1 / 2 := by
  classical
  obtain ⟨hProb, hIndep_b, hLaw_b⟩ := (isSemirandomKXOR_def P_meas H b).mp hSR
  have : IsProbabilityMeasure P_meas := hProb
  have hdiag : ¬ (u_pt.1 = u_pt.2 ∧ v.1 = v.2) := fun hd ↦ hvA1 (by
    simp [partKikuchiMatrix_apply, hd])
  have hex_ij : ∃ (i₀ : Fin n) (j₀ : Fin (P.numParts i₀)),
      (joinOddTuple u_pt.1 v.1 i₀ ∈ P.part i₀ j₀ ∧ joinOddTuple u_pt.2 v.2 i₀ ∈ P.part i₀ j₀) ∨
      (joinOddTuple v.1 u_pt.1 i₀ ∈ P.part i₀ j₀ ∧
        joinOddTuple v.2 u_pt.2 i₀ ∈ P.part i₀ j₀) := by
    by_contra hnone
    push Not at hnone
    apply hvA1
    rw [partKikuchiMatrix_allOnes_eq]
    simp only [partKikuchiMatrix_apply, hdiag, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have h1 : ¬ (joinOddTuple u_pt.1 v.1 i ∈ P.part i j ∧
        joinOddTuple u_pt.2 v.2 i ∈ P.part i j) := fun h ↦ (hnone i j).1 h.1 h.2
    have h2 : ¬ (joinOddTuple v.1 u_pt.1 i ∈ P.part i j ∧
        joinOddTuple v.2 u_pt.2 i ∈ P.part i j) := fun h ↦ (hnone i j).2 h.1 h.2
    have hz1 : zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple u_pt.1 v.1 i) *
        zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple u_pt.2 v.2 i) = 0 := by
      by_cases ha : joinOddTuple u_pt.1 v.1 i ∈ P.part i j
      · have hb : joinOddTuple u_pt.2 v.2 i ∉ P.part i j := fun hb ↦ h1 ⟨ha, hb⟩
        simp [ha, hb]
      · simp [zeroExtendSigns_def, ha]
    have hz2 : zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple v.1 u_pt.1 i) *
        zeroExtendSigns (P.part i j) (fun _ ↦ 1) (joinOddTuple v.2 u_pt.2 i) = 0 := by
      by_cases hc : joinOddTuple v.1 u_pt.1 i ∈ P.part i j
      · have hd' : joinOddTuple v.2 u_pt.2 i ∉ P.part i j := fun hd' ↦ h2 ⟨hc, hd'⟩
        simp [hc, hd']
      · simp [zeroExtendSigns_def, hc]
    rw [hz1, hz2, add_zero]
  obtain ⟨i₀, j₀, hpair₀⟩ := hex_ij
  -- Split `A(ψ)_{u, v} = X₀ + V` where `X₀` uses slice `i₀` and `V` uses slices `i ≠ i₀`.
  let X₀ : Ω → ℝ := fun ω ↦
    ∑ j : Fin (P.numParts i₀),
      (zeroExtendSigns (P.part i₀ j) (b ω) (joinOddTuple u_pt.1 v.1 i₀) *
         zeroExtendSigns (P.part i₀ j) (b ω) (joinOddTuple u_pt.2 v.2 i₀) +
       zeroExtendSigns (P.part i₀ j) (b ω) (joinOddTuple v.1 u_pt.1 i₀) *
         zeroExtendSigns (P.part i₀ j) (b ω) (joinOddTuple v.2 u_pt.2 i₀))
  let V₀ : Ω → ℝ := fun ω ↦
    ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin (P.numParts i),
      (zeroExtendSigns (P.part i j) (b ω) (joinOddTuple u_pt.1 v.1 i) *
         zeroExtendSigns (P.part i j) (b ω) (joinOddTuple u_pt.2 v.2 i) +
       zeroExtendSigns (P.part i j) (b ω) (joinOddTuple v.1 u_pt.1 i) *
         zeroExtendSigns (P.part i j) (b ω) (joinOddTuple v.2 u_pt.2 i))
  have hsum_XV : ∀ ω, partKikuchiMatrix H P (b ω) u_pt v = X₀ ω + V₀ ω := fun ω ↦ by
    simp only [partKikuchiMatrix_apply, hdiag, ↓reduceIte, X₀, V₀]
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
  -- Show `X₀` is independent of `V₀` via disjoint slices of `H`:
  let S₀ : Finset ↥H := Finset.univ.filter fun U : ↥H ↦ lastCoord U.1 = i₀
  let S₁ : Finset ↥H := Finset.univ.filter fun U : ↥H ↦ lastCoord U.1 ≠ i₀
  have hdisj01 : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun U h0 h1 ↦
    (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
  have hX0_V0_indep : IndepFun X₀ V₀ P_meas := by
    have hind_sets := hIndep_b.indepFun_finset₀ S₀ S₁ hdisj01
      fun U : ↥H ↦ (hLaw_b U.1 U.2).aemeasurable
    let φ₀ : (↥S₀ → ℝ) → ℝ := fun f ↦
      ∑ j : Fin (P.numParts i₀),
        ((if h₁ : joinOddTuple u_pt.1 v.1 i₀ ∈ P.part i₀ j then
            f ⟨⟨_, P.part_subset i₀ j h₁⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, lastCoord_joinOddTuple hk _ _ _⟩⟩
          else 0) *
         (if h₂ : joinOddTuple u_pt.2 v.2 i₀ ∈ P.part i₀ j then
            f ⟨⟨_, P.part_subset i₀ j h₂⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, lastCoord_joinOddTuple hk _ _ _⟩⟩
          else 0) +
         (if h₃ : joinOddTuple v.1 u_pt.1 i₀ ∈ P.part i₀ j then
            f ⟨⟨_, P.part_subset i₀ j h₃⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, lastCoord_joinOddTuple hk _ _ _⟩⟩
          else 0) *
         (if h₄ : joinOddTuple v.2 u_pt.2 i₀ ∈ P.part i₀ j then
            f ⟨⟨_, P.part_subset i₀ j h₄⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, lastCoord_joinOddTuple hk _ _ _⟩⟩
          else 0))
    let φ₁ : (↥S₁ → ℝ) → ℝ := fun f ↦
      ∑ i : Fin n, if hi : i ≠ i₀ then ∑ j : Fin (P.numParts i),
        ((if h₁ : joinOddTuple u_pt.1 v.1 i ∈ P.part i j then
            f ⟨⟨_, P.part_subset i j h₁⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [lastCoord_joinOddTuple hk]; exact hi⟩⟩
          else 0) *
         (if h₂ : joinOddTuple u_pt.2 v.2 i ∈ P.part i j then
            f ⟨⟨_, P.part_subset i j h₂⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [lastCoord_joinOddTuple hk]; exact hi⟩⟩
          else 0) +
         (if h₃ : joinOddTuple v.1 u_pt.1 i ∈ P.part i j then
            f ⟨⟨_, P.part_subset i j h₃⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [lastCoord_joinOddTuple hk]; exact hi⟩⟩
          else 0) *
         (if h₄ : joinOddTuple v.2 u_pt.2 i ∈ P.part i j then
            f ⟨⟨_, P.part_subset i j h₄⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [lastCoord_joinOddTuple hk]; exact hi⟩⟩
          else 0)) else 0
    have hφ0_m : Measurable φ₀ :=
      Finset.measurable_sum Finset.univ fun j _ ↦ by
        have hm_dite : ∀ (p : Prop) [Decidable p] (g : p → (↥S₀ → ℝ) → ℝ),
            (∀ hp : p, Measurable (g hp)) →
            Measurable (fun f : ↥S₀ → ℝ ↦ if hp : p then g hp f else 0) :=
          fun p _ g hg ↦ by
            by_cases hp : p
            · simp only [hp, ↓reduceDIte]; exact hg hp
            · simp only [hp, ↓reduceDIte]; exact measurable_const
        exact ((hm_dite _ _ fun _ ↦ measurable_pi_apply _).mul
          (hm_dite _ _ fun _ ↦ measurable_pi_apply _)).add
          ((hm_dite _ _ fun _ ↦ measurable_pi_apply _).mul
          (hm_dite _ _ fun _ ↦ measurable_pi_apply _))
    have hφ1_m : Measurable φ₁ :=
      Finset.measurable_sum Finset.univ fun i _ ↦ by
        have hm_dite : ∀ (p : Prop) [Decidable p] (g : p → (↥S₁ → ℝ) → ℝ),
            (∀ hp : p, Measurable (g hp)) →
            Measurable (fun f : ↥S₁ → ℝ ↦ if hp : p then g hp f else 0) :=
          fun p _ g hg ↦ by
            by_cases hp : p
            · simp only [hp, ↓reduceDIte]; exact hg hp
            · simp only [hp, ↓reduceDIte]; exact measurable_const
        exact hm_dite (i ≠ i₀) _ fun _ ↦
          Finset.measurable_sum Finset.univ fun j _ ↦
            ((hm_dite _ _ fun _ ↦ measurable_pi_apply _).mul
              (hm_dite _ _ fun _ ↦ measurable_pi_apply _)).add
              ((hm_dite _ _ fun _ ↦ measurable_pi_apply _).mul
              (hm_dite _ _ fun _ ↦ measurable_pi_apply _))
    have hX0_eq : X₀ = fun ω ↦ φ₀ (fun s ↦ b ω s.1.1) := by
      funext ω; dsimp only [X₀, φ₀]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [zeroExtendSigns_def]
    have hV0_eq : V₀ = fun ω ↦ φ₁ (fun s ↦ b ω s.1.1) := by
      funext ω; dsimp only [V₀, φ₁]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [ne_eq, not_true_eq_false, ↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp only [hne, not_false_eq_true, ↓reduceDIte]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [zeroExtendSigns_def]
    rw [hX0_eq, hV0_eq]
    exact hind_sets.comp hφ0_m hφ1_m
  have hX0_meas : AEMeasurable X₀ P_meas := by
    dsimp only [X₀]
    have hsum := Finset.aemeasurable_sum (Finset.univ : Finset (Fin (P.numParts i₀)))
      fun j _ ↦ show AEMeasurable (fun ω ↦
          zeroExtendSigns (P.part i₀ j) (b ω) (joinOddTuple u_pt.1 v.1 i₀) *
            zeroExtendSigns (P.part i₀ j) (b ω) (joinOddTuple u_pt.2 v.2 i₀) +
          zeroExtendSigns (P.part i₀ j) (b ω) (joinOddTuple v.1 u_pt.1 i₀) *
            zeroExtendSigns (P.part i₀ j) (b ω) (joinOddTuple v.2 u_pt.2 i₀)) P_meas from by
        have hze : ∀ U : Fin k → Fin n,
            AEMeasurable (fun ω ↦ zeroExtendSigns (P.part i₀ j) (b ω) U) P_meas := fun U ↦ by
          by_cases hU : U ∈ P.part i₀ j
          · simpa [zeroExtendSigns_def, hU] using
              (hLaw_b U (P.part_subset i₀ j hU)).aemeasurable
          · simp only [zeroExtendSigns_def, hU, ↓reduceIte]
            exact aemeasurable_const
        exact ((hze _).mul (hze _)).add ((hze _).mul (hze _))
    convert hsum using 1; ext ω; simp
  have hV0_meas : AEMeasurable V₀ P_meas := by
    dsimp only [V₀]
    have hsum := Finset.aemeasurable_sum (Finset.univ.erase i₀) fun i _ ↦
      Finset.aemeasurable_sum (Finset.univ : Finset (Fin (P.numParts i)))
        fun j _ ↦ show AEMeasurable (fun ω ↦
            zeroExtendSigns (P.part i j) (b ω) (joinOddTuple u_pt.1 v.1 i) *
              zeroExtendSigns (P.part i j) (b ω) (joinOddTuple u_pt.2 v.2 i) +
            zeroExtendSigns (P.part i j) (b ω) (joinOddTuple v.1 u_pt.1 i) *
              zeroExtendSigns (P.part i j) (b ω) (joinOddTuple v.2 u_pt.2 i)) P_meas from by
          have hze : ∀ U : Fin k → Fin n,
              AEMeasurable (fun ω ↦ zeroExtendSigns (P.part i j) (b ω) U) P_meas := fun U ↦ by
            by_cases hU : U ∈ P.part i j
            · simpa [zeroExtendSigns_def, hU] using
                (hLaw_b U (P.part_subset i j hU)).aemeasurable
            · simp only [zeroExtendSigns_def, hU, ↓reduceIte]
              exact aemeasurable_const
          exact ((hze _).mul (hze _)).add ((hze _).mul (hze _))
    convert hsum using 1; ext ω; simp
  -- Show `P_meas.real {ω | X₀ ω = c} ≤ 1 / 2` for every `c : ℝ`!
  have hX0_atom : ∀ c : ℝ, P_meas.real {ω | X₀ ω = c} ≤ 1 / 2 := by
    intro c
    have hne_fwd : joinOddTuple u_pt.1 v.1 i₀ ≠ joinOddTuple u_pt.2 v.2 i₀ := fun heq ↦ by
      have h := congrArg (joinOddTupleEquiv hk).symm heq
      simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at h
      exact hdiag ⟨h.1, h.2.1⟩
    have hne_rev : joinOddTuple v.1 u_pt.1 i₀ ≠ joinOddTuple v.2 u_pt.2 i₀ := fun heq ↦ by
      have h := congrArg (joinOddTupleEquiv hk).symm heq
      simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at h
      exact hdiag ⟨h.2.1, h.1⟩
    have hfwd_simp : ∀ ω, (∑ j : Fin (P.numParts i₀),
        zeroExtendSigns (P.part i₀ j) (b ω) (joinOddTuple u_pt.1 v.1 i₀) *
          zeroExtendSigns (P.part i₀ j) (b ω) (joinOddTuple u_pt.2 v.2 i₀)) =
        if ∃ j, joinOddTuple u_pt.1 v.1 i₀ ∈ P.part i₀ j ∧
            joinOddTuple u_pt.2 v.2 i₀ ∈ P.part i₀ j then
          b ω (joinOddTuple u_pt.1 v.1 i₀) * b ω (joinOddTuple u_pt.2 v.2 i₀)
        else 0 := fun ω ↦ by
      split_ifs with hex
      · obtain ⟨j₁, hj₁⟩ := hex
        rw [Finset.sum_eq_single j₁]
        · simp [hj₁.1, hj₁.2]
        · intro j _ hne
          have hnot : joinOddTuple u_pt.1 v.1 i₀ ∉ P.part i₀ j :=
            Finset.disjoint_left.mp (P.pairwiseDisjoint i₀ (Set.mem_univ j₁) (Set.mem_univ j)
              (Ne.symm hne)) hj₁.1
          simp [zeroExtendSigns_def, hnot]
        · intro hm; exact absurd (Finset.mem_univ j₁) hm
      · push Not at hex
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases h1 : joinOddTuple u_pt.1 v.1 i₀ ∈ P.part i₀ j
        · simp [h1, hex j h1]
        · simp [zeroExtendSigns_def, h1]
    have hrev_simp : ∀ ω, (∑ j : Fin (P.numParts i₀),
        zeroExtendSigns (P.part i₀ j) (b ω) (joinOddTuple v.1 u_pt.1 i₀) *
          zeroExtendSigns (P.part i₀ j) (b ω) (joinOddTuple v.2 u_pt.2 i₀)) =
        if ∃ j, joinOddTuple v.1 u_pt.1 i₀ ∈ P.part i₀ j ∧
            joinOddTuple v.2 u_pt.2 i₀ ∈ P.part i₀ j then
          b ω (joinOddTuple v.1 u_pt.1 i₀) * b ω (joinOddTuple v.2 u_pt.2 i₀)
        else 0 := fun ω ↦ by
      split_ifs with hex
      · obtain ⟨j₁, hj₁⟩ := hex
        rw [Finset.sum_eq_single j₁]
        · simp [hj₁.1, hj₁.2]
        · intro j _ hne
          have hnot : joinOddTuple v.1 u_pt.1 i₀ ∉ P.part i₀ j :=
            Finset.disjoint_left.mp (P.pairwiseDisjoint i₀ (Set.mem_univ j₁) (Set.mem_univ j)
              (Ne.symm hne)) hj₁.1
          simp [zeroExtendSigns_def, hnot]
        · intro hm; exact absurd (Finset.mem_univ j₁) hm
      · push Not at hex
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases h1 : joinOddTuple v.1 u_pt.1 i₀ ∈ P.part i₀ j
        · simp [h1, hex j h1]
        · simp [zeroExtendSigns_def, h1]
    have hX0_split : ∀ ω, X₀ ω =
        (if ∃ j, joinOddTuple u_pt.1 v.1 i₀ ∈ P.part i₀ j ∧
            joinOddTuple u_pt.2 v.2 i₀ ∈ P.part i₀ j then
          b ω (joinOddTuple u_pt.1 v.1 i₀) * b ω (joinOddTuple u_pt.2 v.2 i₀)
        else 0) +
        (if ∃ j, joinOddTuple v.1 u_pt.1 i₀ ∈ P.part i₀ j ∧
            joinOddTuple v.2 u_pt.2 i₀ ∈ P.part i₀ j then
          b ω (joinOddTuple v.1 u_pt.1 i₀) * b ω (joinOddTuple v.2 u_pt.2 i₀)
        else 0) := fun ω ↦ by
      dsimp only [X₀]; rw [Finset.sum_add_distrib, hfwd_simp, hrev_simp]
    by_cases hf : ∃ j, joinOddTuple u_pt.1 v.1 i₀ ∈ P.part i₀ j ∧
        joinOddTuple u_pt.2 v.2 i₀ ∈ P.part i₀ j
    · by_cases hr : ∃ j, joinOddTuple v.1 u_pt.1 i₀ ∈ P.part i₀ j ∧
          joinOddTuple v.2 u_pt.2 i₀ ∈ P.part i₀ j
      · obtain ⟨j₁, hj₁⟩ := hf
        obtain ⟨j₂, hj₂⟩ := hr
        have hX_eq : ∀ ω, X₀ ω =
            b ω (joinOddTuple u_pt.1 v.1 i₀) * b ω (joinOddTuple u_pt.2 v.2 i₀) +
            b ω (joinOddTuple v.1 u_pt.1 i₀) * b ω (joinOddTuple v.2 u_pt.2 i₀) := fun ω ↦ by
          have hf' : ∃ j, joinOddTuple u_pt.1 v.1 i₀ ∈ P.part i₀ j ∧
              joinOddTuple u_pt.2 v.2 i₀ ∈ P.part i₀ j := ⟨j₁, hj₁⟩
          have hr' : ∃ j, joinOddTuple v.1 u_pt.1 i₀ ∈ P.part i₀ j ∧
              joinOddTuple v.2 u_pt.2 i₀ ∈ P.part i₀ j := ⟨j₂, hj₂⟩
          simp only [hX0_split ω, hf', hr', ↓reduceIte]
        simp_rw [hX_eq]
        exact measureReal_rademacher_pair_mul_add_eq_le_half hIndep_b
          (fun U : ↥H ↦ hLaw_b U.1 U.2)
          (u₁ := ⟨_, P.part_subset i₀ j₁ hj₁.1⟩) (u₂ := ⟨_, P.part_subset i₀ j₁ hj₁.2⟩)
          (u₃ := ⟨_, P.part_subset i₀ j₂ hj₂.1⟩) (u₄ := ⟨_, P.part_subset i₀ j₂ hj₂.2⟩)
          (fun h ↦ hne_fwd (congrArg Subtype.val h))
          (fun h ↦ hne_rev (congrArg Subtype.val h)) c
      · obtain ⟨j₁, hj₁⟩ := hf
        have hX_eq : ∀ ω, X₀ ω =
            b ω (joinOddTuple u_pt.1 v.1 i₀) * b ω (joinOddTuple u_pt.2 v.2 i₀) := fun ω ↦ by
          have hf' : ∃ j, joinOddTuple u_pt.1 v.1 i₀ ∈ P.part i₀ j ∧
              joinOddTuple u_pt.2 v.2 i₀ ∈ P.part i₀ j := ⟨j₁, hj₁⟩
          simp only [hX0_split ω, hf', hr, ↓reduceIte, add_zero]
        simp_rw [hX_eq]
        exact measureReal_rademacher_eq_le_half
          (hasLaw_rademacher_mul_of_ne hIndep_b (fun U : ↥H ↦ hLaw_b U.1 U.2)
            (u₁ := ⟨_, P.part_subset i₀ j₁ hj₁.1⟩) (u₂ := ⟨_, P.part_subset i₀ j₁ hj₁.2⟩)
            (fun h ↦ hne_fwd (congrArg Subtype.val h))) c
    · have hr : ∃ j, joinOddTuple v.1 u_pt.1 i₀ ∈ P.part i₀ j ∧
          joinOddTuple v.2 u_pt.2 i₀ ∈ P.part i₀ j := by
        rcases hpair₀ with h | h
        · exact (hf ⟨j₀, h⟩).elim
        · exact ⟨j₀, h⟩
      obtain ⟨j₂, hj₂⟩ := hr
      have hX_eq : ∀ ω, X₀ ω =
          b ω (joinOddTuple v.1 u_pt.1 i₀) * b ω (joinOddTuple v.2 u_pt.2 i₀) := fun ω ↦ by
        have hr' : ∃ j, joinOddTuple v.1 u_pt.1 i₀ ∈ P.part i₀ j ∧
            joinOddTuple v.2 u_pt.2 i₀ ∈ P.part i₀ j := ⟨j₂, hj₂⟩
        simp only [hX0_split ω, hf, hr', ↓reduceIte, zero_add]
      simp_rw [hX_eq]
      exact measureReal_rademacher_eq_le_half
        (hasLaw_rademacher_mul_of_ne hIndep_b (fun U : ↥H ↦ hLaw_b U.1 U.2)
          (u₁ := ⟨_, P.part_subset i₀ j₂ hj₂.1⟩) (u₂ := ⟨_, P.part_subset i₀ j₂ hj₂.2⟩)
          (fun h ↦ hne_rev (congrArg Subtype.val h))) c
  -- Use `measureReal_card_add_ne_zero_le_of_indep` on singleton `J = {()}` or direct Fubini!
  have : IsProbabilityMeasure (P_meas.map V₀) :=
    (HasLaw.isProbabilityMeasure_iff ⟨hV0_meas, rfl⟩).mp inferInstance
  have : IsProbabilityMeasure (P_meas.map X₀) :=
    (HasLaw.isProbabilityMeasure_iff ⟨hX0_meas, rfl⟩).mp inferInstance
  let E0 : Set (ℝ × ℝ) := {p | p.1 + p.2 = 0}
  have hE0 : MeasurableSet E0 :=
    measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  have hle_enn : P_meas {ω | X₀ ω + V₀ ω = 0} ≤ ENNReal.ofReal (1 / 2) := by
    rw [show {ω | X₀ ω + V₀ ω = 0} = (fun ω ↦ (X₀ ω, V₀ ω)) ⁻¹' E0 from rfl,
      ← Measure.map_apply_of_aemeasurable (hX0_meas.prodMk hV0_meas) hE0,
      hX0_V0_indep.map_prod_eq_prod_map_map hX0_meas hV0_meas,
      Measure.prod_apply_symm hE0]
    have hslice : ∀ y : ℝ, (P_meas.map X₀) ((fun x ↦ (x, y)) ⁻¹' E0) ≤
        ENNReal.ofReal (1 / 2) := fun y ↦ by
      rw [show (fun x : ℝ ↦ (x, y)) ⁻¹' E0 = {-y} from by
          ext x; simp [E0, add_eq_zero_iff_eq_neg],
        Measure.map_apply_of_aemeasurable hX0_meas (measurableSet_singleton (-y)),
        ← ENNReal.ofReal_toReal (measure_ne_top P_meas _)]
      exact ENNReal.ofReal_le_ofReal (hX0_atom (-y))
    exact (lintegral_mono hslice).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  have hset_eq : {ω | partKikuchiMatrix H P (b ω) u_pt v = 0} = {ω | X₀ ω + V₀ ω = 0} :=
    Set.ext fun ω ↦ by
      change partKikuchiMatrix H P (b ω) u_pt v = 0 ↔ X₀ ω + V₀ ω = 0
      rw [hsum_XV ω]
  rw [hset_eq]
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hle_enn

private lemma semirandom_pruned_per_row {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {n k : ℕ} [NeZero k] (hk : Odd k) {H : Finset (Fin k → Fin n)} (P : RegularPartition H)
    {b : Ω → (Fin k → Fin n) → ℝ} (hSR : IsSemirandomKXOR P_meas H b) {δ : ℝ} (_hδ0 : 0 < δ)
    (hn_rpos : (0 : ℝ) < n)
    (hdeg1 : ∀ (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
      ((H.filter fun U ↦ (∃ T, U = joinOddTuple S T i) ∨ (∃ T, U = joinOddTuple T S i)).card : ℝ) ≤
        (n : ℝ) ^ (δ / 2))
    (keep : Finset (PairIdx n k))
    (hsupp_ge : ∀ u ∈ keep, 3 * (n : ℝ) ^ δ ≤ (partKikuchiSupportDeg H P keep u : ℝ))
    (u : ↥keep) :
    P_meas.real {ω | ((keep.filter fun v ↦
        zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u.1 v ≠ 0).card : ℝ) ≤
      (1 / 3 : ℝ) * (partKikuchiSupportDeg H P keep u.1 : ℝ)} ≤
    Real.exp (-(n : ℝ) ^ (δ / 2) / 24) := by
  classical
  obtain ⟨hProb, hIndep_b, hLaw_b⟩ := (isSemirandomKXOR_def P_meas H b).mp hSR
  have : IsProbabilityMeasure P_meas := hProb
  let A1 : Matrix (PairIdx n k) (PairIdx n k) ℝ := partKikuchiMatrix H P (allOnesSigns H)
  let N_u : Finset (PairIdx n k) :=
    keep.filter fun v ↦ zeroPadSubmatrix keep A1 u.1 v ≠ 0
  let T : PairIdx n k → Finset ↥H := fun v ↦
    Finset.univ.filter fun U : ↥H ↦
      ∃ (i : Fin n) (j : Fin (P.numParts i)),
        ((U.1 = joinOddTuple u.1.1 v.1 i ∨ U.1 = joinOddTuple u.1.2 v.2 i) ∧
          joinOddTuple u.1.1 v.1 i ∈ P.part i j ∧ joinOddTuple u.1.2 v.2 i ∈ P.part i j) ∨
        ((U.1 = joinOddTuple v.1 u.1.1 i ∨ U.1 = joinOddTuple v.2 u.1.2 i) ∧
          joinOddTuple v.1 u.1.1 i ∈ P.part i j ∧ joinOddTuple v.2 u.1.2 i ∈ P.part i j)
  let Y : PairIdx n k → (↥H → ℝ) → ℝ := fun v f ↦
    if (if u.1.1 = u.1.2 ∧ v.1 = v.2 then (0 : ℝ)
      else ∑ i : Fin n, ∑ j : Fin (P.numParts i),
        ((if h₁ : joinOddTuple u.1.1 v.1 i ∈ P.part i j ∧
              joinOddTuple u.1.2 v.2 i ∈ P.part i j then
            f ⟨joinOddTuple u.1.1 v.1 i, P.part_subset i j h₁.1⟩ *
            f ⟨joinOddTuple u.1.2 v.2 i, P.part_subset i j h₁.2⟩ else 0) +
         (if h₂ : joinOddTuple v.1 u.1.1 i ∈ P.part i j ∧
              joinOddTuple v.2 u.1.2 i ∈ P.part i j then
            f ⟨joinOddTuple v.1 u.1.1 i, P.part_subset i j h₂.1⟩ *
            f ⟨joinOddTuple v.2 u.1.2 i, P.part_subset i j h₂.2⟩ else 0))) ≠ 0
    then 1 else 0
  let W : PairIdx n k → Ω → ℝ := fun v ω ↦
    if zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u.1 v ≠ 0 then 1 else 0
  have hY_meas : ∀ v ∈ N_u, Measurable (Y v) := fun v _ ↦ by
    have hterm : ∀ (i : Fin n) (j : Fin (P.numParts i)),
        Measurable (fun f : ↥H → ℝ ↦
          (if h₁ : joinOddTuple u.1.1 v.1 i ∈ P.part i j ∧
                joinOddTuple u.1.2 v.2 i ∈ P.part i j then
              f ⟨joinOddTuple u.1.1 v.1 i, P.part_subset i j h₁.1⟩ *
              f ⟨joinOddTuple u.1.2 v.2 i, P.part_subset i j h₁.2⟩ else 0) +
           (if h₂ : joinOddTuple v.1 u.1.1 i ∈ P.part i j ∧
                joinOddTuple v.2 u.1.2 i ∈ P.part i j then
              f ⟨joinOddTuple v.1 u.1.1 i, P.part_subset i j h₂.1⟩ *
              f ⟨joinOddTuple v.2 u.1.2 i, P.part_subset i j h₂.2⟩ else 0)) := fun i j ↦ by
      have hm1 : Measurable (fun f : ↥H → ℝ ↦
          if h₁ : joinOddTuple u.1.1 v.1 i ∈ P.part i j ∧
                joinOddTuple u.1.2 v.2 i ∈ P.part i j then
            f ⟨joinOddTuple u.1.1 v.1 i, P.part_subset i j h₁.1⟩ *
            f ⟨joinOddTuple u.1.2 v.2 i, P.part_subset i j h₁.2⟩ else 0) := by
        by_cases h₁ : joinOddTuple u.1.1 v.1 i ∈ P.part i j ∧
            joinOddTuple u.1.2 v.2 i ∈ P.part i j
        · simp only [h₁]
          exact (measurable_pi_apply _).mul (measurable_pi_apply _)
        · simp only [h₁]; exact measurable_const
      have hm2 : Measurable (fun f : ↥H → ℝ ↦
          if h₂ : joinOddTuple v.1 u.1.1 i ∈ P.part i j ∧
                joinOddTuple v.2 u.1.2 i ∈ P.part i j then
            f ⟨joinOddTuple v.1 u.1.1 i, P.part_subset i j h₂.1⟩ *
            f ⟨joinOddTuple v.2 u.1.2 i, P.part_subset i j h₂.2⟩ else 0) := by
        by_cases h₂ : joinOddTuple v.1 u.1.1 i ∈ P.part i j ∧
            joinOddTuple v.2 u.1.2 i ∈ P.part i j
        · simp only [h₂]
          exact (measurable_pi_apply _).mul (measurable_pi_apply _)
        · simp only [h₂]; exact measurable_const
      exact hm1.add hm2
    have hinner : Measurable (fun f : ↥H → ℝ ↦
        if u.1.1 = u.1.2 ∧ v.1 = v.2 then (0 : ℝ)
        else ∑ i : Fin n, ∑ j : Fin (P.numParts i),
          ((if h₁ : joinOddTuple u.1.1 v.1 i ∈ P.part i j ∧
                joinOddTuple u.1.2 v.2 i ∈ P.part i j then
              f ⟨joinOddTuple u.1.1 v.1 i, P.part_subset i j h₁.1⟩ *
              f ⟨joinOddTuple u.1.2 v.2 i, P.part_subset i j h₁.2⟩ else 0) +
           (if h₂ : joinOddTuple v.1 u.1.1 i ∈ P.part i j ∧
                joinOddTuple v.2 u.1.2 i ∈ P.part i j then
              f ⟨joinOddTuple v.1 u.1.1 i, P.part_subset i j h₂.1⟩ *
              f ⟨joinOddTuple v.2 u.1.2 i, P.part_subset i j h₂.2⟩ else 0))) := by
      by_cases hd : u.1.1 = u.1.2 ∧ v.1 = v.2
      · simp only [hd]; exact measurable_const
      · simp only [hd]
        exact Finset.measurable_sum Finset.univ fun i _ ↦
          Finset.measurable_sum Finset.univ fun j _ ↦ hterm i j
    exact Measurable.ite (measurableSet_eq_fun hinner measurable_const).compl
      measurable_const measurable_const
  have hY_bdd : ∀ v ∈ N_u, ∀ f, Y v f ∈ Set.Icc (0 : ℝ) 1 := fun v _ f ↦ by
    dsimp only [Y]; split_ifs <;> simp
  have hY_dep : ∀ v ∈ N_u, DependsOn (Y v) (T v : Set ↥H) := by
    intro v _ f₁ f₂ hagree
    dsimp only [Y]
    congr 1; split_ifs with hd
    · rfl
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      · split_ifs with h₁
        · have ha : f₁ ⟨joinOddTuple u.1.1 v.1 i, P.part_subset i j h₁.1⟩ =
              f₂ ⟨joinOddTuple u.1.1 v.1 i, P.part_subset i j h₁.1⟩ :=
            hagree _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨i, j, Or.inl ⟨Or.inl rfl, h₁.1, h₁.2⟩⟩⟩)
          have hb : f₁ ⟨joinOddTuple u.1.2 v.2 i, P.part_subset i j h₁.2⟩ =
              f₂ ⟨joinOddTuple u.1.2 v.2 i, P.part_subset i j h₁.2⟩ :=
            hagree _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨i, j, Or.inl ⟨Or.inr rfl, h₁.1, h₁.2⟩⟩⟩)
          rw [ha, hb]
        · rfl
      · split_ifs with h₂
        · have ha : f₁ ⟨joinOddTuple v.1 u.1.1 i, P.part_subset i j h₂.1⟩ =
              f₂ ⟨joinOddTuple v.1 u.1.1 i, P.part_subset i j h₂.1⟩ :=
            hagree _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨i, j, Or.inr ⟨Or.inl rfl, h₂.1, h₂.2⟩⟩⟩)
          have hb : f₁ ⟨joinOddTuple v.2 u.1.2 i, P.part_subset i j h₂.2⟩ =
              f₂ ⟨joinOddTuple v.2 u.1.2 i, P.part_subset i j h₂.2⟩ :=
            hagree _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨i, j, Or.inr ⟨Or.inr rfl, h₂.1, h₂.2⟩⟩⟩)
          rw [ha, hb]
        · rfl
  have hW_pt : ∀ v ∈ N_u, ∀ ω, W v ω = Y v (fun U ↦ b ω U.1) := by
    intro v hv ω
    have hvk : v ∈ keep := (Finset.mem_filter.mp hv).1
    dsimp only [W, Y]
    congr 1; simp only [zeroPadSubmatrix_apply, u.2, hvk, and_self, ↓reduceIte,
      partKikuchiMatrix_apply]
    congr 1; split_ifs with hd
    · rfl
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      · by_cases h₁ : joinOddTuple u.1.1 v.1 i ∈ P.part i j <;>
          by_cases h₂ : joinOddTuple u.1.2 v.2 i ∈ P.part i j <;>
          simp [h₁, h₂]
      · by_cases h₁ : joinOddTuple v.1 u.1.1 i ∈ P.part i j <;>
          by_cases h₂ : joinOddTuple v.2 u.1.2 i ∈ P.part i j <;>
          simp [h₁, h₂]
  have hW_eq : ∀ v ∈ N_u, W v =ᵐ[P_meas] fun ω ↦ Y v (fun U ↦ b ω U.1) := fun v hv ↦
    Filter.Eventually.of_forall (hW_pt v hv)
  have hCov : ∀ U₀ : ↥H, ((N_u.filter fun v ↦ U₀ ∈ T v).card : ℝ) ≤ 4 * (n : ℝ) ^ (δ / 2) := by
    intro U₀
    rcases hpU0 : (joinOddTupleEquiv hk).symm U₀.1 with ⟨A, B, i₀⟩
    have hU0_eq : U₀.1 = joinOddTuple A B i₀ := by
      rw [← joinOddTupleEquiv_apply hk, ← hpU0, Equiv.apply_symm_apply]
    have hinj : ∀ S₁ T₁ i, U₀.1 = joinOddTuple S₁ T₁ i → A = S₁ ∧ B = T₁ ∧ i₀ = i :=
      fun S₁ T₁ i heq ↦ by
        rw [hU0_eq] at heq
        have h := congrArg (joinOddTupleEquiv hk).symm heq
        simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at h
        exact ⟨h.1, h.2.1, h.2.2⟩
    let s₁ := (Finset.univ.filter fun T₂ ↦ joinOddTuple u.1.2 T₂ i₀ ∈ H).image fun T₂ ↦ (B, T₂)
    let s₂ := (Finset.univ.filter fun T₁ ↦ joinOddTuple u.1.1 T₁ i₀ ∈ H).image fun T₁ ↦ (T₁, B)
    let s₃ := (Finset.univ.filter fun T₂ ↦ joinOddTuple T₂ u.1.2 i₀ ∈ H).image fun T₂ ↦ (A, T₂)
    let s₄ := (Finset.univ.filter fun T₁ ↦ joinOddTuple T₁ u.1.1 i₀ ∈ H).image fun T₁ ↦ (T₁, A)
    have hsub_4 : (N_u.filter fun v ↦ U₀ ∈ T v) ⊆ s₁ ∪ s₂ ∪ s₃ ∪ s₄ := by
      intro v hv
      obtain ⟨i, j, hcase⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).2
      rcases hcase with ⟨h1 | h2, hp1, hp2⟩ | ⟨h3 | h4, hp3, hp4⟩
      · obtain ⟨_, rfl, rfl⟩ := hinj u.1.1 v.1 i h1
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨v.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            P.part_subset i₀ j hp2⟩, rfl⟩)))
      · obtain ⟨_, rfl, rfl⟩ := hinj u.1.2 v.2 i h2
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            P.part_subset i₀ j hp1⟩, rfl⟩)))
      · obtain ⟨rfl, _, rfl⟩ := hinj v.1 u.1.1 i h3
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨v.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            P.part_subset i₀ j hp4⟩, rfl⟩))
      · obtain ⟨rfl, _, rfl⟩ := hinj v.2 u.1.2 i h4
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            P.part_subset i₀ j hp3⟩, rfl⟩)
    have hdeg_fwd : ∀ S : Fin ((k - 1) / 2) → Fin n,
        ((Finset.univ.filter fun T' ↦ joinOddTuple S T' i₀ ∈ H).card : ℝ) ≤ (n : ℝ) ^ (δ / 2) :=
      fun S ↦ by
        have hle : (Finset.univ.filter fun T' ↦ joinOddTuple S T' i₀ ∈ H).card ≤
            (H.filter fun U ↦ (∃ T', U = joinOddTuple S T' i₀) ∨
              (∃ T', U = joinOddTuple T' S i₀)).card := by
          refine Finset.card_le_card_of_injOn (fun T' ↦ joinOddTuple S T' i₀) ?_ ?_
          · intro T' hT'
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT').2, Or.inl ⟨T', rfl⟩⟩
          · intro T₁ _ T₂ _ heq
            have h := congrArg (joinOddTupleEquiv hk).symm heq
            simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply,
              Prod.mk.injEq] at h
            exact h.2.1
        exact (Nat.cast_le.mpr hle).trans (hdeg1 S i₀)
    have hdeg_rev : ∀ S : Fin ((k - 1) / 2) → Fin n,
        ((Finset.univ.filter fun T' ↦ joinOddTuple T' S i₀ ∈ H).card : ℝ) ≤ (n : ℝ) ^ (δ / 2) :=
      fun S ↦ by
        have hle : (Finset.univ.filter fun T' ↦ joinOddTuple T' S i₀ ∈ H).card ≤
            (H.filter fun U ↦ (∃ T', U = joinOddTuple S T' i₀) ∨
              (∃ T', U = joinOddTuple T' S i₀)).card := by
          refine Finset.card_le_card_of_injOn (fun T' ↦ joinOddTuple T' S i₀) ?_ ?_
          · intro T' hT'
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT').2, Or.inr ⟨T', rfl⟩⟩
          · intro T₁ _ T₂ _ heq
            have h := congrArg (joinOddTupleEquiv hk).symm heq
            simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply,
              Prod.mk.injEq] at h
            exact h.1
        exact (Nat.cast_le.mpr hle).trans (hdeg1 S i₀)
    have hcard_le : (N_u.filter fun v ↦ U₀ ∈ T v).card ≤
        s₁.card + s₂.card + s₃.card + s₄.card :=
      (Finset.card_le_card hsub_4).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
            (Finset.card_union_le _ _) _)) _))
    have hs1 : (s₁.card : ℝ) ≤ (n : ℝ) ^ (δ / 2) :=
      (Nat.cast_le.mpr Finset.card_image_le).trans (hdeg_fwd u.1.2)
    have hs2 : (s₂.card : ℝ) ≤ (n : ℝ) ^ (δ / 2) :=
      (Nat.cast_le.mpr Finset.card_image_le).trans (hdeg_fwd u.1.1)
    have hs3 : (s₃.card : ℝ) ≤ (n : ℝ) ^ (δ / 2) :=
      (Nat.cast_le.mpr Finset.card_image_le).trans (hdeg_rev u.1.2)
    have hs4 : (s₄.card : ℝ) ≤ (n : ℝ) ^ (δ / 2) :=
      (Nat.cast_le.mpr Finset.card_image_le).trans (hdeg_rev u.1.1)
    have hcast : ((N_u.filter fun v ↦ U₀ ∈ T v).card : ℝ) ≤
        (s₁.card : ℝ) + (s₂.card : ℝ) + (s₃.card : ℝ) + (s₄.card : ℝ) := by
      exact_mod_cast hcard_le
    linarith
  have hmean : ∀ v ∈ N_u, (1 / 2 : ℝ) ≤ ∫ ω, W v ω ∂P_meas := by
    intro v hv
    have hvk : v ∈ keep := (Finset.mem_filter.mp hv).1
    have hvA1 : A1 u.1 v ≠ 0 := by
      simpa [zeroPadSubmatrix_apply, u.2, hvk] using (Finset.mem_filter.mp hv).2
    have hzero_le : P_meas.real {ω | partKikuchiMatrix H P (b ω) u.1 v = 0} ≤ 1 / 2 :=
      semirandom_pruned_entry_zero_le_half hk P hSR u.1 v hvA1
    have hY_comp_meas : AEMeasurable (fun ω ↦ Y v (fun U : ↥H ↦ b ω U.1)) P_meas :=
      Measurable.comp_aemeasurable (g := Y v) (f := fun ω (U : ↥H) ↦ b ω U.1) (hY_meas v hv)
        (AEMeasurable.of_eval fun U ↦ (hLaw_b U.1 U.2).aemeasurable)
    let S_nz : Set Ω := {ω | Y v (fun U : ↥H ↦ b ω U.1) = 1}
    have hS_nz_eq : S_nz = {ω | partKikuchiMatrix H P (b ω) u.1 v ≠ 0} := by
      ext ω
      have hpt : (if zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u.1 v ≠
        0 then (1 : ℝ) else 0) = Y v (fun U : ↥H ↦ b ω U.1) := hW_pt v hv ω
      simp only [S_nz, Set.mem_ofPred_eq, ← hpt, zeroPadSubmatrix_apply, u.2, hvk, and_self,
        ↓reduceIte]
      split_ifs with hnz
      · exact ⟨fun _ ↦ hnz, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ absurd h zero_ne_one, fun h ↦ absurd h hnz⟩
    have hW_ind : ∀ ω, W v ω = Set.indicator S_nz (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
      dsimp only [W]
      rw [hS_nz_eq, Set.indicator_apply]
      simp only [zeroPadSubmatrix_apply, u.2, hvk, and_self, ↓reduceIte, Set.mem_ofPred_eq]
    have hS_null : NullMeasurableSet S_nz P_meas :=
      hY_comp_meas.nullMeasurable (measurableSet_singleton (1 : ℝ))
    obtain ⟨S', hS'm, hS'ae⟩ := hS_null
    have hprob_compl : P_meas.real S_nz + P_meas.real S_nzᶜ = 1 := by
      have h1 : P_meas S_nz + P_meas S_nzᶜ = 1 := by
        rw [measure_congr hS'ae, measure_congr hS'ae.compl,
          ← measure_union disjoint_compl_right hS'm.compl, Set.union_compl_self, measure_univ]
      have := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ENNReal.toReal_one] at this
    have hcompl_eq : S_nzᶜ = {ω | partKikuchiMatrix H P (b ω) u.1 v = 0} := by
      rw [hS_nz_eq]; ext ω; simp
    have hint_ind : ∫ ω, Set.indicator S_nz (fun _ ↦ (1 : ℝ)) ω ∂P_meas = P_meas.real S_nz := by
      have hcongr : Set.indicator S_nz (fun _ ↦ (1 : ℝ)) =ᵐ[P_meas]
          Set.indicator S' (1 : Ω → ℝ) :=
        hS'ae.mono fun ω hω ↦ by simp [Set.indicator, show (ω ∈ S_nz) ↔ (ω ∈ S') from hω]
      rw [integral_congr_ae hcongr, integral_indicator_one hS'm,
        measureReal_def, measure_congr hS'ae.symm, ← measureReal_def]
    rw [show W v = Set.indicator S_nz (fun _ ↦ (1 : ℝ)) from funext hW_ind, hint_ind]
    linarith [hprob_compl, hcompl_eq ▸ hzero_le]
  have htail := readK_chernoff_sum_le_of_mean_ge_onProbSpace
    (fun U : ↥H ↦ (hLaw_b U.1 U.2).aemeasurable) hIndep_b
    (K := 4 * (n : ℝ) ^ (δ / 2)) (μ₀ := 1 / 2) (ε := 1 / 6)
    (by positivity) (by norm_num) hY_meas hY_bdd hY_dep hCov hW_eq hmean
  have hsum_W_le : ∀ ω, (∑ v ∈ N_u, W v ω) ≤
      ((keep.filter fun v ↦
        zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u.1 v ≠ 0).card : ℝ) := fun ω ↦ by
    dsimp only [W]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr (Finset.card_le_card fun v hv ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1,
        (Finset.mem_filter.mp hv).2⟩)
  have hmono_exp :
      Real.exp (-2 * (1 / 6 : ℝ) ^ 2 * (N_u.card : ℝ) / (4 * (n : ℝ) ^ (δ / 2))) ≤
        Real.exp (-(n : ℝ) ^ (δ / 2) / 24) := by
    refine Real.exp_le_exp.mpr ?_
    have hNu : 3 * (n : ℝ) ^ δ ≤ (N_u.card : ℝ) := hsupp_ge u.1 u.2
    have hpow : (n : ℝ) ^ δ / (n : ℝ) ^ (δ / 2) = (n : ℝ) ^ (δ / 2) := by
      rw [← Real.rpow_sub hn_rpos]; congr 1; ring
    have hmul_div :
        -2 * (1 / 6 : ℝ) ^ 2 * (N_u.card : ℝ) / (4 * (n : ℝ) ^ (δ / 2)) ≤
        -2 * (1 / 6 : ℝ) ^ 2 * (3 * (n : ℝ) ^ δ) / (4 * (n : ℝ) ^ (δ / 2)) := by
      have h1 : (2 * (1 / 6 : ℝ) ^ 2 * (3 * (n : ℝ) ^ δ)) ≤
          2 * (1 / 6 : ℝ) ^ 2 * (N_u.card : ℝ) := by nlinarith
      simpa only [neg_div, neg_mul] using neg_le_neg
        (div_le_div_of_nonneg_right h1 (by positivity))
    have hsimp : -2 * (1 / 6 : ℝ) ^ 2 * (3 * (n : ℝ) ^ δ) / (4 * (n : ℝ) ^ (δ / 2)) =
        -(n : ℝ) ^ (δ / 2) / 24 := by
      have hne : (n : ℝ) ^ (δ / 2) ≠ 0 := by positivity
      calc -2 * (1 / 6 : ℝ) ^ 2 * (3 * (n : ℝ) ^ δ) / (4 * (n : ℝ) ^ (δ / 2))
          = -(1 / 24 : ℝ) * ((n : ℝ) ^ δ / (n : ℝ) ^ (δ / 2)) := by field_simp [hne]; ring
        _ = -(1 / 24 : ℝ) * (n : ℝ) ^ (δ / 2) := by rw [hpow]
        _ = -(n : ℝ) ^ (δ / 2) / 24 := by ring
    linarith
  have hset_sub :
      {ω | ((keep.filter fun v ↦
          zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u.1 v ≠ 0).card : ℝ) ≤
        (1 / 3 : ℝ) * (partKikuchiSupportDeg H P keep u.1 : ℝ)} ⊆
      {ω | ∑ v ∈ N_u, W v ω ≤ (1 / 2 - 1 / 6) * (N_u.card : ℝ)} := by
    intro ω hω
    dsimp only [Set.mem_ofPred_eq] at hω ⊢
    have h13 : (1 / 2 - 1 / 6 : ℝ) = 1 / 3 := by norm_num
    rw [h13]
    exact (hsum_W_le ω).trans hω
  exact (measureReal_mono hset_sub).trans (htail.trans hmono_exp)

/-- **Lemma 4.13**: deterministic peeling of the all-ones partitioned
Kikuchi matrix $A'_P(\psi^{\mathbf{1}})$ at threshold $6 n^{3\delta/2}$ yields a subset `keep`
whose zero-padded submatrix $A(\psi) := \mathrm{zeroPadSubmatrix}(\mathrm{keep}, A'_P(\psi))$
satisfies all four conclusions of Lemma 4.13 with failure probability at most
$1 / n^2 + n^{k-1} \exp(-n^{\delta/2} / 24)$. -/
theorem exists_semirandom_pruned_submatrix {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {n k : ℕ} [NeZero k] (hk : Odd k) (hk3 : 3 ≤ k) (hn2 : 2 ≤ n)
    {H : Finset (Fin k → Fin n)} (P : RegularPartition H) {b : Ω → (Fin k → Fin n) → ℝ}
    (hSR : IsSemirandomKXOR P_meas H b) {δ : ℝ} (hδ0 : 0 < δ)
    (hn_half : (10 : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) + δ))
    (hH : (n : ℝ) ^ ((k : ℝ) / 2 + δ) ≤ (H.card : ℝ))
    (hdeg1 : ∀ (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
      ((H.filter fun U ↦ (∃ T, U = joinOddTuple S T i) ∨ (∃ T, U = joinOddTuple T S i)).card : ℝ) ≤
        (n : ℝ) ^ (δ / 2))
    (hdeg2 : ∀ (S₁ T₁ : Fin ((k - 1) / 2) → Fin n),
      ((H.filter fun U ↦ ∃ i : Fin n, U = joinOddTuple S₁ T₁ i).card : ℝ) ≤
        (n : ℝ) ^ (δ / 2)) :
    ∃ keep : Finset (PairIdx n k),
      (∀ u ∈ keep, 3 * (n : ℝ) ^ δ ≤ (partKikuchiSupportDeg H P keep u : ℝ)) ∧
      (∀ u ∈ keep, 6 * (n : ℝ) ^ (3 * δ / 2) ≤
        rowL1Norm (zeroPadSubmatrix keep (partKikuchiMatrix H P (allOnesSigns H))) u) ∧
      (∀ ω : Ω, (∀ U ∈ H, b ω U = 1 ∨ b ω U = -1) →
        matrixL1Norm (partKikuchiMatrix H P (b ω) -
            zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω))) ≤
          30 * (n : ℝ) ^ (-δ / 2) * ∑ i : Fin n, ∑ j : Fin (P.numParts i),
            ((P.part i j).card : ℝ) * (((P.part i j).card : ℝ) - 1)) ∧
      P_meas.real {ω | ¬ (
        (∀ u ∈ keep,
          (partKikuchiSupportDeg H P keep u : ℝ) ≤
            3 * ((keep.filter fun v ↦
              zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v ≠ 0).card : ℝ)) ∧
        (∀ u ∈ keep,
          (n : ℝ) ^ δ ≤
            ((keep.filter fun v ↦
              zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v ≠ 0).card : ℝ)) ∧
        (∀ u v : PairIdx n k,
          |zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v| ≤
            4 * (k : ℝ) * (n : ℝ) ^ (δ / 4) * Real.sqrt (Real.log (n : ℝ))))} ≤
        1 / (n : ℝ) ^ 2 + (n : ℝ) ^ (k - 1) * Real.exp (-(n : ℝ) ^ (δ / 2) / 24) := by
  classical
  obtain ⟨hProb, hIndep_b, hLaw_b⟩ := (isSemirandomKXOR_def P_meas H b).mp hSR
  have : IsProbabilityMeasure P_meas := hProb
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by positivity
  let A1 : Matrix (PairIdx n k) (PairIdx n k) ℝ := partKikuchiMatrix H P (allOnesSigns H)
  have hA1_symm : A1.IsSymm := partKikuchiMatrix_isSymm H P (allOnesSigns H)
  have hA1_entry : ∀ u v : PairIdx n k, A1 u v ≤ 2 * (n : ℝ) ^ (δ / 2) :=
    partKikuchi_allOnes_entry_le hk P hdeg2
  -- Deterministic peeling of `A1` at threshold `6 * n ^ (3 * δ / 2)`:
  obtain ⟨keep, _, hkeep_row, hkeep_del⟩ :=
    exists_peel_keep_lt hA1_symm (6 * (n : ℝ) ^ (3 * δ / 2)) (Finset.univ : Finset (PairIdx n k))
  -- Conclusion (1): every surviving row of `A1` has at least `3 * n ^ δ` nonzero entries.
  have hsupp_ge : ∀ u ∈ keep, 3 * (n : ℝ) ^ δ ≤ (partKikuchiSupportDeg H P keep u : ℝ) := by
    intro u hu
    have hrow := hkeep_row u hu
    have hrow_ub :
        rowL1Norm (zeroPadSubmatrix keep A1) u ≤
          2 * (n : ℝ) ^ (δ / 2) * (partKikuchiSupportDeg H P keep u : ℝ) := by
      rw [rowL1Norm_def]
      calc (∑ v : PairIdx n k, |zeroPadSubmatrix keep A1 u v|)
          = ∑ v ∈ keep.filter (fun v ↦ zeroPadSubmatrix keep A1 u v ≠ 0),
              |zeroPadSubmatrix keep A1 u v| := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
            by_cases hvk : v ∈ keep
            · have h0 : zeroPadSubmatrix keep A1 u v = 0 := by
                by_contra hne; exact hv (Finset.mem_filter.mpr ⟨hvk, hne⟩)
              rw [h0, abs_zero]
            · simp [zeroPadSubmatrix_apply, hvk]
        _ ≤ ∑ _v ∈ keep.filter (fun v ↦ zeroPadSubmatrix keep A1 u v ≠ 0),
              (2 * (n : ℝ) ^ (δ / 2)) :=
            Finset.sum_le_sum fun v _ ↦ by
              rw [zeroPadSubmatrix_apply]
              split_ifs
              · rw [abs_of_nonneg (partKikuchiMatrix_allOnes_nonneg H P u v)]
                exact hA1_entry u v
              · rw [abs_zero]; positivity
        _ = (partKikuchiSupportDeg H P keep u : ℝ) * (2 * (n : ℝ) ^ (δ / 2)) := by
            rw [partKikuchiSupportDeg_eq]
            simp [A1, Finset.sum_const, nsmul_eq_mul]
        _ = 2 * (n : ℝ) ^ (δ / 2) * (partKikuchiSupportDeg H P keep u : ℝ) := by ring
    have hprod_eq : 6 * (n : ℝ) ^ (3 * δ / 2) = 2 * (n : ℝ) ^ (δ / 2) * (3 * (n : ℝ) ^ δ) := by
      have hadd : (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ δ = (n : ℝ) ^ (3 * δ / 2) := by
        rw [← Real.rpow_add hn_rpos]; congr 1; ring
      linarith
    have hpos_fac : (0 : ℝ) < 2 * (n : ℝ) ^ (δ / 2) := by positivity
    nlinarith [hrow, hrow_ub, hprod_eq]
  -- Conclusion (2): deterministic deleted `ℓ₁` mass bound for any `±1`-signed `b ω`.
  have hdel_bound : ∀ ω : Ω, (∀ U ∈ H, b ω U = 1 ∨ b ω U = -1) →
      matrixL1Norm (partKikuchiMatrix H P (b ω) -
          zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω))) ≤
        30 * (n : ℝ) ^ (-δ / 2) * ∑ i : Fin n, ∑ j : Fin (P.numParts i),
          ((P.part i j).card : ℝ) * (((P.part i j).card : ℝ) - 1) := by
    intro ω hb
    have hb_abs : ∀ U ∈ H, |b ω U| ≤ 1 := fun U hU ↦ by
      rcases hb U hU with h | h <;> simp [h]
    have hdom :
        matrixL1Norm (partKikuchiMatrix H P (b ω) -
            zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω))) ≤
          matrixL1Norm (zeroPadSubmatrix Finset.univ A1 - zeroPadSubmatrix keep A1) := by
      rw [matrixL1Norm_sub_zeroPadSubmatrix_eq, zeroPadSubmatrix_univ,
        matrixL1Norm_sub_zeroPadSubmatrix_eq]
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
      split_ifs
      · exact le_rfl
      · rw [abs_of_nonneg (partKikuchiMatrix_allOnes_nonneg H P u v)]
        exact abs_partKikuchiMatrix_le_allOnes P hb_abs u v
    have hcard_pair : (Fintype.card (PairIdx n k) : ℝ) = (n : ℝ) ^ (k - 1) := by
      have hcard_eq : Fintype.card (PairIdx n k) = Fintype.card (Fin (k - 1) → Fin n) :=
        Fintype.card_congr (pairIdxEquivTuple hk)
      rw [hcard_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact_mod_cast rfl
    have hdel_num :
        2 * (6 * (n : ℝ) ^ (3 * δ / 2)) *
          (((Finset.univ : Finset (PairIdx n k)).card - keep.card : ℕ) : ℝ) ≤
          12 * (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) + 3 * δ / 2) := by
      have hsub_le : (((Finset.univ : Finset (PairIdx n k)).card - keep.card : ℕ) : ℝ) ≤
          (n : ℝ) ^ (k - 1) := by
        have h1 : (Finset.univ : Finset (PairIdx n k)).card - keep.card ≤
            (Finset.univ : Finset (PairIdx n k)).card := Nat.sub_le _ _
        have h2 : (((Finset.univ : Finset (PairIdx n k)).card - keep.card : ℕ) : ℝ) ≤
            (Fintype.card (PairIdx n k) : ℝ) := by
          exact_mod_cast h1
        exact h2.trans_eq hcard_pair
      have hpow_add : (n : ℝ) ^ (3 * δ / 2) * (n : ℝ) ^ (k - 1) =
          (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) + 3 * δ / 2) := by
        rw [← Real.rpow_natCast (n : ℝ) (k - 1), ← Real.rpow_add hn_rpos, add_comm]
      have hmul := mul_le_mul_of_nonneg_left hsub_le
        (by positivity : (0 : ℝ) ≤ 2 * (6 * (n : ℝ) ^ (3 * δ / 2)))
      linarith [hmul, hpow_add]
    have hsum_ge := sum_parts_choose_ge hn_pos P hk3 hδ0.le hH hn_half
    have hpow_comb : (n : ℝ) ^ (-δ / 2) * (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) + 2 * δ) =
        (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) + 3 * δ / 2) := by
      rw [← Real.rpow_add hn_rpos]; congr 1; ring
    have h30 : 12 * (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) + 3 * δ / 2) ≤
        30 * (n : ℝ) ^ (-δ / 2) * ∑ i : Fin n, ∑ j : Fin (P.numParts i),
          ((P.part i j).card : ℝ) * (((P.part i j).card : ℝ) - 1) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤
        30 * (n : ℝ) ^ (-δ / 2))
      linarith [hmul, hpow_comb]
    exact hdom.trans (hkeep_del.trans (hdel_num.trans h30))
  -- Conclusion (3): entrywise Hoeffding tail bound `≤ 1 / n ^ 2`.
  have hentry_tail :=
    semirandom_pruned_entry_tail hk hk3 hn2 P hSR hdeg2 keep
  -- Conclusion (4): read-`K` Chernoff row-nonzero bound `≤ n ^ (k - 1) * exp(-n ^ (δ/2) / 24)`.
  have hrow_tail :
      P_meas.real {ω | ¬ ∀ u ∈ keep,
        (partKikuchiSupportDeg H P keep u : ℝ) ≤
          3 * ((keep.filter fun v ↦
            zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v ≠ 0).card : ℝ)} ≤
        (n : ℝ) ^ (k - 1) * Real.exp (-(n : ℝ) ^ (δ / 2) / 24) := by
    have hsub_row :
        {ω | ¬ ∀ u ∈ keep,
          (partKikuchiSupportDeg H P keep u : ℝ) ≤
            3 * ((keep.filter fun v ↦
              zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v ≠ 0).card : ℝ)} ⊆
        ⋃ u : ↥keep,
          {ω | ((keep.filter fun v ↦
              zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u.1 v ≠ 0).card : ℝ) ≤
            (1 / 3 : ℝ) * (partKikuchiSupportDeg H P keep u.1 : ℝ)} := by
      intro ω hω
      push Not at hω
      obtain ⟨u, hu, hlt⟩ := hω
      refine Set.mem_iUnion.mpr ⟨⟨u, hu⟩, ?_⟩
      dsimp only [Set.mem_ofPred_eq]
      linarith
    have hper_row : ∀ u : ↥keep,
        P_meas.real {ω | ((keep.filter fun v ↦
            zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u.1 v ≠ 0).card : ℝ) ≤
          (1 / 3 : ℝ) * (partKikuchiSupportDeg H P keep u.1 : ℝ)} ≤
        Real.exp (-(n : ℝ) ^ (δ / 2) / 24) :=
      semirandom_pruned_per_row hk P hSR hδ0 hn_rpos hdeg1 keep hsupp_ge
    calc P_meas.real {ω | ¬ ∀ u ∈ keep,
            (partKikuchiSupportDeg H P keep u : ℝ) ≤
              3 * ((keep.filter fun v ↦
                zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v ≠ 0).card : ℝ)}
        ≤ P_meas.real (⋃ u : ↥keep,
            {ω | ((keep.filter fun v ↦
                zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u.1 v ≠ 0).card : ℝ) ≤
              (1 / 3 : ℝ) * (partKikuchiSupportDeg H P keep u.1 : ℝ)}) :=
          measureReal_mono hsub_row
      _ ≤ ∑ u : ↥keep,
            P_meas.real {ω | ((keep.filter fun v ↦
                zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u.1 v ≠ 0).card : ℝ) ≤
              (1 / 3 : ℝ) * (partKikuchiSupportDeg H P keep u.1 : ℝ)} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _u : ↥keep, Real.exp (-(n : ℝ) ^ (δ / 2) / 24) :=
          Finset.sum_le_sum fun u _ ↦ hper_row u
      _ = (keep.card : ℝ) * Real.exp (-(n : ℝ) ^ (δ / 2) / 24) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ (k - 1) * Real.exp (-(n : ℝ) ^ (δ / 2) / 24) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have h1 : keep.card ≤ Fintype.card (PairIdx n k) := Finset.card_le_univ keep
          have h2 : Fintype.card (PairIdx n k) = n ^ (k - 1) := by
            rw [Fintype.card_congr (pairIdxEquivTuple hk), Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin]
          exact_mod_cast (h1.trans_eq h2)
  -- Combine Conclusions (3) and (4) with a union bound!
  refine ⟨keep, hsupp_ge, hkeep_row, hdel_bound, ?_⟩
  have hsub_all :
      {ω | ¬ (
        (∀ u ∈ keep,
          (partKikuchiSupportDeg H P keep u : ℝ) ≤
            3 * ((keep.filter fun v ↦
              zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v ≠ 0).card : ℝ)) ∧
        (∀ u ∈ keep,
          (n : ℝ) ^ δ ≤
            ((keep.filter fun v ↦
              zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v ≠ 0).card : ℝ)) ∧
        (∀ u v : PairIdx n k,
          |zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v| ≤
            4 * (k : ℝ) * (n : ℝ) ^ (δ / 4) * Real.sqrt (Real.log (n : ℝ))))} ⊆
      {ω | ¬ ∀ u v : PairIdx n k,
        |zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v| ≤
          4 * (k : ℝ) * (n : ℝ) ^ (δ / 4) * Real.sqrt (Real.log (n : ℝ))} ∪
      {ω | ¬ ∀ u ∈ keep,
        (partKikuchiSupportDeg H P keep u : ℝ) ≤
          3 * ((keep.filter fun v ↦
            zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v ≠ 0).card : ℝ)} := by
    intro ω hω
    by_cases h1 : ∀ u v : PairIdx n k,
        |zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v| ≤
          4 * (k : ℝ) * (n : ℝ) ^ (δ / 4) * Real.sqrt (Real.log (n : ℝ))
    · right
      intro h2
      apply hω
      refine ⟨h2, fun u hu ↦ ?_, h1⟩
      have h3 := hsupp_ge u hu
      have h4 := h2 u hu
      linarith
    · exact Or.inl h1
  exact (measureReal_mono hsub_all).trans ((measureReal_union_le _ _).trans
    (add_le_add hentry_tail hrow_tail))

end Papers.arxiv_2608_18048
