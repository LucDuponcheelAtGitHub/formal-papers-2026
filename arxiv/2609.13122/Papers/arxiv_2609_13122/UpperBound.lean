module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Hisatsuga, Griffin Johnston, Rafael
   Miyazaki, "A base-$8$ upper bound for planar peeling sequences", arXiv:2609.13122,
   https://arxiv.org/abs/2609.13122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13122.GeneralPosition
public import Papers.arxiv_2609_13122.Truncation
public import Papers.arxiv_2609_13122.PrefixTree
public import Papers.arxiv_2609_13122.SubexponentialFactor

import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stopping-Time Prefix Decomposition and Base-8 Peeling Upper Bound

Formalizes the defended-prefix stopping-time peeling decomposition, the recursive upper bound
$h(n, a) \le M(n) 8^n 2^{-a}$ with subexponential factor $M(n) = e^{o(n)}$, and the main planar
peeling upper bound $g(n) \le (8 + o(1))^n$ for `arXiv:2609.13122` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_13122.defendedPrefixWords`,
  `Papers.arxiv_2609_13122.defendedPrefixLeaves`,
  `Papers.arxiv_2609_13122.rightDefendedPrefixWords`,
  `Papers.arxiv_2609_13122.rightDefendedPrefixLeaves`: specializations of the defended-prefix
  tree and leaf sets for left and right truncations of `flatSet n`.
* `Papers.arxiv_2609_13122.peelingNumber_blockOuterState_le_sum`,
  `Papers.arxiv_2609_13122.peelingNumber_leftTrunc_le_sum_leaves`,
  `Papers.arxiv_2609_13122.peelingNumber_rightTrunc_le_sum_leaves`: stopping-time leaf
  decomposition bounds on the peeling number before a block is exhausted.
* `Papers.arxiv_2609_13122.truncPeelingMax_le_subexpFactor`,
  `Papers.arxiv_2609_13122.exists_subexponential_truncPeelingMax_bound`: explicit and
  existential forms of the recursive truncation upper bound.
* `Papers.arxiv_2609_13122.peelingNumber_flatSet_le`,
  `Papers.arxiv_2609_13122.minPeelingNumber_two_le_subexpFactor`,
  `Papers.arxiv_2609_13122.minPeelingNumber_two_le_eight_add_littleO`,
  `Papers.arxiv_2609_13122.eventually_minPeelingNumber_two_le_eight_add_eps`: peeling upper
  bounds on `flatSet n` and `EuclideanSpace.minPeelingNumber 2 n`.

## Source correspondence

Corresponds to `PeelingBase8UpperBound.tex`
(`\label{sec:counting}`, `\eqref{eq: stopping_time_structure}`, `arXiv:2609.13122`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_13122

open Asymptotics Filter

local notation "Pt" => EuclideanSpace ℝ (Fin 2)

open PaperLib

/-! ### 1. Defended-prefix specializations for one-sided truncations -/

/-- Defended-prefix tree vertex words `T(n, a, L)` for a left `a`-truncation of `flatSet n`. -/
def defendedPrefixWords (n a : ℕ) (L : Fin 3) : Finset (List (Fin 3)) :=
  defendedPrefixWordsOf (blockSize n) 0 L a

/-- Defining equation for `defendedPrefixWords`. -/
theorem defendedPrefixWords_def (n a : ℕ) (L : Fin 3) :
    defendedPrefixWords n a L = defendedPrefixWordsOf (blockSize n) 0 L a := by rfl

/-- Defended-prefix tree leaf words `ℒ(n, a, L)` for a left `a`-truncation of `flatSet n`. -/
noncomputable def defendedPrefixLeaves (n a : ℕ) (L : Fin 3) : Finset (List (Fin 3)) :=
  defendedPrefixLeavesOf (blockSize n) 0 L a

/-- Defining equation for `defendedPrefixLeaves`. -/
theorem defendedPrefixLeaves_def (n a : ℕ) (L : Fin 3) :
    defendedPrefixLeaves n a L = defendedPrefixLeavesOf (blockSize n) 0 L a := by rfl

/-- Characterization of vertices in `defendedPrefixWords n a L` for `3 ≤ n` and
`a < blockSize n 0`. -/
theorem mem_defendedPrefixWords_iff {n a : ℕ} (hn : 3 ≤ n) (ha : a < blockSize n 0)
    {L : Fin 3} {w : List (Fin 3)} :
    w ∈ defendedPrefixWords n a L ↔
      prefixRoot 0 a <+: w ∧ letterFreq L w ≤ blockSize n L ∧
        (∀ i : Fin 3, i ≠ L → letterFreq i w < blockSize n i) ∧
        (∀ u : List (Fin 3), prefixRoot 0 a <+: u → u <+: w → u ≠ w →
          letterFreq L u < blockSize n L) := by
  rw [defendedPrefixWords_def]
  exact mem_defendedPrefixWordsOf_iff (one_le_blockSize hn) ha

/-- Characterization of leaves in `defendedPrefixLeaves n a L` for `3 ≤ n` and
`a < blockSize n 0`. -/
theorem mem_defendedPrefixLeaves_iff {n a : ℕ} (hn : 3 ≤ n) (ha : a < blockSize n 0)
    {L : Fin 3} {w : List (Fin 3)} :
    w ∈ defendedPrefixLeaves n a L ↔
      w ∈ defendedPrefixWords n a L ∧ letterFreq L w = blockSize n L := by
  rw [defendedPrefixLeaves_def, defendedPrefixWords_def]
  exact mem_defendedPrefixLeavesOf_iff (one_le_blockSize hn) ha

/-- Defended-prefix tree vertex words rooted at block `2` for a right `a`-truncation of
`flatSet n`. -/
def rightDefendedPrefixWords (n a : ℕ) (L : Fin 3) : Finset (List (Fin 3)) :=
  defendedPrefixWordsOf (blockSize n) 2 L a

/-- Defining equation for `rightDefendedPrefixWords`. -/
theorem rightDefendedPrefixWords_def (n a : ℕ) (L : Fin 3) :
    rightDefendedPrefixWords n a L = defendedPrefixWordsOf (blockSize n) 2 L a := by rfl

/-- Defended-prefix tree leaf words rooted at block `2` for a right `a`-truncation of
`flatSet n`. -/
noncomputable def rightDefendedPrefixLeaves (n a : ℕ) (L : Fin 3) : Finset (List (Fin 3)) :=
  defendedPrefixLeavesOf (blockSize n) 2 L a

/-- Defining equation for `rightDefendedPrefixLeaves`. -/
theorem rightDefendedPrefixLeaves_def (n a : ℕ) (L : Fin 3) :
    rightDefendedPrefixLeaves n a L = defendedPrefixLeavesOf (blockSize n) 2 L a := by rfl

/-! ### 2. Stopping-time prefix tree decomposition -/

private lemma count_simplifiedWord_eq_length_filter (n : ℕ) (π : List Pt) (i : Fin 3) :
    (simplifiedWord n π).count i =
      (π.filter (fun p ↦ decide (blockIndexOf n p = i))).length := by
  induction π with
  | nil => simp
  | cons p t ih =>
    rw [simplifiedWord_cons, List.count_cons, List.filter_cons]
    by_cases h : blockIndexOf n p = i <;> simp [h, ih]

private lemma letterFreq_simplifiedWord_of_isPeelingSeq {n : ℕ} (hn : 4 ≤ n)
    {c : Fin 3 → ℕ} {π : List Pt} (hπ : Convex.IsPeelingSeq (blockOuterState n c) π)
    (i : Fin 3) : letterFreq i (simplifiedWord n π) = blockSize n i - c i := by
  classical
  rw [letterFreq_def, count_simplifiedWord_eq_length_filter]
  have hnodup : (π.filter (fun p ↦ decide (blockIndexOf n p = i))).Nodup :=
    hπ.nodup.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  have hset :
      (π.filter (fun p ↦ decide (blockIndexOf n p = i))).toFinset =
        blockOuterState n c ∩ blockSet n i := by
    ext p
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_inter,
      hπ.mem_iff]
    constructor
    · rintro ⟨hp, hp_idx⟩
      have hp_flat : p ∈ flatSet n := blockOuterState_subset_flatSet hn c hp
      exact ⟨hp, (mem_blockSet_iff_blockIndexOf_eq hn hp_flat).mpr hp_idx⟩
    · rintro ⟨hp, hp_blk⟩
      exact ⟨hp, blockIndexOf_of_mem_blockSet hp_blk⟩
  rw [hset, blockOuterState_inter_blockSet, card_blockOuterTrunc]

private lemma letterFreq_prefixRoot_append_simplifiedWord {n a : ℕ} (hn : 4 ≤ n)
    {start : Fin 3} (ha : a < blockSize n start) {π : List Pt}
    (hπ : Convex.IsPeelingSeq
      (blockOuterState n (Function.update (fun _ : Fin 3 ↦ (0 : ℕ)) start a)) π)
    (i : Fin 3) :
    letterFreq i (prefixRoot start a ++ simplifiedWord n π) = blockSize n i := by
  rw [letterFreq_append, letterFreq_prefixRoot,
    letterFreq_simplifiedWord_of_isPeelingSeq hn hπ i]
  by_cases hi : i = start
  · subst hi; simp [ha.le]
  · simp [hi, Ne.symm hi]

private lemma letterFreq_take_add_one {ℓ : List (Fin 3)} {m : ℕ} (hm : m < ℓ.length) :
    (fun i : Fin 3 ↦ letterFreq i (ℓ.take (m + 1))) =
      Function.update (fun i : Fin 3 ↦ letterFreq i (ℓ.take m)) (ℓ[m])
        (letterFreq (ℓ[m]) (ℓ.take m) + 1) := by
  have htake : ℓ.take (m + 1) = ℓ.take m ++ [ℓ[m]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hm]
    rfl
  ext i
  rw [htake, letterFreq_append, letterFreq_cons, letterFreq_nil]
  by_cases hi : i = ℓ[m]
  · subst hi; simp
  · simp [hi, Ne.symm hi]

private lemma trace_peelingSeq_up_to_stopping {n a : ℕ} (hn : 4 ≤ n) {start L : Fin 3}
    (ha : a < blockSize n start) {ℓ : List (Fin 3)}
    (hℓ : ℓ ∈ defendedPrefixLeavesOf (blockSize n) start L a)
    {π : List Pt}
    (hπ : Convex.IsPeelingSeq
      (blockOuterState n (Function.update (fun _ : Fin 3 ↦ (0 : ℕ)) start a)) π)
    (hpref : ℓ <+: prefixRoot start a ++ simplifiedWord n π) :
    let m := ℓ.length - a
    ∀ k ≤ m,
      Convex.IsPeelingSeq (blockOuterState n (fun i ↦ letterFreq i (ℓ.take (a + k))))
        (π.drop k) ∧
      ∀ t < k, ∀ (htπ : t < π.length) (hℓt : a + t < ℓ.length)
        (hft : letterFreq (ℓ[a + t]) (ℓ.take (a + t)) < blockSize n (ℓ[a + t])),
        π[t] = (blockOuterList n (ℓ[a + t]))[letterFreq (ℓ[a + t]) (ℓ.take (a + t))]'(
          by rw [length_blockOuterList]; exact hft) := by
  classical
  have hcap : ∀ i : Fin 3, 0 < blockSize n i := fun i ↦ one_le_blockSize (by omega) i
  have hroot : prefixRoot start a <+: ℓ := prefixRoot_prefix_of_mem_defendedPrefixLeavesOf hℓ
  have ha_len : a ≤ ℓ.length := le_length_of_mem_defendedPrefixLeavesOf hℓ
  have hlen_le : ℓ.length ≤ a + π.length := by
    have := hpref.length_le
    simpa [length_prefixRoot, length_simplifiedWord] using this
  dsimp only
  intro k hk
  induction k with
  | zero =>
    have htake_a : ℓ.take a = prefixRoot start a := by
      rcases hroot with ⟨suf, hsuf⟩
      rw [← hsuf, List.take_left' (length_prefixRoot start a)]
    have hfreq0 : (fun i : Fin 3 ↦ letterFreq i (ℓ.take (a + 0))) =
        Function.update (fun _ : Fin 3 ↦ (0 : ℕ)) start a := by
      ext i
      rw [Nat.add_zero, htake_a, letterFreq_prefixRoot]
      by_cases hi : i = start
      · subst hi; simp
      · simp [hi, Ne.symm hi]
    refine ⟨?_, fun t ht ↦ absurd ht (Nat.not_lt_zero t)⟩
    rw [hfreq0]
    exact hπ
  | succ k ih =>
    have hk_lt_m : k < ℓ.length - a := Nat.lt_of_succ_le hk
    obtain ⟨ih_seq, ih_pts⟩ := ih (Nat.le_of_lt hk_lt_m)
    have hakt_lt : a + k < ℓ.length := by omega
    have hk_lt_pi : k < π.length := by omega
    have hroot_ak : prefixRoot start a <+: ℓ.take (a + k) := by
      rcases hroot with ⟨suf, hsuf⟩
      conv_rhs =>
        rw [← hsuf, List.take_append,
          List.take_of_length_le (by rw [length_prefixRoot]; omega)]
      exact List.prefix_append _ _
    have hne_ak : ℓ.take (a + k) ≠ ℓ := by
      intro heq
      have := congrArg List.length heq
      rw [List.length_take_of_le hakt_lt.le] at this
      omega
    let c : Fin 3 → ℕ := fun i ↦ letterFreq i (ℓ.take (a + k))
    have hc_lt : ∀ i : Fin 3, c i < blockSize n i := fun i ↦
      letterFreq_lt_of_strict_prefix_of_mem_defendedPrefixLeavesOf hcap ha hℓ hroot_ak
        (List.take_prefix (a + k) ℓ) hne_ak i
    rw [List.drop_eq_getElem_cons hk_lt_pi] at ih_seq
    rw [Convex.isPeelingSeq_cons_iff] at ih_seq
    obtain ⟨h_ext, h_rem⟩ := ih_seq
    rw [extremePoints_blockOuterState hn hc_lt] at h_ext
    obtain ⟨j, hj_eq⟩ := h_ext
    have hj_mem : π[k] ∈ blockSet n j := by
      rw [hj_eq, ← mem_blockOuterList_iff]
      exact List.getElem_mem (by rw [length_blockOuterList]; exact hc_lt j)
    have h_idx_eq : blockIndexOf n (π[k]) = j := blockIndexOf_of_mem_blockSet hj_mem
    have h_l_eq : ℓ[a + k] = j := by
      rcases hpref with ⟨suf, hsuf⟩
      have h_len_app : a + k < (ℓ ++ suf).length := by rw [List.length_append]; omega
      have h_len_rhs : a + k < (prefixRoot start a ++ simplifiedWord n π).length := by
        rw [← hsuf]; exact h_len_app
      have h1 : ℓ[a + k] = (ℓ ++ suf)[a + k]'h_len_app :=
        (List.getElem_append_left hakt_lt).symm
      have h2 : (ℓ ++ suf)[a + k]'h_len_app =
          (prefixRoot start a ++ simplifiedWord n π)[a + k]'h_len_rhs := by
        simp [hsuf]
      rw [h2, List.getElem_append_right (by rw [length_prefixRoot]; omega)] at h1
      simp only [length_prefixRoot, Nat.add_sub_cancel_left] at h1
      rw [h1]
      simp only [simplifiedWord_def, List.getElem_map, h_idx_eq]
    have h_erase :
        (blockOuterState n c).erase (π[k]) =
          blockOuterState n (Function.update c j (c j + 1)) := by
      rw [hj_eq]
      exact erase_blockOuterState_outermost hc_lt j
    rw [h_erase] at h_rem
    have hfreq_succ :
        (fun i : Fin 3 ↦ letterFreq i (ℓ.take (a + (k + 1)))) =
          Function.update c j (c j + 1) := by
      rw [show a + (k + 1) = (a + k) + 1 by omega, letterFreq_take_add_one hakt_lt, h_l_eq]
    refine ⟨?_, fun t ht ↦ ?_⟩
    · simpa [hfreq_succ] using h_rem
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht_lt | rfl
      · exact ih_pts t ht_lt
      · intro _ _ hft
        simpa [h_l_eq] using hj_eq

private lemma blockOuterState_eq_biUnion_erase {n : ℕ} {c : Fin 3 → ℕ} {L : Fin 3}
    (hL : c L = blockSize n L) :
    blockOuterState n c =
      (Finset.univ.erase L).biUnion fun i : Fin 3 ↦ blockOuterTrunc n i (c i) := by
  conv_lhs =>
    rw [blockOuterState_def, ← Finset.insert_erase (Finset.mem_univ L), Finset.biUnion_insert,
      hL, blockOuterTrunc_self, Finset.empty_union]

private lemma card_blockOuterState_of_letterFreq {n : ℕ} (hn : 4 ≤ n) {start L : Fin 3} {a : ℕ}
    (ha : a < blockSize n start) {ℓ : List (Fin 3)}
    (hℓ : ℓ ∈ defendedPrefixLeavesOf (blockSize n) start L a) :
    (blockOuterState n (fun i ↦ letterFreq i ℓ)).card = n - ℓ.length := by
  have hcap : ∀ i : Fin 3, 0 < blockSize n i := fun i ↦ one_le_blockSize (by omega) i
  have hle : ∀ i : Fin 3, letterFreq i ℓ ≤ blockSize n i := fun i ↦ by
    by_cases hi : i = L
    · subst hi; exact (letterFreq_leading_of_mem_defendedPrefixLeavesOf hcap ha hℓ).le
    · exact (letterFreq_lt_of_mem_defendedPrefixLeavesOf hcap ha hℓ hi).le
  rw [card_blockOuterState]
  have hadd :
      (∑ i : Fin 3, (blockSize n i - letterFreq i ℓ)) + ∑ i : Fin 3, letterFreq i ℓ =
        ∑ i : Fin 3, blockSize n i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
  rw [sum_letterFreq, sum_blockSize] at hadd
  omega

/-- General stopping-time prefix tree decomposition for `blockOuterState n c₀` where
`c₀ = Function.update (fun _ ↦ 0) start a` (`a < blockSize n start`). -/
theorem peelingNumber_blockOuterState_le_sum {n a : ℕ} (hn : 4 ≤ n) {start : Fin 3}
    (ha : a < blockSize n start) :
    Convex.peelingNumber
        (blockOuterState n (Function.update (fun _ : Fin 3 ↦ (0 : ℕ)) start a)) ≤
      ∑ L : Fin 3, ∑ ℓ ∈ defendedPrefixLeavesOf (blockSize n) start L a,
        2 ^ (n - ℓ.length) *
          ∏ i ∈ Finset.univ.erase L, truncPeelingMax (blockSize n i) (letterFreq i ℓ) := by
  classical
  let c₀ : Fin 3 → ℕ := Function.update (fun _ : Fin 3 ↦ (0 : ℕ)) start a
  let P₀ : Finset Pt := blockOuterState n c₀
  have hcap : ∀ i : Fin 3, 0 < blockSize n i := fun i ↦ one_le_blockSize (by omega) i
  let f : List Pt → Σ L : Fin 3, Σ _ℓ : List (Fin 3), List Pt := fun π ↦
    if hπ : Convex.IsPeelingSeq P₀ π then
      let ex := exists_unique_stopping_prefix hcap ha
        (List.prefix_append (prefixRoot start a) (simplifiedWord n π))
        (letterFreq_prefixRoot_append_simplifiedWord hn ha hπ)
      let p := ex.choose
      ⟨p.1, ⟨p.2, π.drop (p.2.length - a)⟩⟩
    else ⟨0, ⟨[], []⟩⟩
  let target : Finset (Σ L : Fin 3, Σ _ℓ : List (Fin 3), List Pt) :=
    Finset.univ.sigma fun L ↦
      (defendedPrefixLeavesOf (blockSize n) start L a).sigma fun ℓ ↦
        Convex.peelingSeqs (blockOuterState n (fun i ↦ letterFreq i ℓ))
  have hf_mem : ∀ π ∈ Convex.peelingSeqs P₀, f π ∈ target := by
    intro π hπ_mem
    have hπ : Convex.IsPeelingSeq P₀ π := (Convex.mem_peelingSeqs_iff).mp hπ_mem
    simp only [f, hπ, ↓reduceDIte, target, Finset.mem_sigma, Finset.mem_univ, true_and]
    set ex := exists_unique_stopping_prefix hcap ha
      (List.prefix_append (prefixRoot start a) (simplifiedWord n π))
      (letterFreq_prefixRoot_append_simplifiedWord hn ha hπ)
    set p := ex.choose
    have hp_spec : p.2 ∈ defendedPrefixLeavesOf (blockSize n) start p.1 a ∧
        p.2 <+: prefixRoot start a ++ simplifiedWord n π := ex.choose_spec.1
    refine ⟨hp_spec.1, (Convex.mem_peelingSeqs_iff).mpr ?_⟩
    have ha_le : a ≤ p.2.length := le_length_of_mem_defendedPrefixLeavesOf hp_spec.1
    have htrace := (trace_peelingSeq_up_to_stopping hn ha hp_spec.1 hπ hp_spec.2
      (p.2.length - a) le_rfl).1
    have htake_full : p.2.take (a + (p.2.length - a)) = p.2 := by
      rw [Nat.add_sub_cancel' ha_le, List.take_length]
    simpa [htake_full] using htrace
  have hf_inj : Set.InjOn f (Convex.peelingSeqs P₀ : Set (List Pt)) := by
    intro π₁ hπ₁_mem π₂ hπ₂_mem heq
    have hπ₁ : Convex.IsPeelingSeq P₀ π₁ := (Convex.mem_peelingSeqs_iff).mp hπ₁_mem
    have hπ₂ : Convex.IsPeelingSeq P₀ π₂ := (Convex.mem_peelingSeqs_iff).mp hπ₂_mem
    simp only [f, hπ₁, hπ₂, ↓reduceDIte] at heq
    set ex₁ := exists_unique_stopping_prefix hcap ha
      (List.prefix_append (prefixRoot start a) (simplifiedWord n π₁))
      (letterFreq_prefixRoot_append_simplifiedWord hn ha hπ₁)
    set ex₂ := exists_unique_stopping_prefix hcap ha
      (List.prefix_append (prefixRoot start a) (simplifiedWord n π₂))
      (letterFreq_prefixRoot_append_simplifiedWord hn ha hπ₂)
    have hL_pair : ex₁.choose.1 = ex₂.choose.1 := (Sigma.ext_iff.mp heq).1
    have h2 :
        (⟨ex₁.choose.2, π₁.drop (ex₁.choose.2.length - a)⟩ :
          Σ _ : List (Fin 3), List Pt) =
        ⟨ex₂.choose.2, π₂.drop (ex₂.choose.2.length - a)⟩ :=
      eq_of_heq (Sigma.ext_iff.mp heq).2
    have hℓ_eq : ex₁.choose.2 = ex₂.choose.2 := (Sigma.ext_iff.mp h2).1
    have hdrop_eq :
        π₁.drop (ex₁.choose.2.length - a) = π₂.drop (ex₂.choose.2.length - a) :=
      eq_of_heq (Sigma.ext_iff.mp h2).2
    set L := ex₁.choose.1
    set ℓ := ex₁.choose.2
    have hℓ_spec₁ : ℓ ∈ defendedPrefixLeavesOf (blockSize n) start L a ∧
        ℓ <+: prefixRoot start a ++ simplifiedWord n π₁ := ex₁.choose_spec.1
    have hℓ_spec₂ : ℓ ∈ defendedPrefixLeavesOf (blockSize n) start L a ∧
        ℓ <+: prefixRoot start a ++ simplifiedWord n π₂ := by
      simpa [L, ℓ, hL_pair, hℓ_eq] using ex₂.choose_spec.1
    set m := ℓ.length - a
    have ha_le : a ≤ ℓ.length := le_length_of_mem_defendedPrefixLeavesOf hℓ_spec₁.1
    have hm_le₁ : m ≤ π₁.length := by
      have := hℓ_spec₁.2.length_le
      simp only [List.length_append, length_prefixRoot, length_simplifiedWord] at this
      omega
    have hm_le₂ : m ≤ π₂.length := by
      have := hℓ_spec₂.2.length_le
      simp only [List.length_append, length_prefixRoot, length_simplifiedWord] at this
      omega
    have hpts₁ := (trace_peelingSeq_up_to_stopping hn ha hℓ_spec₁.1 hπ₁ hℓ_spec₁.2 m le_rfl).2
    have hpts₂ := (trace_peelingSeq_up_to_stopping hn ha hℓ_spec₂.1 hπ₂ hℓ_spec₂.2 m le_rfl).2
    have htake_eq : π₁.take m = π₂.take m := by
      refine List.ext_getElem
        (by rw [List.length_take_of_le hm_le₁, List.length_take_of_le hm_le₂])
        fun t ht₁ ht₂ ↦ ?_
      have ht_m : t < m := by rwa [List.length_take_of_le hm_le₁] at ht₁
      have hℓt : a + t < ℓ.length := by omega
      have hroot_at : prefixRoot start a <+: ℓ.take (a + t) := by
        rcases prefixRoot_prefix_of_mem_defendedPrefixLeavesOf hℓ_spec₁.1 with ⟨suf, hsuf⟩
        conv_rhs =>
          rw [← hsuf, List.take_append,
            List.take_of_length_le (by rw [length_prefixRoot]; omega)]
        exact List.prefix_append _ _
      have hne_at : ℓ.take (a + t) ≠ ℓ := by
        intro heq_take
        have := congrArg List.length heq_take
        rw [List.length_take_of_le hℓt.le] at this
        omega
      have hft : letterFreq (ℓ[a + t]) (ℓ.take (a + t)) < blockSize n (ℓ[a + t]) :=
        letterFreq_lt_of_strict_prefix_of_mem_defendedPrefixLeavesOf hcap ha hℓ_spec₁.1
          hroot_at (List.take_prefix (a + t) ℓ) hne_at (ℓ[a + t])
      rw [List.getElem_take, List.getElem_take,
        hpts₁ t ht_m (lt_of_lt_of_le ht_m hm_le₁) hℓt hft,
        hpts₂ t ht_m (lt_of_lt_of_le ht_m hm_le₂) hℓt hft]
    rw [← List.take_append_drop m π₁, ← List.take_append_drop m π₂, htake_eq]
    congr 1
    simpa [m, ℓ, hℓ_eq] using hdrop_eq
  have hcard : Convex.peelingNumber P₀ ≤ target.card := by
    rw [Convex.peelingNumber_def]
    exact Finset.card_le_card_of_injOn f hf_mem hf_inj
  rw [Finset.card_sigma] at hcard
  refine hcard.trans (Finset.sum_le_sum fun L _ ↦ ?_)
  rw [Finset.card_sigma]
  refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
  rw [← Convex.peelingNumber_def]
  let c : Fin 3 → ℕ := fun i ↦ letterFreq i ℓ
  let B : {i : Fin 3 // i ≠ L} → Finset Pt := fun i ↦ blockOuterTrunc n i.1 (c i.1)
  have hdisj : Pairwise (Function.onFun Disjoint B) := fun i j hij ↦ by
    have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    exact Disjoint.mono (blockOuterTrunc_subset_blockSet n i.1 (c i.1))
      (blockOuterTrunc_subset_blockSet n j.1 (c j.1)) (pairwise_disjoint_blockSet n hij_val)
  have hcov : Finset.univ.biUnion B = blockOuterState n c := by
    rw [blockOuterState_eq_biUnion_erase
      (letterFreq_leading_of_mem_defendedPrefixLeavesOf hcap ha hℓ)]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Subtype.exists, Finset.mem_erase,
      B]
    exact ⟨fun ⟨i, hi, hxi⟩ ↦ ⟨i, ⟨hi, trivial⟩, hxi⟩,
      fun ⟨i, ⟨hi, _⟩, hxi⟩ ↦ ⟨i, hi, hxi⟩⟩
  have hpart := Convex.peelingNumber_partition_le_pow hdisj hcov
  have hsub_card : Fintype.card {i : Fin 3 // i ≠ L} = 2 := by
    fin_cases L <;> decide
  rw [hsub_card, card_blockOuterState_of_letterFreq hn ha hℓ] at hpart
  refine hpart.trans (Nat.mul_le_mul_left _ ?_)
  have hprod_eq :
      (∏ i : {i : Fin 3 // i ≠ L}, Convex.peelingNumber (B i)) =
        ∏ i ∈ Finset.univ.erase L, Convex.peelingNumber (blockOuterTrunc n i (c i)) := by
    symm
    exact Finset.prod_subtype (Finset.univ.erase L)
      (fun i ↦ by simp only [Finset.mem_erase, Finset.mem_univ, and_true])
      (fun i ↦ Convex.peelingNumber (blockOuterTrunc n i (c i)))
  rw [hprod_eq]
  exact Finset.prod_le_prod fun i _ ↦ peelingNumber_blockOuterTrunc_le n i (c i)

/-- Stopping-time defended-prefix leaf decomposition for `leftTrunc n a` when `4 ≤ n` and
`a < blockSize n 0`. -/
theorem peelingNumber_leftTrunc_le_sum_leaves {n a : ℕ} (hn : 4 ≤ n) (ha : a < blockSize n 0) :
    Convex.peelingNumber (leftTrunc n a) ≤
      ∑ L : Fin 3, ∑ ℓ ∈ defendedPrefixLeaves n a L,
        2 ^ (n - ℓ.length) *
          ∏ i ∈ Finset.univ.erase L, truncPeelingMax (blockSize n i) (letterFreq i ℓ) := by
  have h_upd : Function.update (fun _ : Fin 3 ↦ (0 : ℕ)) 0 a = ![a, 0, 0] := by
    ext i; fin_cases i <;> simp
  have h_eq : leftTrunc n a =
      blockOuterState n (Function.update (fun _ : Fin 3 ↦ (0 : ℕ)) 0 a) := by
    rw [leftTrunc_eq_biUnion_rightTrunc_of_lt hn ha, h_upd, blockOuterState_def]
    simp only [blockOuterTrunc_def]
  rw [h_eq]
  simpa only [defendedPrefixLeaves_def] using peelingNumber_blockOuterState_le_sum hn ha

/-- Stopping-time defended-prefix leaf decomposition for `rightTrunc n a` when `4 ≤ n` and
`a < blockSize n 2`. -/
theorem peelingNumber_rightTrunc_le_sum_leaves {n a : ℕ} (hn : 4 ≤ n) (ha : a < blockSize n 2) :
    Convex.peelingNumber (rightTrunc n a) ≤
      ∑ L : Fin 3, ∑ ℓ ∈ rightDefendedPrefixLeaves n a L,
        2 ^ (n - ℓ.length) *
          ∏ i ∈ Finset.univ.erase L, truncPeelingMax (blockSize n i) (letterFreq i ℓ) := by
  have h_upd : Function.update (fun _ : Fin 3 ↦ (0 : ℕ)) 2 a = ![0, 0, a] := by
    ext i; fin_cases i <;> simp
  have h_eq : rightTrunc n a =
      blockOuterState n (Function.update (fun _ : Fin 3 ↦ (0 : ℕ)) 2 a) := by
    rw [rightTrunc_eq_biUnion_rightTrunc_of_lt hn ha, h_upd, blockOuterState_def]
    simp only [blockOuterTrunc_def]
  rw [h_eq]
  simpa only [rightDefendedPrefixLeaves_def] using peelingNumber_blockOuterState_le_sum hn ha

/-! ### 3. Recursive truncation bound and main base-8 peeling upper bound -/

private lemma fin_three_erase_pair (L : Fin 3) :
    ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ i₁ ≠ L ∧ i₂ ≠ L ∧
      (∀ f : Fin 3 → ℝ, ∏ i ∈ Finset.univ.erase L, f i = f i₁ * f i₂) ∧
      (∀ g : Fin 3 → ℕ, ∑ i ∈ Finset.univ.erase L, g i = g i₁ + g i₂) ∧
      (∀ h : Fin 3 → ℕ, h i₁ + h i₂ + h L = ∑ i : Fin 3, h i) := by
  fin_cases L <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · refine ⟨1, 2, by decide, by decide, by decide, fun f ↦ ?_, fun g ↦ ?_, fun h ↦ ?_⟩
    · rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.prod_pair (by decide)]
    · rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.sum_pair (by decide)]
    · rw [Fin.sum_univ_three]; ring
  · refine ⟨0, 2, by decide, by decide, by decide, fun f ↦ ?_, fun g ↦ ?_, fun h ↦ ?_⟩
    · rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide, Finset.prod_pair (by decide)]
    · rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide, Finset.sum_pair (by decide)]
    · rw [Fin.sum_univ_three]; ring
  · refine ⟨0, 1, by decide, by decide, by decide, fun f ↦ ?_, fun g ↦ ?_, fun h ↦ ?_⟩
    · rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.prod_pair (by decide)]
    · rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.sum_pair (by decide)]
    · rw [Fin.sum_univ_three]

private lemma peelingNumber_blockOuterState_le_subexpFactor {n a : ℕ} (hn : 4 ≤ n)
    {start : Fin 3} (ha : a < blockSize n start)
    (ih : ∀ m < n, 1 ≤ m → ∀ b ≤ m,
      (truncPeelingMax m b : ℝ) ≤ subexpFactor m * (8 : ℝ) ^ m * (2 : ℝ) ^ (-(b : ℤ))) :
    (Convex.peelingNumber
        (blockOuterState n (Function.update (fun _ : Fin 3 ↦ (0 : ℕ)) start a)) : ℝ) ≤
      subexpFactor n * (8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ)) := by
  have hcap : ∀ i : Fin 3, 0 < blockSize n i := fun i ↦ one_le_blockSize (by omega) i
  have hsum :
      (Convex.peelingNumber
          (blockOuterState n (Function.update (fun _ : Fin 3 ↦ (0 : ℕ)) start a)) : ℝ) ≤
        ∑ L : Fin 3, ∑ ℓ ∈ defendedPrefixLeavesOf (blockSize n) start L a,
          (2 : ℝ) ^ (n - ℓ.length) *
            ∏ i ∈ Finset.univ.erase L,
              (truncPeelingMax (blockSize n i) (letterFreq i ℓ) : ℝ) := by
    exact_mod_cast peelingNumber_blockOuterState_le_sum hn ha
  refine hsum.trans ?_
  have hL_le : ∀ L : Fin 3,
      (∑ ℓ ∈ defendedPrefixLeavesOf (blockSize n) start L a,
        (2 : ℝ) ^ (n - ℓ.length) *
          ∏ i ∈ Finset.univ.erase L, (truncPeelingMax (blockSize n i) (letterFreq i ℓ) : ℝ)) ≤
      subexpFactor n / 3 * (8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ)) := by
    intro L
    obtain ⟨i₁, i₂, _, hi₁L, hi₂L, hprod, hsum_er, hsum_all⟩ := fin_three_erase_pair L
    have hℓ_le : ∀ ℓ ∈ defendedPrefixLeavesOf (blockSize n) start L a,
        (2 : ℝ) ^ (n - ℓ.length) *
          ∏ i ∈ Finset.univ.erase L, (truncPeelingMax (blockSize n i) (letterFreq i ℓ) : ℝ) ≤
        leafWeight a L ℓ * (subexpFactor n / 3 * (8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ))) := by
      intro ℓ hℓ
      rw [hprod]
      have hx₁ : letterFreq i₁ ℓ ≤ blockSize n i₁ :=
        (letterFreq_lt_of_mem_defendedPrefixLeavesOf hcap ha hℓ hi₁L).le
      have hx₂ : letterFreq i₂ ℓ ≤ blockSize n i₂ :=
        (letterFreq_lt_of_mem_defendedPrefixLeavesOf hcap ha hℓ hi₂L).le
      have hih₁ := ih (blockSize n i₁) (blockSize_lt hn i₁) (one_le_blockSize (by omega) i₁)
        (letterFreq i₁ ℓ) hx₁
      have hih₂ := ih (blockSize n i₂) (blockSize_lt hn i₂) (one_le_blockSize (by omega) i₂)
        (letterFreq i₂ ℓ) hx₂
      have hmul :
          (2 : ℝ) ^ (n - ℓ.length) *
              ((truncPeelingMax (blockSize n i₁) (letterFreq i₁ ℓ) : ℝ) *
                (truncPeelingMax (blockSize n i₂) (letterFreq i₂ ℓ) : ℝ)) ≤
            (2 : ℝ) ^ (n - ℓ.length) *
              (subexpFactor (blockSize n i₁) * (8 : ℝ) ^ blockSize n i₁ *
                (2 : ℝ) ^ (-(letterFreq i₁ ℓ : ℤ))) *
              (subexpFactor (blockSize n i₂) * (8 : ℝ) ^ blockSize n i₂ *
                (2 : ℝ) ^ (-(letterFreq i₂ ℓ : ℤ))) := by
        rw [mul_assoc ((2 : ℝ) ^ (n - ℓ.length))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hih₁ hih₂ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hih₁))
          (pow_nonneg (by norm_num) _)
      have ha_len : a ≤ ℓ.length := le_length_of_mem_defendedPrefixLeavesOf hℓ
      have hlen_n : ℓ.length ≤ n :=
        (length_le_sum_cap_of_mem_defendedPrefixLeavesOf hcap ha hℓ).trans_eq (sum_blockSize n)
      have hBx : blueCount a L ℓ ≤ letterFreq i₁ ℓ + letterFreq i₂ ℓ := by
        simpa [hsum_er] using blueCount_le_sum_letterFreq_ne a L ℓ
      have hleaf := leaf_term_le_weight_mul_third hn (one_le_blockSize (by omega) i₁)
        (blockSize_le_ceil n i₁) (one_le_blockSize (by omega) i₂) (blockSize_le_ceil n i₂)
        ((hsum_all (blockSize n)).trans (sum_blockSize n)) (le_three_mul_blockSize_add_two n L)
        ha_len hlen_n (redCount_add_blueCount ha_len) hBx
      rw [← leafWeight_def] at hleaf
      exact hmul.trans hleaf
    calc
      ∑ ℓ ∈ defendedPrefixLeavesOf (blockSize n) start L a,
          (2 : ℝ) ^ (n - ℓ.length) *
            ∏ i ∈ Finset.univ.erase L, (truncPeelingMax (blockSize n i) (letterFreq i ℓ) : ℝ)
          ≤ ∑ ℓ ∈ defendedPrefixLeavesOf (blockSize n) start L a,
              leafWeight a L ℓ * (subexpFactor n / 3 * (8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ))) :=
        Finset.sum_le_sum hℓ_le
      _ = (∑ ℓ ∈ defendedPrefixLeavesOf (blockSize n) start L a, leafWeight a L ℓ) *
            (subexpFactor n / 3 * (8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ))) :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (subexpFactor n / 3 * (8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ))) :=
        mul_le_mul_of_nonneg_right (sum_defendedPrefixLeavesOf_leafWeight_le_one _ _ _ _)
          (by have := subexpFactor_pos n; positivity)
      _ = subexpFactor n / 3 * (8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ)) := one_mul _
  calc
    ∑ L : Fin 3, ∑ ℓ ∈ defendedPrefixLeavesOf (blockSize n) start L a,
        (2 : ℝ) ^ (n - ℓ.length) *
          ∏ i ∈ Finset.univ.erase L, (truncPeelingMax (blockSize n i) (letterFreq i ℓ) : ℝ)
        ≤ ∑ _L : Fin 3, (subexpFactor n / 3 * (8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ))) :=
      Finset.sum_le_sum fun L _ ↦ hL_le L
    _ = subexpFactor n * (8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      ring

private lemma peelingNumber_leftTrunc_le_subexpFactor_of_four_le {n a : ℕ} (hn : 4 ≤ n)
    (ha : a ≤ n)
    (ih : ∀ m < n, 1 ≤ m → ∀ b ≤ m,
      (truncPeelingMax m b : ℝ) ≤ subexpFactor m * (8 : ℝ) ^ m * (2 : ℝ) ^ (-(b : ℤ))) :
    (Convex.peelingNumber (leftTrunc n a) : ℝ) ≤
      subexpFactor n * (8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ)) := by
  rcases lt_or_ge a (blockSize n 0) with ha_lt | ha_ge
  · have h_upd : Function.update (fun _ : Fin 3 ↦ (0 : ℕ)) 0 a = ![a, 0, 0] := by
      ext i; fin_cases i <;> simp
    have h_eq : leftTrunc n a =
        blockOuterState n (Function.update (fun _ : Fin 3 ↦ (0 : ℕ)) 0 a) := by
      rw [leftTrunc_eq_biUnion_rightTrunc_of_lt hn ha_lt, h_upd, blockOuterState_def]
      simp only [blockOuterTrunc_def]
    rw [h_eq]
    exact peelingNumber_blockOuterState_le_subexpFactor hn ha_lt ih
  · obtain ⟨hx_sum, hpart⟩ := peelingNumber_leftTrunc_le_of_ge hn ha_ge
    let x₂ := min (blockSize n 1) (a - blockSize n 0)
    let x₃ := a - blockSize n 0 - x₂
    have hadd := blockSize_add n
    have hx₂_le : x₂ ≤ blockSize n 1 := min_le_left _ _
    have hx₃_le : x₃ ≤ blockSize n 2 := by dsimp [x₂, x₃]; omega
    have hih₁ := ih (blockSize n 1) (blockSize_lt hn 1) (one_le_blockSize (by omega) 1) x₂ hx₂_le
    have hih₂ := ih (blockSize n 2) (blockSize_lt hn 2) (one_le_blockSize (by omega) 2) x₃ hx₃_le
    have hpart_r : (Convex.peelingNumber (leftTrunc n a) : ℝ) ≤
        (2 : ℝ) ^ (n - a) * (truncPeelingMax (blockSize n 1) x₂ : ℝ) *
          (truncPeelingMax (blockSize n 2) x₃ : ℝ) := by
      exact_mod_cast hpart
    have hmul : (Convex.peelingNumber (leftTrunc n a) : ℝ) ≤
        (2 : ℝ) ^ (n - a) *
          (subexpFactor (blockSize n 1) * (8 : ℝ) ^ blockSize n 1 * (2 : ℝ) ^ (-(x₂ : ℤ))) *
          (subexpFactor (blockSize n 2) * (8 : ℝ) ^ blockSize n 2 * (2 : ℝ) ^ (-(x₃ : ℤ))) := by
      refine hpart_r.trans ?_
      rw [mul_assoc ((2 : ℝ) ^ (n - a)), mul_assoc ((2 : ℝ) ^ (n - a))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hih₁ hih₂ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hih₁))
        (pow_nonneg (by norm_num) _)
    exact hmul.trans (large_trunc_term_le hn (one_le_blockSize (by omega) 1)
      (blockSize_le_ceil n 1) (one_le_blockSize (by omega) 2) (blockSize_le_ceil n 2)
      (by omega : blockSize n 0 + blockSize n 1 + blockSize n 2 = n)
      (le_three_mul_blockSize_add_two n 0) ha_ge ha hx_sum)

private lemma peelingNumber_rightTrunc_le_subexpFactor_of_four_le {n a : ℕ} (hn : 4 ≤ n)
    (ha : a ≤ n)
    (ih : ∀ m < n, 1 ≤ m → ∀ b ≤ m,
      (truncPeelingMax m b : ℝ) ≤ subexpFactor m * (8 : ℝ) ^ m * (2 : ℝ) ^ (-(b : ℤ))) :
    (Convex.peelingNumber (rightTrunc n a) : ℝ) ≤
      subexpFactor n * (8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ)) := by
  rcases lt_or_ge a (blockSize n 2) with ha_lt | ha_ge
  · have h_upd : Function.update (fun _ : Fin 3 ↦ (0 : ℕ)) 2 a = ![0, 0, a] := by
      ext i; fin_cases i <;> simp
    have h_eq : rightTrunc n a =
        blockOuterState n (Function.update (fun _ : Fin 3 ↦ (0 : ℕ)) 2 a) := by
      rw [rightTrunc_eq_biUnion_rightTrunc_of_lt hn ha_lt, h_upd, blockOuterState_def]
      simp only [blockOuterTrunc_def]
    rw [h_eq]
    exact peelingNumber_blockOuterState_le_subexpFactor hn ha_lt ih
  · obtain ⟨hy_sum, hpart⟩ := peelingNumber_rightTrunc_le_of_ge hn ha_ge
    let y₂ := min (blockSize n 1) (a - blockSize n 2)
    let y₁ := a - blockSize n 2 - y₂
    have hadd := blockSize_add n
    have hy₂_le : y₂ ≤ blockSize n 1 := min_le_left _ _
    have hy₁_le : y₁ ≤ blockSize n 0 := by dsimp [y₁, y₂]; omega
    have hih₀ := ih (blockSize n 0) (blockSize_lt hn 0) (one_le_blockSize (by omega) 0) y₁ hy₁_le
    have hih₁ := ih (blockSize n 1) (blockSize_lt hn 1) (one_le_blockSize (by omega) 1) y₂ hy₂_le
    have hpart_r : (Convex.peelingNumber (rightTrunc n a) : ℝ) ≤
        (2 : ℝ) ^ (n - a) * (truncPeelingMax (blockSize n 0) y₁ : ℝ) *
          (truncPeelingMax (blockSize n 1) y₂ : ℝ) := by
      exact_mod_cast hpart
    have hmul : (Convex.peelingNumber (rightTrunc n a) : ℝ) ≤
        (2 : ℝ) ^ (n - a) *
          (subexpFactor (blockSize n 0) * (8 : ℝ) ^ blockSize n 0 * (2 : ℝ) ^ (-(y₁ : ℤ))) *
          (subexpFactor (blockSize n 1) * (8 : ℝ) ^ blockSize n 1 * (2 : ℝ) ^ (-(y₂ : ℤ))) := by
      refine hpart_r.trans ?_
      rw [mul_assoc ((2 : ℝ) ^ (n - a)), mul_assoc ((2 : ℝ) ^ (n - a))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hih₀ hih₁ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hih₀))
        (pow_nonneg (by norm_num) _)
    exact hmul.trans (large_trunc_term_le hn (one_le_blockSize (by omega) 0)
      (blockSize_le_ceil n 0) (one_le_blockSize (by omega) 1) (blockSize_le_ceil n 1)
      (by omega : blockSize n 2 + blockSize n 0 + blockSize n 1 = n)
      (le_three_mul_blockSize_add_two n 2) ha_ge ha hy_sum)

/-- Explicit recursive upper bound: for every `1 ≤ n` and `a ≤ n`,
`truncPeelingMax n a ≤ subexpFactor n * 8 ^ n * 2 ^ (-a)`. -/
theorem truncPeelingMax_le_subexpFactor {n a : ℕ} (hn : 1 ≤ n) (ha : a ≤ n) :
    (truncPeelingMax n a : ℝ) ≤ subexpFactor n * (8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ)) := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn4 | hn4
    · have h6 : (truncPeelingMax n a : ℝ) ≤ 6 := by
        exact_mod_cast truncPeelingMax_le_six_of_le_three (by omega) a
      exact h6.trans (six_le_subexpFactor_mul_eight_pow_two_zpow ha)
    · have ih' : ∀ m < n, 1 ≤ m → ∀ b ≤ m,
          (truncPeelingMax m b : ℝ) ≤ subexpFactor m * (8 : ℝ) ^ m * (2 : ℝ) ^ (-(b : ℤ)) :=
        fun m hmn hm b hb ↦ ih m hmn hm hb
      rw [truncPeelingMax_def, Nat.cast_max]
      exact max_le
        (peelingNumber_leftTrunc_le_subexpFactor_of_four_le hn4 ha ih')
        (peelingNumber_rightTrunc_le_subexpFactor_of_four_le hn4 ha ih')

/-- Existential recursive truncation bound: there exists `M : ℕ → ℝ` with `log (M n) = o(n)` and
`M n > 0` such that `truncPeelingMax n a ≤ M n * 8 ^ n * 2 ^ (-a)` for all `1 ≤ n` and
`a ≤ n`. -/
theorem exists_subexponential_truncPeelingMax_bound :
    ∃ M : ℕ → ℝ,
      (fun n : ℕ ↦ Real.log (M n)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
        (∀ n, 0 < M n) ∧
        ∀ n a, 1 ≤ n → a ≤ n →
          (truncPeelingMax n a : ℝ) ≤ M n * (8 : ℝ) ^ n * (2 : ℝ) ^ (-(a : ℤ)) :=
  ⟨subexpFactor, log_subexpFactor_isLittleO, subexpFactor_pos,
    fun _ _ hn ha ↦ truncPeelingMax_le_subexpFactor hn ha⟩

/-- Explicit peeling-number upper bound for the `n`-point flat recursive configuration `flatSet n`
when `1 ≤ n`. -/
theorem peelingNumber_flatSet_le {n : ℕ} (hn : 1 ≤ n) :
    (Convex.peelingNumber (flatSet n) : ℝ) ≤ subexpFactor n * (8 : ℝ) ^ n := by
  have h := truncPeelingMax_le_subexpFactor hn (Nat.zero_le n)
  simpa [truncPeelingMax_zero] using h

/-- Explicit upper bound `minPeelingNumber 2 n ≤ subexpFactor n * 8 ^ n` for all `1 ≤ n`. -/
theorem minPeelingNumber_two_le_subexpFactor {n : ℕ} (hn : 1 ≤ n) :
    (EuclideanSpace.minPeelingNumber 2 n : ℝ) ≤ subexpFactor n * (8 : ℝ) ^ n := by
  have hmin : EuclideanSpace.minPeelingNumber 2 n ≤ Convex.peelingNumber (flatSet n) := by
    simpa [card_flatSet] using
      EuclideanSpace.minPeelingNumber_le_of_isInGeneralPositionSet
        (isInGeneralPositionSet_flatSet n)
  exact (Nat.cast_le.mpr hmin).trans (peelingNumber_flatSet_le hn)

/-- Base-`(8 + o(1))` upper bound on the minimum planar peeling number: there exists
`ε = o(1)` such that `minPeelingNumber 2 n ≤ (8 + ε n) ^ n` for all `n : ℕ`. -/
theorem minPeelingNumber_two_le_eight_add_littleO :
    ∃ ε : ℕ → ℝ, ε =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ n : ℕ, (EuclideanSpace.minPeelingNumber 2 n : ℝ) ≤ (8 + ε n) ^ n :=
  exists_littleO_eight_add_pow_of_le_subexpFactor
    (by rw [EuclideanSpace.minPeelingNumber_zero_right])
    fun _ hn ↦ minPeelingNumber_two_le_subexpFactor hn

/-- Eventual base-`(8 + δ)` upper bound on the minimum planar peeling number: for every `δ > 0`,
eventually `minPeelingNumber 2 n ≤ (8 + δ) ^ n`. -/
theorem eventually_minPeelingNumber_two_le_eight_add_eps {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, (EuclideanSpace.minPeelingNumber 2 n : ℝ) ≤ (8 + δ) ^ n := by
  obtain ⟨ε, hε, hle⟩ := minPeelingNumber_two_le_eight_add_littleO
  exact eventually_le_eight_add_eps_pow_of_littleO hε hle hδ

end Papers.arxiv_2609_13122
