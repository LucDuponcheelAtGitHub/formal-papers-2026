module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Eisenbrand, Samuel Fiorini, Lars
   Rohwedder, and Jiaye Wei, "Polyhedral extended formulations that approximate the Gomory
   closure for packing problems", arXiv:2607.09222 (v1), https://arxiv.org/abs/2607.09222.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2607_09222.SmallRhsProtocol

/-!
# Correctness, Depth Bounds, and Source Discrepancies for the Small-RHS Protocol

This module proves the correctness and worst-case communication complexity upper bounds for the
generalized Yannakakis deterministic communication protocol `yannakakisProtocol` under standard
Lean axioms, and establishes counterexample witnesses refuting two over-optimistic exact depth
claims in the source paper:

- **Protocol correctness (`yannakakisProtocol_eval_eq_slack`)**:
  For every nonempty downward-closed family `ℱ` of feasible binary supports, valid inequality
  `(c, δ)` with `δ ≤ δ_max`, and feasible support `B ∈ ℱ`, `yannakakisProtocol J ℱ δ_max`
  computes the exact slack `δ - ∑ j ∈ B ∩ J, c j`.
- **Recursive and logarithmic depth bounds**:
  `yannakakisProtocol_depth_le_small`, `yannakakisProtocol_depth_le_rec`,
  `yannakakisProtocol_depth_add_three_le`, `yannakakisProtocol_depth_add_three_le_logb`,
  `yannakakisProtocol_depth_le_two_mul_clog_sq`, and
  `yannakakisProtocol_depth_le_two_mul_clog_sq_of_five_le`.
- **Source discrepancy witnesses (`not_forall_yannakakis_depth_le_one_and_two_log_sq`)**:
  Refutes the claims `f(1, δ) = 1` and `f(n, δ) ≤ 2 δ log² n` (`n ≥ 2, δ ≥ 1`) in
  `main/extended_formulations_small_rhs.tex` via explicit instances `(n = 1, δ_max = 2)` and
  `(n = 2, δ_max = 1)`.

## Main declarations

- `Papers.«arxiv-2607.09222».yannakakisProtocol_eval_eq_slack`
- `Papers.«arxiv-2607.09222».yannakakisProtocol_depth_le_small`
- `Papers.«arxiv-2607.09222».yannakakisProtocol_depth_le_rec`
- `Papers.«arxiv-2607.09222».yannakakisProtocol_depth_add_three_le`
- `Papers.«arxiv-2607.09222».yannakakisProtocol_depth_add_three_le_logb`
- `Papers.«arxiv-2607.09222».yannakakisProtocol_depth_le_two_mul_clog_sq`
- `Papers.«arxiv-2607.09222».yannakakisProtocol_depth_le_two_mul_clog_sq_of_five_le`
- `Papers.«arxiv-2607.09222».not_forall_yannakakis_depth_le_one_and_two_log_sq`

## Source correspondence

Formalizes the correctness analysis, logarithmic communication bound, and depth-claim
discrepancies for `main/extended_formulations_small_rhs.tex` (`arXiv:2607.09222v1`,
Lemma 11, lines 12–63).
-/

public section

namespace Papers.arxiv_2607_09222

/-! ### Correctness of the generalized Yannakakis protocol -/

section ProtocolCorrectness

private lemma empty_mem_of_isDownwardClosedSupports {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ_ne : ℱ.Nonempty) (hℱ_down : IsDownwardClosedSupports ℱ) : ∅ ∈ ℱ := by
  obtain ⟨Y, hY⟩ := hℱ_ne
  exact hℱ_down hY (Finset.empty_subset Y)

private lemma yannakakisProtocol_eval_eq_slack_aux {n : ℕ} (J : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) (δ_max : ℕ)
    (hℱ_ne : ℱ.Nonempty) (hℱ_down : IsDownwardClosedSupports ℱ)
    (a : AliceInput n) (B : BobInput n) (hB : B ∈ ℱ) (ha : a.2 ≤ δ_max)
    (hvalid : ∀ Y ∈ ℱ, ∑ j ∈ Y ∩ J, a.1 j ≤ a.2) :
    (yannakakisProtocol J ℱ δ_max).reachLabel a B = a.2 - ∑ j ∈ B ∩ J, a.1 j := by
  classical
  by_cases hd0 : δ_max = 0
  · subst hd0
    have ha0 : a.2 = 0 := Nat.eq_zero_of_le_zero ha
    have hsum0 : ∑ j ∈ B ∩ J, a.1 j = 0 := by
      have hle := hvalid B hB
      omega
    rw [yannakakisProtocol_eval_zero, ha0, hsum0]
  by_cases hJ2 : J.card ≤ 2
  · exact yannakakisProtocol_eval_card_le_two J ℱ hd0 hJ2 a B ha
  have hJ2' : 2 < J.card := Nat.lt_of_not_ge hJ2
  have hEmpty : ∅ ∈ ℱ := empty_mem_of_isDownwardClosedSupports hℱ_ne hℱ_down
  by_cases h2 : ∃ S, S ⊆ B ∩ J ∧ S.card ≤ δ_max ∧ J.card ≤ 2 * forcingCard J ℱ S
  · obtain ⟨S, hSBJ, hScard, hSforc, hJ'le, heval⟩ :=
      yannakakisProtocol_eval_rule2 J ℱ hd0 hJ2' a h2
    set J' := (J \ forcingSet J ℱ S) \ S
    set ℱ' := (ℱ.filter fun Y ↦ S ⊆ Y).image fun Y ↦ Y ∩ J'
    have hSB : S ⊆ B := hSBJ.trans Finset.inter_subset_left
    have hSJ : S ⊆ J := hSBJ.trans Finset.inter_subset_right
    have hDisjJS : Disjoint J' S := disjoint_sdiff_self_left
    have hDisjFB : Disjoint (forcingSet J ℱ S) B := disjoint_forcingSet_of_subset hSB hB
    have hB' : B ∩ J' ∈ ℱ' := by
      refine Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hSB⟩, rfl⟩
    have hℱ'_ne : ℱ'.Nonempty := ⟨B ∩ J', hB'⟩
    have hℱ'_down : IsDownwardClosedSupports ℱ' := by
      intro Y' Z' hY' hZ'
      rcases Finset.mem_image.mp hY' with ⟨Y, hYf, rfl⟩
      rcases Finset.mem_filter.mp hYf with ⟨hY, hSY⟩
      have hZ'J' : Z' ⊆ J' := hZ'.trans Finset.inter_subset_right
      have hZ'Y : Z' ⊆ Y := hZ'.trans Finset.inter_subset_left
      refine Finset.mem_image.mpr ⟨Z' ∪ S, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · exact hℱ_down hY (Finset.union_subset hZ'Y hSY)
      · exact Finset.subset_union_right
      · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hZ'J',
          Finset.disjoint_iff_inter_eq_empty.mp hDisjJS.symm, Finset.union_empty]
    have hvalid' : ∀ Y' ∈ ℱ', ∑ j ∈ Y' ∩ J', a.1 j ≤ a.2 - ∑ j ∈ S, a.1 j := by
      intro Y' hY'
      rcases Finset.mem_image.mp hY' with ⟨Y, hYf, rfl⟩
      rcases Finset.mem_filter.mp hYf with ⟨hY, hSY⟩
      have hJ'J : J' ⊆ J := Finset.sdiff_subset.trans Finset.sdiff_subset
      have hsub : (Y ∩ J') ∪ S ⊆ Y ∩ J := by
        refine Finset.union_subset ?_ (Finset.subset_inter hSY hSJ)
        exact Finset.inter_subset_inter_left hJ'J
      have hdisj : Disjoint (Y ∩ J') S := hDisjJS.mono_left Finset.inter_subset_right
      have hsum_add : (∑ j ∈ Y ∩ J', a.1 j) + (∑ j ∈ S, a.1 j) ≤ a.2 := by
        rw [← Finset.sum_union hdisj]
        exact (Finset.sum_le_sum_of_subset hsub).trans (hvalid Y hY)
      rw [Finset.inter_assoc, Finset.inter_self]
      omega
    have hIH := yannakakisProtocol_eval_eq_slack_aux J' ℱ' δ_max hℱ'_ne hℱ'_down
      (a.1, a.2 - ∑ j ∈ S, a.1 j) (B ∩ J') hB' (Nat.sub_le_of_le_add (by omega)) hvalid'
    have hBJ_eq : B ∩ J = (B ∩ J') ∪ S := by
      ext j
      simp only [Finset.mem_inter, Finset.mem_union, J', Finset.mem_sdiff]
      constructor
      · rintro ⟨hjB, hjJ⟩
        by_cases hjS : j ∈ S
        · exact Or.inr hjS
        · have hjF : j ∉ forcingSet J ℱ S := Finset.disjoint_right.mp hDisjFB hjB
          exact Or.inl ⟨hjB, ⟨hjJ, hjF⟩, hjS⟩
      · rintro (⟨hjB, ⟨hjJ, _⟩, _⟩ | hjS)
        · exact ⟨hjB, hjJ⟩
        · exact ⟨hSB hjS, hSJ hjS⟩
    have hdisj_BJ'S : Disjoint (B ∩ J') S := hDisjJS.mono_left Finset.inter_subset_right
    have hsum_BJ : ∑ j ∈ B ∩ J, a.1 j = (∑ j ∈ B ∩ J', a.1 j) + ∑ j ∈ S, a.1 j := by
      rw [hBJ_eq, Finset.sum_union hdisj_BJ'S]
    rw [heval, ← yannakakisProtocol_eval_inter_eq, hIH, Finset.inter_assoc, Finset.inter_self,
      hsum_BJ, Nat.sub_sub, add_comm]
  · by_cases h3 : ∃ S, IsTightSet J ℱ a.1 a.2 S ∧ 2 * forcingCard J ℱ S < J.card
    · obtain ⟨S, hS, hSforc, hJ'le, heval⟩ :=
        yannakakisProtocol_eval_rule3 J ℱ hd0 hJ2' ha h2 h3
      set J' := forcingSet J ℱ S
      set ℱ' := (ℱ.filter fun Y ↦ Y ∩ S = B ∩ S).image fun Y ↦ Y ∩ J'
      have hJ'J : J' ⊆ J := forcingSet_subset J ℱ S
      have hSJ : S ⊆ J := hS.1.trans (Finset.filter_subset _ _)
      have hDisjJ'S : Disjoint J' S := disjoint_forcingSet_of_subset Finset.Subset.rfl hS.2.2
      have hB' : B ∩ J' ∈ ℱ' :=
        Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, rfl⟩, rfl⟩
      have hℱ'_ne : ℱ'.Nonempty := ⟨B ∩ J', hB'⟩
      have hℱ'_down : IsDownwardClosedSupports ℱ' := by
        intro Y' Z' hY' hZ'
        rcases Finset.mem_image.mp hY' with ⟨Y, hYf, rfl⟩
        rcases Finset.mem_filter.mp hYf with ⟨hY, hYS⟩
        have hZ'J' : Z' ⊆ J' := hZ'.trans Finset.inter_subset_right
        have hZ'Y : Z' ⊆ Y := hZ'.trans Finset.inter_subset_left
        have hDisjZ'S : Disjoint Z' S := hDisjJ'S.mono_left hZ'J'
        refine Finset.mem_image.mpr ⟨Z' ∪ (B ∩ S), Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · refine hℱ_down hY (Finset.union_subset hZ'Y ?_)
          rw [← hYS]
          exact Finset.inter_subset_left
        · rw [Finset.union_inter_distrib_right,
            Finset.disjoint_iff_inter_eq_empty.mp hDisjZ'S, Finset.empty_union,
            Finset.inter_assoc, Finset.inter_self]
        · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hZ'J',
            Finset.disjoint_iff_inter_eq_empty.mp
              (hDisjJ'S.symm.mono_left Finset.inter_subset_right),
            Finset.union_empty]
      have hvalid' : ∀ Y' ∈ ℱ', ∑ j ∈ Y' ∩ J', a.1 j ≤ a.2 - ∑ j ∈ B ∩ S, a.1 j := by
        intro Y' hY'
        rcases Finset.mem_image.mp hY' with ⟨Y, hYf, rfl⟩
        rcases Finset.mem_filter.mp hYf with ⟨hY, hYS⟩
        have hsub : (Y ∩ J') ∪ (B ∩ S) ⊆ Y ∩ J := by
          refine Finset.union_subset (Finset.inter_subset_inter_left hJ'J) ?_
          rw [← hYS]
          exact Finset.inter_subset_inter_left hSJ
        have hdisj : Disjoint (Y ∩ J') (B ∩ S) :=
          hDisjJ'S.mono Finset.inter_subset_right Finset.inter_subset_right
        have hsum_add : (∑ j ∈ Y ∩ J', a.1 j) + (∑ j ∈ B ∩ S, a.1 j) ≤ a.2 := by
          rw [← Finset.sum_union hdisj]
          exact (Finset.sum_le_sum_of_subset hsub).trans (hvalid Y hY)
        rw [Finset.inter_assoc, Finset.inter_self]
        omega
      have hIH := yannakakisProtocol_eval_eq_slack_aux J' ℱ' δ_max hℱ'_ne hℱ'_down
        (a.1, a.2 - ∑ j ∈ B ∩ S, a.1 j) (B ∩ J') hB' (Nat.sub_le_of_le_add (by omega)) hvalid'
      have hdisj_BJ'BS : Disjoint (B ∩ J') (B ∩ S) :=
        hDisjJ'S.mono Finset.inter_subset_right Finset.inter_subset_right
      have hsub_BJ : (B ∩ J') ∪ (B ∩ S) ⊆ B ∩ J :=
        Finset.union_subset (Finset.inter_subset_inter_left hJ'J)
          (Finset.inter_subset_inter_left hSJ)
      have hdiff_zero : ∀ j ∈ B ∩ J, j ∉ (B ∩ J') ∪ (B ∩ S) → a.1 j = 0 := by
        intro j hjBJ hjU
        rcases Finset.mem_inter.mp hjBJ with ⟨hjB, hjJ⟩
        have hjJ' : j ∉ J' := fun h ↦ hjU (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hjB, h⟩))
        have hjS : j ∉ S := fun h ↦ hjU (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hjB, h⟩))
        by_contra hpos
        have hmem : j ∈ (J.filter fun j' ↦ 0 < a.1 j') \ S :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hjJ, Nat.pos_of_ne_zero hpos⟩, hjS⟩
        exact hjJ' (hS.diff_subset_forcingSet hvalid hmem)
      have hsum_BJ : ∑ j ∈ B ∩ J, a.1 j = (∑ j ∈ B ∩ J', a.1 j) + ∑ j ∈ B ∩ S, a.1 j := by
        rw [← Finset.sum_union hdisj_BJ'BS]
        exact (Finset.sum_subset hsub_BJ hdiff_zero).symm
      rw [heval, ← yannakakisProtocol_eval_inter_eq, hIH, Finset.inter_assoc, Finset.inter_self,
        hsum_BJ, Nat.sub_sub, add_comm]
    · have heval := yannakakisProtocol_eval_rule4 J ℱ hd0 hJ2' h2 h3
      set ℱ' := ℱ.filter fun Y ↦
        ∀ S ⊆ J, S.card ≤ δ_max → J.card ≤ 2 * forcingCard J ℱ S → ¬ (S ⊆ Y)
      have ha_pos : 1 ≤ a.2 := by
        by_contra hlt
        have ha0 : a.2 = 0 := by omega
        have htight0 : IsTightSet J ℱ a.1 a.2 ∅ := ⟨Finset.empty_subset _, by simp [ha0], hEmpty⟩
        have hforc0 : 2 * forcingCard J ℱ ∅ < J.card := by
          by_contra hge
          exact h2 ⟨∅, Finset.empty_subset _, Nat.zero_le _, not_lt.mp hge⟩
        exact h3 ⟨∅, htight0, hforc0⟩
      have hB' : B ∈ ℱ' := by
        refine Finset.mem_filter.mpr ⟨hB, fun S hSJ hScard hSforc hSB ↦ ?_⟩
        exact h2 ⟨S, Finset.subset_inter hSB hSJ, hScard, hSforc⟩
      have hℱ'_ne : ℱ'.Nonempty := ⟨B, hB'⟩
      have hℱ'_down : IsDownwardClosedSupports ℱ' := by
        intro Y Z hY hZY
        rcases Finset.mem_filter.mp hY with ⟨hYℱ, hYforb⟩
        exact Finset.mem_filter.mpr ⟨hℱ_down hYℱ hZY,
          fun S hSJ hScard hSforc hSZ ↦ hYforb S hSJ hScard hSforc (hSZ.trans hZY)⟩
      have hvalid' : ∀ Y ∈ ℱ', ∑ j ∈ Y ∩ J, a.1 j ≤ a.2 - 1 := by
        intro Y hY
        rcases Finset.mem_filter.mp hY with ⟨hYℱ, hYforb⟩
        have hle := hvalid Y hYℱ
        by_contra hgt
        have heq : ∑ j ∈ Y ∩ J, a.1 j = a.2 := by omega
        set S := (Y ∩ J).filter fun j ↦ 0 < a.1 j
        have hSYJ : S ⊆ Y ∩ J := Finset.filter_subset _ _
        have hSY : S ⊆ Y := hSYJ.trans Finset.inter_subset_left
        have hSJ : S ⊆ J := hSYJ.trans Finset.inter_subset_right
        have hSpos : S ⊆ J.filter fun j ↦ 0 < a.1 j := by
          intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hjYJ, hpos⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hjYJ).2, hpos⟩
        have hSsum : ∑ j ∈ S, a.1 j = a.2 := by
          rw [← heq]
          refine Finset.sum_subset hSYJ fun j _ hjS ↦ ?_
          by_contra hne
          exact hjS (Finset.mem_filter.mpr ⟨‹_›, Nat.pos_of_ne_zero hne⟩)
        have htight : IsTightSet J ℱ a.1 a.2 S := ⟨hSpos, hSsum, hℱ_down hYℱ hSY⟩
        have hforc : 2 * forcingCard J ℱ S < J.card := by
          by_contra hge
          exact hYforb S hSJ (htight.card_le.trans ha) (not_lt.mp hge) hSY
        exact h3 ⟨S, htight, hforc⟩
      have hIH := yannakakisProtocol_eval_eq_slack_aux J ℱ' (δ_max - 1) hℱ'_ne hℱ'_down
        (a.1, a.2 - 1) B hB' (Nat.sub_le_sub_right ha 1) hvalid'
      dsimp only at hIH
      have hBsum := hvalid' B hB'
      rw [heval, hIH]
      omega
termination_by (J.card, δ_max)
decreasing_by
  · exact Prod.Lex.left _ _ (Nat.lt_of_le_of_lt hJ'le (by omega))
  · exact Prod.Lex.left _ _ (Nat.lt_of_le_of_lt hJ'le (by omega))
  · exact Prod.Lex.right _ (by omega)

/-- **Correctness of `yannakakisProtocol`.** For every nonempty downward-closed family `ℱ` of
feasible binary supports, valid inequality `(c, δ)` with `δ ≤ δ_max`, and feasible support
`B ∈ ℱ`, `yannakakisProtocol J ℱ δ_max` evaluates to the exact slack `δ - ∑ j ∈ B ∩ J, c j`. -/
theorem yannakakisProtocol_eval_eq_slack {n : ℕ} (J : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) (δ_max : ℕ)
    (hℱ_ne : ℱ.Nonempty) (hℱ_down : IsDownwardClosedSupports ℱ)
    {a : AliceInput n} {B : BobInput n} (hB : B ∈ ℱ) (ha : a.2 ≤ δ_max)
    (hvalid : ∀ Y ∈ ℱ, ∑ j ∈ Y ∩ J, a.1 j ≤ a.2) :
    (yannakakisProtocol J ℱ δ_max).reachLabel a B = a.2 - ∑ j ∈ B ∩ J, a.1 j :=
  yannakakisProtocol_eval_eq_slack_aux J ℱ δ_max hℱ_ne hℱ_down a B hB ha hvalid

end ProtocolCorrectness

/-! ### Worst-case depth recurrence and logarithmic upper bounds -/

section ProtocolDepth

private def protocolDepthRec (k δ : ℕ) : ℕ :=
  δ * k * (k + 3) / 2 + 3 * k - 2

private lemma two_dvd_mul_add_three (k : ℕ) : 2 ∣ k * (k + 3) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine ⟨m * (m + m + 3), ?_⟩
    ring
  · refine ⟨(2 * m + 1) * (m + 2), ?_⟩
    ring

private lemma two_mul_protocolDepthRec_half (k δ : ℕ) :
    2 * (δ * k * (k + 3) / 2) = δ * k * (k + 3) := by
  have hdvd : 2 ∣ δ * k * (k + 3) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (two_dvd_mul_add_three k) δ
  exact Nat.mul_div_cancel' hdvd

private lemma protocolDepthRec_one (δ : ℕ) : protocolDepthRec 1 δ = 2 * δ + 1 := by
  simp only [protocolDepthRec]
  have h : 2 * (δ * 1 * 4 / 2) = δ * 1 * 4 := two_mul_protocolDepthRec_half 1 δ
  omega

private lemma protocolDepthRec_mono_left {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) (δ : ℕ) :
    protocolDepthRec k₁ δ ≤ protocolDepthRec k₂ δ := by
  simp only [protocolDepthRec]
  have h1 := two_mul_protocolDepthRec_half k₁ δ
  have h2 := two_mul_protocolDepthRec_half k₂ δ
  have hmul : δ * k₁ * (k₁ + 3) ≤ δ * k₂ * (k₂ + 3) := by gcongr
  omega

private lemma two_le_protocolDepthRec {k δ : ℕ} (hk : 1 ≤ k) (hδ : 1 ≤ δ) :
    2 ≤ protocolDepthRec k δ := by
  have hmono := protocolDepthRec_mono_left le_rfl hk δ
  rw [protocolDepthRec_one] at hmono
  omega

private lemma protocolDepthRec_step {k δ : ℕ} (hk : 2 ≤ k) :
    3 + δ * (k + 1) + protocolDepthRec (k - 1) δ = protocolDepthRec k δ := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, protocolDepthRec]
  have h1 := two_mul_protocolDepthRec_half k' δ
  have h2 := two_mul_protocolDepthRec_half (k' + 1) δ
  have hdiff : δ * (k' + 1) * (k' + 4) = δ * k' * (k' + 3) + 2 * (δ * (k' + 2)) := by ring
  have hk_add1 : k' + 1 + 1 = k' + 2 := by omega
  have hk_add3 : k' + 1 + 3 = k' + 4 := by omega
  rw [hk_add1, hk_add3] at *
  omega

private lemma protocolDepthRec_step_delta {k δ : ℕ} (hk : 1 ≤ k) (hδ : 2 ≤ δ) :
    2 + protocolDepthRec k (δ - 1) ≤ protocolDepthRec k δ := by
  obtain ⟨δ', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : δ ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, protocolDepthRec]
  have h1 := two_mul_protocolDepthRec_half k δ'
  have h2 := two_mul_protocolDepthRec_half k (δ' + 1)
  have hdiff : (δ' + 1) * k * (k + 3) = δ' * k * (k + 3) + k * (k + 3) := by ring
  have hk4 : 4 ≤ k * (k + 3) := by nlinarith
  omega

private lemma clog_two_succ_le (δ : ℕ) (hδ : 1 ≤ δ) : Nat.clog 2 (δ + 1) ≤ δ := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  induction δ, hδ using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ']
    omega

private lemma clog_two_half_le {m₁ m₂ : ℕ} (hm₂ : 2 < m₂) (hle : m₁ ≤ m₂ / 2) :
    Nat.clog 2 m₁ ≤ Nat.clog 2 m₂ - 1 := by
  have hclog_pos : 1 ≤ Nat.clog 2 m₂ := by
    rw [← Nat.lt_iff_add_one_le, Nat.lt_clog_iff_pow_lt (by decide), pow_zero]
    omega
  rw [Nat.clog_le_iff_le_pow (by decide)]
  have hpow := Nat.le_pow_clog (by decide : 1 < 2) m₂
  have hsplit : 2 ^ Nat.clog 2 m₂ = 2 * 2 ^ (Nat.clog 2 m₂ - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hclog_pos]
  omega

private lemma yannakakisProtocol_depth_le_aux {n : ℕ} (J : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) (δ_max : ℕ) (hd : 1 ≤ δ_max) :
    (yannakakisProtocol J ℱ δ_max).depth ≤
      protocolDepthRec (max 1 (Nat.clog 2 J.card)) δ_max := by
  have hd0 : δ_max ≠ 0 := by omega
  by_cases hJ2 : J.card ≤ 2
  · have hclog1 : Nat.clog 2 J.card ≤ 1 :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr (by simpa using hJ2)
    have hmax : max 1 (Nat.clog 2 J.card) = 1 := max_eq_left hclog1
    rw [hmax, protocolDepthRec_one]
    exact (yannakakisProtocol_depth_card_le_two J ℱ hd0 hJ2).trans
      (by have := clog_two_succ_le δ_max hd; omega)
  · have hJ2' : 2 < J.card := Nat.lt_of_not_ge hJ2
    have hclog2 : 2 ≤ Nat.clog 2 J.card := by
      rw [← Nat.lt_iff_add_one_le, Nat.lt_clog_iff_pow_lt (by decide), pow_one]
      exact hJ2'
    have hmax : max 1 (Nat.clog 2 J.card) = Nat.clog 2 J.card := max_eq_right (by omega)
    rw [hmax]
    have hHalf : ∀ (J' : Finset (Fin n)) (ℱ' : Finset (Finset (Fin n))),
        J'.card ≤ J.card / 2 →
        (yannakakisProtocol J' ℱ' δ_max).depth ≤
          protocolDepthRec (Nat.clog 2 J.card - 1) δ_max := by
      intro J' ℱ' hJ'
      have hIH := yannakakisProtocol_depth_le_aux J' ℱ' δ_max hd
      refine hIH.trans (protocolDepthRec_mono_left (le_max_left _ _) ?_ δ_max)
      exact max_le (by omega) (clog_two_half_le hJ2' hJ')
    have hPred : ∀ ℱ' : Finset (Finset (Fin n)),
        (yannakakisProtocol J ℱ' (δ_max - 1)).depth ≤
          protocolDepthRec (Nat.clog 2 J.card) δ_max - 2 := by
      intro ℱ'
      by_cases hδ1 : δ_max = 1
      · subst hδ1
        rw [Nat.sub_self, yannakakisProtocol_depth_zero]
        exact Nat.zero_le _
      · have hδ2 : 2 ≤ δ_max := by omega
        have hIH := yannakakisProtocol_depth_le_aux J ℱ' (δ_max - 1) (by omega)
        rw [hmax] at hIH
        have hstep := protocolDepthRec_step_delta (k := Nat.clog 2 J.card) (by omega) hδ2
        omega
    have h2le : 2 ≤ protocolDepthRec (Nat.clog 2 J.card) δ_max :=
      two_le_protocolDepthRec (by omega) hd
    refine (yannakakisProtocol_depth_step J ℱ hd0 hJ2' hHalf hPred).trans ?_
    refine max_le ?_ (by omega)
    exact (protocolDepthRec_step hclog2).le
termination_by (J.card, δ_max)
decreasing_by
  · exact Prod.Lex.left _ _ (Nat.lt_of_le_of_lt hJ' (by omega))
  · exact Prod.Lex.right _ (by omega)

/-- Small-support depth upper bound for `yannakakisProtocol` when `J.card ≤ 2`. -/
theorem yannakakisProtocol_depth_le_small {n : ℕ} (J : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) (δ_max : ℕ) (hJ : J.card ≤ 2) :
    (yannakakisProtocol J ℱ δ_max).depth ≤ 2 * δ_max + 1 := by
  by_cases hd0 : δ_max = 0
  · subst hd0
    rw [yannakakisProtocol_depth_zero]
    omega
  · have hle := yannakakisProtocol_depth_card_le_two J ℱ hd0 hJ
    have hclog := clog_two_succ_le δ_max (by omega)
    omega

/-- Recursive depth upper bound for `yannakakisProtocol` when `1 ≤ δ_max` and `2 < J.card`. -/
theorem yannakakisProtocol_depth_le_rec {n : ℕ} (J : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) {δ_max : ℕ} (hd : 1 ≤ δ_max) (hJ : 2 < J.card) :
    (yannakakisProtocol J ℱ δ_max).depth ≤
      δ_max * Nat.clog 2 J.card * (Nat.clog 2 J.card + 3) / 2 + 3 * Nat.clog 2 J.card - 2 := by
  have hclog2 : 2 ≤ Nat.clog 2 J.card := by
    rw [← Nat.lt_iff_add_one_le, Nat.lt_clog_iff_pow_lt (by decide), pow_one]
    exact hJ
  have h := yannakakisProtocol_depth_le_aux J ℱ δ_max hd
  rwa [max_eq_right (by omega)] at h

/-- **Logarithmic depth bound.** For `1 ≤ δ_max` and `33 ≤ J.card`,
`(yannakakisProtocol J ℱ δ_max).depth + 3 ≤ 2 * δ_max * (Nat.clog 2 J.card - 1) ^ 2`. -/
theorem yannakakisProtocol_depth_add_three_le {n : ℕ} (J : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) {δ_max : ℕ} (hd : 1 ≤ δ_max) (hJ : 33 ≤ J.card) :
    (yannakakisProtocol J ℱ δ_max).depth + 3 ≤ 2 * δ_max * (Nat.clog 2 J.card - 1) ^ 2 := by
  set k := Nat.clog 2 J.card
  have hk6 : 6 ≤ k := by
    rw [← Nat.lt_iff_add_one_le, Nat.lt_clog_iff_pow_lt (by decide)]
    omega
  have hrec := yannakakisProtocol_depth_le_rec J ℱ hd (by omega)
  change (yannakakisProtocol J ℱ δ_max).depth ≤ δ_max * k * (k + 3) / 2 + 3 * k - 2 at hrec
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk6
  rw [hm] at hrec ⊢
  have hhalf := two_mul_protocolDepthRec_half (m + 6) δ_max
  have h69 : m + 6 + 3 = m + 9 := by omega
  have h51 : m + 6 - 1 = m + 5 := by omega
  rw [h69] at hrec hhalf
  rw [h51]
  have hdm : 3 * m ^ 2 + 25 * m + 46 ≤ δ_max * (3 * m ^ 2 + 25 * m + 46) :=
    Nat.le_mul_of_pos_left _ hd
  have hid : 4 * δ_max * (m + 5) ^ 2 =
      δ_max * (m + 6) * (m + 9) + δ_max * (3 * m ^ 2 + 25 * m + 46) := by ring
  have h42 : 4 * δ_max * (m + 5) ^ 2 = 2 * (2 * δ_max * (m + 5) ^ 2) := by ring
  have h6m : 6 * (m + 6) + 2 ≤ 3 * m ^ 2 + 25 * m + 46 := by nlinarith
  omega

/-- Real-logarithm form of `yannakakisProtocol_depth_add_three_le` for `1 ≤ δ_max` and
`33 ≤ J.card`. -/
theorem yannakakisProtocol_depth_add_three_le_logb {n : ℕ} (J : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) {δ_max : ℕ} (hd : 1 ≤ δ_max) (hJ : 33 ≤ J.card) :
    ((yannakakisProtocol J ℱ δ_max).depth + 3 : ℝ) ≤
      2 * (δ_max : ℝ) * (Real.logb 2 (J.card : ℝ)) ^ 2 := by
  set k := Nat.clog 2 J.card
  have hk6 : 6 ≤ k := by
    rw [← Nat.lt_iff_add_one_le, Nat.lt_clog_iff_pow_lt (by decide)]
    omega
  have hpow_lt : 2 ^ (k - 1) < J.card := by
    by_contra hle
    have hc : k ≤ k - 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr (not_lt.mp hle)
    omega
  have hpow_lt_real : (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ)) < (J.card : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hpow_lt
  have hlt_logb : ((k - 1 : ℕ) : ℝ) < Real.logb 2 (J.card : ℝ) :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mpr hpow_lt_real
  have hsq : ((k - 1 : ℕ) : ℝ) ^ 2 ≤ (Real.logb 2 (J.card : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hlt_logb.le 2
  have hnat : ((yannakakisProtocol J ℱ δ_max).depth + 3 : ℝ) ≤
      (2 * δ_max * (k - 1) ^ 2 : ℕ) := by
    exact_mod_cast yannakakisProtocol_depth_add_three_le J ℱ hd hJ
  calc
    ((yannakakisProtocol J ℱ δ_max).depth + 3 : ℝ) ≤ (2 * δ_max * (k - 1) ^ 2 : ℕ) := hnat
    _ = 2 * (δ_max : ℝ) * ((k - 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
    _ ≤ 2 * (δ_max : ℝ) * (Real.logb 2 (J.card : ℝ)) ^ 2 := by
      gcongr

/-- General quadratic-in-`Nat.clog` depth upper bound holding for all `J` and `δ_max`. -/
theorem yannakakisProtocol_depth_le_two_mul_clog_sq {n : ℕ} (J : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) (δ_max : ℕ) :
    (yannakakisProtocol J ℱ δ_max).depth ≤ 2 * δ_max * (Nat.clog 2 J.card + 1) ^ 2 := by
  by_cases hd0 : δ_max = 0
  · subst hd0
    rw [yannakakisProtocol_depth_zero]
    simp
  have hd : 1 ≤ δ_max := Nat.pos_of_ne_zero hd0
  by_cases hJ1 : J.card ≤ 1
  · have hle := yannakakisProtocol_depth_card_le_two J ℱ hd0 (by omega)
    have hclog := clog_two_succ_le δ_max hd
    have hsq : 1 ≤ (Nat.clog 2 J.card + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have h2 : 2 * δ_max ≤ 2 * δ_max * (Nat.clog 2 J.card + 1) ^ 2 := by nlinarith
    omega
  by_cases hJ2 : J.card ≤ 2
  · have hJeq : J.card = 2 := by omega
    have hle := yannakakisProtocol_depth_le_small J ℱ δ_max hJ2
    have hclog : Nat.clog 2 J.card = 1 := by rw [hJeq]; decide
    rw [hclog]
    omega
  · have hJ2' : 2 < J.card := by omega
    have hrec := yannakakisProtocol_depth_le_rec J ℱ hd hJ2'
    set k := Nat.clog 2 J.card
    have hhalf := two_mul_protocolDepthRec_half k δ_max
    have hk_sq : k ≤ k ^ 2 := by
      rcases k with _ | k <;> nlinarith
    have hdelta_mul : 3 * k ^ 2 + 5 * k + 4 ≤ δ_max * (3 * k ^ 2 + 5 * k + 4) :=
      Nat.le_mul_of_pos_left _ hd
    have hmain : δ_max * k * (k + 3) + 6 * k ≤ 4 * δ_max * (k + 1) ^ 2 + 4 := by
      have hid1 : 4 * δ_max * (k + 1) ^ 2 =
          δ_max * k * (k + 3) + δ_max * (3 * k ^ 2 + 5 * k + 4) := by ring
      linarith
    have h42 : 4 * δ_max * (k + 1) ^ 2 = 2 * (2 * δ_max * (k + 1) ^ 2) := by ring
    omega

/-- Tighter quadratic-in-`Nat.clog` depth upper bound when `5 ≤ J.card`. -/
theorem yannakakisProtocol_depth_le_two_mul_clog_sq_of_five_le {n : ℕ} (J : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) (δ_max : ℕ) (hJ : 5 ≤ J.card) :
    (yannakakisProtocol J ℱ δ_max).depth ≤ 2 * δ_max * (Nat.clog 2 J.card) ^ 2 := by
  by_cases hd0 : δ_max = 0
  · subst hd0
    rw [yannakakisProtocol_depth_zero]
    simp
  have hd : 1 ≤ δ_max := Nat.pos_of_ne_zero hd0
  set k := Nat.clog 2 J.card
  have hk3 : 3 ≤ k := by
    rw [← Nat.lt_iff_add_one_le, Nat.lt_clog_iff_pow_lt (by decide)]
    omega
  have hrec := yannakakisProtocol_depth_le_rec J ℱ hd (by omega)
  change (yannakakisProtocol J ℱ δ_max).depth ≤ δ_max * k * (k + 3) / 2 + 3 * k - 2 at hrec
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk3
  rw [hm] at hrec ⊢
  have hhalf := two_mul_protocolDepthRec_half (m + 3) δ_max
  have h36 : m + 3 + 3 = m + 6 := by omega
  rw [h36] at hrec hhalf
  have hdm : 3 * m ^ 2 + 15 * m + 18 ≤ δ_max * (3 * m ^ 2 + 15 * m + 18) :=
    Nat.le_mul_of_pos_left _ hd
  have hid : 4 * δ_max * (m + 3) ^ 2 =
      δ_max * (m + 3) * (m + 6) + δ_max * (3 * m ^ 2 + 15 * m + 18) := by ring
  have h42 : 4 * δ_max * (m + 3) ^ 2 = 2 * (2 * δ_max * (m + 3) ^ 2) := by ring
  have h6m : 6 * (m + 3) ≤ 3 * m ^ 2 + 15 * m + 22 := by nlinarith
  omega

end ProtocolDepth

/-! ### Source erratum witnesses (`extended_formulations_small_rhs.tex:54,62`) -/

section ErrataWitnesses

/-- **Source depth-claim refutation.** Refutes both exact depth bounds claimed in
`main/extended_formulations_small_rhs.tex` (`arXiv:2607.09222v1`):
1. Line 54 (`f(1, δ) = 1`): at `n = 1`, `J = Finset.univ`, `ℱ = Finset.univ`, `δ_max = 2`, at
   least `3` output values occur, forcing `depth ≥ 2 > 1`.
2. Line 62 (`f(n, δ) ≤ 2 δ log² n` for `n ≥ 2, δ ≥ 1`): at `n = 2`, `J = Finset.univ`,
   `ℱ = Finset.univ`, `δ_max = 1`, the slack matrix requires at least `5` combinatorial rectangle
   leaves, forcing `depth ≥ 3 > 2 = 2 * 1 * (Real.logb 2 2) ^ 2`. -/
theorem not_forall_yannakakis_depth_le_one_and_two_log_sq :
    (¬ ∀ {n : ℕ} (J : Finset (Fin n)) (ℱ : Finset (Finset (Fin n))) (δ_max : ℕ),
      ℱ.Nonempty → IsDownwardClosedSupports ℱ → J.card = 1 → 1 ≤ δ_max →
      (yannakakisProtocol J ℱ δ_max).depth ≤ 1) ∧
    (¬ ∀ {n : ℕ} (J : Finset (Fin n)) (ℱ : Finset (Finset (Fin n))) (δ_max : ℕ),
      ℱ.Nonempty → IsDownwardClosedSupports ℱ → 2 ≤ J.card → 1 ≤ δ_max →
      ((yannakakisProtocol J ℱ δ_max).depth : ℝ) ≤
        2 * (δ_max : ℝ) * (Real.logb 2 (J.card : ℝ)) ^ 2) := by
  constructor
  · intro hforall
    let J : Finset (Fin 1) := Finset.univ
    let ℱ : Finset (Finset (Fin 1)) := Finset.univ
    have hℱ_ne : ℱ.Nonempty := ⟨∅, Finset.mem_univ _⟩
    have hℱ_down : IsDownwardClosedSupports ℱ := fun _ _ _ _ ↦ Finset.mem_univ _
    have hdepth : (yannakakisProtocol J ℱ 2).depth ≤ 1 :=
      hforall J ℱ 2 hℱ_ne hℱ_down (by simp [J]) (by omega)
    let T := yannakakisProtocol J ℱ 2
    let a0 : AliceInput 1 := (fun _ ↦ 0, 0)
    let a1 : AliceInput 1 := (fun _ ↦ 0, 1)
    let a2 : AliceInput 1 := (fun _ ↦ 0, 2)
    have hev0 : T.reachLabel a0 ∅ = 0 := by
      rw [show T = yannakakisProtocol J ℱ 2 from rfl,
        yannakakisProtocol_eval_eq_slack J ℱ 2 hℱ_ne hℱ_down
          (Finset.mem_univ _) (by decide) (fun _ _ ↦ by simp [a0])]
      simp [a0]
    have hev1 : T.reachLabel a1 ∅ = 1 := by
      rw [show T = yannakakisProtocol J ℱ 2 from rfl,
        yannakakisProtocol_eval_eq_slack J ℱ 2 hℱ_ne hℱ_down
          (Finset.mem_univ _) (by decide) (fun _ _ ↦ by simp [a1])]
      simp [a1]
    have hev2 : T.reachLabel a2 ∅ = 2 := by
      rw [show T = yannakakisProtocol J ℱ 2 from rfl,
        yannakakisProtocol_eval_eq_slack J ℱ 2 hℱ_ne hℱ_down
          (Finset.mem_univ _) (by decide) (fun _ _ ↦ by simp [a2])]
      simp [a2]
    obtain ⟨i0, hi0, -⟩ := T.existsUnique_leafRegions a0 ∅
    obtain ⟨i1, hi1, -⟩ := T.existsUnique_leafRegions a1 ∅
    obtain ⟨i2, hi2, -⟩ := T.existsUnique_leafRegions a2 ∅
    have hr0 : T.reachLabel a0 ∅ = (T.leafRegions i0).2.2 :=
      T.reachLabel_eq_of_mem_leafRegions hi0.1 hi0.2
    have hr1 : T.reachLabel a1 ∅ = (T.leafRegions i1).2.2 :=
      T.reachLabel_eq_of_mem_leafRegions hi1.1 hi1.2
    have hr2 : T.reachLabel a2 ∅ = (T.leafRegions i2).2.2 :=
      T.reachLabel_eq_of_mem_leafRegions hi2.1 hi2.2
    have h01 : i0 ≠ i1 := by intro h; subst h; omega
    have h02 : i0 ≠ i2 := by intro h; subst h; omega
    have h12 : i1 ≠ i2 := by intro h; subst h; omega
    have hcard : ({i0, i1, i2} : Finset (Fin T.numLeaves)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    have hlen : 3 ≤ T.numLeaves := by
      rw [← hcard]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have hpow : 3 ≤ 2 ^ T.depth := hlen.trans T.numLeaves_le_two_pow
    have hpow2 : 2 ^ T.depth ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hdepth
    omega
  · intro hforall
    let J : Finset (Fin 2) := Finset.univ
    let ℱ : Finset (Finset (Fin 2)) := Finset.univ
    have hℱ_ne : ℱ.Nonempty := ⟨∅, Finset.mem_univ _⟩
    have hℱ_down : IsDownwardClosedSupports ℱ := fun _ _ _ _ ↦ Finset.mem_univ _
    have hdepth : ((yannakakisProtocol J ℱ 1).depth : ℝ) ≤
        2 * ((1 : ℕ) : ℝ) * (Real.logb 2 (J.card : ℝ)) ^ 2 :=
      hforall J ℱ 1 hℱ_ne hℱ_down (by simp [J]) le_rfl
    have hJcard : (J.card : ℝ) = 2 := by simp [J]
    have hlogb : Real.logb 2 (J.card : ℝ) = 1 := by
      rw [hJcard, Real.logb_self_eq_one (by norm_num)]
    rw [hlogb] at hdepth
    have hdepth_nat : (yannakakisProtocol J ℱ 1).depth ≤ 2 := by
      have h2r : ((yannakakisProtocol J ℱ 1).depth : ℝ) ≤ 2 := by
        simpa using hdepth
      exact_mod_cast h2r
    let T := yannakakisProtocol J ℱ 1
    let a1 : AliceInput 2 := (fun _ ↦ 0, 0)
    let a2 : AliceInput 2 := (fun j ↦ if j = 0 then 1 else 0, 1)
    let a3 : AliceInput 2 := (fun j ↦ if j = 1 then 1 else 0, 1)
    let B1 : BobInput 2 := ∅
    let B2 : BobInput 2 := {0}
    let B3 : BobInput 2 := {1}
    have hv1 : ∀ Y ∈ ℱ, ∑ j ∈ Y ∩ J, a1.1 j ≤ a1.2 := fun _ _ ↦ by simp [a1]
    have hv2 : ∀ Y ∈ ℱ, ∑ j ∈ Y ∩ J, a2.1 j ≤ a2.2 := fun Y _ ↦
      (Finset.sum_le_sum_of_subset (Finset.subset_univ (Y ∩ J))).trans (by simp [a2])
    have hv3 : ∀ Y ∈ ℱ, ∑ j ∈ Y ∩ J, a3.1 j ≤ a3.2 := fun Y _ ↦
      (Finset.sum_le_sum_of_subset (Finset.subset_univ (Y ∩ J))).trans (by simp [a3])
    have hev11 : T.reachLabel a1 B1 = 0 := by
      rw [show T = yannakakisProtocol J ℱ 1 from rfl,
        yannakakisProtocol_eval_eq_slack J ℱ 1 hℱ_ne hℱ_down (Finset.mem_univ _) (by decide) hv1]
      simp [a1, B1]
    have hev21 : T.reachLabel a2 B1 = 1 := by
      rw [show T = yannakakisProtocol J ℱ 1 from rfl,
        yannakakisProtocol_eval_eq_slack J ℱ 1 hℱ_ne hℱ_down (Finset.mem_univ _) (by decide) hv2]
      simp [a2, B1]
    have hev22 : T.reachLabel a2 B2 = 0 := by
      rw [show T = yannakakisProtocol J ℱ 1 from rfl,
        yannakakisProtocol_eval_eq_slack J ℱ 1 hℱ_ne hℱ_down (Finset.mem_univ _) (by decide) hv2]
      simp [a2, B2, J]
    have hev23 : T.reachLabel a2 B3 = 1 := by
      rw [show T = yannakakisProtocol J ℱ 1 from rfl,
        yannakakisProtocol_eval_eq_slack J ℱ 1 hℱ_ne hℱ_down (Finset.mem_univ _) (by decide) hv2]
      simp [a2, B3, J]
    have hev31 : T.reachLabel a3 B1 = 1 := by
      rw [show T = yannakakisProtocol J ℱ 1 from rfl,
        yannakakisProtocol_eval_eq_slack J ℱ 1 hℱ_ne hℱ_down (Finset.mem_univ _) (by decide) hv3]
      simp [a3, B1]
    have hev32 : T.reachLabel a3 B2 = 1 := by
      rw [show T = yannakakisProtocol J ℱ 1 from rfl,
        yannakakisProtocol_eval_eq_slack J ℱ 1 hℱ_ne hℱ_down (Finset.mem_univ _) (by decide) hv3]
      simp [a3, B2, J]
    have hev33 : T.reachLabel a3 B3 = 0 := by
      rw [show T = yannakakisProtocol J ℱ 1 from rfl,
        yannakakisProtocol_eval_eq_slack J ℱ 1 hℱ_ne hℱ_down (Finset.mem_univ _) (by decide) hv3]
      simp [a3, B3, J]
    obtain ⟨i1, hi1, -⟩ := T.existsUnique_leafRegions a1 B1
    obtain ⟨i2, hi2, -⟩ := T.existsUnique_leafRegions a2 B2
    obtain ⟨i3, hi3, -⟩ := T.existsUnique_leafRegions a3 B3
    obtain ⟨i4, hi4, -⟩ := T.existsUnique_leafRegions a2 B3
    obtain ⟨i5, hi5, -⟩ := T.existsUnique_leafRegions a3 B2
    have hr1 : T.reachLabel a1 B1 = (T.leafRegions i1).2.2 :=
      T.reachLabel_eq_of_mem_leafRegions hi1.1 hi1.2
    have hr2 : T.reachLabel a2 B2 = (T.leafRegions i2).2.2 :=
      T.reachLabel_eq_of_mem_leafRegions hi2.1 hi2.2
    have hr3 : T.reachLabel a3 B3 = (T.leafRegions i3).2.2 :=
      T.reachLabel_eq_of_mem_leafRegions hi3.1 hi3.2
    have hr4 : T.reachLabel a2 B3 = (T.leafRegions i4).2.2 :=
      T.reachLabel_eq_of_mem_leafRegions hi4.1 hi4.2
    have hr5 : T.reachLabel a3 B2 = (T.leafRegions i5).2.2 :=
      T.reachLabel_eq_of_mem_leafRegions hi5.1 hi5.2
    have h12 : i1 ≠ i2 := by
      intro h; subst h
      have hval := T.reachLabel_eq_of_mem_leafRegions hi2.1 hi1.2
      omega
    have h13 : i1 ≠ i3 := by
      intro h; subst h
      have hval := T.reachLabel_eq_of_mem_leafRegions hi3.1 hi1.2
      omega
    have h23 : i2 ≠ i3 := by
      intro h; subst h
      have hval := T.reachLabel_eq_of_mem_leafRegions hi2.1 hi3.2
      omega
    have h14 : i1 ≠ i4 := by intro h; subst h; omega
    have h24 : i2 ≠ i4 := by intro h; subst h; omega
    have h34 : i3 ≠ i4 := by intro h; subst h; omega
    have h15 : i1 ≠ i5 := by intro h; subst h; omega
    have h25 : i2 ≠ i5 := by intro h; subst h; omega
    have h35 : i3 ≠ i5 := by intro h; subst h; omega
    have h45 : i4 ≠ i5 := by
      intro h; subst h
      have hval := T.reachLabel_eq_of_mem_leafRegions hi4.1 hi5.2
      omega
    have hcard : ({i1, i2, i3, i4, i5} : Finset (Fin T.numLeaves)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14, h15]),
        Finset.card_insert_of_notMem (by simp [h23, h24, h25]),
        Finset.card_insert_of_notMem (by simp [h34, h35]),
        Finset.card_insert_of_notMem (by simp [h45]),
        Finset.card_singleton]
    have hlen : 5 ≤ T.numLeaves := by
      rw [← hcard]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have hpow : 5 ≤ 2 ^ T.depth := hlen.trans T.numLeaves_le_two_pow
    have hpow2 : 2 ^ T.depth ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hdepth_nat
    omega

end ErrataWitnesses

end Papers.arxiv_2607_09222
