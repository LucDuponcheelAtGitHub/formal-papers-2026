module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentu Song, Kui Cai, Tony Q. S. Quek, "On
   the Sequence Reconstruction Problem for the Single-Deletion Two-Substitution Channel",
   arXiv:2601.07547 (v2), https://arxiv.org/abs/2601.07547. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07547.AdjacentSwap
public import Papers.arxiv_2601_07547.DeletionRuns

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adjacent-Swap Run Ball Structure and Global Decomposition

This module formalizes Appendix A.2–A.3 and Section III.A Claims 2 and 3 (Claims 6, 6', 2, and
3) of Wentu Song, Kui Cai, and Tony Q. S. Quek, *On the Sequence Reconstruction Problem for the
Single-Deletion Two-Substitution Channel*, `arXiv:2601.07547v2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_07547.leftDiagUnion`, `Papers.arxiv_2601_07547.rightDiagUnion`:
  diagonal pairwise ball unions $\bigcup_{\ell < \tau} E^{j_\ell}_{j_\ell}$ and
  $\bigcup_{\ell \ge \tau + 2} E^{j_\ell}_{j_\ell}$ together with membership and reversal APIs.
* `Papers.arxiv_2601_07547.claim_six_one`, `Papers.arxiv_2601_07547.claim_six_two`,
  `Papers.arxiv_2601_07547.claim_six_three`, `Papers.arxiv_2601_07547.claim_six_four`:
  Claim 6 bounding each left-run union $E^{j_i}$ ($i < \tau$) by nearby diagonal balls,
  $E^{i_1} \cup E^{i_2}$, $E^{j_{\tau-1}}_{j'_{\tau'+2}}$, and $O_q(1)$ boundary sets.
* `Papers.arxiv_2601_07547.claim_six'_one`, `Papers.arxiv_2601_07547.claim_six'_two`,
  `Papers.arxiv_2601_07547.claim_six'_three`, `Papers.arxiv_2601_07547.claim_six'_four`:
  Claim 6' (symmetric right-run inclusions for $i \ge \tau + 2$) derived by word reversal.
* `Papers.arxiv_2601_07547.claim_two`:
  Claim 2 decomposing $B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')$ into left and right diagonal unions,
  $E^{i_1} \cup E^{i_2}$, the two cross terms $E^{j_{\tau-1}}_{j'_{\tau'+2}}$ and
  $E^{j_{\tau+2}}_{j'_{\tau'-1}}$, and an $O_q(1)$ remainder set.
* `Papers.arxiv_2601_07547.claim_three`:
  Claim 3 bounding the intersection of the left and right diagonal unions by $3(6q - 6)$.

## Source correspondence

* Appendix A.2, Claim 6 (lines 2141–2296): `claim_six_one`, `claim_six_two`, `claim_six_three`,
  `claim_six_four`.
* Appendix A.2, Claim 6' (lines 2161–2181): `claim_six'_one`, `claim_six'_two`,
  `claim_six'_three`, `claim_six'_four`.
* Section III.A and Appendix A.2, Claim 2 (lines 1227–1235, 2298–2319): `leftDiagUnion`,
  `rightDiagUnion`, `claim_two`.
* Section III.A and Appendix A.3, Claim 3 (lines 1237–1242, 2321–2367): `claim_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07547

open Finset

/-! ### Left and Right Diagonal Pairwise Ball Unions -/

/-- Union $\bigcup_{\ell < \tau} E^{j_\ell}_{j_\ell}$ of diagonal pairwise ball intersections
for left runs preceding $\tau$. -/
noncomputable def leftDiagUnion {n q m : ℕ} (x x' : Fin n → Fin q)
    (j : Fin m → Fin n) (τ : Fin m) : Finset (Fin (n - 1) → Fin q) :=
  (Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.val < τ.val)).biUnion
    (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ))

/-- Union $\bigcup_{\ell \ge \tau + 2} E^{j_\ell}_{j_\ell}$ of diagonal pairwise ball
intersections for right runs following $\tau + 1$. -/
noncomputable def rightDiagUnion {n q m : ℕ} (x x' : Fin n → Fin q)
    (j : Fin m → Fin n) (τ : Fin m) : Finset (Fin (n - 1) → Fin q) :=
  (Finset.univ.filter (fun ℓ : Fin m ↦ τ.val + 2 ≤ ℓ.val)).biUnion
    (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ))

theorem leftDiagUnion_def {n q m : ℕ} (x x' : Fin n → Fin q)
    (j : Fin m → Fin n) (τ : Fin m) :
    leftDiagUnion x x' j τ =
      (Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.val < τ.val)).biUnion
        (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ)) := by rfl

theorem rightDiagUnion_def {n q m : ℕ} (x x' : Fin n → Fin q)
    (j : Fin m → Fin n) (τ : Fin m) :
    rightDiagUnion x x' j τ =
      (Finset.univ.filter (fun ℓ : Fin m ↦ τ.val + 2 ≤ ℓ.val)).biUnion
        (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ)) := by rfl

section

variable {n q m m' : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
  {j : Fin m → Fin n} {j' : Fin m' → Fin n} {τ : Fin m} {τ' : Fin m'}

@[simp, grind =]
theorem mem_leftDiagUnion {v : Fin (n - 1) → Fin q} :
    v ∈ leftDiagUnion x x' j τ ↔
      ∃ ℓ : Fin m, ℓ.val < τ.val ∧ v ∈ ePair x x' (j ℓ) (j ℓ) := by
  simp [leftDiagUnion_def]

@[simp, grind =]
theorem mem_rightDiagUnion {v : Fin (n - 1) → Fin q} :
    v ∈ rightDiagUnion x x' j τ ↔
      ∃ ℓ : Fin m, τ.val + 2 ≤ ℓ.val ∧ v ∈ ePair x x' (j ℓ) (j ℓ) := by
  simp [rightDiagUnion_def]

theorem leftDiagUnion_subset_delSubBallInter :
    leftDiagUnion x x' j τ ⊆ delSubBallInter 1 2 x x' := by
  intro v hv
  obtain ⟨ℓ, _, hℓ⟩ := mem_leftDiagUnion.mp hv
  rw [delSubBallInter_one_two_eq_biUnion_eSingle, Finset.mem_biUnion]
  exact ⟨j ℓ, Finset.mem_univ _, ePair_subset_eSingle x x' (j ℓ) (j ℓ) hℓ⟩

theorem rightDiagUnion_subset_delSubBallInter :
    rightDiagUnion x x' j τ ⊆ delSubBallInter 1 2 x x' := by
  intro v hv
  obtain ⟨ℓ, _, hℓ⟩ := mem_rightDiagUnion.mp hv
  rw [delSubBallInter_one_two_eq_biUnion_eSingle, Finset.mem_biUnion]
  exact ⟨j ℓ, Finset.mem_univ _, ePair_subset_eSingle x x' (j ℓ) (j ℓ) hℓ⟩

theorem IsAdjacentSwapRuns.deleteAt_revWord_xp_of_lt
    (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') {r : Fin m} (hr : r.val < τ.val) :
    TauCeti.deleteAt (revWord x') (revRunEnd hs.isRunEndpoints_left r.rev) =
      revWord (TauCeti.deleteAt x' (j r)) := by
  rw [← deleteAt_revWord]
  obtain ⟨hmono, hend, hconst, _⟩ := isRunEndpoints_def x j ▸ hs.isRunEndpoints_left
  obtain ⟨heq_lt, _⟩ := form_x_xp_1 hs
  rcases hend with ⟨rfl, rfl⟩ | ⟨_, _⟩
  · exact Fin.elim0 r
  · symm
    have hjr_lt : (j r).val < i₁.val := by
      rw [← hs.end_eq_i1_left]; exact hmono (Fin.mk_lt_mk.mpr hr)
    refine deleteAt_eq_of_const_on_Icc ?_ fun k hk1 hk2 ↦ ?_
    · rw [Fin.le_iff_val_le_val, Fin.val_rev]
      by_cases hr0 : 0 < r.val
      · have hr_lt' : r.rev.val + 1 < m := by rw [Fin.val_rev]; omega
        have heq_idx : (⟨m - 2 - r.rev.val, by omega⟩ : Fin m) = ⟨r.val - 1, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_rev]; omega)
        rw [val_revRunEnd_of_lt hs.isRunEndpoints_left hr_lt', heq_idx]
        have hlt : (j ⟨r.val - 1, by omega⟩).val < (j r).val :=
          hmono (Fin.mk_lt_mk.mpr (by omega))
        have := (j r).isLt; omega
      · have hnot : ¬ (r.rev.val + 1 < m) := by rw [Fin.val_rev]; omega
        rw [val_revRunEnd_of_not_lt hs.isRunEndpoints_left hnot]
        have := (j r).isLt; omega
    · simp only [revWord_apply, Fin.rev_rev]
      rw [Fin.le_iff_val_le_val, Fin.val_rev] at hk1
      have hk_hi : k.rev ≤ j r := by
        rw [Fin.le_iff_val_le_val, Fin.val_rev]
        have := k.isLt; have := (j r).isLt; omega
      have hk_lo : ∀ h0 : 0 < r.val, j ⟨r.val - 1, by omega⟩ < k.rev := fun h0 ↦ by
        have hr_lt' : r.rev.val + 1 < m := by rw [Fin.val_rev]; omega
        have heq_idx : (⟨m - 2 - r.rev.val, by omega⟩ : Fin m) = ⟨r.val - 1, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_rev]; omega)
        rw [Fin.le_iff_val_le_val, val_revRunEnd_of_lt hs.isRunEndpoints_left hr_lt',
          heq_idx] at hk2
        rw [Fin.lt_def, Fin.val_rev]
        have hlt_last : (j ⟨r.val - 1, by omega⟩).val < (j ⟨m - 1, by omega⟩).val :=
          hmono (Fin.mk_lt_mk.mpr (by omega))
        omega
      have hk_lt_i₁ : k.rev.val < i₁.val := lt_of_le_of_lt hk_hi hjr_lt
      rw [heq_lt k.rev hk_lt_i₁, heq_lt (j r) hjr_lt]
      exact hconst r k.rev (j r) hk_lo hk_hi (fun h0 ↦ hmono (Fin.mk_lt_mk.mpr (by omega))) le_rfl

theorem IsAdjacentSwapRuns.ePair_diag_revWord_of_lt
    (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') {r : Fin m} (hr : r.val < τ.val) :
    ePair (revWord x) (revWord x') (revRunEnd hs.isRunEndpoints_left r.rev)
        (revRunEnd hs.isRunEndpoints_left r.rev) =
      (ePair x x' (j r) (j r)).map (revWordEquiv (n - 1) q).toEmbedding := by
  rw [ePair_def, ePair_def, deleteAt_revWord_revRunEnd, hs.deleteAt_revWord_xp_of_lt hr,
    subBallInter_revWord]

theorem IsAdjacentSwapRuns.ePair_diag_revWord_of_ge
    (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') {r : Fin m} (hr : τ.val + 2 ≤ r.val) :
    ePair (revWord x) (revWord x') (revRunEnd hs.isRunEndpoints_left r.rev)
        (revRunEnd hs.isRunEndpoints_left r.rev) =
      (ePair x x' (j r) (j r)).map (revWordEquiv (n - 1) q).toEmbedding := by
  rw [ePair_def, ePair_def, deleteAt_revWord_revRunEnd, hs.deleteAt_revWord_xp_of_ge hr,
    subBallInter_revWord]

theorem IsAdjacentSwapRuns.leftDiagUnion_revWord
    (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    leftDiagUnion (revWord x) (revWord x') (revRunEnd hs.isRunEndpoints_left)
        ⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩ =
      (rightDiagUnion x x' j τ).map (revWordEquiv (n - 1) q).toEmbedding := by
  ext v
  simp only [mem_leftDiagUnion, Finset.mem_map_equiv, revWordEquiv_symm, revWordEquiv_apply,
    mem_rightDiagUnion]
  constructor
  · rintro ⟨ℓ, hℓ, hv⟩
    have hℓ_rev : τ.val + 2 ≤ ℓ.rev.val := by
      rw [Fin.val_rev]; have := hs.tau_succ_lt_left; have : ℓ.val < m - 2 - τ.val := hℓ; omega
    refine ⟨ℓ.rev, hℓ_rev, ?_⟩
    have h := hs.ePair_diag_revWord_of_ge hℓ_rev
    rw [Fin.rev_rev] at h
    rw [h, Finset.mem_map_equiv, revWordEquiv_symm, revWordEquiv_apply] at hv
    exact hv
  · rintro ⟨ℓ, hℓ, hv⟩
    refine ⟨ℓ.rev, by rw [Fin.val_rev]; have := ℓ.isLt; omega, ?_⟩
    rw [hs.ePair_diag_revWord_of_ge hℓ, Finset.mem_map_equiv]
    simpa using hv

theorem IsAdjacentSwapRuns.rightDiagUnion_revWord
    (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    rightDiagUnion (revWord x) (revWord x') (revRunEnd hs.isRunEndpoints_left)
        ⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩ =
      (leftDiagUnion x x' j τ).map (revWordEquiv (n - 1) q).toEmbedding := by
  ext v
  simp only [mem_rightDiagUnion, Finset.mem_map_equiv, revWordEquiv_symm, revWordEquiv_apply,
    mem_leftDiagUnion]
  constructor
  · rintro ⟨ℓ, hℓ, hv⟩
    have hℓ_rev : ℓ.rev.val < τ.val := by
      rw [Fin.val_rev]; have := ℓ.isLt; have : m - 2 - τ.val + 2 ≤ ℓ.val := hℓ; omega
    refine ⟨ℓ.rev, hℓ_rev, ?_⟩
    have h := hs.ePair_diag_revWord_of_lt hℓ_rev
    rw [Fin.rev_rev] at h
    rw [h, Finset.mem_map_equiv, revWordEquiv_symm, revWordEquiv_apply] at hv
    exact hv
  · rintro ⟨ℓ, hℓ, hv⟩
    refine ⟨ℓ.rev, by rw [Fin.val_rev]; have := hs.tau_succ_lt_left; omega, ?_⟩
    rw [hs.ePair_diag_revWord_of_lt hℓ, Finset.mem_map_equiv]
    simpa using hv

end

/-! ### Claim 6: Left-Run Containment Bounds -/

section

variable {n q m m' : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
  {j : Fin m → Fin n} {j' : Fin m' → Fin n} {τ : Fin m} {τ' : Fin m'}

private lemma ePair_eq_empty_of_four_lt {p p' : Fin n}
    (hgt : 4 < hammingDist (TauCeti.deleteAt x p) (TauCeti.deleteAt x' p')) :
    ePair x x' p p' = ∅ := by
  rw [ePair_def]; exact subBallInter_eq_empty_of_gt rfl (by omega)

private lemma ePair_card_le_six_q_sub_six {p p' : Fin n} (hq : 2 ≤ q)
    (hge : 3 ≤ hammingDist (TauCeti.deleteAt x p) (TauCeti.deleteAt x' p')) :
    (ePair x x' p p').card ≤ 6 * q - 6 := by
  rw [ePair_def, lem_sub_int_size 2 rfl (by omega)]
  split_ifs with hle
  · have hd_cases :
        hammingDist (TauCeti.deleteAt x p) (TauCeti.deleteAt x' p') = 3 ∨
        hammingDist (TauCeti.deleteAt x p) (TauCeti.deleteAt x' p') = 4 := by omega
    rcases hd_cases with hd | hd
    · rw [hd, xi_three_two hq]
    · rw [hd, xi_four_two]; omega
  · exact Nat.zero_le _

private lemma runEPair_card_le_six_q_sub_six (hq : 2 ≤ q) {r : ℤ} {r' : ℤ}
    (hge : ∀ (hr1 : 0 ≤ r) (hr2 : r < m) (hr'1 : 0 ≤ r') (hr'2 : r' < m'),
      3 ≤ hammingDist (TauCeti.deleteAt x (j ⟨r.toNat, by omega⟩))
        (TauCeti.deleteAt x' (j' ⟨r'.toNat, by omega⟩))) :
    (runEPair x x' j j' r r').card ≤ 6 * q - 6 := by
  by_cases hb : 0 ≤ r ∧ r < m ∧ 0 ≤ r' ∧ r' < m'
  · rw [runEPair_of_bounds x x' j j' hb]
    exact ePair_card_le_six_q_sub_six hq (hge hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)
  · rw [runEPair_eq_empty_of_out x x' j j' hb, Finset.card_empty]
    exact Nat.zero_le _

private lemma ePair_left_diag_subset (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {i ℓ : Fin m} (hi : i.val < τ.val) (hℓ : ℓ.val < τ.val)
    (hdist : i.val ≤ ℓ.val + 2 ∧ ℓ.val ≤ i.val + 2) :
    ePair x x' (j i) (j ℓ) ⊆ ePair x x' (j i) (j i) ∪ ePair x x' (j ℓ) (j ℓ) := by
  have hjτ := hs.end_eq_i1_left
  have hconsec := hs.swap.consec
  have hj := hs.isRunEndpoints_left
  obtain ⟨hmono, _⟩ := isRunEndpoints_iff_range.mp hj
  have hdisj : ∀ t ∈ ({i₁, i₂} : Finset (Fin n)), ∀ r : Fin m, r.val < τ.val →
      (j r).val < t.val := fun t ht r hr ↦ by
    have hjr_lt : (j r).val < i₁.val := by rw [← hjτ]; exact hmono (Fin.mk_lt_mk.mpr hr)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> omega
  have hdisj_range : ∀ r : Fin m, r.val < τ.val → ∀ p ∈ ({i₁, i₂} : Finset (Fin n)),
      ¬ ((0 : ℕ) ≤ p.val ∧ p.val ≤ (j r).val) := fun r hr p hp ⟨_, hle⟩ ↦
    not_lt_of_ge hle (hdisj p hp r hr)
  rcases eq_or_ne i ℓ with rfl | hne
  · exact Finset.subset_union_left
  · have hdiff : i.val + 1 = ℓ.val ∨ i.val + 2 = ℓ.val ∨
        ℓ.val + 1 = i.val ∨ ℓ.val + 2 = i.val := by
      have : i.val ≠ ℓ.val := fun h ↦ hne (Fin.ext h)
      omega
    rcases hdiff with h1 | h2 | h3 | h4
    · have hlt : i.val + 1 < m := by omega
      have hℓ_eq : ℓ = ⟨i.val + 1, hlt⟩ := Fin.ext h1.symm
      rw [hℓ_eq]
      refine lem_d2_smpl_two_next hj hs.swap.lt hs.swap.diffSupp_eq hlt ?_
      intro p hp ⟨_, hle⟩
      exact hdisj_range ⟨i.val + 1, hlt⟩ (by omega) p hp ⟨Nat.zero_le _, hle⟩
    · have hlt : i.val + 2 < m := by omega
      have hℓ_eq : ℓ = ⟨i.val + 2, hlt⟩ := Fin.ext h2.symm
      rw [hℓ_eq]
      refine lem_d2_smpl_two_next_two hj hs.swap.lt hs.swap.diffSupp_eq hlt ?_
      intro p hp ⟨_, hle⟩
      exact hdisj_range ⟨i.val + 2, hlt⟩ (by omega) p hp ⟨Nat.zero_le _, hle⟩
    · have hpos : 1 ≤ i.val := by omega
      have hℓ_eq : ℓ = ⟨i.val - 1, by have := i.isLt; omega⟩ :=
        Fin.ext (show ℓ.val = i.val - 1 by omega)
      rw [hℓ_eq]
      refine lem_d2_smpl_one_prev hj hs.swap.lt hs.swap.diffSupp_eq hpos ?_
      intro p hp ⟨_, hle⟩
      exact hdisj_range i hi p hp ⟨Nat.zero_le _, hle⟩
    · have hpos : 2 ≤ i.val := by omega
      have hℓ_eq : ℓ = ⟨i.val - 2, by have := i.isLt; omega⟩ :=
        Fin.ext (show ℓ.val = i.val - 2 by omega)
      rw [hℓ_eq]
      refine lem_d2_smpl_one_prev_two hj hs.swap.lt hs.swap.diffSupp_eq hpos ?_
      intro p hp ⟨_, hle⟩
      exact hdisj_range i hi p hp ⟨Nat.zero_le _, hle⟩

private lemma ePair_left_biUnion_subset (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {i : Fin m} (hi : i.val < τ.val) :
    (Finset.univ.filter (fun ℓ : Fin m ↦
        ℓ.val < τ.val ∧ i.val ≤ ℓ.val + 2 ∧ ℓ.val ≤ i.val + 2)).biUnion
        (fun ℓ ↦ ePair x x' (j i) (j ℓ)) ⊆
      (Finset.univ.filter (fun ℓ : Fin m ↦
        ℓ.val < τ.val ∧ i.val ≤ ℓ.val + 2 ∧ ℓ.val ≤ i.val + 2)).biUnion
        (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ)) := by
  intro v hv
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  rcases hv with ⟨ℓ, ⟨hℓ, hlo, hhi⟩, hv_pair⟩
  rcases Finset.mem_union.mp (ePair_left_diag_subset hs hi hℓ ⟨hlo, hhi⟩ hv_pair) with hv_i | hv_ℓ
  · exact ⟨i, ⟨hi, by omega, by omega⟩, hv_i⟩
  · exact ⟨ℓ, ⟨hℓ, hlo, hhi⟩, hv_ℓ⟩

private lemma eSingle_left_decomp_dist (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {i : Fin m} (hi : i.val < τ.val) :
    eSingle x x' (j i) =
      ((Finset.univ.filter (fun ℓ : Fin m ↦
          ℓ.val < τ.val ∧ i.val ≤ ℓ.val + 2 ∧ ℓ.val ≤ i.val + 2)).biUnion
          (fun ℓ ↦ ePair x x' (j i) (j ℓ))) ∪
        (if 0 < sigma1 j τ then
            if τ.val - i.val + 2 ≤ 4 then
              ePair x x' (j i) ⟨(j ⟨τ.val - 1, by omega⟩).val + 1, hs.prev_succ_lt (by omega)⟩
            else ∅
          else ∅) ∪
        (if τ.val - i.val + 1 ≤ 4 then ePair x x' (j i) i₁ else ∅) ∪
        (if τ.val - i.val ≤ 4 then ePair x x' (j i) i₂ else ∅) ∪
        ((Finset.univ.filter (fun ℓ' : Fin m' ↦
          τ'.val + 2 ≤ ℓ'.val ∧
            (τ.val - 1 - i.val) + 2 + (ℓ'.val - (τ'.val + 2)) ≤ 4)).biUnion
          (fun ℓ' ↦ ePair x x' (j i) (j' ℓ'))) := by
  have h1 : (Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.val < τ.val)).biUnion
        (fun ℓ ↦ ePair x x' (j i) (j ℓ)) =
      (Finset.univ.filter (fun ℓ : Fin m ↦
        ℓ.val < τ.val ∧ i.val ≤ ℓ.val + 2 ∧ ℓ.val ≤ i.val + 2)).biUnion
        (fun ℓ ↦ ePair x x' (j i) (j ℓ)) := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨ℓ, hℓ, hv⟩ ↦ ⟨ℓ, ⟨hℓ, ?_, ?_⟩, hv⟩, fun ⟨ℓ, ⟨hℓ, _⟩, hv⟩ ↦ ⟨ℓ, hℓ, hv⟩⟩ <;>
    · by_contra hbad
      have hdist := rem_dst_subseq_left hs hi hℓ
      have he : ePair x x' (j i) (j ℓ) = ∅ := ePair_eq_empty_of_four_lt (by omega)
      rw [he] at hv; exact Finset.notMem_empty v hv
  have hb : ePair x x' (j i) i₁ =
      if τ.val - i.val + 1 ≤ 4 then ePair x x' (j i) i₁ else ∅ := by
    split_ifs with hle
    · rfl
    · exact ePair_eq_empty_of_four_lt ((rem_dst_subseq_i1 hs hi).symm ▸ by omega)
  have h3 : ePair x x' (j i) i₂ = if τ.val - i.val ≤ 4 then ePair x x' (j i) i₂ else ∅ := by
    split_ifs with hle
    · rfl
    · exact ePair_eq_empty_of_four_lt ((rem_dst_subseq_i2 hs hi).symm ▸ by omega)
  have h4 : (Finset.univ.filter (fun ℓ' : Fin m' ↦ τ'.val + 2 ≤ ℓ'.val)).biUnion
        (fun ℓ' ↦ ePair x x' (j i) (j' ℓ')) =
      (Finset.univ.filter (fun ℓ' : Fin m' ↦
        τ'.val + 2 ≤ ℓ'.val ∧
          (τ.val - 1 - i.val) + 2 + (ℓ'.val - (τ'.val + 2)) ≤ 4)).biUnion
        (fun ℓ' ↦ ePair x x' (j i) (j' ℓ')) := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨ℓ', hℓ', hv⟩ ↦ ⟨ℓ', ⟨hℓ', ?_⟩, hv⟩, fun ⟨ℓ', ⟨hℓ', _⟩, hv⟩ ↦ ⟨ℓ', hℓ', hv⟩⟩
    by_contra hbad
    have he : ePair x x' (j i) (j' ℓ') = ∅ :=
      ePair_eq_empty_of_four_lt ((rem_dst_subseq_right hs hi hℓ').symm ▸ by omega)
    rw [he] at hv; exact Finset.notMem_empty v hv
  by_cases hσ₁ : 0 < sigma1 j τ
  · have ha : ePair x x' (j i) ⟨(j ⟨τ.val - 1, by omega⟩).val + 1, hs.prev_succ_lt (by omega)⟩ =
        if τ.val - i.val + 2 ≤ 4 then
          ePair x x' (j i) ⟨(j ⟨τ.val - 1, by omega⟩).val + 1, hs.prev_succ_lt (by omega)⟩
        else ∅ := by
      split_ifs with hle
      · rfl
      · exact ePair_eq_empty_of_four_lt ((rem_dst_subseq_step hs hσ₁ hi).symm ▸ by omega)
    rw [rem_form_run_eSingle_left hs i hi]
    simp only [hσ₁, ↓reduceIte]
    rw [h1, ← ha, ← hb, ← h3, h4]
  · have h0 : sigma1 j τ = 0 := by omega
    rw [rem_form_run_eSingle_left_of_sigma1_eq_zero hs h0 i hi]
    simp only [hσ₁, ↓reduceIte]
    rw [h1, ← hb, ← h3, h4]
    simp only [Finset.union_empty]

private lemma ePair_i1_subset_eSingle_i2 (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (p : Fin n) : ePair x x' p i₁ ⊆ eSingle x x' i₂ := by
  intro v hv
  rw [(claim_one_eSingle_second hs.swap).1, (claim_one_eSingle_second hs.swap).2]
  exact ePair_subset_subBall_right x x' p i₁ hv

private lemma ePair_i2_subset_eSingle_i1 (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    (p : Fin n) : ePair x x' p i₂ ⊆ eSingle x x' i₁ := by
  intro v hv
  rw [(claim_one_eSingle_first hs.swap).1, (claim_one_eSingle_first hs.swap).2]
  exact ePair_subset_subBall_right x x' p i₂ hv

/-- Claim 6, Part 1: for $i + 5 \le \tau$ (in $0$-based indexing),
$E^{j_i} \subseteq \bigcup_{\max\{0, i-2\} \le \ell \le i+2} E^{j_\ell}_{j_\ell}$. -/
theorem claim_six_one (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {i : Fin m} (hi : i.val + 5 ≤ τ.val) :
    eSingle x x' (j i) ⊆
      (Finset.univ.filter (fun ℓ : Fin m ↦ i.val ≤ ℓ.val + 2 ∧ ℓ.val ≤ i.val + 2)).biUnion
        (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ)) := by
  rw [eSingle_left_decomp_dist hs (by omega)]
  have hσ_nil : (if 0 < sigma1 j τ then
      if τ.val - i.val + 2 ≤ 4 then
        ePair x x' (j i) ⟨(j ⟨τ.val - 1, by omega⟩).val + 1, hs.prev_succ_lt (by omega)⟩
      else ∅ else ∅) = ∅ := by
    split_ifs with h1 h2 <;> [omega; rfl; rfl]
  have hi₁_nil : (if τ.val - i.val + 1 ≤ 4 then ePair x x' (j i) i₁ else ∅) = ∅ :=
    ite_eq_right_iff.mpr (by omega)
  have hi₂_nil : (if τ.val - i.val ≤ 4 then ePair x x' (j i) i₂ else ∅) = ∅ :=
    ite_eq_right_iff.mpr (by omega)
  have hr_nil : (Finset.univ.filter (fun ℓ' : Fin m' ↦
      τ'.val + 2 ≤ ℓ'.val ∧
        (τ.val - 1 - i.val) + 2 + (ℓ'.val - (τ'.val + 2)) ≤ 4)).biUnion
      (fun ℓ' ↦ ePair x x' (j i) (j' ℓ')) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨ℓ', hℓ', _⟩; omega
  rw [hσ_nil, hi₁_nil, hi₂_nil, hr_nil, Finset.union_empty, Finset.union_empty,
    Finset.union_empty, Finset.union_empty]
  intro v hv
  have hv' := ePair_left_biUnion_subset hs (by omega) hv
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv' ⊢
  rcases hv' with ⟨ℓ, ⟨_, h1, h2⟩, h⟩
  exact ⟨ℓ, ⟨h1, h2⟩, h⟩

/-- Claim 6, Part 2: for $4 \le \tau$ (in $0$-based indexing),
$E^{j_{\tau-4}} \subseteq \big(\bigcup_{\tau-6 \le \ell \le \tau-2} E^{j_\ell}_{j_\ell}\big) \cup
E^{i_1}$. -/
theorem claim_six_two (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') (hτ : 4 ≤ τ.val) :
    eSingle x x' (j ⟨τ.val - 4, by omega⟩) ⊆
      ((Finset.univ.filter (fun ℓ : Fin m ↦
          τ.val ≤ ℓ.val + 6 ∧ ℓ.val + 2 ≤ τ.val)).biUnion
          (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ))) ∪
        eSingle x x' i₁ := by
  let i : Fin m := ⟨τ.val - 4, by omega⟩
  rw [eSingle_left_decomp_dist hs (i := i) (by dsimp [i]; omega)]
  have hσ_nil : (if 0 < sigma1 j τ then
      if τ.val - i.val + 2 ≤ 4 then
        ePair x x' (j i) ⟨(j ⟨τ.val - 1, by omega⟩).val + 1, hs.prev_succ_lt (by omega)⟩
      else ∅ else ∅) = ∅ := by
    dsimp [i]; split_ifs with h1 h2 <;> [omega; rfl; rfl]
  have hi₁_nil : (if τ.val - i.val + 1 ≤ 4 then ePair x x' (j i) i₁ else ∅) = ∅ := by
    dsimp [i]; exact ite_eq_right_iff.mpr (by omega)
  have hr_nil : (Finset.univ.filter (fun ℓ' : Fin m' ↦
      τ'.val + 2 ≤ ℓ'.val ∧
        (τ.val - 1 - i.val) + 2 + (ℓ'.val - (τ'.val + 2)) ≤ 4)).biUnion
      (fun ℓ' ↦ ePair x x' (j i) (j' ℓ')) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨ℓ', hℓ', _⟩; dsimp [i] at hℓ'; omega
  have hi₂_eq : (if τ.val - i.val ≤ 4 then ePair x x' (j i) i₂ else ∅) = ePair x x' (j i) i₂ := by
    dsimp [i]; split_ifs with h <;> [rfl; omega]
  rw [hσ_nil, hi₁_nil, hr_nil, hi₂_eq, Finset.union_empty, Finset.union_empty, Finset.union_empty]
  intro v hv
  rcases Finset.mem_union.mp hv with hv_diag | hv_i₂
  · refine Finset.mem_union_left _ ?_
    have hv' := ePair_left_biUnion_subset hs (i := i) (by dsimp [i]; omega) hv_diag
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv' ⊢
    rcases hv' with ⟨ℓ, ⟨hℓ_lt, h1, h2⟩, h⟩
    exact ⟨ℓ, ⟨by dsimp [i] at h1; omega, by dsimp [i] at h2; omega⟩, h⟩
  · exact Finset.mem_union_right _ (ePair_i2_subset_eSingle_i1 hs (j i) hv_i₂)

private lemma claim_six_three_sharp (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {i : Fin m} (hi : i.val + 2 = τ.val ∨ i.val + 3 = τ.val) :
    ∃ A : Finset (Fin (n - 1) → Fin q),
      A ⊆ delSubBallInter 1 2 x x' ∧
        A.card ≤ (if i.val + 2 = τ.val then 3 else 1) * (6 * q - 6) ∧
        eSingle x x' (j i) ⊆
          (Finset.univ.filter (fun ℓ : Fin m ↦ i.val ≤ ℓ.val + 2 ∧ ℓ.val < τ.val)).biUnion
              (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ)) ∪
            (eSingle x x' i₁ ∪ eSingle x x' i₂) ∪ A := by
  have hq := hs.swap.two_le_q
  let Aσ : Finset (Fin (n - 1) → Fin q) :=
    if 0 < sigma1 j τ then
      if i.val + 2 = τ.val then
        ePair x x' (j i) ⟨(j ⟨τ.val - 1, by omega⟩).val + 1, hs.prev_succ_lt (by omega)⟩
      else ∅
    else ∅
  let A₀ : Finset (Fin (n - 1) → Fin q) := runEPair x x' j j' i.val ((τ'.val : ℤ) + 2)
  let A₁ : Finset (Fin (n - 1) → Fin q) :=
    if i.val + 2 = τ.val then runEPair x x' j j' i.val ((τ'.val : ℤ) + 3) else ∅
  refine ⟨Aσ ∪ A₀ ∪ A₁, ?_, ?_, ?_⟩
  · refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · dsimp [Aσ]; split_ifs
      · intro v hv
        rw [delSubBallInter_one_two_eq_biUnion_eSingle, Finset.mem_biUnion]
        exact ⟨j i, Finset.mem_univ _, ePair_subset_eSingle _ _ _ _ hv⟩
      · exact Finset.empty_subset _
      · exact Finset.empty_subset _
    · exact runEPair_subset_delSubBallInter x x' j j' _ _
    · dsimp [A₁]; split_ifs
      · exact runEPair_subset_delSubBallInter x x' j j' _ _
      · exact Finset.empty_subset _
  · have hc₀ : A₀.card ≤ 6 * q - 6 := by
      refine runEPair_card_le_six_q_sub_six hq fun hr1 hr2 hr'1 hr'2 ↦ ?_
      have hℓ_eq : (⟨(i.val : ℤ).toNat, by omega⟩ : Fin m) = i := Fin.ext (by simp)
      rw [hℓ_eq, rem_dst_subseq_right hs (by omega) (by dsimp; omega)]
      rcases hi with h2 | h3 <;> dsimp <;> omega
    by_cases h2 : i.val + 2 = τ.val
    · have hcσ : Aσ.card ≤ 6 * q - 6 := by
        dsimp [Aσ]; simp only [h2, ↓reduceIte]; split_ifs with h1
        · refine ePair_card_le_six_q_sub_six hq ?_
          rw [rem_dst_subseq_step hs h1 (by omega)]; omega
        · simp
      have hc₁ : A₁.card ≤ 6 * q - 6 := by
        dsimp [A₁]; simp only [h2, ↓reduceIte]
        refine runEPair_card_le_six_q_sub_six hq fun hr1 hr2 hr'1 hr'2 ↦ ?_
        have hℓ_eq : (⟨(i.val : ℤ).toNat, by omega⟩ : Fin m) = i := Fin.ext (by simp)
        rw [hℓ_eq, rem_dst_subseq_right hs (by omega) (by dsimp; omega)]
        dsimp; omega
      simp only [h2, ↓reduceIte]
      calc (Aσ ∪ A₀ ∪ A₁).card
          ≤ (Aσ ∪ A₀).card + A₁.card := Finset.card_union_le _ _
        _ ≤ (Aσ.card + A₀.card) + A₁.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ 3 * (6 * q - 6) := by omega
    · have hσ_empty : Aσ = ∅ := by dsimp [Aσ]; simp only [h2, ↓reduceIte, ite_self]
      have h₁_empty : A₁ = ∅ := by dsimp [A₁]; simp only [h2, ↓reduceIte]
      simp only [h2, ↓reduceIte, hσ_empty, h₁_empty, Finset.empty_union, Finset.union_empty,
        one_mul]
      exact hc₀
  · rw [eSingle_left_decomp_dist hs (by omega)]
    intro v hv
    simp only [Finset.mem_union] at hv
    rcases hv with (((hv_diag | hv_σ) | hv_i₁) | hv_i₂) | hv_r
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      have hv' := ePair_left_biUnion_subset hs (by omega) hv_diag
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv' ⊢
      rcases hv' with ⟨ℓ, ⟨hℓ, h1, _⟩, h⟩
      exact ⟨ℓ, ⟨h1, hℓ⟩, h⟩
    · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
      dsimp [Aσ]
      by_cases h1 : 0 < sigma1 j τ
      · simp only [h1, ↓reduceIte] at hv_σ ⊢
        by_cases h2 : τ.val - i.val + 2 ≤ 4
        · simp only [h2, ↓reduceIte] at hv_σ
          have hi2 : i.val + 2 = τ.val := by omega
          simpa [hi2] using hv_σ
        · simp only [h2, ↓reduceIte, Finset.notMem_empty] at hv_σ
      · simp only [h1, ↓reduceIte, Finset.notMem_empty] at hv_σ
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
      split_ifs at hv_i₁
      · exact ePair_i1_subset_eSingle_i2 hs (j i) hv_i₁
      · exact absurd hv_i₁ (Finset.notMem_empty v)
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
      split_ifs at hv_i₂
      · exact ePair_i2_subset_eSingle_i1 hs (j i) hv_i₂
      · exact absurd hv_i₂ (Finset.notMem_empty v)
    · simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv_r
      rcases hv_r with ⟨ℓ', ⟨hℓ'1, hℓ'2⟩, hv_e⟩
      have hcases : ℓ'.val = τ'.val + 2 ∨ (ℓ'.val = τ'.val + 3 ∧ i.val + 2 = τ.val) := by omega
      rcases hcases with h0 | ⟨h1, h2⟩
      · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        dsimp [A₀]
        have hcoe : ((τ'.val : ℤ) + 2) = ((ℓ'.val : ℕ) : ℤ) := by omega
        rwa [hcoe, runEPair_coe]
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        dsimp [A₁]; simp only [h2, ↓reduceIte]
        have hcoe : ((τ'.val : ℤ) + 3) = ((ℓ'.val : ℕ) : ℤ) := by omega
        rwa [hcoe, runEPair_coe]

/-- Claim 6, Part 3: for $i \in \{\tau - 3, \tau - 2\}$ (in $0$-based indexing),
$E^{j_i} \subseteq \big(\bigcup_{i-2 \le \ell < \tau} E^{j_\ell}_{j_\ell}\big) \cup
(E^{i_1} \cup E^{i_2}) \cup A_i$ with $A_i \subseteq B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')$ and
$|A_i| \le 3(6q - 6)$. -/
theorem claim_six_three (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {i : Fin m} (hi : i.val + 2 = τ.val ∨ i.val + 3 = τ.val) :
    ∃ A : Finset (Fin (n - 1) → Fin q),
      A ⊆ delSubBallInter 1 2 x x' ∧
        A.card ≤ 3 * (6 * q - 6) ∧
        eSingle x x' (j i) ⊆
          (Finset.univ.filter (fun ℓ : Fin m ↦ i.val ≤ ℓ.val + 2 ∧ ℓ.val < τ.val)).biUnion
              (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ)) ∪
            (eSingle x x' i₁ ∪ eSingle x x' i₂) ∪ A := by
  obtain ⟨A, hsub, hcard, hcov⟩ := claim_six_three_sharp hs hi
  refine ⟨A, hsub, le_trans hcard (Nat.mul_le_mul_right _ (by split_ifs <;> omega)), hcov⟩

/-- Claim 6, Part 4: for $1 \le \tau$ (in $0$-based indexing),
$E^{j_{\tau-1}} \subseteq \big(\bigcup_{\tau-3 \le \ell < \tau} E^{j_\ell}_{j_\ell}\big) \cup
(E^{i_1} \cup E^{i_2}) \cup E^{j_{\tau-1}}_{j'_{\tau'+2}} \cup A_{\tau-1}$ with
$A_{\tau-1} \subseteq B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')$ and
$|A_{\tau-1}| \le 3(6q - 6)$. -/
theorem claim_six_four (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') (hτ : 1 ≤ τ.val) :
    ∃ A : Finset (Fin (n - 1) → Fin q),
      A ⊆ delSubBallInter 1 2 x x' ∧
        A.card ≤ 3 * (6 * q - 6) ∧
        eSingle x x' (j ⟨τ.val - 1, by omega⟩) ⊆
          (Finset.univ.filter (fun ℓ : Fin m ↦ τ.val ≤ ℓ.val + 3 ∧ ℓ.val < τ.val)).biUnion
              (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ)) ∪
            (eSingle x x' i₁ ∪ eSingle x x' i₂) ∪
            runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2) ∪ A := by
  have hq := hs.swap.two_le_q
  let i : Fin m := ⟨τ.val - 1, by omega⟩
  let Aσ : Finset (Fin (n - 1) → Fin q) :=
    if 0 < sigma1 j τ then
      ePair x x' (j i) ⟨(j ⟨τ.val - 1, by omega⟩).val + 1, hs.prev_succ_lt (by omega)⟩
    else ∅
  let A₃ : Finset (Fin (n - 1) → Fin q) := runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 3)
  let A₄ : Finset (Fin (n - 1) → Fin q) := runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 4)
  refine ⟨Aσ ∪ A₃ ∪ A₄, ?_, ?_, ?_⟩
  · refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · dsimp [Aσ]; split_ifs
      · intro v hv
        rw [delSubBallInter_one_two_eq_biUnion_eSingle, Finset.mem_biUnion]
        exact ⟨j i, Finset.mem_univ _, ePair_subset_eSingle _ _ _ _ hv⟩
      · exact Finset.empty_subset _
    · exact runEPair_subset_delSubBallInter x x' j j' _ _
    · exact runEPair_subset_delSubBallInter x x' j j' _ _
  · have hcσ : Aσ.card ≤ 6 * q - 6 := by
      dsimp [Aσ]; split_ifs with h1
      · refine ePair_card_le_six_q_sub_six hq ?_
        rw [rem_dst_subseq_step hs h1 (by dsimp [i]; omega)]; dsimp [i]; omega
      · simp
    have hbound : ∀ (k : ℤ) (hk : 3 ≤ k),
        (runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + k)).card ≤ 6 * q - 6 :=
      fun k hk ↦ runEPair_card_le_six_q_sub_six hq fun hr1 hr2 hr'1 hr'2 ↦ by
        have hℓ_eq : (⟨((τ.val : ℤ) - 1).toNat, by omega⟩ : Fin m) = i :=
          Fin.ext (by dsimp [i]; omega)
        rw [hℓ_eq, rem_dst_subseq_right hs (by dsimp [i]; omega) (by dsimp; omega)]
        dsimp [i]; omega
    have hc₃ : A₃.card ≤ 6 * q - 6 := hbound 3 (by omega)
    have hc₄ : A₄.card ≤ 6 * q - 6 := hbound 4 (by omega)
    calc (Aσ ∪ A₃ ∪ A₄).card
        ≤ (Aσ ∪ A₃).card + A₄.card := Finset.card_union_le _ _
      _ ≤ (Aσ.card + A₃.card) + A₄.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 3 * (6 * q - 6) := by omega
  · rw [eSingle_left_decomp_dist hs (i := i) (by dsimp [i]; omega)]
    intro v hv
    simp only [Finset.mem_union] at hv
    rcases hv with (((hv_diag | hv_σ) | hv_i₁) | hv_i₂) | hv_r
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
      have hv' := ePair_left_biUnion_subset hs (i := i) (by dsimp [i]; omega) hv_diag
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv' ⊢
      rcases hv' with ⟨ℓ, ⟨hℓ, h1, _⟩, h⟩
      exact ⟨ℓ, ⟨by dsimp [i] at h1; omega, hℓ⟩, h⟩
    · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
      dsimp [Aσ]
      by_cases h1 : 0 < sigma1 j τ
      · simp only [h1, ↓reduceIte] at hv_σ ⊢
        split_ifs at hv_σ
        · exact hv_σ
        · exact absurd hv_σ (Finset.notMem_empty v)
      · simp only [h1, ↓reduceIte, Finset.notMem_empty] at hv_σ
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_union_right _ ?_)))
      split_ifs at hv_i₁
      · exact ePair_i1_subset_eSingle_i2 hs (j i) hv_i₁
      · exact absurd hv_i₁ (Finset.notMem_empty v)
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_union_left _ ?_)))
      split_ifs at hv_i₂
      · exact ePair_i2_subset_eSingle_i1 hs (j i) hv_i₂
      · exact absurd hv_i₂ (Finset.notMem_empty v)
    · simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv_r
      rcases hv_r with ⟨ℓ', ⟨hℓ'1, hℓ'2⟩, hv_e⟩
      dsimp [i] at hℓ'2
      have hcases : ℓ'.val = τ'.val + 2 ∨ ℓ'.val = τ'.val + 3 ∨ ℓ'.val = τ'.val + 4 := by omega
      have hcoe_i : ((τ.val : ℤ) - 1) = (i.val : ℤ) := by dsimp [i]; omega
      rcases hcases with h2 | h3 | h4
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        have hcoe : ((τ'.val : ℤ) + 2) = ((ℓ'.val : ℕ) : ℤ) := by omega
        rwa [hcoe_i, hcoe, runEPair_coe]
      · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        dsimp [A₃]
        have hcoe : ((τ'.val : ℤ) + 3) = ((ℓ'.val : ℕ) : ℤ) := by omega
        rwa [hcoe_i, hcoe, runEPair_coe]
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        dsimp [A₄]
        have hcoe : ((τ'.val : ℤ) + 4) = ((ℓ'.val : ℕ) : ℤ) := by omega
        rwa [hcoe_i, hcoe, runEPair_coe]

end

/-! ### Claim 6': Symmetric Right-Run Containment Bounds via Word Reversal -/

section

variable {n q m m' : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
  {j : Fin m → Fin n} {j' : Fin m' → Fin n} {τ : Fin m} {τ' : Fin m'}

/-- Claim 6', Part 1: for $\tau + 6 \le i$ (in $0$-based indexing),
$E^{j_i} \subseteq \bigcup_{i-2 \le \ell \le \min\{m-1, i+2\}} E^{j_\ell}_{j_\ell}$. -/
theorem claim_six'_one (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {i : Fin m} (hi : τ.val + 6 ≤ i.val) :
    eSingle x x' (j i) ⊆
      (Finset.univ.filter (fun ℓ : Fin m ↦ i.val ≤ ℓ.val + 2 ∧ ℓ.val ≤ i.val + 2)).biUnion
        (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ)) := by
  let τr : Fin m := ⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩
  have hi_r : i.rev.val + 5 ≤ τr.val := by
    rw [Fin.val_rev]; dsimp [τr]; have := i.isLt; omega
  have h := claim_six_one hs.rev hi_r
  intro v hv
  have hv_r : revWord v ∈
      eSingle (revWord x) (revWord x') (revRunEnd hs.isRunEndpoints_left i.rev) := by
    rw [eSingle_revWord_revRunEnd hs.isRunEndpoints_left i, Finset.mem_map_equiv]; simpa using hv
  have hv_b := h hv_r
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv_b ⊢
  rcases hv_b with ⟨ℓr, ⟨h1, h2⟩, hv_e⟩
  have hℓ_ge : τ.val + 2 ≤ ℓr.rev.val := by
    rw [Fin.val_rev]; rw [Fin.val_rev] at h2; have := i.isLt; have := ℓr.isLt; omega
  refine ⟨ℓr.rev, ⟨?_, ?_⟩, ?_⟩
  · rw [Fin.val_rev]; rw [Fin.val_rev] at h2; have := i.isLt; have := ℓr.isLt; omega
  · rw [Fin.val_rev]; rw [Fin.val_rev] at h1; have := i.isLt; have := ℓr.isLt; omega
  · have heq := hs.ePair_diag_revWord_of_ge hℓ_ge
    rw [Fin.rev_rev] at heq
    rw [heq, Finset.mem_map_equiv] at hv_e; simpa using hv_e

/-- Claim 6', Part 2: for $\tau + 5 < m$ (in $0$-based indexing),
$E^{j_{\tau+5}} \subseteq \big(\bigcup_{\tau+3 \le \ell \le \tau+7} E^{j_\ell}_{j_\ell}\big) \cup
E^{i_2}$. -/
theorem claim_six'_two (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') (hτ : τ.val + 5 < m) :
    eSingle x x' (j ⟨τ.val + 5, hτ⟩) ⊆
      ((Finset.univ.filter (fun ℓ : Fin m ↦
          τ.val + 3 ≤ ℓ.val ∧ ℓ.val ≤ τ.val + 7)).biUnion
          (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ))) ∪
        eSingle x x' i₂ := by
  let τr : Fin m := ⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩
  have hτr : 4 ≤ τr.val := by dsimp [τr]; omega
  have h := claim_six_two hs.rev hτr
  have hidx : (⟨τr.val - 4, by omega⟩ : Fin m) = (⟨τ.val + 5, hτ⟩ : Fin m).rev := by
    ext; rw [Fin.val_rev]; dsimp [τr]; omega
  intro v hv
  have hv_r : revWord v ∈
      eSingle (revWord x) (revWord x')
        (revRunEnd hs.isRunEndpoints_left ⟨τr.val - 4, by omega⟩) := by
    rw [hidx, eSingle_revWord_revRunEnd hs.isRunEndpoints_left _, Finset.mem_map_equiv]
    simpa using hv
  rcases Finset.mem_union.mp (h hv_r) with hv_diag | hv_i₂
  · refine Finset.mem_union_left _ ?_
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv_diag ⊢
    rcases hv_diag with ⟨ℓr, ⟨h1, h2⟩, hv_e⟩
    have hℓ_ge : τ.val + 2 ≤ ℓr.rev.val := by rw [Fin.val_rev]; have := ℓr.isLt; omega
    refine ⟨ℓr.rev, ⟨?_, ?_⟩, ?_⟩
    · rw [Fin.val_rev]; have := ℓr.isLt; omega
    · rw [Fin.val_rev]; have := ℓr.isLt; omega
    · have heq := hs.ePair_diag_revWord_of_ge hℓ_ge
      rw [Fin.rev_rev] at heq
      rw [heq, Finset.mem_map_equiv] at hv_e; simpa using hv_e
  · refine Finset.mem_union_right _ ?_
    rw [eSingle_revWord, Finset.mem_map_equiv] at hv_i₂; simpa using hv_i₂

private lemma claim_six'_three_sharp (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {i : Fin m} (hi : i.val = τ.val + 3 ∨ i.val = τ.val + 4) :
    ∃ A : Finset (Fin (n - 1) → Fin q),
      A ⊆ delSubBallInter 1 2 x x' ∧
        A.card ≤ (if i.val = τ.val + 3 then 3 else 1) * (6 * q - 6) ∧
        eSingle x x' (j i) ⊆
          (Finset.univ.filter (fun ℓ : Fin m ↦ τ.val + 2 ≤ ℓ.val ∧ ℓ.val ≤ i.val + 2)).biUnion
              (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ)) ∪
            (eSingle x x' i₁ ∪ eSingle x x' i₂) ∪ A := by
  let τr : Fin m := ⟨m - 2 - τ.val, by have := hs.tau_succ_lt_left; omega⟩
  have hi_r : i.rev.val + 2 = τr.val ∨ i.rev.val + 3 = τr.val := by
    rw [Fin.val_rev]; dsimp [τr]; rcases hi with h3 | h4 <;> [left; right] <;> omega
  obtain ⟨Ar, hAr_sub, hAr_card, hAr_cov⟩ := claim_six_three_sharp hs.rev hi_r
  refine ⟨Ar.map (revWordEquiv (n - 1) q).toEmbedding, ?_, ?_, ?_⟩
  · intro v hv
    rw [Finset.mem_map_equiv] at hv
    have hmem := hAr_sub hv
    rw [delSubBallInter_revWord, Finset.mem_map_equiv] at hmem; simpa using hmem
  · rw [Finset.card_map]
    by_cases he : i.val = τ.val + 3
    · have he' : i.rev.val + 2 = τr.val := by rw [Fin.val_rev]; dsimp [τr]; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd he h]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd he' h] at hAr_card
      exact hAr_card
    · have he' : ¬ (i.rev.val + 2 = τr.val) := by
        rw [Fin.val_rev]; dsimp [τr]; have := i.isLt; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h he]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h he'] at hAr_card
      exact hAr_card
  · intro v hv
    have hv_r : revWord v ∈
        eSingle (revWord x) (revWord x') (revRunEnd hs.isRunEndpoints_left i.rev) := by
      rw [eSingle_revWord_revRunEnd hs.isRunEndpoints_left i, Finset.mem_map_equiv]; simpa using hv
    have hv_cov := hAr_cov hv_r
    simp only [Finset.mem_union] at hv_cov
    rcases hv_cov with (hv_diag | (hv_i₂ | hv_i₁)) | hv_A
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv_diag ⊢
      rcases hv_diag with ⟨ℓr, ⟨h1, h2⟩, hv_e⟩
      have hℓ_ge : τ.val + 2 ≤ ℓr.rev.val := by rw [Fin.val_rev]; omega
      refine ⟨ℓr.rev, ⟨hℓ_ge, ?_⟩, ?_⟩
      · rw [Fin.val_rev]; rw [Fin.val_rev] at h1; have := i.isLt; have := ℓr.isLt; omega
      · have heq := hs.ePair_diag_revWord_of_ge hℓ_ge
        rw [Fin.rev_rev] at heq
        rw [heq, Finset.mem_map_equiv] at hv_e; simpa using hv_e
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
      rw [eSingle_revWord, Finset.mem_map_equiv] at hv_i₂; simpa using hv_i₂
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
      rw [eSingle_revWord, Finset.mem_map_equiv] at hv_i₁; simpa using hv_i₁
    · refine Finset.mem_union_right _ ?_
      rw [Finset.mem_map_equiv]; simpa using hv_A

/-- Claim 6', Part 3: for $i \in \{\tau + 3, \tau + 4\}$ (in $0$-based indexing),
$E^{j_i} \subseteq \big(\bigcup_{\tau+2 \le \ell \le i+2} E^{j_\ell}_{j_\ell}\big) \cup
(E^{i_1} \cup E^{i_2}) \cup A_i$ with $A_i \subseteq B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')$ and
$|A_i| \le 3(6q - 6)$. -/
theorem claim_six'_three (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ')
    {i : Fin m} (hi : i.val = τ.val + 3 ∨ i.val = τ.val + 4) :
    ∃ A : Finset (Fin (n - 1) → Fin q),
      A ⊆ delSubBallInter 1 2 x x' ∧
        A.card ≤ 3 * (6 * q - 6) ∧
        eSingle x x' (j i) ⊆
          (Finset.univ.filter (fun ℓ : Fin m ↦ τ.val + 2 ≤ ℓ.val ∧ ℓ.val ≤ i.val + 2)).biUnion
              (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ)) ∪
            (eSingle x x' i₁ ∪ eSingle x x' i₂) ∪ A := by
  obtain ⟨A, hsub, hcard, hcov⟩ := claim_six'_three_sharp hs hi
  refine ⟨A, hsub, le_trans hcard (Nat.mul_le_mul_right _ (by split_ifs <;> omega)), hcov⟩

/-- Claim 6', Part 4: for $\tau + 2 < m$ (in $0$-based indexing),
$E^{j_{\tau+2}} \subseteq \big(\bigcup_{\tau+2 \le \ell \le \tau+4} E^{j_\ell}_{j_\ell}\big) \cup
(E^{i_1} \cup E^{i_2}) \cup E^{j_{\tau+2}}_{j'_{\tau'-1}} \cup A_{\tau+2}$ with
$A_{\tau+2} \subseteq B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')$ and
$|A_{\tau+2}| \le 3(6q - 6)$. -/
theorem claim_six'_four (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') (hτ : τ.val + 2 < m) :
    ∃ A : Finset (Fin (n - 1) → Fin q),
      A ⊆ delSubBallInter 1 2 x x' ∧
        A.card ≤ 3 * (6 * q - 6) ∧
        eSingle x x' (j ⟨τ.val + 2, hτ⟩) ⊆
          (Finset.univ.filter (fun ℓ : Fin m ↦ τ.val + 2 ≤ ℓ.val ∧ ℓ.val ≤ τ.val + 4)).biUnion
              (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ)) ∪
            (eSingle x x' i₁ ∪ eSingle x x' i₂) ∪
            runEPair x x' j j' ((τ.val : ℤ) + 2) ((τ'.val : ℤ) - 1) ∪ A := by
  have hτ_lt := hs.tau_succ_lt_left
  have hτ'_lt := hs.tau_succ_lt_right
  let τr : Fin m := ⟨m - 2 - τ.val, by omega⟩
  let τ'r : Fin m' := ⟨m' - 2 - τ'.val, by omega⟩
  have hτr : 1 ≤ τr.val := by dsimp [τr]; omega
  obtain ⟨Ar, hAr_sub, hAr_card, hAr_cov⟩ := claim_six_four hs.rev hτr
  have hidx : (⟨τr.val - 1, by omega⟩ : Fin m) = (⟨τ.val + 2, hτ⟩ : Fin m).rev := by
    ext; rw [Fin.val_rev]; dsimp [τr]; omega
  refine ⟨Ar.map (revWordEquiv (n - 1) q).toEmbedding, ?_, ?_, ?_⟩
  · intro v hv
    rw [Finset.mem_map_equiv] at hv
    have hmem := hAr_sub hv
    rw [delSubBallInter_revWord, Finset.mem_map_equiv] at hmem; simpa using hmem
  · simpa [Finset.card_map] using hAr_card
  · intro v hv
    have hv_r : revWord v ∈
        eSingle (revWord x) (revWord x')
          (revRunEnd hs.isRunEndpoints_left ⟨τr.val - 1, by omega⟩) := by
      rw [hidx, eSingle_revWord_revRunEnd hs.isRunEndpoints_left _, Finset.mem_map_equiv]
      simpa using hv
    have hv_cov := hAr_cov hv_r
    simp only [Finset.mem_union] at hv_cov
    rcases hv_cov with ((hv_diag | (hv_i₂ | hv_i₁)) | hv_cross) | hv_A
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv_diag ⊢
      rcases hv_diag with ⟨ℓr, ⟨h1, h2⟩, hv_e⟩
      have hℓ_ge : τ.val + 2 ≤ ℓr.rev.val := by rw [Fin.val_rev]; omega
      refine ⟨ℓr.rev, ⟨hℓ_ge, ?_⟩, ?_⟩
      · rw [Fin.val_rev]; omega
      · have heq := hs.ePair_diag_revWord_of_ge hℓ_ge
        rw [Fin.rev_rev] at heq
        rw [heq, Finset.mem_map_equiv] at hv_e; simpa using hv_e
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_union_right _ ?_)))
      rw [eSingle_revWord, Finset.mem_map_equiv] at hv_i₂; simpa using hv_i₂
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_union_left _ ?_)))
      rw [eSingle_revWord, Finset.mem_map_equiv] at hv_i₁; simpa using hv_i₁
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      have hcoer₁ : ((τr.val : ℤ) - 1) = (m : ℤ) - 1 - ((τ.val : ℤ) + 2) := by
        dsimp [τr]; omega
      have hcoer₂ : ((τ'r.val : ℤ) + 2) = (m' : ℤ) - 1 - ((τ'.val : ℤ) - 1) := by
        dsimp [τ'r]; omega
      rw [hcoer₁, hcoer₂,
        runEPair_revWord hs.isRunEndpoints_left hs.isRunEndpoints_right
          ((τ.val : ℤ) + 2) ((τ'.val : ℤ) - 1),
        Finset.mem_map_equiv] at hv_cross
      simpa using hv_cross
    · refine Finset.mem_union_right _ ?_
      rw [Finset.mem_map_equiv]; simpa using hv_A

end

/-! ### Claim 2 and Claim 3: Global Decomposition and Diagonal Overlap -/

section

variable {n q m m' : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
  {j : Fin m → Fin n} {j' : Fin m' → Fin n} {τ : Fin m} {τ' : Fin m'}

private lemma claim_two_left_side (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    ∃ A : Finset (Fin (n - 1) → Fin q),
      A ⊆ delSubBallInter 1 2 x x' ∧
        A.card ≤ 7 * (6 * q - 6) ∧
        (Finset.univ.filter (fun ℓ : Fin m ↦ ℓ.val < τ.val)).biUnion
            (fun ℓ ↦ eSingle x x' (j ℓ)) ⊆
          leftDiagUnion x x' j τ ∪ (eSingle x x' i₁ ∪ eSingle x x' i₂) ∪
            runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2) ∪ A := by
  have to_diag : ∀ {S : Finset (Fin m)} {v : Fin (n - 1) → Fin q},
      (∀ ℓ ∈ S, ℓ.val < τ.val) →
      v ∈ S.biUnion (fun ℓ ↦ ePair x x' (j ℓ) (j ℓ)) →
      v ∈ leftDiagUnion x x' j τ := by
    intro S v hS hv
    rcases Finset.mem_biUnion.mp hv with ⟨ℓ, hℓ, h⟩
    exact mem_leftDiagUnion.mpr ⟨ℓ, hS ℓ hℓ, h⟩
  have exists_A3 : ∃ A : Finset (Fin (n - 1) → Fin q),
      A ⊆ delSubBallInter 1 2 x x' ∧ A.card ≤ 1 * (6 * q - 6) ∧
        (∀ h3 : 3 ≤ τ.val, eSingle x x' (j ⟨τ.val - 3, by omega⟩) ⊆
          leftDiagUnion x x' j τ ∪ (eSingle x x' i₁ ∪ eSingle x x' i₂) ∪ A) := by
    by_cases h3 : 3 ≤ τ.val
    · obtain ⟨A, hsub, hcard, hcov⟩ :=
        claim_six_three_sharp hs (i := ⟨τ.val - 3, by omega⟩) (Or.inr (by dsimp; omega))
      simp only [show ¬ ((⟨τ.val - 3, by omega⟩ : Fin m).val + 2 = τ.val) by dsimp; omega,
        ↓reduceIte] at hcard
      refine ⟨A, hsub, hcard, fun _ v hv ↦ ?_⟩
      have hv' := hcov hv; simp only [Finset.mem_union] at hv' ⊢
      rcases hv' with (hv_d | hv_mid) | hv_A
      · exact Or.inl (Or.inl (to_diag (fun _ hℓ ↦ (Finset.mem_filter.mp hℓ).2.2) hv_d))
      · exact Or.inl (Or.inr hv_mid)
      · exact Or.inr hv_A
    · exact ⟨∅, Finset.empty_subset _, by simp, fun hbad ↦ absurd hbad h3⟩
  have exists_A2 : ∃ A : Finset (Fin (n - 1) → Fin q),
      A ⊆ delSubBallInter 1 2 x x' ∧ A.card ≤ 3 * (6 * q - 6) ∧
        (∀ h2 : 2 ≤ τ.val, eSingle x x' (j ⟨τ.val - 2, by omega⟩) ⊆
          leftDiagUnion x x' j τ ∪ (eSingle x x' i₁ ∪ eSingle x x' i₂) ∪ A) := by
    by_cases h2 : 2 ≤ τ.val
    · obtain ⟨A, hsub, hcard, hcov⟩ :=
        claim_six_three_sharp hs (i := ⟨τ.val - 2, by omega⟩) (Or.inl (by dsimp; omega))
      simp only [show (⟨τ.val - 2, by omega⟩ : Fin m).val + 2 = τ.val by dsimp; omega,
        ↓reduceIte] at hcard
      refine ⟨A, hsub, hcard, fun _ v hv ↦ ?_⟩
      have hv' := hcov hv; simp only [Finset.mem_union] at hv' ⊢
      rcases hv' with (hv_d | hv_mid) | hv_A
      · exact Or.inl (Or.inl (to_diag (fun _ hℓ ↦ (Finset.mem_filter.mp hℓ).2.2) hv_d))
      · exact Or.inl (Or.inr hv_mid)
      · exact Or.inr hv_A
    · exact ⟨∅, Finset.empty_subset _, by simp, fun hbad ↦ absurd hbad h2⟩
  have exists_A1 : ∃ A : Finset (Fin (n - 1) → Fin q),
      A ⊆ delSubBallInter 1 2 x x' ∧ A.card ≤ 3 * (6 * q - 6) ∧
        (∀ h1 : 1 ≤ τ.val, eSingle x x' (j ⟨τ.val - 1, by omega⟩) ⊆
          leftDiagUnion x x' j τ ∪ (eSingle x x' i₁ ∪ eSingle x x' i₂) ∪
            runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2) ∪ A) := by
    by_cases h1 : 1 ≤ τ.val
    · obtain ⟨A, hsub, hcard, hcov⟩ := claim_six_four hs h1
      refine ⟨A, hsub, hcard, fun _ v hv ↦ ?_⟩
      have hv' := hcov hv; simp only [Finset.mem_union] at hv' ⊢
      rcases hv' with ((hv_d | hv_mid) | hv_c) | hv_A
      · exact Or.inl (Or.inl (Or.inl
          (to_diag (fun _ hℓ ↦ (Finset.mem_filter.mp hℓ).2.2) hv_d)))
      · exact Or.inl (Or.inl (Or.inr hv_mid))
      · exact Or.inl (Or.inr hv_c)
      · exact Or.inr hv_A
    · exact ⟨∅, Finset.empty_subset _, by simp, fun hbad ↦ absurd hbad h1⟩
  obtain ⟨A3, hA3_sub, hA3_card, hA3_cov⟩ := exists_A3
  obtain ⟨A2, hA2_sub, hA2_card, hA2_cov⟩ := exists_A2
  obtain ⟨A1, hA1_sub, hA1_card, hA1_cov⟩ := exists_A1
  refine ⟨A3 ∪ A2 ∪ A1, Finset.union_subset (Finset.union_subset hA3_sub hA2_sub) hA1_sub,
    ?_, ?_⟩
  · calc (A3 ∪ A2 ∪ A1).card
        ≤ (A3 ∪ A2).card + A1.card := Finset.card_union_le _ _
      _ ≤ (A3.card + A2.card) + A1.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 7 * (6 * q - 6) := by omega
  · intro v hv
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨i, hi, hv_i⟩
    simp only [Finset.mem_union]
    by_cases h5 : i.val + 5 ≤ τ.val
    · exact Or.inl (Or.inl (Or.inl (to_diag
        (fun _ hℓ ↦ by have := (Finset.mem_filter.mp hℓ).2.2; omega) (claim_six_one hs h5 hv_i))))
    · have hcases : i.val + 4 = τ.val ∨ i.val + 3 = τ.val ∨
          i.val + 2 = τ.val ∨ i.val + 1 = τ.val := by omega
      rcases hcases with h4 | h3 | h2 | h1
      · have hi_eq : i = ⟨τ.val - 4, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi_eq] at hv_i
        rcases Finset.mem_union.mp (claim_six_two hs (by omega) hv_i) with hv_d | hv_i1
        · exact Or.inl (Or.inl (Or.inl (to_diag
            (fun _ hℓ ↦ by have := (Finset.mem_filter.mp hℓ).2.2; omega) hv_d)))
        · exact Or.inl (Or.inl (Or.inr (Or.inl hv_i1)))
      · have hi_eq : i = ⟨τ.val - 3, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi_eq] at hv_i
        have h := hA3_cov (by omega) hv_i; simp only [Finset.mem_union] at h; tauto
      · have hi_eq : i = ⟨τ.val - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi_eq] at hv_i
        have h := hA2_cov (by omega) hv_i; simp only [Finset.mem_union] at h; tauto
      · have hi_eq : i = ⟨τ.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi_eq] at hv_i
        have h := hA1_cov (by omega) hv_i; simp only [Finset.mem_union] at h; tauto

private lemma claim_two_right_side (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    ∃ A : Finset (Fin (n - 1) → Fin q),
      A ⊆ delSubBallInter 1 2 x x' ∧
        A.card ≤ 7 * (6 * q - 6) ∧
        (Finset.univ.filter (fun ℓ : Fin m ↦ τ.val + 2 ≤ ℓ.val)).biUnion
            (fun ℓ ↦ eSingle x x' (j ℓ)) ⊆
          rightDiagUnion x x' j τ ∪ (eSingle x x' i₁ ∪ eSingle x x' i₂) ∪
            runEPair x x' j j' ((τ.val : ℤ) + 2) ((τ'.val : ℤ) - 1) ∪ A := by
  have hτ_lt := hs.tau_succ_lt_left
  have hτ'_lt := hs.tau_succ_lt_right
  let τr : Fin m := ⟨m - 2 - τ.val, by omega⟩
  let τ'r : Fin m' := ⟨m' - 2 - τ'.val, by omega⟩
  obtain ⟨Ar, hAr_sub, hAr_card, hAr_cov⟩ := claim_two_left_side hs.rev
  refine ⟨Ar.map (revWordEquiv (n - 1) q).toEmbedding, ?_, ?_, ?_⟩
  · intro v hv
    rw [Finset.mem_map_equiv] at hv
    have hmem := hAr_sub hv
    rw [delSubBallInter_revWord, Finset.mem_map_equiv] at hmem; simpa using hmem
  · simpa [Finset.card_map] using hAr_card
  · intro v hv
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨ℓ, hℓ, hv_e⟩
    have hℓ_r : ℓ.rev.val < τr.val := by
      rw [Fin.val_rev]; dsimp [τr]; have := ℓ.isLt; omega
    have hv_r : revWord v ∈
        (Finset.univ.filter (fun r : Fin m ↦ r.val < τr.val)).biUnion
          (fun r ↦ eSingle (revWord x) (revWord x') (revRunEnd hs.isRunEndpoints_left r)) := by
      refine Finset.mem_biUnion.mpr ⟨ℓ.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ_r⟩, ?_⟩
      rw [eSingle_revWord_revRunEnd hs.isRunEndpoints_left ℓ, Finset.mem_map_equiv]
      simpa using hv_e
    have hv_cov := hAr_cov hv_r
    simp only [Finset.mem_union] at hv_cov ⊢
    rcases hv_cov with ((hv_d | (hv_i₂ | hv_i₁)) | hv_c) | hv_A
    · rw [hs.leftDiagUnion_revWord, Finset.mem_map_equiv] at hv_d; exact Or.inl (Or.inl (Or.inl
        (by simpa using hv_d)))
    · rw [eSingle_revWord, Finset.mem_map_equiv] at hv_i₂
      exact Or.inl (Or.inl (Or.inr (Or.inr (by simpa using hv_i₂))))
    · rw [eSingle_revWord, Finset.mem_map_equiv] at hv_i₁
      exact Or.inl (Or.inl (Or.inr (Or.inl (by simpa using hv_i₁))))
    · have hcoer₁ : ((τr.val : ℤ) - 1) = (m : ℤ) - 1 - ((τ.val : ℤ) + 2) := by
        dsimp [τr]; omega
      have hcoer₂ : ((τ'r.val : ℤ) + 2) = (m' : ℤ) - 1 - ((τ'.val : ℤ) - 1) := by
        dsimp [τ'r]; omega
      rw [hcoer₁, hcoer₂,
        runEPair_revWord hs.isRunEndpoints_left hs.isRunEndpoints_right
          ((τ.val : ℤ) + 2) ((τ'.val : ℤ) - 1),
        Finset.mem_map_equiv] at hv_c
      exact Or.inl (Or.inr (by simpa using hv_c))
    · exact Or.inr (Finset.mem_map_equiv.mpr (by simpa using hv_A))

/-- Claim 2: global decomposition of $B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')$ for an adjacent-swap
pair into the left and right diagonal unions, $E^{i_1} \cup E^{i_2}$, the two cross terms
$E^{j_{\tau-1}}_{j'_{\tau'+2}}$ and $E^{j_{\tau+2}}_{j'_{\tau'-1}}$, and an $O_q(1)$ boundary set
$A \subseteq B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')$ with $|A| \le 14(6q - 6)$. -/
theorem claim_two (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    ∃ A : Finset (Fin (n - 1) → Fin q),
      A ⊆ delSubBallInter 1 2 x x' ∧
        A.card ≤ 14 * (6 * q - 6) ∧
        delSubBallInter 1 2 x x' =
          leftDiagUnion x x' j τ ∪ rightDiagUnion x x' j τ ∪
            (eSingle x x' i₁ ∪ eSingle x x' i₂) ∪
            runEPair x x' j j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2) ∪
            runEPair x x' j j' ((τ.val : ℤ) + 2) ((τ'.val : ℤ) - 1) ∪ A := by
  obtain ⟨AL, hAL_sub, hAL_card, hAL_cov⟩ := claim_two_left_side hs
  obtain ⟨AR, hAR_sub, hAR_card, hAR_cov⟩ := claim_two_right_side hs
  refine ⟨AL ∪ AR, Finset.union_subset hAL_sub hAR_sub,
    le_trans (Finset.card_union_le AL AR) (by omega), Finset.Subset.antisymm ?_ ?_⟩
  · intro v hv
    rw [rem_form_run_decomp hs] at hv
    simp only [Finset.mem_union] at hv
    rcases hv with (hv_L | hv_mid) | hv_R
    · have hL := hAL_cov hv_L; simp only [Finset.mem_union] at hL ⊢; tauto
    · simp only [Finset.mem_union] at hv_mid ⊢; tauto
    · have hR := hAR_cov hv_R; simp only [Finset.mem_union] at hR ⊢; tauto
  · refine Finset.union_subset (Finset.union_subset (Finset.union_subset
      (Finset.union_subset (Finset.union_subset leftDiagUnion_subset_delSubBallInter
        rightDiagUnion_subset_delSubBallInter) ?_)
      (runEPair_subset_delSubBallInter x x' j j' _ _))
      (runEPair_subset_delSubBallInter x x' j j' _ _))
      (Finset.union_subset hAL_sub hAR_sub)
    refine Finset.union_subset ?_ ?_
    · intro v hv; rw [delSubBallInter_one_two_eq_biUnion_eSingle, Finset.mem_biUnion]
      exact ⟨i₁, Finset.mem_univ _, hv⟩
    · intro v hv; rw [delSubBallInter_one_two_eq_biUnion_eSingle, Finset.mem_biUnion]
      exact ⟨i₂, Finset.mem_univ _, hv⟩

/-- Claim 3: the intersection between the left and right diagonal unions has cardinality at most
$3(6q - 6)$. -/
theorem claim_three (hs : IsAdjacentSwapRuns x x' i₁ i₂ j j' τ τ') :
    (leftDiagUnion x x' j τ ∩ rightDiagUnion x x' j τ).card ≤ 3 * (6 * q - 6) := by
  have hq := hs.swap.two_le_q
  have hdist_self : ∀ {a b : Fin m}, a ≤ b →
      hammingDist (TauCeti.deleteAt x (j a)) (TauCeti.deleteAt x (j b)) = b.val - a.val := by
    intro a b hab
    have h := hammingDist_deleteAt_self_of_mem_run hs.isRunEndpoints_left
      (r₁ := a) (r₂ := b) (p₁ := j a) (p₂ := j b)
      (fun h0 ↦ (isRunEndpoints_def x j ▸ hs.isRunEndpoints_left).1
        (Fin.mk_lt_mk.mpr (by omega)))
      le_rfl
      (fun h0 ↦ (isRunEndpoints_def x j ▸ hs.isRunEndpoints_left).1
        (Fin.mk_lt_mk.mpr (by omega)))
      le_rfl
    rw [h]; omega
  let S₁ : Finset (Fin (n - 1) → Fin q) :=
    if h1 : 2 ≤ τ.val ∧ τ.val + 2 < m then
      subBallInter 2 (TauCeti.deleteAt x (j ⟨τ.val - 2, by omega⟩))
        (TauCeti.deleteAt x (j ⟨τ.val + 2, h1.2⟩))
    else ∅
  let S₂ : Finset (Fin (n - 1) → Fin q) :=
    if h2 : 1 ≤ τ.val ∧ τ.val + 2 < m then
      subBallInter 2 (TauCeti.deleteAt x (j ⟨τ.val - 1, by omega⟩))
        (TauCeti.deleteAt x (j ⟨τ.val + 2, h2.2⟩))
    else ∅
  let S₃ : Finset (Fin (n - 1) → Fin q) :=
    if h3 : 1 ≤ τ.val ∧ τ.val + 3 < m then
      subBallInter 2 (TauCeti.deleteAt x (j ⟨τ.val - 1, by omega⟩))
        (TauCeti.deleteAt x (j ⟨τ.val + 3, h3.2⟩))
    else ∅
  have hsub : leftDiagUnion x x' j τ ∩ rightDiagUnion x x' j τ ⊆ S₁ ∪ S₂ ∪ S₃ := by
    intro v hv
    obtain ⟨hvL, hvR⟩ := Finset.mem_inter.mp hv
    obtain ⟨ℓ, hℓ, hv_ℓ⟩ := mem_leftDiagUnion.mp hvL
    obtain ⟨ℓ', hℓ', hv_ℓ'⟩ := mem_rightDiagUnion.mp hvR
    have hv_inter : v ∈ subBallInter 2 (TauCeti.deleteAt x (j ℓ)) (TauCeti.deleteAt x (j ℓ')) :=
      mem_subBallInter.mpr ⟨(mem_ePair.mp hv_ℓ).1, (mem_ePair.mp hv_ℓ').1⟩
    have hdist := hdist_self (a := ℓ) (b := ℓ') (Fin.le_iff_val_le_val.mpr (by omega))
    have hle4 : ℓ'.val - ℓ.val ≤ 4 := by
      by_contra hgt
      rw [subBallInter_eq_empty_of_gt hdist (by omega)] at hv_inter
      exact Finset.notMem_empty v hv_inter
    have hcases : (ℓ.val + 2 = τ.val ∧ ℓ'.val = τ.val + 2) ∨
        (ℓ.val + 1 = τ.val ∧ ℓ'.val = τ.val + 2) ∨
        (ℓ.val + 1 = τ.val ∧ ℓ'.val = τ.val + 3) := by omega
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      have hcond : 2 ≤ τ.val ∧ τ.val + 2 < m := ⟨by omega, by have := ℓ'.isLt; omega⟩
      dsimp [S₁]; split_ifs
      have hℓ_eq : (⟨τ.val - 2, by omega⟩ : Fin m) = ℓ := Fin.ext (by dsimp; omega)
      have hℓ'_eq : (⟨τ.val + 2, hcond.2⟩ : Fin m) = ℓ' := Fin.ext hb.symm
      rwa [hℓ_eq, hℓ'_eq]
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      have hcond : 1 ≤ τ.val ∧ τ.val + 2 < m := ⟨by omega, by have := ℓ'.isLt; omega⟩
      dsimp [S₂]; split_ifs
      have hℓ_eq : (⟨τ.val - 1, by omega⟩ : Fin m) = ℓ := Fin.ext (by dsimp; omega)
      have hℓ'_eq : (⟨τ.val + 2, hcond.2⟩ : Fin m) = ℓ' := Fin.ext hb.symm
      rwa [hℓ_eq, hℓ'_eq]
    · refine Finset.mem_union_right _ ?_
      have hcond : 1 ≤ τ.val ∧ τ.val + 3 < m := ⟨by omega, by have := ℓ'.isLt; omega⟩
      dsimp [S₃]; split_ifs
      have hℓ_eq : (⟨τ.val - 1, by omega⟩ : Fin m) = ℓ := Fin.ext (by dsimp; omega)
      have hℓ'_eq : (⟨τ.val + 3, hcond.2⟩ : Fin m) = ℓ' := Fin.ext hb.symm
      rwa [hℓ_eq, hℓ'_eq]
  have hcard_bound : ∀ {a b : Fin m}, a.val + 3 ≤ b.val → b.val - a.val ≤ 4 →
      (subBallInter 2 (TauCeti.deleteAt x (j a)) (TauCeti.deleteAt x (j b))).card ≤
        6 * q - 6 := by
    intro a b h3 h4
    have hd := hdist_self (a := a) (b := b) (Fin.le_iff_val_le_val.mpr (by omega))
    rw [lem_sub_int_size_of_le hd (by omega) (by omega)]
    have hcases : b.val - a.val = 3 ∨ b.val - a.val = 4 := by omega
    rcases hcases with heq | heq
    · rw [heq, xi_three_two hq]
    · rw [heq, xi_four_two]; omega
  have hc1 : S₁.card ≤ 6 * q - 6 := by
    dsimp [S₁]; split_ifs with h1 <;> [exact hcard_bound (by dsimp; omega) (by dsimp; omega); simp]
  have hc2 : S₂.card ≤ 6 * q - 6 := by
    dsimp [S₂]; split_ifs with h2 <;> [exact hcard_bound (by dsimp; omega) (by dsimp; omega); simp]
  have hc3 : S₃.card ≤ 6 * q - 6 := by
    dsimp [S₃]; split_ifs with h3 <;> [exact hcard_bound (by dsimp; omega) (by dsimp; omega); simp]
  calc (leftDiagUnion x x' j τ ∩ rightDiagUnion x x' j τ).card
      ≤ (S₁ ∪ S₂ ∪ S₃).card := Finset.card_le_card hsub
    _ ≤ (S₁ ∪ S₂).card + S₃.card := Finset.card_union_le _ _
    _ ≤ (S₁.card + S₂.card) + S₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 3 * (6 * q - 6) := by omega

end

end Papers.arxiv_2601_07547

